/-
Two positive functionals on the endomorphisms of an object differ by an automorphism.
-/
import Canon.Lemmas.TensorCat.CStar.Polar
import Canon.Lemmas.TensorCat.CStar.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# C*-categories: balancing two positive functionals

Let `Y` be an object of a semisimple C*-category with finitely many classes of simple objects.  A
hermitian functional on the endomorphisms of `Y` that is positive on every `u† ∘ u ≠ 0` with `u`
out of a simple object is the trace against a positive endomorphism, its density.  Two such
functionals `φ` and `ψ` are exchanged by an automorphism `g` of `Y`: their densities `a` and `b`
satisfy `p a p = b` for the positive endomorphism `p = g g†`, the geometric mean of `a⁻¹` and `b`.

* `TensorCat.exists_density`: the density of a positive functional.
* `TensorCat.exists_iso_balancing`: the automorphism.
-/

universe v u

open CategoryTheory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D]

/-- A self-adjoint endomorphism that is positive definite on the morphisms out of simple objects
is the fourth power of a self-adjoint automorphism. -/
theorem exists_iso_pow_four_eq {Y : D} (k : Y ⟶ Y) (hk : dagger k = k)
    (hpos : ∀ (S : D) [Simple S] (w : S ⟶ Y), w ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ w ≫ k ≫ dagger w = (r : ℂ) • 𝟙 S) :
    ∃ t : Y ≅ Y, dagger t.hom = t.hom ∧ (t.hom ≫ t.hom) ≫ (t.hom ≫ t.hom) = k := by
  obtain ⟨d, μ, hμ⟩ := exists_isometricDecomposition_eigen k hk
  have hμ0 : ∀ a, 0 < μ a := by
    intro a
    have hv : d.v a ≠ 0 := fun h0 => by
      have h1 := d.comp_dagger_self a
      rw [h0, Limits.zero_comp] at h1
      exact id_nonzero (d.cls a).out h1.symm
    obtain ⟨r, hr, hr'⟩ := hpos (d.cls a).out (d.v a) hv
    rw [← Category.assoc, hμ a, Linear.smul_comp, d.comp_dagger_self] at hr'
    have h := smul_id_injective ℂ (id_nonzero (d.cls a).out) hr'
    rw [Complex.ofReal_inj] at h
    rw [h]
    exact hr
  let c : d.J → ℝ := fun a => √(√(μ a))
  have hc : ∀ a, (c a : ℂ) ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Real.sqrt_pos.2 (hμ0 a))).ne'
  have hc4 : ∀ a, ((c a : ℂ) * c a) * ((c a : ℂ) * c a) = μ a := fun a => by
    have h : c a * c a = √(μ a) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    rw [← Complex.ofReal_mul, h, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ0 a).le]
  have hone : ∑ a, (1 : ℂ) • (dagger (d.v a) ≫ d.v a) = 𝟙 Y := by
    simp only [one_smul]
    exact d.sum_dagger_comp
  refine ⟨⟨∑ a, (c a : ℂ) • (dagger (d.v a) ≫ d.v a), ∑ a, (c a : ℂ)⁻¹ • (dagger (d.v a) ≫ d.v a),
    ?_, ?_⟩, ?_, ?_⟩
  · rw [d.sum_smul_comp_sum_smul, ← hone]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_inv_cancel₀ (hc a)]
  · rw [d.sum_smul_comp_sum_smul, ← hone]
    exact Finset.sum_congr rfl fun a _ => by rw [inv_mul_cancel₀ (hc a)]
  · exact (d.dagger_sum_smul _).trans
      (Finset.sum_congr rfl fun a _ => by rw [Complex.conj_ofReal])
  · change ((∑ a, (c a : ℂ) • (dagger (d.v a) ≫ d.v a)) ≫ ∑ a, (c a : ℂ) • (dagger (d.v a) ≫ d.v a))
      ≫ (∑ a, (c a : ℂ) • (dagger (d.v a) ≫ d.v a)) ≫ ∑ a, (c a : ℂ) • (dagger (d.v a) ≫ d.v a) = k
    rw [d.sum_smul_comp_sum_smul, d.sum_smul_comp_sum_smul, d.eq_sum_smul_of_eigen hμ]
    exact Finset.sum_congr rfl fun a _ => by rw [hc4 a]

variable [Finite (SimpleClass D)]

/-- **The density of a positive functional.**  A hermitian functional `φ` on the endomorphisms of
`Y` that is positive on `u† ∘ u` for every `u ≠ 0` out of a simple object is the trace against a
positive endomorphism. -/
theorem exists_density {Y : D} (φ : (Y ⟶ Y) →ₗ[ℂ] ℂ)
    (hφ : ∀ f, φ (dagger f) = starRingEnd ℂ (φ f))
    (hpos : ∀ (S : D) [Simple S] (u : S ⟶ Y), u ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (dagger u ≫ u) = r) :
    ∃ a : Y ⟶ Y, dagger a = a ∧ (∀ (S : D) [Simple S] (w : S ⟶ Y), w ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ w ≫ a ≫ dagger w = (r : ℂ) • 𝟙 S) ∧
      ∀ f, φ f = wTrace (fun _ => 1) Y (f ≫ a) := by
  have hfin : Module.Finite ℂ (Y ⟶ Y) := IsLocallyFinite.finite_hom (k := ℂ) Y Y
  let τ : (Y ⟶ Y) →ₗ[ℂ] ℂ := wTrace (fun _ => 1) Y
  have hτ : ∀ f g : Y ⟶ Y, τ (f ≫ g) = τ (g ≫ f) := fun f g => wTrace_comp_comm _ f g
  have hτ0 : ∀ f : Y ⟶ Y, τ (f ≫ dagger f) = 0 → f = 0 := fun f h =>
    (wTrace_comp_dagger_eq_zero_iff (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => zero_lt_one)
      f).1 h
  have hτd : ∀ f : Y ⟶ Y, τ (dagger f) = starRingEnd ℂ (τ f) := fun f => wTrace_star _ Y f
  let Φ : (Y ⟶ Y) →ₗ[ℂ] Module.Dual ℂ (Y ⟶ Y) := LinearMap.mk₂ ℂ (fun a f => τ (f ≫ a))
    (fun a a' f => by rw [Preadditive.comp_add, map_add])
    (fun r a f => by rw [Linear.comp_smul, map_smul])
    (fun a f f' => by rw [Preadditive.add_comp, map_add])
    (fun r a f => by rw [Linear.smul_comp, map_smul])
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun a ha => by
    have h : Φ a (dagger a) = 0 := by rw [ha, LinearMap.zero_apply]
    exact hτ0 a ((hτ _ _).trans h)
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℂ)).symm).1 hinj
  obtain ⟨a, ha⟩ := hsurj φ
  have ha' : ∀ f, φ f = τ (f ≫ a) := fun f => (LinearMap.congr_fun ha f).symm
  refine ⟨a, hinj (LinearMap.ext fun f => ?_), fun S _ w hw => ?_, ha'⟩
  · have h := hφ (dagger f)
    rw [dagger_dagger, ha', ha', ← hτd, dagger_comp, dagger_dagger] at h
    exact (hτ _ _).trans h.symm
  · obtain ⟨r, hr, hr'⟩ := hpos S w hw
    refine ⟨r, hr, ?_⟩
    have h := (hτ (dagger w ≫ w) a).symm
    rw [← ha', hr'] at h
    have h2 : wTrace (fun _ => 1) S (w ≫ a ≫ dagger w) = r := by
      rw [← h]
      refine (wTrace_comp_comm _ w (a ≫ dagger w)).trans ?_
      rw [Category.assoc]
    rw [wTrace_of_simple, Complex.ofReal_one, one_mul] at h2
    rw [← h2]
    exact (endScalar_smul_id_eq (bijective_algebraMap_end_of_simple' S) _).symm

/-- **Two positive functionals differ by an automorphism.**  If `φ` and `ψ` are hermitian
functionals on the endomorphisms of `Y`, positive on `u† ∘ u` for every `u ≠ 0` out of a simple
object, some automorphism `g` of `Y` has `φ (g ≫ f ≫ g†) = ψ ((g⁻¹)† ≫ f ≫ g⁻¹)` for all `f`. -/
theorem exists_iso_balancing {Y : D} (φ ψ : (Y ⟶ Y) →ₗ[ℂ] ℂ)
    (hφ : ∀ f, φ (dagger f) = starRingEnd ℂ (φ f))
    (hφ₀ : ∀ (S : D) [Simple S] (u : S ⟶ Y), u ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (dagger u ≫ u) = r)
    (hψ : ∀ f, ψ (dagger f) = starRingEnd ℂ (ψ f))
    (hψ₀ : ∀ (S : D) [Simple S] (u : S ⟶ Y), u ≠ 0 → ∃ r : ℝ, 0 < r ∧ ψ (dagger u ≫ u) = r) :
    ∃ g : Y ≅ Y, ∀ f, φ (g.hom ≫ f ≫ dagger g.hom) = ψ (dagger g.inv ≫ f ≫ g.inv) := by
  obtain ⟨a, ha, ha₀, haφ⟩ := exists_density φ hφ hφ₀
  obtain ⟨b, hb, hb₀, hbψ⟩ := exists_density ψ hψ hψ₀
  obtain ⟨q, hq, hqa⟩ := exists_iso_pow_four_eq a ha ha₀
  -- the square root `r` of `a`
  let r : Y ≅ Y := q ≪≫ q
  have hr : dagger r.hom = r.hom := by
    rw [Iso.trans_hom, dagger_comp, hq]
  have hra : r.hom ≫ r.hom = a := hqa
  obtain ⟨t, ht, htk⟩ := exists_iso_pow_four_eq (r.hom ≫ b ≫ r.hom)
    (by rw [dagger_comp, dagger_comp, hr, hb, Category.assoc]) fun S _ w hw => by
      obtain ⟨x, hx, hx'⟩ := hb₀ S (w ≫ r.hom) fun h => hw (by
        rw [← Category.comp_id w, ← r.hom_inv_id, ← Category.assoc, h, Limits.zero_comp])
      refine ⟨x, hx, hx' ▸ ?_⟩
      rw [dagger_comp, hr]
      simp only [Category.assoc]
  have hri : dagger r.inv = r.inv := by
    have h : dagger r.inv ≫ r.hom = 𝟙 Y := by
      conv_lhs => rw [← hr]
      rw [← dagger_comp, r.hom_inv_id, dagger_id]
    rw [← Category.comp_id (dagger r.inv), ← r.hom_inv_id, ← Category.assoc, h, Category.id_comp]
  let g : Y ≅ Y := r.symm ≪≫ t
  have hg : dagger g.hom = t.hom ≫ r.inv := by
    rw [Iso.trans_hom, dagger_comp, ht, Iso.symm_hom, hri]
  -- the density of the left side is that of the right side
  have key : dagger g.hom ≫ a ≫ g.hom = g.inv ≫ b ≫ dagger g.inv := by
    have h1 : g.hom ≫ dagger g.hom ≫ a ≫ g.hom ≫ dagger g.hom = b := by
      rw [hg, ← hra]
      change (r.inv ≫ t.hom) ≫ (t.hom ≫ r.inv) ≫ (r.hom ≫ r.hom) ≫ (r.inv ≫ t.hom) ≫ t.hom ≫ r.inv
        = b
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      have h2 := htk
      simp only [Category.assoc] at h2
      rw [reassoc_of% h2, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    have h3 : dagger g.hom ≫ dagger g.inv = 𝟙 Y := by
      rw [← dagger_comp, g.inv_hom_id, dagger_id]
    rw [← h1]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, h3, Category.comp_id]
  refine ⟨g, fun f => ?_⟩
  have hτ : ∀ x y : Y ⟶ Y, wTrace (fun _ => 1) Y (x ≫ y) = wTrace (fun _ => 1) Y (y ≫ x) :=
    fun x y => wTrace_comp_comm _ x y
  calc φ (g.hom ≫ f ≫ dagger g.hom)
      = wTrace (fun _ => 1) Y (f ≫ dagger g.hom ≫ a ≫ g.hom) := by
        rw [haφ, Category.assoc, hτ]
        simp only [Category.assoc]
    _ = wTrace (fun _ => 1) Y (f ≫ g.inv ≫ b ≫ dagger g.inv) := by rw [key]
    _ = ψ (dagger g.inv ≫ f ≫ g.inv) := by
        rw [hbψ, Category.assoc, hτ (dagger g.inv)]
        simp only [Category.assoc]

end TensorCat
