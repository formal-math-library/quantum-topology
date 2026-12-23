import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Dimension
import Canon.Lemmas.MainEquivalence.Chart.AdaptedBasis
import Canon.Lemmas.MainEquivalence.Chart.TwistedGrading

/-!
# Deformations adapted to infinitesimal automorphisms

Let the multiplicative group act with even weights on a bundle on a curve, and let a linear form of
weight two on its first order deformations be given. If no infinitesimal automorphism of positive
weight is orthogonal to all deformations, for the value of the form on commutators, then there are
homogeneous bases of these automorphisms and of the deformations of weights other than zero such
that the former are dual to a part of the latter. Deformations of positive weight may be given.

## Main results

* `SatakeTheory.CoarseFunctor.fg_map_verticalDerivations`: deformations are finite-dimensional.
* `SatakeTheory.CoarseFunctor.IsFamilyGrading.exists_adapted_derivations`
-/

noncomputable section

open Module
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

/-- The values of a linear form on the commutators with an element. -/
def commutatorForm {k A : Type*} [Field k] [Ring A] [Algebra k A] (f : Dual k A) :
    A →ₗ[k] Dual k A :=
  ((LinearMap.mul k A).flip - LinearMap.mul k A).compr₂ f

theorem commutatorForm_apply {k A : Type*} [Field k] [Ring A] [Algebra k A] (f : Dual k A)
    (h θ : A) : commutatorForm f h θ = f ⁅θ, h⁆ := rfl

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} {F : TwoChartTorsor H C k}

variable (F) in
/-- **First order deformations** of a bundle form a finite-dimensional space. -/
theorem fg_map_verticalDerivations :
    ((verticalDerivations F.P).map (extensions F.ι₀ ⊔ extensions F.ι₁).mkQ).FG := by
  obtain ⟨r, b, d, hd, hc⟩ := exists_adjointMatrix k H
  have := F.finite_quotient_cech hc 0
  let g := (extensions F.ι₀ ⊔ extensions F.ι₁).mkQ ∘ₗ (verticalDerivations F.P).subtype ∘ₗ
    (adjointDerivation F.P hd).toLinearMap
  have hg : LinearMap.range (F.cech _ 0) ≤ LinearMap.ker g := by
    rintro _ ⟨w, rfl⟩
    have h : (adjointDerivation F.P hd (F.cech _ 0 w)).1 =
        (adjointDerivation F.P hd (F.ι₀.mapRows w.1)).1 -
          (adjointDerivation F.P hd (F.ι₁.mapRows w.2)).1 := by
      simp [TwoChartTorsor.cech]
    refine (Submodule.Quotient.mk_eq_zero _).2 ((congrArg (· ∈ extensions F.ι₀ ⊔ extensions F.ι₁)
      h).mpr (sub_mem (Submodule.mem_sup_left ⟨(adjointDerivation F.P hd _).2, _,
        (adjointDerivation F.P₀ hd w.1).2, fun a ↦ (apply_adjointDerivation hd F.ι₀ w.1 a).symm⟩)
      (Submodule.mem_sup_right ⟨(adjointDerivation F.P hd _).2, _,
        (adjointDerivation F.P₁ hd w.2).2, fun a ↦ (apply_adjointDerivation hd F.ι₁ w.2 a).symm⟩)))
  have h : (verticalDerivations F.P).map (extensions F.ι₀ ⊔ extensions F.ι₁).mkQ =
      LinearMap.range ((LinearMap.range (F.cech _ 0)).liftQ g hg) := by
    rw [Submodule.range_liftQ]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨η, hη, rfl⟩
      obtain ⟨v, hv⟩ := (adjointDerivation F.P hd).surjective ⟨η, hη⟩
      exact ⟨v, congrArg (fun η ↦ (extensions F.ι₀ ⊔ extensions F.ι₁).mkQ η.1) hv⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, (adjointDerivation F.P hd v).2, rfl⟩
  rw [h]
  exact Module.Finite.iff_fg.1 inferInstance

omit [Algebra.FiniteType k H] in
/-- Commutators with infinitesimal automorphisms of the bundle act on its deformations. -/
theorem sup_le_ker_commutatorForm {f : Dual k (Module.End k F.P)}
    (hf : extensions F.ι₀ ⊔ extensions F.ι₁ ≤ LinearMap.ker f) {h : Module.End k F.P}
    (h₀ : h ∈ extensions F.ι₀) (h₁ : h ∈ extensions F.ι₁) :
    extensions F.ι₀ ⊔ extensions F.ι₁ ≤ LinearMap.ker (commutatorForm f h) :=
  sup_le (fun _ hθ ↦ hf (Submodule.mem_sup_left (commutator_mem_extensions hθ h₀)))
    fun _ hθ ↦ hf (Submodule.mem_sup_right (commutator_mem_extensions hθ h₁))

omit [Algebra.FiniteType k H] in
/-- A form of weight `2` on commutators with derivations of weight `l` has weight `2 - l`. -/
theorem weightDerivations_le_ker_commutatorForm {e : Module.End k F.P}
    {f : Dual k (Module.End k F.P)} (hf : ∀ m ≠ 2, weightDerivations F.P e m ≤ LinearMap.ker f)
    {h : Module.End k F.P} {l m : ℤ} (hh : h ∈ weightDerivations F.P e l) (hm : m + l ≠ 2) :
    weightDerivations F.P e m ≤ LinearMap.ker (commutatorForm f h) := fun _ hθ ↦
  hf (m + l) hm (commutator_mem_weightDerivations hθ hh)

variable [CharZero k] {e₀ : Module.End k F.P₀} {e₁ : Module.End k F.P₁} {e : Module.End k F.P}

/-- Infinitesimal automorphisms of positive weight are sums of homogeneous ones. -/
theorem IsFamilyGrading.mem_span_weightDerivations (he : IsFamilyGrading F e₀ e₁ e)
    {h : Module.End k F.P} (h₀ : h ∈ extensions F.ι₀) (h₁ : h ∈ extensions F.ι₁)
    (hr : h ∈ e.raising 1) : h ∈ Submodule.span k {x | x ∈ extensions F.ι₀ ∧ x ∈ extensions F.ι₁ ∧
      ∃ m : ℤ, 0 < m ∧ x ∈ weightDerivations F.P e m} := by
  have h₂ := Module.End.mem_iSup_eigenspace_inf (N := extensions F.ι₀ ⊓ extensions F.ι₁)
    (fun x hx ↦ ⟨commutator_mem_extensions he.mem_extensions₀ hx.1,
      commutator_mem_extensions he.mem_extensions₁ hx.2⟩)
    (Int.cast_injective.comp Subtype.val_injective) ⟨h₀, h₁⟩
    (Module.End.mem_eigenspaceGE_of_mem_raising he.isGrading.iSup_eigenspace
      (he.isGrading.verticalDerivations_le h₀.1) hr)
  refine (show _ ≤ Submodule.span k _ from iSup_le fun m x hx ↦ ?_) h₂
  exact Submodule.subset_span
    ⟨hx.2.1, hx.2.2, m, m.2, mem_weightDerivations.2 ⟨hx.2.1.1, hx.1⟩⟩

/-- **Deformations adapted to infinitesimal automorphisms.** -/
theorem IsFamilyGrading.exists_adapted_derivations (he : IsFamilyGrading F e₀ e₁ e)
    (heven : ∀ m, ¬ Even m → weightDerivations F.P e m = ⊥) {f : Dual k (Module.End k F.P)}
    (hf : extensions F.ι₀ ⊔ extensions F.ι₁ ≤ LinearMap.ker f)
    (hf₂ : ∀ m ≠ 2, weightDerivations F.P e m ≤ LinearMap.ker f)
    (hreg : ∀ h ∈ extensions F.ι₀, h ∈ extensions F.ι₁ → h ∈ e.raising 1 →
      (∀ θ ∈ verticalDerivations F.P, f ⁅θ, h⁆ = 0) → h = 0)
    {q : ℕ} {θ : Fin q → Module.End k F.P} {c : Fin q → ℤ} (hc : ∀ i, 0 < c i)
    (hθ : ∀ i, θ i ∈ weightDerivations F.P e (2 * c i))
    (hθi : LinearIndependent k fun i ↦ (extensions F.ι₀ ⊔ extensions F.ι₁).mkQ (θ i)) :
    ∃ (r n : ℕ) (h : Fin r → Module.End k F.P) (a : Fin r → ℤ) (η : Fin (q + n) → Module.End k F.P)
      (w : Fin (q + n) → ℤ) (σ : {j // a j ≠ 0} ↪ Fin (q + n)),
      (∀ j, a j ≤ 0 ∧ h j ∈ extensions F.ι₀ ∧ h j ∈ extensions F.ι₁ ∧
        h j ∈ weightDerivations F.P e (2 * (1 - a j))) ∧
      (∀ x ∈ extensions F.ι₀, x ∈ extensions F.ι₁ → x ∈ e.raising 1 →
        x ∈ Submodule.span k (Set.range h)) ∧
      (LinearIndependent k fun j ↦ (commutatorForm f (h j)).domRestrict (verticalDerivations F.P)) ∧
      (∀ l, w l ≠ 0 ∧ η l ∈ weightDerivations F.P e (2 * w l)) ∧ (∀ j, w (σ j) = a j) ∧
      (∀ m ≠ 0, weightDerivations F.P e m ≤
        extensions F.ι₀ ⊔ extensions F.ι₁ ⊔ Submodule.span k (Set.range η)) ∧
      (LinearIndependent k fun l ↦ (extensions F.ι₀ ⊔ extensions F.ι₁).mkQ (η l)) ∧
      (∀ j, f ⁅η (σ j), h j⁆ = 1) ∧
      (∀ j l, (∀ hj : a j ≠ 0, σ ⟨j, hj⟩ ≠ l) → f ⁅η l, h j⁆ = 0) ∧
      ∀ i, η (i.castAdd n) = θ i ∧ w (i.castAdd n) = c i := by
  let S := {x | x ∈ extensions F.ι₀ ∧ x ∈ extensions F.ι₁ ∧
    ∃ m : ℤ, 0 < m ∧ x ∈ weightDerivations F.P e m}
  have hS (x) (hx : x ∈ Submodule.span k S) : x ∈ extensions F.ι₀ ∧ x ∈ extensions F.ι₁ ∧
      x ∈ e.raising 1 := by
    have : Submodule.span k S ≤ extensions F.ι₀ ⊓ extensions F.ι₁ ⊓ e.raising 1 :=
      Submodule.span_le.2 fun x hx ↦ by
        obtain ⟨h₀, h₁, m, hm, h⟩ := hx
        exact ⟨⟨h₀, h₁⟩, Module.End.raising_anti hm (mem_raising_of_mem_weightDerivations h)⟩
    exact ⟨(this hx).1.1, (this hx).1.2, (this hx).2⟩
  obtain ⟨b, hbS, hb, hbi⟩ := exists_linearIndependent k S
  have hE : ⨆ m : ℤ, weightDerivations F.P e (2 * m) = verticalDerivations F.P := by
    rw [← he.isGrading.iSup_weightDerivations]
    refine le_antisymm (iSup_le fun m ↦ le_iSup (weightDerivations F.P e) _) (iSup_le fun m ↦ ?_)
    by_cases hm : Even m
    · obtain ⟨n, rfl⟩ := hm
      exact le_iSup_of_le n (by rw [two_mul])
    · rw [heven m hm]
      exact bot_le
  have hind : LinearIndependent k fun x : b ↦
      (commutatorForm f x).domRestrict (verticalDerivations F.P) := by
    refine hbi.map_injOn (LinearMap.domRestrict' (verticalDerivations F.P) ∘ₗ commutatorForm f) ?_
    rw [Subtype.range_coe, hb]
    refine LinearMap.injOn_of_disjoint_ker le_rfl (Submodule.disjoint_def.2 fun x hx hx' ↦ ?_)
    obtain ⟨h₀, h₁, h₂⟩ := hS x hx
    exact hreg x h₀ h₁ h₂ fun θ hθ ↦ LinearMap.congr_fun hx' ⟨θ, hθ⟩
  have hB (x : b) := sup_le_ker_commutatorForm hf (hbS x.2).1 (hbS x.2).2.1
  have := Submodule.finite_of_linearIndependent_domRestrict (fg_map_verticalDerivations F) hind hB
  let i : b ≃ Fin _ := Finite.equivFin b
  choose g hg hgw using fun x : b ↦ (hbS x.2).2.2
  have hg' (x : b) : ∃ a : ℤ, a ≤ 0 ∧ g x = 2 * (1 - a) := by
    have h : Even (g x) := by
      by_contra h
      have h₁ : x.1 = 0 := by
        have := hgw x
        rwa [heven _ h] at this
      exact hbi.ne_zero x h₁
    obtain ⟨m, hm⟩ := h
    exact ⟨1 - m, by have := hg x; omega, by omega⟩
  choose a ha hga using hg'
  have hgw' (x : b) : x.1 ∈ weightDerivations F.P e (2 * (1 - a x)) := hga x ▸ hgw x
  obtain ⟨n, η, w, σ, hw, hη, hσ, hspan, hind', hση, h⟩ := Submodule.exists_adapted_basis
    (E := fun m ↦ weightDerivations F.P e (2 * m)) (hE.symm ▸ fg_map_verticalDerivations F)
    (s := fun j ↦ commutatorForm f (i.symm j)) (a := fun j ↦ a (i.symm j)) (by
      rw [hE]
      exact hind.comp i.symm i.symm.injective) (fun j ↦ hB _) (fun j m hm ↦
        weightDerivations_le_ker_commutatorForm hf₂ (hgw' _) (by omega)) hθ (fun i ↦ (hc i).ne')
          (fun i j ↦ ((ha _).trans_lt (hc i)).ne') hθi
  refine ⟨_, n, fun j ↦ i.symm j, fun j ↦ a (i.symm j), η, w, σ,
    fun j ↦ ⟨ha _, (hbS (Subtype.prop _)).1, (hbS (Subtype.prop _)).2.1, hgw' _⟩,
    fun x h₀ h₁ hx ↦ ?_, hind.comp i.symm i.symm.injective, fun l ↦ ⟨hw l, hη l⟩, hσ,
    fun m hm ↦ ?_, hind', hση, h⟩
  · have h₂ := he.mem_span_weightDerivations h₀ h₁ hx
    rw [← hb] at h₂
    refine Submodule.span_mono (fun y hy ↦ ?_) h₂
    exact ⟨i ⟨y, hy⟩, congrArg Subtype.val (i.symm_apply_apply _)⟩
  · by_cases h : Even m
    · obtain ⟨l, rfl⟩ := h
      rw [← two_mul]
      exact hspan l (by omega)
    · rw [heven m h]
      exact bot_le

end SatakeTheory.CoarseFunctor
