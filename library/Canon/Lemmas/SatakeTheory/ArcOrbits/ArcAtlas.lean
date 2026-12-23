import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TriangularAtlas
import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcLoops

/-!
# Arcs at a point are an atlas

If the root lines of a torus bundle have no first cohomology, jets of functions at a point span the
first cohomology of the lines of its modification by a cocharacter at this point. So arcs in the
unipotent radical are an atlas of the double cosets.

## Main result

* `HopfAlgebra.BorelTorus.isAtlas_arcs`
-/

noncomputable section

universe u

open TensorProduct PositiveGradedBialgebra BunUnipotent
open Multiplicative (ofAdd)

namespace HopfAlgebra.BorelTorus

/-- The jets of functions at a point with the coordinate `s`. -/
private theorem exists_eq_sum_add {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {s : A}
    (hs : ∀ r : A, ∃ c : k, s ∣ r - algebraMap k A c) (n : ℕ) (y : A) :
    ∃ (c : Fin n → k) (z : A), y = ∑ j, c j • s ^ j.1 + s ^ n * z := by
  induction n with
  | zero => exact ⟨0, y, by simp⟩
  | succ n ih =>
    obtain ⟨c, z, rfl⟩ := ih
    obtain ⟨a, b, hb⟩ := hs z
    refine ⟨Fin.snoc c a, b, ?_⟩
    rw [Fin.sum_univ_castSucc, eq_add_of_sub_eq hb]
    simp [Algebra.smul_def]
    ring

/-- A function is determined by its jet and the quotient. -/
private theorem eq_zero_of_sum_add {k A : Type*} [Field k] [CommRing A] [Algebra k A] {s : A}
    (hs₀ : ¬ IsUnit s) (hs₁ : Function.Injective fun y : A ↦ s * y) {n : ℕ} {c : Fin n → k} {z : A}
    (h : ∑ j, c j • s ^ j.1 + s ^ n * z = 0) : c = 0 ∧ z = 0 := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _, by simpa using h⟩
  | succ n ih =>
    have h₁ : c 0 • 1 + s * (∑ j : Fin n, c j.succ • s ^ j.1 + s ^ n * z) = 0 := by
      rw [← h, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      simp [pow_succ', mul_assoc, add_assoc]
    have h₂ : c 0 = 0 := by
      by_contra h₂
      refine hs₀ (isUnit_of_mul_isUnit_left (y := ∑ j : Fin n, c j.succ • s ^ j.1 + s ^ n * z) ?_)
      rw [eq_neg_of_add_eq_zero_right h₁, ← Algebra.algebraMap_eq_smul_one]
      exact ((isUnit_iff_ne_zero.2 h₂).map (algebraMap k A)).neg
    rw [h₂, zero_smul, zero_add] at h₁
    obtain ⟨h₃, h₄⟩ := ih (hs₁ (h₁.trans (mul_zero s).symm))
    exact ⟨funext (Fin.cases h₂ (congrFun h₃)), h₄⟩

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X]
  (P : BorelTorus k H X) [P.radical.IsHopfIdeal k] {deg : X →+ ℤ} {I : Type u} [Fintype I]
  [DecidableEq I] (G : Generators (k := k) P.radicalGrading I)
  (hA : IsPositiveGrading deg P.radicalGrading) {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R)
  (a₁ : R₁ ⟶ R)

omit [IsAlgClosed k] [CharZero k] in
/-- The lines of a transition and of its change at a point with the coordinate `s`. -/
private theorem finrank_lineDifference {t₁ t : R} {s : R₁} {l : ℕ}
    [FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ t))]
    (hs : ∀ r : R₁, ∃ c : k, s ∣ r - algebraMap k R₁ c) (hs₀ : ¬ IsUnit s)
    (hs₁ : Function.Injective fun y : R₁ ↦ s * y) (ht : t = t₁ * a₁ s ^ l)
    (h₁ : Function.Surjective (lineDifference a₀ a₁ t₁)) :
    LinearMap.range (lineDifference a₀ a₁ t) ⊔
        Submodule.span k (Set.range fun j : Fin l ↦ t₁ * a₁ s ^ j.1) = ⊤ ∧
      Module.finrank k (LinearMap.ker (lineDifference a₀ a₁ t₁)) +
        Module.finrank k (R ⧸ LinearMap.range (lineDifference a₀ a₁ t)) =
          Module.finrank k (LinearMap.ker (lineDifference a₀ a₁ t)) + l := by
  have h (x : R₀) (z : R₁) (b : Fin l → k) :
      lineDifference a₀ a₁ t₁ (x, ∑ j, b j • s ^ j.1 + s ^ l * z) =
        lineDifference a₀ a₁ t (x, z) - ∑ j, b j • (t₁ * a₁ s ^ j.1) := by
    simp [lineDifference, ht, mul_add, Finset.mul_sum]
    abel
  have h₂ : LinearMap.range (lineDifference a₀ a₁ t) ⊔
      Submodule.span k (Set.range fun j : Fin l ↦ t₁ * a₁ s ^ j.1) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨⟨x₀, y⟩, rfl⟩ := h₁ x
    obtain ⟨b, z, rfl⟩ := exists_eq_sum_add hs l y
    rw [h]
    exact sub_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _)) (sum_mem fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)))
  refine ⟨h₂, ?_⟩
  obtain ⟨_, h₃⟩ := finrank_ker_coprod _ h₂
  let Φ : (R₀ × R₁) × (Fin l → k) →ₗ[k] R₀ × R₁ :=
    (LinearMap.id.prodMap (LinearMap.mulLeft k (s ^ l))).coprod
      (-(LinearMap.inr k R₀ R₁ ∘ₗ Fintype.linearCombination k fun j ↦ s ^ j.1))
  have hΦ (x) : Φ x = (x.1.1, ∑ j, (-x.2) j • s ^ j.1 + s ^ l * x.1.2) := by
    simp [Φ, Fintype.linearCombination_apply, add_comm]
  let e := LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun x hx ↦ by
    obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 ((hΦ x).symm.trans hx)
    obtain ⟨h₅, h₆⟩ := eq_zero_of_sum_add hs₀ hs₁ h₅
    exact Prod.ext (Prod.ext h₄ h₆) (neg_eq_zero.1 h₅), fun y ↦ by
    obtain ⟨b, z, hy⟩ := exists_eq_sum_add hs l y.2
    exact ⟨((y.1, z), -b), (hΦ _).trans (by simp [← hy])⟩⟩
  have h₄ : lineDifference a₀ a₁ t₁ ∘ₗ e.toLinearMap = (lineDifference a₀ a₁ t).coprod
      (Fintype.linearCombination k fun j : Fin l ↦ t₁ * a₁ s ^ j.1) := LinearMap.ext fun x ↦ by
    refine (congrArg _ (hΦ x)).trans ((h _ _ _).trans ?_)
    simp [Fintype.linearCombination_apply]
  rw [← h₃, ← h₄, LinearMap.ker_comp,
    ← (e.ofSubmodule' (LinearMap.ker (lineDifference a₀ a₁ t₁))).finrank_eq]

/-- **Arcs at a point are an atlas** of the double cosets of the unipotent radical for the
transition `t₁ s ^ l`, where `s` is a coordinate at a point of the second chart, if the lines of the
transition `t₁` have no cokernel. The coordinate of a generator of weight `α` is `t₁ α` times a
polynomial in `s` of degree less than `l α`, with the parameters as coefficients. The dimension of
the fibres is that of the sections of the lines of `t₁`. -/
theorem isAtlas_arcs {t₁ t : Multiplicative X →* R}
    [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ (t (ofAdd (G.degree i)))))]
    {s : R₁} (hs : ∀ r : R₁, ∃ c : k, s ∣ r - algebraMap k R₁ c) (hs₀ : ¬ IsUnit s)
    (hs₁ : Function.Injective fun y : R₁ ↦ s * y) {l : X →+ ℤ}
    (ht : ∀ i, t (ofAdd (G.degree i)) = t₁ (ofAdd (G.degree i)) * a₁ s ^ (l (G.degree i)).toNat)
    (h₁ : ∀ i, Function.Surjective (lineDifference a₀ a₁ (t₁ (ofAdd (G.degree i)))))
    {n : ℕ} (e : (Σ i, Fin (l (G.degree i)).toNat) ≃ Fin n) :
    (P.radicalCospan a₀ a₁ t).IsAtlas (fun A v ↦
      (G.pointsEquiv (R := R ⊗[k] A) hA).symm fun i ↦ ∑ j : Fin (l (G.degree i)).toNat,
        (t₁ (ofAdd (G.degree i)) * a₁ s ^ j.1) ⊗ₜ[k] v (e ⟨i, j⟩))
      (∑ i, Module.finrank k
        (LinearMap.ker (lineDifference a₀ a₁ (t₁ (ofAdd (G.degree i)))))) := by
  let c (x : Σ i, Fin (l (G.degree i)).toNat) : R := t₁ (ofAdd (G.degree x.1)) * a₁ s ^ x.2.1
  have h i := finrank_lineDifference a₀ a₁ hs hs₀ hs₁ (ht i) (h₁ i)
  have h₂ := P.exists_isAtlas_of_triangular G hA a₀ a₁ t (fun j ↦ (e.symm j).1)
    (fun j ↦ c (e.symm j)) (fun i ↦ ?_) (fun A v ↦ (G.pointsEquiv (R := R ⊗[k] A) hA).symm
      fun i ↦ ∑ j : Fin (l (G.degree i)).toNat, c ⟨i, j⟩ ⊗ₜ[k] v (e ⟨i, j⟩))
    (fun f v ↦ ?_) fun A v v' i _ ↦ ?_
  · obtain ⟨N, hN, h₂⟩ := h₂
    convert h₂
    have h₃ := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ (h i).2
    have h₄ := Fintype.card_congr e
    rw [Fintype.card_sigma, Fintype.card_fin] at h₄
    simp only [Finset.sum_add_distrib, Fintype.card_fin] at h₃ h₄
    omega
  · rw [eq_top_iff, ← (Submodule.map_mkQ_eq_top _ _).2 (h i).1, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨e ⟨i, j⟩, by simp⟩, by simp [c]⟩
  · refine G.ext_coord hA fun i ↦ (G.coord_pointsMap _ _ _).trans ?_
    rw [G.coord_pointsEquiv_symm, G.coord_pointsEquiv_symm]
    exact map_sum _ _ _
  · rw [G.coord_pointsEquiv_symm, G.coord_pointsEquiv_symm, ← Finset.sum_sub_distrib,
      Finset.sum_filter, ← e.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single i]
    · simp only [e.symm_apply_apply, if_true, tmul_sub]
    · intro j hj
      simp [hj]

end HopfAlgebra.BorelTorus
