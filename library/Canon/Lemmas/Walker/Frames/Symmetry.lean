/-
The correction term changes sign when the two handlebodies are exchanged, and when the surface is
reversed.
-/
import Canon.Lemmas.Casson.Sign.ReversedSurface
import Canon.Lemmas.Walker.Frames.Form
import Canon.Lemmas.Walker.Frames.Inverse
import Canon.Lemmas.Walker.Marking.FormInvariance
import Canon.Lemmas.Walker.Turning.Shift

/-!
# Exchange of the handlebodies and reversal of the surface

A Heegaard splitting of an oriented manifold `M` is one of `M` with the opposite orientation, too,
for the surface with the opposite orientation, and the correction terms change sign.  They also
change sign when the two handlebodies are exchanged and the surface keeps its orientation.

## Main results

* `ComparisonTheorems.Walker.IsCorrectionTerm.rev`: the surface with the opposite orientation.
* `ComparisonTheorems.Walker.IsCorrectionTerm.exchange`: the exchange of the two handlebodies.
-/

open Matrix Set unitInterval
open scoped ComplexConjugate Real

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F} {χ : F →* Circle}
  {e : Fin g ⊕ Fin g → F → ℂ}

/-- The frame in which the negative vectors of `e` are combined by the matrix `V`. -/
def combine (e : Fin g ⊕ Fin g → F → ℂ) (V : unitaryGroup (Fin g) ℂ) : Fin g ⊕ Fin g → F → ℂ :=
  Sum.elim (fun k => e (Sum.inl k)) fun k => ∑ l, V.1 l k • e (Sum.inr l)

/-- Combinations of crossed homomorphisms are crossed homomorphisms. -/
theorem IsCrossed.sum {ι : Type*} [Fintype ι] {z : ι → F → ℂ} (hz : ∀ i, IsCrossed χ (z i))
    (x : ι → ℂ) : IsCrossed χ (∑ i, x i • z i) := fun γ δ => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hz _ γ δ, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A unitary frame stays one when its negative vectors are combined by a unitary matrix. -/
theorem IsUnitaryFrame.combine (he : IsUnitaryFrame a b χ e) (V : unitaryGroup (Fin g) ℂ) :
    IsUnitaryFrame a b χ (combine e V) := by
  refine ⟨?_, ?_⟩
  · rintro (k | k)
    · exact he.1 _
    · exact IsCrossed.sum (fun l => he.1 (Sum.inr l)) fun l => V.1 l k
  · have h := fun k l => congrFun (congrFun he.2 k) l
    simp only [of_apply] at h
    have hV := mem_unitaryGroup_iff'.1 V.2
    ext k l
    rw [of_apply]
    rcases k with k | k <;> rcases l with l | l
    · exact h _ _
    · change hermitianMap a b χ (∑ m, V.1 m l • e (Sum.inr m)) (e (Sum.inl k)) = 0
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply]
      change _ • hermitianForm a b χ (e (Sum.inl k)) (e (Sum.inr m)) = 0
      rw [h]
      simp
    · change hermitianMap a b χ (e (Sum.inl l)) (∑ m, V.1 m k • e (Sum.inr m)) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [LinearMap.map_smul]
      change _ • hermitianForm a b χ (e (Sum.inr m)) (e (Sum.inl l)) = 0
      rw [h]
      simp
    · change hermitianMap a b χ (∑ m, V.1 m l • e (Sum.inr m)) (∑ m, V.1 m k • e (Sum.inr m)) =
        (-1 : Matrix (Fin g) (Fin g) ℂ) k l
      have h' : ∀ m n, hermitianMap a b χ (e (Sum.inr m)) (e (Sum.inr n)) =
          if n = m then -1 else 0 := fun m n => by
        change hermitianForm a b χ (e (Sum.inr n)) (e (Sum.inr m)) = _
        rw [h]
        by_cases hnm : n = m <;> simp [hnm]
      simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, h']
      have := congrFun (congrFun hV l) k
      rw [mul_apply] at this
      simp only [star_eq_conjTranspose, conjTranspose_apply] at this
      simp only [RingHom.id_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Matrix.neg_apply, ← isSymm_one.apply k l, ← this, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [smul_eq_mul, RCLike.star_def]
      ring

omit [Group F] in
/-- In the combined frame, the graph of `U` is that of `V⁻¹ U`. -/
theorem IsGraph.combine {U : unitaryGroup (Fin g) ℂ} {L : Set (F → ℂ)} (h : IsGraph e U L)
    (V : unitaryGroup (Fin g) ℂ) : IsGraph (combine e V) (V⁻¹ * U) L := by
  rw [IsGraph, h]
  refine congrArg range (funext fun y => ?_)
  have hV : V.1 *ᵥ ((V⁻¹ * U).1 *ᵥ y) = U.1 *ᵥ y := by
    rw [mulVec_mulVec]
    exact congrArg (fun W : unitaryGroup (Fin g) ℂ => W.1 *ᵥ y) (mul_inv_cancel_left V U)
  rw [← hV, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  generalize (V⁻¹ * U).1 *ᵥ y = x
  simp only [ComparisonTheorems.Walker.combine, Sum.elim_inr, mulVec, dotProduct, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

/-- The determinants of a unitary matrix and of its inverse. -/
theorem det_mul_det_inv (U : unitaryGroup (Fin g) ℂ) : U.1.det * U⁻¹.1.det = 1 := by
  rw [← det_mul]
  exact (congrArg (fun W : unitaryGroup (Fin g) ℂ => W.1.det) (mul_inv_cancel U)).trans det_one

/-- A continuous family of unitary matrices has determinants with a continuous logarithm. -/
theorem exists_log_det (U : C(I, unitaryGroup (Fin g) ℂ)) :
    ∃ φ : C(I, ℝ), ∀ s, (U s).1.det = Circle.exp (2 * π * φ s) := by
  let d : C(I, Circle) := ⟨fun s => unitaryDet (U s), continuous_unitaryDet.comp U.continuous⟩
  obtain ⟨r, hr⟩ := Circle.exp_surjective (d 0)
  obtain ⟨φ, hφ⟩ : ∃ φ : C(I, ℝ), ∀ s, Circle.exp (φ s) = d s :=
    ⟨_, congrFun (Circle.isCoveringMap_exp.liftPath_lifts d r hr.symm)⟩
  refine ⟨⟨fun s => φ s / (2 * π), by fun_prop⟩, fun s => ?_⟩
  have h : 2 * π * (φ s / (2 * π)) = φ s := mul_div_cancel₀ _ (by positivity)
  exact congrArg Subtype.val ((hφ s).symm.trans (congrArg Circle.exp h.symm))

/-- **Exchange of the handlebodies.**  The relative first Chern number changes sign when two sets
that do not move are exchanged. -/
theorem IsChernNumber.exchange {Q₁ Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {v₁ v₂ : Additive F →+ ℝ} {N : ℤ} (h : IsChernNumber a b (fun _ => Q₁) Q₂ v₁ v₂ N) :
    IsChernNumber a b (fun _ => Q₂) Q₁ (-v₂) (-v₁) (-N) := by
  obtain ⟨e, U₀, U₁, θ, he, hQ₂, hQ₁, ⟨i₁, i₂, i₃, i₄⟩, hθ, hN⟩ := h
  have hχ (s t : I) : character ((s : ℝ) • -v₂ - (t : ℝ) • -v₁) =
      character ((t : ℝ) • v₁ - (s : ℝ) • v₂) := by
    rw [smul_neg, smul_neg, neg_sub_neg]
  obtain ⟨φ, hφ⟩ := exists_log_det U₁
  obtain ⟨P⟩ : Joined (U₁ 0)⁻¹ (U₀ 0)⁻¹ := (joined_one_unitary _).symm.trans (joined_one_unitary _)
  let V : I → I → unitaryGroup (Fin g) ℂ := fun s t => U₀ (s * σ t) * P t * U₁ (s * t)
  have hV : Continuous fun p : I × I => V p.1 p.2 := by fun_prop
  have hV0 : ∀ s, V s 0 = U₀ s := fun s => by simp [V]
  have hV1 : ∀ s, V s 1 = U₁ s := fun s => by simp [V]
  have hinv {U : unitaryGroup (Fin g) ℂ} (hU : U ^ 2 = 1) : U⁻¹ ^ 2 = 1 := by
    rw [inv_pow, hU, inv_one]
  refine ⟨⟨fun p => combine (e (p.2, p.1)) (V p.2 p.1), ?_⟩,
    ⟨fun s => (V 0 s)⁻¹, by fun_prop⟩, ⟨fun s => (V 1 s)⁻¹, by fun_prop⟩,
    ⟨fun s => θ (σ s) + φ (σ s) + φ s - θ 0 - 2 * φ 0, by fun_prop⟩,
    fun s t => ?_, fun t => ?_, fun s => ?_, ?_, fun s => ?_, ?_⟩
  · refine continuous_pi fun k => continuous_pi fun γ => ?_
    rcases k with k | k
    · exact (continuous_apply γ).comp ((continuous_apply (Sum.inl k)).comp
        (e.continuous.comp continuous_swap))
    · simp only [combine, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine continuous_finsetSum _ fun l _ => Continuous.mul ?_ ?_
      · exact (continuous_subtype_val.comp (hV.comp continuous_swap)).matrix_elem l k
      · exact (continuous_apply γ).comp ((continuous_apply (Sum.inr l)).comp
          (e.continuous.comp continuous_swap))
  · beta_reduce
    rw [hχ]
    exact (he t s).combine _
  · beta_reduce
    rw [hχ, hχ]
    have h0 := (hQ₁ t).1.combine (V t 0)
    have h1 := (hQ₁ t).2.combine (V t 1)
    rw [hV0, inv_mul_cancel, ← hV0] at h0
    rw [hV1, inv_mul_cancel, ← hV1] at h1
    exact ⟨h0, h1⟩
  · beta_reduce
    rw [hχ, hχ]
    have h0 := (hQ₂ s).1.combine (V 0 s)
    have h1 := (hQ₂ s).2.combine (V 1 s)
    rw [mul_one] at h0 h1
    exact ⟨h0, h1⟩
  · simp only [ContinuousMap.coe_mk, hV0, hV1]
    exact ⟨hinv i₁, hinv i₃, hinv i₂, hinv i₄⟩
  · have h0 : (V 0 s).1.det = Circle.exp (2 * π * θ 0) * Circle.exp (2 * π * φ 0) * (P s).1.det *
        Circle.exp (2 * π * φ 0) := by
      simp only [V, zero_mul, Submonoid.coe_mul, det_mul, hθ, hφ]
    have h1 : (V 1 s).1.det = Circle.exp (2 * π * θ (σ s)) * Circle.exp (2 * π * φ (σ s)) *
        (P s).1.det * Circle.exp (2 * π * φ s) := by
      simp only [V, one_mul, Submonoid.coe_mul, det_mul, hθ, hφ]
    have h2 : (Circle.exp (2 * π * (θ (σ s) + φ (σ s) + φ s - θ 0 - 2 * φ 0)) : ℂ) *
        (Circle.exp (2 * π * θ 0) * Circle.exp (2 * π * φ 0) * Circle.exp (2 * π * φ 0)) =
        Circle.exp (2 * π * θ (σ s)) * Circle.exp (2 * π * φ (σ s)) * Circle.exp (2 * π * φ s) := by
      simp only [← Circle.coe_mul, ← Circle.exp_add]
      congr 2
      ring
    have h3 := det_mul_det_inv (V 0 s)
    have h4 := det_mul_det_inv (V 1 s)
    rw [h0] at h3
    rw [h1] at h4
    simp only [ContinuousMap.coe_mk]
    generalize (Circle.exp (2 * π * (θ (σ s) + φ (σ s) + φ s - θ 0 - 2 * φ 0)) : ℂ) = E at *
    linear_combination (-(V 0 s)⁻¹.1.det) * h4 + E * (V 1 s)⁻¹.1.det * h3 -
      (V 0 s)⁻¹.1.det * (V 1 s)⁻¹.1.det * (P s).1.det * h2
  · simp only [ContinuousMap.coe_mk, symm_one, symm_zero]
    push_cast
    rw [hN]
    ring

/-- **Exchange of the handlebodies.**  For two sets that do not move, the correction term changes
sign when they are exchanged. -/
theorem IsCorrectionTerm.exchange {c : FreeGroupBasis (Fin (2 * g)) F}
    {Q₁ Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {r : ℝ}
    (h₁ : ∀ k, ∀ ρ ∈ Q₁, SU2Rep.conj k ρ ∈ Q₁) (h₂ : ∀ k, ∀ ρ ∈ Q₂, SU2Rep.conj k ρ ∈ Q₂)
    (h : IsCorrectionTerm c (fun _ => Q₁) Q₂ χ r) :
    IsCorrectionTerm c (fun _ => Q₂) Q₁ χ (-r) := by
  obtain ⟨v₁, v₂, N, hv₁, rfl, hv₂, hχ, hN, rfl⟩ := h
  rw [← inv_inv (character v₁)]
  refine IsCorrectionTerm.inv (fun _ => h₂) h₁ ⟨-v₂, -v₁, -N, fun s => ?_, ?_, fun t => ?_,
    character_neg_log v₁, hN.exchange, ?_⟩
  · simpa only [smul_neg, neg_smul] using hv₂ (-s)
  · rw [character_neg_log, hχ]
  · simpa only [smul_neg, neg_smul] using hv₁ (-t)
  · have h (a b : Fin g → F) (w w' : Additive F →+ ℝ) :
        intersectionForm a b (-w') (-w) = -intersectionForm a b w w' := by
      simp only [intersectionForm, AddMonoidHom.neg_apply, neg_mul_neg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    push_cast
    ring

section Reversed

open SU2Rep

/-- The Fox sum of a 2-cocycle for the pairs in the reverse order, each pair exchanged. -/
theorem foxSum_rev (a b : Fin g → F) (f : TwoCocycle F) :
    foxSum (b ∘ Fin.rev) (a ∘ Fin.rev) f.toFun = f.toFun 1 1 - foxSum a b f.toFun -
      f.toFun (commutatorProd a b g) (commutatorProd a b g)⁻¹ := by
  have h := congrArg TwoCocycle.Ext.val ((f.commutatorProd_lift_self (b ∘ Fin.rev)
    (a ∘ Fin.rev)).symm.trans (commutatorProd_rev (fun i => (⟨0, a i⟩ : f.Ext)) fun i => ⟨0, b i⟩))
  rw [f.commutatorProd_lift_self, TwoCocycle.Ext.inv_val] at h
  linarith

/-- The form of the cup product for the surface with the opposite orientation. -/
theorem cupForm_rev {z w : F → ℂ} (hz : IsCrossed χ z) (hw : IsCrossed χ w) :
    cupForm (b ∘ Fin.rev) (a ∘ Fin.rev) χ z w = conj (cupForm a b χ w z) := by
  have key : ∀ L : ℂ →ₗ[ℝ] ℝ, L (cupForm (b ∘ Fin.rev) (a ∘ Fin.rev) χ z w) =
      L (cup χ z w 1 1 - cupForm a b χ z w -
        cup χ z w (commutatorProd a b g) (commutatorProd a b g)⁻¹) := fun L => by
    have hL : ∀ p q : Fin g → F, L (cupForm p q χ z w) = foxSum p q fun x y => L (cup χ z w x y) :=
      fun p q => by
        simp only [cupForm, map_sum, map_sub, map_add]
        rfl
    rw [hL, map_sub, map_sub, hL]
    exact foxSum_rev a b ⟨fun x y => L (cup χ z w x y), fun x y t => by
      rw [← map_add, ← map_add, cup_add_cup hz hw]⟩
  have h0 : cupForm (b ∘ Fin.rev) (a ∘ Fin.rev) χ z w = cup χ z w 1 1 - cupForm a b χ z w -
      cup χ z w (commutatorProd a b g) (commutatorProd a b g)⁻¹ :=
    Complex.ext (key Complex.reLm) (key Complex.imLm)
  have h1 : ∀ {y : F → ℂ}, IsCrossed χ y → y 1 = 0 := fun hy => by simpa using hy 1 1
  have h2 := hw (commutatorProd a b g) (commutatorProd a b g)⁻¹
  rw [mul_inv_cancel, h1 hw] at h2
  rw [h0, cup, cup, h1 hz, eq_neg_of_add_eq_zero_right h2.symm, map_neg]
  linear_combination (-1 : ℂ) * cupForm_add_conj (a := a) (b := b) hz hw

/-- The hermitian form changes sign with the orientation of the surface. -/
theorem hermitianForm_rev {z w : F → ℂ} (hz : IsCrossed χ z) (hw : IsCrossed χ w) :
    hermitianForm (b ∘ Fin.rev) (a ∘ Fin.rev) χ z w = -hermitianForm a b χ z w := by
  rw [hermitianForm, hermitianForm, cupForm_rev hz hw, cupForm_rev hw hz, Complex.conj_conj]
  ring

/-- A unitary frame with its two halves exchanged is one for the opposite orientation. -/
theorem IsUnitaryFrame.rev (he : IsUnitaryFrame a b χ e) :
    IsUnitaryFrame (b ∘ Fin.rev) (a ∘ Fin.rev) χ (e ∘ Sum.swap) := by
  refine ⟨fun k => he.1 _, ?_⟩
  ext k l
  have h := congrFun (congrFun he.2 k.swap) l.swap
  rw [of_apply] at h
  rw [of_apply, Function.comp_apply, Function.comp_apply, hermitianForm_rev (he.1 _) (he.1 _), h]
  rcases k with k | k <;> rcases l with l | l <;> simp

omit [Group F] in
/-- The graph of `U` is that of `U⁻¹` when the two halves of the frame are exchanged. -/
theorem IsGraph.swap {U : unitaryGroup (Fin g) ℂ} {L : Set (F → ℂ)} (h : IsGraph e U L) :
    IsGraph (e ∘ Sum.swap) U⁻¹ L := by
  have h₁ (V : unitaryGroup (Fin g) ℂ) (y : Fin g → ℂ) : V⁻¹.1 *ᵥ (V.1 *ᵥ y) = y := by
    rw [mulVec_mulVec]
    exact (congrArg (fun W : unitaryGroup (Fin g) ℂ => W.1 *ᵥ y) (inv_mul_cancel V)).trans
      (one_mulVec y)
  rw [IsGraph, h]
  refine Subset.antisymm (range_subset_iff.2 fun y => ⟨U.1 *ᵥ y, ?_⟩)
    (range_subset_iff.2 fun y => ⟨U⁻¹.1 *ᵥ y, ?_⟩)
  · simp only [h₁, Function.comp_apply, Sum.swap_inl, Sum.swap_inr, add_comm]
  · have h₂ := h₁ U⁻¹ y
    rw [inv_inv] at h₂
    simp only [h₂, Function.comp_apply, Sum.swap_inl, Sum.swap_inr, add_comm]

/-- The relative first Chern number changes sign with the orientation of the surface. -/
theorem IsChernNumber.rev {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {v₁ v₂ : Additive F →+ ℝ} {N : ℤ}
    (h : IsChernNumber a b Q₁ Q₂ v₁ v₂ N) :
    IsChernNumber (b ∘ Fin.rev) (a ∘ Fin.rev) Q₁ Q₂ v₁ v₂ (-N) := by
  obtain ⟨e, U₀, U₁, θ, he, hQ₂, hQ₁, ⟨i₁, i₂, i₃, i₄⟩, hθ, hN⟩ := h
  have hinv {U : unitaryGroup (Fin g) ℂ} (hU : U ^ 2 = 1) : U⁻¹ ^ 2 = 1 := by
    rw [inv_pow, hU, inv_one]
  have hone {x : Fin g ⊕ Fin g → F → ℂ} {L : Set (F → ℂ)} (h : IsGraph x 1 L) :
      IsGraph (x ∘ Sum.swap) 1 L := by
    simpa only [inv_one] using h.swap
  refine ⟨⟨fun p => e p ∘ Sum.swap, by fun_prop⟩, ⟨fun s => (U₀ s)⁻¹, by fun_prop⟩,
    ⟨fun s => (U₁ s)⁻¹, by fun_prop⟩, -θ, fun s t => (he s t).rev,
    fun t => ⟨hone (hQ₂ t).1, hone (hQ₂ t).2⟩, fun s => ⟨(hQ₁ s).1.swap, (hQ₁ s).2.swap⟩,
    ⟨hinv i₁, hinv i₂, hinv i₃, hinv i₄⟩, fun s => ?_, ?_⟩
  · have hE : (Circle.exp (2 * π * -θ s) : ℂ) * Circle.exp (2 * π * θ s) = 1 := by
      rw [← Circle.coe_mul, ← Circle.exp_add, ← Circle.coe_one, ← Circle.exp_zero]
      congr 2
      ring
    simp only [ContinuousMap.coe_mk, ContinuousMap.neg_apply]
    linear_combination (-(U₀ s)⁻¹.1.det) * det_mul_det_inv (U₁ s) -
      (U₀ s)⁻¹.1.det * (U₁ s).1.det * (U₁ s)⁻¹.1.det * hE -
      (U₀ s)⁻¹.1.det * Circle.exp (2 * π * -θ s) * (U₁ s)⁻¹.1.det * hθ s +
      Circle.exp (2 * π * -θ s) * (U₁ s)⁻¹.1.det * det_mul_det_inv (U₀ s)
  · push_cast
    rw [hN, ContinuousMap.neg_apply, ContinuousMap.neg_apply]
    ring

open Casson.IsCassonOrientation in
/-- **Reversal of the surface.**  The correction term changes sign with the orientation of the
surface, which is reversed by listing the basis in the reverse order. -/
theorem IsCorrectionTerm.rev {c : FreeGroupBasis (Fin (2 * g)) F}
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {r : ℝ} (h : IsCorrectionTerm c Q₁ Q₂ χ r) :
    IsCorrectionTerm (c.reindex Fin.revPerm) Q₁ Q₂ χ (-r) := by
  have ha : evenTerms (c.reindex Fin.revPerm) = oddTerms c ∘ Fin.rev := funext fun i => by
    rw [evenTerms, FreeGroupBasis.reindex_apply]
    exact congrArg c (Fin.ext (by simp [Fin.val_rev]; omega))
  have hb : oddTerms (c.reindex Fin.revPerm) = evenTerms c ∘ Fin.rev := funext fun i => by
    rw [oddTerms, FreeGroupBasis.reindex_apply]
    exact congrArg c (Fin.ext (by simp [Fin.val_rev]; omega))
  obtain ⟨v₁, v₂, N, hv₁, hχ₁, hv₂, hχ₂, hN, rfl⟩ := h
  rw [IsCorrectionTerm, ha, hb]
  refine ⟨v₁, v₂, -N, hv₁, hχ₁, hv₂, hχ₂, hN.rev, ?_⟩
  have h : intersectionForm (oddTerms c ∘ Fin.rev) (evenTerms c ∘ Fin.rev) v₁ v₂ =
      -intersectionForm (evenTerms c) (oddTerms c) v₁ v₂ := by
    simp only [intersectionForm, Function.comp_apply, ← Finset.sum_neg_distrib, neg_sub]
    exact Equiv.sum_comp Fin.revPerm fun i => v₁ (Additive.ofMul (oddTerms c i)) *
      v₂ (Additive.ofMul (evenTerms c i)) - v₁ (Additive.ofMul (evenTerms c i)) *
        v₂ (Additive.ofMul (oddTerms c i))
  rw [h]
  push_cast
  ring

end Reversed

end ComparisonTheorems.Walker
