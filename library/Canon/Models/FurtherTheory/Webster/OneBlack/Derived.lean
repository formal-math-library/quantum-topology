/-
The derived functors of crossed red strands with one black strand.
-/
import Canon.Lemmas.FurtherTheory.Webster.BraidingFunctors
import Canon.Lemmas.FloerLinks.Webster.Slices
import Canon.Lemmas.KhovanovStudies.WebsterDerived.MinimalCovers
import Canon.Models.FurtherTheory.Webster.OneBlack.Tor
import Canon.Models.FurtherTheory.Webster.ProjectiveValue

/-!
# Derived functors of crossed red strands with one black strand

If the colour of the black strand is seen by every red label, the block of one black strand has
resolutions in `C↑`, so the derived tensor product with the bimodule `B_w` exists for every
permutation `w` of the red strands. The functors of `σ` and of `τ` compose to that of `τσ` if the
inversions add, and a crossing beside the black strand only shifts the degrees of the projective
module.

## Main results

* `FurtherTheory.Webster.exists_isDerivedTensor_braiding`: the functor `B_w` exists.
* `FurtherTheory.Webster.nonempty_braiding_comp_iso`: composites along reduced products.
* `FurtherTheory.Webster.nonempty_crossing_projObj_iso`: the value at a projective module.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram FoamCat.Webster
open FoamCat.WebsterDerivedSanity (single)
open FloerLinks.Webster (projObj)
open KLRAlgebra (lo hi)
open KLR.StendhalTriple (onePos)
open KLR.TensorProductAlgebra (lamSum)

/-! ### Finite dimension -/

section Finite

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) (i : I)

/-- The bimodule `B_w` has finite dimension. -/
theorem finite_braiding : Module.Finite k (BraidingBimodule Q lam w ({i} : Multiset I)) := by
  let f : BraidingBimodule Q lam w ({i} : Multiset I) →ₗ[k]
      Fin (l + 1) × Fin (l + 1) × Fin (lamSum lam i l) → k :=
    LinearMap.pi fun x => coefficient Q lam w i x.1 x.2.1 x.2.2
  refine Module.Finite.of_injective f ((injective_iff_map_eq_zero f).2 fun x hx =>
    (hasBasis Q lam w i).eq_zero x fun p q n => ?_)
  by_cases h : p ≤ l ∧ q ≤ l ∧ n < lamSum lam i p
  · exact congrFun hx (⟨p, Nat.lt_succ_of_le h.1⟩, ⟨q, Nat.lt_succ_of_le h.2.1⟩,
      ⟨n, h.2.2.trans_le (TensorProductAlgebra.lamSum_mono lam i h.1)⟩)
  · rw [coefficient, dif_neg h, LinearMap.zero_apply]

variable {Q lam i}

/-- An idempotent takes one bare crossing out of their sum. -/
theorem idem_smul_crossingSum (m : Fin (l - 1)) {p : ℕ} (hp : p ≤ l) :
    TensorProductAlgebra.idem Q lam (onePos lam i p) • crossingSum Q lam i m =
      bareCrossing Q lam i m p := by
  have hone : ∀ r ∈ Finset.range (l + 1), TensorProductAlgebra.idem Q lam (onePos lam i p) •
      bareCrossing Q lam i m r = if p = r then bareCrossing Q lam i m r else 0 := by
    intro r hr
    by_cases h : r = m + 1
    · rw [h, bareCrossing_eq_zero, smul_zero, ite_self]
    · exact (isDiagram_bareCrossing m h).idem_smul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) hp
  rw [crossingSum, Finset.smul_sum, Finset.sum_congr rfl hone, Finset.sum_ite_eq,
    if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hp))]

/-- **The crossing beside the black strand** generates its corner freely. -/
theorem isFreeCorner_bareCrossing {m : Fin (l - 1)} {p : ℕ} (hp : p ≤ l) (hpm : p ≠ m + 1) :
    IsFreeCorner Q (onePos lam i p) (onePos (lam ∘ ⇑(crossingPerm m)⁻¹) i p)
      (bareCrossing Q lam i m p) where
  left := by rw [(isDiagram_bareCrossing m hpm).idem_smul hp hp, if_pos rfl]
  right := by rw [(isDiagram_bareCrossing m hpm).op_idem_smul hp hp, if_pos rfl]
  exists_eq y hy := by
    obtain ⟨u, v, rfl⟩ := Submodule.mem_span_pair.1
      ((span_pair_eq_top (Q := Q) (lam := lam) (i := i) m).ge (Submodule.mem_top (x := y)))
    refine ⟨u.unop, hy.symm.trans ?_⟩
    rw [smul_add, smul_comm, smul_comm _ v, idem_smul_crossingSum m hp, betweenSum, smul_add,
      (isDiagram_fromLeft m).idem_smul (by omega) hp,
      (isDiagram_fromRight m).idem_smul (by omega) hp, if_neg hpm, if_neg hpm, add_zero, smul_zero,
      add_zero, MulOpposite.op_unop]
  idem_mul_eq_zero b hb := by
    have h1 := (isTwoGenerated_crossing (Q := Q) (lam := lam) (i := i) m).exists_eq
      (belowIdem Q lam i m p * b) 0 (by
        rw [MulOpposite.op_mul, mul_smul, op_idem_smul_crossingSum m hp, hb, MulOpposite.op_zero,
          zero_smul, add_zero])
    rw [← h1.1, ← mul_assoc, belowIdem_mul m (by omega) hp, if_neg (Ne.symm hpm), zero_mul]

end Finite

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  (hD : (D : ℤ) = C.index)

section Graded

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l))

/-- The bimodule `B_w` has finite dimension, with scalars in the algebra at the top. -/
theorem finite_braidingBimodule (i : I) : Module.Finite k (RestrictScalars k
    (TensorProductAlgebra Q lam ({i} : Multiset I))
      (braidingBimodule C hD Q lam w {i}).carrier) := by
  have := finite_braiding Q lam w i
  exact Module.Finite.of_surjective
    ({ toFun := fun p => p
       map_add' := fun _ _ => rfl
       map_smul' := fun r p => (FloerLinks.Webster.algebraMap_smul_braiding Q r p).symm } :
      BraidingBimodule Q lam w {i} →ₗ[k] RestrictScalars k
        (TensorProductAlgebra Q lam ({i} : Multiset I)) (braidingBimodule C hD Q lam w {i}).carrier)
    fun p => ⟨p, rfl⟩

end Graded

/-! ### The derived functors -/

section Derived

variable {k : Type u} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} {lam : Fin l → I → ℕ} (w : Equiv.Perm (Fin l))
  {i : I} (hlam : ∀ m, 1 ≤ lam m i)

include hlam in
/-- **The functor `B_w` exists** for one black strand. -/
theorem exists_isDerivedTensor_braiding :
    ∃ K, IsDerivedTensor (braidingBimodule C hD Q lam w ({i} : Multiset I)) K := by
  have := finite_braidingBimodule hD Q lam w i
  exact FloerLinks.Webster.exists_isDerivedTensor C Q D
    (KhovanovStudies.WebsterDerived.hasUpperResolutions_oneBlack i hlam) _

variable {Q}

include hlam in
/-- **A crossing and then further ones**: the functors compose along a reduced product. -/
theorem nonempty_crossing_comp_iso {m : Fin (l - 1)} {τ : Equiv.Perm (Fin l)}
    (hlen : inversions (τ * crossingPerm m) = inversions (crossingPerm m) + inversions τ)
    {K₁ : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm m)⁻¹) {i}}
    (h₁ : IsDerivedTensor (braidingBimodule C hD Q lam (crossingPerm m) ({i} : Multiset I)) K₁)
    {K₂ : ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm m)⁻¹) ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(τ * crossingPerm m)⁻¹) {i}}
    (h₂ : IsDerivedTensor (braidingBimodule C hD Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ
      ({i} : Multiset I)) K₂)
    {K : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(τ * crossingPerm m)⁻¹) {i}}
    (h : IsDerivedTensor (braidingBimodule C hD Q lam (τ * crossingPerm m) ({i} : Multiset I)) K) :
    Nonempty (K₁ ⋙ K₂ ≅ K) := by
  rw [braidingBimodule_eq] at h₁ h₂ h
  exact FloerLinks.Webster.nonempty_derivedTensor_comp_iso
    (KhovanovStudies.WebsterDerived.hasUpperResolutions_oneBlack i hlam)
    (KhovanovStudies.WebsterDerived.hasUpperResolutions_oneBlack i fun _ => hlam _)
    (isTorAcyclic_crossing Q lam i m τ)
    (FloerLinks.Webster.bimoduleIsoOfBijective
      (FloerLinks.Webster.braidingProductHom C D Q hlen)
      (bijective_composeBraidingTensor_crossing m hlen)) h₁ h₂ h

include hlam in
/-- **Reduced products of crossings**: the functors of `σ` and of `τ` compose to that of `τσ`. -/
theorem nonempty_braiding_comp_iso {σ τ : Equiv.Perm (Fin l)}
    (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    {K₁ : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑σ⁻¹) {i}}
    (h₁ : IsDerivedTensor (braidingBimodule C hD Q lam σ ({i} : Multiset I)) K₁)
    {K₂ : ScaledDerivedCategory C Q D (lam ∘ ⇑σ⁻¹) ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(τ * σ)⁻¹) {i}}
    (h₂ : IsDerivedTensor (braidingBimodule C hD Q (lam ∘ ⇑σ⁻¹) τ ({i} : Multiset I)) K₂)
    {K : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(τ * σ)⁻¹) {i}}
    (h : IsDerivedTensor (braidingBimodule C hD Q lam (τ * σ) ({i} : Multiset I)) K) :
    Nonempty (K₁ ⋙ K₂ ≅ K) := by
  induction hN : inversions σ generalizing lam σ with
  | zero =>
    obtain rfl := eq_one_of_inversions hN
    rw [braidingBimodule_eq] at h₁
    obtain ⟨e₁⟩ := FloerLinks.Webster.nonempty_iso_of_isDerivedTensor h₁
      (isDerivedTensor_braidingOne C D Q lam {i})
    obtain ⟨e₂⟩ := FloerLinks.Webster.nonempty_iso_of_isDerivedTensor h₂ h
    exact ⟨Functor.isoWhiskerRight e₁ K₂ ≪≫ K₂.leftUnitor ≪≫ e₂⟩
  | succ N ih =>
    obtain ⟨m, hm⟩ := exists_descent_of_inversions (π := σ) (by omega)
    have hσ := inversions_of_descent hm
    have hs := FloerLinks.Webster.inversions_redSwap m
    obtain ⟨ρ, rfl⟩ : ∃ ρ, σ = ρ * crossingPerm m :=
      ⟨σ * crossingPerm m, (mul_redSwap_mul_redSwap σ m).symm⟩
    rw [show ρ * crossingPerm m * FloerLinks.Webster.redSwap m = ρ from
      mul_redSwap_mul_redSwap ρ m] at hσ
    have h3 := inversions_mul_le (τ * ρ) (crossingPerm m)
    have h4 := inversions_mul_le τ ρ
    have h5 : inversions (τ * ρ * crossingPerm m) = inversions (τ * (ρ * crossingPerm m)) := rfl
    have h6 : inversions (crossingPerm m) = 1 := hs
    obtain ⟨K₃, h₃⟩ := exists_isDerivedTensor_braiding hD Q (crossingPerm m) hlam
    obtain ⟨K₄, h₄⟩ := exists_isDerivedTensor_braiding hD Q (lam := lam ∘ ⇑(crossingPerm m)⁻¹) ρ
      fun _ => hlam _
    obtain ⟨K₅, h₅⟩ := exists_isDerivedTensor_braiding hD Q (lam := lam ∘ ⇑(crossingPerm m)⁻¹)
      (τ * ρ) fun _ => hlam _
    obtain ⟨e₁⟩ := nonempty_crossing_comp_iso hD hlam hσ h₃ h₄ h₁
    obtain ⟨e₂⟩ := ih (fun _ => hlam _) (by omega) h₄ h₂ h₅ (by omega)
    obtain ⟨e₃⟩ := nonempty_crossing_comp_iso (τ := τ * ρ) hD hlam (by omega) h₃ h₅ h
    exact ⟨Functor.isoWhiskerRight e₁.symm K₂ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft K₃ e₂ ≪≫ e₃⟩

/-- The bare crossing has the degree `-⟨λ, λ'⟩` of its labels. -/
theorem bareCrossing_mem_deg {m : Fin (l - 1)} {a : ℤ}
    (ha : (a : ℚ) = D * redPairing C lam (lo m) (hi m)) (p : ℕ) :
    (bareCrossing Q lam i m p : (braidingBimodule C hD Q lam (crossingPerm m) {i}).carrier) ∈
      (braidingBimodule C hD Q lam (crossingPerm m) {i}).deg (-a) := by
  show bareCrossing Q lam i m p ∈ braidingPiece C Q lam (crossingPerm m) {i} ((-a : ℤ) / D)
  have h := BraidingBimodule.mk_toSpan_mem_deg (C := scaledDatum C D) (pair := redPair C D lam)
    (Q := Q) (w := crossingPerm m)
    (onePos lam i p, [redCross m (onePos lam i p)], onePos lam i p)
  have e : stackDegree (scaledDatum C D) (redPair C D lam) 1 [redCross m (onePos lam i p)] =
      -a := by
    have h1 : redPair C D lam (lo m) (hi m) = a := by
      exact_mod_cast (redPair_eq hD (lo m) (hi m)).trans ha.symm
    simp [stackDegree, Piece.degree, redCross, ← h1]
  rw [e] at h
  rw [braidingPiece_eq hD]
  exact h

include hlam in
/-- **The value at a projective module** whose black strand is not between the two crossing strands
is the same projective module with degrees shifted by `⟨λ, λ'⟩`. -/
theorem nonempty_crossing_projObj_iso {m : Fin (l - 1)} {t : StendhalTriple lam ({i} : Multiset I)}
    (ht : t.kappa (lo m) = t.kappa (hi m))
    {K : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm m)⁻¹) {i}}
    (hK : IsDerivedTensor (braidingBimodule C hD Q lam (crossingPerm m) ({i} : Multiset I)) K)
    {a : ℤ} (ha : (a : ℚ) = D * redPairing C lam (lo m) (hi m)) (p : ℤ) :
    Nonempty (K.obj ((scaledQuasiIso C Q D lam _).Q.obj (single C Q D (projObj C Q D t) p)) ≅
      (shift C Q D _ _ a 0).obj ((scaledQuasiIso C Q D _ _).Q.obj
        (single C Q D (projObj C Q D (t.relabel (lam ∘ ⇑(crossingPerm m)⁻¹))) p))) := by
  have := finite_braidingBimodule hD Q lam (crossingPerm m) i
  obtain ⟨q, hq, rfl⟩ : ∃ q ≤ l, t = onePos lam i q := ⟨t.pos, t.pos_le, t.eq_onePos⟩
  exact nonempty_derivedTensor_projObj_iso
    (KhovanovStudies.WebsterDerived.hasUpperResolutions_oneBlack i hlam) hK
    (isFreeCorner_bareCrossing hq ((kappa_lo_eq_hi_iff m q).1 ht)) (bareCrossing_mem_deg hD ha q) p

end Derived

end FurtherTheory.Webster
