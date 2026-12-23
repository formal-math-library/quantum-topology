/-
The action of the mapping classes of the standard surface through the handle twists.
-/
import Canon.Lyubashenko.Proofs.MappingClass.ClosedRelations
import Canon.Lyubashenko.Proofs.MappingClass.ModelCurves
import Canon.Surface.Wajnryb.Proofs
import Canon.Surface.Wajnryb.Proofs.Algebra.CentralExtension
import Canon.Surface.Wajnryb.Proofs.ModelTwistFamily
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Set
import Mathlib.NumberTheory.Modular

/-!
# The action of the standard surface

Twists along handles with the relations of a closed surface in a group are the image of a
homomorphism from the mapping class group of the standard surface: in genus two and more by the
completeness of the twists of the configuration, in genus one by the presentation of the torus.

## Main results

* `Lyubashenko.MappingClass.exists_modelAction`
* `Lyubashenko.MappingClass.exists_torusEquiv`
-/

open Set Function
open Canon Canon.StandardSurface Canon.HandlebodyProfile
open Surface.Wajnryb
open scoped Manifold ContDiff MatrixGroups

noncomputable section

universe v

namespace Lyubashenko.MappingClass

/-- Relations of genus two or more that hold under an injective homomorphism hold. -/
theorem hasRelations_of_injective {G H : Type*} [Group G] [Group H] {g : ℕ} {x : ℕ → G}
    {y : ℕ → H} (f : G →* H) (hf : Injective f) (hg : 2 ≤ g) (hy : HasRelations g y)
    (h : ∀ i ≤ 2 * g, f (x i) = y i) : HasRelations g x := by
  by_cases h2 : g = 2
  · subst h2
    rw [HasRelations, if_pos rfl] at hy ⊢
    have e : ∀ j : Fin 5, f (![x 1, x 2, x 3, x 4, x 0] j) = ![y 1, y 2, y 3, y 4, y 0] j :=
      fun j => by fin_cases j <;> exact h _ (by norm_num)
    exact
    { braidFive := ⟨fun i j hij => hf (by simp only [map_mul, e]; exact hy.braidFive.1 i j hij),
        fun i j hij => hf (by simp only [map_mul, e]; exact hy.braidFive.2 i j hij)⟩
      chain := hf (by
        simp only [map_pow, map_mul, map_one, h 0 (by omega), h 1 (by omega), h 2 (by omega),
          h 3 (by omega), h 4 (by omega)]
        exact hy.chain)
      hyper_sq := hf (by
        simp only [map_pow, map_mul, map_one, h 0 (by omega), h 1 (by omega), h 2 (by omega),
          h 3 (by omega), h 4 (by omega)]
        exact hy.hyper_sq)
      commute_hyper := hf (by
        simp only [map_mul, h 0 (by omega), h 1 (by omega), h 2 (by omega),
          h 3 (by omega), h 4 (by omega)]
        exact hy.commute_hyper.eq) }
  · rw [hasRelations_iff (by omega)] at hy ⊢
    exact Relations.of_injective f hf (hy.congr h)

/-- **The twists of the configuration are universal in every universe.** -/
theorem exists_hom_of_hasRelations {g : ℕ} (hg : 2 ≤ g) (D : TwistPairs g) {Q : Type v} [Group Q]
    {y : ℕ → Q} (hy : HasRelations g y) :
    ∃ f : Surface.HomeoMod (leftOrientation g) (∅ : Set (HandlebodyProfile.Surface g)) →* Q,
      ∀ i ≤ 2 * g, f (D.twist i) = y i := by
  let T : Fin (2 * g + 1) →
      Surface.HomeoMod (leftOrientation g) (∅ : Set (HandlebodyProfile.Surface g)) :=
    fun i => D.twist i
  let φy := FreeGroup.lift fun i : Fin (2 * g + 1) => y i
  have : Small.{0} φy.range := small_of_surjective φy.rangeRestrict_surjective
  let e : Shrink.{0} φy.range ≃* φy.range := Shrink.mulEquiv
  let ι : Shrink.{0} φy.range →* Q := φy.range.subtype.comp e.toMonoidHom
  let y₀ : ℕ → Shrink.{0} φy.range := fun i =>
    e.symm (φy.rangeRestrict (FreeGroup.of (Fin.ofNat _ i)))
  have hι : ∀ i ≤ 2 * g, ι (y₀ i) = y i := fun i hi => by
    show (e (e.symm (φy.rangeRestrict _)) : Q) = _
    rw [e.apply_symm_apply]
    show φy (FreeGroup.of _) = _
    rw [FreeGroup.lift_apply_of, val_ofNat hi]
  have hy₀ : HasRelations g y₀ :=
    hasRelations_of_injective ι (Subtype.val_injective.comp e.injective) hg hy hι
  have hsurj : Surjective (FreeGroup.lift T) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure]
    exact closure_twists_stdCurve_eq_top hg fun i => D.isLeftDehnTwist i (by omega)
  have hle : (FreeGroup.lift T).ker ≤ φy.ker := fun u hu => by
    have h := (isComplete_model_iff hg D.isLeftDehnTwist).2 (isComplete_outerTwist hg) y₀ hy₀ u
      (MonoidHom.mem_ker.1 hu)
    refine MonoidHom.mem_ker.2 ?_
    rw [show φy = ι.comp (FreeGroup.lift fun i : Fin (2 * g + 1) => y₀ i) from
      FreeGroup.ext_hom _ _ fun i => by simp [φy, hι i (by omega)]]
    rw [MonoidHom.comp_apply, h, map_one]
  refine ⟨(FreeGroup.lift T).liftOfSurjective hsurj ⟨φy, hle⟩, fun i hi => ?_⟩
  have h := (FreeGroup.lift T).liftOfRightInverse_comp_apply (surjInv hsurj)
    (rightInverse_surjInv hsurj) ⟨φy, hle⟩ (FreeGroup.of (Fin.ofNat _ i))
  rw [FreeGroup.lift_apply_of] at h
  rw [show D.twist i = T (Fin.ofNat _ i) from congrArg D.twist (val_ofNat hi).symm]
  refine h.trans ?_
  show φy (FreeGroup.of _) = _
  rw [FreeGroup.lift_apply_of, val_ofNat hi]

/-- The circle and the oval of the torus as a chain. -/
theorem isCurveChain_torus :
    Surface.IsCurveChain ![sideCurve 1 1, gapOval 1 1] where
  isSimpleClosedCurve i := by
    fin_cases i
    · exact (isSimpleClosedCurve_bandCore
        (isAnnularBand_sideBand (g := 1) le_rfl le_rfl)).image (halfTurn 1).isEmbedding
    · exact isSimpleClosedCurve_gapOval le_rfl one_pos
  crossOnce i j h := by
    fin_cases i <;> fin_cases j <;> simp at h
    exact crossOnce_sideCurve le_rfl le_rfl
  disjoint i j h := by fin_cases i <;> fin_cases j <;> simp at h

/-- The twists about the two curves of the torus. -/
theorem exists_torusTwists :
    ∃ T : Fin 2 → Surface.HomeoMod (leftOrientation 1) (∅ : Set (HandlebodyProfile.Surface 1)),
      Surface.IsLeftDehnTwist (leftOrientation 1) (sideCurve 1 1) (T 0) ∧
        Surface.IsLeftDehnTwist (leftOrientation 1) (gapOval 1 1) (T 1) ∧
        (FreeGroup.lift T).IsPresentation Matrix.SpecialLinearGroup.transvectionRelators := by
  have := (closedOriented 1).isOfType.compactSpace
  choose T hT using fun i =>
    (closedOriented 1).exists_isLeftDehnTwist (isCurveChain_torus.isSimpleClosedCurve i)
  exact ⟨T, hT 0, hT 1, isPresentation_genus_one (closedOriented 1) _ T isCurveChain_torus hT⟩

/-- **The torus.** The classes of the standard torus are `SL(2, ℤ)`, the two generators being
made of the twists about its two curves. -/
theorem exists_torusEquiv :
    ∃ (ψ : SL(2, ℤ) ≃* Surface.HomeoMod (leftOrientation 1)
        (∅ : Set (HandlebodyProfile.Surface 1)))
      (u w : Surface.HomeoMod (leftOrientation 1) (∅ : Set (HandlebodyProfile.Surface 1))),
      Surface.IsLeftDehnTwist (leftOrientation 1) (sideCurve 1 1) u ∧
        Surface.IsLeftDehnTwist (leftOrientation 1) (gapOval 1 1) w ∧
        ψ ModularGroup.T = u ∧ ψ ModularGroup.S = (u * w * u)⁻¹ := by
  obtain ⟨T, h0, h1, hs, hk⟩ := exists_torusTwists
  let A : Fin 2 → SL(2, ℤ) := ![ModularGroup.T, ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩]
  have a0 : ((FreeGroup.lift A (FreeGroup.of 0) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 1; 0, 1] := by simp [A, ModularGroup.coe_T]
  have a1 : ((FreeGroup.lift A (FreeGroup.of 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; -1, 1] := by simp [A]
  have hsA := Matrix.SpecialLinearGroup.surjective_of_transvections a0 a1
  have hkA := Matrix.SpecialLinearGroup.ker_eq_normalClosure_of_transvections a0 a1
  let ψ := (QuotientGroup.quotientKerEquivOfSurjective (FreeGroup.lift A) hsA).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (hkA.trans hk.symm)).trans
      (QuotientGroup.quotientKerEquivOfSurjective (FreeGroup.lift T) hs))
  have hψ : ∀ x, ψ (FreeGroup.lift A x) = FreeGroup.lift T x := fun x => by
    have e : (QuotientGroup.quotientKerEquivOfSurjective (FreeGroup.lift A) hsA).symm
        (FreeGroup.lift A x) = QuotientGroup.mk x :=
      (QuotientGroup.quotientKerEquivOfSurjective (FreeGroup.lift A) hsA).symm_apply_eq.2 rfl
    simp only [ψ, MulEquiv.trans_apply]
    rw [e]
    rfl
  refine ⟨ψ, T 0, T 1, h0, h1, ?_, ?_⟩
  · simpa [A] using hψ (FreeGroup.of 0)
  · have e : ModularGroup.S =
        FreeGroup.lift A (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0)⁻¹ := by
      rw [map_inv, ← inv_eq_iff_eq_inv, map_mul, map_mul]
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      simp only [Matrix.SpecialLinearGroup.coe_mul, a0, a1]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, ModularGroup.coe_S]
    rw [e, hψ]
    simp

variable {g : ℕ} {Q : Type v} [Group Q] {T : HandleData Q}

/-- **The action of the standard surface.** The twist about the circle round the first `k` holes
of the lower sheet goes to the meridian `k` and that about the oval after them to the loop. -/
theorem exists_modelAction (h : T.IsClosedHandleTwists g) (hg : 1 ≤ g) :
    ∃ f : Surface.HomeoMod (leftOrientation g) (∅ : Set (HandlebodyProfile.Surface g)) →* Q,
      ∀ k, 1 ≤ k → k ≤ g →
        (∀ u, Surface.IsLeftDehnTwist (leftOrientation g) (sideCurve g k) u → f u = T.d k) ∧
        ∀ u, Surface.IsLeftDehnTwist (leftOrientation g) (gapOval g k) u → f u = T.b k := by
  have := (closedOriented g).isOfType.compactSpace
  rcases Nat.lt_or_ge g 2 with h1 | h2
  · obtain rfl : g = 1 := by omega
    obtain ⟨U, h0, h1', hs, hk⟩ := exists_torusTwists
    let φ := FreeGroup.lift ![T.d 1, T.b 1]
    have hle : (FreeGroup.lift U).ker ≤ φ.ker := by
      rw [hk]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ (rfl | rfl) <;>
        simp only [SetLike.mem_coe, MonoidHom.mem_ker, φ, map_mul, map_inv, map_pow,
          FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_inv_eq_one]
      exacts [h.d_braid le_rfl le_rfl, h.pow_six_one rfl]
    let f := (FreeGroup.lift U).liftOfSurjective hs ⟨φ, hle⟩
    have hf : ∀ x, f (FreeGroup.lift U x) = φ x := fun x =>
      (FreeGroup.lift U).liftOfRightInverse_comp_apply (surjInv hs) (rightInverse_surjInv hs)
        ⟨φ, hle⟩ x
    refine ⟨f, fun k hk1 hk2 => ?_⟩
    obtain rfl : k = 1 := by omega
    constructor <;> intro u hu
    · rw [hu.eq (Sg := closedOriented 1) h0]
      simpa [φ] using hf (FreeGroup.of 0)
    · rw [hu.eq (Sg := closedOriented 1) h1']
      simpa [φ] using hf (FreeGroup.of 1)
  · obtain ⟨D⟩ := exists_twistPairs h2
    obtain ⟨f, hf⟩ := exists_hom_of_hasRelations h2 D (h.hasRelations h2)
    refine ⟨f, fun k hk hk' => ⟨fun u hu => ?_, fun u hu => ?_⟩⟩
    · rw [hu.eq (Sg := closedOriented g) (isLeftDehnTwist_sideCurve D h2 hk hk'), map_mul,
        map_mul, map_inv, map_hyperWord, map_holesWord,
        hyperWord_congr (X := f ∘ D.twist) (x := T.chainTwist) hf,
        holesWord_congr (x := f ∘ D.twist) (y := T.chainTwist) hf hk']
      exact h.toIsHandleTwists.hyperWord_conj_holesWord hk hk'
    · have hD := D.isLeftDehnTwist (2 * k) (by omega)
      rw [stdCurve_even g hk] at hD
      rw [hu.eq (Sg := closedOriented g) (φ' := D.twist (2 * k)) hD, hf _ (by omega),
        HandleData.chainTwist_even hk]

end Lyubashenko.MappingClass
