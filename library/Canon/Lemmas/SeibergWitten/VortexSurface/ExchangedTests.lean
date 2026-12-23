/-
Test fields over two three-manifolds with holomorphic curves that are exchanged.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedPairs

/-!
# Exchanged test fields

Two copies of a three-manifold with holomorphic curves are exchanged in their cores. We show that
the complex structure on the fields over both copies carries test fields to test fields.

## Main definitions

* `SeibergWitten.VortexSurface.CurveCopy.exchangedField`: the fields of the other copy in the cores.
* `SeibergWitten.VortexSurface.CurveCopy.rest`: what the complex structure adds to the linearised
  equations.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.hasCommonCores`: the cores of both copies.
* `SeibergWitten.VortexSurface.CurveCopy.hessian_sub_smul`: the equations on the way to their
  complex linear part.
* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.exists_turns`: **test fields are exchanged**
  with test fields.
-/

open Filter Manifold Matrix MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion Topology
open private contMDiff_turnPair from Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedPairs

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.CurveCopy

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {g : ℕ} {P P' : CurveCopy Y g} {B : Bool → Matrix (Fin g) (Fin g) ℝ}
  {V V' U : ℝ → Y → SpinorPair}

/-- The fields `V'` of the copy `P'` in the cores of `P`, mixed by the matrices `B`. -/
def exchangedField (P P' : CurveCopy Y g) (B : Bool → Matrix (Fin g) (Fin g) ℝ)
    (V' : ℝ → Y → SpinorPair) : ℝ → Y → SpinorPair :=
  mixedField (blockDiagonal B) (fun a : Fin g × Bool => P.handle a.1 a.2)
    (fun a => P'.handle a.1 a.2) V'

/-- What the complex structure on the fields over both copies adds to the linearised equations,
without the change of the pair: `F` is its first entry at the equations for the exchanged fields. -/
def rest (P : CurveCopy Y g) (ρ : ℝ) (V F : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) : SpinorPair :=
  P.hessian (-1) 0 ρ V t y + F t y - P.cosine y ^ 2 • fieldTerm (-1)
    (direction P.isFrame P.field y) (P.form ρ t y - P.form' ρ t y)
      (P.spinor ρ t y - P.spinor' ρ t y) (V t y)

/-- Multiples of the pair. -/
private theorem fieldTerm_smul_smul (s τ : ℝ) (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) (V : SpinorPair) :
    fieldTerm s n (τ • a) (τ • φ) V = τ • fieldTerm s n a φ V := by
  have h0 : imQ 0 = 0 := map_zero imQCLM
  have h1 : WithLp.toLp 2 ((0 : ℍ[ℝ]), (0 : ℍ[ℝ])) = 0 := rfl
  have h2 (a φ : ℍ[ℝ]) : fieldTerm s 0 a φ V = 0 := by simp [fieldTerm, h0, h1]
  have h3 (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) : fieldTerm s n a φ 0 = 0 := by simp [fieldTerm, h1]
  have h4 (n : Fin 3 → ℝ) : fieldTerm s n 0 0 V = 0 := by simp [fieldTerm, h1]
  simpa only [h2, h3, h4, smul_zero, add_zero, zero_add] using
    fieldTerm_add_smul s τ n 0 0 a 0 φ V 0

/-- The linearised equations at the pairs between those of both copies. -/
theorem hessian_eq_add (P : CurveCopy Y g) (s r ρ : ℝ) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
    P.hessian s r ρ V t y = P.hessian s 0 ρ V t y + (r * P.cosine y ^ 2) • fieldTerm s
      (direction P.isFrame P.field y) (P.form' ρ t y - P.form ρ t y)
        (P.spinor' ρ t y - P.spinor ρ t y) (V t y) := by
  rw [hessian, hessian, pathHessian_eq_add (P.mixedForm 0 ρ) (P.mixedSpinor 0 ρ),
    ← fieldTerm_smul_smul]
  simp only [mixedForm, mixedSpinor, zero_mul, zero_smul, add_zero, add_sub_cancel_left]

/-- **The equations on the way** to their complex linear part. -/
theorem hessian_sub_smul (P : CurveCopy Y g) (r ρ : ℝ) (V F : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
    P.hessian (-1) 0 ρ V t y - r • (P.hessian (-1) 0 ρ V t y + F t y) =
      P.hessian (-1) r ρ V t y - r • P.rest ρ V F t y := by
  have h1 := fieldTerm_smul_smul (-1) (-1) (direction P.isFrame P.field y)
    (P.form' ρ t y - P.form ρ t y) (P.spinor' ρ t y - P.spinor ρ t y) (V t y)
  rw [neg_one_smul, neg_one_smul, neg_sub, neg_sub] at h1
  rw [P.hessian_eq_add (-1) r, rest, h1]
  module

variable {Z : StripSize g}

/-- The second copy has the transposed matrices. -/
theorem AreExchanged.mixes_transpose (h : P.AreExchanged Z P') (hB : P.Mixes B) :
    P'.Mixes fun s => (B s)ᵀ where
  mem_orthogonalGroup s := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem (hB.mem_orthogonalGroup s)
  mixed hij := (h.mixed_iff _ _ _).2 (hB.mixed hij)

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℂ → ℝ} {m m' : ℕ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {G' : Fin m' → ℝ → ℝ → Y → SpinorPair}

/-- **The complex structure** in terms of the exchanged fields. -/
theorem IsExchangeable.turns_iff (hP : P.IsExchangeable Z f G) {t : ℝ} :
    P.Turns P' B t (V t) (V' t) (U t) ↔ ∀ y, U t y = P.sine y • turnPair (P.turn t y)
      (direction P.isFrame P.field y) (V t y) - P.cosine y • P.exchangedField P' B V' t y := by
  have h1 {i : Fin g} {s : Bool} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (P.handle i s).source) :
      P.exchangedField P' B V' t (P.handle i s x) = ∑ j, B s i j • V' t (P'.handle j s x) := by
    rw [exchangedField, mixedField_of_mem (i := (i, s)) hP.disjoint V' t
      ((P.handle i s).map_source hx), Fintype.sum_prod_type_right]
    simp only [(P.handle i s).left_inv hx, blockDiagonal_apply, ite_smul, zero_smul]
    simp
  refine ⟨fun ⟨W, hW, hU⟩ y => ?_, fun hU => ⟨P.exchangedField P' B V' t, fun i s x => h1, hU⟩⟩
  rw [hU]
  by_cases h0 : P.cosine y = 0
  · rw [h0, zero_smul, zero_smul]
  · obtain ⟨i, h2⟩ := mem_iUnion.1 (hP.tsupport_subset (subset_tsupport _ h0))
    obtain ⟨s, hy⟩ := mem_iUnion.1 h2
    have h3 := (P.handle i s).map_target hy
    rw [← (P.handle i s).right_inv hy, hW i s _ h3, h1 h3]

/-- The linearised equations carry test fields to test fields. -/
theorem IsExchangeable.eventually_isTestField_hessian [T2Space Y] (hP : P.IsExchangeable Z f G)
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') :
    ∀ᶠ ρ in atTop, ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ (s : ℝ) (V : ℝ → Y → SpinorPair),
      IsTestField univ V → IsTestField univ (P.hessian s r ρ V) := by
  obtain ⟨Z₀, b, Start, C, hS, -, -, -, h1⟩ := hP.exists_start
  filter_upwards [h1] with ρ h1 r hr s V hV
  have h2 := hS.isNear (h1 r hr)
  exact hV.pathHessian hX.isCurveSetting.contMDiff_field hX.isCurveSetting.field_ne_zero
    h2.contMDiff_form h2.contMDiff_spinor s

section Exchange

variable (h : P.AreExchanged Z P') (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
  (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
  (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
  (hB : P.Mixes B)
include h hP hP' hX hX' hB

/-- **The cores** of two copies that are exchanged. -/
theorem AreExchanged.hasCommonCores : HasCommonCores P.isFrame P'.isFrame P.field P'.field
    P.turn P'.turn (blockDiagonal B) (fun a => P.handle a.1 a.2)
    (fun a => P'.handle a.1 a.2) P.cosine P.sine P'.cosine P'.sine := by
  have h0 {i j : Fin g} {s s' : Bool} (hab : blockDiagonal B (i, s) (j, s') ≠ 0) :
      s = s' ∧ P.mixed s i j := by
    rw [blockDiagonal_apply'] at hab
    split_ifs at hab with h1
    · exact ⟨h1, hB.mixed hab⟩
    · exact absurd rfl hab
  exact {
    contMDiff_field := hX.isCurveSetting.contMDiff_field
    contMDiff_field' := hX'.isCurveSetting.contMDiff_field
    field_ne_zero := hX.isCurveSetting.field_ne_zero
    field_ne_zero' := hX'.isCurveSetting.field_ne_zero
    contMDiff_unit := hP.isSteady_turn.contMDiff
    contMDiff_unit' := hP'.isSteady_turn.contMDiff
    dotProduct_self := fun t y hy => (hP.dotProduct_self hy t).2
    dotProduct_self' := fun t y hy => (hP'.dotProduct_self hy t).2
    contMDiff_factor := ⟨hP.contMDiff_cosine, hP.contMDiff_sine⟩
    contMDiff_factor' := ⟨hP'.contMDiff_cosine, hP'.contMDiff_sine⟩
    sq_add_sq := hP.sq_add_sq
    sq_add_sq' := hP'.sq_add_sq
    mul_transpose := by
      rw [blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_one]
      exact congrArg _ (funext fun s => (mem_orthogonalGroup_iff _ _).1 (hB.mem_orthogonalGroup s))
    source_eq := fun _ => h.source_eq _ _ _ _
    disjoint := hP.disjoint
    disjoint' := hP'.disjoint
    isFrameIdentification := fun {a b} hab => by
      obtain ⟨i, s⟩ := a
      obtain ⟨j, s'⟩ := b
      obtain ⟨rfl, h2⟩ := h0 hab
      have h3 := (h.isFrameIdentification h2).symm
      rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] at h3
    direction_eq := fun {a b} hab x hx => by
      obtain ⟨i, s⟩ := a
      obtain ⟨j, s'⟩ := b
      obtain ⟨rfl, h2⟩ := h0 hab
      exact (h.eq h2 hx).1
    factor_eq := fun {a b} hab x hx => by
      obtain ⟨i, s⟩ := a
      obtain ⟨j, s'⟩ := b
      obtain ⟨rfl, h2⟩ := h0 hab
      exact ⟨(h.eq h2 hx).2.1, (h.eq h2 hx).2.2.1⟩
    unit_eq := fun {a b} hab t x hx hc => by
      obtain ⟨i, s⟩ := a
      obtain ⟨j, s'⟩ := b
      obtain ⟨rfl, h2⟩ := h0 hab
      obtain ⟨-, h3, -, h4, -⟩ := h.eq h2 hx
      exact (hP'.turn_eq_unitField (h3 ▸ neg_ne_zero.2 hc) t).trans
        (h4.trans (hP.turn_eq_unitField hc t).symm)
    tsupport_subset := by
      rw [iUnion_prod']
      exact hP.tsupport_subset
    tsupport_subset' := by
      rw [iUnion_prod']
      exact hP'.tsupport_subset }

variable [T2Space Y] [CompactSpace Y] (hV : IsTestField univ V) (hV' : IsTestField univ V')
include hV hV'

/-- **Test fields are exchanged** with test fields. -/
theorem AreExchanged.exists_turns :
    ∃ U, IsTestField univ U ∧ ∀ t, P.Turns P' B t (V t) (V' t) (U t) := by
  have hc := h.hasCommonCores hP hP' hX hX' hB
  let W := P.exchangedField P' B V'
  let U (t : ℝ) (y : Y) := P.sine y • turnPair (P.turn t y) (direction P.isFrame P.field y)
    (V t y) - P.cosine y • W t y
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2 := by
    have h1 := (hP.contMDiff_sine.comp contMDiff_snd).smul (contMDiff_turnPair
      (contMDiff_direction P.isFrame P.field hc.contMDiff_field hc.field_ne_zero) hc.contMDiff_unit
        hV.1)
    rintro ⟨t, y⟩
    by_cases hy : y ∈ tsupport P.cosine
    · obtain ⟨a, ha⟩ := mem_iUnion.1 (hc.tsupport_subset hy)
      exact h1.contMDiffAt.sub ((hP.contMDiff_cosine.comp contMDiff_snd).contMDiffAt.smul
        (hc.contMDiffAt_mixedField hV'.1 t ha))
    · refine h1.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.1 hy)] with p hp
      simp only [U, hp, Pi.zero_apply, zero_smul, sub_zero]
      rfl
  refine ⟨U, ⟨h1, ?_, subset_univ _⟩, fun t => hP.turns_iff.2 fun y => rfl⟩
  obtain ⟨R, hR⟩ := hV.exists_forall_eq_zero
  obtain ⟨R', hR'⟩ := hV'.exists_forall_eq_zero
  refine .intro ((isCompact_Icc (a := -max R R') (b := max R R')).prod isCompact_univ)
    fun p hp => ?_
  have h2 : max R R' < |p.1| := not_le.1 fun h2 => hp ⟨abs_le.1 h2, mem_univ _⟩
  have h3 : W p.1 p.2 = 0 := by
    simp [W, exchangedField, mixedField, hR' _ _ ((le_max_right _ _).trans_lt h2)]
  have h4 : turnPair (P.turn p.1 p.2) (direction P.isFrame P.field p.2) 0 = 0 := by
    simp [turnPair]
  simp only [U, h3, hR _ _ ((le_max_left _ _).trans_lt h2), h4, smul_zero, sub_zero]

/-- The values of the complex structure at test fields are test fields. -/
theorem AreExchanged.isTestField_of_turns (hU : ∀ t, P.Turns P' B t (V t) (V' t) (U t)) :
    IsTestField univ U := by
  obtain ⟨U', h1, h2⟩ := h.exists_turns hP hP' hX hX' hB hV hV'
  have h3 : U = U' :=
    funext₂ fun t y => (hP.turns_iff.1 (hU t) y).trans (hP.turns_iff.1 (h2 t) y).symm
  rwa [h3]

end Exchange

/-- What the complex structure adds to the linearised equations is a test field. -/
theorem AreExchanged.eventually_isTestField_rest [T2Space Y] [CompactSpace Y]
    (h : P.AreExchanged Z P') (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') :
    ∀ᶠ ρ in atTop, ∀ B, P.Mixes B → ∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V →
      IsTestField univ V' → (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) →
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) →
        IsTestField univ (P.rest ρ V F) := by
  filter_upwards [hP.eventually_isTestField_hessian hX, hP'.eventually_isTestField_hessian hX']
    with ρ h1 h2 B hB V V' U U' F hV hV' hU hU' hF
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hU := h.isTestField_of_turns hP hP' hX hX' hB hV hV' hU
  have hU' := h.symm.isTestField_of_turns hP' hP hX' hX (h.mixes_transpose hB) hV' hV hU'
  have hF := h.isTestField_of_turns hP hP' hX hX' hB (h1 0 h0 (-1) U hU) (h2 0 h0 (-1) U' hU') hF
  have h3 : P.rest ρ V F = fun t y => F t y - P.hessian (-1) 0 ρ V t y +
      (2 : ℝ) • P.hessian (-1) (1 / 2) ρ V t y := by
    refine funext₂ fun t y => ?_
    have h3 := P.hessian_sub_smul (1 / 2) ρ V F t y
    linear_combination (norm := module) (2 : ℝ) • h3
  rw [h3]
  simpa using (hF.sub (h1 0 h0 (-1) V hV)).sub
    ((h1 (1 / 2) (by norm_num) (-1) V hV).smul (-2))

end SeibergWitten.VortexSurface.CurveCopy
