/-
The left quasi-identity of sectors is the left unitor.
-/
import Canon.Lemmas.AdditionalLemmas.ConformalNets.QuasiIdentityNatural
import Canon.Lemmas.ConformalNet.FusionFunctions
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeForms
import Canon.Lemmas.Supplements.ConformalNets.GivenIdentities

/-!
# The left quasi-identity is the left unitor

For a defect `F` from the net `A`, the `1 ⊠ 1` isomorphism glues the vacuum sectors of `A` and of
`F`, and a collapse `Φ` of the gap carries the result, the vacuum sector of the composite of the
identity defect and `F`, to that of `F`. The left unitor extends these maps `H₀(id) ⊠ H₀(F) → H₀(F)`
to all sectors `H` on which `A` acts from the left: it commutes with the maps from `H` to vacuum
sectors that are linear over `A`. We show that it is the left quasi-identity.

## Main results

* `Supplements.ConformalNets.exists_isLeftQuasiIdentity_white`: every sector has a left
  quasi-identity, given by the same elements of the net for all sectors.
* `Supplements.ConformalNets.IsLeftQuasiIdentity.unique`: it has only one.
* `Supplements.ConformalNets.exists_isLeftQuasiIdentity_iff`: the left quasi-identity is the left
  unitor.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults FieldTheoryResults.ConformalNets FurtherTheory.ConformalNets
open AdditionalLemmas.ConformalNets
open BiInterval (standard isUpper_standard)

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : FieldTheoryResults.ConformalNets.Operations} {Φ : ℝ → ℝ} {A B : FiniteNet} {D E : Defect A B}

/-- **Every sector has a left quasi-identity, given by the same elements of the net for all
sectors**: it carries `ξ ⊠ η` to `x η`, where `x` depends on `ξ` alone. -/
theorem exists_isLeftQuasiIdentity_white (O : FieldTheoryResults.ConformalNets.Operations)
    (hΦ : Sector.IsLeftCollapse Φ) (A : FiniteNet) :
    ∃ (J : Interval) (hJ : J.IsWhite) (x : _ → (A.net.alg J).Elements),
      ∀ {B : FiniteNet} {D E : Defect A B} (H : DefectSector D E), ∃ q,
        IsLeftQuasiIdentity O Φ H q ∧
          ∀ ξ η, q ((O.leftFusion _ H).iso ((O.leftFusion _ H).product.tmul ξ η)) =
            H.sector.white J hJ (x ξ) η := by
  obtain ⟨C, rfl, -, -⟩ := exists_choices O
  obtain ⟨s, hs⟩ := C.op.exists_isLeftTwist (isGapCollapse_of_isLeftCollapse hΦ)
  have hu : ∀ {A B : FiniteNet} (D : Defect A B), IsLeftTwist C.op
      (isGapCollapse_of_isLeftCollapse hΦ) ((C.op.vacuumIso D).symm.trans (s D)) := fun D =>
    (hs D).elim fun _ h => isLeftTwist_of_standard h.1 h.2.1 h.2.2
  obtain ⟨M⟩ := nonempty_leftMoves (u := fun _ _ D => (C.op.vacuumIso D).symm.trans (s D)) hu
  obtain ⟨J, hJ, w, ⟨h₁, h₂⟩, -, hw⟩ := exists_white
    (BiInterval.WhiteEmb.incl M.neg_one_lt.le M.hi_lt_zero) (M.element_mem_unitary hu A)
  let U := C.leftGapUnit A
  have hU := (C.isGapUnit A).1
  have hn : ∀ ξ : (C.op.middle A).boundedVectors
      (C.op.vacuum (Defect.identity A)).sector.firstBimodule,
        ∃ n, ∀ v, U ((C.op.middle A).rep n v) = ξ.1 v := fun ξ => by
    obtain ⟨n, hn⟩ := exists_rep_eq (C.op.middle A) (z := (U.symm : (C.op.vacuum
        (Defect.identity A)).sector.space →L[ℂ] (C.op.middle A).space) ∘L ξ.1) fun y v => by
      refine U.injective ((U.apply_symm_apply _).trans ?_)
      refine (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ.2 y) v).trans ?_
      exact (Eq.trans (hU y _) (congrArg ((C.op.vacuum
        (Defect.identity A)).sector.firstBimodule.right y).unop (U.apply_symm_apply (ξ.1 v)))).symm
    exact ⟨n, fun v => (congrArg (fun z => U (z v)) hn).trans (U.apply_symm_apply _)⟩
  choose n hn using hn
  refine ⟨J, hJ, fun ξ => w * A.net.map (Interval.Emb.incl h₁ h₂) (A.net.map toGluingWhite (n ξ)),
    fun {B D E} H => ?_⟩
  obtain ⟨q, hq⟩ := exists_translatedQuasiLeft hU (M.move_mem_unitary (hu D))
    (M.move_mem_unitary (hu E)) H
  refine ⟨q, M.isLeftQuasiIdentity hΦ hu hq, fun ξ η => ?_⟩
  obtain ⟨Q, hQ, hqQ⟩ := hq
  rw [map_mul, H.sector.white_incl isWhite_gluingWhite hJ]
  refine (congrArg q (hQ ξ (n ξ) η (hn ξ)).symm).trans ((hqQ _).trans (Eq.trans ?_ (hw H _)))
  exact congrArg (fun y => H.sector.upper _ isUpper_standard (M.move D)
    ((H.sector.toBimodule.right y).unop (H.sector.secondBimodule.left (n ξ) η)))
      ((E.net.white_oriented _).map_star (M.element A)).symm

/-- White intervals act faithfully on the vacuum sector of a net. -/
theorem eq_of_white {J : Interval} (hJ : J.IsWhite) {x y : (A.net.alg J).Elements}
    (h : (O.vacuum (Defect.identity A)).sector.white J hJ x =
      (O.vacuum (Defect.identity A)).sector.white J hJ y) : x = y := by
  let K := (O.vacuum (Defect.identity A)).sector
  let I : BiInterval :=
    ⟨⟨J.lo, 1, J.lt.trans (hJ.2.trans one_pos)⟩, J.lt.trans hJ.2, one_pos, true⟩
  have hI : I.IsUpper := ⟨rfl, hJ.1, one_lt_two⟩
  exact A.net.map_injective _ (injective_upper_of_both (O.isVacuum_vacuum _) A.isConformal
    A.isConformal (Defect.identity A).isDefect hI ((K.upper_white hJ hI le_rfl x).trans
      (h.trans (K.upper_white hJ hI le_rfl y).symm)))

/-- A left collapse gives at most one isomorphism of the composite with an identity defect. -/
theorem IsLeftCollapseIso.unique {σ σ'} (h : IsLeftCollapseIso O Φ D σ)
    (h' : IsLeftCollapseIso O Φ D σ') : σ = σ' := by
  obtain ⟨-, l, r, ⟨hl, hr⟩, h₁, h₂⟩ := h
  obtain ⟨-, l', r', ⟨hl', hr'⟩, h₁', h₂'⟩ := h'
  obtain rfl : l = l' :=
    BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext ((hl t).trans (hl' t).symm))
  obtain rfl : r = r' :=
    BiInterval.Emb.ext (funext fun t => Subtype.ext ((hr t).trans (hr' t).symm))
  exact NormalStarAlgHom.ext (homFun_eq_of_ranges ((O.fusion _ D).generate standard) σ σ'
    (fun x => (h₁ x).trans (h₁' x).symm) fun y => (h₂ y).trans (h₂' y).symm)

/-- **A sector has at most one left quasi-identity.** -/
theorem IsLeftQuasiIdentity.unique {H : DefectSector D E} {q q'}
    (h : IsLeftQuasiIdentity O Φ H q) (h' : IsLeftQuasiIdentity O Φ H q') : q = q' := by
  obtain ⟨σ₁, c₁, hσ₁, hc₁, I, hI, h₁⟩ := exists_left_natural h (vacuumFusion O)
  obtain ⟨σ₂, c₂, hσ₂, hc₂, I', hI', h₂⟩ := exists_left_natural h' (vacuumFusion O)
  obtain rfl := hσ₁.unique hσ₂
  obtain rfl := hc₁.unique hc₂
  let K : BiInterval := ⟨⟨min (min I.lo I'.lo) gluingWhite.lo, max I.hi I'.hi,
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (I.lt.trans_le (le_max_left _ _))⟩,
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt I.lo_neg,
    I.hi_pos.trans_le (le_max_left _ _), true⟩
  have hK : K.IsUpper := ⟨rfl, lt_min (lt_min hI.2.1 hI'.2.1) isWhite_gluingWhite.1,
    max_lt hI.2.2 hI'.2.2⟩
  obtain ⟨κ, b, hb, hbK⟩ := exists_resolution (H.sector.upper K hK) (H.sector.upper_normal _ _)
    ((O.vacuum D).sector.upper K hK) ((O.vacuum D).sector.upper_normal _ _)
    (injective_upper_of_both (O.isVacuum_vacuum D) A.isConformal B.isConformal D.isDefect hK)
  refine LinearIsometryEquiv.ext fun w => hb.ext fun i => ?_
  have hs : CommutesSecond H.sector (O.vacuum D).sector (b i) := fun n =>
    comp_white_of_upper hK (hbK i) isWhite_gluingWhite (min_le_right _ _) _
  obtain ⟨Q, hQ⟩ := exists_isPairMap (O.leftFusion (Defect.identity A) H)
    (O.leftFusion _ (O.vacuum D)) (commutesFirst_id _) hs
  have hQ' := isFusedMap_of_isPairMap (commutesFirst_id _) hs hQ
  exact DFunLike.congr_fun ((h₁ (b i) _ (comp_upper_incl hK (hbK i) hI
    ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _)) hQ').trans
      (h₂ (b i) _ (comp_upper_incl hK (hbK i) hI'
        ((min_le_left _ _).trans (min_le_right _ _)) (le_max_right _ _)) hQ').symm) w

/-- **The left quasi-identity is the left unitor.** A unitary from `H₀(id) ⊠ H` to `H` is the left
quasi-identity if and only if it commutes with the maps `a` from `H` to vacuum sectors `H₀(F)` that
are linear over `A`, where `H₀(id) ⊠ H₀(F)` goes to `H₀(F)` by the `1 ⊠ 1` isomorphism `Ω` and the
map `c` of vacuum sectors along the collapse. -/
theorem exists_isLeftQuasiIdentity_iff (hΦ : Sector.IsLeftCollapse Φ) (Ω : VacuumFusion O)
    (A : FiniteNet) : ∃ (J : Interval) (hJ : J.IsWhite), ∀ {B : FiniteNet} {D E : Defect A B}
      (H : DefectSector D E) q, IsLeftQuasiIdentity O Φ H q ↔
        ∀ {C : FiniteNet} {F : Defect A C} {σ c} (a : _ →L[ℂ] (O.vacuum F).sector.space),
          IsLeftCollapseIso O Φ F σ → @IsVacuumMap _ _ (O.vacuum _).sector.toBimodule
            (O.vacuum F).sector.toBimodule _ _ σ (O.vacuumIso _) (O.vacuumIso F) c →
          (∀ x, a ∘L H.sector.white J hJ x = (O.vacuum F).sector.white J hJ x ∘L a) → ∀ ξ η,
            a (q ((O.leftFusion _ H).iso ((O.leftFusion _ H).product.tmul ξ η))) =
              c ((Ω.hom _ F).toCLM ((O.leftFusion _ (O.vacuum F)).iso
                ((O.leftFusion _ (O.vacuum F)).product.tmul ξ (a η)))) := by
  obtain ⟨J, hJ, x, hx⟩ := exists_isLeftQuasiIdentity_white O hΦ A
  refine ⟨J, hJ, fun {B D E} H q => ?_⟩
  obtain ⟨q₀, h₀, hq₀⟩ := hx H
  have key : ∀ {C : FiniteNet} {F : Defect A C} {σ c} (a : _ →L[ℂ] (O.vacuum F).sector.space),
      IsLeftCollapseIso O Φ F σ → IsVacuumMap (X := (O.vacuum _).sector.toBimodule)
        (X' := (O.vacuum F).sector.toBimodule) σ (O.vacuumIso _) (O.vacuumIso F) c →
      (∀ x, a ∘L H.sector.white J hJ x = (O.vacuum F).sector.white J hJ x ∘L a) → ∀ ξ η,
        a (q₀ ((O.leftFusion _ H).iso ((O.leftFusion _ H).product.tmul ξ η))) =
          c ((Ω.hom _ F).toCLM ((O.leftFusion _ (O.vacuum F)).iso
            ((O.leftFusion _ (O.vacuum F)).product.tmul ξ (a η)))) :=
    fun {C F σ c} a hσ hc ha ξ η => by
      obtain ⟨p, hp, hpx⟩ := hx (O.vacuum F)
      obtain ⟨_, _, hσ', hc', _, _, h⟩ := exists_left_natural hp Ω
      obtain rfl := hσ.unique hσ'
      obtain rfl := hc.unique hc'
      exact (congrArg a (hq₀ ξ η)).trans ((DFunLike.congr_fun (ha (x ξ)) η).trans
        ((hpx ξ (a η)).symm.trans (DFunLike.congr_fun (h (ContinuousLinearMap.id ℂ _)
          (ContinuousLinearMap.id ℂ _) (fun _ => rfl) (isFusedMap_of_isPairMap
            (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))) _)))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl := h.unique h₀
    exact key
  · obtain rfl : q = q₀ := by
      let V := O.vacuum (Defect.identity A)
      obtain ⟨p, hp, -⟩ := hx V
      obtain ⟨σ, c, hσ, hc, -⟩ := exists_left_natural hp Ω
      obtain ⟨κ, b, hb, hbJ⟩ := exists_resolution (H.sector.white J hJ) (H.sector.white_normal _ _)
        (V.sector.white J hJ) (V.sector.white_normal _ _) fun _ _ => eq_of_white hJ
      refine LinearIsometryEquiv.ext fun w => DFunLike.congr_fun ((O.leftFusion _ H).ext_tmul
        (P := (q : _ →L[ℂ] H.sector.space)) (Q := (q₀ : _ →L[ℂ] H.sector.space))
        fun ξ η => hb.ext fun i => ?_) w
      exact (h (b i) hσ hc (hbJ i) ξ η).trans (key (b i) hσ hc (hbJ i) ξ η).symm
    exact h₀

end Supplements.ConformalNets

end
