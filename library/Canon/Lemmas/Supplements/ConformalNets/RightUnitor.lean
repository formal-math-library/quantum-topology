/-
The right quasi-identity of sectors is the right unitor.
-/
import Canon.Lemmas.Supplements.ConformalNets.LeftUnitor

/-!
# The right quasi-identity is the right unitor

The mirror image of the left one: the right unitor extends the maps `H₀(F) ⊠ H₀(id) → H₀(F)` that
glue two vacuum sectors by the `1 ⊠ 1` isomorphism and collapse the gap, to all sectors `H` on which
the net `B` acts from the right. It commutes with the maps from `H` to vacuum sectors that are
linear over `B`. We show that it is the right quasi-identity.

## Main results

* `Supplements.ConformalNets.exists_isRightQuasiIdentity_black`: every sector has a right
  quasi-identity, given by the same element of the net for all sectors.
* `Supplements.ConformalNets.IsRightQuasiIdentity.unique`: it has only one.
* `Supplements.ConformalNets.exists_isRightQuasiIdentity_iff`: the right quasi-identity is the
  right unitor.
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

/-- The vacuum sector of a net is the standard space over which it is fused, as a left module. -/
theorem exists_vacuum_unitary (O : FieldTheoryResults.ConformalNets.Operations) (B : FiniteNet) :
    ∃ U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space,
      ∀ n w, U ((O.middle B).rep n w) =
        (O.vacuum (Defect.identity B)).sector.secondBimodule.left n (U w) := by
  obtain ⟨C, rfl, -, -⟩ := exists_choices O
  exact ⟨_, (C.isGapUnitRight B).1⟩

/-- **Every sector has a right quasi-identity, given by the same element of the net for all
sectors**: it carries `ξ ⊠ U w` to `x (ξ w)`, where `x` depends on `U` alone. -/
theorem exists_isRightQuasiIdentity_black (O : FieldTheoryResults.ConformalNets.Operations)
    (hΦ : Sector.IsRightCollapse Φ)
    {U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
    (hU : ∀ n w, U ((O.middle B).rep n w) =
      (O.vacuum (Defect.identity B)).sector.secondBimodule.left n (U w)) :
    ∃ (J : Interval) (hJ : J.IsBlack) (x : (B.net.alg J).Elements),
      (J.lo ≤ gluingBlack.lo ∧ gluingBlack.hi ≤ J.hi) ∧
      ∀ {A : FiniteNet} {D E : Defect A B} (H : DefectSector D E), ∃ q,
        IsRightQuasiIdentity O Φ H q ∧
          ∀ ξ w, q ((O.rightFusion H _).iso ((O.rightFusion H _).product.tmul ξ (U w))) =
            H.sector.black J hJ x (ξ.1 w) := by
  obtain ⟨C, rfl, -, -⟩ := exists_choices O
  obtain ⟨s, hs⟩ := C.op.exists_isRightTwist (isGapCollapse_of_isLeftCollapse hΦ)
  have hu : ∀ {A B : FiniteNet} (D : Defect A B), IsRightTwist C.op
      (isGapCollapse_of_isLeftCollapse hΦ) ((C.op.vacuumIso D).symm.trans (s D)) := fun D =>
    (hs D).elim fun _ h => isRightTwist_of_standard h.1 h.2.1 h.2.2
  obtain ⟨M⟩ := nonempty_rightMoves (v := fun _ _ D => (C.op.vacuumIso D).symm.trans (s D)) hu
  obtain ⟨J, hJ, x, ⟨hJ₁, hJ₂⟩, -, hx⟩ := exists_black
    (BiInterval.BlackEmb.incl M.zero_lt_lo M.hi_lt_one.le) (M.element_mem_unitary hu B)
  let V := C.rightGapUnit B
  have hV := (C.isGapUnitRight B).1
  obtain ⟨t, ht⟩ := ((C.op.middle B).mem_commutant ((V.symm : (C.op.vacuum
      (Defect.identity B)).sector.space →L[ℂ] (C.op.middle B).space) ∘L
        (U : (C.op.middle B).space →L[ℂ] _))).1 <| by
    rintro _ ⟨n, rfl⟩
    refine ContinuousLinearMap.ext fun w => V.injective ?_
    show V ((C.op.middle B).rep n (V.symm (U w))) = V (V.symm (U ((C.op.middle B).rep n w)))
    rw [hV, V.apply_symm_apply, V.apply_symm_apply]
    exact (hU n w).symm
  refine ⟨J, hJ, x * B.net.map (Interval.Emb.incl hJ₁ hJ₂) (B.net.map toGluingBlack t),
    ⟨hJ₁, hJ₂⟩, fun {A D E} H => ?_⟩
  obtain ⟨q, hq⟩ := exists_translatedQuasi hV (M.move_mem_unitary (hu D))
    (M.move_mem_unitary (hu E)) H
  refine ⟨q, M.isRightQuasiIdentity hΦ hu hq, fun ξ w => ?_⟩
  obtain ⟨Q, hQ, hqQ⟩ := hq
  have e : U w = V (((C.op.middle B).right t).unop w) := by
    rw [ht]
    exact (V.apply_symm_apply _).symm
  have hξ := DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ.2 t) w
  rw [map_mul, H.sector.black_incl isBlack_gluingBlack hJ, e]
  refine (congrArg q (hQ ξ _).symm).trans ((hqQ _).trans (Eq.trans ?_ (hx H _)))
  exact congrArg₂ (fun y v => H.sector.upper _ isUpper_standard (M.move D)
    ((H.sector.toBimodule.right y).unop v))
      ((E.net.black_oriented _).map_star (M.element B)).symm hξ

/-- Black intervals act faithfully on the vacuum sector of a net. -/
theorem eq_of_black {J : Interval} (hJ : J.IsBlack) {x y : (B.net.alg J).Elements}
    (h : (O.vacuum (Defect.identity B)).sector.black J hJ x =
      (O.vacuum (Defect.identity B)).sector.black J hJ y) : x = y := by
  let K := (O.vacuum (Defect.identity B)).sector
  let I : BiInterval := ⟨⟨-1, J.hi, (neg_one_lt_zero.trans hJ.1).trans J.lt⟩, neg_one_lt_zero,
    hJ.1.trans J.lt, true⟩
  have hI : I.IsUpper := ⟨rfl, show (-2 : ℝ) < -1 by norm_num, hJ.2⟩
  exact B.net.map_injective _ (injective_upper_of_both (O.isVacuum_vacuum _) B.isConformal
    B.isConformal (Defect.identity B).isDefect hI ((K.upper_black hJ hI le_rfl x).trans
      (h.trans (K.upper_black hJ hI le_rfl y).symm)))

/-- A right collapse gives at most one isomorphism of the composite with an identity defect. -/
theorem IsRightCollapseIso.unique {σ σ'} (h : IsRightCollapseIso O Φ D σ)
    (h' : IsRightCollapseIso O Φ D σ') : σ = σ' := by
  obtain ⟨-, l, r, ⟨hl, hr⟩, h₁, h₂⟩ := h
  obtain ⟨-, l', r', ⟨hl', hr'⟩, h₁', h₂'⟩ := h'
  obtain rfl : l = l' :=
    BiInterval.Emb.ext (funext fun t => Subtype.ext ((hl t).trans (hl' t).symm))
  obtain rfl : r = r' :=
    BiInterval.BlackEmb.ext (funext fun t => Subtype.ext ((hr t).trans (hr' t).symm))
  exact NormalStarAlgHom.ext (homFun_eq_of_ranges ((O.fusion D _).generate standard) σ σ'
    (fun x => (h₁ x).trans (h₁' x).symm) fun y => (h₂ y).trans (h₂' y).symm)

/-- **A sector has at most one right quasi-identity.** -/
theorem IsRightQuasiIdentity.unique {H : DefectSector D E} {q q'}
    (h : IsRightQuasiIdentity O Φ H q) (h' : IsRightQuasiIdentity O Φ H q') : q = q' := by
  obtain ⟨σ₁, c₁, hσ₁, hc₁, I, hI, h₁⟩ := exists_right_natural h (vacuumFusion O)
  obtain ⟨σ₂, c₂, hσ₂, hc₂, I', hI', h₂⟩ := exists_right_natural h' (vacuumFusion O)
  obtain rfl := hσ₁.unique hσ₂
  obtain rfl := hc₁.unique hc₂
  let K : BiInterval := ⟨⟨min I.lo I'.lo, max (max I.hi I'.hi) gluingBlack.hi,
    (min_le_left _ _).trans_lt (I.lt.trans_le ((le_max_left _ _).trans (le_max_left _ _)))⟩,
    (min_le_left _ _).trans_lt I.lo_neg,
    I.hi_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _)), true⟩
  have hK : K.IsUpper := ⟨rfl, lt_min hI.2.1 hI'.2.1,
    max_lt (max_lt hI.2.2 hI'.2.2) isBlack_gluingBlack.2⟩
  obtain ⟨κ, b, hb, hbK⟩ := exists_resolution (H.sector.upper K hK) (H.sector.upper_normal _ _)
    ((O.vacuum D).sector.upper K hK) ((O.vacuum D).sector.upper_normal _ _)
    (injective_upper_of_both (O.isVacuum_vacuum D) A.isConformal B.isConformal D.isDefect hK)
  refine LinearIsometryEquiv.ext fun w => hb.ext fun i => ?_
  have hs : CommutesFirst H.sector (O.vacuum D).sector (b i) := fun n =>
    comp_black_of_upper hK (hbK i) isBlack_gluingBlack (le_max_right _ _) _
  have hid : CommutesSecond (O.vacuum (Defect.identity B)).sector
    (O.vacuum (Defect.identity B)).sector (ContinuousLinearMap.id ℂ _) := fun _ => rfl
  obtain ⟨Q, hQ⟩ := exists_isPairMap (O.rightFusion H (Defect.identity B))
    (O.rightFusion (O.vacuum D) _) hs hid
  have hQ' := isFusedMap_of_isPairMap hs hid hQ
  exact DFunLike.congr_fun ((h₁ (b i) _ (comp_upper_incl hK (hbK i) hI (min_le_left _ _)
    ((le_max_left _ _).trans (le_max_left _ _))) hQ').trans
      (h₂ (b i) _ (comp_upper_incl hK (hbK i) hI' (min_le_right _ _)
        ((le_max_right _ _).trans (le_max_left _ _))) hQ').symm) w

/-- **The right quasi-identity is the right unitor.** A unitary from `H ⊠ H₀(id)` to `H` is the
right quasi-identity if and only if it commutes with the maps `a` from `H` to vacuum sectors `H₀(F)`
that are linear over `B`, where `H₀(F) ⊠ H₀(id)` goes to `H₀(F)` by the `1 ⊠ 1` isomorphism `Ω` and
the map `c` of vacuum sectors along the collapse. -/
theorem exists_isRightQuasiIdentity_iff (hΦ : Sector.IsRightCollapse Φ) (Ω : VacuumFusion O)
    (B : FiniteNet) : ∃ (J : Interval) (hJ : J.IsBlack), ∀ {A : FiniteNet} {D E : Defect A B}
      (H : DefectSector D E) q, IsRightQuasiIdentity O Φ H q ↔
        ∀ {C : FiniteNet} {F : Defect C B} {σ c} (a : _ →L[ℂ] (O.vacuum F).sector.space),
          IsRightCollapseIso O Φ F σ → IsVacuumMap (X := (O.vacuum _).sector.toBimodule)
            (X' := (O.vacuum F).sector.toBimodule) σ (O.vacuumIso _) (O.vacuumIso F) c →
          (∀ x, a ∘L H.sector.black J hJ x = (O.vacuum F).sector.black J hJ x ∘L a) →
            ∀ (ξ : (O.middle B).boundedVectors H.sector.firstBimodule)
              (ξ' : (O.middle B).boundedVectors (O.vacuum F).sector.firstBimodule) η,
              (∀ w, ξ'.1 w = a (ξ.1 w)) →
                a (q ((O.rightFusion H _).iso ((O.rightFusion H _).product.tmul ξ η))) =
                  c ((Ω.hom F _).toCLM ((O.rightFusion (O.vacuum F) _).iso
                    ((O.rightFusion (O.vacuum F) _).product.tmul ξ' η))) := by
  obtain ⟨U, hU⟩ := exists_vacuum_unitary O B
  obtain ⟨J, hJ, x, ⟨hJ₁, hJ₂⟩, hx⟩ := exists_isRightQuasiIdentity_black O hΦ hU
  refine ⟨J, hJ, fun {A D E} H q => ?_⟩
  obtain ⟨q₀, h₀, hq₀⟩ := hx H
  have hid : CommutesSecond (O.vacuum (Defect.identity B)).sector
    (O.vacuum (Defect.identity B)).sector (ContinuousLinearMap.id ℂ _) := fun _ => rfl
  have key : ∀ {C : FiniteNet} {F : Defect C B} {σ c} (a : _ →L[ℂ] (O.vacuum F).sector.space),
      IsRightCollapseIso O Φ F σ → IsVacuumMap (X := (O.vacuum _).sector.toBimodule)
        (X' := (O.vacuum F).sector.toBimodule) σ (O.vacuumIso _) (O.vacuumIso F) c →
      (∀ x, a ∘L H.sector.black J hJ x = (O.vacuum F).sector.black J hJ x ∘L a) →
        ∀ (ξ : (O.middle B).boundedVectors H.sector.firstBimodule)
          (ξ' : (O.middle B).boundedVectors (O.vacuum F).sector.firstBimodule) η,
          (∀ w, ξ'.1 w = a (ξ.1 w)) →
            a (q₀ ((O.rightFusion H _).iso ((O.rightFusion H _).product.tmul ξ η))) =
              c ((Ω.hom F _).toCLM ((O.rightFusion (O.vacuum F) _).iso
                ((O.rightFusion (O.vacuum F) _).product.tmul ξ' η))) :=
    fun {C F σ c} a hσ hc ha ξ ξ' η hξ => by
      obtain ⟨p, hp, hpx⟩ := hx (O.vacuum F)
      obtain ⟨_, _, hσ', hc', _, _, h⟩ := exists_right_natural hp Ω
      obtain rfl := hσ.unique hσ'
      obtain rfl := hc.unique hc'
      obtain ⟨w, rfl⟩ := U.surjective η
      exact (congrArg a (hq₀ ξ w)).trans ((DFunLike.congr_fun (ha x) (ξ.1 w)).trans
        ((congrArg _ (hξ w).symm).trans ((hpx ξ' w).symm.trans (DFunLike.congr_fun
          (h (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
            (isFusedMap_of_isPairMap (commutesFirst_id _) hid (isPairMap_id _))) _))))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl := h.unique h₀
    exact key
  · obtain rfl : q = q₀ := by
      let V := O.vacuum (Defect.identity B)
      obtain ⟨p, hp, -⟩ := hx V
      obtain ⟨σ, c, hσ, hc, -⟩ := exists_right_natural hp Ω
      obtain ⟨κ, b, hb, hbJ⟩ := exists_resolution (H.sector.black J hJ) (H.sector.black_normal _ _)
        (V.sector.black J hJ) (V.sector.black_normal _ _) fun _ _ => eq_of_black hJ
      refine LinearIsometryEquiv.ext fun w => DFunLike.congr_fun ((O.rightFusion H _).ext_tmul
        (P := (q : _ →L[ℂ] H.sector.space)) (Q := (q₀ : _ →L[ℂ] H.sector.space))
        fun ξ η => hb.ext fun i => ?_) w
      have hs : ∀ y, b i ∘L (H.sector.firstBimodule.right y).unop =
          (V.sector.firstBimodule.right y).unop ∘L b i := fun y => by
        show b i ∘L H.sector.black _ isBlack_gluingBlack (B.net.map toGluingBlack y) =
          V.sector.black _ isBlack_gluingBlack (B.net.map toGluingBlack y) ∘L b i
        rw [← H.sector.black_incl isBlack_gluingBlack hJ hJ₁ hJ₂,
          ← V.sector.black_incl isBlack_gluingBlack hJ hJ₁ hJ₂, hbJ]
      let ξ' := (O.middle B).boundedVectorsComp (X := H.sector.firstBimodule)
        (X' := V.sector.firstBimodule) (b i) hs ξ
      exact (h (b i) hσ hc (hbJ i) ξ ξ' η fun _ => rfl).trans
        (key (b i) hσ hc (hbJ i) ξ ξ' η fun _ => rfl).symm
    exact h₀

end Supplements.ConformalNets

end
