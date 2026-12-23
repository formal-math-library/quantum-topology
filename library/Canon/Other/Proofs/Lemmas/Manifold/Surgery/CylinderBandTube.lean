import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.BandTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.TQFT.Bordism

/-!
# The tube of a band in the middle of a cylinder

A band of a closed oriented surface times an interval of times about `1 / 2` is a framed knot in
the interior of the cylinder over the surface, framed by the band.

## Main results

* `Canon.exists_cylinderBandTube`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff

namespace Canon

open Link (tubeCover surjective_tubeCover)

/-- A time between `1 / 4` and `3 / 4` for each real number. -/
def middleTime (y : ℝ) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one (1 / 2 + arctan y / (2 * π))

private theorem middleTime_aux (y : ℝ) :
    1 / 2 + arctan y / (2 * π) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  have h1 := neg_pi_div_two_lt_arctan y
  have h2 := arctan_lt_pi_div_two y
  have h3 : -(1 / 4) < arctan y / (2 * π) := by
    rw [lt_div_iff₀ two_pi_pos]; linarith
  have h4 : arctan y / (2 * π) < 1 / 4 := by
    rw [div_lt_iff₀ two_pi_pos]; linarith
  constructor <;> linarith

theorem coe_middleTime (y : ℝ) : (middleTime y : ℝ) = 1 / 2 + arctan y / (2 * π) :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)) (middleTime_aux y)))

theorem middleTime_mem_Ioo (y : ℝ) : (middleTime y : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) :=
  coe_middleTime y ▸ middleTime_aux y

/-- The middle times are a local diffeomorphism. -/
theorem isLocalDiffeomorph_middleTime :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡∂ 1) ∞ middleTime := fun y =>
  ⟨{ toFun := middleTime
     invFun := fun t => tan (2 * π * ((t : ℝ) - 1 / 2))
     source := univ
     target := {t | (t : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4)}
     map_source' := fun y _ => middleTime_mem_Ioo y
     map_target' := fun _ _ => mem_univ _
     left_inv' := fun y _ => by
       show tan (2 * π * ((middleTime y : ℝ) - 1 / 2)) = y
       rw [coe_middleTime, add_sub_cancel_left, mul_div_cancel₀ _ two_pi_pos.ne', tan_arctan]
     right_inv' := fun t ht => Subtype.ext (by
       obtain ⟨h1, h2⟩ := ht
       rw [coe_middleTime, arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
         mul_div_cancel_left₀ _ two_pi_pos.ne']
       ring)
     open_source := isOpen_univ
     open_target := isOpen_Ioo.preimage continuous_subtype_val
     contMDiffOn_toFun := contMDiffOn_projIcc.comp
       (contDiff_const.add (contDiff_arctan.div_const _)).contMDiff.contMDiffOn
       fun y _ => Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
         (middleTime_aux y)
     contMDiffOn_invFun := by
       intro t ht
       obtain ⟨h1, h2⟩ := ht
       have hc : cos (2 * π * ((t : ℝ) - 1 / 2)) ≠ 0 := (cos_pos_of_mem_Ioo
         ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩).ne'
       exact ((((contDiffAt_tan.2 hc).comp (t : ℝ)
         (f := fun u : ℝ => 2 * π * (u - 1 / 2)) (by fun_prop)).contMDiffAt).comp t
           contMDiff_subtypeVal_Icc.contMDiffAt).contMDiffWithinAt },
    mem_univ y, fun _ _ => rfl⟩

variable {X : ClosedOrientedManifold 2} {e : ℝ × ℝ → X.carrier}

/-- A band of the surface has a tube in the middle of the cylinder: a framed knot off the
boundary, over the band, linear in the band's height and monotone in the time. -/
theorem exists_cylinderBandTube (he : IsAnnularBand (𝓡 2) e) :
    ∃ τ : Circle × ℂ → X.carrier × Icc (0 : ℝ) 1,
      IsFramedLinkTubes X.cylinderOrientation (fun _ : Fin 1 => τ) ∧
      range τ ⊆ (collarModel 2).interior (X.carrier × Icc (0 : ℝ) 1) ∧
      range τ ⊆ {p | p.1 ∈ range e ∧ (p.2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4)} ∧
      ∃ ε : ℤˣ, ∀ p : ℝ × ℂ,
        τ (tubeCover p) = (e (p.1, p.2.re), middleTime (((ε : ℤ) : ℝ) * p.2.im)) := by
  set T := bandTube (Prod.map id middleTime) e with hT
  have hcov : ∀ p : ℝ × ℂ, T (tubeCover p) = (e (p.1, p.2.re), middleTime p.2.im) :=
    bandTube_tubeCover he
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (collarModel 2) ∞ T := fun q => by
    obtain ⟨p, rfl⟩ := surjective_tubeCover q
    refine (CircleSurgery.isLocalDiffeomorph_tubeCover p).of_comp_right ?_
    rw [show T ∘ tubeCover = (Prod.map e middleTime) ∘ tubeBandCoord from funext hcov]
    exact (tubeBandCoord.isLocalDiffeomorph p).comp _ _
      ((he.isLocalDiffeomorph _).prodMap (isLocalDiffeomorph_middleTime _))
  have hi : Injective T := fun q q' h => by
    obtain ⟨p, rfl⟩ := surjective_tubeCover q
    obtain ⟨p', rfl⟩ := surjective_tubeCover q'
    rw [hcov, hcov] at h
    obtain ⟨hre, k, hk⟩ := he.injective_mod _ _ (congrArg Prod.fst h)
    have him := congrArg (fun r : X.carrier × Icc (0 : ℝ) 1 => (r.2 : ℝ)) h
    simp only [coe_middleTime] at him
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) (Complex.ext hre ?_)
    · simp only at hk
      rw [hk]
      push_cast
      ring
    · exact arctan_injective (by
        have := add_left_cancel him
        exact (div_left_inj' two_pi_pos.ne').1 this)
  have hsub : range T ⊆ {p | p.1 ∈ range e ∧ (p.2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4)} := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨p, rfl⟩ := surjective_tubeCover q
    rw [hcov]
    exact ⟨mem_range_self _, middleTime_mem_Ioo _⟩
  have hwrap : ∀ τ : Circle × ℂ → X.carrier × Icc (0 : ℝ) 1,
      IsOrientedTube X.cylinderOrientation (coreCircle T) τ → coreCircle τ = coreCircle T →
        IsFramedLinkTubes X.cylinderOrientation (fun _ : Fin 1 => τ) := fun τ h hc =>
    ⟨fun _ => hc ▸ h, fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  have hint : ∀ τ : Circle × ℂ → X.carrier × Icc (0 : ℝ) 1, range τ ⊆ range T →
      range τ ⊆ (collarModel 2).interior (X.carrier × Icc (0 : ℝ) 1) := fun τ h p hp => by
    obtain ⟨-, h1, h2⟩ := hsub (h hp)
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint,
      Icc_isInteriorPoint_interior ⟨by linarith, by linarith⟩⟩
  rcases isOrientedTube_or_discConj (o := X.cylinderOrientation)
      (IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph hi) hl
      (K := coreCircle T) rfl with h | h
  · exact ⟨T, hwrap T h rfl, hint T subset_rfl, hsub, 1, fun p => by simp [hcov]⟩
  · refine ⟨T ∘ discConj, hwrap _ h h.range_core, hint _ (range_comp_subset_range _ _),
      (range_comp_subset_range _ _).trans hsub, -1, fun p => ?_⟩
    show T (tubeCover (p.1, Complex.conjCLE p.2)) = _
    simp [hcov]

end Canon

end
