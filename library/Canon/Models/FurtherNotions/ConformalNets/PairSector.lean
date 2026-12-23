/-
A vacuum sector on which overlapping intervals do not commute.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.FurtherNotions.ConformalNets.CircleArc
import Canon.Lemmas.FurtherNotions.ConformalNets.PairCircle

/-!
# The sector of one-sided points

The net of one-sided points gives an interval all operators on `ℓ²` of the finite sets of its
sites. They act on `ℓ²` of the finite sets of sites of the whole circle, which makes this space
the vacuum sector of the identity defect.

## Main definitions

* `FurtherNotions.PairSector.sector`: the sector.

## Main results

* `FurtherNotions.PairSector.isVacuum_sector`: it is a vacuum sector.
* `FurtherNotions.PairSector.disjoint_of_upper_lower`: intervals around the two defect points that
  commute have disjoint interiors.
-/

open ConformalNet ConformalNet.PairNet GroupVonNeumann VonNeumannAlgebra VonNeumannAlgebra.EllTwo

noncomputable section

namespace FurtherNotions.PairSector

open scoped Classical

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {J : Interval} {I : BiInterval}

theorem lo_of_isUpper (h : I.IsUpper) : I.oriented.lo = I.lo := by simp [BiInterval.oriented, h.1]

theorem hi_of_isUpper (h : I.IsUpper) : I.oriented.hi = I.hi := by simp [BiInterval.oriented, h.1]

theorem lo_of_isLower (h : I.IsLower) : I.oriented.lo = -I.hi := by simp [BiInterval.oriented, h.1]

theorem hi_of_isLower (h : I.IsLower) : I.oriented.hi = -I.lo := by simp [BiInterval.oriented, h.1]

theorem white_lt (h : J.IsWhite) : J.hi - J.lo < 4 := by linarith [h.1, h.2]

theorem black_lt (h : J.IsBlack) : J.hi - J.lo < 4 := by linarith [h.1, h.2]

theorem upper_lt (h : I.IsUpper) : I.oriented.hi - I.oriented.lo < 4 := by
  rw [lo_of_isUpper h, hi_of_isUpper h]
  linarith [h.2.1, h.2.2]

theorem lower_lt (h : I.IsLower) : I.oriented.hi - I.oriented.lo < 4 := by
  rw [lo_of_isLower h, hi_of_isLower h]
  linarith [h.2.1, h.2.2]

/-- `ℓ²` of the finite sets of sites of the circle, as a sector of the identity defect. -/
def sector : Sector (BicolouredNet.identity net) (BicolouredNet.identity net) where
  space := GroupL2 (Finset CircleSite)
  white J h := act (white_lt h) 0
  black J h := act (black_lt h) 0
  upper I h := act (upper_lt h) 0
  lower I h := act (lower_lt h) 2
  white_normal J h := isNormalMap_act _ _
  black_normal J h := isNormalMap_act _ _
  upper_normal I h := isNormalMap_act _ _
  lower_normal I h := isNormalMap_act _ _
  white_incl hJ hK h₁ h₂ x := act_map _ _ _ (fun _ => rfl) (fun _ _ h => h) x
  black_incl hJ hK h₁ h₂ x := act_map _ _ _ (fun _ => rfl) (fun _ _ h => h) x
  upper_incl {I K} hI hK h₁ h₂ x := act_map _ _ _ (fun t => by
      show ((K.sign * (I.sign * (t : ℝ)) + 0 : ℝ) : AddCircle (4 : ℝ)) = _
      simp [BiInterval.sign, hI.1, hK.1])
    ((BiInterval.Emb.isPreserving_oriented _).2 (hI.1.trans hK.1.symm)) x
  lower_incl {I K} hI hK h₁ h₂ x := act_map _ _ _ (fun t => by
      show ((K.sign * (I.sign * (t : ℝ)) + 2 : ℝ) : AddCircle (4 : ℝ)) = _
      simp [BiInterval.sign, hI.1, hK.1])
    ((BiInterval.Emb.isPreserving_oriented _).2 (hI.1.trans hK.1.symm)) x
  upper_white {J I} hJ hI h x := act_map _ _ _ (fun t => by
      show ((I.sign * (t : ℝ) + 0 : ℝ) : AddCircle (4 : ℝ)) = _
      simp [BiInterval.sign, hI.1])
    ((BiInterval.isPreserving_toOriented_comp _).2 (iff_of_true (fun _ _ h => h) hI.1)) x
  upper_black {J I} hJ hI h x := act_map _ _ _ (fun t => by
      show ((I.sign * (t : ℝ) + 0 : ℝ) : AddCircle (4 : ℝ)) = _
      simp [BiInterval.sign, hI.1])
    ((BiInterval.isPreserving_toOriented_comp _).2 (iff_of_true (fun _ _ h => h) hI.1)) x
  lower_white {J I} hJ hI h x := act_map _ _ _ (fun t => by
      show ((I.sign * (-2 - (t : ℝ)) + 2 : ℝ) : AddCircle (4 : ℝ)) = _
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨1, ?_⟩
      simp [BiInterval.sign, hI.1]
      ring)
    ((BiInterval.isPreserving_toOriented_comp _).2 (iff_of_false
      (Interval.Emb.not_isPreserving_reflect (-2 : ℝ) h (by linarith [hJ.1, I.hi_pos]))
      (by rw [hI.1]; decide))) x
  lower_black {J I} hJ hI h x := act_map _ _ _ (fun t => by
      show ((I.sign * (2 - (t : ℝ)) + 2 : ℝ) : AddCircle (4 : ℝ)) = _
      congr 1
      simp [BiInterval.sign, hI.1])
    ((BiInterval.isPreserving_toOriented_comp _).2 (iff_of_false
      (Interval.Emb.not_isPreserving_reflect (2 : ℝ) (by linarith [hJ.2, I.lo_neg]) h)
      (by rw [hI.1]; decide))) x
  white_white_comm hJ hK h x y := act_mul_comm _ _ (by linarith) (by linarith [hJ.1, hK.2]) x y
  black_black_comm hJ hK h x y := act_mul_comm _ _ (by linarith) (by linarith [hJ.1, hK.2]) x y
  white_black_comm hJ hK x y :=
    act_mul_comm _ _ (by linarith [hJ.2, hK.1]) (by linarith [hJ.1, hK.2]) x y
  white_upper_comm hJ hI h x y := act_mul_comm _ _ (by rw [lo_of_isUpper hI]; linarith)
    (by rw [hi_of_isUpper hI]; linarith [hJ.1, hI.2.2]) x y
  black_upper_comm hJ hI h x y := (act_mul_comm _ _ (by rw [hi_of_isUpper hI]; linarith)
    (by rw [lo_of_isUpper hI]; linarith [hJ.2, hI.2.1]) y x).symm
  white_lower_comm hJ hI h x y :=
    act_mul_comm _ _ (by rw [lo_of_isLower hI]; linarith [hJ.2, hI.2.2])
      (by rw [hi_of_isLower hI]; linarith) x y
  black_lower_comm hJ hI h x y :=
    act_mul_comm _ _ (by rw [lo_of_isLower hI]; linarith)
      (by rw [hi_of_isLower hI]; linarith [hJ.1, hI.2.1]) x y
  upper_lower_comm hI hK h₁ h₂ x y :=
    act_mul_comm _ _ (by rw [hi_of_isUpper hI, lo_of_isLower hK]; linarith)
      (by rw [lo_of_isUpper hI, hi_of_isLower hK]; linarith) x y

/-! ### The vacuum -/

/-- The standard half. -/
abbrev half : Interval := BiInterval.standard.oriented

/-- The sites of the lower half, read in the upper one. -/
def below (p : Site half) : CircleSite := (((2 - (p.1.1 : ℝ) : ℝ) : AddCircle (4 : ℝ)), !p.1.2)

theorem half_lo : half.lo = -1 := by simp [BiInterval.oriented, BiInterval.standard]

theorem half_hi : half.hi = 1 := by simp [BiInterval.oriented, BiInterval.standard]

/-- The lower half in its own coordinate. -/
theorem place_comp_site :
    place BiInterval.standard.reverse.oriented 2 ∘ site BiInterval.standard.flip.oriented =
      below := by
  refine funext fun p => Prod.ext (congrArg (fun r : ℝ => (r : AddCircle (4 : ℝ))) ?_) ?_
  · show BiInterval.standard.reverse.sign * (BiInterval.standard.sign * (p.1.1 : ℝ)) + 2 = _
    simp [BiInterval.sign, BiInterval.reverse, BiInterval.standard]
    ring
  · show xor p.1.2 (SmallNets.reverses _) = !p.1.2
    rw [SmallNets.reverses_eq_true (mt (BiInterval.Emb.isPreserving_oriented _).1
      (BiInterval.not_isPreserving_flip _)), Bool.xor_true]

theorem below_injective : Function.Injective below :=
  place_comp_site ▸ (place_injective (lower_lt BiInterval.isLower_standard_reverse) 2).comp
    (site_injective _)

/-- The two halves have all sites of the circle, and none twice. -/
theorem bijective_halves : Function.Bijective (Sum.elim (place half 0) below) := by
  constructor
  · refine (place_injective (upper_lt BiInterval.isUpper_standard) 0).sumElim below_injective
      fun a b e => ?_
    refine notMem_range_place (J := half) (c := 0) (K := BiInterval.standard.reverse.oriented)
      (d := 2) ?_ ?_ _ ⟨a, rfl⟩ ⟨site BiInterval.standard.flip.oriented b, ?_⟩
    · norm_num [BiInterval.oriented, BiInterval.standard, BiInterval.reverse]
    · norm_num [BiInterval.oriented, BiInterval.standard, BiInterval.reverse]
    · exact (congrFun place_comp_site b).trans e.symm
  · have h4 : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
    have hm : ∀ {x : ℝ}, -1 ≤ x → x ≤ 1 → x ∈ half.carrier := fun h h' =>
      ⟨half_lo.trans_le h, h'.trans_eq half_hi.symm⟩
    rintro ⟨q, b⟩
    cases b
    · obtain ⟨t, ht, rfl⟩ := (AddCircle.coe_image_Ioc_eq (4 : ℝ) (-1)).symm ▸ Set.mem_univ q
      rcases le_or_gt t 1 with h | h
      · exact ⟨Sum.inl ⟨(⟨t, hm ht.1.le h⟩, false), nofun, fun _ => half_lo.trans_lt ht.1⟩,
          Prod.ext (congrArg ((↑) : ℝ → AddCircle (4 : ℝ)) (add_zero t)) rfl⟩
      · exact ⟨Sum.inr ⟨(⟨2 - t, hm (by linarith [ht.2]) (by linarith)⟩, true),
          fun _ => (show 2 - t < 1 by linarith).trans_eq half_hi.symm, nofun⟩,
          Prod.ext (congrArg ((↑) : ℝ → AddCircle (4 : ℝ)) (sub_sub_cancel 2 t)) rfl⟩
    · obtain ⟨t, ht, rfl⟩ := (AddCircle.coe_image_Ico_eq (4 : ℝ) (-1)).symm ▸ Set.mem_univ q
      rcases lt_or_ge t 1 with h | h
      · exact ⟨Sum.inl ⟨(⟨t, hm ht.1 h.le⟩, true), fun _ => h.trans_eq half_hi.symm, nofun⟩,
          Prod.ext (congrArg ((↑) : ℝ → AddCircle (4 : ℝ)) (add_zero t)) rfl⟩
      · exact ⟨Sum.inr ⟨(⟨2 - t, hm (by linarith [ht.2]) (by linarith)⟩, false), nofun,
          fun _ => half_lo.trans_lt (by linarith [ht.2])⟩,
          Prod.ext (congrArg ((↑) : ℝ → AddCircle (4 : ℝ)) (sub_sub_cancel 2 t)) rfl⟩

/-- The sector is the vacuum sector. -/
theorem isVacuum_sector : sector.IsVacuum := by
  refine ⟨EllTwo.standard (Finset (Site half)), unitary bijective_halves, fun x ξ => ?_, fun y ξ => ?_⟩
  · exact unitary_amp bijective_halves x.1 ξ
  · refine (unitary_amp_prodComm bijective_halves _ ξ).trans ?_
    refine (DFunLike.congr_fun (amp_split_comp (site_injective BiInterval.standard.flip.oriented)
      (place_injective (lower_lt BiInterval.isLower_standard_reverse) 2) below_injective
      place_comp_site (transpose (conj _) y.1)).symm _).trans ?_
    show _ = amp _ (amp _ (orient (SmallNets.reverses _) y.1)) _
    rw [SmallNets.reverses_eq_true (mt (BiInterval.Emb.isPreserving_oriented _).1
      (BiInterval.not_isPreserving_flip _))]
    rfl

/-! ### Overlapping intervals -/

open CircleArc in
/-- A white interval that commutes with one around the lower defect point does not meet it. -/
theorem disjoint_of_white_lower (hJ : J.IsWhite) (hI : I.IsLower)
    (h : ∀ x y, Commute (sector.white J hJ x) (sector.lower I hI y)) :
    Disjoint (arc J.lo J.hi) (arc (2 - I.hi) (2 - I.lo)) := by
  have h₁ := J.lt
  have h₂ := I.lo_neg
  have h₃ := I.hi_pos
  obtain ⟨h₄, h₅⟩ := id hJ
  obtain ⟨-, h₆, h₇⟩ := id hI
  refine (disjoint_iff h₁ (by linarith) (by linarith) (by linarith)).2 ⟨by linarith,
    not_lt.1 fun hlt => not_commute (white_lt hJ) (lower_lt hI) (p := rightSide le_rfl h₁)
      (q := rightSide (t := J.lo + 2) (by rw [lo_of_isLower hI]; linarith)
        (by rw [hi_of_isLower hI]; linarith)) ?_ h⟩
  refine Prod.ext ?_ rfl
  show ((J.lo + 0 : ℝ) : AddCircle (4 : ℝ)) = ((J.lo + 2 + 2 : ℝ) : AddCircle (4 : ℝ))
  rw [add_zero, add_assoc, show (2 + 2 : ℝ) = 4 by norm_num, AddCircle.coe_add_period]

open CircleArc in
/-- Intervals around the two defect points that commute do not meet. -/
theorem disjoint_of_upper_lower {K : BiInterval} (hI : I.IsUpper) (hK : K.IsLower)
    (h : ∀ x y, Commute (sector.upper I hI x) (sector.lower K hK y)) :
    Disjoint (arc I.lo I.hi) (arc (2 - K.hi) (2 - K.lo)) := by
  have h₁ := I.lo_neg
  have h₂ := I.hi_pos
  have h₃ := K.lo_neg
  have h₄ := K.hi_pos
  obtain ⟨-, h₅, h₆⟩ := id hI
  obtain ⟨-, h₇, h₈⟩ := id hK
  refine (disjoint_iff I.lt (by linarith) (by linarith) (by linarith)).2
    ⟨not_lt.1 fun hlt => not_commute (upper_lt hI) (lower_lt hK) (p := rightSide (t := 2 - K.hi)
        (by rw [lo_of_isUpper hI]; linarith) (by rw [hi_of_isUpper hI]; linarith))
        (q := rightSide (lo_of_isLower hK).le (by rw [hi_of_isLower hK]; linarith)) ?_ h,
      not_lt.1 fun hlt => not_commute (upper_lt hI) (lower_lt hK)
        (p := rightSide (lo_of_isUpper hI).le (by rw [hi_of_isUpper hI]; linarith))
        (q := rightSide (t := I.lo + 2) (by rw [lo_of_isLower hK]; linarith)
          (by rw [hi_of_isLower hK]; linarith)) ?_ h⟩
  · refine Prod.ext (congrArg ((↑) : ℝ → AddCircle (4 : ℝ)) ?_) rfl
    show 2 - K.hi + 0 = -K.hi + 2
    ring
  · refine Prod.ext ?_ rfl
    show ((I.lo + 0 : ℝ) : AddCircle (4 : ℝ)) = ((I.lo + 2 + 2 : ℝ) : AddCircle (4 : ℝ))
    rw [add_zero, add_assoc, show (2 + 2 : ℝ) = 4 by norm_num, AddCircle.coe_add_period]

end FurtherNotions.PairSector
