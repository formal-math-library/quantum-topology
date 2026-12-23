/-
A horizontal fusion over the subset net.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.SubsetDoubled

/-!
# Horizontal fusion over the subset net

The vacuum sector of the identity defect of the subset net, fused with itself, has the functions of
two sets of points that agree along the gluing interval. Around a defect point the left part sees
the one set and the right part the other. Where the two parts overlap they act independently, so
the fusion is no longer the vacuum sector.

## Main results

* `FurtherNotions.Subsets.isHorizontalFusion_doubled`: it is the horizontal fusion.
* `FurtherNotions.Subsets.exists_upper_ne`: the two parts no longer act alike on their overlap.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.SubsetNet FurtherNotions.Diagonal

noncomputable section

namespace FurtherNotions.Subsets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval FieldTheoryResults.ConformalNets.FusionAxioms

/-- **The vacuum sector of the identity defect of the subset net, fused with itself, has the
functions of two sets that agree along the gluing interval.** -/
theorem isHorizontalFusion_doubled :
    Sector.IsHorizontalFusion fusion fusion vacuum vacuum doubled :=
  ⟨gluing, LinearIsometryEquiv.refl ℂ _, fun J _ => actsOnFirst_pullHom (pull J (whiteMap id)),
    fun J _ => actsOnSecond_pullHom (pull J (blackMap id)),
    fun _ _ => actsOnFirst_pairAt fun _ _ => rfl, fun _ _ => actsOnSecond_pairAt _,
    fun _ _ => actsOnFirst_pairAt fun _ _ => rfl, fun _ _ => actsOnSecond_pairAt _⟩

/-- The function that tells whether a set has the point `p`. -/
theorem exists_pointFunction (J : Interval) (p : ℝ) :
    ∃ x : (alg (Index J)).Elements, ∀ s, entry x s = Set.indicator (points s) (fun _ => 1) p := by
  obtain ⟨x, hx, -⟩ := exists_element (fun s : Index J => Set.indicator (points s) (fun _ => 1) p) 1
    fun s => by
      by_cases h : p ∈ points s
      · rw [Set.indicator_of_mem h, norm_one]
      · rw [Set.indicator_of_notMem h, norm_zero]
        exact zero_le_one
  exact ⟨x, hx⟩

/-- Half a circle does not see the point between the white quarters. -/
theorem pairAt_congr {g g' : ℝ → ℝ} (hg : ∀ x > -1, g x = g' x) {I : BiInterval} (h : -1 ≤ I.lo) :
    pairAt g I = pairAt g' I :=
  funext fun c => Prod.ext (Set.ext fun t => by
    have ht : I.sign * (t : ℝ) > -1 := by
      obtain ⟨h₁, h₂⟩ := t.2
      cases hp : I.positive <;>
        simp only [BiInterval.oriented, BiInterval.leftPart, hp, BiInterval.sign] at h₁ h₂ ⊢ <;>
        norm_num at h₁ h₂ ⊢ <;> linarith
    show g (I.sign * t) ∈ points c.1.1 ↔ g' (I.sign * t) ∈ points c.1.1
    rw [hg _ ht]) rfl

/-- The defect point is an interior point of a bicoloured interval. -/
theorem zero_mem_oriented (I : BiInterval) : (0 : ℝ) ∈ Set.Ioo I.oriented.lo I.oriented.hi := by
  have h₁ := I.lo_neg
  have h₂ := I.hi_pos
  cases h : I.positive <;> simp [oriented, h, h₁, h₂]

/-- An interval around a defect point sees whether a set has the point `0`. -/
theorem zero_mem_points_pullLower {I : BiInterval} {s : Half} :
    (0 : ℝ) ∈ points (pullLower id id I s) ↔ (0 : ℝ) ∈ points s := by
  have h0 : lowerMap id id (I.sign * 0) = 0 := by
    rw [mul_zero]
    exact lowerMap_id_self (by norm_num) one_pos
  refine ⟨fun ⟨x, hx, h⟩ => ?_, fun h => ⟨⟨0, zero_mem_oriented I⟩, ?_, rfl⟩⟩
  · have hx' : lowerMap id id (I.sign * x) ∈ points s := hx
    rwa [h, h0] at hx'
  · show lowerMap id id (I.sign * 0) ∈ points s
    rwa [h0]

/-- Sectors whose coordinates agree beyond the point between the white quarters have the same halves
of the circle. -/
theorem exists_unitary_halves {g w g' w' : ℝ → ℝ} (h : ∀ x < 0, g x = w x)
    (h' : ∀ x > -2, g (-2 - x) = w x) (k : ∀ x < 0, g' x = w' x)
    (k' : ∀ x > -2, g' (-2 - x) = w' x) (hg : ∀ x > -1, g x = g' x) :
    ∃ V : (gluedSector g w h h').space ≃ₗᵢ[ℂ] (gluedSector g' w' k k').space,
      (∀ x v, V ((gluedSector g w h h').upper _ isUpper_standard x v) =
        (gluedSector g' w' k k').upper _ isUpper_standard x (V v)) ∧
      ∀ x v, V ((gluedSector g w h h').lower _ isLower_standard_reverse x v) =
        (gluedSector g' w' k k').lower _ isLower_standard_reverse x (V v) :=
  ⟨LinearIsometryEquiv.refl ℂ (lp (fun _ : Glued => ℂ) 2),
    fun x v => congrArg (fun r => toOp (pullHom r x) v) (pairAt_congr hg (I := standard) le_rfl),
    fun x v => congrArg (fun r => toOp (pullHom r x) v)
      (pairAt_congr hg (I := standard.reverse) le_rfl)⟩

/-- **Both halves of the circle act alike on the sectors `doubled` and `marked`.** -/
theorem exists_unitary_marked : ∃ V : doubled.space ≃ₗᵢ[ℂ] marked.space,
    (∀ x v, V (doubled.upper _ isUpper_standard x v) = marked.upper _ isUpper_standard x (V v)) ∧
      ∀ x v, V (doubled.lower _ isLower_standard_reverse x v) =
        marked.lower _ isLower_standard_reverse x (V v) :=
  exists_unitary_halves _ _ _ _ fun _ hx => (if_neg hx.ne').symm

/-- **The point between the white quarters acts on `marked` and not on `doubled`.** -/
theorem exists_white_ne :
    ∃ (J : Interval) (hJ : J.IsWhite) (x : (net.alg J).Elements),
      doubled.white J hJ x = 0 ∧ marked.white J hJ x ≠ 0 := by
  let J : Interval := ⟨-3 / 2, -1 / 2, by norm_num⟩
  obtain ⟨x, hx⟩ := exists_pointFunction J (-1)
  refine ⟨J, ⟨by norm_num [J], by norm_num [J]⟩, x, ?_, fun h => ?_⟩
  · refine congrArg toOp (ext_entry (x := pullHom (fun c : Glued => pull J (whiteMap id) c.1.1) x)
      (y := 0) fun c => ?_)
    have hc : (-1 : ℝ) ∉ points (pull J (whiteMap id) c.1.1) := by
      rintro ⟨y, ⟨z, -, hz⟩, hy⟩
      have hz' : (-1 : ℝ) < z := z.2.1
      rw [hz, hy, whiteMap, if_pos le_rfl] at hz'
      norm_num at hz'
    rw [entry_pullHom, hx, Set.indicator_of_notMem hc]
    rfl
  · obtain ⟨c, hc⟩ := pairOfFibre_surjective
      (({⟨0, zero_mem_oriented _⟩} : Set (Point (leftPart BiInterval.standard).oriented)),
        (∅ : Set (Point (rightPart BiInterval.standard).oriented)))
    have h₀ : (0 : ℝ) ∈ points c.1.1 := zero_mem_points_pullLower (I := standard.leftPart).1 (by
      rw [show pullLower id id standard.leftPart c.1.1 = _ from congrArg Prod.fst hc]
      exact ⟨_, rfl, rfl⟩)
    have h₁ : (-1 : ℝ) ∈ points (pull J (fun x => if x = -1 then 0 else whiteMap id x) c.1.1) :=
      ⟨⟨-1, by norm_num [J]⟩, show (if (-1 : ℝ) = -1 then 0 else whiteMap id (-1)) ∈ points c.1.1 by
        rwa [if_pos rfl], rfl⟩
    have e : entry (pullHom (fun c : Glued => pull J (fun x => if x = -1 then 0 else whiteMap id x)
        c.1.1) x) c = 0 :=
      congrArg (fun T : lp (fun _ : Glued => ℂ) 2 →L[ℂ] lp (fun _ : Glued => ℂ) 2 =>
        T (lp.single 2 c (1 : ℂ)) c) h
    rw [entry_pullHom, hx, Set.indicator_of_mem h₁] at e
    exact one_ne_zero e

/-- **Where the two parts of the upper half circle overlap they act alike on the vacuum sector and
independently on its fusion with itself.** -/
theorem exists_upper_ne : ∃ x y, vacuum.upper _ BiInterval.isUpper_leftPart x =
      vacuum.upper _ BiInterval.isUpper_rightPart y ∧
    doubled.upper _ isUpper_standard (fusion.left _ x) ≠
      doubled.upper _ isUpper_standard (fusion.right _ y) := by
  obtain ⟨x, hx⟩ := exists_pointFunction standard.leftPart.oriented 0
  obtain ⟨y, hy⟩ := exists_pointFunction standard.rightPart.oriented 0
  refine ⟨x, y, congrArg toOp (ext_entry (x := pullHom (pullLower id id standard.leftPart) x)
    (y := pullHom (pullLower id id standard.rightPart) y) fun s => ?_), fun h => ?_⟩
  · rw [entry_pullHom, entry_pullHom, hx, hy]
    by_cases h : (0 : ℝ) ∈ points s
    · rw [Set.indicator_of_mem (zero_mem_points_pullLower.2 h),
        Set.indicator_of_mem (zero_mem_points_pullLower.2 h)]
    · rw [Set.indicator_of_notMem (mt zero_mem_points_pullLower.1 h),
        Set.indicator_of_notMem (mt zero_mem_points_pullLower.1 h)]
  · obtain ⟨c, hc⟩ := pairOfFibre_surjective
      (({⟨0, zero_mem_oriented _⟩} : Set (Point (leftPart BiInterval.standard).oriented)),
        (∅ : Set (Point (rightPart BiInterval.standard).oriented)))
    have h' : entry (pullHom (pairOf BiInterval.standard) (fusion.left _ x)) c =
        entry (pullHom (pairOf BiInterval.standard) (fusion.right _ y)) c :=
      congrArg (fun T : lp (fun _ : Glued => ℂ) 2 →L[ℂ] lp (fun _ : Glued => ℂ) 2 =>
        T (lp.single 2 c (1 : ℂ)) c) h
    have h₁ : entry (pullHom (pairOf BiInterval.standard) (fusion.left _ x)) c =
        entry x (pairOfFibre c).1 := (entry_pullHom _ _ c).trans (entry_pullHom Prod.fst x _)
    have h₂ : entry (pullHom (pairOf BiInterval.standard) (fusion.right _ y)) c =
        entry y (pairOfFibre c).2 := (entry_pullHom _ _ c).trans (entry_pullHom Prod.snd y _)
    rw [h₁, h₂, hx, hy, hc] at h'
    have h₃ : (0 : ℝ) ∈ points (J := (leftPart BiInterval.standard).oriented)
        ({⟨0, zero_mem_oriented _⟩} : Set (Point (leftPart BiInterval.standard).oriented)) :=
      ⟨_, rfl, rfl⟩
    have h₄ : (0 : ℝ) ∉ points (J := (rightPart BiInterval.standard).oriented)
        (∅ : Set (Point (rightPart BiInterval.standard).oriented)) := fun ⟨_, h, _⟩ => h
    rw [Set.indicator_of_mem h₃, Set.indicator_of_notMem h₄] at h'
    exact one_ne_zero h'

end FurtherNotions.Subsets

end
