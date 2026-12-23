/-
A 1–4 move and a bubble with a 2–3 move read in the chart of the two tetrahedra.
-/
import Canon.Lemmas.SpineCalculus.Moves.Addition.Patches
import Canon.Lemmas.SpineCalculus.Moves.BipyramidChart
import Canon.Lemmas.SpineCalculus.Moves.CarryingSides

/-!
# The two moves in the chart of two tetrahedra

In the chart of the two tetrahedra at a face, the tetrahedra after a 1–4 move at the first one and
those after a bubble and a 2–3 move fill the chart, and corresponding points on the boundary of
the chart are the same.

## Main definitions

* `SpineCalculus.additionPlace`, `SpineCalculus.bubblePlace`: the chart coordinates after the two
  moves.

## Main results

* `SpineCalculus.exists_additionPlace_eq`: the chart is filled.
* `SpineCalculus.bubblePlace_eq_of_boundary`: on the boundary the coordinates agree.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus

/-- A point pushed onto the outside of the tent. -/
def liftPoint (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨Bubble.lift a x.1, Bubble.lift_mem x.2 a⟩

/-- A point put into the tent. -/
def tentPoint (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨Bubble.tent a x.1, Bubble.tent_mem x.2 a⟩

/-- Pushing is continuous. -/
theorem continuous_liftPoint (a : Fin 4) : Continuous (liftPoint a) :=
  Continuous.subtype_mk ((Bubble.continuous_lift a).comp continuous_subtype_val) _

/-- Putting into the tent is continuous. -/
theorem continuous_tentPoint (a : Fin 4) : Continuous (tentPoint a) :=
  Continuous.subtype_mk ((Bubble.continuous_tent a).comp continuous_subtype_val) _

/-- Pushing fixes the sides beside the apex. -/
theorem liftPoint_eq_self {a o : Fin 4} (ho : o ≠ a) {x : stdSimplex ℝ (Fin 4)}
    (h : (x : Fin 4 → ℝ) o = 0) : liftPoint a x = x :=
  Subtype.ext (Bubble.lift_eq_self x.2 ho h)

/-- On the side opposite the apex the two agree. -/
theorem tentPoint_eq_liftPoint {a : Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (h : (x : Fin 4 → ℝ) a = 0) : tentPoint a x = liftPoint a x :=
  Subtype.ext (Bubble.tent_eq_lift h)

/-- The coordinates, in the tetrahedron of a 1–4 move, of a point of a new tetrahedron. -/
def centreCoord (a : Fin 4) (q : ↥centreNameᶜ) (x : stdSimplex ℝ (Fin 4)) :
    stdSimplex ℝ (Fin 4) :=
  landing (P := centreName) (fun _ => sideOrder a 0) (fun _ y => y)
    (Patch.backWeights (sideOrders a) (by decide) q x)

/-- The coordinates in a tetrahedron with a pillow on a side of a point of a tetrahedron of the
patch over it. -/
def polePoint (a : Fin 4) (p : ↥poles) : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) :=
  if p = nearPole then tentPoint a else liftPoint a

/-- The coordinates there of a point of a new tetrahedron of the 2–3 move. -/
def pillowCoord (a : Fin 4) (q : ↥polesᶜ) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  landing (P := poles) (fun p => sideOrder a p) (polePoint a)
    (Patch.backWeights (sideOrders a) (by decide) q x)

/-- The single tetrahedron of a 1–4 move agrees with itself. -/
theorem agree_centre (a : Fin 4) :
    Agree (P := centreName) (fun _ => sideOrder a 0) fun _ y => y :=
  fun p q h => absurd (Subtype.ext ((mem_singleton.1 p.2).trans (mem_singleton.1 q.2).symm)) h

/-- The pillow and the pushed tetrahedron agree on their common side. -/
theorem agree_polePoint (a : Fin 4) :
    Agree (P := poles) (fun p => sideOrder a p) (polePoint a) := by
  intro p q hne x y hx hy
  have hnf : (farPole : ↥poles) ≠ nearPole := by decide
  obtain rfl | rfl := eq_nearPole_or_farPole p <;> obtain rfl | rfl := eq_nearPole_or_farPole q
  · exact absurd rfl hne
  · simp only [place_sideOrder_one_zero] at hx
    simp only [corr_sideOrder_one, Perm.one_apply] at hy
    obtain rfl : y = x := Subtype.ext (funext hy)
    simp only [polePoint, if_pos, if_neg hnf]
    exact tentPoint_eq_liftPoint hx
  · simp only [place_sideOrder_zero_one] at hx
    simp only [corr_sideOrder_zero_one, Perm.one_apply] at hy
    obtain rfl : y = x := Subtype.ext (funext hy)
    simp only [polePoint, if_pos, if_neg hnf]
    exact (tentPoint_eq_liftPoint hx).symm
  · exact absurd rfl hne

/-- The coordinates after a 1–4 move are continuous. -/
theorem continuous_centreCoord (a : Fin 4) (q : ↥centreNameᶜ) : Continuous (centreCoord a q) :=
  (continuous_landing (agree_centre a) fun _ => continuous_id).comp
    (((continuous_shift _).comp (continuous_weight (q : Fin 5) _)).subtype_mk _)

/-- The coordinates after a 2–3 move are continuous. -/
theorem continuous_pillowCoord (a : Fin 4) (q : ↥polesᶜ) : Continuous (pillowCoord a q) :=
  (continuous_landing (agree_polePoint a) fun p => by
      unfold polePoint
      split_ifs
      exacts [continuous_tentPoint a, continuous_liftPoint a]).comp
    (((continuous_shift _).comp (continuous_weight (q : Fin 5) _)).subtype_mk _)

/-- Every point of the tetrahedron of a 1–4 move is in a new tetrahedron. -/
theorem exists_centreCoord_eq (a : Fin 4) (y : stdSimplex ℝ (Fin 4)) :
    ∃ q x, centreCoord a q x = y := by
  have hQ : centreNameᶜ.Nonempty := by decide
  have hw := isFlipPoint_weight (P := centreName) centrePole.2 (sideOrder a 0) y
  let u : FlipPoint centreNameᶜ := ⟨_, isFlipPoint_shift hQ hw⟩
  obtain ⟨q, hq, hq0⟩ := u.2.2
  refine ⟨⟨q, hq⟩, piece q (sideOrder a q) u hq0, ?_⟩
  refine landing_weight (agree_centre a) _ centrePole y ?_
  show shift (P := centreNameᶜ) _ (weight q (sideOrder a q) (piece q _ u hq0)) = _
  rw [weight_piece]
  exact shift_shift hQ _ hw

/-- Where a coordinate off `a` vanishes, the weights of a point of a new tetrahedron do not
change, and the centre has weight zero. -/
theorem weights_of_centreCoord_eq_zero {a o : Fin 4} {q : ↥centreNameᶜ}
    {x : stdSimplex ℝ (Fin 4)} (ho : o ≠ a) (h : (centreCoord a q x : Fin 4 → ℝ) o = 0) :
    ∃ v : Fin 5, v ≠ 0 ∧ v ≠ 1 ∧ place 0 (sideOrder a 0) v = o ∧
      weight q (sideOrder a q) x v = 0 ∧ weight q (sideOrder a q) x 0 = 0 ∧
      (Patch.backWeights (sideOrders a) (show centreName.Nonempty by decide) q x).1 =
        weight q (sideOrder a q) x := by
  set u := Patch.backWeights (sideOrders a) (show centreName.Nonempty by decide) q x with hu
  set w := weight q (sideOrder a q) x with hw
  have hw0 := (isFlipPoint_weight q.2 (sideOrder a q) x).1.1
  have hu0 : u.1 0 = 0 := by
    obtain ⟨p, hp, h'⟩ := u.2.2
    rwa [mem_singleton.1 hp] at h'
  set v := name 0 (sideOrder a 0) o with hv
  have hv0 : v ≠ 0 := name_ne _ _ _
  have hv1 : v ≠ 1 := fun e => ho (by
    rw [← place_name 0 (sideOrder a 0) o, ← hv, e, place_sideOrder_zero_one])
  rw [centreCoord, landing_eq (agree_centre a) u centrePole hu0] at h
  have hP' : centreNameᶜᶜ.Nonempty := by decide
  have hl : 0 ≤ least hP' w := least_nonneg hP' hw0
  have hvQ : v ∈ centreNameᶜ := by simpa using hv0
  have h' : w v + (centreNameᶜᶜ.card : ℝ) / centreNameᶜ.card * least hP' w = 0 := by
    have e : u.1 v = shift hP' w v := rfl
    rw [shift, if_pos hvQ] at e
    exact e.symm.trans h
  have hc : (0 : ℝ) < (centreNameᶜᶜ.card : ℝ) / centreNameᶜ.card := by norm_num [card_compl]
  have hwv := hw0 v
  have hl0 : least hP' w = 0 := by
    by_contra hne
    have := mul_pos hc (lt_of_le_of_ne hl (Ne.symm hne))
    linarith
  refine ⟨v, hv0, hv1, place_name _ _ _, ?_, ?_, funext fun i => ?_⟩
  · rw [hl0, mul_zero, add_zero] at h'
    exact h'
  · refine le_antisymm ?_ (hw0 0)
    obtain ⟨i, hi, he⟩ := (centreNameᶜᶜ).exists_mem_eq_inf' hP' w
    obtain rfl : i = 0 := by simpa using hi
    exact (he.symm.trans hl0).le
  · show shift hP' w i = w i
    simp [shift, hl0]

/-- On an outer side a point keeps its coordinates. -/
theorem centreCoord_eq_piece {a : Fin 4} {q : ↥centreNameᶜ} {x : stdSimplex ℝ (Fin 4)}
    (u : FlipPoint centreName) (hu : u.1 = weight q (sideOrder a q) x)
    (hw : (Patch.backWeights (sideOrders a) (show centreName.Nonempty by decide) q x).1 =
      weight q (sideOrder a q) x) (h0 : u.1 0 = 0) :
    centreCoord a q x = piece 0 (sideOrder a 0) u h0 := by
  rw [centreCoord, show Patch.backWeights (sideOrders a) (by decide) q x = u from
    Subtype.ext (hw.trans hu.symm), landing_eq (agree_centre a) u centrePole h0]

/-- Next to the new tetrahedron on the face the coordinates are those of that tetrahedron. -/
theorem centreCoord_frontName {a o : Fin 4} {x : stdSimplex ℝ (Fin 4)} (ho : o ≠ a)
    (h : (centreCoord a frontName x : Fin 4 → ℝ) o = 0) :
    centreCoord a frontName x = x ∧ (x : Fin 4 → ℝ) a = 0 := by
  obtain ⟨v, -, -, -, -, hw0, hw⟩ := weights_of_centreCoord_eq_zero ho h
  let u : FlipPoint centreName :=
    ⟨weight 1 (sideOrder a 1) x, (isFlipPoint_weight frontName.2 (sideOrder a 1) x).1, 0,
      by decide, hw0⟩
  refine ⟨?_, ?_⟩
  · rw [centreCoord_eq_piece u rfl hw hw0]
    refine Subtype.ext (funext fun c => ?_)
    show weight 1 (sideOrder a 1) x (name 0 (sideOrder a 0) c) = _
    have hc : name 1 (sideOrder a 1) c = Equiv.swap 0 1 (name 0 (sideOrder a 0) c) := by
      rw [← name_corr, corr_sideOrder_zero_one, Perm.one_apply]
    refine Eq.trans ?_ (weight_name 1 (sideOrder a 1) x c)
    rw [hc, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact absurd h1 (name_ne _ _ _)
    · rw [h2]; exact (weight_self _ _ _).trans hw0.symm
    · rfl
  · rw [← weight_name 1 (sideOrder a 1) x a]
    conv_lhs => enter [4, 3]; rw [← place_sideOrder_one_zero a]
    rw [name_place _ (by decide)]
    exact hw0

/-- Next to the other new tetrahedra both moves give one point. -/
theorem pillowCoord_eq_centreCoord {a o : Fin 4} {q : ↥centreNameᶜ} {x : stdSimplex ℝ (Fin 4)}
    (hq : (q : Fin 5) ≠ 1) (ho : o ≠ a) (h : (centreCoord a q x : Fin 4 → ℝ) o = 0) :
    pillowCoord a ⟨q, mem_poles_compl hq⟩ x = centreCoord a q x := by
  obtain ⟨v, hv0, hv1, hvo, hwv, hw0, hw⟩ := weights_of_centreCoord_eq_zero ho h
  have hflip := (isFlipPoint_weight q.2 (sideOrder a q) x).1
  let u : FlipPoint poles := ⟨weight q (sideOrder a q) x, hflip, 0, by decide, hw0⟩
  let u' : FlipPoint centreName := ⟨weight q (sideOrder a q) x, hflip, 0, by decide, hw0⟩
  have hu : Patch.backWeights (sideOrders a) (show poles.Nonempty by decide)
      ⟨q, mem_poles_compl hq⟩ x = u :=
    Subtype.ext (shift_eq_self _ hflip.1 (q := 0) (by decide) hw0)
  rw [pillowCoord, hu, landing_eq (agree_polePoint a) u farPole hw0,
    centreCoord_eq_piece u' rfl hw hw0]
  rw [polePoint, if_neg (by decide)]
  refine (liftPoint_eq_self ho ?_).trans rfl
  show weight q (sideOrder a q) x (name 0 (sideOrder a 0) o) = 0
  rw [← hvo, name_place _ hv0]
  exact hwv

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (f : T.Face) (b : Bool)

/-- The side of the tetrahedron of the 1–4 move at the face. -/
abbrev faceSide : T.Tet × Fin 4 :=
  T.side (f, b)

/-- The side glued to it. -/
theorem otherSide_faceSide : otherSide T (faceSide f b) = T.side (f, !b) := by
  cases b <;> simp [faceSide]

/-- The gluing there. -/
theorem sideGluing_faceSide :
    sideGluing T (faceSide f b) = T.gluingPerm (bubbleBase f b) (bubbleApex f b) :=
  sideGluing_eq_gluingPerm T _ _

/-- The chart coordinates of the points after the 1–4 move. -/
def additionPlace : (centrePatch f b).NewTet → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)
  | .inl _ => sideFarHalf (bubbleApex f b) (sideGluing T (faceSide f b))
  | .inr q => sideHalf (bubbleApex f b) ∘ centreCoord (bubbleApex f b) q

/-- The chart coordinates of the corresponding points after the bubble and the 2–3 move. -/
def bubblePlace : (centrePatch f b).NewTet → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)
  | .inl _ => sideFarHalf (bubbleApex f b) (sideGluing T (faceSide f b)) ∘
      liftPoint (bubbleApex f (!b))
  | .inr q => if h : (q : Fin 5) = 1 then
      sideFarHalf (bubbleApex f b) (sideGluing T (faceSide f b)) ∘
        tentPoint (bubbleApex f (!b)) ∘ renamePoint (sideGluing T (faceSide f b))
    else sideHalf (bubbleApex f b) ∘ pillowCoord (bubbleApex f b) ⟨q, mem_poles_compl h⟩

/-- The coordinates in the tetrahedron on the face after the bubble and the 2–3 move. -/
theorem bubblePlace_frontName :
    bubblePlace f b (.inr frontName) = sideFarHalf (bubbleApex f b) (sideGluing T (faceSide f b)) ∘
      tentPoint (bubbleApex f (!b)) ∘ renamePoint (sideGluing T (faceSide f b)) := by
  simp [bubblePlace]

/-- The chart coordinates after the 1–4 move are continuous. -/
theorem continuous_additionPlace : ∀ y, Continuous (additionPlace f b y)
  | .inl _ => continuous_sideFarHalf _ _
  | .inr q => (continuous_sideHalf _).comp (continuous_centreCoord _ q)

/-- Those after the bubble and the 2–3 move are continuous. -/
theorem continuous_bubblePlace : ∀ y, Continuous (bubblePlace f b y)
  | .inl _ => (continuous_sideFarHalf _ _).comp (continuous_liftPoint _)
  | .inr q => by
    unfold bubblePlace
    dsimp only
    split_ifs
    · exact (continuous_sideFarHalf _ _).comp
        ((continuous_tentPoint _).comp (continuous_renamePoint _))
    · exact (continuous_sideHalf _).comp (continuous_pillowCoord _ _)

/-- On the boundary of the chart corresponding points are the same. -/
theorem bubblePlace_eq_of_boundary (y : (centrePatch f b).NewTet) (x : stdSimplex ℝ (Fin 4))
    (h : ∃ i, (additionPlace f b y x : Fin 4 → ℝ) i = 0) :
    bubblePlace f b y x = additionPlace f b y x := by
  have hga : sideGluing T (faceSide f b) (bubbleApex f b) = bubbleApex f (!b) :=
    (sideGluing_apex T (faceSide f b)).trans (congrArg Prod.snd (otherSide_faceSide f b))
  rcases y with u | q
  · obtain ⟨o, ho, h0⟩ := (exists_sideFarHalf_eq_zero_iff _ _ x).1 h
    rw [hga] at ho
    exact congrArg (sideFarHalf _ _) (liftPoint_eq_self ho h0)
  · obtain ⟨o, ho, h0⟩ := (exists_sideHalf_eq_zero_iff _ _).1 h
    by_cases hq : (q : Fin 5) = 1
    · obtain rfl : q = frontName := Subtype.ext hq
      obtain ⟨he, ha⟩ := centreCoord_frontName ho h0
      rw [he] at h0
      rw [bubblePlace_frontName]
      simp only [additionPlace, Function.comp_apply, he]
      have h1 : (renamePoint (sideGluing T (faceSide f b)) x : Fin 4 → ℝ) (bubbleApex f (!b)) =
          0 := by
        rw [← hga]
        exact (congrArg (x : Fin 4 → ℝ) (Equiv.symm_apply_apply _ _)).trans ha
      have h2 : sideGluing T (faceSide f b) o ≠ bubbleApex f (!b) := hga ▸ (Equiv.injective _).ne ho
      rw [tentPoint_eq_liftPoint h1, liftPoint_eq_self h2
        ((congrArg (x : Fin 4 → ℝ) (Equiv.symm_apply_apply _ _)).trans h0),
        sideFarHalf_rename _ _ ha]
    · simp only [bubblePlace, additionPlace, dif_neg hq, Function.comp_apply,
        pillowCoord_eq_centreCoord hq ho h0]

/-- The moved tetrahedra: the new ones and the one across the face. -/
def moved : Set (centrePatch f b).NewTet :=
  {y | Sum.elim (fun u => u.1 = (T.side (f, !b)).1) (fun _ => True) y}

/-- The new tetrahedra after the 1–4 move fill the chart with the one across the face. -/
theorem exists_additionPlace_eq (hT : T.IsQuasiRegular) (z : stdSimplex ℝ (Fin 4)) :
    ∃ y ∈ moved f b, ∃ x, additionPlace f b y x = z := by
  rcases exists_sideHalf_or_sideFarHalf (faceSide f b) z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨q, x, rfl⟩ := exists_centreCoord_eq (bubbleApex f b) y
    exact ⟨.inr q, trivial, x, rfl⟩
  · have hnot : (T.side (f, !b)).1 ∉ Set.range (centrePatch f b).tet := fun ⟨_, hp⟩ => by
      have := bubbleBase_injective hT f hp
      simp at this
    exact ⟨.inl ⟨_, hnot⟩, rfl, y, rfl⟩

variable (hT : T.IsQuasiRegular) [T2Space M]

/-- The chart gives the points after the 1–4 move. -/
theorem sideChart_additionPlace (hQ : (centreTri hT f b).IsQuasiRegular)
    (y : (centrePatch f b).NewTet) (hy : y ∈ moved f b) (x : stdSimplex ℝ (Fin 4)) :
    sideChart hT (faceSide f b) (additionPlace f b y x) = tetMap hQ y x := by
  rcases y with ⟨u, hu⟩ | q
  · obtain rfl : u = (T.side (f, !b)).1 := hy
    refine (sideChart_sideFarHalf hT (faceSide f b) x).trans ?_
    rw [otherSide_faceSide]
    rfl
  · exact (sideChart_sideHalf hT (faceSide f b) _).trans rfl

/-- The pillow tetrahedra read in the tetrahedron of the face. -/
theorem tetMap_pillowTet (p : ↥poles) (x : stdSimplex ℝ (Fin 4)) :
    point (bubbleTri hT f) (isQuasiRegular_bubbleTri hT f).1 (pillowTet f b p) x =
      tetMap hT (bubbleBase f b) (polePoint (bubbleApex f b) p x) := by
  obtain rfl | rfl := eq_nearPole_or_farPole p
  · rw [pillowTet_nearPole, polePoint, if_pos rfl]
    rfl
  · rw [pillowTet_farPole, polePoint, if_neg (by decide)]
    exact congrArg (tetMap hT _) (Subtype.ext (congrFun (bubbleCoord_base hT f b) x.1))

/-- The chart gives the points after the bubble and the 2–3 move. -/
theorem sideChart_bubblePlace (hQ : (pillowTri hT f b).IsQuasiRegular)
    (y : (centrePatch f b).NewTet) (hy : y ∈ moved f b) (x : stdSimplex ℝ (Fin 4)) :
    sideChart hT (faceSide f b) (bubblePlace f b y x) =
      tetMap hQ (pillowEquiv hT f b y) (renamePoint (pillowTurn f b y) x) := by
  rcases y with ⟨u, hu⟩ | q
  · obtain rfl : u = (T.side (f, !b)).1 := hy
    refine (sideChart_sideFarHalf hT (faceSide f b) _).trans ?_
    rw [otherSide_faceSide]
    exact congrArg (tetMap hT _) (Subtype.ext (congrFun (bubbleCoord_base hT f (!b)) x.1).symm)
  · by_cases hq : (q : Fin 5) = 1
    · obtain rfl : q = frontName := Subtype.ext hq
      rw [bubblePlace_frontName]
      simp only [Function.comp_apply]
      refine (sideChart_sideFarHalf hT (faceSide f b) _).trans ?_
      rw [otherSide_faceSide, pillowEquiv_frontName, pillowTurn_frontName, sideGluing_faceSide]
      rfl
    · simp only [bubblePlace, dif_neg hq, Function.comp_apply]
      refine (sideChart_sideHalf hT (faceSide f b) _).trans ?_
      rw [pillowEquiv_inr hT f b hq, pillowTurn_inr f b hq]
      exact (congrArg (fun e => landing (P := poles) (fun p => sideOrder (bubbleApex f b) p) e
        (Patch.backWeights (sideOrders (bubbleApex f b)) (by decide) ⟨q, mem_poles_compl hq⟩ x))
        (funext fun p => funext fun z => tetMap_pillowTet f b hT p z)).symm

/-- The other tetrahedra stay. -/
theorem tetMap_pillowEquiv_of_notMem (hQ : (centreTri hT f b).IsQuasiRegular)
    (hQ' : (pillowTri hT f b).IsQuasiRegular) (y : (centrePatch f b).NewTet)
    (hy : y ∉ moved f b) (x : stdSimplex ℝ (Fin 4)) :
    tetMap hQ' (pillowEquiv hT f b y) (renamePoint (pillowTurn f b y) x) = tetMap hQ y x := by
  rcases y with ⟨u, hu⟩ | q
  · refine congrArg (tetMap hT u) (Subtype.ext ?_)
    show bubbleCoord f (.inl u) x.1 = x.1
    rw [bubbleCoord_other f fun c hc => ?_]
    · rfl
    · obtain rfl | rfl := Bool.eq_or_eq_not c b
      · exact hu ⟨centrePole, hc⟩
      · exact hy hc.symm
  · exact absurd trivial hy

end SpineCalculus

end
