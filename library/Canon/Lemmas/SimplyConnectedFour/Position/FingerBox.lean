/-
Removing the box changes no loop of the complement of two skew planes.
-/
import Canon.Lemmas.SimplyConnectedFour.Position.FingerPush

/-!
# The box carries no loop

Before the push the complement of the two planes is a product with the line of `w`.  Raising `w`
to `5` is a map to the outside of the box, and it is the identity on the loops of the outside:
on loops below the box one compares it with a height which dips under the box, and the two
heights agree on loops moved to `z = 5` or to `y = 5`, which generate.

## Main results

* `SimplyConnectedFour.Finger.bijective_offBox`
-/

open Set Topology FundamentalGroup

noncomputable section

namespace SimplyConnectedFour.Finger

/-- The first three coordinates of the point are outside those of the box. -/
def IsOutside (q : ℂ × ℂ) : Prop := 50 < |q.1.re| ∨ 4 < |q.1.im| ∨ 4 < |q.2.re|

/-- The part of the complement of the planes over the outside of the box. -/
def beside : Set (ℂ × ℂ) := {q | q ∈ offPlanes (fun _ _ => 1) ∧ IsOutside q}

/-- The outside of the box above it or beside it, for `σ = 1`, below or beside it for `σ = -1`. -/
def outsideAbove (σ : ℝ) : Set (ℂ × ℂ) :=
  {q | q ∈ offPlanes (fun _ _ => 1) ∧ (4 < σ * q.2.im ∨ IsOutside q)}

/-- Being outside is an open condition. -/
theorem isOpen_isOutside : IsOpen {q : ℂ × ℂ | IsOutside q} :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst).abs).union
    ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst).abs).union
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd).abs))

/-- Above and beside is open. -/
theorem isOpen_outsideAbove (σ : ℝ) : IsOpen (outsideAbove σ) :=
  isProfile_one.isOpen_offPlanes.inter
    ((isOpen_lt continuous_const ((Complex.continuous_im.comp continuous_snd).const_smul σ)).union
      isOpen_isOutside)

/-- Above or beside is outside. -/
theorem outsideAbove_subset {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : outsideAbove σ ⊆ offBox := by
  rintro q ⟨hq, h⟩
  refine ⟨hq, fun ⟨hx, hy, hz, hw⟩ => ?_⟩
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  rcases h with h | h | h | h
  · rcases hσ with rfl | rfl <;> linarith
  all_goals linarith

/-- Moving `z` to `±5` of its own sign keeps a point off the planes. -/
theorem setZ_mem_offPlanes {q : ℂ × ℂ} (hq : q ∈ offPlanes fun _ _ => 1) {s : ℝ}
    (hs : s ∈ uIcc q.2.re (if 0 ≤ q.2.re then 5 else -5)) :
    setZ q s ∈ offPlanes fun _ _ => 1 :=
  ⟨hq.1, fun h => hq.2 ((sign_move hs).1 h)⟩

/-- Beside the box is path connected. -/
theorem isPathConnected_beside : IsPathConnected beside := by
  have hlev : ∀ (u : ℂ) (c : ℝ), u ≠ 0 → |c| = 5 → ((u, ⟨c, 5⟩) : ℂ × ℂ) ∈ beside :=
    fun u c hu hc => ⟨(mem_offBox_of_abs hu hc).1, Or.inr (Or.inr (by rw [hc]; norm_num))⟩
  refine ⟨_, hlev ⟨1 / 2, 5⟩ 5 (by simp [Complex.ext_iff]) (by norm_num), fun {q} hq =>
    (joinedIn_center (S := beside) (fun q hq s _ => ⟨⟨hq.1.1, hq.1.2⟩, hq.2⟩) (fun q hq _ s hs => ⟨setZ_mem_offPlanes hq.1 hs, ?_⟩)
      hlev (fun s => ⟨(mem_offBox_of_far (by norm_num) 5 s 5).1, Or.inl (by norm_num [pt])⟩)
      hq hq.1.1).symm⟩
  exact hq.2.imp_right fun h => h.imp_right fun h => (sign_move hs).2 h

/-- Above or beside is path connected, and so is below or beside. -/
theorem isPathConnected_outsideAbove {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsPathConnected (outsideAbove σ) := by
  have hsub : beside ⊆ outsideAbove σ := fun q hq => ⟨hq.1, Or.inr hq.2⟩
  have hc : pt (1 / 2) 5 5 5 ∈ beside :=
    ⟨(mem_offBox_of_abs (by simp [Complex.ext_iff]) (by norm_num)).1,
      Or.inr (Or.inl (by norm_num [pt]))⟩
  refine ⟨_, hsub hc, fun {q} hq => JoinedIn.symm ?_⟩
  have hup : 4 < σ * (5 * σ) := by rcases hσ with rfl | rfl <;> norm_num
  have hw : ∀ s ∈ uIcc q.2.im (5 * σ), setW q s ∈ outsideAbove σ := by
    refine fun s hs => ⟨hq.1, hq.2.imp_left fun (h : 4 < σ * q.2.im) => ?_⟩
    show 4 < σ * s
    rw [mem_uIcc] at hs
    rcases hσ with rfl | rfl <;> rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  refine (joinedIn_setW q _ hw).trans ?_
  set c : ℝ := if 0 ≤ q.2.re then 5 else -5
  have hc5 : |c| = 5 := by simp only [c]; split_ifs <;> norm_num
  refine (joinedIn_setZ (S := outsideAbove σ) (setW q (5 * σ)) c fun s hs =>
    ⟨⟨hq.1.1, fun h => hq.1.2 ((sign_move hs).1 h)⟩, Or.inl hup⟩).trans ?_
  exact (isPathConnected_beside.joinedIn _ ⟨(mem_offBox_of_abs hq.1.1 hc5).1,
    Or.inr (Or.inr (show 4 < |c| by rw [hc5]; norm_num))⟩ _ hc).mono hsub

/-- A height under the box, equal to `5` away from it. -/
def dip (q : ℂ × ℂ) : ℝ :=
  -5 + 10 * min 1 (max 0 (max (|q.1.re| - 50) (max (|q.1.im| - 4) (|q.2.re| - 4))))

/-- The dip is continuous. -/
theorem continuous_dip : Continuous dip := by
  unfold dip
  fun_prop

/-- The two halves of the complement of the planes. -/
def half (P : ℝ → Prop) : Set (ℂ × ℂ) := {q | q ∈ offPlanes (fun _ _ => 1) ∧ P q.1.re}

/-- The half about the first plane is path connected. -/
theorem isPathConnected_half_left : IsPathConnected (half fun x => x < 3 / 5) := by
  have mem : ∀ (u : ℂ) (z w : ℝ), u ≠ 0 → u.re < 3 / 5 →
      ((u, ⟨z, w⟩) : ℂ × ℂ) ∈ half fun x => x < 3 / 5 :=
    fun u z w hu hx => ⟨⟨hu, fun _ (he : u.re = 1) => by linarith⟩, hx⟩
  have hne : ∀ x y : ℝ, y ≠ 0 ∨ x ≠ 0 → (⟨x, y⟩ : ℂ) ≠ 0 := fun x y h he => h.elim
    (fun h => h (congrArg Complex.im he)) fun h => h (congrArg Complex.re he)
  refine ⟨pt (1 / 2) 5 5 5, mem ⟨1 / 2, 5⟩ 5 5 (hne _ _ (Or.inr (by norm_num))) (by norm_num),
    fun {q} hq => JoinedIn.symm ?_⟩
  refine (joinedIn_setZ q 5 fun s _ => mem q.1 s q.2.im hq.1.1 hq.2).trans ?_
  refine (joinedIn_setW (setZ q 5) 5 fun s _ => mem q.1 5 s hq.1.1 hq.2).trans ?_
  have hX : ∀ x : ℝ, x < 3 / 5 → ∀ (x' y : ℝ), x' < 3 / 5 → y ≠ 0 →
      JoinedIn (half fun x => x < 3 / 5) (pt x y 5 5) (pt x' y 5 5) := fun x hx x' y hx' hy => by
    refine joinedIn_setX (pt x y 5 5) x' fun s hs => mem ⟨s, y⟩ 5 5 (hne _ _ (Or.inl hy)) ?_
    have hs' : s ∈ uIcc x x' := hs
    rw [mem_uIcc] at hs'
    show s < 3 / 5
    rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  have hY : ∀ x y y' : ℝ, x < 3 / 5 → (x ≠ 0 ∨ (0 < y ∧ 0 < y') ∨ (y < 0 ∧ y' < 0)) →
      JoinedIn (half fun x => x < 3 / 5) (pt x y 5 5) (pt x y' 5 5) := fun x y y' hx h => by
    refine joinedIn_setY (pt x y 5 5) y' fun s hs => mem ⟨x, s⟩ 5 5 (hne _ _ ?_) hx
    have hs' : s ∈ uIcc y y' := hs
    rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inr h
    · exact Or.inl ((lt_min h h').trans_le hs'.1).ne'
    · exact Or.inl (hs'.2.trans_lt (max_lt h h')).ne
  show JoinedIn _ (pt q.1.re q.1.im 5 5) _
  have h0 : q.1.re ≠ 0 ∨ q.1.im ≠ 0 := by
    by_contra! h
    exact hq.1.1 (Complex.ext h.1 h.2)
  rcases lt_trichotomy q.1.im 0 with h | h | h
  · exact (hY _ _ (-5) hq.2 (Or.inr (Or.inr ⟨h, by norm_num⟩))).trans
      ((hX _ hq.2 (-1) (-5) (by norm_num) (by norm_num)).trans
        ((hY (-1) (-5) 5 (by norm_num) (Or.inl (by norm_num))).trans
          (hX (-1) (by norm_num) _ 5 (by norm_num) (by norm_num))))
  · exact (hY _ _ 5 hq.2 (Or.inl (h0.resolve_right (not_not.2 h)))).trans
      (hX _ hq.2 _ 5 (by norm_num) (by norm_num))
  · exact (hY _ _ 5 hq.2 (Or.inr (Or.inl ⟨h, by norm_num⟩))).trans
      (hX _ hq.2 _ 5 (by norm_num) (by norm_num))

/-- The half about the second plane is path connected. -/
theorem isPathConnected_half_right : IsPathConnected (half fun x => 2 / 5 < x) := by
  have hne : ∀ x y : ℝ, 2 / 5 < x → (⟨x, y⟩ : ℂ) ≠ 0 := fun x y h he => by
    have : x = 0 := congrArg Complex.re he
    linarith
  have mem : ∀ x y z w : ℝ, 2 / 5 < x → (z ≠ 0 ∨ x ≠ 1) →
      pt x y z w ∈ half fun x => 2 / 5 < x :=
    fun x y z w hx h => ⟨⟨hne x y hx, fun hz => h.resolve_left (not_not.2 hz)⟩, hx⟩
  refine ⟨pt (1 / 2) 5 5 5, mem _ _ _ _ (by norm_num) (Or.inl (by norm_num)),
    fun {q} hq => JoinedIn.symm ?_⟩
  have hxz : q.2.re ≠ 0 ∨ q.1.re ≠ 1 := or_iff_not_imp_left.2 fun h => hq.1.2 (not_not.1 h)
  refine (joinedIn_setY q 5 fun s _ => mem _ _ _ _ hq.2 hxz).trans ?_
  refine (joinedIn_setW (setY q 5) 5 fun s _ => mem _ _ _ _ hq.2 hxz).trans ?_
  set c : ℝ := if 0 ≤ q.2.re then 5 else -5
  have hc : c ≠ 0 := by simp only [c]; split_ifs <;> norm_num
  refine (joinedIn_setZ (pt q.1.re 5 q.2.re 5) c fun s hs => mem _ _ _ _ hq.2 ?_).trans ?_
  · by_cases h : s = 0
    · exact Or.inr (hq.1.2 ((sign_move hs).1 h))
    · exact Or.inl h
  refine (joinedIn_setX (pt q.1.re 5 c 5) (1 / 2) fun s hs => mem _ _ _ _ ?_ (Or.inl hc)).trans ?_
  · have hs' : s ∈ uIcc q.1.re (1 / 2) := hs
    rw [mem_uIcc] at hs'
    rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith [hq.2]
  exact joinedIn_setZ (pt (1 / 2) 5 c 5) 5 fun s _ =>
    mem _ _ _ _ (by norm_num) (Or.inr (by norm_num))

/-- The meet of the two halves is path connected. -/
theorem isPathConnected_half_inter :
    IsPathConnected ((half fun x => x < 3 / 5) ∩ half fun x => 2 / 5 < x) := by
  have h : ((half fun x => x < 3 / 5) ∩ half fun x => 2 / 5 < x) =
      (fun q : ℂ × ℂ => q.1.re) ⁻¹' Ioo (2 / 5) (3 / 5) := by
    refine Set.ext fun q => ⟨fun hq => ⟨hq.2.2, hq.1.2⟩, fun hq => ?_⟩
    have hoff : q ∈ offPlanes fun _ _ => 1 :=
      ⟨fun h => by have := hq.1; simp [h] at this; norm_num at this,
        fun _ (h : q.1.re = 1) => by have := hq.2; linarith⟩
    exact ⟨⟨hoff, hq.2⟩, hoff, hq.1⟩
  rw [h]
  exact ((convex_Ioo _ _).linear_preimage (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℂ))).isPathConnected
    ⟨pt (1 / 2) 5 5 5, by norm_num [pt]⟩

/-- **Removing the box changes no loop.** -/
theorem bijective_offBox (hbase : pt (1 / 2) 5 5 5 ∈ offBox) :
    Function.Bijective (map (ContinuousMap.inclusion (isProfile_one).offBox_subset)
      ⟨_, hbase⟩) := by
  refine ⟨?_, (isProfile_one.surjective_offBox hbase).2⟩
  set b : offBox := ⟨_, hbase⟩
  set b' : ↥(offPlanes fun _ _ => 1) := ⟨_, isProfile_one.offBox_subset hbase⟩
  let f : C(↥(offPlanes fun _ _ => 1), offBox) :=
    ⟨fun q => ⟨setW q 5, ⟨q.2.1, fun h => q.2.2 h⟩, fun hb => by
      have := hb.2.2.2
      norm_num [setW] at this⟩,
      (continuous_fst.comp continuous_subtype_val |>.prodMk (continuous_mk
        (Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val))
          continuous_const)).subtype_mk _⟩
  have hdip : ∀ q : ℂ × ℂ, ¬ IsOutside q → dip q = -5 := fun q h => by
    simp only [IsOutside, not_or, not_lt] at h
    rw [dip, max_eq_left (by simp only [max_le_iff]; exact ⟨by linarith [h.1],
      by linarith [h.2.1], by linarith [h.2.2]⟩), min_eq_right zero_le_one]
    norm_num
  let g : C(↥(offPlanes fun _ _ => 1), offBox) :=
    ⟨fun q => ⟨setW q (dip q), ⟨q.2.1, fun h => q.2.2 h⟩, fun hb => by
      have := hb.2.2.2
      rw [show (setW q (dip q)).2.im = dip q from rfl, hdip q fun h => ?_] at this
      · norm_num at this
      · rcases h with h | h | h
        exacts [absurd hb.1 (not_le.2 h), absurd hb.2.1 (not_le.2 h),
          absurd hb.2.2.1 (not_le.2 h)]⟩,
      (continuous_fst.comp continuous_subtype_val |>.prodMk (continuous_mk
        (Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val))
          (continuous_dip.comp continuous_subtype_val))).subtype_mk _⟩
  have hf : f b' = b := Subtype.ext rfl
  have hg : g b' = b := Subtype.ext (by
    show setW (pt (1 / 2) 5 5 5) (dip (pt (1 / 2) 5 5 5)) = pt (1 / 2) 5 5 5
    norm_num [dip, pt, setW])
  -- the two heights give one map of loops
  have heq : mapOfEq f hf = mapOfEq g hg := by
    have hagree : ∀ q q' : Path b' b', q.Homotopic q' →
        (∀ t, IsOutside (q' t : ℂ × ℂ)) →
        mapOfEq f hf (fromPath (Path.Homotopic.Quotient.mk q)) =
          mapOfEq g hg (fromPath (Path.Homotopic.Quotient.mk q)) := fun q q' hqq' hout => by
      rw [Path.Homotopic.Quotient.eq.2 hqq']
      refine map_eq_of_segments f g hf hg q' fun t => ?_
      show segment ℝ (setW (q' t) 5) (setW (setW (q' t) 5) (dip (q' t))) ⊆ offBox
      exact segment_setW_subset fun s _ =>
        outsideAbove_subset (Or.inl rfl) ⟨(q' t).2, Or.inr (hout t)⟩
    have hopen : ∀ {P : ℝ → Prop}, IsOpen {x | P x} →
        IsOpen (Subtype.val ⁻¹' half P : Set ↥(offPlanes fun _ _ => 1)) := fun hP =>
      (isProfile_one.isOpen_offPlanes.inter (hP.preimage
        (Complex.continuous_re.comp continuous_fst))).preimage continuous_subtype_val
    have key := eq_top_of_isOpen_union
      (U := (Subtype.val ⁻¹' half (fun x => x < 3 / 5) : Set ↥(offPlanes fun _ _ => 1)))
      (V := Subtype.val ⁻¹' half (fun x => 2 / 5 < x)) (hopen isOpen_Iio) (hopen isOpen_Ioi)
      (eq_univ_of_forall fun q => (lt_or_ge (q : ℂ × ℂ).1.re (3 / 5)).elim
        (fun h => Or.inl ⟨q.2, h⟩) fun h => Or.inr ⟨q.2, by linarith⟩)
      (isPathConnected_half_left.preimage_coe fun q hq => hq.1)
      (isPathConnected_half_right.preimage_coe fun q hq => hq.1)
      (by rw [← preimage_inter]; exact isPathConnected_half_inter.preimage_coe fun q hq => hq.1.1)
      (w := b') ⟨⟨b'.2, by norm_num [b', pt]⟩, b'.2, by norm_num [b', pt]⟩
      ((mapOfEq f hf).eqLocus (mapOfEq g hg)) (fun q hq => ?_) (fun q hq => ?_)
    · exact MonoidHom.ext fun x => (key ▸ Subgroup.mem_top x :)
    · have hc : Continuous fun t => (q t : ℂ × ℂ) := continuous_subtype_val.comp q.continuous
      have hx : ∀ t, (q t : ℂ × ℂ).1.re < 3 / 5 := fun t => (hq t).2
      let q' : Path b' b' :=
        { toFun := fun t => ⟨setZ (q t) 5, (q t).2.1, fun h => absurd h (by norm_num [setZ])⟩
          continuous_toFun := ((continuous_fst.comp hc).prodMk (continuous_mk continuous_const
            (Complex.continuous_im.comp (continuous_snd.comp hc)))).subtype_mk _
          source' := Subtype.ext (by simp only [q.source]; rfl)
          target' := Subtype.ext (by simp only [q.target]; rfl) }
      refine hagree q q' (Path.homotopic_of_segment_subset q q' fun t => segment_setZ_subset
        fun s _ => ⟨(q t).2.1, fun _ (he : (q t : ℂ × ℂ).1.re = 1) => by linarith [hx t]⟩)
        fun t => Or.inr (Or.inr (by norm_num [q', setZ]))
    · have hc : Continuous fun t => (q t : ℂ × ℂ) := continuous_subtype_val.comp q.continuous
      have hx : ∀ t, (2 / 5 : ℝ) < (q t : ℂ × ℂ).1.re := fun t => (hq t).2
      have hne : ∀ t (s : ℝ), (⟨(q t : ℂ × ℂ).1.re, s⟩ : ℂ) ≠ 0 := fun t s h => by
        have : (q t : ℂ × ℂ).1.re = 0 := congrArg Complex.re h
        linarith [hx t]
      let q' : Path b' b' :=
        { toFun := fun t => ⟨setY (q t) 5, hne t 5, (q t).2.2⟩
          continuous_toFun := ((continuous_mk (Complex.continuous_re.comp (continuous_fst.comp hc))
            continuous_const).prodMk (continuous_snd.comp hc)).subtype_mk _
          source' := Subtype.ext (by simp only [q.source]; rfl)
          target' := Subtype.ext (by simp only [q.target]; rfl) }
      refine hagree q q' (Path.homotopic_of_segment_subset q q' fun t => segment_setY_subset
        fun s _ => ⟨hne t s, (q t).2.2⟩) fun t => Or.inr (Or.inl (by norm_num [q', setY]))
  -- the retraction fixes the loops of the outside
  set i := map (ContinuousMap.inclusion isProfile_one.offBox_subset) b
  suffices h : (mapOfEq f hf).comp i = MonoidHom.id (FundamentalGroup offBox b) by
    intro x y hxy
    have hx := DFunLike.congr_fun h x
    have hy := DFunLike.congr_fun h y
    exact hx.symm.trans ((congrArg (mapOfEq f hf) hxy).trans hy)
  have hcover : offBox = outsideAbove 1 ∪ outsideAbove (-1) := by
    refine Subset.antisymm (fun q hq => ?_)
      (union_subset (outsideAbove_subset (Or.inl rfl)) (outsideAbove_subset (Or.inr rfl)))
    by_cases h : IsOutside q
    · exact Or.inl ⟨hq.1, Or.inr h⟩
    simp only [IsOutside, not_or, not_lt] at h
    have hw : 4 < |q.2.im| := by
      by_contra! hw
      exact hq.2 ⟨h.1, h.2.1, h.2.2, hw⟩
    rcases lt_abs.1 hw with hw | hw
    · exact Or.inl ⟨hq.1, Or.inl (by linarith)⟩
    · exact Or.inr ⟨hq.1, Or.inl (by linarith)⟩
  have hmeet : outsideAbove 1 ∩ outsideAbove (-1) = beside := by
    refine Subset.antisymm ?_ fun q hq => ⟨⟨hq.1, Or.inr hq.2⟩, hq.1, Or.inr hq.2⟩
    rintro q ⟨⟨hq, h | h⟩, -, h' | h'⟩
    exacts [absurd h (by linarith), ⟨hq, h'⟩, ⟨hq, h⟩, ⟨hq, h⟩]
  have hout : IsOutside (pt (1 / 2) 5 5 5) := Or.inr (Or.inl (by norm_num [pt]))
  have key := eq_top_of_isOpen_union (U := (Subtype.val ⁻¹' outsideAbove 1 : Set offBox))
    (V := Subtype.val ⁻¹' outsideAbove (-1))
    ((isOpen_outsideAbove 1).preimage continuous_subtype_val)
    ((isOpen_outsideAbove (-1)).preimage continuous_subtype_val)
    (eq_univ_of_forall fun q => hcover.subset q.2)
    ((isPathConnected_outsideAbove (Or.inl rfl)).preimage_coe (outsideAbove_subset (Or.inl rfl)))
    ((isPathConnected_outsideAbove (Or.inr rfl)).preimage_coe (outsideAbove_subset (Or.inr rfl)))
    (by
      rw [← preimage_inter, hmeet]
      exact isPathConnected_beside.preimage_coe
        (fun r hr => outsideAbove_subset (Or.inl rfl) ⟨hr.1, Or.inr hr.2⟩))
    (w := b) ⟨⟨b'.2, Or.inr hout⟩, b'.2, Or.inr hout⟩
    (((mapOfEq f hf).comp i).eqLocus (MonoidHom.id _)) (fun q hq => ?_) (fun q hq => ?_)
  · exact MonoidHom.ext fun x => (key ▸ Subgroup.mem_top x :)
  · show mapOfEq f hf (fromPath (Path.Homotopic.Quotient.mk
      (q.map (ContinuousMap.inclusion isProfile_one.offBox_subset).continuous))) = _
    rw [mapOfEq_apply]
    refine Quotient.sound (Path.homotopic_of_segment_subset
      (((q.map (ContinuousMap.inclusion isProfile_one.offBox_subset).continuous).map
        f.continuous).cast hf.symm hf.symm) q fun t => ?_)
    show segment ℝ (setW (q t) 5) (q t) ⊆ offBox
    rw [segment_symm]
    refine segment_setW_subset fun s hs => outsideAbove_subset (Or.inl rfl)
      ⟨(q t).2.1, (hq t).2.imp_left fun (h : (4 : ℝ) < 1 * (q t : ℂ × ℂ).2.im) => ?_⟩
    show (4 : ℝ) < 1 * s
    rw [mem_uIcc] at hs
    rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  · show mapOfEq f hf (fromPath (Path.Homotopic.Quotient.mk
      (q.map (ContinuousMap.inclusion isProfile_one.offBox_subset).continuous))) = _
    rw [heq, mapOfEq_apply]
    refine Quotient.sound (Path.homotopic_of_segment_subset
      (((q.map (ContinuousMap.inclusion isProfile_one.offBox_subset).continuous).map
        g.continuous).cast hg.symm hg.symm) q fun t => ?_)
    show segment ℝ (setW (q t) (dip (q t))) (q t) ⊆ offBox
    rw [segment_symm]
    refine segment_setW_subset fun s hs => outsideAbove_subset (Or.inr rfl) ⟨(q t).2.1, ?_⟩
    by_cases h : IsOutside (q t : ℂ × ℂ)
    · exact Or.inr h
    refine Or.inl ?_
    have hw : (4 : ℝ) < -1 * (q t : ℂ × ℂ).2.im := ((hq t).2).resolve_right h
    rw [hdip _ h, mem_uIcc] at hs
    show (4 : ℝ) < -1 * s
    rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

end SimplyConnectedFour.Finger
