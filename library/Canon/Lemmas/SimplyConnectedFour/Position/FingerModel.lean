/-
The model of a finger between two planes in four space.
-/
import Canon.Lemmas.SimplyConnectedFour.Position.UnionLoops
import Mathlib.Analysis.Complex.Convex

/-!
# Coordinates for the model of a finger

In `ℂ × ℂ`, with real coordinates `(x, y, z, w)`, one surface is the plane `x = y = 0` and the
other `x = 1, z = 0`.  Pushing the second over a box replaces it by a graph `x = k (y, w), z = 0`,
equal to the first position outside the box.  Outside the box both complements are one set,
`offBox`, which is path connected.

## Main definitions

* `SimplyConnectedFour.Finger.IsProfile`: the functions `k`.
* `SimplyConnectedFour.Finger.offPlanes`, `SimplyConnectedFour.Finger.offBox`: the complements.

## Main results

* `SimplyConnectedFour.Finger.joinedIn_center`: paths to the base point.
* `SimplyConnectedFour.Finger.isPathConnected_offBox`: the outside is path connected.
-/

open Set Topology unitInterval

noncomputable section

namespace SimplyConnectedFour.Finger

/-- The point with given real coordinates. -/
def pt (x y z w : ℝ) : ℂ × ℂ := (⟨x, y⟩, ⟨z, w⟩)

/-- The point with first coordinate changed. -/
def setX (q : ℂ × ℂ) (s : ℝ) : ℂ × ℂ := (⟨s, q.1.im⟩, q.2)

/-- The point with second coordinate changed. -/
def setY (q : ℂ × ℂ) (s : ℝ) : ℂ × ℂ := (⟨q.1.re, s⟩, q.2)

/-- The point with third coordinate changed. -/
def setZ (q : ℂ × ℂ) (s : ℝ) : ℂ × ℂ := (q.1, ⟨s, q.2.im⟩)

/-- The point with fourth coordinate changed. -/
def setW (q : ℂ × ℂ) (s : ℝ) : ℂ × ℂ := (q.1, ⟨q.2.re, s⟩)

/-- A plane point from two continuous coordinates is continuous. -/
theorem continuous_mk {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a => (⟨f a, g a⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

/-- A move in the third coordinate stays in a set along the whole segment. -/
theorem segment_setZ_subset {S : Set (ℂ × ℂ)} {q : ℂ × ℂ} {c : ℝ}
    (h : ∀ s ∈ uIcc q.2.re c, setZ q s ∈ S) : segment ℝ q (setZ q c) ⊆ S := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have he : a • q + b • setZ q c = setZ q (a * q.2.re + b * c) := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [setZ]
    · rw [← Complex.real_smul, ← Complex.real_smul, ← add_smul, hab, one_smul]
    · rw [← add_mul, hab, one_mul]
  rw [he]
  exact h _ ((convex_uIcc _ _) left_mem_uIcc right_mem_uIcc ha hb hab)

/-- A move in the fourth coordinate stays in a set along the whole segment. -/
theorem segment_setW_subset {S : Set (ℂ × ℂ)} {q : ℂ × ℂ} {c : ℝ}
    (h : ∀ s ∈ uIcc q.2.im c, setW q s ∈ S) : segment ℝ q (setW q c) ⊆ S := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have he : a • q + b • setW q c = setW q (a * q.2.im + b * c) := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [setW]
    · rw [← Complex.real_smul, ← Complex.real_smul, ← add_smul, hab, one_smul]
    · rw [← add_mul, hab, one_mul]
  rw [he]
  exact h _ ((convex_uIcc _ _) left_mem_uIcc right_mem_uIcc ha hb hab)

/-- A move in the second coordinate stays in a set along the whole segment. -/
theorem segment_setY_subset {S : Set (ℂ × ℂ)} {q : ℂ × ℂ} {c : ℝ}
    (h : ∀ s ∈ uIcc q.1.im c, setY q s ∈ S) : segment ℝ q (setY q c) ⊆ S := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have he : a • q + b • setY q c = setY q (a * q.1.im + b * c) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [setY]
    · rw [← add_mul, hab, one_mul]
    · rw [← Complex.real_smul, ← Complex.real_smul, ← add_smul, hab, one_smul]
  rw [he]
  exact h _ ((convex_uIcc _ _) left_mem_uIcc right_mem_uIcc ha hb hab)

/-- A path along the first coordinate. -/
theorem joinedIn_setX {S : Set (ℂ × ℂ)} (q : ℂ × ℂ) (c : ℝ)
    (h : ∀ s ∈ uIcc q.1.re c, setX q s ∈ S) : JoinedIn S q (setX q c) := by
  simpa [setX] using joinedIn_image_uIcc (f := setX q)
    ((continuous_mk continuous_id continuous_const).prodMk continuous_const) h

/-- A path along the second coordinate. -/
theorem joinedIn_setY {S : Set (ℂ × ℂ)} (q : ℂ × ℂ) (c : ℝ)
    (h : ∀ s ∈ uIcc q.1.im c, setY q s ∈ S) : JoinedIn S q (setY q c) := by
  simpa [setY] using joinedIn_image_uIcc (f := setY q)
    ((continuous_mk continuous_const continuous_id).prodMk continuous_const) h

/-- A path along the third coordinate. -/
theorem joinedIn_setZ {S : Set (ℂ × ℂ)} (q : ℂ × ℂ) (c : ℝ)
    (h : ∀ s ∈ uIcc q.2.re c, setZ q s ∈ S) : JoinedIn S q (setZ q c) := by
  simpa [setZ] using joinedIn_image_uIcc (f := setZ q)
    (continuous_const.prodMk (continuous_mk continuous_id continuous_const)) h

/-- A path along the fourth coordinate. -/
theorem joinedIn_setW {S : Set (ℂ × ℂ)} (q : ℂ × ℂ) (c : ℝ)
    (h : ∀ s ∈ uIcc q.2.im c, setW q s ∈ S) : JoinedIn S q (setW q c) := by
  simpa [setW] using joinedIn_image_uIcc (f := setW q)
    (continuous_const.prodMk (continuous_mk continuous_const continuous_id)) h

/-- A profile: the first coordinate of the moved plane over its own coordinates, equal to one off
the shadow of the box and of absolute value at most one. -/
structure IsProfile (k : ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous (Function.uncurry k)
  abs_le : ∀ y w, |k y w| ≤ 1
  eq_one : ∀ y w, 4 < |y| ∨ 4 < |w| → k y w = 1

/-- The constant profile of the plane before the move. -/
theorem isProfile_one : IsProfile fun _ _ => 1 :=
  ⟨continuous_const, fun _ _ => by simp, fun _ _ _ => rfl⟩

/-- The box which holds the move. -/
def box : Set (ℂ × ℂ) := {q | |q.1.re| ≤ 50 ∧ |q.1.im| ≤ 4 ∧ |q.2.re| ≤ 4 ∧ |q.2.im| ≤ 4}

/-- The complement of the plane `x = y = 0` and of the graph of a profile. -/
def offPlanes (k : ℝ → ℝ → ℝ) : Set (ℂ × ℂ) :=
  {q | q.1 ≠ 0 ∧ (q.2.re = 0 → q.1.re ≠ k q.1.im q.2.im)}

/-- The complement outside the box. -/
def offBox : Set (ℂ × ℂ) := offPlanes (fun _ _ => 1) \ box

/-- The box is compact. -/
theorem isCompact_box : IsCompact box := by
  have : box = (Complex.equivRealProdCLM ⁻¹' (Icc (-50) 50 ×ˢ Icc (-4) 4)) ×ˢ
      (Complex.equivRealProdCLM ⁻¹' (Icc (-4) 4 ×ˢ Icc (-4) 4)) := by
    ext q
    simp only [box, mem_ofPred_eq, mem_prod, mem_preimage, Complex.equivRealProdCLM_apply, mem_Icc,
      abs_le]
    tauto
  rw [this]
  exact (Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2
    (isCompact_Icc.prod isCompact_Icc)).prod
      (Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2
        (isCompact_Icc.prod isCompact_Icc))

variable {k : ℝ → ℝ → ℝ}

/-- The complement of a graph is open. -/
theorem IsProfile.isOpen_offPlanes (hk : IsProfile k) : IsOpen (offPlanes k) := by
  have hc : Continuous fun q : ℂ × ℂ => k q.1.im q.2.im :=
    hk.continuous.comp ((Complex.continuous_im.comp continuous_fst).prodMk
      (Complex.continuous_im.comp continuous_snd))
  have : offPlanes k = {q | q.1 ≠ 0} ∩
      ({q : ℂ × ℂ | q.2.re ≠ 0} ∪ {q | q.1.re ≠ k q.1.im q.2.im}) := by
    ext q
    simp [offPlanes, imp_iff_not_or]
  rw [this]
  exact (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun (Complex.continuous_re.comp continuous_snd) continuous_const).union
      (isOpen_ne_fun (Complex.continuous_re.comp continuous_fst) hc))

/-- The outside is open. -/
theorem isOpen_offBox : IsOpen offBox :=
  isProfile_one.isOpen_offPlanes.sdiff isCompact_box.isClosed

/-- Outside the box all profiles have the same complement. -/
theorem IsProfile.offPlanes_diff_box (hk : IsProfile k) : offPlanes k \ box = offBox := by
  refine Set.ext fun q => and_congr_left fun hb => and_congr_right fun _ => ?_
  by_cases h : 4 < |q.1.im| ∨ 4 < |q.2.im|
  · rw [hk.eq_one _ _ h]
  · push Not at h
    refine forall_congr' fun hz => ?_
    have hx : 50 < |q.1.re| := by
      by_contra! hx
      exact hb ⟨hx, h.1, by simp [hz], h.2⟩
    constructor <;> intro _ he <;> rw [he] at hx
    · norm_num at hx
    · exact absurd hx (not_lt.2 ((hk.abs_le _ _).trans (by norm_num)))

/-- The outside lies in the complement for every profile. -/
theorem IsProfile.offBox_subset (hk : IsProfile k) : offBox ⊆ offPlanes k :=
  hk.offPlanes_diff_box ▸ sdiff_subset

/-- Within a height `z = c`, `w = 5` the punctured plane is connected. -/
theorem joinedIn_height {S : Set (ℂ × ℂ)} {c : ℝ}
    (h : ∀ u : ℂ, u ≠ 0 → ((u, ⟨c, 5⟩) : ℂ × ℂ) ∈ S) {u : ℂ} (hu : u ≠ 0) (x y : ℝ)
    (hxy : x ≠ 0 ∨ y ≠ 0) : JoinedIn S (u, ⟨c, 5⟩) (pt x y c 5) := by
  refine (((isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (0 : ℂ)).prod
      (isPathConnected_singleton (⟨c, 5⟩ : ℂ))).joinedIn (u, ⟨c, 5⟩) ⟨hu, rfl⟩
        ((⟨x, y⟩ : ℂ), ⟨c, 5⟩) ⟨?_, rfl⟩).mono ?_
  · simp [Complex.ext_iff]; tauto
  · rintro ⟨v, e⟩ ⟨hv, rfl⟩
    exact h v hv

/-- A number between `z` and `±5` of the same sign lies at least as far out as the nearer. -/
theorem sign_move {z s : ℝ} (hs : s ∈ uIcc z (if 0 ≤ z then 5 else -5)) :
    (s = 0 → z = 0) ∧ (4 < |z| → 4 < |s|) := by
  split_ifs at hs with hz
  · rw [mem_uIcc] at hs
    rw [abs_of_nonneg hz, abs_of_nonneg (by rcases hs with ⟨a, -⟩ | ⟨a, -⟩ <;> linarith)]
    exact ⟨fun h => by rcases hs with ⟨a, -⟩ | ⟨a, -⟩ <;> linarith,
      fun h => by rcases hs with ⟨a, -⟩ | ⟨a, -⟩ <;> linarith⟩
  · push Not at hz
    rw [mem_uIcc] at hs
    rw [abs_of_neg hz, abs_of_neg (by rcases hs with ⟨-, a⟩ | ⟨-, a⟩ <;> linarith)]
    exact ⟨fun h => by rcases hs with ⟨-, a⟩ | ⟨-, a⟩ <;> linarith,
      fun h => by rcases hs with ⟨-, a⟩ | ⟨-, a⟩ <;> linarith⟩

/-- **Paths to the base point.**  In a subset of the outside which is stable under the moves used,
every point is joined to `(1/2, 5, 5, 5)`. -/
theorem joinedIn_center {S : Set (ℂ × ℂ)}
    (hW : ∀ q ∈ S, ∀ s ∈ uIcc q.2.im 5, setW q s ∈ S)
    (hZ : ∀ q ∈ S, q.2.im = 5 → ∀ s ∈ uIcc q.2.re (if 0 ≤ q.2.re then 5 else -5), setZ q s ∈ S)
    (hP : ∀ (u : ℂ) (c : ℝ), u ≠ 0 → |c| = 5 → ((u, ⟨c, 5⟩) : ℂ × ℂ) ∈ S)
    (hside : ∀ s : ℝ, pt 100 5 s 5 ∈ S) {q : ℂ × ℂ} (hq : q ∈ S) (hq1 : q.1 ≠ 0) :
    JoinedIn S q (pt (1 / 2) 5 5 5) := by
  have h1 := hW q hq
  refine (joinedIn_setW q 5 h1).trans ?_
  have hq' : setW q 5 ∈ S := h1 5 right_mem_uIcc
  refine (joinedIn_setZ (setW q 5) _ (hZ _ hq' rfl)).trans ?_
  set c : ℝ := if 0 ≤ (setW q 5).2.re then 5 else -5
  have hc : |c| = 5 := by
    simp only [c]
    split_ifs <;> norm_num
  refine (joinedIn_height (fun u hu => hP u c hu hc) hq1 100 5 (Or.inr (by norm_num))).trans ?_
  refine (?_ : JoinedIn S (pt 100 5 c 5) (pt 100 5 5 5)).trans ?_
  · have h := joinedIn_setZ (pt 100 5 c 5) 5 (S := S) fun s _ => hside s
    simpa [setZ, pt] using h
  · exact joinedIn_height (fun u hu => hP u 5 hu (by norm_num)) (by simp [Complex.ext_iff]) _ _
      (Or.inl (by norm_num))

/-- **The outside is path connected.** -/
theorem isPathConnected_offBox : IsPathConnected offBox := by
  refine ⟨pt (1 / 2) 5 5 5, ⟨⟨by simp [pt, Complex.ext_iff], fun h => absurd h (by simp [pt])⟩,
    fun h => absurd h.2.1 (by norm_num [pt])⟩, fun {q} hq => JoinedIn.symm ?_⟩
  refine (joinedIn_setZ q _ fun s hs => ?_).trans ?_ (y := setZ q (if 0 ≤ q.2.re then 5 else -5))
  · obtain ⟨h0, h4⟩ := sign_move hs
    refine ⟨⟨hq.1.1, fun h => hq.1.2 (h0 h)⟩, fun hb => hq.2 ⟨hb.1, hb.2.1, ?_, hb.2.2.2⟩⟩
    by_contra! hz
    exact absurd hb.2.2.1 (not_le.2 (h4 hz))
  have hfar : ∀ c : ℝ, |c| = 5 → ∀ u : ℂ, u ≠ 0 → ∀ w : ℝ, ((u, ⟨c, w⟩) : ℂ × ℂ) ∈ offBox :=
    fun c hc u hu w => ⟨⟨hu, fun h => by simp_all⟩, fun hb => by
      have : |c| ≤ 4 := hb.2.2.1
      linarith⟩
  set c : ℝ := if 0 ≤ q.2.re then 5 else -5
  have hc : |c| = 5 := by
    simp only [c]
    split_ifs <;> norm_num
  refine (joinedIn_setW (setZ q c) 5 fun s _ => hfar c hc _ hq.1.1 s).trans ?_
  refine (joinedIn_height (fun u hu => hfar c hc u hu 5) hq.1.1 100 5
    (Or.inr (by norm_num))).trans ?_
  refine (?_ : JoinedIn offBox (pt 100 5 c 5) (pt 100 5 5 5)).trans ?_
  · have h := joinedIn_setZ (pt 100 5 c 5) 5 (S := offBox) fun s _ =>
      ⟨⟨by simp [pt, setZ, Complex.ext_iff], fun _ => by simp [pt, setZ]⟩,
        fun hb => absurd hb.1 (by norm_num [pt, setZ])⟩
    simpa [setZ, pt] using h
  · exact joinedIn_height (fun u hu => hfar 5 (by norm_num) u hu 5) (by simp [Complex.ext_iff]) _ _
      (Or.inl (by norm_num))

end SimplyConnectedFour.Finger
