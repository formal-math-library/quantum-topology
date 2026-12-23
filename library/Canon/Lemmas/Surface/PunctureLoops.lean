/-
Loops round the first natural numbers in the plane.
-/
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Loops round the punctures of the plane

Cut the plane along the vertical rays that go up from the punctures `0, 1, …, n - 1`.  What is left
can be pushed down into the lower half plane, so it is simply connected, and the fundamental group
of the punctured plane at `-i` is free on the loops that cross one ray once.

## Main definitions

* `Surface.CrossingFunction n`: an isomorphism of the fundamental group with the free group, and the
  values of all paths that compute it.
* `Surface.punctureLoop k`: the loop from `-i` once round the puncture `k`, anticlockwise.
* `Surface.punctureClass k`: its class.

## Main results

* `Surface.CrossingFunction.equiv_punctureClass`: the fundamental group is free on these classes.
-/

open Set Complex

noncomputable section

namespace Surface

/-- The punctures `0, 1, …, n - 1` of the plane. -/
abbrev punctures (n : ℕ) : Set ℂ := range fun k : Fin n => ((k : ℕ) : ℂ)

/-- The base point `-i` is no puncture. -/
theorem neg_I_mem (n : ℕ) : -I ∈ (punctures n)ᶜ := fun ⟨_, h⟩ => by simpa using congrArg im h

/-- The plane cut along the vertical rays that go up from the punctures. -/
def cutPlane (n : ℕ) : Set ℂ := {z | ∀ k : Fin n, z.re = k → z.im < 0}

/-- The column above a puncture. -/
def column (k : ℕ) : Set ℂ := {z | |z.re - k| < 1 / 2 ∧ 0 < z.im}

/-- The cut plane is open. -/
theorem isOpen_cutPlane (n : ℕ) : IsOpen (cutPlane n) := by
  have e : cutPlane n = ⋂ k : Fin n, {z : ℂ | z.re ≠ (k : ℕ)} ∪ {z | z.im < 0} := by
    ext z
    simp only [cutPlane, mem_ofPred_eq, mem_iInter, mem_union, ne_eq]
    exact forall_congr' fun k => imp_iff_not_or
  rw [e]
  exact isOpen_iInter_of_finite fun k => (isOpen_ne_fun continuous_re continuous_const).union
    (isOpen_lt continuous_im continuous_const)

/-- The columns are open. -/
theorem isOpen_column (k : ℕ) : IsOpen (column k) :=
  (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt continuous_const continuous_im)

/-- The cut plane can be pushed down into the lower half plane, so it is simply connected. -/
theorem isSimplyConnected_cutPlane (n : ℕ) : IsSimplyConnected (cutPlane n) := by
  have hL : ContractibleSpace {z : ℂ | z.im < 0} :=
    (convex_halfSpace_lt imLm.isLinear 0).contractibleSpace ⟨-I, by simp⟩
  let F (s : ℝ) (z : ℂ) : ℂ := z - (s * (|z.im| + 1) : ℝ) * I
  have hre (s z) : (F s z).re = z.re := by simp [F]
  have him (s z) : (F s z).im = z.im - s * (|z.im| + 1) := by simp [F]
  have hF {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z ∈ cutPlane n) : F s z ∈ cutPlane n := fun k hk => by
    rw [him]
    linarith [hz k (hre s z ▸ hk), mul_nonneg hs (add_nonneg (abs_nonneg z.im) zero_le_one)]
  let down : C(cutPlane n, {z : ℂ | z.im < 0}) := ⟨fun z => ⟨F 1 z, by
    show (F 1 z).im < 0
    rw [him]
    linarith [le_abs_self (z : ℂ).im]⟩, by fun_prop⟩
  let up : C({z : ℂ | z.im < 0}, cutPlane n) := ⟨fun z => ⟨z, fun _ _ => z.2⟩, by fun_prop⟩
  have h : (ContinuousMap.id (cutPlane n)).Homotopic (up.comp down) :=
    ⟨{toFun := fun p => ⟨F p.1 p.2, hF p.1.2.1 p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (by simp [F])
      map_one_left := fun z => rfl}⟩
  obtain ⟨y, hy⟩ := ((id_nullhomotopic {z : ℂ | z.im < 0}).comp_left down).comp_right up
  have := (contractible_iff_id_nullhomotopic (cutPlane n)).2 ⟨y, h.trans hy⟩
  show SimplyConnectedSpace (cutPlane n)
  infer_instance

/-- The columns are convex. -/
theorem convex_column (k : ℕ) : Convex ℝ (column k) := by
  have e : column k = {z : ℂ | (k - 1 / 2 : ℝ) < z.re} ∩ {z | z.re < k + 1 / 2} ∩
      {z | 0 < z.im} := by
    ext z
    simp only [column, abs_lt, mem_ofPred_eq, mem_inter_iff]
    exact and_congr_left fun _ => and_congr ⟨fun h => by linarith, fun h => by linarith⟩
      ⟨fun h => by linarith, fun h => by linarith⟩
  rw [e]
  exact ((convex_halfSpace_gt reLm.isLinear _).inter (convex_halfSpace_lt reLm.isLinear _)).inter
    (convex_halfSpace_gt imLm.isLinear _)

/-- Two columns are disjoint. -/
theorem disjoint_column {k l : ℕ} (h : k ≠ l) : Disjoint (column k) (column l) :=
  disjoint_left.2 fun z hk hl => h <| by
    have h1 : |((k : ℤ) - l : ℝ)| < 1 := by
      rw [show ((k : ℤ) - l : ℝ) = z.re - l - (z.re - k) by push_cast; ring]
      linarith [abs_sub (z.re - l) (z.re - k), hk.1, hl.1]
    have h2 : |(k : ℤ) - l| < 1 := by exact_mod_cast h1
    have h3 := Int.abs_lt_one_iff.1 h2
    omega

/-- The part of a column in the cut plane has two sides. -/
theorem column_inter_cutPlane {n : ℕ} (k : Fin n) : column k ∩ cutPlane n =
    column k ∩ {z | (k : ℕ) < z.re} ∪ column k ∩ {z | z.re < (k : ℕ)} := by
  rw [← inter_union_distrib_left]
  refine Set.ext fun z => and_congr_right fun hz => ⟨fun h => ?_, fun h l hl => ?_⟩
  · exact (lt_or_gt_of_ne fun h' => lt_asymm hz.2 (h k h')).symm
  · have hkl : (k : ℕ) = l := by
      by_contra hkl
      exact disjoint_left.1 (disjoint_column hkl) hz ⟨by rw [hl, sub_self]; norm_num, hz.2⟩
    have h' : (k : ℕ) < z.re ∨ z.re < (k : ℕ) := h
    rw [hl, ← hkl, or_self] at h'
    exact absurd h' (lt_irrefl _)

/-- The cut plane and the columns cover the punctured plane. -/
theorem cutPlane_union_column (n : ℕ) : cutPlane n ∪ ⋃ k : Fin n, column k = (punctures n)ᶜ := by
  ext z
  simp only [mem_union, mem_iUnion, mem_compl_iff, mem_range, not_exists]
  constructor
  · rintro (h | ⟨l, h⟩) k rfl
    · exact lt_irrefl _ (h k (natCast_re _))
    · exact lt_irrefl _ h.2
  · refine fun h => or_iff_not_imp_left.2 fun h' => ?_
    simp only [cutPlane, mem_ofPred_eq, not_forall, not_lt] at h'
    obtain ⟨k, hk, hz⟩ := h'
    refine ⟨k, by rw [hk, sub_self]; norm_num, lt_of_le_of_ne hz fun h0 => h k ?_⟩
    exact Complex.ext (hk.symm ▸ natCast_re _) (h0 ▸ natCast_im _)

/-- The class of a loop at `-i` that avoids the punctures. -/
def planeClass {n : ℕ} (l : Path (-I) (-I)) (hl : ∀ t, l t ∈ (punctures n)ᶜ) :
    FundamentalGroup ↥(punctures n)ᶜ ⟨-I, neg_I_mem n⟩ :=
  VanKampen.loopClass (neg_I_mem n) l hl

/-- A **crossing function** of the punctured plane: an isomorphism of the fundamental group at `-i`
with the free group, and values of all paths in the opposite group that compute it.  The value of a
path tells which of the rays above the punctures it crosses. -/
structure CrossingFunction (n : ℕ) where
  /-- The isomorphism of the fundamental group with the free group. -/
  equiv : FundamentalGroup ↥(punctures n)ᶜ ⟨-I, neg_I_mem n⟩ ≃* FreeGroup (Fin n)
  /-- The value of a path. -/
  value {a b : ℂ} (p : Path a b) : (FreeGroup (Fin n))ᵐᵒᵖ
  value_trans {a b c : ℂ} (p : Path a b) (q : Path b c) (hp : ∀ t, p t ∈ (punctures n)ᶜ)
    (hq : ∀ t, q t ∈ (punctures n)ᶜ) : value (p.trans q) = value p * value q
  value_congr {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ (punctures n)ᶜ)
    (hq : ∀ t, q t ∈ (punctures n)ᶜ) (h : (p.subtypeMk hp).Homotopic (q.subtypeMk hq)) :
    value p = value q
  value_cut {a b : ℂ} (p : Path a b) (hp : ∀ t, p t ∈ cutPlane n) : value p = 1
  value_cross (k : Fin n) {a b : ℂ} (p : Path a b) (hp : ∀ t, p t ∈ column k)
    (ha : (k : ℕ) < a.re) (hb : b.re < (k : ℕ)) : value p = .op (.of k)
  equiv_planeClass (l : Path (-I) (-I)) (hl : ∀ t, l t ∈ (punctures n)ᶜ) :
    equiv (planeClass l hl) = (value l).unop

/-- The punctured plane has a crossing function. -/
theorem nonempty_crossingFunction (n : ℕ) : Nonempty (CrossingFunction n) := by
  have h1 (k : Fin n) : (⟨k + 1 / 4, 1⟩ : ℂ) ∈ column k ∩ {z | (k : ℕ) < z.re} :=
    ⟨⟨by norm_num, by norm_num⟩, show ((k : ℕ) : ℝ) < k + 1 / 4 by norm_num⟩
  have h2 (k : Fin n) : (⟨k - 1 / 4, 1⟩ : ℂ) ∈ column k ∩ {z | z.re < (k : ℕ)} :=
    ⟨⟨by norm_num, by norm_num⟩, show ((k : ℕ) - 1 / 4 : ℝ) < k by norm_num⟩
  have h := FundamentalGroup.exists_mulEquiv_cocycle_of_sheets
    (isOpen_cutPlane n) (fun k : Fin n => isOpen_column k) (isSimplyConnected_cutPlane n)
    (fun k => by
      have := (convex_column k).contractibleSpace ⟨_, (h1 k).1⟩
      show SimplyConnectedSpace (column k)
      infer_instance)
    (fun i j hij => disjoint_column (Fin.val_injective.ne hij))
    (fun k => (isOpen_column k).inter (isOpen_lt continuous_const continuous_re))
    (fun k => (isOpen_column k).inter (isOpen_lt continuous_re continuous_const))
    column_inter_cutPlane
    (fun k => disjoint_left.2 fun z hz hz' => lt_asymm (a := ((k : ℕ) : ℝ)) hz.2 hz'.2)
    (fun k => ((convex_column k).inter (convex_halfSpace_gt reLm.isLinear _)).isPathConnected
      ⟨_, h1 k⟩)
    (fun k => ((convex_column k).inter (convex_halfSpace_lt reLm.isLinear _)).isPathConnected
      ⟨_, h2 k⟩) (y₀ := -I) fun _ _ => by simp
  have hY := cutPlane_union_column n
  generalize_proofs hb h3 h4 at h
  generalize cutPlane n ∪ ⋃ k : Fin n, column k = Y at hb h3 h4 h hY
  subst hY
  obtain ⟨ψ, Ψ, hmul, hhom, hcut, hcol, hψ⟩ := h
  refine ⟨⟨ψ, fun p => Ψ _ _ p, hmul, hhom, hcut, fun k a b p hp ha hb => ?_, hψ⟩⟩
  have huniq {i j : Fin n} {x : ℂ} (hi : x ∈ column i) (hj : x ∈ column j) : i = j := by
    by_contra h
    exact disjoint_left.1 (disjoint_column (Fin.val_injective.ne h)) hi hj
  have ha' : a ∈ column k := by simpa using hp 0
  have hb' : b ∈ column k := by simpa using hp 1
  let S (i : Fin n) : Set ℂ := column i ∩ {z | z.re < (i : ℕ)}
  have hSb : b ∈ S k := ⟨hb', hb⟩
  have hSa (i : Fin n) (hi : a ∈ S i) : False := by
    obtain rfl : i = k := huniq hi.1 ha'
    exact lt_asymm (a := a.re) hi.2 ha
  rw [hcol k p hp, FundamentalGroup.sideValue_of_mem (fun i j x (hi : x ∈ S i) (hj : x ∈ S j) =>
    huniq hi.1 hj.1) hSb, FundamentalGroup.sideValue_of_forall_notMem hSa, inv_one, mul_one]

/-- The path between two points of a convex set along the segment stays there. -/
theorem segment_mem {s : Set ℂ} (hs : Convex ℝ s) {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s)
    (t : unitInterval) : Path.segment a b t ∈ s := by
  rw [Path.segment_apply]
  exact hs.lineMap_mem ha hb t.2

/-- The region on the left of `m + 1` without the ray that runs from `m` to the left. -/
def slitRegion (m : ℕ) : Set ℂ := {z | z.re < m + 1 ∧ (z.im = 0 → m < z.re)}

/-- The slit region is star-shaped, so it is simply connected. -/
theorem isSimplyConnected_slitRegion (m : ℕ) : IsSimplyConnected (slitRegion m) := by
  have hm : (⟨m + 1 / 2, 0⟩ : ℂ) ∈ slitRegion m :=
    ⟨show (m : ℝ) + 1 / 2 < m + 1 by norm_num, fun _ => show (m : ℝ) < m + 1 / 2 by norm_num⟩
  have hs : StarConvex ℝ (⟨m + 1 / 2, 0⟩ : ℂ) (slitRegion m) := fun z hz a b ha hb hab => by
    obtain rfl : a = 1 - b := by linarith
    simp only [slitRegion, mem_ofPred_eq, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re,
      ofReal_im, zero_mul, sub_zero, add_zero, mul_zero, zero_add]
    rcases hb.eq_or_lt with rfl | hb
    · norm_num
    refine ⟨?_, fun h => ?_⟩
    · nlinarith [mul_pos hb (sub_pos.2 hz.1)]
    · nlinarith [mul_pos hb (sub_pos.2 (hz.2 ((mul_eq_zero.1 h).resolve_left hb.ne')))]
  have := hs.contractibleSpace ⟨_, hm⟩
  show SimplyConnectedSpace (slitRegion m)
  infer_instance

/-- The slit region avoids the punctures. -/
theorem slitRegion_subset (n m : ℕ) : slitRegion m ⊆ (punctures n)ᶜ := by
  rintro _ h ⟨k, rfl⟩
  have h1 : (k : ℕ) < m + 1 := by exact_mod_cast natCast_re (k : ℕ) ▸ h.1
  have h2 : m < (k : ℕ) := by exact_mod_cast natCast_re (k : ℕ) ▸ h.2 (natCast_im _)
  omega

namespace CrossingFunction

variable {n : ℕ} (F : CrossingFunction n) {a b c : ℂ}
  {g g' : (FreeGroup (Fin n))ᵐᵒᵖ}

/-- The path `p` avoids the punctures and has the value `g`. -/
def HasValue (p : Path a b) (g : (FreeGroup (Fin n))ᵐᵒᵖ) : Prop :=
  (∀ t, p t ∈ (punctures n)ᶜ) ∧ F.value p = g

variable {F}

theorem HasValue.trans {p : Path a b} {q : Path b c} (hp : F.HasValue p g)
    (hq : F.HasValue q g') : F.HasValue (p.trans q) (g * g') :=
  ⟨Path.trans_mem hp.1 hq.1, by rw [F.value_trans p q hp.1 hq.1, hp.2, hq.2]⟩

theorem HasValue.symm {p : Path a b} (hp : F.HasValue p g) : F.HasValue p.symm g⁻¹ := by
  have ha : a ∈ (punctures n)ᶜ := by simpa using hp.1 0
  refine ⟨Path.symm_mem hp.1, eq_inv_of_mul_eq_one_right ?_⟩
  have h0 := F.value_trans (Path.refl a) (Path.refl a) (fun _ => ha) fun _ => ha
  rw [Path.refl_trans_refl, left_eq_mul] at h0
  rw [← hp.2, ← F.value_trans _ _ hp.1 (Path.symm_mem hp.1), ← h0]
  refine F.value_congr _ _ (Path.trans_mem hp.1 (Path.symm_mem hp.1)) (fun _ => ha) ?_
  rw [Path.subtypeMk_trans p p.symm hp.1 (Path.symm_mem hp.1), Path.subtypeMk_symm p hp.1]
  exact ⟨(Path.Homotopy.reflTransSymm _).symm⟩

variable (F)

/-- The paths in the cut plane have the value `1`. -/
theorem hasValue_of_cutPlane (p : Path a b) (hp : ∀ t, p t ∈ cutPlane n) : F.HasValue p 1 :=
  ⟨fun t => cutPlane_union_column n ▸ Or.inl (hp t), F.value_cut p hp⟩

/-- The segments below the real axis have the value `1`. -/
theorem hasValue_below (ha : a.im < 0) (hb : b.im < 0) : F.HasValue (Path.segment a b) 1 :=
  F.hasValue_of_cutPlane _ fun t _ _ =>
    segment_mem (convex_halfSpace_lt imLm.isLinear 0) ha hb t

/-- The segments between two neighbouring punctures have the value `1`. -/
theorem hasValue_between (k : ℤ) (ha : k < a.re) (ha' : a.re < k + 1) (hb : k < b.re)
    (hb' : b.re < k + 1) : F.HasValue (Path.segment a b) 1 :=
  F.hasValue_of_cutPlane _ fun t l hl => by
    have h : Path.segment a b t ∈ {z : ℂ | (k : ℝ) < z.re} ∩ {z | z.re < k + 1} :=
      segment_mem ((convex_halfSpace_gt reLm.isLinear _).inter
        (convex_halfSpace_lt reLm.isLinear _)) ⟨ha, ha'⟩ ⟨hb, hb'⟩ t
    simp only [mem_inter_iff, mem_ofPred_eq, hl] at h
    have h1 : k < (l : ℕ) := by exact_mod_cast h.1
    have h2 : ((l : ℕ) : ℤ) < k + 1 := by exact_mod_cast h.2
    omega

/-- The paths in the slit region that end above the slit cross the ray above its end. -/
theorem hasValue_of_slitRegion (m : Fin n) (p : Path a b) (hp : ∀ t, p t ∈ slitRegion m)
    (ha : a.im < 0 ∨ (m : ℕ) < a.re) (hb : 0 < b.im) (hb' : (m : ℕ) - 1 < b.re)
    (hb'' : b.re < (m : ℕ)) : F.HasValue p (.op (.of m)) := by
  have ha' : a.re < (m : ℕ) + 1 := (by simpa using hp 0 : a ∈ slitRegion m).1
  let u : ℂ := ⟨(m : ℕ) + 1 / 4, -1⟩
  let v : ℂ := ⟨(m : ℕ) + 1 / 4, 1⟩
  let w : ℂ := ⟨(m : ℕ) - 1 / 4, 1⟩
  have hu : u.re = (m : ℕ) + 1 / 4 := rfl
  have hv : v.re = (m : ℕ) + 1 / 4 := rfl
  have hw : w.re = (m : ℕ) - 1 / 4 := rfl
  have hui : u.im = -1 := rfl
  have hvi : v.im = 1 := rfl
  have hwi : w.im = 1 := rfl
  -- the parts of the slit region below, above and on the right of the slit are convex
  have low {x y : ℂ} (hx : x.re < (m : ℕ) + 1 ∧ x.im < 0) (hy : y.re < (m : ℕ) + 1 ∧ y.im < 0)
      (t : unitInterval) : Path.segment x y t ∈ slitRegion m :=
    have h := segment_mem ((convex_halfSpace_lt reLm.isLinear _).inter
      (convex_halfSpace_lt imLm.isLinear 0)) hx hy t
    ⟨h.1, fun h0 => absurd h0 h.2.ne⟩
  have high {x y : ℂ} (hx : x.re < (m : ℕ) + 1 ∧ 0 < x.im) (hy : y.re < (m : ℕ) + 1 ∧ 0 < y.im)
      (t : unitInterval) : Path.segment x y t ∈ slitRegion m :=
    have h := segment_mem ((convex_halfSpace_lt reLm.isLinear _).inter
      (convex_halfSpace_gt imLm.isLinear 0)) hx hy t
    ⟨h.1, fun h0 => absurd h0 h.2.ne'⟩
  have right {x y : ℂ} (hx : x.re < (m : ℕ) + 1 ∧ (m : ℕ) < x.re)
      (hy : y.re < (m : ℕ) + 1 ∧ (m : ℕ) < y.re) (t : unitInterval) :
      Path.segment x y t ∈ slitRegion m :=
    have h := segment_mem ((convex_halfSpace_lt reLm.isLinear _).inter
      (convex_halfSpace_gt reLm.isLinear _)) hx hy t
    ⟨h.1, fun _ => h.2⟩
  have hau : F.HasValue (Path.segment a u) 1 ∧ ∀ t, Path.segment a u t ∈ slitRegion m := by
    rcases ha with ha | ha
    · exact ⟨F.hasValue_below ha (by linarith), low ⟨ha', ha⟩ ⟨by linarith, by linarith⟩⟩
    · exact ⟨F.hasValue_between (m : ℕ) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith),
        right ⟨ha', ha⟩ ⟨by linarith, by linarith⟩⟩
  have huv : F.HasValue (Path.segment u v) 1 :=
    F.hasValue_between (m : ℕ) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  have hvw : F.HasValue (Path.segment v w) (.op (.of m)) := by
    have h := segment_mem (convex_column m) (a := v) (b := w)
      ⟨by rw [hv, add_sub_cancel_left]; norm_num, by linarith⟩
      ⟨by rw [hw, sub_sub_cancel_left]; norm_num, by linarith⟩
    exact ⟨fun t => cutPlane_union_column n ▸ Or.inr (mem_iUnion.2 ⟨m, h t⟩),
      F.value_cross m _ h (by linarith) (by linarith)⟩
  have hwb : F.HasValue (Path.segment w b) 1 :=
    F.hasValue_between ((m : ℕ) - 1) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  have hq := ((hau.1.trans huv).trans hvw).trans hwb
  have hq' := Path.trans_mem (Path.trans_mem (Path.trans_mem hau.2
    (right (x := u) (y := v) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))
    (high (x := v) (y := w) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))
    (high (x := w) (y := b) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  rw [one_mul, one_mul, mul_one] at hq
  have : SimplyConnectedSpace (slitRegion m) := isSimplyConnected_slitRegion m
  have hp' (t : unitInterval) : p t ∈ (punctures n)ᶜ := slitRegion_subset n m (hp t)
  refine ⟨hp', hq.2 ▸ F.value_congr p _ hp' hq.1 ?_⟩
  exact (SimplyConnectedSpace.paths_homotopic (p.subtypeMk hp) (Path.subtypeMk _ hq')).map
    ⟨inclusion (slitRegion_subset n m), continuous_inclusion _⟩

/-- The segments above the real axis that pass over one puncture cross its ray. -/
theorem hasValue_above (m : Fin n) (ha : 0 < a.im) (ha' : (m : ℕ) < a.re)
    (ha'' : a.re < (m : ℕ) + 1) (hb : 0 < b.im) (hb' : (m : ℕ) - 1 < b.re) (hb'' : b.re < (m : ℕ)) :
    F.HasValue (Path.segment a b) (.op (.of m)) :=
  F.hasValue_of_slitRegion m _ (fun t =>
    have h := segment_mem ((convex_halfSpace_lt reLm.isLinear _).inter
      (convex_halfSpace_gt imLm.isLinear 0)) ⟨ha'', ha⟩ ⟨hb''.trans (lt_add_one _), hb⟩ t
    ⟨h.1, fun h0 => absurd h0 h.2.ne'⟩) (.inr ha') hb hb' hb''

end CrossingFunction

/-- The path that runs from `-i` below the real axis to a point beside the puncture `k`, and then up
to the height `1 / 4`. -/
def besidePath (k : ℕ) (x : ℝ) : Path (-I) ⟨k + x, 1 / 4⟩ :=
  (Path.segment (-I) ⟨k + x, -1⟩).trans (Path.segment _ _)

/-- The loop from `-i` once round the puncture `k`, anticlockwise: up on the right of the puncture,
across above it, and down on its left. -/
def punctureLoop (k : ℕ) : Path (-I) (-I) :=
  ((besidePath k (1 / 4)).trans (Path.segment _ _)).trans (besidePath k (-1 / 4)).symm

variable {n : ℕ}

/-- The value of the loop round a puncture is the generator. -/
theorem CrossingFunction.hasValue_punctureLoop (F : CrossingFunction n)
    (k : Fin n) : F.HasValue (punctureLoop k) (.op (.of k)) := by
  have h1 : F.HasValue (besidePath k (1 / 4)) (1 * 1) :=
    (F.hasValue_below (by simp) (by norm_num)).trans <| F.hasValue_between (k : ℕ) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : F.HasValue (besidePath k (-1 / 4)) (1 * 1) :=
    (F.hasValue_below (by simp) (by norm_num)).trans <| F.hasValue_between ((k : ℕ) - 1)
      (by norm_num; linarith) (by norm_num) (by norm_num; linarith) (by norm_num)
  have h := (h1.trans (F.hasValue_above k (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num; linarith) (by norm_num))).trans h2.symm
  rwa [mul_one, one_mul, inv_one, mul_one] at h

/-- The loop round a puncture avoids all punctures. -/
theorem punctureLoop_mem (k : Fin n) (t : unitInterval) : punctureLoop k t ∈ (punctures n)ᶜ :=
  ((nonempty_crossingFunction n).some.hasValue_punctureLoop k).1 t

/-- The class of the loop round the puncture `k`. -/
def punctureClass (k : Fin n) : FundamentalGroup ↥(punctures n)ᶜ ⟨-I, neg_I_mem n⟩ :=
  planeClass (punctureLoop k) (punctureLoop_mem k)

/-- The value of a loop computes the image of its class in the free group. -/
theorem CrossingFunction.HasValue.equiv_planeClass {F : CrossingFunction n} {l : Path (-I) (-I)}
    {g : (FreeGroup (Fin n))ᵐᵒᵖ} (hl : F.HasValue l g) : F.equiv (planeClass l hl.1) = g.unop :=
  (F.equiv_planeClass l hl.1).trans (congrArg MulOpposite.unop hl.2)

/-- **The fundamental group of the punctured plane** at `-i` is free on the loops round the
punctures: the isomorphism with the free group sends their classes to the generators. -/
theorem CrossingFunction.equiv_punctureClass (F : CrossingFunction n) (k : Fin n) :
    F.equiv (punctureClass k) = .of k :=
  (F.hasValue_punctureLoop k).equiv_planeClass

/-- The loops round two punctures do not commute. -/
theorem punctureClass_mul_ne {k l : Fin n} (h : k ≠ l) :
    punctureClass k * punctureClass l ≠ punctureClass l * punctureClass k := fun e => by
  obtain ⟨F⟩ := nonempty_crossingFunction n
  let φ : FreeGroup (Fin n) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i => if i = k then Equiv.swap 0 1 else Equiv.swap 1 2
  have e' := congrArg (fun x => φ (F.equiv x)) e
  simp only [map_mul, F.equiv_punctureClass, φ, FreeGroup.lift_apply_of, h.symm, if_true,
    if_false] at e'
  exact absurd e' (by decide)

end Surface

end
