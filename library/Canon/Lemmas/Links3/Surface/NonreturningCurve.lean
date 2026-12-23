/-
Closed curves that cross the edges of an ideal triangulation without returning.
-/
import Canon.Lemmas.Links3.Surface.EdgeDevelopment
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.Intersection
import Canon.Surface.IdealTriangulation.NormalPosition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Closed curves that do not return

A closed curve crosses the edges of an ideal triangulation without returning when it leaves every
face by another side than the one by which it has entered.  Its word of sides is then cyclically
reduced, so no homotopic simple closed curve meets an edge in fewer points.

## Main definitions and results

* `Published3.NormalPosition.IsNonreturning`: the curve crosses the edges without returning.
* `Published3.NormalPosition.IsNonreturning.encard_le`: then it has the least number of points on
  each edge.
* `Published3.NormalPosition.isNormalPosition_iUnion_range`: disjoint curves of this kind are in
  normal position.
-/

open Surface Set Filter Topology

namespace Published3.NormalPosition

variable {S F E : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E} {c : ℝ → S}
  {a b : ℝ → FreeGroup (F × Fin 3)} {τ : FreeGroup (F × Fin 3)}

/-- The closed curve `c` of period one *crosses the edges without returning*: it meets the edges
exactly at the times `t i`, `n` of them in each period, enters a face by the side `p i` at the time
`t i` and leaves it by another side `q i` at the time `t (i + 1)`, where it passes to the other side
of the edge. -/
structure IsNonreturning (T : IdealTriangulation S F E) (c : ℝ → S) (n : ℕ) (t : ℕ → ℝ)
    (p q : ℕ → F × Fin 3) : Prop where
  pos : 0 < n
  lt : ∀ i, t i < t (i + 1)
  t_add : ∀ i, t (i + n) = t i + 1
  p_add : ∀ i, p (i + n) = p i
  mem_edgeSet : ∀ i, c (t i) ∈ T.edgeSet (T.side (p i).1 (p i).2)
  mem_openFaces : ∀ i, ∀ u ∈ Ioo (t i) (t (i + 1)), c u ∈ openFaces T
  start : ∀ i, ∀ᶠ u in 𝓝[>] t i, c u ∈ halfCollar T (p i)
  stop : ∀ i, ∀ᶠ u in 𝓝[<] t (i + 1), c u ∈ halfCollar T (q i)
  p_ne_q : ∀ i, p i ≠ q i
  q_ne_p : ∀ i, q i ≠ p (i + 1)

variable {n : ℕ} {t : ℕ → ℝ} {p q : ℕ → F × Fin 3}

/-- A closed curve that runs in each face from one side to another one, and at each edge passes to
the other side, crosses the edges without returning. -/
theorem IsNonreturning.of_lift {f : ℕ → F} {k l : ℕ → Fin 3} {y : ℕ → ℝ → idealTriangle}
    (pos : 0 < n) (lt : ∀ i, t i < t (i + 1)) (t_add : ∀ i, t (i + n) = t i + 1)
    (fk_add : ∀ i, (f (i + n), k (i + n)) = (f i, k i))
    (hy : ∀ i, ContinuousOn (y i) (Icc (t i) (t (i + 1))))
    (hyc : ∀ i, ∀ u ∈ Icc (t i) (t (i + 1)), T.faceMap (f i) (y i u) = c u)
    (hpos : ∀ i, ∀ u ∈ Ioo (t i) (t (i + 1)), ∀ j, 0 < (y i u : Fin 3 → ℝ) j)
    (hstart : ∀ i, (y i (t i) : Fin 3 → ℝ) (k i + 2) = 0)
    (hstop : ∀ i, (y i (t (i + 1)) : Fin 3 → ℝ) (l i + 2) = 0)
    (hkl : ∀ i, k i ≠ l i) (hne : ∀ i, (f i, l i) ≠ (f (i + 1), k (i + 1))) :
    IsNonreturning T c n t (fun i => (f i, k i)) (fun i => (f i, l i)) where
  pos := pos
  lt := lt
  t_add := t_add
  p_add := fk_add
  mem_edgeSet i := hyc i _ (left_mem_Icc.2 (lt i).le) ▸ T.faceMap_mem_edgeSet (hstart i)
  mem_openFaces i u hu := ⟨f i, y i u, hpos i u hu, hyc i u (Ioo_subset_Icc_self hu)⟩
  start i := by
    filter_upwards [((hy i _ (left_mem_Icc.2 (lt i).le)).eventually
      ((isOpen_nearSide (k i)).mem_nhds (nearSide_of_side (y i (t i)).2 (hstart i)))).filter_mono
        (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT (lt i))), Ioo_mem_nhdsGT (lt i)] with u hu hu'
    exact ⟨y i u, hpos i u hu', hu, hyc i u (Ioo_subset_Icc_self hu')⟩
  stop i := by
    filter_upwards [((hy i _ (right_mem_Icc.2 (lt i).le)).eventually
      ((isOpen_nearSide (l i)).mem_nhds
        (nearSide_of_side (y i (t (i + 1))).2 (hstop i)))).filter_mono
          (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT (lt i))), Ioo_mem_nhdsLT (lt i)] with u hu hu'
    exact ⟨y i u, hpos i u hu', hu, hyc i u (Ioo_subset_Icc_self hu')⟩
  p_ne_q i h := hkl i (congrArg Prod.snd h)
  q_ne_p := hne

/-- The word of the sides by which a curve leaves and enters the first `n` faces. -/
def crossingWord {α : Type*} (p q : ℕ → α) : ℕ → List (α × Bool)
  | 0 => []
  | n + 1 => (p (n + 1), false) :: (q n, true) :: crossingWord p q n

theorem isCyclicallyReduced_crossingWord {α : Type*} {p q : ℕ → α} (h₁ : ∀ i, p i ≠ q i)
    (h₂ : ∀ i, q i ≠ p (i + 1)) {n : ℕ} (hn : p n = p 0) :
    FreeGroup.IsCyclicallyReduced (crossingWord p q n) := by
  have hr : ∀ n, FreeGroup.IsReduced (crossingWord p q n) ∧
      (∀ x ∈ (crossingWord p q n).head?, x = (p n, false)) ∧
      ∀ x ∈ (crossingWord p q n).getLast?, x = (q 0, true) := by
    intro n
    induction n with
    | zero => simp [crossingWord]
    | succ n ih =>
      rcases n with _ | n
      · simp [crossingWord, FreeGroup.IsReduced, (h₂ 0).symm]
      · obtain ⟨i1, -, i3⟩ := ih
        refine ⟨?_, by simp [crossingWord], fun x hx => i3 x ?_⟩
        · simp only [crossingWord, FreeGroup.IsReduced, List.isChain_cons_cons] at i1 ⊢
          exact ⟨fun e => absurd e.symm (h₂ _), fun e => absurd e.symm (h₁ _), i1⟩
        · simpa [crossingWord, List.getLast?_cons_cons] using hx
  refine ⟨(hr n).1, fun x hx y hy h => ?_⟩
  rw [(hr n).2.1 y hy, (hr n).2.2 x hx, hn] at h
  exact absurd h.symm (h₁ 0)

/-- The monodromy of a curve that does not return is conjugate to its word. -/
theorem IsNonreturning.exists_eq (h : IsNonreturning T c n t p q) (hd : IsDevelopment T c a b τ) :
    ∃ g, τ = g⁻¹ * FreeGroup.mk (crossingWord p q n) * g := by
  let α : ℕ → FreeGroup (F × Fin 3) := fun i => a ((t i + t (i + 1)) / 2)
  have hmid : ∀ i, (t i + t (i + 1)) / 2 ∈ Ioo (t i) (t (i + 1)) := fun i => by
    have := h.lt i
    constructor <;> linarith
  have hconst : ∀ i, ∀ u ∈ Ioo (t i) (t (i + 1)), a u = α i := fun i u hu =>
    isPreconnected_Ioo.induction₂ (s := Ioo (t i) (t (i + 1))) (fun x y => a x = a y)
      (fun x hx => nhdsWithin_le_nhds
        ((hd.face x (h.mem_openFaces i x hx)).mono fun _ e => e.symm))
      (fun _ _ _ _ _ _ e e' => e.trans e') (fun _ _ _ _ e => e.symm) hu (hmid i)
  have hstart : ∀ i, b (t i) = FreeGroup.of (p i) * α i := fun i => by
    obtain ⟨u, hu, hup, hui⟩ := (((hd.collar (t i) _ (edgeSet_subset_collar _
      (h.mem_edgeSet i))).filter_mono nhdsWithin_le_nhds).and
        ((h.start i).and (Ioo_mem_nhdsGT (h.lt i)))).exists
    rw [← hu, hd.side u _ hup, hconst i u hui]
  have hstop : ∀ i, b (t (i + 1)) = FreeGroup.of (q i) * α i := fun i => by
    obtain ⟨u, hu, hup, hui⟩ := (((hd.collar (t (i + 1)) _ (edgeSet_subset_collar _
      (h.mem_edgeSet (i + 1)))).filter_mono nhdsWithin_le_nhds).and
        ((h.stop i).and (Ioo_mem_nhdsLT (h.lt i)))).exists
    rw [← hu, hd.side u _ hup, hconst i u hui]
  have hα : ∀ i, α i = FreeGroup.mk (crossingWord p q i) * α 0 := by
    intro i
    induction i with
    | zero => exact (one_mul _).symm
    | succ i ih =>
      have h1 : α (i + 1) = (FreeGroup.of (p (i + 1)))⁻¹ * (FreeGroup.of (q i) * α i) := by
        rw [← hstop, hstart]
        group
      have h2 : FreeGroup.mk (crossingWord p q (i + 1)) = (FreeGroup.of (p (i + 1)))⁻¹ *
          (FreeGroup.of (q i) * FreeGroup.mk (crossingWord p q i)) := rfl
      rw [h1, ih, h2]
      group
  have hn : α n = α 0 * τ := by
    rw [← hd.face_add _ (h.mem_openFaces 0 _ (hmid 0))]
    have h1 := h.t_add 0
    have h2 := h.t_add 1
    rw [zero_add] at h1
    rw [add_comm] at h2
    simp only [α]
    congr 1
    rw [h1, h2]
    ring
  refine ⟨α 0, ?_⟩
  rw [mul_assoc, ← hα, hn]
  group

/-- A curve that does not return leaves a face by the edge that it meets next. -/
theorem IsNonreturning.side_eq (h : IsNonreturning T c n t p q) (hc : Continuous c) (i : ℕ) :
    T.side (q i).1 (q i).2 = T.side (p (i + 1)).1 (p (i + 1)).2 := by
  obtain ⟨u, hu, hu'⟩ := ((h.stop i).and ((hc.continuousAt.eventually ((isOpen_collar _).mem_nhds
    (edgeSet_subset_collar _ (h.mem_edgeSet (i + 1))))).filter_mono nhdsWithin_le_nhds)).exists
  exact eq_of_mem_collar (halfCollar_subset_collar _ hu) hu'

open Classical in
/-- The word of a curve that does not return has two letters for each of its points on an edge. -/
theorem IsNonreturning.two_mul_encard_le (h : IsNonreturning T c n t p q) (hc : Continuous c)
    (hper : Function.Periodic c 1) (e : E) : 2 * (range c ∩ T.edgeSet e).encard ≤
      ((crossingWord p q n).countP fun l => T.side l.1.1 l.1.2 = e : ℕ) := by
  let I : Finset ℕ := (Finset.range n).filter fun j => T.side (p (j + 1)).1 (p (j + 1)).2 = e
  have hI : (crossingWord p q n).countP (fun l => T.side l.1.1 l.1.2 = e) = 2 * I.card := by
    simp only [I]
    generalize n = m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [crossingWord, List.countP_cons, List.countP_cons, ih, Finset.range_add_one,
        Finset.filter_insert]
      simp only [h.side_eq hc, decide_eq_true_eq]
      split_ifs with hm
      · rw [Finset.card_insert_of_notMem (by simp)]
        ring
      · ring
  have hsub : range c ∩ T.edgeSet e ⊆ (fun j => c (t (j + 1))) '' (I : Set ℕ) := by
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    obtain ⟨v, hv, hcv⟩ := hper.exists_mem_Ico one_pos u (t 1)
    have hex : ∃ j, v < t (j + 1) := ⟨n, by rw [add_comm n, h.t_add]; exact hv.2⟩
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
      (Nat.find_spec hex).not_ge (by rw [h0]; exact hv.1)
    have h1 : v < t (j + 1 + 1) := hj ▸ Nat.find_spec hex
    have h2 : t (j + 1) ≤ v := not_lt.1 (Nat.find_min hex (by omega))
    have h3 : j < n := by
      have := Nat.find_min' hex (m := n) (by rw [add_comm n, h.t_add]; exact hv.2)
      omega
    rw [hcv] at hu
    have h4 : t (j + 1) = v := h2.eq_of_not_lt fun hlt =>
      notMem_openFaces hu (h.mem_openFaces (j + 1) v ⟨hlt, h1⟩)
    have h5 : T.side (p (j + 1)).1 (p (j + 1)).2 = e := by
      by_contra hne
      exact disjoint_left.1 (T.edgeSet_disjoint hne) (h.mem_edgeSet (j + 1)) (h4 ▸ hu)
    exact ⟨j, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h3, h5⟩), by
      simp only [h4, hcv]⟩
  rw [hI, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact (encard_le_encard hsub).trans
    ((encard_image_le _ _).trans (encard_coe_eq_coe_finsetCard I).le)

/-- **A curve that does not return crosses each edge the least number of times.**  If a closed curve
crosses the edges without returning, then every closed curve that is homotopic to it and has no
double points meets each edge in at least as many points. -/
theorem IsNonreturning.encard_le (h : IsNonreturning T c n t p q) {H : ℝ × ℝ → S}
    (hH : Continuous H) (hper : ∀ s t, H (s, t + 1) = H (s, t)) (h0 : ∀ t, H (0, t) = c t)
    (hinj : ∀ u v, H (1, u) = H (1, v) → ∃ k : ℤ, v = u + k) (e : E) :
    (range c ∩ T.edgeSet e).encard ≤ (range (fun u => H (1, u)) ∩ T.edgeSet e).encard := by
  classical
  set c' : ℝ → S := fun u => H (1, u)
  by_cases hfin : (range c' ∩ T.edgeSet e).Finite
  swap
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top
  obtain ⟨τ, a, b, hd⟩ := exists_isDevelopment (T := T) hH hper
  have hc0 : (fun u => H (0, u)) = c := funext h0
  have hcont : ∀ s, Continuous fun u => H (s, u) := fun s => hH.comp (Continuous.prodMk_right s)
  obtain ⟨g, hg⟩ := h.exists_eq (hc0 ▸ hd 0)
  -- a period that begins off the edge
  have hinj' : ∀ {x u v : ℝ}, u ∈ Icc x (x + 1) → v ∈ Icc x (x + 1) → c' u = c' v → u ≠ v →
      u = x ∨ v = x := by
    intro x u v hu hv huv hne
    obtain ⟨k, rfl⟩ := hinj u v huv
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hne
    rcases lt_or_gt_of_ne hk0 with hk | hk
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      exact .inr (by linarith [hu.2, hv.1])
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact .inl (by linarith [hu.1, hv.2])
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, c' t₀ ∉ T.edgeSet e := by
    by_contra! hall
    have hmaps : MapsTo c' (Ioo 0 1) (range c' ∩ T.edgeSet e) :=
      fun u _ => ⟨mem_range_self u, hall u⟩
    refine (Ioo_infinite (zero_lt_one' ℝ)) (Finite.of_injOn hmaps (fun u hu v hv huv => ?_) hfin)
    by_contra hne
    rcases hinj' (x := 0) ⟨hu.1.le, by linarith [hu.2]⟩ ⟨hv.1.le, by linarith [hv.2]⟩ huv hne
      with h | h
    · exact hu.1.ne' h
    · exact hv.1.ne' h
  have hinjD : InjOn c' (c' ⁻¹' T.edgeSet e ∩ Icc t₀ (t₀ + 1)) := fun u hu v hv huv => by
    by_contra hne
    rcases hinj' hu.2 hv.2 huv hne with rfl | rfl
    exacts [ht₀ hu.1, ht₀ hv.1]
  have hmaps : MapsTo c' (c' ⁻¹' T.edgeSet e ∩ Icc t₀ (t₀ + 1)) (range c' ∩ T.edgeSet e) :=
    fun u hu => ⟨mem_range_self u, hu.1⟩
  obtain ⟨g', hg'⟩ := (hd 1).exists_letterCount_le (hcont 1) (hper 1) e ht₀
    (Finite.of_injOn hmaps hinjD hfin)
  have h1 := countP_le_letterCount (P := fun p : F × Fin 3 => T.side p.1 p.2 = e)
    (isCyclicallyReduced_crossingWord h.p_ne_q h.q_ne_p (by simpa using h.p_add 0)) (g' * g⁻¹)
  have h2 : g' * g⁻¹ * FreeGroup.mk (crossingWord p q n) * (g' * g⁻¹)⁻¹ = g' * τ * g'⁻¹ := by
    rw [hg]
    group
  rw [h2] at h1
  have h3 := (h1.trans hg').trans
    (Nat.mul_le_mul_left 2 (ncard_le_ncard_of_injOn c' hmaps hinjD hfin))
  have h4 := (h.two_mul_encard_le (hc0 ▸ hcont 0) (hc0 ▸ hper 0) e).trans (Nat.cast_le.2 h3)
  rwa [Nat.cast_mul, hfin.cast_ncard_eq, Nat.cast_ofNat,
    ENat.mul_le_mul_left_iff (by simp) (by simp)] at h4

/-- The monodromy of a constant curve is trivial. -/
theorem IsDevelopment.eq_one {x : S} (hd : IsDevelopment T (fun _ => x) a b τ) : τ = 1 := by
  rcases mem_openFaces_or_mem_edgeSet T x with hx | ⟨e, he⟩
  · have h1 := ((IsLocallyConstant.iff_eventually_eq a).2 fun t =>
      hd.face t hx).apply_eq_of_preconnectedSpace (0 + 1) 0
    exact mul_eq_left.1 ((hd.face_add 0 hx).symm.trans h1)
  · have hx := edgeSet_subset_collar e he
    have h1 := ((IsLocallyConstant.iff_eventually_eq b).2 fun t =>
      hd.collar t e hx).apply_eq_of_preconnectedSpace (0 + 1) 0
    exact mul_eq_left.1 ((hd.collar_add 0 e hx).symm.trans h1)

/-- A closed curve that does not return bounds no disc. -/
theorem IsNonreturning.not_boundsDisk (h : IsNonreturning T c n t p q) (hc : Continuous c)
    (hper : Function.Periodic c 1) : ¬ BoundsDisk (range c) := by
  classical
  rintro ⟨f, hf, hfc⟩
  have hmem : ∀ u, c u ∈ range f := fun u => image_subset_range _ _ (hfc ▸ mem_range_self u)
  let w : ℝ → Metric.closedBall (0 : ℂ) 1 := fun u => hf.toHomeomorph.symm ⟨c u, hmem u⟩
  have hw : Continuous w := hf.toHomeomorph.symm.continuous.comp (hc.subtype_mk _)
  have hfw : ∀ u, f (w u) = c u := fun u =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨c u, hmem u⟩)
  let r : ℝ → ℝ := fun s => 1 - (projIcc 0 1 zero_le_one s : ℝ)
  have hr : ∀ s, r s ∈ Icc (0 : ℝ) 1 := fun s => by
    have := (projIcc (0 : ℝ) 1 zero_le_one s).2
    constructor <;> linarith [this.1, this.2]
  let H : ℝ × ℝ → S := fun z => f ⟨(r z.1 : ℂ) * w z.2, by
    have h1 := mem_closedBall_zero_iff.1 (w z.2).2
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg (hr z.1).1]
    exact mul_le_one₀ (hr z.1).2 (norm_nonneg _) h1⟩
  have hH : Continuous H := by
    refine hf.continuous.comp (Continuous.subtype_mk (.mul ?_ ?_) _)
    · exact Complex.continuous_ofReal.comp ((continuous_const.sub
        (continuous_subtype_val.comp continuous_projIcc)).comp continuous_fst)
    · exact continuous_subtype_val.comp (hw.comp continuous_snd)
  have hwper : ∀ u, w (u + 1) = w u := fun u => hf.injective (by rw [hfw, hfw, hper])
  obtain ⟨τ, a, b, hd⟩ := exists_isDevelopment (T := T) hH fun s u => by
    simp only [H, hwper]
  have h0 : (fun u => H (0, u)) = c := funext fun u => by
    simp only [H, r, projIcc_left, sub_zero, Complex.ofReal_one, one_mul]
    exact hfw u
  have h1 : (fun u => H (1, u)) = fun _ => f ⟨0, by simp⟩ := funext fun u => by
    simp [H, r]
  obtain ⟨g, hg⟩ := h.exists_eq (h0 ▸ hd 0)
  have hτ : τ = 1 := IsDevelopment.eq_one (h1 ▸ hd 1)
  have h2 : FreeGroup.mk (crossingWord p q n) = 1 := by
    rw [hτ] at hg
    have : FreeGroup.mk (crossingWord p q n) = g * 1 * g⁻¹ := by rw [hg]; group
    simpa using this
  have h3 := (isCyclicallyReduced_crossingWord h.p_ne_q h.q_ne_p
    (by simpa using h.p_add 0)).isReduced.reduce_eq
  rw [← FreeGroup.toWord_mk, h2, FreeGroup.toWord_one] at h3
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  simp [hm, crossingWord] at h3

/-- A closed curve without double points is simple. -/
theorem isSimpleClosedCurve_range [T2Space S] (hc : Continuous c) (hper : Function.Periodic c 1)
    (hinj : ∀ u v, c u = c v → ∃ k : ℤ, v = u + k) : IsSimpleClosedCurve (range c) := by
  let φ : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hcont : Continuous (hper.lift ∘ φ.symm) :=
    (continuous_quot_lift _ hc).comp φ.symm.continuous
  have hinj' : Function.Injective hper.lift := by
    intro x y h
    induction x using QuotientAddGroup.induction_on with | _ u
    induction y using QuotientAddGroup.induction_on with | _ v
    obtain ⟨k, rfl⟩ := hinj u v h
    simp
  refine ⟨hper.lift ∘ φ.symm, (hcont.isClosedEmbedding (hinj'.comp φ.symm.injective)).isEmbedding,
    ?_⟩
  rw [φ.symm.surjective.range_comp]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    induction y using QuotientAddGroup.induction_on with | _ u
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(u : AddCircle (1 : ℝ)), rfl⟩

/-- **Curves that do not return are in normal position.**  Finitely many disjoint simple closed
curves, each of which crosses the edges of an ideal triangulation without returning, form a simple
diagram in normal position. -/
theorem isNormalPosition_iUnion_range {N : ℕ} {c : Fin N → ℝ → S} (hc : ∀ i, Continuous (c i))
    (hper : ∀ i, Function.Periodic (c i) 1)
    (hinj : ∀ i j u v, c i u = c j v → i = j ∧ ∃ k : ℤ, v = u + k)
    (h : ∀ i, ∃ n t p q, IsNonreturning T (c i) n t p q) :
    T.IsNormalPosition (⋃ i, range (c i)) := by
  have := T.t2Space
  have hdisj (g : S ≃ₜ S) :
      Pairwise (Function.onFun Disjoint fun i => range fun u => g (c i u)) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact hij (hinj i j u v (g.injective hv.symm)).1
  refine ⟨⟨N, fun i => range (c i), fun i => ?_, hdisj (Homeomorph.refl S), rfl⟩, fun e => ?_⟩
  · obtain ⟨n, t, p, q, hi⟩ := h i
    exact ⟨isSimpleClosedCurve_range (hc i) (hper i) fun u v huv => (hinj i i u v huv).2,
      hi.not_boundsDisk (hc i) (hper i)⟩
  refine le_antisymm ?_
    (inter_comm (T.edgeSet e) _ ▸ geometricIntersection_le_encard_inter_self _ _)
  obtain ⟨β, ⟨m, hm, hm0, -, rfl⟩, hβ⟩ := exists_isotopic_encard_inter_eq (T.edgeSet e)
    (⋃ i, range (c i))
  have hsum : ∀ g : S ≃ₜ S, ((⋃ i, range fun u => g (c i u)) ∩ T.edgeSet e).encard =
      ∑ i, ((range fun u => g (c i u)) ∩ T.edgeSet e).encard := fun g => by
    rw [iUnion_inter, encard_iUnion_of_finite fun i j hij =>
      (hdisj g hij).mono inter_subset_left inter_subset_left, finsum_eq_sum_of_fintype]
  have himage : m 1 '' ⋃ i, range (c i) = ⋃ i, range fun u => m 1 (c i u) := by
    simp only [image_iUnion, ← range_comp, Function.comp_def]
  rw [← hβ, inter_comm (T.edgeSet e), himage, hsum]
  refine (hsum (Homeomorph.refl S)).trans_le (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨n, t, p, q, hi⟩ := h i
  let H : ℝ × ℝ → S := fun z => m (projIcc 0 1 zero_le_one z.1) (c i z.2)
  have hH : Continuous H :=
    hm.comp (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk
      ((hc i).comp continuous_snd))
  have h0 : ∀ u, H (0, u) = c i u := fun u => by simp [H, hm0]
  have h1 : ∀ u, H (1, u) = m 1 (c i u) := fun u => by simp [H]
  have hle := hi.encard_le hH (fun s u => congrArg (m _) (hper i u)) h0 (fun u v huv =>
    (hinj i i u v ((m 1).injective (by rw [← h1, ← h1, huv]))).2) e
  simp only [h1] at hle
  exact hle

end Published3.NormalPosition
