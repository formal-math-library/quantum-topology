/-
The number of points at which a smooth map takes one of the values of a many-valued map.
-/
import Canon.Lemmas.Manifold.SignedZeros.ManyValued.Regular

/-!
# Labels that are drawn to one value

Let `e` be a smooth map to the model space and `b` a continuous `N`-valued map.  At a regular point
of `e` the labels `b` near the value of `e` may be drawn to this value.  If the point stays isolated
then it counts with the sign of `e`, as often as its value is one of the labels.

## Main results

* `SignedZeros.IsOrientedAtlas.exists_forall_hasManyNumber`: the number of zeros is the same along a
  path.
* `SignedZeros.IsOrientedAtlas.hasManyNumber_sub`: the number of points with `e x = b x k`.
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace SignedZeros

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] {N : ℕ}

/-- A continuous function of the value and the point gives many-valued maps. -/
theorem IsManyContinuousAt.comp {E' : Type*} [NormedAddCommGroup E'] {b : X → Fin N → E} {x : X}
    (hb : IsManyContinuousAt b x) {G : E × X → E'} (hG : ∀ k, ContinuousAt G (b x k, x)) :
    IsManyContinuousAt (fun y k => G (b y k, y)) x := fun ε hε => by
  have h (k : Fin N) : ∀ᶠ q in 𝓝 (b x k, x), ‖G q - G (b x k, x)‖ < ε :=
    ((hG k).sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hb.eventually_exists_perm h] with y ⟨π, hπ⟩
  exact ⟨π, fun k => (hπ k).self_of_nhds⟩

/-- Near a point the values with the property `p` keep it, if the other values do not get it and
there are not fewer values with this property. -/
theorem IsManyContinuousAt.eventually_forall {b : X → Fin N → E} {x₀ : X}
    (hb : IsManyContinuousAt b x₀) {p : E → Prop}
    (h : ∀ k, ¬ p (b x₀ k) → ∀ᶠ w in 𝓝 (b x₀ k), ¬ p w)
    (h' : ∀ᶠ x in 𝓝 x₀, ∃ π : Equiv.Perm (Fin N), ∀ k, p (b x₀ k) → p (b x (π k))) {w₀ : E}
    (hw₀ : p w₀) : ∀ᶠ q in 𝓝 (w₀, x₀), ∀ k, b q.2 k = q.1 → p q.1 := by
  classical
  have h1 (k : Fin N) : ∃ U ∈ 𝓝 w₀, ∀ᶠ w in 𝓝 (b x₀ k), ¬ p (b x₀ k) → ¬ p w ∧ w ∉ U := by
    by_cases hk : p (b x₀ k)
    · exact ⟨univ, univ_mem, by simp [hk]⟩
    · obtain ⟨U, V, hU, hV, hwU, hbV, hUV⟩ := t2_separation fun h : w₀ = b x₀ k => hk (h ▸ hw₀)
      exact ⟨U, hU.mem_nhds hwU, ((h k hk).and (hV.mem_nhds hbV)).mono fun w hw _ =>
        ⟨hw.1, disjoint_right.1 hUV hw.2⟩⟩
  choose U hU h1 using h1
  filter_upwards [continuousAt_fst.eventually (eventually_all.2 hU), continuousAt_snd.eventually h',
    continuousAt_snd.eventually (hb.eventually_exists_perm fun k => continuousAt_fst.eventually
      (h1 k))] with q hqU ⟨π, hπ⟩ ⟨π', hπ'⟩ l hl
  let A : Finset (Fin N) := {k | p (b x₀ k)}
  let B : Finset (Fin N) := {k | p (b q.2 k)}
  have h2 (k) (hk : ¬ p (b x₀ k)) := (hπ' k).self_of_nhds hk
  have h3 : B = A.map π'.toEmbedding := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · rw [Finset.mem_map_equiv, Finset.mem_filter_univ]
      by_contra h4
      have h5 := (h2 _ h4).1
      rw [π'.apply_symm_apply] at h5
      exact h5 ((Finset.mem_filter_univ k).1 hk)
    · rw [Finset.card_map, ← Finset.card_map π.toEmbedding]
      refine Finset.card_le_card fun k hk => ?_
      rw [Finset.mem_map_equiv, Finset.mem_filter_univ] at hk
      simpa [B] using hπ _ hk
  have h4 : l ∈ B := by
    rw [h3, Finset.mem_map_equiv, Finset.mem_filter_univ]
    by_contra h5
    have h6 := (h2 _ h5).2
    rw [π'.apply_symm_apply, hl] at h6
    exact h6 (hqU _)
  exact hl ▸ (Finset.mem_filter_univ l).1 h4

variable [NormedSpace ℝ E] {κ : X → OpenPartialHomeomorph X E}

namespace IsOrientedAtlas

variable [FiniteDimensional ℝ E] [T2Space X] (hκ : IsOrientedAtlas κ)
include hκ

/-- The number of zeros is the same along a path of many-valued maps, if the zeros are compact. -/
theorem exists_forall_hasManyNumber {Ω : Set (ℝ × X)} {F : ℝ → X → Fin N → E} (hΩ : IsOpen Ω)
    (hF : ∀ q ∈ Ω, IsManyContinuousAt (fun q : ℝ × X => F q.1 q.2) q) {I : Set ℝ}
    (hI : IsPreconnected I) (hc : IsCompact {q ∈ Ω | q.1 ∈ I ∧ ∃ k, F q.1 q.2 k = 0}) :
    ∃ n, ∀ t ∈ I, HasManyNumber κ {x | (t, x) ∈ Ω} (F t) n := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  have h1 (t : ℝ) (n : ℤ) (h : HasManyNumber κ {x | (t, x) ∈ Ω} (F t) n) :
      Classical.epsilon (HasManyNumber κ {x | (t, x) ∈ Ω} (F t)) = n :=
    hκ.hasManyNumber_unique (fun x hx ε hε =>
      (Continuous.prodMk_right t).continuousAt.eventually (hF (t, x) hx ε hε))
      (Classical.epsilon_spec ⟨n, h⟩) h
  have h2 : ContinuousOn (fun t => Classical.epsilon (HasManyNumber κ {x | (t, x) ∈ Ω} (F t))) I :=
    fun t ht => by
      obtain ⟨n, hn⟩ := hκ.exists_eventually_hasManyNumber hΩ hF ht hc
      exact tendsto_const_nhds.congr' (hn.mono fun s hs =>
        (h1 t n (hn.self_of_nhdsWithin ht)).trans (h1 s n hs).symm)
  refine ⟨Classical.epsilon (HasManyNumber κ {x | (t₀, x) ∈ Ω} (F t₀)), fun t ht => ?_⟩
  rw [← hI.constant h2 ht ht₀]
  obtain ⟨n, hn⟩ := hκ.exists_eventually_hasManyNumber hΩ hF ht hc
  exact Classical.epsilon_spec ⟨n, hn.self_of_nhdsWithin ht⟩

/-- **Labels**: an isolated point counts as often as its value is one of the labels, with its sign,
if it stays isolated while the labels near its value are drawn to the value. -/
theorem hasManyNumber_sub {e : X → E} {b : X → Fin N → E} {V : Set X} {x₀ : X} (hV : IsOpen V)
    (hx₀ : x₀ ∈ V) (he : ∀ᶠ x in 𝓝 x₀, SmoothAt κ e x) (he₀ : jacobianSign κ e x₀ ≠ 0)
    (hb : ∀ᶠ x in 𝓝 x₀, IsManyContinuousAt b x) (h0 : ∀ x ∈ V, ∀ k, e x = b x k → x = x₀)
    (h : ∀ᶠ q in 𝓝 (e x₀, x₀), (∃ k, b q.2 k = q.1) → ∀ s ∈ Icc (0 : ℝ) 1,
      e q.2 = q.1 + s • (e x₀ - q.1) → q.2 = x₀) :
    HasManyNumber κ V (fun x k => e x - b x k)
      (∑ᶠ (k) (_ : b x₀ k = e x₀), jacobianSign κ e x₀) := by
  classical
  have hec := hκ.continuousAt he.self_of_nhds
  -- the labels near the value
  obtain ⟨r, hr, hrb⟩ := exists_pos_forall_le (ε := fun k : {k // b x₀ k ≠ e x₀} =>
    ‖b x₀ k - e x₀‖ / 2) fun k => half_pos (norm_pos_iff.2 (sub_ne_zero.2 k.2))
  let p (q : E × X) : Prop := (‖q.1 - e x₀‖ < r ∧ ((∃ k, b q.2 k = q.1) → ∀ s ∈ Icc (0 : ℝ) 1,
    e q.2 = q.1 + s • (e x₀ - q.1) → q.2 = x₀)) ∨ (r < ‖q.1 - e x₀‖ ∧ e q.2 ≠ q.1)
  have hp (k : Fin N) : ∀ᶠ q in 𝓝 (b x₀ k, x₀), p q := by
    have h1 : ContinuousAt (fun q : E × X => ‖q.1 - e x₀‖) (b x₀ k, x₀) := by fun_prop
    by_cases hk : b x₀ k = e x₀
    · rw [hk] at h1 ⊢
      exact ((h1.eventually (gt_mem_nhds (by simpa using hr))).and h).mono fun q hq => .inl hq
    · have h2 := hrb ⟨k, hk⟩
      have h3 := norm_pos_iff.2 (sub_ne_zero.2 hk)
      exact ((h1.eventually (lt_mem_nhds (show r < _ by linarith))).and
        (((ContinuousAt.comp (x := (b x₀ k, x₀)) hec continuousAt_snd).ne_iff_eventually_ne
          continuousAt_fst).1 (Ne.symm hk))).mono fun q hq => .inr hq
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1 ((hV.eventually_mem hx₀).and ((he.and hb).and
    (hb.self_of_nhds.eventually_exists_perm hp)))
  have hWp : ∀ x ∈ W, ∀ k, p (b x k, x) := fun x hx k => by
    obtain ⟨π, hπ⟩ := (hW hx).2.2
    simpa using (hπ (π.symm k)).self_of_nhds
  -- the path
  let A (s : ℝ) (w : E) : E := if ‖w - e x₀‖ < r then w + s • (e x₀ - w) else w
  have hF : ∀ q ∈ (univ : Set ℝ) ×ˢ W,
      IsManyContinuousAt (fun (q : ℝ × X) k => e q.2 - A q.1 (b q.2 k)) q := fun q hq => by
    have h1 : IsManyContinuousAt (fun (q : ℝ × X) => b q.2) q := fun ε hε =>
      continuousAt_snd.eventually ((hW hq.2).2.1.2 ε hε)
    refine h1.comp (G := fun y => e y.2.2 - A y.2.1 y.1) fun k => .sub ?_ ?_
    · exact ContinuousAt.comp (x := (b q.2 k, q)) (hκ.continuousAt (hW hq.2).2.1.1)
        (continuousAt_snd.comp continuousAt_snd)
    · have h2 : ContinuousAt (fun y : E × ℝ × X => ‖y.1 - e x₀‖) (b q.2 k, q) := by fun_prop
      rcases hWp q.2 hq.2 k with h3 | h3
      · refine ContinuousAt.congr (f := fun y : E × ℝ × X => y.1 + y.2.1 • (e x₀ - y.1))
          (by fun_prop) ((h2.eventually (gt_mem_nhds h3.1)).mono fun y hy => (if_pos hy).symm)
      · exact continuousAt_fst.congr
          ((h2.eventually (lt_mem_nhds h3.1)).mono fun y hy => (if_neg hy.not_gt).symm)
  have hnear (k) (hk : ‖b x₀ k - e x₀‖ < r) : b x₀ k = e x₀ := by_contra fun h1 => by
    have h2 := hrb ⟨k, h1⟩
    linarith [norm_nonneg (b x₀ k - e x₀)]
  have hz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ W) (k) (hk : e x - A s (b x k) = 0) :
      x = x₀ ∧ b x₀ k = e x₀ := by
    rw [sub_eq_zero] at hk
    rcases hWp x hx k with h3 | h3
    · obtain rfl := h3.2 ⟨k, rfl⟩ s hs (hk.trans (if_pos h3.1))
      exact ⟨rfl, hnear k h3.1⟩
    · exact (h3.2 (hk.trans (if_neg h3.1.not_gt))).elim
  have hA (s : ℝ) : A s (e x₀) = e x₀ := by simp [A]
  obtain ⟨n, hn⟩ := hκ.exists_forall_hasManyNumber (F := fun s x k => e x - A s (b x k))
    (isOpen_univ.prod hWo) hF (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) <| by
      convert (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((finite_singleton x₀).subset
        (inter_subset_left (t := {x | ∃ k, b x₀ k = e x₀}))).isCompact using 1
      ext ⟨s, x⟩
      refine ⟨fun ⟨hx, hs, k, hk⟩ => ⟨hs, (hz s hs x hx.2 k hk).1, k, (hz s hs x hx.2 k hk).2⟩, ?_⟩
      rintro ⟨hs, rfl, k, hk⟩
      exact ⟨⟨trivial, hxW⟩, hs, k, by simp [hk, hA]⟩
  have hF' (s : ℝ) (x) (hx : x ∈ W) : IsManyContinuousAt (fun x k => e x - A s (b x k)) x :=
    fun ε hε => (Continuous.prodMk_right s).continuousAt.eventually (hF (s, x) ⟨trivial, hx⟩ ε hε)
  have h1 := hκ.hasManyNumber_of_regular hWo hxW (fun x hx k hk => (hz 1 (by simp) x hx k hk).1)
    (hF' 1) (g := fun _ x => e x - e x₀) (fun k hk => ⟨he.mono fun x hx => hx.sub contDiffAt_const,
      sub_self _, by rwa [jacobianSign_sub_const]⟩) ?_
  · have h2 : (∑ᶠ (k) (_ : b x₀ k = e x₀), jacobianSign κ e x₀) = n := by
      refine (finsum_congr fun k => ?_).trans (hκ.hasManyNumber_unique (hF' 1) h1
        (by simpa [hxW] using hn 1 (by simp)))
      rw [jacobianSign_sub_const]
      refine finsum_congr_Prop (propext ⟨fun hk => by simp [hk, hA], fun hk =>
        (hz 1 (by simp) x₀ hxW k hk).2⟩) fun _ => rfl
    have h3 (w : E) : A 0 w = w := by simp [A]
    have h4 : HasManyNumber κ W (fun x k => e x - b x k) n := by
      simpa [h3] using hn 0 (by simp)
    exact h2 ▸ h4.mono (fun x hx => (hW hx).1) fun x hx k hk => h0 x hx k (sub_eq_zero.1 hk) ▸ hxW
  · filter_upwards [hb.self_of_nhds r hr] with x ⟨π, hπ⟩
    refine ⟨π, fun k hk => ?_⟩
    have h2 := hπ k
    rw [(hz 1 (by simp) x₀ hxW k hk).2] at h2
    rw [show A 1 (b x (π k)) = e x₀ by simp [A, h2]]

/-- **Labels**: the number of points of `V` at which `e` has one of the values `b`.  These are the
points `y j`, and each of them stays isolated while the labels near its value are drawn to it. -/
theorem hasManyNumber_sub_of_finite {e : X → E} {b : X → Fin N → E} {V : Set X} (hV : IsOpen V)
    (he : ∀ x, SmoothAt κ e x) (hb : ∀ x ∈ V, IsManyContinuousAt b x) {ι : Type*} [Fintype ι]
    {y : ι → X} (hy : Function.Injective y) (hyV : ∀ j, y j ∈ V)
    (h0 : ∀ x ∈ V, ∀ k, e x = b x k → x ∈ range y)
    (h : ∀ j, jacobianSign κ e (y j) ≠ 0 ∧ ∀ᶠ q in 𝓝 (e (y j), y j), (∃ k, b q.2 k = q.1) →
      ∀ s ∈ Icc (0 : ℝ) 1, e q.2 = q.1 + s • (e (y j) - q.1) → q.2 = y j) :
    HasManyNumber κ V (fun x k => e x - b x k)
      (∑ j, ∑ᶠ (k) (_ : b (y j) k = e (y j)), jacobianSign κ e (y j)) := by
  obtain ⟨U, hU, hUd⟩ := (finite_range y).t2_separation
  have hd : Pairwise (Function.onFun Disjoint fun j => V ∩ U (y j)) := fun j k hjk =>
    (hUd (mem_range_self j) (mem_range_self k) (hy.ne hjk)).mono inter_subset_right
      inter_subset_right
  have h1 (j : ι) := hκ.hasManyNumber_sub (hV.inter (hU (y j)).2) ⟨hyV j, (hU (y j)).1⟩
    (.of_forall he) (h j).1 ((hV.eventually_mem (hyV j)).mono hb) (fun x hx k hk => by
      obtain ⟨j', rfl⟩ := h0 x hx.1 k hk
      exact by_contra fun hne => disjoint_left.1 (hd fun h => hne (congrArg y h))
        ⟨hx.1, (hU _).1⟩ hx)
    (h j).2
  refine (hκ.hasManyNumber_iUnion (fun j x hx => ?_) hd h1).mono (iUnion_subset fun j =>
    inter_subset_left) fun x hx k hk => ?_
  · exact (hb x hx.1).comp (G := fun q => e q.2 - q.1) fun k => .sub
      (ContinuousAt.comp (x := (b x k, x)) (hκ.continuousAt (he x)) continuousAt_snd)
      continuousAt_fst
  · obtain ⟨j, rfl⟩ := h0 x hx k (sub_eq_zero.1 hk)
    exact mem_iUnion.2 ⟨j, hx, (hU _).1⟩

end IsOrientedAtlas

end SignedZeros
