/-
The signs of the ends of an oriented one-manifold.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The ends of a one-dimensional moduli space cancel

A Hausdorff space with charts in the line whose changes preserve the order is an oriented
one-manifold.  Let finitely many disjoint closed half-lines be its ends, with a compact complement
of the open half-lines, and let the sign of an end be `1` where it runs in the positive direction.
The signs add up to zero.  The proof is by counting: finitely many marked points cut the compact
part into segments, and each segment has one initial and one final point.

## Main results

* `FarTopology.InstantonClosed.IsEndSystem.sum_eq_zero`: the signs of the ends add up to zero.
* `FarTopology.InstantonClosed.sum_endSign_eq_zero`: the same for ends given by open half-lines
  in a space charted on the line.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {X ι E : Type*} [TopologicalSpace X]

/-- A segment from `v` to `w` of the positive direction of the charts `φ`, with interior in `K`
and free of the marked points `S`. -/
def IsSegment (φ : ι → OpenPartialHomeomorph X ℝ) (S K : Set X) (v w : X) : Prop :=
  ∃ (k : ι) (a b : ℝ), a < b ∧ Icc a b ⊆ (φ k).target ∧ (φ k).symm a = v ∧ (φ k).symm b = w ∧
    (φ k).symm '' Ioo a b ⊆ K \ S

/-- Charts change preserving the order: each pair of charts agrees on which nearby points lie on
the positive side. -/
def IsOrientedAtlas (φ : ι → OpenPartialHomeomorph X ℝ) : Prop :=
  (∀ x, ∃ k, x ∈ (φ k).source) ∧
    ∀ k l, ∀ x ∈ (φ k).source, x ∈ (φ l).source →
      ∀ᶠ y in 𝓝 x, (φ k x < φ k y ↔ φ l x < φ l y)

/-- The half-lines `e` are ends with the signs `σ`: disjoint closed embedded half-lines with
open interiors and compact complement, where the sign tells the direction in which each one
leaves its origin. -/
structure IsEndSystem (φ : ι → OpenPartialHomeomorph X ℝ) (e : E → ℝ → X) (σ : E → ℤ) :
    Prop where
  /-- Each half-line is closed and embedded. -/
  isClosedEmbedding : ∀ i, IsClosedEmbedding ((Ici (0 : ℝ)).domRestrict (e i))
  /-- Its interior is open. -/
  isOpen_image : ∀ i, IsOpen (e i '' Ioi 0)
  /-- Two half-lines are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (e i '' Ici 0) (e j '' Ici 0)
  /-- What is left is compact. -/
  isCompact_compl : IsCompact (⋃ i, e i '' Ioi 0)ᶜ
  /-- The sign is `1` for a half-line in the positive direction and `-1` for the other one. -/
  sign : ∀ i k, e i 0 ∈ (φ k).source → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    σ i = 1 ∧ φ k (e i 0) < φ k (e i t) ∨ σ i = -1 ∧ φ k (e i t) < φ k (e i 0)

variable {φ : ι → OpenPartialHomeomorph X ℝ} {e : E → ℝ → X} {σ : E → ℤ}

/-- A point where a half-line starts lies in the compact part. -/
theorem IsEndSystem.zero_mem_compl (h : IsEndSystem φ e σ) (i : E) :
    e i 0 ∈ (⋃ j, e j '' Ioi 0)ᶜ := by
  simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
  intro j t ht htj
  by_cases hij : j = i
  · subst hij
    have := (h.isClosedEmbedding j).injective (a₁ := ⟨t, mem_Ici.2 (le_of_lt ht)⟩)
      (a₂ := ⟨0, self_mem_Ici⟩) htj
    exact (ne_of_gt ht) (congrArg Subtype.val this)
  · exact (h.disjoint hij).le_bot ⟨⟨t, mem_Ici.2 (le_of_lt ht), htj⟩, 0, self_mem_Ici, rfl⟩

/-- Different half-lines start at different points. -/
theorem IsEndSystem.injective_zero (h : IsEndSystem φ e σ) : Function.Injective fun i => e i 0 :=
  fun _ _ hij => by_contra fun hne =>
    (h.disjoint hne).le_bot ⟨⟨0, self_mem_Ici, rfl⟩, 0, self_mem_Ici, hij.symm⟩

/-- In a chart at its origin a half-line fills an interval on the side of its sign, and on the
other side no point of it is near. -/
theorem IsEndSystem.exists_side [Finite E] (h : IsEndSystem φ e σ) (i : E) (k : ι)
    (hk : e i 0 ∈ (φ k).source) :
    ∃ δ > 0, Ioo (φ k (e i 0) - δ) (φ k (e i 0) + δ) ⊆ (φ k).target ∧
      (σ i = 1 ∧
          (φ k).symm '' Ioo (φ k (e i 0)) (φ k (e i 0) + δ) ⊆ e i '' Ioi 0 ∧
          Disjoint ((φ k).symm '' Ioo (φ k (e i 0) - δ) (φ k (e i 0))) (e i '' Ioi 0) ∨
        σ i = -1 ∧
          (φ k).symm '' Ioo (φ k (e i 0) - δ) (φ k (e i 0)) ⊆ e i '' Ioi 0 ∧
          Disjoint ((φ k).symm '' Ioo (φ k (e i 0)) (φ k (e i 0) + δ)) (e i '' Ioi 0)) := by
  set p := φ k (e i 0) with hp
  have hcont : ContinuousOn (e i) (Ici 0) :=
    continuousOn_iff_continuous_domRestrict.2 (h.isClosedEmbedding i).continuous
  have hsrc : ∀ᶠ t in 𝓝[≥] (0 : ℝ), e i t ∈ (φ k).source :=
    hcont.continuousWithinAt self_mem_Ici ((φ k).open_source.mem_nhds hk)
  obtain ⟨s, hs, hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((h.sign i k hk).and (hsrc.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)))
  have hs0 : (0 : ℝ) < s := hs
  have hsrc' : MapsTo (e i) (Icc 0 s) (φ k).source := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact hk
    · exact (hgood ⟨h0, ht.2⟩).2
  have hf : ContinuousOn (fun t => φ k (e i t)) (Icc 0 s) :=
    (φ k).continuousOn.comp (hcont.mono Icc_subset_Ici_self) hsrc'
  -- the far part of the half-line stays away from the origin
  have hfar : IsClosed (e i '' Ici s) := by
    have := (h.isClosedEmbedding i).isClosedMap _
      (isClosed_Ici.preimage continuous_subtype_val : IsClosed {t : Ici (0 : ℝ) | s ≤ t.1})
    convert this using 1
    ext x
    simp only [mem_image, Set.domRestrict_apply, Subtype.exists, mem_Ici]
    exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, hs0.le.trans ht, ht, hx⟩, fun ⟨t, _, ht, hx⟩ => ⟨t, ht, hx⟩⟩
  have hv : e i 0 ∉ e i '' Ici s := fun ⟨t, ht, hte⟩ => by
    have := (h.isClosedEmbedding i).injective (a₁ := ⟨t, hs0.le.trans ht⟩)
      (a₂ := ⟨0, self_mem_Ici⟩) hte
    exact (hs0.trans_le ht).ne' (congrArg Subtype.val this)
  have hU : (φ k).target ∩ (φ k).symm ⁻¹' (e i '' Ici s)ᶜ ∈ 𝓝 p :=
    ((φ k).isOpen_inter_preimage_symm hfar.isOpen_compl).mem_nhds
      ⟨(φ k).map_source hk, by simpa [hp, (φ k).left_inv hk] using hv⟩
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hU
  rw [Real.ball_eq_Ioo] at hball
  set q := φ k (e i s) with hq
  have hqp : q ≠ p := fun hh => hv ⟨s, self_mem_Ici, (φ k).injOn (hsrc' ⟨hs0.le, le_rfl⟩) hk hh⟩
  refine ⟨min δ₀ |q - p|, lt_min hδ₀ (abs_pos.2 (sub_ne_zero.2 hqp)), fun x hx =>
    (hball (show x ∈ Ioo (p - δ₀) (p + δ₀) from ⟨by linarith [hx.1, min_le_left δ₀ |q - p|],
      by linarith [hx.2, min_le_left δ₀ |q - p|]⟩)).1, ?_⟩
  have hpos : 0 < min δ₀ |q - p| := lt_min hδ₀ (abs_pos.2 (sub_ne_zero.2 hqp))
  -- a point of the half-line near the origin is on the side of the sign
  have hside : ∀ x ∈ Ioo (p - min δ₀ |q - p|) (p + min δ₀ |q - p|),
      (φ k).symm x ∈ e i '' Ioi 0 → σ i = 1 ∧ p < x ∨ σ i = -1 ∧ x < p := by
    intro x hx ⟨t, ht, hte⟩
    obtain ⟨hxt, hxfar⟩ := hball (show x ∈ Ioo (p - δ₀) (p + δ₀) from
      ⟨by linarith [hx.1, min_le_left δ₀ |q - p|], by linarith [hx.2, min_le_left δ₀ |q - p|]⟩)
    have hts : t < s := not_le.1 fun hle => hxfar ⟨t, hle, hte⟩
    have hx' : φ k (e i t) = x := by rw [hte, (φ k).right_inv hxt]
    simpa [hx'] using (hgood ⟨ht, hts.le⟩).1
  -- the intermediate values fill the side of the sign
  have hfill : ∀ x, x ∈ Ioo p q ∨ x ∈ Ioo q p → (φ k).symm x ∈ e i '' Ioi 0 := by
    intro x hx
    obtain ⟨t, ht, htx⟩ : x ∈ (fun t => φ k (e i t)) '' Ioo 0 s := by
      rcases hx with hx | hx
      exacts [intermediate_value_Ioo hs0.le hf hx, intermediate_value_Ioo' hs0.le hf hx]
    exact ⟨t, ht.1, by rw [← htx, (φ k).left_inv (hsrc' (Ioo_subset_Icc_self ht))]⟩
  rcases (hgood (right_mem_Ioc.2 hs0)).1 with ⟨hσ, hlt⟩ | ⟨hσ, hlt⟩
  · refine .inl ⟨hσ, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine hfill x (.inl ⟨hx.1, ?_⟩)
      linarith [hx.2, min_le_right δ₀ |q - p|, abs_of_pos (sub_pos.2 hlt)]
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ hxe
      rcases hside x ⟨hx.1, by linarith [hx.2]⟩ hxe with h1 | h1
      · exact lt_asymm h1.2 hx.2
      · omega
  · refine .inr ⟨hσ, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine hfill x (.inr ⟨?_, hx.2⟩)
      linarith [hx.1, min_le_right δ₀ |q - p|, abs_of_neg (sub_neg.2 hlt)]
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ hxe
      rcases hside x ⟨by linarith [hx.1], hx.2⟩ hxe with h1 | h1
      · omega
      · exact lt_asymm h1.2 hx.1

/-- A chart carries a closed interval in its target to the closure of the open one. -/
theorem symm_mem_closure_of_subset_target (ψ : OpenPartialHomeomorph X ℝ) {a b x : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ ψ.target) (hx : x ∈ Icc a b) :
    ψ.symm x ∈ closure (ψ.symm '' Ioo a b) :=
  ((ψ.continuousOn_symm.mono hsub).continuousWithinAt hx).mono Ioo_subset_Icc_self
    |>.mem_closure_image (by rwa [closure_Ioo hab.ne])

/-- Two segments with the same final point have the same initial point. -/
theorem IsSegment.left_unique [T2Space X] (hφ : IsOrientedAtlas φ) {S K : Set X} {v v' w : X}
    (hv : v ∈ S) (hv' : v' ∈ S) (hw : w ∈ S) (h : IsSegment φ S K v w)
    (h' : IsSegment φ S K v' w) : v = v' := by
  obtain ⟨k, a, b, hab, hsub, rfl, hb, hint⟩ := h
  obtain ⟨l, a', b', hab', hsub', rfl, hb', hint'⟩ := h'
  set γ := (φ k).symm '' Ioo a b
  set γ' := (φ l).symm '' Ioo a' b'
  have hdis : Disjoint γ S := disjoint_left.2 fun _ hx => (hint hx).2
  have hdis' : Disjoint γ' S := disjoint_left.2 fun _ hx => (hint' hx).2
  -- the two open segments are connected, open, and meet just before their common end
  have hwk : w ∈ (φ k).source := hb ▸ (φ k).map_target (hsub (right_mem_Icc.2 hab.le))
  have hwl : w ∈ (φ l).source := hb' ▸ (φ l).map_target (hsub' (right_mem_Icc.2 hab'.le))
  have hpk : φ k w = b := by rw [← hb, (φ k).right_inv (hsub (right_mem_Icc.2 hab.le))]
  have hpl : φ l w = b' := by rw [← hb', (φ l).right_inv (hsub' (right_mem_Icc.2 hab'.le))]
  have htend : Tendsto (φ k).symm (𝓝[<] b) (𝓝 w) := by
    rw [← hb]
    exact ((φ k).continuousAt_symm (hsub (right_mem_Icc.2 hab.le))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ y in 𝓝 w, (φ k w < φ k y ↔ φ l w < φ l y) ∧ y ∈ (φ l).source ∧ a' < φ l y :=
    (hφ.2 k l w hwk hwl).and (Filter.Eventually.and ((φ l).open_source.mem_nhds hwl)
      ((φ l).continuousAt hwl |>.eventually_const_lt (hpl ▸ hab')))
  obtain ⟨x, hx, hev⟩ :=
    (Filter.Eventually.and (p := fun x => x ∈ Ioo a b) (Ioo_mem_nhdsLT hab)
      (htend.eventually hev)).exists
  have hxt : x ∈ (φ k).target := hsub (Ioo_subset_Icc_self hx)
  have hmeet : ((φ k).symm x) ∈ γ ∩ γ' := by
    refine ⟨mem_image_of_mem _ hx, φ l ((φ k).symm x), ⟨hev.2.2, ?_⟩, (φ l).left_inv hev.2.1⟩
    rw [← hpl]
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun heq => ?_
    · have := hev.1.2 hlt
      rw [hpk, (φ k).right_inv hxt] at this
      exact lt_asymm this hx.2
    · have := (φ l).injOn hev.2.1 hwl heq
      exact disjoint_left.1 hdis (mem_image_of_mem _ hx) (this ▸ hw)
  have key : ∀ {k l : ι} {a b a' b' : ℝ}, a' < b' → Icc a b ⊆ (φ k).target →
      Icc a' b' ⊆ (φ l).target → (φ l).symm a' ∈ S → (φ l).symm b' ∈ S →
      Disjoint ((φ k).symm '' Ioo a b) S →
      ((φ k).symm '' Ioo a b ∩ (φ l).symm '' Ioo a' b').Nonempty →
      (φ k).symm '' Ioo a b ⊆ (φ l).symm '' Ioo a' b' := by
    intro k l a b a' b' _ hsub hsub' ha hb hdis hne
    have hconn : IsPreconnected ((φ k).symm '' Ioo a b) := isPreconnected_Ioo.image _
      ((φ k).continuousOn_symm.mono (Ioo_subset_Icc_self.trans hsub))
    refine hconn.subset_of_closure_inter_subset
      ((φ l).isOpen_image_symm_of_subset_target isOpen_Ioo (Ioo_subset_Icc_self.trans hsub'))
      hne ?_
    rintro y ⟨hy, hyγ⟩
    have hcl : IsClosed ((φ l).symm '' Icc a' b') :=
      (isCompact_Icc.image_of_continuousOn ((φ l).continuousOn_symm.mono hsub')).isClosed
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono Ioo_subset_Icc_self) hcl hy
    refine mem_image_of_mem _ ⟨lt_of_le_of_ne hz.1 fun hza => ?_, lt_of_le_of_ne hz.2 fun hzb => ?_⟩
    · exact disjoint_left.1 hdis hyγ (hza ▸ ha)
    · exact disjoint_left.1 hdis hyγ (hzb ▸ hb)
  have hγ : γ = γ' := Subset.antisymm
    (key hab' hsub hsub' hv' (hb' ▸ hw) hdis ⟨_, hmeet⟩)
    (key hab hsub' hsub hv (hb ▸ hw) hdis' ⟨_, hmeet.2, hmeet.1⟩)
  have hcl : IsClosed ((φ l).symm '' Icc a' b') :=
    (isCompact_Icc.image_of_continuousOn ((φ l).continuousOn_symm.mono hsub')).isClosed
  obtain ⟨z, hz, hze⟩ := closure_minimal (image_mono Ioo_subset_Icc_self) hcl
    (show (φ k).symm a ∈ closure γ' from
      hγ ▸ symm_mem_closure_of_subset_target _ hab hsub (left_mem_Icc.2 hab.le))
  rcases eq_or_lt_of_le hz.1 with rfl | h1
  · exact hze.symm
  rcases eq_or_lt_of_le hz.2 with rfl | h2
  · have := (φ k).symm.injOn (hsub (left_mem_Icc.2 hab.le)) (hsub (right_mem_Icc.2 hab.le))
      (hze.symm.trans (hb'.trans hb.symm))
    exact absurd this hab.ne
  · exact absurd hv (disjoint_left.1 hdis' (hze ▸ mem_image_of_mem _ ⟨h1, h2⟩))

/-- A point just before the final point of a segment. -/
theorem exists_mem_Ioo_of_gt {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ x, x ∈ Ioo a b ∧ x ∈ Ioo (b - δ) b :=
  ⟨max ((a + b) / 2) (b - δ / 2), ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith)
    (by linarith)⟩, lt_max_of_lt_right (by linarith), max_lt (by linarith) (by linarith)⟩

/-- The incoming half-lines are at most as many as the outgoing ones. -/
theorem card_neg_le_card_pos [T2Space X] [Fintype E] (hφ : IsOrientedAtlas φ)
    (h : IsEndSystem φ e σ) :
    (Finset.univ.filter fun i => σ i = -1).card ≤ (Finset.univ.filter fun i => σ i = 1).card := by
  classical
  set K := (⋃ i, e i '' Ioi 0)ᶜ with hK
  have hKc : IsClosed K := h.isCompact_compl.isClosed
  choose kk hkk using hφ.1
  have hbox : ∀ x, ∃ a b, a < φ (kk x) x ∧ φ (kk x) x < b ∧ Icc a b ⊆ (φ (kk x)).target := by
    intro x
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
      ((φ (kk x)).open_target.mem_nhds ((φ (kk x)).map_source (hkk x)))
    refine ⟨φ (kk x) x - ε / 2, φ (kk x) x + ε / 2, by linarith, by linarith, fun y hy => hsub ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  choose a b ha hb hab using hbox
  obtain ⟨t, ht⟩ := h.isCompact_compl.elim_finite_subcover
    (fun x => (φ (kk x)).symm '' Ioo (a x) (b x))
    (fun x => (φ (kk x)).isOpen_image_symm_of_subset_target isOpen_Ioo
      (Ioo_subset_Icc_self.trans (hab x)))
    fun x _ => mem_iUnion.2 ⟨x, _, ⟨ha x, hb x⟩, (φ (kk x)).left_inv (hkk x)⟩
  set S : Finset X := (t.image fun x => (φ (kk x)).symm (b x)).filter (· ∈ K) ∪
    Finset.univ.image fun i => e i 0 with hS
  have hSK : ∀ v ∈ S, v ∈ K := by
    simp only [hS, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    rintro v (⟨-, hv⟩ | ⟨i, -, rfl⟩)
    exacts [hv, h.zero_mem_compl i]
  have he0 : ∀ i, e i 0 ∈ S := fun i => by simp [hS]
  -- every point but the outgoing origins starts a segment, which ends at no incoming origin
  have hnext : ∀ v ∈ S, (∀ i, σ i = 1 → e i 0 ≠ v) →
      ∃ w ∈ S, (∀ i, σ i = -1 → e i 0 ≠ w) ∧ IsSegment φ S K v w := by
    intro v hv hout
    obtain ⟨x, hxt, c, hc, hcv⟩ : ∃ x ∈ t, ∃ c ∈ Ioo (a x) (b x), (φ (kk x)).symm c = v := by
      simpa using ht (hSK v hv)
    set ψ := φ (kk x) with hψ
    have hT : ∀ y ∈ Icc c (b x), y ∈ ψ.target := fun y hy =>
      hab x ⟨hc.1.le.trans hy.1, hy.2⟩
    set T : Finset ℝ := insert (b x)
      ((S.filter fun u => u ∈ ψ.source ∧ c < ψ u ∧ ψ u ≤ b x).image ψ) with hTdef
    obtain ⟨m, hm, hmin⟩ := T.exists_min_image id ⟨b x, Finset.mem_insert_self _ _⟩
    simp only [id] at hmin
    have hm' : c < m ∧ m ≤ b x := by
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact ⟨hc.2, le_rfl⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hm
        exact (Finset.mem_filter.1 hu).2.2
    have hsub : Icc c m ⊆ ψ.target := fun y hy => hT y ⟨hy.1, hy.2.trans hm'.2⟩
    set γ := ψ.symm '' Ioo c m
    have hfree : ∀ y ∈ γ, y ∉ S := by
      rintro _ ⟨y, hy, rfl⟩ hyS
      have hyt := hsub (Ioo_subset_Icc_self hy)
      have : y ∈ T := Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨ψ.symm y,
        Finset.mem_filter.2 ⟨hyS, ψ.map_target hyt, by rw [ψ.right_inv hyt]; exact hy.1,
          by rw [ψ.right_inv hyt]; exact hy.2.le.trans hm'.2⟩, ψ.right_inv hyt⟩)
      exact not_lt.2 (hmin y this) hy.2
    have hvγ : v ∈ closure γ :=
      hcv ▸ symm_mem_closure_of_subset_target ψ hm'.1 hsub (left_mem_Icc.2 hm'.1.le)
    have hvs : v ∈ ψ.source := hcv ▸ ψ.map_target (hsub (left_mem_Icc.2 hm'.1.le))
    have hψv : ψ v = c := by rw [← hcv, ψ.right_inv (hsub (left_mem_Icc.2 hm'.1.le))]
    have hγK : γ ⊆ K := by
      intro y hy
      simp only [hK, mem_compl_iff, mem_iUnion, not_exists]
      intro i hi
      have hcl : IsClosed (e i '' Ici 0) := by
        simpa [range_domRestrict] using (h.isClosedEmbedding i).isClosed_range
      have hconn : IsPreconnected γ := isPreconnected_Ioo.image _
        (ψ.continuousOn_symm.mono (Ioo_subset_Icc_self.trans hsub))
      have hall : γ ⊆ e i '' Ioi 0 := by
        refine hconn.subset_of_closure_inter_subset (h.isOpen_image i) ⟨y, hy, hi⟩ ?_
        rintro z ⟨hz, hzγ⟩
        obtain ⟨s, hs, rfl⟩ := closure_minimal (image_mono Ioi_subset_Ici_self) hcl hz
        refine ⟨s, show (0 : ℝ) < s from lt_of_le_of_ne hs fun hs0 => hfree _ hzγ ?_, rfl⟩
        exact hs0 ▸ he0 i
      obtain ⟨s, hs, hse⟩ := closure_minimal (hall.trans (image_mono Ioi_subset_Ici_self)) hcl hvγ
      have hvi : e i 0 = v := by
        rcases eq_or_lt_of_le (mem_Ici.1 hs) with rfl | hs
        · exact hse
        · exact absurd (hSK v hv) fun hvK => hvK (mem_iUnion.2 ⟨i, s, hs, hse⟩)
      subst hvi
      obtain ⟨δ, hδ, -, hside⟩ := h.exists_side i (kk x) hvs
      rw [← hψ, hψv] at hside
      rcases hside with ⟨hσ, -⟩ | ⟨-, -, hdis⟩
      · exact hout i hσ rfl
      · obtain ⟨z, hz1, hz2⟩ : ∃ z, z ∈ Ioo c m ∧ z ∈ Ioo c (c + δ) :=
          ⟨c + min ((m - c) / 2) (δ / 2), by
            constructor <;>
              linarith [lt_min (half_pos (sub_pos.2 hm'.1)) (half_pos hδ),
                min_le_left ((m - c) / 2) (δ / 2), hm'.1], by
            constructor <;>
              linarith [lt_min (half_pos (sub_pos.2 hm'.1)) (half_pos hδ),
                min_le_right ((m - c) / 2) (δ / 2), hδ]⟩
        exact disjoint_left.1 hdis (mem_image_of_mem _ hz2) (hall (mem_image_of_mem _ hz1))
    have hwK : ψ.symm m ∈ K := closure_minimal hγK hKc
      (symm_mem_closure_of_subset_target ψ hm'.1 hsub (right_mem_Icc.2 hm'.1.le))
    have hwS : ψ.symm m ∈ S := by
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact Finset.mem_union_left _ (Finset.mem_filter.2
          ⟨Finset.mem_image.2 ⟨x, hxt, rfl⟩, hwK⟩)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hm
        rw [ψ.left_inv (Finset.mem_filter.1 hu).2.1]
        exact (Finset.mem_filter.1 hu).1
    refine ⟨ψ.symm m, hwS, fun i hσ hi => ?_, kk x, c, m, hm'.1, hsub, hcv, rfl,
      fun y hy => ⟨hγK hy, hfree y hy⟩⟩
    have hmt := hsub (right_mem_Icc.2 hm'.1.le)
    obtain ⟨δ, hδ, -, hside⟩ := h.exists_side i (kk x) (hi ▸ ψ.map_target hmt)
    rw [← hψ, hi, ψ.right_inv hmt] at hside
    rcases hside with ⟨hσ', -⟩ | ⟨-, hfill, -⟩
    · omega
    · obtain ⟨z, hz1, hz2⟩ := exists_mem_Ioo_of_gt hm'.1 hδ
      exact hγK (mem_image_of_mem _ hz1) (mem_iUnion.2 ⟨i, hfill (mem_image_of_mem _ hz2)⟩)
  set P := S \ (Finset.univ.filter fun i => σ i = 1).image fun i => e i 0
  set Q := S \ (Finset.univ.filter fun i => σ i = -1).image fun i => e i 0
  have hP : ∀ v ∈ P, ∃ w ∈ Q, IsSegment φ S K v w := fun v hv => by
    simp only [P, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and] at hv
    obtain ⟨w, hw, hin, hseg⟩ := hnext v hv.1 hv.2
    refine ⟨w, ?_, hseg⟩
    simp only [Q, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and]
    exact ⟨hw, hin⟩
  choose! f hfQ hfseg using hP
  have hcard : P.card ≤ Q.card := Finset.card_le_card_of_injOn f hfQ fun v hv v' hv' hvv' =>
    (hfseg v hv).left_unique hφ (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv').1
      (Finset.mem_sdiff.1 (hfQ v hv)).1 (hvv' ▸ hfseg v' hv')
  have hsubS : ∀ u : Finset E, (u.image fun i => e i 0) ⊆ S := fun u w hw => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact he0 i
  simp only [P, Q, Finset.card_sdiff_of_subset (hsubS _),
    Finset.card_image_of_injective _ h.injective_zero] at hcard
  have := Finset.card_le_card (hsubS (Finset.univ.filter fun i => σ i = -1))
  rw [Finset.card_image_of_injective _ h.injective_zero] at this
  omega

/-- **The signs of the ends of an oriented one-manifold add up to zero.** -/
theorem IsEndSystem.sum_eq_zero [T2Space X] [Fintype E] (h : IsEndSystem φ e σ)
    (hφ : IsOrientedAtlas φ) : ∑ i, σ i = 0 := by
  classical
  let ψ : ι → OpenPartialHomeomorph X ℝ := fun k => (φ k).transHomeomorph (Homeomorph.neg ℝ)
  have hsrc : ∀ k, (ψ k).source = (φ k).source := fun k => rfl
  have hψ : IsOrientedAtlas ψ := by
    refine ⟨hφ.1, fun k l x hk hl => ?_⟩
    filter_upwards [hφ.2 k l x hk hl, (φ k).open_source.mem_nhds hk,
      (φ l).open_source.mem_nhds hl] with y hy hyk hyl
    change -φ k x < -φ k y ↔ -φ l x < -φ l y
    simp only [neg_lt_neg_iff]
    rcases eq_or_ne y x with rfl | hne
    · simp
    have h1 : φ k y ≠ φ k x := fun hh => hne ((φ k).injOn hyk hk hh)
    have h2 : φ l y ≠ φ l x := fun hh => hne ((φ l).injOn hyl hl hh)
    exact ⟨fun hh => (not_lt.1 fun h' => lt_asymm hh (hy.2 h')).lt_of_ne h2,
      fun hh => (not_lt.1 fun h' => lt_asymm hh (hy.1 h')).lt_of_ne h1⟩
  have h' : IsEndSystem ψ e fun i => -σ i :=
    ⟨h.isClosedEmbedding, h.isOpen_image, h.disjoint, h.isCompact_compl, fun i k hk => by
      filter_upwards [h.sign i k hk] with t ht
      change -σ i = 1 ∧ -φ k (e i 0) < -φ k (e i t) ∨ -σ i = -1 ∧ -φ k (e i t) < -φ k (e i 0)
      simp only [neg_lt_neg_iff]
      rcases ht with ⟨hs, hlt⟩ | ⟨hs, hlt⟩
      exacts [.inr ⟨by omega, hlt⟩, .inl ⟨by omega, hlt⟩]⟩
  have h1 := card_neg_le_card_pos hφ h
  have h2 := card_neg_le_card_pos hψ h'
  simp only [neg_eq_iff_eq_neg, neg_neg] at h2
  have hunit : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    obtain ⟨k, hk⟩ := hφ.1 (e i 0)
    obtain ⟨t, ht⟩ := (h.sign i k hk).exists
    exact ht.imp And.left And.left
  rw [show ∑ i, σ i = ∑ i, ((if σ i = 1 then (1 : ℤ) else 0) - if σ i = -1 then 1 else 0) from
    Finset.sum_congr rfl fun i _ => by rcases hunit i with hi | hi <;> simp [hi],
    Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  omega

/-- **Ends given by open half-lines.**  In a space charted on the line with order preserving
changes, disjoint open half-lines, closed away from their origins and with compact complement of
their far parts, have signs that add up to zero. -/
theorem sum_endSign_eq_zero [T2Space X] [ChartedSpace ℝ X] [Fintype E]
    (hor : ∀ x y z : X, z ∈ (chartAt ℝ x).source → z ∈ (chartAt ℝ y).source →
      ∀ᶠ w in 𝓝 z, (chartAt ℝ x w < chartAt ℝ x z ↔ chartAt ℝ y w < chartAt ℝ y z))
    (G : E → ℝ → X) (σ : E → ℤ)
    (hG : ∀ i, IsOpenEmbedding ((Ioi (0 : ℝ)).domRestrict (G i)))
    (hdisj : Pairwise fun i j => Disjoint (G i '' Ioi 0) (G j '' Ioi 0))
    (hclosed : ∀ i (T : ℝ), 0 < T → IsClosed (G i '' Ici T))
    (hcpt : ∀ T, 0 ≤ T → IsCompact (⋃ i, G i '' Ioi T)ᶜ)
    (hσ : ∀ i, IsUnit (σ i)) (hdir : ∀ i (t : ℝ), 0 < t → ∀ x, G i t ∈ (chartAt ℝ x).source →
      ∀ᶠ s in 𝓝[>] t, if σ i = 1 then chartAt ℝ x (G i t) < chartAt ℝ x (G i s)
        else chartAt ℝ x (G i s) < chartAt ℝ x (G i t)) :
    ∑ i, σ i = 0 := by
  -- the half-lines from time one
  have himage : ∀ i (S : Set ℝ), (fun s => G i (s + 1)) '' S = G i '' ((· + 1) '' S) := fun i S =>
    (image_image (G i) (· + 1) S).symm
  have h1 : (· + 1) '' Ici (0 : ℝ) = Ici 1 := by simp
  have h2 : (· + 1) '' Ioi (0 : ℝ) = Ioi 1 := by simp
  have h1' : Ici (1 : ℝ) ⊆ Ioi 0 := Ici_subset_Ioi.2 one_pos
  refine IsEndSystem.sum_eq_zero (φ := fun x => chartAt ℝ x) (e := fun i s => G i (s + 1))
    ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_, fun i x hx => ?_⟩
    ⟨fun z => ⟨z, mem_chart_source ℝ z⟩, fun x y z hx hy => ?_⟩
  · refine ⟨(hG i).isEmbedding.comp (g := (Ioi (0 : ℝ)).domRestrict (G i))
      (f := fun s : Ici (0 : ℝ) => (⟨s.1 + 1, h1' (mem_Ici.2 (by linarith [mem_Ici.1 s.2]))⟩ :
        Ioi (0 : ℝ))) ?_, ?_⟩
    · exact ((Homeomorph.addRight (1 : ℝ)).isEmbedding.comp
        IsEmbedding.subtypeVal).codRestrict (Ioi 0) _
    · simpa [range_domRestrict, himage, h1] using hclosed i 1 one_pos
  · rw [himage, h2]
    have := (hG i).isOpenMap _
      (isOpen_Ioi.preimage continuous_subtype_val : IsOpen {t : Ioi (0 : ℝ) | 1 < t.1})
    convert this using 1
    ext y
    simp only [mem_image, Set.domRestrict_apply, Subtype.exists, mem_Ioi]
    exact ⟨fun ⟨t, ht, hy⟩ => ⟨t, one_pos.trans ht, ht, hy⟩, fun ⟨t, _, ht, hy⟩ => ⟨t, ht, hy⟩⟩
  · simp only [himage, h1]
    exact (hdisj hij).mono (image_mono h1') (image_mono h1')
  · simpa only [himage, h2] using hcpt 1 zero_le_one
  · have ht : Tendsto (fun s : ℝ => s + 1) (𝓝[>] 0) (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s hs => ?_⟩
      · simpa using ((continuous_add_const (1 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
      · exact mem_Ioi.2 (by linarith [mem_Ioi.1 hs])
    filter_upwards [ht.eventually (hdir i 1 one_pos x (by simpa using hx))] with s hs
    rcases Int.isUnit_iff.1 (hσ i) with h | h <;> simp_all
  · filter_upwards [hor x y z hx hy, (chartAt ℝ x).open_source.mem_nhds hx,
      (chartAt ℝ y).open_source.mem_nhds hy] with w hw hwx hwy
    rcases eq_or_ne w z with rfl | hne
    · simp
    have e1 : chartAt ℝ x w ≠ chartAt ℝ x z := fun hh => hne ((chartAt ℝ x).injOn hwx hx hh)
    have e2 : chartAt ℝ y w ≠ chartAt ℝ y z := fun hh => hne ((chartAt ℝ y).injOn hwy hy hh)
    exact ⟨fun hh => (not_lt.1 fun h' => lt_asymm hh (hw.2 h')).lt_of_ne e2.symm,
      fun hh => (not_lt.1 fun h' => lt_asymm hh (hw.1 h')).lt_of_ne e1.symm⟩

end FarTopology.InstantonClosed

end
