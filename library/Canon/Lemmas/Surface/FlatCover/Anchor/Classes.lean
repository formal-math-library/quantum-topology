/-
Joined classes of leaves near regular points.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.Node
import Canon.Lemmas.Surface.FlatCover.Anchor.Turn
import Canon.Lemmas.Surface.FlatCover.Sides
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Classes of leaves

Let no horizontal leaf be separated by the deck transformation.  Near a point of a complete leaf
all leaves are joined to it, by the squeeze on a stack of leaves.  Near a point of a prong all
leaves are joined, unless the special point is central, in which case they are its branches.  So
a property of leaves which passes to joined leaves and from one branch of a central point to all
its branches holds for all leaves or for none.

* `Surface.FlatCover.exists_nhds_joined`, `exists_nhds_class`: the local statements.
* `Surface.FlatCover.forall_of_joined`: the global one.
-/

open Complex Filter Topology Set Metric

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  {γ : G} {D : FlatCover G X} {l : ℝ → X}

/-- Every neighbourhood of a regular point meets a complete leaf. -/
theorem exists_leaf_mem {y : X} (hy : ∀ q, D.point q ≠ some y) {W : Set X} (hW : W ∈ 𝓝 y) :
    ∃ l, D.IsHSeg l univ ∧ (range l ∩ W).Nonempty := by
  obtain ⟨e, he, hye⟩ := D.exists_chart y hy
  have hmem : e.symm ⁻¹' W ∩ e.target ∈ 𝓝 (e y) :=
    inter_mem ((e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds
      (by rwa [e.left_inv hye])) (e.open_target.mem_nhds (e.map_source hye))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hmem
  have hball : ∀ t ∈ Ioo (-ε) ε, (t : ℂ) * I + e y ∈ ball (e y) ε := fun t ht => by
    simpa [dist_eq_norm] using abs_lt.2 ht
  have hm : D.IsVSeg (fun t : ℝ => e.symm ((t : ℂ) * I + e y)) (Ioo (-ε) ε) := by
    simpa using isVSeg_comp (D.isNatural_symm he) 1 (e y) (s := Ioo (-ε) ε)
      fun t ht => by simpa using (hsub (hball t ht)).2
  obtain ⟨t, ht, l, hl, he'⟩ := hm.exists_complete (neg_lt_self hε) Subset.rfl
  exact ⟨l, hl, _, ⟨0, he'⟩, (hsub (hball t ht)).1⟩

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X]
  (hno : ∀ l, D.IsHSeg l univ → ¬ Separates γ (range l))
include hno

/-- A side containing a point of the outer side is the outer side. -/
theorem side_eq_outer (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    {U V : Set X} (h : IsSidePair (range l) U V) {z : X} (hz : z ∈ U)
    (hzo : z ∈ outer γ (range l)) : U = outer γ (range l) := by
  obtain ⟨I', h', -⟩ := exists_outer P hl hγ (hno l hl)
  rw [← h.connectedComponentIn_eq hz, h'.symm.connectedComponentIn_eq hzo]

/-- A side containing a point off the outer side holds both ends. -/
theorem endsIn_of_notMem_outer (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hγ : ¬ IsOfFinOrder γ) {U V : Set X} (h : IsSidePair (range l) U V) {z : X} (hz : z ∈ U)
    (hzo : z ∉ outer γ (range l)) (y : X) : EndsIn γ y U := by
  obtain ⟨I', h', he⟩ := exists_outer P hl hγ (hno l hl)
  have hzI : z ∈ I' :=
    (h'.union_eq.symm.subset (h.notMem_of_mem_left hz)).resolve_right hzo
  rw [← h.connectedComponentIn_eq hz, h'.connectedComponentIn_eq hzI]
  exact (he y).1

/-- **Near a complete leaf all leaves are joined to it.** -/
theorem exists_nhds_joined (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ)
    (hlw : D.IsHSeg l univ) :
    ∃ N ∈ 𝓝 (l 0), ∀ l', D.IsHSeg l' univ → (range l' ∩ N).Nonempty → D.Joined γ l' l := by
  obtain ⟨e, he, hxe⟩ := D.exists_chart (l 0) (hlw.point_ne (mem_univ 0))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hxe))
  set r := ε / 2 with hr2
  have hr : 0 < r := half_pos hε
  set Q := Ioo (-r) r ×ℂ Ioo (-r) r with hQdef
  have hQ0 : (0 : ℂ) ∈ Q := ⟨by simpa using hr, by simpa using hr⟩
  have hF₁ : IsNatural D.charts (fun z => e.symm (z + e (l 0))) Q := by
    have := (D.isNatural_symm he).comp_affine 1 (e (l 0)) (U := Q) fun z hz => hball ?_
    · simpa using this
    simp only [Units.val_one, Int.cast_one, one_mul, mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact (norm_le_abs_re_add_abs_im z).trans_lt (by linarith [abs_lt.2 hz.1, abs_lt.2 hz.2, hr2])
  have hmid : ((r / 2 : ℝ) : ℂ) * I ∈ Q :=
    ⟨by simpa using hr, by simp; constructor <;> linarith⟩
  have hmid' : -(((r / 2 : ℝ) : ℂ) * I) ∈ Q :=
    ⟨by simpa using hr, by simp; constructor <;> linarith⟩
  -- a rectangle with the upper half on the outer side
  obtain ⟨F, hF, hF0, hup⟩ : ∃ F : ℂ → X, IsNatural D.charts F Q ∧ F 0 = l 0 ∧
      F (((r / 2 : ℝ) : ℂ) * I) ∈ outer γ (range l) := by
    have h0 : e.symm (0 + e (l 0)) = l 0 := by simp [e.left_inv hxe]
    obtain ⟨U, V, h, hUV⟩ := rectangle_sides P hlw hF₁ hQ0 ⟨0, h0.symm⟩
    have hU := (hUV _ hmid).2.1 (by simpa using half_pos hr)
    by_cases hout : e.symm (((r / 2 : ℝ) : ℂ) * I + e (l 0)) ∈ outer γ (range l)
    · exact ⟨_, hF₁, h0, hout⟩
    refine ⟨fun z => e.symm (-z + e (l 0)), ?_, by simpa using h0, ?_⟩
    · have := hF₁.comp_affine (-1) 0 (U := Q) fun z hz => show _ ∈ _ ×ℂ _ from
        ⟨by simp; constructor <;> linarith [hz.1.1, hz.1.2],
          by simp; constructor <;> linarith [hz.2.1, hz.2.2]⟩
      simpa using this
    · obtain ⟨I', h', he'⟩ := exists_outer P hlw hγ (hno l hlw)
      have hV := (hUV _ hmid').2.2 (by simpa using half_pos hr)
      refine ((h'.union_eq.symm.subset (h.symm.notMem_of_mem_left hV)).resolve_left fun g => ?_)
      exact ((endsIn_of_notMem_outer hno P hlw hγ h hU hout (l 0)).not_disjoint
        (endsIn_of_notMem_outer hno P hlw hγ h.symm hV
          (fun g' => Set.disjoint_left.1 h'.disjoint g g') (l 0))) h.disjoint
  obtain ⟨Uw, Vw, hw, hwQ⟩ := rectangle_sides P hlw hF hQ0 ⟨0, hF0.symm⟩
  simp only [zero_im] at hwQ
  have hUw : Uw = outer γ (range l) :=
    side_eq_outer hno P hlw hγ hw ((hwQ _ hmid).2.1 (by simpa using half_pos hr)) hup
  have hseg : D.IsVSeg (fun t : ℝ => F ((t : ℂ) * I)) (Ioo (-r) r) := by
    simpa using isVSeg_comp hF 1 0 (s := Ioo (-r) r) fun t ht => show _ ∈ _ ×ℂ _ from
      ⟨by simpa using hr, by simpa using ht⟩
  have hline : ∀ t ∈ Ioo (-r) r, (t : ℂ) * I ∈ Q := fun t ht =>
    ⟨by simpa using hr, by simpa using ht⟩
  -- one leaf below has the one above on its outer side
  obtain ⟨t₁, ht₁, l₁, hl₁, hl₁0, hout₁⟩ : ∃ t₁ ∈ Ioo (-(r / 2)) (0 : ℝ), ∃ l₁,
      D.IsHSeg l₁ univ ∧ l₁ 0 = F ((t₁ : ℂ) * I) ∧
        F (((r / 2 : ℝ) : ℂ) * I) ∈ outer γ (range l₁) := by
    by_contra! hnone
    set S := {t ∈ Ioo (-(r / 2)) (0 : ℝ) | ∃ l₁, D.IsHSeg l₁ univ ∧ l₁ 0 = F ((t : ℂ) * I)}
    have hS : ∀ t, ∃ (l₁ : ℝ → X) (U V : Set X), t ∈ S → D.IsHSeg l₁ univ ∧
        l₁ 0 = F ((t : ℂ) * I) ∧ IsSidePair (range l₁) U V ∧ ∀ w ∈ Q,
          (t < w.im → F w ∈ U) ∧ (w.im < t → F w ∈ V) := fun t => by
      by_cases ht : t ∈ S
      · obtain ⟨hto, l₁, hl₁, hl0⟩ := ht
        obtain ⟨U, V, h, hUV⟩ := rectangle_sides P hl₁ hF
          (hline t ⟨by linarith [hto.1], by linarith [hto.2]⟩) ⟨0, hl0⟩
        exact ⟨l₁, U, V, fun _ => ⟨hl₁, hl0, h, fun w hw =>
          ⟨fun g => (hUV w hw).2.1 (by simpa using g), fun g => (hUV w hw).2.2 (by simpa using g)⟩⟩⟩
      · exact ⟨l, ∅, ∅, fun g => absurd g ht⟩
    choose L U V hLUV using hS
    have hin : ∀ t ∈ Icc (-(r / 2)) (0 : ℝ), (t : ℂ) * I ∈ Q := fun t ht =>
      hline t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hstack : IsLeafStack D (fun t : ℝ => F ((t : ℂ) * I)) (-(r / 2)) 0 S L U V :=
      { isVSeg := hseg.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
        subset := fun t ht => ⟨ht.1.1.le, ht.1.2⟩
        exists_gt := fun s hs => by
          obtain ⟨t, ht, l₁, hl₁, he₁⟩ := hseg.exists_complete
            (show max s (-(r / 2)) < 0 from max_lt hs (by linarith))
            (fun t ht => ⟨by linarith [(max_lt_iff.1 ht.1).2], by linarith [ht.2]⟩)
          exact ⟨t, ⟨⟨(max_lt_iff.1 ht.1).2, ht.2⟩, l₁, hl₁, he₁⟩, (max_lt_iff.1 ht.1).1⟩
        isHSeg := fun s hs => (hLUV s hs).1
        apply_zero := fun s hs => (hLUV s hs).2.1
        sides := fun s hs => (hLUV s hs).2.2.1
        below := fun s hs t ht hlt => ((hLUV s hs).2.2.2 _ (hin t ht)).2 (by simpa using hlt)
        above := fun s hs t ht hlt => ((hLUV s hs).2.2.2 _ (hin t ht)).1 (by simpa using hlt) }
    obtain ⟨I', h', he'⟩ := exists_outer P hlw hγ (hno l hlw)
    have hlow : ∀ t ∈ Ico (-(r / 2)) (0 : ℝ), F ((t : ℂ) * I) ∈ I' := fun t ht => by
      have hV := (hwQ _ (hin t ⟨ht.1, ht.2.le⟩)).2.2 (by simpa using ht.2)
      refine (h'.union_eq.symm.subset (hw.symm.notMem_of_mem_left hV)).resolve_right fun g => ?_
      exact Set.disjoint_left.1 hw.disjoint (hUw.symm ▸ g) hV
    refine hstack.not_endsIn P hlw (by simpa using hF0.symm) h'.symm hlow
      (fun e : γ = 1 => hγ (e ▸ IsOfFinOrder.one)) (l 0) fun s hs => ?_
    obtain ⟨hls, hls0, hsd, hsQ⟩ := hLUV s hs
    exact (endsIn_of_notMem_outer hno P hls hγ hsd
      ((hsQ _ hmid).1 (by simp; linarith [hs.1.2]))
      (hnone s hs.1 _ hls hls0) (l 0)).inter (he' (l 0)).1
  obtain ⟨U₁, V₁, h₁, h₁Q⟩ := rectangle_sides P hl₁ hF
    (hline t₁ ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩) ⟨0, hl₁0⟩
  have hU₁ : U₁ = outer γ (range l₁) := side_eq_outer hno P hl₁ hγ h₁
    ((h₁Q _ hmid).2.1 (by simp; linarith [ht₁.2])) hout₁
  have hl₁l : D.Joined γ l l₁ := joined_of_subset hl₁ (outer_subset_of_mem hno P hl₁ hlw hγ
    ⟨0, hF0.symm⟩ (hU₁ ▸ (h₁Q _ hQ0).2.1 (by simpa using ht₁.2)))
  set Q' := {z ∈ Q | t₁ < z.im}
  have hQo : IsOpen Q := IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  refine ⟨F '' Q', ?_, fun l' hl' ⟨_, hzl, z, ⟨hzQ, hzt⟩, hz⟩ => ?_⟩
  · rw [← hF0, ← D.map_nhds_eq hF hQo hQ0]
    exact image_mem_map ((hQo.inter (isOpen_lt continuous_const continuous_im)).mem_nhds
      ⟨hQ0, by simpa using ht₁.2⟩)
  · subst hz
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · exact (joined_of_subset hl₁ (outer_subset_of_mem hno P hl₁ hl' hγ hzl
        (hU₁ ▸ (h₁Q z hzQ).2.1 (by simpa using hzt)))).trans hno P hl₁ hγ hl₁l.symm
    · refine joined_of_subset hlw ?_
      rw [hl'.range_eq hlw ⟨F z, hzl, (hwQ z hzQ).1 heq⟩]
    · exact joined_of_subset hlw
        (outer_subset_of_mem hno P hlw hl' hγ hzl (hUw ▸ (hwQ z hzQ).2.1 hgt))

/-- **The leaves near a regular point** are joined to each other, or are branches of one central
special point. -/
theorem exists_nhds_class (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ) {x : X}
    (hx : ∀ q, D.point q ≠ some x) :
    ∃ N ∈ 𝓝 x,
      (∀ l l', D.IsHSeg l univ → D.IsHSeg l' univ → (range l ∩ N).Nonempty →
        (range l' ∩ N).Nonempty → D.Joined γ l l') ∨
      ∃ q, D.Central γ q ∧ ∀ l, D.IsHSeg l univ → (range l ∩ N).Nonempty →
        ∃ j : ℤ, ∃ b ∈ Ioo 0 (D.radius / 2), D.halfMap q j ((b : ℂ) * I) ∈ range l := by
  obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
  rcases exists_leaf_or_segment_of_mem_source he hxe with
    ⟨lw, hlw, rfl⟩ | ⟨q, k, m, T, b, hT, hTb, hm, hgerm, rfl⟩
  · obtain ⟨N, hN, hj⟩ := exists_nhds_joined hno P hγ hlw
    exact ⟨N, hN, Or.inl fun l l' hl hl' h h' =>
      (hj l hl h).trans hno P hlw hγ (hj l' hl' h').symm⟩
  -- the point is on a prong
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := by
    obtain ⟨j, hj⟩ := D.even_of_germ (s := Ioo (-b) 0)
      (hm.comp_const_sub 0 fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩) (t := 0)
      (Ioo_mem_nhdsLT (by linarith)) (by simpa using hgerm)
    exact ⟨j, by omega⟩
  obtain ⟨p, hp, hpq⟩ := exists_prong P.noSaddle q j
  have hpm : m T = p T := hm.eqOn_of_germ (hp.mono Ioo_subset_Ioi_self) hgerm
    (Filter.mem_of_superset (Ioo_mem_nhdsGT D.radius_pos) fun t ht => hpq t ht) ⟨hT, hTb⟩
  obtain ⟨δ, hδ, G₀, hδr, hG₀, hGT, haxis, habove, hbelow⟩ := exists_prong_strip hp hpq hT
  have hnear : ∀ η, 0 < η → η ≤ δ → ∃ N ∈ 𝓝 (m T), ∀ l, D.IsHSeg l univ →
      (range l ∩ N).Nonempty → ∃ j' : ℤ, (j' = j ∨ j' = j - 1) ∧
        ∃ c ∈ Ioo 0 η, D.halfMap q j' ((c : ℂ) * I) ∈ range l := fun η hη hηδ => by
    refine ⟨G₀ '' ball (T : ℂ) η, ?_, fun l hl ⟨_, hy, z, hz, e'⟩ => ?_⟩
    · rw [hpm, ← hGT, ← D.map_nhds_eq hG₀ isOpen_ball (mem_ball_self hδ)]
      exact image_mem_map (ball_mem_nhds _ hη)
    · subst e'
      have hz' := ball_subset_ball hηδ hz
      have him : |z.im| < η := by
        rw [mem_ball, dist_eq_norm] at hz
        simpa using (abs_im_le_norm _).trans_lt hz
      rcases lt_trichotomy z.im 0 with h | h | h
      · exact ⟨j - 1, Or.inr rfl, -z.im, ⟨neg_pos.2 h, (neg_le_abs _).trans_lt him⟩,
          (hbelow z hz' h l hl).1 hy⟩
      · exact absurd hy (haxis z hz' h l hl)
      · exact ⟨j, Or.inl rfl, z.im, ⟨h, (le_abs_self _).trans_lt him⟩,
          (habove z hz' h l hl).1 hy⟩
  by_cases hc : D.Central γ q
  · obtain ⟨N, hN, hN'⟩ := hnear δ hδ le_rfl
    refine ⟨N, hN, Or.inr ⟨q, hc, fun l hl h => ?_⟩⟩
    obtain ⟨j', -, c, hc', he'⟩ := hN' l hl h
    exact ⟨j', c, ⟨hc'.1, hc'.2.trans_le hδr⟩, he'⟩
  -- the special point is on an outer side
  obtain ⟨M, hM, hgM⟩ : ∃ M, D.IsHSeg M univ ∧ D.GermsIn q (outer γ (range M)) := by
    simpa [Central] using hc
  have hev := fun j' : ℤ => (tendsto_axis_halfDisc D.radius_pos).eventually (hgM j')
  obtain ⟨η, hη, hηsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hev j).and (hev (j - 1)))
  obtain ⟨N, hN, hN'⟩ := hnear (min η δ) (lt_min hη hδ) (min_le_right _ _)
  have key : ∀ l, D.IsHSeg l univ → (range l ∩ N).Nonempty → D.Joined γ l M := fun l hl h => by
    obtain ⟨j', hj', c, hc', he'⟩ := hN' l hl h
    have hmem := hηsub ⟨hc'.1, hc'.2.trans_le (min_le_left _ _)⟩
    refine joined_of_subset hM (outer_subset_of_mem hno P hM hl hγ he' ?_)
    rcases hj' with rfl | rfl
    exacts [hmem.1, hmem.2]
  exact ⟨N, hN, Or.inl fun l l' hl hl' h h' => (key l hl h).trans hno P hM hγ (key l' hl' h').symm⟩

/-- **One class.** A property of leaves which passes to joined leaves and between the branches
of every central point holds for all leaves if for one. -/
theorem forall_of_joined (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ) {C : (ℝ → X) → Prop}
    (hjoin : ∀ l l', D.IsHSeg l univ → D.IsHSeg l' univ → D.Joined γ l l' → C l → C l')
    (hbranch : ∀ q, D.Central γ q → ∀ l l', D.IsHSeg l univ → D.IsHSeg l' univ →
      (∃ j : ℤ, ∃ b ∈ Ioo 0 (D.radius / 2), D.halfMap q j ((b : ℂ) * I) ∈ range l) →
      (∃ j : ℤ, ∃ b ∈ Ioo 0 (D.radius / 2), D.halfMap q j ((b : ℂ) * I) ∈ range l') → C l → C l')
    {l₀ : ℝ → X} (hl₀ : D.IsHSeg l₀ univ) (h₀ : C l₀) (hl : D.IsHSeg l univ) : C l := by
  set S := {x | ∀ᶠ y in 𝓝 x, ∀ l, D.IsHSeg l univ → y ∈ range l → C l}
  obtain ⟨N₀, hN₀, hj₀⟩ := exists_nhds_joined hno P hγ hl₀
  have h0S : l₀ 0 ∈ S := mem_of_superset hN₀ fun y hy l hl hyl =>
    hjoin l₀ l hl₀ hl (hj₀ l hl ⟨y, hyl, hy⟩).symm h₀
  have hS := mem_of_isClosed_in_regular (D := D) isPreconnected_univ isOpen_univ
    (A := S) isOpen_setOfPred_eventually_nhds ⟨l₀ 0, mem_univ _, h0S⟩ (fun x _ hx hcl => ?_)
    (mem_univ (l 0)) (hl.point_ne (mem_univ 0))
  · exact hS.self_of_nhds l hl (mem_range_self 0)
  obtain ⟨N, hN, hcase⟩ := exists_nhds_class hno P hγ hx
  obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
  obtain ⟨y, ⟨hyN, hye⟩, hyS⟩ := mem_closure_iff_nhds.1 hcl _
    (inter_mem (interior_mem_nhds.2 hN) (e.open_source.mem_nhds hxe))
  obtain ⟨l₁, hl₁, z, hzl, hzN, hzC⟩ := exists_leaf_mem (fun q => point_ne_of_mem_source he hye q)
    (inter_mem (mem_interior_iff_mem_nhds.1 hyN) hyS)
  refine mem_of_superset hN fun y hy l hl hyl => ?_
  rcases hcase with h | ⟨q, hq, h⟩
  · exact hjoin l₁ l hl₁ hl (h l₁ l hl₁ hl ⟨z, hzl, hzN⟩ ⟨y, hyl, hy⟩) (hzC l₁ hl₁ hzl)
  · exact hbranch q hq l₁ l hl₁ hl (h l₁ hl₁ ⟨z, hzl, hzN⟩) (h l hl ⟨y, hyl, hy⟩)
      (hzC l₁ hl₁ hzl)

end Surface.FlatCover
