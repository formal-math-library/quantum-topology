import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArc
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Cusp
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Lifts of ideal arcs to crossing coverings

A lift of an ideal arc to a crossing covering has one cusp near each of its two ends. The set of
these pairs of cusps does not change under an isotopy of arcs.
-/

noncomputable section

open scoped Topology unitInterval
open Set Filter

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S) {A : Type*}
  (w : Fin T.numFaces → Fin 3 → Equiv.Perm A) [TopologicalSpace A] [DiscreteTopology A]

/-- A depth of corners which is small for the triangulation. -/
def depth : ℝ := T.exists_isSmallDepth.choose

/-- The depth is small. -/
lemma isSmallDepth_depth : T.IsSmallDepth T.depth := T.exists_isSmallDepth.choose_spec

/-- The point `e` of the covering lies, at the standard depth, in a corner of cusp `c`. -/
def HasCusp (e : T.CrossingSpace w) (c : T.Cusp w) : Prop :=
  ∃ p, T.InCorner w T.depth e p ∧ Quot.mk _ p = c

/-- `G` lifts the open path `γ` and has near its start the cusp `c` and near its end the cusp
`c'`, read in corners at the standard depth. -/
def LiftJoins (γ : ℝ → S.carrier) (G : ℝ → T.CrossingSpace w) (c c' : T.Cusp w) : Prop :=
  ContinuousOn G (Ioo 0 1) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, (T.crossingProj w (G s)).1 = γ s) ∧
    (∀ᶠ s in 𝓝[>] 0, T.HasCusp w (G s) c) ∧ ∀ᶠ s in 𝓝[<] 1, T.HasCusp w (G s) c'

/-- The unordered pairs of cusps joined by the lifts of an ideal arc. -/
def cuspPairs (a : IdealArc S) : Set (Sym2 (T.Cusp w)) :=
  {z | ∃ G c c', T.LiftJoins w a G c c' ∧ z = s(c, c')}

variable {T w}

/-- Along a connected piece of a lift over the neighbourhood of a marked point one cusp occurs. -/
lemma exists_cusp_of_isPreconnected {v : S.carrier} {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {g : X → T.CrossingSpace w} (hg : ContinuousOn g s)
    (hv : ∀ x ∈ s, (T.crossingProj w (g x)).1 ∈ T.cuspNhd T.depth v) (hne : s.Nonempty) :
    ∃ c, ∀ x ∈ s, T.HasCusp w (g x) c := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨p₀, hp₀⟩ := exists_inCorner (hv x₀ hx₀)
  have : Nonempty ((Fin T.numFaces × Fin 3) × A) := ⟨p₀⟩
  refine ⟨Quot.mk _ p₀, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := exists_inCorner (hv x hx)
  refine ⟨p, hp, ?_⟩
  rw [← cuspAt_eq T.isSmallDepth_depth hp, ← cuspAt_eq T.isSmallDepth_depth hp₀]
  exact cuspAt_eq_of_isPreconnected T.isSmallDepth_depth hs hg hv hx hx₀

/-- The cusp of a point in a corner is unique. -/
lemma cusp_unique {e : T.CrossingSpace w} {c c' : T.Cusp w}
    (h : T.HasCusp w e c) (h' : T.HasCusp w e c') : c = c' := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := h'
  exact cuspMk_eq_of_inCorner T.isSmallDepth_depth hp hq

/-- The cusps at the two ends of a lift are determined by it. -/
lemma LiftJoins.unique {γ : ℝ → S.carrier} {G : ℝ → T.CrossingSpace w} {c c' d d' : T.Cusp w}
    (h : T.LiftJoins w γ G c c') (h' : T.LiftJoins w γ G d d') : c = d ∧ c' = d' := by
  obtain ⟨-, -, h₀, h₁⟩ := h
  obtain ⟨-, -, g₀, g₁⟩ := h'
  obtain ⟨s, a, b⟩ := (h₀.and g₀).exists
  obtain ⟨t, a', b'⟩ := (h₁.and g₁).exists
  exact ⟨cusp_unique a b, cusp_unique a' b'⟩

/-- A family of paths through points other than the marked ones, all starting at one marked
point, stays in the neighbourhood of this point for a common short time. -/
lemma exists_forall_mem_cuspNhd {H : I × ℝ → S.carrier} (hH : ContinuousOn H (univ ×ˢ Icc 0 1))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {v : S.carrier} (hv : v ∈ S.marked)
    (hHu : ∀ t, H (t, u) = v) :
    ∃ ε > 0, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, |s - u| < ε → H (t, s) ∈ T.cuspNhd T.depth v := by
  obtain ⟨V, hV, hV'⟩ := continuousOn_iff'.1 hH _ (T.isOpen_cuspNhd T.depth v)
  have hsub : (univ : Set I) ×ˢ ({u} : Set ℝ) ⊆ V := by
    rintro ⟨t, s⟩ ⟨-, hs : s = u⟩
    subst s
    exact (hV'.subset ⟨show H (t, u) ∈ _ by rw [hHu]; exact T.mem_cuspNhd T.isSmallDepth_depth.1 hv,
      mem_univ _, hu⟩).1
  obtain ⟨U, W, -, hW, hU, hW', hUW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV hsub
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (hW' rfl))
  exact ⟨ε, hε, fun t s hs hsu =>
    (hV'.superset ⟨hUW ⟨hU (mem_univ t), hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩,
      mem_univ _, hs⟩).1⟩

/-- A family of paths between marked points, with fixed ends and interiors free of marked points,
lifts from any lift of its first path, and the cusps at the ends stay the same. -/
lemma exists_lift_family {H : I × ℝ → S.carrier} (hH : ContinuousOn H (univ ×ˢ Icc 0 1))
    {v v' : S.carrier} (hv : v ∈ S.marked) (hv' : v' ∈ S.marked)
    (h₀ : ∀ t, H (t, 0) = v) (h₁ : ∀ t, H (t, 1) = v')
    (hm : ∀ t, MapsTo (fun s => H (t, s)) (Ioo 0 1) (S.marked : Set S.carrier)ᶜ)
    {G₀ : ℝ → T.CrossingSpace w} (hG₀ : ContinuousOn G₀ (Ioo 0 1))
    (hp₀ : ∀ s ∈ Ioo (0 : ℝ) 1, (T.crossingProj w (G₀ s)).1 = H (0, s)) :
    ∃ c c' G, T.LiftJoins w (fun s => H (0, s)) G₀ c c' ∧
      T.LiftJoins w (fun s => H (1, s)) G c c' := by
  let P : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioo 0 1
  have hP : Convex ℝ P := (convex_Icc 0 1).prod (convex_Ioo 0 1)
  have hPne : P.Nonempty := ⟨(0, 1 / 2), ⟨le_rfl, zero_le_one⟩, by norm_num⟩
  have := hP.contractibleSpace hPne
  have : LocallyPathConnectedSpace P := hP.locallyPathConnectedSpace
  let toI : P → I := fun p => ⟨p.1.1, p.2.1⟩
  let F : C(P, S.punctured) :=
    ⟨fun p => ⟨H (toI p, p.1.2), hm (toI p) p.2.2⟩, Continuous.subtype_mk
      (hH.comp_continuous ((continuous_subtype_val.fst.subtype_mk _).prodMk
        continuous_subtype_val.snd) fun p => ⟨mem_univ _, Ioo_subset_Icc_self p.2.2⟩) _⟩
  let p₀ : P := ⟨(0, 1 / 2), ⟨le_rfl, zero_le_one⟩, by norm_num⟩
  have hcov := T.isCoveringMap_crossingProj w
  obtain ⟨L, ⟨hL₀, hL⟩, -⟩ := hcov.existsUnique_continuousMap_lifts F p₀ (G₀ (1 / 2))
    (Subtype.ext ((hp₀ _ (by norm_num)).trans (by congr 1)))
  have : Nonempty (T.CrossingSpace w) := ⟨G₀ (1 / 2)⟩
  classical
  let g : ℝ × ℝ → T.CrossingSpace w := fun q => if hq : q ∈ P then L ⟨q, hq⟩ else G₀ (1 / 2)
  have hg : ContinuousOn g P := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun q => (dif_pos (c := (q : ℝ × ℝ) ∈ P) (t := fun h => L ⟨q, h⟩)
      (e := fun _ => G₀ (1 / 2)) q.2).symm
  have hproj : ∀ (t : I), ∀ s ∈ Ioo (0 : ℝ) 1,
      (T.crossingProj w (g ((t : ℝ), s))).1 = H (t, s) := fun t s hs => by
    simp only [g, dif_pos (show ((t : ℝ), s) ∈ P from ⟨t.2, hs⟩)]
    exact congrArg Subtype.val (congrFun hL ⟨((t : ℝ), s), t.2, hs⟩)
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => g (t, s)) (Ioo 0 1) := fun t ht =>
    hg.comp (Continuous.prodMk_right t).continuousOn fun s hs => ⟨ht, hs⟩
  have hzero : EqOn G₀ (fun s => g (0, s)) (Ioo 0 1) := by
    refine hcov.eqOn_of_comp_eqOn isPreconnected_Ioo hG₀ (hline 0 (left_mem_Icc.2 zero_le_one))
      (fun s hs => Subtype.ext ((hp₀ s hs).trans (hproj 0 s hs).symm)) (a := 1 / 2)
      (by norm_num) ?_
    exact hL₀.symm.trans (dif_pos (c := ((0 : ℝ), (1 / 2 : ℝ)) ∈ P) (t := fun h => L ⟨_, h⟩)
      (e := fun _ => G₀ (1 / 2)) p₀.2).symm
  obtain ⟨ε, hε, hnear⟩ := exists_forall_mem_cuspNhd (T := T) hH (left_mem_Icc.2 zero_le_one) hv h₀
  obtain ⟨ε', hε', hnear'⟩ :=
    exists_forall_mem_cuspNhd (T := T) hH (right_mem_Icc.2 zero_le_one) hv' h₁
  obtain ⟨c, hc⟩ := exists_cusp_of_isPreconnected (v := v)
    (s := Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (min ε 1))
    (isPreconnected_Icc.prod isPreconnected_Ioo)
    (hg.mono (prod_mono subset_rfl (Ioo_subset_Ioo le_rfl (min_le_right _ _))))
    (fun q hq => by
      have hq' : q.2 ∈ Ioo (0 : ℝ) 1 := ⟨hq.2.1, hq.2.2.trans_le (min_le_right _ _)⟩
      rw [show q = (((⟨q.1, hq.1⟩ : I) : ℝ), q.2) from rfl, hproj _ _ hq']
      exact hnear _ _ (Ioo_subset_Icc_self hq')
        (by rw [sub_zero, abs_of_pos hq.2.1]; exact hq.2.2.trans_le (min_le_left _ _)))
    ((nonempty_Icc.2 zero_le_one).prod (nonempty_Ioo.2 (lt_min hε zero_lt_one)))
  obtain ⟨c', hc'⟩ := exists_cusp_of_isPreconnected (v := v')
    (s := Icc (0 : ℝ) 1 ×ˢ Ioo (max (1 - ε') 0) 1)
    (isPreconnected_Icc.prod isPreconnected_Ioo)
    (hg.mono (prod_mono subset_rfl (Ioo_subset_Ioo (le_max_right _ _) le_rfl)))
    (fun q hq => by
      have hq' : q.2 ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_right _ _).trans_lt hq.2.1, hq.2.2⟩
      rw [show q = (((⟨q.1, hq.1⟩ : I) : ℝ), q.2) from rfl, hproj _ _ hq']
      refine hnear' _ _ (Ioo_subset_Icc_self hq') ?_
      rw [abs_sub_comm, abs_of_pos (by linarith [hq.2.2])]
      linarith [(le_max_left (1 - ε') 0).trans_lt hq.2.1])
    ((nonempty_Icc.2 zero_le_one).prod (nonempty_Ioo.2 (max_lt (by linarith) zero_lt_one)))
  have hjoin : ∀ t : I, T.LiftJoins w (fun s => H (t, s)) (fun s => g ((t : ℝ), s)) c c' := by
    refine fun t => ⟨hline _ t.2, hproj t, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hε zero_lt_one)] with s hs
      exact hc _ ⟨t.2, hs⟩
    · filter_upwards [Ioo_mem_nhdsLT (max_lt (by linarith : 1 - ε' < 1) zero_lt_one)] with s hs
      exact hc' _ ⟨t.2, hs⟩
  refine ⟨c, c', fun s => g (1, s), ⟨hG₀, hp₀, ?_, ?_⟩, by simpa using hjoin 1⟩
  · filter_upwards [(hjoin 0).2.2.1, Ioo_mem_nhdsGT zero_lt_one] with s hs hs'
    rw [hzero hs']
    simpa using hs
  · filter_upwards [(hjoin 0).2.2.2, Ioo_mem_nhdsLT zero_lt_one] with s hs hs'
    rw [hzero hs']
    simpa using hs

/-- Through every point over an open path between marked points passes a lift of it, with a cusp
at each end. -/
lemma exists_liftJoins_of_continuousOn {γ : ℝ → S.carrier} (hc : ContinuousOn γ (Icc 0 1))
    (hzero : γ 0 ∈ S.marked) (hone : γ 1 ∈ S.marked)
    (hm : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ S.marked) {e : T.CrossingSpace w} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (he : (T.crossingProj w e).1 = γ s₀) :
    ∃ G c c', T.LiftJoins w γ G c c' ∧ G s₀ = e := by
  have hI : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo 0 1
  have := hI.contractibleSpace (nonempty_Ioo.2 zero_lt_one)
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := hI.locallyPathConnectedSpace
  let F : C(Ioo (0 : ℝ) 1, S.punctured) :=
    ⟨fun s => ⟨γ s, hm s s.2⟩, Continuous.subtype_mk
      (hc.comp_continuous continuous_subtype_val fun s => Ioo_subset_Icc_self s.2) _⟩
  obtain ⟨L, ⟨hL₀, hL⟩, -⟩ := (T.isCoveringMap_crossingProj w).existsUnique_continuousMap_lifts
    F ⟨s₀, hs₀⟩ e (Subtype.ext he)
  classical
  let G : ℝ → T.CrossingSpace w := fun s => if hs : s ∈ Ioo (0 : ℝ) 1 then L ⟨s, hs⟩ else e
  have hG : ContinuousOn G (Ioo 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun q => (dif_pos (c := (q : ℝ) ∈ Ioo 0 1) (t := fun h => L ⟨q, h⟩)
      (e := fun _ => e) q.2).symm
  obtain ⟨c, c', -, h, -⟩ := exists_lift_family (T := T) (w := w) (H := fun p => γ p.2)
    (hc.comp continuousOn_snd fun _ hp => hp.2) hzero hone
    (fun _ => rfl) (fun _ => rfl) (fun _ s hs => hm s hs) hG
    (fun s hs => by
      simp only [G, dif_pos hs]
      exact congrArg Subtype.val (congrFun hL ⟨s, hs⟩))
  exact ⟨G, c, c', h, by simp only [G, dif_pos hs₀]; exact hL₀⟩

/-- Through every point over an open ideal arc passes a lift of it, with a cusp at each end. -/
lemma exists_liftJoins (a : IdealArc S) {e : T.CrossingSpace w} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (he : (T.crossingProj w e).1 = a s₀) :
    ∃ G c c', T.LiftJoins w a G c c' ∧ G s₀ = e :=
  exists_liftJoins_of_continuousOn a.continuousOn a.zero_mem a.one_mem a.notMem_marked hs₀ he

/-- The cusp pairs do not depend on the parametrisation of the open arc. -/
lemma LiftJoins.reparam {γ : ℝ → S.carrier} {G : ℝ → T.CrossingSpace w} {c c' : T.Cusp w}
    (h : T.LiftJoins w γ G c c') {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hgI : MapsTo g (Ioo 0 1) (Ioo 0 1)) :
    (g 0 = 0 → g 1 = 1 → T.LiftJoins w (γ ∘ g) (G ∘ g) c c') ∧
      (g 0 = 1 → g 1 = 0 → T.LiftJoins w (γ ∘ g) (G ∘ g) c' c) := by
  obtain ⟨hG, hp, h₀, h₁⟩ := h
  have hcomp : ContinuousOn (G ∘ g) (Ioo 0 1) := hG.comp (hg.mono Ioo_subset_Icc_self) hgI
  have hproj : ∀ s ∈ Ioo (0 : ℝ) 1, (T.crossingProj w ((G ∘ g) s)).1 = (γ ∘ g) s :=
    fun s hs => hp _ (hgI hs)
  have lim₀ : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    ((hg 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one' ℝ)).ge
  have lim₁ : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) :=
    ((hg 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one' ℝ)).ge
  have in₀ : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s ∈ Ioo (0 : ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hgI
  have in₁ : ∀ᶠ s in 𝓝[<] (1 : ℝ), g s ∈ Ioo (0 : ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hgI
  refine ⟨fun e₀ e₁ => ⟨hcomp, hproj, ?_, ?_⟩, fun e₀ e₁ => ⟨hcomp, hproj, ?_, ?_⟩⟩
  · rw [e₀] at lim₀
    have l : Tendsto g (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨lim₀, in₀.mono fun _ h => h.1⟩
    exact l.eventually h₀
  · rw [e₁] at lim₁
    have l : Tendsto g (𝓝[<] 1) (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨lim₁, in₁.mono fun _ h => h.2⟩
    exact l.eventually h₁
  · rw [e₀] at lim₀
    have l : Tendsto g (𝓝[>] 0) (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨lim₀, in₀.mono fun _ h => h.2⟩
    exact l.eventually h₁
  · rw [e₁] at lim₁
    have l : Tendsto g (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨lim₁, in₁.mono fun _ h => h.1⟩
    exact l.eventually h₀

/-- A lift which agrees with another lift on the open interval joins the same cusps, also for a
path which agrees there with the first one. -/
lemma LiftJoins.congr {γ γ' : ℝ → S.carrier} {G : ℝ → T.CrossingSpace w} {c c' : T.Cusp w}
    (h : T.LiftJoins w γ G c c') (he : EqOn γ γ' (Ioo 0 1)) : T.LiftJoins w γ' G c c' :=
  ⟨h.1, fun s hs => (h.2.1 s hs).trans (he hs), h.2.2⟩

/-- Isotopic arcs have the same cusp pairs. -/
theorem cuspPairs_eq_of_isIsotopic {a b : IdealArc S} (h : a.IsIsotopic b) :
    T.cuspPairs w a = T.cuspPairs w b := by
  suffices key : ∀ a b : IdealArc S, a.IsIsotopic b → T.cuspPairs w a ⊆ T.cuspPairs w b from
    Subset.antisymm (key a b h) (key b a h.symm)
  rintro a b hab z ⟨G₀, c, c', hj, rfl⟩
  obtain ⟨H, hH, hP, h₀, h₁, hend⟩ := hab.exists_family a.continuousOn a.injOn rfl
  obtain ⟨d, d', G, hd, hd'⟩ := exists_lift_family (T := T) (w := w) hH a.zero_mem a.one_mem
    (fun t => (hend t).1) (fun t => (hend t).2) (fun t => (hP t).2.2.2) hj.1
    (fun s hs => (hj.2.1 s hs).trans (h₀ s (Ioo_subset_Icc_self hs)).symm)
  obtain ⟨rfl, rfl⟩ := (hd.congr fun s hs => h₀ s (Ioo_subset_Icc_self hs)).unique hj
  obtain ⟨g, hg, -, hgI, -, hends, hgq⟩ := IdealArc.exists_reparam
    (hH.comp (Continuous.prodMk_right 1).continuousOn fun _ hs => ⟨mem_univ _, hs⟩)
    (hP 1).2.2.1 (hP 1).1 (hP 1).2.1 b.continuousOn b.injOn (hP 1).2.2.2 h₁
  have he : EqOn ((fun s => H (1, s)) ∘ g) b (Ioo 0 1) := fun s hs =>
    hgq s (Ioo_subset_Icc_self hs)
  have hgm : MapsTo g (Ioo 0 1) (Ioo 0 1) := fun s hs => hgI ▸ mem_image_of_mem g hs
  rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
  · exact ⟨_, _, _, ((hd'.reparam hg hgm).1 e₀ e₁).congr he, rfl⟩
  · exact ⟨_, _, _, ((hd'.reparam hg hgm).2 e₀ e₁).congr he, Sym2.eq_swap⟩

/-- An isotopy of the surface relative to the marked points keeps the cusp pairs. -/
theorem cuspPairs_eq_of_isotopicToId {φ : S.carrier ≃ₜ S.carrier}
    (hφ : MarkedSurface.IsIsotopicToId φ) {a b : IdealArc S} (hab : φ '' a.inner = b.inner) :
    T.cuspPairs w a = T.cuspPairs w b :=
  cuspPairs_eq_of_isIsotopic (IdealArc.IsIsotopic.of_isotopicToId hφ hab)

/-- An ideal arc has a cusp pair as soon as the fibre is non-empty. -/
theorem cuspPairs_nonempty [Nonempty A] (a : IdealArc S) : (T.cuspPairs w a).Nonempty := by
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨c, hc⟩ := T.exists_mem_chartSet ⟨a (1 / 2), a.notMem_marked _ hs⟩
  obtain ⟨G, d, d', h, -⟩ := exists_liftJoins (T := T) (w := w) a hs
    (congrArg Subtype.val (T.crossingProj_sheetPoint w hc (Classical.arbitrary A)))
  exact ⟨s(d, d'), G, d, d', h, rfl⟩

end Canon.IdealTriangulation

end
