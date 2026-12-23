import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ArcLift
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryEdges

/-!
# Tails of paths along a side

A path in a side that tends to a marked point runs to one of the two ends of the side, and two
such tails at one end meet. A tail in a crossing covering has the cusp of the corner at its end.

## Main definitions

* `Canon.IdealTriangulation.IsTail`: the path runs to an end of a side.

## Main results

* `Canon.IdealTriangulation.exists_isTail`, `Canon.IdealTriangulation.IsTail.exists_eq`.
* `Canon.IdealTriangulation.IsTail.eventually_hasCusp`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Along the filter the path runs in the side `h` to its end at the vertex `n`. -/
def IsTail (g : ℝ → S.carrier) (l : Filter ℝ) (h : Fin T.numFaces × Fin 3) (n : Fin 3) : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ x in l, ∃ z ∈ stdTriangleSide h.2,
    T.face h.1 z = g x ∧ 1 - δ < stdTriangleCoord n z

/-- An unmarked point of the boundary lies on one boundary side. -/
lemma eq_of_isBoundarySide {h h' : Fin T.numFaces × Fin 3}
    (hb : (T.edge (T.side h.1 h.2)).IsBoundary) {x : S.carrier}
    (hx : x ∈ (T.edge (T.side h.1 h.2)).inner) (hx' : x ∈ (T.edge (T.side h'.1 h'.2)).inner) :
    h' = h := by
  have he : T.side h'.1 h'.2 = T.side h.1 h.2 := by_contra fun he =>
    disjoint_left.1 (T.edge_disjoint he) hx' hx
  obtain ⟨p, hp⟩ := ncard_eq_one.1 ((T.gluing_isBoundaryEdge_iff _).2 hb)
  exact (hp.subset (show h' ∈ T.gluing.incidences _ from he)).trans
    (hp.subset (show h ∈ T.gluing.incidences (T.side h.1 h.2) from rfl)).symm

/-- A connected set of unmarked boundary points lies on one boundary side. -/
lemma exists_boundarySide {C : Set S.carrier} (hne : C.Nonempty) (hC : IsPreconnected C)
    (hb : C ⊆ S.boundary) (hm : ∀ x ∈ C, x ∉ S.marked) :
    ∃ h : Fin T.numFaces × Fin 3, (T.edge (T.side h.1 h.2)).IsBoundary ∧
      C ⊆ (T.edge (T.side h.1 h.2)).inner := by
  obtain ⟨i, hi, hib⟩ := T.exists_inner_subset_of_isPreconnected hne hC hb hm
  obtain ⟨p, hp⟩ := ncard_eq_one.1 ((T.gluing_isBoundaryEdge_iff i).2 hib)
  have he : T.side p.1 p.2 = i := hp.superset (mem_singleton p)
  exact ⟨p, he.symm ▸ hib, he.symm ▸ hi⟩

/-- A side in the coordinate of its path. -/
lemma sidePath_param (h : Fin T.numFaces × Fin 3) :
    ContinuousOn (fun s => T.face h.1 (sidePath h.2 s)) (Icc 0 1) ∧
      (∀ y ∈ (T.edge (T.side h.1 h.2)).inner,
        ∃ s ∈ Ioo (0 : ℝ) 1, T.face h.1 (sidePath h.2 s) = y) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        T.face h.1 (sidePath h.2 s) = T.face h.1 (sidePath h.2 t) →
        T.face h.1 (sidePath h.2 s) ∈ (T.edge (T.side h.1 h.2)).inner → s = t := by
  refine ⟨(T.face_continuousOn _).comp (continuous_sidePath _).continuousOn
    fun s hs => sidePath_mem_stdTriangle _ hs, fun y hy => ?_, fun s hs t ht e hin => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (T.face_side h.1 h.2).surjOn hy
    obtain ⟨s, hs, rfl⟩ := (sidePath_image h.2).superset hz
    exact ⟨s, hs, rfl⟩
  · have hopen : ∀ r ∈ Icc (0 : ℝ) 1,
        T.face h.1 (sidePath h.2 r) ∈ (T.edge (T.side h.1 h.2)).inner → r ∈ Ioo (0 : ℝ) 1 := by
      rintro r hr ⟨u, hu, hru⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr'
      · refine ((T.edge (T.side h.1 h.2)).notMem_marked u hu ?_).elim
        rw [hru]
        simpa [sidePath] using T.face_vertex_mem_marked h.1 h.2
      · refine ((T.edge (T.side h.1 h.2)).notMem_marked u hu ?_).elim
        rw [hru]
        simpa [sidePath] using T.face_vertex_mem_marked h.1 (h.2 + 1)
      · exact hr'
    exact sidePath_injective h.2 ((T.face_side h.1 h.2).injOn
      ((sidePath_image h.2).subset (mem_image_of_mem _ (hopen s hs hin)))
      ((sidePath_image h.2).subset (mem_image_of_mem _ (hopen t ht (e ▸ hin)))) e)

variable {T} {g : ℝ → S.carrier} {h : Fin T.numFaces × Fin 3} {n : Fin 3} {l : Filter ℝ}

/-- A connected piece of a side that starts before a point and goes on beyond it passes it. -/
lemma exists_eq_sidePath {I : Set ℝ} (hI : IsPreconnected I) (hg : ContinuousOn g I)
    (hside : MapsTo g I (T.edge (T.side h.1 h.2)).inner) {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ I)
    (hx₁ : x₁ ∈ I) {s₀ s₁ s : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    (e₀ : T.face h.1 (sidePath h.2 s₀) = g x₀) (e₁ : T.face h.1 (sidePath h.2 s₁) = g x₁)
    (h₀ : s₀ ≤ s) (h₁ : s ≤ s₁) : ∃ x ∈ I, g x = T.face h.1 (sidePath h.2 s) := by
  obtain ⟨hq, hsur, hinj⟩ := T.sidePath_param h
  set q := fun r => T.face h.1 (sidePath h.2 r)
  have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (h₁.trans hs₁.2)
  have hsub' : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (hs₀.1.trans h₀)
  obtain ⟨y, ⟨x, hx, rfl⟩, ⟨u, hu, eu⟩, v, hv, ev⟩ :=
    isPreconnected_closed_iff.1 (hI.image g hg) (q '' Icc 0 s) (q '' Icc s 1)
      (isCompact_Icc.image_of_continuousOn (hq.mono hsub)).isClosed
      (isCompact_Icc.image_of_continuousOn (hq.mono hsub')).isClosed
      (fun y ⟨x, hx, hxy⟩ => by
        obtain ⟨r, hr, hre⟩ := hsur y (hxy ▸ hside hx)
        rcases le_total r s with hrs | hrs
        exacts [.inl ⟨r, ⟨hr.1.le, hrs⟩, hre⟩, .inr ⟨r, ⟨hrs, hr.2.le⟩, hre⟩])
      ⟨_, mem_image_of_mem g hx₀, s₀, ⟨hs₀.1, h₀⟩, e₀⟩
      ⟨_, mem_image_of_mem g hx₁, s₁, ⟨h₁, hs₁.2⟩, e₁⟩
  obtain rfl : u = v := hinj u (hsub hu) v (hsub' hv) (eu.trans ev.symm)
    (show q u ∈ _ from eu ▸ hside hx)
  exact ⟨x, hx, eu.symm.trans (congrArg q (le_antisymm hu.2 hv.1))⟩

/-- The vertex of a tail is an end of its side. -/
lemma IsTail.eq_or_eq [l.NeBot] (ht : T.IsTail g l h n) : n = h.2 ∨ n = h.2 + 1 := by
  obtain ⟨x, z, hz, -, hn⟩ := (ht (1 / 2) one_half_pos).exists
  obtain ⟨s, hs, rfl⟩ := (sidePath_image h.2).superset hz
  rw [stdTriangleCoord_sidePath] at hn
  split_ifs at hn with a b
  exacts [.inl a, .inr b, absurd hn (by norm_num)]

/-- A tail runs to one end of one side. -/
lemma IsTail.unique [l.NeBot] {h' : Fin T.numFaces × Fin 3} {n' : Fin 3} (ht : T.IsTail g l h n)
    (ht' : T.IsTail g l h' n') (hb : (T.edge (T.side h.1 h.2)).IsBoundary) : h' = h ∧ n' = n := by
  obtain ⟨x, ⟨z, hz, hzx, hn⟩, z', hz', hzx', hn'⟩ :=
    ((ht (1 / 2) one_half_pos).and (ht' (1 / 2) one_half_pos)).exists
  obtain rfl := T.eq_of_isBoundarySide hb ((T.face_side _ _).mapsTo hz)
    (hzx.trans hzx'.symm ▸ (T.face_side _ _).mapsTo hz')
  obtain rfl := (T.face_side _ _).injOn hz hz' (hzx.trans hzx'.symm)
  exact ⟨rfl, eq_of_half_lt_stdTriangleCoord (stdTriangleSide_subset _ hz) (by linarith)
    (by linarith)⟩

/-- **A path in a side that tends to a marked point runs to one end of the side.** -/
theorem exists_isTail (hl : ∀ U ∈ l, ∃ I ∈ l, I ⊆ U ∧ IsPreconnected I) {I : Set ℝ} (hI : I ∈ l)
    (hg : ContinuousOn g I) (hside : MapsTo g I (T.edge (T.side h.1 h.2)).inner) {v : S.carrier}
    (hv : v ∈ S.marked) (hlim : Tendsto g l (𝓝 v)) :
    ∃ n, (n = h.2 ∨ n = h.2 + 1) ∧ T.IsTail g l h n := by
  obtain ⟨hq, hsur, hinj⟩ := T.sidePath_param h
  set q := fun r => T.face h.1 (sidePath h.2 r) with hqdef
  have hout : ∀ δ : ℝ, 0 < δ → ∀ᶠ x in l, x ∈ I ∧
      ∃ r ∈ Ioo (0 : ℝ) 1, q r = g x ∧ (r < δ ∨ 1 - δ < r) := fun δ hδ => by
    have hsub : Icc δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 := fun r hr =>
      ⟨hδ.trans_le hr.1, by linarith [hr.2]⟩
    have hK : IsClosed (q '' Icc δ (1 - δ)) := (isCompact_Icc.image_of_continuousOn
      (hq.mono (hsub.trans Ioo_subset_Icc_self))).isClosed
    have hvK : v ∉ q '' Icc δ (1 - δ) := by
      rintro ⟨r, hr, e⟩
      obtain ⟨u, hu, hru⟩ :=
        (T.face_side h.1 h.2).mapsTo ((sidePath_image h.2).subset (mem_image_of_mem _ (hsub hr)))
      exact (T.edge _).notMem_marked u hu ((hru.trans e).symm ▸ hv)
    filter_upwards [hlim.eventually (hK.isOpen_compl.mem_nhds hvK), hI] with x hx hxI
    obtain ⟨r, hr, hre⟩ := hsur _ (hside hxI)
    refine ⟨hxI, r, hr, hre, ?_⟩
    by_contra hr'
    push Not at hr'
    exact hx ⟨r, hr', hre⟩
  obtain ⟨J, hJ, hJU, hJc⟩ := hl _ (hout (1 / 3) (by norm_num))
  have hJI : J ⊆ I := fun x hx => (hJU hx).1
  -- the piece stays at one end
  have hone : ∀ x ∈ J, ∀ y ∈ J, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, q r = g x → q u = g y →
      r < 1 / 3 → ¬1 - 1 / 3 < u := by
    intro x hx y hy r hr u hu er eu hr' hu'
    obtain ⟨z, hz, ez⟩ := exists_eq_sidePath hJc (hg.mono hJI) (fun w hw => hside (hJI hw)) hx hy
      (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hu) er eu (show r ≤ 1 / 2 by linarith)
      (show (1 / 2 : ℝ) ≤ u by linarith)
    obtain ⟨-, w, hw, ew, hcase⟩ := hJU hz
    obtain rfl : w = 1 / 2 := hinj w (Ioo_subset_Icc_self hw) _ (by norm_num) (ew.trans ez)
      (show q w ∈ _ from ew ▸ hside (hJI hz))
    rcases hcase with h' | h' <;> linarith
  have hmk : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → sidePath h.2 r ∈ stdTriangleSide h.2 := fun hr =>
    (sidePath_image h.2).subset (mem_image_of_mem _ hr)
  have h3 : h.2 + 1 ≠ h.2 := (show ∀ j : Fin 3, j + 1 ≠ j by decide) h.2
  by_cases hex : ∃ x ∈ J, ∃ r ∈ Ioo (0 : ℝ) 1, q r = g x ∧ r < 1 / 3
  · obtain ⟨x, hx, r, hr, er, hr'⟩ := hex
    refine ⟨h.2, .inl rfl, fun δ hδ => ?_⟩
    filter_upwards [hout _ (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 3)), hJ] with y hy hyJ
    obtain ⟨-, u, hu, eu, hu' | hu'⟩ := hy
    · refine ⟨_, hmk hu, eu, ?_⟩
      rw [stdTriangleCoord_sidePath, if_pos rfl]
      linarith [min_le_left δ (1 / 3)]
    · exact absurd (lt_of_le_of_lt (by linarith [min_le_right δ (1 / 3)]) hu')
        (hone x hx y hyJ r hr u hu er eu hr')
  · refine ⟨h.2 + 1, .inr rfl, fun δ hδ => ?_⟩
    filter_upwards [hout _ (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 3)), hJ] with y hy hyJ
    obtain ⟨-, u, hu, eu, hu' | hu'⟩ := hy
    · exact absurd ⟨y, hyJ, u, hu, eu, hu'.trans_le (min_le_right δ (1 / 3))⟩ hex
    · refine ⟨_, hmk hu, eu, ?_⟩
      rw [stdTriangleCoord_sidePath, if_neg h3, if_pos rfl]
      linarith [min_le_left δ (1 / 3)]

/-- **Two tails at one end of a side meet.** -/
theorem IsTail.exists_eq [l.NeBot] {l' : Filter ℝ} [l'.NeBot] (ht : T.IsTail g l h n)
    (ht' : T.IsTail g l' h n) {I I' : Set ℝ} (hI : I ∈ l) (hI' : I' ∈ l') (hc' : IsPreconnected I')
    (hg' : ContinuousOn g I') (hside : MapsTo g I' (T.edge (T.side h.1 h.2)).inner) :
    ∃ x ∈ I, ∃ x' ∈ I', g x = g x' := by
  obtain ⟨hq, hsur, -⟩ := T.sidePath_param h
  obtain ⟨x₀, hx₀⟩ := Filter.nonempty_of_mem hI'
  obtain ⟨s₀, hs₀, e₀⟩ := hsur _ (hside hx₀)
  have hnext : ∀ {m : Filter ℝ} {J : Set ℝ}, m.NeBot → T.IsTail g m h n → J ∈ m →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∃ x ∈ J, ∃ r ∈ Ioo (0 : ℝ) 1, T.face h.1 (sidePath h.2 r) = g x ∧
        (n = h.2 ∧ r < s ∨ n = h.2 + 1 ∧ s < r) := by
    intro m J hm htm hJ s hs
    obtain ⟨x, ⟨z, hz, hzx, hn⟩, hxJ⟩ :=
      ((htm (min s (1 - s)) (lt_min hs.1 (by linarith [hs.2]))).and hJ).exists
    obtain ⟨r, hr, rfl⟩ := (sidePath_image h.2).superset hz
    refine ⟨x, hxJ, r, hr, hzx, ?_⟩
    rw [stdTriangleCoord_sidePath] at hn
    have h₁ := min_le_left s (1 - s)
    have h₂ := min_le_right s (1 - s)
    split_ifs at hn with a b
    exacts [.inl ⟨a, by linarith⟩, .inr ⟨b, by linarith⟩, by linarith [hs.1, hs.2]]
  obtain ⟨x₁, hx₁, s₁, hs₁, e₁, h₁⟩ := hnext ‹l.NeBot› ht hI s₀ hs₀
  obtain ⟨x₂, hx₂, s₂, hs₂, e₂, h₂⟩ := hnext ‹l'.NeBot› ht' hI' s₁ hs₁
  have h3 : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have hm := Ioo_subset_Icc_self hs₀
  have hm₂ := Ioo_subset_Icc_self hs₂
  rcases h₁ with ⟨a, h₁⟩ | ⟨a, h₁⟩ <;> rcases h₂ with ⟨b, h₂⟩ | ⟨b, h₂⟩
  · obtain ⟨x, hx, e⟩ := exists_eq_sidePath hc' hg' hside hx₂ hx₀ hm₂ hm e₂ e₀ h₂.le h₁.le
    exact ⟨x₁, hx₁, x, hx, (e.trans e₁).symm⟩
  · exact absurd (b.symm.trans a) (h3 _)
  · exact absurd (a.symm.trans b) (h3 _)
  · obtain ⟨x, hx, e⟩ := exists_eq_sidePath hc' hg' hside hx₀ hx₂ hm hm₂ e₀ e₂ h₁.le h₂.le
    exact ⟨x₁, hx₁, x, hx, (e.trans e₁).symm⟩

variable {A : Type*} {w : Fin T.numFaces → Fin 3 → Equiv.Perm A} [TopologicalSpace A]
  [DiscreteTopology A]

/-- A lift of a tail has near the end the cusp of the corner there. -/
lemma IsTail.eventually_hasCusp (ht : T.IsTail g l h n) {G : ℝ → T.CrossingSpace w} {a : A}
    (hG : ∀ᶠ x in l, (T.crossingProj w (G x)).1 = g x ∧
      T.sheet w (.inr (T.side h.1 h.2)) (G x) = w h.1 h.2 a) :
    ∀ᶠ x in l, T.HasCusp w (G x) (T.cuspMk w h.1 n a) := by
  filter_upwards [ht T.depth T.isSmallDepth_depth.1, hG] with x ⟨z, hz, hzx, hn⟩ ⟨hp, hs⟩
  exact ⟨((h.1, n), a), ⟨z, hzx.trans hp.symm, hn, .inr ⟨h.2, hz, hs⟩⟩, rfl⟩

end Canon.IdealTriangulation

end
