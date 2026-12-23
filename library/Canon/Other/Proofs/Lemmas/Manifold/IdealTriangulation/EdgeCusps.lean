import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ArcLift

/-!
# Cusp pairs of the edges of the base triangulation

The parameter of an edge along a side of a face runs bijectively between the two ends, and the
lifts of an edge join the two corners at the ends of any side along it, on each sheet of the face.
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Along a side the parameter of the edge runs from one end to the other and maps the open
interval onto itself. -/
lemma sideParam_bijOn_and_ends (f : Fin T.numFaces) (k : Fin 3) :
    BijOn (T.sideParam f k) (Ioo 0 1) (Ioo 0 1) ∧
      (T.sideParam f k 0 = 0 ∧ T.sideParam f k 1 = 1 ∨
        T.sideParam f k 0 = 1 ∧ T.sideParam f k 1 = 0) := by
  have hq : ContinuousOn (fun s => T.face f (sidePath k s)) (Icc 0 1) :=
    (T.face_continuousOn f).comp (continuous_sidePath k).continuousOn
      fun s hs => sidePath_mem_stdTriangle k hs
  have hqi : InjOn (fun s => T.face f (sidePath k s)) (Ioo 0 1) :=
    (T.face_side f k).injOn.comp ((sidePath_injective k).injOn)
      fun s hs => sidePath_image k ▸ mem_image_of_mem _ hs
  obtain ⟨g, hg, hgm, hgI, hgi, hends, hgq⟩ := IdealArc.exists_reparam
    (T.edge (T.side f k)).continuousOn (T.edge (T.side f k)).injOn
    (T.edge (T.side f k)).zero_mem (T.edge (T.side f k)).one_mem hq hqi
    (fun s hs => (T.edge (T.side f k)).notMem_marked s hs)
    (by rw [← image_image (T.face f) (sidePath k), sidePath_image, (T.face_side f k).image_eq]; rfl)
  have hI : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    hgI ▸ mem_image_of_mem g hs
  have heq : EqOn (T.sideParam f k) g (Ioo 0 1) := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have e := (T.edge_sideParam f k hs').trans (hgq s hs').symm
    have hm : T.edge (T.side f k) (g s) ∉ S.marked := (T.edge _).notMem_marked _ (hI s hs)
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc
      ((T.exists_side_parameter f k).choose_spec.2.1 hs') with a | a | a
    · rw [show T.sideParam f k s = 0 from a] at e
      exact (hm (e ▸ (T.edge _).zero_mem)).elim
    · rw [show T.sideParam f k s = 1 from a] at e
      exact (hm (e ▸ (T.edge _).one_mem)).elim
    · exact (T.edge _).injOn a (hI s hs) e
  have heq' : EqOn (T.sideParam f k) g (Icc 0 1) :=
    heq.of_subset_closure (T.continuousOn_sideParam f k) hg Ioo_subset_Icc_self
      (closure_Ioo (zero_ne_one' ℝ)).ge
  refine ⟨⟨fun s hs => heq hs ▸ hI s hs, hgi.congr heq.symm,
    fun u hu => heq.image_eq ▸ hgI.symm ▸ hu⟩, ?_⟩
  rwa [heq' (left_mem_Icc.2 zero_le_one), heq' (right_mem_Icc.2 zero_le_one)]

/-- The two ends of a side are at different ends of the edge. -/
lemma sideEnd_succ (f : Fin T.numFaces) (k : Fin 3) :
    T.sideEnd f k (k + 1) = 1 - T.sideEnd f k k := by
  have hne : k + 1 ≠ k := by revert k; decide
  rw [sideEnd, sideEnd, if_neg hne, if_pos rfl]
  rcases (T.sideParam_bijOn_and_ends f k).2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num

variable {A : Type*} (w : Fin T.numFaces → Fin 3 → Equiv.Perm A) [TopologicalSpace A]
  [DiscreteTopology A]

/-- A lift of an edge joins the corners at the two ends of a side along it, on one sheet. -/
lemma liftJoins_edge_eq {f : Fin T.numFaces} {k : Fin 3} {G : ℝ → T.CrossingSpace w}
    {c c' : T.Cusp w} (h : T.LiftJoins w (T.edge (T.side f k)) G c c') {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {a : A}
    (ha : T.sheet w (.inr (T.side f k)) (G s₀) = w f k a) :
    s(c, c') = s(T.cuspMk w f k a, T.cuspMk w f (k + 1) a) := by
  obtain ⟨hbij, hends⟩ := T.sideParam_bijOn_and_ends f k
  obtain ⟨hδ₀, hδ₁, -⟩ := T.isSmallDepth_depth
  set φ := T.sideParam f k
  obtain ⟨d, d', hj, hz⟩ : ∃ d d', T.LiftJoins w (T.edge (T.side f k) ∘ φ) (G ∘ φ) d d' ∧
      s(c, c') = s(d, d') := by
    rcases hends with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨c, c', (h.reparam (T.continuousOn_sideParam f k) hbij.mapsTo).1 a b, rfl⟩
    · exact ⟨c', c, (h.reparam (T.continuousOn_sideParam f k) hbij.mapsTo).2 a b, Sym2.eq_swap⟩
  obtain ⟨hG, hp, h₀, h₁⟩ := hj
  have hface : ∀ s ∈ Ioo (0 : ℝ) 1, (T.crossingProj w (G (φ s))).1 = T.face f (sidePath k s) :=
    fun s hs => (hp s hs).trans (T.edge_sideParam f k (Ioo_subset_Icc_self hs))
  have hstar₀ : ∀ s ∈ Ioo (0 : ℝ) 1, T.crossingProj w (G s) ∈ T.chartSet (.inr (T.side f k)) :=
    fun s hs => Or.inl ((h.2.1 s hs).symm ▸ ⟨s, hs, rfl⟩)
  have hin : ∀ n, ∀ s ∈ Ioo (0 : ℝ) 1, 1 - T.depth < stdTriangleCoord n (sidePath k s) →
      T.InCorner w T.depth ((G ∘ φ) s) ((f, n), a) := fun n s hs hn =>
    ⟨_, (hface s hs).symm, hn, .inr ⟨k, sidePath_image k ▸ mem_image_of_mem _ hs,
      (T.sheet_eq_of_isPreconnected w isPreconnected_Ioo h.1 hstar₀ (hbij.mapsTo hs) hs₀).trans ha⟩⟩
  refine hz.trans ?_
  have hd : d = T.cuspMk w f k a := by
    have near : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 T.depth := Ioo_mem_nhdsGT hδ₀
    obtain ⟨s, hs, hs'⟩ := (h₀.and near).exists
    refine cusp_unique hs ⟨_, hin k s ⟨hs'.1, by linarith [hs'.2]⟩ ?_, rfl⟩
    rw [stdTriangleCoord_sidePath, if_pos rfl]
    linarith [hs'.2]
  have hd' : d' = T.cuspMk w f (k + 1) a := by
    have hne : k + 1 ≠ k := (show ∀ j : Fin 3, j + 1 ≠ j by decide) k
    have near : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (1 - T.depth) 1 := Ioo_mem_nhdsLT (by linarith)
    obtain ⟨s, hs, hs'⟩ := (h₁.and near).exists
    refine cusp_unique hs ⟨_, hin (k + 1) s ⟨by linarith [hs'.1], hs'.2⟩ ?_, rfl⟩
    rw [stdTriangleCoord_sidePath, if_neg hne, if_pos rfl]
    exact hs'.1
  rw [hd, hd']

/-- The cusp pairs of an edge of the triangulation are the pairs of corners at the ends of any
side along it. -/
theorem cuspPairs_edge (f : Fin T.numFaces) (k : Fin 3) :
    T.cuspPairs w (T.edge (T.side f k)) =
      range fun a => s(T.cuspMk w f k a, T.cuspMk w f (k + 1) a) := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨G, c, c', h, rfl⟩
    exact ⟨(w f k)⁻¹ (T.sheet w (.inr (T.side f k)) (G (1 / 2))),
      (T.liftJoins_edge_eq w h (s₀ := 1 / 2) (by norm_num) (by simp)).symm⟩
  · rintro z ⟨a, rfl⟩
    have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    set x : S.punctured :=
      ⟨T.edge (T.side f k) (1 / 2), (T.edge (T.side f k)).notMem_marked _ hs⟩ with hxdef
    have hx : x ∈ T.chartSet (.inr (T.side f k)) := Or.inl ⟨_, hs, rfl⟩
    obtain ⟨G, c, c', h, hGs⟩ := exists_liftJoins (T := T) (w := w) (T.edge (T.side f k)) hs
      (congrArg Subtype.val (T.crossingProj_sheetPoint w hx (w f k a)))
    refine ⟨G, c, c', h, (T.liftJoins_edge_eq w h hs ?_).symm⟩
    rw [hGs, T.sheet_sheetPoint w hx]

end Canon.IdealTriangulation

end
