import Canon.Lemmas.Skein.GraphSlide

/-!
# Homotopy classes of maps of a graph

Two maps of a graph to a space are homotopic as soon as they are joined by paths of the vertices
such that, up to these paths, the edges run along homotopic paths and the loops along closed
curves that are homotopic through closed curves.

## Main results

* `Skein.SikoraGraph.homotopic_of_cells`: maps that agree on the vertices and are homotopic on
  every cell.
* `Skein.SikoraGraph.homotopic_slide`: sliding the vertices along paths does not change the
  homotopy class.
* `Skein.GraphRep.mk_eq_of_slide`: the criterion for two graphs in a space to have the same class.
-/

universe u

open unitInterval

noncomputable section

namespace Skein

namespace SikoraGraph

variable {X : Type u} [TopologicalSpace X] {D : SikoraGraph}

/-- Two maps of a graph that agree on the vertices are homotopic if on every edge they are
pointwise equal to homotopic paths and on every loop to closed curves that are homotopic through
closed curves. -/
theorem homotopic_of_cells (f g : C(D.Realization, X))
    (hV : ∀ v, f (D.vertex v) = g (D.vertex v))
    (hE : ∀ e, ∃ (x y : X) (P Q : Path x y), P.Homotopic Q ∧
      (∀ u, f (D.cellPoint (.inl e) u) = P u) ∧ ∀ u, g (D.cellPoint (.inl e) u) = Q u)
    (hL : ∀ l, ∃ γ γ' : C(I, X), LoopHomotopic γ γ' ∧
      (∀ u, f (D.cellPoint (.inr l) u) = γ u) ∧ ∀ u, g (D.cellPoint (.inr l) u) = γ' u) :
    f.Homotopic g := by
  choose x y P Q hPQ hP hQ using hE
  choose γ γ' hΛ' hγ hγ' using hL
  choose Λ hΛ using hΛ'
  let F : ∀ a : D.E, Path.Homotopy (P a) (Q a) := fun a ↦ (hPQ a).some
  let G : D.E → C(I, C(I, X)) := fun a ↦ ContinuousMap.curry
    ⟨fun us : I × I ↦ F a (us.2, us.1), (F a).continuous.comp continuous_swap⟩
  let GL : D.L → C(I, C(I, X)) := fun l ↦ ContinuousMap.curry
    ⟨fun us : I × I ↦ Λ l us.2 us.1,
      (ContinuousMap.uncurry ⟨Λ l, (Λ l).continuous⟩).continuous.comp continuous_swap⟩
  let K : C(D.Realization, C(I, X)) := liftCells (D := D)
    ⟨Sum.elim (fun v ↦ ContinuousMap.const I (f (D.vertex v)))
        (Sum.elim (fun a ↦ G a.1 a.2) fun a ↦ GL a.1 a.2),
      continuous_of_discreteTopology.sumElim (Continuous.sumElim
        (continuous_prod_of_discrete_left.2 fun a ↦ (G a).continuous)
        (continuous_prod_of_discrete_left.2 fun l ↦ (GL l).continuous))⟩
    fun _ _ hg ↦ by
      cases hg with
      | src e =>
        exact ContinuousMap.ext fun r ↦ ((F e).source r).trans ((P e).source.symm.trans
          ((hP e 0).symm.trans (congrArg f (Quot.sound (Glue.src e)))))
      | tgt e =>
        exact ContinuousMap.ext fun r ↦ ((F e).target r).trans ((P e).target.symm.trans
          ((hP e 1).symm.trans (congrArg f (Quot.sound (Glue.tgt e)))))
      | loop l => exact ContinuousMap.ext fun r ↦ hΛ l r
  refine ⟨⟨K.uncurry.comp ⟨Prod.swap, continuous_swap⟩, ?_, ?_⟩⟩
  · intro z
    induction z using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · rfl
      · exact ((F e).apply_zero t).trans (hP e t).symm
      · exact (congrArg (fun k : C(I, X) ↦ k t) (Λ l).source).trans (hγ l t).symm
  · intro z
    induction z using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · exact hV v
      · exact ((F e).apply_one t).trans (hQ e t).symm
      · exact (congrArg (fun k : C(I, X) ↦ k t) (Λ l).target).trans (hγ' l t).symm

/-- The family of the whiskers that start at later and later points of a given whisker: at the
time `s` the whisker runs from `w (max 0 s)` to the end of `w`. -/
def shrinkWhisker (w : C(I, X)) : C(I, C(I, X)) :=
  ContinuousMap.curry ⟨fun us : I × I ↦ w (max us.1 us.2),
    w.continuous.comp (continuous_fst.max continuous_snd)⟩

/-- Sliding the vertices of a graph along paths that end at their images does not change the
homotopy class of the map. -/
theorem homotopic_slide (m : C(D.Realization, X)) (w : D.V → C(I, X))
    (hw : ∀ v, w v 1 = m (D.vertex v)) : (slide m w hw).Homotopic m := by
  let M : C(D.Realization, C(I, X)) :=
    ContinuousMap.curry ⟨fun p : D.Realization × I ↦ m p.1, m.continuous.comp continuous_fst⟩
  have hW : ∀ v, shrinkWhisker (w v) 1 = M (D.vertex v) := fun v ↦
    ContinuousMap.ext fun s ↦
      (congrArg (w v) (max_eq_left (unitInterval.le_one' (t := s)))).trans (hw v)
  let ev : I → C(C(I, X), X) := fun s ↦ ⟨fun k ↦ k s, continuous_eval_const s⟩
  have h0 : (ev 0).comp (slide M (fun v ↦ shrinkWhisker (w v)) hW) = slide m w hw :=
    (comp_slide M _ hW (ev 0)).trans (slide_congr _ rfl
      (funext fun v ↦ ContinuousMap.ext fun u ↦ show w v (max u 0) = w v u by
        rw [max_eq_left (unitInterval.nonneg' (t := u))]) hw)
  have h1 : (ev 1).comp (slide M (fun v ↦ shrinkWhisker (w v)) hW) =
      slide m (fun v ↦ ContinuousMap.const I (m (D.vertex v))) fun _ ↦ rfl :=
    (comp_slide M _ hW (ev 1)).trans (slide_congr _ rfl
      (funext fun v ↦ ContinuousMap.ext fun u ↦ show w v (max u 1) = m (D.vertex v) by
        rw [max_eq_right (unitInterval.le_one' (t := u))]; exact hw v) fun _ ↦ rfl)
  have hS : (slide m w hw).Homotopic
      (slide m (fun v ↦ ContinuousMap.const I (m (D.vertex v))) fun _ ↦ rfl) := by
    refine ⟨⟨(slide M (fun v ↦ shrinkWhisker (w v)) hW).uncurry.comp
      ⟨Prod.swap, continuous_swap⟩, ?_, ?_⟩⟩
    · exact fun z ↦ congrFun (congrArg DFunLike.coe h0) z
    · exact fun z ↦ congrFun (congrArg DFunLike.coe h1) z
  refine hS.trans (homotopic_of_cells _ _ (fun v ↦ rfl) (fun e ↦ ?_) fun l ↦ ?_)
  · refine ⟨_, _, (Path.refl _).trans ((edgePath m e).trans (Path.refl _).symm), edgePath m e,
      ?_, fun u ↦ ?_, fun u ↦ rfl⟩
    · rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.refl_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_refl]
    · exact trans_congr_apply (fun _ ↦ rfl) (trans_congr_apply (fun _ ↦ rfl)
        (symm_congr_apply fun _ ↦ rfl)) u
  · exact ⟨⟨fun u ↦ m (D.cellPoint (.inr l) u), m.continuous.comp (continuous_cellPoint _)⟩, _,
      LoopHomotopic.refl (congrArg m (Quot.sound (Glue.loop l))), fun _ ↦ rfl, fun _ ↦ rfl⟩

end SikoraGraph

open SikoraGraph

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

namespace GraphRep

/-- Two graphs in a space have the same class if an isomorphism of their graphs and paths of the
vertices carry every edge of the first to a path homotopic to the corresponding edge of the second
with the paths at its ends, and every loop to a loop homotopic through closed curves. -/
theorem mk_eq_of_slide {h h' : GraphRep X n} (φ : Iso h'.graph h.graph)
    (w : h'.graph.V → C(I, X)) (hw0 : ∀ v, h'.map (h'.graph.vertex v) = w v 0)
    (hw1 : ∀ v, w v 1 = h.map (h.graph.vertex (φ.V v)))
    (hE : ∀ e, ∃ (x y : X) (P Q : Path x y), P.Homotopic Q ∧
      (∀ u, h'.map (h'.graph.cellPoint (.inl e) u) = P u) ∧
        ∀ u, slidePath (h.map.comp φ.realize) w hw1 e u = Q u)
    (hL : ∀ l, ∃ γ γ' : C(I, X), LoopHomotopic γ γ' ∧
      (∀ u, h'.map (h'.graph.cellPoint (.inr l) u) = γ u) ∧
        ∀ u, h.map (h.graph.cellPoint (.inr (φ.L l)) u) = γ' u) :
    (Quot.mk _ h' : GraphIn X n) = Quot.mk _ h :=
  Quot.sound ⟨φ, ((homotopic_of_cells h'.map (slide (h.map.comp φ.realize) w hw1) hw0 hE
    hL).trans (homotopic_slide _ w hw1)).symm⟩

end GraphRep

end Skein
