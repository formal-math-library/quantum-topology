/-
Sliding the vertices of a graph in a space along paths: the map of the graph is changed on every
edge by the paths of its two ends.  The class of a relative graph is determined by the homotopy
classes of the paths along its edges and the free homotopy classes of its loops.  Used for the
independence of the relative skein algebra of the base point.
-/
import Canon.Lemmas.Skein.StackingClass
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

universe u

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

section Paths

variable {Y : Type u} [TopologicalSpace Y]

/-- Two paths in the unit interval with the same ends are homotopic. -/
theorem homotopic_of_unitInterval {a b : I} (P Q : Path a b) : P.Homotopic Q := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have : SimplyConnectedSpace I := SimplyConnectedSpace.ofContractible I
  exact SimplyConnectedSpace.paths_homotopic P Q

/-- Concatenations of paths that agree pointwise agree pointwise. -/
theorem trans_congr_apply {a b c a' b' c' : Y} {A : Path a b} {B : Path b c} {A' : Path a' b'}
    {B' : Path b' c'} (hA : ∀ t, A t = A' t) (hB : ∀ t, B t = B' t) (t : I) :
    A.trans B t = A'.trans B' t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hA _
  · exact hB _

/-- The reverses of paths that agree pointwise agree pointwise. -/
theorem symm_congr_apply {a b a' b' : Y} {A : Path a b} {A' : Path a' b'}
    (hA : ∀ t, A t = A' t) (t : I) : A.symm t = A'.symm t :=
  hA _

/-- Two pairs of mutually inverse paths at the two ends of a path cancel. -/
theorem homotopic_whisker_cancel {a a₁ b b₁ : Y} (A₂ : Path a a₁) (A₁ : Path a₁ a) (E : Path a b)
    (B₁ : Path b₁ b) (B₂ : Path b b₁) (hA : (A₂.trans A₁).Homotopic (Path.refl a))
    (hB : (B₂.trans B₁).Homotopic (Path.refl b)) :
    (A₂.trans ((A₁.trans (E.trans B₁.symm)).trans B₂.symm)).Homotopic E := by
  rw [← Path.Homotopic.Quotient.eq] at hA hB ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at hA hB ⊢
  have hB' : Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk B₁) =
      Path.Homotopic.Quotient.mk B₂ := by
    rw [← Path.Homotopic.Quotient.refl_trans (Path.Homotopic.Quotient.symm _), ← hB,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  rw [hB', Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
    ← Path.Homotopic.Quotient.trans_assoc, hA, Path.Homotopic.Quotient.refl_trans]

/-- A path and its reverse in the middle of a concatenation cancel. -/
theorem homotopic_trans_cancel {a b c d e f : Y} (A : Path a b) (F : Path b c) (C : Path d c)
    (G : Path c e) (B : Path e f) :
    ((A.trans (F.trans C.symm)).trans (C.trans (G.trans B))).Homotopic
      (A.trans ((F.trans G).trans B)) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- A path followed by a path that is pointwise its reverse is homotopic to the constant
path. -/
theorem homotopic_refl_of_symm {a a₁ : Y} (A₂ : Path a a₁) (A₁ : Path a₁ a)
    (h : ∀ u, A₂ u = A₁.symm u) : (A₂.trans A₁).Homotopic (Path.refl a) := by
  obtain rfl : A₂ = A₁.symm := Path.ext (funext h)
  exact Path.Homotopic.symm_trans A₁

/-- Two paths in a product are homotopic if their two components are. -/
theorem homotopic_of_fst_snd {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {x y : A × B} (P Q : Path x y)
    (h₁ : (P.map continuous_fst).Homotopic (Q.map continuous_fst))
    (h₂ : (P.map continuous_snd).Homotopic (Q.map continuous_snd)) : P.Homotopic Q := by
  obtain ⟨H₁⟩ := h₁
  obtain ⟨H₂⟩ := h₂
  exact ⟨Path.Homotopic.prodHomotopy H₁ H₂⟩

/-- `LoopHomotopic γ γ'`: the closed curves `γ` and `γ'` are homotopic through closed curves. -/
def LoopHomotopic (γ γ' : C(I, Y)) : Prop :=
  ∃ P : Path γ γ', ∀ r, P r 0 = P r 1

/-- A closed curve is homotopic to itself through closed curves. -/
theorem LoopHomotopic.refl {γ : C(I, Y)} (h : γ 0 = γ 1) : LoopHomotopic γ γ :=
  ⟨Path.refl γ, fun _ ↦ h⟩

/-- Homotopy through closed curves is transitive. -/
theorem LoopHomotopic.trans {γ γ' γ'' : C(I, Y)} (h : LoopHomotopic γ γ')
    (h' : LoopHomotopic γ' γ'') : LoopHomotopic γ γ'' := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P.trans P', fun r ↦ ?_⟩
  rw [Path.trans_apply]
  split_ifs
  · exact hP _
  · exact hP' _

/-- Homotopy through closed curves is symmetric. -/
theorem LoopHomotopic.symm {γ γ' : C(I, Y)} (h : LoopHomotopic γ γ') : LoopHomotopic γ' γ := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P.symm, fun r ↦ hP _⟩

/-- Homotopic loops are homotopic through closed curves. -/
theorem LoopHomotopic.of_homotopic {x : Y} {q q' : Path x x} (h : q.Homotopic q') :
    LoopHomotopic q.toContinuousMap q'.toContinuousMap := by
  obtain ⟨H⟩ := h
  exact ⟨⟨H.toHomotopy.toContinuousMap.curry, ContinuousMap.ext fun u ↦ H.apply_zero u,
    ContinuousMap.ext fun u ↦ H.apply_one u⟩, fun r ↦ (H.source r).trans (H.target r).symm⟩

/-- The constant curves at the two ends of a path are homotopic through closed curves. -/
theorem LoopHomotopic.const {x y : Y} (p : Path x y) :
    LoopHomotopic (ContinuousMap.const I x) (ContinuousMap.const I y) :=
  ⟨⟨⟨fun r ↦ ContinuousMap.const I (p r), ContinuousMap.continuous_const'.comp p.continuous⟩,
    congrArg (ContinuousMap.const I) p.source, congrArg (ContinuousMap.const I) p.target⟩,
    fun _ ↦ rfl⟩

/-- A continuous map carries closed curves that are homotopic through closed curves to such curves.
-/
theorem LoopHomotopic.comp {Z : Type u} [TopologicalSpace Z] {γ γ' : C(I, Y)}
    (h : LoopHomotopic γ γ') (θ : C(Y, Z)) : LoopHomotopic (θ.comp γ) (θ.comp γ') := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P.map (ContinuousMap.continuous_postcomp θ), fun r ↦ congrArg θ (hP r)⟩

/-- A closed curve reparametrised by a map of the unit interval that fixes its ends is
homotopic to the curve through closed curves. -/
theorem LoopHomotopic.reparam {γ : C(I, Y)} (hγ : γ 0 = γ 1) (ρ : C(I, I)) (h0 : ρ 0 = 0)
    (h1 : ρ 1 = 1) : LoopHomotopic (γ.comp ρ) γ := by
  obtain ⟨H⟩ := homotopic_of_unitInterval (⟨ρ, h0, h1⟩ : Path (0 : I) 1)
    ⟨ContinuousMap.id I, rfl, rfl⟩
  refine ⟨⟨(γ.comp H.toHomotopy.toContinuousMap).curry,
    ContinuousMap.ext fun u ↦ congrArg γ (H.apply_zero u),
    ContinuousMap.ext fun u ↦ congrArg γ (H.apply_one u)⟩, fun r ↦ ?_⟩
  exact ((congrArg γ (H.source r)).trans hγ).trans (congrArg γ (H.target r)).symm

/-- A function applied to a concatenation of three paths, when it carries them to three
paths. -/
theorem apply_trans_trans {W : Type*} [TopologicalSpace W] {a b c d : W} {A' : Path a b}
    {E' : Path b c} {Z' : Path c d} (f : W → Y) {x₀ x₁ x₂ x₃ : Y} {A : Path x₀ x₁}
    {E : Path x₁ x₂} {Z : Path x₂ x₃} (hA : ∀ r, f (A' r) = A r) (hE : ∀ r, f (E' r) = E r)
    (hZ : ∀ r, f (Z' r) = Z r) (t : I) :
    f ((A'.trans (E'.trans Z')) t) = (A.trans (E.trans Z)) t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hA _
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hE _
    · exact hZ _

end Paths

namespace SikoraGraph

variable {Y : Type u} [TopologicalSpace Y] {D : SikoraGraph}

/-- A map of a graph followed by the identity isomorphism is the map. -/
theorem comp_refl_realize (m : C(D.Realization, Y)) : m.comp (Iso.refl D).realize = m := by
  refine ContinuousMap.ext fun x ↦ ?_
  induction x using Quot.ind with
  | mk c => rcases c with v | ⟨e, t⟩ | ⟨l, t⟩ <;> rfl

section Slide

variable (m : C(D.Realization, Y)) (w : D.V → C(I, Y)) (hw : ∀ v, w v 1 = m (D.vertex v))

/-- The path of the vertex `v`, which ends at the image of `v`. -/
def whisker (v : D.V) : Path (w v 0) (m (D.vertex v)) :=
  ⟨w v, rfl, hw v⟩

/-- The path along the edge `e` of a graph whose vertices are moved to the beginnings of their
paths: the path of the beginning of `e`, the edge `e`, and the reverse of the path of the end of
`e`. -/
def slidePath (e : D.E) : Path (w (D.src e) 0) (w (D.tgt e) 0) :=
  (whisker m w hw (D.src e)).trans ((edgePath m e).trans (whisker m w hw (D.tgt e)).symm)

/-- The map of a graph in `Y` with its vertices moved to the beginnings of paths `w v` that end at
their images: every edge runs along the path of its beginning, then along itself, then back along
the path of its end; the loops do not change. -/
def slide : C(D.Realization, Y) :=
  liftCells (D := D)
    ⟨Sum.elim (fun v ↦ w v 0) (Sum.elim (fun a ↦ slidePath m w hw a.1 a.2)
      fun a ↦ m (D.cellPoint (.inr a.1) a.2)),
    continuous_of_discreteTopology.sumElim (Continuous.sumElim
      (continuous_prod_of_discrete_left.2 fun e ↦ (slidePath m w hw e).continuous)
      (continuous_prod_of_discrete_left.2 fun l ↦
        show Continuous fun t : I ↦ m (D.cellPoint (.inr l) t) from
          m.continuous.comp (continuous_cellPoint (.inr l))))⟩ (by
    intro a b h
    cases h with
    | src e => exact (slidePath m w hw e).source
    | tgt e => exact (slidePath m w hw e).target
    | loop l => exact congrArg m (Quot.sound (Glue.loop l)))

/-- The slid map sends a vertex to the beginning of its whisker. -/
theorem slide_vertex (v : D.V) : slide m w hw (D.vertex v) = w v 0 := rfl

/-- The slid map sends an edge to the edge with the whiskers at its two ends. -/
theorem slide_edge (e : D.E) (u : I) :
    slide m w hw (D.cellPoint (.inl e) u) = slidePath m w hw e u := rfl

/-- The slid map agrees with the given map on the loops. -/
theorem slide_loop (l : D.L) (u : I) :
    slide m w hw (D.cellPoint (.inr l) u) = m (D.cellPoint (.inr l) u) := rfl

/-- The paths along two edges of slid maps agree pointwise if the paths of their ends and the
edges agree pointwise. -/
theorem slidePath_congr_apply {D' : SikoraGraph} {m' : C(D'.Realization, Y)}
    {w' : D'.V → C(I, Y)} (hw' : ∀ v, w' v 1 = m' (D'.vertex v)) (e : D.E) (e' : D'.E)
    (hs : ∀ r, w (D.src e) r = w' (D'.src e') r)
    (he : ∀ r, m (D.cellPoint (.inl e) r) = m' (D'.cellPoint (.inl e') r))
    (ht : ∀ r, w (D.tgt e) r = w' (D'.tgt e') r) (u : I) :
    slidePath m w hw e u = slidePath m' w' hw' e' u :=
  trans_congr_apply (A := whisker m w hw (D.src e)) (A' := whisker m' w' hw' (D'.src e')) hs
    (trans_congr_apply (A := edgePath m e) (A' := edgePath m' e') he
      (symm_congr_apply (A := whisker m w hw (D.tgt e)) (A' := whisker m' w' hw' (D'.tgt e')) ht))
    u

variable {m w} in
/-- The slid map depends only on the map and on the whiskers. -/
theorem slide_congr {m' : C(D.Realization, Y)} {w' : D.V → C(I, Y)} (h : m = m') (h' : w = w')
    (hw' : ∀ v, w' v 1 = m' (D.vertex v)) : slide m w hw = slide m' w' hw' := by
  subst h h'
  rfl

/-- A map after the slid map is the slid map of the composition. -/
theorem comp_slide {Z : Type u} [TopologicalSpace Z] (θ : C(Y, Z)) :
    θ.comp (slide m w hw) =
      slide (θ.comp m) (fun v ↦ θ.comp (w v)) (fun v ↦ congrArg θ (hw v)) := by
  ext x
  induction x using Quot.ind with
  | mk c =>
    rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
    · rfl
    · change θ (slidePath m w hw e t) = slidePath (θ.comp m) (fun v ↦ θ.comp (w v)) _ e t
      unfold slidePath
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rfl
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> rfl
    · rfl

end Slide

section Ends

variable (s t : D.V) (a b : C(I, Y)) (m : C(D.Realization, Y))

open scoped Classical in
/-- The paths of the vertices of a graph of which only two vertices `s` and `t` move, along `a`
and `b`: the constant path for every other vertex. -/
def endWhisker (v : D.V) : C(I, Y) :=
  if v = s then a else if v = t then b else .const I (m (D.vertex v))

/-- The whisker at the vertex `s` is the curve `a`. -/
theorem endWhisker_s : endWhisker s t a b m s = a := if_pos rfl

/-- The whisker at the vertex `t`, different from `s`, is the curve `b`. -/
theorem endWhisker_t (hst : s ≠ t) : endWhisker s t a b m t = b :=
  (if_neg hst.symm).trans (if_pos rfl)

/-- The whisker at a vertex other than `s` and `t` is the constant curve at the image of the vertex.
-/
theorem endWhisker_of_ne {v : D.V} (hs : v ≠ s) (ht : v ≠ t) :
    endWhisker s t a b m v = .const I (m (D.vertex v)) :=
  (if_neg hs).trans (if_neg ht)

variable {s t a b m} in
/-- If the curves `a` and `b` end at the images of `s` and `t`, every whisker ends at the image of
its vertex. -/
theorem endWhisker_one (ha : a 1 = m (D.vertex s)) (hb : b 1 = m (D.vertex t)) (v : D.V) :
    endWhisker s t a b m v 1 = m (D.vertex v) := by
  unfold endWhisker
  split_ifs with h h'
  · rw [h]
    exact ha
  · rw [h']
    exact hb
  · rfl

/-- A continuous map carries the whiskers at the two vertices to the whiskers of the composed curves
and the composed map. -/
theorem comp_endWhisker {Z : Type u} [TopologicalSpace Z] (θ : C(Y, Z)) (v : D.V) :
    θ.comp (endWhisker s t a b m v) = endWhisker s t (θ.comp a) (θ.comp b) (θ.comp m) v := by
  unfold endWhisker
  split_ifs <;> rfl

variable (ha : a 1 = m (D.vertex s)) (hb : b 1 = m (D.vertex t))

/-- The map of a graph in `Y` with the vertex `s` moved to the beginning of `a` and the vertex
`t` moved to the beginning of `b`, for paths `a` and `b` that end at the images of `s` and `t`. -/
def slideEnds : C(D.Realization, Y) :=
  slide m (endWhisker s t a b m) (endWhisker_one ha hb)

variable {a b m} in
/-- The map slid at two vertices depends only on the two curves and on the map. -/
theorem slideEnds_congr {a' b' : C(I, Y)} {m' : C(D.Realization, Y)} (h₁ : a = a') (h₂ : b = b')
    (h₃ : m = m') (ha' : a' 1 = m' (D.vertex s)) (hb' : b' 1 = m' (D.vertex t)) :
    slideEnds s t a b m ha hb = slideEnds s t a' b' m' ha' hb' := by
  subst h₁ h₂ h₃
  rfl

/-- A continuous map carries the map slid at two vertices to the composed map slid along the
composed curves. -/
theorem comp_slideEnds {Z : Type u} [TopologicalSpace Z] (θ : C(Y, Z)) :
    θ.comp (slideEnds s t a b m ha hb) =
      slideEnds s t (θ.comp a) (θ.comp b) (θ.comp m) (congrArg θ ha) (congrArg θ hb) :=
  (comp_slide m _ _ θ).trans (slide_congr _ rfl (funext fun v ↦ comp_endWhisker s t a b m θ v) _)

end Ends

end SikoraGraph

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

namespace RelGraphRep

/-- **The class of a relative graph is determined by the paths along its edges and by its loops
up to homotopy**: two relative graphs have the same class if an isomorphism of their graphs
carries the vertices of the first to vertices with the same images, every edge to an edge along
a homotopic path, and every loop to a loop that is homotopic through closed curves. -/
theorem mk_eq_of_homotopic {h h' : RelGraphRep X x₀ n} (φ : Iso h'.graph h.graph)
    (hV : ∀ v, h'.map (h'.graph.vertex v) = h.map (h.graph.vertex (φ.V v)))
    (hE : ∀ a, ∃ (x y : X × I) (P Q : Path x y), P.Homotopic Q ∧
      (∀ u, h'.map (h'.graph.cellPoint (.inl a) u) = P u) ∧
        ∀ u, h.map (h.graph.cellPoint (.inl (φ.E a)) u) = Q u)
    (hL : ∀ l, ∃ γ γ' : C(I, X × I), LoopHomotopic γ γ' ∧
      (∀ u, h'.map (h'.graph.cellPoint (.inr l) u) = γ u) ∧
        ∀ u, h.map (h.graph.cellPoint (.inr (φ.L l)) u) = γ' u) :
    (Quot.mk _ h' : RelGraphIn X x₀ n) = Quot.mk _ h := by
  choose x y P Q hPQ hP hQ using hE
  choose γ γ' hΛ' hγ hγ' using hL
  choose Λ hΛ using hΛ'
  let F : ∀ a : h'.graph.E, Path.Homotopy (Q a) (P a) := fun a ↦ (hPQ a).some.symm
  let G : h'.graph.E → C(I, C(I, X × I)) := fun a ↦ ContinuousMap.curry
    ⟨fun us : I × I ↦ F a (us.2, us.1), (F a).continuous.comp continuous_swap⟩
  let GL : h'.graph.L → C(I, C(I, X × I)) := fun l ↦ ContinuousMap.curry
    ⟨fun us : I × I ↦ (Λ l).symm us.2 us.1,
      (ContinuousMap.uncurry ⟨(Λ l).symm, (Λ l).symm.continuous⟩).continuous.comp
        continuous_swap⟩
  let K : C(h'.graph.Realization, C(I, X × I)) := liftCells (D := h'.graph)
    ⟨Sum.elim (fun v ↦ ContinuousMap.const I (h.map (h.graph.vertex (φ.V v))))
        (Sum.elim (fun a ↦ G a.1 a.2) fun a ↦ GL a.1 a.2),
      continuous_of_discreteTopology.sumElim (Continuous.sumElim
        (continuous_prod_of_discrete_left.2 fun a ↦ (G a).continuous)
        (continuous_prod_of_discrete_left.2 fun l ↦ (GL l).continuous))⟩
    fun _ _ hg ↦ by
      cases hg with
      | src e =>
        exact ContinuousMap.ext fun r ↦ ((F e).source r).trans ((Q e).source.symm.trans
          ((hQ e 0).symm.trans ((congrArg h.map (Quot.sound (Glue.src (φ.E e)))).trans
            (congrArg (fun v ↦ h.map (h.graph.vertex v)) (φ.src_comm e)))))
      | tgt e =>
        exact ContinuousMap.ext fun r ↦ ((F e).target r).trans ((Q e).target.symm.trans
          ((hQ e 1).symm.trans ((congrArg h.map (Quot.sound (Glue.tgt (φ.E e)))).trans
            (congrArg (fun v ↦ h.map (h.graph.vertex v)) (φ.tgt_comm e)))))
      | loop l => exact ContinuousMap.ext fun r ↦ hΛ l _
  refine Quot.sound ⟨φ, ⟨⟨⟨K.uncurry.comp ⟨Prod.swap, continuous_swap⟩, ?_, ?_⟩, ?_⟩⟩⟩
  · intro z
    induction z using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · rfl
      · exact ((F e).apply_zero t).trans (hQ e t).symm
      · exact (congrArg (fun k : C(I, X × I) ↦ k t) (Λ l).symm.source).trans (hγ' l t).symm
  · intro z
    induction z using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · exact (hV v).symm
      · exact ((F e).apply_one t).trans (hP e t).symm
      · exact (congrArg (fun k : C(I, X × I) ↦ k t) (Λ l).symm.target).trans (hγ l t).symm
  · rintro t z (rfl | rfl) <;> rfl

/-- The class of a relative graph is determined by the paths along its edges up to homotopy, when
the loops agree. -/
theorem mk_eq_of_homotopic' {h h' : RelGraphRep X x₀ n} (φ : Iso h'.graph h.graph)
    (hV : ∀ v, h'.map (h'.graph.vertex v) = h.map (h.graph.vertex (φ.V v)))
    (hE : ∀ a, ∃ (x y : X × I) (P Q : Path x y), P.Homotopic Q ∧
      (∀ u, h'.map (h'.graph.cellPoint (.inl a) u) = P u) ∧
        ∀ u, h.map (h.graph.cellPoint (.inl (φ.E a)) u) = Q u)
    (hL : ∀ l u, h'.map (h'.graph.cellPoint (.inr l) u) =
      h.map (h.graph.cellPoint (.inr (φ.L l)) u)) :
    (Quot.mk _ h' : RelGraphIn X x₀ n) = Quot.mk _ h :=
  mk_eq_of_homotopic φ hV hE fun l ↦
    ⟨⟨fun u ↦ h.map (h.graph.cellPoint (.inr (φ.L l)) u),
      h.map.continuous.comp (continuous_cellPoint (.inr (φ.L l)))⟩, _,
      LoopHomotopic.refl (congrArg h.map (Quot.sound (Glue.loop (φ.L l)))), hL l, fun _ ↦ rfl⟩

/-- The class of a relative graph does not change under reparametrisations of its edges and of
its loops that fix the ends of the unit interval. -/
theorem mk_eq_of_reparam' {h h' : RelGraphRep X x₀ n} (φ : Iso h'.graph h.graph)
    (ρ : h'.graph.E ⊕ h'.graph.L → C(I, I)) (hρ0 : ∀ c, ρ c 0 = 0) (hρ1 : ∀ c, ρ c 1 = 1)
    (hV : ∀ v, h'.map (h'.graph.vertex v) = h.map (h.graph.vertex (φ.V v)))
    (hE : ∀ a u, h'.map (h'.graph.cellPoint (.inl a) u) =
      h.map (h.graph.cellPoint (.inl (φ.E a)) (ρ (.inl a) u)))
    (hL : ∀ l u, h'.map (h'.graph.cellPoint (.inr l) u) =
      h.map (h.graph.cellPoint (.inr (φ.L l)) (ρ (.inr l) u))) :
    (Quot.mk _ h' : RelGraphIn X x₀ n) = Quot.mk _ h := by
  refine mk_eq_of_homotopic φ hV (fun a ↦ ?_) (fun l ↦ ?_)
  · exact ⟨_, _, (edgePath h.map (φ.E a)).reparam (ρ (.inl a)) (ρ (.inl a)).continuous
      (hρ0 _) (hρ1 _), edgePath h.map (φ.E a), ⟨(Path.Homotopy.reparam _ _ _ _ _).symm⟩, hE a,
      fun _ ↦ rfl⟩
  · exact ⟨_, _, LoopHomotopic.reparam (γ := ⟨fun u ↦ h.map (h.graph.cellPoint (.inr (φ.L l)) u),
      h.map.continuous.comp (continuous_cellPoint (.inr (φ.L l)))⟩)
      (congrArg h.map (Quot.sound (Glue.loop (φ.L l)))) (ρ (.inr l)) (hρ0 _) (hρ1 _), hL l,
      fun _ ↦ rfl⟩

end RelGraphRep

end Skein

end
