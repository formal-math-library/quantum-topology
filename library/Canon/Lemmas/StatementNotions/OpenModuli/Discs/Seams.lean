/-
The strips along which two surfaces are glued.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexDescent
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Least
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.StripPoint
import Canon.Lemmas.StatementNotions.OpenModuli.GluedPieces

/-!
# The seams of a composite

The collars along which two surfaces are glued are strips of the new surface. Off their middle arcs
the boundary of the new surface falls into segments, which run from one seam to the next one as in
the two pieces.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.seams`: the strips.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.offSeams`: the rest of the boundary.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.joinedIn_seams_iff`: the order of the seams.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.mk_arc_seams_eq_reverse`: the seams at the
  ends of a strip.
-/

open ChainFactorization Set Function Topology Manifold OpenClosedTFT
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- Joined points of disjoint open parts lie in one part and are joined there. -/
theorem exists_joinedIn_preimage {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {F : Y → Z}
    (hF : IsOpenEmbedding F) {V P : Set Z} (hV : IsOpen V) (hFV : Disjoint (range F) V)
    (hP : P ⊆ range F ∪ V) {y : Y} {z : Z} (h : JoinedIn P (F y) z) :
    ∃ y', F y' = z ∧ JoinedIn (F ⁻¹' P) y y' := by
  obtain ⟨p, hp⟩ := h
  have h1 : range p ⊆ range F := (isPreconnected_range p.continuous).subset_left_of_subset_union
    hF.isOpen_range hV hFV (range_subset_iff.2 fun t => hP (hp t)) ⟨_, ⟨0, p.source⟩, y, rfl⟩
  choose g hg using fun t => h1 (mem_range_self t)
  have hgc : Continuous g :=
    hF.isInducing.continuous_iff.2 (p.continuous.congr fun t => (hg t).symm)
  exact ⟨g 1, (hg 1).trans p.target, ⟨⟨g, hgc⟩, hF.injective ((hg 0).trans p.source), rfl⟩,
    fun t => by rw [mem_preimage]; exact (hg t).symm ▸ hp t⟩

/-- If the components of a space are simply connected, the class of an arc depends on the parts of
`B` in which its ends can be moved. -/
theorem ArcClass.mk_eq_mk_of_components {S : Type*} [TopologicalSpace S] {B : Set S}
    (hS : ∀ x : S, SimplyConnectedSpace (connectedComponent x)) {γ γ' : Arcs B}
    (h0 : JoinedIn B (γ.1 0) (γ'.1 0)) (h1 : JoinedIn B (γ.1 1) (γ'.1 1)) :
    (.mk γ : ArcClass B) = .mk γ' := by
  have hx := hS (γ.1 0)
  have hV : ∀ {p : C(I, S)}, p 0 ∈ connectedComponent (γ.1 0) →
      ∀ t, p t ∈ connectedComponent (γ.1 0) := fun {p} hp t => by
    rw [connectedComponent_eq hp]
    exact (isPreconnected_range p.continuous).subset_connectedComponent (mem_range_self 0)
      (mem_range_self t)
  have key : ∀ {x y}, x ∈ connectedComponent (γ.1 0) → ∀ hxy : JoinedIn B x y,
      ∃ (hx : x ∈ connectedComponent (γ.1 0)) (hy : y ∈ connectedComponent (γ.1 0)),
        JoinedIn (Subtype.val ⁻¹' B) (⟨x, hx⟩ : connectedComponent (γ.1 0)) ⟨y, hy⟩ := by
    rintro x y hx ⟨p, hp⟩
    have h := hV (p := p.toContinuousMap) (by simpa using hx)
    exact ⟨hx, by simpa using h 1, ⟨⟨fun t => ⟨p t, h t⟩, p.continuous.subtype_mk _⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩, hp⟩
  obtain ⟨ha, hb, hab⟩ := key mem_connectedComponent h0
  have h2 := hV mem_connectedComponent
  have h3 := hV hb
  obtain ⟨ha', hb', hab'⟩ := key (h2 1) h1
  let a : Arcs (Subtype.val ⁻¹' B : Set (connectedComponent (γ.1 0))) :=
    ⟨⟨fun t => ⟨γ.1 t, h2 t⟩, γ.1.continuous.subtype_mk _⟩, γ.2⟩
  let a' : Arcs (Subtype.val ⁻¹' B : Set (connectedComponent (γ.1 0))) :=
    ⟨⟨fun t => ⟨γ'.1 t, h3 t⟩, γ'.1.continuous.subtype_mk _⟩, γ'.2⟩
  exact congrArg (ArcClass.map ⟨_, continuous_subtype_val⟩ fun x hx => hx)
    (ArcClass.mk_eq_mk_of_joinedIn (γ := a) (γ' := a') hab hab')

/-- Two points of the boundary belong to one part of it if and only if they are joined in it. -/
theorem mk_eq_mk_iff_joinedIn {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {x y : (𝓡∂ 2).boundary S} :
    ConnectedComponents.mk x = .mk y ↔ JoinedIn ((𝓡∂ 2).boundary S) x y := by
  have := locallyPathConnectedSpace_boundary (S := S)
  rw [joinedIn_iff_joined x.2 y.2, eq_comm, ConnectedComponents.coe_eq_coe',
    ← pathComponent_eq_connectedComponent]
  rfl

/-- The side of the half-annulus on which an end of an arc of coordinates lies. -/
theorem stripPoint_pos_iff (δ : I) (s : ℝ) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    0 < (stripPoint δ (s, t)).1.1 1 ↔ t = 0 := by
  have h := (projIcc (-1 : ℝ) 1 (by norm_num) s).2
  have h' : 0 < 3 + (δ : ℝ) * projIcc (-1 : ℝ) 1 (by norm_num) s := by
    nlinarith [h.1, δ.2.1, δ.2.2]
  rcases ht with rfl | rfl
  · simp [stripPoint, HalfPlanePolar.point, h']
  · simp [stripPoint, HalfPlanePolar.point]
    linarith

namespace SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ} {B : SurfaceFamily α γ n}
  {D : SurfaceFamily γ β n} {Z : SurfaceFamily α β n}
  {i : ExtendedSimplex n → B.carrier → Z.carrier} {j : ExtendedSimplex n → D.carrier → Z.carrier}

/-- The ends of the arc of an open boundary lie on its sides. -/
theorem mk_arc_collarStrip_eq_side (X : SurfaceFamily α β n) (b : ExtendedSimplex n)
    (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    ConnectedComponents.mk (⟨(X.collarStrip b e).arc.1 0, (X.collarStrip b e).arc.2.1⟩ :
      (𝓡∂ 2).boundary X.carrier) = X.side e true ∧
    ConnectedComponents.mk (⟨(X.collarStrip b e).arc.1 1, (X.collarStrip b e).arc.2.2⟩ :
      (𝓡∂ 2).boundary X.carrier) = X.side e false :=
  ⟨(mk_eq_side rfl).trans (congrArg _ (by simp [middleArc, middlePoint])),
    (mk_eq_side rfl).trans (congrArg _ (by simp [middleArc, middlePoint]))⟩

section Piece

variable {α' β' : OpenClosedBoundary L} {b : ExtendedSimplex n} {W : SurfaceFamily α' β' n}
  {f g : W.carrier → Z.carrier} {V P : Set Z.carrier} (hg : IsOpenEmbedding g) (hf : Injective f)
  (hgf : ∀ y ∈ (𝓡∂ 2).boundary W.carrier, ∃ y', g y = f y' ∧
    JoinedIn ((𝓡∂ 2).boundary W.carrier) y y')
  (hV : IsOpen V) (hd : Disjoint (range g) V) (hP : P ⊆ range g ∪ V)
  (hgP : g ⁻¹' P = (𝓡∂ 2).boundary W.carrier) {e e' : Fin α'.numOpen ⊕ Fin β'.numOpen}
  {z z' : halfAnnulus}

include hg hf hgf hV hd hP hgP

/-- A boundary point of a piece `g` of a surface that is joined off the other pieces to a side of a
collar of the piece belongs to this side. -/
theorem mk_eq_side_of_joinedIn {y : (𝓡∂ 2).boundary W.carrier}
    (h : JoinedIn P (g y) (f ((W.collarStrip b e).toFun z))) :
    ConnectedComponents.mk y = W.side e (0 < z.1.1 1) := by
  obtain ⟨y', h1, h2⟩ := exists_joinedIn_preimage hg hV hd hP h
  obtain ⟨x, hx, h4⟩ := hgf y' (hgP ▸ h2.target_mem)
  obtain rfl := hf (h1.symm.trans hx)
  rw [← mk_eq_side (x := ⟨_, h4.target_mem⟩) rfl, mk_eq_mk_iff_joinedIn]
  exact (hgP ▸ h2).trans h4

/-- The order of the collars of a piece of a surface off the other pieces. -/
theorem joinedIn_iff_side_eq (hz : f ((W.collarStrip b e).toFun z) ∈ P ∩ range g)
    (hz' : f ((W.collarStrip b e').toFun z') ∈ P ∩ range g) :
    JoinedIn P (f ((W.collarStrip b e).toFun z)) (f ((W.collarStrip b e').toFun z')) ↔
      W.side e (0 < z.1.1 1) = W.side e' (0 < z'.1.1 1) := by
  obtain ⟨hzP, y, hy⟩ := hz
  obtain ⟨hzP', y', hy'⟩ := hz'
  have h1 : y ∈ (𝓡∂ 2).boundary W.carrier := hgP.le (mem_preimage.2 (hy ▸ hzP))
  have h1' : y' ∈ (𝓡∂ 2).boundary W.carrier := hgP.le (mem_preimage.2 (hy' ▸ hzP'))
  have h2 := mk_eq_side_of_joinedIn (b := b) (e := e) (z := z) hg hf hgf hV hd hP hgP
    (y := ⟨y, h1⟩) (hy.symm ▸ .refl hzP)
  constructor
  · intro h
    rw [← h2]
    exact mk_eq_side_of_joinedIn hg hf hgf hV hd hP hgP (hy.symm ▸ h)
  · intro h
    have h3 := mk_eq_side_of_joinedIn (b := b) (e := e') (z := z') hg hf hgf hV hd hP hgP
      (y := ⟨y', h1'⟩) (hy'.symm ▸ .refl hzP')
    have h4 := mk_eq_mk_iff_joinedIn.1 (h2.trans (h.trans h3.symm))
    rw [← hy, ← hy']
    refine (h4.map hg.continuous).mono ?_
    rw [← hgP]
    exact image_preimage_subset _ _

end Piece

namespace IsComposite

variable (h : IsComposite B D Z i j) (b : ExtendedSimplex n)

/-- The strips along which two surfaces are glued. -/
def seams (s : Fin γ.numOpen) : Strip Z.carrier :=
  .map (h.right.isEmbeddingFamily.isLocalDiffeomorph_apply b) (h.right.injective b)
    (D.collarStrip b (.inl s))

/-- The boundary without the middle arcs of the seams. -/
def offSeams : Set Z.carrier := (𝓡∂ 2).boundary Z.carrier \ ⋃ s, range (h.seams b s).arc.1

/-- The seams as collars of the first surface. -/
theorem seams_eq (s : Fin γ.numOpen) : h.seams b s =
    (B.collarStrip b (.inr s)).map (h.left.isEmbeddingFamily.isLocalDiffeomorph_apply b)
      (h.left.injective b) :=
  Strip.ext (funext fun z => (h.glue s b z).symm)

/-- The seams are disjoint. -/
theorem injective_seams : Injective fun p : Fin γ.numOpen × halfAnnulus =>
    (h.seams b p.1).toFun p.2 := by
  rintro ⟨s, z⟩ ⟨s', z'⟩ hz
  have hz' := h.right.injective b hz
  by_cases hs : s = s'
  · subst hs
    exact congrArg _ ((D.collarStrip b (.inl s)).injective hz')
  · exact (D.incoming_ne s s' hs b z z' hz').elim

/-- The pieces can be pushed away from the middle arcs of the seams. -/
theorem exists_disjoint_pieces : ∃ (f : B.carrier → Z.carrier)
    (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (g : D.carrier → Z.carrier)
    (hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g), Injective f ∧ Injective g ∧
      Disjoint (range f) (range g) ∧ ⋃ s, range (h.seams b s).arc.1 = (range f ∪ range g)ᶜ ∧
      (∀ A, mapArcs hf A = h.left.isEmbeddingFamily.arcs A) ∧
      (∀ A, mapArcs hg A = h.right.isEmbeddingFamily.arcs A) ∧
      (∀ x ∈ (𝓡∂ 2).boundary B.carrier, ∃ x', f x = i b x' ∧
        JoinedIn ((𝓡∂ 2).boundary B.carrier) x x') ∧
      (∀ y ∈ (𝓡∂ 2).boundary D.carrier, ∃ y', g y = j b y' ∧
        JoinedIn ((𝓡∂ 2).boundary D.carrier) y y') ∧
      (∀ s z, ‖z.1.1‖ < 3 → (h.seams b s).toFun z ∈ range f) ∧
        ∀ s z, 3 < ‖z.1.1‖ → (h.seams b s).toFun z ∈ range g := by
  rw [← h.left.isEmbeddingFamily.mapArcs_eq_arcs b, ← h.right.isEmbeddingFamily.mapArcs_eq_arcs b]
  refine StatementNotions.OpenModuli.exists_disjoint_pieces
    (h.left.isEmbeddingFamily.isLocalDiffeomorph_apply b) (h.left.injective b)
    (h.right.isEmbeddingFamily.isLocalDiffeomorph_apply b) (h.right.injective b)
    (eq_univ_of_forall (h.mem_range b)) (c := fun s => B.collarStrip b (.inr s))
    (d := fun s => D.collarStrip b (.inl s)) (fun s z => h.glue s b z) (fun _ _ => rfl) ?_
    (h.injective_seams b) (fun s r => B.isClosed_image_outgoing s b)
    (fun s r => D.isClosed_image_incoming s b)
  rintro _ ⟨⟨x, hx⟩, y, rfl⟩
  obtain ⟨s, z, -, rfl⟩ := (h.eq_iff b _ _).1 hx
  exact mem_iUnion.2 ⟨s, z, rfl⟩

/-- The boundary of a piece that is pushed away from the seams is its part of the boundary. -/
theorem preimage_offSeams {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {g : S → Z.carrier} (hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g)
    (h' : Disjoint (range g) (⋃ s, range (h.seams b s).arc.1)) :
    g ⁻¹' h.offSeams b = (𝓡∂ 2).boundary S := by
  rw [← hg.preimage_boundary (by simp)]
  exact Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, disjoint_left.1 h' ⟨x, rfl⟩⟩

section Order

variable {δ : I} (hδ : δ ≠ 0)

include hδ

/-- The points beside the ends of the seams. -/
theorem seams_stripPoint_mem {s : Fin γ.numOpen} {r t : ℝ} (hr : r ∈ Icc (-1) 1) (hr0 : r ≠ 0)
    (ht : t ∈ ({0, 1} : Set ℝ)) : (h.seams b s).toFun (stripPoint δ (r, t)) ∈ h.offSeams b := by
  have hδ' : (0 : ℝ) < δ := unitInterval.pos_iff_ne_zero.2 hδ
  refine ⟨?_, fun h1 => ?_⟩
  · rw [← mem_preimage, (h.seams b s).isLocalDiffeomorph.preimage_boundary (by simp),
      stripPoint_mem_boundary_iff _ (by rcases ht with rfl | rfl <;> simp)]
    exact ht
  · simp only [Strip.range_arc] at h1
    obtain ⟨s', z, hz, h2⟩ := mem_iUnion.1 h1
    have h3 : z = stripPoint δ (r, t) :=
      congrArg Prod.snd (h.injective_seams b (a₁ := (s', z)) (a₂ := (s, _)) h2)
    rw [mem_ofPred_eq, h3, norm_stripPoint, projIcc_of_mem _ hr] at hz
    exact hr0 ((mul_eq_zero.1 (left_eq_add.1 hz.symm)).resolve_left hδ'.ne')

/-- The order of the seams along the boundary of the second surface. -/
theorem joinedIn_seams_iff (s t : Fin γ.numOpen) :
    JoinedIn (h.offSeams b) ((h.seams b s).toFun (stripPoint δ (1 / 2, 1)))
      ((h.seams b t).toFun (stripPoint δ (1 / 2, 0))) ↔ D.next (.inl s) = .inl t := by
  have hδ' : (0 : ℝ) < δ := unitInterval.pos_iff_ne_zero.2 hδ
  have h0 : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨f, hf, g, hg, hfi, hgi, hd, hr, -, -, -, hgj, -, hg3⟩ := h.exists_disjoint_pieces b
  have key : ∀ s, ∀ t ∈ ({0, 1} : Set ℝ), (h.seams b s).toFun (stripPoint δ (1 / 2, t)) ∈
      h.offSeams b ∩ range g := fun s t ht =>
    ⟨h.seams_stripPoint_mem b hδ h0 (by norm_num) ht, hg3 _ _ (by
      rw [norm_stripPoint, projIcc_of_mem _ h0]
      simpa using hδ')⟩
  refine (joinedIn_iff_side_eq (b := b) (e := .inl s) (e' := .inl t)
    (isOpenEmbedding_of_isLocalDiffeomorph hg hgi) (h.right.injective b) hgj
    (isOpenEmbedding_of_isLocalDiffeomorph hf hfi).isOpen_range hd.symm (fun z hz => ?_)
    (h.preimage_offSeams b hg ?_) (key s 1 (.inr rfl)) (key t 0 (.inl rfl))).trans ?_
  · exact not_not.1 fun h' => hz.2 (hr ▸ fun h'' => h' (union_comm _ _ ▸ h''))
  · rw [hr]
    exact disjoint_compl_right.mono_left subset_union_right
  · rw [next_eq_iff, decide_eq_decide.2 (stripPoint_pos_iff δ _ (.inr rfl)),
      decide_eq_decide.2 (stripPoint_pos_iff δ _ (.inl rfl)), decide_eq_false one_ne_zero,
      decide_eq_true rfl]
    rfl

/-- The order of the seams along the boundary of the first surface. -/
theorem joinedIn_seams_iff_left (s t : Fin γ.numOpen) :
    JoinedIn (h.offSeams b) ((h.seams b s).toFun (stripPoint δ (-1 / 2, 0)))
      ((h.seams b t).toFun (stripPoint δ (-1 / 2, 1))) ↔ B.next (.inr s) = .inr t := by
  have hδ' : (0 : ℝ) < δ := unitInterval.pos_iff_ne_zero.2 hδ
  have h0 : (-1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨f, hf, g, hg, hfi, hgi, hd, hr, -, -, hfi', -, hf3, -⟩ := h.exists_disjoint_pieces b
  have key : ∀ s, ∀ t ∈ ({0, 1} : Set ℝ), (h.seams b s).toFun (stripPoint δ (-1 / 2, t)) ∈
      h.offSeams b ∩ range f := fun s t ht =>
    ⟨h.seams_stripPoint_mem b hδ h0 (by norm_num) ht, hf3 _ _ (by
      rw [norm_stripPoint, projIcc_of_mem _ h0]
      simp only
      linarith)⟩
  simp only [h.seams_eq] at key ⊢
  refine (joinedIn_iff_side_eq (b := b) (e := .inr s) (e' := .inr t)
    (isOpenEmbedding_of_isLocalDiffeomorph hf hfi) (h.left.injective b) hfi'
    (isOpenEmbedding_of_isLocalDiffeomorph hg hgi).isOpen_range hd (fun z hz => ?_)
    (h.preimage_offSeams b hf ?_) (key s 0 (.inl rfl)) (key t 1 (.inr rfl))).trans ?_
  · exact not_not.1 fun h' => hz.2 (hr ▸ h')
  · rw [hr]
    exact disjoint_compl_right.mono_left subset_union_left
  · rw [next_eq_iff, decide_eq_decide.2 (stripPoint_pos_iff δ _ (.inr rfl)),
      decide_eq_decide.2 (stripPoint_pos_iff δ _ (.inl rfl)), decide_eq_false one_ne_zero,
      decide_eq_true rfl]
    rfl

/-- A part of the boundary of the second surface between the ends of one seam. -/
theorem next_eq_self_of_joinedIn_right {s : Fin γ.numOpen}
    (hs : JoinedIn (h.offSeams b) ((h.seams b s).toFun (stripPoint δ (1 / 2, 0)))
      ((h.seams b s).toFun (stripPoint δ (1 / 2, 1)))) : D.next (.inl s) = .inl s :=
  (h.joinedIn_seams_iff b hδ s s).1 hs.symm

/-- A part of the boundary of the first surface between the ends of one seam. -/
theorem next_eq_self_of_joinedIn_left {s : Fin γ.numOpen}
    (hs : JoinedIn (h.offSeams b) ((h.seams b s).toFun (stripPoint δ (-1 / 2, 0)))
      ((h.seams b s).toFun (stripPoint δ (-1 / 2, 1)))) : B.next (.inr s) = .inr s :=
  (h.joinedIn_seams_iff_left b hδ s s).1 hs

end Order

/-- The seams at the two ends of a strip have opposite directions. -/
theorem mk_arc_seams_eq_reverse (hB : ∀ x : B.carrier, SimplyConnectedSpace (connectedComponent x))
    {s t : Fin γ.numOpen} (hst : B.next (.inr s) = .inr t) (hts : B.next (.inr t) = .inr s) :
    (.mk (h.seams b t).arc : ArcClass ((𝓡∂ 2).boundary Z.carrier)) =
      ArcClass.reverse (.mk (h.seams b s).arc) := by
  have h1 := mk_arc_collarStrip_eq_side B b (.inr s)
  have h2 := mk_arc_collarStrip_eq_side B b (.inr t)
  have h3 : (.mk (B.collarStrip b (.inr t)).arc : ArcClass ((𝓡∂ 2).boundary B.carrier)) =
      .mk (ArcClass.reversePath (B.collarStrip b (.inr s)).arc) := by
    have h4 := mk_eq_mk_iff_joinedIn.1 (h2.1.trans ((next_eq_iff.1 hts).trans h1.2.symm))
    have h5 := mk_eq_mk_iff_joinedIn.1 (h2.2.trans ((next_eq_iff.1 hst).symm.trans h1.1.symm))
    exact ArcClass.mk_eq_mk_of_components hB (by simpa [ArcClass.reversePath] using h4)
      (by simpa [ArcClass.reversePath] using h5)
  rw [h.seams_eq, h.seams_eq]
  exact congrArg (mapArcs (h.left.isEmbeddingFamily.isLocalDiffeomorph_apply b)) h3

/-- The seam at the end of a strip that begins at an end of the surface. -/
theorem mk_arc_seams_eq (hB : ∀ x : B.carrier, SimplyConnectedSpace (connectedComponent x))
    {o : Fin α.numOpen} {s : Fin γ.numOpen} (hos : B.next (.inl o) = .inr s)
    (hso : B.next (.inr s) = .inl o) :
    (.mk (h.seams b s).arc : ArcClass ((𝓡∂ 2).boundary Z.carrier)) =
      .mk (Z.collarStrip b (.inl o)).arc := by
  have h1 := mk_arc_collarStrip_eq_side B b (.inr s)
  have h2 := mk_arc_collarStrip_eq_side B b (.inl o)
  have h3 : (.mk (B.collarStrip b (.inr s)).arc : ArcClass ((𝓡∂ 2).boundary B.carrier)) =
      .mk (B.collarStrip b (.inl o)).arc := by
    refine ArcClass.mk_eq_mk_of_components hB ?_ ?_
    · exact mk_eq_mk_iff_joinedIn.1 (h1.1.trans ((next_eq_iff.1 hso).trans h2.1.symm))
    · exact mk_eq_mk_iff_joinedIn.1 (h1.2.trans ((next_eq_iff.1 hos).symm.trans h2.2.symm))
  have h4 : Z.collarStrip b (.inl o) = (B.collarStrip b (.inl o)).map
      (h.left.isEmbeddingFamily.isLocalDiffeomorph_apply b) (h.left.injective b) :=
    Strip.ext (funext fun z => h.incoming o b z)
  rw [h.seams_eq, h4]
  exact congrArg (mapArcs (h.left.isEmbeddingFamily.isLocalDiffeomorph_apply b)) h3

/-- The seams are oriented by the complex structure. -/
theorem preserves_seams {o : Manifold.Orientation (𝓡∂ 2) Z.carrier}
    (ho : IsComplexOrientation o (Z.J b)) (s : Fin γ.numOpen) :
    (planeOrientation.restrictOpens halfAnnulus).Preserves o (h.seams b s).toFun := by
  intro z
  have h1 := (D.isCollar_incoming s).map h.right.isEmbeddingFamily h.right.holomorphic
    (E' := ∅) (fun _ _ _ hz => hz.elim)
  have h2 := preservesAt_collar ho h1 z.2
  have h3 := h2.comp (planeOrientation.restrictOpens_preserves halfAnnulus z)
    ((isLocalDiffeomorphAt_collar h1 z.2).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_subtype_val halfAnnulus _).mdifferentiableAt (n := ∞) (by simp))
  have h4 : (fun b => j b ∘ D.incoming s b) b ∘ toHalfAnnulus ∘ Subtype.val =
      (h.seams b s).toFun := funext fun z =>
    congrArg (h.seams b s).toFun (Subtype.ext (coe_toHalfAnnulus z.2))
  exact h4 ▸ h3

end IsComposite

end SurfaceFamily

end StatementNotions.OpenModuli
