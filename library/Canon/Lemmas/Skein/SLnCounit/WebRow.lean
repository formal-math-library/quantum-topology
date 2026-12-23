/-
The rows of the values of webs of the half-plane.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.Skein.SLnCounit.WebValue
import Canon.Lemmas.Skein.SLnTriangle.EndRebracket

/-!
# The rows of webs

Stating a web by the indices of a word of its ends gives the entries of a morphism of coloured
strands, the value of a presenting reading; the empty web has the value one.

## Main results

* `Skein.SLnCounit.exists_isValue`: the rows are morphisms.
* `Skein.SLnCounit.webVal_empty`: the value of the empty web.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein SLnTriangle

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- A word is the list of its letters, with a comparison that keeps the states. -/
theorem exists_preserves_tensorList : ∀ w : Word Bool,
    ∃ e : (⟨w⟩ : VectorCat R n v) ≅
        tensorList (w.leaves.map fun x => (⟨.gen x⟩ : VectorCat R n v)),
      Preserves e.hom
  | .unit => ⟨Iso.refl _, Preserves.id _⟩
  | .gen _ => ⟨Iso.refl _, Preserves.id _⟩
  | .tensor l r => by
    obtain ⟨e, he⟩ := exists_preserves_tensorList l
    obtain ⟨e', he'⟩ := exists_preserves_tensorList r
    have h : tensorList (l.leaves.map (fun x => (⟨.gen x⟩ : VectorCat R n v)) ++
          r.leaves.map fun x => (⟨.gen x⟩ : VectorCat R n v)) =
        tensorList ((Word.tensor l r).leaves.map fun x => (⟨.gen x⟩ : VectorCat R n v)) := by
      rw [Word.leaves, List.map_append]
    exact ⟨tensorIso e e' ≪≫ tensorListAppend _ _ ≪≫ eqToIso h,
      (he.tensorHom he').comp ((Preserves.tensorListAppend _ _).comp (Preserves.eqToHom h))⟩

/-- A word has a strand for each letter. -/
theorem length_leaves_map {α : Type*} (f : α → Bool) :
    ∀ L : Word α, strandCount (L.map f) = L.leaves.length
  | .unit => rfl
  | .gen _ => rfl
  | .tensor l r => by
    rw [Word.leaves, List.length_append, ← length_leaves_map f l, ← length_leaves_map f r]
    rfl

/-- The letters of a mapped word. -/
theorem leaves_map {α β : Type*} (f : α → β) : ∀ L : Word α, (L.map f).leaves = L.leaves.map f
  | .unit => rfl
  | .gen _ => rfl
  | .tensor l r => by
    rw [Word.map, Word.leaves, Word.leaves, List.map_append, leaves_map f l, leaves_map f r]

/-- The end points with a state are those listed with it. -/
theorem mem_endStates {S : Type*} : ∀ (L : Word ((S × ℝ) × Bool))
    (j : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι) (p : S × ℝ) (k : Fin n),
    p ∈ endStates L j k ↔ (p, k) ∈ (L.leaves.map Prod.fst).zip (stateList v (L.map Prod.snd) j)
  | .unit, _, _, _ => by simp [endStates, Word.leaves]
  | .gen a, i, p, k => by
    show p = a.1 ∧ k = i ↔ (p, k) ∈ [(a.1, i)]
    exact Prod.mk.injEq p k a.1 i ▸ List.mem_singleton.symm
  | .tensor l r, j, p, k => by
    show p ∈ endStates l j.1 k ∪ endStates r j.2 k ↔
      (p, k) ∈ ((l.leaves ++ r.leaves).map Prod.fst).zip
        (stateList v (l.map Prod.snd) j.1 ++ stateList v (r.map Prod.snd) j.2)
    rw [List.map_append, List.zip_append (by
      rw [length_stateList, List.length_map, length_leaves_map]), List.mem_append, mem_union,
      mem_endStates l, mem_endStates r]

/-- The letters of a product of strands. -/
theorem leaves_tensorList : ∀ l : List Bool,
    (tensorList (l.map fun x => (⟨.gen x⟩ : VectorCat R n v))).word.leaves = l
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    show [x] ++ (tensorList ((y :: l).map fun x => (⟨.gen x⟩ : VectorCat R n v))).word.leaves = _
    rw [leaves_tensorList (y :: l)]
    rfl

variable [NeZero n] {N : Net n}

omit [NeZero n] in
/-- The end points on the top, from the first to the last. -/
theorem pointList_topBoundary : (topBoundary (R := R) v N).pointList =
    List.ofFn fun i => ((1 / 2, slot N.ends i), ((1 : ℝ), (0 : ℝ)), colour v, (N.freeEnd i).2) :=
  (Boundary.eq_pointList _
    (List.pairwise_ofFn.2 fun _ _ h => Or.inl (strictMono_slot _ h))
    fun a => by
      show a ∈ List.ofFn _ ↔ a ∈ range _
      rw [List.mem_ofFn', mem_range]).symm

omit [NeZero n] in
/-- The object of the top is the list of the letters of the end points: `true` at a tail. -/
theorem evalObj_topBoundary : (topBoundary (R := R) v N).evalObj =
    tensorList ((List.ofFn fun i => !(N.freeEnd i).2).map fun x =>
      (⟨.gen x⟩ : VectorCat R n v)) := by
  rw [Boundary.evalObj, pointList_topBoundary, List.map_ofFn, List.map_ofFn]
  refine congrArg tensorList (congrArg List.ofFn (funext fun i => ?_))
  simp only [Function.comp_apply, Boundary.ptObj, colour]
  cases (N.freeEnd i).2 <;> rfl

omit [NeZero n] in
/-- The ends on the wall are the free ends. -/
theorem Net.Fits.boundary_iff {e : Fin N.edges → ℝ → HalfPlaneTangent} (h : N.Fits e)
    (x : Fin N.edges × Bool) :
    (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔
      ∃ i, N.freeEnd i = x := by
  refine ⟨fun hb => ?_, ?_⟩
  · cases hx : N.attach x with
    | inl i => exact ⟨i, (N.attach_eq_inl x i).1 hx⟩
    | inr w => exact absurd hb ((mem_interior_halfPlane_iff _).1 (h.mem_interior x w hx))
  · rintro ⟨i, rfl⟩
    exact h.mem_boundary _ i ((N.attach_eq_inl _ _).2 rfl)

/-- **Stating a presented web by a word of its ends gives the entries of the value of the
reading.** -/
theorem exists_row {γ : Reading N} {σ : Fin N.ends → Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents σ W)
    {L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} (hL : IsEndWord W L) :
    (topBoundary (R := R) v N).evalObj.word.leaves = (L.map Prod.snd).leaves ∧
    ∃ f : (topBoundary (R := R) v N).evalObj ⟶ ⟨L.map Prod.snd⟩, Preserves f ∧
      ∀ j, (∃ W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n, W'.frames = W.frames ∧
          W'.vertices = W.vertices ∧ W'.states = endStates L j) ∧
        ∀ W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n, W'.frames = W.frames →
          W'.vertices = W.vertices → W'.states = endStates L j →
          webVal v W' = entry (readingVal v γ) [] (stateList (R := R) v (L.map Prod.snd) j) := by
  obtain ⟨c, e, s, hp, hf, hv, hs, hN, hr, hσ⟩ := h
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ _ // _})
  let ends : Fin N.ends → (EuclideanHalfSpace 2 × ℝ) × Bool := fun i =>
    ((endFrame e (N.freeEnd i)).proj, !(N.freeEnd i).2)
  have hL' : IsEndWord W (Word.ofList (List.ofFn ends)) := by
    refine ⟨?_, _, _, c, e, hp, hf, fun p d => ?_⟩
    · rw [Word.leaves_ofList]
      exact List.pairwise_ofFn.2 fun _ _ hij => hN.strictMono_height hij
    · rw [Word.leaves_ofList, List.mem_ofFn']
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
        exact ⟨(hN.boundary_iff _).2 ⟨i, rfl⟩, N.freeEnd i, rfl, rfl⟩
      · rintro ⟨hb, x, rfl, rfl⟩
        obtain ⟨i, rfl⟩ := (hN.boundary_iff x).1 hb
        exact ⟨i, rfl⟩
  have hlv : L.leaves = List.ofFn ends := (hL.leaves_eq hL').trans (Word.leaves_ofList _)
  obtain ⟨a, ha⟩ := exists_preserves_tensorList (R := R) (n := n) v (L.map Prod.snd)
  have hobj : (topBoundary (R := R) v N).evalObj =
      tensorList ((L.map Prod.snd).leaves.map fun x => (⟨.gen x⟩ : VectorCat R n v)) := by
    rw [evalObj_topBoundary, leaves_map, hlv, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨by rw [hobj, leaves_tensorList], eqToHom hobj ≫ a.inv, (Preserves.eqToHom _).comp ha.inv, fun j => ?_⟩
  have hlen : (stateList (R := R) v (L.map Prod.snd) j).length = N.ends := by
    rw [length_stateList, length_leaves_map, hlv, List.length_ofFn]
  let σ' : Fin N.ends → Fin n := fun i => (stateList (R := R) v (L.map Prod.snd) j)[(i : ℕ)]
  have hσ' : List.ofFn σ' = stateList (R := R) v (L.map Prod.snd) j :=
    List.ext_getElem (by simp [hlen]) fun k _ _ => by simp [σ']
  let s' : Fin N.edges → Bool → Fin n := fun k b =>
    match N.attach (k, b) with
    | .inl i => σ' i
    | .inr _ => 0
  have hs'f : ∀ i, s' (N.freeEnd i).1 (N.freeEnd i).2 = σ' i := fun i => by
    simp only [s', Prod.mk.eta, (N.attach_eq_inl (N.freeEnd i) i).2 rfl]
  have hst : endStates L j = webStates e s' := by
    funext k
    ext p
    rw [mem_endStates v, hlv, List.map_ofFn, ← hσ']
    have hzip : (List.ofFn (Prod.fst ∘ ends)).zip (List.ofFn σ') =
        List.ofFn fun i => ((endFrame e (N.freeEnd i)).proj, σ' i) :=
      List.ext_getElem (by simp) fun m _ _ => by simp [ends]
    rw [hzip, List.mem_ofFn']
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
      exact ⟨(hN.boundary_iff _).2 ⟨i, rfl⟩, N.freeEnd i, rfl, hs'f i⟩
    · rintro ⟨hb, x, rfl, hx⟩
      obtain ⟨i, rfl⟩ := (hN.boundary_iff x).1 hb
      exact ⟨i, Prod.ext rfl ((hs'f i).symm.trans hx)⟩
  refine ⟨⟨⟨W.frames, W.vertices, endStates L j, _, _, c, e, s', hp, hf, hv, hst⟩,
    rfl, rfl, rfl⟩, fun W' h₁ h₂ h₃ => ?_⟩
  have hpres : γ.Presents σ' W' :=
    ⟨c, e, s', hp, h₁.trans hf, h₂.trans hv, h₃.trans hst, hN, hr, fun i => (hs'f i).symm⟩
  rw [webVal_eq v hpres, hσ']

/-- **The rows of the value are morphisms.** -/
theorem exists_isValue {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R}
    (hε : ∀ W, ε (StatedSLnSkein.mk halfPlaneOrientation R v W) = webVal v W)
    (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    (L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)) (hL : IsEndWord W L) :
    ∃ G, IsValue ε W L G := by
  obtain ⟨N, γ, σ, -, h⟩ := exists_presents W
  obtain ⟨-, f, hf, hrow⟩ := exists_row v h hL
  refine ⟨eqToHom (Boundary.evalObj_empty (C := VectorCat R n v)).symm ≫ readingVal v γ ≫ f,
    fun W' j h₁ h₂ h₃ => ?_⟩
  rw [hε, (hrow j).2 W' h₁ h₂ h₃]
  refine Eq.trans ?_ (entry_stateList (X := (⟨.unit⟩ : VectorCat R n v))
    (Y := ⟨L.map Prod.snd⟩) _ PUnit.unit j)
  rw [(Preserves.eqToHom _).entry_comp_left, hf.entry_comp_right]
  rfl

/-- The net of the empty web. -/
def emptyNet : Net n where
  loops := 0
  edges := 0
  vertices := 0
  ends := 0
  attach x := x.1.elim0
  freeEnd i := i.elim0
  attach_eq_inl x := x.1.elim0
  kind c := c.elim0
  side_eq x := x.1.elim0
  card_legs c := c.elim0

/-- The drawing of the empty web. -/
def emptyDrawing : Drawing (emptyNet (n := n)) :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0⟩

omit [NeZero n] in
/-- The drawing of the empty web is good. -/
theorem isGood_emptyDrawing : (emptyDrawing (n := n)).IsGood where
  loop_contDiff i := i.elim0
  loopFraming_contDiff i := i.elim0
  edge_contDiff j := j.elim0
  edgeFraming_contDiff j := j.elim0
  placed :=
    { loop_periodic := fun i => i.elim0
      loopVel_periodic := fun i => i.elim0
      loopFraming_periodic := fun i => i.elim0
      joined := fun x => x.1.elim0
      end_level := fun i => i.elim0
      end_framing := fun i => i.elim0
      loop_below := fun i => i.elim0
      edge_below := fun j => j.elim0 }
  straight := ⟨1, one_pos, fun x => x.1.elim0⟩
  end_outward i := i.elim0
  embedded :=
    { loop_mem := fun i => i.elim0
      edge_mem := fun j => j.elim0
      loop_independent := fun i => i.elim0
      edge_independent := fun j => j.elim0
      loop_injective := fun i => i.elim0
      loop_edge := fun i => i.elim0
      edge_injective := fun j => j.elim0
      generic := fun x => x.1.elim0
      end_order := fun i => i.elim0 }

omit [NeZero n] in
/-- The empty web is presented by the empty reading. -/
theorem presents_empty : (emptyDrawing (n := n)).reading.Presents Fin.elim0 ∅ := by
  have hno : ∀ {α : Type} (F : Fin 0 → Set α), (⋃ i, F i) = ∅ := fun F =>
    iUnion_eq_empty.2 fun i => i.elim0
  refine ⟨fun i => i.elim0, fun j => j.elim0, fun j => j.elim0, ⟨fun i => i.elim0,
    fun j => j.elim0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, fun x => x.1.elim0,
    fun x => x.1.elim0, fun x => x.1.elim0⟩, ?_, ?_, ?_, ?_, ?_, fun i => i.elim0⟩
  · exact (eq_empty_iff_forall_notMem.2 fun x hx => by
      rcases hx with hx | hx <;> obtain ⟨i, -⟩ := mem_iUnion.1 hx <;> exact i.elim0).symm
  · exact (eq_empty_iff_forall_notMem.2 fun p hp => by
      obtain ⟨-, x, -⟩ := hp; exact x.1.elim0).symm
  · exact funext fun k => (eq_empty_iff_forall_notMem.2 fun p hp => by
      obtain ⟨-, x, -⟩ := hp; exact x.1.elim0).symm
  · exact ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun i => i.elim0⟩
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩

/-- **The empty web has the value one.** -/
theorem webVal_empty : webVal v (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) = (1 : R) := by
  let C : Choice (emptyNet (n := n)) := ⟨fun c => c.elim0, fun _ => 0⟩
  have hC : C.IsAdapted emptyDrawing :=
    ⟨fun c => c.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0,
      fun x => x.1.elim0⟩
  obtain ⟨δ, r, h⟩ := drawingVal_eq (R := R) v isGood_emptyDrawing hC
  obtain ⟨η, hfit, hval⟩ := h.exists
  obtain ⟨T, hT⟩ := hfit.exists_diagram v
  have hribbons : T.graph.ribbons = 0 := congrArg (fun S => S.graph.ribbons) hT
  have hlist : (∅ : Boundary (VectorCat R n v)).pointList.map Boundary.ptObj =
      (topBoundary (R := R) v (emptyNet (n := n))).pointList.map Boundary.ptObj := by
    rw [pointList_topBoundary]
    show (Boundary.empty : Boundary (VectorCat R n v)).pointList.map _ = _
    rw [Boundary.pointList_empty]
    rfl
  rw [webVal_eq v presents_empty, readingVal_eq_goodVal v isGood_emptyDrawing,
    ← drawingVal_eq_goodVal v isGood_emptyDrawing hC, ← hval, shapeVal_eq v hT]
  have hev := (isCentredEvaluation_presentedVal (VectorCat.isRibbon_twist v)).monotone
    Boundary.isCentred_empty (isCentred_topBoundary v _) T hlist
    (congrArg (fun S => S.graph.coupons) hT) fun ρ => (Fin.cast hribbons ρ).elim0
  rw [hev, (Preserves.eqToHom _).2]
  have h0 : strandCount ((∅ : Boundary (VectorCat R n v)).evalObj).word = 0 := by
    rw [show (∅ : Boundary (VectorCat R n v)) = Boundary.empty from rfl, Boundary.evalObj_empty]
    rfl
  exact if_pos ⟨h0.symm, (List.ofFn_zero).symm⟩

end Skein.SLnCounit

end
