/-
The contraction of a frame over a part of the singular graph.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.EdgeVectors
import Canon.Lemmas.FurtherTheory.ShadowFrames.FrameIndependence

/-!
# Contractions over parts of the singular graph

A part of the singular graph of a triangulated simple polyhedron is a set of points that contains
with one end of a singular edge the other one.  The contraction over a part uses the edges and the
vertices of the part alone.  It does not depend on the dual families at the edges nor on the frame,
and the whole contraction is the product of those of a part and of its complement.

## Main definitions

* `StatementNotions.ShadowCircles.IsPart`: the parts.
* `StatementNotions.ShadowCircles.partFactor`: the contraction over a part.

## Main results

* `StatementNotions.ShadowCircles.partFactor_eq_sum`: any dual families give the contraction.
* `StatementNotions.ShadowCircles.partFactor_eq_of_frames`: so does any frame.
* `StatementNotions.ShadowCircles.vertexEdgeFactor_eq_mul_prod`: the whole contraction as a product.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Set

noncomputable section

namespace StatementNotions.ShadowCircles

open Geometry Geometry.SimplicialComplex FurtherTheory.ShadowFrames

universe w v u

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A part of the singular graph: with one end of a singular edge it contains the other one. -/
def IsPart (T : SimplicialComplex ℝ E) (A : Set E) : Prop :=
  ∀ w x, T.IsSingularEdge w x → w ∈ A → x ∈ A

variable [DecidableEq E] {T : SimplicialComplex ℝ E}

/-- The edges of a part. -/
abbrev PartEdge (F : T.GermFrame) (A : Set E) : Type _ :=
  {e : FirstEnds F // e.1.1 ∈ A}

open Classical in
/-- Vectors at the edges of a part, and zero at the other edges. -/
def onPart {F : T.GermFrame} (A : Set E) {M : FirstEnds F → Type*} [∀ e, Zero (M e)]
    (u : ∀ e : PartEdge F A, M e) (e : FirstEnds F) : M e :=
  if h : e.1.1 ∈ A then u ⟨e, h⟩ else 0

variable {ι : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C]
  (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k) (ε : T.RegionOrientation) (F : T.GermFrame)
  (col : Finset E → ι) (A : Set E)

/-- The product of the values at the vertices of a part, for vectors at its edges. -/
def partValue (u : ∀ e : PartEdge F A, firstSpace V ε F col e)
    (u' : ∀ e : PartEdge F A, secondSpace V ε F col e) : k :=
  ∏ᶠ n : {n : Nodes T // nodePoint n ∈ A},
    nodeValue k θ V ε F col (germVectorOf k V r ε F col (onPart A u) (onPart A u')) n

/-- The contraction over a part: for each of its edges a basis of the space of the first germ and
the dual one are summed over. -/
def partFactor : k :=
  ∑ᶠ s : ∀ e : PartEdge F A, Module.Free.ChooseBasisIndex k (firstSpace V ε F col e),
    partValue k θ V r ε F col A (fun e => Module.Free.chooseBasis k _ (s e))
      fun e => dualGermVector k θ V (Module.Free.chooseBasis k (firstSpace V ε F col e)) (s e)

variable {k θ V r ε F col A}

/-- At the edges of the part the vectors are the given ones. -/
theorem onPart_of_mem {M : FirstEnds F → Type*} [∀ e, Zero (M e)] (u : ∀ e : PartEdge F A, M e)
    (e : PartEdge F A) : onPart A u e.1 = u e :=
  dif_pos e.2

section Linear

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

/-- The product over vertices that include one end of a singular edge is linear in the vector at
the germ of the edge there. -/
theorem isLinearMap_prod_nodeValue_finset (hval : ∀ w x, T.IsSingularEdge w x →
      (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    {M : Type*} [AddCommGroup M] [Module k M] {w₀ x₀ : E} (hx : T.IsSingularEdge w₀ x₀)
    {s : Finset (Nodes T)} (hs : ∀ n, nodePoint n = w₀ → n ∈ s)
    (vec : M → ∀ w x, germSpace V ε F col w x) (hlin : IsLinearMap k fun m => vec m w₀ x₀)
    (hconst : ∀ w x, (w, x) ≠ (w₀, x₀) → ∀ m m', vec m w x = vec m' w x) :
    IsLinearMap k fun m => ∏ n ∈ s, nodeValue k θ V ε F col (vec m) n := by
  classical
  obtain ⟨n₀, rfl⟩ := exists_node hval hx
  have e : ∀ m, ∏ n ∈ s, nodeValue k θ V ε F col (vec m) n =
      nodeValue k θ V ε F col (vec m) n₀ *
        ∏ n ∈ s.erase n₀, nodeValue k θ V ε F col (vec 0) n := by
    intro m
    rw [← Finset.mul_prod_erase _ _ (hs n₀ rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun n hn => nodeValue_congr n fun x => ?_)
    exact hconst _ x (fun h => (Finset.ne_of_mem_erase hn) (nodePoint_injective
      (congrArg Prod.fst h))) m 0
  have l := isLinearMap_nodeValue (θ := θ) n₀ hx vec hlin
    fun x hx => hconst _ x fun h => hx (congrArg Prod.snd h)
  simp only [e]
  exact ⟨fun a b => by rw [l.map_add, add_mul],
    fun a b => by rw [l.map_smul, smul_mul_assoc]⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
open Classical in
/-- The product over the vertices of a part, listed. -/
theorem partValue_eq_prod [Fintype (Nodes T)] (u : ∀ e : PartEdge F A, firstSpace V ε F col e)
    (u' : ∀ e : PartEdge F A, secondSpace V ε F col e) :
    partValue k θ V r ε F col A u u' =
      ∏ n with nodePoint n ∈ A,
        nodeValue k θ V ε F col (germVectorOf k V r ε F col (onPart A u) (onPart A u')) n := by
  rw [partValue, finprod_eq_prod_of_fintype]
  exact (Finset.prod_subtype _ (by simp) fun n => nodeValue k θ V ε F col
    (germVectorOf k V r ε F col (onPart A u) (onPart A u')) n).symm

/-- **The contraction over a part for any dual families at its edges.** -/
theorem partFactor_eq_sum (hA : IsPart T A) [Fintype (PartEdge F A)] [Finite (Nodes T)]
    (hval : ∀ w x, T.IsSingularEdge w x →
      (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    {κ : PartEdge F A → Type*} [∀ e, Fintype (κ e)]
    (b : ∀ e, κ e → firstSpace V ε F col e.1) (b' : ∀ e, κ e → secondSpace V ε F col e.1)
    (hb : ∀ e, IsDualPair (edgeForm k θ V ε F col e.1) (b e) (b' e)) :
    partFactor k θ V r ε F col A =
      ∑ p : ∀ e, κ e, partValue k θ V r ε F col A (fun e => b e (p e)) fun e => b' e (p e) := by
  classical
  have := Fintype.ofFinite (Nodes T)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  let val := partValue k θ V r ε F col A
  let vec := fun (u : ∀ e : PartEdge F A, firstSpace V ε F col e.1)
      (u' : ∀ e : PartEdge F A, secondSpace V ε F col e.1) =>
    germVectorOf k V r ε F col (onPart A u) (onPart A u')
  have h₁ : ∀ [DecidableEq (PartEdge F A)] u' (e : PartEdge F A)
      (u : ∀ e : PartEdge F A, firstSpace V ε F col e.1),
      IsLinearMap k fun m => val (Function.update u e m) u' := by
    intro _ u' e u
    have ev : ∀ m, vec (Function.update u e m) u' e.1.1.1 e.1.1.2 = m := fun m => by
      simp only [vec, germVectorOf_first, onPart_of_mem]
      exact Function.update_self ..
    simp only [val, partValue_eq_prod]
    refine isLinearMap_prod_nodeValue_finset hval e.1.2.1 (fun n hn => by simpa [hn] using e.2) _
      ⟨fun a b => (ev _).trans (congrArg₂ (· + ·) (ev a).symm (ev b).symm),
        fun a b => (ev _).trans (congrArg (a • ·) (ev b).symm)⟩ fun w x hne m m' => ?_
    simp only [germVectorOf, onPart]
    split_ifs with h hw h' hx <;> try rfl
    rw [Function.update_of_ne, Function.update_of_ne] <;>
      exact fun he => hne (congrArg (fun e : PartEdge F A => e.1.1) he)
  have h₂ : ∀ [DecidableEq (PartEdge F A)] u (e : PartEdge F A)
      (u' : ∀ e : PartEdge F A, secondSpace V ε F col e.1),
      IsLinearMap k fun m => val u (Function.update u' e m) := by
    intro _ u e u'
    have hs := isSingularEdge_symm e.1.2.1
    let L := relistLinear V k r (germLeg ε col e.1.1.2 e.1.1.1)
      ![F.side e.1.1.1 e.1.1.2 2, F.side e.1.1.1 e.1.1.2 1, F.side e.1.1.1 e.1.1.2 0]
      (F.side e.1.1.2 e.1.1.1)
      (x := negLeg (germLeg ε col e.1.1.1 e.1.1.2 (F.side e.1.1.1 e.1.1.2 2)))
      (y := negLeg (germLeg ε col e.1.1.1 e.1.1.2 (F.side e.1.1.1 e.1.1.2 1)))
      (z := negLeg (germLeg ε col e.1.1.1 e.1.1.2 (F.side e.1.1.1 e.1.1.2 0)))
    have ev : ∀ m, vec u (Function.update u' e m) e.1.1.2 e.1.1.1 = L m := fun m => by
      simp only [vec, germVectorOf_second, onPart_of_mem]
      rw [Function.update_self]
      simp only [L, relistLinear, LinearMap.coe_comp, Function.comp_apply, IsLinearMap.mk'_apply]
    simp only [val, partValue_eq_prod]
    refine isLinearMap_prod_nodeValue_finset hval hs
      (fun n hn => by simpa [hn] using hA _ _ e.1.2.1 e.2) _
      ⟨fun a b => (ev _).trans ((map_add L a b).trans (congrArg₂ (· + ·) (ev a).symm (ev b).symm)),
        fun a b => (ev _).trans ((map_smul L a b).trans (congrArg (a • ·) (ev b).symm))⟩
      fun w x hne m m' => ?_
    simp only [germVectorOf, onPart]
    split_ifs with h hw h' hx <;> try rfl
    rw [Function.update_of_ne, Function.update_of_ne] <;>
      exact fun he => hne (Prod.ext (congrArg (fun e : PartEdge F A => e.1.1.2) he)
        (congrArg (fun e : PartEdge F A => e.1.1.1) he))
  let G : (∀ e : PartEdge F A, firstSpace V ε F col e.1) →
      MultilinearMap k (fun e : PartEdge F A => secondSpace V ε F col e.1) k := fun u =>
    { toFun := fun u' => val u u'
      map_update_add' := fun u' e a b => (h₂ u e u').map_add a b
      map_update_smul' := fun u' e a b => (h₂ u e u').map_smul a b }
  let M : MultilinearMap k (fun e : PartEdge F A => firstSpace V ε F col e.1)
      (MultilinearMap k (fun e : PartEdge F A => secondSpace V ε F col e.1) k) :=
    { toFun := G
      map_update_add' := fun u e a b => MultilinearMap.ext fun u' => by
        simpa [G] using (h₁ u' e u).map_add a b
      map_update_smul' := fun u e a b => MultilinearMap.ext fun u' => by
        simpa [G] using (h₁ u' e u).map_smul a b }
  choose c' hc' hdual using fun e : PartEdge F A =>
    exists_dual_multiplicityPairing V k θ
      (Module.Free.chooseBasis k (firstSpace V ε F col e.1))
  refine Eq.trans ?_ (sum_dualPair_eq (fun e : PartEdge F A => edgeForm k θ V ε F col e.1) M _ _
    b b' hc' hb)
  rw [partFactor, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  change _ = partValue k θ V r ε F col A _ _
  congr 1
  exact funext fun e => dualGermVector_eq V k θ _ _ (hdual e _)

end Linear

/-- The value at a vertex of a part sees the vectors at the edges of the part alone. -/
theorem nodeValue_onPart (hA : IsPart T A) {u v : ∀ e : FirstEnds F, firstSpace V ε F col e}
    {u' v' : ∀ e : FirstEnds F, secondSpace V ε F col e}
    (h : ∀ e : FirstEnds F, e.1.1 ∈ A → u e = v e) (h' : ∀ e : FirstEnds F, e.1.1 ∈ A → u' e = v' e)
    {n : Nodes T} (hn : nodePoint n ∈ A) :
    nodeValue k θ V ε F col (germVectorOf k V r ε F col u u') n =
      nodeValue k θ V ε F col (germVectorOf k V r ε F col v v') n := by
  refine nodeValue_congr n fun x => ?_
  simp only [germVectorOf]
  split_ifs with h₁ h₂
  · exact h _ hn
  · rw [h' ⟨(x, nodePoint n), h₂⟩ (hA _ _ (isSingularEdge_symm h₂.1) hn)]
  · rfl

section Frames

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] (hθ : IsRibbon θ)
  (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)

/-- The first end of an edge lies in a part for one frame as for the other. -/
theorem frameEdge_mem_iff (hA : IsPart T A) (F G : T.GermFrame) (e : FirstEnds G) :
    (frameEdge F G e).1.1 ∈ A ↔ e.1.1 ∈ A := by
  unfold frameEdge
  split_ifs
  · rfl
  · exact ⟨hA _ _ (isSingularEdge_symm e.2.1), hA _ _ e.2.1⟩

include hθ h hr in
/-- **The contraction over a part is the same for all frames.** -/
theorem partFactor_eq_of_frames (hA : IsPart T A) (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (F G : T.GermFrame) :
    partFactor k θ V r ε G col A = partFactor k θ V r ε F col A := by
  classical
  have := finite_nodes hT
  have := finite_firstEnds hT F
  have := finite_firstEnds hT G
  let _ := Fintype.ofFinite (Nodes T)
  let _ := Fintype.ofFinite (PartEdge F A)
  let _ := Fintype.ofFinite (PartEdge G A)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  choose b' hb hdual using fun e : PartEdge F A =>
    exists_dual_multiplicityPairing V k θ
      (Module.Free.chooseBasis k (firstSpace V ε F col e.1))
  let b := fun e : PartEdge F A => Module.Free.chooseBasis k (firstSpace V ε F col e.1)
  let φ : PartEdge G A ≃ PartEdge F A :=
    (Equiv.ofBijective _ (frameEdge_bijective F G)).subtypeEquiv fun e =>
      (frameEdge_mem_iff hA F G e).symm
  have hφ : ∀ e, (φ e).1 = frameEdge F G e.1 := fun e => rfl
  rw [partFactor_eq_sum hA hval
      (fun e i => reframeFirst (k := k) (r := r) F G e.1 (φ e).1 (b (φ e) i) (b' (φ e) i))
      (fun e i => reframeSecond (k := k) (r := r) F G e.1 (φ e).1 (b (φ e) i) (b' (φ e) i))
      (fun e => isDualPair_reframe F G hθ h hr e.1 (φ e).1 rfl (hb (φ e))),
    partFactor_eq_sum hA hval (fun e => b e) b' fun e => hb e]
  refine Fintype.sum_equiv (Equiv.piCongrLeft
    (fun e : PartEdge F A => Module.Free.ChooseBasisIndex k (firstSpace V ε F col e.1)) φ) _ _
      fun p => ?_
  set s := Equiv.piCongrLeft
    (fun e : PartEdge F A => Module.Free.ChooseBasisIndex k (firstSpace V ε F col e.1)) φ p
    with hs'
  have hp : p = fun e => s (φ e) :=
    funext fun e => (Equiv.piCongrLeft_apply_apply
      (fun e : PartEdge F A => Module.Free.ChooseBasisIndex k (firstSpace V ε F col e.1)) φ p
      e).symm
  simp only [partValue_eq_prod]
  refine Finset.prod_congr rfl fun n hn => ?_
  have hn' : nodePoint n ∈ A := (Finset.mem_filter.1 hn).2
  refine Eq.trans ?_ (nodeValue_frameTransfer (F := F) (G := G) hθ h hr hcol _ n)
  refine Eq.trans ?_ (nodeValue_congr n fun y => germVectorOf_reframe F G hθ h hr
    (onPart A fun e => b e (s e)) (onPart A fun e => b' e (s e)) (fun e => rfl) _ y)
  refine nodeValue_onPart hA (fun e he => ?_) (fun e he => ?_) hn'
  · rw [onPart_of_mem _ ⟨e, he⟩, ← hφ ⟨e, he⟩, onPart_of_mem, onPart_of_mem, hp]
  · rw [onPart_of_mem _ ⟨e, he⟩, ← hφ ⟨e, he⟩, onPart_of_mem, onPart_of_mem, hp]

end Frames

/-- **The contraction over a union of two disjoint parts** is the product of their contractions. -/
theorem partFactor_union [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] {A B : Set E}
    (hA : IsPart T A) (hB : IsPart T B) (hAB : Disjoint A B) (hT : T.faces.Finite) :
    partFactor k θ V r ε F col (A ∪ B) =
      partFactor k θ V r ε F col A * partFactor k θ V r ε F col B := by
  classical
  have := finite_nodes hT
  have := finite_firstEnds hT F
  let _ := Fintype.ofFinite (Nodes T)
  let _ := Fintype.ofFinite (PartEdge F A)
  let _ := Fintype.ofFinite (PartEdge F B)
  let _ := Fintype.ofFinite (PartEdge F (A ∪ B))
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  simp only [partFactor, finsum_eq_sum_of_fintype]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have hB' : ∀ e : PartEdge F (A ∪ B), e.1.1.1 ∉ A → e.1.1.1 ∈ B := fun e => e.2.resolve_left
  let e : (∀ e : PartEdge F (A ∪ B), Module.Free.ChooseBasisIndex k (firstSpace V ε F col e.1)) ≃
      (∀ e : PartEdge F A, Module.Free.ChooseBasisIndex k (firstSpace V ε F col e.1)) ×
        (∀ e : PartEdge F B, Module.Free.ChooseBasisIndex k (firstSpace V ε F col e.1)) :=
    { toFun := fun s => (fun e => s ⟨e.1, .inl e.2⟩, fun e => s ⟨e.1, .inr e.2⟩)
      invFun := fun p e => if h : e.1.1.1 ∈ A then p.1 ⟨e.1, h⟩ else p.2 ⟨e.1, hB' e h⟩
      left_inv := fun s => by
        funext e
        dsimp only
        split_ifs <;> rfl
      right_inv := fun p => by
        refine Prod.ext (funext fun e => dif_pos e.2) (funext fun e => dif_neg fun h => ?_)
        exact hAB.ne_of_mem h e.2 rfl }
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp only [partValue_eq_prod, Set.mem_union]
  rw [Finset.filter_or, Finset.prod_union (Finset.disjoint_filter.2 fun n _ h h' =>
    hAB.ne_of_mem h h' rfl)]
  congr 1 <;> refine Finset.prod_congr rfl fun n hn => ?_
  · refine nodeValue_onPart hA (fun e he => ?_) (fun e he => ?_) (Finset.mem_filter.1 hn).2
    · rw [onPart_of_mem _ ⟨e, .inl he⟩, onPart_of_mem _ ⟨e, he⟩]
      rfl
    · rw [onPart_of_mem _ ⟨e, .inl he⟩, onPart_of_mem _ ⟨e, he⟩]
      rfl
  · refine nodeValue_onPart hB (fun e he => ?_) (fun e he => ?_) (Finset.mem_filter.1 hn).2
    · rw [onPart_of_mem _ ⟨e, .inr he⟩, onPart_of_mem _ ⟨e, he⟩]
      rfl
    · rw [onPart_of_mem _ ⟨e, .inr he⟩, onPart_of_mem _ ⟨e, he⟩]
      rfl

/-- The contraction over the whole singular graph is the vertex-and-edge factor. -/
theorem partFactor_univ [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4) :
    partFactor k θ V r ε F col univ = vertexEdgeFactor k θ V r ε F col := by
  classical
  have := finite_nodes hT
  have := finite_firstEnds hT F
  let _ := Fintype.ofFinite (Nodes T)
  let _ := Fintype.ofFinite (FirstEnds F)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  choose b' hb hdual using fun e : FirstEnds F =>
    exists_dual_multiplicityPairing V k θ (Module.Free.chooseBasis k (firstSpace V ε F col e))
  rw [vertexEdgeFactor_eq_sum hval _ b' hb, partFactor_eq_sum (fun _ _ _ _ => mem_univ _) hval _
    (fun e => b' e.1) fun e => hb e.1]
  let e : (∀ e : PartEdge F univ, Module.Free.ChooseBasisIndex k (firstSpace V ε F col e.1)) ≃
      ∀ e : FirstEnds F, Module.Free.ChooseBasisIndex k (firstSpace V ε F col e) :=
    { toFun := fun s e => s ⟨e, mem_univ _⟩
      invFun := fun s e => s e.1
      left_inv := fun s => rfl
      right_inv := fun s => rfl }
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp only [partValue_eq_prod, mem_univ, Finset.filter_true]
  refine Finset.prod_congr rfl fun n _ => ?_
  refine nodeValue_onPart (A := univ) (fun _ _ _ _ => mem_univ _) (fun e he => ?_) (fun e he => ?_)
    (mem_univ _)
  · rw [onPart_of_mem _ ⟨e, he⟩]
    rfl
  · rw [onPart_of_mem _ ⟨e, he⟩]
    rfl

/-- Over the empty part there is nothing to contract. -/
theorem partFactor_empty : partFactor k θ V r ε F col ∅ = 1 := by
  have : IsEmpty (PartEdge F (∅ : Set E)) := ⟨fun e => e.2⟩
  have : IsEmpty {n : Nodes T // nodePoint n ∈ (∅ : Set E)} := ⟨fun n => n.2⟩
  rw [partFactor, finsum_unique, partValue, finprod_of_isEmpty]

omit [DecidableEq E] in
/-- The complement of a part is a part. -/
theorem IsPart.compl (hA : IsPart T A) : IsPart T Aᶜ :=
  fun w x h hw hx => hw (hA x w (isSingularEdge_symm h) hx)

omit [DecidableEq E] in
/-- A union of parts is a part. -/
theorem IsPart.biUnion {κ : Type*} {B : κ → Set E} (hB : ∀ i, IsPart T (B i)) (s : Set κ) :
    IsPart T (⋃ i ∈ s, B i) := fun w x h hw => by
  obtain ⟨i, hi, hw⟩ := mem_iUnion₂.1 hw
  exact mem_biUnion hi (hB i w x h hw)

section Product

variable [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The contraction over a finite union of disjoint parts. -/
theorem partFactor_biUnion {κ : Type*} {B : κ → Set E} (hB : ∀ i, IsPart T (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) (hT : T.faces.Finite) (s : Finset κ) :
    partFactor k θ V r ε F col (⋃ i ∈ (s : Set κ), B i) =
      ∏ i ∈ s, partFactor k θ V r ε F col (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using partFactor_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, ← partFactor_union (hB a) (IsPart.biUnion hB _) ?_ hT,
      Finset.coe_insert, biUnion_insert]
    exact disjoint_iUnion₂_right.2 fun i hi => hd fun e => ha (e ▸ hi)

/-- **The contraction splits**: it is the product of the contractions over finitely many disjoint
parts and of that over the rest. -/
theorem vertexEdgeFactor_eq_mul_prod {κ : Type*} {B : κ → Set E} (hB : ∀ i, IsPart T (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (s : Finset κ) :
    vertexEdgeFactor k θ V r ε F col = partFactor k θ V r ε F col (⋃ i ∈ (s : Set κ), B i)ᶜ *
      ∏ i ∈ s, partFactor k θ V r ε F col (B i) := by
  have h := IsPart.biUnion hB (s : Set κ)
  rw [← partFactor_biUnion hB hd hT, ← partFactor_union h.compl h disjoint_compl_left hT,
    compl_union_self, partFactor_univ hT hval]

end Product

end StatementNotions.ShadowCircles

end
