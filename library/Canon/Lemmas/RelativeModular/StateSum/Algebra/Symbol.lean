/-
The symbol of a positively ordered tetrahedron with coloured edges.
-/
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Vectors
import Canon.Lemmas.RelativeModular.StateSum.SixJSystem
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Vectors
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance
import Canon.RelativeModular.Spherical.StateSum

/-!
# The symbol of an ordered tetrahedron

The graph of a tetrahedron with coloured edges has a vertex for each face and a colour on each
edge, that of the opposite edge. One vector for each face gives a symmetrised family of vectors
at its vertices, and the modified 6j-symbol is multilinear in the four vectors.

## Main results

* `RelativeModular.tetraSymbol`, `RelativeModular.tetraSymbol_eq_graphSymbol`.
* `RelativeModular.tetraSymbol_relabel`: invariance under the rotations.
* `RelativeModular.tetraSymbol_eq_tetraComp`: the symbol as a tetrahedral composite.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory StringDiagram

universe w₁ w v u

namespace RelativeModular

open PivotalCategoryB TensorCat TetrahedralLabelling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} {𝒞 : G → ObjectProperty C} {X : Set G}

attribute [local instance] leftDualPairing GenericEnd.pairing GenericEnd.pairing' edgePairing

/-- The labelled graph given by the colours of its edges. -/
def graphLabelling (g : Fin 4 → Fin 4 → GenericEnd k 𝒞 X)
    (hg : ∀ a b, a ≠ b → g b a = (g a b).flip) : TetrahedralLabelling C where
  edgeEnd a b _ := (g a b).1
  edgeEnd_symm a b h := congrArg Subtype.val (hg a b h)

/-- The colours of the graph: those of the opposite edges, each read in one direction. -/
def dualColours (e : Fin 4 → Fin 4 → GenericEnd k 𝒞 X) (a b : Fin 4) : GenericEnd k 𝒞 X :=
  let p := TuraevViro.oppositeEdge a b
  if p.1 ≤ p.2 then e p.1 p.2 else (e p.2 p.1).flip

omit [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The opposite edge of an edge read backwards is read backwards. -/
theorem oppositeEdge_swap (a b : Fin 4) :
    TuraevViro.oppositeEdge b a =
      ((TuraevViro.oppositeEdge a b).2, (TuraevViro.oppositeEdge a b).1) := by
  revert a b; decide

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- The colours of the graph are odd. -/
theorem dualColours_swap (e : Fin 4 → Fin 4 → GenericEnd k 𝒞 X) (a b : Fin 4) (h : a ≠ b) :
    dualColours e b a = (dualColours e a b).flip := by
  have hne : (TuraevViro.oppositeEdge a b).1 ≠ (TuraevViro.oppositeEdge a b).2 := by
    revert a b; decide
  simp only [dualColours, oppositeEdge_swap a b]
  obtain hlt | hlt := lt_or_gt_of_ne hne
  · simp [hlt.le, hlt.not_ge]
  · simp [hlt.le, hlt.not_ge, GenericEnd.flip_flip _]

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- For odd colours the graph has the colours of the opposite edges. -/
theorem dualColours_eq {e : Fin 4 → Fin 4 → GenericEnd k 𝒞 X}
    (he : ∀ a b, a ≠ b → e b a = (e a b).flip) :
    dualColours e = fun a b => e (TuraevViro.oppositeEdge a b).1 (TuraevViro.oppositeEdge a b).2 :=
  funext fun a => funext fun b => by
    simp only [dualColours]
    split_ifs with h
    · rfl
    · exact (he _ _ (lt_of_not_ge h).ne).symm

/-- The shift from the standard first vertex of a face to that of a vertex with a first edge. -/
def frameShift (τ : alternatingGroup (Fin 4)) : Fin 3 :=
  if τ.1 2 = faceFrame (τ.1 0) 0 then 0 else if τ.1 2 = faceFrame (τ.1 0) 1 then 1 else 2

variable (g : Fin 4 → Fin 4 → GenericEnd k 𝒞 X) (hg : ∀ a b, a ≠ b → g b a = (g a b).flip)

/-- The vector at a vertex of the graph with a first edge, of a family at all triangles. -/
def graphVector (τ : alternatingGroup (Fin 4)) :
    TriangleVectors k 𝒞 X →ₗ[k] (graphLabelling g hg).multiplicitySpace τ :=
  triangleProj (g (τ.1 0) (τ.1 1)) (g (τ.1 0) (τ.1 2)) (g (τ.1 0) (τ.1 3))

/-- The family of vectors given by one vector for each face. -/
noncomputable def graphFamily (v : Fin 4 → TriangleVectors k 𝒞 X) (τ : alternatingGroup (Fin 4)) :
    (graphLabelling g hg).multiplicitySpace τ :=
  graphVector g hg τ ((turnTriangles k 𝒞 X)^[frameShift τ] (v (τ.1 0)))

/-- The family of vectors is symmetrised. -/
theorem isSymmetrized_graphFamily (v : Fin 4 → TriangleVectors k 𝒞 X) :
    (graphLabelling g hg).IsSymmetrized (graphFamily g hg v) := by
  intro τ
  have hm : frameShift (τ * turn) = frameShift τ + 2 := by revert τ; decide +kernel
  have h : ∀ (m : Fin 3) (w : TriangleVectors k 𝒞 X), (turnTriangles k 𝒞 X)^[(m + 2 : Fin 3)] w =
      (turnTriangles k 𝒞 X).symm ((turnTriangles k 𝒞 X)^[m] w) := by
    intro m w
    rw [LinearEquiv.eq_symm_apply]
    fin_cases m <;> simp [Function.iterate_succ, Function.iterate_zero, turnTriangles_three]
  refine Eq.trans ?_ ((graphLabelling g hg).cyclicMap_eq τ _).symm
  refine Eq.trans ?_ (rotateFirst_eq_turnVector
    ((graphLabelling g hg).edgePairing_compatible _ _ _) _).symm
  change graphVector g hg (τ * turn)
      ((turnTriangles k 𝒞 X)^[frameShift (τ * turn)] (v (τ.1 0))) = _
  rw [hm, h]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- The colours of the graph are generic simples. -/
theorem graphLabelling_generic (a b : Fin 4) (h : a ≠ b) :
    IsGenericSimple k 𝒞 X ((graphLabelling g hg).edgeEnd a b h).1 :=
  (g a b).2

variable [AddCommGroup G] {d : C → k} (hC : IsAmbidextrousSpherical k 𝒞 X d)

/-- The symbol of a coloured graph as a multilinear map of one vector for each vertex. -/
noncomputable def graphSymbol : MultilinearMap k (fun _ : Fin 4 => TriangleVectors k 𝒞 X) k :=
  (hC.isPairwiseAmbidextrous.exists_multilinearMap_frame (graphLabelling g hg)
    (graphLabelling_generic g hg)).choose.compLinearMap
      fun a => (graphVector g hg (frame a)).comp
        ((turnTriangles k 𝒞 X).toLinearMap ^ (frameShift (frame a)).1)

/-- The symbol of a coloured graph is the modified 6j-symbol of its family of vectors. -/
theorem graphSymbol_eq (v : Fin 4 → TriangleVectors k 𝒞 X) :
    graphSymbol g hg hC v =
      (graphLabelling g hg).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (graphFamily g hg v) := by
  rw [graphSymbol, MultilinearMap.compLinearMap_apply,
    (hC.isPairwiseAmbidextrous.exists_multilinearMap_frame (graphLabelling g hg)
      (graphLabelling_generic g hg)).choose_spec]
  refine congrArg _ (funext fun a => ?_)
  have h0 : ∀ a, (frame a).1 0 = a := by decide
  simp only [LinearMap.comp_apply, Module.End.pow_apply, graphFamily, h0]
  rfl

/-- The symbol of a positively ordered tetrahedron with coloured edges. -/
noncomputable def tetraSymbol (e : Fin 4 → Fin 4 → GenericEnd k 𝒞 X) :
    MultilinearMap k (fun _ : Fin 4 => TriangleVectors k 𝒞 X) k :=
  graphSymbol (dualColours e) (dualColours_swap e) hC

omit hg in
/-- The symbol of a coloured graph sees only the colours of the edges between different
vertices. -/
theorem graphSymbol_congr {g' : Fin 4 → Fin 4 → GenericEnd k 𝒞 X}
    (hg : ∀ a b, a ≠ b → g b a = (g a b).flip) (hg' : ∀ a b, a ≠ b → g' b a = (g' a b).flip)
    (h : ∀ a b, a ≠ b → g a b = g' a b) : graphSymbol g hg hC = graphSymbol g' hg' hC := by
  refine MultilinearMap.ext fun v => ?_
  rw [graphSymbol_eq, graphSymbol_eq]
  have key : ∀ (L : TetrahedralLabelling C) (L' : TetrahedralLabelling C)
      (x : ∀ τ, L.multiplicitySpace τ) (x' : ∀ τ, L'.multiplicitySpace τ), L = L' → HEq x x' →
      L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x =
        L'.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x' := by
    rintro L _ x _ rfl ⟨⟩
    rfl
  have hL : graphLabelling g hg = graphLabelling g' hg' := by
    have key' : ∀ (L L' : TetrahedralLabelling C), L.edgeEnd = L'.edgeEnd → L = L' := by
      rintro ⟨f, _⟩ ⟨f', _⟩ rfl
      rfl
    exact key' _ _ (funext fun a => funext fun b => funext fun hab =>
        congrArg Subtype.val (h a b hab))
  refine key _ _ _ _ hL ?_
  refine Function.hfunext rfl fun τ τ' hτ => ?_
  obtain rfl := eq_of_heq hτ
  have aux : ∀ (w : TriangleVectors k 𝒞 X) {p q r p' q' r' : GenericEnd k 𝒞 X}, p = p' → q = q' →
      r = r' → HEq (w p q r) (w p' q' r') := by
    rintro w _ _ _ _ _ _ rfl rfl rfl
    exact HEq.rfl
  have hne : ∀ j, j ≠ 0 → τ.1 0 ≠ τ.1 j := fun j hj => τ.1.injective.ne hj.symm
  exact aux _ (h _ _ (hne 1 (by decide))) (h _ _ (hne 2 (by decide))) (h _ _ (hne 3 (by decide)))

omit g hg in
/-- The symbol sees only the colours of the edges between different vertices. -/
theorem tetraSymbol_congr (e e' : Fin 4 → Fin 4 → GenericEnd k 𝒞 X)
    (h : ∀ a b, a ≠ b → e a b = e' a b) : tetraSymbol hC e = tetraSymbol hC e' := by
  refine graphSymbol_congr (dualColours e) hC _ _ fun a b hab => ?_
  have hne : (TuraevViro.oppositeEdge a b).1 ≠ (TuraevViro.oppositeEdge a b).2 := by
    revert a b; decide
  simp only [dualColours]
  rw [h _ _ hne, h _ _ hne.symm]

omit g hg in
/-- The symbol of odd colours is the symbol of the graph. -/
theorem tetraSymbol_eq_graphSymbol {e : Fin 4 → Fin 4 → GenericEnd k 𝒞 X}
    (he : ∀ a b, a ≠ b → e b a = (e a b).flip) {g : Fin 4 → Fin 4 → GenericEnd k 𝒞 X}
    (hg : ∀ a b, a ≠ b → g b a = (g a b).flip)
    (h : ∀ a b, g a b = e (TuraevViro.oppositeEdge a b).1 (TuraevViro.oppositeEdge a b).2) :
    tetraSymbol hC e = graphSymbol g hg hC := by
  have hd : dualColours e = g :=
    (dualColours_eq he).trans (funext fun a => funext fun b => (h a b).symm)
  subst hd
  rfl

omit g hg in
/-- The rotations of the tetrahedron keep the symbol. -/
theorem tetraSymbol_relabel (e : Fin 4 → Fin 4 → GenericEnd k 𝒞 X)
    (he : ∀ a b, a ≠ b → e b a = (e a b).flip) (σ : Equiv.Perm (Fin 4)) (n : Fin 4 → Fin 3)
    (hn : ∀ a j, σ (faceFrame a j) = faceFrame (σ a) (j + n a))
    (v : Fin 4 → TriangleVectors k 𝒞 X) :
    (tetraSymbol hC fun a b => e (σ a) (σ b)) (fun a => (turnTriangles k 𝒞 X)^[n a] (v (σ a))) =
      tetraSymbol hC e v := by
  have hσ : Equiv.Perm.sign σ = 1 :=
    (by decide +kernel : ∀ σ : Equiv.Perm (Fin 4),
      (∀ a, ∃ m : Fin 3, ∀ j, σ (faceFrame a j) = faceFrame (σ a) (j + m)) →
        Equiv.Perm.sign σ = 1) σ fun a => ⟨n a, hn a⟩
  obtain ⟨σ, rfl⟩ : ∃ σ' : alternatingGroup (Fin 4), σ = σ'.1 :=
    ⟨⟨σ, Equiv.Perm.mem_alternatingGroup.2 hσ⟩, rfl⟩
  have hopp : ∀ (σ : alternatingGroup (Fin 4)) (a b : Fin 4),
      TuraevViro.oppositeEdge (σ.1 a) (σ.1 b) =
        (σ.1 (TuraevViro.oppositeEdge a b).1, σ.1 (TuraevViro.oppositeEdge a b).2) := by
    decide +kernel
  let g := fun a b => e (TuraevViro.oppositeEdge a b).1 (TuraevViro.oppositeEdge a b).2
  have hg : ∀ a b, a ≠ b → g b a = (g a b).flip := fun a b h => by
    simp only [g, oppositeEdge_swap a b]
    exact he _ _ ((by decide : ∀ a b : Fin 4, a ≠ b →
      (TuraevViro.oppositeEdge a b).1 ≠ (TuraevViro.oppositeEdge a b).2) a b h)
  rw [tetraSymbol_eq_graphSymbol hC he hg fun _ _ => rfl,
    tetraSymbol_eq_graphSymbol hC (fun a b h => he _ _ (σ.1.injective.ne h))
      (fun a b h => hg _ _ (σ.1.injective.ne h)) (fun a b => by simp only [g, hopp]),
    graphSymbol_eq, graphSymbol_eq]
  refine Eq.trans (congrArg _ (funext fun τ => ?_))
    (hC.isPairwiseAmbidextrous.isRelabelInvariant σ (graphLabelling g hg)
      (graphLabelling_generic g hg) _ (isSymmetrized_graphFamily g hg v))
  have h0 : (σ * τ).1 0 = σ.1 (τ.1 0) := rfl
  have hm : frameShift (σ * τ) = frameShift τ + n (τ.1 0) := by
    have hτ : ∀ τ : alternatingGroup (Fin 4), τ.1 2 = faceFrame (τ.1 0) (frameShift τ) := by
      decide +kernel
    have hinj : ∀ a : Fin 4, Function.Injective (faceFrame a) := by decide +kernel
    apply hinj ((σ * τ).1 0)
    rw [← hτ, show (σ * τ).1 2 = σ.1 (τ.1 2) from rfl, hτ τ, hn, h0]
  have hit : ∀ (a b : Fin 3) (w : TriangleVectors k 𝒞 X), (turnTriangles k 𝒞 X)^[(a + b : Fin 3)] w
      = (turnTriangles k 𝒞 X)^[a] ((turnTriangles k 𝒞 X)^[b] w) := by
    intro a b w
    fin_cases a <;> fin_cases b <;>
      simp [Function.iterate_succ, Function.iterate_zero, turnTriangles_three]
  dsimp only [graphFamily]
  rw [hm, hit]
  rfl

omit g hg in
/-- The symbol as the composite of four bent vectors, cut at the edge from `1` to `3`. -/
theorem tetraSymbol_eq_tetraComp {e : Fin 4 → Fin 4 → GenericEnd k 𝒞 X}
    (he : ∀ a b, a ≠ b → e b a = (e a b).flip) (v : Fin 4 → TriangleVectors k 𝒞 X) :
    tetraSymbol hC e v = d (e 1 3).obj * endScalar k (tetraComp
      (splitAt (e 2 3) (e 3 1) (e 1 2) (e 1 3) (he 3 1 (by decide)).symm
        (turnTriangles k 𝒞 X (v 0) _ _ _))
      (splitAt (e 0 3) (e 3 2) (e 2 0) (e 2 3) (he 3 2 (by decide)).symm (v 1 _ _ _))
      (mergeAt (e 2 0) (e 1 2) (e 0 2) (e 1 0) (e 2 1) (he 2 0 (by decide)).symm
        (he 1 2 (by decide)).symm (turnTriangles k 𝒞 X (v 3) _ _ _))
      (mergeAt (e 0 3) (e 1 0) (e 3 0) (e 1 3) (e 0 1) (he 0 3 (by decide)).symm
        (he 1 0 (by decide)).symm (v 2 _ _ _))) := by
  let g := fun a b => e (TuraevViro.oppositeEdge a b).1 (TuraevViro.oppositeEdge a b).2
  have hg : ∀ a b, a ≠ b → g b a = (g a b).flip := fun a b h => by
    simp only [g, oppositeEdge_swap a b]
    exact he _ _ ((by decide : ∀ a b : Fin 4, a ≠ b →
      (TuraevViro.oppositeEdge a b).1 ≠ (TuraevViro.oppositeEdge a b).2) a b h)
  rw [tetraSymbol_eq_graphSymbol hC he hg fun _ _ => rfl, graphSymbol_eq,
    ModifiedTrace.modifiedSixJ_eq_tetraEnd _
      (graphLabelling_generic g hg 2 0 (TetrahedralLabelling.vertex_ne rfl))]
  refine congrArg₂ (· * ·) ((g 2 0).dim_obj hC).symm (congrArg _ ?_)
  let L := graphLabelling g hg
  let φ₃ : 𝟙_ C ⟶ L.edgeObj 3 0 (vertex_ne rfl) ⊗
      (L.edgeObj 3 1 (vertex_ne rfl) ⊗ L.edgeObj 3 2 (vertex_ne rfl)) :=
    graphFamily g hg v (frame 3)
  have e₂ := mergeEquiv_eq_lowerLeft (k := k) (X := L.edgeObj 1 3 (vertex_ne rfl))
    (Z := L.edgeObj 0 3 (vertex_ne rfl)) (L.edgePairing_compatible 3 1 (vertex_ne rfl)) φ₃
  have e₃ : Pivotal.splitLast (L.edgeObj 0 3 (vertex_ne rfl)) (turnVector φ₃) =
      Pivotal.splitFirst (L.edgeObj 0 3 (vertex_ne rfl)) φ₃ :=
    (congrArg _ (rotateFirst_eq_turnVector (L.edgePairing_compatible 3 0 (vertex_ne rfl))
      φ₃).symm).trans (Pivotal.splitLast_rotateFirst _ _)
  rw [e₃] at e₂
  refine Eq.trans (b := tetraComp _ _ (mergeEquiv k (X := L.edgeObj 1 3 (vertex_ne rfl))
    (Z := L.edgeObj 0 3 (vertex_ne rfl)) φ₃) _) ?_ rfl
  rw [e₂]
  rfl

end RelativeModular
