/-
The vector of a labelled triangulated cobordism as a linear map.
-/
import Canon.Lemmas.PiTensorProduct.SplitHom
import Canon.Lemmas.TuraevViro.Extended.Composition.StateBasis
import Canon.Lemmas.TuraevViro.Simplicial.CellValue
import Canon.Lemmas.TuraevViro.Simplicial.EndCorners

/-!
# The vector of a labelled triangulated cobordism as a linear map

A triangulated cobordism between two triangulated surfaces is a combinatorial 3-manifold, with the
tetrahedra as 3-cells.  For labels on the edges it has a vector in the product of the state spaces
of the triangles on the boundary, which is read as a linear map from the first surface to the
second.  In the bases of the triangles this map is a sum over the states, with the products of the
partition functions of the tetrahedra as coefficients.

## Main definitions

* `TuraevViro.DiscClosure.stateBasis`: the vectors of the states of a triangle, as a basis.
* `TuraevViro.RelativeComplex.boundaryHom`: a vector of the boundary, read as a linear map.

## Main results

* `TuraevViro.RelativeComplex.sum_states_eq_boundaryHom`: the sum over the states.
* `TuraevViro.RelativeComplex.labelledMap_eq_boundaryHom`: the map of a labelled cobordism.
-/

universe w v u

noncomputable section

open scoped TensorProduct

namespace PiTensorProduct

open Module

variable {k : Type*} [Field k] {ι₁ ι₂ ι : Type*} [Fintype ι₁] [Fintype ι₂] [Finite ι]
  (e : ι₁ ⊕ ι₂ ≃ ι) {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {W : ι₁ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {U : ι₂ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  (A : ∀ f, V (e (.inl f)) →ₗ[k] Dual k (W f)) (B : ∀ f, V (e (.inr f)) →ₗ[k] U f)

/-- The coordinates of the map that a tensor gives are its pairings. -/
theorem repr_splitHom {κ : ι₂ → Type*} [∀ f, Finite (κ f)] (b : ∀ f, Basis (κ f) k (U f))
    (x : ∀ f, W f) (p : ∀ f, κ f) (ψ : ∀ i, Dual k (V i))
    (h₁ : ∀ f u, ψ (e (.inl f)) u = A f u (x f))
    (h₂ : ∀ f u, ψ (e (.inr f)) u = (b f).repr (B f u) (p f)) (z : ⨂[k] i, V i) :
    (Basis.piTensorProduct b).repr (splitHom e A B z (tprod k x)) p =
      dualDistrib (tprod k ψ) z := by
  have := Fintype.ofFinite ι
  refine LinearMap.congr_fun (f := Finsupp.lapply p ∘ₗ (Basis.piTensorProduct b).repr.toLinearMap ∘ₗ
    LinearMap.applyₗ (tprod k x) ∘ₗ splitHom e A B) (PiTensorProduct.ext
      (MultilinearMap.ext fun u => ?_)) z
  change (Basis.piTensorProduct b).repr (splitHom e A B (tprod k u) (tprod k x)) p =
    dualDistrib (tprod k ψ) (tprod k u)
  rw [splitHom_tprod, map_smul, Finsupp.smul_apply, Basis.piTensorProduct_repr_tprod_apply,
    dualDistrib_apply, ← e.prod_comp, Fintype.prod_sum_type, smul_eq_mul]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun f _ => (h₁ f _).symm)
    (Finset.prod_congr rfl fun f _ => (h₂ f _).symm)

end PiTensorProduct

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet StateSum
open PreAbstractSimplicialComplex

namespace DiscClosure

variable {C : Type u} {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) (X : K.OrdEdge → C)

open Classical in
/-- The letters of a triangle of a surface. -/
theorem faceLetters_triangle (t : K.OrdTriangle) :
    faceLetters S.toMap S.orientation X S.base.1 (.inl t) =
      if ![t.1.1, t.1.2.1, t.1.2.2] ∈ P then
        [(false, X t.edge2), (false, X t.edge0), (true, X t.edge1)]
      else [(true, X t.edge0), (true, X t.edge2), (false, X t.edge1)] := by
  have hxy : t.1.1 < t.1.2.1 := t.2.1
  have hyz : t.1.2.1 < t.1.2.2 := t.2.2.1
  have hxz : t.1.1 < t.1.2.2 := hxy.trans hyz
  have e : ∀ b i, (t.side b i).edge = if b then ![t.edge2, t.edge0, t.edge1] i
      else ![t.edge0, t.edge2, t.edge1] i := by
    rintro (_ | _) i <;> fin_cases i
    exacts [dif_neg (not_lt.2 hyz.le), dif_neg (not_lt.2 hxy.le), dif_pos hxz, dif_pos hxy,
      dif_pos hyz, dif_neg (not_lt.2 hxz.le)]
  rw [faceLetters, S.walk_triangle t]
  split_ifs with h
  · simp only [h, decide_true, List.map_cons, List.map_nil, toMap, orientation, e]
    simp [OrdTriangle.side, Dart.swap, hxz, not_lt.2 hxy.le, not_lt.2 hyz.le]
  · simp only [h, decide_false, List.map_cons, List.map_nil, toMap, orientation, e]
    simp [OrdTriangle.side, hxy, hyz, Dart.swap, not_lt.2 hxz.le]

variable (k : Type w) [Field k] [IsAlgClosed k] [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (l : K.OrdEdge → SimpleClass C) (t : K.OrdTriangle)

/-- The vectors of the states of a triangle, as a basis. -/
def stateBasis : Module.Basis (State k l t) k
    (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (.inl t)) :=
  .ofEquivFun (LinearEquiv.ofBijective _
    (S.bijective_linearCombination_triangleStateVector k l t)).symm

/-- The elements of the basis. -/
theorem stateBasis_apply (a) : S.stateBasis k l t a = S.triangleStateVector k l t a := by
  classical
  simp [stateBasis, Fintype.linearCombination_apply_single]

/-- The coordinates in the basis. -/
theorem stateBasis_repr (x a) :
    (S.stateBasis k l t).repr x a = S.triangleCoordinates k l t x a := by
  rw [triangleCoordinates, inverseOrZero,
    dif_pos (S.bijective_linearCombination_triangleStateVector k l t)]
  rfl

/-- The coordinates of the vector of a state. -/
theorem repr_triangleStateVector (a c) :
    (S.stateBasis k l t).repr (S.triangleStateVector k l t a) c = if a = c then 1 else 0 := by
  rw [← stateBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The coordinates of the elements of the basis. -/
theorem triangleCoordinates_stateBasis (a c) :
    S.triangleCoordinates k l t (S.stateBasis k l t a) c = if a = c then 1 else 0 := by
  rw [← stateBasis_repr, Module.Basis.repr_self, Finsupp.single_apply]

variable {t}

/-- The vector of a state of a positively ordered triangle. -/
theorem heq_triangleStateVector_of_mem (h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P) (a : State k l t) :
    HEq (S.triangleStateVector k l t a) (turnIncoming k _ _ _ (modelDualBasis k
      (label k (l t.edge0)) (label k (l t.edge1)) (label k (l t.edge2)) a)) := by
  rw [triangleStateVector, dif_pos h]
  exact comp_eqToHom_heq _ _

/-- The vector of a state of a negatively ordered triangle. -/
theorem heq_triangleStateVector_of_notMem (h : ![t.1.1, t.1.2.1, t.1.2.2] ∉ P) (a : State k l t) :
    HEq (S.triangleStateVector k l t a) (turnOutgoing k _ _ _ (modelBasis k
      (label k (l t.edge0)) (label k (l t.edge1)) (label k (l t.edge2)) a)) := by
  rw [triangleStateVector, dif_neg h]
  exact comp_eqToHom_heq _ _

end DiscClosure

namespace RelativeComplex

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q) (hL : ∀ v, ((cellGluing W.isOrientation).IsBoundaryVertex v →
    (cellGluing W.isOrientation).twiceLinkEulerChar v = 2) ∧
    (¬ (cellGluing W.isOrientation).IsBoundaryVertex v →
    (cellGluing W.isOrientation).twiceLinkEulerChar v = 4))

section Letters

variable {C : Type u} (X : L.OrdEdge → C)

/-- The letters of a triangle of the first surface, on the boundary of the cobordism. -/
theorem faceLetters_source {σ : L.OrdTetrahedron} {i : Fin 4} {t : K.OrdTriangle}
    (h : σ.triangle i = W.endTriangle (.inl t)) :
    faceLetters S.toMap S.orientation (fun e => X (W.sourceEdge e)) S.base.1 (.inl t) =
      (faceLetters (cellSphere Q σ) (cellDirection Q σ) (fun e => X (σ.edge e))
        (cornerBase Q W.corner_mem σ).1 i).reverse.map fun p => (!p.1, p.2) := by
  classical
  refine (S.faceLetters_triangle _ t).trans (Eq.trans ?_ (faceLetters_mirror _ _ _ _ _))
  refine (faceLetters_outer W.corner_mem X h (p := W.IsPositive (.inl t)) ?_
    (W.isSplit_source_iff h)).symm
  split_ifs with hp
  exacts [W.corner_endTriangle hp, W.corner_endTriangle_of_not hp]

/-- The letters of a triangle of the second surface, on the boundary of the cobordism. -/
theorem faceLetters_target {σ : L.OrdTetrahedron} {i : Fin 4} {t : K'.OrdTriangle}
    (h : σ.triangle i = W.endTriangle (.inr t)) :
    faceLetters S'.toMap S'.orientation (fun e => X (W.targetEdge e)) S'.base.1 (.inl t) =
      faceLetters (cellSphere Q σ) (cellDirection Q σ) (fun e => X (σ.edge e))
        (cornerBase Q W.corner_mem σ).1 i := by
  classical
  refine (S'.faceLetters_triangle _ t).trans ?_
  refine (faceLetters_inner W.corner_mem X h (p := W.IsPositive (.inr t)) ?_
    (W.isSplit_target_iff h)).symm
  split_ifs with hp
  exacts [W.corner_endTriangle hp, W.corner_endTriangle_of_not hp]

end Letters

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (X : L.OrdEdge → C)

/-- The word of a triangle of the first surface, on the boundary of the cobordism. -/
theorem boundaryWord_source {σ : L.OrdTetrahedron} {i : Fin 4} {t : K.OrdTriangle}
    (h : σ.triangle i = W.endTriangle (.inl t)) :
    boundaryWord (cellSphere Q σ) (cellDirection Q σ) (cornerBase Q W.corner_mem σ).1
        (fun e => X (σ.edge e)) i =
      boundaryWord S.toMap.mirror (mirrorOrientation S.toMap S.orientation)
        (mirrorBase S.toMap S.base).1 (fun e => X (W.sourceEdge e)) (.inl t) := by
  rw [boundaryWord_mirror_eq_letters, W.faceLetters_source X h, boundaryWord_eq_letters,
    ← List.map_reverse, List.reverse_reverse]
  refine Eq.trans ?_ (StringNet.listObj_map (fun p : Bool × C => signed (!p.1) p.2)
    (fun p : Bool × C => (!p.1, p.2)) _).symm
  simp only [Bool.not_not]

/-- The word of a triangle of the second surface, on the boundary of the cobordism. -/
theorem boundaryWord_target {σ : L.OrdTetrahedron} {i : Fin 4} {t : K'.OrdTriangle}
    (h : σ.triangle i = W.endTriangle (.inr t)) :
    boundaryWord (cellSphere Q σ) (cellDirection Q σ) (cornerBase Q W.corner_mem σ).1
        (fun e => X (σ.edge e)) i =
      boundaryWord S'.toMap S'.orientation S'.base.1 (fun e => X (W.targetEdge e)) (.inl t) := by
  rw [boundaryWord_eq_letters, boundaryWord_eq_letters, W.faceLetters_target X h]

end Words

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (ℓ : L.OrdEdge → SimpleClass C)

/-- A vector in the state space of the labelled boundary, read as a linear map from the space of the
first surface to that of the second (Balsam and Kirillov, p. 18): the colours of the triangles of
the first surface are paired with the given ones by (4.3). -/
def boundaryHom :
    (⨂[k] f : (cellManifold hL).BoundaryFace, (cellManifold hL).faceColours (cellOrientation hL)
      (cellFirstSides hL W.corner_mem) (cellColours hL ℓ) f.1) →ₗ[k]
    (⨂[k] t : K.OrdTriangle, (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1
      (fun e => (ℓ (W.sourceEdge e)).out) (.inl t))) →ₗ[k]
    ⨂[k] t : K'.OrdTriangle, (𝟙_ C ⟶ boundaryWord S'.toMap S'.orientation S'.base.1
      (fun e => (ℓ (W.targetEdge e)).out) (.inl t)) :=
  haveI : Finite K.OrdTriangle := Subtype.finite
  PiTensorProduct.splitHom (W.endFace hL)
    (V := fun f => (cellManifold hL).faceColours (cellOrientation hL)
      (cellFirstSides hL W.corner_mem) (cellColours hL ℓ) f.1)
    (fun t => (faceDuality S.toMap S.orientation k (fun e => (ℓ (W.sourceEdge e)).out) S.base
        (.inl t)).toLinearMap ∘ₗ
      Linear.rightComp k (𝟙_ C) (eqToHom (W.boundaryWord_source (fun e => (ℓ e).out)
        (W.faceTriangle_endFace hL (.inl t)))))
    fun t => Linear.rightComp k (𝟙_ C) (eqToHom (W.boundaryWord_target (fun e => (ℓ e).out)
      (W.faceTriangle_endFace hL (.inr t))))

variable {k ℓ}

/-- The vertex of a state in a triangle of the first surface pairs with a colour as the vector of
the state on the surface. -/
theorem coFaceColours_source {σ : L.OrdTetrahedron} {i : Fin 4} {t : K.OrdTriangle}
    (h : σ.triangle i = W.endTriangle (.inl t))
    (a : DiscClosure.State k ℓ (W.endTriangle (.inl t))) (u) :
    faceDuality (cellSphere Q σ) (cellDirection Q σ) k (fun e => (ℓ (σ.edge e)).out)
        (cornerBase Q W.corner_mem σ) i (stateVertex Q k ℓ W.corner_mem h a) u =
      faceDuality S.toMap S.orientation k (fun e => (ℓ (W.sourceEdge e)).out) S.base (.inl t)
        (u ≫ eqToHom (W.boundaryWord_source (fun e => (ℓ e).out) h))
        (S.triangleStateVector k (ℓ ∘ W.sourceEdge) t a) := by
  refine (faceDuality_reverse k (W.faceLetters_source (fun e => (ℓ e).out) h)
    (comp_eqToHom_heq _ _) ?_).symm
  by_cases hp : W.IsPositive (.inl t)
  · exact (S.heq_triangleStateVector_of_mem k (ℓ ∘ W.sourceEdge) hp a).trans
      (heq_stateVertex_of_first W.corner_mem h (W.corner_endTriangle hp)
        (fun hs => (W.isSplit_source_iff h).1 hs hp) a).symm
  · exact (S.heq_triangleStateVector_of_notMem k (ℓ ∘ W.sourceEdge) hp a).trans
      (heq_stateVertex_of_isSplit W.corner_mem h (W.corner_endTriangle_of_not hp)
        ((W.isSplit_source_iff h).2 hp) a).symm

/-- The pairing with the vertex of a state in a triangle of the second surface is the coordinate at
the state. -/
theorem coFaceColours_target {σ : L.OrdTetrahedron} {i : Fin 4} {t : K'.OrdTriangle}
    (h : σ.triangle i = W.endTriangle (.inr t))
    (a : DiscClosure.State k ℓ (W.endTriangle (.inr t))) (u) :
    faceDuality (cellSphere Q σ) (cellDirection Q σ) k (fun e => (ℓ (σ.edge e)).out)
        (cornerBase Q W.corner_mem σ) i (stateVertex Q k ℓ W.corner_mem h a) u =
      (S'.stateBasis k (ℓ ∘ W.targetEdge) t).repr
        (u ≫ eqToHom (W.boundaryWord_target (fun e => (ℓ e).out) h)) a := by
  have hw := W.boundaryWord_target (fun e => (ℓ e).out) h
  have key : (faceDuality (cellSphere Q σ) (cellDirection Q σ) k (fun e => (ℓ (σ.edge e)).out)
      (cornerBase Q W.corner_mem σ) i (stateVertex Q k ℓ W.corner_mem h a)) ∘ₗ
        Linear.rightComp k (𝟙_ C) (eqToHom hw.symm) =
      (S'.stateBasis k (ℓ ∘ W.targetEdge) t).coord a := by
    refine (S'.stateBasis k (ℓ ∘ W.targetEdge) t).ext fun b => ?_
    have hb (c d) : (S'.stateBasis k (ℓ ∘ W.targetEdge) t).coord c
        (S'.triangleStateVector k _ t d) = if d = c then 1 else 0 :=
      S'.repr_triangleStateVector k _ t d c
    have hb' (c d) := (hb c d).trans (if_congr eq_comm rfl rfl : _ = if c = d then (1 : k) else 0)
    rw [LinearMap.comp_apply, S'.stateBasis_apply]
    by_cases hp : W.IsPositive (.inr t)
    · exact (faceDuality_stateVertex_of_first W.corner_mem h (W.corner_endTriangle hp)
        ((W.isSplit_target_iff h).2 hp) ((comp_eqToHom_heq _ _).trans
          (S'.heq_triangleStateVector_of_mem k (ℓ ∘ W.targetEdge) hp b))).trans (hb' a b).symm
    · exact (faceDuality_stateVertex_of_last W.corner_mem h (W.corner_endTriangle_of_not hp)
        (mt (W.isSplit_target_iff h).1 hp) ((comp_eqToHom_heq _ _).trans
          (S'.heq_triangleStateVector_of_notMem k (ℓ ∘ W.targetEdge) hp b))).trans (hb a b).symm
  refine Eq.trans ?_ (LinearMap.congr_fun key (u ≫ eqToHom hw))
  simp

variable (k ℓ) [CharZero k]

open Classical in
/-- **The contraction of the tetrahedra of a labelling** is the vector of the labelled manifold,
read as a linear map. -/
theorem sum_states_eq_boundaryHom (hK : ∀ t : L.OrdTriangle, ∃ σ : L.OrdTetrahedron,
    t.verts ⊆ σ.verts) [Fintype K.OrdTriangle] :
    (∑ᶠ s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t,
      (∏ᶠ σ : L.OrdTetrahedron, (categoryModel k C).tetrahedronWeight
          (fun a b c => modelBasis k a b c) Qᶜ (fun e => label k (ℓ e)) s σ) •
        (LinearMap.toSpanSingleton k _ (PiTensorProduct.tprod k fun t =>
            S'.triangleStateVector k (ℓ ∘ W.targetEdge) t
              (s (mapTriangle W.target W.target_strictMono W.image_target_mem t))) ∘ₗ
          PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k _ k).compLinearMap fun t =>
            LinearMap.proj (s (mapTriangle W.source W.source_strictMono W.image_source_mem t)) ∘ₗ
              S.triangleCoordinates k (ℓ ∘ W.sourceEdge) t))) =
      W.boundaryHom hL k ℓ ((cellManifold hL).labelledInvariant k (cellOrientation hL)
        (cellFirstSides hL W.corner_mem) (cellColours hL ℓ)) := by
  have : Finite K'.OrdTriangle := Subtype.finite
  have := Fintype.ofFinite K'.OrdTriangle
  have : Finite L.OrdTriangle := Subtype.finite
  have := Fintype.ofFinite L.OrdTriangle
  have : Finite L.OrdTetrahedron := Subtype.finite
  have := Fintype.ofFinite L.OrdTetrahedron
  let b := S.stateBasis k (ℓ ∘ W.sourceEdge)
  let b' := S'.stateBasis k (ℓ ∘ W.targetEdge)
  have : Fintype (splitSides hL W.corner_mem).chosen := Fintype.ofFinite _
  refine (Basis.piTensorProduct b).ext fun q => (Basis.piTensorProduct b').ext_elem fun p => ?_
  rw [Basis.piTensorProduct_apply]
  let r : ∀ u, DiscClosure.State k ℓ (W.endTriangle u) := Sum.rec q p
  have h (f : (cellManifold hL).BoundaryFace) :
      faceTriangle hL f.1 = W.endTriangle ((W.endFace hL).symm f) := by
    rw [← W.faceTriangle_endFace hL, Equiv.apply_symm_apply]
  have h' (f u) (hu : (W.endFace hL).symm f = u) :
      stateVertex Q k ℓ W.corner_mem (h f) (r ((W.endFace hL).symm f)) =
        stateVertex Q k ℓ W.corner_mem ((h f).trans (congrArg _ hu)) (r u) := by
    subst hu
    rfl
  refine Eq.trans ?_ (PiTensorProduct.repr_splitHom (W.endFace hL)
    (V := fun f => (cellManifold hL).faceColours (cellOrientation hL)
      (cellFirstSides hL W.corner_mem) (cellColours hL ℓ) f.1) _ _ b' _ p
    (fun f => (cellManifold hL).coFaceColours k (cellOrientation hL)
      (cellFirstSides hL W.corner_mem) (cellColours hL ℓ) f.1.1 f.1.2
      (stateVertex Q k ℓ W.corner_mem (h f) (r ((W.endFace hL).symm f)))) ?_ ?_ _).symm
  · refine Eq.trans ?_ (dualDistrib_labelledInvariant_cellManifold hL W.corner_mem hK k ℓ
      (W.endFace hL) (W.faceTriangle_endFace hL) ?_ r h).symm
    · let E := stateEquiv hL W.corner_mem hK k ℓ (W.endFace hL) (W.faceTriangle_endFace hL)
      have hE (x u) : E x (W.endTriangle u) = x.2 u :=
        stateEquiv_free hL W.corner_mem hK k ℓ (W.endFace hL) (W.faceTriangle_endFace hL) x u
      rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply,
        ← E.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm (c : k) (s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t) :
          (Basis.piTensorProduct b').repr ((c •
            (LinearMap.toSpanSingleton k _ (PiTensorProduct.tprod k fun t =>
              S'.triangleStateVector k (ℓ ∘ W.targetEdge) t
                (s (mapTriangle W.target W.target_strictMono W.image_target_mem t))) ∘ₗ
            PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k _ k).compLinearMap fun t =>
              LinearMap.proj (s (mapTriangle W.source W.source_strictMono W.image_source_mem t)) ∘ₗ
                S.triangleCoordinates k (ℓ ∘ W.sourceEdge) t)))
            (⨂ₜ[k] t, b t (q t))) p =
          c * ((∏ t, S.triangleCoordinates k (ℓ ∘ W.sourceEdge) t (b t (q t))
              (s (W.endTriangle (.inl t)))) *
            ∏ t, (b' t).repr (S'.triangleStateVector k (ℓ ∘ W.targetEdge) t
              (s (W.endTriangle (.inr t)))) (p t)) := by
        rw [LinearMap.smul_apply, LinearMap.comp_apply, PiTensorProduct.lift.tprod,
          LinearMap.toSpanSingleton_apply, map_smul, map_smul, Finsupp.smul_apply,
          Finsupp.smul_apply, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul, smul_eq_mul]
        rfl
      have h1 (t) := S.triangleCoordinates_stateBasis k (ℓ ∘ W.sourceEdge) t (q t)
      have h2 (t c) := S'.repr_triangleStateVector k (ℓ ∘ W.targetEdge) t c (p t)
      refine (Fintype.sum_eq_single r fun r' hr => ?_).trans ?_
      · refine (hterm _ _).trans (mul_eq_zero_of_right _ ?_)
        obtain ⟨u | u, hu⟩ := Function.ne_iff.1 hr
        · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ u)
            ((h1 u _).trans (if_neg fun h => ?_))) _
          exact hu ((h.trans (hE (a, r') (.inl u))).symm)
        · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ u)
            ((h2 u _).trans (if_neg fun h => ?_)))
          exact hu ((hE (a, r') (.inr u)).symm.trans h)
      · refine (hterm _ _).trans ((congrArg₂ (fun x y => _ * (x * y))
          (Finset.prod_eq_one fun t _ => (h1 t _).trans (if_pos (hE (a, r) (.inl t)).symm))
          (Finset.prod_eq_one fun t _ => (h2 t _).trans (if_pos (hE (a, r) (.inr t))))).trans ?_)
        rw [mul_one, mul_one, finprod_eq_prod_of_fintype]
    · exact fun i => W.corner_of_notMem fun ⟨u, hu⟩ => Sum.inr_ne_inl <|
        (bijective_sumElim_faceTriangle_of_equiv hL W.corner_mem hK (W.endFace hL)
          (W.faceTriangle_endFace hL)).1 (a₁ := .inr u) (a₂ := .inl i) hu
  · intro t u
    refine (congrArg (fun z => (cellManifold hL).coFaceColours k (cellOrientation hL)
      (cellFirstSides hL W.corner_mem) (cellColours hL ℓ) _ _ z u)
      (h' _ _ ((W.endFace hL).symm_apply_apply (.inl t)))).trans ?_
    refine (W.coFaceColours_source (W.faceTriangle_endFace hL (.inl t)) (q t) u).trans ?_
    exact congrArg _ (S.stateBasis_apply k _ t (q t)).symm
  · intro t u
    refine (congrArg (fun z => (cellManifold hL).coFaceColours k (cellOrientation hL)
      (cellFirstSides hL W.corner_mem) (cellColours hL ℓ) _ _ z u)
      (h' _ _ ((W.endFace hL).symm_apply_apply (.inr t)))).trans ?_
    exact W.coFaceColours_target (W.faceTriangle_endFace hL (.inr t)) (p t) u

/-- **The map of a labelled cobordism** is the vector of the labelled manifold, read as a linear
map, on the triangles, and the identity on the discs. -/
theorem labelledMap_eq_boundaryHom (hK : ∀ t : L.OrdTriangle, ∃ σ : L.OrdTetrahedron,
    t.verts ⊆ σ.verts) [Fintype ι] (Y : ι → Center C) :
    W.labelledMap k Y ℓ =
      (PiTensorProduct.tmulEquivDep k fun f : K'.OrdTriangle ⊕ ι =>
        (𝟙_ C ⟶ discWord (S'.colours Y f) (boundaryWord S'.toMap S'.orientation
          S'.base.1 (fun e => (ℓ (W.targetEdge e)).out) f))).toLinearMap ∘ₗ
      TensorProduct.map (W.boundaryHom hL k ℓ ((cellManifold hL).labelledInvariant k
          (cellOrientation hL) (cellFirstSides hL W.corner_mem) (cellColours hL ℓ)))
        (PiTensorProduct.map fun j : ι => Linear.rightComp k (𝟙_ C)
          ((Y j).1 ◁ eqToHom (W.boundaryWord_disc (fun e => (ℓ e).out) j))) ∘ₗ
      (PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
        (𝟙_ C ⟶ discWord (S.colours Y f) (boundaryWord S.toMap S.orientation
          S.base.1 (fun e => (ℓ (W.sourceEdge e)).out) f))).symm.toLinearMap := by
  have : Finite L.OrdTriangle := Subtype.finite
  let _ : Fintype K.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  rw [← W.sum_states_eq_boundaryHom hL k ℓ hK]
  let E := (PiTensorProduct.tmulEquivDep k fun f : K'.OrdTriangle ⊕ ι =>
    (𝟙_ C ⟶ discWord (S'.colours Y f) (boundaryWord S'.toMap S'.orientation
      S'.base.1 (fun e => (ℓ (W.targetEdge e)).out) f))).toLinearMap
  let E' := (PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
    (𝟙_ C ⟶ discWord (S.colours Y f) (boundaryWord S.toMap S.orientation
      S.base.1 (fun e => (ℓ (W.sourceEdge e)).out) f))).symm.toLinearMap
  let G := PiTensorProduct.map fun j : ι => Linear.rightComp k (𝟙_ C)
    ((Y j).1 ◁ eqToHom (W.boundaryWord_disc (fun e => (ℓ e).out) j))
  let Φ := LinearMap.compRight k E ∘ₗ LinearMap.lcomp k _ E' ∘ₗ
    (TensorProduct.mapBilinear (.id k) _ _ _ _).flip G
  refine Eq.trans ?_ (map_finsum Φ (Set.toFinite _)).symm
  exact finsum_congr fun s => (map_smul Φ _ _).symm

end RelativeComplex

end TuraevViro
