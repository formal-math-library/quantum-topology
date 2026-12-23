import Canon.Bridge.Proofs.StateSum.SimplicialInvariant
import Canon.Lemmas.SharedLemmasB.Proofs.PivotalLoops
import Canon.TensorCat.SplittingFamily

/-!
# The state sum of Barrett and Westbury: labels, state spaces and tetrahedra

The proofs on the state sum of Barrett and Westbury define for themselves the complete families of
simple objects, the trace pairing, the state spaces of labelled triangles and the functionals of
labelled tetrahedra.  They agree with the official simple splitting families
`CategoryTheory.IsSimpleSplittingFamily`, the official trace pairing
`CategoryTheory.PivotalCategory.tracePairing` and the official state sum model
`StateSum.categoryModel`.

The pivotal structures of the two sides are over the same right duals and have the same
isomorphisms `X ≅ Xᘁᘁ` (hypothesis `hp`).
-/

universe w v u t

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex
open scoped TensorProduct

namespace Published3.Links.BarrettWestbury

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- **Complete families of simple objects.** A family of objects is complete in the sense of the
proofs exactly when it is an official splitting family of simple objects. -/
theorem isCompleteSimpleFamily_agreement {ι : Type*} [DecidableEq ι] (J : ι → C) :
    Canon.IsCompleteSimpleFamily k J ↔ IsSimpleSplittingFamily k J :=
  isCompleteSimpleFamily_other_iff.trans ⟨fun h => ⟨h.isSimpleObject, h⟩, And.right⟩

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]

section TracePairing

variable [Canon.PivotalCategory C] [LeftRigidCategory C] [Canon.IsAdditiveSpherical k C]

/-- **The trace pairing.** The official trace pairing of `X ⟶ Y` with `Y ⟶ X`, formed with the left
duals of the category and the corresponding pivotal structure, takes its values in the endomorphisms
of the unit object; it is the pairing of the proofs times the identity of the unit object. -/
theorem homTracePairing_agreement
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
    {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    letI := (SharedLemmasB.PivotalFunctors.structureOf C).toPivotalCategory
    PivotalCategory.tracePairing k X Y f g =
      Canon.StateSum.homTracePairing k X Y f g • 𝟙 (𝟙_ C) := by
  let _ := (SharedLemmasB.PivotalFunctors.structureOf C).toPivotalCategory
  calc PivotalCategory.leftTrace (f ≫ g)
      = PivotalCategoryB.leftTrace (f ≫ g) := SharedLemmasB.PivotalLoops.leftTrace_eq (f ≫ g)
    _ = Canon.catTrace (f ≫ g) := by
      rw [Canon.IsSpherical.trace_eq, PivotalCategoryB.other_rightCatTrace_eq_leftTrace hp]
    _ = _ := (Canon.endScalar_smul_id _).symm

end TracePairing

variable [CategoryTheory.IsAdditiveSpherical k C]

/-- **State spaces of triangles.** The state space that the official model of the category gives to
a triangle labelled by simple objects is the one of the proofs. -/
theorem triangleSpace_agreement (a b c : {X : C // IsSimpleObject k X}) :
    (StateSum.categoryModel k C).H a b c = Canon.StateSum.triangleSpace (a : C) b c := rfl

variable {V : Type t} [DecidableEq V] [Fintype V]

/-- **State spaces of the triangles of a manifold.** For a labelling of the edges of a singular
manifold by simple objects, the state space of a triangle is that of the official model. -/
theorem faceSpace_agreement (M : Canon.OrientedSingularManifold V)
    (l : M.Simplex 1 → {X : C // IsSimpleObject k X}) (s : M.Simplex 2) :
    (StateSum.categoryModel k C).H (l (s.edge 1 2 (by decide))) (l (s.edge 0 2 (by decide)))
        (l (s.edge 0 1 (by decide))) =
      Canon.StateSum.faceSpace M (fun e => (l e : C)) s := rfl

variable [Canon.PivotalCategory C] [Canon.IsFiniteSemisimpleSpherical k C]

/-- **Dual state spaces of the triangles of a manifold.** The trace pairing identifies the dual
state space of a labelled triangle with the dual of the state space of the official model. -/
theorem dualFaceSpace_agreement (M : Canon.OrientedSingularManifold V)
    (l : M.Simplex 1 → {X : C // IsSimpleObject k X}) (s : M.Simplex 2) :
    ∃ e : Canon.StateSum.dualFaceSpace M (fun e => (l e : C)) s ≃ₗ[k]
        Module.Dual k ((StateSum.categoryModel k C).H (l (s.edge 1 2 (by decide)))
          (l (s.edge 0 2 (by decide))) (l (s.edge 0 1 (by decide)))),
      ∀ (y : Canon.StateSum.dualFaceSpace M (fun e => (l e : C)) s)
        (x : Canon.StateSum.faceSpace M (fun e => (l e : C)) s),
        e y x = Canon.StateSum.homTracePairing k _ _ x y :=
  ⟨LinearEquiv.ofBijective _ (Canon.StateSum.homTracePairing_flip_bijective k _ _),
    fun _ _ => rfl⟩

section Tetrahedra

variable (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)

include hp in
omit [Canon.IsFiniteSemisimpleSpherical k C] in
/-- The pairing of the proofs is the trace pairing from which the official model is built. -/
theorem homTracePairing_eq [Canon.IsAdditiveSpherical k C] (X Y : C) :
    Canon.StateSum.homTracePairing k X Y =
      StateSum.tracePairing (StateSum.sphericalTrace k) X Y :=
  LinearMap.ext₂ fun f g => StateSum.endScalar_catTrace_eq_sphericalTrace hp (f ≫ g)

include hp in
/-- The product of two trace pairings is perfect. -/
theorem tracePairing₂_bijective (X Y Z W : C) :
    Function.Bijective (StateSum.tracePairing₂ (StateSum.sphericalTrace k) X Y Z W) := by
  have key : ∀ X Y : C, ∃ D : Fin (Module.finrank k (X ⟶ Y)) → (Y ⟶ X),
      TensorNetwork.IsDualPair (StateSum.tracePairing (StateSum.sphericalTrace k) X Y)
        (Module.finBasis k (X ⟶ Y)) D ∧
      ∀ x j, StateSum.tracePairing (StateSum.sphericalTrace k) X Y x (D j) =
        (Module.finBasis k (X ⟶ Y)).repr x j := fun X Y => by
    rw [← homTracePairing_eq hp]
    exact ⟨_, Canon.isDualPair_pairingDualBasis _
        (Canon.StateSum.homTracePairing_flip_bijective k X Y) _,
      Canon.pairing_dualBasis_eq_repr _ _ _⟩
  obtain ⟨D, hD, hD'⟩ := key X Y
  obtain ⟨E, hE, hE'⟩ := key Z W
  exact StateSum.tracePairing₂_bijective _ _ _ D E hD hE hD' hE'

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [CategoryTheory.IsAdditiveSpherical k C] [Canon.PivotalCategory C]
  [Canon.IsFiniteSemisimpleSpherical k C] [Category.{v} C] in
/-- The inverse of a bijective linear map to a dual space of a tensor product takes a form to the
one element whose image has the same values on pure tensors. -/
theorem inverseOrZero_eq_iff {A B₁ B₂ : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B₁]
    [Module k B₁] [AddCommGroup B₂] [Module k B₂] {Φ : A →ₗ[k] Module.Dual k (B₁ ⊗[k] B₂)}
    (hΦ : Function.Bijective Φ) (φ : Module.Dual k (B₁ ⊗[k] B₂)) (z : A) :
    StateSum.inverseOrZero Φ φ = z ↔ ∀ x y, Φ z (x ⊗ₜ[k] y) = φ (x ⊗ₜ[k] y) := by
  rw [StateSum.inverseOrZero, dif_pos hΦ]
  refine (LinearEquiv.symm_apply_eq (LinearEquiv.ofBijective Φ hΦ)).trans ⟨?_, fun h => ?_⟩
  · rintro rfl x y
    rfl
  · exact TensorProduct.ext' fun x y => (h x y).symm

include hp in
/-- **The functional of the positively oriented tetrahedron.** The official partition function of
a tetrahedron labelled by simple objects sends `β ⊗ δ` to the one element `z` whose pairing with
`α ⊗ γ` is always the functional of the proofs at `β`, `δ`, `α`, `γ`. -/
theorem tetrahedronPos_agreement (a b c d e f : {X : C // IsSimpleObject k X})
    (β : Canon.StateSum.triangleSpace (d : C) f b) (δ : Canon.StateSum.triangleSpace (c : C) b a)
    (z : ((e : C) ⟶ (d : C) ⊗ (c : C)) ⊗[k] ((f : C) ⟶ (e : C) ⊗ (a : C))) :
    (StateSum.categoryModel k C).pos a b c d e f (β ⊗ₜ[k] δ) = z ↔
      ∀ (α : Canon.StateSum.dualTriangleSpace (d : C) e c)
        (γ : Canon.StateSum.dualTriangleSpace (e : C) f a),
        StateSum.tracePairing₂ (StateSum.sphericalTrace k) _ _ _ _ z (α ⊗ₜ[k] γ) =
          Canon.StateSum.tetrahedronPos k β δ α γ := by
  refine (inverseOrZero_eq_iff (tracePairing₂_bijective hp _ _ _ _) _ _).trans
    (forall₂_congr fun α γ => ?_)
  have h := (StateSum.posForm_tmul (StateSum.sphericalTrace k) _ _ _ _ _ _ β δ α γ).trans
    (StateSum.endScalar_catTrace_eq_sphericalTrace hp _).symm
  exact ⟨fun e => e.trans h, fun e => e.trans h.symm⟩

include hp in
/-- **The functional of the negatively oriented tetrahedron.** The official partition function of
a tetrahedron labelled by simple objects sends `α ⊗ γ` to the one element `z` whose pairing with
`β ⊗ δ` is always the functional of the proofs at `α`, `γ`, `β`, `δ`. -/
theorem tetrahedronNeg_agreement (a b c d e f : {X : C // IsSimpleObject k X})
    (α : Canon.StateSum.triangleSpace (d : C) e c) (γ : Canon.StateSum.triangleSpace (e : C) f a)
    (z : ((f : C) ⟶ (d : C) ⊗ (b : C)) ⊗[k] ((b : C) ⟶ (c : C) ⊗ (a : C))) :
    (StateSum.categoryModel k C).neg a b c d e f (α ⊗ₜ[k] γ) = z ↔
      ∀ (β : Canon.StateSum.dualTriangleSpace (d : C) f b)
        (δ : Canon.StateSum.dualTriangleSpace (c : C) b a),
        StateSum.tracePairing₂ (StateSum.sphericalTrace k) _ _ _ _ z (β ⊗ₜ[k] δ) =
          Canon.StateSum.tetrahedronNeg k α γ β δ := by
  refine (inverseOrZero_eq_iff (tracePairing₂_bijective hp _ _ _ _) _ _).trans
    (forall₂_congr fun β δ => ?_)
  have h := (StateSum.negForm_tmul (StateSum.sphericalTrace k) _ _ _ _ _ _ α γ β δ).trans
    (StateSum.endScalar_catTrace_eq_sphericalTrace hp _).symm
  exact ⟨fun e => e.trans h, fun e => e.trans h.symm⟩

include hp in
/-- **The value of a tetrahedron on a state.** In a singular manifold ordered by a numbering of its
vertices, with its edges labelled by simple objects, let `b` be bases of the state spaces and `s` a
choice of a basis vector for every triangle.  The official contribution of a tetrahedron `τ` to the
state `s` is the value of the proofs at the chosen basis vectors and at the members of the dual
bases with the same indices. -/
theorem tetrahedronValue_agreement {V : Type t} [LinearOrder V] [Fintype V]
    (T : Canon.OrientedSingularManifold V)
    (hrel : ∀ v w : V, T.rel v w ↔ v < w ∧ {v, w} ∈ T.faces) {P : Set (Fin 4 → V)}
    (hsign : ∀ f : T.Simplex 3, f.1 ∈ P ↔ T.sign f = 1)
    (ℓ : T.preComplex.OrdEdge → {X : C // IsSimpleObject k X})
    {ι : {X : C // IsSimpleObject k X} → {X : C // IsSimpleObject k X} →
      {X : C // IsSimpleObject k X} → Type*} [∀ x y z, Fintype (ι x y z)]
    [∀ x y z, DecidableEq (ι x y z)]
    (b : ∀ x y z, Module.Basis (ι x y z) k ((StateSum.categoryModel k C).H x y z))
    (s : ∀ t : T.preComplex.OrdTriangle, ι (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (τ : T.Simplex 3) :
    (StateSum.categoryModel k C).tetrahedronWeight b P ℓ s (T.ordTetrahedronEquiv hrel τ) =
      Canon.StateSum.tetrahedronValue k T (fun e => (ℓ (T.ordEdgeEquiv hrel e) : C))
        (fun t => b _ _ _ (s (T.ordTriangleEquiv hrel t)))
        (fun t => Canon.pairingDualBasis _
          (Canon.StateSum.homTracePairing_flip_bijective k _ _) (b _ _ _)
          (s (T.ordTriangleEquiv hrel t))) τ := by
  have hfun : (T.ordTetrahedronEquiv hrel τ).toFun = τ.1 :=
    funext fun i => by fin_cases i <;> rfl
  have hkey : ∀ x y z (v : (StateSum.categoryModel k C).H x y z) (j : ι x y z),
      StateSum.tracePairing (StateSum.sphericalTrace k) (y : C) ((x : C) ⊗ (z : C)) v
        (Canon.pairingDualBasis _ (Canon.StateSum.homTracePairing_flip_bijective k _ _) (b x y z)
          j) = (b x y z).repr v j := fun x y z v j => by
    rw [← homTracePairing_eq hp]
    exact Canon.pairing_dualBasis_eq_repr _ _ _ v j
  have hdual : ∀ x y z : {X : C // IsSimpleObject k X},
      TensorNetwork.IsDualPair
        (StateSum.tracePairing (StateSum.sphericalTrace k) (y : C) ((x : C) ⊗ (z : C))) (b x y z)
        (Canon.pairingDualBasis _ (Canon.StateSum.homTracePairing_flip_bijective k _ _)
          (b x y z)) := fun x y z => by
    rw [← homTracePairing_eq hp]
    exact Canon.isDualPair_pairingDualBasis _ _ _
  unfold StateSum.Model.tetrahedronWeight Canon.StateSum.tetrahedronValue
  by_cases h : τ.1 ∈ P
  · rw [if_pos (hfun.symm ▸ h), if_pos ((hsign τ).1 h)]
    refine ((StateSum.repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (hdual _ _ _) (hdual _ _ _)
      (hkey _ _ _) (hkey _ _ _) _ _ _).trans
        (StateSum.posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    exact (StateSum.endScalar_catTrace_eq_sphericalTrace hp _).symm
  · rw [if_neg (hfun.symm ▸ h), if_neg (fun e => h ((hsign τ).2 e))]
    refine ((StateSum.repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (hdual _ _ _) (hdual _ _ _)
      (hkey _ _ _) (hkey _ _ _) _ _ _).trans
        (StateSum.negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    exact (StateSum.endScalar_catTrace_eq_sphericalTrace hp _).symm

end Tetrahedra

end Published3.Links.BarrettWestbury
