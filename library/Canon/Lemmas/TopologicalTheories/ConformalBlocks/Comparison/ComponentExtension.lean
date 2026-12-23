/-
Extending a natural family of maps from connected surfaces to all marked surfaces.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.ComponentSplit
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.EmptyUnit

/-!
# Extension by components

A family of linear maps between two modular functors, given on the connected surfaces of a class
which is closed under splitting into components, natural and bijective there, extends to a
natural, bijective and multiplicative family on the whole class, as soon as in both functors the
exchange of two summands exchanges the factors.  The maps of the empty surfaces carry unit to
unit.

## Main definitions and results

* `FarTopology.ConformalBlocks.Comparison.IsComponentwise`: the classes of surfaces.
* `FarTopology.ConformalBlocks.Comparison.unionMap`: the product of two maps.
* `FarTopology.ConformalBlocks.Comparison.Intertwines`: maps which commute with a morphism.
* `FarTopology.ConformalBlocks.Comparison.extension`: the extended family, with
  `extension_natural`, `extension_union`, `bijective_extension` and `extension_eq_of_connected`.
-/

noncomputable section

open CategoryTheory AlgebraicTopology BordismB BordismB.MarkedSurface Set Function
open ModularFunctor (LabelSet)
open scoped TensorProduct Manifold ContDiff

namespace FarTopology.ConformalBlocks.Comparison

/-- A class of marked surfaces which is kept by diffeomorphisms and is given component by
component, and holds the standard sphere with one point. -/
structure IsComponentwise (P : MarkedSurface → Prop) : Prop where
  /-- The class is kept by diffeomorphisms. -/
  of_diffeo : ∀ {S T : MarkedSurface}, Morphism.MarkedDiffeo S T → P S → P T
  /-- A disjoint union is in the class exactly when both surfaces are. -/
  union_iff : ∀ {S T : MarkedSurface}, P (S.union T) ↔ P S ∧ P T
  /-- The empty surfaces are in the class. -/
  of_isEmpty : ∀ {S : MarkedSurface}, IsEmpty S.surface.carrier → P S
  /-- The standard sphere with one point is in the class. -/
  sphere : P (standardSphere 1)

/-- The number of components of a marked surface. -/
def componentCount (S : MarkedSurface) : ℕ :=
  Nat.card (ConnectedComponents S.surface.carrier)

/-- Diffeomorphic surfaces have the same number of components. -/
theorem componentCount_eq_of_markedDiffeo {S T : MarkedSurface} (φ : Morphism.MarkedDiffeo S T) :
    componentCount S = componentCount T :=
  Nat.card_congr φ.1.toHomeomorph.connectedComponentsEquiv

/-- The components of a disjoint union. -/
theorem componentCount_union (S T : MarkedSurface) :
    componentCount (S.union T) = componentCount S + componentCount T := by
  have := S.surface.finite_connectedComponents
  have := T.surface.finite_connectedComponents
  show Nat.card (ConnectedComponents (S.surface.carrier ⊕ T.surface.carrier)) = _
  rw [Nat.card_congr (ConnectedComponents.equivSum _ _), Nat.card_sum]
  rfl

/-- An empty surface has no component. -/
theorem componentCount_eq_zero_iff (S : MarkedSurface) :
    componentCount S = 0 ↔ IsEmpty S.surface.carrier := by
  have := S.surface.finite_connectedComponents
  rw [componentCount, Nat.card_eq_zero]
  exact ⟨fun h => h.elim (fun h => ⟨fun x => h.false (ConnectedComponents.mk x)⟩)
      (fun h => absurd h (not_infinite_iff_finite.2 inferInstance)),
    fun h => Or.inl ⟨fun c => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
      exact h.false x⟩⟩

/-- A connected surface has one component. -/
theorem componentCount_eq_one (S : MarkedSurface) [ConnectedSpace S.surface.carrier] :
    componentCount S = 1 := by
  have : Subsingleton (ConnectedComponents S.surface.carrier) := inferInstance
  have : Nonempty (ConnectedComponents S.surface.carrier) :=
    (inferInstance : Nonempty S.surface.carrier).map ConnectedComponents.mk
  exact Nat.card_unique

/-- The exchange of two marked surfaces. -/
theorem exists_markedDiffeo_exchange (S T : MarkedSurface) :
    ∃ φ : Morphism.MarkedDiffeo (S.union T) (T.union S),
      (∀ a, φ.1 (Sum.inl a) = Sum.inr a) ∧ ∀ b, φ.1 (Sum.inr b) = Sum.inl b := by
  refine ⟨⟨ClosedOrientedManifold.sumComm S.surface T.surface,
    ClosedOrientedManifold.preserves_sumComm _ _, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · ext (b | a)
    · constructor
      · rintro ⟨(a' | b'), h, e⟩
        · cases e
        · cases e
          exact Finset.inl_mem_disjSum.2 (Finset.inr_mem_disjSum.1 h)
      · exact fun h => ⟨Sum.inr b, Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.1 h), rfl⟩
    · constructor
      · rintro ⟨(a' | b'), h, e⟩
        · cases e
          exact Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.1 h)
        · cases e
      · exact fun h => ⟨Sum.inl a, Finset.inl_mem_disjSum.2 (Finset.inr_mem_disjSum.1 h), rfl⟩
  · rintro ⟨(a | b), h⟩ hp
    · refine (Morphism.ray_map_eq_of_mfderiv_eq (S₁ := S.union T) (S₂ := T.union S)
        (ClosedOrientedManifold.sumComm S.surface T.surface) (Sum.inl a) (fun v => ?_) _).symm
      change mfderiv (𝓡 2) (𝓡 2)
        (Sum.swap : S.surface.carrier ⊕ T.surface.carrier → _) (Sum.inl a) v = v
      have e : mfderiv (𝓡 2) (𝓡 2)
          (Sum.swap : S.surface.carrier ⊕ T.surface.carrier → _) (Sum.inl a) =
          mfderiv (𝓡 2) (𝓡 2) id a := by
        rw [← Manifold.mfderiv_comp_inl]
        exact Manifold.mfderiv_inr_comp id a
      rw [e, mfderiv_id]
      rfl
    · refine (Morphism.ray_map_eq_of_mfderiv_eq (S₁ := S.union T) (S₂ := T.union S)
        (ClosedOrientedManifold.sumComm S.surface T.surface) (Sum.inr b) (fun v => ?_) _).symm
      change mfderiv (𝓡 2) (𝓡 2)
        (Sum.swap : S.surface.carrier ⊕ T.surface.carrier → _) (Sum.inr b) v = v
      have e : mfderiv (𝓡 2) (𝓡 2)
          (Sum.swap : S.surface.carrier ⊕ T.surface.carrier → _) (Sum.inr b) =
          mfderiv (𝓡 2) (𝓡 2) id b := by
        rw [← Manifold.mfderiv_comp_inr]
        exact Manifold.mfderiv_inl_comp id b
      rw [e, mfderiv_id]
      rfl

variable {Λ : Type}

/-- The exchange of two labelled marked surfaces as a morphism. -/
theorem exists_exchangeHom (A B : Labeled Λ) :
    ∃ (σ : A.sum B ⟶ B.sum A)
      (φ : Morphism.MarkedDiffeo (A.sum B).toMarkedSurface (B.sum A).toMarkedSurface),
      σ.toMorphism = ⟨Quot.mk _ φ, 0⟩ ∧ (∀ a, φ.1 (Sum.inl a) = Sum.inr a) ∧
        ∀ b, φ.1 (Sum.inr b) = Sum.inl b := by
  obtain ⟨φ, hl, hr⟩ := exists_markedDiffeo_exchange A.toMarkedSurface B.toMarkedSurface
  refine ⟨⟨⟨Quot.mk _ φ, 0⟩, Morphism.preservesLabels_of_mk φ rfl ?_⟩, φ, rfl, hl, hr⟩
  rintro ⟨(a | b), h⟩
  · exact (congrArg (B.sum A).label (Subtype.ext (hl a) :
      _ = sumInr B.toMarkedSurface A.toMarkedSurface ⟨a, Finset.inl_mem_disjSum.1 h⟩)).trans rfl
  · exact (congrArg (B.sum A).label (Subtype.ext (hr b) :
      _ = sumInl B.toMarkedSurface A.toMarkedSurface ⟨b, Finset.inr_mem_disjSum.1 h⟩)).trans rfl

/-- The inverse of a morphism of labelled marked surfaces. -/
def invHom {A B : Labeled Λ} (f : A ⟶ B) : B ⟶ A :=
  ⟨f.toMorphism.inv, Morphism.preservesLabels_inv f.preservesLabels⟩

/-- A morphism followed by its inverse is the identity. -/
theorem comp_invHom {A B : Labeled Λ} (f : A ⟶ B) : f ≫ invHom f = 𝟙 A :=
  Labeled.Hom.ext (Morphism.inv_comp _)

/-- The inverse followed by the morphism is the identity. -/
theorem invHom_comp {A B : Labeled Λ} (f : A ⟶ B) : invHom f ≫ f = 𝟙 B :=
  Labeled.Hom.ext (Morphism.comp_inv _)

/-- **A component splits off.**  A labelled marked surface and a point of it: there is a morphism
to the surface from the disjoint union of a connected surface, the component of the point, and
a surface with one component fewer. -/
theorem exists_componentHom (X : Labeled Λ) (x : X.toMarkedSurface.surface.carrier) :
    ∃ (C R : Labeled Λ) (j : C.sum R ⟶ X)
      (φ : Morphism.MarkedDiffeo (C.sum R).toMarkedSurface X.toMarkedSurface),
      ConnectedSpace C.toMarkedSurface.surface.carrier ∧
        j.toMorphism = ⟨Quot.mk _ φ, 0⟩ ∧ (∃ a, φ.1 (Sum.inl a) = x) ∧
        componentCount R.toMarkedSurface + 1 = componentCount X.toMarkedSurface := by
  have : LocallyConnectedSpace X.toMarkedSurface.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨S, T, φ, hfst, -, -⟩ := exists_union_markedDiffeo X.toMarkedSurface (connectedComponent x)
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hS : ConnectedSpace S.surface.carrier := by
    have hemb : Topology.IsEmbedding (φ.1 ∘ Sum.inl) :=
      φ.1.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.inl
    have hc : IsConnected (univ : Set S.surface.carrier) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨a, -⟩ := (Set.ext_iff.1 hfst x).2 mem_connectedComponent
        exact ⟨a, trivial⟩
      · rw [← hemb.isInducing.isPreconnected_image, image_univ, hfst]
        exact isPreconnected_connectedComponent
    exact connectedSpace_iff_univ.2 hc
  refine ⟨Labeled.mk S fun a => X.label ⟨φ.1 (Sum.inl a.1),
      (φ.2.apply_mem_points_iff _).2 (Finset.inl_mem_disjSum.2 a.2)⟩,
    Labeled.mk T fun a => X.label ⟨φ.1 (Sum.inr a.1),
      (φ.2.apply_mem_points_iff _).2 (Finset.inr_mem_disjSum.2 a.2)⟩,
    ⟨⟨Quot.mk _ φ, 0⟩, Morphism.preservesLabels_of_mk φ rfl ?_⟩, φ, hS, rfl,
    (Set.ext_iff.1 hfst x).2 mem_connectedComponent, ?_⟩
  · rintro ⟨(a | b), h⟩ <;> rfl
  · show componentCount T + 1 = _
    rw [← componentCount_eq_of_markedDiffeo φ, componentCount_union, componentCount_eq_one S,
      add_comm]

/-- A morphism of disjoint unions whose diffeomorphism respects the connected first summands is
the disjoint union of two morphisms. -/
theorem exists_eq_sumHom {A B A' B' : Labeled Λ}
    [ConnectedSpace A.toMarkedSurface.surface.carrier]
    [ConnectedSpace A'.toMarkedSurface.surface.carrier] (f : A.sum B ⟶ A'.sum B')
    (φ : Morphism.MarkedDiffeo (A.sum B).toMarkedSurface (A'.sum B').toMarkedSurface)
    (hφ : Quot.mk _ φ = f.toMorphism.isotopyClass) {a : A.toMarkedSurface.surface.carrier}
    (ha : φ.1 (Sum.inl a) ∈ range (Sum.inl :
      A'.toMarkedSurface.surface.carrier → _ ⊕ B'.toMarkedSurface.surface.carrier)) :
    ∃ (f₁ : A ⟶ A') (f₂ : B ⟶ B'), f = sumHom f₁ f₂ := by
  obtain ⟨φ₁, φ₂, rfl⟩ := exists_eq_markedDiffeo_sum (S := A.toMarkedSurface)
    (T := B.toMarkedSurface) (S' := A'.toMarkedSurface) (T' := B'.toMarkedSurface) φ ha
  have hf := f.preservesLabels _ hφ
  refine ⟨⟨⟨Quot.mk _ φ₁, f.toMorphism.weight⟩, Morphism.preservesLabels_of_mk φ₁ rfl fun p => ?_⟩,
    ⟨⟨Quot.mk _ φ₂, 0⟩, Morphism.preservesLabels_of_mk φ₂ rfl fun p => ?_⟩,
    Labeled.Hom.ext (Morphism.ext hφ.symm (add_zero f.toMorphism.weight).symm)⟩
  · exact hf (sumInl A.toMarkedSurface B.toMarkedSurface p)
  · exact hf (sumInr A.toMarkedSurface B.toMarkedSurface p)

variable [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}

variable (V W) in
/-- The product of two maps, on a disjoint union. -/
def unionMap {A B : Labeled Λ} (a : V.obj A →ₗ[ℂ] W.obj A) (b : V.obj B →ₗ[ℂ] W.obj B) :
    V.obj (A.sum B) →ₗ[ℂ] W.obj (A.sum B) :=
  (W.unionIso A B).symm.toLinearMap ∘ₗ TensorProduct.map a b ∘ₗ (V.unionIso A B).toLinearMap

/-- The maps `a` and `b` commute with the morphism `f`. -/
def Intertwines {A B : Labeled Λ} (f : A ⟶ B) (a : V.obj A →ₗ[ℂ] W.obj A)
    (b : V.obj B →ₗ[ℂ] W.obj B) : Prop :=
  ∀ x, b (V.map f x) = W.map f (a x)

/-- The product of two maps in the tensor product. -/
theorem unionIso_unionMap {A B : Labeled Λ} (a : V.obj A →ₗ[ℂ] W.obj A)
    (b : V.obj B →ₗ[ℂ] W.obj B) (x : V.obj (A.sum B)) :
    W.unionIso A B (unionMap V W a b x) = TensorProduct.map a b (V.unionIso A B x) :=
  LinearEquiv.apply_symm_apply _ _

/-- The product of two bijective maps is bijective. -/
theorem bijective_unionMap {A B : Labeled Λ} {a : V.obj A →ₗ[ℂ] W.obj A}
    {b : V.obj B →ₗ[ℂ] W.obj B} (ha : Bijective a) (hb : Bijective b) :
    Bijective (unionMap V W a b) :=
  (W.unionIso A B).symm.bijective.comp
    ((TensorProduct.congr (LinearEquiv.ofBijective a ha)
      (LinearEquiv.ofBijective b hb)).bijective.comp (V.unionIso A B).bijective)

namespace Intertwines

variable {A B C : Labeled Λ} {f : A ⟶ B} {g : B ⟶ C} {a : V.obj A →ₗ[ℂ] W.obj A}
  {b : V.obj B →ₗ[ℂ] W.obj B} {c : V.obj C →ₗ[ℂ] W.obj C}

/-- Composites. -/
theorem comp (hf : Intertwines f a b) (hg : Intertwines g b c) : Intertwines (f ≫ g) a c :=
  fun x => by rw [map_comp_apply, hg, hf, ← map_comp_apply]

/-- Cancelling a first morphism. -/
theorem of_comp (hf : Intertwines f a b) (hfg : Intertwines (f ≫ g) a c) :
    Intertwines g b c := fun y => by
  obtain ⟨x, rfl⟩ := (bijective_map V f).surjective y
  rw [← map_comp_apply, hfg, map_comp_apply, ← hf]

omit c in
/-- The map on the target is determined. -/
theorem unique {b' : V.obj B →ₗ[ℂ] W.obj B} (hf : Intertwines f a b) (hf' : Intertwines f a b') :
    b = b' := LinearMap.ext fun y => by
  obtain ⟨x, rfl⟩ := (bijective_map V f).surjective y
  rw [hf, hf']

omit c in
/-- The inverse morphism. -/
theorem invHom (hf : Intertwines f a b) : Intertwines (Comparison.invHom f) b a := by
  refine of_comp hf fun x => ?_
  rw [comp_invHom, V.map_id, W.map_id]
  rfl

omit c in
/-- Bijectivity passes along. -/
theorem bijective (hf : Intertwines f a b) (ha : Bijective a) : Bijective b :=
  (Bijective.of_comp_iff b (bijective_map V f)).1 (by
    rw [show ⇑b ∘ ⇑(V.map f) = ⇑(W.map f) ∘ ⇑a from funext hf]
    exact (bijective_map W f).comp ha)

end Intertwines

/-- Disjoint unions of commuting morphisms. -/
theorem intertwines_sumHom {A A' B B' : Labeled Λ} {f : A ⟶ A'} {g : B ⟶ B'}
    {a : V.obj A →ₗ[ℂ] W.obj A} {a' : V.obj A' →ₗ[ℂ] W.obj A'} {b : V.obj B →ₗ[ℂ] W.obj B}
    {b' : V.obj B' →ₗ[ℂ] W.obj B'} (hf : Intertwines f a a') (hg : Intertwines g b b') :
    Intertwines (sumHom f g) (unionMap V W a b) (unionMap V W a' b') := fun x => by
  refine (W.unionIso A' B').injective ?_
  rw [unionIso_unionMap, W.unionIso_map f g (sumHom f g) rfl, unionIso_unionMap,
    V.unionIso_map f g (sumHom f g) rfl, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  exact congrArg₂ (fun u v => TensorProduct.map u v (V.unionIso A B x)) (LinearMap.ext hf)
    (LinearMap.ext hg)

/-- The identity commutes. -/
theorem intertwines_id {A : Labeled Λ} (a : V.obj A →ₗ[ℂ] W.obj A) : Intertwines (𝟙 A) a a :=
  fun x => by rw [V.map_id, W.map_id]; rfl

/-- Moving the brackets. -/
theorem intertwines_sumAssoc {A B C : Labeled Λ} (a : V.obj A →ₗ[ℂ] W.obj A)
    (b : V.obj B →ₗ[ℂ] W.obj B) (c : V.obj C →ₗ[ℂ] W.obj C) :
    Intertwines (Labeled.sumAssoc A B C) (unionMap V W (unionMap V W a b) c)
      (unionMap V W a (unionMap V W b c)) := fun x => by
  obtain ⟨t, rfl⟩ := (V.unionIso (A.sum B) C).symm.surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul y z =>
    obtain ⟨s, rfl⟩ := (V.unionIso A B).symm.surjective y
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | tmul u v =>
      simp only [unionMap, map_sumAssoc_tmul, LinearMap.coe_comp, comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
    | add s₁ s₂ h₁ h₂ =>
      simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Exchanging the summands. -/
theorem intertwines_exchange (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W)
    {A B : Labeled Λ} (a : V.obj A →ₗ[ℂ] W.obj A) (b : V.obj B →ₗ[ℂ] W.obj B)
    {σ : A.sum B ⟶ B.sum A}
    {φ : Morphism.MarkedDiffeo (A.sum B).toMarkedSurface (B.sum A).toMarkedSurface}
    (hσ : σ.toMorphism = ⟨Quot.mk _ φ, 0⟩) (hl : ∀ x, φ.1 (Sum.inl x) = Sum.inr x)
    (hr : ∀ y, φ.1 (Sum.inr y) = Sum.inl y) :
    Intertwines σ (unionMap V W a b) (unionMap V W b a) := fun x => by
  refine (W.unionIso B A).injective ?_
  rw [unionIso_unionMap, hW A B σ φ hσ hl hr, unionIso_unionMap, hV A B σ φ hσ hl hr]
  generalize V.unionIso A B x = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul u v => rfl
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

variable (V) in
/-- The unit of an empty surface. -/
def unitVector (R : Labeled Λ) (h : IsEmpty R.toMarkedSurface.surface.carrier) : V.obj R :=
  (exists_unit V R).choose

variable (V) in
/-- The unit of an empty surface is nonzero and is a unit. -/
theorem unitVector_spec (R : Labeled Λ) (h : IsEmpty R.toMarkedSurface.surface.carrier) :
    unitVector V R h ≠ 0 ∧ IsUnit V R (unitVector V R h) :=
  (exists_unit V R).choose_spec

variable (V W) in
/-- The maps of the empty surfaces exist: unit to unit. -/
theorem exists_unitMap (R : Labeled Λ) (h : IsEmpty R.toMarkedSurface.surface.carrier) :
    ∃ e : V.obj R →ₗ[ℂ] W.obj R,
      e (unitVector V R h) = unitVector W R h ∧ Bijective e := by
  have eV := LinearEquiv.ofFinrankEq (V.obj R) ℂ
    ((V.finrank_empty R h).trans (Module.finrank_self ℂ).symm)
  have eW := LinearEquiv.ofFinrankEq (W.obj R) ℂ
    ((W.finrank_empty R h).trans (Module.finrank_self ℂ).symm)
  set s := eW (unitVector W R h) / eV (unitVector V R h) with hs
  have hv : eV (unitVector V R h) ≠ 0 := fun h0 =>
    (unitVector_spec V R h).1 (eV.map_eq_zero_iff.1 h0)
  have hw : eW (unitVector W R h) ≠ 0 := fun h0 =>
    (unitVector_spec W R h).1 (eW.map_eq_zero_iff.1 h0)
  refine ⟨(eV.trans
      ((LinearEquiv.smulOfNeZero ℂ ℂ s (div_ne_zero hw hv)).trans eW.symm)).toLinearMap,
    eW.injective ?_, LinearEquiv.bijective _⟩
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  show s * eV (unitVector V R h) = _
  rw [hs, div_mul_cancel₀ _ hv]

variable (V W) in
open Classical in
/-- The map of an empty surface which carries unit to unit, and zero on the other surfaces. -/
def unitMap (R : Labeled Λ) : V.obj R →ₗ[ℂ] W.obj R :=
  if h : IsEmpty R.toMarkedSurface.surface.carrier then (exists_unitMap V W R h).choose else 0

/-- The map of an empty surface carries unit to unit and is bijective. -/
theorem unitMap_spec {R : Labeled Λ} (h : IsEmpty R.toMarkedSurface.surface.carrier) :
    unitMap V W R (unitVector V R h) = unitVector W R h ∧ Bijective (unitMap V W R) := by
  rw [unitMap, dif_pos h]
  exact (exists_unitMap V W R h).choose_spec

/-- An empty surface added on the right changes nothing. -/
theorem intertwines_right {X R : Labeled Λ} (h : IsEmpty R.toMarkedSurface.surface.carrier)
    (a : V.obj X →ₗ[ℂ] W.obj X) {r : X.sum R ⟶ X}
    {φ : Morphism.MarkedDiffeo (X.sum R).toMarkedSurface X.toMarkedSurface}
    (hr : r.toMorphism = ⟨Quot.mk _ φ, 0⟩) (hφ : ∀ y, φ.1 (Sum.inl y) = y) :
    Intertwines r (unionMap V W a (unitMap V W R)) a := fun z => by
  obtain ⟨y, hy⟩ : ∃ y, z = (V.unionIso X R).symm (y ⊗ₜ unitVector V R h) :=
    ⟨V.map r z, (bijective_map V r).injective
      ((unitVector_spec V R h).2.1 X r φ hr hφ _).symm⟩
  subst hy
  rw [(unitVector_spec V R h).2.1 X r φ hr hφ, unionMap, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul, (unitMap_spec h).1,
    (unitVector_spec W R h).2.1 X r φ hr hφ]

/-- An empty surface added on the left changes nothing. -/
theorem intertwines_left {X R : Labeled Λ} (h : IsEmpty R.toMarkedSurface.surface.carrier)
    (a : V.obj X →ₗ[ℂ] W.obj X) {r : R.sum X ⟶ X}
    {φ : Morphism.MarkedDiffeo (R.sum X).toMarkedSurface X.toMarkedSurface}
    (hr : r.toMorphism = ⟨Quot.mk _ φ, 0⟩) (hφ : ∀ y, φ.1 (Sum.inr y) = y) :
    Intertwines r (unionMap V W (unitMap V W R) a) a := fun z => by
  obtain ⟨y, hy⟩ : ∃ y, z = (V.unionIso R X).symm (unitVector V R h ⊗ₜ y) :=
    ⟨V.map r z, (bijective_map V r).injective
      ((unitVector_spec V R h).2.2 X r φ hr hφ _).symm⟩
  subst hy
  rw [(unitVector_spec V R h).2.2 X r φ hr hφ, unionMap, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul, (unitMap_spec h).1,
    (unitVector_spec W R h).2.2 X r φ hr hφ]

/-- The spaces of the standard sphere with one point labelled `one` are lines. -/
theorem finrank_standardLabeled_one (U : BordismB.ModularFunctor Λ) :
    Module.finrank ℂ (U.obj (standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ))) = 1 :=
  (U.finrank_sphere_one (standardPoints 1) (standardRay 1) _ (standardNumbering 1 0) fun z => by
    obtain ⟨j, rfl⟩ := (standardNumbering 1).surjective z
    rw [Subsingleton.elim j 0]).1 rfl

variable {P : MarkedSurface → Prop} (hP : IsComponentwise P)
  (I : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X)
  (hb : ∀ X : Labeled Λ, ConnectedSpace X.toMarkedSurface.surface.carrier → P X.toMarkedSurface →
    Bijective (I X))
  (hn : ∀ (X Y : Labeled Λ) (f : X ⟶ Y), ConnectedSpace X.toMarkedSurface.surface.carrier →
    P X.toMarkedSurface → Intertwines f (I X) (I Y))

include hP hb hn in
/-- The maps of empty surfaces commute with every morphism: the integer acts by the same factor
in the two functors, read on the sphere with one point. -/
theorem intertwines_unitMap {R R' : Labeled Λ} (f : R ⟶ R')
    (h : IsEmpty R.toMarkedSurface.surface.carrier)
    (h' : IsEmpty R'.toMarkedSurface.surface.carrier) :
    Intertwines f (unitMap V W R) (unitMap V W R') := by
  have hV := unitVector_spec V R h
  have hW := unitVector_spec W R h
  have hV' := unitVector_spec V R' h'
  have hW' := unitVector_spec W R' h'
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hV'.1).1 (V.finrank_empty R' h')
    (V.map f (unitVector V R h))
  obtain ⟨b, hb'⟩ := (finrank_eq_one_iff_of_nonzero' _ hW'.1).1 (W.finrank_empty R' h')
    (W.map f (unitVector W R h))
  have hab : a = b := by
    set X : Labeled Λ := standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ)
    obtain ⟨x, hx, -⟩ := finrank_eq_one_iff'.1 (finrank_standardLabeled_one (Λ := Λ) V)
    have hc : ConnectedSpace X.toMarkedSurface.surface.carrier :=
      Manifold.connectedSpace_sphere 2
    have hIx : I X x ≠ 0 := fun h0 => hx ((hb X hc hP.sphere).injective
      (h0.trans (map_zero (I X)).symm))
    have e := hn X X (weightHom X f.toMorphism.weight) hc hP.sphere x
    rw [map_weightHom_of_map_unit V hV.2 hV'.2 f ha.symm,
      map_weightHom_of_map_unit W hW.2 hW'.2 f hb'.symm, map_smul] at e
    exact sub_eq_zero.1 ((smul_eq_zero.1 ((sub_smul a b _).trans (sub_eq_zero.2 e))).resolve_right
      hIx)
  intro y
  obtain ⟨t, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hV.1).1 (V.finrank_empty R h) y
  change unitMap V W R' ((V.map f).hom.hom _) = (W.map f).hom.hom _
  rw [map_smul, map_smul, map_smul, map_smul]
  change t • unitMap V W R' (V.map f _) = t • W.map f _
  rw [← ha, (unitMap_spec h).1, map_smul, (unitMap_spec h').1, ← hb', hab]

variable (V W) in
open Classical in
/-- The extension, by recursion on the number of components. -/
def extensionAux : ℕ → ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X
  | 0, X => unitMap V W X
  | n + 1, X =>
    if h : Nonempty X.toMarkedSurface.surface.carrier then
      let d := exists_componentHom X h.some
      (W.map d.choose_spec.choose_spec.choose).hom.hom ∘ₗ
        unionMap V W (I d.choose) (extensionAux n d.choose_spec.choose) ∘ₗ
          (LinearEquiv.ofBijective (V.map d.choose_spec.choose_spec.choose).hom.hom
            (bijective_map V _)).symm.toLinearMap
    else unitMap V W X

variable (V W) in
/-- **The extended family.** -/
def extension (X : Labeled Λ) : V.obj X →ₗ[ℂ] W.obj X :=
  extensionAux V W I (componentCount X.toMarkedSurface) X

/-- On an empty surface the extension carries unit to unit. -/
theorem extension_of_isEmpty {X : Labeled Λ} (h : IsEmpty X.toMarkedSurface.surface.carrier) :
    extension V W I X = unitMap V W X := by
  rw [extension, (componentCount_eq_zero_iff _).2 h]
  rfl

/-- The morphism by which the extension of a nonempty surface is defined. -/
theorem exists_intertwines_extension (X : Labeled Λ)
    (h : Nonempty X.toMarkedSurface.surface.carrier) :
    ∃ (C R : Labeled Λ) (j : C.sum R ⟶ X)
      (φ : Morphism.MarkedDiffeo (C.sum R).toMarkedSurface X.toMarkedSurface),
      ConnectedSpace C.toMarkedSurface.surface.carrier ∧
        Quot.mk _ φ = j.toMorphism.isotopyClass ∧
        componentCount R.toMarkedSurface + 1 = componentCount X.toMarkedSurface ∧
        Intertwines j (unionMap V W (I C) (extension V W I R)) (extension V W I X) := by
  have hd := exists_componentHom X h.some
  obtain ⟨φ, hc, hj, -, hcount⟩ := hd.choose_spec.choose_spec.choose_spec
  refine ⟨hd.choose, hd.choose_spec.choose, hd.choose_spec.choose_spec.choose, φ, hc,
    (congrArg Morphism.isotopyClass hj).symm, hcount, ?_⟩
  have e := congrArg (fun m => extensionAux V W I m X) hcount.symm
  simp only [extensionAux, dif_pos h] at e
  intro x
  refine (LinearMap.congr_fun e _).trans ?_
  refine congrArg (fun y => (W.map hd.choose_spec.choose_spec.choose).hom.hom
    (unionMap V W (I hd.choose) (extension V W I hd.choose_spec.choose) y)) ?_
  exact LinearEquiv.ofBijective_symm_apply_apply _ _

variable (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W)

include hP hb hn in
/-- Naturality below a number of components follows from the independence of the morphism by
which the extension is defined. -/
theorem intertwines_extension_of {n : ℕ}
    (hS : ∀ X : Labeled Λ, componentCount X.toMarkedSurface ≤ n → P X.toMarkedSurface →
      ∀ (C R : Labeled Λ) (j : C.sum R ⟶ X),
        ConnectedSpace C.toMarkedSurface.surface.carrier →
        Intertwines j (unionMap V W (I C) (extension V W I R)) (extension V W I X))
    {X Y : Labeled Λ} (f : X ⟶ Y) (hX : componentCount X.toMarkedSurface ≤ n)
    (hPX : P X.toMarkedSurface) : Intertwines f (extension V W I X) (extension V W I Y) := by
  obtain ⟨ψ, -⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  by_cases hne : Nonempty X.toMarkedSurface.surface.carrier
  · obtain ⟨C, R, j, φ, hC, -, -, hj⟩ := exists_intertwines_extension I X hne
    exact hj.of_comp (hS Y ((componentCount_eq_of_markedDiffeo ψ).ge.trans hX)
      (hP.of_diffeo ψ hPX) C R (j ≫ f) hC)
  · have hX' := not_nonempty_iff.1 hne
    have hY' : IsEmpty Y.toMarkedSurface.surface.carrier :=
      ⟨fun y => hX'.false (ψ.1.symm y)⟩
    rw [extension_of_isEmpty I hX', extension_of_isEmpty I hY']
    exact intertwines_unitMap hP I hb hn f hX' hY'

include hP hb hn hV hW in
/-- **The morphism by which the extension is defined does not matter.** -/
theorem intertwines_extension_componentHom : ∀ (n : ℕ) (X : Labeled Λ),
    componentCount X.toMarkedSurface ≤ n → P X.toMarkedSurface →
    ∀ (C R : Labeled Λ) (j : C.sum R ⟶ X), ConnectedSpace C.toMarkedSurface.surface.carrier →
      Intertwines j (unionMap V W (I C) (extension V W I R)) (extension V W I X) := by
  intro n
  induction n with
  | zero =>
    intro X hX _ C R j hC
    obtain ⟨ψ, -⟩ := Quot.exists_rep j.toMorphism.isotopyClass
    have := (componentCount_eq_zero_iff _).1 (Nat.le_zero.1 hX)
    exact (this.false (ψ.1 (Sum.inl hC.toNonempty.some))).elim
  | succ n ih =>
    intro X hX hPX C R j hC
    obtain ⟨ψ, hψ⟩ := Quot.exists_rep j.toMorphism.isotopyClass
    have hne : Nonempty X.toMarkedSurface.surface.carrier :=
      ⟨ψ.1 (Sum.inl hC.toNonempty.some)⟩
    obtain ⟨C₀, R₀, j₀, φ₀, hC₀, hφ₀, hcount₀, hj₀⟩ := exists_intertwines_extension I X hne
    obtain ⟨hPC₀, hPR₀⟩ := hP.union_iff.1
      (hP.of_diffeo (⟨φ₀.1.symm, φ₀.2.symm⟩ :
        Morphism.MarkedDiffeo X.toMarkedSurface (C₀.sum R₀).toMarkedSurface) hPX)
    obtain ⟨hPC, hPR⟩ := hP.union_iff.1
      (hP.of_diffeo (⟨ψ.1.symm, ψ.2.symm⟩ :
        Morphism.MarkedDiffeo X.toMarkedSurface (C.sum R).toMarkedSurface) hPX)
    have hR₀ : componentCount R₀.toMarkedSurface ≤ n := by omega
    have hR : componentCount R.toMarkedSurface ≤ n := by
      have h : componentCount (C.sum R).toMarkedSurface = componentCount X.toMarkedSurface :=
        componentCount_eq_of_markedDiffeo ψ
      have h' : componentCount (C.sum R).toMarkedSurface =
          componentCount C.toMarkedSurface + componentCount R.toMarkedSurface :=
        componentCount_union _ _
      have h1 : componentCount C.toMarkedSurface = 1 := componentCount_eq_one _
      omega
    have hnat : ∀ {A B : Labeled Λ} (f : A ⟶ B), componentCount A.toMarkedSurface ≤ n →
        P A.toMarkedSurface → Intertwines f (extension V W I A) (extension V W I B) :=
      fun f hA hPA => intertwines_extension_of hP I hb hn ih f hA hPA
    -- it is enough to compare with the chosen morphism
    suffices hf : Intertwines (j ≫ invHom j₀) (unionMap V W (I C) (extension V W I R))
        (unionMap V W (I C₀) (extension V W I R₀)) by
      have h := hf.comp hj₀
      rwa [Category.assoc, invHom_comp, Category.comp_id] at h
    set f := j ≫ invHom j₀
    let φ : Morphism.MarkedDiffeo (C.sum R).toMarkedSurface (C₀.sum R₀).toMarkedSurface :=
      ⟨ψ.1.trans φ₀.1.symm, ψ.2.trans φ₀.2.symm⟩
    have hφ : Quot.mk _ φ = f.toMorphism.isotopyClass := by
      change _ = Morphism.compClass (Morphism.invClass j₀.toMorphism.isotopyClass)
        j.toMorphism.isotopyClass
      rw [← hψ, ← hφ₀]
      rfl
    rcases hcase : φ.1 (Sum.inl hC.toNonempty.some) with c | r
    · obtain ⟨f₁, f₂, hf⟩ := exists_eq_sumHom f φ hφ ⟨c, hcase.symm⟩
      rw [hf]
      exact intertwines_sumHom (hn _ _ f₁ hC hPC) (hnat f₂ hR hPR)
    -- the component lies in the rest: exchange it with the chosen one
    obtain ⟨D, Q, j₂, φ₂, hD, hj₂, ⟨d, hd⟩, hcount₂⟩ := exists_componentHom R₀ r
    obtain ⟨hPD, hPQ⟩ := hP.union_iff.1
      (hP.of_diffeo (⟨φ₂.1.symm, φ₂.2.symm⟩ :
        Morphism.MarkedDiffeo R₀.toMarkedSurface (D.sum Q).toMarkedSurface) hPR₀)
    have hI₂ : Intertwines j₂ (unionMap V W (I D) (extension V W I Q)) (extension V W I R₀) :=
      ih R₀ hR₀ hPR₀ D Q j₂ hD
    have hC₀Q : componentCount (C₀.sum Q).toMarkedSurface ≤ n := by
      have h : componentCount (C₀.sum Q).toMarkedSurface =
          componentCount C₀.toMarkedSurface + componentCount Q.toMarkedSurface :=
        componentCount_union _ _
      have h1 : componentCount C₀.toMarkedSurface = 1 := componentCount_eq_one _
      omega
    have hPC₀Q : P (C₀.sum Q).toMarkedSurface := hP.union_iff.2 ⟨hPC₀, hPQ⟩
    have hI₃ : Intertwines (𝟙 (C₀.sum Q)) (unionMap V W (I C₀) (extension V W I Q))
        (extension V W I (C₀.sum Q)) := ih _ hC₀Q hPC₀Q C₀ Q (𝟙 _) hC₀
    obtain ⟨σ, χ, hσ, hχl, hχr⟩ := exists_exchangeHom D C₀
    set K : D.sum (C₀.sum Q) ⟶ C₀.sum R₀ :=
      invHom (Labeled.sumAssoc D C₀ Q) ≫ sumHom σ (𝟙 Q) ≫
        Labeled.sumAssoc C₀ D Q ≫ sumHom (𝟙 C₀) j₂
    have hK : Intertwines K (unionMap V W (I D) (extension V W I (C₀.sum Q)))
        (unionMap V W (I C₀) (extension V W I R₀)) := by
      rw [hI₃.unique (intertwines_id _)]
      exact (intertwines_sumAssoc _ _ _).invHom.comp ((intertwines_sumHom
        (intertwines_exchange hV hW _ _ hσ hχl hχr) (intertwines_id _)).comp
        ((intertwines_sumAssoc _ _ _).comp (intertwines_sumHom (intertwines_id _) hI₂)))
    let κ : Morphism.MarkedDiffeo (D.sum (C₀.sum Q)).toMarkedSurface
        (C₀.sum R₀).toMarkedSurface :=
      ⟨_, (isMarkedDiffeo_sumAssoc D.toMarkedSurface C₀.toMarkedSurface
        Q.toMarkedSurface).symm.trans ((χ.sum (idDiffeo Q.toMarkedSurface)).2.trans
          ((isMarkedDiffeo_sumAssoc C₀.toMarkedSurface D.toMarkedSurface
            Q.toMarkedSurface).trans ((idDiffeo C₀.toMarkedSurface).sum φ₂).2))⟩
    have hκ : Quot.mk _ κ = K.toMorphism.isotopyClass := by
      change _ = Morphism.compClass (Morphism.compClass (Morphism.compClass
        (Morphism.sum (Morphism.id C₀.toMarkedSurface) j₂.toMorphism).isotopyClass _)
        (Morphism.sum σ.toMorphism (Morphism.id Q.toMarkedSurface)).isotopyClass) _
      rw [hσ, hj₂]
      rfl
    have hκd : κ.1 (Sum.inl d) = Sum.inr r := by
      change Sum.map id φ₂.1 (Equiv.sumAssoc _ _ _ (Sum.inl (χ.1 (Sum.inl d)))) = _
      erw [hχl]
      exact congrArg Sum.inr hd
    set g := f ≫ invHom K
    let γ : Morphism.MarkedDiffeo (C.sum R).toMarkedSurface (D.sum (C₀.sum Q)).toMarkedSurface :=
      ⟨φ.1.trans κ.1.symm, φ.2.trans κ.2.symm⟩
    have hγ : Quot.mk _ γ = g.toMorphism.isotopyClass := by
      change _ = Morphism.compClass (Morphism.invClass K.toMorphism.isotopyClass)
        f.toMorphism.isotopyClass
      rw [← hκ, ← hφ]
      rfl
    have hγc : γ.1 (Sum.inl hC.toNonempty.some) = Sum.inl d := by
      change κ.1.symm (φ.1 (Sum.inl hC.toNonempty.some)) = _
      rw [hcase, ← hκd]
      exact κ.1.symm_apply_apply _
    obtain ⟨g₁, g₂, hg⟩ := exists_eq_sumHom g γ hγ ⟨d, hγc.symm⟩
    have hgI : Intertwines g (unionMap V W (I C) (extension V W I R))
        (unionMap V W (I D) (extension V W I (C₀.sum Q))) := by
      rw [hg]
      exact intertwines_sumHom (hn _ _ g₁ hC hPC) (hnat g₂ hR hPR)
    have h := hgI.comp hK
    rwa [Category.assoc, invHom_comp, Category.comp_id] at h

include hP hb hn hV hW in
/-- **The extension is natural.** -/
theorem extension_natural {X Y : Labeled Λ} (f : X ⟶ Y) (hX : P X.toMarkedSurface) :
    Intertwines f (extension V W I X) (extension V W I Y) :=
  intertwines_extension_of hP I hb hn
    (intertwines_extension_componentHom hP I hb hn hV hW _) f le_rfl hX

include hP hn in
/-- **The extension agrees with the family on connected surfaces.** -/
theorem extension_eq_of_connected {X : Labeled Λ}
    (hc : ConnectedSpace X.toMarkedSurface.surface.carrier) (hX : P X.toMarkedSurface) :
    extension V W I X = I X := by
  obtain ⟨C, R, j, φ, hC, hφ, hcount, hj⟩ := exists_intertwines_extension I X hc.toNonempty
  have hR : IsEmpty R.toMarkedSurface.surface.carrier := by
    refine (componentCount_eq_zero_iff _).1 ?_
    have := componentCount_eq_one X.toMarkedSurface
    omega
  rw [extension_of_isEmpty I hR] at hj
  obtain ⟨r, χ, hr, hχ, -⟩ := exists_rightHom C R
  have hPC : P C.toMarkedSurface := (hP.union_iff.1 (hP.of_diffeo
    (⟨φ.1.symm, φ.2.symm⟩ :
      Morphism.MarkedDiffeo X.toMarkedSurface (C.sum R).toMarkedSurface) hX)).1
  have h := (intertwines_right hR (I C) hr hχ).comp (hn C X (invHom r ≫ j) hC hPC)
  rw [← Category.assoc, comp_invHom, Category.id_comp] at h
  exact hj.unique h

include hP hb hn hV hW in
/-- **The extension is multiplicative.** -/
theorem extension_union {A B : Labeled Λ} (hA : P A.toMarkedSurface) (hB : P B.toMarkedSurface) :
    extension V W I (A.sum B) = unionMap V W (extension V W I A) (extension V W I B) := by
  induction hk : componentCount A.toMarkedSurface using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    have hAB : P (A.sum B).toMarkedSurface := hP.union_iff.2 ⟨hA, hB⟩
    by_cases hne : Nonempty A.toMarkedSurface.surface.carrier
    · obtain ⟨C, R, j, φ, hC, hφ, hcount, hj⟩ := exists_intertwines_extension I A hne
      obtain ⟨hPC, hPR⟩ := hP.union_iff.1 (hP.of_diffeo
        (⟨φ.1.symm, φ.2.symm⟩ :
          Morphism.MarkedDiffeo A.toMarkedSurface (C.sum R).toMarkedSurface) hA)
      have hRB := ih _ (by omega) hPR rfl
      have hm : Intertwines (invHom (Labeled.sumAssoc C R B) ≫ sumHom j (𝟙 B))
          (unionMap V W (I C) (extension V W I (R.sum B)))
          (unionMap V W (extension V W I A) (extension V W I B)) := by
        rw [hRB]
        exact (intertwines_sumAssoc _ _ _).invHom.comp
          (intertwines_sumHom hj (intertwines_id _))
      exact (intertwines_extension_componentHom hP I hb hn hV hW _ _ le_rfl hAB C (R.sum B) _
        hC).unique hm
    · have hA' := not_nonempty_iff.1 hne
      obtain ⟨r, χ, hr, hχ, -⟩ := exists_leftHom A B
      have h := intertwines_left hA' (extension V W I B) hr hχ
      rw [← extension_of_isEmpty I hA'] at h
      exact ((extension_natural hP I hb hn hV hW (invHom r) hB).unique h.invHom)

include hP hb in
/-- **The extension is bijective.** -/
theorem bijective_extension {X : Labeled Λ} (hX : P X.toMarkedSurface) :
    Bijective (extension V W I X) := by
  induction hk : componentCount X.toMarkedSurface using Nat.strong_induction_on generalizing X with
  | _ k ih =>
    by_cases hne : Nonempty X.toMarkedSurface.surface.carrier
    · obtain ⟨C, R, j, φ, hC, hφ, hcount, hj⟩ := exists_intertwines_extension I X hne
      obtain ⟨hPC, hPR⟩ := hP.union_iff.1 (hP.of_diffeo
        (⟨φ.1.symm, φ.2.symm⟩ :
          Morphism.MarkedDiffeo X.toMarkedSurface (C.sum R).toMarkedSurface) hX)
      exact hj.bijective (bijective_unionMap (hb C hC hPC) (ih _ (by omega) hPR rfl))
    · rw [extension_of_isEmpty I (not_nonempty_iff.1 hne)]
      exact (unitMap_spec (not_nonempty_iff.1 hne)).2

/-- A bijective, natural and multiplicative family carries units to units. -/
theorem eq_unitMap_of_union {X : Labeled Λ} (h : IsEmpty X.toMarkedSurface.surface.carrier)
    {J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A} (hJb : Bijective (J X))
    (hJn : ∀ f : X.sum X ⟶ X, Intertwines f (J (X.sum X)) (J X))
    (hJu : J (X.sum X) = unionMap V W (J X) (J X)) : J X = unitMap V W X := by
  obtain ⟨r, φ, hr, hφ, -⟩ := exists_rightHom X X
  have hv := unitVector_spec V X h
  have hw := unitVector_spec W X h
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' _ hw.1).1 (W.finrank_empty X h)
    (J X (unitVector V X h))
  have ht0 : t ≠ 0 := fun h0 => hv.1 (hJb.injective
    ((by rw [← ht, h0, zero_smul] : J X (unitVector V X h) = 0).trans (map_zero (J X)).symm))
  have e := hJn r ((V.unionIso X X).symm (unitVector V X h ⊗ₜ unitVector V X h))
  rw [hv.2.1 X r φ hr hφ, hJu, unionMap, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul,
    ← ht, TensorProduct.smul_tmul_smul, map_smul] at e
  change t • unitVector W X h = (W.map r).hom.hom ((t * t) • _) at e
  rw [map_smul] at e
  change t • unitVector W X h = (t * t) • W.map r _ at e
  rw [hw.2.1 X r φ hr hφ] at e
  have ht1 : t = 1 := mul_left_cancel₀ ht0
    ((smul_left_injective ℂ hw.1 e.symm).trans (mul_one t).symm)
  refine LinearMap.ext fun y => ?_
  obtain ⟨s, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hv.1).1 (V.finrank_empty X h) y
  rw [map_smul, map_smul, (unitMap_spec h).1, ← ht, ht1, one_smul]

include hP in
/-- **Uniqueness**: bijective, natural and multiplicative families which agree on the connected
surfaces of the class agree on the class. -/
theorem eq_of_eq_on_connected {J J' : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A}
    (hb₁ : ∀ A : Labeled Λ, P A.toMarkedSurface → Bijective (J A))
    (hb₂ : ∀ A : Labeled Λ, P A.toMarkedSurface → Bijective (J' A))
    (hn₁ : ∀ (A B : Labeled Λ) (f : A ⟶ B), P A.toMarkedSurface → P B.toMarkedSurface →
      Intertwines f (J A) (J B))
    (hn₂ : ∀ (A B : Labeled Λ) (f : A ⟶ B), P A.toMarkedSurface → P B.toMarkedSurface →
      Intertwines f (J' A) (J' B))
    (hu₁ : ∀ A B : Labeled Λ, P A.toMarkedSurface → P B.toMarkedSurface →
      J (A.sum B) = unionMap V W (J A) (J B))
    (hu₂ : ∀ A B : Labeled Λ, P A.toMarkedSurface → P B.toMarkedSurface →
      J' (A.sum B) = unionMap V W (J' A) (J' B))
    (heq : ∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
      P A.toMarkedSurface → J A = J' A)
    {X : Labeled Λ} (hX : P X.toMarkedSurface) : J X = J' X := by
  induction hk : componentCount X.toMarkedSurface using Nat.strong_induction_on generalizing X with
  | _ k ih =>
    by_cases hne : Nonempty X.toMarkedSurface.surface.carrier
    · obtain ⟨C, R, j, φ, hC, hj, -, hcount⟩ := exists_componentHom X hne.some
      have hCR : P (C.sum R).toMarkedSurface := hP.of_diffeo
        (⟨φ.1.symm, φ.2.symm⟩ :
          Morphism.MarkedDiffeo X.toMarkedSurface (C.sum R).toMarkedSurface) hX
      obtain ⟨hPC, hPR⟩ := hP.union_iff.1 hCR
      have h := hn₁ _ _ j hCR hX
      rw [hu₁ C R hPC hPR, heq C hC hPC, ih _ (by omega) hPR rfl, ← hu₂ C R hPC hPR] at h
      exact h.unique (hn₂ _ _ j hCR hX)
    · have h := not_nonempty_iff.1 hne
      rw [eq_unitMap_of_union h (hb₁ X hX) (fun f => hn₁ _ _ f (hP.union_iff.2 ⟨hX, hX⟩) hX)
          (hu₁ X X hX hX),
        eq_unitMap_of_union h (hb₂ X hX) (fun f => hn₂ _ _ f (hP.union_iff.2 ⟨hX, hX⟩) hX)
          (hu₂ X X hX hX)]

end FarTopology.ConformalBlocks.Comparison
