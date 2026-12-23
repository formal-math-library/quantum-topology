/-
The components of a modular functor along a glueing of two marked surfaces.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Transport
import Mathlib.Algebra.Module.Projective

/-!
# Components along a glueing of two surfaces

When two labelled marked surfaces are glued at a point of each, the space of the glued surface
maps onto the tensor product of their spaces: the summand of the label at the first point,
followed by the isomorphism of the disjoint union.  Over all labels these components are a
coordinate system, and they are natural in the morphisms of the two surfaces.

## Main definitions and results

* `FarTopology.ConformalBlocks.IsPairLabelling`: the labels of the three surfaces correspond.
* `FarTopology.ConformalBlocks.pairComponent`: the component;
  `FarTopology.ConformalBlocks.pairEmbedding`: its inverse on the summand.
* `FarTopology.ConformalBlocks.IsPairCompatible`: maps of the three spaces commute with the
  components up to a factor.
* `FarTopology.ConformalBlocks.pairComponent_natural`: naturality.
* `FarTopology.ConformalBlocks.surjective_pairComponent`,
  `FarTopology.ConformalBlocks.eq_zero_of_pairComponent`,
  `FarTopology.ConformalBlocks.pairEmbedding_ext`: the coordinates.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ]
  {A B Z : Labeled Λ} {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2)
      (sumInl A.toMarkedSurface B.toMarkedSurface a :
        (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (sumInr A.toMarkedSurface B.toMarkedSurface b :
        (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier))}

/-- The labels of two surfaces and of their glueing at a point of each correspond: the second
point carries the dual of the label of the first, every other point the label of its image. -/
def IsPairLabelling
    (G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
      Z.toMarkedSurface) : Prop :=
  ∀ x, G.label Z.label (A.label a) x = (A.sum B).label x

variable
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}

/-- The second point carries the dual of the label of the first. -/
theorem IsPairLabelling.label_right (h : IsPairLabelling G) :
    B.label b = LabelSet.dual (A.label a) :=
  (h (sumInr _ _ b)).symm.trans (G.label_right _ _)

/-- The identity, from the summand of the first label to the disjoint union. -/
def pairHom (h : IsPairLabelling G) :
    Labeled.mk _ (G.label Z.label (A.label a)) ⟶ A.sum B :=
  ⟨Morphism.id (A.toMarkedSurface.union B.toMarkedSurface),
    Morphism.preservesLabels_of_mk
      ⟨Diffeomorph.refl (𝓡 2) (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier ∞,
        Morphism.isMarkedDiffeo_refl _⟩ rfl fun x => (h x).symm⟩

variable [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- **The component of a glueing of two surfaces**: the summand of the label at the first point,
read in the tensor product of the spaces of the two surfaces. -/
def pairComponent (h : IsPairLabelling G) : V.obj Z →ₗ[ℂ] V.obj A ⊗[ℂ] V.obj B :=
  (V.unionIso A B).toLinearMap ∘ₗ (V.map (pairHom h)).hom.hom ∘ₗ
    DirectSum.component ℂ Λ
        (fun μ => V.obj (Labeled.mk (A.toMarkedSurface.union B.toMarkedSurface)
          (G.label Z.label μ))) (A.label a) ∘ₗ
      (V.glueIso G Z.label).toLinearMap

/-- The value of the component. -/
theorem pairComponent_apply (h : IsPairLabelling G) (x : V.obj Z) :
    pairComponent V h x =
      V.unionIso A B (V.map (pairHom h) (V.glueIso G Z.label x (A.label a))) :=
  rfl

variable {V}

/-- Maps of the three spaces commute with the components, up to the factor `t`. -/
def IsPairCompatible {W : BordismB.ModularFunctor Λ} (h : IsPairLabelling G) (t : ℂ)
    (fA : V.obj A →ₗ[ℂ] W.obj A) (fB : V.obj B →ₗ[ℂ] W.obj B) (fZ : V.obj Z →ₗ[ℂ] W.obj Z) :
    Prop :=
  ∀ x, pairComponent W h (fZ x) = t • TensorProduct.map fA fB (pairComponent V h x)

variable (V) in
open Classical in
/-- A tensor as the vector of the glued surface with this one component. -/
def pairEmbedding (h : IsPairLabelling G) : V.obj A ⊗[ℂ] V.obj B →ₗ[ℂ] V.obj Z :=
  (V.glueIso G Z.label).symm.toLinearMap ∘ₗ
    DirectSum.lof ℂ Λ
        (fun μ => V.obj (Labeled.mk (A.toMarkedSurface.union B.toMarkedSurface)
          (G.label Z.label μ))) (A.label a) ∘ₗ
      (LinearEquiv.ofBijective (V.map (pairHom h)).hom.hom
          (bijective_map V _)).symm.toLinearMap ∘ₗ
        (V.unionIso A B).symm.toLinearMap

/-- The component of an embedded tensor is the tensor. -/
theorem pairComponent_pairEmbedding (h : IsPairLabelling G) (y : V.obj A ⊗[ℂ] V.obj B) :
    pairComponent V h (pairEmbedding V h y) = y := by
  classical
  refine (pairComponent_apply V h _).trans ?_
  refine (congrArg (fun w => V.unionIso A B (V.map (pairHom h) (w (A.label a))))
    ((V.glueIso G Z.label).apply_symm_apply _)).trans ?_
  rw [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  refine (congrArg (V.unionIso A B) ?_).trans ((V.unionIso A B).apply_symm_apply y)
  exact LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective (V.map (pairHom h)).hom.hom (bijective_map V _)) _

/-- **Every tensor is a component.** -/
theorem surjective_pairComponent (h : IsPairLabelling G) :
    Function.Surjective (pairComponent V h) := fun y => ⟨_, pairComponent_pairEmbedding h y⟩

section Relabel

variable (A : Labeled Λ) (a : A.toMarkedSurface.points) (μ : Λ)

open Classical in
/-- The surface with the label `μ` at the point `a` and the old labels elsewhere. -/
def relabel : Labeled Λ :=
  Labeled.mk A.toMarkedSurface (Function.update A.label a μ)

omit [LabelSet Λ] [Finite Λ] in
/-- The label at the relabelled point. -/
theorem relabel_label_self : (relabel A a μ).label a = μ := by
  classical
  exact Function.update_self a μ A.label

omit [LabelSet Λ] [Finite Λ] in
/-- The labels elsewhere. -/
theorem relabel_label_of_ne {x : A.toMarkedSurface.points} (h : x ≠ a) :
    (relabel A a μ).label x = A.label x := by
  classical
  exact Function.update_of_ne h μ A.label

omit [LabelSet Λ] [Finite Λ] in
/-- Relabelling by the old label changes nothing. -/
theorem relabel_self : relabel A a (A.label a) = A := by
  classical
  rcases A with ⟨S, l⟩
  exact congrArg (Sigma.mk S) (Function.update_eq_self a l)

end Relabel

omit [Finite Λ] in
/-- The labels correspond for every label at the first point. -/
theorem IsPairLabelling.relabel (h : IsPairLabelling G) (μ : Λ) :
    IsPairLabelling (A := relabel A a μ) (B := relabel B b (LabelSet.dual μ)) (Z := Z) G := by
  intro x
  show G.label Z.label ((FarTopology.ConformalBlocks.relabel A a μ).label a) x = _
  rw [relabel_label_self]
  by_cases hp : x = sumInl _ _ a
  · subst hp
    exact (G.label_left _ _).trans (relabel_label_self A a μ).symm
  by_cases hq : x = sumInr _ _ b
  · subst hq
    exact (G.label_right _ _).trans (relabel_label_self B b _).symm
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hp hq
  refine (G.label_collapse Z.label μ y x hy).trans
    (((G.label_collapse Z.label (A.label a) y x hy).symm.trans (h x)).trans ?_)
  obtain ⟨(u | u), hu⟩ := x
  · exact (relabel_label_of_ne A a μ (x := ⟨u, Finset.inl_mem_disjSum.1 hu⟩) fun e => hp
      (Subtype.ext (congrArg Sum.inl (congrArg Subtype.val e)))).symm
  · exact (relabel_label_of_ne B b _ (x := ⟨u, Finset.inr_mem_disjSum.1 hu⟩) fun e => hq
      (Subtype.ext (congrArg Sum.inr (congrArg Subtype.val e)))).symm

/-- Maps of summands of equal labels at the first point. -/
theorem map_pairHom_eq_zero_iff (h : IsPairLabelling G)
    (y : V.obj (Labeled.mk _ (G.label Z.label (A.label a)))) :
    V.unionIso A B (V.map (pairHom h) y) = 0 ↔ y = 0 := by
  rw [LinearEquiv.map_eq_zero_iff]
  exact map_eq_zero_iff _ (bijective_map V (pairHom h)).injective

/-- **The components are coordinates**: a vector all of whose components vanish vanishes. -/
theorem eq_zero_of_pairComponent (h : IsPairLabelling G) {x : V.obj Z}
    (hx : ∀ μ, pairComponent V (h.relabel μ) x = 0) : x = 0 := by
  have key : ∀ μ, V.glueIso G Z.label x μ = 0 := fun μ => by
    have h' := (map_pairHom_eq_zero_iff (h.relabel μ) _).1
      ((pairComponent_apply V (h.relabel μ) x).symm.trans (hx μ))
    have e : (FarTopology.ConformalBlocks.relabel A a μ).label a = μ := relabel_label_self A a μ
    revert h'
    generalize (FarTopology.ConformalBlocks.relabel A a μ).label a = ν at e ⊢
    subst e
    exact id
  exact (V.glueIso G Z.label).map_eq_zero_iff.1 (DFinsupp.ext key)

/-- An embedded tensor has no component of another label. -/
theorem pairComponent_pairEmbedding_of_ne (h : IsPairLabelling G) {μ : Λ} (hμ : μ ≠ A.label a)
    (y : V.obj (FarTopology.ConformalBlocks.relabel A a μ) ⊗[ℂ]
      V.obj (FarTopology.ConformalBlocks.relabel B b (LabelSet.dual μ))) :
    pairComponent V h (pairEmbedding V (h.relabel μ) y) = 0 := by
  classical
  refine (pairComponent_apply V h _).trans ((map_pairHom_eq_zero_iff h _).2 ?_)
  refine (congrArg (fun w => w (A.label a)) ((V.glueIso G Z.label).apply_symm_apply _)).trans ?_
  rw [LinearMap.comp_apply, DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne _ _ _ (by
    rw [relabel_label_self A a μ]
    exact hμ.symm)

open Classical in
/-- The summand of the first label consists of embedded tensors. -/
theorem exists_pairEmbedding_eq (h : IsPairLabelling G)
    (z : V.obj (Labeled.mk _ (G.label Z.label (A.label a)))) :
    ∃ y, pairEmbedding V h y = (V.glueIso G Z.label).symm (DirectSum.lof ℂ Λ
      (fun μ => V.obj (Labeled.mk (A.toMarkedSurface.union B.toMarkedSurface)
        (G.label Z.label μ))) (A.label a) z) := by
  refine ⟨V.unionIso A B (V.map (pairHom h) z), ?_⟩
  show (V.glueIso G Z.label).symm (DirectSum.lof ℂ Λ _ _ ((LinearEquiv.ofBijective
    (V.map (pairHom h)).hom.hom (bijective_map V _)).symm
      ((V.unionIso A B).symm (V.unionIso A B (V.map (pairHom h) z))))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (fun w => (V.glueIso G Z.label).symm (DirectSum.lof ℂ Λ _ _ w))
    (LinearEquiv.symm_apply_apply
      (LinearEquiv.ofBijective (V.map (pairHom h)).hom.hom (bijective_map V _)) z)

/-- **Maps which agree on the embedded tensors agree.** -/
theorem pairEmbedding_ext (h : IsPairLabelling G) {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : V.obj Z →ₗ[ℂ] M}
    (hfg : ∀ μ y, f (pairEmbedding V (h.relabel μ) y) = g (pairEmbedding V (h.relabel μ) y)) :
    f = g := by
  classical
  refine LinearMap.ext fun x => ?_
  rw [← (V.glueIso G Z.label).symm_apply_apply x]
  generalize V.glueIso G Z.label x = w
  induction w using DirectSum.induction_on with
  | zero =>
    rw [LinearEquiv.map_zero]
    exact (map_zero f).trans (map_zero g).symm
  | add u v hu hv =>
    rw [LinearEquiv.map_add]
    exact (map_add f _ _).trans ((congrArg₂ (· + ·) hu hv).trans (map_add g _ _).symm)
  | of μ z =>
    have key : ∀ z, f ((V.glueIso G Z.label).symm (DirectSum.lof ℂ Λ (fun μ => V.obj (Labeled.mk
          (A.toMarkedSurface.union B.toMarkedSurface) (G.label Z.label μ)))
          ((FarTopology.ConformalBlocks.relabel A a μ).label a) z)) =
        g ((V.glueIso G Z.label).symm (DirectSum.lof ℂ Λ (fun μ => V.obj (Labeled.mk
          (A.toMarkedSurface.union B.toMarkedSurface) (G.label Z.label μ)))
          ((FarTopology.ConformalBlocks.relabel A a μ).label a) z)) := fun z => by
      obtain ⟨y, hy⟩ := exists_pairEmbedding_eq (V := V) (h.relabel μ) z
      exact (congrArg f hy.symm).trans ((hfg μ y).trans (congrArg g hy))
    rw [relabel_label_self A a μ] at key
    exact key z

section Natural

variable {A' B' Z' : Labeled Λ} {a' : A'.toMarkedSurface.points} {b' : B'.toMarkedSurface.points}
  {c' : Module.RaySpace (TangentSpace (𝓡 2)
      (sumInl A'.toMarkedSurface B'.toMarkedSurface a' :
        (A'.toMarkedSurface.union B'.toMarkedSurface).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (sumInr A'.toMarkedSurface B'.toMarkedSurface b' :
        (A'.toMarkedSurface.union B'.toMarkedSurface).surface.carrier))}
  {G' : (A'.toMarkedSurface.union B'.toMarkedSurface).Glueing (sumInl _ _ a') (sumInr _ _ b') c'
    Z'.toMarkedSurface}

omit [LabelSet Λ] [Finite Λ] in
/-- The disjoint union of two morphisms of labelled marked surfaces preserves the labels. -/
theorem preservesLabels_sum (f : A ⟶ A') (g : B ⟶ B') :
    (Morphism.sum f.toMorphism g.toMorphism).PreservesLabels (A.sum B).label (A'.sum B').label := by
  obtain ⟨⟨cf, s⟩, hf⟩ := f
  obtain ⟨⟨cg, t⟩, hg⟩ := g
  induction cf using Quot.ind with | mk φ => ?_
  induction cg using Quot.ind with | mk ψ => ?_
  refine Morphism.preservesLabels_of_mk (φ.sum ψ) rfl ?_
  rintro ⟨(u | u), hu⟩
  · exact hf φ rfl ⟨u, Finset.inl_mem_disjSum.1 hu⟩
  · exact hg ψ rfl ⟨u, Finset.inr_mem_disjSum.1 hu⟩

/-- **Components are natural** in the morphisms of the two surfaces. -/
theorem pairComponent_natural (h : IsPairLabelling G) (h' : IsPairLabelling G') (f : A ⟶ A')
    (g : B ⟶ B') (k : Z ⟶ Z') (hA : A'.label a' = A.label a)
    (hk : G.IsGluedMorphism G' (Morphism.sum f.toMorphism g.toMorphism) k.toMorphism)
    (x : V.obj Z) :
    pairComponent V h' (V.map k x) =
      TensorProduct.map (V.map f).hom.hom (V.map g).hom.hom (pairComponent V h x) := by
  let fs : A.sum B ⟶ A'.sum B' := ⟨_, preservesLabels_sum f g⟩
  let F : ∀ μ, Labeled.mk _ (G.label Z.label μ) ⟶ Labeled.mk _ (G'.label Z'.label μ) := fun μ =>
    ⟨Morphism.sum f.toMorphism g.toMorphism,
      preservesLabels_of_isGluedMorphism hk k.preservesLabels μ⟩
  have hF : F (A.label a) ≫
      eqToHom (congrArg (fun μ => Labeled.mk _ (G'.label Z'.label μ)) hA.symm) ≫
      pairHom h' = pairHom h ≫ fs := by
    have key : ∀ ν (e : A.label a = ν) (j : Labeled.mk _ (G'.label Z'.label ν) ⟶ A'.sum B'),
        j.toMorphism = Morphism.id _ →
        F (A.label a) ≫ eqToHom (congrArg (fun μ => Labeled.mk _ (G'.label Z'.label μ)) e) ≫ j =
          pairHom h ≫ fs := by
      rintro ν rfl j hj
      rw [eqToHom_refl, Category.id_comp]
      refine Labeled.Hom.ext ?_
      show j.toMorphism.comp (Morphism.sum f.toMorphism g.toMorphism) =
        (Morphism.sum f.toMorphism g.toMorphism).comp (Morphism.id _)
      rw [hj, Morphism.comp_id]
      exact Morphism.id_comp _
    exact key _ hA.symm _ rfl
  rw [pairComponent_apply, pairComponent_apply,
    ← V.unionIso_map f g fs rfl (V.map (pairHom h) (V.glueIso G Z.label x (A.label a))),
    ← map_comp_apply, ← hF, map_comp_apply, map_comp_apply]
  congr 2
  have h1 := V.glueIso_map G G' Z.label Z'.label k F (fun _ => hk) x
  clear hF
  generalize A'.label a' = ν at hA ⊢
  subst hA
  rw [eqToHom_refl, V.map_id]
  exact h1 _

/-- **Embeddings are natural** in the morphisms of the two surfaces. -/
theorem pairEmbedding_natural (h : IsPairLabelling G) (h' : IsPairLabelling G') (f : A ⟶ A')
    (g : B ⟶ B') (k : Z ⟶ Z') (hA : A'.label a' = A.label a)
    (hk : G.IsGluedMorphism G' (Morphism.sum f.toMorphism g.toMorphism) k.toMorphism)
    (y : V.obj A ⊗[ℂ] V.obj B) :
    V.map k (pairEmbedding V h y) =
      pairEmbedding V h' (TensorProduct.map (V.map f).hom.hom (V.map g).hom.hom y) := by
  classical
  have hc := pairComponent_natural (V := V) h h' f g k hA hk (pairEmbedding V h y)
  rw [pairComponent_pairEmbedding] at hc
  rw [← hc]
  refine (V.glueIso G' Z'.label).injective (DFinsupp.ext fun κ => ?_)
  let F : ∀ μ, Labeled.mk _ (G.label Z.label μ) ⟶ Labeled.mk _ (G'.label Z'.label μ) := fun μ =>
    ⟨Morphism.sum f.toMorphism g.toMorphism,
      preservesLabels_of_isGluedMorphism hk k.preservesLabels μ⟩
  by_cases hκ : κ = A'.label a'
  · subst hκ
    refine ((bijective_map V (pairHom h')).injective ((V.unionIso A' B').injective ?_))
    exact (pairComponent_apply V h' _).symm.trans
      ((pairComponent_pairEmbedding h' _).symm.trans (pairComponent_apply V h' _))
  · refine (V.glueIso_map G G' Z.label Z'.label k F (fun _ => hk) _ κ).trans ?_
    have h1 : V.glueIso G Z.label (pairEmbedding V h y) κ = 0 := by
      refine (congrArg (fun w => w κ) ((V.glueIso G Z.label).apply_symm_apply _)).trans ?_
      rw [LinearMap.comp_apply, DirectSum.lof_eq_of]
      exact DirectSum.of_eq_of_ne _ _ _ (hA ▸ hκ)
    rw [h1, map_zero]
    refine Eq.symm ((congrArg (fun w => w κ) ((V.glueIso G' Z'.label).apply_symm_apply _)).trans ?_)
    rw [LinearMap.comp_apply, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ hκ

end Natural

end FarTopology.ConformalBlocks
