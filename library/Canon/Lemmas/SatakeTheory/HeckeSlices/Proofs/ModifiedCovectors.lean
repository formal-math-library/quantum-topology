import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FramedOnProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModifiedValues

/-!
# Covectors of the parameters from covectors at the source of a modification

Let a modification of a bundle over a field have the class of a loop over the ground field. It comes
from the modification of the whole family by this loop. So a covector at its source gives a covector
of the parameters, with the values of the former at the modifications of constant class. This stays
true over larger fields.

## Main result

* `SatakeTheory.HeckeSlices.exists_hasModifiedValues`: there is such a covector of the parameters.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open SatakeTheory.Transforms (schemePoints affinePoints universalHom universalHom_comp)

namespace SatakeTheory.HeckeSlices

section Universal

variable {k : Type u} [Field k] {R : CommAlgCat.{u} k} {y z : (affinePoints R).obj}

/-- A tangent vector at a point of an affine scheme, as one at the universal point. -/
def universalTangent {q : R ⟶ (affinePoints R).p.obj y} (hq : (universalHom y).1 = q)
    {w : (affinePoints R).obj} (h : w ⟶ y) : tangentVectors ((affinePoints R).p.map h).hom
      →ₗ[(affinePoints R).p.obj y] tangentVectors q.hom where
  toFun D := ⟨D.1 ∘ₗ (universalHom w).1.hom.toLinearMap,
    DerivedGeometry.comp_mem_tangentVectors _ D.2 fun a => by
      rw [← hq, ← universalHom_comp h]
      rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Covectors of an affine scheme** are functionals on the tangent vectors at the universal
point. -/
def covectorOf {q : R ⟶ (affinePoints R).p.obj y} (hq : (universalHom y).1 = q)
    (ℓ : tangentVectors q.hom →ₗ[(affinePoints R).p.obj y] (affinePoints R).p.obj y) :
    Covector y where
  toFun _ h := ℓ ∘ₗ universalTangent hq h
  map_comp _ _ m _ D := congrArg ℓ (Subtype.ext (LinearMap.ext fun a => congrArg D.1
    (congrArg (fun f => f.1.hom a) (universalHom_comp m))))

/-- Functionals that extend each other give covectors that do so. -/
theorem isExtension_covectorOf {e : y ⟶ z} {q : R ⟶ (affinePoints R).p.obj y}
    (hq : (universalHom y).1 = q) {q' : R ⟶ (affinePoints R).p.obj z}
    (hq' : (universalHom z).1 = q')
    {ℓ : tangentVectors q.hom →ₗ[(affinePoints R).p.obj y] (affinePoints R).p.obj y}
    {ℓ' : tangentVectors q'.hom →ₗ[(affinePoints R).p.obj z] (affinePoints R).p.obj z}
    (h : ∀ (D : tangentVectors q.hom) (E : tangentVectors q'.hom),
      (∀ a, E.1 a = e.1.hom (D.1 a)) → ℓ' E = e.1.hom (ℓ D)) :
    (covectorOf hq ℓ).IsExtension e (covectorOf hq' ℓ') := fun _ _ _ _ hE => h _ _ fun _ => hE _

/-- The map from the universal point that a point gives. -/
theorem universalHom_eq {q : R ⟶ (affinePoints R).p.obj y} (hq : testHom q = y.2) :
    (universalHom y).1 = q := by
  refine Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ?_)
  exact (Category.comp_id _).symm.trans ((universalHom y).2.trans hq.symm)

/-- The values at the universal point. -/
theorem covectorOf_toFun {q : R ⟶ (affinePoints R).p.obj y} (hq : (universalHom y).1 = q)
    (ℓ : tangentVectors q.hom →ₗ[(affinePoints R).p.obj y] (affinePoints R).p.obj y)
    (g : Transforms.universalPoint R ⟶ y) {D : tangentVectors ((affinePoints R).p.map g).hom}
    {E : tangentVectors q.hom} (h : D.1 = E.1) : (covectorOf hq ℓ).toFun g D = ℓ E :=
  congrArg ℓ (Subtype.ext (LinearMap.ext fun a => (congrArg (fun f => D.1 (f.hom a))
    (Transforms.universalHom_universalPoint R)).trans (LinearMap.congr_fun h a)))

end Universal

/-- Covectors of the stack of bundles that extend each other have such values on families. -/
theorem familyValue_of_isExtension {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] {R A B : CommAlgCat.{u} k} {F : SchemeTorsor G (X ⊗ testScheme R)}
    {P : SchemeTorsor G (X ⊗ testScheme A)} {P' : SchemeTorsor G (X ⊗ testScheme B)} {q : R ⟶ A}
    {q' : R ⟶ B} {f : A ⟶ B} (hf : q ≫ f = q') {n : MapOver (X ◁ testHom q) P F}
    {m : MapOver (X ◁ testHom f) P' P} {n' : MapOver (X ◁ testHom q') P' F}
    (h : m.hom ≫ n.hom = n'.hom) {η : Covector (X := bunStack X G) (bunPoint A P)}
    {η' : Covector (X := bunStack X G) (bunPoint B P')} (hη : η.IsExtension (bunHom f m) η')
    {D : tangentVectors q.hom} {E : tangentVectors q'.hom} (hE : ∀ a, E.1 a = f.hom (D.1 a)) :
    familyValue η' n' E = f.hom (familyValue η n D) := by
  subst hf
  have e : bunHom q n ≫ bunHom f m = bunHom (q ≫ f) n' := BunPoint.Hom.ext rfl h
  exact (Covector.toFun_congr η' e (D := ⟨E.1, E.2⟩) (D' := E) rfl).symm.trans
    (hη (bunHom q n) D ⟨E.1, E.2⟩ hE)

section Off

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [GrpObj G] {I R A B : Type u} [Fintype I] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {M₀ : Modification R x P}
  {M : Modification A x P} {M' : Modification B x P}

/-- Maps of sources of modifications off the graph compose. -/
private theorem off_comp {g : A →ₐ[k] B} {hg : g.comp M.map = M'.map}
    {m : MapOver (X ◁ algHomEquivSpec g) M'.source M.source}
    (hm : M'.off.hom ≫ m.hom = (offMap x P hg).hom ≫ M.off.hom) {h : M.map.comp M₀.map = M.map}
    {n : MapOver (X ◁ algHomEquivSpec M.map) M.source M₀.source}
    (hn : M.off.hom ≫ n.hom = (offMap x P h).hom ≫ M₀.off.hom)
    {h' : M'.map.comp M₀.map = M'.map} :
    M'.off.hom ≫ m.hom ≫ n.hom = (offMap x P h').hom ≫ M₀.off.hom := by
  have key : ∀ {f : R →ₐ[k] B} (e : g.comp M.map = f) (h'' : f.comp M₀.map = M'.map),
      (offMap x P hg).hom ≫ (offMap x P h).hom = (offMap x P h'').hom := by
    rintro _ rfl h''
    exact Modification.offMap_comp h hg h''
  rw [reassoc_of% hm, hn, ← Category.assoc, key hg h']

end Off

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]

/-- The class of a loop over the ground field. -/
private def constantClass (g : LoopGroup k H k) (A : CommAlgCat.{u} k) :
    (torsorGrassmannian (hopfGroup k H)).obj A :=
  loopTorsorClass k H A (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k A)) g)

omit [IsAlgClosed k] in
/-- The classes of a loop over the ground field are natural. -/
private theorem map_constantClass (g : LoopGroup k H k) {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    (torsorGrassmannian (hopfGroup k H)).map f (constantClass g A) = constantClass g B := by
  let u (A : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k A)
  have hu : u A ≫ f = u B := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  refine (AlgebraicGeometry.map_loopTorsorClass k H f _).trans (congrArg (loopTorsorClass k H B) ?_)
  change (loopGroupPresheaf k H).map f ((loopGroupPresheaf k H).map (u A) g) =
    (loopGroupPresheaf k H).map (u B) g
  rw [← hu, Functor.map_comp]
  rfl

variable {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {R : CommAlgCat.{u} k} {x : specOver R ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  (σ : DiscFrame hV hs hx P)

omit [Algebra.FinitePresentation k H] in
/-- Maps of sources of modifications are determined off the graph. -/
private theorem comp_hom_eq {A B : CommAlgCat.{u} k} {M₀ : Modification R (oneTuple x) P}
    {M : Modification A (oneTuple x) P} {M' : Modification B (oneTuple x) P} {g : A ⟶ B}
    {hg : g.hom.comp M.map = M'.map} {m : MapOver (X ◁ testHom g) M'.source M.source}
    (hm : M'.off.hom ≫ m.hom = (offMap (oneTuple x) P hg).hom ≫ M.off.hom)
    {h : M.map.comp M₀.map = M.map} {n : MapOver (X ◁ algHomEquivSpec M.map) M.source M₀.source}
    (hn : M.off.hom ≫ n.hom = (offMap (oneTuple x) P h).hom ≫ M₀.off.hom)
    {h' : M'.map.comp M₀.map = M'.map}
    {n' : MapOver (X ◁ algHomEquivSpec M'.map) M'.source M₀.source}
    (hn' : M'.off.hom ≫ n'.hom = (offMap (oneTuple x) P h').hom ≫ M₀.off.hom) :
    m.hom ≫ n.hom = n'.hom := by
  have hw : (X ◁ testHom g) ≫ X ◁ algHomEquivSpec M.map = X ◁ algHomEquivSpec M'.map := by
    rw [← hg, algHomEquivSpec_comp, MonoidalCategory.whiskerLeft_comp]
    rfl
  exact congrArg MapOver.hom (LanglandsSpectral.mapOver_eq_of_hasGlueCharts (hasGlueCharts_discι _)
    M'.off (m := m.compOver n hw) (m' := n') ((off_comp hm hn).trans hn'.symm))

variable {A B : CommAlgCat.{u} k} {g : LoopGroup k H k} {M₀ : Modification R (oneTuple x) P}

/-- A modification of constant class comes from the one over the whole base. -/
private theorem isPush_constantClass (hM₀ : M₀.map = AlgHom.id k R)
    (h₀ : modificationClass σ M₀ = constantClass g R) {N : Modification A (oneTuple x) P}
    (hN : modificationClass σ N = constantClass g A) : Modification.IsPush N.map M₀ N := by
  refine isPush_of_map_modificationClass σ (CommAlgCat.ofHom N.map) ?_ ?_
  · rw [hM₀]
    exact AlgHom.comp_id _
  · rw [h₀, hN]
    exact map_constantClass g _

/-- The value at a modification of constant class over the dual numbers. -/
private theorem deformationValue_eq_familyValue (hM₀ : M₀.map = AlgHom.id k R)
    (h₀ : modificationClass σ M₀ = constantClass g R) {M : Modification A (oneTuple x) P}
    (hM : modificationClass σ M = constantClass g A)
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint A M.source))
    {h : M.map.comp M₀.map = M.map}
    {n : MapOver (X ◁ testHom (CommAlgCat.ofHom M.map)) M.source M₀.source}
    (hn : M.off.hom ≫ n.hom = (offMap (oneTuple x) P h).hom ≫ M₀.off.hom)
    {M' : Modification (dual A) (oneTuple x) P} (hc : modificationClass σ M' =
      (torsorGrassmannian (hopfGroup k H)).map (dualι A) (modificationClass σ M))
    {hp : (dualπ A).hom.comp M'.map = M.map}
    {m : MapOver (X ◁ testHom (dualπ A)) M.source M'.source}
    (hm : M.off.hom ≫ m.hom = (offMap (oneTuple x) P hp).hom ≫ M'.off.hom) :
    deformationValue η m = familyValue (q := CommAlgCat.ofHom M.map) η n
      (dualTangent (CommAlgCat.ofHom M'.map) (CommAlgCat.hom_ext hp)) := by
  obtain ⟨hN, N, hN'⟩ := isPush_constantClass σ hM₀ h₀ (N := M')
    (hc.trans ((congrArg _ hM).trans (map_constantClass g _)))
  exact deformationValue_eq η m (CommAlgCat.ofHom M'.map) N _ (comp_hom_eq hm hN' hn)

/-- The covector of the parameters that a covector at the source of a modification of constant class
gives has its values. -/
private theorem hasModifiedValues_covectorOf (hM₀ : M₀.map = AlgHom.id k R)
    (h₀ : modificationClass σ M₀ = constantClass g R) {y : (schemePoints (testScheme R)).obj}
    {M : Modification y.1 (oneTuple x) P} (hM : modificationClass σ M = constantClass g y.1)
    (hy : (universalHom y).1 = CommAlgCat.ofHom M.map)
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M.source))
    {h : M.map.comp M₀.map = M.map}
    {n : MapOver (X ◁ testHom (CommAlgCat.ofHom M.map)) M.source M₀.source}
    (hn : M.off.hom ≫ n.hom = (offMap (oneTuple x) P h).hom ≫ M₀.off.hom) :
    HasModifiedValues σ (covectorOf hy (familyValue η n)) η := by
  intro f d hd M' hM' hc hp m hm
  subst hM'
  rw [deformationValue_eq_familyValue σ hM₀ h₀ hM η hn hc hm]
  exact covectorOf_toFun hy (familyValue η n) f rfl

/-- **Covectors of the parameters from covectors at the source** of a modification by a loop over
the ground field; they keep this property over larger fields. -/
theorem exists_hasModifiedValues [Algebra.Smooth k R] {y : (schemePoints (testScheme R)).obj}
    (hy : IsField y.1) {M : Modification y.1 (oneTuple x) P}
    (hM : testHom (CommAlgCat.ofHom M.map) = y.2) {g : LoopGroup k H k}
    (hg : modificationClass σ M = loopTorsorClass k H y.1
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k y.1)) g))
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M.source)) :
    ∃ ξ : Covector y, ∀ ⦃z⦄ (e : y ⟶ z) ⦃ξ' : Covector z⦄, ξ.IsExtension e ξ' →
      ∀ ⦃M' : Modification z.1 (oneTuple x) P⦄ (h : e.1.hom.comp M.map = M'.map)
        (m : MapOver (X ◁ testHom e.1) M'.source M.source),
        M'.off.hom ≫ m.hom = (offMap (oneTuple x) P h).hom ≫ M.off.hom →
        ∀ ⦃η' : Covector (X := bunStack X (hopfGroup k H)) (bunPoint z.1 M'.source)⦄,
          η.IsExtension (bunHom _ m) η' → HasModifiedValues σ ξ' η' := by
  obtain ⟨M₀, hM₀, h₀⟩ := exists_modificationClass_eq σ (A := R) (AlgHom.id k R)
    (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) g)
  obtain ⟨hM₁, n₀, hn₀⟩ := isPush_constantClass σ hM₀ h₀ hg
  refine ⟨covectorOf (universalHom_eq hM) (familyValue (q := CommAlgCat.ofHom M.map) η n₀),
    fun z e ξ' hξ' M' h m hm η' hη' => ?_⟩
  have hcM' : modificationClass σ M' = constantClass g z.1 :=
    (map_modificationClass σ e.1 ⟨h, m, hm⟩).symm.trans
      ((congrArg _ hg).trans (map_constantClass g e.1))
  obtain ⟨hM₂, n', hn'⟩ := isPush_constantClass σ hM₀ h₀ hcM'
  have h' : CommAlgCat.ofHom M.map ≫ e.1 = CommAlgCat.ofHom M'.map := CommAlgCat.hom_ext h
  have hz : (universalHom z).1 = CommAlgCat.ofHom M'.map :=
    (congrArg Subtype.val (universalHom_comp e)).symm.trans
      ((congrArg (· ≫ e.1) (universalHom_eq hM)).trans h')
  have key : ξ' = covectorOf hz (familyValue η' n') := by
    have : Algebra.Smooth k ((affinePoints R).p.obj (Transforms.universalPoint R)) :=
      inferInstanceAs (Algebra.Smooth k R)
    exact hξ'.unique (Transforms.hasFibreProducts_schemePoints _)
      (Transforms.hasInfinitesimalLifting_universalPoint R) (universalHom y) hy
      (isExtension_covectorOf _ _ fun D E hE =>
        familyValue_of_isExtension h' (comp_hom_eq hm hn₀ hn') hη' hE)
  rw [key]
  exact hasModifiedValues_covectorOf σ hM₀ h₀ hcM' _ η' hn'

end SatakeTheory.HeckeSlices

end
