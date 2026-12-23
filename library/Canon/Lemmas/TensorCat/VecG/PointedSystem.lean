import Canon.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.PointedVecG
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.TensorCat.Functor
import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.Basic

/-!
# Braided fusion categories with a strict system of invertible representatives

A braided fusion category whose simple objects are represented by objects `x g`, indexed by an
abelian group, with strictly associative isomorphisms `x g ⊗ x h ≅ x (g * h)` on which
the braiding acts by the scalars `c g h` of an abelian 3-cocycle `(1, c)`, is braided
equivalent to the graded vector spaces with that braiding:
`TensorCat.isBraidedEquivalent_vecG_of_pointedSystem`.

The equivalence is the functor `PointedCenter.GroupFamily.vecFunctor` of the group family made
of the objects `x g`; it is braided because its tensorator intertwines the braiding with the
monomial matrix of the scalars (`PointedCenter.GroupFamily.tensorator_comp_matHom_braiding`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

namespace PointedCenter

namespace GroupFamily

universe w v u u₁

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {G : Type w} [CommGroup G] (P : GroupFamily k D G)

/-- If the chosen isomorphisms of a group family are strictly associative, its associativity
scalars are all one. -/
theorem ω_eq_one_of_assoc
    (hassoc : ∀ g h l : G, (P.mulIso g h).hom ▷ P.obj l ≫ (P.mulIso (g * h) l).hom =
      (α_ (P.obj g) (P.obj h) (P.obj l)).hom ≫ P.obj g ◁ (P.mulIso h l).hom ≫
        (P.mulIso g (h * l)).hom ≫ P.eqHom (g * (h * l)) (g * h * l)) (g h l : G) :
    P.ω g h l = 1 := by
  have h1 := P.associator_comp_mulIso g h l
  have h3 : (α_ (P.obj g) (P.obj h) (P.obj l)).hom ≫ P.obj g ◁ (P.mulIso h l).hom ≫
      (P.mulIso g (h * l)).hom =
      ((P.mulIso g h).hom ▷ P.obj l ≫ (P.mulIso (g * h) l).hom) ≫
        P.eqHom (g * h * l) (g * (h * l)) := by
    rw [hassoc g h l]
    simp only [Category.assoc]
    rw [P.eqHom_comp_of_eq (mul_assoc g h l).symm, P.eqHom_self, Category.comp_id]
  rw [h3] at h1
  have h4 : (1 : k) • (P.eqIso (mul_assoc g h l)).hom =
      (P.ω g h l : k) • (P.eqIso (mul_assoc g h l)).hom := by
    rw [one_smul, P.eqIso_hom,
      ← cancel_epi ((P.mulIso g h).hom ▷ P.obj l ≫ (P.mulIso (g * h) l).hom), h1,
      Linear.comp_smul]
    simp only [Category.assoc]
  exact Units.ext (P.smul_iso_injective _ h4).symm

variable [MonoidalPreadditive D] [HasFiniteBiproducts D] [BraidedCategory D]

/-- The tensorator of direct sums of members intertwines the braiding of the ambient category
with the monomial matrix of the braiding scalars of the family. -/
theorem tensorator_comp_matHom_braiding (c : G → G → kˣ)
    (hbraid : ∀ g h : G, (β_ (P.obj g) (P.obj h)).hom ≫ (P.mulIso h g).hom =
      (c g h : k) • ((P.mulIso g h).hom ≫ P.eqHom (g * h) (h * g)))
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (d : ι → G) (d' : κ → G) :
    P.tensorator d d' ≫ P.matHom (fun p : ι × κ => d p.1 * d' p.2)
        (fun q : κ × ι => d' q.1 * d q.2)
        (Matrix.of fun p q => if Equiv.prodComm ι κ p = q then (c (d p.1) (d' p.2) : k) else 0) =
      (β_ (P.sumObj d) (P.sumObj d')).hom ≫ P.tensorator d' d := by
  refine P.tensor_hom_ext d d' fun i j => ?_
  rw [P.ι_tensor_ι_comp_tensorator_assoc,
    P.ι_matHom_of_equiv (fun p : ι × κ => d p.1 * d' p.2) (fun q : κ × ι => d' q.1 * d q.2)
      (Equiv.prodComm ι κ) (fun p => (c (d p.1) (d' p.2) : k)) (i, j),
    BraidedCategory.braiding_naturality_assoc, P.ι_tensor_ι_comp_tensorator,
    reassoc_of% (hbraid (d i) (d' j))]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc]
  rfl

end GroupFamily

end PointedCenter

namespace TensorCat

open PointedCenter

universe w v u

/-- A monoidal, linear equivalence from graded vector spaces to a braided category that
intertwines the braiding with the exchange of factors multiplied by the braiding scalars of an
abelian 3-cocycle is a braided equivalence, once the associator of the graded vector spaces is
the 3-cocycle of the abelian 3-cocycle. -/
theorem isBraidedEquivalent_vecG_of_cocycle_eq {k : Type w} [Field k] {G : Type} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) {ω : mulCocycles₃ G kˣ}
    (hω : mulAbelianCocycles₃.toCocycle ζ = ω)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (F : VecG k ω ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.IsEquivalence]
    (hF : ∀ X Y : VecG k ω, Functor.LaxMonoidal.μ F X Y ≫
        F.map (VecG.braidingIso ζ.1.2 X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X) :
    IsBraidedEquivalent k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) C := by
  subst hω
  let hB : F.Braided := { braided := hF }
  exact ⟨F, hB, IsTensorFunctor.of_isEquivalence F, inferInstance⟩

/-- **A pointed braided fusion category with a strict system of representatives is a category
of graded vector spaces.** Let `x g`, for `g` in an abelian group, be simple objects of a
braided fusion category, pairwise non-isomorphic, with only scalar endomorphisms, and
representing every simple object; let `e : 𝟙 ≅ x 1` be an isomorphism and let
`m g h : x g ⊗ x h ≅ x (g * h)` be strictly associative isomorphisms on which the braiding acts
by the scalars `c g h` of an abelian 3-cocycle `(1, c)`. Then the category is braided equivalent
to the graded vector spaces with the braiding given by `c`. No unit law is assumed: the unit
constraint of the equivalence is a scalar multiple of `e`. -/
theorem isBraidedEquivalent_vecG_of_pointedSystem
    {k : Type w} [Field k] {G : Type} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) (hζ : ∀ g h l : G, ζ.1.1 g h l = 1)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C]
    (x : G → C) (hx : ∀ g, Simple (x g))
    (hend : ∀ g (f : x g ⟶ x g), ∃ a : k, f = a • 𝟙 (x g))
    (hsimple : ∀ X : C, Simple X → ∃ g : G, Nonempty (X ≅ x g))
    (hne : ∀ g h : G, Nonempty (x g ≅ x h) → g = h)
    (e : 𝟙_ C ≅ x 1)
    (m : ∀ g h : G, x g ⊗ x h ≅ x (g * h))
    (hassoc : ∀ g h l : G,
      (m g h).hom ▷ x l ≫ (m (g * h) l).hom =
        (α_ (x g) (x h) (x l)).hom ≫ x g ◁ (m h l).hom ≫ (m g (h * l)).hom ≫
          eqToHom (by rw [mul_assoc]))
    (hbraid : ∀ g h : G, (β_ (x g) (x h)).hom ≫ (m h g).hom =
      ((ζ.1.2 g h : kˣ) : k) • ((m g h).hom ≫ eqToHom (by rw [mul_comm]))) :
    IsBraidedEquivalent k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasKernels k C
  let P : GroupFamily k C G :=
    { obj := x
      mulIso := m
      unitIso := e
      exists_smul := hend
      id_ne_zero := fun g => haveI := hx g; id_nonzero (x g) }
  have hone : ∀ g h l : G, P.ω g h l = 1 := P.ω_eq_one_of_assoc fun g h l => by
    rw [P.eqHom_of_eq (mul_assoc g h l).symm]
    exact hassoc g h l
  have hcoc : mulAbelianCocycles₃.toCocycle ζ = P.cocycle :=
    Subtype.ext (funext fun g => funext fun h => funext fun l => (hζ g h l).trans (hone g h l).symm)
  have hzero : ∀ a b : G, a ≠ b → ∀ f : P.obj a ⟶ P.obj b, f = 0 := by
    intro a b hab f
    by_contra hf
    have := hx a
    have := hx b
    have : IsIso f := isIso_of_hom_simple hf
    exact hab (hne a b ⟨asIso f⟩)
  have hsum : ∀ Y : C, ∃ (n : ℕ) (a : Fin n → G), Nonempty (P.sumObj a ≅ Y) := by
    intro Y
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k Y
    choose a ha using fun j => hsimple (S j) (hS j)
    exact ⟨n, a, ⟨biproduct.mapIso (fun j => (ha j).some.symm) ≪≫
      (biproduct.uniqueUpToIso S hb).symm ≪≫ i.symm⟩⟩
  have := P.vecFunctor_isEquivalence hzero hsum
  refine isBraidedEquivalent_vecG_of_cocycle_eq ζ hcoc P.vecFunctor fun X Y => ?_
  exact P.tensorator_comp_matHom_braiding ζ.1.2 (fun g h => by
    rw [P.eqHom_of_eq (mul_comm g h)]
    exact hbraid g h) X.deg Y.deg

end TensorCat
