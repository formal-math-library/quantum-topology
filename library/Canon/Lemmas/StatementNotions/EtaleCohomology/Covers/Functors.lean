import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.LocalToCover
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Functors at strict localisations

Let `d : F ⟶ G` be a map of functors from `k`-algebras to abelian groups that commute with filtered
colimits and finite products. An element of `G(R)` that is in the image of `d` at the strict
localisations of `R` is in the image of `d` on an étale cover.
-/

universe u v

open CategoryTheory Limits

namespace StatementNotions.EtaleCohomology

/-- The underlying set of a filtered colimit of abelian groups is the colimit of the underlying
sets, also if the groups live in another universe. -/
instance {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (forget AddCommGrpCat.{v}) := by
  have : IsFiltered (AsSmall.{v} J) := .of_equivalence AsSmall.equiv
  have : PreservesColimitsOfShape J (forget AddCommGrpCat.{max v u}) :=
    preservesColimitsOfShape_of_equiv (AsSmall.equiv (C := J)).symm _
  have h : PreservesColimitsOfShape J (AddCommGrpCat.uliftFunctor.{u, v} ⋙ forget _) :=
    inferInstance
  have : PreservesColimitsOfShape J (forget AddCommGrpCat.{v} ⋙ uliftFunctor.{u, v}) := h
  exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{u, v}

variable (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]

/-- An algebra over a `k`-algebra `R` as a `k`-algebra. -/
def restrictScalars : CommAlgCat.{u} R ⥤ CommAlgCat.{u} k where
  obj A := letI := ((algebraMap R A).comp (algebraMap k R)).toAlgebra; .of k A
  map {A B} f :=
    letI := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
    letI := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
    CommAlgCat.ofHom { f.hom.toRingHom with commutes' := fun r ↦ f.hom.commutes (algebraMap k R r) }

instance : PreservesFilteredColimits (restrictScalars k R) where
  preserves_filtered_colimits J _ _ := by
    have h : PreservesColimitsOfShape J (forget (CommAlgCat.{u} R)) := inferInstance
    have : PreservesColimitsOfShape J (restrictScalars k R ⋙ forget (CommAlgCat.{u} k)) := h
    have : ReflectsColimitsOfShape J (forget (CommAlgCat.{u} k)) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget (CommAlgCat.{u} k))

variable {R}

/-- The structure homomorphism of an `R`-algebra as a homomorphism of `k`-algebras. -/
def toRestrictScalars (A : CommAlgCat.{u} R) : CommAlgCat.of k R ⟶ (restrictScalars k R).obj A :=
  letI := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
  CommAlgCat.ofHom { algebraMap R A with commutes' := fun _ ↦ rfl }

lemma toRestrictScalars_comp {A B : CommAlgCat.{u} R} (f : A ⟶ B) :
    toRestrictScalars k A ≫ (restrictScalars k R).map f = toRestrictScalars k B := by
  ext x
  exact f.hom.commutes x

variable {k} {F G : CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}} (d : F ⟶ G)
  [PreservesFilteredColimitsOfSize.{u, u} F] [PreservesFilteredColimitsOfSize.{u, u} G]

/-- An element that is in the image of `d` at a filtered colimit of algebras is in the image of `d`
at one of the algebras. -/
lemma exists_app_eq_of_isColimit (x : G.obj (.of k R)) {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ CommAlgCat.{u} R} {c : Cocone D} (hc : IsColimit c)
    (h : ∃ y : F.obj ((restrictScalars k R).obj c.pt),
      d.app _ y = G.map (toRestrictScalars k c.pt) x) :
    ∃ (j : J) (y : F.obj ((restrictScalars k R).obj (D.obj j))),
      d.app _ y = G.map (toRestrictScalars k (D.obj j)) x := by
  obtain ⟨y, hy⟩ := h
  have hcF := isColimitOfPreserves (restrictScalars k R ⋙ F) hc
  have hcG := isColimitOfPreserves (restrictScalars k R ⋙ G) hc
  obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep _ hcF y
  have h1 := ConcreteCategory.congr_hom (d.naturality ((restrictScalars k R).map (c.ι.app j))) y
  have h2 := ConcreteCategory.congr_hom (congr_arg G.map
    (toRestrictScalars_comp k (c.ι.app j))) x
  rw [Functor.map_comp] at h2
  obtain ⟨i, f, hf⟩ := (IsColimit.eq_iff' hcG (d.app ((restrictScalars k R).obj (D.obj j)) y)
    (G.map (toRestrictScalars k (D.obj j)) x)).1 (h1.symm.trans (hy.trans h2.symm))
  refine ⟨i, F.map ((restrictScalars k R).map (D.map f)) y, ?_⟩
  have h3 := ConcreteCategory.congr_hom (d.naturality ((restrictScalars k R).map (D.map f))) y
  have h4 := ConcreteCategory.congr_hom (congr_arg G.map
    (toRestrictScalars_comp k (D.map f))) x
  rw [Functor.map_comp] at h4
  exact h3.trans (hf.trans h4)

/-- An element that is in the image of `d` at a strict localisation at `p` is in the image of `d` at
an étale algebra with a prime ideal over `p`. -/
theorem IsStrictLocalization.exists_etale_app_eq {C : Type u} [CommRing C] [i : Algebra k C]
    [Algebra R C] [IsScalarTower k R C] (hC : IsStrictLocalization R C) {p : PrimeSpectrum R}
    (hp : ∀ r, IsUnit (algebraMap R C r) ↔ r ∉ p.asIdeal) {x : G.obj (.of k R)}
    (h : ∃ y, d.app (.of k C) y = G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R C)) x) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra R S) (_ : IsScalarTower k R S)
      (_ : Algebra.Etale R S), p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
      ∃ y, d.app (.of k S) y = G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S)) x := by
  obtain rfl : ((algebraMap R C).comp (algebraMap k R)).toAlgebra = i :=
    Algebra.algebra_ext _ _ fun r ↦ (IsScalarTower.algebraMap_apply k R C r).symm
  obtain ⟨S, hS, h, hp⟩ := hC.exists_etale (P := fun A ↦ ∃ y : F.obj ((restrictScalars k R).obj A),
    d.app _ y = G.map (toRestrictScalars k A) x) hp (exists_app_eq_of_isColimit d x) h
  let := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  exact ⟨S, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq' rfl, hS, hp, h⟩

/-- An element that is in the image of `d` at the strict localisations at all maximal ideals is in
the image of `d` on an étale cover. -/
theorem exists_etale_app_eq_of_forall_isStrictLocalization
    (hF : ∀ {ι : Type u} [Finite ι] (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)],
      Function.Surjective fun (y : F.obj (.of k (∀ i, A i))) i ↦
        F.map (CommAlgCat.ofHom (Pi.evalAlgHom k A i)) y)
    (hG : ∀ {ι : Type u} [Finite ι] (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)],
      Function.Injective fun (y : G.obj (.of k (∀ i, A i))) i ↦
        G.map (CommAlgCat.ofHom (Pi.evalAlgHom k A i)) y)
    (x : G.obj (.of k R))
    (h : ∀ (C : Type u) [CommRing C] [Algebra k C] [Algebra R C] [IsScalarTower k R C],
      IsStrictLocalization R C → ∀ m : Ideal R, m.IsMaximal →
      (∀ r, IsUnit (algebraMap R C r) ↔ r ∉ m) →
      ∃ y, d.app (.of k C) y = G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R C)) x) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra R S) (_ : IsScalarTower k R S)
      (_ : Algebra.Etale R S) (_ : Module.FaithfullyFlat R S) (y : F.obj (.of k S)),
      d.app (.of k S) y = G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S)) x := by
  let P (A : CommAlgCat.{u} R) : Prop := ∃ y : F.obj ((restrictScalars k R).obj A),
    d.app _ y = G.map (toRestrictScalars k A) x
  have hpi {ι : Type u} [Finite ι] (A : ι → CommAlgCat.{u} R) (hA : ∀ i, P (A i)) :
      P (.of R (∀ i, A i)) := by
    choose y hy using hA
    let (i : ι) := ((algebraMap R (A i)).comp (algebraMap k R)).toAlgebra
    obtain ⟨z, hz⟩ := hF (fun i ↦ A i) y
    refine ⟨z, hG (fun i ↦ A i) (funext fun i ↦ ?_)⟩
    have h1 := ConcreteCategory.congr_hom
      (d.naturality (CommAlgCat.ofHom (Pi.evalAlgHom k (fun i ↦ A i) i))) z
    have h2 : F.map (CommAlgCat.ofHom (Pi.evalAlgHom k (fun i ↦ A i) i)) z = y i := congr_fun hz i
    have h3 := ConcreteCategory.congr_hom (congr_arg G.map (toRestrictScalars_comp k
      (CommAlgCat.ofHom (Pi.evalAlgHom R (fun i ↦ A i) i)))) x
    rw [Functor.map_comp] at h3
    refine (h1.symm.trans ?_).trans h3.symm
    exact (congr_arg (d.app _) h2).trans (hy i)
  obtain ⟨S, hS, hS', y, hy⟩ := exists_etale_of_forall_isStrictLocalization (P := P) hpi
    (exists_app_eq_of_isColimit d x) fun C _ _ hC m hm hCm ↦ by
      let := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
      have : IsScalarTower k R C := .of_algebraMap_eq' rfl
      exact h C hC m hm hCm
  let := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  exact ⟨S, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq' rfl, hS, hS', y, hy⟩

end StatementNotions.EtaleCohomology
