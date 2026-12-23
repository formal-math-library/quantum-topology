import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineFamily
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.ComplexMultiples
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScaledModules

/-!
# Global sections and resolutions of multiples

Global sections take the multiples of the members of a tuple of complexes on a scheme to the
multiples of their modules of sections, and so do semifree resolutions and polynomial forms.

## Main results

* `SatakeTheory.sectionsTupleMap_tupleMultiple`: global sections.
* `SatakeTheory.toSemifreeTuples_map_scaleTuple`: semifree resolutions.
* `SatakeTheory.affineModel_map_eq_scaleTuple`: the tuples of modules of a diagram on spectra.
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite InfinityCat DerivedGeometry DirectSum
open AlgebraicGeometry.Scheme (GradedSection KFlatTuple homogSection)
open AlgebraicGeometry.Scheme.KFlatTuple (sectionsTuple sectionsTupleMap)
open DerivedGeometry.Koszul (fibre mem_fibre)

noncomputable section

namespace SatakeTheory

section Sections

variable {k : Type u} [CommRing k]

attribute [local instance] sectionsAlgebra Scheme.functionsAlgebraStructure

/-- The two maps from the ground ring to the functions of a scheme are equal. -/
theorem algebraMap_functions (X : Over (Spec (CommRingCat.of k))) (c : k) :
    @algebraMap k Γ(X.left, ⊤) _ _ (sectionsAlgebra X ⊤) c =
      @algebraMap k Γ(X.left, ⊤) _ _ (Scheme.functionsAlgebraStructure X) c := by
  change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ ⊤ _).hom c =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop).hom c
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- **Global sections of multiples.** -/
theorem sectionsTupleMap_tupleMultiple (A : KFlatTuple P) (c : k) :
    sectionsTupleMap (tupleMultiple A c) = scaleTuple (sectionsTuple A) fun _ => c := by
  refine ModuleTuple.Hom.ext ?_ rfl fun j x => ?_
  · exact ObjectProperty.hom_ext _ rfl
  let := KFlatTuple.uniqueFiber j
  let K := (A.complex j).obj
  obtain ⟨y, hy⟩ := Scheme.exists_val_eq (x j)
  have key : ∀ D, D = (x j).degree →
      DirectSum.of (fun n : ℤ => (Scheme.sectionsComplex K ⊤).X (-n)) D
        (((complexMultiple K c).f (-D)).app ⊤ ((homogSection (x j)).component (-D))) =
      (show Γ(A.base.obj.left, ⊤) from algebraMap k _ c) •
        (show ⨁ n : ℤ, (Scheme.sectionsComplex K ⊤).X (-n) from (x j).val) := by
    rintro D rfl
    rw [complexMultiple_app, Scheme.homogSection_eq (x j) y rfl hy]
    refine Eq.trans ?_ (congrArg (fun v : ⨁ n : ℤ, (Scheme.sectionsComplex K ⊤).X (-n) =>
      (algebraMap k Γ(A.base.obj.left, ⊤) c) • v) hy).symm
    refine (congrArg₂ (fun (r : Γ(A.base.obj.left, ⊤)) (v : (Scheme.sectionsComplex K ⊤).X _) =>
      DirectSum.of (fun n : ℤ => (Scheme.sectionsComplex K ⊤).X (-n)) _ (r • v))
        (algebraMap_functions _ c) (GradedSection.component_self _)).trans ?_
    exact (DirectSum.lof Γ(A.base.obj.left, ⊤) ℤ
      (fun n : ℤ => (Scheme.sectionsComplex K ⊤).X (-n)) _).map_smul _ _
  refine key _ ?_
  exact Finset.sum_eq_single j (fun b hb hne => absurd
      (Option.some_injective _ (mem_fibre.1 hb)) hne) fun h => absurd (mem_fibre.2 rfl) h

end Sections

section Resolutions

open DerivedGeometry.ModuleTuple ContractedResolution

section Restrict

variable {k : Type u} [CommRing k] {F : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k}
  (π : F ⟶ 𝟭 (CommDGAlgCat.{u} k)) (X : ModuleTuple.{u} k) (c : Fin X.index.card → k)

/-- Restriction of scalars keeps multiples. -/
theorem restrictAlong_map_scaleTuple :
    (restrictAlong π).map (scaleTuple X c) = scaleTuple (restrictObj π X) c :=
  ModuleTuple.Hom.ext (F.map_id X.alg) rfl fun j x =>
    congrArg (fun r : X.alg.obj.carrier => r • (show (X.obj j).carrier from (x j).val))
      ((π.app X.alg).hom.toAlgHom.commutes (c j)).symm

end Restrict

variable {k : Type u} [Field k]

/-- Multiples lift to multiples of contracted resolutions. -/
theorem isLift_scalar {A : CommDGAlgCat.{u} k} {p : ℕ} {M : Fin p → DGModule A.obj}
    {R : ∀ a, ContractedResolution (M a)} {S : Finset (Fin p)} (a : Fin p) (hS : S = {a}) (c : k) :
    IsLift R (R a) (MultilinearMap.scalar M a hS c)
      (MultilinearMap.scalar (fun b => (R b).Q.toDGModule) a hS c) where
  map_apply _ := (R a).map.toLinearMap.map_smul _ _
  gen_mem i := by
    have ha : a ∈ S := hS ▸ Finset.mem_singleton_self a
    change algebraMap k A.obj.carrier c • (genTuple i a).val ∈ _
    rw [genTuple_of_mem i ha]
    exact (R a).Q.algebraMap_smul_mem_scalarSpan c ((R a).Q.gen_mem_scalarSpan _)

/-- Semifree replacement keeps multiples. -/
theorem semifreeReplacement_map_scaleTuple (X : ModuleTuple.{u} k) (c : Fin X.index.card → k) :
    (semifreeReplacement k).map (scaleTuple X c) = scaleTuple (replacementObj X) c :=
  ModuleTuple.Hom.ext rfl rfl fun j x =>
    congrArg (fun g : MultilinearMap (𝟙 X.alg : X.alg ⟶ X.alg).hom (replacementObj X).obj
      (fibre (𝟙 X.index : X.index ⟶ X.index) j) (replacementModule X j).toDGModule => g.toFun x)
        ((isLift_replacementHom (scaleTuple X c) j).eq (isLift_scalar j (fibre_id j) (c j)))

/-- **Semifree resolutions keep multiples.** -/
theorem toSemifreeTuples_map_scaleTuple [Algebra ℚ k] (X : ModuleTuple.{u} k)
    (c : Fin X.index.card → k) :
    ((toSemifreeTuples k).map (scaleTuple X c)).hom =
      scaleTuple ((toSemifreeTuples k).obj X).toModuleTuple c :=
  (congrArg (semifreeReplacement k).map
    (restrictAlong_map_scaleTuple (resolutionProjNat k) X c)).trans
      (semifreeReplacement_map_scaleTuple (restrictObj (resolutionProjNat k) X) c)

end Resolutions

/-- **Polynomial forms keep multiples.** -/
theorem tupleConstantForms_map_eq_scaleHom {k : Type u} [CommRing k] {X : SemifreeTuples k}
    {f : X ⟶ X} {c : Fin (SemifreeTuple.index X).card → k}
    (h : f.hom = scaleTuple (SemifreeTuple.toModuleTuple X) c) :
    (tupleConstantForms k).map f = scaleHom X c := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  change tupleExtension f.hom n = scaleTuple (SemifreeTuple.level X n) c
  rw [h]
  refine SemifreeTuple.hom_ext_constants ((tupleExtension_algHom _ n).trans
    (formsMap_id _ n)) (tupleExtension_indexHom _ n)
      ((constants_tupleExtension _ n).trans ?_)
  refine (scaleTuple_comp (SemifreeTuple.toModuleTuple X) c (SemifreeTuple.constants X n)).trans ?_
  exact congrArg (fun e => SemifreeTuple.constants X n ≫ scaleTuple (SemifreeTuple.level X n) e)
    (pushScalars_some c)

section Isomorphisms

/-- The products of one scalar along an isomorphism. -/
theorem pushScalars_const_of_isIso {K : Type*} [CommMonoid K] {m n : FinPtd} (f : m ⟶ n) [IsIso f]
    (c : K) : (pushScalars f fun _ => c) = fun _ => c := by
  funext j
  obtain ⟨i, hi, hj⟩ := Option.bind_eq_some_iff.1
    (congrFun (IsIso.inv_hom_id f : inv f ≫ f = 𝟙 n) j : (inv f j).bind f = some j)
  refine (Finset.prod_eq_single i (fun a ha hne => absurd ?_ hne) fun h =>
    absurd (mem_fibre.2 hj) h)
  have h := congrFun (IsIso.hom_inv_id f : f ≫ inv f = 𝟙 m) a
  change (f a).bind (inv f) = some a at h
  rw [mem_fibre.1 ha] at h
  exact Option.some_injective _ (h.symm.trans hi)

/-- Multiples by one scalar commute with isomorphisms. -/
theorem map_eq_scaleTuple_of_iso {k : Type u} [CommRing k] {C : Type*} [Category* C]
    {F F' : C ⥤ ModuleTuple.{u} k} (e : F ≅ F') {x : C} {f : x ⟶ x} {c : k}
    (hf : F.map f = scaleTuple (F.obj x) fun _ => c) :
    F'.map f = scaleTuple (F'.obj x) fun _ => c := by
  have : IsIso (e.hom.app x).indexHom := inferInstanceAs
    (IsIso (ModuleTuple.toFinPtd.map (e.hom.app x)))
  refine (cancel_epi (e.hom.app x)).1 ((e.hom.naturality f).symm.trans ?_)
  rw [hf, scaleTuple_comp, pushScalars_const_of_isIso]

end Isomorphisms

/-- **Families of tuples on spectra keep multiples.** -/
theorem affineModel_map_eq_scaleTuple {k : Type u} [Field k] [CharZero k] {C : Type (u + 1)}
    [Category.{u} C] {G : C ⥤ KFlatTuple (qcsSchemes k)} {b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1}}
    (h : G ⋙ KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) {x : C} {f : x ⟶ x}
    {c : k} (hf : G.map f = tupleMultiple (G.obj x) c) :
    (affineModel G b h ⋙ tupleConstantForms k).map f =
      scaleHom ((affineModel G b h ⋙ tupleConstantForms k).obj x) fun _ => c := by
  refine tupleConstantForms_map_eq_scaleHom ?_
  have h₁ : (affineTuples G b h).map f = scaleTuple _ fun _ => c :=
    map_eq_scaleTuple_of_iso (affineTuplesIso G b h)
      ((congrArg sectionsTupleMap hf).trans (sectionsTupleMap_tupleMultiple _ c))
  exact (congrArg (fun g => ((ModuleTuple.toSemifreeTuples k).map g).hom) h₁).trans
    (toSemifreeTuples_map_scaleTuple _ _)

end SatakeTheory
