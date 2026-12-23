import Canon.Lemmas.Algebra.Homology.RegularQuotient
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.RegularCoordinates
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.StableSubmodules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals

/-!
# Restrictions to the zeros of a coordinate

Let a coordinate act injectively on the cohomology modules of a complex over the differential
operators. Then the cohomology modules of its restriction to the zeros of the coordinate are the
quotients by the multiples of the coordinate.

## Main results

* `SatakeTheory.CoarseFunctor.exists_projective_derivedPullback`: restrictions of projective modules.
* `SatakeTheory.CoarseFunctor.exists_homology_derivedPullback`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals DerivedCategory CochainComplex
open SatakeTheory.CoarseFunctor.Joint (derivedPullback isInverseImageAlong_derivedPullback)
open PointModels (inverseImageComplexes)

namespace SatakeTheory.CoarseFunctor

attribute [local instance] functionsModule

/-- Maps of objects of the derived category on the cohomology of complexes. -/
theorem homologyMap_comp_hom {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {P : CochainComplex C ℤ} {L : DerivedCategory C} (e : Q.obj P ≅ L) {ψ : P ⟶ P} {φ : L ⟶ L}
    (h : Q.map ψ ≫ e.hom = e.hom ≫ φ) (q : ℤ) : HomologicalComplex.homologyMap ψ q ≫
      (((homologyFunctorFactors C q).app P).symm ≪≫ (homologyFunctor C q).mapIso e).hom =
        (((homologyFunctorFactors C q).app P).symm ≪≫ (homologyFunctor C q).mapIso e).hom ≫
          (homologyFunctor C q).map φ := by
  have h1 := (homologyFunctorFactors C q).inv.naturality ψ
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Category.assoc,
    ← Functor.map_comp, ← h]
  rw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _))

/-- The terms of a semifree resolution are projective. -/
theorem projective_semifreeResolution {D : Type u} [Ring D] (K : CochainComplex (ModuleCat.{u} D) ℤ)
    (j : ℤ) : Projective (((SemifreeResolution.functor D).obj K).X j) :=
  ModuleCat.projective_of_free (M := ModuleCat.of D (SemifreeResolution.Gen K j →₀ D))
    Finsupp.basisSingleOne

variable {k R A : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [CommRing A] [Algebra k A]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The derived inverse image of a complex is the inverse image of a complex of projective modules,
which has all endomorphisms of the complex. -/
theorem exists_projective_derivedPullback (f : R →ₐ[k] A)
    (L : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) :
    letI := f.toRingHom.toAlgebra
    haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
    ∃ P : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ,
      (∀ j, Projective (P.X j)) ∧ ∃ (e₁ : Q.obj P ≅ L)
        (e₂ : Q.obj ((inverseImageComplexes k R A).obj P) ≅ (derivedPullback f).obj L),
        ∀ φ : L ⟶ L, ∃ ψ : P ⟶ P, Q.map ψ ≫ e₁.hom = e₁.hom ≫ φ ∧
          Q.map ((inverseImageComplexes k R A).map ψ) ≫ e₂.hom =
            e₂.hom ≫ (derivedPullback f).map φ := by
  obtain ⟨e⟩ := isInverseImageAlong_derivedPullback f
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let F := SemifreeResolution.functor (differentialOperators k R)
  let ε : F ⟶ 𝟭 _ := SemifreeResolution.augmentation (differentialOperators k R)
  have hε := SemifreeResolution.quasiIso_augmentation_app (differentialOperators k R)
  have hF (K) : (F.obj K).IsKProjective := SemifreeResolution.isKProjective_complex K
  let P := F.obj (Q.objPreimage L)
  let e₁ : Q.obj P ≅ L := asIso (Q.map (ε.app _)) ≪≫ Q.objObjPreimageIso L
  let Ψ := inverseImageComplexes k R A
  let G := derivedPullback f
  have : IsIso (Q.map (Ψ.map (ε.app P))) := by
    obtain ⟨h, hh⟩ := (IsKProjective.quasiIso_iff (L := P) (ε.app P)).1 (hε P)
    have : QuasiIso (Ψ.map (ε.app P)) := by
      rw [← hh]
      exact inferInstanceAs (QuasiIso ((inverseImage k R A).mapHomotopyEquiv h).hom)
    infer_instance
  refine ⟨P, fun j => projective_semifreeResolution _ j, e₁,
    (asIso (Q.map (Ψ.map (ε.app P)))).symm ≪≫ (e.app P).symm ≪≫ G.mapIso e₁, fun φ => ?_⟩
  obtain ⟨ψ, hψ⟩ := Q_map_surjective_of_isKProjective P P (e₁.hom ≫ φ ≫ e₁.inv)
  have h1 : Q.map ψ ≫ e₁.hom = e₁.hom ≫ φ := by simp [hψ]
  have h2 : Q.map (Ψ.map (F.map ψ)) ≫ Q.map (Ψ.map (ε.app P)) =
      Q.map (Ψ.map (ε.app P)) ≫ Q.map (Ψ.map ψ) := by
    simp only [← Functor.map_comp]
    exact congrArg (fun g => Q.map (Ψ.map g)) (ε.naturality ψ)
  have h3 : Q.map (Ψ.map (F.map ψ)) ≫ e.inv.app P = e.inv.app P ≫ G.map (Q.map ψ) :=
    e.inv.naturality ψ
  refine ⟨ψ, h1, (cancel_epi (Q.map (Ψ.map (ε.app P)))).1 ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom, Category.assoc]
  rw [← reassoc_of% h2, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans
    ((Category.assoc _ _ _).trans (congrArg (e.inv.app P ≫ ·) ?_)))
  exact (G.map_comp _ _).symm.trans ((congrArg G.map h1).trans (G.map_comp _ _))

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- The kernel of a restriction near the points at which one element generates the kernel of the map
of algebras. -/
private theorem exists_smul_eq_of_inverseImageUnit {f : R →ₐ[k] A} (hf : Function.Surjective f)
    {t v : R} (hker : ∀ r, f r = 0 → v * r ∈ Ideal.span {t}) :
    letI := f.toRingHom.toAlgebra
    haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
    ∀ {M : ModuleCat.{u} (differentialOperators k R)} {x : M}, inverseImageUnit A M x = 0 →
      ∃ y, mulOperator (k := k) t • y = mulOperator (k := k) v • x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  intro M x hx
  refine Submodule.smul_induction_on ((Algebra.one_tmul_eq_zero_iff_of_surjective hf x).1 hx)
    (fun r hr m _ => ?_) fun x y hx hy => ?_
  · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 (hker r hr)
    refine ⟨mulOperator (k := k) s • m, ?_⟩
    change _ = mulOperator (k := k) v • mulOperator (k := k) r • m
    rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ← hs, mul_comm]
  · obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' + y', by rw [smul_add, smul_add, hx, hy]⟩

variable [CharZero k] {n : ℕ} {c : CoordinateSystem k R (Fin n)} {i : Fin n}

/-- **Cohomology on a closed subscheme** that consists of the zeros of a coordinate near the points
at which a function `v` does not vanish, and on which `v` is one. -/
theorem exists_homology_derivedPullback_of_mul_mem {f : R →ₐ[k] A} (hf : Function.Surjective f)
    {v : R} (hv : f v = 1) (hi : f (c.coord i) = 0)
    (hker : ∀ r, f r = 0 → v * r ∈ Ideal.span {c.coord i})
    {L : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (hL : ∀ (q : ℤ) (x : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) q).obj L),
      mulOperator (k := k) (c.coord i) • x = 0 → x = 0) (q : ℤ) :
    ∃ g : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) q).obj L →+
        (homologyFunctor (ModuleCat.{u} (differentialOperators k A)) q).obj
          ((derivedPullback f).obj L),
      Function.Surjective g ∧
      (∀ x, g x = 0 ↔ ∃ y, mulOperator (k := k) (c.coord i) • y = mulOperator (k := k) v • x) ∧
      (∀ (P : differentialOperators k R) (P' : differentialOperators k A),
        (∀ r, (P' : Module.End k A) (f r) = f ((P : Module.End k R) r)) →
          ∀ x, g (P • x) = P' • g x) ∧
      ∀ (φ : L ⟶ L) x, g ((homologyFunctor _ q).map φ x) =
        (homologyFunctor _ q).map ((derivedPullback f).map φ) (g x) := by
  obtain ⟨P, hP, e₁, e₂, he⟩ := exists_projective_derivedPullback f L
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let P' := (inverseImageComplexes k R A).obj P
  let a (q : ℤ) : P.homology q ≅ (homologyFunctor _ q).obj L :=
    ((homologyFunctorFactors _ q).app P).symm ≪≫ (homologyFunctor _ q).mapIso e₁
  let b (q : ℤ) : P'.homology q ≅ (homologyFunctor _ q).obj ((derivedPullback f).obj L) :=
    ((homologyFunctorFactors _ q).app P').symm ≪≫ (homologyFunctor _ q).mapIso e₂
  have h0 (j : ℤ) (x : P.X j) (hx : mulOperator (k := k) (c.coord i) • x = 0) : x = 0 := by
    have h := mem_smul_top_of_mulOperator_coord_smul_mem c (s := ∅) (Set.notMem_empty i)
      (x := x) (by rw [hx]; exact zero_mem _)
    rwa [Set.image_empty, Ideal.span_empty, Submodule.bot_smul] at h
  obtain ⟨g, hg, hg', hg'', hg₀⟩ := exists_homology_quotient (K := P) (K' := P')
    (u := fun j => inverseImageUnit A (P.X j)) (r := mulOperator (k := k) (c.coord i))
    (s := mulOperator (k := k) v) (fun i j x => rfl) (fun j => inverseImageUnit_surjective _ hf)
    (fun j x => (smul_inverseImageUnit (P := 0) _ (fun r => ((map_mul f _ r).trans
      ((congrArg (· * f r) hi).trans (zero_mul (f r)))).symm) x).symm.trans (zero_smul _ _))
    (fun j x => (smul_inverseImageUnit (P := 1) _ (fun r => ((map_mul f v r).trans
      ((congrArg (· * f r) hv).trans (one_mul (f r)))).symm) x).symm.trans (one_smul _ _))
    (fun j x hx => exists_smul_eq_of_inverseImageUnit hf hker hx) h0
    (fun j x hx => (a j).toLinearEquiv.map_eq_zero_iff.1 (hL j _ (by
      rw [← map_smul, hx, map_zero]))) q
  let α := (a q).toLinearEquiv
  let β := (b q).toLinearEquiv
  refine ⟨(β.toAddEquiv.toAddMonoidHom.comp g).comp α.symm.toAddEquiv.toAddMonoidHom,
    β.surjective.comp (hg.comp α.symm.surjective), fun x => ?_, fun T T' hT x => ?_, fun φ x => ?_⟩
  · refine β.map_eq_zero_iff.trans ((hg' _).trans (α.symm.surjective.exists.trans ?_))
    exact exists_congr fun y => (Eq.congr (α.symm.map_smul _ y).symm
      (α.symm.map_smul _ x).symm).trans α.symm.injective.eq_iff
  · refine (congrArg (β ∘ g) (α.symm.map_smul T x)).trans ?_
    refine (congrArg β (hg'' T T' ?_ _)).trans (β.map_smul T' _)
    exact fun x => (smul_inverseImageUnit _ hT x).symm
  · obtain ⟨ψ, hψ, hψ'⟩ := he φ
    have h1 := congrArg (fun h => h.hom (α.symm x)) (homologyMap_comp_hom e₁ hψ q)
    have h2 := congrArg (fun h => h.hom (g (α.symm x))) (homologyMap_comp_hom e₂ hψ' q)
    have h3 := hg₀ ψ ((inverseImageComplexes k R A).map ψ) (fun _ => rfl) (α.symm x)
    refine Eq.trans (congrArg (β ∘ g) (α.symm_apply_eq.2 ?_)) ((congrArg β h3).trans h2)
    exact (congrArg ((homologyFunctor _ q).map φ) (α.apply_symm_apply x)).symm.trans h1.symm

/-- **Cohomology on the zeros of a coordinate.** -/
theorem exists_homology_derivedPullback {f : R →ₐ[k] A} (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span {c.coord i})
    {L : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (hL : ∀ (q : ℤ) (x : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) q).obj L),
      mulOperator (k := k) (c.coord i) • x = 0 → x = 0) (q : ℤ) :
    ∃ g : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) q).obj L →+
        (homologyFunctor (ModuleCat.{u} (differentialOperators k A)) q).obj
          ((derivedPullback f).obj L),
      Function.Surjective g ∧
      (∀ x, g x = 0 ↔ ∃ y, mulOperator (k := k) (c.coord i) • y = x) ∧
      (∀ (P : differentialOperators k R) (P' : differentialOperators k A),
        (∀ r, (P' : Module.End k A) (f r) = f ((P : Module.End k R) r)) →
          ∀ x, g (P • x) = P' • g x) ∧
      ∀ (φ : L ⟶ L) x, g ((homologyFunctor _ q).map φ x) =
        (homologyFunctor _ q).map ((derivedPullback f).map φ) (g x) := by
  have h := exists_homology_derivedPullback_of_mul_mem (c := c) (i := i) hf (map_one f)
    (hker.ge (Ideal.mem_span_singleton_self _)) (fun r hr => by rw [one_mul, ← hker]; exact hr) hL q
  simpa only [map_one, one_smul] using h

end SatakeTheory.CoarseFunctor

end
