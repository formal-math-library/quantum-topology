import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Slots
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineFamily
import Canon.Lemmas.DerivedGeometry.DG.TupleTensorEdges
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.UniversalResolution

/-!
# Universal maps on spectra give coCartesian edges of the family of modules

A morphism of tuples of K-flat complexes over affine schemes whose multilinear maps are universal
up to quasi-isomorphism gives, by global sections and semifree replacement, a coCartesian edge of
the family of modules.

## Main results

* `DerivedGeometry.isCoCartesianEdge_edge_iso_comp`: composing with isomorphisms of tuples;
* `DerivedGeometry.isCoCartesianEdge_toSemifreeTuples_sectionsTupleMap`: global sections;
* `DerivedGeometry.isCoCartesianEdge_affineFamily`: a diagram on spectra;
* `DerivedGeometry.isInvertibleEdge_affineFamily`: tuples of quasi-isomorphisms are inverted.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w' w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry InfinityCat SSet DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- Composing with isomorphisms of semifree tuples keeps edges coCartesian. -/
theorem isCoCartesianEdge_edge_iso_comp {X X' Y Y' : SemifreeTuples k} (e : X' ≅ X) (f : X ⟶ Y)
    (e' : Y ≅ Y') (hf : IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge f)) :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge (e.hom ≫ f ≫ e'.hom)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hp : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have hiso : ∀ {A B : SemifreeTuples k} (a : A ≅ B),
      IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge a.hom) := fun a =>
    isCoCartesianEdge_of_isInvertibleEdge hp (SSet.Edge.mk' (SemifreeTuples.edge a.hom))
      (InfinityCat.LocalizationExistence.isInvertibleEdge_app (SemifreeTuples.toFamily k)
        (isInvertibleEdge_nerve_mk₁ a.hom))
  have hcomp : ∀ {A B C : SemifreeTuples k} (a : A ⟶ B) (b : B ⟶ C),
      IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge a) →
      IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge b) →
      IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge (a ≫ b)) := by
    intro A B C a b ha hb
    let t : (moduleFamily k) _⦋2⦌ :=
      (SemifreeTuples.toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ a b)
    have hface : ∀ j : Fin 3, (moduleFamily k).δ j t = (SemifreeTuples.toFamily k).app (op ⦋1⦌)
        ((nerve (SemifreeTuples k)).δ j (ComposableArrows.mk₂ a b)) :=
      fun j => (SSet.δ_naturality_apply (SemifreeTuples.toFamily k) j _).symm
    have h₁ : (moduleFamily k).δ 1 t = SemifreeTuples.edge (a ≫ b) := by
      rw [hface]
      exact congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq a b)
    rw [← h₁]
    refine IsCoCartesianEdge.long_of_triangle hp t ?_ ?_
    · rw [hface]
      exact (congrArg (fun x => IsCoCartesianEdge (moduleFamilyProj k)
        ((SemifreeTuples.toFamily k).app (op ⦋1⦌) x)) (nerve.δ₂_mk₂_eq a b)).mpr ha
    · rw [hface]
      exact (congrArg (fun x => IsCoCartesianEdge (moduleFamilyProj k)
        ((SemifreeTuples.toFamily k).app (op ⦋1⦌) x)) (nerve.δ₀_mk₂_eq a b)).mpr hb
  exact hcomp _ _ (hiso e) (hcomp _ _ hf (hiso e'))

attribute [local instance] Scheme.functionsAlgebraStructure

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- **Global sections of a map on affine schemes that is universal up to quasi-isomorphisms**,
resolved, give a coCartesian edge. -/
theorem isCoCartesianEdge_toSemifreeTuples_sectionsTupleMap {A B : Scheme.KFlatTuple P}
    (φ : A ⟶ B) (hA : IsAffineOpen (⊤ : A.base.obj.left.Opens))
    (hB : IsAffineOpen (⊤ : B.base.obj.left.Opens))
    {N : Fin B.arity → CochainComplex B.base.obj.left.Modules ℤ}
    {v : ∀ j, Scheme.ComplexMultilinearMap φ.base.left
      (fun a : {a : Fin A.arity // φ.index a = some j} => (A.complex a.1).obj) (N j)}
    (hv : ∀ j, (v j).IsUniversal) (w : ∀ j, N j ⟶ (B.complex j).obj) [∀ j, QuasiIso (w j)]
    (hw : ∀ j U x n, ((w j).f n).app _ ((v j).app U x n) = (φ.map j).app U x n) :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
      ((ModuleTuple.toSemifreeTuples k).map (Scheme.KFlatTuple.sectionsTupleMap φ))) := by
  classical
  let T := Scheme.KFlatTuple.sectionsTupleMap φ
  let X := Scheme.KFlatTuple.sectionsTuple A
  let Y := Scheme.KFlatTuple.sectionsTuple B
  let F := (ModuleTuple.toSemifreeTuples k).map T
  let πA : (semifreeResolution X.alg).obj ⟶ X.alg.obj := (resolutionProj X.alg).hom
  let πB : (semifreeResolution Y.alg).obj ⟶ Y.alg.obj := (resolutionProj Y.alg).hom
  have hneg : ∀ {C : Type u} [CommRing C] [Algebra k C] (m : ℤ), m < 0 →
      ∀ a ∈ (CommDGAlgCat.ofAlgebra k C).obj.deg m, a = 0 := fun m hm a ha =>
    CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne ha
  have hk : ∀ (C : CommDGAlgCat.{u} k) (m : ℤ) (a : (semifreeResolution C).obj.carrier),
      a ∈ (semifreeResolution C).obj.deg (m - 1) → (resolutionProj C).hom.toAlgHom a = 0 →
        (semifreeResolution C).obj.d a = 0 → ∃ c ∈ (semifreeResolution C).obj.deg m,
          (resolutionProj C).hom.toAlgHom c = 0 ∧ (semifreeResolution C).obj.d c = a := by
    intro C m a ha h₀ hd
    obtain ⟨c, hc, hc₀, hdc⟩ := CellExtension.Factorization.exists_primitive (fromGround C)
      groundAlgebra_deg_eq_zero (m - 1) a ha h₀ hd
    exact ⟨c, (sub_add_cancel m 1) ▸ hc, hc₀, hdc⟩
  have hsA := CellExtension.Factorization.exists_proj_eq (fromGround X.alg)
    (fun m hm => hneg m hm)
  have hsB := CellExtension.Factorization.exists_proj_eq (fromGround Y.alg)
    (fun m hm => hneg m hm)
  let RA := ModuleTuple.restrictObj (resolutionProjNat k) X
  let RB := ModuleTuple.restrictObj (resolutionProjNat k) Y
  let M : Fin A.arity → SemifreeModule (semifreeResolution X.alg).obj :=
    fun a => ModuleTuple.replacementModule RA a
  let rA : ∀ a, (M a).toDGModule ⟶ (X.obj a).restrictScalars πA :=
    fun a => (ModuleTuple.memberResolution RA a).map
  let rB : ∀ j : Fin B.arity, (ModuleTuple.replacementModule RB j).toDGModule ⟶
      (Y.obj j).restrictScalars πB := fun j => (ModuleTuple.memberResolution RB j).map
  let R₀ : Fin A.arity → SemifreeModule X.alg.obj := fun a => (M a).baseChange πA
  let ρ : ∀ a, (R₀ a).toDGModule ⟶ X.obj a := fun a => DGModule.baseChangeLift πA (rA a)
  have hρ : ∀ a, DGModule.quasiIsomorphisms _ (ρ a) := fun a =>
    DGModule.quasiIsomorphisms_baseChangeLift_of_kernel πA hsA (hk X.alg)
      (ModuleTuple.memberResolution RA a).quasiIsomorphisms_map
  choose g hg using fun j => exists_semifreeTensor_liftAlong (M := M) (F.hom.maps j)
  refine SemifreeTuples.isCoCartesianEdge_edge_of_tensor
    (R := ⟨semifreeResolution X.alg, isSemifree_semifreeResolution X.alg⟩)
    (S := ⟨semifreeResolution Y.alg, isSemifree_semifreeResolution Y.alg⟩)
    (n := A.arity) (m := B.arity) M
    (fun j : Fin B.arity => ModuleTuple.replacementModule RB j) F g (fun j => ?_)
    fun j x => (hg j x).symm
  let S := Koszul.fibre F.hom.indexHom j
  let f₀ : X.alg.obj ⟶ Y.alg.obj := DGModule.degreeZeroHom (Scheme.functionsMap φ.base)
  have sq : F.hom.algHom.hom ≫ πB = πA ≫ f₀ :=
    congrArg InducedCategory.Hom.hom ((resolutionProjNat k).naturality T.algHom)
  obtain ⟨e, he, heq⟩ := exists_tensorBaseChangeComparison (S := S) sq M
  obtain ⟨G, hG⟩ := (T.maps j).exists_precompHom ρ
  obtain ⟨h, hh⟩ := exists_semifreeTensor_liftAlong (M := R₀) G
  have hq : DGModule.quasiIsomorphisms Y.alg.obj h :=
    Scheme.quasiIsomorphisms_tensor_of_isUniversal
      (K := fun a => (A.complex a).obj) (c := fun a => φ.index a = some j)
      (hc := fun _ => mem_fibre) φ.base hA hB (hv j) (w j) (hw j) (fun a => (A.complex a).property)
      (B.complex j).property.1 R₀ ρ hρ h fun i => by
        exact (congrArg h.toLinearMap (semifreeTensorMap_genTuple f₀ R₀ S i).symm).trans
          ((hh _).trans (hG _))
  let q := g j ≫ rB j
  have hL : DGModule.baseChangeLift πB q = e ≫ h := by
    refine ((semifreeTensor F.hom.algHom.hom M S).baseChange πB).hom_ext fun i => ?_
    refine (DGModule.baseChangeLift_gen πB q i).trans
      (Eq.trans ?_ (congrArg h.toLinearMap (he i)).symm)
    refine Eq.trans ?_ ((congrArg h.toLinearMap (semifreeTensorMap_genTuple f₀ R₀ S i).symm).trans
      ((hh _).trans (hG _))).symm
    refine (congrArg (fun v => (rB j).toLinearMap ((g j).toLinearMap v))
      (semifreeTensorMap_genTuple F.hom.algHom.hom M S i).symm).trans ?_
    refine ((congrArg (rB j).toLinearMap (hg j _)).trans
      ((ModuleTuple.isLift_replacementHom (ModuleTuple.restrictHom (resolutionProjNat k) T)
        j).map_apply (genTuple i))).trans ((T.maps j).congr' fun a ha => ?_)
    have ha' : a ∈ S := ha
    have h₀ := genTuple_of_mem (M := R₀) i ha'
    have h₁ := genTuple_of_mem (M := M) i ha'
    refine DGModule.Homog.ext ?_ ?_
    · exact (congrArg DGModule.Homog.degree h₁).trans (congrArg DGModule.Homog.degree h₀).symm
    · refine Eq.trans ?_ (congrArg (ρ a).toLinearMap (congrArg DGModule.Homog.val h₀)).symm
      exact (congrArg (rA a).toLinearMap (congrArg DGModule.Homog.val h₁)).trans
        (DGModule.baseChangeLift_gen πA (rA a) _).symm
  have hq' : DGModule.quasiIsomorphisms _ q := by
    rw [← DGModule.toBaseChangeHom_baseChangeLift πB q, hL]
    exact (DGModule.quasiIsomorphisms _).comp_mem _ _
      (DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel πB hsB (hk Y.alg) _).quasiIsomorphisms
      (DGModule.quasiIsomorphisms_restrictHom πB
        ((DGModule.quasiIsomorphisms _).comp_mem _ _ heq hq))
  let W := DGModule.quasiIsomorphisms (semifreeResolution Y.alg).obj
  have hrB : W (rB j) := (ModuleTuple.memberResolution RB j).quasiIsomorphisms_map
  exact W.of_postcomp (W' := W) (g j) (rB j) hrB hq'

/-- Global sections of a tuple of quasi-isomorphisms on an affine scheme, resolved, give a
coCartesian edge. -/
theorem isCoCartesianEdge_toSemifreeTuples_of_verticalQuasiIso {A B : Scheme.KFlatTuple P}
    {φ : A ⟶ B} (hA : IsAffineOpen (⊤ : A.base.obj.left.Opens))
    (hφ : Scheme.KFlatTuple.verticalQuasiIso P φ) :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
      ((ModuleTuple.toSemifreeTuples k).map (Scheme.KFlatTuple.sectionsTupleMap φ))) := by
  obtain ⟨X, n, K, L, χ, hχ⟩ := hφ
  let (j : Fin n) : Unique {i : Fin n // some i = some j} := Scheme.KFlatTuple.uniqueFiber j
  let v : ∀ j : Fin n, Scheme.ComplexMultilinearMap (Scheme.KFlatTuple.ofHoms χ).base.left
      (fun i : {i : Fin n // some i = some j} => (K i.1).obj) (K j).obj := fun j =>
    Scheme.ComplexMultilinearMap.ofUnique fun i : {i : Fin n // some i = some j} => (K i.1).obj
  exact isCoCartesianEdge_toSemifreeTuples_sectionsTupleMap _ hA hA
    (N := fun j => (K j).obj) (v := v)
    (fun j => Scheme.ComplexMultilinearMap.isUniversal_ofUnique
      (fun i : {i : Fin n // some i = some j} => (K i.1).obj)) (fun j => (χ j).hom)
    fun _ _ _ _ => rfl

variable {C : Type (u + 1)} [Category.{u} C] (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k))
  (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
  (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))

omit [CharZero k] in
include h in
theorem isAffineOpen_top_base (c : C) :
    IsAffineOpen (⊤ : (G.obj c).base.obj.left.Opens) := by
  have e : (G.obj c).base = ((affineSchemes k).obj (b.obj c).1).unop :=
    congrArg (fun t : _ × _ => t.1.unop) (Functor.congr_obj h c)
  rw [e]
  exact isAffineOpen_top (Spec _)

/-- An edge of the family is coCartesian if the one of the global sections is. -/
theorem isCoCartesianEdge_affineFamily_of_sections {c d : C} (f : c ⟶ d)
    (hf : IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
      ((ModuleTuple.toSemifreeTuples k).map (Scheme.KFlatTuple.sectionsTupleMap (G.map f))))) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let F := ModuleTuple.toSemifreeTuples k
  let e := Functor.isoWhiskerRight (affineTuplesIso G b h) F
  have hmap : (affineModel G b h).map f =
      (e.app c).symm.hom ≫ F.map (Scheme.KFlatTuple.sectionsTupleMap (G.map f)) ≫
        (e.app d).hom :=
    ((e.app c).eq_inv_comp).2 (e.hom.naturality f).symm
  have hedge : (affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      SemifreeTuples.edge ((affineModel G b h).map f) :=
    congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [hedge, hmap]
  exact isCoCartesianEdge_edge_iso_comp _ _ _ hf

/-- **A universal map in a diagram of tuples on spectra gives a coCartesian edge.** -/
theorem isCoCartesianEdge_affineFamily {c d : C} (f : c ⟶ d)
    (hf : ∀ j, ((G.map f).map j).IsUniversal) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  isCoCartesianEdge_affineFamily_of_sections G b h f
    (isCoCartesianEdge_toSemifreeTuples_sectionsTupleMap (G.map f) (isAffineOpen_top_base G b h c)
      (isAffineOpen_top_base G b h d) hf (fun _ => 𝟙 _) fun _ _ _ _ => rfl)

/-- **A tuple of quasi-isomorphisms over an isomorphism of algebras and positions gives an
invertible edge.** -/
theorem isInvertibleEdge_affineFamily {c d : C} (f : c ⟶ d) [IsIso (b.map f)]
    (hf : Scheme.KFlatTuple.verticalQuasiIso (qcsSchemes k) (G.map f)) :
    (moduleFamily k).IsInvertibleEdge
      ((affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hbase : SSet.IsInvertibleEdge (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1})
      ((moduleFamilyProj k).app _ ((affineFamily G b h).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f))) := by
    change SSet.IsInvertibleEdge _
      ((affineFamily G b h ≫ moduleFamilyProj k).app _ (ComposableArrows.mk₁ f))
    rw [affineFamily_proj]
    have e : (nerveMap b).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₁ (b.map f) :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact InfinityCat.LocalizationExistence.isInvertibleEdge_app
      ((affinePairs k).hom ≫ resolvedPoints k ▷ InfinityCat.NFin.{u + 1})
      ((congrArg (SSet.IsInvertibleEdge _) e).mpr (isInvertibleEdge_nerve_mk₁ (b.map f)))
  refine IsCoCartesianEdge.isInvertibleEdge_of_base (innerFibration_moduleFamilyProj k)
    (SSet.Edge.mk' ((affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) ?_ hbase
  exact isCoCartesianEdge_affineFamily_of_sections G b h f
    (isCoCartesianEdge_toSemifreeTuples_of_verticalQuasiIso (isAffineOpen_top_base G b h c) hf)

end SatakeTheory.RankOne.DerivedGeometry
