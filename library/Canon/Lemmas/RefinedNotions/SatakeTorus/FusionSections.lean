import Canon.Lemmas.LanglandsSatake.Torus.FusionSheaf
import Canon.Lemmas.RefinedNotions.SatakeTorus.ExchangeUnique
import Canon.Lemmas.RefinedNotions.SatakeTorus.Kuenneth

/-!
# Sections of a fusion product and convolutions of D-modules

Over two equal points of a smooth connected curve the fusion product of two equivariant D-modules
`A` and `B` on the affine Grassmannian of a torus is their convolution `A ⋆ B`: the value of a
section there is a sum of convolutions `v ⋆ w`.  A map from `A ⋆ B` to `B ⋆ A` that takes `a ⋆ b` to
`b ⋆ a` takes this value to that of the section with exchanged factors, and no other map does.

## Main definitions

* `RefinedNotions.TorusDModule.pairToCohomology`: the values of a fusion product in the cohomology of a
  convolution.

## Main results

* `RefinedNotions.TorusDModule.bijective_pairToCohomology`: the two cohomologies are the same.
* `RefinedNotions.TorusDModule.map_fusionValue`: the exchange on the sections of the fusion product.
* `RefinedNotions.TorusDModule.eq_of_map_fusionValue`: the sections over equal points determine a map.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory LanglandsStatement DirectSum
open StatementNotions.SatakeTorus TopologicalSpace
open scoped TensorProduct

namespace RefinedNotions.TorusDModule

open scoped Classical
open LanglandsSatake.Torus (stalks)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- An equivariant D-module as the family of its stalks at the rational points. -/
abbrev stalkFamily (A : TorusDModule k M) : TorusSatakeCat k M :=
  (dModuleEquivalence k M).functor.obj A

variable {A B C D : TorusDModule k M}

/-- The cohomology `H^*(A) ⊗ H^*(B)`, formed from the stalks of `A` and `B`, in that of a
convolution product of `A` and `B`: an element `v` of the stalk at `a` and an element `w` of that at
`b` give the class of `v ⋆ w` at `a + b`. -/
def pairToCohomology (c : ConvolutionProduct A B C) :
    pairCohomology (stalkFamily A) (stalkFamily B) →ₗ[k] (deRhamCohomology k M).obj C :=
  toModule k _ _ fun p => TensorProduct.lift
    (((c.rational p.1 p.2).compr₂ (cohomologyClass C (p.1 + p.2))).compl₁₂
      ((stalksDModuleIso A).hom p.1).hom ((stalksDModuleIso B).hom p.2).hom)

theorem pairToCohomology_lof (c : ConvolutionProduct A B C) (a b : TorusGrassmannianPoints k M)
    (v : (stalks k M).obj (stalkFamily A) a) (w : (stalks k M).obj (stalkFamily B) b) :
    pairToCohomology c (lof k _ _ (a, b) (v ⊗ₜ[k] w)) = cohomologyClass C (a + b)
      (c.rational a b ((stalksDModuleIso A).hom a v) ((stalksDModuleIso B).hom b w)) :=
  (toModule_lof _ _ _).trans rfl

/-- **The value `v ⊗ w` of the fusion product is the convolution `v ⋆ w`.** -/
theorem pairToCohomology_tmul (c : ConvolutionProduct A B C) {a b y : TorusGrassmannianPoints k M}
    {g : LoopGroup k (AddMonoidAlgebra k M) (Red (CommAlgCat.of k k))}
    {p : TwistedDRPoint k M (CommAlgCat.of k k)}
    (h : IsTwistedClass g (constPoint _ a) (constPoint _ b) (constPoint _ y) p)
    (v : (stalks k M).obj (stalkFamily A) a) (w : (stalks k M).obj (stalkFamily B) b) :
    pairToCohomology c (lof k _ _ (a, b) (v ⊗ₜ[k] w)) = cohomologyClass C y
      (c.mul h ((stalksDModuleIso A).hom a v) ((stalksDModuleIso B).hom b w)) := by
  have hy : a + b = y := by
    have := h.degree_eq (default : PrimeSpectrum k)
    rwa [degree_constPoint, degree_constPoint, degree_constPoint, eq_comm] at this
  rw [cohomologyClass_mul c hy, cohomologyProduct_class, pairToCohomology_lof]

/-- **The cohomology of a convolution product of `A` and `B` is `H^*(A) ⊗ H^*(B)`.** -/
theorem bijective_pairToCohomology (c : ConvolutionProduct A B C) :
    Function.Bijective (pairToCohomology c) := by
  let P : ModuleCat.{u} k := .of k (pairCohomology (stalkFamily A) (stalkFamily B))
  let ι (p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M) :
      ((stalks k M).obj (stalkFamily A) p.1 ⊗ (stalks k M).obj (stalkFamily B) p.2 :
        ModuleCat.{u} k) →ₗ[k] P :=
    lof k _ (fun p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M =>
      ((stalks k M).obj (stalkFamily A) p.1 ⊗ (stalks k M).obj (stalkFamily B) p.2 :
        ModuleCat.{u} k)) p
  obtain ⟨f, hf, -⟩ := existsUnique_rational_factor c (fun _ => P) fun a b =>
    ((TensorProduct.mk k _ _).compr₂ (ι (a, b))).compl₁₂ ((stalksDModuleIso A).inv a).hom
      ((stalksDModuleIso B).inv b).hom
  let n : (deRhamCohomology k M).obj C →ₗ[k] P :=
    sigmaLift (X := fun y => (TorusDModule.fibre y).obj C) f
  have hn (y) (v : rationalValue C.crystal y) : n (cohomologyClass C y v) = f y v :=
    sigmaLift_apply (X := fun y => (TorusDModule.fibre y).obj C) f y v
  have hinv (A : TorusDModule k M) (a v) :
      ((stalksDModuleIso A).inv a).hom ((stalksDModuleIso A).hom a v) = v :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun (stalksDModuleIso A).hom_inv_id a)) v
  have hhom (A : TorusDModule k M) (a v) :
      ((stalksDModuleIso A).hom a).hom ((stalksDModuleIso A).inv a v) = v :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun (stalksDModuleIso A).inv_hom_id a)) v
  have hl : n ∘ₗ pairToCohomology c = LinearMap.id :=
    DirectSum.linearMap_ext k fun ⟨a, b⟩ => TensorProduct.ext' fun v w =>
      (congrArg n (pairToCohomology_lof c a b v w)).trans <| (hn _ _).trans <|
        (hf a b _ _).trans <| congrArg (ι (a, b)) (congrArg₂ (· ⊗ₜ[k] ·) (hinv A a v) (hinv B b w))
  have hr : pairToCohomology c ∘ₗ n = LinearMap.id := cohomology_ext fun y v =>
    Submodule.eq_top_iff'.1 (c.eq_top_of_rational_mem (fun y => LinearMap.eqLocus
      (pairToCohomology c ∘ₗ n ∘ₗ cohomologyClass C y) (cohomologyClass C y)) (fun a b v w =>
        (congrArg (pairToCohomology c) ((hn _ _).trans (hf a b v w))).trans <|
          (pairToCohomology_lof c a b _ _).trans <| congrArg (cohomologyClass C (a + b)) <|
            congrArg₂ (c.rational a b · ·) (hhom A a v) (hhom B b w)) y) v
  exact Function.bijective_iff_has_inverse.2 ⟨n, LinearMap.congr_fun hl, LinearMap.congr_fun hr⟩

/-- A map that takes `a ⋆ b` to `b ⋆ a` exchanges the factors on cohomology. -/
theorem map_comp_pairToCohomology (c : ConvolutionProduct A B C) (d : ConvolutionProduct B A D)
    {φ : C ⟶ D}
    (hφ : ∀ {R : CommAlgCat.{u} k} {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : DRPoint k M R} {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x) (b : B.crystal.value R y),
      Crystal.valueMap φ.1 R z (c.mul h a b) = d.mul h' b a) :
    ((deRhamCohomology k M).map φ).hom ∘ₗ pairToCohomology c =
      pairToCohomology d ∘ₗ exchangeFactors _ _ := by
  refine DirectSum.linearMap_ext k fun ⟨a, b⟩ => TensorProduct.ext' fun v w => ?_
  obtain ⟨g, p, h⟩ := exists_isTwistedClass_constPoint k M a b
  obtain ⟨g', p', h'⟩ := SatakeTorus.exists_isTwistedClass_swap h
  refine (congrArg ((deRhamCohomology k M).map φ).hom (pairToCohomology_tmul c h v w)).trans ?_
  refine (map_cohomologyClass φ (a + b) _).trans ?_
  refine (congrArg (cohomologyClass D (a + b)) (hφ h h' _ _)).trans ?_
  refine (pairToCohomology_tmul d h' w v).symm.trans ?_
  exact congrArg (pairToCohomology d) (exchangeFactors_lof (a, b) (v ⊗ₜ[k] w)).symm

/-- Maps out of a convolution product are determined by their effect on cohomology. -/
theorem eq_of_map_comp_pairToCohomology (c : ConvolutionProduct A B C) {φ ψ : C ⟶ D}
    (h : ((deRhamCohomology k M).map φ).hom ∘ₗ pairToCohomology c =
      ((deRhamCohomology k M).map ψ).hom ∘ₗ pairToCohomology c) : φ = ψ := by
  have hH : (deRhamCohomology k M).map φ = (deRhamCohomology k M).map ψ :=
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      obtain ⟨x, rfl⟩ := (bijective_pairToCohomology c).2 x
      exact LinearMap.congr_fun h x)
  refine (rationalValues k M).map_injective (ObjectProperty.hom_ext _ (funext fun y => ?_))
  refine (cancel_mono (Limits.Sigma.ι (fun y => (TorusDModule.fibre y).obj D) y)).1 ?_
  refine (Limits.Sigma.ι_map (fun y => (TorusDModule.fibre y).map φ) y).symm.trans
    (Eq.trans ?_ (Limits.Sigma.ι_map (fun y => (TorusDModule.fibre y).map ψ) y))
  exact congrArg (Limits.Sigma.ι (fun y => (TorusDModule.fibre y).obj C) y ≫ ·) hH

section Curve

attribute [local instance] zariskiTopologyPoints

/-- **The exchange on the sections of the fusion product**: a map that takes `a ⋆ b` to `b ⋆ a`
takes the value of a section of the fusion product of `A` and `B` to that of the section with
exchanged factors of the fusion product of `B` and `A`. -/
theorem map_fusionValue {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] [ConnectedSpace X.left] (c : ConvolutionProduct A B C)
    (d : ConvolutionProduct B A D) {φ : C ⟶ D}
    (hφ : ∀ {R : CommAlgCat.{u} k} {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : DRPoint k M R} {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x) (b : B.crystal.value R y),
      Crystal.valueMap φ.1 R z (c.mul h a b) = d.mul h' b a) {V : Opens (PairPoint M X)}
    (s : (fusionProduct X (stalkFamily A) (stalkFamily B)).obj.obj
      (op ((Opens.map (exchangePoints M X)).obj V))) (y : (Opens.map (exchangePoints M X)).obj V) :
    ((deRhamCohomology k M).map φ).hom (pairToCohomology c (fusionValue s y)) =
      pairToCohomology d
        (fusionValue ((fusionProductExchange X _ _).hom.hom.app (op V) s) ⟨y.1.exchange, y.2⟩) :=
  (LinearMap.congr_fun (map_comp_pairToCohomology c d hφ) (fusionValue s y)).trans
    (congrArg (pairToCohomology d) (fusionValue_exchange s y).symm)

/-- **The values of the sections over two equal points of the curve determine a map** out of a
convolution product. -/
theorem eq_of_map_fusionValue (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [ConnectedSpace X.left]
    (c : ConvolutionProduct A B C) {φ ψ : C ⟶ D}
    (h : ∀ (s : (fusionProduct X (stalkFamily A) (stalkFamily B)).obj.obj (op ⊤))
      (y : (⊤ : Opens (PairPoint M X))), y.1.coordinate false = y.1.coordinate true →
        ((deRhamCohomology k M).map φ).hom (pairToCohomology c (fusionValue s y)) =
          ((deRhamCohomology k M).map ψ).hom (pairToCohomology c (fusionValue s y))) : φ = ψ := by
  refine eq_of_map_comp_pairToCohomology c <|
    DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => ?_
  obtain ⟨y, hy, hyy⟩ := LanglandsSatake.exists_mem_closure_coordinate_eq (X := X) p.1 p.2
  have hp : DFinsupp.filter (fun p => y ∈ closure (pairStratum p.1 p.2)) (lof k _ _ p v) =
    (lof k _ _ p v : pairCohomology (stalkFamily A) (stalkFamily B)) :=
      DFinsupp.filter_single_pos _ _ hy
  exact (congrArg (((deRhamCohomology k M).map φ).hom ∘ₗ pairToCohomology c) hp).symm.trans
    ((h ⟨_, filter_mem_fusionSections _ ⊤⟩ ⟨y, trivial⟩ hyy).trans
      (congrArg (((deRhamCohomology k M).map ψ).hom ∘ₗ pairToCohomology c) hp))

end Curve

end RefinedNotions.TorusDModule

end
