/-
The homology sequence of a twist of the zigzag algebra, on elements.
-/
import Canon.Zigzag.TwistFunctor
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# The homology sequence of a twist

The twist at `i` of an object `K` is the cone of the multiplication `P_i ⊗ e_i K → K`. As
`P_i ⊗ e_i -` is exact, the homology sequence of the cone reads

`P_i ⊗ e_i H^b K → H^b K → H^b (T_i K) → P_i ⊗ e_i H^{b+1} K → H^{b+1} K`,

with the multiplications at both ends.

## Main results

* `ZigzagAlgebra.exists_eq_of_exact`: exact sequences of modules are exact on elements.
* `ZigzagAlgebra.exists_twist_homology_sequence`: the sequence, exact on elements.
-/

universe u

open CategoryTheory Limits CochainComplex

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

/-- An exact sequence of finitely generated graded modules is exact on elements. -/
theorem exists_eq_of_exact {S : ShortComplex (ModuleCat k m)} (hS : S.Exact) {x : S.X₂.obj}
    (hx : S.g.hom.1 x = 0) : ∃ y, S.f.hom.1 y = x := by
  have := (finiteModules k m).preservesEpimorphisms_ι_of_isNormalMonoCategory
  have : Module.Finite (ZigzagAlgebra k m) S.X₂.obj := S.X₂.2
  let K : ModuleCat k m :=
    ⟨GradedModuleCatB.kernelObj S.g.hom, GradedModuleCatB.finite_kernelObj _⟩
  let ι : K ⟶ S.X₂ := ObjectProperty.homMk (GradedModuleCatB.kernelι S.g.hom)
  have hι : ι ≫ S.g = 0 := ObjectProperty.hom_ext _ (GradedModuleCatB.kernelι_comp _)
  obtain ⟨A, π, hπ, x₁, fac⟩ := hS.exact_up_to_refinements ι hι
  have : Epi π.hom := inferInstanceAs (Epi ((finiteModules k m).ι.map π))
  obtain ⟨a, ha⟩ := GradedModuleCatB.surjective_of_epi_hom π.hom ⟨x, hx⟩
  refine ⟨x₁.hom.1 a, ?_⟩
  have h := congrArg (fun j : A ⟶ S.X₂ => j.hom.1 a) fac
  exact h.symm.trans (congrArg (fun y => ι.hom.1 y) ha)

/-- An exact pair of morphisms, moved along isomorphisms, is exact on elements. -/
theorem apply_eq_zero_iff_of_exact {A B C A' B' C' : ModuleCat k m} {f : A ⟶ B} {g : B ⟶ C}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) {f' : A' ⟶ B'} {g' : B' ⟶ C'}
    (a : A ≅ A') (c : B ≅ B') (d : C ≅ C') (hf : f ≫ c.hom = a.hom ≫ f')
    (hg : g ≫ d.hom = c.hom ≫ g') (x : B'.obj) :
    g'.hom.1 x = 0 ↔ ∃ y, f'.hom.1 y = x := by
  have w' : f' ≫ g' = 0 := by
    rw [← cancel_epi a.hom, ← reassoc_of% hf, ← hg, reassoc_of% w, zero_comp, comp_zero]
  have h' : (ShortComplex.mk f' g' w').Exact :=
    ShortComplex.exact_of_iso (ShortComplex.isoMk a c d hf.symm hg.symm) h
  refine ⟨fun hx => exists_eq_of_exact h' hx, ?_⟩
  rintro ⟨y, rfl⟩
  exact congrArg (fun j : A' ⟶ C' => j.hom.1 y) w'

/-- The comparison of the homology of a short complex with its image under the identity functor is
the identity. -/
theorem mapHomologyIso_id_hom (S : ShortComplex (ModuleCat k m)) :
    (S.mapHomologyIso (𝟭 (ModuleCat k m))).hom = 𝟙 S.homology := by
  let d := S.homologyData.left
  have h0 : d.homologyIso.hom = 𝟙 S.homology := S.leftHomologyIso.inv_hom_id
  have hc : (d.map (𝟭 (ModuleCat k m))).cyclesIso.hom = d.cyclesIso.hom :=
    (cancel_mono d.i).1 ((d.map (𝟭 (ModuleCat k m))).cyclesIso_hom_comp_i.trans
      d.cyclesIso_hom_comp_i.symm)
  refine (cancel_epi S.homologyπ).1 ?_
  exact ((d.map (𝟭 (ModuleCat k m))).homologyπ_comp_homologyIso_hom).trans
    ((congrArg (· ≫ d.π) hc).trans
      (d.homologyπ_comp_homologyIso_hom.symm.trans (congrArg (S.homologyπ ≫ ·) h0)))

/-- The multiplication on a complex induces, on homology, the multiplication on the homology. -/
theorem homologyMap_complexEvaluation (i : Fin m) (K : CochainComplex (ModuleCat k m) ℤ) (b : ℤ) :
    HomologicalComplex.homologyMap ((complexEvaluation i).app K) b =
      ((K.sc b).mapHomologyIso (projectiveTensor i)).hom ≫
        (evaluation i).app (K.homology b) := by
  have h := NatTrans.app_homology (evaluation (k := k) i) (K.sc b)
  have hid : ((K.sc b).mapHomologyIso (𝟭 (ModuleCat k m))).hom = 𝟙 (K.sc b).homology :=
    mapHomologyIso_id_hom (K.sc b)
  refine Eq.trans ?_ ((congrArg (((K.sc b).mapHomologyIso (projectiveTensor i)).hom ≫ ·)
    h.symm).trans ?_)
  · exact ((Iso.hom_inv_id_assoc _ _).trans
      ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _))).symm
  · rfl

/-- The homology sequence of the twist at `i`, on elements: there are maps
`r : H^b X → H^b (T_i X)` and `δ : H^b (T_i X) → P_i ⊗ e_i H^{b+1} X` such that the sequence
through the two multiplications is exact. -/
theorem exists_twist_homology_sequence (i : Fin m) (X : DerivedCategory (ModuleCat k m))
    (b b' : ℤ) (hb : b + 1 = b') :
    ∃ (r : (DerivedCategory.homologyFunctor _ b).obj X ⟶
          (DerivedCategory.homologyFunctor _ b).obj ((twistDerived i).obj X))
      (δ : (DerivedCategory.homologyFunctor _ b).obj ((twistDerived i).obj X) ⟶
          (projectiveTensor i).obj ((DerivedCategory.homologyFunctor _ b').obj X)),
      (∀ x, r.hom.1 x = 0 ↔
        ∃ y, ((evaluation i).app ((DerivedCategory.homologyFunctor _ b).obj X)).hom.1 y = x) ∧
      (∀ w, δ.hom.1 w = 0 ↔ ∃ x, r.hom.1 x = w) ∧
      ∀ z, ((evaluation i).app ((DerivedCategory.homologyFunctor _ b').obj X)).hom.1 z = 0 ↔
        ∃ w, δ.hom.1 w = z := by
  let K := DerivedCategory.Q.objPreimage X
  let e : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  let H := fun n => DerivedCategory.homologyFunctor (ModuleCat k m) n
  let θ : ∀ n, K.homology n ≅ (H n).obj X := fun n =>
    ((DerivedCategory.homologyFunctorFactors _ n).app K).symm ≪≫ (H n).mapIso e
  let φ := (complexEvaluation i).app K
  let θ' : (mappingCone φ).homology b ≅ (H b).obj ((twistDerived i).obj X) :=
    ((DerivedCategory.homologyFunctorFactors _ b).app (mappingCone φ)).symm ≪≫
      (H b).mapIso (((twistDerivedFactors i).app K).symm ≪≫ (twistDerived i).mapIso e)
  let α : ∀ n, (((projectiveTensor i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n
      ≅ (projectiveTensor i).obj ((H n).obj X) := fun n =>
    (K.sc n).mapHomologyIso (projectiveTensor i) ≪≫ (projectiveTensor i).mapIso (θ n)
  have hα : ∀ n, HomologicalComplex.homologyMap φ n ≫ (θ n).hom =
      (α n).hom ≫ (evaluation i).app ((H n).obj X) := fun n => by
    have hn := (evaluation (k := k) i).naturality (θ n).hom
    exact (congrArg (· ≫ (θ n).hom) (homologyMap_complexEvaluation i K n)).trans
      ((Category.assoc _ _ _).trans ((congrArg _ hn.symm).trans (Category.assoc _ _ _).symm))
  have hT : DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle φ) ∈ distTriang _ :=
    DerivedCategory.mappingCone_triangle_distinguished φ
  let r : (H b).obj X ⟶ (H b).obj ((twistDerived i).obj X) :=
    (θ b).inv ≫ HomologicalComplex.homologyMap (mappingCone.inr φ) b ≫ θ'.hom
  let δ : (H b).obj ((twistDerived i).obj X) ⟶ (projectiveTensor i).obj ((H b').obj X) :=
    θ'.inv ≫ CochainComplex.homologyδOfTriangle (mappingCone.triangle φ) b b' hb ≫ (α b').hom
  have hr : HomologicalComplex.homologyMap (mappingCone.inr φ) b ≫ θ'.hom = (θ b).hom ≫ r :=
    ((θ b).hom_inv_id_assoc _).symm
  have hδ : CochainComplex.homologyδOfTriangle (mappingCone.triangle φ) b b' hb ≫ (α b').hom =
      θ'.hom ≫ δ := (θ'.hom_inv_id_assoc _).symm
  exact ⟨r, δ,
    apply_eq_zero_iff_of_exact (CochainComplex.homologyMap_exact₂_of_distTriang _ hT b)
      (α b) (θ b) θ' (hα b) hr,
    apply_eq_zero_iff_of_exact (CochainComplex.homologyMap_exact₃_of_distTriang _ hT b b' hb)
      (θ b) θ' (α b') hr hδ,
    apply_eq_zero_iff_of_exact (CochainComplex.homologyMap_exact₁_of_distTriang _ hT b b' hb)
      θ' (α b') (θ b') hδ (hα b')⟩

end ZigzagAlgebra
