import Canon.Comodule.Forgetful
import Canon.Lemmas.LanglandsSatake.Semisimple.SatakeSemisimple
import Canon.Lemmas.LanglandsSatake.TrivialReductive
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemExistence
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.LanglandsStatement.TrivialGroupSystem

/-!
# Vector spaces in the Satake category of the trivial group

A linear, faithful functor to vector spaces that has a line as the value of some object receives
every functor to finite-dimensional vector spaces: such a space goes to a sum of copies of that
object. For the trivial group the intersection cohomology of weight zero is such an object, so
every category of representations maps to the Satake category compatibly with the fibre functors.

## Main results

* `SatakeTheory.exists_functor_of_line`: the lift along a functor with a line.
* `SatakeTheory.TrivialGroupSatake.exists_line`: the line for the trivial group.
* `SatakeTheory.TrivialGroupSatake.exists_functor`: representations in the Satake category.
-/

noncomputable section

universe u v w w₁ w₂

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakeTheory

section Lift

variable {k : Type u} [Field k] {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] (ω : C ⥤ ModuleCat.{u} k) [ω.Additive] [ω.Linear k] [ω.Faithful]

/-- A functor to finite-dimensional spaces lifts along a faithful linear functor with a line. -/
theorem exists_functor_of_line {D : Type w₁} [Category.{w₂} D] (F : D ⥤ ModuleCat.{u} k)
    [∀ V, Module.Finite k (F.obj V)] {A : C} (φ : ω.obj A ≅ ModuleCat.of k k) :
    ∃ S : D ⥤ C, Nonempty (S ⋙ ω ≅ F) := by
  let b : ∀ V, Module.Basis (Fin (Module.finrank k (F.obj V))) k (F.obj V) :=
    fun V => Module.finBasis k (F.obj V)
  let T : D → C := fun V => ⨁ fun _ : Fin (Module.finrank k (F.obj V)) => A
  let toSpace : ∀ V, ω.obj (T V) →ₗ[k] F.obj V := fun V => ∑ i,
    (LinearMap.toSpanSingleton k (F.obj V) (b V i)).comp
      ((ω.map (biproduct.π (fun _ : Fin (Module.finrank k (F.obj V)) => A) i) ≫ φ.hom).hom)
  let ofSpace : ∀ V, F.obj V →ₗ[k] ω.obj (T V) := fun V => (b V).constr k fun i =>
    (φ.inv ≫ ω.map (biproduct.ι (fun _ : Fin (Module.finrank k (F.obj V)) => A) i)).hom (1 : k)
  have hφ : ∀ z : ω.obj A, (φ.hom.hom z : k) • φ.inv.hom (1 : k) = z := fun z => by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact φ.hom_inv_id_apply z
  have h_apply : ∀ V (x : ω.obj (T V)), toSpace V x = ∑ i,
      (φ.hom.hom ((ω.map (biproduct.π (fun _ : Fin (Module.finrank k (F.obj V)) => A) i)).hom x) : k)
        • b V i := fun V x => by
    simp [toSpace]
  have hof : ∀ V i, ofSpace V (b V i) = (ω.map (biproduct.ι
      (fun _ : Fin (Module.finrank k (F.obj V)) => A) i)).hom (φ.inv.hom (1 : k)) := fun V i =>
    (b V).constr_basis k _ i
  have h1 : ∀ V (x : ω.obj (T V)), ofSpace V (toSpace V x) = x := fun V x => by
    rw [h_apply, map_sum]
    simp only [map_smul, hof]
    simp only [← map_smul (ω.map _).hom, hφ]
    have key : ∑ i, ω.map (biproduct.π (fun _ : Fin (Module.finrank k (F.obj V)) => A) i ≫
        biproduct.ι (fun _ : Fin (Module.finrank k (F.obj V)) => A) i) = 𝟙 (ω.obj (T V)) := by
      rw [← Functor.map_sum, biproduct.total, ω.map_id]
    have := congrArg (fun m => m.hom x) key
    refine Eq.trans ?_ (this.trans rfl)
    simp [ModuleCat.hom_sum]
  have h2 : ∀ V (v : F.obj V), toSpace V (ofSpace V v) = v := fun V => by
    suffices h : (toSpace V).comp (ofSpace V) = LinearMap.id from LinearMap.congr_fun h
    refine (b V).ext fun i => ?_
    rw [LinearMap.comp_apply, hof, h_apply, LinearMap.id_apply, Finset.sum_eq_single i]
    · rw [← ConcreteCategory.comp_apply (ω.map _) (ω.map _), ← ω.map_comp, biproduct.ι_π_self]
      simp
    · intro j _ hj
      rw [← ConcreteCategory.comp_apply (ω.map _) (ω.map _), ← ω.map_comp,
        biproduct.ι_π_ne _ hj.symm]
      simp
    · simp
  let e : ∀ V, ω.obj (T V) ≅ F.obj V := fun V =>
    { hom := ModuleCat.ofHom (toSpace V)
      inv := ModuleCat.ofHom (ofSpace V)
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext (h1 V))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext (h2 V)) }
  have hfull : ∀ V W (g : F.obj V ⟶ F.obj W),
      ∃ m : T V ⟶ T W, ω.map m = (e V).hom ≫ g ≫ (e W).inv := fun V W g => by
    refine ⟨∑ i, ∑ j, (b W).repr (g.hom (b V i)) j •
      (biproduct.π (fun _ : Fin (Module.finrank k (F.obj V)) => A) i ≫
        biproduct.ι (fun _ : Fin (Module.finrank k (F.obj W)) => A) j), ?_⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change _ = ofSpace W (g.hom (toSpace V x))
    rw [h_apply, map_sum, map_sum]
    simp only [Functor.map_sum, Functor.map_smul, ω.map_comp, ModuleCat.hom_sum,
      ModuleCat.hom_smul, ModuleCat.hom_comp, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← (b W).sum_repr (g.hom (b V i))]
    simp only [map_sum, map_smul, hof, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [smul_comm, ← map_smul, hφ]
  choose m hm using hfull
  exact ⟨{ obj := T
           map := fun {V W} f => m V W (F.map f)
           map_id := fun V => ω.map_injective (by rw [hm, ω.map_id, F.map_id]; simp)
           map_comp := fun f g => ω.map_injective (by rw [ω.map_comp, hm, hm, hm]; simp) },
    ⟨NatIso.ofComponents e fun {V W} f => by
      change ω.map (m V W (F.map f)) ≫ (e W).hom = (e V).hom ≫ F.map f
      rw [hm]
      simp⟩⟩

end Lift

namespace TrivialGroupSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

open LanglandsStatement.TrivialGroup

attribute [local instance] isIso_pointAmbient_hom preservesFiniteLimits_pointPushforward
  preservesFiniteColimits_pointPushforward zariskiTopologyPoints

variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

/-- For the trivial group some object of the Satake category has a line as its cohomology. -/
theorem exists_line : ∃ A : (pointRealisation k).SatakeCategory (borelTorus k),
    Nonempty (((pointRealisation k).cohomology (borelTorus k) (levelClass k)).obj A ≅
      ModuleCat.of k k) := by
  have hG := LanglandsSatake.isReductive_field k
  have hd : (borelTorus k).IsDominant 0 := fun _ _ => le_rfl
  have hγ := isFundamentalClass_levelClass k
  obtain ⟨A, hA⟩ :=
    MatrixRealisation.exists_isIntersectionCohomologySystem hG (borelTorus k) (pointRealisation k)
      hd
  let Wg := LanglandsSatake.weightGrading (pointRealisation k) (borelTorus k) (levelClass k) hG hγ
  have htop : (pointRealisation k).closureWeightPart (borelTorus k) (levelClass k) A 0 = ⊤ :=
    top_le_iff.1 ((Wg.iSup_eq_top A).ge.trans (iSup_le fun l => by
      rw [show l = 0 from AddMonoidHom.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero, map_zero]]
      rfl))
  have hne := LanglandsSatake.closureWeightPart_self_ne_bot hG (borelTorus k)
    (pointRealisation k) (levelClass k) hγ hd hA
  have hle := LanglandsSatake.finrank_closureWeightPart_le_one hG (borelTorus k)
    (pointRealisation k) (levelClass k) hγ (c := 0) (fun _ _ => rfl) hA
  rw [htop] at hne hle
  have := LanglandsSatake.finite_cohomology hG (borelTorus k) (pointRealisation k) (levelClass k)
    hγ A
  rw [finrank_top] at hle
  have h1 : Module.finrank k
      (((pointRealisation k).cohomology (borelTorus k) (levelClass k)).obj A) = 1 := by
    refine le_antisymm hle (Nat.one_le_iff_ne_zero.2 fun h0 => hne ?_)
    have := Module.finrank_zero_iff.1 h0
    exact Subsingleton.elim _ _
  exact ⟨A, ⟨(LinearEquiv.ofFinrankEq _ k (h1.trans (Module.finrank_self k).symm)).toModuleIso⟩⟩

/-- The representations of any group over the field map to the Satake category of the trivial
group, compatibly with the fibre functors. -/
theorem exists_functor (B : Type u) [CommRing B] [HopfAlgebra k B] :
    ∃ S : FDComod k B ⥤ (pointRealisation k).SatakeCategory (borelTorus k),
      Nonempty (S ⋙ (pointRealisation k).cohomology (borelTorus k) (levelClass k) ≅
        FDComod.forgetModule) := by
  have hG := LanglandsSatake.isReductive_field k
  have := (pointRealisation k).hasFiniteBiproducts_satakeCategory (borelTorus k)
  have := LanglandsSatake.additive_cohomology (pointRealisation k) (borelTorus k) (levelClass k)
  have := LanglandsSatake.linear_cohomology (pointRealisation k) (borelTorus k) (levelClass k)
  have := LanglandsSatake.faithful_cohomology hG (borelTorus k) (pointRealisation k) (levelClass k)
    (isFundamentalClass_levelClass k)
  obtain ⟨A, ⟨φ⟩⟩ := exists_line k
  have : ∀ V : FDComod k B, Module.Finite k (FDComod.forgetModule.obj V) := fun V => V.isFinite
  exact exists_functor_of_line _ FDComod.forgetModule φ

end TrivialGroupSatake

end SatakeTheory

end
