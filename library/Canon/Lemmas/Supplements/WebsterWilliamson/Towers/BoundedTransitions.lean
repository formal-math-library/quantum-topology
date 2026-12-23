import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.TriangleLimit
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.UniversalTransitions

/-!
# Maps of bounded below complexes of projective systems

A map of complexes of projective systems is an isomorphism, if it is so on all members. It is zero,
if it is so on all members, the members of the first complex are the derived reductions of the next
ones, and there are finitely many maps between the members.

## Main results

* `Supplements.Towers.bijective_memberTransition`
* `Supplements.Towers.isIso_of_towerMember`
* `Supplements.Towers.eq_zero_of_towerMember`
-/

open CategoryTheory Limits Opposite DerivedCategory Pretriangulated ZeroObject

noncomputable section

namespace Supplements.Towers

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

section Cohomology

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {P : Type u₂} [Category.{v₂} P] [Abelian P]
  {P' : Type u₃} [Category.{v₃} P'] [Abelian P'] [HasDerivedCategory.{w₁} A]
  [HasDerivedCategory.{w₂} P] [HasDerivedCategory.{w₃} P'] {M : A ⥤ P'} {N : A ⥤ P} {s : P ⥤ P'}
  [M.Additive] [N.Additive] [s.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  [PreservesFiniteLimits N] [PreservesFiniteColimits N] [PreservesFiniteLimits s]
  [PreservesFiniteColimits s] {θ : M ⟶ N ⋙ s}

/-- If a transformation is zero on a complex, then it is zero on the cohomology. -/
theorem app_homologyFunctor_eq_zero {K : DerivedCategory A} (h : (derivedTransition θ).app K = 0)
    (i : ℤ) : θ.app ((homologyFunctor A i).obj K) = 0 := by
  obtain ⟨Z, ⟨e⟩⟩ : ∃ Z, Nonempty (Q.obj Z ≅ K) := ⟨_, ⟨Q.objObjPreimageIso K⟩⟩
  have hZ : Q.map ((complexTransition θ).app Z) = 0 := by
    have h' : (derivedTransition θ).app (Q.obj Z) = 0 := by
      refine (cancel_mono ((N.mapDerivedCategory ⋙ s.mapDerivedCategory).map e.hom)).1 ?_
      refine ((derivedTransition θ).naturality e.hom).symm.trans ?_
      rw [h, comp_zero, zero_comp]
    rw [derivedTransition_app] at h'
    simpa using h'
  have := comp_preservesFiniteLimits N s
  have := comp_preservesFiniteColimits N s
  have hZ' : HomologicalComplex.homologyMap ((complexTransition θ).app Z) i = 0 := by
    have := (homologyFunctorFactors P' i).hom.naturality ((complexTransition θ).app Z)
    dsimp at this
    rw [hZ, Functor.map_zero, zero_comp] at this
    exact (cancel_epi ((homologyFunctorFactors P' i).hom.app _)).1 (this.symm.trans comp_zero.symm)
  have h₀ : θ.app (Z.homology i) = 0 := by
    refine (NatTrans.app_homology (F := M) (G := N ⋙ s) θ (Z.sc i)).trans ?_
    have : ShortComplex.homologyMap ((Z.sc i).mapNatTrans (F := M) (G := N ⋙ s) θ) = 0 := hZ'
    rw [this]
    exact (congrArg (_ ≫ ·) zero_comp).trans comp_zero
  let f : Z.homology i ≅ (homologyFunctor A i).obj K :=
    (homologyFunctorFactors A i).symm.app Z ≪≫ (homologyFunctor A i).mapIso e
  refine (cancel_epi (M.map f.hom)).1 ?_
  rw [θ.naturality, h₀, zero_comp, comp_zero]

end Cohomology

section Members

variable {C : Type*} [Category* C] [Abelian C] {B : ℕ → ObjectProperty C}
  [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).IsClosedUnderQuotients]
  [∀ n, (B n).IsClosedUnderFiniteProducts] [∀ n, (B n).ContainsZero] (hB : Monotone B)
  {A : Type*} [Category* A] [Abelian A] (e : A ≌ System B) [e.functor.Additive]
  [HasDerivedCategory A] [∀ n, HasDerivedCategory (B n).FullSubcategory] {K : DerivedCategory A}

/-- The transition maps of a complex are universal for the bounded below complexes, if it has no
maps to the bounded below complexes whose cohomology has the transition maps zero. -/
theorem bijective_memberTransition (hK : ∀ N : DerivedCategory A, TStructure.t.plus N →
      (∀ i n, (towerTransition hB e n).app ((homologyFunctor A i).obj N) = 0) → ∀ f : K ⟶ N, f = 0)
    {n : ℕ} {W : DerivedCategory (B n).FullSubcategory} (hW : TStructure.t.plus W) :
    Function.Bijective fun f : (towerMember e n).mapDerivedCategory.obj K ⟶ W ↦
      memberTransition hB e n K ≫ (classInclusion hB n).mapDerivedCategory.map f := by
  let _ : HasDerivedCategory (Family B) := .standard _
  obtain ⟨a, hW⟩ := hW
  obtain ⟨W', i⟩ := exists_familyMember_iso (Function.update (fun _ ↦ 0) n W)
  have h := (bijective_derivedTransition_iff hB e fun m ↦ (i m).some).1
    (bijective_comp_map_of_orthogonal (K := K) (derivedTransition (familyTransition hB e))
      (towerAdjunction hB e).mapDerived (isIso_lift_derivedDifference hB e 0) fun N hN ⟨j⟩ ↦ ?_) n
  · rwa [Function.update_self] at h
  have hN' : N.IsGE a := (isGE_iff_towerMember e).2 fun m ↦ by
    have : (Function.update (fun m ↦ (0 : DerivedCategory (B m).FullSubcategory)) n W
        m).IsGE a := by
      obtain rfl | hm := eq_or_ne m n
      · rw [Function.update_self]
        exact ⟨hW.ge⟩
      · rw [Function.update_of_ne hm]
        exact TStructure.t.isGE_of_isZero (isZero_zero _) a
    exact TStructure.t.isGE_of_iso ((memberIso e m).app N ≪≫
      (familyMember B m).mapDerivedCategory.mapIso j ≪≫ (i m).some).symm a
  have key {N : DerivedCategory A} (h : TStructure.t.plus N)
      (hN : (derivedTransition (familyTransition hB e)).app N = 0) (f : K ⟶ N) : f = 0 :=
    hK N h (fun i m ↦
      app_homologyFunctor_eq_zero ((derivedTransition_eq_zero_iff hB e).1 hN m) i) f
  refine ⟨key ⟨a, hN'⟩ hN, key ⟨a - 1, TStructure.t.isGE_shift N a 1 (a - 1) (by lia)⟩ ?_⟩
  rw [NatTrans.app_shift (derivedTransition (familyTransition hB e)) (1 : ℤ), hN]
  simp

/-- A map of complexes is an isomorphism, if it is so on all members. -/
theorem isIso_of_towerMember {L : DerivedCategory A} {f : K ⟶ L}
    (h : ∀ n, IsIso ((towerMember e n).mapDerivedCategory.map f)) : IsIso f := by
  let _ : HasDerivedCategory (Family B) := .standard _
  have : IsIso ((towerFamily e).mapDerivedCategory.map f) := isIso_of_familyMember _ fun n ↦
    (NatIso.isIso_map_iff (memberIso e n) f).1 (h n)
  exact isIso_of_reflects_iso f (towerFamily e).mapDerivedCategory

/-- A map of complexes is zero, if it is so on all members, the transition maps of the first complex
are universal, and there are finitely many maps between the members. -/
theorem eq_zero_of_towerMember {L : DerivedCategory A}
    (h : ∀ n, Finite ((towerMember e n).mapDerivedCategory.obj (K⟦(1 : ℤ)⟧) ⟶
      (towerMember e n).mapDerivedCategory.obj L))
    (h' : ∀ n, Function.Surjective fun f : (towerMember e n).mapDerivedCategory.obj (K⟦(1 : ℤ)⟧) ⟶
      (towerMember e n).mapDerivedCategory.obj L ↦ memberTransition hB e n (K⟦(1 : ℤ)⟧) ≫
        (classInclusion hB n).mapDerivedCategory.map f)
    {g : K ⟶ L} (hg : ∀ n, (towerMember e n).mapDerivedCategory.map g = 0) : g = 0 := by
  obtain ⟨d, hd, hd'⟩ := exists_addMonoidHom_member hB e K L
  obtain ⟨y, rfl⟩ := (hd' g).1 hg
  choose r hr using fun n f ↦ h' n (y n + f ≫ memberTransition hB e n L)
  obtain ⟨f, hf⟩ := exists_compatible (H := fun n ↦ (towerMember e n).mapDerivedCategory.obj
    (K⟦(1 : ℤ)⟧) ⟶ (towerMember e n).mapDerivedCategory.obj L) r
  refine (hd y).2 ⟨f, fun n ↦ ?_⟩
  rw [← hf n, sub_eq_iff_eq_add]
  exact hr n _

end Members

end Supplements.Towers
