import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CompositionBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftCostalk
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftExact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.ProductCostalk
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.AsTensor

/-!
# The composite of two lifts to graphs is bounded below

For `a ≤ b ≤ c` let `A`, `B` be Satake modules of the windows `c`, `b` and of levels `c - b`,
`b - a`. The exterior product of their lifts to graphs has non-zero costalks only at pairs of
graphs of bounded loops, and its direct image by the composition of graphs is in degrees at least
`-d(b)`, `d(b) = 2 b dim G`.

## Main results

* `LanglandsSatake.exists_hasCompositionCostalks_externalProduct`
* `LanglandsSatake.isGE_directImage_graphComp_externalProduct`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

omit [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed k] [CharZero k] in
/-- The lift to graphs vanishes off the locus of loops. -/
theorem isZeroOn_graphLift_of_disjoint {M N : ℕ}
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k)))
    (V : (graphAmbient ρ M (M + N)).left.Opens)
    (hV : Disjoint (V : Set (graphAmbient ρ M (M + N)).left) (loopGraphLocus ρ M N)) :
    IsZeroOn ((graphLift ρ M (M + N)).obj A) V :=
  fun O hO => isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ M (M + N) A) O
    fun _ hx hxE => Set.disjoint_left.1 hV (hO hx) ((coe_graphLocus ρ M N).subset hxE)

variable [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

omit [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- The tensor of two modules as a value of the tensor functor. -/
theorem tensorModules_obj_mk {Z : Over (Spec (CommRingCat.of k))}
    (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    (tensorModules Z).obj (M, N) = tensorOverFunctions M N :=
  rfl

omit [IsAlgClosed k] in
/-- The costalk of an exterior product at a point from those at its two projections. -/
theorem isGE_costalk_externalProduct {Y₁ Y₂ : Over (Spec (CommRingCat.of k))} [Smooth Y₁.hom]
    [Smooth Y₂.hom] [Smooth (Y₁ ⨯ Y₂).hom]
    [Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y₁))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y₂))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y₁ ⨯ Y₂)
    (x₁ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y₁)
    (x₂ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y₂)
    (h₁ : x₁ = x ≫ prod.fst) (h₂ : x₂ = x ≫ prod.snd) {l m : ℤ}
    (hM : ((shriekPullback x₁).obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE l)
    (hN : ((shriekPullback x₂).obj ((DerivedCategory.singleFunctor _ 0).obj N)).IsGE m) :
    ((shriekPullback x).obj ((DerivedCategory.singleFunctor _ 0).obj
      (((externalProduct _ _).obj M).obj N))).IsGE (l + m) := by
  subst h₁ h₂
  rw [(externalProduct_obj_obj_eq M N).trans (tensorModules_obj_mk _ _)]
  exact isGE_shriekPullback_prod x M N hM hN

omit [IsAlgClosed k] in
/-- `isGE_costalk_externalProduct` for objects, modules and points in another spelling. -/
theorem isGE_costalk_externalProduct_of_heq {T X₁ X₂ X Y₁ Y₂ : Over (Spec (CommRingCat.of k))}
    {i₀ : Smooth T.hom} {q₀ : QuasiCompact T.hom} {i₁ : Smooth X₁.hom} {i₂ : Smooth X₂.hom}
    {i : Smooth X.hom}
    {M₁ : SheafOfModules.{u} (differentialOperatorSheaf X₁)}
    {M₂ : SheafOfModules.{u} (differentialOperatorSheaf X₂)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y₁)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y₂)}
    {E : SheafOfModules.{u} (differentialOperatorSheaf X)} {x : T ⟶ X} {x₁ : T ⟶ X₁} {x₂ : T ⟶ X₂}
    {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y₁ ⨯ Y₂} {l m : ℤ}
    (hl : ((shriekPullback x₁).obj ((DerivedCategory.singleFunctor _ 0).obj M₁)).IsGE l)
    (hm : ((shriekPullback x₂).obj ((DerivedCategory.singleFunctor _ 0).obj M₂)).IsGE m)
    (h₀ : T = Over.mk (𝟙 (Spec (CommRingCat.of k)))) (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂)
    (h : X = (Y₁ ⨯ Y₂ : Over (Spec (CommRingCat.of k)))) (hM : HEq M₁ M) (hN : HEq M₂ N)
    (hE : HEq E (((externalProduct Y₁ Y₂).obj M).obj N)) (hy : HEq x y)
    (hx₁ : HEq x₁ (y ≫ prod.fst)) (hx₂ : HEq x₂ (y ≫ prod.snd)) :
    ((shriekPullback x).obj ((DerivedCategory.singleFunctor _ 0).obj E)).IsGE (l + m) := by
  subst h₀ h₁ h₂ h
  cases hM
  cases hN
  cases hE
  cases hy
  cases hx₁
  cases hx₂
  exact isGE_costalk_externalProduct _ _ _ _ _ rfl rfl hl hm

omit [IsAlgClosed k] in
/-- A bound on the inverse image of a holonomic complex, read on the schemes beneath. -/
theorem isGE_holPull (Q : HolonomicPreservation.{w} k) {Z₀ Z : SmoothVariety k} (x : Z₀ ⟶ Z)
    (K : Hol.{w} Z) {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (e : K.obj ≅ M) {n : ℤ} (h : ((shriekPullback x.hom).obj M).IsGE n) :
    ((Q.holPull x).obj K).obj.IsGE n :=
  DerivedCategory.TStructure.t.isGE_of_iso ((shriekPullback x.hom).mapIso e.symm) _

include hG

/-- **The costalks of an exterior product of lifts.** -/
theorem exists_hasCompositionCostalks_externalProduct (Q : HolonomicPreservation.{w} k)
    {a N N' : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N + N') k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : ρ.IsSatakeModule P (a + N + N') A) (hAl : VanishesOffLevel ρ P N' (a + N + N') A)
    (hB : ρ.IsSatakeModule P (a + N) B) (hBl : VanishesOffLevel ρ P N (a + N) B)
    (K : Hol.{w} (compositionPairs ρ a (a + N) (a + N + N')))
    (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj
      (((externalProduct _ _).obj ((graphLift ρ (a + N) (a + N + N')).obj A)).obj
        ((graphLift ρ a (a + N)).obj B))) :
    ∃ S : Finset ((X →+ ℤ) × (X →+ ℤ)), (∀ p ∈ S, P.IsDominant p.1 ∧ P.IsDominant p.2) ∧
      HasCompositionCostalks ρ P Q S K := by
  classical
  have h₁ := smooth_graphAmbient ρ (a + N) (a + N + N')
  have h₂ := smooth_graphAmbient ρ a (a + N)
  have hY : smoothSeparated k (graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N)) :=
    (compositionPairs ρ a (a + N) (a + N + N')).property
  have := hY.1
  refine ⟨(finite_strata P hG ρ (M := N')).toFinset ×ˢ (finite_strata P hG ρ (M := N)).toFinset,
    fun p hp => ?_, fun x => ?_⟩
  · simp only [Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    exact ⟨hp.1.1, hp.2.1⟩
  let Z : Set (graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N)).left :=
    (prod.fst : graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N) ⟶ _).left ⁻¹'
        loopGraphLocus ρ (a + N) N' ∩
      (prod.snd : graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N) ⟶ _).left ⁻¹'
        loopGraphLocus ρ a N
  have hZ₁ := isClosed_loopGraphLocus ρ (a + N) N'
  have hZ₂ := isClosed_loopGraphLocus ρ a N
  have hZ : IsClosed Z :=
    (hZ₁.preimage (prod.fst : graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N) ⟶
      _).left.continuous).inter (hZ₂.preimage (prod.snd : graphAmbient ρ (a + N) (a + N + N') ⨯
        graphAmbient ρ a (a + N) ⟶ _).left.continuous)
  by_cases hx : pointImage x ∈ Z
  swap
  · exact Or.inl (isZero_holPull_of_isZeroOn Q K e (W := ⟨Zᶜ, hZ.isOpen_compl⟩)
      (isZeroOn_externalProduct hZ₁ hZ₂ (isZeroOn_graphLift_of_disjoint ρ A)
        (isZeroOn_graphLift_of_disjoint ρ B) _ disjoint_compl_left) x hx)
  let x₁ : point ⟶ graphVariety ρ (a + N) (a + N + N') := x ≫ ObjectProperty.homMk prod.fst
  let x₂ : point ⟶ graphVariety ρ a (a + N) := x ≫ ObjectProperty.homMk prod.snd
  obtain ⟨g, hg, hgx⟩ := exists_graphPoint_of_mem_loopGraphLocus ρ hG P (a + N) N' hx.1
    (pointImage_mem_closedPoints x₁)
  obtain ⟨h, hh, hhx⟩ := exists_graphPoint_of_mem_loopGraphLocus ρ hG P a N hx.2
    (pointImage_mem_closedPoints x₂)
  obtain ⟨l, -, hl, hlb, -, hgl, -, -⟩ := exists_stratum P hG ρ hg
  obtain ⟨m, -, hm, hmb, -, hhm, -, -⟩ := exists_stratum P hG ρ hh
  refine Or.inr ⟨(l, m), by simp [hl, hm, hlb, hmb], ⟨g, h, hg, hh, hgl, hhm,
    (pointImage_eq_prodLift hY x _ _ hgx.symm hhx.symm).symm⟩, ?_⟩
  have hge₁ := isGE_costalk_graphLift.{w} hG P ρ hA.1 hA.2.2
    hAl.isZeroOn_boundedPoints_compl hg hl hgl x₁ hgx.symm
  have hge₂ := isGE_costalk_graphLift.{w} hG P ρ hB.1 hB.2.2
    hBl.isZeroOn_boundedPoints_compl hh hm hhm x₂ hhx.symm
  have hge := isGE_holPull Q x K e (isGE_costalk_externalProduct_of_heq
    (Y₁ := graphAmbient ρ (a + N) (a + N + N')) (Y₂ := graphAmbient ρ a (a + N)) hge₁ hge₂
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl)
  exact DerivedCategory.TStructure.t.isGE_of_ge _ _ (l P.twoRho +
    (jetsDimension k H (2 * (a + N)) : ℤ) + (m P.twoRho + jetsDimension k H (2 * a)))
    (by dsimp only; omega)

omit hG [IsAlgClosed k] in
/-- A bound on the direct image of a holonomic complex, read on the schemes beneath. -/
theorem isGE_directImage_of_holPush (Q : HolonomicPreservation.{w} k) {Z₁ Z₂ : SmoothVariety k}
    {Y₁ Y₂ : Over (Spec (CommRingCat.of k))} {i₁ : Smooth Y₁.hom} {i₂ : Smooth Y₂.hom}
    (F : Z₁ ⟶ Z₂) {f : Y₁ ⟶ Y₂} (K : Hol.{w} Z₁)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z₁.obj)}
    {E : SheafOfModules.{u} (differentialOperatorSheaf Y₁)}
    (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M) {n : ℤ}
    (h : ((Q.holPush F).obj K).obj.IsGE n) (hY₁ : Z₁.obj = Y₁) (hY₂ : Z₂.obj = Y₂)
    (hf : HEq F.hom f) (hM : HEq M E) :
    ((directImage f).obj ((DerivedCategory.singleFunctor _ 0).obj E)).IsGE n := by
  subst hY₁ hY₂
  cases hf
  cases hM
  have : ((directImage F.hom).obj K.obj).IsGE n := h
  exact DerivedCategory.TStructure.t.isGE_of_iso ((directImage F.hom).mapIso e) n

/-- **The composite of two lifts is in degrees at least `-d(b)`.** -/
theorem isGE_directImage_graphComp_externalProduct {a b c : ℕ}
    [i₁ : Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ a b).hom]
    [i₂ : Smooth (graphAmbient ρ a c).hom] (hab : a ≤ b) (hbc : b ≤ c)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : ρ.IsSatakeModule P c A) (hAl : VanishesOffLevel ρ P (c - b) c A)
    (hB : ρ.IsSatakeModule P b B) (hBl : VanishesOffLevel ρ P (b - a) b B) :
    ((directImage (graphComp ρ a b c)).obj ((DerivedCategory.singleFunctor _ 0).obj
      (((externalProduct _ _).obj ((graphLift ρ b c).obj A)).obj
        ((graphLift ρ a b).obj B)))).IsGE (-(jetsDimension k H (2 * b) : ℤ)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le hbc
  rw [Nat.add_sub_cancel_left] at hAl hBl
  have hQ : HolonomicPreservation.{w} k := holonomicPreservation
  have h₁ := smooth_graphAmbient ρ (a + N) (a + N + N')
  have h₂ := smooth_graphAmbient ρ a (a + N)
  have hE := isHolonomicDModule_externalProduct i₁
    (isHolonomicDModule_graphLift ρ hA.1) (isHolonomicDModule_graphLift ρ hB.1)
  obtain ⟨K, e⟩ : ∃ K : Hol.{w} (compositionPairs ρ a (a + N) (a + N + N')),
      Nonempty (K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj
        (((externalProduct _ _).obj ((graphLift ρ (a + N) (a + N + N')).obj A)).obj
          ((graphLift ρ a (a + N)).obj B))) :=
    ⟨⟨_, holonomicComplexes_single _ hE⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨S, hS, hK⟩ :=
    exists_hasCompositionCostalks_externalProduct hG P ρ hQ hA hAl hB hBl K e.some
  exact isGE_directImage_of_holPush hQ (compositionHom ρ a (a + N) (a + N + N')) K e.some
    (isGE_push_compositionHom P hG ρ (a := a) (N := N) (N' := N') (K := K) hS hK)
    rfl rfl HEq.rfl HEq.rfl

end SatakePackage.LanglandsSatake

end
