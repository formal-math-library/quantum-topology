import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ClassTransform
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.LineBundleMap
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.TwistClass
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusTransform

/-!
# Kernels of a torus with a given eigen property

The kernel of the transform of a split torus changes along twists by a cocharacter by the universal
local system at the point. It may be multiplied by a line bundle on the stack of bundles: then its
transform is still an equivalence, and along twists it also changes by given line bundles on the
curve, one for each coordinate.

## Main results

* `SatakeTheory.Tori.IsTransformKernel.mul_snd`: kernels times a line bundle on the target.
* `SatakeTheory.Tori.exists_twistedKernel`: the kernel with given factors.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  InfinityCat.SymmetricMonoidalInfinityCategory AlgebraicGeometry
  AlgebraicGeometry.TrivialisedTorsor DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.Tori

/-- An integral power of a unit is a quotient of natural powers. -/
theorem prod_zpow_mul_pow {ι M M' : Type*} [Fintype ι] [CommMonoid M] [CommMonoid M']
    (φ : ι → (M →* M')) (g : Mˣ) (d : ι → ℤ) :
    (∏ i, Units.map (φ i) (g ^ d i)).val * ∏ i, φ i g.val ^ (-d i).toNat =
      ∏ i, φ i g.val ^ (d i).toNat := by
  have h (i : ι) (n : ℕ) : φ i g.val ^ n = (Units.map (φ i) (g ^ (n : ℤ))).val := by
    rw [zpow_natCast, Units.coe_map, Units.val_pow_eq_pow_val]
    exact (map_pow (φ i) _ _).symm
  simp only [h]
  rw [← Units.coe_prod, ← Units.coe_prod, ← Units.val_mul, ← Finset.prod_mul_distrib]
  refine congrArg Units.val (Finset.prod_congr rfl fun i _ => ?_)
  rw [← map_mul, ← zpow_add]
  refine congrArg (fun n => Units.map (φ i) (g ^ n)) ?_
  have := Int.toNat_sub_toNat_neg (d i)
  omega

/-- A factor whose inverse stands on the other side. -/
theorem mul_mul_eq_of_mul_eq_one {M : Type*} [CommMonoid M] {v w : M} (h : v * w = 1) {x y z : M} :
    x * y * z = x * v * (y * z) * w := by
  rw [mul_right_comm (x * v), mul_assoc x v w, h, mul_one, mul_assoc]

section Kernel

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {W D : Prestack k}

/-- **A kernel times a line bundle on the target** has an invertible transform, too. -/
theorem IsTransformKernel.mul_snd {K K' : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌}
    (h : IsTransformKernel hq K) {E : (QCoh D : SSet.{u + 1}) _⦋0⦌} (hE : IsLineBundle D E)
    (hK : sheafClass K' = sheafClass K * pullbackClass (prod.snd W D) (sheafClass E)) :
    IsTransformKernel hq K' := by
  intro S adj T hT
  have : Quasicategory (QCoh D : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq D)).property
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hq D)
  obtain ⟨-, E', -, hE'⟩ := isLineBundle_iff_sheafClass.1 hE
  obtain ⟨i⟩ := sheafClass_mul_eq_one_iff.1 hE'
  have h₁ : IsTransform hq (prod.fst W D) (sheafClass K)
      (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) :=
    ⟨S, adj, T, hT, K, rfl, areNaturallyEquivalent_refl _⟩
  have h₂ := (h₁.tensor hT₀ (isDualisable_of_isUnit_sheafClass
    (IsUnit.of_mul_eq_one _ hE'))).areNaturallyEquivalent_kernel adj hT hK
  have h₃ : InfinityCat.IsEquivalence (lift (𝟙 (QCoh D : SSet.{u + 1})) (SSet.const E) ≫ T₀) :=
    LanglandsSpectral.RankOne.isEquivalence_tensor_const (C := qcohMonoidal hq D) hT₀ i
  exact ((h adj hT).comp h₃).of_areNaturallyEquivalent h₂

end Kernel

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k H Hd : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [IsCommMonObj (hopfGroup k H)] [CommRing Hd]
  [HopfAlgebra k Hd] {BG Z : Prestack k} {r : ℕ} {η : classifyingPoints k Hd ⟶ BG.obj}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- **The kernel of a torus with given factors.** Let `τ i` be classes of line bundles on the curve,
one for each coordinate. There is a kernel with an invertible transform, trivial at the trivial
bundle, with the following property. Along modifications that are twists by a cocharacter with the
values `-μ i` on the coordinates, its value at the modified bundle times the universal local system
at the point, in the representation `μ` of the dual torus, is its value at the first bundle times
the product of the `τ i` at the point, to the powers `μ i`. -/
theorem exists_twistedKernel [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hM : IsGeneratingLineBundle Z M) {D : OffDiagonal X (multiplicativeGroup k)}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) (hm' : IsGroupTensorMap m)
    {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hQ : HasPoincareLaws M (D.pointFunctor.comp (bunLineMap X)) m Q)
    (hW : IsPerfectArtinStack (localSystems X Z)) (hQ' : IsTransformKernel hq Q)
    (hη : IsClassifyingStack k Hd η) (ed : Hd ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {f : Fin r → (BG ⟶ Z)}
    (hf : ∀ i, IsInducedClassifyingMap (coordinate ed i) η ζ (f i)) {g : (SheafClasses Z)ˣ}
    (hg : g.val = sheafClass M) {N : Fin r → (QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌}
    (hN : ∀ i, IsLineBundle _ (N i)) {τ : Fin r → (SheafClasses (schemeDeRham X))ˣ}
    (hτ : ∀ i, (τ i).val = sheafClass (N i)) :
    ∃ K : (QCoh (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham) :
        SSet.{u + 1}) _⦋0⦌, IsLineBundle _ K ∧ IsTransformKernel hq K ∧
      (∀ s : point k ⟶ (ClassicalPrestack.base k).deRham,
        pullbackClass (prod.lift (𝟙 (localSystems X BG)) (toPoint (localSystems X BG) ≫
          s ≫ ClassicalPrestack.deRhamMap (trivialBundle X (hopfGroup k H)))) (sheafClass K) = 1) ∧
      ∀ {Y : ClassicalPrestack k} {l : multiplicativeGroup k ⟶ hopfGroup k H} [IsMonHom l]
        {μ : Fin r → ℤ}
        (_ : ∀ i, l ≫ algHomEquivSpec (coordinate e i : AddMonoidAlgebra k ℤ →ₐ[k] H) =
          power k (-μ i))
        {h : Y.toBasedCategory ⥤ᵇ (heckeStack X (hopfGroup k H) PUnit.{u + 1}).toBasedCategory}
        (_ : ∀ a, _root_.IsReduced (Y.p.obj a) →
          IsTwist D (lift_id_one_translation l) (h.obj a)),
        pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
            (h.comp (heckeSource X (hopfGroup k H) PUnit.{u + 1})))) (sheafClass K) *
          pullbackClass (prod.snd (localSystems X BG) Y.deRham ≫ ClassicalPrestack.deRhamMap
            (h.comp (heckePoint X (hopfGroup k H)))) (∏ i, τ i ^ μ i).val =
        pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
            (h.comp (heckeModified X (hopfGroup k H) PUnit.{u + 1})))) (sheafClass K) *
          pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
            (h.comp (heckePoint X (hopfGroup k H)))) ≫ universalMap X BG)
              (∏ i, Units.map (pullbackClass (f i)) (g ^ μ i)).val := by
  -- maps that classify the inverses of the given line bundles
  have hN' : ∀ i, ∃ a : schemeDeRham X ⟶ Z, Units.map (pullbackClass a) g = (τ i)⁻¹ := fun i => by
    obtain ⟨hc, N', hN', h⟩ := isLineBundle_iff_sheafClass.1 (hN i)
    obtain ⟨a, ha⟩ := exists_map_of_isLineBundle hζ hM
      (isLineBundle_iff_sheafClass.2 ⟨hN', N i, hc, (mul_comm _ _).trans h⟩)
    refine ⟨a, Units.ext ?_⟩
    rw [Units.coe_map, hg]
    exact ha.trans (Units.eq_inv_of_mul_eq_one_left ((congrArg (· * _) (hτ i)).trans h))
  choose a ha using hN'
  obtain ⟨K', hK'⟩ := exists_sheafClass_eq (torusClass X f (coordinate e) (sheafClass Q))
  obtain ⟨E, hE, hE₁, hE₂⟩ := exists_twistClass hQ hm hm' (coordinate e) a
  obtain ⟨K, hK⟩ := exists_sheafClass_eq
    (sheafClass K' * pullbackClass (prod.snd (localSystems X BG) _) (sheafClass E))
  refine ⟨K, ?_, (isTransformKernel_torus hq hζ hW hQ.1 hQ' r hη ed e hf hK').mul_snd hE hK,
    fun s => ?_, ?_⟩
  · obtain ⟨i⟩ := sheafClass_eq_mul_iff.1
      (hK.trans (congrArg (sheafClass K' * ·) (pullbackClass_sheafClass _ E)))
    exact (isLineBundle_of_pairClass _ _ hQ.1 hK').of_iso_tensor _ (hE.pullback _) i
  · rw [hK, map_mul, hK', pullbackClass_torusClass_trivialBundle X hm hQ f (coordinate e) s,
      one_mul, pullbackClass_pullbackClass, prod.lift_snd, ← pullbackClass_pullbackClass, hE₁,
      map_one]
  · intro Y l _ μ hl h hh
    have hn (i : Fin r) : -μ i + ((-(-μ i)).toNat : ℤ) = (-μ i).toNat := by
      have := Int.toNat_sub_toNat_neg (-μ i)
      omega
    have h₁ := pullbackClass_torusClass_hecke hQ hm' f (coordinate e) hl hh hn
      (hg ▸ prod_zpow_mul_pow (fun i => pullbackClass (f i)) g fun i => -μ i)
    have h₂ := hE₂ Y l _ hl h hh _ _ hn _
      (hg ▸ prod_zpow_mul_pow (fun i => pullbackClass (a i)) g fun i => -μ i)
    have key : ∀ F : Y.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory,
        pullbackClass (prod.map (𝟙 (localSystems X BG)) (ClassicalPrestack.deRhamMap F))
          (sheafClass K) = pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap F))
            (torusClass X f (coordinate e) (sheafClass Q)) * pullbackClass (prod.snd _ _)
              (pullbackClass (ClassicalPrestack.deRhamMap F) (sheafClass E)) := fun F => by
      rw [hK, map_mul, hK', pullbackClass_pullbackClass, pullbackClass_pullbackClass,
        prod.map_snd]
    have hν : (∏ i, Units.map (pullbackClass (f i)) (g ^ (-μ i))) *
        ∏ i, Units.map (pullbackClass (f i)) (g ^ μ i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by
        rw [← map_mul, ← zpow_add, neg_add_cancel, zpow_zero, map_one]
    have hτ' : ∏ i, Units.map (pullbackClass (a i)) (g ^ (-μ i)) = ∏ i, τ i ^ μ i :=
      Finset.prod_congr rfl fun i _ => by rw [map_zpow, ha, inv_zpow', neg_neg]
    have hν' := congrArg (pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
      (h.comp (heckePoint X (hopfGroup k H)))) ≫ universalMap X BG)) (congrArg Units.val hν)
    rw [Units.val_mul, map_mul, Units.val_one, map_one] at hν'
    rw [hτ'] at h₂
    have h₃ := (congrArg (pullbackClass (prod.snd (localSystems X BG) Y.deRham)) h₂).trans
      ((map_mul _ _ _).trans (congrArg (_ * ·) (pullbackClass_pullbackClass
        (prod.snd (localSystems X BG) Y.deRham) (ClassicalPrestack.deRhamMap
          (h.comp (heckePoint X (hopfGroup k H)))) _)))
    exact (congrArg (· * _) (key _)).trans ((mul_mul_eq_of_mul_eq_one hν').trans
      (congrArg (· * _) ((key _).trans (congrArg₂ (· * ·) h₁ h₃)).symm))

end SatakeTheory.Tori

end
