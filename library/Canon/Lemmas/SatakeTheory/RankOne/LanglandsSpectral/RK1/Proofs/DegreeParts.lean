import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DegreeFactor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TransformSheaves
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.WeightShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.EquivalenceAssembly
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.PicardPresentable

/-!
# The Fourier transform in rank one from its parts of fixed degree

Let the local systems be `pt/𝔾ₘ × D₀` on sheaves.  If a Poincaré bundle is, over the part of
degree `d`, after pullback along a map with conservative pullback of sheaves, a power `σ d` of the
generating line bundle times a bundle on the other factors, and the functor of its restriction to
`D₀ × Pic^d_dR` along a point of `pt/𝔾ₘ` is an equivalence, then the Fourier transform is an
equivalence: the weights split the source, the degrees split the target, and `σ` matches them.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.isEquivalence_fourierTransform_of_degreeParts`: the reduction.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.RankOne
open ClassicalLanglands AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

/-- Products over a lifted index set are products over the index set. -/
theorem isEquivalence_pi_lift_ulift {I : Type*} {S : SSet.{u + 1}} {C : SSet.{u + 1}}
    [Limits.HasProduct fun _ : I => C] [Limits.HasProduct fun _ : ULift.{u + 1} I => C]
    {f : I → (S ⟶ C)} (h : InfinityCat.IsEquivalence (Limits.Pi.lift f)) :
    InfinityCat.IsEquivalence (Limits.Pi.lift fun i : ULift.{u + 1} I => f i.down) := by
  let e : (∏ᶜ fun _ : I => C) ≅ ∏ᶜ fun _ : ULift.{u + 1} I => C :=
    Limits.Pi.whiskerEquiv Equiv.ulift.symm fun _ => Iso.refl C
  have := h.1
  have := h.2.1
  have : Quasicategory (∏ᶜ fun _ : ULift.{u + 1} I => C : SSet.{u + 1}) :=
    quasicategory_of_iso e
  convert h.comp (isEquivalence_of_isIso e.hom) using 1
  exact Limits.Pi.hom_ext _ _ fun i => by simp [e]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- **The Fourier transform is an equivalence when its parts of fixed degree are.** -/
theorem isEquivalence_fourierTransform_of_degreeParts
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    {Z D₀ : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L)
    {g : (SheafClasses Z)ˣ} (hg : Units.val g = sheafClass L)
    (hD₀ : IsPerfectArtinStack D₀) (hLS : IsPerfectArtinStack (LanglandsStatement.localSystems X Z))
    (Ψ : Prestack.prod Z D₀ ⟶ LanglandsStatement.localSystems X Z)
    (hΨ : InfinityCat.IsEquivalence (underlyingPullback Ψ))
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (σ : ℤ ≃ ℤ) (π : Prestack.point k ⟶ Z)
    (hP : ∀ P, HasPoincareLaws L a m P → ∀ d : ℤ,
      (∃ (A' : Prestack k) (c : A' ⟶ (degreePiece X d).deRham),
        IsConservative (underlyingPullback c) ∧
        ∃ K₁ : (QCoh (Prestack.prod D₀ A') : SSet.{u + 1}) _⦋0⦌, IsLineBundle _ K₁ ∧
          pullbackClass (Prestack.prod.map Ψ
              (c ≫ ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P) =
            pullbackClass (Prestack.prod.fst (Prestack.prod Z D₀) A' ≫ Prestack.prod.fst Z D₀)
                (Units.val (g ^ σ d)) *
              pullbackClass (Prestack.prod.map (Prestack.prod.snd Z D₀) (𝟙 A')) (sheafClass K₁)) ∧
      ∀ K₀ : (QCoh (Prestack.prod D₀ (degreePiece X d).deRham) : SSet.{u + 1}) _⦋0⦌,
        IsLineBundle _ K₀ →
        sheafClass K₀ = pullbackClass (Prestack.prod.map
            (Prestack.prod.lift (toPoint D₀ ≫ π) (𝟙 D₀) ≫ Ψ)
            (ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P) →
        ∀ {S : underlyingQCat (qcohMonoidal hq (Prestack.prod D₀ (degreePiece X d).deRham)) ⟶
            underlyingQCat (qcohMonoidal hq (degreePiece X d).deRham)}
          (_ : InfinityCat.Adjunction (underlyingFunctor
            (C := qcohMonoidal hq (degreePiece X d).deRham)
            (D := qcohMonoidal hq (Prestack.prod D₀ (degreePiece X d).deRham))
            (isSymMonFunctor_pullback hq (Prestack.prod.snd D₀ (degreePiece X d).deRham))) S)
          {T : (QCoh (Prestack.prod D₀ (degreePiece X d).deRham) : SSet.{u + 1}) ⊗
              (QCoh (Prestack.prod D₀ (degreePiece X d).deRham) : SSet.{u + 1}) ⟶
            (QCoh (Prestack.prod D₀ (degreePiece X d).deRham) : SSet.{u + 1})}
          (_ : (qcohMonoidal hq (Prestack.prod D₀ (degreePiece X d).deRham)).IsTensorProduct T),
          InfinityCat.IsEquivalence (X := (QCoh D₀ : SSet.{u + 1}))
            (Y := (QCoh (degreePiece X d).deRham : SSet.{u + 1}))
            (underlyingPullback (Prestack.prod.fst D₀ (degreePiece X d).deRham) ≫
              (lift (𝟙 _) (SSet.const K₀) ≫ T) ≫ S.hom))
    {F : tensoredQCoh (LanglandsStatement.localSystems X Z) ⟶
       tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F)
    (h : IsLinearFunctor (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra
      (LanglandsStatement.localSystems X Z))
      (tensoredQCohAlgebra (picardPrestack X).deRham) F) :
    InfinityCat.IsEquivalence h.underlying := by
  have hQ : ∀ U : Prestack k, Quasicategory (QCoh U : SSet.{u + 1}) :=
    fun U => (underlyingQCat (qcohMonoidal hq U)).property
  obtain ⟨hD', hD⟩ := exists_isPresentable_qcoh_picardPrestack_deRham (X := X)
  obtain ⟨G, adjG, hG⟩ := exists_cocontinuous_pushforward_prodSnd hq hLS (picardPrestack X).deRham
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (Prestack.prod (LanglandsStatement.localSystems X Z)
      (picardPrestack X).deRham))
  obtain ⟨P, hPP, hu⟩ := exists_sheaf_fourierTransform hq hLS hD hF h adjG hG hT
  -- the weights
  have hZ := isPerfectArtinStack_classifyingStack hη
  have hZD := isPerfectArtinStack_prod_of_perfect hZ hD₀
  obtain ⟨G₁, adj₁, hG₁⟩ := exists_cocontinuous_pushforward_prodSnd hq hZ D₀
  obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (Prestack.prod Z D₀))
  have hM : ∀ d : ℤ, ∃ M : (QCoh (Prestack.prod Z D₀) : SSet.{u + 1}) _⦋0⦌, sheafClass M =
      pullbackClass (Prestack.prod.fst Z D₀) (Units.val (g ^ d)) :=
    fun d => exists_sheafClass_eq _
  choose M hM using hM
  let w : ULift.{u + 1} ℤ → ((QCoh (LanglandsStatement.localSystems X Z) : SSet.{u + 1}) ⟶
      (QCoh D₀ : SSet.{u + 1})) := fun i =>
    underlyingPullback Ψ ≫ (lift (𝟙 _) (SSet.const (M i.down)) ≫ T₁) ≫ G₁.hom
  have hw : InfinityCat.IsEquivalence (Limits.Pi.lift w) := by
    convert hΨ.comp (isEquivalence_pi_lift_ulift
      (isEquivalence_pi_lift_twistedPushforward hq hη hL hg hD₀ adj₁ hG₁ hT₁ M hM)) using 1
    exact Limits.Pi.hom_ext _ _ fun i => by simp [w]
  -- the degrees
  choose hshape hKe using hP P hPP
  have hpart : ∀ d : ℤ, ∃ G₀ : (QCoh D₀ : SSet.{u + 1}) ⟶
      (QCoh (degreePiece X d).deRham : SSet.{u + 1}), InfinityCat.IsEquivalence G₀ ∧
      AreNaturallyEquivalent
        ((underlyingPullback (Prestack.prod.fst (LanglandsStatement.localSystems X Z)
          (picardPrestack X).deRham) ≫
          (lift (𝟙 _) (SSet.const P) ≫ T) ≫ G.hom) ≫
            underlyingPullback (ClassicalPrestack.deRhamMap (degreePieceι X d)))
        (w ⟨σ d⟩ ≫ G₀) := by
    intro d
    let A := (degreePiece X d).deRham
    obtain ⟨S, adjS, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hZD A
    obtain ⟨S₀, adjS₀, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hD₀ A
    obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
      (qcohMonoidal hq (Prestack.prod (Prestack.prod Z D₀) A))
    obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (Prestack.prod D₀ A))
    have := hQ A
    let ψ := Prestack.prod.map Ψ (ClassicalPrestack.deRhamMap (degreePieceι X d))
    let sπ := Prestack.prod.lift (toPoint D₀ ≫ π) (𝟙 D₀)
    let K' := (underlyingPullback ψ).app (op ⦋0⦌) P
    have hK'l : IsLineBundle _ K' := hPP.1.pullback ψ
    have hK' : sheafClass K' = pullbackClass ψ (sheafClass P) := (pullbackClass_sheafClass _ _).symm
    let K₀ := (underlyingPullback (Prestack.prod.map sπ (𝟙 A))).app (op ⦋0⦌) K'
    have hK₀ : sheafClass K₀ = pullbackClass (Prestack.prod.map sπ (𝟙 A)) (sheafClass K') :=
      (pullbackClass_sheafClass _ _).symm
    have hK₀' : sheafClass K₀ = pullbackClass (Prestack.prod.map (sπ ≫ Ψ)
        (ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P) := by
      rw [hK₀, hK', pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp]
    obtain ⟨A', c, hc, K₁, hK₁, hc₁⟩ := hshape d
    refine ⟨_, hKe d K₀ (hK'l.pullback _) hK₀' adjS₀ hT₀,
      (areNaturallyEquivalent_kernel_restrict hq hZD hLS _ Ψ hΨ adjG
        adjS hT hT' hPP.1 K' hK').trans ?_⟩
    have hπ : pullbackClass π (Units.val (g ^ σ d)) = 1 := by
      obtain ⟨g', hg', hpow⟩ := hL.1.exists_sheafClass_zpow
      obtain rfl : g' = g := Units.ext (hg'.trans hg.symm)
      obtain ⟨N, hN, hNd⟩ := hpow (σ d)
      rw [← hNd]
      exact pullbackClass_point_eq_one hN π
    have hc₁' : pullbackClass (Prestack.prod.map (𝟙 (Prestack.prod Z D₀)) c) (sheafClass K') =
        pullbackClass (Prestack.prod.fst (Prestack.prod Z D₀) A' ≫ Prestack.prod.fst Z D₀)
            (Units.val (g ^ σ d)) *
          pullbackClass (Prestack.prod.map (Prestack.prod.snd Z D₀) (𝟙 A')) (sheafClass K₁) := by
      rw [hK', pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp]
      exact hc₁
    have h₁ := (areNaturallyEquivalent_kernel_factor hq hη hD₀ adj₁ hT₁ (g ^ σ d) (hM (σ d)) π hπ c
      hc adjS hT' hK'l hK₁ hc₁' adjS₀ hT₀ hK₀).comp_left (underlyingPullback Ψ)
    simpa only [w, Category.assoc] using h₁
  choose G₀ hG₀ hGd using hpart
  refine isEquivalence_underlying_of_degreeParts k X h w hw
    (Equiv.ulift.trans (σ.trans Equiv.ulift.symm)) (fun d => G₀ d.down) (fun d => hG₀ d.down)
    fun d => ?_
  have := hQ (degreePiece X d.down).deRham
  have h₁ := hu.comp_right (underlyingPullback (ClassicalPrestack.deRhamMap
      (degreePieceι X d.down)))
  have h₂ := (hGd d.down).comp_left (sheafFunctor (LanglandsStatement.localSystems X Z))
  simp only [Category.assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

end SatakeTheory.RankOne.LanglandsSpectral.RK1
