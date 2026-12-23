import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.TensorInverse
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Equivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Proofs.SchemeStackFunctors

/-!
# The inverse of Mukai's equivalence on stacks

Let `B` be dual to an abelian variety `A` of dimension `g`.  Mukai's inversion formula gives an
inverse of the integral functor of the Poincaré bundle from `A` to `B`: the opposite integral
functor, tensoring with the structure sheaf in degree `-g` and inversion.  On the stacks of `A`
and `B` it is the kernel functor followed by tensoring with the pullback of an invertible sheaf on
the stack of `Spec k` and by inversion.

Original citation: Mukai, Duality between D(X) and D(X̂) with its application to Picard sheaves.
See more: Laumon, Transformation de Fourier généralisée, arXiv:alg-geom/9603004, Théorème (1.2.4)
(after Mukai, 1981); Bhatt, Abelian varieties (lecture notes, 2017).

## Main results

* `LanglandsSpectral.RankOne.exists_mukai_twist_stacks`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry MonObj GrpObj
open InfinityCat.Operators (objColour)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne _root_.LanglandsSpectral.RankOne

attribute [local instance] Scheme.quasicompactSeparatedGrpObj

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory}
  [GrpObj A.obj] [IsAbelianVariety A.obj] [GrpObj B.obj] [IsAbelianVariety B.obj]
  {E : SSet.{u + 1}}
  {L : nerve (Scheme.KFlatTuple (Scheme.quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E}
  {q : E ⟶ Scheme.operatorBase (Scheme.quasicompactSeparated (Spec (CommRingCat.of k)))}
  [Quasicategory (DGAlgebra k)]

/-- **The inverse of the Fourier–Mukai functor on stacks**: the opposite kernel functor followed
by a twist from the base and inversion. -/
theorem exists_mukai_twist_stacks (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
    (h : Scheme.IsDerivedQCohFamily (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))) L q)
    {u : ∀ X : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory,
      (Scheme.familyValue q X : SSet.{u + 1}) ⟶ (Prestack.QCoh (F.obj X.obj) : SSet.{u + 1})}
    (hu : ∀ X, InfinityCat.IsEquivalence (u X))
    (hup : ∀ {X Y : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory}
      (f : Y ⟶ X) G, Scheme.IsFamilyPullback q f G →
        AreNaturallyEquivalent (G ≫ u Y) (u X ≫ Prestack.underlyingPullback (F.map f.hom)))
    (hut : ∀ X Tq T c, Scheme.IsFamilyTensor q X Tq →
      (Prestack.qcohMonoidal hM (F.obj X.obj)).IsTensorProduct T →
        AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const c) ≫ Tq) ≫ u X)
          (u X ≫ lift (𝟙 _) (SSet.const ((u X).app _ c)) ≫ T))
    {P : RigidifiedLineBundle η[A.obj] B.obj} (hP : IsDualAbelianVariety A.obj B.obj P)
    (hT : P.IsTensorLaw) {g : ℕ} (hg : topologicalKrullDim A.obj.left = g) :
    ∃ (c : (Scheme.familyValue q (A ⊗ B) : SSet.{u + 1}) _⦋0⦌)
      (Φ : (Scheme.familyValue q A : SSet.{u + 1}) ⟶ Scheme.familyValue q B)
      (G : (Scheme.familyValue q B : SSet.{u + 1}) ⟶ Scheme.familyValue q A)
      (y y' : (Prestack.QCoh (F.obj (𝟙_ (Scheme.quasicompactSeparated
        (Spec (CommRingCat.of k))).FullSubcategory).obj) : SSet.{u + 1}) _⦋0⦌),
      Scheme.IsPlacedSheaf q L P.bundle.1 0 c ∧
      Scheme.IsFamilyIntegral q (fst A B) (snd A B) c Φ ∧ InfinityCat.IsEquivalence Φ ∧
      AreNaturallyEquivalent (G ≫ Φ) (𝟙 _) ∧
      Nonempty (objColour (C := Prestack.qcohMonoidal hM _) y ⊗
          objColour (C := Prestack.qcohMonoidal hM _) y' ≅ 𝟙_ _) ∧
      ∀ T R T', (Prestack.qcohMonoidal hM (F.obj (A ⊗ B).obj)).IsTensorProduct T →
        Nonempty (InfinityCat.Adjunction (C := (Prestack.qcohMonoidal hM
            (F.obj A.obj)).underlyingQCat)
          (D := (Prestack.qcohMonoidal hM (F.obj (A ⊗ B).obj)).underlyingQCat)
          (ObjectProperty.homMk (Prestack.underlyingPullback (F.map (fst A B).hom))) R) →
        (Prestack.qcohMonoidal hM (F.obj A.obj)).IsTensorProduct T' →
        AreNaturallyEquivalent (G ≫ u A)
          (u B ≫ (Prestack.underlyingPullback (F.map (snd A B).hom) ≫
              (lift (𝟙 _) (SSet.const ((u (A ⊗ B)).app _ c)) ≫ T) ≫ R.hom) ≫
            (lift (𝟙 _) (SSet.const ((Prestack.underlyingPullback
              (F.map (toUnit A).hom)).app _ y)) ≫ T') ≫
            Prestack.underlyingPullback (F.map ι[A].hom)) := by
  have hq := h.isCoCartesianFibration
  have := hq.1
  have : ∀ V : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory,
      SSet.Quasicategory (Scheme.familyValue q V : SSet.{u + 1}) := h.quasicategory_derivedQCoh
  have : ∀ X, Quasicategory (Prestack.QCoh (k := k) X : SSet.{u + 1}) := fun X =>
    (Prestack.qcohMonoidal hM X).underlyingQCat.property
  obtain ⟨Φ, Ψ, ⟨c, hc, hΦ, hΨ⟩, heq, N, S, hN, ⟨c₀, hc₀, Tq, hTq, hS⟩, hinv⟩ :=
    exists_integralFunctors_poincare h hP hT hg
  obtain ⟨K, hpp, htt⟩ := Scheme.IsDerivedQCohFamily.exists_kernelFunctors h
  have hsep := fun V : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory =>
    (quasicompactSeparated_left V).1
  have hcpt := fun V : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory =>
    (quasicompactSeparated_left V).2
  let I := 𝟙_ (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory
  obtain ⟨e, he⟩ : ∃ e, Scheme.IsPlacedSheaf q L (X := I) (SheafOfModules.unit _) (g : ℤ) e :=
    ⟨_, h.isSheafInDegree_single (X := I) (Scheme.Modules.isInvertible_unit _) _⟩
  obtain ⟨e', he'⟩ : ∃ e', Scheme.IsPlacedSheaf q L (X := I) (SheafOfModules.unit _)
      (-(g : ℤ)) e' :=
    ⟨_, h.isSheafInDegree_single (X := I) (Scheme.Modules.isInvertible_unit _) _⟩
  have hcd : ∀ {X : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory}
      {c d : (Scheme.familyValue q X : SSet.{u + 1}) _⦋0⦌} {m n : ℤ}, m + n = 0 →
      Scheme.IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) m c →
      Scheme.IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) n d →
      AreNaturallyEquivalent
        ((lift (𝟙 _) (SSet.const c) ≫ K.tensor X) ≫ lift (𝟙 _) (SSet.const d) ≫ K.tensor X)
        (𝟙 (Scheme.familyValue q X : SSet.{u + 1})) := by
    intro X c d m n hmn hc hd
    obtain ⟨a, ha⟩ := (htt X).1.exists_edge_unit h hmn hc hd (htt X).2
    exact K.areNaturallyEquivalent_tensor_const_comp (areNaturallyEquivalent_const_of_edge a ha)
  let d := (K.pull (toUnit A)).app _ e'
  let N' := K.pull ι[A]
  let S' := lift (𝟙 _) (SSet.const d) ≫ K.tensor A
  have hNN : AreNaturallyEquivalent (N ≫ N') (𝟙 _) := by
    refine (((hpp ι[A]).1.areNaturallyEquivalent hq rfl hN).symm.comp_right N').trans ?_
    have h₂ := K.pullComp ι[A] ι[A]
    rw [GrpObj.inv_comp_inv] at h₂
    exact h₂.trans (K.pullId A)
  have hSS : AreNaturallyEquivalent (S ≫ S') (𝟙 _) := by
    have ht := (IsTransportTensor.areNaturallyEquivalent.{u, u + 1} hq (h.isEquivalence_lift_rho A)
      hTq (htt A).1).comp_left (lift (𝟙 _) (SSet.const c₀))
    refine ((hS.trans ht).comp_right S').trans ?_
    exact hcd (n := -(g : ℤ)) (by omega) hc₀ ((hpp (toUnit A)).1.isSheafInDegree_unit h he')
  have hG : AreNaturallyEquivalent (Φ ≫ (Ψ ≫ S' ≫ N')) (𝟙 _) := by
    refine (Category.assoc Φ Ψ _ ▸ (hinv.areNaturallyEquivalent.comp_right (S' ≫ N'))).trans ?_
    refine ((Category.assoc N S _).symm ▸ ?_)
    have h₁ := (hSS.comp_right N').comp_left N
    simp only [Category.assoc, Category.id_comp] at h₁ ⊢
    exact h₁.trans hNN
  have hGΦ : AreNaturallyEquivalent ((Ψ ≫ S' ≫ N') ≫ Φ) (𝟙 _) := by
    refine heq.cancel_left ?_
    rw [← Category.assoc, Category.comp_id]
    exact (hG.comp_right Φ).trans (by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _)
  refine ⟨c, Φ, Ψ ≫ S' ≫ N', (u I).app _ e', (u I).app _ e, hc, hΦ, heq, hGΦ, ?_,
    fun T R T' hT₁ hR hT' => ?_⟩
  · obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct (Prestack.qcohMonoidal hM (F.obj I.obj))
    refine nonempty_tensor_iso_unit_of_comp hT₁ ((hu I).cancel_left ?_)
    have h₁ := (hut I _ T₁ e' (htt I).1 hT₁).symm.comp_right
      (lift (𝟙 _) (SSet.const ((u I).app _ e)) ≫ T₁)
    have h₂ := (hut I _ T₁ e (htt I).1 hT₁).symm.comp_left
      (lift (𝟙 _) (SSet.const e') ≫ K.tensor I)
    have h₃ := (hcd (n := (g : ℤ)) (by omega) he' he).comp_right (u I)
    simp only [Category.assoc, Category.comp_id, Category.id_comp] at h₁ h₂ h₃ ⊢
    exact (h₁.trans h₂).trans h₃
  obtain ⟨adj⟩ := hR
  obtain ⟨F₂, T₀, R₀, hF₂, ⟨Tq', hTq', hT₀⟩, ⟨F₁, hX, hY, hF₁, ⟨adj₀⟩⟩, hΨ⟩ := hΨ
  have hr : AreNaturallyEquivalent (R₀ ≫ u A) (u (A ⊗ B) ≫ R.hom) := by
    obtain ⟨G, ⟨aG⟩, hG⟩ := exists_rightAdjoint_square
      (C := ⟨(Scheme.familyValue q A : SSet.{u + 1}), hX⟩)
      (D := ⟨(Scheme.familyValue q (A ⊗ B) : SSet.{u + 1}), hY⟩)
      (ObjectProperty.homMk F₁) adj
      (ΦC := ObjectProperty.homMk (u A)) (ΦD := ObjectProperty.homMk (u (A ⊗ B)))
      (hu A) (hu (A ⊗ B)) (hup (fst A B) F₁ hF₁)
    exact ((adj₀.areNaturallyEquivalent_right aG (areNaturallyEquivalent_refl _)).comp_right
      (u A)).trans hG
  have ht : AreNaturallyEquivalent (T₀ ≫ u (A ⊗ B))
      (u (A ⊗ B) ≫ lift (𝟙 _) (SSet.const ((u (A ⊗ B)).app _ c)) ≫ T) :=
    (hT₀.comp_right _).trans (hut (A ⊗ B) Tq' T c hTq' hT₁)
  have hΨu : AreNaturallyEquivalent (Ψ ≫ u A)
      (u B ≫ Prestack.underlyingPullback (F.map (snd A B).hom) ≫
        (lift (𝟙 _) (SSet.const ((u (A ⊗ B)).app _ c)) ≫ T) ≫ R.hom) := by
    have h₁ := hr.comp_left (F₂ ≫ T₀)
    have h₂ := (ht.comp_left F₂).comp_right R.hom
    have h₃ := (hup (snd A B) F₂ hF₂).comp_right
      ((lift (𝟙 _) (SSet.const ((u (A ⊗ B)).app _ c)) ≫ T) ≫ R.hom)
    have h₀ := hΨ.comp_right (u A)
    simp only [Category.assoc] at h₀ h₁ h₂ h₃ ⊢
    exact ((h₀.trans h₁).trans h₂).trans h₃
  obtain ⟨a, ha⟩ := (hup (toUnit A) (K.pull (toUnit A)) (hpp (toUnit A)).1).exists_edge e'
  have hd := ((Operators.areNaturallyEquivalent_lift (areNaturallyEquivalent_refl (𝟙 _))
    (areNaturallyEquivalent_const_of_edge (P := (Prestack.QCoh (F.obj A.obj) : SSet.{u + 1}))
      a ha)).comp_right T').comp_left (u A)
  have hS' := (hut A (K.tensor A) T' d (htt A).1 hT').trans hd
  have h₁ := (hup ι[A] N' (hpp ι[A]).1).comp_left (Ψ ≫ S')
  have h₂ := (hS'.comp_left Ψ).comp_right (Prestack.underlyingPullback (F.map ι[A].hom))
  have h₃ := hΨu.comp_right ((lift (𝟙 _) (SSet.const ((Prestack.underlyingPullback
    (F.map (toUnit A).hom)).app _ ((u I).app _ e'))) ≫ T') ≫
      Prestack.underlyingPullback (F.map ι[A].hom))
  simp only [Category.assoc] at h₁ h₂ h₃ ⊢
  exact (h₁.trans h₂).trans h₃

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
