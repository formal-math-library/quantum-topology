import Canon.Lemmas.LanglandsTheory.Tori.EigenValues
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ReducedHomotopy
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates

/-!
# Values of Poincaré bundles at the lines of characters

For a family of bundles of a group the values of a Poincaré bundle at the line bundles of the
characters of the group are multiplicative in the character, when the tensor product map of the
Picard stack is that of bundles of the multiplicative group. They only depend on the bundles over
reduced algebras.

## Main definitions

* `SatakeTheory.Tori.bunLinePair`: the two line bundles of a bundle of the square of the
  multiplicative group.
* `SatakeTheory.Tori.IsGroupTensorMap`: the condition on the tensor product map.
* `SatakeTheory.Tori.familyClassAt`: the value at the line bundle of a character.

## Main results

* `SatakeTheory.Tori.familyClass_eq_of_reduced`: families with the same points over reduced algebras.
* `SatakeTheory.Tori.familyClassAt_mul`: multiplicativity.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet InfinityCat
  InfinityCat.Operators AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsTheory
  LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

section Homotopy

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z W : Prestack k} {Y : ClassicalPrestack k}

omit [Algebra ℚ k] in
/-- The map on points of a composite of three maps. -/
theorem points_comp_comp {A B C D : Prestack k} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    Prestack.Hom.points ((f ≫ g) ≫ h) =
      Prestack.Hom.points f ≫ Prestack.Hom.points g ≫ Prestack.Hom.points h :=
  Category.assoc _ _ _

/-- Families of line bundles with homotopic de Rham maps have the same class. -/
theorem familyClass_eq_of_homotopy (hW : IsSymmetricMonoidal (Prestack.qcohProj W))
    (h : W ⟶ localSystems X Z)
    (P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌) {p q : W ⟶ (picardPrestack X).deRham}
    (H : W.points ⊗ Δ[1] ⟶ (picardPrestack X).deRham.points)
    (hH : H ≫ (picardPrestack X).deRham.proj = fst _ _ ≫ W.proj)
    (h₀ : ι₀ ≫ H = Prestack.Hom.points p) (h₁ : ι₁ ≫ H = Prestack.Hom.points q) :
    familyClass hW h P p = familyClass hW h P q := by
  have hl : (fst W.points Δ[1] ≫ Prestack.Hom.points h) ≫ (localSystems X Z).proj =
      H ≫ (picardPrestack X).deRham.proj :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj h))).trans hH.symm
  have key : ∀ (e : W.points ⟶ W.points ⊗ Δ[1]) (_ : e ≫ fst _ _ = 𝟙 _)
      (q : W ⟶ (picardPrestack X).deRham) (_ : e ≫ H = Prestack.Hom.points q),
      e ≫ pullback.lift (fst _ _ ≫ Prestack.Hom.points h) H hl =
        Prestack.Hom.points (Prestack.prod.lift h q) := fun e he q hq => by
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
      rw [reassoc_of% he]
      exact (pullback.lift_fst _ _ _).symm
    · exact (((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (pullback.lift_snd _ _ _))).trans
        hq).trans (pullback.lift_snd _ _ _).symm
  obtain ⟨i⟩ := Prestack.nonempty_iso_underlyingPullback_of_homotopy
    (pullback.lift (fst _ _ ≫ Prestack.Hom.points h) H hl)
    ((pullback.lift_snd_assoc _ _ _ _).trans hH) (key ι₀ (by simp) _ h₀) (key ι₁ (by simp) _ h₁) P
  exact Quotient.sound ⟨(underlyingToColours
    ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩).mapIso i⟩

/-- **Families that agree naturally over reduced algebras have the same class.** -/
theorem familyClass_eq_of_reduced (hW : IsSymmetricMonoidal (Prestack.qcohProj W))
    (h : W ⟶ localSystems X Z)
    (P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌) (T : W ⟶ Y.deRham) {V : ClassicalPrestack k}
    {F G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (α : ∀ a, _root_.IsReduced (Y.p.obj a) → (F.obj a ⟶ G.obj a))
    (hα : ∀ a ha, V.p.map (α a ha) = eqToHom ((F.w_obj a).trans (G.w_obj a).symm))
    (hnat : ∀ {a b : Y.obj} (ha : _root_.IsReduced (Y.p.obj a)) (hb : _root_.IsReduced (Y.p.obj b))
      (f : a ⟶ b), F.map f ≫ α b hb = α a ha ≫ G.map f)
    (K : V.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap (F.comp K)) =
      familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap (G.comp K)) := by
  obtain ⟨H, hH, h₀, h₁⟩ := LanglandsSpectral.exists_deRhamHomotopy_of_reduced α hα hnat
  have e : ∀ (i : W.points ⟶ W.points ⊗ Δ[1]) (j : Y.deRham.points ⟶ Y.deRham.points ⊗ Δ[1])
      (_ : i ≫ Prestack.Hom.points T ▷ Δ[1] = Prestack.Hom.points T ≫ j)
      (F : Y.toBasedCategory ⥤ᵇ V.toBasedCategory)
      (_ : j ≫ H = Prestack.Hom.points (ClassicalPrestack.deRhamMap F)),
      i ≫ Prestack.Hom.points T ▷ Δ[1] ≫ H ≫
          Prestack.Hom.points (ClassicalPrestack.deRhamMap K) =
        Prestack.Hom.points (T ≫ ClassicalPrestack.deRhamMap (F.comp K)) := by
    intro i j hi F hF
    rw [deRhamMap_comp_assoc, points_comp_comp, reassoc_of% hi, reassoc_of% hF]
  refine familyClass_eq_of_homotopy hW h P (Prestack.Hom.points T ▷ Δ[1] ≫ H ≫
    Prestack.Hom.points (ClassicalPrestack.deRhamMap K)) ?_ (e ι₀ ι₀ (ι₀_comp _).symm F h₀)
    (e ι₁ ι₁ (ι₁_comp _).symm G h₁)
  rw [Category.assoc, Category.assoc, Prestack.Hom.points_proj, hH, whiskerRight_fst_assoc,
    Prestack.Hom.points_proj]

end Homotopy

section Product

variable {B : Scheme.{u}} (G G' : Over B)

/-- The projection of a product of schemes affine over the base is affine. -/
theorem isAffineHom_tensorObj [IsAffineHom G.hom] [IsAffineHom G'.hom] :
    IsAffineHom (G ⊗ G').hom :=
  have : IsAffineHom (pullback.fst G.hom G'.hom) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.hom G'.hom).flip
      (inferInstanceAs (IsAffineHom G'.hom))
  inferInstanceAs (IsAffineHom (pullback.fst G.hom G'.hom ≫ G.hom))

/-- The projection of a product of schemes flat over the base is flat. -/
theorem flat_tensorObj [Flat G.hom] [Flat G'.hom] : Flat (G ⊗ G').hom := by
  rw [Over.tensorObj_hom]
  infer_instance

/-- The projection of a product of schemes locally of finite presentation over the base is. -/
theorem locallyOfFinitePresentation_tensorObj [LocallyOfFinitePresentation G.hom]
    [LocallyOfFinitePresentation G'.hom] : LocallyOfFinitePresentation (G ⊗ G').hom := by
  rw [Over.tensorObj_hom]
  infer_instance

end Product

section Hom

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G']

/-- The trivial map is a homomorphism. -/
theorem isMonHom_one : IsMonHom (1 : G ⟶ G') :=
  inferInstanceAs (IsMonHom (toUnit G ≫ η))

/-- Products of homomorphisms to a commutative group with powers are homomorphisms. -/
theorem isMonHom_mul_pow [IsCommMonObj G'] (χ ψ : G ⟶ G') [IsMonHom χ] [IsMonHom ψ] (n : ℕ) :
    IsMonHom (χ * ψ ^ n) := by
  induction n with
  | zero => rwa [pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact inferInstanceAs (IsMonHom (lift (χ * ψ ^ n) ψ ≫ μ))

end Hom

section Characters

attribute [local instance] isMonHom_one

attribute [local instance] isAffineHom_tensorObj flat_tensorObj
  locallyOfFinitePresentation_tensorObj

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The two line bundles of a bundle of the square of the multiplicative group. -/
def bunLinePair : (bunStack X (multiplicativeGroup k ⊗ multiplicativeGroup k)).toBasedCategory ⥤ᵇ
    (picardSquare X).toBasedCategory :=
  ClassicalPrestack.prodLift ((bunStackMap X (fst _ _)).comp (bunLineMap X))
    ((bunStackMap X (snd _ _)).comp (bunLineMap X))

variable {X}

/-- A tensor product map of the Picard stack that is the product of bundles of the multiplicative
group, naturally. -/
def IsGroupTensorMap
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) : Prop :=
  Nonempty ((bunLinePair X).comp m ⟶
    (bunStackMap X (μ : multiplicativeGroup k ⊗ multiplicativeGroup k ⟶ _)).comp (bunLineMap X))

variable [CharZero k] {Z W : Prestack k} {Y : ClassicalPrestack k}
  {S S' : Over (Spec (CommRingCat.of k))} [GrpObj S] [GrpObj S']
  (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
  (P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌) (T : W ⟶ Y.deRham)
  (R : Y.toBasedCategory ⥤ᵇ (bunStack X S).toBasedCategory)

/-- The class of a sheaf at families of local systems and of bundles, in the line bundle of a
character of the group of the bundles. -/
abbrev familyClassAt (χ : S ⟶ multiplicativeGroup k) [IsMonHom χ] :=
  familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap
    ((R.comp (bunStackMap X χ)).comp (bunLineMap X)))

/-- The class at an induced family of bundles is that of the composite character. -/
theorem familyClassAt_comp [IsAffineHom S'.hom] [Flat S'.hom] [LocallyOfFinitePresentation S'.hom]
    (π : S ⟶ S') [IsMonHom π] (χ : S' ⟶ multiplicativeGroup k) [IsMonHom χ]
    {ψ : S ⟶ multiplicativeGroup k} [IsMonHom ψ] (e : π ≫ χ = ψ) :
    familyClassAt hW h P T (R.comp (bunStackMap X π)) χ = familyClassAt hW h P T R ψ := by
  subst e
  obtain ⟨α⟩ := nonempty_bunStackMap_comp X π χ
  exact familyClass_deRhamMap_eq hW h T
    (BasedCategory.whiskerRight (BasedCategory.whiskerLeft R α) (bunLineMap X))

variable {R} in
/-- Isomorphic families of bundles have the same classes. -/
theorem familyClassAt_eq_of_hom {R' : Y.toBasedCategory ⥤ᵇ (bunStack X S).toBasedCategory}
    (α : R ⟶ R') (χ : S ⟶ multiplicativeGroup k) [IsMonHom χ] :
    familyClassAt hW h P T R χ = familyClassAt hW h P T R' χ :=
  familyClass_deRhamMap_eq hW h T
    (BasedCategory.whiskerRight (BasedCategory.whiskerRight α (bunStackMap X χ)) (bunLineMap X))

variable {P} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- **The classes at products of characters multiply.** -/
theorem familyClassAt_mul (hP : HasPoincareLaws L a m P) (hm : IsGroupTensorMap m)
    (χ ψ : S ⟶ multiplicativeGroup k) [IsMonHom χ] [IsMonHom ψ] {ω : S ⟶ multiplicativeGroup k}
    [IsMonHom ω] (e : lift χ ψ ≫ μ = ω) :
    familyClassAt hW h P T R ω = familyClassAt hW h P T R χ * familyClassAt hW h P T R ψ := by
  obtain ⟨β⟩ := hm
  let D := R.comp (bunStackMap X (lift χ ψ))
  have h₁ := familyClass_deRhamMap_eq (P := P) hW h T (BasedCategory.whiskerLeft D β)
  have h₂ := hP.toSkeleton_familyValue_mul hW h
    (T ≫ ClassicalPrestack.deRhamMap (D.comp (bunLinePair X)))
  have e₁ : (D.comp (bunLinePair X)).comp (picardSquareFst X) =
      (D.comp (bunStackMap X (fst _ _))).comp (bunLineMap X) :=
    (BasedFunctor.comp_assoc _ _ _).trans ((congrArg D.comp (prodLift_comp_fst _ _)).trans
      (BasedFunctor.comp_assoc _ _ _).symm)
  have e₂ : (D.comp (bunLinePair X)).comp (picardSquareSnd X) =
      (D.comp (bunStackMap X (snd _ _))).comp (bunLineMap X) :=
    (BasedFunctor.comp_assoc _ _ _).trans ((congrArg D.comp (prodLift_comp_snd _ _)).trans
      (BasedFunctor.comp_assoc _ _ _).symm)
  rw [← deRhamMap_comp_assoc, ← deRhamMap_comp_assoc, ← deRhamMap_comp_assoc, e₁, e₂,
    BasedFunctor.comp_assoc D (bunLinePair X) m, h₁,
    ← BasedFunctor.comp_assoc D (bunStackMap X μ) (bunLineMap X)] at h₂
  rw [← familyClassAt_comp hW h P T R (lift χ ψ) μ e,
    ← familyClassAt_comp hW h P T R (lift χ ψ) (fst _ _) (lift_fst χ ψ),
    ← familyClassAt_comp hW h P T R (lift χ ψ) (snd _ _) (lift_snd χ ψ)]
  exact h₂

/-- The classes are units. -/
theorem isUnit_familyClassAt (hP : HasPoincareLaws L a m P) (χ : S ⟶ multiplicativeGroup k)
    [IsMonHom χ] : IsUnit (familyClassAt hW h P T R χ) :=
  (hP.1.pullback (Prestack.prod.lift h (T ≫ ClassicalPrestack.deRhamMap
    ((R.comp (bunStackMap X χ)).comp (bunLineMap X))))).isUnit_toSkeleton hW

/-- The class at the trivial character. -/
theorem familyClassAt_one (hP : HasPoincareLaws L a m P) (hm : IsGroupTensorMap m) :
    familyClassAt hW h P T R (1 : S ⟶ multiplicativeGroup k) = 1 :=
  (isUnit_familyClassAt hW h T R hP 1).mul_eq_left.1
    (familyClassAt_mul hW h T R hP hm 1 1 ((Hom.mul_def _ _).symm.trans (mul_one _))).symm

/-- The classes at products with powers. -/
theorem familyClassAt_mul_pow (hP : HasPoincareLaws L a m P) (hm : IsGroupTensorMap m)
    (χ ψ : S ⟶ multiplicativeGroup k) [IsMonHom χ] [IsMonHom ψ] (n : ℕ)
    {ω : S ⟶ multiplicativeGroup k} [IsMonHom ω] (e : χ * ψ ^ n = ω) :
    familyClassAt hW h P T R ω =
      familyClassAt hW h P T R χ * familyClassAt hW h P T R ψ ^ n := by
  induction n generalizing ω with
  | zero =>
    obtain rfl : χ = ω := by rw [← e, pow_zero, mul_one]
    rw [pow_zero, mul_one]
  | succ n ih =>
    have := isMonHom_mul_pow χ ψ n
    have e' : lift (χ * ψ ^ n) ψ ≫ μ = ω := by
      rw [← Hom.mul_def, mul_assoc, ← pow_succ, e]
    rw [familyClassAt_mul hW h T R hP hm (χ * ψ ^ n) ψ e', ih rfl, pow_succ, mul_assoc]

end Characters

end SatakeTheory.Tori

end
