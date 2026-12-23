import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.ComponentNonSplit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TrivialAlongPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Rigidity.Proofs.ProductRigidity

/-!
# Rigidity of kernels along a derived point

Let `O` be a derived point, `U` a prestack with a point and with constant functions, and `X` a
smooth proper scheme with a map `μ : X × X ⟶ X`.  A line bundle on `(U × O) × X_dR` that is
multiplicative for `μ` is pulled back from `U × X_dR` along the projection: what is left is the
bundle of an additive class of degree two on `U × X_dR`, which is zero.

Original citation: Mumford, Abelian Varieties.
See more: Laumon, Transformation de Fourier généralisée, §2; Stacks Project, Tag 0BEZ, for the
rigidity of classes.

## Main results

* `LanglandsSpectral.RankOne.DerivedPoint.eq_one_of_multiplicative`: on `O × (U × X_dR)`.
* `LanglandsSpectral.RankOne.DerivedPoint.exists_point_rigid`: on `(U × O) × X_dR`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat InfinityFoundations AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra RK1.preadditive_hoSheaves
  RK1.hasShift_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)
  (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsProper X.hom] [Smooth X.hom] (d : ℕ)
  [SmoothOfRelativeDimension d X.hom] {U : Prestack k}
  [(hoPullback (toPoint U)).Full] [(hoPullback (toPoint U)).Faithful]

omit [Quasicategory (DGAlgebra k)] in
/-- Pullback along an identity keeps classes of sheaves. -/
theorem pullbackClass_id_apply {W : Prestack k} (c : SheafClasses W) :
    pullbackClass (𝟙 W) c = c := by
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass, underlyingPullback_id]
  rfl

include D d in
/-- **A multiplicative bundle trivial on the closed point is trivial.** -/
theorem eq_one_of_multiplicative (hX : Function.Bijective X.hom.appTop) (μ : X ⊗ X ⟶ X)
    (u₀ : Prestack.point k ⟶ U)
    {c : SheafClasses (Prestack.prod O (Prestack.prod U (pointsDeRham X)))}
    (hc : pullbackClass (D.incl (Prestack.prod.fst O _)) c = 1)
    (hmul : pullbackClass
        (Prestack.prod.map (𝟙 O) (Prestack.prod.map (𝟙 U) (pointsDeRhamMap μ))) c =
      pullbackClass (Prestack.prod.map (𝟙 O)
          (Prestack.prod.map (𝟙 U) (pointsDeRhamMap (fst X X)))) c *
        pullbackClass (Prestack.prod.map (𝟙 O)
          (Prestack.prod.map (𝟙 U) (pointsDeRhamMap (snd X X)))) c) : c = 1 := by
  obtain ⟨δ⟩ := D.nonempty_colourFromPoint_iso_degree
    (L := (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) (Iso.refl _)
  obtain ⟨e, he⟩ := D.exists_isBundleOfClass_of_pullback_eq_one δ hc
  have hadd : RK1.pointClassPullback (Prestack.prod.map (𝟙 U) (pointsDeRhamMap μ)) e =
      RK1.pointClassPullback (Prestack.prod.map (𝟙 U) (pointsDeRhamMap (fst X X))) e +
        RK1.pointClassPullback (Prestack.prod.map (𝟙 U) (pointsDeRhamMap (snd X X))) e :=
    (he.pullback_prod _).injective (hmul ▸ (he.pullback_prod _).mul (he.pullback_prod _))
  let m := fun g : pointsDeRham (X ⊗ X) ⟶ pointsDeRham X => Prestack.prod.map (𝟙 U) g
  let σ : pointsDeRham (X ⊗ X) ⟶ Prestack.prod U (pointsDeRham (X ⊗ X)) :=
    Prestack.prod.lift (toPoint _ ≫ u₀) (𝟙 _)
  have hσ : ∀ g, σ ≫ m g ≫ Prestack.prod.snd U _ = g := fun g => by
    rw [Prestack.prod.map_snd, ← Category.assoc, Prestack.prod.lift_snd, Category.id_comp]
  have hW : IsPullback (Hom.points (Prestack.prod.snd U (pointsDeRham X)))
      (Hom.points (Prestack.prod.fst U (pointsDeRham X)))
      (Hom.points (toPoint (pointsDeRham X))) (Hom.points (toPoint U)) := by
    have h : ∀ Y : Prestack k, Hom.points (toPoint Y) = Y.proj := fun Y =>
      (Category.comp_id _).symm.trans (Hom.points_proj (toPoint Y))
    rw [h, h]
    exact (isPullback_points_prod U (pointsDeRham X)).flip
  exact he.eq_one_iff_prod.2 (eq_zero_of_additive_class_product X d hX μ hW (m _) (m _) (m _) σ
    (hσ _) (hσ _) (hσ _) (toPoint_ext _ _) (toPoint_ext _ _) (toPoint_ext _ _) (Iso.refl _) e hadd)

include D d in
/-- **Multiplicative kernels are pulled back along the projection from `O`.** -/
theorem exists_point_rigid :
    ∃ o : Prestack.point k ⟶ O, ∀ (_ : Function.Bijective X.hom.appTop) (μ : X ⊗ X ⟶ X)
      (_ : Prestack.point k ⟶ U)
      {c : SheafClasses (Prestack.prod (pointProduct U O) (pointsDeRham X))}
      (i : U ⟶ pointProduct U O),
      IsUnit c →
      i ≫ strictPullback.fst (toPoint U) (toPoint O) O.2 = 𝟙 U →
      i ≫ strictPullback.snd (toPoint U) (toPoint O) O.2 = toPoint U ≫ o →
      pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap μ)) c =
        pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (fst X X))) c *
          pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (snd X X))) c →
      c = pullbackClass (Prestack.prod.map (strictPullback.fst (toPoint U) (toPoint O) O.2) (𝟙 _))
        (pullbackClass (Prestack.prod.map i (𝟙 _)) c) := by
  obtain ⟨o, ho⟩ := D.exists_point_detecting
  refine ⟨o, fun hX μ u₀ {c} i hc hi hio hmul => ?_⟩
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := exists_iso_pointProduct U O
  let A := pointsDeRham X
  let j := strictPullback.fst (toPoint U) (toPoint O) O.2
  let p : Prestack.prod (pointProduct U O) A ⟶ Prestack.prod (pointProduct U O) A :=
    Prestack.prod.map j (𝟙 A) ≫ Prestack.prod.map i (𝟙 A)
  obtain ⟨v, rfl⟩ := hc
  let w : (SheafClasses (Prestack.prod (pointProduct U O) A))ˣ :=
    v * (Units.map (pullbackClass p) v)⁻¹
  -- the rearrangement
  let φ : ∀ B : Prestack k, Prestack.prod O (Prestack.prod U B) ⟶
      Prestack.prod (pointProduct U O) B := fun B =>
    Prestack.prod.lift (Prestack.prod.lift (Prestack.prod.snd O _ ≫ Prestack.prod.fst U B)
      (Prestack.prod.fst O _) ≫ ψ) (Prestack.prod.snd O _ ≫ Prestack.prod.snd U B)
  let φ' : Prestack.prod (pointProduct U O) A ⟶ Prestack.prod O (Prestack.prod U A) :=
    Prestack.prod.lift (Prestack.prod.fst _ A ≫ strictPullback.snd (toPoint U) (toPoint O) O.2)
      (Prestack.prod.map j (𝟙 A))
  have ls : ∀ {T W V Z : Prestack k} (f : T ⟶ W) (g : T ⟶ V) (h : V ⟶ Z),
      Prestack.prod.lift f g ≫ Prestack.prod.snd W V ≫ h = g ≫ h := fun f g h => by
    rw [← Category.assoc, Prestack.prod.lift_snd]
  have mf : ∀ {W V W' V' Z : Prestack k} (f : W ⟶ W') (g : V ⟶ V') (h : W' ⟶ Z),
      Prestack.prod.map f g ≫ Prestack.prod.fst W' V' ≫ h = Prestack.prod.fst W V ≫ f ≫ h :=
    fun f g h => by rw [← Category.assoc, Prestack.prod.map_fst, Category.assoc]
  have ms : ∀ {W V W' V' Z : Prestack k} (f : W ⟶ W') (g : V ⟶ V') (h : V' ⟶ Z),
      Prestack.prod.map f g ≫ Prestack.prod.snd W' V' ≫ h = Prestack.prod.snd W V ≫ g ≫ h :=
    fun f g h => by rw [← Category.assoc, Prestack.prod.map_snd, Category.assoc]
  have hinv : inv ψ = Prestack.prod.lift j (strictPullback.snd (toPoint U) (toPoint O) O.2) :=
    IsIso.inv_eq_of_hom_inv_id (Prestack.prod.hom_ext
      (by rw [Category.assoc, Prestack.prod.lift_fst, hψ₁, Category.id_comp])
      (by rw [Category.assoc, Prestack.prod.lift_snd, hψ₂, Category.id_comp]))
  have hφ : φ' ≫ φ A = 𝟙 _ := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [← cancel_mono (inv ψ)]
      simp only [φ, φ', Category.assoc, Prestack.prod.lift_fst, Category.id_comp,
        IsIso.hom_inv_id, Category.comp_id]
      rw [hinv]
      refine Prestack.prod.hom_ext ?_ ?_
      · simp only [Category.assoc, Prestack.prod.lift_fst, ls, Prestack.prod.map_fst]
      · simp only [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_snd]
    · simp only [φ, φ', Category.assoc, Prestack.prod.lift_snd, Category.id_comp, ls,
        Prestack.prod.map_snd, Category.comp_id]
  have hnat : ∀ {B B' : Prestack k} (g : B ⟶ B'),
      Prestack.prod.map (𝟙 O) (Prestack.prod.map (𝟙 U) g) ≫ φ B' =
        φ B ≫ Prestack.prod.map (𝟙 _) g := fun {B B'} g => by
    refine Prestack.prod.hom_ext ?_ ?_
    · simp only [φ, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst,
        Category.comp_id]
      rw [← Category.assoc]
      congr 1
      refine Prestack.prod.hom_ext ?_ ?_ <;>
        simp only [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_snd,
          Prestack.prod.map_fst, ms, Category.comp_id]
    · simp only [φ, Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_snd, ls, ms]
  have hslice : Prestack.prod.lift (toPoint (Prestack.prod U A) ≫ o) (𝟙 _) ≫ φ A =
      Prestack.prod.map i (𝟙 A) := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [← cancel_mono (inv ψ)]
      simp only [φ, Category.assoc, Prestack.prod.lift_fst, IsIso.hom_inv_id, Category.comp_id,
        Prestack.prod.map_fst]
      rw [hinv]
      refine Prestack.prod.hom_ext ?_ ?_
      · simp only [Category.assoc, Prestack.prod.lift_fst, ls, Category.id_comp]
        rw [show i ≫ j = 𝟙 U from hi, Category.comp_id]
      · simp only [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_snd, hio]
        rw [← Category.assoc, toPoint_ext (Prestack.prod.fst U A ≫ toPoint U) (toPoint _)]
    · simp only [φ, Category.assoc, Prestack.prod.lift_snd, ls, Category.id_comp,
        Prestack.prod.map_snd, Category.comp_id]
  have hp : ∀ g : pointsDeRham (X ⊗ X) ⟶ A,
      Prestack.prod.map (𝟙 (pointProduct U O)) g ≫ p =
        (Prestack.prod.map j (𝟙 _) ≫ Prestack.prod.map i (𝟙 _)) ≫
          Prestack.prod.map (𝟙 _) g := fun g => by
    refine Prestack.prod.hom_ext ?_ ?_
    · simp only [p, Category.assoc, Prestack.prod.map_fst, mf, Category.comp_id, Category.id_comp]
    · simp only [p, Category.assoc, Prestack.prod.map_snd, ms, Category.comp_id, Category.id_comp]
  have hw : Units.val w = 1 := by
    have h₁ : pullbackClass (φ A) (Units.val w) = 1 := by
      refine D.eq_one_of_multiplicative X d hX μ u₀ (ho _ _ ?_) ?_
      · rw [pullbackClass_pullbackClass, hslice, ← Units.coe_map, Units.val_eq_one, map_mul,
          map_inv]
        refine mul_inv_eq_one.2 (Units.ext ?_)
        simp only [Units.coe_map]
        change pullbackClass _ (Units.val v) = pullbackClass _ (pullbackClass p (Units.val v))
        rw [pullbackClass_pullbackClass]
        congr 2
        refine Prestack.prod.hom_ext ?_ ?_
        · simp only [p, Category.assoc, Prestack.prod.map_fst, mf]
          rw [← Category.assoc i j, show i ≫ j = 𝟙 U from hi, Category.id_comp]
        · simp only [p, Category.assoc, Prestack.prod.map_snd, Category.comp_id]
      · have e : ∀ g : pointsDeRham (X ⊗ X) ⟶ A,
            pullbackClass (Prestack.prod.map (𝟙 O) (Prestack.prod.map (𝟙 U) g))
                (pullbackClass (φ A) (Units.val w)) =
              pullbackClass (φ _) (pullbackClass (Prestack.prod.map (𝟙 _) g) (Units.val w)) :=
          fun g => by rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, hnat]
        rw [e, e, e, ← map_mul]
        refine congrArg _ ?_
        have key : ∀ g : pointsDeRham (X ⊗ X) ⟶ A,
            Units.map (pullbackClass (Prestack.prod.map (𝟙 (pointProduct U O)) g)) w =
              Units.map (pullbackClass (Prestack.prod.map (𝟙 (pointProduct U O)) g)) v *
                (Units.map (pullbackClass (Prestack.prod.map j (𝟙 _) ≫ Prestack.prod.map i (𝟙 _)))
                  (Units.map (pullbackClass
                    (Prestack.prod.map (𝟙 (pointProduct U O)) g)) v))⁻¹ := by
          intro g
          simp only [w, map_mul, map_inv]
          refine congrArg (fun x => Units.map _ v * x⁻¹) (Units.ext ?_)
          simp only [Units.coe_map]
          change pullbackClass _ (pullbackClass p _) = pullbackClass _ (pullbackClass _ _)
          rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, hp]
        have hmul' : Units.map (pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap μ))) v =
            Units.map (pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (fst X X)))) v *
              Units.map (pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (snd X X)))) v :=
          Units.ext hmul
        rw [← Units.coe_map, ← Units.coe_map, ← Units.coe_map, ← Units.val_mul]
        refine congrArg Units.val ?_
        rw [key, key, key, hmul', map_mul, mul_inv, mul_mul_mul_comm]
    have h₂ := congrArg (pullbackClass φ') h₁
    rwa [pullbackClass_pullbackClass, hφ, map_one, pullbackClass_id_apply] at h₂
  rw [pullbackClass_pullbackClass]
  exact congrArg Units.val (mul_inv_eq_one.1 (Units.val_eq_one.1 hw))

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
