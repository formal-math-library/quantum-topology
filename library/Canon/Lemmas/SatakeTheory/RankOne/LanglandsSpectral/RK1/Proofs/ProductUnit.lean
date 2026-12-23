import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.BundleComonad
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TorusPerfect
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductDetection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.PointPullback

/-!
# Pushforward from the product with `pt/𝔾ₘ`

Pushforward from `pt/𝔾ₘ × D` to `D` is that from `pt/𝔾ₘ` to the point on sheaves pulled back from
the first factor.  So it kills the sheaves without sections, and as pullback from the point to
`pt/𝔾ₘ` is fully faithful it sends the unit to the unit: the unit of pullback and pushforward is
invertible there, the projection having a section.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `LanglandsSpectral.RK1.isZero_pushforward_pullback_fst`: pushforward kills sheaves without
  sections.
* `LanglandsSpectral.RK1.isIso_colourUnit_prodSnd`: the unit is invertible at the unit.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityFoundations DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

/-- A unit is invertible at an object with commuting endomorphisms which the adjoints fix, when
the left adjoint has a left inverse. -/
theorem isIso_unit_app_of_section {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {R : D ⥤ C}
    (adj : F ⊣ R) (S : D ⥤ C) (s : F ⋙ S ≅ 𝟭 C) {a : C} (θ : R.obj (F.obj a) ≅ a)
    (hcomm : ∀ f g : a ⟶ a, f ≫ g = g ≫ f) : IsIso (adj.unit.app a) := by
  let x := adj.unit.app a ≫ θ.hom
  let c := s.inv.app a ≫ S.map (F.map θ.inv ≫ adj.counit.app (F.obj a)) ≫ s.hom.app a
  have h : x ≫ c = 𝟙 a := by
    have hn := s.inv.naturality x
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at hn
    dsimp only [c]
    have hx : x ≫ θ.inv = adj.unit.app a := by simp [x]
    rw [← Category.assoc, hn, Category.assoc, ← Category.assoc (S.map (F.map x)), ← S.map_comp,
      ← Category.assoc (F.map x), ← F.map_comp, hx]
    erw [adj.left_triangle_components, S.map_id, Category.id_comp, s.inv_hom_id_app]
    rfl
  have : IsIso x := ⟨c, h, (hcomm c x).trans h⟩
  exact IsIso.of_isIso_comp_right _ θ.hom

/-- Endomorphisms of an object isomorphic to the tensor unit commute. -/
theorem comp_comm_of_iso_unit {C : Type*} [Category C] [MonoidalCategory C] {a : C}
    (e : a ≅ 𝟙_ C) (f g : a ⟶ a) : f ≫ g = g ≫ f := by
  have key : ∀ p q : 𝟙_ C ⟶ 𝟙_ C, p ≫ q = q ≫ p := fun p q => by
    have hp : p ▷ 𝟙_ C = (λ_ _).hom ≫ p ≫ (λ_ _).inv := by
      rw [unitors_equal, unitors_inv_equal, ← rightUnitor_naturality_assoc, Iso.hom_inv_id,
        Category.comp_id]
    have hq : 𝟙_ C ◁ q = (λ_ _).hom ≫ q ≫ (λ_ _).inv := by
      rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    have h := whisker_exchange p q
    rw [hp, hq] at h
    simpa using h.symm
  refine (e.homCongr e).injective ?_
  rw [Iso.homCongr_comp e e e, Iso.homCongr_comp e e e]
  exact key _ _

/-- An object of a category with a zero object that receives only one map from each object is
zero. -/
theorem isZero_of_forall_subsingleton {C : Type*} [Category C] [HasZeroObject C] {X : C}
    (h : ∀ Y : C, Subsingleton (Y ⟶ X)) : IsZero X := by
  let _ := HasZeroObject.zeroMorphismsOfZeroObject (C := C)
  exact (IsZero.iff_id_eq_zero X).2 ((h X).elim _ _)

/-- A left adjoint preserves zero objects. -/
theorem isZero_obj_of_adjunction {C D : Type*} [Category C] [Category D] [HasZeroObject D]
    {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R) {X : C} (hX : IsZero X) : IsZero (F.obj X) :=
  (isZero_zero D).of_iso ((Limits.IsInitial.ofUniqueHom (fun Y => (adj.homEquiv X Y).symm
    (hX.to_ _)) fun Y _ => (adj.homEquiv X Y).injective (hX.eq_of_src _ _)).uniqueUpToIso
      HasZeroObject.zeroIsInitial)

/-- **A right adjoint on colours of pullback**, with the same values. -/
theorem exists_colourAdjunction {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : SymmetricMonoidalInfinityCategory.IsSymmetricMonoidalFunctor C D
      f)
    {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor hf) G) :
    ∃ (Γ : Colours (isOperatorCategory_homotopyIndex D) ⥤
        Colours (isOperatorCategory_homotopyIndex C))
      (_ : colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf) ⊣ Γ),
      ∀ x, Nonempty (Γ.obj (colourAt D x) ≅ colourAt C (G.hom.app _ x)) := by
  have := isLeftAdjoint_colourFunctor hf adj
  let Φ := colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
    (ofSymMon hf)
  let adjC := CategoryTheory.Adjunction.ofIsLeftAdjoint Φ
  refine ⟨_, adjC, fun x => ?_⟩
  let κ : colourAt C (G.hom.app _ x) ⟶ Φ.rightAdjoint.obj (colourAt D x) :=
    adjC.homEquiv _ _ (colourCounit hf adj x)
  have hb : ∀ V, Function.Bijective fun y : V ⟶ colourAt C (G.hom.app _ x) => y ≫ κ := fun V => by
    convert (adjC.homEquiv V (colourAt D x)).bijective.comp (bijective_colourCounit hf adj x V)
      using 1
    exact funext fun y => (adjC.homEquiv_naturality_left y _).symm
  obtain ⟨i, hi⟩ := (hb _).2 (𝟙 _)
  exact ⟨⟨i, κ, hi, (hb _).1 ((Category.assoc κ i κ).trans ((congrArg (κ ≫ ·) hi).trans
    ((Category.comp_id κ).trans (Category.id_comp κ).symm)))⟩⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z D : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

include hq in
/-- Pushforward from `Z × D` on sheaves pulled back from `Z × pt`. -/
theorem exists_pushforward_point_square (hZ : IsPerfectArtinStack Z)
    {G : underlyingQCat (qcohMonoidal hq (Prestack.prod Z D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod Z D)) (isSymMonFunctor_pullback hq
          (Prestack.prod.snd Z D))) G) :
    ∃ (G₀ : underlyingQCat (qcohMonoidal hq (Prestack.prod Z (Prestack.point k))) ⟶
        underlyingQCat (qcohMonoidal hq (Prestack.point k)))
      (_ : HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
        (D := qcohMonoidal hq (Prestack.prod Z (Prestack.point k)))
        (isSymMonFunctor_pullback hq (Prestack.prod.snd Z (Prestack.point k)))) ⊣ HoCat.functor G₀),
      ∀ y, Nonempty (hoObj (G.hom.app _
          ((underlyingPullback (Prestack.prod.map (𝟙 Z) (toPoint D))).app (op ⦋0⦌) y)) ≅
        hoObj ((underlyingPullback (toPoint D)).app (op ⦋0⦌) (G₀.hom.app _ y))) := by
  have hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) :=
    fun Y => (underlyingQCat (qcohMonoidal hq Y)).property
  have := hQ D
  have := hQ (Prestack.prod Z (Prestack.point k))
  obtain ⟨G₀, adj₀, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hZ (Prestack.point k)
  obtain ⟨θ⟩ :=
    (areNaturallyEquivalent_pullback_prodSnd hq hZ (toPoint D) adj₀ adj).nonempty_iso_hoFunctor
  refine ⟨G₀, Adjunction.homotopyCategoryAdjunction adj₀, fun y => ⟨?_⟩⟩
  exact (θ.app (hoObj y)).symm

variable (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) (hD : IsPerfectArtinStack D)
  {G : underlyingQCat (qcohMonoidal hq (Prestack.prod Z D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
  (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq (Prestack.prod Z D)) (isSymMonFunctor_pullback hq
        (Prestack.prod.snd Z D))) G)

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The maps to `Z × pt` are maps to `Z`. -/
theorem prodFst_point_inverse (Z : Prestack k) :
    Prestack.prod.lift (𝟙 Z) (toPoint Z) ≫ Prestack.prod.fst Z (Prestack.point k) = 𝟙 Z ∧
      Prestack.prod.fst Z (Prestack.point k) ≫ Prestack.prod.lift (𝟙 Z) (toPoint Z) = 𝟙 _ := by
  refine ⟨Prestack.prod.lift_fst _ _, Prestack.prod.hom_ext ?_ (toPoint_ext _ _)⟩
  rw [Category.assoc, Prestack.prod.lift_fst, Category.comp_id, Category.id_comp]

include hq hη hD adj in
/-- **Pushforward to `D` kills the sheaves without sections on `Z`.** -/
theorem isZero_pushforward_pullback_fst {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hM : ∀ s, Subsingleton
      (hoObj ((underlyingPullback (toPoint Z)).app (op ⦋0⦌) s) ⟶ hoObj M)) :
    IsZero (hoObj (G.hom.app _ ((underlyingPullback (Prestack.prod.fst Z D)).app (op ⦋0⦌) M))) := by
  have hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) :=
    fun Y => (underlyingQCat (qcohMonoidal hq Y)).property
  have := hQ D
  have := hQ (Prestack.point k)
  obtain ⟨G₀, adj₀, hG⟩ :=
    exists_pushforward_point_square hq (isPerfectArtinStack_classifyingStack hη) adj
  let fP := Prestack.prod.fst Z (Prestack.point k)
  obtain ⟨i⟩ := hG ((underlyingPullback fP).app (op ⦋0⦌) M)
  rw [underlyingPullback_underlyingPullback] at i
  rw [show Prestack.prod.fst Z D = Prestack.prod.map (𝟙 Z) (toPoint D) ≫ fP from
    (by rw [Prestack.prod.map_fst, Category.comp_id])]
  obtain ⟨_, _, _, _, _, φ₁, -⟩ :=
    exists_isTriangulated_hoFunctor (QCoh (Prestack.point k) : SSet.{u + 1})
      (isStableCategory_qcoh _)
  obtain ⟨_, _, _, _, _, φ₂, -⟩ :=
    exists_isTriangulated_hoFunctor (QCoh D : SSet.{u + 1}) (isStableCategory_qcoh _)
  refine IsZero.of_iso ?_ i
  obtain ⟨Gt, ⟨adjt⟩⟩ := exists_adjunction_underlyingPullback hq
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange (toPoint D) (hQ D) (hQ (Prestack.point k)) hD
    (isPerfectArtinStack_pointPrestack k)
  let F := (hoFunctor.map (underlyingPullback (toPoint D))).toFunctor
  let adjh : F ⊣ HoCat.functor Gt := Adjunction.homotopyCategoryAdjunction adjt
  change IsZero (F.obj (hoObj (G₀.hom.app _ ((underlyingPullback fP).app (op ⦋0⦌) M))))
  refine isZero_obj_of_adjunction adjh (isZero_of_forall_subsingleton fun V => ?_)
  obtain ⟨s, rfl⟩ := Truncated.HomotopyCategory.mk_surjective V
  -- maps to the pushforward are sections
  obtain ⟨h₁, h₂⟩ := prodFst_point_inverse Z
  have hiso : IsIso (underlyingPullback fP) := ⟨underlyingPullback _,
    by rw [← underlyingPullback_comp, h₁, underlyingPullback_id],
    by rw [← underlyingPullback_comp, h₂, underlyingPullback_id]⟩
  have := isEquivalence_hoFunctor_map (isEquivalence_of_isIso (underlyingPullback fP))
  let P := (hoFunctor.map (underlyingPullback fP)).toFunctor
  have h := ((Functor.FullyFaithful.ofFullyFaithful P).homEquiv).subsingleton_congr.1 (hM s)
  refine (adj₀.homEquiv (hoObj s) (hoObj ((underlyingPullback fP).app (op ⦋0⦌)
      M))).subsingleton_congr.1 ?_
  have e : hoObj ((underlyingPullback fP).app (op ⦋0⦌)
      ((underlyingPullback (toPoint Z)).app (op ⦋0⦌) s)) =
      hoObj ((underlyingPullback (Prestack.prod.snd Z (Prestack.point k))).app (op ⦋0⦌) s) :=
    congrArg hoObj ((underlyingPullback_underlyingPullback fP (toPoint Z) s).trans
      (congrArg (fun f => (underlyingPullback f).app (op ⦋0⦌) s) (toPoint_ext _ _)))
  exact ((eqToIso e).homCongr (Iso.refl _)).subsingleton_congr.1 h

include hq hη adj in
/-- **The unit of pullback and pushforward is invertible at the unit sheaf.** -/
theorem isIso_colourUnit_prodSnd
    {Γ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (Prestack.prod Z D))) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq D))}
    (adjC : pullbackColourMap hq (Prestack.prod.snd Z D) ⊣ Γ) :
    IsIso (adjC.unit.app (𝟙_ _)) := by
  have hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) :=
    fun Y => (underlyingQCat (qcohMonoidal hq Y)).property
  have := hQ D
  obtain ⟨Γ', adjC', hval⟩ := exists_colourAdjunction (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq (Prestack.prod Z D)) (isSymMonFunctor_pullback hq (Prestack.prod.snd Z D))
        adj
  let ρ := adjC.rightAdjointUniq adjC'
  obtain ⟨G₀, adj₀, hG⟩ :=
    exists_pushforward_point_square hq (isPerfectArtinStack_classifyingStack hη) adj
  obtain ⟨o, ho⟩ := exists_sheafClass_eq (1 : SheafClasses (Prestack.point k))
  -- pushforward to the point fixes the unit
  obtain ⟨h₁, h₂⟩ := prodFst_point_inverse Z
  have : SplitMonoCategory (Comod.{u, u, u} k (AddMonoidAlgebra k ℤ)) :=
    Comod.splitMonoCategory_monoidAlgebra k ℤ
  obtain ⟨hfull, hfaith⟩ := fullyFaithful_pullback_toPoint hη
  have : IsIso (underlyingPullback (Prestack.prod.fst Z (Prestack.point k))) :=
    ⟨underlyingPullback _,
    by rw [← underlyingPullback_comp, h₁, underlyingPullback_id],
    by rw [← underlyingPullback_comp, h₂, underlyingPullback_id]⟩
  have := hQ Z
  have := hQ (Prestack.prod Z (Prestack.point k))
  have := isEquivalence_hoFunctor_map
    (isEquivalence_of_isIso (underlyingPullback (Prestack.prod.fst Z (Prestack.point k))))
  have hP : (hoFunctor.map (underlyingPullback (Prestack.prod.snd Z (Prestack.point k)))).toFunctor
    =
      (hoFunctor.map (underlyingPullback (toPoint Z))).toFunctor ⋙
        (hoFunctor.map (underlyingPullback (Prestack.prod.fst Z (Prestack.point k)))).toFunctor :=
        by
    rw [toPoint_ext (Prestack.prod.snd Z (Prestack.point k)) (Prestack.prod.fst Z _ ≫ toPoint Z),
        underlyingPullback_comp,
      hoFunctor.map_comp]
    rfl
  have hfull₀ : (HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
      (D := qcohMonoidal hq (Prestack.prod Z (Prestack.point k)))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd Z (Prestack.point k))))).Full := by
    change (hoFunctor.map (underlyingPullback
      (Prestack.prod.snd Z (Prestack.point k)))).toFunctor.Full
    rw [hP]
    infer_instance
  have hfaith₀ : (HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
      (D := qcohMonoidal hq (Prestack.prod Z (Prestack.point k)))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd Z (Prestack.point k))))).Faithful := by
    change (hoFunctor.map (underlyingPullback
      (Prestack.prod.snd Z (Prestack.point k)))).toFunctor.Faithful
    rw [hP]
    infer_instance
  let fixed : hoObj (G₀.hom.app _ ((underlyingPullback (Prestack.prod.snd Z (Prestack.point k))).app
      (op ⦋0⦌) o)) ≅ hoObj o := (asIso (adj₀.unit.app (hoObj o))).symm
  obtain ⟨i⟩ := hG ((underlyingPullback (Prestack.prod.snd Z (Prestack.point k))).app (op ⦋0⦌) o)
  let a := (underlyingPullback (toPoint D)).app (op ⦋0⦌) o
  rw [underlyingPullback_underlyingPullback, Prestack.prod.map_snd,
    ← underlyingPullback_underlyingPullback] at i
  obtain ⟨u₀⟩ : Nonempty (colourAt (qcohMonoidal hq D) a ≅ 𝟙_ _) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ((pullbackClass_sheafClass (toPoint D)
        o).symm.trans
      ((congrArg _ ho).trans (map_one _)))
  -- the two adjoints fix the unit
  let b := (underlyingPullback (Prestack.prod.snd Z D)).app (op ⦋0⦌) a
  obtain ⟨j⟩ : Nonempty (hoObj ((underlyingPullback (toPoint D)).app (op ⦋0⦌) (G₀.hom.app _
      ((underlyingPullback (Prestack.prod.snd Z (Prestack.point k))).app (op ⦋0⦌) o))) ≅ hoObj a) :=
    ZeroOnPoint.map_iso (underlyingPullback (toPoint D)) ⟨fixed⟩
  have e₁ : Nonempty (hoObj (G.hom.app _ b) ≅ hoObj a) := ⟨i ≪≫ j⟩
  obtain ⟨e₂⟩ := e₁
  let θ : Γ.obj ((pullbackColourMap hq (Prestack.prod.snd Z D)).obj
      (colourAt (qcohMonoidal hq D) a)) ≅
      colourAt (qcohMonoidal hq D) a :=
    Γ.mapIso ((underlyingToColoursIso (C := qcohMonoidal hq D)
        (D := qcohMonoidal hq (Prestack.prod Z D))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd Z D))).app (hoObj a)) ≪≫
      ρ.app _ ≪≫ (hval b).some ≪≫ (underlyingToColours (qcohMonoidal hq D)).mapIso e₂
  obtain ⟨π, -⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k ℤ)
    (isEquivalence_toAnimated (k := k)) η
  obtain ⟨iS⟩ := nonempty_pullbackColourMap_section hq (f := Prestack.prod.lift (toPoint D ≫ π)
      (𝟙 D))
    (v := Prestack.prod.snd Z D) (Prestack.prod.lift_snd _ _)
  have := isIso_unit_app_of_section adjC _ iS θ (comp_comm_of_iso_unit u₀)
  exact (NatTrans.isIso_app_iff_of_iso adjC.unit u₀).1 this

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
