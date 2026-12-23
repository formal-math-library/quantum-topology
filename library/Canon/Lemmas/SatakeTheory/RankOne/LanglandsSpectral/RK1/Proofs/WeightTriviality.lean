import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.LineBundle.Proofs.PointwiseRetract
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TwistedSection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SkyscraperUnits

/-!
# A line bundle of weight zero at the closed points is pulled back

Let `D` be a perfect stack covered by affine opens of finite type over an algebraically closed
field.  A line bundle on `pt/𝔾ₘ × D` trivial along the section of the trivial torsor and trivial
on `pt/𝔾ₘ` over every point of `D` is trivial: its part of weight zero is a retract which is
everything at the rational points.

Original citation: Mumford, Abelian Varieties.
See more: Stacks Project, Tag 0EX7, for schemes.

## Main results

* `LanglandsSpectral.RK1.exists_retraction_counit_prodSnd`: weight zero is a retract.
* `LanglandsSpectral.RK1.isIso_map_counit_at_point`: it is everything at a point.
* `LanglandsSpectral.RK1.sheafClass_eq_one_of_forall_point`: the theorem.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityFoundations DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
  SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
open CategoryTheory.Limits (IsZero)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

/-- Restriction takes a counit to an isomorphism at an object going into the image of a fully
faithful left adjoint at an object with commuting endomorphisms. -/
theorem isIso_map_counit_of_square {C D C' D' : Type*} [Category C] [Category D] [Category C']
    [Category D'] {l : D ⥤ C} {r : C ⥤ D} (adj : l ⊣ r) {l' : D' ⥤ C'} {r' : C' ⥤ D'}
    (adj' : l' ⊣ r') [l'.Full] [l'.Faithful] {U : C ⥤ C'} {v : D ⥤ D'} (sq : l ⋙ U ≅ v ⋙ l')
    (bc : r ⋙ v ≅ U ⋙ r') {X : C} {Y : D'} (e : U.obj X ≅ l'.obj Y)
    (hY : ∀ f g : Y ⟶ Y, f ≫ g = g ≫ f) : IsIso (U.map (adj.counit.app X)) := by
  let K := l' ⋙ r'
  let i : K ≅ 𝟭 D' := (asIso adj'.unit).symm
  have : K.Full := Functor.Full.of_iso i.symm
  have : K.Faithful := Functor.Faithful.of_iso i.symm
  let t : l'.obj Y ≅ U.obj (l.obj (r.obj X)) := (sq.app (r.obj X) ≪≫
    l'.mapIso (bc.app X ≪≫ r'.mapIso e ≪≫ i.app Y)).symm
  let ψ := l'.preimage (t.hom ≫ U.map (adj.counit.app X) ≫ e.hom)
  have hn := bc.hom.naturality (adj.counit.app X)
  have : IsSplitEpi (r.map (adj.counit.app X)) :=
    ⟨⟨⟨_, adj.right_triangle_components X⟩⟩⟩
  have : IsSplitEpi (r'.map (U.map (adj.counit.app X))) := by
    rw [show r'.map (U.map (adj.counit.app X)) = bc.inv.app _ ≫ v.map (r.map (adj.counit.app X)) ≫
        bc.hom.app X from (bc.app _).eq_inv_comp.2 hn.symm]
    infer_instance
  have hK : IsSplitEpi (K.map ψ) := by
    simp only [K, ψ, Functor.comp_map, Functor.map_preimage, Functor.map_comp]
    infer_instance
  obtain ⟨⟨σ, hσ⟩⟩ := hK
  have h₁ : K.preimage σ ≫ ψ = 𝟙 Y :=
    K.map_injective (by rw [K.map_comp, K.map_preimage, hσ, K.map_id])
  have : IsIso ψ := ⟨K.preimage σ, (hY _ _).trans h₁, h₁⟩
  have hm : U.map (adj.counit.app X) = t.inv ≫ l'.map ψ ≫ e.inv := by simp [ψ]
  rw [hm]
  infer_instance

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z D : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {g : (SheafClasses Z)ˣ}
  (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
  (hL : IsGeneratingLineBundle Z L) (hg : Units.val g = sheafClass L)
  (hD : IsPerfectArtinStack D)
  {G : underlyingQCat (qcohMonoidal hq (Prestack.prod Z D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
  (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq (Prestack.prod Z D)) (isSymMonFunctor_pullback hq
        (Prestack.prod.snd Z D))) G)

include hq hη hL hg hD in
/-- **The part of weight zero is a retract.** -/
theorem exists_retraction_counit_prodSnd (hG : SSet.PreservesSmallColimits.{u} G.hom)
    (X : hoFunctor.obj (QCoh (Prestack.prod Z D) : SSet.{u + 1})) :
    ∃ ρ, adj.homotopyCategoryAdjunction.counit.app X ≫ ρ = 𝟙 _ := by
  classical
  let CY := qcohMonoidal hq (Prestack.prod Z D)
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct CY
  choose M hM using fun d : ℤ =>
    exists_sheafClass_eq (pullbackClass (Prestack.prod.fst Z D) (Units.val (g ^ d)))
  have hM0 : sheafClass (M 0) = 1 := by rw [hM, zpow_zero, Units.val_one, map_one]
  let r : ℤ → ((QCoh (Prestack.prod Z D) : SSet.{u + 1}) ⟶ (QCoh D : SSet.{u + 1})) := fun d =>
    (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (M d)) ≫ T) ≫ G.hom
  have : Quasicategory (QCoh D : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq D)).property
  have : Quasicategory (QCoh (Prestack.prod Z D) : SSet.{u + 1}) :=
    (underlyingQCat CY).property
  have : (Functor.pi' fun d => (hoFunctor.map (r d)).toFunctor).IsEquivalence :=
    isEquivalence_pi'_of_isEquivalence_pi_lift
      (isEquivalence_pi_lift_twistedPushforward hq hη hL hg hD adj hG hT M hM)
  let C₀ := hoFunctor.obj (QCoh D : SSet.{u + 1})
  let _ : Preadditive C₀ := hoPreadditive (isStableCategory_qcoh D)
  let R := (hoFunctor.map G.hom).toFunctor
  let A := adj.homotopyCategoryAdjunction
  obtain ⟨θ⟩ : Nonempty (R ≅ (hoFunctor.map (r 0)).toFunctor) := by
    have h := ((areNaturallyEquivalent_tensor_of_eq_one hq hM0 hT).comp_right G.hom).symm
    rw [Category.id_comp] at h
    exact h.nonempty_iso_hoFunctor
  let Y := (hoFunctor.map (underlyingPullback (Prestack.prod.snd Z D))).toFunctor.obj (R.obj X)
  let f : ∀ d : ℤ, (hoFunctor.map (r d)).toFunctor.obj X ⟶ (hoFunctor.map (r d)).toFunctor.obj Y :=
    fun d => if h : d = 0 then h ▸ (θ.inv.app X ≫ A.unit.app (R.obj X) ≫ θ.hom.app Y) else
      (0 : (hoFunctor.map (r d)).toFunctor.obj X ⟶ _)
  let ρ := (Functor.pi' fun d => (hoFunctor.map (r d)).toFunctor).preimage f
  refine ⟨ρ, (A.homEquiv _ _).injective ?_⟩
  have hρ : (hoFunctor.map (r 0)).toFunctor.map ρ =
      θ.inv.app X ≫ A.unit.app (R.obj X) ≫ θ.hom.app Y :=
    (congrFun ((Functor.pi' fun d => (hoFunctor.map (r d)).toFunctor).map_preimage f) 0).trans
      (dif_pos rfl)
  have hR : R.map ρ = A.unit.app (R.obj X) :=
    (cancel_mono (θ.hom.app Y)).1 ((θ.hom.naturality ρ).trans
      ((congrArg (θ.hom.app X ≫ ·) hρ).trans (Iso.hom_inv_id_app_assoc _ _ _)))
  rw [A.homEquiv_unit, A.homEquiv_unit]
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id,
      ← Category.assoc,
    A.right_triangle_components, Category.id_comp]
  exact hR

include hq hη adj in
/-- **The counit is invertible over a point where the sheaf is trivial.** -/
theorem isIso_map_counit_at_point {π : Prestack.point k ⟶ Z}
    (hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π) (σ : Prestack.point k ⟶ D)
    {M : (QCoh (Prestack.prod Z D) : SSet.{u + 1}) _⦋0⦌}
    (hM : pullbackClass (Prestack.prod.map (𝟙 Z) σ) (sheafClass M) = 1) :
    IsIso ((hoFunctor.map (underlyingPullback
        (σ ≫ Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)))).toFunctor.map
      (adj.homotopyCategoryAdjunction.counit.app (hoObj M))) := by
  have hZ := isPerfectArtinStack_classifyingStack hη
  have := Comod.splitMonoCategory_monoidAlgebra k ℤ
  obtain ⟨hfull, hfaith⟩ :=
    fullyFaithful_underlyingPullback_prodSnd_point (faithful_pullback_trivialTorsor hη hπ)
  obtain ⟨G', adj', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hZ (Prestack.point k)
  have := (underlyingQCat (qcohMonoidal hq (Prestack.point k))).property
  have := (underlyingQCat (qcohMonoidal hq D)).property
  have := (underlyingQCat (qcohMonoidal hq (Prestack.prod Z D))).property
  have := (underlyingQCat (qcohMonoidal hq (Prestack.prod Z (Prestack.point k)))).property
  obtain ⟨θ⟩ := (areNaturallyEquivalent_pullback_prodSnd hq hZ σ adj adj').nonempty_iso_hoFunctor
  let P := (hoFunctor.map (underlyingPullback (Prestack.prod.snd Z D))).toFunctor
  let U := (hoFunctor.map (underlyingPullback (Prestack.prod.map (𝟙 Z) σ))).toFunctor
  let P' := (hoFunctor.map (underlyingPullback (Prestack.prod.snd Z (Prestack.point k)))).toFunctor
  let v := (hoFunctor.map (underlyingPullback σ)).toFunctor
  let R := (hoFunctor.map G.hom).toFunctor
  let R' := (hoFunctor.map G'.hom).toFunctor
  let a : P ⊣ R := adj.homotopyCategoryAdjunction
  let a' : P' ⊣ R' := adj'.homotopyCategoryAdjunction
  let sq : P ⋙ U ≅ v ⋙ P' := eqToIso (by
    change (hoFunctor.map (underlyingPullback (Prestack.prod.snd Z D)) ≫
      hoFunctor.map (underlyingPullback (Prestack.prod.map (𝟙 Z) σ))).toFunctor =
        (hoFunctor.map (underlyingPullback σ) ≫
          hoFunctor.map (underlyingPullback (Prestack.prod.snd Z (Prestack.point k)))).toFunctor
    rw [← hoFunctor.map_comp, ← hoFunctor.map_comp, ← underlyingPullback_comp,
      ← underlyingPullback_comp, Prestack.prod.map_snd])
  let bc : R ⋙ v ≅ U ⋙ R' :=
    (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp G.hom _))).symm ≪≫ θ ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ G'.hom))
  rw [pullbackClass_sheafClass, ← sheafClass_structureSheaf, sheafClass_eq_iff] at hM
  obtain ⟨i⟩ := hM
  let i' : U.obj (hoObj M) ≅ P'.obj (hoObj (structureSheaf (Prestack.point k))) :=
    i ≪≫ eqToIso (congrArg hoObj
      (underlyingPullback_structureSheaf (Prestack.prod.snd Z (Prestack.point k))).symm)
  have : P'.Full := hfull
  have : P'.Faithful := hfaith
  have hU : IsIso (U.map (a.counit.app (hoObj M))) :=
    isIso_map_counit_of_square a a' sq bc i' (comp_comm_structureSheaf _)
  let j := Prestack.prod.lift (toPoint (Prestack.point k) ≫ π) (𝟙 (Prestack.point k))
  have hj : σ ≫ Prestack.prod.lift (toPoint D ≫ π) (𝟙 D) =
      j ≫ Prestack.prod.map (𝟙 Z) σ :=
    Prestack.prod.hom_ext
      (by rw [Category.assoc, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst,
        Category.comp_id, Prestack.prod.lift_fst, ← Category.assoc,
        toPoint_ext (σ ≫ toPoint D) (toPoint (Prestack.point k))])
      (by rw [Category.assoc, Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_snd,
        Category.comp_id, ← Category.assoc, Prestack.prod.lift_snd, Category.id_comp])
  rw [hj, underlyingPullback_comp, hoFunctor.map_comp]
  exact @Functor.map_isIso _ _ _ _ _ _ (hoFunctor.map (underlyingPullback j)).toFunctor _ hU

omit [Quasicategory (DGAlgebra k)] in
include hη in
/-- **Restriction along the section of the trivial torsor detects isomorphisms.** -/
theorem reflectsIsomorphisms_pullback_section {π : Prestack.point k ⟶ Z}
    (hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π) :
    (hoFunctor.map (underlyingPullback
      (Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)))).toFunctor.ReflectsIsomorphisms := by
  let s : D ⟶ Prestack.prod Z D := Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)
  let E := (hoFunctor.map (underlyingPullback s)).toFunctor
  let τ : Prestack.prod D (Prestack.point k) ⟶ D := Prestack.prod.fst D (Prestack.point k)
  let sw : Prestack.prod Z D ⟶ Prestack.prod D Z :=
    Prestack.prod.lift (Prestack.prod.snd Z D) (Prestack.prod.fst Z D)
  let sw' : Prestack.prod D Z ⟶ Prestack.prod Z D :=
    Prestack.prod.lift (Prestack.prod.snd D Z) (Prestack.prod.fst D Z)
  refine ⟨fun {A B} f hf => ?_⟩
  have hsw : (hoFunctor.map (underlyingPullback sw')).toFunctor.IsEquivalence := by
    have : IsIso (underlyingPullback sw') := ⟨underlyingPullback sw,
      by rw [← underlyingPullback_comp, ← underlyingPullback_id]; congr 1
         exact Prestack.prod.hom_ext
           (by simp only [sw, sw', Category.assoc, Prestack.prod.lift_fst,
             Prestack.prod.lift_snd, Category.id_comp])
           (by simp only [sw, sw', Category.assoc, Prestack.prod.lift_fst,
             Prestack.prod.lift_snd, Category.id_comp]),
      by rw [← underlyingPullback_comp, ← underlyingPullback_id]; congr 1
         exact Prestack.prod.hom_ext
           (by simp only [sw, sw', Category.assoc, Prestack.prod.lift_fst,
             Prestack.prod.lift_snd, Category.id_comp])
           (by simp only [sw, sw', Category.assoc, Prestack.prod.lift_fst,
             Prestack.prod.lift_snd, Category.id_comp])⟩
    exact (Cat.equivOfIso (hoFunctor.mapIso (asIso (underlyingPullback sw')))).isEquivalence_functor
  have := reflectsIsomorphisms_pullback_prodMap_trivialTorsor hη hπ D
  have hmap : τ ≫ s = Prestack.prod.map (𝟙 D) π ≫ sw' := by
    refine Prestack.prod.hom_ext ?_ ?_
    · simp only [τ, s, sw', Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_snd]
      rw [← Category.assoc, toPoint_ext (Prestack.prod.fst D (Prestack.point k) ≫ toPoint D)
        (Prestack.prod.snd D (Prestack.point k))]
    · simp only [τ, s, sw', Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_fst,
        Category.comp_id]
  have h : IsIso ((hoFunctor.map (underlyingPullback τ)).toFunctor.map (E.map f)) :=
    @Functor.map_isIso _ _ _ _ _ _ (hoFunctor.map (underlyingPullback τ)).toFunctor _ hf
  change IsIso ((hoFunctor.map (underlyingPullback s) ≫
    hoFunctor.map (underlyingPullback τ)).toFunctor.map f) at h
  rw [← hoFunctor.map_comp, ← underlyingPullback_comp, hmap, underlyingPullback_comp,
    hoFunctor.map_comp] at h
  have h₁ : IsIso ((hoFunctor.map (underlyingPullback sw')).toFunctor.map f) :=
    @isIso_of_reflects_iso _ _ _ _ _ _ _
      (hoFunctor.map (underlyingPullback (Prestack.prod.map (𝟙 D) π))).toFunctor h _
  exact isIso_of_reflects_iso f (hoFunctor.map (underlyingPullback sw')).toFunctor

omit [Quasicategory (DGAlgebra k)] in
/-- A sheaf isomorphic to a pullback has its class. -/
theorem sheafClass_eq_pullbackClass_of_iso {X Y : Prestack k} (f : X ⟶ Y)
    {M : (QCoh X : SSet.{u + 1}) _⦋0⦌} {N : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj M ≅ (hoFunctor.map (underlyingPullback f)).toFunctor.obj (hoObj N)) :
    sheafClass M = pullbackClass f (sheafClass N) :=
  (sheafClass_eq_iff.2 ⟨i⟩).trans (pullbackClass_sheafClass f N).symm

variable [IsAlgClosed k] {κ : Type w} {y : κ → (dgPoints D : SSet.{u + 1}) _⦋0⦌}

omit [Quasicategory (DGAlgebra k)] in
/-- **A retract of a trivial line bundle that is everything at the points is everything.** -/
theorem isIso_of_retract_sheafClass_eq_one (hy : ∀ i, IsAffineOpenPoint D (y i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) D.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i))) {N : (QCoh D : SSet.{u + 1}) _⦋0⦌}
    (hN : sheafClass N = 1) {A B : hoFunctor.obj (QCoh D : SSet.{u + 1})} (hB : B = hoObj N)
    (f : A ⟶ B) (r : B ⟶ A) (hfr : f ≫ r = 𝟙 A)
    (hf : ∀ σ : Prestack.point k ⟶ D,
      IsIso ((hoFunctor.map (underlyingPullback σ)).toFunctor.map f)) : IsIso f := by
  subst hB
  let hY := isSymmetricMonoidal_qcoh D
  let LC := underlyingToColours (qcohTensorCategory D hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  have hNl : Nonempty (PerfectStacks.homotopyClass hY N ≅ 𝟙_ _) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hN
  obtain ⟨eN⟩ := hNl
  have hir : LC.map f ≫ LC.map r = 𝟙 _ :=
    (LC.map_comp f r).symm.trans ((congrArg LC.map hfr).trans (LC.map_id A))
  have : IsIso (LC.map f) := by
    refine isIso_of_retract_of_forall_point hY hy hcov hft
      (M := PerfectStacks.homotopyClass hY N) (N := 𝟙_ _) (ρ_ _ ≪≫ eN) (fun z _ => ?_) hir
      fun z S hS hz => ?_
    · exact ⟨Functor.Monoidal.εIso (evaluationColours hY z) ≪≫
        (evaluationColours hY z).mapIso eN.symm⟩
    obtain ⟨σ, x, hx, -, hσx⟩ := hz.exists_point hS
    have h' : IsIso ((hoFunctor.map (Prestack.pointValue hS)).toFunctor.map f) := by
      rw [← underlyingPullback_comp_pointValue σ hx hσx hS, hoFunctor.map_comp]
      exact @Functor.map_isIso _ _ _ _ _ _ (hoFunctor.map (Prestack.pointValue hx)).toFunctor _
        (hf σ)
    exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight LC.asEquivalence.unitIso
      (hoFunctor.map (Prestack.pointValue hS)).toFunctor) f).1 h'
  exact isIso_of_fully_faithful LC f

include hq hη hL hg hD in
/-- **A line bundle trivial along the section and on `pt/𝔾ₘ` over every point is trivial.** -/
theorem sheafClass_eq_one_of_forall_point (hy : ∀ i, IsAffineOpenPoint D (y i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) D.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i))) {π : Prestack.point k ⟶ Z}
    (hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π)
    {c : SheafClasses (Prestack.prod Z D)}
    (hs : pullbackClass (Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)) c = 1)
    (hpt : ∀ σ : Prestack.point k ⟶ D, pullbackClass (Prestack.prod.map (𝟙 Z) σ) c = 1) : c = 1 :=
    by
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨G, adj, hG⟩ := exists_cocontinuous_pushforward_prodSnd hq
    (isPerfectArtinStack_classifyingStack hη) D
  let Y := Prestack.prod Z D
  let s : D ⟶ Y := Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)
  let P := (hoFunctor.map (underlyingPullback (Prestack.prod.snd Z D))).toFunctor
  let R := (hoFunctor.map G.hom).toFunctor
  let a : P ⊣ R := adj.homotopyCategoryAdjunction
  let E := (hoFunctor.map (underlyingPullback s)).toFunctor
  let ε : P.obj (R.obj (hoObj M)) ⟶ hoObj M := a.counit.app (hoObj M)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ε ≫ ρ = 𝟙 _ :=
    exists_retraction_counit_prodSnd hq hη hL hg hD adj hG (hoObj M)
  let N := (underlyingPullback s).app (op ⦋0⦌) M
  have hN : sheafClass N = 1 := (pullbackClass_sheafClass _ _).symm.trans hs
  have : IsIso (E.map ε) := by
    have hB : E.obj (hoObj M) = hoObj N := rfl
    have hfr : E.map ε ≫ E.map ρ = 𝟙 _ := by rw [← E.map_comp, hρ, E.map_id]
    refine isIso_of_retract_sheafClass_eq_one hy hcov hft hN hB (E.map ε) (E.map ρ) hfr
      fun σ => ?_
    have h := isIso_map_counit_at_point hq hη adj hπ σ (hpt σ)
    rw [underlyingPullback_comp, hoFunctor.map_comp] at h
    exact h
  have : E.ReflectsIsomorphisms := reflectsIsomorphisms_pullback_section hη hπ
  have : IsIso ε := isIso_of_reflects_iso ε E
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : (QCoh D : SSet.{u + 1}) _⦋0⦌, hoObj N₀ = R.obj (hoObj M) :=
    Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj (QCoh D : SSet.{u + 1})) _
  let i : hoObj M ≅ P.obj (hoObj N₀) := (asIso ε).symm ≪≫ P.mapIso (eqToIso hN₀.symm)
  have hc := sheafClass_eq_pullbackClass_of_iso (Prestack.prod.snd Z D) i
  rw [hc, pullbackClass_pullbackClass, Prestack.prod.lift_snd, pullbackClass_sheafClass,
    underlyingPullback_id] at hs
  rw [hc, show sheafClass N₀ = 1 from hs, map_one]

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
