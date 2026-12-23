import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.PartPaths

/-!
# Paths of points from arrows of objects

Let a category be cofibred in groupoids over operations and algebras and let its chains give the
points over animated algebras.  A prestack in groupoids whose points have arrows of objects over a
map of operations, functorially, has paths of points over this map.

## Main definitions and results

* `MainEquivalence.PointArrows`: functorial arrows of objects over a map of operations.
* `MainEquivalence.PointArrows.path`: the paths.
* `MainEquivalence.PointArrows.ι₀_path`, `MainEquivalence.PointArrows.ι₁_path`: their ends.
* `MainEquivalence.PointArrows.partPath`: the paths as paths over a map of parts.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamPoints deRhamMap)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {ρ σ : Operation π} {o : ρ ⟶ σ} {Z : ClassicalPrestack k}

variable (p o Z) in
/-- Arrows of objects over a map of operations, for the points of a prestack. -/
@[ext]
structure PointArrows where
  /-- The two ends and the arrows between them. -/
  toFunctor : Fin 2 × Z.obj ⥤ C
  comp_fst : toFunctor ⋙ p ⋙ CategoryTheory.Prod.fst _ _ =
    CategoryTheory.Prod.fst _ _ ⋙ ComposableArrows.mk₁ o
  comp_snd : toFunctor ⋙ p ⋙ CategoryTheory.Prod.snd _ _ = CategoryTheory.Prod.snd _ _ ⋙ Z.p

namespace PointArrows

variable (S : PointArrows p o Z) {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))

/-- The objects at one end. -/
abbrev endAt (i : Fin 2) : Z.obj ⥤ C :=
  CategoryTheory.Prod.sectR i Z.obj ⋙ S.toFunctor

/-- The chains of objects of the arrows. -/
def chains : Z.points ⊗ (Δ[1] : SSet.{u + 1}) ⟶ nerve C where
  app n := ↾fun x => (SimplexCategory.toCat.map (stdSimplex.objEquiv x.2)).toFunctor.prod'
    (x.1 : ComposableArrows Z.obj n.unop.len) ⋙ S.toFunctor

theorem chains_fst : S.chains ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) =
    snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk o).edge := by
  ext n ⟨s, t⟩
  exact (Functor.assoc _ _ _).trans (congrArg
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' s ⋙ ·) S.comp_fst)

theorem chains_snd : S.chains ≫ nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) =
    fst _ _ ≫ Z.pointsProjection := by
  ext n ⟨s, t⟩
  exact (Functor.assoc _ _ _).trans (congrArg
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' s ⋙ ·) S.comp_snd)

theorem ι₀_chains : ι₀ ≫ S.chains = nerveMap (S.endAt 0) := by
  ext n s
  exact congrArg (· ⋙ S.toFunctor) (Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    (Prod.ext (Subsingleton.elim _ _) rfl))

theorem ι₁_chains : ι₁ ≫ S.chains = nerveMap (S.endAt 1) := by
  ext n s
  exact congrArg (· ⋙ S.toFunctor) (Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    (Prod.ext (Subsingleton.elim _ _) rfl))

/-- The chains over the points of the de Rham prestack. -/
def dgChains : (Prestack.dgPoints Z.deRham : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ nerve C :=
  ((Prestack.dgPoints Z.deRham).ι ≫ fst _ _ ≫ deRhamPoints Z) ▷ _ ≫ S.chains

/-- They lie over the map of operations and the reduced quotients of the algebras. -/
theorem dgChains_w : S.dgChains ≫ lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)) =
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk o).edge)
      (fst _ _ ≫ (Prestack.dgPoints Z.deRham).ι ≫ fst _ _ ≫ Prestack.proj _) ≫
        nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, dgChains, Category.assoc, chains_fst, whiskerRight_snd_assoc,
      Category.assoc, whiskerLeft_fst, lift_fst]
  · rw [Category.assoc, lift_snd, dgChains, Category.assoc, chains_snd, whiskerRight_fst_assoc,
      Category.assoc (lift _ _), whiskerLeft_snd, lift_snd_assoc]
    simp only [Category.assoc]
    exact congrArg (fun t => fst _ _ ≫ (Prestack.dgPoints Z.deRham).ι ≫ fst _ _ ≫ t)
      (isPullback_fibreProduct Z.pointsProjection (animatedAlgebras.reducedPiZero k)).w

/-- **The paths of points.** -/
def path : (Prestack.dgPoints Z.deRham : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
    pullback a (toAnimated k) :=
  pullback.lift (hc.lift S.dgChains _ S.dgChains_w) (fst _ _ ≫ Prestack.dgPoints.algebra Z.deRham)
    (by
      have h := congrArg (· ≫ snd _ _) (hc.lift_snd _ _ S.dgChains_w)
      simp only [Category.assoc, lift_snd] at h
      rw [h, Category.assoc]
      exact congrArg (fst _ _ ≫ ·) (Prestack.isPullback_dgPoints Z.deRham).w)

theorem path_chains : S.path hc ≫ pullback.fst a _ ≫ c = S.dgChains :=
  (pullback.lift_fst_assoc _ _ _ _).trans (hc.lift_fst _ _ _)

theorem path_toOperation : S.path hc ≫ pullback.fst a _ ≫ ω =
    snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk o).edge := by
  have h := congrArg (· ≫ fst _ _) (hc.lift_snd _ _ S.dgChains_w)
  simp only [Category.assoc, lift_fst] at h
  exact (pullback.lift_fst_assoc _ _ _ _).trans h

theorem path_base : S.path hc ≫ pullback.snd a _ = fst _ _ ≫ Prestack.dgPoints.algebra Z.deRham :=
  pullback.lift_snd _ _ _

include hc in
/-- Maps to the dg points with the same chains, operations and algebras agree. -/
theorem dgPoints_hom_ext {K : SSet.{u + 1}} {g g' : K ⟶ pullback a (toAnimated k)}
    (h₁ : g ≫ pullback.fst _ _ ≫ c = g' ≫ pullback.fst _ _ ≫ c)
    (h₂ : g ≫ pullback.fst _ _ ≫ ω = g' ≫ pullback.fst _ _ ≫ ω)
    (h₃ : g ≫ pullback.snd _ _ = g' ≫ pullback.snd _ _) : g = g' := by
  refine pullback.hom_ext (points_hom_ext hc ?_ ?_ ?_) h₃
  · rwa [Category.assoc, Category.assoc]
  · rwa [Category.assoc, Category.assoc]
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h₃]

/-- Arrows with the same ends and components agree. -/
theorem ext_of_components {S' : PointArrows p o Z} (h₀ : S.endAt 0 = S'.endAt 0)
    (h₁ : S.endAt 1 = S'.endAt 1)
    (h : ∀ z, S.toFunctor.map (Prod.mkHom (homOfLE (Fin.zero_le 1)) (𝟙 z)) ≍
      S'.toFunctor.map (Prod.mkHom (homOfLE (Fin.zero_le 1)) (𝟙 z))) : S = S' := by
  have key : ∀ {X Y V X' Y' V' : C} {f : X ⟶ Y} {g : Y ⟶ V} {f' : X' ⟶ Y'} {g' : Y' ⟶ V'},
      X = X' → Y = Y' → V = V' → f ≍ f' → g ≍ g' → f ≫ g ≍ f' ≫ g' := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl h h'
    obtain rfl := eq_of_heq h
    obtain rfl := eq_of_heq h'
    rfl
  have hobj : ∀ i z, S.toFunctor.obj (i, z) = S'.toFunctor.obj (i, z) := fun i z => by
    fin_cases i
    exacts [Functor.congr_obj h₀ z, Functor.congr_obj h₁ z]
  have hmap : ∀ i {z z' : Z.obj} (m : z ⟶ z'), S.toFunctor.map (Prod.mkHom (𝟙 i) m) ≍
      S'.toFunctor.map (Prod.mkHom (𝟙 i) m) := fun i z z' m => by
    fin_cases i
    exacts [Functor.hcongr_hom h₀ m, Functor.hcongr_hom h₁ m]
  refine PointArrows.ext (Functor.hext (fun x => hobj x.1 x.2) ?_)
  rintro ⟨i, z⟩ ⟨j, z'⟩ ⟨m, m'⟩
  obtain rfl | ⟨rfl, rfl⟩ :=
    (by decide : ∀ i j : Fin 2, i ≤ j → i = j ∨ i = 0 ∧ j = 1) i j (leOfHom m)
  · obtain rfl : m = 𝟙 i := Subsingleton.elim _ _
    exact hmap i m'
  · have e : ((m, m') : ((0 : Fin 2), z) ⟶ ((1 : Fin 2), z')) =
        Prod.mkHom (homOfLE (Fin.zero_le 1)) (𝟙 z) ≫ Prod.mkHom (𝟙 (1 : Fin 2)) m' :=
      Prod.ext (Subsingleton.elim _ _) (Category.id_comp m').symm
    rw [e, Functor.map_comp, Functor.map_comp]
    exact key (hobj 0 z) (hobj 1 z) (hobj 1 z') (h z) (hmap 1 m')

section Transformation

variable {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {A : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
  {B : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac σ).toBasedCategory}
  (α : A.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶ B.toFunctor ⋙ Functor.Fiber.fiberInclusion)
  (h₁ : ∀ z, (p.map (α.app z)).1 = eqToHom (A.obj z).2 ≫ o ≫ eqToHom (B.obj z).2.symm)
  (h₂ : ∀ z, ∃ e, (p.map (α.app z)).2 = eqToHom e)

/-- **The arrows of a transformation** over a map of operations. -/
def ofTransformation : PointArrows p o Z where
  toFunctor := transformationFunctor α
  comp_fst := by
    refine CategoryTheory.Functor.ext (fun ⟨b, a⟩ => ?_) ?_
    · fin_cases b
      · exact (A.obj a).2
      · exact (B.obj a).2
    · rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨g, φ⟩
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      have aux : ∀ {x r y : Operation π} (h : x = y) (h₁ : x = r) (h₂ : r = y),
          eqToHom h = eqToHom h₁ ≫ 𝟙 r ≫ eqToHom h₂ := by
        rintro _ _ _ h rfl rfl
        simp
      have hA := fiber_map_fst p (A.map φ)
      have hB := fiber_map_fst p (B.map φ)
      fin_cases b <;> fin_cases b'
      · change (p.map (𝟙 _ ≫ (A.map φ).1)).1 = _ ≫ 𝟙 ρ ≫ _
        refine ((congrArg (fun m => (p.map m).1) (Category.id_comp (A.map φ).1)).trans hA).trans ?_
        exact aux _ _ _
      · change (p.map (α.app a ≫ (B.map φ).1)).1 = _ ≫ o ≫ _
        refine ((congrArg Prod.fst (p.map_comp (α.app a) _)).trans
          (congrArg₂ (· ≫ ·) (h₁ a) hB)).trans ?_
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
      · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
      · change (p.map (𝟙 _ ≫ (B.map φ).1)).1 = _ ≫ 𝟙 σ ≫ _
        refine ((congrArg (fun m => (p.map m).1) (Category.id_comp (B.map φ).1)).trans hB).trans ?_
        exact aux _ _ _
  comp_snd := by
    refine CategoryTheory.Functor.ext (fun ⟨b, a⟩ => ?_) ?_
    · fin_cases b
      · exact A.w_obj a
      · exact B.w_obj a
    · rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨g, φ⟩
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      have hA : (p.map (A.map φ).1).2 = eqToHom (A.w_obj a) ≫ Z.p.map φ ≫
          eqToHom (A.w_obj a').symm := Functor.congr_hom A.w φ
      have hB : (p.map (B.map φ).1).2 = eqToHom (B.w_obj a) ≫ Z.p.map φ ≫
          eqToHom (B.w_obj a').symm := Functor.congr_hom B.w φ
      obtain ⟨e, he⟩ := h₂ a
      fin_cases b <;> fin_cases b'
      · exact (congrArg (fun m => (p.map m).2) (Category.id_comp (A.map φ).1)).trans hA
      · refine (congrArg Prod.snd (p.map_comp (α.app a) (B.map φ).1)).trans ?_
        refine (congrArg₂ (· ≫ ·) he hB).trans ?_
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))
      · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
      · exact (congrArg (fun m => (p.map m).2) (Category.id_comp (B.map φ).1)).trans hB

theorem ofTransformation_endAt_zero : A.toFunctor ⋙ Functor.Fiber.fiberInclusion =
    (ofTransformation α h₁ h₂).endAt 0 :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _).symm

theorem ofTransformation_endAt_one : B.toFunctor ⋙ Functor.Fiber.fiberInclusion =
    (ofTransformation α h₁ h₂).endAt 1 :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _).symm

end Transformation

section Ends

variable (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hW : SSet.leftFibrations (lift ω a))

/-- The points under the image of a dg point. -/
theorem dgPointsMap_ι_fst {Y Y' : Prestack k} (m : Y ⟶ Y') {K : SSet.{u + 1}} (g : Y'.points ⟶ K) :
    Prestack.dgPointsMap m ≫ (Prestack.dgPoints Y').ι ≫ fst _ _ ≫ g =
      (Prestack.dgPoints Y).ι ≫ fst _ _ ≫ Prestack.Hom.points m ≫ g := by
  rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst_assoc]

/-- The chains of the points over one operation. -/
theorem fibreSpaceIso_hom_chains (ρ : Operation π) :
    (fibreSpaceIso hlift hfac hc hW ρ).hom ≫ pullback.snd _ _ ≫ pullback.fst a _ ≫ c =
      (Prestack.dgPoints _).ι ≫ fst _ _ ≫ fibreChains hlift hfac ρ := by
  have h := congrArg (Prestack.dgPointsMap (operationFibreIso hlift hfac hc hW ρ).hom ≫ · ≫
    pullback.snd _ _ ≫ c) (operationDGPointsIso_hom_forget hW ρ)
  rw [← operationFibreIso_hom_chains hlift hfac hc hW ρ]
  refine Eq.trans ?_ (h.trans ?_)
  · rw [Category.assoc, operationDGPointsForget_snd_assoc, fibreSpaceIso, Category.assoc]
  · exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (dgPointsMap_ι_fst _ _)

variable {A : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
  {B : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac σ).toBasedCategory}

/-- The points over an operation with given chains. -/
theorem eq_of_chains {τ : Operation π} (D : Z.toBasedCategory ⥤ᵇ
      (operationFibre p hlift hfac τ).toBasedCategory) {F : Z.obj ⥤ C}
    (hF : D.toFunctor ⋙ Functor.Fiber.fiberInclusion = F)
    {g : (Prestack.dgPoints Z.deRham : SSet.{u + 1}) ⟶ pullback a (toAnimated k)}
    (h₁ : g ≫ pullback.fst a _ ≫ c =
      (Prestack.dgPoints Z.deRham).ι ≫ fst _ _ ≫ deRhamPoints Z ≫ nerveMap F)
    (h₂ : g ≫ pullback.fst a _ ≫ ω = SSet.const (nerveEquiv.symm τ))
    (h₃ : g ≫ pullback.snd a _ = Prestack.dgPoints.algebra Z.deRham) :
    g = Prestack.dgPointsMap (deRhamMap D) ≫ (fibreSpaceIso hlift hfac hc hW τ).hom ≫
      pullback.snd _ _ := by
  subst hF
  refine dgPoints_hom_ext hc ?_ ?_ ?_
  · rw [h₁, Category.assoc, Category.assoc, fibreSpaceIso_hom_chains]
    exact (dgPointsMap_ι_fst (deRhamMap D) (fibreChains hlift hfac τ)).symm
  · rw [h₂, Category.assoc, Category.assoc, ← pullback.condition]
    exact (SSet.comp_const (Prestack.dgPointsMap (deRhamMap D) ≫
      (fibreSpaceIso hlift hfac hc hW τ).hom ≫ pullback.fst _ _) _).symm
  · rw [h₃, Category.assoc, Category.assoc]
    exact ((congrArg (_ ≫ ·) (fibreSpaceIso_hom_base hlift hfac hc hW τ)).trans
      (Prestack.dgPointsMap_algebra _)).symm

/-- The start of the paths. -/
theorem ι₀_path (hA : A.toFunctor ⋙ Functor.Fiber.fiberInclusion = S.endAt 0) :
    ι₀ ≫ S.path hc = Prestack.dgPointsMap (deRhamMap A) ≫
      (fibreSpaceIso hlift hfac hc hW ρ).hom ≫ pullback.snd _ _ := by
  refine eq_of_chains hc hlift hfac hW A hA ?_ ?_ ?_
  · rw [Category.assoc, path_chains, dgChains, ι₀_comp_assoc, ι₀_chains]
    exact Category.assoc _ _ _
  · rw [Category.assoc, path_toOperation, ι₀_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_zero,
      (nerve.edgeMk o).src_eq]
  · rw [Category.assoc, path_base, ι₀_fst_assoc]

/-- The end of the paths. -/
theorem ι₁_path (hB : B.toFunctor ⋙ Functor.Fiber.fiberInclusion = S.endAt 1) :
    ι₁ ≫ S.path hc = Prestack.dgPointsMap (deRhamMap B) ≫
      (fibreSpaceIso hlift hfac hc hW σ).hom ≫ pullback.snd _ _ := by
  refine eq_of_chains hc hlift hfac hW B hB ?_ ?_ ?_
  · rw [Category.assoc, path_chains, dgChains, ι₁_comp_assoc, ι₁_chains]
    exact Category.assoc _ _ _
  · rw [Category.assoc, path_toOperation, ι₁_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_one,
      (nerve.edgeMk o).tgt_eq]
  · rw [Category.assoc, path_base, ι₁_fst_assoc]

variable {n : ℕ} {τ : ComposableArrows O n} {x y : SubOperation π τ} {f : x ⟶ y}
  {S : PointArrows p ((SubOperation.toOperation τ).map f) Z}
  {A : Z.toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac ((SubOperation.toOperation τ).obj x)).toBasedCategory}
  {B : Z.toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac ((SubOperation.toOperation τ).obj y)).toBasedCategory}

/-- **The paths over a map of parts.** -/
def partPath (hA : A.toFunctor ⋙ Functor.Fiber.fiberInclusion = S.endAt 0)
    (hB : B.toFunctor ⋙ Functor.Fiber.fiberInclusion = S.endAt 1) :
    SatakeTheory.PartPath (ω := pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (Prestack.dgPoints.algebra Z.deRham) f
      (Prestack.dgPointsMap (deRhamMap A) ≫ (fibreSpaceIso hlift hfac hc hW _).hom) where
  target := Prestack.dgPointsMap (deRhamMap B) ≫ (fibreSpaceIso hlift hfac hc hW _).hom
  path := S.path hc
  path_toOperation := (S.path_toOperation hc).trans
    (congrArg (snd _ _ ≫ ·) (partEdge_toOperation f).symm)
  path_base := S.path_base hc
  ι₀_path := (S.ι₀_path hc hlift hfac hW hA).trans (Category.assoc _ _ _).symm
  ι₁_path := (S.ι₁_path hc hlift hfac hW hB).trans (Category.assoc _ _ _).symm

variable (f)

variable (o) in
/-- The arrows to the images along a map of operations. -/
def transportArrows : PointArrows p o (operationFibre p hlift hfac ρ) :=
  ofTransformation (A := BasedFunctor.id _) (B := operationTransport p hlift hfac o)
    (transportTransformation p hlift hfac o)
    (fun z => congrArg Prod.fst (map_transportHom p hlift o z))
    fun z => ⟨transportObj_snd p hlift o z, congrArg Prod.snd (map_transportHom p hlift o z)⟩

/-- **The transport given by images of objects.** -/
def imageTransport :
    PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) f where
  target := (fibreSpaceIso hlift hfac hc hW _).inv ≫ Prestack.dgPointsMap (deRhamMap
    (operationTransport p hlift hfac ((SubOperation.toOperation τ).map f))) ≫
      (fibreSpaceIso hlift hfac hc hW _).hom
  path := (fibreSpaceIso hlift hfac hc hW _).inv ▷ _ ≫
    (transportArrows ((SubOperation.toOperation τ).map f) hlift hfac).path hc
  path_toOperation := by
    rw [Category.assoc, path_toOperation, whiskerRight_snd_assoc, partEdge_toOperation]
  path_base := by
    rw [Category.assoc, path_base, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) (iso_inv_base _ (fibreSpaceIso_hom_base hlift hfac hc hW _))
  ι₀_path := by
    rw [ι₀_comp_assoc]
    refine (congrArg (_ ≫ ·) (ι₀_path _ hc hlift hfac hW (A := BasedFunctor.id _)
      (ofTransformation_endAt_zero _ _ _))).trans ?_
    refine (congrArg (fun m => _ ≫ m ≫ _) (Prestack.dgPointsMap_id _)).trans ?_
    rw [Category.id_comp, Iso.inv_hom_id_assoc]
  ι₁_path := by
    rw [ι₁_comp_assoc, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (ι₁_path _ hc hlift hfac hW (B := operationTransport p hlift hfac _)
      (ofTransformation_endAt_one _ _ _))

end Ends

section Naturality

variable {Z' : ClassicalPrestack k} (v : Z'.toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- The arrows at the images of the points of another prestack. -/
def precomp : PointArrows p o Z' where
  toFunctor := (𝟭 (Fin 2)).prod v.toFunctor ⋙ S.toFunctor
  comp_fst := congrArg ((𝟭 (Fin 2)).prod v.toFunctor ⋙ ·) S.comp_fst
  comp_snd := (congrArg ((𝟭 (Fin 2)).prod v.toFunctor ⋙ ·) S.comp_snd).trans
    (congrArg (CategoryTheory.Prod.snd _ _ ⋙ ·) v.w)

/-- Their ends. -/
theorem precomp_endAt {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
      ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
    {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g} {τ : Operation π}
    {D : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac τ).toBasedCategory} {i : Fin 2}
    (h : D.toFunctor ⋙ Functor.Fiber.fiberInclusion = S.endAt i) :
    (v.comp D).toFunctor ⋙ Functor.Fiber.fiberInclusion = (S.precomp v).endAt i :=
  congrArg (v.toFunctor ⋙ ·) h

/-- Their paths are those at the images. -/
theorem path_precomp : Prestack.dgPointsMap (deRhamMap v) ▷ _ ≫ S.path hc =
    (S.precomp v).path hc := by
  refine dgPoints_hom_ext hc ?_ ?_ ?_
  · rw [Category.assoc, path_chains, path_chains]
    rfl
  · rw [Category.assoc, path_toOperation, path_toOperation, whiskerRight_snd_assoc]
  · rw [Category.assoc, path_base, path_base, whiskerRight_fst_assoc,
      Prestack.dgPointsMap_algebra]

variable {C' : Type (u + 1)} [Category.{u} C'] {p' : C' ⥤ Operation π × CommAlgCat.{u} k}
  (R : C ⥤ C') (hR : R ⋙ p' = p) {W' : SSet.{u + 1}} {ω' : W' ⟶ nerve (Operation π)}
  {a' : W' ⟶ animatedAlgebras k} {c' : W' ⟶ nerve C'}
  (hc' : IsPullback c' (lift ω' a')
    (lift (smallNerveMap (p' ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p' ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))

/-- The arrows under a functor over operations and algebras. -/
def map : PointArrows p' o Z where
  toFunctor := S.toFunctor ⋙ R
  comp_fst := (congrArg (S.toFunctor ⋙ · ⋙ CategoryTheory.Prod.fst _ _) hR).trans S.comp_fst
  comp_snd := (congrArg (S.toFunctor ⋙ · ⋙ CategoryTheory.Prod.snd _ _) hR).trans S.comp_snd

/-- Their paths are the images. -/
theorem path_map {g : W ⟶ W'} {G : pullback a (toAnimated k) ⟶ pullback a' (toAnimated k)}
    (hG : G ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g)
    (hGω : G ≫ pullback.fst _ _ ≫ ω' = pullback.fst _ _ ≫ ω)
    (hGa : G ≫ pullback.snd _ _ = pullback.snd _ _) (hgc : g ≫ c' = c ≫ nerveMap R) :
    S.path hc ≫ G = (S.map R hR).path hc' := by
  refine dgPoints_hom_ext hc' ?_ ?_ ?_
  · rw [Category.assoc, reassoc_of% hG, hgc, path_chains, reassoc_of% S.path_chains hc]
    rfl
  · rw [Category.assoc, hGω, path_toOperation, path_toOperation]
  · rw [Category.assoc, hGa, path_base, path_base]

end Naturality

end PointArrows

end MainEquivalence
