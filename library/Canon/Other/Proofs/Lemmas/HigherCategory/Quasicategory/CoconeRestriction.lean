import Canon.Other.Proofs.Lemmas.HigherCategory.CoconeReindex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeExtension

/-!
# Restriction of cocones along right anodyne inclusions

For a fixed map `a : W ⟶ X`, the cylinders on `W` which end at `a` and start at a constant map form
a simplicial set over `X`, and restriction along a subcomplex of `W` is a right fibration between
two of these. So restriction of cocones along a right anodyne inclusion is a trivial fibration,
and it preserves and reflects colimit cocones.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {A B W X : SSet.{u}}

/-- Two maps out of cylinders which agree on the common part glue. -/
theorem exists_desc_unionProd_cylinder {B W Z : SSet.{u}} (A : B.Subcomplex) (W' : W.Subcomplex)
    (k₁ : (B ⊗ (W' : SSet.{u})) ⊗ Z ⟶ X) (k₂ : ((A : SSet.{u}) ⊗ W) ⊗ Z ⟶ X)
    (w : (A.ι ▷ (W' : SSet.{u})) ▷ Z ≫ k₁ = ((A : SSet.{u}) ◁ W'.ι) ▷ Z ≫ k₂) :
    ∃ k : (A.unionProd W' : SSet.{u}) ⊗ Z ⟶ X,
      Subcomplex.unionProd.ι₁ A W' ▷ Z ≫ k = k₁ ∧ Subcomplex.unionProd.ι₂ A W' ▷ Z ≫ k = k₂ := by
  have hP := Subcomplex.unionProd.isPushout A W'
  have w' : A.ι ▷ (W' : SSet.{u}) ≫ curry ((β_ _ _).hom ≫ k₁) =
      (A : SSet.{u}) ◁ W'.ι ≫ curry ((β_ _ _).hom ≫ k₂) := by
    rw [← curry_natural_left, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, w]
  refine ⟨(β_ _ _).hom ≫ uncurry (hP.desc _ _ w'), ?_, ?_⟩
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hP.inl_desc,
      uncurry_curry, SymmetricCategory.symmetry_assoc]
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hP.inr_desc,
      uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- A map out of a cylinder on a union of products is known on the two parts. -/
theorem unionProd_cylinder_hom_ext {B W Z : SSet.{u}} {A : B.Subcomplex} {W' : W.Subcomplex}
    {k k' : (A.unionProd W' : SSet.{u}) ⊗ Z ⟶ X}
    (h₁ : Subcomplex.unionProd.ι₁ A W' ▷ Z ≫ k = Subcomplex.unionProd.ι₁ A W' ▷ Z ≫ k')
    (h₂ : Subcomplex.unionProd.ι₂ A W' ▷ Z ≫ k = Subcomplex.unionProd.ι₂ A W' ▷ Z ≫ k') :
    k = k' := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨b, w⟩, hz⟩, e⟩ ↦ ?_
  rcases hz with ⟨-, hw⟩ | ⟨hb, -⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m)
      (((b, ⟨w, hw⟩), e) : ((B ⊗ (W' : SSet.{u})) ⊗ Z).obj m)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m)
      (((⟨b, hb⟩, w), e) : (((A : SSet.{u}) ⊗ W) ⊗ Z).obj m)

/-- The ends of a family of cylinders. -/
noncomputable def familyEnds (W X : SSet.{u}) :
    (ihom (W ⊗ Δ[1])).obj X ⟶ (ihom W).obj X ⊗ (ihom W).obj X :=
  lift ((pre ι₀).app X) ((pre ι₁).app X)

/-- The ends required of a family of cylinders over a simplex: the constant map and `a`. -/
noncomputable def coneEnds (a : W ⟶ X) : X ⟶ (ihom W).obj X ⊗ (ihom W).obj X :=
  lift (curry (snd W X)) (curry (fst W X ≫ a))

/-- The pairs of a simplex `x` of `X` and a family of maps `W × Δ¹ ⟶ X` over it which starts at
the constant map at `x` and ends at `a`. -/
noncomputable def coneFamily (a : W ⟶ X) :
    (X ⊗ (ihom (W ⊗ Δ[1])).obj X).Subcomplex where
  obj m := {p | (snd _ _ ≫ familyEnds W X).app m p = (fst _ _ ≫ coneEnds a).app m p}
  map {m m'} f p hp := by
    change _ = _
    rw [NatTrans.naturality_apply, hp, ← NatTrans.naturality_apply]

namespace coneFamily

variable (a : W ⟶ X)

/-- The map into the cone families given by a map to `X` and a family of cylinders over it. -/
noncomputable def liftHom (x : B ⟶ X) (G : (W ⊗ Δ[1]) ⊗ B ⟶ X)
    (h₀ : ι₀ ▷ B ≫ G = snd _ _ ≫ x) (h₁ : ι₁ ▷ B ≫ G = fst _ _ ≫ a) :
    B ⟶ coneFamily a :=
  Subcomplex.lift (lift x (curry G)) (by
    have key : (lift x (curry G) ≫ snd _ _) ≫ familyEnds W X =
        (lift x (curry G) ≫ fst _ _) ≫ coneEnds a := by
      rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, familyEnds,
        coneEnds, CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift,
        curry_pre_app, curry_pre_app, h₀, h₁, ← curry_natural_left, ← curry_natural_left,
        CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    simp only [Category.assoc] at key
    rintro m - ⟨b, rfl⟩
    exact congrArg (fun t : B ⟶ _ ↦ t.app m b) key)

theorem liftHom_ι (x : B ⟶ X) (G : (W ⊗ Δ[1]) ⊗ B ⟶ X) (h₀) (h₁) :
    liftHom a x G h₀ h₁ ≫ (coneFamily a).ι = lift x (curry G) :=
  Subcomplex.lift_ι _ _

variable {a}

/-- The map to `X` of a map into the cone families. -/
noncomputable abbrev point (φ : B ⟶ coneFamily a) : B ⟶ X :=
  φ ≫ (coneFamily a).ι ≫ fst _ _

/-- The cylinders of a map into the cone families. -/
noncomputable abbrev cylinder (φ : B ⟶ coneFamily a) : (W ⊗ Δ[1]) ⊗ B ⟶ X :=
  uncurry (φ ≫ (coneFamily a).ι ≫ snd _ _)

theorem ι₀_cylinder (φ : B ⟶ coneFamily a) : ι₀ ▷ B ≫ cylinder φ = snd _ _ ≫ point φ := by
  apply curry_injective
  rw [← curry_pre_app, curry_uncurry,
    show snd W B ≫ point φ = W ◁ point φ ≫ snd W X by simp, curry_natural_left]
  exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun b ↦ congrArg Prod.fst (φ.app m b).2

theorem ι₁_cylinder (φ : B ⟶ coneFamily a) : ι₁ ▷ B ≫ cylinder φ = fst _ _ ≫ a := by
  apply curry_injective
  rw [← curry_pre_app, curry_uncurry,
    show fst W B ≫ a = W ◁ point φ ≫ fst W X ≫ a by simp, curry_natural_left]
  exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun b ↦ congrArg Prod.snd (φ.app m b).2

theorem hom_ext {φ ψ : B ⟶ coneFamily a} (h₀ : point φ = point ψ)
    (h₁ : cylinder φ = cylinder ψ) : φ = ψ := by
  rw [← cancel_mono (coneFamily a).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simpa only [Category.assoc] using h₀
  · simpa only [Category.assoc] using uncurry_injective h₁

variable (a) in
/-- Restriction of cone families along a map. -/
noncomputable def restrict {W' : SSet.{u}} (j : W' ⟶ W) :
    (coneFamily a : SSet.{u}) ⟶ coneFamily (j ≫ a) :=
  liftHom (j ≫ a) ((coneFamily a).ι ≫ fst _ _)
    ((j ▷ Δ[1]) ▷ _ ≫ cylinder (𝟙 _))
    (by rw [← comp_whiskerRight_assoc, ι₀_comp, comp_whiskerRight_assoc, ι₀_cylinder]; simp)
    (by rw [← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc, ι₁_cylinder]; simp)

theorem cylinder_comp {C : SSet.{u}} (g : C ⟶ B) (φ : B ⟶ coneFamily a) :
    cylinder (g ≫ φ) = (W ⊗ Δ[1]) ◁ g ≫ cylinder φ := by
  simp only [cylinder, Category.assoc, uncurry_natural_left]

theorem cylinder_liftHom (x : B ⟶ X) (G : (W ⊗ Δ[1]) ⊗ B ⟶ X) (h₀) (h₁) :
    cylinder (liftHom a x G h₀ h₁) = G := by
  rw [cylinder, reassoc_of% (liftHom_ι a x G h₀ h₁), CartesianMonoidalCategory.lift_snd,
    uncurry_curry]

theorem point_liftHom (x : B ⟶ X) (G : (W ⊗ Δ[1]) ⊗ B ⟶ X) (h₀) (h₁) :
    point (liftHom a x G h₀ h₁) = x := by
  rw [point, reassoc_of% (liftHom_ι a x G h₀ h₁), CartesianMonoidalCategory.lift_fst]

theorem cylinder_restrict {W' : SSet.{u}} (j : W' ⟶ W) (φ : B ⟶ coneFamily a) :
    cylinder (φ ≫ restrict a j) = (j ▷ Δ[1]) ▷ B ≫ cylinder φ := by
  rw [cylinder_comp, restrict, cylinder_liftHom, whisker_exchange_assoc, ← cylinder_comp,
    Category.comp_id]

theorem point_restrict {W' : SSet.{u}} (j : W' ⟶ W) (φ : B ⟶ coneFamily a) :
    point (φ ≫ restrict a j) = point φ := by
  exact (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) (point_liftHom _ _ _ _))

/-- Moving the parameter of a family of cylinders to the front. -/
noncomputable abbrev unshuffle (B W : SSet.{u}) :
    (B ⊗ W) ⊗ (Δ[1] : SSet.{u}) ⟶ (W ⊗ Δ[1]) ⊗ B :=
  lift (lift (fst _ _ ≫ snd _ _) (snd _ _)) (fst _ _ ≫ fst _ _)

/-- Moving the parameter of a family of cylinders to the back. -/
noncomputable abbrev shuffle (B W : SSet.{u}) :
    (W ⊗ Δ[1]) ⊗ B ⟶ (B ⊗ W) ⊗ (Δ[1] : SSet.{u}) :=
  lift (lift (snd _ _) (fst _ _ ≫ fst _ _)) (fst _ _ ≫ snd _ _)

theorem shuffle_unshuffle_assoc (f : (W ⊗ Δ[1]) ⊗ B ⟶ X) :
    shuffle B W ≫ unshuffle B W ≫ f = f := by
  rw [← Category.assoc]
  exact Eq.trans (congrArg (· ≫ f) (SSet.hom_ext fun _ ↦ rfl)) (Category.id_comp f)

/-- The start of a family of cylinders with its parameter moved to the back. -/
theorem ι₀_unshuffle {c : (W ⊗ Δ[1]) ⊗ B ⟶ X} {x : B ⟶ X} (h : ι₀ ▷ B ≫ c = snd _ _ ≫ x) :
    ι₀ ≫ unshuffle B W ≫ c = fst _ _ ≫ x := by
  refine Eq.trans ?_ ((congrArg (lift (snd B W) (fst B W) ≫ ·) h).trans ?_) <;>
    exact SSet.hom_ext fun _ ↦ rfl

/-- The finish of a family of cylinders with its parameter moved to the back. -/
theorem ι₁_unshuffle {c : (W ⊗ Δ[1]) ⊗ B ⟶ X} {y : W ⟶ X} (h : ι₁ ▷ B ≫ c = fst _ _ ≫ y) :
    ι₁ ≫ unshuffle B W ≫ c = snd _ _ ≫ y := by
  refine Eq.trans ?_ ((congrArg (lift (snd B W) (fst B W) ≫ ·) h).trans ?_) <;>
    exact SSet.hom_ext fun _ ↦ rfl

/-- The start of a cylinder with its parameter moved to the front. -/
theorem ι₀_shuffle {G : (B ⊗ W) ⊗ Δ[1] ⟶ X} {x : B ⟶ X} (h : ι₀ ≫ G = fst _ _ ≫ x) :
    ι₀ ▷ B ≫ shuffle B W ≫ G = snd _ _ ≫ x := by
  refine Eq.trans ?_ ((congrArg (lift (snd W B) (fst W B) ≫ ·) h).trans ?_) <;>
    exact SSet.hom_ext fun _ ↦ rfl

/-- The finish of a cylinder with its parameter moved to the front. -/
theorem ι₁_shuffle {G : (B ⊗ W) ⊗ Δ[1] ⟶ X} {y : W ⟶ X} (h : ι₁ ≫ G = snd _ _ ≫ y) :
    ι₁ ▷ B ≫ shuffle B W ≫ G = fst _ _ ≫ y := by
  refine Eq.trans ?_ ((congrArg (lift (snd W B) (fst W B) ≫ ·) h).trans ?_) <;>
    exact SSet.hom_ext fun _ ↦ rfl

variable [Quasicategory X]

/-- Restriction of cone families to a subcomplex is a right fibration. -/
theorem isRightFibration_restrict (W' : W.Subcomplex) :
    IsRightFibration_o (restrict a W'.ι) := by
  intro n i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let Λ : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, i]
  have wp : point f = Λ.ι ≫ point g := by
    rw [← point_restrict W'.ι f, sq.w]
    simp [point, Λ]
  have wc : (W'.ι ▷ Δ[1]) ▷ (Λ : SSet.{u}) ≫ cylinder f =
      ((W' : SSet.{u}) ⊗ Δ[1]) ◁ Λ.ι ≫ cylinder g := by
    rw [← cylinder_restrict, sq.w, cylinder_comp]
  obtain ⟨k, hk₁, hk₂⟩ := exists_desc_unionProd_cylinder (X := X) Λ W'
    (unshuffle _ _ ≫ cylinder g) (unshuffle _ _ ≫ cylinder f) (by
      refine Eq.trans ?_ (Eq.trans (congrArg (unshuffle _ _ ≫ ·) wc.symm) ?_) <;>
        exact SSet.hom_ext fun _ ↦ rfl)
  have k₀ : ι₀ ≫ k = (Λ.unionProd W').ι ≫ fst _ _ ≫ point g := by
    refine (Subcomplex.unionProd.isPushout Λ W').hom_ext ?_ ?_
    · rw [← ι₀_comp_assoc, hk₁, Subcomplex.unionProd.ι₁_ι_assoc,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      exact ι₀_unshuffle (ι₀_cylinder g)
    · rw [← ι₀_comp_assoc, hk₂, Subcomplex.unionProd.ι₂_ι_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, ← wp]
      exact ι₀_unshuffle (ι₀_cylinder f)
  have k₁ : ι₁ ≫ k = (Λ.unionProd W').ι ≫ snd _ _ ≫ a := by
    refine (Subcomplex.unionProd.isPushout Λ W').hom_ext ?_ ?_
    · rw [← ι₁_comp_assoc, hk₁, Subcomplex.unionProd.ι₁_ι_assoc,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
      exact ι₁_unshuffle (ι₁_cylinder g)
    · rw [← ι₁_comp_assoc, hk₂, Subcomplex.unionProd.ι₂_ι_assoc,
        CartesianMonoidalCategory.whiskerRight_snd_assoc]
      exact ι₁_unshuffle (ι₁_cylinder f)
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_coconeExtension_of_deformation (hornPush i) Λ W'
    (ι₀_hornPush i) (horn_unionProd_le_preimage_hornPush hi) (point g) a k k₀ k₁
  refine ⟨⟨⟨liftHom a (point g) (shuffle _ _ ≫ G) (ι₀_shuffle hG₀) (ι₁_shuffle hG₁), ?_, ?_⟩⟩⟩
  · refine hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (point_liftHom _ _ _ _)).trans wp.symm)
    · rw [cylinder_comp, cylinder_liftHom]
      refine Eq.trans ?_ (shuffle_unshuffle_assoc (cylinder f))
      rw [← hk₂, ← hG, ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₂_ι]
      exact SSet.hom_ext fun _ ↦ rfl
  · refine hom_ext ?_ ?_
    · rw [point_restrict, point_liftHom]
    · rw [cylinder_restrict, cylinder_liftHom]
      refine Eq.trans ?_ (shuffle_unshuffle_assoc (cylinder g))
      rw [← hk₁, ← hG, ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₁_ι]
      exact SSet.hom_ext fun _ ↦ rfl

/-- Cocones extend relative to a part along a right anodyne inclusion. -/
theorem exists_coconeExtension (A : B.Subcomplex) (hA : rightAnodyne A.ι) (W' : W.Subcomplex)
    (F : B ⟶ X) (a : W ⟶ X) (k : (A.unionProd W' : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (k₀ : ι₀ ≫ k = (A.unionProd W').ι ≫ fst _ _ ≫ F)
    (k₁ : ι₁ ≫ k = (A.unionProd W').ι ≫ snd _ _ ≫ a) :
    ∃ G : (B ⊗ W) ⊗ Δ[1] ⟶ X, ι₀ ≫ G = fst _ _ ≫ F ∧ ι₁ ≫ G = snd _ _ ≫ a ∧
      (A.unionProd W').ι ▷ Δ[1] ≫ G = k := by
  let r₁ : (B ⊗ (W' : SSet.{u})) ⊗ Δ[1] ⟶ X := Subcomplex.unionProd.ι₁ A W' ▷ Δ[1] ≫ k
  let r₂ : ((A : SSet.{u}) ⊗ W) ⊗ Δ[1] ⟶ X := Subcomplex.unionProd.ι₂ A W' ▷ Δ[1] ≫ k
  have r₁₀ : ι₀ ≫ r₁ = fst _ _ ≫ F := by
    simp only [r₁, ι₀_comp_assoc, k₀, Subcomplex.unionProd.ι₁_ι_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have r₁₁ : ι₁ ≫ r₁ = snd _ _ ≫ W'.ι ≫ a := by
    simp only [r₁, ι₁_comp_assoc, k₁, Subcomplex.unionProd.ι₁_ι_assoc,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  have r₂₀ : ι₀ ≫ r₂ = fst _ _ ≫ A.ι ≫ F := by
    simp only [r₂, ι₀_comp_assoc, k₀, Subcomplex.unionProd.ι₂_ι_assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have r₂₁ : ι₁ ≫ r₂ = snd _ _ ≫ a := by
    simp only [r₂, ι₁_comp_assoc, k₁, Subcomplex.unionProd.ι₂_ι_assoc,
      CartesianMonoidalCategory.whiskerRight_snd_assoc]
  let f : (A : SSet.{u}) ⟶ coneFamily a :=
    liftHom a (A.ι ≫ F) (shuffle _ _ ≫ r₂) (ι₀_shuffle r₂₀) (ι₁_shuffle r₂₁)
  let g : B ⟶ coneFamily (W'.ι ≫ a) :=
    liftHom _ F (shuffle _ _ ≫ r₁) (ι₀_shuffle r₁₀) (ι₁_shuffle r₁₁)
  have sq : CommSq f A.ι (restrict a W'.ι) g := ⟨hom_ext
    (by rw [point_restrict, point_liftHom]
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (point_liftHom _ _ _ _))).symm)
    (by
      rw [cylinder_restrict, cylinder_comp, cylinder_liftHom, cylinder_liftHom]
      exact SSet.hom_ext fun _ ↦ rfl)⟩
  have := hA _ (isRightFibration_restrict W' : IsRightFibration_o (restrict a W'.ι))
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l, A.ι ≫ l = f ∧ l ≫ restrict a W'.ι = g :=
    ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have hF : point l = F := by
    rw [← point_restrict W'.ι l, hl₂, point_liftHom]
  refine ⟨unshuffle _ _ ≫ cylinder l, (ι₀_unshuffle (ι₀_cylinder l)).trans (by rw [hF]),
    ι₁_unshuffle (ι₁_cylinder l), ?_⟩
  · have h₁ : ((W : SSet.{u}) ⊗ Δ[1]) ◁ A.ι ≫ cylinder l = shuffle _ _ ≫ r₂ := by
      rw [← cylinder_comp, hl₁, cylinder_liftHom]
    have h₂ : (W'.ι ▷ Δ[1]) ▷ B ≫ cylinder l = shuffle _ _ ≫ r₁ := by
      rw [← cylinder_restrict, hl₂, cylinder_liftHom]
    refine unionProd_cylinder_hom_ext ?_ ?_
    · refine Eq.trans ?_ ((congrArg (unshuffle B (W' : SSet.{u}) ≫ ·) h₂).trans ?_) <;>
        exact SSet.hom_ext fun _ ↦ rfl
    · refine Eq.trans ?_ ((congrArg (unshuffle (A : SSet.{u}) W ≫ ·) h₁).trans ?_) <;>
        exact SSet.hom_ext fun _ ↦ rfl

end coneFamily

end SSet
