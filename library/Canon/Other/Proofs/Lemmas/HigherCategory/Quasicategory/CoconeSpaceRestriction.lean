import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Restriction of cocones along right anodyne inclusions is a trivial fibration

A map into the simplicial set of cocones under `F` is a map of the cylinder with prescribed ends.
So the lifting property of restriction along a right anodyne inclusion is the extension of cocones
along it, and restriction preserves and reflects colimit cocones.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet.coconeSpace_o

variable {A B W W' X : SSet.{u}} {F : B ⟶ X}

/-- The cocone which a map into cocones takes at a simplex. -/
abbrev value (φ : W ⟶ coconeSpace_o F) {m : SimplexCategoryᵒᵖ} (w : W.obj m) : CoconeSimplex F m :=
  φ.app m w

/-- The map of the cylinder given by a map into the cocones under a diagram. -/
noncomputable def cylinderOf (φ : W ⟶ coconeSpace_o F) : (B ⊗ W) ⊗ Δ[1] ⟶ X where
  app m := ↾fun p ↦ (value φ p.1.2).hom.app m
    ((p.1.1, stdSimplex.objEquiv.symm (𝟙 _)), p.2)
  naturality m m' f := ConcreteCategory.hom_ext _ _ fun ⟨⟨b, w⟩, e⟩ ↦ by
    change (value φ (W.map f w)).hom.app m' _ = _
    dsimp only [value]
    rw [NatTrans.naturality_apply]
    exact NatTrans.naturality_apply (value φ w).hom f
      ((((b, stdSimplex.objEquiv.symm (𝟙 _)) : (B ⊗ stdSimplex.obj m.unop).obj m), e) :
        ((B ⊗ stdSimplex.obj m.unop) ⊗ Δ[1]).obj m)

/-- A cocone read off from the map of the cylinder. -/
theorem hom_app_eq (φ : W ⟶ coconeSpace_o F) {m : SimplexCategoryᵒᵖ} (w : W.obj m) :
    (value φ w).hom =
      (B ◁ yonedaEquiv.symm w) ▷ Δ[1] ≫ cylinderOf φ := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b, g⟩, e⟩ ↦ ?_
  change _ = (value φ (W.map (stdSimplex.objEquiv g).op w)).hom.app l _
  dsimp only [value]
  rw [NatTrans.naturality_apply]
  refine congrArg ((value φ w).hom.app l) (Prod.ext (Prod.ext rfl ?_) rfl)
  exact (stdSimplex.objEquiv.injective (Category.id_comp (stdSimplex.objEquiv g))).symm

theorem cylinderOf_comp {V : SSet.{u}} (g : V ⟶ W) (φ : W ⟶ coconeSpace_o F) :
    cylinderOf (g ≫ φ) = (B ◁ g) ▷ Δ[1] ≫ cylinderOf φ :=
  rfl

theorem cylinderOf_reindex (f : A ⟶ B) (φ : W ⟶ coconeSpace_o F) :
    cylinderOf (φ ≫ reindex f F) = (f ▷ W) ▷ Δ[1] ≫ cylinderOf φ :=
  rfl

theorem ι₀_cylinderOf (φ : W ⟶ coconeSpace_o F) : ι₀ ≫ cylinderOf φ = fst _ _ ≫ F :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b, w⟩ ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (value φ w).hom_zero m)
      ((b, stdSimplex.objEquiv.symm (𝟙 _)) : (B ⊗ stdSimplex.obj m.unop).obj m)

theorem ι₁_cylinderOf (φ : W ⟶ coconeSpace_o F) :
    ι₁ ≫ cylinderOf φ = snd _ _ ≫ φ ≫ apex F :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b, w⟩ ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (value φ w).hom_one m)
      ((b, stdSimplex.objEquiv.symm (𝟙 _)) : (B ⊗ stdSimplex.obj m.unop).obj m)).trans
      (yonedaEquiv.apply_symm_apply _)

/-- A map into cocones is known by its cone points and its map of the cylinder. -/
theorem hom_ext_cylinderOf {φ ψ : W ⟶ coconeSpace_o F} (h₀ : φ ≫ apex F = ψ ≫ apex F)
    (h₁ : cylinderOf φ = cylinderOf ψ) : φ = ψ :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ CoconeSimplex.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) w)
    ((hom_app_eq φ w).trans (by rw [h₁]; exact (hom_app_eq ψ w).symm))

theorem cylinderOf_yonedaEquiv_symm {m : SimplexCategory} (s : CoconeSimplex F (op m)) :
    cylinderOf ((yonedaEquiv (X := coconeSpace_o F)).symm s) = s.hom :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨_, g⟩, _⟩ ↦
    congrArg (s.hom.app l) (Prod.ext
      (Prod.ext rfl (stdSimplex.objEquiv.injective (Category.id_comp (stdSimplex.objEquiv g))))
      rfl)

/-- The map into cocones given by a map of the cylinder with the right ends. -/
noncomputable def ofCylinder (a : W ⟶ X) (G : (B ⊗ W) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ G = fst _ _ ≫ F) (h₁ : ι₁ ≫ G = snd _ _ ≫ a) : W ⟶ coconeSpace_o F where
  app m := ↾fun w ↦
    { apex := a.app m w
      hom := (B ◁ yonedaEquiv.symm w) ▷ Δ[1] ≫ G
      hom_zero := by
        rw [ι₀_comp_assoc, h₀, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      hom_one := by
        rw [ι₁_comp_assoc, h₁, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          yonedaEquiv_symm_comp] }
  naturality m m' f := ConcreteCategory.hom_ext _ _ fun w ↦ CoconeSimplex.ext
    (NatTrans.naturality_apply a f w)
    (by
      change (B ◁ yonedaEquiv.symm (W.map f w)) ▷ Δ[1] ≫ G =
        (B ◁ stdSimplex.map f.unop) ▷ Δ[1] ≫ (B ◁ yonedaEquiv.symm w) ▷ Δ[1] ≫ G
      rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (fun h ↦ (B ◁ h) ▷ Δ[1] ≫ G) (yonedaEquiv_symm_naturality_left f.unop w).symm)

theorem ofCylinder_apex (a : W ⟶ X) (G : (B ⊗ W) ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ G = fst _ _ ≫ F)
    (h₁ : ι₁ ≫ G = snd _ _ ≫ a) : ofCylinder a G h₀ h₁ ≫ apex F = a :=
  rfl

theorem cylinderOf_ofCylinder (a : W ⟶ X) (G : (B ⊗ W) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ G = fst _ _ ≫ F) (h₁ : ι₁ ≫ G = snd _ _ ≫ a) :
    cylinderOf (ofCylinder a G h₀ h₁) = G :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨_, w⟩, _⟩ ↦
    congrArg (G.app m) (Prod.ext (Prod.ext rfl (yonedaEquiv.apply_symm_apply w)) rfl)

/-- Restriction of cocones has the lifting property against an inclusion of cone points if
cocones extend from the union of the two inclusions. -/
theorem hasLiftingProperty_reindex_of_extension (i : A ⟶ B) [Mono i] (F : B ⟶ X)
    (W' : W.Subcomplex)
    (hext : ∀ (a : W ⟶ X) (k : ((Subcomplex.range i).unionProd W' : SSet.{u}) ⊗ Δ[1] ⟶ X),
      ι₀ ≫ k = ((Subcomplex.range i).unionProd W').ι ≫ fst _ _ ≫ F →
      ι₁ ≫ k = ((Subcomplex.range i).unionProd W').ι ≫ snd _ _ ≫ a →
      ∃ G : (B ⊗ W) ⊗ Δ[1] ⟶ X, ι₀ ≫ G = fst _ _ ≫ F ∧ ι₁ ≫ G = snd _ _ ≫ a ∧
        ((Subcomplex.range i).unionProd W').ι ▷ Δ[1] ≫ G = k) :
    HasLiftingProperty W'.ι (reindex i F) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  have : IsIso (Subfunctor.toRange i) := by infer_instance
  let A' := Subcomplex.range i
  let e : A ⟶ (A' : SSet.{u}) := Subfunctor.toRange i
  have : IsIso e := ‹_›
  have he : inv e ≫ i = A'.ι := by
    rw [IsIso.inv_comp_eq]; exact (Subfunctor.toRange_ι i).symm
  let a : W ⟶ X := g ≫ apex (i ≫ F)
  obtain ⟨k, hk₁, hk₂⟩ := exists_desc_unionProd_cylinder (X := X) A' W'
    (cylinderOf f) ((inv e ▷ _) ▷ Δ[1] ≫ cylinderOf g) (by
      rw [← he, comp_whiskerRight, comp_whiskerRight, Category.assoc, ← cylinderOf_reindex, sq.w,
        cylinderOf_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whisker_exchange])
  have hap : f ≫ apex F = W'.ι ≫ a := by
    rw [show f ≫ apex F = (f ≫ reindex i F) ≫ apex (i ≫ F) from rfl, sq.w, Category.assoc]
  have k₀ : ι₀ ≫ k = (A'.unionProd W').ι ≫ fst _ _ ≫ F := by
    refine (Subcomplex.unionProd.isPushout A' W').hom_ext ?_ ?_
    · rw [← ι₀_comp_assoc, hk₁, ι₀_cylinderOf, Subcomplex.unionProd.ι₁_ι_assoc,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [← ι₀_comp_assoc, hk₂, ι₀_comp_assoc, ι₀_cylinderOf, Subcomplex.unionProd.ι₂_ι_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, ← reassoc_of% he]
  have k₁ : ι₁ ≫ k = (A'.unionProd W').ι ≫ snd _ _ ≫ a := by
    refine (Subcomplex.unionProd.isPushout A' W').hom_ext ?_ ?_
    · rw [← ι₁_comp_assoc, hk₁, ι₁_cylinderOf, hap, Subcomplex.unionProd.ι₁_ι_assoc,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    · rw [← ι₁_comp_assoc, hk₂, ι₁_comp_assoc, ι₁_cylinderOf, Subcomplex.unionProd.ι₂_ι_assoc,
        CartesianMonoidalCategory.whiskerRight_snd_assoc,
        CartesianMonoidalCategory.whiskerRight_snd_assoc]
  obtain ⟨G, hG₀, hG₁, hG⟩ := hext a k k₀ k₁
  refine ⟨⟨⟨ofCylinder a G hG₀ hG₁, ?_, ?_⟩⟩⟩
  · refine hom_ext_cylinderOf (by rw [Category.assoc, ofCylinder_apex, hap]) ?_
    rw [cylinderOf_comp, cylinderOf_ofCylinder, ← hk₁, ← hG, ← comp_whiskerRight_assoc,
      Subcomplex.unionProd.ι₁_ι]
  · refine hom_ext_cylinderOf ((Category.assoc _ _ _).trans (ofCylinder_apex a G hG₀ hG₁)) ?_
    rw [cylinderOf_reindex, cylinderOf_ofCylinder]
    have := congrArg ((e ▷ W) ▷ Δ[1] ≫ ·) hk₂
    refine Eq.trans ?_ (this.trans ?_)
    · rw [← hG, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
        Subcomplex.unionProd.ι₂_ι, ← comp_whiskerRight, Subfunctor.toRange_ι]
    · rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight,
        id_whiskerRight, Category.id_comp]

/-- Cocones extend from the union of two inclusions if restriction along the one has the lifting
property against the other. -/
theorem exists_coconeExtension_of_hasLiftingProperty (i : A ⟶ B) (F : B ⟶ X)
    (W' : W.Subcomplex) [HasLiftingProperty W'.ι (reindex i F)] (a : W ⟶ X)
    (k : ((Subcomplex.range i).unionProd W' : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (k₀ : ι₀ ≫ k = ((Subcomplex.range i).unionProd W').ι ≫ fst _ _ ≫ F)
    (k₁ : ι₁ ≫ k = ((Subcomplex.range i).unionProd W').ι ≫ snd _ _ ≫ a) :
    ∃ G : (B ⊗ W) ⊗ Δ[1] ⟶ X, ι₀ ≫ G = fst _ _ ≫ F ∧ ι₁ ≫ G = snd _ _ ≫ a ∧
      ((Subcomplex.range i).unionProd W').ι ▷ Δ[1] ≫ G = k := by
  let A' := Subcomplex.range i
  let e : A ⟶ (A' : SSet.{u}) := Subfunctor.toRange i
  have he : e ≫ A'.ι = i := Subfunctor.toRange_ι i
  let f : (W' : SSet.{u}) ⟶ coconeSpace_o F := ofCylinder (W'.ι ≫ a)
    (Subcomplex.unionProd.ι₁ A' W' ▷ Δ[1] ≫ k)
    (by rw [ι₀_comp_assoc, k₀, Subcomplex.unionProd.ι₁_ι_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (by rw [ι₁_comp_assoc, k₁, Subcomplex.unionProd.ι₁_ι_assoc,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc])
  let g : W ⟶ coconeSpace_o (i ≫ F) := ofCylinder a
    ((e ▷ W ≫ Subcomplex.unionProd.ι₂ A' W') ▷ Δ[1] ≫ k)
    (by rw [ι₀_comp_assoc, k₀, Category.assoc, Subcomplex.unionProd.ι₂_ι_assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, reassoc_of% he])
    (by rw [ι₁_comp_assoc, k₁, Category.assoc, Subcomplex.unionProd.ι₂_ι_assoc,
      CartesianMonoidalCategory.whiskerRight_snd_assoc,
      CartesianMonoidalCategory.whiskerRight_snd_assoc])
  have sq : CommSq f W'.ι (reindex i F) g := ⟨hom_ext_cylinderOf rfl (by
    rw [cylinderOf_reindex, cylinderOf_comp, cylinderOf_ofCylinder, cylinderOf_ofCylinder,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    exact SSet.hom_ext fun _ ↦ rfl)⟩
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l, W'.ι ≫ l = f ∧ l ≫ reindex i F = g :=
    ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have hl : l ≫ apex F = a := (congrArg (· ≫ apex (i ≫ F)) hl₂ :)
  refine ⟨cylinderOf l, ι₀_cylinderOf l, (ι₁_cylinderOf l).trans (by rw [hl]), ?_⟩
  refine unionProd_cylinder_hom_ext ?_ ?_
  · rw [← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₁_ι, ← cylinderOf_comp, hl₁,
      cylinderOf_ofCylinder]
  · have h₂ := (cylinderOf_reindex i l).symm
    rw [hl₂, cylinderOf_ofCylinder] at h₂
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨b, hb⟩, w⟩, t⟩ ↦ ?_
    obtain ⟨b', rfl⟩ := hb
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m)
      (((b', w), t) : ((A ⊗ W) ⊗ Δ[1]).obj m)

/-- Restriction of cocones along an inclusion is a trivial fibration once cocones extend from
the union of that inclusion and the boundaries of the simplices of cone points. -/
theorem rlp_reindex_of_extension (i : A ⟶ B) [Mono i] (F : B ⟶ X)
    (hext : ∀ (n : ℕ) (a : Δ[n] ⟶ X)
      (k : ((Subcomplex.range i).unionProd ∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X),
      ι₀ ≫ k = ((Subcomplex.range i).unionProd ∂Δ[n]).ι ≫ fst _ _ ≫ F →
      ι₁ ≫ k = ((Subcomplex.range i).unionProd ∂Δ[n]).ι ≫ snd _ _ ≫ a →
      ∃ G : (B ⊗ Δ[n]) ⊗ Δ[1] ⟶ X, ι₀ ≫ G = fst _ _ ≫ F ∧ ι₁ ≫ G = snd _ _ ≫ a ∧
        ((Subcomplex.range i).unionProd ∂Δ[n]).ι ▷ Δ[1] ≫ G = k) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (reindex i F) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_reindex_of_extension i F ∂Δ[n] (hext n)

variable [Quasicategory X]

/-- Restriction of cocones along a right anodyne inclusion is a trivial fibration. -/
theorem rlp_reindex (i : A ⟶ B) [Mono i] (hi : rightAnodyne i) (F : B ⟶ X) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (reindex i F) :=
  rlp_reindex_of_extension i F fun n ↦ by
    have : IsIso (Subfunctor.toRange i) := by infer_instance
    exact coneFamily.exists_coconeExtension (Subcomplex.range i)
      ((rightAnodyne.cancel_left_of_respectsIso (Subfunctor.toRange i) _).1 hi) ∂Δ[n] F

/-- Restriction of cocones to a subcomplex into which the whole deforms, keeping it, is a trivial
fibration. -/
theorem rlp_reindex_of_deformation (A : B.Subcomplex) (h : B ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ h = 𝟙 B)
    (hA : A.unionProd Λ[1, Fin.last 1] ≤ A.preimage h) (F : B ⟶ X) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (reindex A.ι F) :=
  rlp_reindex_of_extension A.ι F fun n ↦ by
    rw [show Subcomplex.range A.ι = A by simp]
    exact fun a ↦ exists_coconeExtension_of_deformation h A ∂Δ[n] h₀ hA F a

/-- A cocone is a colimit cocone exactly when its restriction along a right anodyne inclusion is
one. -/
theorem isColimitCocone_reindex_rightAnodyne (i : A ⟶ B) [Mono i] (hi : rightAnodyne i)
    (F : B ⟶ X) (η : (coconeSpace_o F) _⦋0⦌) :
    IsColimitCocone_o ((reindex i F).app _ η) ↔ IsColimitCocone_o η :=
  isInitialVertex_map_iff_of_rlp (rlp_reindex i hi F) η

end SSet.coconeSpace_o
