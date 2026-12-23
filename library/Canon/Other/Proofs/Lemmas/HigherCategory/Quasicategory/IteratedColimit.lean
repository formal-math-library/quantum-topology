import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitColumn

/-!
# Iterated colimits

A map in two variables takes two cocones to a colimit cocone on the product of their indices as
soon as it takes the second to a colimit with each value of the first diagram and the first to a
colimit with the cone point of the second.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {K L X₀ X₁ Y : SSet.{u}} [Quasicategory Y]

/-- The product of the two cylinders of a pair of cocones. -/
noncomputable abbrev pairCylinder (k₀ : K ⊗ Δ[1] ⟶ X₀) (k₁ : L ⊗ Δ[1] ⟶ X₁) :
    (K ⊗ L) ⊗ Δ[1] ⟶ X₀ ⊗ X₁ :=
  lift (fst K L ▷ Δ[1] ≫ k₀) (snd K L ▷ Δ[1] ≫ k₁)

/-- Colimits over a product are computed one variable after the other. -/
theorem isColimitCylinder_pairCylinder (μ : X₀ ⊗ X₁ ⟶ Y) {k₀ : K ⊗ Δ[1] ⟶ X₀}
    {k₁ : L ⊗ Δ[1] ⟶ X₁} {z₀ : X₀ _⦋0⦌} {z₁ : X₁ _⦋0⦌} (h₀ : ι₁ ≫ k₀ = const z₀)
    (h₁ : ι₁ ≫ k₁ = const z₁)
    (hfirst : IsColimitCylinder (k₀ ≫ lift (𝟙 _) (const z₁) ≫ μ) (μ.app _ (z₀, z₁)))
    (hsecond : ∀ a : K _⦋0⦌, IsColimitCylinder
      (k₁ ≫ lift (const ((ι₀ ≫ k₀).app _ a)) (𝟙 _) ≫ μ)
      (μ.app _ ((ι₀ ≫ k₀).app _ a, z₁))) :
    IsColimitCylinder (pairCylinder k₀ k₁ ≫ μ) (μ.app _ (z₀, z₁)) := by
  let g := cone.desc k₁ z₁ h₁
  let G : K ⊗ cone L ⟶ Y := lift (fst _ _ ≫ ι₀ ≫ k₀) (snd _ _ ≫ g) ≫ μ
  let z := μ.app _ (z₀, z₁)
  have hg : g.app _ (cone.tip L) = z₁ := cone.desc_tip k₁ z₁ h₁
  have hpush : ι₁ ≫ cone.push L ≫ g = const z₁ :=
    hg ▸ (cone.pushHomotopy g).h₁
  have hconst : ∀ {Z : SSet.{u}}, lift (const z₀ : Z ⟶ X₀) (const z₁) ≫ μ = const z :=
    fun {Z} ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      NatTrans.naturality_apply μ _ ((z₀, z₁) : (X₀ ⊗ X₁) _⦋0⦌)
  let ξ : Homotopy G (const z) :=
    { h := lift (fst _ _ ▷ Δ[1] ≫ k₀) (snd _ _ ▷ Δ[1] ≫ cone.push L ≫ g) ≫ μ
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := by
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₀_comp_assoc, ι₀_comp_assoc,
          show ι₀ ≫ cone.push L ≫ g = g by rw [← Category.assoc, cone.ι₀_push, Category.id_comp]]
        rfl
      h₁ := by
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₁_comp_assoc, ι₁_comp_assoc,
          h₀, hpush, comp_const, comp_const, hconst]
        rfl }
  -- the tip computes the first variable
  let A : (K ⊗ cone L).Subcomplex := (⊤ : K.Subcomplex).prod (cone.tipPart L)
  let h : (K ⊗ cone L) ⊗ Δ[1] ⟶ K ⊗ cone L :=
    lift (fst _ _ ≫ fst _ _) (snd _ _ ▷ Δ[1] ≫ cone.push L)
  have hh₀ : ι₀ ≫ h = 𝟙 _ := by
    rw [CartesianMonoidalCategory.comp_lift, ι₀_comp_assoc, cone.ι₀_push, Category.comp_id]
    exact CartesianMonoidalCategory.hom_ext _ _ (SSet.hom_ext fun _ ↦ rfl)
      (SSet.hom_ext fun _ ↦ rfl)
  have hhA : A.unionProd Λ[1, Fin.last 1] ≤ A.preimage h := by
    rintro m ⟨⟨a, x⟩, e⟩ hz
    refine ⟨trivial, cone.tipPart_unionProd_le L m (?_ :
      ((x, e) : (cone L ⊗ Δ[1]).obj m) ∈ _)⟩
    rcases hz with ⟨-, he⟩ | ⟨⟨-, hx⟩, -⟩
    exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨hx, trivial⟩]
  let j : K ⟶ (A : SSet.{u}) := Subcomplex.lift (lift (𝟙 K) (const (cone.tip L))) (by
    rintro m - ⟨a, rfl⟩
    exact ⟨trivial, fun i ↦ rfl⟩)
  have : IsIso j := ⟨A.ι ≫ fst _ _, SSet.hom_ext fun _ ↦ rfl, SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun ⟨⟨a, x⟩, hx⟩ ↦ by
      refine Subtype.ext ?_
      exact Prod.ext (α := K.obj m) rfl (cone.eq_tip_of_mem hx.2).symm⟩
  have hξ : IsColimitCocone_o (coconeSpace_o.ofHomotopy ξ) := by
    obtain ⟨H, eH, hH⟩ := hfirst.exists_homotopy
    refine (isInitialVertex_map_iff_of_rlp
      (coconeSpace_o.rlp_reindex_of_deformation A h hh₀ hhA G) _).1 ?_
    refine (coconeSpace_o.isColimitCocone_reindex_rightAnodyne j (rightAnodyne.of_isIso j) _ _).1 ?_
    refine (isColimitCocone_congr (η' := coconeSpace_o.ofHomotopy H) ?_ ?_ ?_).2 hH
    · change j ≫ A.ι ≫ lift (fst _ _ ≫ ι₀ ≫ k₀) (snd _ _ ≫ g) ≫ μ =
        ι₀ ≫ k₀ ≫ lift (𝟙 _) (const z₁) ≫ μ
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_
      refine congrArg (μ.app m) (Prod.ext rfl ?_)
      exact (NatTrans.naturality_apply g _ _).trans (congrArg (X₁.map _) hg)
    · rfl
    · change (j ▷ _) ▷ Δ[1] ≫ (A.ι ▷ _) ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ ξ.h = fst _ _ ▷ Δ[1] ≫ H.h
      rw [eH]
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      refine congrArg (μ.app m) (Prod.ext rfl ?_)
      refine Eq.trans (congrArg (g.app m) (cone.eq_tip_of_mem (fun i ↦ top_sup_eq _))) ?_
      exact (NatTrans.naturality_apply g _ _).trans (congrArg (X₁.map _) hg)
  -- the base computes the second
  have hr : Subcomplex.range (K ◁ cone.base L) =
      (⊤ : K.Subcomplex).prod (Subcomplex.range (cone.base L)) := by
    ext m ⟨a, x⟩
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨trivial, y.2, congrArg Prod.snd hy⟩,
      fun ⟨_, l, hl⟩ ↦ ⟨(a, l), Prod.ext rfl hl⟩⟩
  have hvert : ∀ a : K _⦋0⦌,
      ExtendsCocones (Subcomplex.range (cone.base L)) (lift (const a) (𝟙 _) ≫ G) := by
    intro a W W' b k k₀' k₁'
    let x := (ι₀ ≫ k₀).app _ a
    let ga : cone L ⟶ Y := g ≫ lift (const x) (𝟙 _) ≫ μ
    have e : lift (const a) (𝟙 (cone L)) ≫ G = ga := by
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_
      refine congrArg (μ.app m) (Prod.ext ?_ rfl)
      exact NatTrans.naturality_apply (ι₀ ≫ k₀) (SimplexCategory.const m.unop ⦋0⦌ 0).op a
    have hga : IsColimitCylinder (cone.body L ≫ ga) (ga.app _ (cone.tip L)) := by
      have e₁ : cone.body L ≫ ga = k₁ ≫ lift (const x) (𝟙 _) ≫ μ := by
        rw [← Category.assoc, cone.body_desc k₁ z₁ h₁]
      have e₂ : ga.app _ (cone.tip L) = μ.app _ (x, z₁) :=
        congrArg (μ.app _) (Prod.ext (by
          change X₀.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
          rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
          exact X₀.map_id_apply _ x) hg)
      rw [e₁, e₂]
      exact hsecond a
    rw [e] at k₀' ⊢
    have := cone.rlp_reindex_base ga hga W'.ι (inferInstanceAs (Mono _))
    exact coconeSpace_o.exists_coconeExtension_of_hasLiftingProperty (cone.base L) ga W' b k k₀' k₁'
  have hmono : Mono (K ◁ cone.base L) := by
    have : ∀ m, Mono ((K ◁ cone.base L).app m) := fun m ↦ (mono_iff_injective _).2 fun x y hxy ↦
      Prod.ext (congrArg Prod.fst hxy :) ((mono_iff_injective ((cone.base L).app m)).1
        inferInstance (congrArg Prod.snd hxy :))
    exact NatTrans.mono_of_mono_app _
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (coconeSpace_o.reindex (K ◁ cone.base L) G) :=
    coconeSpace_o.rlp_reindex_of_extension _ G fun n ↦ by
      rw [hr]
      exact extendsCocones_top_prod hvert ∂Δ[n]
  let H : Homotopy (K ◁ cone.base L ≫ G) (const z) :=
    { h := (K ◁ cone.base L) ▷ Δ[1] ≫ ξ.h
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := by rw [ι₀_comp_assoc, ξ.h₀]; rfl
      h₁ := by rw [ι₁_comp_assoc, ξ.h₁]; rfl }
  refine ⟨_, H, ?_, ?_⟩
  · change (K ◁ cone.base L) ▷ Δ[1] ≫
      lift (fst _ _ ▷ Δ[1] ≫ k₀) (snd _ _ ▷ Δ[1] ≫ cone.push L ≫ g) ≫ μ = pairCylinder k₀ k₁ ≫ μ
    have hb : cone.base L ▷ Δ[1] ≫ cone.push L ≫ g = k₁ := by
      rw [← Category.assoc, cone.base_push, cone.body_desc k₁ z₁ h₁]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.whiskerLeft_snd, comp_whiskerRight_assoc, hb]
  · exact (isInitialVertex_map_iff_of_rlp hrlp (coconeSpace_o.ofHomotopy ξ)).2 hξ

end SSet
