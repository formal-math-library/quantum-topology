import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeInjective
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ValueProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Composite algebras at products of a unit parameter

If the values of a diagram of parameters are at `([1], …, [1])` products of copies of the value at
one parameter, composite algebras stay composite along all maps of parameters as soon as pushing
them to that parameter keeps the bar constructions colimits.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace Canon

/-- A cylinder into a quasicategory equivalent to a product is a colimit exactly when its
projections are. -/
theorem _root_.SSet.isColimitCylinder_iff_pi {ι : Type} {P : ι →
    SSet.{u}} [∀ i, SSet.Quasicategory (P i)]
    {X K : SSet.{u}} [SSet.Quasicategory X] {π : ∀ i, X ⟶ P i}
    (hπ : SSet.IsCategoricalEquivalence_o (Pi.lift π)) {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : SSet.ι₁ ≫ k = SSet.const z) :
    SSet.IsColimitCylinder k z ↔ ∀ i, SSet.IsColimitCylinder (k ≫ π i) ((π i).app _ z) := by
  constructor
  · intro h i
    obtain ⟨H, hH, hc⟩ := h.exists_homotopy
    have := SSet.quasicategory_pi (P := P)
    have e := (SSet.isColimitCocone_iff_of_bijective
      (SSet.bijective_of_isLimit_fan (productIsProduct P)) _).1
        ((SSet.isColimitCocone_map_iff hπ _).2 hc) i
    have e' := (SSet.isColimitCylinder_comp_iff (H.toConstPostcomp (Pi.lift π)) (Pi.π P i)).2 (by
      refine (SSet.isColimitCocone_congr rfl rfl ?_).1 e
      rfl)
    have hz : (Pi.π P i).app _ ((Pi.lift π).app _ z) = (π i).app _ z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π π i) _) z
    change SSet.IsColimitCylinder ((H.h ≫ Pi.lift π) ≫ Pi.π P i) _ at e'
    rwa [Category.assoc, Pi.lift_π, hH, hz] at e'
  · intro h
    refine SSet.IsColimitCylinder.of_pi hπ hk fun i ↦ ?_
    simpa only [Pi.lift_π] using h i

namespace MultiSimplex

variable {n : ℕ}

/-- The bar index is the category of cellular maps actively under `φ`, so its nerve is weakly
contractible. -/
theorem isWeakEquivalence_terminalFrom_nerve_barIndex {k : MultiSimplex n} (φ : one n ⟶ k) :
    IsWeakEquivalence (terminal.from (nerve (BarIndex φ)ᵒᵖ)) := by
  have : (barUnder φ).EssSurj := ⟨fun X ↦ ⟨op ⟨⟨X.obj.left.unop.obj⟩, X.obj.left.unop.property, by
    have hw : X.obj.hom.unop.left ≫ X.obj.left.unop.obj.hom = φ := Over.w X.obj.hom.unop
    rwa [eq_endsMap X.property] at hw⟩, ⟨(activeUnder _).ι.preimageIso
      (CostructuredArrow.isoMk (Iso.refl _) (Quiver.Hom.unop_inj (Over.OverMorphism.ext
        ((Category.comp_id _).trans (eq_endsMap X.property)))))⟩⟩⟩
  have : (barUnder φ).IsEquivalence := { }
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (barUnder φ)
    (isWeakEquivalence_terminalFrom_nerve_activeUnder _)

end MultiSimplex

/-- The cone point of a colimit cylinder is its value at the end. -/
theorem _root_.SSet.IsColimitCylinder.ι₁_eq_const {K X : SSet.{u}} {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (h : SSet.IsColimitCylinder k z) : SSet.ι₁ ≫ k = SSet.const z := by
  obtain ⟨H, hH, -⟩ := h.exists_homotopy
  exact (congrArg (SSet.ι₁ ≫ ·) hH).symm.trans H.h₁

variable {n : ℕ} {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- Composite algebras stay composite along maps of parameters if the values at the unit cell are
products of copies of that at the parameter `b` and bar constructions pushed to `b` are colimits. -/
theorem hasStableFamilies_of_segal {I : J → Type} {b : J} (π : ∀ a, I a → (a ⟶ b))
    (hq : ∀ a, SSet.Quasicategory ((F.obj a).obj (op (MultiSimplex.one n))))
    (hπ : ∀ a, SSet.IsCategoricalEquivalence_o
      (Pi.lift fun c : I a ↦ (F.map (π a c)).app (op (MultiSimplex.one n))))
    (hpush : ∀ {a : J} {k : MultiSimplex n}
      (t : NerveSection (nerveMap (Over.forget k).op) (F.obj a)),
      t.PreservesCocartesian (MultiSimplex.inert n) →
      (∀ c : I a, IsCompositeAlgebra (t.push (F.map (π a c)))) →
      ∀ (φ : MultiSimplex.one n ⟶ k) {x}, SSet.ι₁ ≫ barMap t φ = SSet.const x → ∀ g : a ⟶ b,
      SSet.IsColimitCylinder (barMap t φ ≫ (F.map g).app (op (MultiSimplex.one n)))
        (((F.map g).app (op (MultiSimplex.one n))).app _ x))
    (a : J) : HasStableFamilies F a := by
  intro v q s hs
  refine ⟨hs.1, hs.2.1, fun a' f v' g i r ↦ ?_⟩
  have halg := (hs.transport (𝟙 _) g (𝟙 q)).1 i r
  have hcomp := hs.2.2 (𝟙 _) g i r
  simp only [Functor.const_obj_map] at halg hcomp
  let t := (s.transport (𝟙 _) g (𝟙 q)).atVertex i r
  show IsCompositeAlgebra (t.push (F.map f))
  rw [isCompositeAlgebra_iff_cylinder] at hcomp ⊢
  intro φ x' hx'
  obtain ⟨x, hx⟩ := exists_ι₁_barMap t φ
  have := hq a; have := hq a'; have := hq b
  have hcell : ∀ c : I a, IsCompositeAlgebra (t.push (F.map (π a c))) :=
    fun c ↦ (isCompositeAlgebra_iff_cylinder _).2 fun ψ y hy ↦ by
      obtain ⟨y₀, hy₀⟩ := exists_ι₁_barMap t ψ
      rw [barMap_push] at hy ⊢
      obtain rfl := const_barIndex_injective (hy.symm.trans (by
        rw [reassoc_of% hy₀, SSet.const_comp]))
      exact (SSet.isColimitCylinder_iff_pi (hπ a) hy₀).1 (hcomp ψ _ hy₀) c
  rw [barMap_push] at hx' ⊢
  obtain rfl := const_barIndex_injective (hx'.symm.trans (by
    rw [reassoc_of% hx, SSet.const_comp]))
  refine (SSet.isColimitCylinder_iff_pi (hπ a') hx').2 fun c ↦ ?_
  have h := hpush t halg hcell φ hx (f ≫ π a' c)
  rw [F.map_comp, NatTrans.comp_app] at h
  exact h

end Canon
