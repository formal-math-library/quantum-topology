import Canon.Lemmas.StatementNotions.Supercohomology.OddWords

/-!
# Isomorphisms among odd 2-morphisms

A 2-morphism with a parity is invertible if its 2-morphism to the target with a line is.  The
invertible ones are closed under composition, whiskering and tensor products.

## Main results

* `StatementNotions.OddHom.isIso_arrow`: 2-morphisms that are inverse to each other.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {i j l m : ι}

instance isIso_lineMul (x : X.toGrayCat.hom i j) {a b c : ZMod 2} (h : a + b = c) :
    IsIso (lineMul X F x h) := by
  unfold lineMul imageMul
  infer_instance

instance isIso_lineOne (x : X.toGrayCat.hom i j) : IsIso (lineOne X F x) := by
  unfold lineOne imageOne
  infer_instance

theorem isIso_of_comp {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} {L L' : b ⟶ b}
    {r r' : a ⟶ b} {η : f ⟶ g ≫ L} {θ : g ⟶ f ≫ L'} {μ : (f ≫ L') ≫ L ⟶ r} [IsIso μ]
    {ν : f ≫ L' ⟶ r'} (h : IsIso (η ≫ θ ▷ L ≫ μ)) (h' : IsIso (θ ≫ ν)) : IsIso η := by
  have h₃ : IsSplitMono θ :=
    ⟨⟨ν ≫ inv (θ ≫ ν), (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id _)⟩⟩
  have h₄ : IsSplitMono (θ ▷ L) :=
    ⟨⟨retraction θ ▷ L, by rw [← comp_whiskerRight, IsSplitMono.id, id_whiskerRight]⟩⟩
  have h₅ : Epi (θ ▷ L) := (epi_comp_iff_of_isIso _ μ).1 (epi_of_epi η _)
  have h₆ := isIso_of_epi_of_isSplitMono (θ ▷ L)
  exact IsIso.of_isIso_comp_right η (θ ▷ L ≫ μ)

namespace OddHom

variable {x y z : X.toGrayCat.hom i j} {f g h : OddArrow X F x y}

instance (η : OddHom f g) (θ : OddHom g h) [IsIso η.arrow] [IsIso θ.arrow] :
    IsIso (η.comp θ).arrow := by
  unfold comp
  infer_instance

instance : IsIso (OddHom.id f).arrow := by
  unfold OddHom.id
  infer_instance

instance (η : OddHom f g) [IsIso η.arrow] (q : y ⟶ z) : IsIso (η.whiskerRight q).arrow := by
  unfold whiskerRight
  infer_instance

instance (a : X.toGrayCat.hom l i) (η : OddHom f g) [IsIso η.arrow] :
    IsIso (η.tensorLeft a).arrow := by
  unfold tensorLeft
  infer_instance

instance (b : X.toGrayCat.hom j l) (η : OddHom f g) [IsIso η.arrow] :
    IsIso (η.tensorRight b).arrow := by
  unfold tensorRight
  infer_instance

instance {x' y' : X.toGrayCat.hom i j} {f' g' : OddArrow X F x' y'} (η : OddHom f g)
    [IsIso η.arrow] (hx : x = x') (hy : y = y')
    (hf : UniversalMonoid.word f.toHom = UniversalMonoid.word f'.toHom)
    (hg : UniversalMonoid.word g.toHom = UniversalMonoid.word g'.toHom) :
    IsIso (η.rename hx hy hf hg).arrow := by
  subst hx hy
  unfold rename
  infer_instance

/-- A 2-morphism with a parity that has an inverse. -/
theorem isIso_arrow {η : OddHom f g} {θ : OddHom g f} (h : η.comp θ = OddHom.id f)
    (h' : θ.comp η = OddHom.id g) : IsIso η.arrow := by
  have h₁ : IsIso (η.comp θ).arrow := h ▸ inferInstance
  have h₂ : IsIso (θ.comp η).arrow := h' ▸ inferInstance
  exact isIso_of_comp (r := f.toHom ≫ lineAt X F y (η.parity + θ.parity))
    (μ := (α_ _ _ _).hom ≫ f.toHom ◁ lineMul X F y (add_comm θ.parity η.parity)) h₁ h₂

end OddHom

end StatementNotions
