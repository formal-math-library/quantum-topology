import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositionLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Componentwise
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Vertical

/-!
# Functors induced between horizontal composites of centred bimodules

A compatible componentwise balanced functor, cocontinuous in each variable, extends along a
horizontal composition to a functor of centred bimodules. In particular functors of centred
bimodules `M ⟶ M'` and `N ⟶ N'` induce one between horizontal composites of `M`, `N` and of
`M'`, `N'`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} {Z W : CenteredBimodule X Y}

namespace HorizontalComposition

variable (h : HorizontalComposition γ γ' M N Z) {R : ComponentwiseBalancedFunctor γ γ' M N W}
  {H : Z.carrier ⥤ W.carrier}

/-- Compatibility with comparisons for the left actions is decided on the pure tensors. -/
theorem isLeftCompatible_of_pure (hH : IsCocontinuousLinear k H) {x y : X.carrier}
    {J : ∀ z, x ⊙ₗ H.obj z ⟶ H.obj (x ⊙ₗ z)} {J' : ∀ z, y ⊙ₗ H.obj z ⟶ H.obj (y ⊙ₗ z)}
    (hJ : ∀ {z z'} (g : z ⟶ z'), x ⊴ₗ H.map g ≫ J z' = J z ≫ H.map (x ⊴ₗ g))
    (hJ' : ∀ {z z'} (g : z ⟶ z'), y ⊴ₗ H.map g ≫ J' z' = J' z ≫ H.map (y ⊴ₗ g)) {f : x ⟶ y}
    (hf : ∀ m n, f ⊵ₗ H.obj ((h.toFunctor.obj m).obj n) ≫ J' _ =
      J _ ≫ H.map (f ⊵ₗ ((h.toFunctor.obj m).obj n))) : IsLeftCompatible J J' f :=
  have := W.isLocallyPresentable
  fun z ↦ h.universal.hom_ext (hH.comp (W.isCocontinuousLinear_actionLeft x))
    ((Z.isCocontinuousLinear_actionLeft y).comp hH)
    (fun z ↦ (f ⊵ₗ H.obj z ≫ J' z : x ⊙ₗ H.obj z ⟶ H.obj (y ⊙ₗ z)))
    (fun z ↦ (J z ≫ H.map (f ⊵ₗ z) : x ⊙ₗ H.obj z ⟶ H.obj (y ⊙ₗ z)))
    (fun {z z'} g ↦ by
      change x ⊴ₗ H.map g ≫ f ⊵ₗ _ ≫ J' z' = (f ⊵ₗ _ ≫ J' z) ≫ H.map (y ⊴ₗ g)
      rw [Category.assoc, MonoidalLeftAction.action_exchange_assoc, hJ'])
    (fun {z z'} g ↦ by
      change x ⊴ₗ H.map g ≫ J z' ≫ _ = (J z ≫ _) ≫ H.map (y ⊴ₗ g)
      rw [Category.assoc, reassoc_of% (hJ g), ← H.map_comp, ← H.map_comp,
        MonoidalLeftAction.action_exchange]) hf z

/-- Compatibility with comparisons for the right actions is decided on the pure tensors. -/
theorem isRightCompatible_of_pure (hH : IsCocontinuousLinear k H) {x y : Y.carrier}
    {J : ∀ z, H.obj z ⊙ᵣ x ⟶ H.obj (z ⊙ᵣ x)} {J' : ∀ z, H.obj z ⊙ᵣ y ⟶ H.obj (z ⊙ᵣ y)}
    (hJ : ∀ {z z'} (g : z ⟶ z'), H.map g ⊵ᵣ x ≫ J z' = J z ≫ H.map (g ⊵ᵣ x))
    (hJ' : ∀ {z z'} (g : z ⟶ z'), H.map g ⊵ᵣ y ≫ J' z' = J' z ≫ H.map (g ⊵ᵣ y)) {f : x ⟶ y}
    (hf : ∀ m n, H.obj ((h.toFunctor.obj m).obj n) ⊴ᵣ f ≫ J' _ =
      J _ ≫ H.map (((h.toFunctor.obj m).obj n) ⊴ᵣ f)) : IsRightCompatible J J' f :=
  have := W.isLocallyPresentable
  fun z ↦ h.universal.hom_ext (hH.comp (W.isCocontinuousLinear_actionRight x))
    ((Z.isCocontinuousLinear_actionRight y).comp hH)
    (fun z ↦ (H.obj z ⊴ᵣ f ≫ J' z : H.obj z ⊙ᵣ x ⟶ H.obj (z ⊙ᵣ y)))
    (fun z ↦ (J z ≫ H.map (z ⊴ᵣ f) : H.obj z ⊙ᵣ x ⟶ H.obj (z ⊙ᵣ y)))
    (fun {z z'} g ↦ by
      change H.map g ⊵ᵣ x ≫ _ ⊴ᵣ f ≫ J' z' = (_ ⊴ᵣ f ≫ J' z) ≫ H.map (g ⊵ᵣ y)
      rw [Category.assoc, ← MonoidalRightAction.action_exchange_assoc, hJ'])
    (fun {z z'} g ↦ by
      change H.map g ⊵ᵣ x ≫ J z' ≫ _ = (J z ≫ _) ≫ H.map (g ⊵ᵣ y)
      rw [Category.assoc, reassoc_of% (hJ g), ← H.map_comp, ← H.map_comp,
        ← MonoidalRightAction.action_exchange]) hf z

variable (hH : IsCocontinuousLinear k H)
  (i : ∀ m n, H.obj ((h.toFunctor.obj m).obj n) ≅ (R.toFunctor.obj m).obj n)
  (i₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier),
    H.map ((h.toFunctor.map f).app n) ≫ (i m' n).hom = (i m n).hom ≫ (R.toFunctor.map f).app n)
  (i₂ : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n'),
    H.map ((h.toFunctor.obj m).map g) ≫ (i m n').hom = (i m n).hom ≫ (R.toFunctor.obj m).map g)
  (i₃ : ∀ (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
    H.map (h.balance m a n).hom ≫ (i m ((C₂.central.left.obj a).1 ⊙ₗ n)).hom =
      (i (m ⊙ᵣ (D₁.central.right.obj a).1) n).hom ≫ (R.balance m a n).hom)
  (hR : R.IsCompatible)

include hH i₁ i₂ i₃ hR

omit hR in
/-- The comparison of an extension with the action of an object from pairs on the left. -/
theorem exists_leftComparison (p : C₁.carrier × C₂.carrier) :
    ∃ J : H ⋙ MonoidalLeftAction.actionLeft W.carrier (γ.proj.obj p) ≅
        MonoidalLeftAction.actionLeft Z.carrier (γ.proj.obj p) ⋙ H,
      ∀ m n, J.hom.app ((h.toFunctor.obj m).obj n) ≫ H.map (h.leftIso p m n).hom ≫
        (i (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).hom =
          γ.proj.obj p ⊴ₗ (i m n).hom ≫ (R.leftIso p m n).hom := by
  let φ : ∀ m n, γ.proj.obj p ⊙ₗ H.obj ((h.toFunctor.obj m).obj n) ⟶
      H.obj (γ.proj.obj p ⊙ₗ (h.toFunctor.obj m).obj n) := fun m n ↦
    γ.proj.obj p ⊴ₗ (i m n).hom ≫ (R.leftIso p m n).hom ≫ (i (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).inv ≫
      H.map (h.leftIso p m n).inv
  have key : ∀ m n, φ m n ≫ H.map (h.leftIso p m n).hom ≫ (i (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).hom =
      γ.proj.obj p ⊴ₗ (i m n).hom ≫ (R.leftIso p m n).hom := fun m n ↦ by simp [φ]
  have := W.isLocallyPresentable
  obtain ⟨J, hJ⟩ := h.universal.exists_natIso
    (hH.comp (W.isCocontinuousLinear_actionLeft (γ.proj.obj p)))
    ((Z.isCocontinuousLinear_actionLeft (γ.proj.obj p)).comp hH) φ
    (fun {m m'} f n ↦ by
      change γ.proj.obj p ⊴ₗ H.map _ ≫ φ m' n = φ m n ≫ H.map (γ.proj.obj p ⊴ₗ _)
      rw [← cancel_mono (H.map (h.leftIso p m' n).hom ≫ (i _ _).hom), Category.assoc, key,
        Category.assoc, ← H.map_comp_assoc, h.leftIso_naturality_fst, H.map_comp_assoc, i₁,
        reassoc_of% (key m n), ← MonoidalLeftAction.actionHomRight_comp_assoc, i₁,
        MonoidalLeftAction.actionHomRight_comp_assoc, R.leftIso_naturality_fst])
    (fun m {n n'} g ↦ by
      change γ.proj.obj p ⊴ₗ H.map _ ≫ φ m n' = φ m n ≫ H.map (γ.proj.obj p ⊴ₗ _)
      rw [← cancel_mono (H.map (h.leftIso p m n').hom ≫ (i _ _).hom), Category.assoc, key,
        Category.assoc, ← H.map_comp_assoc, h.leftIso_naturality_snd, H.map_comp_assoc, i₂,
        reassoc_of% (key m n), ← MonoidalLeftAction.actionHomRight_comp_assoc, i₂,
        MonoidalLeftAction.actionHomRight_comp_assoc, R.leftIso_naturality_snd])
    (fun m a n ↦ by
      let r := (D₁.central.right.obj a).1
      let l := (C₂.central.left.obj a).1
      let σ : p.2 ⊙ₗ (l ⊙ₗ n) ≅ l ⊙ₗ (p.2 ⊙ₗ n) := (αₗ p.2 l n).symm ≪≫
        (MonoidalLeftAction.curriedAction C₂.carrier N.carrier |>.mapIso
          ((C₂.central.left.obj a).2.β p.2).symm).app n ≪≫ αₗ l p.2 n
      let b : (h.toFunctor.obj (m ⊙ᵣ r)).obj n ⟶ (h.toFunctor.obj m).obj (l ⊙ₗ n) :=
        (h.balance m a n).hom
      let b' : (h.toFunctor.obj ((p.1 ⊙ₗ m) ⊙ᵣ r)).obj (p.2 ⊙ₗ n) ⟶
        (h.toFunctor.obj (p.1 ⊙ₗ m)).obj (l ⊙ₗ (p.2 ⊙ₗ n)) := (h.balance _ a _).hom
      let c : (R.toFunctor.obj (m ⊙ᵣ r)).obj n ⟶ (R.toFunctor.obj m).obj (l ⊙ₗ n) :=
        (R.balance m a n).hom
      let c' : (R.toFunctor.obj ((p.1 ⊙ₗ m) ⊙ᵣ r)).obj (p.2 ⊙ₗ n) ⟶
        (R.toFunctor.obj (p.1 ⊙ₗ m)).obj (l ⊙ₗ (p.2 ⊙ₗ n)) := (R.balance _ a _).hom
      have e : γ.proj.obj p ⊴ₗ b ≫ (h.leftIso p m (l ⊙ₗ n)).hom ≫
          (h.toFunctor.obj _).map σ.hom = (h.leftIso p (m ⊙ᵣ r) n).hom ≫
          (h.toFunctor.map (BimoduleCategory.middle k p.1 m r).inv).app _ ≫ b' :=
        h.leftIso_balance p m a n
      have e' : γ.proj.obj p ⊴ₗ c ≫ (R.leftIso p m (l ⊙ₗ n)).hom ≫
          (R.toFunctor.obj _).map σ.hom = (R.leftIso p (m ⊙ᵣ r) n).hom ≫
          (R.toFunctor.map (BimoduleCategory.middle k p.1 m r).inv).app _ ≫ c' :=
        R.leftIso_balance p m a n
      have j : H.map b ≫ (i m (l ⊙ₗ n)).hom = (i (m ⊙ᵣ r) n).hom ≫ c := i₃ m a n
      have j' : H.map b' ≫ (i (p.1 ⊙ₗ m) (l ⊙ₗ (p.2 ⊙ₗ n))).hom =
          (i ((p.1 ⊙ₗ m) ⊙ᵣ r) (p.2 ⊙ₗ n)).hom ≫ c' := i₃ _ a _
      change γ.proj.obj p ⊴ₗ H.map b ≫ φ m (l ⊙ₗ n) =
        φ (m ⊙ᵣ r) n ≫ H.map (γ.proj.obj p ⊴ₗ b)
      rw [← cancel_mono (H.map (h.leftIso p m (l ⊙ₗ n)).hom ≫
        H.map ((h.toFunctor.obj _).map σ.hom) ≫ (i _ _).hom)]
      simp only [Category.assoc]
      conv_rhs => rw [← H.map_comp_assoc (h.leftIso p m (l ⊙ₗ n)).hom, ← H.map_comp_assoc, e]
      conv_lhs => rw [i₂, reassoc_of% key]
      simp only [H.map_comp, Category.assoc]
      rw [j', reassoc_of% i₁, reassoc_of% (key (m ⊙ᵣ r) n),
        ← MonoidalLeftAction.actionHomRight_comp_assoc, j,
        MonoidalLeftAction.actionHomRight_comp_assoc, e'])
    (fun m n ↦ by
      change IsIso (_ ⊴ₗ (i m n).hom ≫ (R.leftIso p m n).hom ≫ (i _ _).inv ≫ H.map _)
      infer_instance)
  exact ⟨J, fun m n ↦ by rw [hJ]; exact key m n⟩

/-- The comparisons with the left actions of objects from pairs give a linear structure over the
composite, compatible with the componentwise ones. -/
theorem exists_leftLinear_extension :
    ∃ μ : H.LeftLinear X.carrier, ∀ p m n,
      letI := μ
      μₗ H (γ.proj.obj p) ((h.toFunctor.obj m).obj n) ≫ H.map (h.leftIso p m n).hom ≫
        (i (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).hom =
          γ.proj.obj p ⊴ₗ (i m n).hom ≫ (R.leftIso p m n).hom := by
  have := W.isLocallyPresentable
  choose J hJ' using h.exists_leftComparison hH i i₁ i₂ i₃
  let j : ∀ p z, γ.proj.obj p ⊙ₗ H.obj z ⟶ H.obj (γ.proj.obj p ⊙ₗ z) := fun p z ↦ (J p).hom.app z
  have hJ : ∀ p m n, j p ((h.toFunctor.obj m).obj n) ≫ H.map (h.leftIso p m n).hom ≫
      (i (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).hom = γ.proj.obj p ⊴ₗ (i m n).hom ≫ (R.leftIso p m n).hom := hJ'
  have hnat : ∀ p {z z' : Z.carrier} (g : z ⟶ z'), γ.proj.obj p ⊴ₗ H.map g ≫ j p z' =
      j p z ≫ H.map (γ.proj.obj p ⊴ₗ g) := fun p _ _ g ↦ (J p).hom.naturality g
  have hmap : ∀ {p p' : C₁.carrier × C₂.carrier} (f : p ⟶ p'),
      IsLeftCompatible (j p) (j p') (γ.proj.map f) := fun {p p'} f ↦
    h.isLeftCompatible_of_pure hH (hnat p) (hnat p') fun m n ↦ by
      have e := h.leftIso_naturality f (𝟙 m) (𝟙 n)
      have e' := R.leftIso_naturality f (𝟙 m) (𝟙 n)
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalLeftAction.actionHom_id,
        Category.id_comp] at e e'
      rw [← cancel_mono (H.map (h.leftIso p' m n).hom ≫ (i _ _).hom)]
      simp only [Category.assoc, hJ]
      rw [← H.map_comp_assoc, e, H.map_comp_assoc, H.map_comp_assoc, i₂, reassoc_of% i₁,
        reassoc_of% (hJ p m n), ← MonoidalLeftAction.action_exchange_assoc, e']
  have hδ : ∀ p p', IsLeftCompatible (j (p ⊗ p'))
      (leftTensorComparison (j p) (j p')) (δ γ.proj p p') := fun p p' ↦
    h.isLeftCompatible_of_pure hH (hnat _) (fun {z z'} g ↦ by
      simp only [leftTensorComparison, MonoidalLeftAction.tensor_actionHomRight, Category.assoc,
        Iso.inv_hom_id_assoc, H.map_comp, Iso.map_inv_hom_id_assoc]
      rw [← MonoidalLeftAction.actionHomRight_comp_assoc (γ.proj.obj p), hnat,
        MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% (hnat p)]) fun m n ↦ by
      rw [← cancel_mono (H.map (αₗ (γ.proj.obj p) (γ.proj.obj p') _).hom ≫
        H.map (γ.proj.obj p ⊴ₗ (h.leftIso p' m n).hom) ≫
          H.map (h.leftIso p (p'.1 ⊙ₗ m) (p'.2 ⊙ₗ n)).hom ≫ (i _ _).hom)]
      simp only [leftTensorComparison, Category.assoc, Iso.map_inv_hom_id_assoc,
        ← reassoc_of% (hnat p), hJ, ← MonoidalLeftAction.actionHomRight_comp_assoc]
      conv_rhs => rw [← H.map_comp_assoc, ← H.map_comp_assoc, ← H.map_comp_assoc]
      simp only [Category.assoc]
      rw [← h.leftIso_assoc, H.map_comp_assoc, H.map_comp_assoc, i₂, reassoc_of% i₁]
      erw [reassoc_of% (hJ (p ⊗ p') m n), R.leftIso_assoc]
      simp [MonoidalLeftAction.action_exchange_assoc]
  have hη : IsLeftCompatible (j (𝟙_ _))
      (fun z ↦ (λₗ (H.obj z)).hom ≫ H.map (λₗ z).inv) (η γ.proj) :=
    h.isLeftCompatible_of_pure hH (hnat _)
      (fun {z z'} g ↦ by
        rw [← reassoc_of% MonoidalLeftAction.actionUnitIso_hom_naturality (H.map g), Category.assoc,
          ← H.map_comp, ← H.map_comp, MonoidalLeftAction.actionUnitIso_inv_naturality])
      fun m n ↦ by
      rw [← cancel_mono (H.map (λₗ _).hom ≫ (i m n).hom)]
      simp only [Category.assoc, Iso.map_inv_hom_id_assoc]
      rw [← H.map_comp_assoc, ← h.leftIso_unit, H.map_comp_assoc, H.map_comp_assoc, i₂,
        reassoc_of% i₁]
      erw [reassoc_of% (hJ (𝟙_ _) m n), R.leftIso_unit]
      rw [MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.actionUnitIso_hom_naturality]
  have hmid : ∀ a, IsLeftCompatible (j (C₁.rightFunctor.obj a, 𝟙_ C₂.carrier))
      (j (𝟙_ C₁.carrier, C₂.leftFunctor.obj a)) (γ.middle.hom.app a) := fun a ↦
    h.isLeftCompatible_of_pure hH (hnat _) (hnat _) fun m n ↦ by
      let l := C₂.leftFunctor.obj a
      let c := C₁.rightFunctor.obj a
      let r := D₁.rightFunctor.obj a
      let η' : c ⊙ₗ m ⟶ m ⊙ᵣ r := (M.centeredRight.iso a m).hom
      let b : (h.toFunctor.obj (m ⊙ᵣ r)).obj n ⟶ (h.toFunctor.obj m).obj (l ⊙ₗ n) :=
        (h.balance m a n).hom
      let b' : (R.toFunctor.obj (m ⊙ᵣ r)).obj n ⟶ (R.toFunctor.obj m).obj (l ⊙ₗ n) :=
        (R.balance m a n).hom
      have jb : H.map b ≫ (i m (l ⊙ₗ n)).hom = (i (m ⊙ᵣ r) n).hom ≫ b' := i₃ m a n
      let x := γ.proj.obj (c, 𝟙_ C₂.carrier)
      let y := γ.proj.obj (𝟙_ C₁.carrier, l)
      let u : x ⟶ y := γ.middle.hom.app a
      let L : x ⊙ₗ (h.toFunctor.obj m).obj n ⟶
          (h.toFunctor.obj (c ⊙ₗ m)).obj (𝟙_ C₂.carrier ⊙ₗ n) := (h.leftIso (c, 𝟙_ _) m n).hom
      let L' : y ⊙ₗ (h.toFunctor.obj m).obj n ⟶
          (h.toFunctor.obj (𝟙_ C₁.carrier ⊙ₗ m)).obj (l ⊙ₗ n) := (h.leftIso (𝟙_ _, l) m n).hom
      let P : x ⊙ₗ (R.toFunctor.obj m).obj n ⟶
          (R.toFunctor.obj (c ⊙ₗ m)).obj (𝟙_ C₂.carrier ⊙ₗ n) := (R.leftIso (c, 𝟙_ _) m n).hom
      let P' : y ⊙ₗ (R.toFunctor.obj m).obj n ⟶
          (R.toFunctor.obj (𝟙_ C₁.carrier ⊙ₗ m)).obj (l ⊙ₗ n) := (R.leftIso (𝟙_ _, l) m n).hom
      have e : L ≫ (h.toFunctor.map η').app _ ≫ (h.toFunctor.obj _).map (λₗ n).hom ≫ b =
          u ⊵ₗ _ ≫ L' ≫ (h.toFunctor.map (λₗ m).hom).app _ := h.leftIso_middle a m n
      have e' : P ≫ (R.toFunctor.map η').app _ ≫ (R.toFunctor.obj _).map (λₗ n).hom ≫ b' =
          u ⊵ₗ _ ≫ P' ≫ (R.toFunctor.map (λₗ m).hom).app _ := R.leftIso_middle a m n
      have k₁ : j (c, 𝟙_ C₂.carrier) _ ≫ H.map L ≫ (i (c ⊙ₗ m) (𝟙_ C₂.carrier ⊙ₗ n)).hom =
          x ⊴ₗ (i m n).hom ≫ P := hJ (c, 𝟙_ C₂.carrier) m n
      have k₂ : j (𝟙_ C₁.carrier, l) _ ≫ H.map L' ≫ (i (𝟙_ C₁.carrier ⊙ₗ m) (l ⊙ₗ n)).hom =
          y ⊴ₗ (i m n).hom ≫ P' := hJ (𝟙_ C₁.carrier, l) m n
      change u ⊵ₗ _ ≫ j (𝟙_ C₁.carrier, l) _ = j (c, 𝟙_ C₂.carrier) _ ≫ H.map (u ⊵ₗ _)
      rw [← cancel_mono (H.map L' ≫ H.map ((h.toFunctor.map (λₗ m).hom).app _) ≫ (i _ _).hom)]
      simp only [Category.assoc]
      conv_rhs => rw [← H.map_comp_assoc, ← H.map_comp_assoc, Category.assoc, ← e]
      simp only [H.map_comp, Category.assoc, i₁, reassoc_of% k₂]
      rw [jb, reassoc_of% i₂, reassoc_of% i₁, reassoc_of% k₁, e',
        MonoidalLeftAction.action_exchange_assoc]
  obtain ⟨μ, hμ⟩ := γ.exists_leftLinear hH (fun z ↦ Z.isCocontinuousLinear_left' z)
    (fun z ↦ W.isCocontinuousLinear_left' z) J hmap hδ hη hmid
  exact ⟨μ, fun p m n ↦ by rw [hμ]; exact hJ p m n⟩

omit hR in
/-- The comparison of an extension with the action of an object from pairs on the right. -/
theorem exists_rightComparison (q : D₁.carrier × D₂.carrier) :
    ∃ J : H ⋙ MonoidalRightAction.actionRight W.carrier (γ'.proj.obj q) ≅
        MonoidalRightAction.actionRight Z.carrier (γ'.proj.obj q) ⋙ H,
      ∀ m n, J.hom.app ((h.toFunctor.obj m).obj n) ≫ H.map (h.rightIso m n q).hom ≫
        (i (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).hom =
          (i m n).hom ⊵ᵣ γ'.proj.obj q ≫ (R.rightIso m n q).hom := by
  let φ : ∀ m n, H.obj ((h.toFunctor.obj m).obj n) ⊙ᵣ γ'.proj.obj q ⟶
      H.obj ((h.toFunctor.obj m).obj n ⊙ᵣ γ'.proj.obj q) := fun m n ↦
    (i m n).hom ⊵ᵣ γ'.proj.obj q ≫ (R.rightIso m n q).hom ≫ (i (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).inv ≫
      H.map (h.rightIso m n q).inv
  have key : ∀ m n, φ m n ≫ H.map (h.rightIso m n q).hom ≫ (i (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).hom =
      (i m n).hom ⊵ᵣ γ'.proj.obj q ≫ (R.rightIso m n q).hom := fun m n ↦ by simp [φ]
  have := W.isLocallyPresentable
  obtain ⟨J, hJ⟩ := h.universal.exists_natIso
    (hH.comp (W.isCocontinuousLinear_actionRight (γ'.proj.obj q)))
    ((Z.isCocontinuousLinear_actionRight (γ'.proj.obj q)).comp hH) φ
    (fun {m m'} f n ↦ by
      change H.map _ ⊵ᵣ γ'.proj.obj q ≫ φ m' n = φ m n ≫ H.map (_ ⊵ᵣ γ'.proj.obj q)
      rw [← cancel_mono (H.map (h.rightIso m' n q).hom ≫ (i _ _).hom), Category.assoc, key,
        Category.assoc, ← H.map_comp_assoc, h.rightIso_naturality_fst, H.map_comp_assoc, i₁,
        reassoc_of% (key m n), ← MonoidalRightAction.comp_actionHomLeft_assoc, i₁,
        MonoidalRightAction.comp_actionHomLeft_assoc, R.rightIso_naturality_fst])
    (fun m {n n'} g ↦ by
      change H.map _ ⊵ᵣ γ'.proj.obj q ≫ φ m n' = φ m n ≫ H.map (_ ⊵ᵣ γ'.proj.obj q)
      rw [← cancel_mono (H.map (h.rightIso m n' q).hom ≫ (i _ _).hom), Category.assoc, key,
        Category.assoc, ← H.map_comp_assoc, h.rightIso_naturality_snd, H.map_comp_assoc, i₂,
        reassoc_of% (key m n), ← MonoidalRightAction.comp_actionHomLeft_assoc, i₂,
        MonoidalRightAction.comp_actionHomLeft_assoc, R.rightIso_naturality_snd])
    (fun m a n ↦ by
      let r := (D₁.central.right.obj a).1
      let l := (C₂.central.left.obj a).1
      let ν := BimoduleCategory.middle k l n q.2
      let σ : (m ⊙ᵣ r) ⊙ᵣ q.1 ⟶ (m ⊙ᵣ q.1) ⊙ᵣ r :=
        (αᵣ m r q.1).inv ≫ m ⊴ᵣ ((D₁.central.right.obj a).2.β q.1).hom ≫ (αᵣ m q.1 r).hom
      let b : (h.toFunctor.obj (m ⊙ᵣ r)).obj n ⟶ (h.toFunctor.obj m).obj (l ⊙ₗ n) :=
        (h.balance m a n).hom
      let b' : (h.toFunctor.obj ((m ⊙ᵣ q.1) ⊙ᵣ r)).obj (n ⊙ᵣ q.2) ⟶
        (h.toFunctor.obj (m ⊙ᵣ q.1)).obj (l ⊙ₗ (n ⊙ᵣ q.2)) := (h.balance _ a _).hom
      let c : (R.toFunctor.obj (m ⊙ᵣ r)).obj n ⟶ (R.toFunctor.obj m).obj (l ⊙ₗ n) :=
        (R.balance m a n).hom
      let c' : (R.toFunctor.obj ((m ⊙ᵣ q.1) ⊙ᵣ r)).obj (n ⊙ᵣ q.2) ⟶
        (R.toFunctor.obj (m ⊙ᵣ q.1)).obj (l ⊙ₗ (n ⊙ᵣ q.2)) := (R.balance _ a _).hom
      have e : b ⊵ᵣ γ'.proj.obj q ≫ (h.rightIso m (l ⊙ₗ n) q).hom ≫
          (h.toFunctor.obj _).map ν.hom = (h.rightIso (m ⊙ᵣ r) n q).hom ≫
          (h.toFunctor.map σ).app _ ≫ b' := h.rightIso_balance m a n q
      have e' : c ⊵ᵣ γ'.proj.obj q ≫ (R.rightIso m (l ⊙ₗ n) q).hom ≫
          (R.toFunctor.obj _).map ν.hom = (R.rightIso (m ⊙ᵣ r) n q).hom ≫
          (R.toFunctor.map σ).app _ ≫ c' := R.rightIso_balance m a n q
      have jb : H.map b ≫ (i m (l ⊙ₗ n)).hom = (i (m ⊙ᵣ r) n).hom ≫ c := i₃ m a n
      have jb' : H.map b' ≫ (i (m ⊙ᵣ q.1) (l ⊙ₗ (n ⊙ᵣ q.2))).hom =
          (i ((m ⊙ᵣ q.1) ⊙ᵣ r) (n ⊙ᵣ q.2)).hom ≫ c' := i₃ _ a _
      change H.map b ⊵ᵣ γ'.proj.obj q ≫ φ m (l ⊙ₗ n) =
        φ (m ⊙ᵣ r) n ≫ H.map (b ⊵ᵣ γ'.proj.obj q)
      rw [← cancel_mono (H.map (h.rightIso m (l ⊙ₗ n) q).hom ≫
        H.map ((h.toFunctor.obj _).map ν.hom) ≫ (i _ _).hom)]
      simp only [Category.assoc]
      conv_rhs => rw [← H.map_comp_assoc (h.rightIso m (l ⊙ₗ n) q).hom, ← H.map_comp_assoc, e]
      conv_lhs => rw [i₂, reassoc_of% key]
      simp only [H.map_comp, Category.assoc]
      rw [jb', reassoc_of% i₁, reassoc_of% (key (m ⊙ᵣ r) n),
        ← MonoidalRightAction.comp_actionHomLeft_assoc, jb,
        MonoidalRightAction.comp_actionHomLeft_assoc, e'])
    (fun m n ↦ by
      change IsIso ((i m n).hom ⊵ᵣ _ ≫ (R.rightIso m n q).hom ≫ (i _ _).inv ≫ H.map _)
      infer_instance)
  exact ⟨J, fun m n ↦ by rw [hJ]; exact key m n⟩

/-- The comparisons with the right actions of objects from pairs give a linear structure over the
composite, compatible with the componentwise ones. -/
theorem exists_rightLinear_extension :
    ∃ μ : H.RightLinear Y.carrier, ∀ m n q,
      letI := μ
      μᵣ H ((h.toFunctor.obj m).obj n) (γ'.proj.obj q) ≫ H.map (h.rightIso m n q).hom ≫
        (i (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).hom =
          (i m n).hom ⊵ᵣ γ'.proj.obj q ≫ (R.rightIso m n q).hom := by
  have := W.isLocallyPresentable
  choose J hJ' using h.exists_rightComparison hH i i₁ i₂ i₃
  let j : ∀ q z, H.obj z ⊙ᵣ γ'.proj.obj q ⟶ H.obj (z ⊙ᵣ γ'.proj.obj q) :=
    fun q z ↦ (J q).hom.app z
  have hJ : ∀ q m n, j q ((h.toFunctor.obj m).obj n) ≫ H.map (h.rightIso m n q).hom ≫
      (i (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).hom =
        (i m n).hom ⊵ᵣ γ'.proj.obj q ≫ (R.rightIso m n q).hom := hJ'
  have hnat : ∀ q {z z' : Z.carrier} (g : z ⟶ z'), H.map g ⊵ᵣ γ'.proj.obj q ≫ j q z' =
      j q z ≫ H.map (g ⊵ᵣ γ'.proj.obj q) := fun q _ _ g ↦ (J q).hom.naturality g
  have hmap : ∀ {q q' : D₁.carrier × D₂.carrier} (f : q ⟶ q'),
      IsRightCompatible (j q) (j q') (γ'.proj.map f) := fun {q q'} f ↦
    h.isRightCompatible_of_pure hH (hnat q) (hnat q') fun m n ↦ by
      have e := h.rightIso_naturality (𝟙 m) (𝟙 n) f
      have e' := R.rightIso_naturality (𝟙 m) (𝟙 n) f
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app,
        MonoidalRightAction.id_actionHom, Category.id_comp] at e e'
      rw [← cancel_mono (H.map (h.rightIso m n q').hom ≫ (i _ _).hom)]
      simp only [Category.assoc, hJ]
      rw [← H.map_comp_assoc, e, H.map_comp_assoc, H.map_comp_assoc, i₂, reassoc_of% i₁,
        reassoc_of% (hJ q m n), MonoidalRightAction.action_exchange_assoc, e']
  have hδ : ∀ q q', IsRightCompatible (j (q ⊗ q'))
      (rightTensorComparison (j q) (j q')) (δ γ'.proj q q') := fun q q' ↦
    h.isRightCompatible_of_pure hH (hnat _) (fun {z z'} g ↦ by
      simp only [rightTensorComparison, MonoidalRightAction.actionHomLeft_tensor, Category.assoc,
        Iso.inv_hom_id_assoc, H.map_comp, Iso.map_inv_hom_id_assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hnat,
        MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% (hnat q')]) fun m n ↦ by
      rw [← cancel_mono (H.map (αᵣ _ (γ'.proj.obj q) (γ'.proj.obj q')).hom ≫
        H.map ((h.rightIso m n q).hom ⊵ᵣ γ'.proj.obj q') ≫
          H.map (h.rightIso (m ⊙ᵣ q.1) (n ⊙ᵣ q.2) q').hom ≫ (i _ _).hom)]
      simp only [rightTensorComparison, Category.assoc, Iso.map_inv_hom_id_assoc,
        ← reassoc_of% (hnat q'), hJ, ← MonoidalRightAction.comp_actionHomLeft_assoc]
      conv_rhs => rw [← H.map_comp_assoc, ← H.map_comp_assoc, ← H.map_comp_assoc]
      simp only [Category.assoc]
      rw [← h.rightIso_assoc, H.map_comp_assoc, H.map_comp_assoc, i₂, reassoc_of% i₁]
      erw [reassoc_of% (hJ (q ⊗ q') m n), R.rightIso_assoc]
      simp [← MonoidalRightAction.action_exchange_assoc]
  have hη : IsRightCompatible (j (𝟙_ _))
      (fun z ↦ (ρᵣ (H.obj z)).hom ≫ H.map (ρᵣ z).inv) (η γ'.proj) :=
    h.isRightCompatible_of_pure hH (hnat _)
      (fun {z z'} g ↦ by
        rw [← reassoc_of% MonoidalRightAction.actionUnitIso_hom_naturality (H.map g),
          Category.assoc, ← H.map_comp, ← H.map_comp,
          MonoidalRightAction.actionUnitIso_inv_naturality])
      fun m n ↦ by
      rw [← cancel_mono (H.map (ρᵣ _).hom ≫ (i m n).hom)]
      simp only [Category.assoc, Iso.map_inv_hom_id_assoc]
      rw [← H.map_comp_assoc, ← h.rightIso_unit, H.map_comp_assoc, H.map_comp_assoc, i₂,
        reassoc_of% i₁]
      erw [reassoc_of% (hJ (𝟙_ _) m n), R.rightIso_unit]
      rw [← MonoidalRightAction.action_exchange_assoc,
        MonoidalRightAction.actionUnitIso_hom_naturality]
  have hmid : ∀ a, IsRightCompatible (j (D₁.rightFunctor.obj a, 𝟙_ D₂.carrier))
      (j (𝟙_ D₁.carrier, D₂.leftFunctor.obj a)) (γ'.middle.hom.app a) := fun a ↦
    h.isRightCompatible_of_pure hH (hnat _) (hnat _) fun m n ↦ by
      let l := C₂.leftFunctor.obj a
      let d := D₂.leftFunctor.obj a
      let r := D₁.rightFunctor.obj a
      let η' : l ⊙ₗ n ⟶ n ⊙ᵣ d := (N.centeredLeft.iso a n).hom
      let b : (h.toFunctor.obj (m ⊙ᵣ r)).obj n ⟶ (h.toFunctor.obj m).obj (l ⊙ₗ n) :=
        (h.balance m a n).hom
      let b' : (R.toFunctor.obj (m ⊙ᵣ r)).obj n ⟶ (R.toFunctor.obj m).obj (l ⊙ₗ n) :=
        (R.balance m a n).hom
      have jb : H.map b ≫ (i m (l ⊙ₗ n)).hom = (i (m ⊙ᵣ r) n).hom ≫ b' := i₃ m a n
      let x := γ'.proj.obj (r, 𝟙_ D₂.carrier)
      let y := γ'.proj.obj (𝟙_ D₁.carrier, d)
      let u : x ⟶ y := γ'.middle.hom.app a
      let L : (h.toFunctor.obj m).obj n ⊙ᵣ x ⟶
          (h.toFunctor.obj (m ⊙ᵣ r)).obj (n ⊙ᵣ 𝟙_ D₂.carrier) := (h.rightIso m n (r, 𝟙_ _)).hom
      let L' : (h.toFunctor.obj m).obj n ⊙ᵣ y ⟶
          (h.toFunctor.obj (m ⊙ᵣ 𝟙_ D₁.carrier)).obj (n ⊙ᵣ d) := (h.rightIso m n (𝟙_ _, d)).hom
      let P : (R.toFunctor.obj m).obj n ⊙ᵣ x ⟶
          (R.toFunctor.obj (m ⊙ᵣ r)).obj (n ⊙ᵣ 𝟙_ D₂.carrier) := (R.rightIso m n (r, 𝟙_ _)).hom
      let P' : (R.toFunctor.obj m).obj n ⊙ᵣ y ⟶
          (R.toFunctor.obj (m ⊙ᵣ 𝟙_ D₁.carrier)).obj (n ⊙ᵣ d) := (R.rightIso m n (𝟙_ _, d)).hom
      have e : L ≫ (h.toFunctor.obj _).map (ρᵣ n).hom ≫ b ≫ (h.toFunctor.obj m).map η' =
          _ ⊴ᵣ u ≫ L' ≫ (h.toFunctor.map (ρᵣ m).hom).app _ := h.rightIso_middle a m n
      have e' : P ≫ (R.toFunctor.obj _).map (ρᵣ n).hom ≫ b' ≫ (R.toFunctor.obj m).map η' =
          _ ⊴ᵣ u ≫ P' ≫ (R.toFunctor.map (ρᵣ m).hom).app _ := R.rightIso_middle a m n
      have k₁ : j (r, 𝟙_ D₂.carrier) _ ≫ H.map L ≫ (i (m ⊙ᵣ r) (n ⊙ᵣ 𝟙_ D₂.carrier)).hom =
          (i m n).hom ⊵ᵣ x ≫ P := hJ (r, 𝟙_ D₂.carrier) m n
      have k₂ : j (𝟙_ D₁.carrier, d) _ ≫ H.map L' ≫ (i (m ⊙ᵣ 𝟙_ D₁.carrier) (n ⊙ᵣ d)).hom =
          (i m n).hom ⊵ᵣ y ≫ P' := hJ (𝟙_ D₁.carrier, d) m n
      change _ ⊴ᵣ u ≫ j (𝟙_ D₁.carrier, d) _ = j (r, 𝟙_ D₂.carrier) _ ≫ H.map (_ ⊴ᵣ u)
      rw [← cancel_mono (H.map L' ≫ H.map ((h.toFunctor.map (ρᵣ m).hom).app _) ≫ (i _ _).hom)]
      simp only [Category.assoc]
      conv_rhs => rw [← H.map_comp_assoc, ← H.map_comp_assoc, Category.assoc, ← e]
      simp only [H.map_comp, Category.assoc, i₁, reassoc_of% k₂]
      rw [i₂, reassoc_of% jb, reassoc_of% i₂, reassoc_of% k₁, e',
        ← MonoidalRightAction.action_exchange_assoc]
  obtain ⟨μ, hμ⟩ := γ'.exists_rightLinear hH (fun z ↦ Z.isCocontinuousLinear_right' z)
    (fun z ↦ W.isCocontinuousLinear_right' z) J hmap hδ hη hmid
  exact ⟨μ, fun m n q ↦ by rw [hμ]; exact hJ q m n⟩

omit hH i i₁ i₂ i₃ hR

/-- A compatible componentwise balanced functor, cocontinuous in each variable, extends along a
horizontal composition to a functor of centred bimodules, with an isomorphism on the pure tensors
that is natural and commutes with the balancings and the componentwise actions. -/
theorem exists_extension (hR₀ : IsCocontinuousBilinear k R.toFunctor) (hR : R.IsCompatible) :
    ∃ (G : CenteredBimodule.Hom Z W)
      (φ : ∀ m n, G.functor.toFunctor.obj ((h.toFunctor.obj m).obj n) ≅
        (R.toFunctor.obj m).obj n),
      (∀ {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) {n₁ n₂ : N.carrier} (g : n₁ ⟶ n₂),
        G.functor.toFunctor.map ((h.toFunctor.map f).app n₁ ≫ (h.toFunctor.obj m₂).map g) ≫
            (φ m₂ n₂).hom =
          (φ m₁ n₁).hom ≫ (R.toFunctor.map f).app n₁ ≫ (R.toFunctor.obj m₂).map g) ∧
      (∀ (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
        G.functor.toFunctor.map (h.balance m a n).hom ≫
            (φ m ((C₂.central.left.obj a).1 ⊙ₗ n)).hom =
          (φ (m ⊙ᵣ (D₁.central.right.obj a).1) n).hom ≫ (R.balance m a n).hom) ∧
      (∀ (p : C₁.carrier × C₂.carrier) (m : M.carrier) (n : N.carrier),
        μₗ G.functor.toFunctor (γ.proj.obj p) _ ≫
            G.functor.toFunctor.map (h.leftIso p m n).hom ≫ (φ (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).hom =
          γ.proj.obj p ⊴ₗ (φ m n).hom ≫ (R.leftIso p m n).hom) ∧
      ∀ (m : M.carrier) (n : N.carrier) (q : D₁.carrier × D₂.carrier),
        μᵣ G.functor.toFunctor _ (γ'.proj.obj q) ≫
            G.functor.toFunctor.map (h.rightIso m n q).hom ≫ (φ (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).hom =
          (φ m n).hom ⊵ᵣ γ'.proj.obj q ≫ (R.rightIso m n q).hom := by
  have := W.isLocallyPresentable
  obtain ⟨H, hH, i, i₁, i₂, i₃⟩ := h.universal.exists_extension R.toBalancedFunctor hR₀
  obtain ⟨_, hl⟩ := h.exists_leftLinear_extension hH i i₁ i₂ i₃ hR
  obtain ⟨_, hr⟩ := h.exists_rightLinear_extension hH i i₁ i₂ i₃ hR
  let _ := restrictRightAction C₁.rightFunctor C₁.carrier
  let _ := restrictLeftAction C₂.leftFunctor C₂.carrier
  let _ := restrictRightAction D₁.rightFunctor D₁.carrier
  let _ := restrictLeftAction D₂.leftFunctor D₂.carrier
  have hmid₀ : ∀ p q z,
      μₗ H (γ.proj.obj p) z ⊵ᵣ γ'.proj.obj q ≫ μᵣ H (γ.proj.obj p ⊙ₗ z) (γ'.proj.obj q) ≫
          H.map (BimoduleCategory.middle k (γ.proj.obj p) z (γ'.proj.obj q)).hom =
        (BimoduleCategory.middle k (γ.proj.obj p) (H.obj z) (γ'.proj.obj q)).hom ≫
          γ.proj.obj p ⊴ₗ μᵣ H z (γ'.proj.obj q) ≫
            μₗ H (γ.proj.obj p) (z ⊙ᵣ γ'.proj.obj q) := fun p q z ↦ by
    let x := γ.proj.obj p
    let y := γ'.proj.obj q
    refine h.universal.hom_ext
      ((hH.comp (W.isCocontinuousLinear_actionLeft x)).comp (W.isCocontinuousLinear_actionRight y))
      (((Z.isCocontinuousLinear_actionRight y).comp (Z.isCocontinuousLinear_actionLeft x)).comp hH)
      (fun z ↦ (μₗ H x z ⊵ᵣ y ≫ μᵣ H (x ⊙ₗ z) y ≫
        H.map (BimoduleCategory.middle k x z y).hom :
          (x ⊙ₗ H.obj z) ⊙ᵣ y ⟶ H.obj (x ⊙ₗ (z ⊙ᵣ y))))
      (fun z ↦ ((BimoduleCategory.middle k x (H.obj z) y).hom ≫ x ⊴ₗ μᵣ H z y ≫
        μₗ H x (z ⊙ᵣ y) : (x ⊙ₗ H.obj z) ⊙ᵣ y ⟶ H.obj (x ⊙ₗ (z ⊙ᵣ y))))
      (fun {z z'} g ↦ ?_) (fun {z z'} g ↦ ?_) (fun m n ↦ ?_) z
    · change (x ⊴ₗ H.map g) ⊵ᵣ y ≫ μₗ H x z' ⊵ᵣ y ≫ _ = (_ ≫ _) ≫ H.map (x ⊴ₗ (g ⊵ᵣ y))
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, μₗ_naturality_right,
        MonoidalRightAction.comp_actionHomLeft_assoc, μᵣ_naturality_left_assoc, Category.assoc,
        Category.assoc, ← H.map_comp, ← H.map_comp, BimoduleCategory.middle_naturality]
    · change (x ⊴ₗ H.map g) ⊵ᵣ y ≫ _ ≫ _ = (_ ≫ _) ≫ H.map (x ⊴ₗ (g ⊵ᵣ y))
      rw [reassoc_of% (BimoduleCategory.middle_naturality (k := k) x (H.map g) y),
        ← MonoidalLeftAction.actionHomRight_comp_assoc x, μᵣ_naturality_left,
        MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_naturality_right]
      simp only [Category.assoc]
    · change (_ : (x ⊙ₗ H.obj _) ⊙ᵣ y ⟶ H.obj (x ⊙ₗ (_ ⊙ᵣ y))) = _
      rw [← cancel_mono (H.map (x ⊴ₗ (h.rightIso m n q).hom) ≫
        H.map (h.leftIso p _ _).hom ≫ (i _ _).hom)]
      simp only [Category.assoc]
      conv_lhs => rw [← H.map_comp_assoc, ← H.map_comp_assoc, Category.assoc, ← h.actions_commute]
      simp only [H.map_comp, Category.assoc, x, y]
      rw [← μₗ_naturality_right_assoc, hl, ← MonoidalLeftAction.actionHomRight_comp_assoc,
        ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, hr, i₂,
        reassoc_of% i₁, ← μᵣ_naturality_left_assoc, reassoc_of% hr]
      simp only [← MonoidalRightAction.comp_actionHomLeft_assoc, hl]
      simp only [MonoidalRightAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.actionHomRight_comp_assoc, R.actions_commute,
        reassoc_of% BimoduleCategory.middle_naturality]
  have hmid₁ : ∀ p y z,
      μₗ H (γ.proj.obj p) z ⊵ᵣ y ≫ μᵣ H (γ.proj.obj p ⊙ₗ z) y ≫
          H.map (BimoduleCategory.middle k (γ.proj.obj p) z y).hom =
        (BimoduleCategory.middle k (γ.proj.obj p) (H.obj z) y).hom ≫
          γ.proj.obj p ⊴ₗ μᵣ H z y ≫ μₗ H (γ.proj.obj p) (z ⊙ᵣ y) := fun p y z ↦ by
    let x := γ.proj.obj p
    refine γ'.universal.hom_ext (W.isCocontinuousLinear_right' (x ⊙ₗ H.obj z))
      (((Z.isCocontinuousLinear_right' z).comp (Z.isCocontinuousLinear_actionLeft x)).comp hH)
      (fun y ↦ (μₗ H x z ⊵ᵣ y ≫ μᵣ H (x ⊙ₗ z) y ≫
        H.map (BimoduleCategory.middle k x z y).hom :
          (x ⊙ₗ H.obj z) ⊙ᵣ y ⟶ H.obj (x ⊙ₗ (z ⊙ᵣ y))))
      (fun y ↦ ((BimoduleCategory.middle k x (H.obj z) y).hom ≫ x ⊴ₗ μᵣ H z y ≫
        μₗ H x (z ⊙ᵣ y) : (x ⊙ₗ H.obj z) ⊙ᵣ y ⟶ H.obj (x ⊙ₗ (z ⊙ᵣ y))))
      (fun {y y'} g ↦ ?_) (fun {y y'} g ↦ ?_) (fun c d ↦ hmid₀ p (c, d) z) y
    · change (x ⊙ₗ H.obj z) ⊴ᵣ g ≫ μₗ H x z ⊵ᵣ y' ≫ _ = (_ ≫ _) ≫ H.map (x ⊴ₗ (z ⊴ᵣ g))
      rw [MonoidalRightAction.action_exchange_assoc, μᵣ_naturality_right_assoc, Category.assoc,
        Category.assoc, ← H.map_comp, ← H.map_comp, BimoduleCategory.middle_naturality_right]
    · change (x ⊙ₗ H.obj z) ⊴ᵣ g ≫ _ ≫ _ = (_ ≫ _) ≫ H.map (x ⊴ₗ (z ⊴ᵣ g))
      rw [reassoc_of% (BimoduleCategory.middle_naturality_right (k := k) x (H.obj z) g),
        ← MonoidalLeftAction.actionHomRight_comp_assoc x, μᵣ_naturality_right,
        MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_naturality_right]
      simp only [Category.assoc]
  have hmid : ∀ x z y, μₗ H x z ⊵ᵣ y ≫ μᵣ H (x ⊙ₗ z) y ≫
        H.map (BimoduleCategory.middle k x z y).hom =
      (BimoduleCategory.middle k x (H.obj z) y).hom ≫ x ⊴ₗ μᵣ H z y ≫ μₗ H x (z ⊙ᵣ y) :=
    fun x z y ↦ by
    refine γ.universal.hom_ext
      ((W.isCocontinuousLinear_left' (H.obj z)).comp (W.isCocontinuousLinear_actionRight y))
      ((Z.isCocontinuousLinear_left' (z ⊙ᵣ y)).comp hH)
      (fun x ↦ (μₗ H x z ⊵ᵣ y ≫ μᵣ H (x ⊙ₗ z) y ≫
        H.map (BimoduleCategory.middle k x z y).hom :
          (x ⊙ₗ H.obj z) ⊙ᵣ y ⟶ H.obj (x ⊙ₗ (z ⊙ᵣ y))))
      (fun x ↦ ((BimoduleCategory.middle k x (H.obj z) y).hom ≫ x ⊴ₗ μᵣ H z y ≫
        μₗ H x (z ⊙ᵣ y) : (x ⊙ₗ H.obj z) ⊙ᵣ y ⟶ H.obj (x ⊙ₗ (z ⊙ᵣ y))))
      (fun {x x'} g ↦ ?_) (fun {x x'} g ↦ ?_) (fun c d ↦ hmid₁ (c, d) y z) x
    · change (g ⊵ₗ H.obj z) ⊵ᵣ y ≫ μₗ H x' z ⊵ᵣ y ≫ _ = (_ ≫ _) ≫ H.map (g ⊵ₗ (z ⊙ᵣ y))
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, μₗ_naturality_left,
        MonoidalRightAction.comp_actionHomLeft_assoc, μᵣ_naturality_left_assoc, Category.assoc,
        Category.assoc, ← H.map_comp, ← H.map_comp, BimoduleCategory.middle_naturality_left]
    · change (g ⊵ₗ H.obj z) ⊵ᵣ y ≫ _ ≫ _ = (_ ≫ _) ≫ H.map (g ⊵ₗ (z ⊙ᵣ y))
      rw [reassoc_of% (BimoduleCategory.middle_naturality_left (k := k) g (H.obj z) y),
        ← MonoidalLeftAction.action_exchange_assoc, μₗ_naturality_left]
      simp only [Category.assoc]
  let G : BimoduleFunctor k X.carrier Y.carrier Z.carrier W.carrier :=
    { toFunctor := H
      rightExactLinear := hH.isRightExactLinear k
      leftLinear := inferInstance
      rightLinear := inferInstance
      μ_middle := hmid }
  have hcl : G.IsCentered Z.centeredLeft W.centeredLeft := fun a z ↦ by
    let x := X.leftFunctor.obj a
    let y := Y.leftFunctor.obj a
    let c := C₁.leftFunctor.obj a
    let d := D₁.leftFunctor.obj a
    let ζ₀ : ∀ z : Z.carrier, x ⊙ₗ z ⟶ z ⊙ᵣ y := fun z ↦ (Z.centeredLeft.iso a z).hom
    let θ₀ : ∀ z : W.carrier, x ⊙ₗ z ⟶ z ⊙ᵣ y := fun z ↦ (W.centeredLeft.iso a z).hom
    have hζ : ∀ {z z'} (f : z ⟶ z'), x ⊴ₗ f ≫ ζ₀ z' = ζ₀ z ≫ f ⊵ᵣ y :=
      fun f ↦ Z.centeredLeft.naturality_right a f
    have hθ : ∀ {z z'} (f : z ⟶ z'), x ⊴ₗ f ≫ θ₀ z' = θ₀ z ≫ f ⊵ᵣ y :=
      fun f ↦ W.centeredLeft.naturality_right a f
    refine h.universal.hom_ext (hH.comp (W.isCocontinuousLinear_actionLeft x))
      ((Z.isCocontinuousLinear_actionRight y).comp hH)
      (fun z ↦ (μₗ H x z ≫ H.map (ζ₀ z) : x ⊙ₗ H.obj z ⟶ H.obj (z ⊙ᵣ y)))
      (fun z ↦ (θ₀ (H.obj z) ≫ μᵣ H z y : x ⊙ₗ H.obj z ⟶ H.obj (z ⊙ᵣ y)))
      (fun {z z'} f ↦ ?_) (fun {z z'} f ↦ ?_) (fun m n ↦ ?_) z
    · change x ⊴ₗ H.map f ≫ μₗ H x z' ≫ _ = (μₗ H x z ≫ _) ≫ H.map (f ⊵ᵣ y)
      rw [μₗ_naturality_right_assoc, Category.assoc, ← H.map_comp, ← H.map_comp, hζ]
    · change x ⊴ₗ H.map f ≫ θ₀ _ ≫ _ = (θ₀ _ ≫ _) ≫ H.map (f ⊵ᵣ y)
      rw [reassoc_of% (hθ (H.map f)), μᵣ_naturality_left, Category.assoc]
    · let x' := γ.proj.obj (c, 𝟙_ C₂.carrier)
      let y' := γ'.proj.obj (d, 𝟙_ D₂.carrier)
      let g : x ⟶ x' := γ.leftIso.hom.app a
      let g' : y ⟶ y' := γ'.leftIso.hom.app a
      have : IsIso g' := inferInstanceAs (IsIso (γ'.leftIso.hom.app a))
      let P := (h.toFunctor.obj m).obj n
      let Q := (R.toFunctor.obj m).obj n
      let L : x' ⊙ₗ P ⟶ (h.toFunctor.obj (c ⊙ₗ m)).obj (𝟙_ C₂.carrier ⊙ₗ n) :=
        (h.leftIso (c, 𝟙_ _) m n).hom
      let L' : P ⊙ᵣ y' ⟶ (h.toFunctor.obj (m ⊙ᵣ d)).obj (n ⊙ᵣ 𝟙_ D₂.carrier) :=
        (h.rightIso m n (d, 𝟙_ _)).hom
      have : IsIso L' := inferInstanceAs (IsIso (h.rightIso m n (d, 𝟙_ D₂.carrier)).hom)
      let η' : c ⊙ₗ m ⟶ m ⊙ᵣ d := (M.centeredLeft.iso a m).hom
      let ζ := ζ₀ P
      let θ := θ₀ Q
      have e : ζ ≫ P ⊴ᵣ g' ≫ L' ≫ (h.toFunctor.obj _).map (ρᵣ n).hom =
          g ⊵ₗ P ≫ L ≫ (h.toFunctor.map η').app _ ≫ (h.toFunctor.obj _).map (λₗ n).hom :=
        h.centeredLeft a m n
      let T : x' ⊙ₗ Q ⟶ (R.toFunctor.obj (c ⊙ₗ m)).obj (𝟙_ C₂.carrier ⊙ₗ n) :=
        (R.leftIso (c, 𝟙_ _) m n).hom
      let T' : Q ⊙ᵣ y' ⟶ (R.toFunctor.obj (m ⊙ᵣ d)).obj (n ⊙ᵣ 𝟙_ D₂.carrier) :=
        (R.rightIso m n (d, 𝟙_ _)).hom
      have e' : θ ≫ Q ⊴ᵣ g' ≫ T' ≫ (R.toFunctor.obj _).map (ρᵣ n).hom =
          g ⊵ₗ Q ≫ T ≫ (R.toFunctor.map η').app _ ≫ (R.toFunctor.obj _).map (λₗ n).hom :=
        hR.centeredLeft a m n
      have eη : x ⊴ₗ (i m n).hom ≫ θ = θ₀ (H.obj P) ≫ (i m n).hom ⊵ᵣ y := hθ (i m n).hom
      have k₁ : μₗ H x' P ≫ H.map L ≫ (i (c ⊙ₗ m) (𝟙_ C₂.carrier ⊙ₗ n)).hom =
          x' ⊴ₗ (i m n).hom ≫ T := hl (c, 𝟙_ C₂.carrier) m n
      have k₂ : μᵣ H P y' ≫ H.map L' ≫ (i (m ⊙ᵣ d) (n ⊙ᵣ 𝟙_ D₂.carrier)).hom =
          (i m n).hom ⊵ᵣ y' ≫ T' := hr m n (d, 𝟙_ D₂.carrier)
      change μₗ H x P ≫ H.map ζ = θ₀ (H.obj P) ≫ μᵣ H P y
      rw [← cancel_mono (H.map (P ⊴ᵣ g') ≫ H.map L' ≫
        H.map ((h.toFunctor.obj _).map (ρᵣ n).hom) ≫ (i _ _).hom)]
      simp only [Category.assoc]
      conv_lhs => rw [← H.map_comp_assoc, ← H.map_comp_assoc, ← H.map_comp_assoc,
        Category.assoc, Category.assoc, e]
      conv_rhs => rw [i₂, ← μᵣ_naturality_right_assoc, reassoc_of% k₂,
        MonoidalRightAction.action_exchange_assoc, ← reassoc_of% eη, e']
      simp only [H.map_comp, Category.assoc]
      rw [← μₗ_naturality_left_assoc, i₂, reassoc_of% i₁, reassoc_of% k₁,
        ← MonoidalLeftAction.action_exchange_assoc]
  have hcr : G.IsCentered Z.centeredRight W.centeredRight := fun a z ↦ by
    let x := X.rightFunctor.obj a
    let y := Y.rightFunctor.obj a
    let c := C₂.rightFunctor.obj a
    let d := D₂.rightFunctor.obj a
    let ζ₀ : ∀ z : Z.carrier, x ⊙ₗ z ⟶ z ⊙ᵣ y := fun z ↦ (Z.centeredRight.iso a z).hom
    let θ₀ : ∀ z : W.carrier, x ⊙ₗ z ⟶ z ⊙ᵣ y := fun z ↦ (W.centeredRight.iso a z).hom
    have hζ : ∀ {z z'} (f : z ⟶ z'), x ⊴ₗ f ≫ ζ₀ z' = ζ₀ z ≫ f ⊵ᵣ y :=
      fun f ↦ Z.centeredRight.naturality_right a f
    have hθ : ∀ {z z'} (f : z ⟶ z'), x ⊴ₗ f ≫ θ₀ z' = θ₀ z ≫ f ⊵ᵣ y :=
      fun f ↦ W.centeredRight.naturality_right a f
    refine h.universal.hom_ext (hH.comp (W.isCocontinuousLinear_actionLeft x))
      ((Z.isCocontinuousLinear_actionRight y).comp hH)
      (fun z ↦ (μₗ H x z ≫ H.map (ζ₀ z) : x ⊙ₗ H.obj z ⟶ H.obj (z ⊙ᵣ y)))
      (fun z ↦ (θ₀ (H.obj z) ≫ μᵣ H z y : x ⊙ₗ H.obj z ⟶ H.obj (z ⊙ᵣ y)))
      (fun {z z'} f ↦ ?_) (fun {z z'} f ↦ ?_) (fun m n ↦ ?_) z
    · change x ⊴ₗ H.map f ≫ μₗ H x z' ≫ _ = (μₗ H x z ≫ _) ≫ H.map (f ⊵ᵣ y)
      rw [μₗ_naturality_right_assoc, Category.assoc, ← H.map_comp, ← H.map_comp, hζ]
    · change x ⊴ₗ H.map f ≫ θ₀ _ ≫ _ = (θ₀ _ ≫ _) ≫ H.map (f ⊵ᵣ y)
      rw [reassoc_of% (hθ (H.map f)), μᵣ_naturality_left, Category.assoc]
    · let x' := γ.proj.obj (𝟙_ C₁.carrier, c)
      let y' := γ'.proj.obj (𝟙_ D₁.carrier, d)
      let g : x ⟶ x' := γ.rightIso.hom.app a
      let g' : y ⟶ y' := γ'.rightIso.hom.app a
      have : IsIso g' := inferInstanceAs (IsIso (γ'.rightIso.hom.app a))
      let P := (h.toFunctor.obj m).obj n
      let Q := (R.toFunctor.obj m).obj n
      let L : x' ⊙ₗ P ⟶ (h.toFunctor.obj (𝟙_ C₁.carrier ⊙ₗ m)).obj (c ⊙ₗ n) :=
        (h.leftIso (𝟙_ _, c) m n).hom
      let L' : P ⊙ᵣ y' ⟶ (h.toFunctor.obj (m ⊙ᵣ 𝟙_ D₁.carrier)).obj (n ⊙ᵣ d) :=
        (h.rightIso m n (𝟙_ _, d)).hom
      have : IsIso L' := inferInstanceAs (IsIso (h.rightIso m n (𝟙_ D₁.carrier, d)).hom)
      let η' : c ⊙ₗ n ⟶ n ⊙ᵣ d := (N.centeredRight.iso a n).hom
      let ζ := ζ₀ P
      let θ := θ₀ Q
      have e : ζ ≫ P ⊴ᵣ g' ≫ L' ≫ (h.toFunctor.map (ρᵣ m).hom).app _ =
          g ⊵ₗ P ≫ L ≫ (h.toFunctor.obj _).map η' ≫ (h.toFunctor.map (λₗ m).hom).app _ :=
        h.centeredRight a m n
      let T : x' ⊙ₗ Q ⟶ (R.toFunctor.obj (𝟙_ C₁.carrier ⊙ₗ m)).obj (c ⊙ₗ n) :=
        (R.leftIso (𝟙_ _, c) m n).hom
      let T' : Q ⊙ᵣ y' ⟶ (R.toFunctor.obj (m ⊙ᵣ 𝟙_ D₁.carrier)).obj (n ⊙ᵣ d) :=
        (R.rightIso m n (𝟙_ _, d)).hom
      have e' : θ ≫ Q ⊴ᵣ g' ≫ T' ≫ (R.toFunctor.map (ρᵣ m).hom).app _ =
          g ⊵ₗ Q ≫ T ≫ (R.toFunctor.obj _).map η' ≫ (R.toFunctor.map (λₗ m).hom).app _ :=
        hR.centeredRight a m n
      have eη : x ⊴ₗ (i m n).hom ≫ θ = θ₀ (H.obj P) ≫ (i m n).hom ⊵ᵣ y := hθ (i m n).hom
      have k₁ : μₗ H x' P ≫ H.map L ≫ (i (𝟙_ C₁.carrier ⊙ₗ m) (c ⊙ₗ n)).hom =
          x' ⊴ₗ (i m n).hom ≫ T := hl (𝟙_ C₁.carrier, c) m n
      have k₂ : μᵣ H P y' ≫ H.map L' ≫ (i (m ⊙ᵣ 𝟙_ D₁.carrier) (n ⊙ᵣ d)).hom =
          (i m n).hom ⊵ᵣ y' ≫ T' := hr m n (𝟙_ D₁.carrier, d)
      change μₗ H x P ≫ H.map ζ = θ₀ (H.obj P) ≫ μᵣ H P y
      rw [← cancel_mono (H.map (P ⊴ᵣ g') ≫ H.map L' ≫
        H.map ((h.toFunctor.map (ρᵣ m).hom).app _) ≫ (i _ _).hom)]
      simp only [Category.assoc]
      conv_lhs => rw [← H.map_comp_assoc, ← H.map_comp_assoc, ← H.map_comp_assoc,
        Category.assoc, Category.assoc, e]
      conv_rhs => rw [i₁, ← μᵣ_naturality_right_assoc, reassoc_of% k₂,
        MonoidalRightAction.action_exchange_assoc, ← reassoc_of% eη, e']
      simp only [H.map_comp, Category.assoc]
      rw [← μₗ_naturality_left_assoc, i₁, reassoc_of% i₂, reassoc_of% k₁,
        ← MonoidalLeftAction.action_exchange_assoc]
  refine ⟨⟨G, hH.preservesColimits, hcl, hcr⟩, i, fun {m₁ m₂} f {n₁ n₂} g ↦ ?_, i₃, hl, hr⟩
  change H.map _ ≫ (i m₂ n₂).hom = _
  rw [H.map_comp, Category.assoc, i₂, reassoc_of% i₁]

end HorizontalComposition

/-- Functors of centred bimodules `M ⟶ M'` and `N ⟶ N'` induce one between horizontal
composites. -/
theorem exists_isHorizontallyInduced {M' : CenteredBimodule C₁ D₁} {N' : CenteredBimodule C₂ D₂}
    {Z' : CenteredBimodule X Y} (h : HorizontalComposition γ γ' M N Z)
    (h' : HorizontalComposition γ γ' M' N' Z') (F : CenteredBimodule.Hom M M')
    (G : CenteredBimodule.Hom N N') : ∃ H, IsHorizontallyInduced h h' F G H := by
  let R := h'.toComponentwiseBalancedFunctor.pullback F G
  have hR₀ : IsCocontinuousBilinear k R.toFunctor :=
    ⟨fun m ↦ G.isCocontinuousLinear.comp
        (h'.universal.isCocontinuousBilinear.cocontinuousLinear_left _),
      fun n ↦ F.isCocontinuousLinear.comp
        (h'.universal.isCocontinuousBilinear.cocontinuousLinear_right _)⟩
  obtain ⟨H, φ, hnat, hbal, hl, hr⟩ :=
    h.exists_extension hR₀ (h'.isCompatible.pullback F G)
  refine ⟨H, ⟨⟨φ, hnat, fun m a n ↦ ?_, hl, hr⟩⟩⟩
  let r := (D₁.central.right.obj a).1
  let l := (C₂.central.left.obj a).1
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hbal m a n)).trans
    ((Category.assoc _ _ _).trans (congrArg (fun t ↦ (φ (m ⊙ᵣ r) n).hom ≫ t) ?_)))
  exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    ((congrArg _ (((h'.toFunctor.obj _).map_comp _ _).symm.trans
      ((congrArg (h'.toFunctor.obj _).map
        (Functor.LeftLinear.μₗIso G.functor.toFunctor l n).hom_inv_id).trans
        ((h'.toFunctor.obj _).map_id _)))).trans (Category.comp_id _))))

end Canon
