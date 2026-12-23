/-
The relative products of two monoidal bimodules are the bimodules equivalent to one of them.
-/
import Canon.Lemmas.TensorCat.CentralProduct.Existence
import Canon.Lemmas.TensorCat.KongZheng.RelativeUnique.Equivalent

/-!
# The relative products of two monoidal bimodules

* `TensorCat.CentralBimodule.exists_forall_relativeProduct_iff`: the relative products are the
  monoidal bimodules which are equivalent to one of them.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  ComparisonTheorems.MonoidalBimodule

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Image

variable {X Y : Type*} [Category* X] [MonoidalCategory X] [Category* Y] [MonoidalCategory Y]
  (F : X ⥤ Y) [F.Monoidal] {a b c x₀ x₁ x₂ x₃ : X}

private theorem map_whiskerRight {β : a ⟶ b} {m : b ⊗ c ⟶ x₃} {n : a ⊗ c ⟶ x₀} {s : x₀ ⟶ x₁}
    {t : x₁ ⟶ x₂} {r : x₂ ⟶ x₃} (h : β ▷ c ≫ m = n ≫ s ≫ t ≫ r) :
    F.map β ▷ F.obj c ≫ μ F b c ≫ F.map m =
      (μ F a c ≫ F.map n) ≫ F.map s ≫ F.map t ≫ F.map r := by
  rw [μ_natural_left_assoc, ← F.map_comp, h]
  simp

private theorem map_whiskerLeft {β : a ⟶ b} {m : c ⊗ b ⟶ x₃} {n : c ⊗ a ⟶ x₀} {s : x₀ ⟶ x₁}
    {t : x₁ ⟶ x₂} {r : x₂ ⟶ x₃} (h : c ◁ β ≫ m = n ≫ s ≫ t ≫ r) :
    F.obj c ◁ F.map β ≫ μ F c b ≫ F.map m =
      (μ F c a ≫ F.map n) ≫ F.map s ≫ F.map t ≫ F.map r := by
  rw [μ_natural_right_assoc, ← F.map_comp, h]
  simp

private theorem map_halfBraiding {f : a ⟶ b} {σ : b ⊗ c ⟶ c ⊗ b} {m : a ⊗ c ⟶ x₀} {s : x₀ ⟶ x₁}
    {d : x₁ ⟶ c ⊗ a} (h : f ▷ c ≫ σ = m ≫ s ≫ d ≫ c ◁ f) {y : Y} {g : F.obj b ⟶ y}
    {τ : y ⊗ F.obj c ⟶ F.obj c ⊗ y}
    (h' : g ▷ F.obj c ≫ τ = μ F b c ≫ F.map σ ≫ δ F c b ≫ F.obj c ◁ g) :
    (F.map f ≫ g) ▷ F.obj c ≫ τ =
      (μ F a c ≫ F.map m) ≫ F.map s ≫ (F.map d ≫ δ F c a) ≫ F.obj c ◁ (F.map f ≫ g) := by
  rw [comp_whiskerRight, Category.assoc, h', μ_natural_left_assoc, ← F.map_comp_assoc, h]
  simp

end Image

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  leftAction rightAction

variable {k : Type w} [Field k]

section Transport

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {P : CentralBimodule.{w, v, u} k A B} {Q : CentralBimodule.{w, v, u} k B C}
  {R R' : CentralBimodule.{w, v, u} k A C}

/-- Monoidal bimodules which are equivalent to a relative product are relative products. -/
theorem RelativeProduct.nonempty_of_isEquivalent (h : RelativeProduct P Q R)
    (e : R.IsEquivalent R') : Nonempty (RelativeProduct P Q R') := by
  obtain ⟨F, _, ⟨hF₁, hF₂, -, -, hF₃⟩, _, ε, hε, hb⟩ := e
  have hF : IsRightExactLinear k F := ⟨hF₁, hF₂, hF₃⟩
  let := h.monoidal
  let U := Functor.uncurry.obj h.balanced.functor
  let V := Functor.uncurry.obj (h.balanced.postcomp F hF).functor
  have hV {p p' : P.carrier × Q.carrier} (f : p ⟶ p') : V.map f = F.map (U.map f) :=
    (F.map_comp _ _).symm
  let i : U ⋙ F ≅ V := NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    rw [Iso.refl_hom, Iso.refl_hom, hV]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  let : V.Monoidal := .transport i
  have hi : NatTrans.IsMonoidal i.hom := Functor.Monoidal.natTransIsMonoidal_of_transport i
  have h1 (p : P.carrier × Q.carrier) : i.inv.app p = 𝟙 (F.obj (U.obj p)) := rfl
  have h2 (p : P.carrier × Q.carrier) : i.hom.app p = 𝟙 (F.obj (U.obj p)) := rfl
  have hμ (p p' : P.carrier × Q.carrier) :
      μ V p p' = μ F (U.obj p) (U.obj p') ≫ F.map (μ U p p') := by
    refine (Functor.Monoidal.transport_μ i p p').trans ?_
    rw [h1, h1, h2, Functor.LaxMonoidal.comp_μ]
    exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hδ (p p' : P.carrier × Q.carrier) :
      δ V p p' = F.map (δ U p p') ≫ δ F (U.obj p) (U.obj p') := by
    refine (Functor.Monoidal.transport_δ i p p').trans ?_
    rw [h1, h2, h2, Functor.OplaxMonoidal.comp_δ]
    exact (Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _))
  let q := (P.left ⋙ DrinfeldCenter.forget P.carrier).prod
    (Q.right ⋙ DrinfeldCenter.forget Q.carrier)
  let c : q ⋙ V ≅ R'.functor ⋙ DrinfeldCenter.forget R'.carrier :=
    Functor.isoWhiskerLeft q i.symm ≪≫ (Functor.associator q U F).symm ≪≫
      Functor.isoWhiskerRight h.centralIso F ≪≫ Functor.associator _ _ _ ≪≫ ε
  exact ⟨{
    balanced := h.balanced.postcomp F hF
    isRelativeDeligneProduct := h.isRelativeDeligneProduct.postcomp_of_isEquivalence F hF
    monoidal := inferInstanceAs V.Monoidal
    balancing_tensor_left x₁ x₂ b y₁ y₂ := by
      change F.map (h.balanced.balancing x₁ b y₁).hom ▷ F.obj (U.obj (x₂, y₂)) ≫
        μ V (x₁, b ⊙ₗ y₁) (x₂, y₂) = μ V (x₁ ⊙ᵣ b, y₁) (x₂, y₂) ≫ V.map (Prod.mkHom _ _) ≫
          F.map (h.balanced.balancing (x₁ ⊗ x₂) b (y₁ ⊗ y₂)).hom ≫ V.map (Prod.mkHom _ _)
      rw [hμ, hμ, hV, hV]
      exact map_whiskerRight F (h.balancing_tensor_left x₁ x₂ b y₁ y₂)
    balancing_tensor_right x₁ x₂ b y₁ y₂ := by
      change F.obj (U.obj (x₁, y₁)) ◁ F.map (h.balanced.balancing x₂ b y₂).hom ≫
        μ V (x₁, y₁) (x₂, b ⊙ₗ y₂) = μ V (x₁, y₁) (x₂ ⊙ᵣ b, y₂) ≫ V.map (Prod.mkHom _ _) ≫
          F.map (h.balanced.balancing (x₁ ⊗ x₂) b (y₁ ⊗ y₂)).hom ≫ V.map (Prod.mkHom _ _)
      rw [hμ, hμ, hV, hV]
      exact map_whiskerLeft F (h.balancing_tensor_right x₁ x₂ b y₁ y₂)
    centralIso := c
    centralIso_isMonoidal := by
      have := h.centralIso_isMonoidal
      dsimp only [c, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
        Functor.isoWhiskerLeft_hom]
      infer_instance
    centralIso_halfBraiding p x y := by
      have h3 : c.hom.app p = F.map (h.centralIso.hom.app p) ≫ ε.hom.app p :=
        (Category.id_comp _).trans
          ((Category.id_comp _).trans (congrArg (F.map _ ≫ ·) (Category.id_comp _)))
      change c.hom.app p ▷ F.obj (U.obj (x, y)) ≫ _ = μ V (q.obj p) (x, y) ≫
        V.map (Prod.mkHom _ _) ≫ δ V (x, y) (q.obj p) ≫ F.obj (U.obj (x, y)) ◁ c.hom.app p
      rw [hμ, hδ, hV, h3]
      exact map_halfBraiding F (h.centralIso_halfBraiding p x y) (hb p (U.obj (x, y))) }⟩

end Transport

variable {A : Type (max u v)} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] {B : Type (max u v)} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] {C : Type (max u v)} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- **The relative product of monoidal bimodules.**  Let `P` and `Q` be monoidal bimodules over a
finite braided category `B` with duals, whose carriers are finite monoidal categories.  Up to
equivalence there is exactly one such bimodule which is a relative product `P ⊠_B Q`. -/
theorem exists_forall_relativeProduct_iff [IsFiniteAbelian k B] (hB : Nonempty (RigidCategory B))
    (P : CentralBimodule.{w, v, max u v} k A B) (Q : CentralBimodule.{w, v, max u v} k B C)
    [IsFiniteMonoidal k P.carrier] [IsFiniteMonoidal k Q.carrier] :
    ∃ R : CentralBimodule.{w, v, max u v} k A C, IsFiniteMonoidal k R.carrier ∧
      ∀ R' : CentralBimodule.{w, v, max u v} k A C, IsFiniteMonoidal k R'.carrier →
        (Nonempty (RelativeProduct P Q R') ↔ R.IsEquivalent R') := by
  obtain ⟨R, hR, ⟨h⟩⟩ := exists_relativeProduct hB P Q
  exact ⟨R, hR, fun R' hR' => ⟨fun ⟨h'⟩ => RelativeProduct.isEquivalent_of_isRightExactBilinear
    hR.tensor_bilinear hR'.tensor_bilinear h h', h.nonempty_of_isEquivalent⟩⟩

end TensorCat.CentralBimodule
