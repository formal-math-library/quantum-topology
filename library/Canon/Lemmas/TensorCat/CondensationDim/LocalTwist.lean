import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.TensorCat.LocalModule.Braided

/-!
# The twist and the dimensions of local modules

Let `C` be a braided monoidal category with a twist `θ` and `A` a commutative algebra with
`θ_A = 𝟙`.  The twist of `C` is a twist `TensorCat.LocalMod.twistIso` of the local `A`-modules.
For a condensable algebra of a fusion category it is a ribbon structure as soon as `θ` is one,
for any choice of duals of local modules (`TensorCat.LocalMod.isRibbon_twistIso`), and the
dimension of a local module `M` satisfies `d_A(M) · d(A) = d(M)`
(`TensorCat.LocalMod.ribbonScalarDim_twistIso_mul`).  For the latter a dual `N` of `M` over `A` is
made a dual in `C`: the evaluation is that over `A` followed by a counit of `A`, and the
coevaluation is that over `A` followed by the splitting of `M ⊗ N ⟶ M ⊗_A N` by the copairing of
`A`; one zigzag identity is enough.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

/-- For a twist that is trivial on `A`, the twist commutes with the action on a local module. -/
theorem act_comp_twist_app {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A)
    (M : LocalMod A) : M.act ≫ θ.hom.app M.X = θ.hom.app M.X ▷ A ≫ M.act := by
  have h : M.act ≫ θ.hom.app M.X = θ.hom.app (M.X ⊗ A) ≫ M.act := θ.hom.naturality M.act
  rw [h, hθ M.X A, hA]
  erw [tensorHom_id]
  simp only [Category.assoc]
  erw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc, M.act_local]

/-- The twist of local modules given by a twist of `C` that is trivial on the algebra. -/
def twistIso {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) :
    𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A) :=
  NatIso.ofComponents (fun M => isoMk (θ.app M.X) (act_comp_twist_app hθ hA M))
    (fun f => hom_ext (θ.hom.naturality f.1))

/-- The twist of a local module is the twist of the underlying object. -/
theorem twistIso_app_val {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A)
    (M : LocalMod A) : ((twistIso hθ hA).hom.app M).1 = θ.hom.app M.X :=
  rfl

variable [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The twist of local modules is a twist for the tensor product over `A`. -/
theorem isTwist_twistIso {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) :
    IsTwist (twistIso (A := A) hθ hA) := by
  intro M N
  apply hom_ext
  rw [← cancel_epi (tensorπ M N)]
  have hnat : tensorπ M N ≫ θ.hom.app (M ⊗ N).X = θ.hom.app (M.X ⊗ N.X) ≫ tensorπ M N :=
    θ.hom.naturality (tensorπ M N)
  have h1 : tensorπ M N ≫ (β_ M N).hom.1 = (β_ M.X N.X).hom ≫ tensorπ N M :=
    tensorπ_braiding M N
  have h2 : tensorπ N M ≫ (β_ N M).hom.1 = (β_ N.X M.X).hom ≫ tensorπ M N :=
    tensorπ_braiding N M
  erw [comp_val, comp_val, reassoc_of% h1, reassoc_of% h2, tensorπ_tensorHom]
  change tensorπ M N ≫ θ.hom.app (M ⊗ N).X = _
  rw [hnat, hθ]
  simp only [Category.assoc]
  rfl

/-- The left action on the first factor is the left action on the tensor product. -/
theorem tensorπ_lact (M N : LocalMod A) :
    A ◁ tensorπ M N ≫ (β_ A (M ⊗ N).X).hom ≫ (M ⊗ N).act =
      (α_ A M.X N.X).inv ≫ ((β_ A M.X).hom ≫ M.act) ▷ N.X ≫ tensorπ M N :=
  (congrArg (A ◁ tensorπ M N ≫ ·) (tensor_actLeft M N).symm).trans (bimodπ_actLeft M N)

/-- A module map to the unit, on the projection, after the left action on the first factor is
multiplication by the algebra on the left. -/
theorem lact_tensorπ_comp {M N : LocalMod A} (h : M ⊗ N ⟶ 𝟙_ (LocalMod A)) :
    ((β_ A M.X).hom ≫ M.act) ▷ N.X ≫ tensorπ M N ≫ h.1 =
      (α_ A M.X N.X).hom ≫ A ◁ (tensorπ M N ≫ h.1) ≫ μ[A] := by
  have key : ∀ t : (M ⊗ N).X ⟶ A,
      ((β_ A (M ⊗ N).X).hom ≫ (M ⊗ N).act) ≫ t = A ◁ t ≫ μ[A] →
      ((β_ A M.X).hom ≫ M.act) ▷ N.X ≫ tensorπ M N ≫ t =
        (α_ A M.X N.X).hom ≫ A ◁ (tensorπ M N ≫ t) ≫ μ[A] := by
    intro t ht
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← ht]
    simp only [Category.assoc]
    rw [reassoc_of% tensorπ_lact M N]
    simp
  refine key h.1 ((hom_lact h).trans ?_)
  exact congrArg (A ◁ h.1 ≫ ·) (IsCommMonObj.mul_comm A)

/-- The morphism `M ⊗ N ⟶ M ⊗ N` that inserts a copairing `κ` of `A` and lets its two factors
act on the two modules. -/
def spread (κ : 𝟙_ C ⟶ A ⊗ A) (M N : LocalMod A) : M.X ⊗ N.X ⟶ M.X ⊗ N.X :=
  𝟙 _ ⊗≫ M.X ◁ κ ▷ N.X ⊗≫ (M.act ⊗ₘ ((β_ A N.X).hom ≫ N.act))

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- For a central `κ`, inserting it does not see which factor the algebra acts on. -/
theorem spread_condition {κ : 𝟙_ C ⟶ A ⊗ A}
    (hκ : (ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
      (λ_ A).inv ≫ κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) (M N : LocalMod A) :
    M.act ▷ N.X ≫ spread κ M N =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ spread κ M N := by
  have hL := lact_mul N
  generalize hl : (β_ A N.X).hom ≫ N.act = L at hL
  simp only [spread, hl]
  calc M.act ▷ N.X ≫ (𝟙 _ ⊗≫ M.X ◁ κ ▷ N.X ⊗≫ (M.act ⊗ₘ L))
      = 𝟙 _ ⊗≫ ((M.act ▷ 𝟙_ C ≫ M.X ◁ κ) ▷ N.X) ⊗≫ (M.act ⊗ₘ L) := by monoidal
    _ = 𝟙 _ ⊗≫ (M.X ⊗ A) ◁ κ ▷ N.X ⊗≫
          ((α_ (M.X ⊗ A) A A).inv ≫ (M.act ▷ A ≫ M.act) ▷ A) ▷ N.X ⊗≫ M.X ◁ L := by
      rw [← whisker_exchange, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ ((ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ N.X ⊗≫
          M.act ▷ A ▷ N.X ⊗≫ M.X ◁ L := by
      rw [(Iso.inv_comp_eq (α_ M.X A A)).1 M.act_mul.symm]
      monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ (κ ▷ (A ⊗ N.X)) ⊗≫ M.X ◁ A ◁ (μ[A] ▷ N.X) ⊗≫
          (M.act ▷ (A ⊗ N.X) ≫ M.X ◁ L) := by
      rw [hκ]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ (κ ▷ (A ⊗ N.X)) ⊗≫ M.X ◁ A ◁ (μ[A] ▷ N.X ≫ L) ⊗≫
          M.act ▷ N.X := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ (κ ▷ (A ⊗ N.X) ≫ (A ⊗ A) ◁ L) ⊗≫ M.X ◁ A ◁ L ⊗≫ M.act ▷ N.X := by
      rw [hL]; monoidal
    _ = (α_ M.X A N.X).hom ≫ M.X ◁ L ≫
          (𝟙 _ ⊗≫ M.X ◁ κ ▷ N.X ⊗≫ (M.act ⊗ₘ L)) := by
      rw [← whisker_exchange κ, MonoidalCategory.tensorHom_def']; monoidal

/-- Inserting `κ` with `κ ≫ μ = u ≫ η` and projecting is the projection, with the endomorphism
`u` of the unit object on it. -/
theorem spread_tensorπ (κ : 𝟙_ C ⟶ A ⊗ A) (u : 𝟙_ C ⟶ 𝟙_ C) (hκ : κ ≫ μ[A] = u ≫ η[A])
    (M N : LocalMod A) :
    spread κ M N ≫ tensorπ M N = ((ρ_ M.X).inv ≫ M.X ◁ u ≫ (ρ_ M.X).hom) ▷ N.X ≫ tensorπ M N := by
  have hc := tensorπ_condition M N
  simp only [spread]
  generalize (β_ A N.X).hom ≫ N.act = L at hc ⊢
  calc (𝟙 _ ⊗≫ M.X ◁ κ ▷ N.X ⊗≫ (M.act ⊗ₘ L)) ≫ tensorπ M N
      = 𝟙 _ ⊗≫ M.X ◁ κ ▷ N.X ⊗≫ M.act ▷ (A ⊗ N.X) ⊗≫ (M.X ◁ L ≫ tensorπ M N) := by
        rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ κ ▷ N.X ⊗≫
          ((α_ M.X A A).inv ≫ M.act ▷ A ≫ M.act) ▷ N.X ⊗≫ tensorπ M N := by
        rw [(Iso.inv_comp_eq (α_ M.X A N.X)).2 hc |>.symm]; monoidal
    _ = ((ρ_ M.X).inv ≫ M.X ◁ (κ ≫ μ[A]) ≫ M.act) ▷ N.X ≫ tensorπ M N := by
        rw [← M.act_mul]; monoidal
    _ = _ := by
        rw [hκ, MonoidalCategory.whiskerLeft_comp, Category.assoc, M.act_one]

section Key

variable {e : A ⟶ 𝟙_ C} {κ : 𝟙_ C ⟶ A ⊗ A}

/-- If `κ` is inverse to the form `μ ≫ e`, inserting it and closing the second module against a
third one by a module map to `A` and `e` is closing by that map and acting. -/
theorem spread_comp_closing
    (hzig : κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) = (λ_ A).hom ≫ (ρ_ A).inv)
    {M N K : LocalMod A} (h : N ⊗ K ⟶ 𝟙_ (LocalMod A)) :
    spread κ M N ▷ K.X ≫ (α_ M.X N.X K.X).hom ≫ M.X ◁ (tensorπ N K ≫ h.1 ≫ e) ≫
        (ρ_ M.X).hom =
      (α_ M.X N.X K.X).hom ≫ M.X ◁ (tensorπ N K ≫ h.1) ≫ M.act := by
  have key : ∀ t : N.X ⊗ K.X ⟶ A,
      ((β_ A N.X).hom ≫ N.act) ▷ K.X ≫ t = (α_ A N.X K.X).hom ≫ A ◁ t ≫ μ[A] →
      spread κ M N ▷ K.X ≫ (α_ M.X N.X K.X).hom ≫ M.X ◁ (t ≫ e) ≫ (ρ_ M.X).hom =
        (α_ M.X N.X K.X).hom ≫ M.X ◁ t ≫ M.act := by
    intro t hl
    simp only [spread]
    generalize (β_ A N.X).hom ≫ N.act = L at hl ⊢
    calc _ = 𝟙 _ ⊗≫ M.X ◁ κ ▷ (N.X ⊗ K.X) ⊗≫ M.act ▷ (A ⊗ (N.X ⊗ K.X)) ⊗≫
            M.X ◁ (L ▷ K.X ≫ t) ≫ M.X ◁ e ≫ (ρ_ M.X).hom := by
          rw [MonoidalCategory.tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ κ ▷ (N.X ⊗ K.X) ⊗≫
          (M.act ▷ (A ⊗ (N.X ⊗ K.X)) ≫ M.X ◁ A ◁ t) ⊗≫ M.X ◁ (μ[A] ≫ e) ⊗≫ 𝟙 _ := by
        rw [hl]; monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ (κ ▷ (N.X ⊗ K.X) ≫ (A ⊗ A) ◁ t) ⊗≫
          (M.act ▷ (A ⊗ A) ≫ M.X ◁ (μ[A] ≫ e)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ (𝟙_ C ◁ t) ⊗≫
          M.X ◁ (κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e)) ⊗≫ M.act := by
        rw [← whisker_exchange κ, ← whisker_exchange M.act]; monoidal
      _ = _ := by
        rw [hzig]; monoidal
  exact (congrArg (fun x => spread κ M N ▷ K.X ≫ (α_ M.X N.X K.X).hom ≫ M.X ◁ x ≫ (ρ_ M.X).hom)
    (Category.assoc (tensorπ N K) h.1 e).symm).trans (key _ (lact_tensorπ_comp h))

/-- **One zigzag identity in `C` from a zigzag identity over `A`.**  If `c` and `h` satisfy the
zigzag identity for `M` among local modules and `s` splits the projection of `M ⊗ N` by `κ`,
then `η ≫ c ≫ s` and `π ≫ h ≫ e` satisfy it in `C`. -/
theorem zigzag_forget
    (hzig : κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) = (λ_ A).hom ≫ (ρ_ A).inv)
    {M N : LocalMod A} (c : 𝟙_ (LocalMod A) ⟶ M ⊗ N) (h : N ⊗ M ⟶ 𝟙_ (LocalMod A))
    (hch : c ▷ M ≫ (α_ M N M).hom ≫ M ◁ h = (λ_ M).hom ≫ (ρ_ M).inv)
    (s : (M ⊗ N).X ⟶ M.X ⊗ N.X) (hs : tensorπ M N ≫ s = spread κ M N) :
    (η[A] ≫ c.1 ≫ s) ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ (tensorπ N M ≫ h.1 ≫ e) =
      (λ_ M.X).hom ≫ (ρ_ M.X).inv := by
  rw [← cancel_mono (ρ_ M.X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have key : s ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ (tensorπ N M ≫ h.1 ≫ e) ≫ (ρ_ M.X).hom =
      tensorπ (M ⊗ N) M ≫ ((α_ M N M).hom ≫ M ◁ h ≫ (ρ_ M).hom).1 := by
    rw [← cancel_epi (tensorπ M N ▷ M.X), ← comp_whiskerRight_assoc, hs,
      spread_comp_closing hzig h, comp_val, comp_val, tensorπ_associator_assoc,
      tensorπ_whiskerLeft_assoc, tensorπ_rightUnitor]
    erw [← MonoidalCategory.whiskerLeft_comp_assoc]
  have hloc : c ▷ M ≫ (α_ M N M).hom ≫ M ◁ h ≫ (ρ_ M).hom = (λ_ M).hom := by
    rw [reassoc_of% hch, Iso.inv_hom_id, Category.comp_id]
  simp only [comp_whiskerRight, Category.assoc]
  erw [comp_whiskerRight, Category.assoc, key]
  erw [← tensorπ_whiskerRight_assoc]
  rw [← comp_val, hloc]
  erw [tensorπ_leftUnitor]
  exact lact_one M

end Key

section Fusion

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C]

omit [MonoidalLinear k C] [IsFusion k C] in
/-- A module map to the unit module is determined by its composite with a counit for which the
form is non-degenerate. -/
theorem eq_of_comp_counit {e : A ⟶ 𝟙_ C}
    (hnd : ∀ {X : C} {x : X ⟶ A}, x ▷ A ≫ μ[A] ≫ e = 0 → x = 0)
    {P : LocalMod A} {f g : P ⟶ 𝟙_ (LocalMod A)} (h : f.1 ≫ e = g.1 ≫ e) : f = g := by
  have key : ∀ x : P.X ⟶ A, P.act ≫ x = x ▷ A ≫ μ[A] → x ≫ e = 0 → x = 0 := fun x hx hxe =>
    hnd (by rw [← reassoc_of% hx, hxe, comp_zero])
  apply hom_ext
  exact sub_eq_zero.1 (key (f - g).1 (f - g).2
    ((Preadditive.sub_comp f.1 g.1 e).trans (sub_eq_zero.2 h)))

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj A] [MonObj A]
  [Preadditive C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] [Linear k C] in
/-- For a ribbon structure, the twist slides through every morphism `N ⊗ M ⟶ 𝟙`. -/
theorem twist_whiskerRight_comp_of_isRibbon [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) {X Y : C} (e : Y ⊗ X ⟶ 𝟙_ C) :
    θ.hom.app Y ▷ X ≫ e = Y ◁ θ.hom.app X ≫ e := by
  let φ : Y ⟶ (Xᘁ : C) :=
    (ρ_ Y).inv ≫ Y ◁ η_ X (Xᘁ : C) ≫ (α_ Y X (Xᘁ : C)).inv ≫ e ▷ (Xᘁ : C) ≫ (λ_ _).hom
  have hφ : φ ▷ X ≫ ε_ X (Xᘁ : C) = e := by
    calc φ ▷ X ≫ ε_ X (Xᘁ : C)
        = 𝟙 _ ⊗≫ Y ◁ η_ X (Xᘁ : C) ▷ X ⊗≫ (e ▷ ((Xᘁ : C) ⊗ X) ≫ 𝟙_ C ◁ ε_ X (Xᘁ : C)) ⊗≫
            𝟙 _ := by
          simp only [φ]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ e := by
          rw [← whisker_exchange]; monoidal
      _ = e := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hn : θ.hom.app Y ≫ φ = φ ≫ θ.hom.app (Xᘁ : C) := (θ.hom.naturality φ).symm
  calc θ.hom.app Y ▷ X ≫ e = (θ.hom.app Y ≫ φ) ▷ X ≫ ε_ X (Xᘁ : C) := by
        rw [comp_whiskerRight, Category.assoc, hφ]
    _ = φ ▷ X ≫ θ.hom.app (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ : C) := by
        rw [hn, comp_whiskerRight, Category.assoc]
    _ = φ ▷ X ≫ (Xᘁ : C) ◁ θ.hom.app X ≫ ε_ X (Xᘁ : C) := by
        rw [hθ.whiskerRight_app_comp_evaluation]
    _ = Y ◁ θ.hom.app X ≫ φ ▷ X ≫ ε_ X (Xᘁ : C) := (whisker_exchange_assoc _ _ _).symm
    _ = _ := by rw [hφ]

/-- **The twist of local modules is a ribbon structure**, for any right duals of local modules,
when the twist of `C` is a ribbon structure. -/
theorem isRibbon_twistIso [RightRigidCategory C] [RightRigidCategory (LocalMod A)]
    (hA : IsCondensable k A) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hθA : θ.hom.app A = 𝟙 A) :
    IsRibbon (twistIso (A := A) hθ.1 hθA) := by
  refine ⟨isTwist_twistIso hθ.1 hθA, fun M => ?_⟩
  obtain ⟨e, he⟩ := hA.exists_counit
  have key : ∀ (N : LocalMod A) (g : M ⟶ M) (g' : N ⟶ N) (h : N ⊗ M ⟶ 𝟙_ (LocalMod A)),
      g.1 = θ.hom.app M.X → g'.1 = θ.hom.app N.X → g' ▷ M ≫ h = N ◁ g ≫ h := by
    intro N g g' h hg hg'
    refine eq_of_comp_counit (fun h => hA.eq_zero_of_comp_mul_comp he h) ?_
    rw [← cancel_epi (tensorπ N M), comp_val, comp_val]
    erw [Category.assoc, Category.assoc, tensorπ_whiskerRight_assoc, tensorπ_whiskerLeft_assoc,
      hg, hg']
    exact twist_whiskerRight_comp_of_isRibbon hθ _
  let f : M ⟶ M := (twistIso hθ.1 hθA).hom.app M
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := M) (X' := (Mᘁ : LocalMod A)) ?_
  exact (rightAdjointMate_comp_evaluation f).trans
    (key (Mᘁ : LocalMod A) f ((twistIso hθ.1 hθA).hom.app (Mᘁ : LocalMod A))
      (ε_ M (Mᘁ : LocalMod A))
      rfl rfl).symm

/-- **The dimension of a local module**: `d_A(M) · d(A) = d(M)` for the twist of local modules,
with any right duals of local modules. -/
theorem ribbonScalarDim_twistIso_mul [RightRigidCategory C] [RightRigidCategory (LocalMod A)]
    (hA : IsCondensable k A) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (hθA : θ.hom.app A = 𝟙 A)
    (hU : Function.Bijective (algebraMap k (End (𝟙_ (LocalMod A))))) (M : LocalMod A) :
    ribbonScalarDim k (twistIso hθ hθA) M * ribbonScalarDim k θ A = ribbonScalarDim k θ M.X := by
  obtain ⟨e, he⟩ := hA.exists_counit
  obtain ⟨κ, d, -, hκ, hcen, hzig⟩ := hA.exists_copairing he
  rw [hA.ribbonScalarDim_eq hθA he hκ hzig]
  let N : LocalMod A := (Mᘁ : LocalMod A)
  let s : (M ⊗ N).X ⟶ M.X ⊗ N.X := tensorDesc (spread κ M N) (spread_condition hcen M N)
  have hs : tensorπ M N ≫ s = spread κ M N := tensorπ_desc _ _
  have hd := ribbonDim_eq_of_zigzag θ _ _
    (zigzag_forget hzig (η_ M N) (ε_ M N) (ExactPairing.evaluation_coevaluation M N) s hs)
  have hπ : ∀ M N : LocalMod A, spread κ M N ≫ tensorπ M N = d • tensorπ M N := by
    intro M N
    rw [spread_tensorπ κ (d • 𝟙 _) (by rw [hκ, Linear.smul_comp, Category.id_comp])]
    simp [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
  have hmid : s ≫ θ.hom.app M.X ▷ N.X ≫ (β_ M.X N.X).hom ≫ tensorπ N M =
      d • ((twistIso hθ hθA).hom.app M ▷ N ≫ (β_ M N).hom).1 := by
    have key : ∀ g : M ⟶ M, g.1 = θ.hom.app M.X →
        tensorπ M N ≫ (g ▷ N ≫ (β_ M N).hom).1 =
          θ.hom.app M.X ▷ N.X ≫ (β_ M.X N.X).hom ≫ tensorπ N M := by
      intro g hg
      rw [comp_val, tensorπ_whiskerRight_assoc, hg]
      exact congrArg (θ.hom.app M.X ▷ N.X ≫ ·) (tensorπ_braiding M N)
    rw [← cancel_epi (tensorπ M N)]
    refine (reassoc_of% hs) _ |>.trans ?_
    refine Eq.trans ?_ (Linear.comp_smul ..).symm
    erw [← key ((twistIso hθ hθA).hom.app M) (twistIso_app_val hθ hθA M)]
    exact ((reassoc_of% hπ M N) _).trans (Linear.smul_comp ..)
  obtain ⟨a, ha⟩ := exists_smul_id_eq hU (ribbonDim (twistIso hθ hθA) M)
  have hloc : ribbonDim (twistIso hθ hθA) M =
      η_ M N ≫ (𝟙 M ≫ (twistIso hθ hθA).hom.app M) ▷ N ≫ (β_ M N).hom ≫ ε_ M N :=
    ribbonTrace_eq_of_exactPairing _ M N _
  rw [Category.id_comp] at hloc
  have hdim : ribbonDim θ M.X = d • (a • 𝟙 (𝟙_ C)) := by
    rw [hd]
    calc _ = η[A] ≫ (η_ M N).1 ≫
          (s ≫ θ.hom.app M.X ▷ N.X ≫ (β_ M.X N.X).hom ≫ tensorπ N M) ≫ (ε_ M N).1 ≫ e := by
          erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      _ = d • (η[A] ≫ (η_ M N ≫ (twistIso hθ hθA).hom.app M ▷ N ≫ (β_ M N).hom ≫
            ε_ M N).1 ≫ e) := by
          rw [hmid]
          simp only [comp_val]
          erw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
          simp only [Category.assoc]
          erw [Category.assoc, Category.assoc, Category.assoc]
      _ = d • (a • 𝟙 (𝟙_ C)) := by
          erw [← hloc, ← ha, smul_val]
          erw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, he]
  have h0 := id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))
  rw [ribbonScalarDim, ribbonScalarDim, hdim, ← ha,
    endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hU), smul_smul,
    endScalar_smul_id k h0, mul_comm]

end Fusion

end LocalMod

end TensorCat
