import Canon.Lemmas.Supergeometry.Line.FermionProduct
import Canon.Supergeometry.EuclideanLine.Twist.Fermionic

/-!
# The fermionic twist up to isomorphism

A twist that is isomorphic to the fermionic twist is fermionic, and isomorphic twists have the same
tensor products and powers.

## Main definitions

* `Supermanifold.Fermion.congr`: the spinors and the vacua of an isomorphic twist.
* `Supermanifold.FermionicPowers.congr`: the powers of the fermionic twist up to isomorphism.

## Main results

* `Supermanifold.FermionicPowers.IsProduct.congr`, `Supermanifold.FermionicPowers.IsPower.congr`
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf LineBordism.Over

section

variable {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} {A₀ A₀' A₁ A₁' V V' : Type u}
  [AddCommGroup A₀] [Module ℝ A₀] [AddCommGroup A₀'] [Module ℝ A₀'] [AddCommGroup A₁] [Module ℝ A₁]
  [AddCommGroup A₁'] [Module ℝ A₁'] [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  {m₀ : A₀ →ₗ[ℝ] A₀ →ₗ[ℝ] A₀} {m₀' : A₀' →ₗ[ℝ] A₀' →ₗ[ℝ] A₀'} {e₀ : A₀} {j₀ : Y₀.Spinor →ₗ[ℝ] A₀}
  {m₁ : A₁ →ₗ[ℝ] A₁ →ₗ[ℝ] A₁} {m₁' : A₁' →ₗ[ℝ] A₁' →ₗ[ℝ] A₁'} {e₁ : A₁} {j₁ : Y₁.Spinor →ₗ[ℝ] A₁}
  {l : A₁ →ₗ[ℝ] V →ₗ[ℝ] V} {l' : A₁' →ₗ[ℝ] V' →ₗ[ℝ] V'} {r : V →ₗ[ℝ] A₀ →ₗ[ℝ] V}
  {r' : V' →ₗ[ℝ] A₀' →ₗ[ℝ] V'}

/-- An algebra that is isomorphic to the Clifford algebra of the spinors is one. -/
theorem LineObject.IsCliffordAlgebra.congr (h : Y₀.IsCliffordAlgebra m₀ e₀ j₀) (f : A₀ ≃ₗ[ℝ] A₀')
    (hf : ∀ x y, f (m₀ x y) = m₀' (f x) (f y)) :
    Y₀.IsCliffordAlgebra m₀' (f e₀) (f.toLinearMap ∘ₗ j₀) := by
  obtain ⟨Q, φ, hQ, h₁, hm, hj⟩ := h
  exact ⟨Q, φ.trans f, hQ, congrArg f h₁, fun x y => (congrArg f (hm x y)).trans (hf _ _),
    fun a => congrArg f (hj a)⟩

/-- A bimodule that is isomorphic to the Fock module of a bordism is one. -/
theorem LineBordism.IsFockModule.congr {B : LineBordism Y₀ Y₁} {k : ℕ}
    {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] V}
    (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) (f₀ : A₀ ≃ₗ[ℝ] A₀') (f₁ : A₁ ≃ₗ[ℝ] A₁')
    (f : V ≃ₗ[ℝ] V') (h₀ : ∀ x y, f₀ (m₀ x y) = m₀' (f₀ x) (f₀ y))
    (h₁ : ∀ x y, f₁ (m₁ x y) = m₁' (f₁ x) (f₁ y)) (hl : ∀ a x, f (l a x) = l' (f₁ a) (f x))
    (hr : ∀ x a, f (r x a) = r' (f x) (f₀ a)) :
    B.IsFockModule m₀' (f₀ e₀) (f₀.toLinearMap ∘ₗ j₀) m₁' (f₁ e₁) (f₁.toLinearMap ∘ₗ j₁) l' r'
      (f.toLinearMap ∘ₗ v) := by
  obtain ⟨hA₀, hA₁, hk, ⟨b₁, b₂, b₃, b₄⟩, hv, hu⟩ := h
  refine ⟨hA₀.congr f₀ h₀, hA₁.congr f₁ h₁, hk, ⟨?_, ?_, ?_, ?_⟩, fun d a₁ a₀ ha => ?_, ?_⟩
  · refine f.surjective.forall.2 fun x => ?_
    rw [← hl, ← hr, (b₁ x).1, (b₁ x).2]
    exact ⟨rfl, rfl⟩
  · refine f₁.surjective.forall.2 fun a => f₁.surjective.forall.2 fun b => f.surjective.forall.2
      fun x => ?_
    rw [← h₁, ← hl, ← hl, ← hl, b₂]
  · refine f.surjective.forall.2 fun x => f₀.surjective.forall.2 fun a => f₀.surjective.forall.2
      fun b => ?_
    rw [← h₀, ← hr, ← hr, ← hr, b₃]
  · refine f₁.surjective.forall.2 fun a => f.surjective.forall.2 fun x => f₀.surjective.forall.2
      fun b => ?_
    rw [← hr, ← hl, ← hl, ← hr, b₄]
  · exact (hl _ _).symm.trans ((congrArg f (hv d a₁ a₀ ha)).trans ((map_zsmul f _ _).trans
      (congrArg (_ • ·) (hr _ _))))
  · intro W _ _ l'' r'' ⟨c₁, c₂, c₃, c₄⟩ w hw
    obtain ⟨M, ⟨k₁, k₂, k₃⟩, hM⟩ := hu (l''.comp f₁.toLinearMap) (r''.compl₂ f₀.toLinearMap)
      ⟨c₁, fun a b x => (congrArg (l'' · x) (h₁ a b)).trans (c₂ _ _ x),
        fun x a b => (congrArg (r'' x) (h₀ a b)).trans (c₃ x _ _), fun a x b => c₄ _ x _⟩ w hw
    have e (x) : (M.comp f.symm.toLinearMap) (f x) = M x := congrArg M (f.symm_apply_apply x)
    refine ⟨M.comp f.symm.toLinearMap, ⟨?_, ?_, fun d => (e _).trans (k₃ d)⟩, fun N hN => ?_⟩
    · exact f₁.surjective.forall.2 fun a => f.surjective.forall.2 fun x =>
        (congrArg _ (hl a x).symm).trans ((e _).trans ((k₁ a x).trans (congrArg _ (e x).symm)))
    · exact f.surjective.forall.2 fun x => f₀.surjective.forall.2 fun a =>
        (congrArg _ (hr x a).symm).trans ((e _).trans ((k₂ x a).trans
          (congrArg (r'' · _) (e x).symm)))
    · have := hM (N.comp f.toLinearMap) ⟨fun a x => (congrArg N (hl a x)).trans (hN.1 _ _),
        fun x a => (congrArg N (hr x a)).trans (hN.2.1 _ _), hN.2.2⟩
      exact LinearMap.ext (f.surjective.forall.2 fun x =>
        (congrArg (· x) this).trans (e x).symm)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {K : ModelWithCorners ℝ E H} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold K ∞ Z] [T2Space Z] [SecondCountableTopology Z]

/-- An isomorphism of twists on the sections over a bordism. -/
def LineTwist.Iso.sectionsEquiv {T T' : LineTwist K Z} (θ : T.Iso T') {S : Supermanifold.{u}}
    {A₀ A₁ : LineObject.Over K Z S} (B : LineBordism.Over A₀ A₁) (U : Opens S.space) :
    (T.obj B).sections U ≃ₗ[ℝ] (T'.obj B).sections U :=
  .ofLinearMap ((θ.hom B).app U) ((θ.inv B).app U) (LinearMap.ext (θ.hom_inv B U))
    (LinearMap.ext (θ.inv_hom B U))

end

variable {T T' P T₁ T₁' P₁ : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}}

/-- A twist that is isomorphic to the fermionic twist is fermionic, with the images of the spinors
and of the vacua. -/
def Fermion.congr (F : Fermion T) (θ : T.Iso T') : Fermion T' where
  spinor hS A := (θ.sectionsEquiv (refl A) ⊤).toLinearMap ∘ₗ F.spinor hS A
  vacuum hS _ _ B k hk := (θ.sectionsEquiv B ⊤).toLinearMap ∘ₗ F.vacuum hS B k hk
  hasDegree_spinor hS A a := θ.hasDegree_hom (F.hasDegree_spinor hS A a)
  hasDegree_vacuum hS _ _ B k hk d := θ.hasDegree_hom (F.hasDegree_vacuum hS B k hk d)
  isCliffordAlgebra hS A m hm := θ.hom_one A ▸
    (F.isCliffordAlgebra hS m hm).congr (θ.sectionsEquiv (refl A) ⊤) (θ.hom_glue m ⊤)
  bijective_vacuum hS _ _ B h₀ h₁ k hk :=
    (θ.sectionsEquiv B ⊤).bijective.comp (F.bijective_vacuum hS B h₀ h₁ k hk)
  isFockModule hS A₀ A₁ B m₀ m₁ l r h₀ h₁ h₂ h₃ k hk := θ.hom_one A₀ ▸ θ.hom_one A₁ ▸
    (F.isFockModule hS m₀ m₁ l r h₀ h₁ h₂ h₃ k hk).congr (θ.sectionsEquiv (refl A₀) ⊤)
      (θ.sectionsEquiv (refl A₁) ⊤) (θ.sectionsEquiv B ⊤) (θ.hom_glue m₀ ⊤) (θ.hom_glue m₁ ⊤)
      (θ.hom_glue l ⊤) (θ.hom_glue r ⊤)
  map_spinor hS' hS _ _ _ φ U b a a' h h' :=
    (θ.hom_map φ ⊤ _).symm.trans (congrArg _ (F.map_spinor hS' hS φ U b a a' h h'))
  union_spinor hS A A' A'' w U b a a' a'' h h₁ h₂ :=
    (congrArg ((θ.hom _).app ⊤) (F.union_spinor hS w U b a a' a'' h h₁ h₂)).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·)
        ((θ.hom_union w ⊤ _ _).trans (congrArg _ (θ.hom_one A')))
        ((θ.hom_union w ⊤ _ _).trans (congrArg ((T'.union w).app ⊤ · _) (θ.hom_one A)))))
  map_vacuum hS' hS _ _ _ _ _ _ _ φ k hk' hk p hp d :=
    (θ.hom_map φ ⊤ _).symm.trans (congrArg _ (F.map_vacuum hS' hS φ k hk' hk p hp d))
  union_vacuum hS _ _ _ _ _ _ _ _ _ w k l hB hC hD p q h d₁ d₂ d hd :=
    (θ.hom_union w ⊤ _ _).symm.trans
      (congrArg _ (F.union_vacuum hS w k l hB hC hD p q h d₁ d₂ d hd))
  glue_vacuum hS A₀ A₁ A₂ B₁ B₂ B g l m hl hm k h₁ h₂ hk b d hd := by
    refine Eq.trans ?_ (congrArg ((θ.hom B).app ⊤) (F.glue_vacuum hS g l m hl hm k h₁ h₂ hk b d
      fun a a' M ha hM => hd a a' M ha fun i j => ?_))
    · exact (congrArg _ (List.foldr_hom ((θ.hom B₁).app ⊤) fun a x =>
        (θ.hom_glue l ⊤ (F.spinor hS A₁ a) x).symm)).trans (θ.hom_glue g ⊤ _ _).symm
    · refine (congrArg₂ (· + ·) (θ.hom_glue m ⊤ _ _).symm (θ.hom_glue m ⊤ _ _).symm).trans
        ((map_add ((θ.hom _).app ⊤) _ _).symm.trans ((congrArg _ (hM i j)).trans ?_))
      exact (map_smul _ _ _).trans (congrArg _ (θ.hom_one A₁))

/-- An isomorphism takes a free generator to a free generator. -/
theorem ModuleSheaf.IsFreeOn.map {S : Supermanifold.{u}} {V W : ModuleSheaf S}
    {v : V.sections ⊤} (h : V.IsFreeOn v) {L : Operator V W} {L' : Operator W V}
    (hL : ∀ U x, L'.app U (L.app U x) = x) (hL' : ∀ U x, L.app U (L'.app U x) = x) :
    W.IsFreeOn (L.app ⊤ v) := fun U => by
  let := functionsTopology S U
  let e : V.sections U ≃ₜ W.sections U :=
    { toFun := L.app U, invFun := L'.app U, left_inv := hL U, right_inv := hL' U
      continuous_toFun := L.continuous U, continuous_invFun := L'.continuous U }
  refine (congrArg IsHomeomorph (funext fun a => ?_)).mp (e.isHomeomorph.comp (h U))
  exact (L.map_smul U a _).trans (congrArg (a • ·) (L.natural le_top v))

namespace FermionicPowers

/-- A twist that is isomorphic to a constant one is constant. -/
theorem IsConstant.of_iso (h : IsConstant T) (θ : T.Iso T') : IsConstant T' := by
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun B => (θ.hom B).app ⊤ (e B), fun B => ⟨θ.hasDegree_hom (h₁ B).1,
    (h₁ B).2.map (θ.inv_hom B) (θ.hom_inv B)⟩, fun φ => ?_, fun g => ?_, fun w => ?_⟩
  · exact (θ.hom_map φ ⊤ _).symm.trans (congrArg _ (h₂ φ))
  · exact (θ.hom_glue g ⊤ _ _).symm.trans (congrArg _ (h₃ g))
  · exact (θ.hom_union w ⊤ _ _).symm.trans (congrArg _ (h₄ w))

/-- Tensor products in terms of their data. -/
theorem isProduct_iff : IsProduct T T' P ↔ Nonempty (T.Product T' P) := by
  refine ⟨fun ⟨m, h₁, h₂, h₃, h₄, h₅⟩ => ⟨⟨m, h₁, h₂, fun g U x₂ y₂ x₁ y₁ p q hp hq => ?_, h₄,
    fun w U x y x' y' p q hp hq => ?_⟩⟩, fun ⟨m⟩ => ⟨m.mul, m.isTensor_mul, m.map_mul,
      fun g U x₂ y₂ x₁ y₁ p q hp hq => ?_, m.mul_one, fun w U x y x' y' p q hp hq => ?_⟩⟩
  all_goals rw [mul_comm]
  exacts [h₃ g U x₂ y₂ x₁ y₁ q p hq hp, h₅ w U x y x' y' q p hq hp,
    m.glue_mul g U x₂ y₂ x₁ y₁ q p hq hp, m.union_mul w U x y x' y' q p hq hp]

/-- Isomorphic twists have the same tensor products. -/
theorem IsProduct.congr (h : IsProduct T T' P) (θ : T.Iso T₁) (θ' : T'.Iso T₁') (κ : P.Iso P₁) :
    IsProduct T₁ T₁' P₁ :=
  isProduct_iff.2 ((isProduct_iff.1 h).map fun m => m.congr θ.symm θ'.symm κ)

/-- Isomorphic twists have the same tensor powers. -/
theorem IsPower.congr : ∀ {n : ℕ} {P P₁ : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}},
    IsPower T n P → T.Iso T₁ → P.Iso P₁ → IsPower T₁ n P₁
  | 0, _, _, h, _, κ => IsConstant.of_iso h κ
  | _ + 1, _, _, ⟨Q, hQ, h⟩, θ, κ => ⟨Q, hQ.congr θ (.refl Q), h.congr (.refl Q) θ κ⟩

/-- The powers of the fermionic twist up to isomorphism. -/
def congr (P : FermionicPowers.{u}) {t : ℤ → LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}}
    (θ : ∀ n, (P.twist n).Iso (t n)) : FermionicPowers.{u} where
  twist := t
  isFermionic := P.isFermionic.map fun F => F.congr (θ (-1))
  isPower_neg n := (P.isPower_neg n).congr (θ (-1)) (θ _)
  isPower n := (P.isPower n).congr (θ 1) (θ n)
  exists_isEquivalence := P.exists_isEquivalence.imp fun Q h =>
    ⟨h.1.congr (θ 1) (θ (-1)) (.refl Q), h.2⟩

/-- A twist that is isomorphic to the `n`-th power of the fermionic twist is its `n`-th power. -/
theorem exists_twist_eq (P : FermionicPowers.{u}) {n : ℤ} (θ : (P.twist n).Iso T) :
    ∃ P' : FermionicPowers.{u}, P'.twist n = T := by
  have e k : Nonempty ((P.twist k).Iso (Function.update P.twist n T k)) := by
    obtain rfl | h := eq_or_ne k n
    · exact (Function.update_self k T P.twist).symm ▸ ⟨θ⟩
    · exact (Function.update_of_ne h T P.twist).symm ▸ ⟨.refl _⟩
  refine ⟨P.congr (t := Function.update P.twist n T) fun k => (e k).some, ?_⟩
  exact Function.update_self n T P.twist

end FermionicPowers

end Supermanifold

end
