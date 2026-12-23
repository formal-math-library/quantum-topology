/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.SystemProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ValuedAssociativity
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ProductClasses

/-!
# Products of values from classes

Dual product classes of objects of abelian categories over spaces that compose give products of the
values of the objects.

## Main definitions and results

* `SatakeTheory.ClassProduct.mulHom`: the map from a product of values that belongs to a class.
* `SatakeTheory.SystemValues.exists_unit_pullMul_assoc`: associated classes have associated products.
* `SatakeTheory.SystemValues.nonempty_products`: dual product classes give products of values.
-/

noncomputable section

universe t w v v' u u' v₂ u₂

open CategoryTheory Limits Abelian LanglandsSatake MonoidalCategory

namespace SatakeTheory

section Product

variable {M₁ M₂ M M₀ H₁ H₂ H H₀ : Type*} [Category* M₁] [Category* M₂] [Category* M] [Category* M₀]
  [Category* H₁] [Category* H₂] [Category* H] [Category* H₀] [Abelian M₁] [Abelian M₂] [Abelian M]
  [Abelian M₀] [HasExt.{w} M₁] [HasExt.{w} M₂] [HasExt.{w} M] [HasExt.{w} M₀] [Preadditive H₁]
  [Preadditive H₂] [Preadditive H] [Preadditive H₀] [MonoidalCategory H] {Q₁ : ObjectProperty M₁}
  {Q₂ : ObjectProperty M₂} {Q : ObjectProperty M} {Q₀ : ObjectProperty M₀} {v₁ : ClassValues Q₁ H₁}
  {v₂ : ClassValues Q₂ H₂} {v : ClassValues Q H} {v₀ : ClassValues Q₀ H₀} {F : M₁ ⥤ M₂ ⥤ M}
  {hF : ∀ A B, Q₁ A → Q₂ B → Q ((F.obj A).obj B)} {G₁ : H₁ ⥤ H} {G₂ : H₂ ⥤ H}
  (B : ClassProduct v₁ v₂ v hF G₁ G₂) {K : M₀ ⥤ M} [K.Additive]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K] {hK : ∀ A, Q₀ A → Q (K.obj A)}
  {G₀ : H₀ ⥤ H} (C : ClassLift v₀ v hK G₀) {X : Q₁.FullSubcategory} {Y : Q₂.FullSubcategory}
  {Z : Q₀.FullSubcategory} {n : ℕ} {r s t t' : ℤ} (h : r + s = t) (ht : n + t = t')

namespace ClassProduct

/-- All maps from a product of values belong to classes. -/
theorem bijective_mul : Function.Bijective (B.mul C (X := X) (Y := Y) (Z := Z) h ht) := by
  have e : B.mul C (X := X) (Y := Y) (Z := Z) h ht =
      (((B.iso h).app (X, Y)).homCongr ((C.iso t').app Z)) ∘
        v.map (X := ((restrictBifunctor Q₁ Q₂ hF).obj X).obj Y) (Y := (restrictFunctor hK).obj Z)
          ht := rfl
  rw [e]
  exact (Equiv.bijective _).comp (v.bijective_map ht)

/-- The map from a product of values that belongs to a class is additive in the class. -/
def mulHom : Ext ((F.obj X.obj).obj Y.obj) (K.obj Z.obj) n →+
    (G₁.obj ((v₁.obj r).obj X) ⊗ G₂.obj ((v₂.obj s).obj Y) ⟶ G₀.obj ((v₀.obj t').obj Z)) :=
  AddMonoidHom.mk' (B.mul C h ht) fun x y =>
    (congrArg (fun z => _ ≫ z ≫ _) ((v.map (X := ((restrictBifunctor Q₁ Q₂ hF).obj X).obj Y)
      (Y := (restrictFunctor hK).obj Z) ht).map_add x y)).trans (by
        rw [Preadditive.add_comp, Preadditive.comp_add]
        rfl)

/-- Multiples of classes. -/
theorem mul_smul {k : Type*} [Field k] [Linear k M] [Linear k M₀] [K.Linear k] (c : k)
    (x : Ext ((F.obj X.obj).obj Y.obj) (K.obj Z.obj) n) :
    B.mul C h ht (c • x) = B.mul C h ht x ≫ G₀.map ((v₀.obj t').map (c • 𝟙 Z)) := by
  have e : c • 𝟙 ((restrictFunctor hK).obj Z) = (restrictFunctor hK).map (c • 𝟙 Z) :=
    Q.hom_ext (((congrArg (c • ·) (K.map_id Z.obj).symm).trans (K.map_smul c (𝟙 Z.obj)).symm))
  have h₁ := v.map_smul' (X := ((restrictBifunctor Q₁ Q₂ hF).obj X).obj Y)
    (Y := (restrictFunctor hK).obj Z) c x ht
  rw [e] at h₁
  have h₂ := (C.iso t').hom.naturality (c • 𝟙 Z)
  refine (congrArg (fun z => (B.iso h).inv.app (X, Y) ≫ z ≫ (C.iso t').hom.app Z) h₁).trans ?_
  simp only [mul, Category.assoc]
  exact congrArg (fun z => (B.iso h).inv.app (X, Y) ≫ v.map (Y := (restrictFunctor hK).obj Z) ht x ≫
    z) h₂

end ClassProduct

end Product

namespace SystemValues

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  {𝒞 : V → Type u₂} [∀ P, Category.{v₂} (𝒞 P)] [∀ P, MonoidalCategory (𝒞 P)]
  [∀ P, Preadditive (𝒞 P)] {pull : ∀ {P Q : V}, (P ⟶ Q) → 𝒞 Q ⥤ 𝒞 P} (S : SystemValues E pull)
  {k : Type*} [Field k] [∀ P, Linear k (M P)] [∀ {P Q : V} (f : P ⟶ Q), (Φ.pull f).Linear k]
  [∀ {P Q : V} (f : P ⟶ Q), (pull f).Monoidal] (κ : PullbackComp pull)
  [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  (N : AssociatorSystem E) [∀ {P Q R : V} (A : M P) (B : M Q) (C : M R), IsIso (N.assocM A B C)]

section Associated

variable {P Q R U V' W : V} (hP : S.good P) (hQ : S.good Q) (hR : S.good R) (hU : S.good U)
  (hV : S.good V') (hW : S.good W) {μPQ : (E.tensor.obj P).obj Q ⟶ U}
  {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ V'}
  {μPV : (E.tensor.obj P).obj V' ⟶ W}
  (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPV = E.tmap μPQ (𝟙 R) ≫ μUR)
  (a₁ : N.assocV P Q R ≫ S.fst P ((E.tensor.obj Q).obj R) =
    S.fst ((E.tensor.obj P).obj Q) R ≫ S.fst P Q)
  (a₂ : N.assocV P Q R ≫ S.snd P ((E.tensor.obj Q).obj R) ≫ S.fst Q R =
    S.fst ((E.tensor.obj P).obj Q) R ≫ S.snd P Q)
  (a₃ : N.assocV P Q R ≫ S.snd P ((E.tensor.obj Q).obj R) ≫ S.snd Q R =
    S.snd ((E.tensor.obj P).obj Q) R)

include a₁ a₂ a₃ in
/-- **Classes that are associated up to a constant give products of values that are associated up
to a constant**, with all values pulled back at once. -/
theorem exists_unit_pullMul_assoc (h₁ : HasScalarEndomorphisms k (S.firstMid' (R := R) μPQ))
    (h₂ : HasScalarEndomorphisms k (S.lastMid' μQR P))
    (h₃ : HasScalarEndomorphisms k (S.triple P Q R))
    (h₀ : HasScalarEndomorphisms k (restrictFunctor (S.prop_pull (E.tmap μPQ (𝟙 R) ≫ μUR))))
    {r₁ r₂ r₃ r s a b r' s' a' : ℤ} {m n m' n' l : ℕ} (e : r₁ + r₂ = r) (hm : m + r = s)
    (d : s + r₃ = a) (hn : n + a = b) (hl : m + n = l) (e' : r₂ + r₃ = r') (hm' : m' + r' = s')
    (d' : r₁ + s' = a') (hn' : n' + a' = b) (hl' : m' + n' = l) :
    ∃ ζ : kˣ, ∀ {A : (S.prop P).FullSubcategory} {B : (S.prop Q).FullSubcategory}
      {C : (S.prop R).FullSubcategory} {D : (S.prop W).FullSubcategory} {ι ι' : Type} [Fintype ι]
      [Fintype ι'] {T : ι → (S.prop U).FullSubcategory} {T' : ι' → (S.prop V').FullSubcategory}
      (x : ∀ i, Ext (((E.ext P Q).obj A.obj).obj B.obj) ((Φ.pull μPQ).obj (T i).obj) m)
      (y : ∀ i, Ext (((E.ext U R).obj (T i).obj).obj C.obj) ((Φ.pull μUR).obj D.obj) n)
      (x' : ∀ i, Ext (((E.ext Q R).obj B.obj).obj C.obj) ((Φ.pull μQR).obj (T' i).obj) m')
      (y' : ∀ i, Ext (((E.ext P V').obj A.obj).obj (T' i).obj) ((Φ.pull μPV).obj D.obj) n') (t : k),
      N.AreDualAssociated hμ (t • ∑ i, AssociatorSystem.dualFirstComp hl (x i) (y i))
        (∑ i, AssociatorSystem.dualLastComp hl' (x' i) (y' i)) →
      ∀ {d₀ : (E.tensor.obj ((E.tensor.obj P).obj Q)).obj R ⟶ (E.tensor.obj Q).obj R}
        {d₂ : (E.tensor.obj ((E.tensor.obj P).obj Q)).obj R ⟶ (E.tensor.obj P).obj V'}
        {q₂₃ : (E.tensor.obj ((E.tensor.obj P).obj Q)).obj R ⟶ V'}
        (_ : N.assocV P Q R ≫ S.snd P ((E.tensor.obj Q).obj R) = d₀)
        (_ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR = d₂)
        (u₁ : d₀ ≫ S.fst Q R = S.fst ((E.tensor.obj P).obj Q) R ≫ S.snd P Q)
        (u₂ : d₀ ≫ S.snd Q R = S.snd ((E.tensor.obj P).obj Q) R) (u₃ : d₀ ≫ μQR = q₂₃)
        (v₁ : d₂ ≫ S.fst P V' = S.fst ((E.tensor.obj P).obj Q) R ≫ S.fst P Q)
        (v₂ : d₂ ≫ S.snd P V' = q₂₃) (v₃ : d₂ ≫ μPV = E.tmap μPQ (𝟙 R) ≫ μUR),
      ∑ i, κ.pullMul rfl rfl rfl (S.mul hP hQ hU μPQ e hm (x i)) ▷
          (pull (S.snd ((E.tensor.obj P).obj Q) R)).obj (((S.value hR).obj r₃).obj C) ≫
        κ.pullMul (S.tmap_fst μPQ (𝟙 R)) (S.tmap_id_snd μPQ R) rfl
          (S.mul hU hR hW μUR d hn (((ζ : k) * t) • y i)) =
      ∑ i, (α_ _ _ _).hom ≫ (pull (S.fst ((E.tensor.obj P).obj Q) R ≫ S.fst P Q)).obj
            (((S.value hP).obj r₁).obj A) ◁
          κ.pullMul u₁ u₂ u₃ (S.mul hQ hR hV μQR e' hm' (x' i)) ≫
        κ.pullMul v₁ v₂ v₃ (S.mul hP hV hW μPV d' hn' (y' i)) := by
  obtain ⟨ζ, hζ⟩ := S.exists_unit_assoc κ N hP hQ hR hU hV hW hμ a₁ a₂ a₃ h₁ h₂ h₃ h₀ e hm d hn hl
    e' hm' d' hn' hl'
  refine ⟨ζ, fun {A B C D ι ι'} _ _ {T T'} x y x' y' t h {d₀ d₂ q₂₃} e₀ e₂ u₁ u₂ u₃ v₁ v₂ v₃ =>
    (hζ x y x' y' t h).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  have a₄ : N.assocV P Q R ≫ S.snd P ((E.tensor.obj Q).obj R) ≫ μQR = q₂₃ := by
    rw [← u₃, ← e₀, Category.assoc]
  rw [κ.pullTriple_right a₁ a₂ a₃ a₄ hμ, κ.pullMul_pullMul rfl rfl rfl a₂ a₃ a₄ e₀ u₁ u₂ u₃,
    κ.pullMul_pullMul _ _ rfl a₁ a₄ hμ e₂ v₁ v₂ v₃]

end Associated

variable {Y : ℕ → ℕ → V}
  {μ : ∀ {a b c}, a ≤ b → b ≤ c → ((E.tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c)}
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Preadditive 𝒮] [Linear k 𝒮] {I : Type*}
  {s : I → 𝒮} {n : I → ℕ}
  {hμ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
    N.assocV (Y c e) (Y b c) (Y a b) ≫ E.tmap (𝟙 _) (μ hab hbc) ≫ μ (hab.trans hbc) hce =
      E.tmap (μ hbc hce) (𝟙 _) ≫ μ hab (hbc.trans hce)}
  {d : ℕ → ℕ → ℕ → ℕ} {A : I → ∀ a b, M (Y a b)} (Ψ : DualProductClasses k N hμ d s A)
  (hY : ∀ {a b}, a ≤ b → S.good (Y a b)) (hA : ∀ i {a b}, a + n i ≤ b → S.prop (Y a b) (A i a b))
  (r : ℕ → ℕ → ℤ) (hr : ∀ {a b c}, a ≤ b → b ≤ c → (d a b c : ℤ) + (r b c + r a b) = r a c)

/-- The values of objects on spaces that compose. -/
def objValue (i : I) {a b : ℕ} (h : a + n i ≤ b) : 𝒞 (Y a b) :=
  ((S.value (hY (by omega))).obj (r a b)).obj ⟨A i a b, hA i h⟩

/-- Multiplication by constants on the values. -/
def objScalar (i : I) {a b : ℕ} (h : a + n i ≤ b) (c : k) :
    S.objValue hY hA r i h ⟶ S.objValue hY hA r i h :=
  ((S.value (hY (by omega))).obj (r a b)).map (c • 𝟙 (⟨A i a b, hA i h⟩ :
    (S.prop (Y a b)).FullSubcategory))

include Ψ hr in
/-- **Products of values from classes.** -/
theorem nonempty_products
    (a₁ : ∀ P Q R, N.assocV P Q R ≫ S.fst P ((E.tensor.obj Q).obj R) =
      S.fst ((E.tensor.obj P).obj Q) R ≫ S.fst P Q)
    (a₂ : ∀ P Q R, N.assocV P Q R ≫ S.snd P ((E.tensor.obj Q).obj R) ≫ S.fst Q R =
      S.fst ((E.tensor.obj P).obj Q) R ≫ S.snd P Q)
    (a₃ : ∀ P Q R, N.assocV P Q R ≫ S.snd P ((E.tensor.obj Q).obj R) ≫ S.snd Q R =
      S.snd ((E.tensor.obj P).obj Q) R)
    (h₁ : ∀ {a b c e} (_ : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
      HasScalarEndomorphisms k (S.firstMid' (R := Y a b) (μ hbc hce)))
    (h₂ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (_ : c ≤ e),
      HasScalarEndomorphisms k (S.lastMid' (μ hab hbc) (Y c e)))
    (h₃ : ∀ {a b c e} (_ : a ≤ b) (_ : b ≤ c) (_ : c ≤ e),
      HasScalarEndomorphisms k (S.triple (Y c e) (Y b c) (Y a b)))
    (h₀ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e), HasScalarEndomorphisms k
      (restrictFunctor (S.prop_pull (E.tmap (μ hbc hce) (𝟙 (Y a b)) ≫ μ hab (hbc.trans hce))))) :
    Nonempty (SystemProducts κ N S.fst S.snd μ s (S.objScalar (k := k) hY hA r)) := by
  have hd {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) :
      d a b c + d a c e = d b c e + d a b e := by
    have := hr hab hbc
    have := hr (hab.trans hbc) hce
    have := hr hbc hce
    have := hr hab (hbc.trans hce)
    omega
  choose ζ hζ using fun a b c e (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) =>
    S.exists_unit_pullMul_assoc κ N (hY hce) (hY hbc) (hY hab) (hY (hbc.trans hce))
      (hY (hab.trans hbc)) (hY (hab.trans (hbc.trans hce))) (hμ hab hbc hce) (a₁ _ _ _) (a₂ _ _ _)
      (a₃ _ _ _) (h₁ hab hbc hce) (h₂ hab hbc hce) (h₃ hab hbc hce) (h₀ hab hbc hce)
      (r₁ := r c e) (r₂ := r b c) (r₃ := r a b) rfl (hr hbc hce) rfl (hr hab (hbc.trans hce)) rfl
      rfl (hr hab hbc) rfl (hr (hab.trans hbc) hce) (hd hab hbc hce)
  refine ⟨{
    toHom := fun i j l {a b c} hab hbc hi hj hl =>
      ((S.left (hY hbc) (hY hab)).mulHom (S.lift _ (hY (hab.trans hbc)) (μ hab hbc))
        (X := ⟨A i b c, hA i hi⟩) (Y := ⟨A j a b, hA j hj⟩) (Z := ⟨A l a c, hA l hl⟩) rfl
          (hr hab hbc)).comp (Ψ.toExt i j l hab hbc).toAddMonoidHom
    toHom_smul := fun {i j l a b c} hab hbc hi hj hl c' p =>
      (congrArg (ClassProduct.mul _ _ _ _) ((Ψ.toExt i j l hab hbc).map_smul c' p)).trans
        (ClassProduct.mul_smul _ _ _ _ c' _)
    injective := fun i j l => by
      obtain ⟨n₀, h⟩ := Ψ.injective i j l
      exact ⟨n₀, fun {a b c} hab hbc hi hj hl =>
        (ClassProduct.bijective_mul _ _ _ _).1.comp (h a b c hab hbc)⟩
    unit := fun a b c e => if h : a ≤ b ∧ b ≤ c ∧ c ≤ e then
      ζ a b c e h.1 h.2.1 h.2.2 * Ψ.unit a b c e else 1
    assoc := fun {i j g l J J' _ _} m p q m' p' q' h => by
      obtain ⟨n₀, hn⟩ := Ψ.assoc m p q m' p' q' h
      refine ⟨n₀, fun {a b c e} hab hbc hce hi hj hg hl hm hm' q₁₂ q₂₃ q₁₃ d₀ d₁ d₂ e₀ e₁ e₂ s₃
        t₁ t₂ t₃ u₁ u₂ u₃ v₁ v₂ v₃ => ?_⟩
      subst s₃ e₁ t₃
      have hab' : a ≤ b := by omega
      have hbc' : b ≤ c := by omega
      have hce' : c ≤ e := by omega
      have key := hζ a b c e hab' hbc' hce' (A := ⟨A i c e, hA i hi⟩) (B := ⟨A j b c, hA j hj⟩)
        (C := ⟨A g a b, hA g hg⟩) (D := ⟨A l a e, hA l hl⟩)
        (T := fun x => ⟨A (m x) b e, hA _ (hm x)⟩)
        (T' := fun x => ⟨A (m' x) a c, hA _ (hm' x)⟩) (fun x => Ψ.toExt i j (m x) hbc' hce' (p x))
        (fun x => Ψ.toExt (m x) g l hab' (hbc'.trans hce') (q x))
        (fun x => Ψ.toExt j g (m' x) hab' hbc' (p' x))
        (fun x => Ψ.toExt i (m' x) l (hab'.trans hbc') hce' (q' x)) (Ψ.unit a b c e)
        (hn a b c e hab hbc hce rfl (hd hab' hbc' hce')) e₀ e₂ u₁ u₂ u₃ v₁ v₂ v₃
      have hu : (if h : a ≤ b ∧ b ≤ c ∧ c ≤ e then
          ζ a b c e h.1 h.2.1 h.2.2 * Ψ.unit a b c e else 1 : kˣ) =
          ζ a b c e hab' hbc' hce' * Ψ.unit a b c e := dif_pos ⟨hab', hbc', hce'⟩
      rw [hu]
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) key
      have hq := (Ψ.toExt (m x) g l hab' (hbc'.trans hce')).map_smul
        (((ζ a b c e hab' hbc' hce' * Ψ.unit a b c e : kˣ) : k)) (q x)
      exact congrArg (fun y => κ.pullMul rfl rfl rfl
        (S.mul (hY hce') (hY hbc') (hY (hbc'.trans hce')) (A := ⟨A i c e, hA i hi⟩)
          (B := ⟨A j b c, hA j hj⟩) (D := ⟨A (m x) b e, hA _ (hm x)⟩) (μ hbc' hce') rfl
          (hr hbc' hce') (Ψ.toExt i j (m x) hbc' hce' (p x))) ▷ _ ≫
          κ.pullMul (S.tmap_fst _ _) (S.tmap_id_snd _ _) rfl
            (S.mul (hY (hbc'.trans hce')) (hY hab') (hY (hab'.trans (hbc'.trans hce')))
              (A := ⟨A (m x) b e, hA _ (hm x)⟩) (B := ⟨A g a b, hA g hg⟩) (D := ⟨A l a e, hA l hl⟩)
              (μ hab' (hbc'.trans hce')) rfl (hr hab' (hbc'.trans hce')) y)) hq }⟩

end SystemValues

end SatakeTheory
