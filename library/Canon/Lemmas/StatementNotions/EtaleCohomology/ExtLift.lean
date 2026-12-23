import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtMap

/-!
# Classes that extend along an exact functor

Let `r : L ⟶ M` be a morphism, such that an exact functor is bijective on the extensions by `M`.
Then an extension by the value of `L` gives an extension by `M`: the one with the same composite
with `r`. An example is the restriction of sheaves to an open subset that contains the support of
`M`.

## Main definitions

* `StatementNotions.EtaleCohomology.extLift`: the extension by `M`.

## Main results

* `StatementNotions.EtaleCohomology.extLift_extMap`: the value for a restriction.
* `StatementNotions.EtaleCohomology.extLift_comp`, `StatementNotions.EtaleCohomology.comp_extLift`:
  products.
* `StatementNotions.EtaleCohomology.extMap_extLift_eq`: naturality for exact functors.
-/

universe w w' w₁ w₁' v v' v₁ v₁' u u' u₁ u₁'

open CategoryTheory Abelian Limits

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] (R : Type*) [CommRing R] [Linear R A] [Linear R B] (V : A ⥤ B)
  [V.Additive] [V.Linear R] [PreservesFiniteLimits V] [PreservesFiniteColimits V]

section

variable {X L M : A} {X' L' : B} (e : V.obj X ≅ X') (f : V.obj L ≅ L') (r : L ⟶ M)
  (h : ∀ n, Function.Bijective (V.mapExtAddHom X M n))

include h in
theorem bijective_extMap_refl (n : ℕ) :
    Function.Bijective (extMap R V e (.refl (V.obj M)) n) :=
  ⟨(injective_extMap_iff R V).2 (h n).1, (surjective_extMap_iff R V).2 (h n).2⟩

/-- The extension by `M` with the same composite. -/
def extLift (n : ℕ) : Ext X' L' n →ₗ[R] Ext X M n :=
  (LinearEquiv.ofBijective _ (bijective_extMap_refl R V e h n)).symm.toLinearMap ∘ₗ
    (Ext.mk₀ (f.inv ≫ V.map r)).postcompOfLinear R X' (add_zero n)

variable {e f r h} {n : ℕ}

theorem eq_extLift_iff {y : Ext X' L' n} {z : Ext X M n} : z = extLift R V e f r h n y ↔
    extMap R V e (.refl _) n z = y.comp (Ext.mk₀ (f.inv ≫ V.map r)) (add_zero n) :=
  (LinearEquiv.ofBijective _ (bijective_extMap_refl R V e h n)).eq_symm_apply

theorem extMap_extLift (y : Ext X' L' n) : extMap R V e (.refl _) n (extLift R V e f r h n y) =
    y.comp (Ext.mk₀ (f.inv ≫ V.map r)) (add_zero n) :=
  (eq_extLift_iff R V).1 rfl

/-- The value for a restriction. -/
theorem extLift_extMap (x : Ext X L n) :
    extLift R V e f r h n (extMap R V e f n x) = x.comp (Ext.mk₀ r) (add_zero n) := by
  refine ((eq_extLift_iff R V).2 ?_).symm
  rw [extMap_comp R V f, extMap_mk₀ R V (u' := f.inv ≫ V.map r) (by simp)]

/-- Products from the left. -/
theorem extLift_comp {W : A} {W' : B} {e' : V.obj W ≅ W'}
    (h' : ∀ n, Function.Bijective (V.mapExtAddHom W M n)) {m p : ℕ} (hp : m + n = p) (a : Ext W X m)
    (y : Ext X' L' n) : extLift R V e' f r h' p ((extMap R V e' e m a).comp y hp) =
      a.comp (extLift R V e f r h n y) hp := by
  refine ((eq_extLift_iff R V).2 ?_).symm
  rw [extMap_comp R V e, extMap_extLift, Ext.comp_assoc_of_third_deg_zero]

/-- Products from the right. -/
theorem comp_extLift {L₂ M₂ : A} {L₂' : B} {f₂ : V.obj L₂ ≅ L₂'} {r₂ : L₂ ⟶ M₂}
    {h₂ : ∀ n, Function.Bijective (V.mapExtAddHom X M₂ n)} {m p : ℕ} (hp : n + m = p)
    {c : Ext L L₂ m} {γ : Ext M M₂ m}
    (hγ : (Ext.mk₀ r).comp γ (zero_add m) = c.comp (Ext.mk₀ r₂) (add_zero m)) (y : Ext X' L' n) :
    extLift R V e f₂ r₂ h₂ p (y.comp (extMap R V f f₂ m c) hp) =
      (extLift R V e f r h n y).comp γ hp := by
  refine ((eq_extLift_iff R V).2 ?_).symm
  have h₁ := congrArg (extMap R V f (.refl _) m) hγ
  rw [extMap_comp R V (.refl (V.obj M)), extMap_comp R V f₂,
    extMap_mk₀ R V (u' := f.inv ≫ V.map r) (by simp),
    extMap_mk₀ R V (u' := f₂.inv ≫ V.map r₂) (by simp)] at h₁
  rw [extMap_comp R V (.refl (V.obj M)), extMap_extLift, Ext.comp_assoc_of_third_deg_zero, ← h₁,
    Ext.comp_assoc_of_second_deg_zero]

end

section Square

variable [EnoughInjectives A] {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁] [HasExt.{w₁} A₁]
  {B₁ : Type u₁'} [Category.{v₁'} B₁] [Abelian B₁] [HasExt.{w₁'} B₁] [Linear R A₁] [Linear R B₁]
  (V₁ : A₁ ⥤ B₁) [V₁.Additive] [V₁.Linear R] [PreservesFiniteLimits V₁] [PreservesFiniteColimits V₁]
  (G : A ⥤ A₁) [G.Additive] [G.Linear R] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (G' : B ⥤ B₁) [G'.Additive] [G'.Linear R] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  {D : A ⥤ B₁} [D.Additive] [D.Linear R] [PreservesFiniteLimits D] [PreservesFiniteColimits D]
  (α : G ⋙ V₁ ⟶ D) (β : V ⋙ G' ⟶ D) {X L M : A} {X' L' : B} {e : V.obj X ≅ X'} {f : V.obj L ≅ L'}
  {r : L ⟶ M} (h : ∀ n, Function.Bijective (V.mapExtAddHom X M n)) {X₁ L₁ M₁ : A₁} {X₁' L₁' : B₁}
  {e₁ : V₁.obj X₁ ≅ X₁'} {f₁ : V₁.obj L₁ ≅ L₁'} {r₁ : L₁ ⟶ M₁}
  (h₁ : ∀ n, Function.Bijective (V₁.mapExtAddHom X₁ M₁ n)) {gX : G.obj X ≅ X₁} {gM : G.obj M ≅ M₁}
  {gX' : G'.obj X' ≅ X₁'} {gL' : G'.obj L' ≅ L₁'} {gM' : G'.obj (V.obj M) ≅ V₁.obj M₁}
  {dX : D.obj X ≅ X₁'} {dM : D.obj M ≅ V₁.obj M₁}
  (hX : V₁.map gX.hom ≫ e₁.hom = α.app X ≫ dX.hom) (hM : V₁.map gM.hom = α.app M ≫ dM.hom)
  (hX' : G'.map e.hom ≫ gX'.hom = β.app X ≫ dX.hom) (hM' : gM'.hom = β.app M ≫ dM.hom)
  (hr : G'.map (f.inv ≫ V.map r) ≫ gM'.hom = gL'.hom ≫ f₁.inv ≫ V₁.map r₁)

include hX hM hX' hM' hr in
/-- The extension is natural for a square of exact functors. -/
theorem extMap_extLift_eq {n : ℕ} (y : Ext X' L' n) :
    extMap R G gX gM n (extLift R V e f r h n y) =
      extLift R V₁ e₁ f₁ r₁ h₁ n (extMap R G' gX' gL' n y) := by
  refine (eq_extLift_iff R V₁).2 ?_
  rw [extMap_extMap R G α (e'' := dX) (f'' := dM) hX (by rw [Iso.refl_hom, Category.comp_id, hM]),
    ← extMap_extMap R V β (e := e) (f := .refl (V.obj M)) (e' := gX') (f' := gM') hX'
      (by rw [Iso.refl_hom, G'.map_id, Category.id_comp, hM']), extMap_extLift,
    extMap_comp R G' gL', extMap_mk₀ R G' hr]

end Square

end StatementNotions.EtaleCohomology
