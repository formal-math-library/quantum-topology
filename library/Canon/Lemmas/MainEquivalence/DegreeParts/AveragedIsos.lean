import Canon.Lemmas.MainEquivalence.DegreeParts.EquivariantMaps
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Averages of isomorphisms

A finite group acts on two objects `R` and `X`, of two categories that functors `p` and `s` with
`p ⋙ s = 𝟭` relate.  If `p R` and `X` are isomorphic and `R` is the image of `X` under `s`, with its
action, then there is an isomorphism `p R ≅ X` that respects the actions, as long as `s` detects
isomorphisms `p R ⟶ X`: average any isomorphism over the group.

Original citation: Serre, Linear representations of finite groups.
See more: Etingof, Golberg, Hensel, Liu, Schwendner, Vaintrob, Yudovina, Introduction to
representation theory, arXiv:0901.0827, proof of Theorem 3.1.

## Main results

* `ActedObject.exists_equivariant_iso`
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence.ActedObject

variable {C D H : Type*} [Category* C] [Category* D] [Group H] {P : H → C ⥤ C}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {Q : H → D ⥤ D} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}

/-- The action on maps between objects with actions. -/
def conj (R X : ActedObject Q hQ) (σ : H) (g : R.obj ⟶ X.obj) : R.obj ⟶ X.obj :=
  (R.move σ).hom ≫ (Q σ).map g ≫ (X.move σ).inv

theorem conj_comp_move (R X : ActedObject Q hQ) (σ : H) (g : R.obj ⟶ X.obj) :
    R.conj X σ g ≫ (X.move σ).hom = (R.move σ).hom ≫ (Q σ).map g := by
  simp [conj]

theorem conj_mul (R X : ActedObject Q hQ) (σ τ : H) (g : R.obj ⟶ X.obj) :
    R.conj X (σ * τ) g = R.conj X σ (R.conj X τ g) := by
  refine (cancel_mono (X.move (σ * τ)).hom).1 ?_
  have h := Functor.congr_hom (hQ σ τ) g
  have h' := congrArg (Q σ).map (R.conj_comp_move X τ g)
  simp only [Functor.comp_map, Functor.map_comp] at h h'
  rw [conj_comp_move, X.move_mul, ← Category.assoc, conj_comp_move, R.move_mul]
  simp only [restrictArrow, Category.assoc]
  rw [reassoc_of% h', h]
  simp

/-- Functors that make the actions trivial do not see the action on maps. -/
theorem map_conj {B : Type*} [Category* B] {E : D ⥤ B} (hE : ∀ σ, Q σ ⋙ E = E)
    (R X : ActedObject Q hQ) {σ : H} (h : ∃ h, E.map (R.move σ).hom = eqToHom h)
    (h' : ∃ h, E.map (X.move σ).hom = eqToHom h) (g : R.obj ⟶ X.obj) :
    E.map (R.conj X σ g) = E.map g := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  have h₁ := Functor.congr_hom (hE σ) g
  have h₂ := congrArg E.map (R.conj_comp_move X σ g)
  rw [Functor.comp_map] at h₁
  rw [Functor.map_comp, Functor.map_comp, h, h', h₁] at h₂
  exact (cancel_mono (eqToHom _)).1 (h₂.trans (by simp))

/-- The sum of the conjugates of a map respects the actions. -/
theorem isEquivariant_sum_conj [Fintype H] [Preadditive D] [∀ σ, (Q σ).Additive]
    (R X : ActedObject Q hQ) (g : R.obj ⟶ X.obj) : IsEquivariant R X (∑ σ, R.conj X σ g) :=
  fun τ => by
  rw [← conj_comp_move]
  refine congrArg (· ≫ _) (Eq.trans ?_ (Fintype.sum_equiv (Equiv.mulLeft τ) (fun σ =>
    R.conj X (τ * σ) g) (fun σ => R.conj X σ g) fun _ => rfl))
  simp only [conj_mul]
  simp only [conj, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]

variable (R : ActedObject P hP) (X : ActedObject Q hQ) {p : C ⥤ D} {s : D ⥤ C}
  (hp : ∀ σ, P σ ⋙ p = p ⋙ Q σ) (hs : ∀ σ, Q σ ⋙ s = s ⋙ P σ) (hps : p ⋙ s = 𝟭 C)
  {ρ : R.obj ≅ s.obj X.obj} (hρ : IsEquivariant R (X.map s (hQ := hP) hs) ρ.hom)

include hs hρ in
theorem map_conj_eq {σ : H} {g : p.obj R.obj ⟶ X.obj}
    (hg : eqToHom (Functor.congr_obj hps R.obj).symm ≫ s.map g = ρ.hom) :
    eqToHom (Functor.congr_obj hps R.obj).symm ≫
      s.map ((R.map p (hQ := hQ) hp).conj X σ g) = ρ.hom := by
  refine (cancel_mono (s.map (X.move σ).hom)).1 ?_
  have h₁ := Functor.congr_hom (hs σ) g
  have h₂ := Functor.congr_hom hps (R.move σ).hom
  have h₃ := hρ σ
  have h₄ := congrArg s.map ((R.map p (hQ := hQ) hp).conj_comp_move X σ g)
  rw [← hg] at h₃ ⊢
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp, map, Iso.trans_hom,
    Functor.mapIso_hom, eqToIso.hom, eqToHom_map, Category.assoc] at h₁ h₂ h₃ h₄ ⊢
  rw [h₄, h₂, h₁]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% h₃]
  simp

include hρ in
/-- **Averages of isomorphisms**: an isomorphism that respects the actions.  Under functors that
make the actions trivial, it is the first isomorphism, up to an isomorphism that comes from `R`. -/
theorem exists_equivariant_iso [Finite H] [Preadditive C] [Preadditive D] [∀ σ, (P σ).Additive]
    [∀ σ, (Q σ).Additive] [s.Additive] [p.Additive] (φ₀ : p.obj R.obj ≅ X.obj)
    (hi : ∀ g : p.obj R.obj ⟶ X.obj, IsIso (s.map g) → IsIso g)
    (hC : ∀ n : ℕ, n ≠ 0 → IsIso (n • 𝟙 R.obj)) :
    ∃ φ : p.obj R.obj ≅ X.obj, IsEquivariant (R.map p (hQ := hQ) hp) X φ.hom ∧
      eqToHom (Functor.congr_obj hps R.obj).symm ≫ s.map φ.hom = ρ.hom ∧
        ∃ ρ' : R.obj ≅ R.obj, ∀ {B : Type*} [Category* B] [Preadditive B] (E : D ⥤ B) [E.Additive],
          (∀ σ, Q σ ⋙ E = E) → (∀ σ, ∃ h, E.map ((R.map p (hQ := hQ) hp).move σ).hom = eqToHom h) →
            (∀ σ, ∃ h, E.map (X.move σ).hom = eqToHom h) →
              E.map φ.hom = E.map (p.map ρ'.hom ≫ φ₀.hom) := by
  have := Fintype.ofFinite H
  have e : s.obj (p.obj R.obj) = R.obj := Functor.congr_obj hps R.obj
  have := hC _ (Fintype.card_ne_zero (α := H))
  let v := asIso (Fintype.card H • 𝟙 R.obj)
  have hv : IsEquivariant R R v.hom := fun σ => by simp [v]
  have hρ' : IsEquivariant R (X.map s (hQ := hP) hs) (v.symm ≪≫ ρ).hom := hv.inv.comp hρ
  let R' := R.map p (hQ := hQ) hp
  let g := p.map ((v.symm ≪≫ ρ).hom ≫ s.map φ₀.inv ≫ eqToHom e) ≫ φ₀.hom
  have hg : eqToHom e.symm ≫ s.map g = (v.symm ≪≫ ρ).hom := by
    have h := Functor.congr_hom hps ((v.symm ≪≫ ρ).hom ≫ s.map φ₀.inv ≫ eqToHom e)
    simp only [Functor.comp_map, Functor.id_map] at h
    rw [Functor.map_comp, h]
    simp
  let φ : p.obj R.obj ⟶ X.obj := ∑ σ, R'.conj X σ g
  have h (σ) : s.map (R'.conj X σ g) = eqToHom e ≫ (v.symm ≪≫ ρ).hom :=
    (cancel_epi (eqToHom e.symm)).1 ((R.map_conj_eq X hp hs hps hρ' hg).trans (by simp))
  have h₁ {Y : C} (x : R.obj ⟶ Y) : Fintype.card H • x = v.hom ≫ x := by
    rw [asIso_hom, Preadditive.nsmul_comp, Category.id_comp]
  have h' : Fintype.card H • (eqToHom e ≫ (v.symm ≪≫ ρ).hom) = eqToHom e ≫ ρ.hom := by
    rw [← Preadditive.comp_nsmul, h₁]
    simp
  have hφ : s.map φ = eqToHom e ≫ ρ.hom :=
    (Functor.map_sum s _ _).trans ((Finset.sum_congr rfl fun σ _ => h σ).trans
      ((Finset.sum_const _).trans h'))
  have : IsIso φ := hi _ (hφ ▸ inferInstance)
  refine ⟨asIso φ, R'.isEquivariant_sum_conj X g, by rw [asIso_hom, hφ]; simp,
    ρ ≪≫ s.mapIso φ₀.symm ≪≫ eqToIso e, fun {B} _ _ E _ hE h₂ h₃ => ?_⟩
  have h₄ : Fintype.card H • g = p.map (ρ.hom ≫ s.map φ₀.inv ≫ eqToHom e) ≫ φ₀.hom := by
    rw [← Preadditive.nsmul_comp, ← p.map_nsmul, h₁]
    simp
  refine (E.map_sum _ _).trans ((Finset.sum_congr rfl fun σ _ => map_conj hE R' X (h₂ σ) (h₃ σ)
    g).trans ?_)
  exact (Finset.sum_const _).trans ((E.map_nsmul).symm.trans (congrArg E.map h₄))

end SatakeTheory.MainEquivalence.ActedObject
