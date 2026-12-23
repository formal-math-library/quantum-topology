import Canon.Lemmas.Supergeometry.Line.Cancel

/-!
# Maps of glued bordisms on the objects

## Main results

* `Supermanifold.LineBordism.IsGluing.onObjects`: maps of two bordisms and of the one that is glued
  from them agree on the objects.
-/

open Set Function

noncomputable section

namespace Supermanifold

variable {S' S : Supermanifold.{0}} {f : Hom S' S}

/-- A germ of isometries that is injective on the points can be cancelled on the left. -/
theorem Germ.eq_of_comp_eq {M : Supermanifold.{0}} {Z Y : LineFamily S} {D : Set M.space}
    {A : Set Z.total.space} {C : Set Y.total.space} {g : Germ A C}
    (hg : LineFamily.IsIsometricGerm (.id S) Z Y g) (hi : Injective g.toFun) {a b : Germ D A}
    (h : g.comp a = g.comp b) : a = b := by
  have hp (x : D) : a.toFun x = b.toFun x := hi <| by
    rw [← toFun_comp, h, toFun_comp]
  obtain ⟨κ, rfl⟩ := Quot.exists_rep a
  obtain ⟨κ', rfl⟩ := Quot.exists_rep b
  obtain ⟨σ, rfl, hσ⟩ := hg
  obtain ⟨U, hU, hU', hD, e⟩ := mk_eq_mk_iff.1 h
  have hκ : U ≤ κ.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU hx)).1
  have hκ' : U ≤ κ'.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU' hx)).1
  have hk : ∀ x, κ.1.map.comp (M.inclusion hκ) x ∈ σ.1.domain := fun x =>
    (LocalHom.mem_domain_comp.1 (hU x.2)).2
  have hk' : ∀ x, κ'.1.map.comp (M.inclusion hκ') x ∈ σ.1.domain := fun x =>
    (LocalHom.mem_domain_comp.1 (hU' x.2)).2
  have key (k : Hom (M.sub U) (Z.total.sub σ.1.domain)) :
      (hσ.restrict (le_refl σ.1.domain)).map.comp k = σ.1.map.comp k :=
    (Hom.comp_assoc _ _ _).trans (congrArg σ.1.map.comp
      (incl_comp_injective (congrArg (Hom.comp · k) (incl_comp_inclusion le_rfl))))
  refine Quot.sound (LocalHom.agreeNear_of_agreeAt hκ hκ' hD fun x hx => ?_)
  have hx' : κ.1.map ⟨x.1, hκ x.2⟩ = κ'.1.map ⟨x.1, hκ' x.2⟩ := congrArg Subtype.val (hp ⟨x.1, hx⟩)
  obtain ⟨V, hV, e⟩ := (hσ.restrict (le_refl σ.1.domain)).agreeAt_of_comp_eq (t := x)
    ((key _).trans (((σ.1.comp_map_comp_inclusion κ.1 hU hκ hk).symm.trans (e.trans
      (σ.1.comp_map_comp_inclusion κ'.1 hU' hκ' hk'))).trans (key _).symm))
    (Subtype.ext hx')
  refine ⟨V, hV, ?_⟩
  rw [← incl_comp_lift _ hk, ← incl_comp_lift _ hk']
  exact congrArg (Z.total.incl σ.1.domain).comp e

namespace LineBordism

variable {Y₀' Y₁' Y₂' : LineObject S'} {Y₀ Y₁ Y₂ : LineObject S}

/-- Maps of two bordisms and of the one that is glued from them agree on the objects. -/
theorem IsGluing.onObjects {B₁' : LineBordism Y₀' Y₁'} {B₂' : LineBordism Y₁' Y₂'}
    {B' : LineBordism Y₀' Y₂'} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
    {B : LineBordism Y₀ Y₂} {g₁' : Germ B₁'.core B'.core} {g₂' : Germ B₂'.core B'.core}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g' : IsGluing g₁' g₂')
    (g : IsGluing g₁ g₂) {φ₁ : Map f B₁' B₁} {φ₂ : Map f B₂' B₂} {φ : Map f B' B}
    (h₁ : φ.onFamily.comp g₁' = g₁.comp φ₁.onFamily)
    (h₂ : φ.onFamily.comp g₂' = g₂.comp φ₂.onFamily) :
    φ.onSource = φ₁.onSource ∧ φ₂.onSource = φ₁.onTarget ∧ φ.onTarget = φ₂.onTarget := by
  refine ⟨B.eq_of_incoming_comp ?_, B₂.eq_of_incoming_comp (Germ.eq_of_comp_eq g.1.2
    (fun x y e => Sum.inr_injective (g.2.2.1 (a₁ := .inr x) (a₂ := .inr y) e)) ?_),
    B.eq_of_outgoing_comp ?_⟩
  · rw [φ.incoming_comp, ← g'.2.1.1, ← Germ.comp_assoc, h₁, Germ.comp_assoc, ← φ₁.incoming_comp,
      ← Germ.comp_assoc, g.2.1.1]
  · rw [φ₂.incoming_comp, ← Germ.comp_assoc, ← h₂, Germ.comp_assoc, ← g'.2.1.2.2,
      ← Germ.comp_assoc, h₁, Germ.comp_assoc, ← φ₁.outgoing_comp, ← Germ.comp_assoc, g.2.1.2.2,
      Germ.comp_assoc]
  · rw [φ.outgoing_comp, ← g'.2.1.2.1, ← Germ.comp_assoc, h₂, Germ.comp_assoc, ← φ₂.outgoing_comp,
      ← Germ.comp_assoc, g.2.1.2.1]

end LineBordism

end Supermanifold

end
