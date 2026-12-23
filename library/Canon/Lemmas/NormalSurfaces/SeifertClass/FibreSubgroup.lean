/-
The fibre subgroup told by the group alone.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The fibre subgroup is intrinsic

Let a group map onto a base group with the cyclic subgroup of the fibre as kernel. When the base
group has no cyclic normal subgroup but the trivial one, every cyclic normal subgroup lies in
that of the fibre, so an isomorphism of two such groups carries the one fibre subgroup onto the
other and descends to the base groups.

## Main results

* `NormalSurfaces.SeifertClass.mem_zpowers_of_normal`: cyclic normal subgroups lie in the fibre's.
* `NormalSurfaces.SeifertClass.exists_baseEquiv`: isomorphisms descend to the base groups.
-/

namespace NormalSurfaces.SeifertClass

open Subgroup

variable {P P' Q Q' : Type*} [Group P] [Group P'] [Group Q] [Group Q'] {f : P →* Q} {f' : P' →* Q'}
  {h : P} {h' : P'}

/-- An element spanning a normal subgroup lies in the fibre subgroup when the base group has no
nontrivial cyclic normal subgroup. -/
theorem mem_zpowers_of_normal (hf : Function.Surjective f) (hker : f.ker = zpowers h)
    (hQ : ∀ t : Q, (zpowers t).Normal → t = 1) {x : P} (hx : (zpowers x).Normal) :
    x ∈ zpowers h := by
  rw [← hker, MonoidHom.mem_ker]
  exact hQ _ (by rw [← MonoidHom.map_zpowers]; exact hx.map f hf)

/-- An isomorphism carries the fibre subgroup onto the fibre subgroup. -/
theorem map_zpowers_eq (hf : Function.Surjective f) (hker : f.ker = zpowers h)
    (hQ : ∀ t : Q, (zpowers t).Normal → t = 1) (hf' : Function.Surjective f')
    (hker' : f'.ker = zpowers h') (hQ' : ∀ t : Q', (zpowers t).Normal → t = 1) (e : P ≃* P') :
    (zpowers h).map e.toMonoidHom = zpowers h' := by
  have hn : (zpowers h).Normal := hker ▸ f.normal_ker
  have hn' : (zpowers h').Normal := hker' ▸ f'.normal_ker
  refine le_antisymm ?_ ?_
  · rw [MonoidHom.map_zpowers, zpowers_le]
    refine mem_zpowers_of_normal hf' hker' hQ' ?_
    rw [← MonoidHom.map_zpowers]
    exact hn.map _ e.surjective
  · rw [zpowers_le, Subgroup.mem_map_equiv]
    refine mem_zpowers_of_normal hf hker hQ ?_
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
    exact hn'.map _ e.symm.surjective

/-- A generator of infinite order goes to a generator: the fibre or its inverse. -/
theorem apply_eq_or_eq_inv (hf : Function.Surjective f) (hker : f.ker = zpowers h)
    (hQ : ∀ t : Q, (zpowers t).Normal → t = 1) (hf' : Function.Surjective f')
    (hker' : f'.ker = zpowers h') (hQ' : ∀ t : Q', (zpowers t).Normal → t = 1) (e : P ≃* P')
    (h'inf : ¬ IsOfFinOrder h') : e h = h' ∨ e h = h'⁻¹ := by
  have hm := map_zpowers_eq hf hker hQ hf' hker' hQ' e
  rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom] at hm
  rcases (zpowers_eq_zpowers_iff h'inf).1 hm.symm with h₁ | h₁
  · exact Or.inl h₁.symm
  · exact Or.inr h₁.symm

/-- An isomorphism carrying kernel onto kernel descends to the quotients. -/
theorem exists_baseEquiv_of_map (hf : Function.Surjective f) (hker : f.ker = zpowers h)
    (hf' : Function.Surjective f') (hker' : f'.ker = zpowers h') (e : P ≃* P')
    (he : (zpowers h).map e.toMonoidHom = zpowers h') :
    ∃ eQ : Q ≃* Q', ∀ x, eQ (f x) = f' (e x) :=
  ⟨((QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
      (QuotientGroup.congr f.ker f'.ker e (by rw [hker, hker', ← he]; rfl))).trans
      (QuotientGroup.quotientKerEquivOfSurjective f' hf'), fun x => by
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, (MulEquiv.symm_apply_eq _).2
      (show f x = QuotientGroup.quotientKerEquivOfSurjective f hf (x : P ⧸ f.ker) from rfl)]
    rfl⟩

/-- **An isomorphism of the groups descends to an isomorphism of the base groups.** -/
theorem exists_baseEquiv (hf : Function.Surjective f) (hker : f.ker = zpowers h)
    (hQ : ∀ t : Q, (zpowers t).Normal → t = 1) (hf' : Function.Surjective f')
    (hker' : f'.ker = zpowers h') (hQ' : ∀ t : Q', (zpowers t).Normal → t = 1) (e : P ≃* P') :
    ∃ eQ : Q ≃* Q', ∀ x, eQ (f x) = f' (e x) :=
  exists_baseEquiv_of_map hf hker hf' hker' e (map_zpowers_eq hf hker hQ hf' hker' hQ' e)

end NormalSurfaces.SeifertClass
