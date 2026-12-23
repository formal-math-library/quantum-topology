/-
The Hantzsche–Wendt manifold: the quotient of the three-torus agrees with the official notion.
-/
import Canon.Lemmas.Manifold.HantzscheWendt
import Canon.Manifold3.HantzscheWendt

/-!
# The Hantzsche–Wendt manifold as a quotient of the three-torus

`Manifold.HantzscheWendt` is one manifold, the quotient of the three-torus `ℝ³ / ℤ³` by a free
action of `ℤ / 2 × ℤ / 2`.  The official `Manifold3.IsHantzscheWendt X` is a property of a
topological space `X`: to be a quotient of `ℝ³` by the Hantzsche–Wendt group.  The spaces with
this property are the spaces homeomorphic to `Manifold.HantzscheWendt`.

## Main results

* `Published3.Links.HantzscheWendt.hantzscheWendtRel_iff_proj_eq`: two points of `ℝ³` lie in one
  orbit exactly when they have the same image in `Manifold.HantzscheWendt`.
* `Published3.Links.HantzscheWendt.isHantzscheWendt_iff`: the agreement.
-/

open Topology

namespace Published3.Links.HantzscheWendt

/-- Two points of `ℝ³` lie in one orbit of the Hantzsche–Wendt group exactly when they have the
same image in the quotient of the three-torus. -/
theorem hantzscheWendtRel_iff_proj_eq (x y : Fin 3 → ℝ) :
    Manifold.HantzscheWendt.proj (WithLp.toLp 2 x) =
        Manifold.HantzscheWendt.proj (WithLp.toLp 2 y) ↔ Manifold3.hantzscheWendtRel x y := by
  have h3 : ∀ a b c : ℝ, (∃ n : Fin 3 → ℤ, y = ![a + n 0, b + n 1, c + n 2]) ↔
      (∃ n : ℤ, y 0 - a = n) ∧ (∃ n : ℤ, y 1 - b = n) ∧ ∃ n : ℤ, y 2 - c = n := by
    intro a b c
    simp only [sub_eq_iff_eq_add', funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    exact ⟨fun ⟨n, h0, h1, h2⟩ => ⟨⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩,
      fun ⟨⟨k, h0⟩, ⟨l, h1⟩, ⟨m, h2⟩⟩ => ⟨![k, l, m], h0, h1, h2⟩⟩
  simp only [Manifold.HantzscheWendt.proj_eq_proj_iff_exists, Manifold3.hantzscheWendtRel,
    exists_or, h3, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, sub_neg_eq_add,
    sub_add_eq_sub_sub]
  rfl

/-- The quotient of the three-torus is the Hantzsche–Wendt manifold. -/
theorem isHantzscheWendt_hantzscheWendt : Manifold3.IsHantzscheWendt Manifold.HantzscheWendt := by
  refine ⟨fun x => Manifold.HantzscheWendt.proj (WithLp.toLp 2 x), ?_,
    hantzscheWendtRel_iff_proj_eq⟩
  exact (Manifold.HantzscheWendt.isLocalHomeomorph_proj.isOpenMap.isQuotientMap
    Manifold.HantzscheWendt.isLocalHomeomorph_proj.continuous
      Manifold.HantzscheWendt.proj_surjective).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.isQuotientMap

/-- **Agreement.**  A topological space is the Hantzsche–Wendt manifold in the official sense
exactly when it is homeomorphic to the quotient `Manifold.HantzscheWendt` of the three-torus. -/
theorem isHantzscheWendt_iff {X : Type*} [TopologicalSpace X] :
    Manifold3.IsHantzscheWendt X ↔ Nonempty (X ≃ₜ Manifold.HantzscheWendt) := by
  obtain ⟨g, hg, hgr⟩ := isHantzscheWendt_hantzscheWendt
  constructor
  · rintro ⟨f, hf, hfr⟩
    have hk : Setoid.ker f = Setoid.ker g := Setoid.ext fun x y => by
      rw [Setoid.ker_def, Setoid.ker_def, hfr, hgr]
    have e1 : Quotient (Setoid.ker f) ≃ₜ X := IsQuotientMap.homeomorph (f := ⟨f, hf.continuous⟩) hf
    rw [hk] at e1
    exact ⟨e1.symm.trans (IsQuotientMap.homeomorph (f := ⟨g, hg.continuous⟩) hg)⟩
  · rintro ⟨φ⟩
    exact ⟨φ.symm ∘ g, φ.symm.isQuotientMap.comp hg, fun x y => by
      rw [Function.comp_apply, Function.comp_apply, φ.symm.injective.eq_iff, hgr]⟩

end Published3.Links.HantzscheWendt
