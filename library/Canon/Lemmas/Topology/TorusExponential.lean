/-
Maps of the torus to the circle as monomials times exponentials.
-/
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.TorusLoop

/-!
# Maps of the torus to the circle

## Main results

* `Torus.exists_eq_zpow_mul_zpow_mul_exp`: a map of the torus to the circle is the monomial of
  its two degrees times an exponential.
-/

open scoped Real
open Set Topology Real

noncomputable section

namespace Torus

/-- A map of the torus to the circle is the monomial of its two degrees times an exponential. -/
theorem exists_eq_zpow_mul_zpow_mul_exp (f : C(Circle × Circle, Circle)) :
    ∃ G : C(Circle × Circle, ℝ), ∀ x, f x = x.1 ^ Circle.degree (f.comp loopFst) *
      x.2 ^ Circle.degree (f.comp loopSnd) * Circle.exp (G x) := by
  set a := Circle.degree (f.comp loopFst)
  set b := Circle.degree (f.comp loopSnd)
  let p : C(ℝ × ℝ, Circle × Circle) := ⟨fun q => (Circle.exp q.1, Circle.exp q.2), by fun_prop⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (p 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp p) (0 : ℝ × ℝ) e₀ he₀
  have hFp : ∀ q, Circle.exp (F q) = f (Circle.exp q.1, Circle.exp q.2) := congrFun hF
  have hFc : Continuous F := F.continuous
  obtain ⟨m₁, hm₁⟩ := Circle.exists_int_of_exp_eq (F := fun q : ℝ × ℝ => F (q.1 + 2 * π, q.2))
    (G := F) (by fun_prop) hFc fun q => by
      rw [hFp, hFp, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨m₂, hm₂⟩ := Circle.exists_int_of_exp_eq (F := fun q : ℝ × ℝ => F (q.1, q.2 + 2 * π))
    (G := F) (by fun_prop) hFc fun q => by
      rw [hFp, hFp, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have ha : a = m₁ := Circle.degree_eq_of_lift (F := fun t => F (t, 0)) (by fun_prop)
    (fun t => by rw [hFp, Circle.exp_zero]; rfl) (hm₁ (0, 0))
  have hb : b = m₂ := Circle.degree_eq_of_lift (F := fun t => F (0, t)) (by fun_prop)
    (fun t => by rw [hFp, Circle.exp_zero]; rfl) (hm₂ (0, 0))
  let D : C(ℝ × ℝ, ℝ) := ⟨fun q => F q - a * q.1 - b * q.2, by fun_prop⟩
  have h₁ : ∀ q : ℝ × ℝ, ∀ k : ℤ, D (q.1 + k * (2 * π), q.2) = D q := fun q k => by
    have h : Function.Periodic (fun s => D (s, q.2)) (2 * π) := fun s => by
      show F (s + 2 * π, q.2) - a * (s + 2 * π) - b * q.2 = F (s, q.2) - a * s - b * q.2
      linear_combination hm₁ (s, q.2) - (2 * π) * congrArg (fun z : ℤ => (z : ℝ)) ha
    exact h.int_mul k q.1
  have h₂ : ∀ q : ℝ × ℝ, ∀ k : ℤ, D (q.1, q.2 + k * (2 * π)) = D q := fun q k => by
    have h : Function.Periodic (fun s => D (q.1, s)) (2 * π) := fun s => by
      show F (q.1, s + 2 * π) - a * q.1 - b * (s + 2 * π) = F (q.1, s) - a * q.1 - b * s
      linear_combination hm₂ (q.1, s) - (2 * π) * congrArg (fun z : ℤ => (z : ℝ)) hb
    exact h.int_mul k q.2
  have hfac : Function.FactorsThrough D p := fun q r h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    rw [show q = (r.1 + k * (2 * π), r.2 + l * (2 * π)) from Prod.ext hk hl]
    exact (h₁ (r.1, r.2 + l * (2 * π)) k).trans (h₂ r l)
  have hq : IsQuotientMap p := by
    have ho : IsOpenMap (Circle.exp : ℝ → Circle) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
    exact (ho.prodMap ho).isQuotientMap p.continuous
      (Circle.exp_surjective.prodMap Circle.exp_surjective)
  refine ⟨hq.lift D hfac, fun x => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, p q = x := hq.surjective x
  have hD : hq.lift D hfac (p q) = D q :=
    congrArg (fun k : C(ℝ × ℝ, ℝ) => k q) (hq.lift_comp D hfac)
  rw [hD]
  show f (Circle.exp q.1, Circle.exp q.2) = Circle.exp q.1 ^ a * Circle.exp q.2 ^ b * _
  rw [← hFp, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add,
    ← Circle.exp_add]
  congr 1
  show F q = a * q.1 + b * q.2 + (F q - a * q.1 - b * q.2)
  ring

end Torus
