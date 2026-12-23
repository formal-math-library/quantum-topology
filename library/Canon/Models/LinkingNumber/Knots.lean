import Canon.Models.LinkingNumber.Mirror
import Canon.Topology.Knot.Isotopy

noncomputable section

open Set Function
open scoped unitInterval

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ParametrizedKnot

/-- The loop `t ↦ f (e^{2πit})` of a parametrized knot. -/
def loop (f : ParametrizedKnot) : C(I, Linking.E) :=
  Linking.loopOf (fun t => f (Circle.exp t)) f.contDiff'.continuous

/-- The passage-count linking number `lk(A, B)` of two parametrized knots. The definition is
total; the value is a linking number only when the images of `A` and `B` are disjoint. For
intersecting knots, including `A = B`, the value can depend on the chosen count. -/
def lkCount (A B : ParametrizedKnot) : ℤ := Linking.lk A.loop B.loop

end ParametrizedKnot

namespace ParametrizedLink

/-- The loop `t ↦ L (i, e^{2πit})` of the `i`-th component of a link. -/
def loop {n : ℕ} (L : ParametrizedLink n) (i : Fin n) : C(I, Linking.E) :=
  Linking.loopOf (fun t => L.toFun (i, Circle.exp t)) (L.contDiff' i).continuous

/-- The linking number `lk(L_i, L_j)` of two components of a link. The definition is total; the
value is a linking number only for distinct components, `i ≠ j`. For `i = j` it can depend on
the chosen count. -/
def lk {n : ℕ} (L : ParametrizedLink n) (i j : Fin n) : ℤ := Linking.lk (L.loop i) (L.loop j)

/-- The linking number of a two-component link, `lk(L_0, L_1)`. -/
def lk₂ (L : ParametrizedLink 2) : ℤ := L.lk 0 1

end ParametrizedLink

namespace ParametrizedLink

/-- The homotopy `(τ, u) ↦ F (a + τ (b - a)) (i, e^{2πiu})` of a component along a family. -/
def famLoop {n : ℕ} (Iv : Set ℝ) (F : ℝ → ParametrizedLink n) (i : Fin n)
    (hF : IsSmoothCircleFamily Iv fun u z => (F u).toFun (i, z)) (a b : ℝ) (ha : a ∈ Iv)
    (hb : b ∈ Iv) : C(I × I, Linking.E) :=
  Linking.coords.comp ⟨fun p =>
    (F (a + p.1 * (b - a))).toFun (i, Circle.exp (2 * Real.pi * p.2)), by
    have hc := hF.2.continuousOn
    refine hc.comp_continuous (f := fun p : I × I => (a + p.1 * (b - a), 2 * Real.pi * p.2))
      (by fun_prop) fun p => ⟨?_, mem_univ _⟩
    refine hF.1.uIcc_subset ha hb ?_
    rw [mem_uIcc]
    obtain ⟨t, ht0, ht1⟩ := p.1
    rcases le_total a b with hab | hab
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith⟩

/-- Isotopic links (Chmutov–Duzhin–Mostovoy, Definition 1.2.5) have the same linking numbers
of distinct components. -/
theorem lk_eq_of_isotopic {n : ℕ} {L L' : ParametrizedLink n} (h : L.Isotopic L') {i j : Fin n}
    (hij : i ≠ j) : L.lk i j = L'.lk i j := by
  obtain ⟨Iv, F, hF, a, ha, b, hb, rfl, rfl⟩ := h
  have key := Linking.lk_homotopy (famLoop Iv F i (hF i) a b ha hb)
    (famLoop Iv F j (hF j) a b ha hb) ?_ ?_ ?_
  · unfold ParametrizedLink.lk
    convert key using 2 <;> ext u : 1 <;>
      simp [famLoop, loop, Linking.loopOf, mul_comm]
  · intro t u v h
    have := (F _).injective' (Linking.coords_injective h)
    exact hij (congrArg Prod.fst this)
  · intro t; simp [famLoop]
  · intro t; simp [famLoop]

end ParametrizedLink
