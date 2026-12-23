/-
Functions of knots as functions of braids, and back.
-/
import Canon.Vassiliev.Symbol
import Canon.Lemmas.Braid.MarkedWord.Closure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.Vassiliev.CurveVal

/-!
# Knot invariants and Markov functions

By the theorems of Alexander and Markov, the isotopy invariants of knots in `ℝ³` are the functions
of braids that are invariant under Markov moves, read on the braids whose closure is a knot.

* `Vassiliev.braidVal v`: the function of braids that takes the value of `v` on the closure of a
  braid whose closure is a knot; it is invariant under Markov moves
  (`Vassiliev.braidVal_eq_of_markovEquiv`).
* `Vassiliev.knotVal f`: the function of knots that takes the value of `f` on a braid whose
  closure is the knot; for a function `f` that is invariant under Markov moves it is invariant
  under isotopy (`Vassiliev.knotVal_eq_of_isotopic`).
* `Vassiliev.altSum_braidVal_eq_zero`: the alternating sums of the braid function of a Vassiliev
  invariant of order at most `d` over the marked words with more than `d` marks whose closure is
  a singular knot vanish.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open Knot Braid

variable {A : Type*}

/-- Every knot in `ℝ³` is a closure of a braid. -/
theorem exists_isClosure_knot
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (n : ℕ) (β : BraidGroup n), IsClosure β L := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := IsBraided.exists_isClosure (K := L₁) hbr
  exact ⟨n, β, hβ.of_isotopic h01.symm⟩

/-- A braid whose closure is a knot has at least one strand. -/
theorem one_le_of_isClosure {n : ℕ} {β : BraidGroup n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure β L) : 1 ≤ n := by
  obtain ⟨w, L', -, ⟨f, -⟩, -⟩ := h
  exact (f 0).pos

open Classical in
/-- The function of braids given by a function `v` of knots: its value at a braid whose closure
is a knot is the value of `v` at a closure, and it vanishes at the other braids. -/
noncomputable def braidVal [Zero A]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (x : Σ n, BraidGroup n) : A :=
  if h : ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure x.2 L then v h.choose else 0

/-- The braid function of an isotopy invariant takes the value of the invariant at every closure
of the braid. -/
theorem braidVal_eq [Zero A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : ∀ L L', L.IsotopicB L' → v L = v L') {n : ℕ} {β : BraidGroup n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure β L) : braidVal v ⟨n, β⟩ = v L := by
  have hex : ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure (⟨n, β⟩ : Σ n, BraidGroup n).2 L := ⟨L, h⟩
  unfold braidVal
  rw [dif_pos hex]
  exact hv _ _ (Link.equivalent_iff_isotopic.1 (hex.choose_spec.equivalent h))

/-- The braid function of an isotopy invariant of knots is invariant under Markov moves. -/
theorem braidVal_eq_of_markovEquiv [Zero A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : ∀ L L', L.IsotopicB L' → v L = v L') {x y : Σ n, BraidGroup n}
    (h : MarkovEquiv x y) : braidVal v x = braidVal v y := by
  by_cases hx : ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure x.2 L
  · obtain ⟨L, hL⟩ := hx
    have hL' := h.isClosure_iff.1 hL
    obtain ⟨n, β⟩ := x
    obtain ⟨m, β'⟩ := y
    rw [braidVal_eq hv hL, braidVal_eq hv hL']
  · have hy : ¬ ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsClosure y.2 L := fun ⟨L, hL⟩ => hx ⟨L, h.isClosure_iff.2 hL⟩
    unfold braidVal
    rw [dif_neg hx, dif_neg hy]

/-- The braid function of a sum of functions of knots. -/
theorem braidVal_add [AddZeroClass A]
    (v v' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (x : Σ n, BraidGroup n) : braidVal (v + v') x = braidVal v x + braidVal v' x := by
  unfold braidVal
  split_ifs
  · rfl
  · rw [add_zero]

/-- The braid function of a multiple of a function of knots. -/
theorem braidVal_smul {R : Type*} [Zero A] [SMulZeroClass R A] (c : R)
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (x : Σ n, BraidGroup n) : braidVal (c • v) x = c • braidVal v x := by
  unfold braidVal
  split_ifs
  · rfl
  · rw [smul_zero]

/-- The function of knots given by a function `f` of braids: its value at a knot is the value
of `f` at a braid whose closure is the knot. -/
noncomputable def knotVal (f : (Σ n, BraidGroup n) → A)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : A :=
  f ⟨(exists_isClosure_knot L).choose, (exists_isClosure_knot L).choose_spec.choose⟩

/-- The knot function of a function of braids that is invariant under Markov moves takes at a
knot the value of the function at every braid whose closure is the knot. -/
theorem knotVal_eq {f : (Σ n, BraidGroup n) → A} (hf : ∀ x y, MarkovEquiv x y → f x = f y)
    {n : ℕ} {β : BraidGroup n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure β L) : knotVal f L = f ⟨n, β⟩ := by
  have h' := (exists_isClosure_knot L).choose_spec.choose_spec
  exact hf _ _ (markovEquiv_of_equivalent_closures (one_le_of_isClosure h')
    (one_le_of_isClosure h) h' h (Link.Equivalent.refl L))

/-- The knot function of a function of braids that is invariant under Markov moves is invariant
under isotopy. -/
theorem knotVal_eq_of_isotopic {f : (Σ n, BraidGroup n) → A}
    (hf : ∀ x y, MarkovEquiv x y → f x = f y)
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : L.IsotopicB L') : knotVal f L = knotVal f L' := by
  have h₁ := (exists_isClosure_knot L).choose_spec.choose_spec
  rw [knotVal_eq hf (h₁.of_isotopic h)]
  rfl

/-- The value of a function of curves of order at most `d` on a singular curve with more than
`d` double points vanishes. -/
theorem singVal_eq_zero_of_hasOrderLE [AddCommGroup A] {d k : ℕ}
    {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A} (hw : HasOrderLE d w) (hdk : d < k)
    (κ : ℝ → EuclideanSpace ℝ (Fin 3)) {a b : Fin k → ℝ} (hab : IsChordParams a b) :
    singVal w κ a b = 0 := by
  unfold singVal
  split_ifs with h
  · obtain ⟨h1, h2, -⟩ := h.choose_spec.choose_spec
    exact hw k a b _ _ _ hdk hab h2 (half_pos h1) (half_lt_self h1)
  · rfl

/-- The alternating sums of the braid function of a Vassiliev invariant of knots of order at most
`d` over the marked words with more than `d` marks whose strands form one cycle vanish. -/
theorem altSum_braidVal_eq_zero [AddCommGroup A] {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v) {n k : ℕ} (w : MarkedWord n k) (hw : w.IsMarked)
    (x₀ : Fin n) (hx : ∀ x, w.perm.SameCycle x₀ x) (hdk : d < k) :
    w.altSum (fun u => braidVal v ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) = 0 := by
  obtain ⟨κ, a, b, hab, -, -, hval⟩ := w.exists_isSingCurve hw x₀ hx
  rw [← hval A v hv.1 _ fun u L hL => braidVal_eq hv.1 hL]
  exact singVal_eq_zero_of_hasOrderLE (hasOrderLE_curveVal hv) hdk κ hab

/-- Over a marked word whose strands form one cycle, the alternating sum of a function of braids
that is invariant under Markov moves is the alternating sum of the braid function of its knot
function. -/
theorem altSum_braidVal_knotVal [AddCommGroup A] {f : (Σ n, BraidGroup n) → A}
    (hf : ∀ x y, MarkovEquiv x y → f x = f y) {n k : ℕ} (w : MarkedWord n k) (hw : w.IsMarked)
    (x₀ : Fin n) (hx : ∀ x, w.perm.SameCycle x₀ x) :
    w.altSum (fun u => braidVal (knotVal f) ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) =
      w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) := by
  obtain ⟨κ, a, b, -, -, -, hval⟩ := w.exists_isSingCurve hw x₀ hx
  have hv : ∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → knotVal f L = knotVal f L' := fun _ _ h => knotVal_eq_of_isotopic hf h
  rw [← hval A (knotVal f) hv _ fun u L hL => braidVal_eq hv hL,
    ← hval A (knotVal f) hv _ fun u L hL => (knotVal_eq hf hL).symm]

end Vassiliev
