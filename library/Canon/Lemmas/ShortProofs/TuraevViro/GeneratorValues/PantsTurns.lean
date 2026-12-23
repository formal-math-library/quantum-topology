/-
Cyclic lists and next darts of a spine.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidReduction

/-!
# Cyclic lists and next darts

The tools for reading rims from turns: orbits of cyclic lists, and next darts of a spine and of a
smaller one.

## Main results

* `iterate_minimalPeriod_eq_of_isChain`: a cyclic list is the orbit.
* `IsNextIn.unique`, `IsNextIn.mono`, `IsNextIn.trans`, `IsNextIn.vert_eq`: next darts.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet
open TensorCat

/-- A list without repetitions along which a map runs and closes up is the orbit of its first
element. -/
theorem iterate_minimalPeriod_eq_of_isChain {X : Type t} (f : X → X) {W : List X} (hW : W.Nodup)
    (hc : W.IsChain fun a b => f a = b) (hl : W.getLast?.map f = W.head?) {x : X}
    (hx : W.head? = some x) : List.iterate f x (Function.minimalPeriod f x) = W := by
  have hpos : 0 < W.length := List.length_pos_of_ne_nil fun e => by simp [e] at hx
  have h0 : W[0] = x := by
    simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] using hx
  have key : ∀ m (hm : m < W.length), f^[m] x = W[m] := fun m hm => by
    induction m with
    | zero => exact h0.symm
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact List.isChain_iff_getElem.1 hc m hm
  have hper : Function.IsPeriodicPt f W.length x := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    show f^[W.length] x = x
    rw [hm, Function.iterate_succ_apply', key m (by omega)]
    rw [List.getLast?_eq_getElem?, hx, List.getElem?_eq_getElem (by omega)] at hl
    simpa [hm] using hl
  have hP : Function.minimalPeriod f x = W.length := by
    refine le_antisymm (hper.minimalPeriod_le hpos) (Nat.le_of_not_lt fun hlt => ?_)
    have h := (key _ hlt).symm.trans ((Function.iterate_minimalPeriod (f := f) (x := x)).trans
      h0.symm)
    exact (Function.IsPeriodicPt.minimalPeriod_pos hpos hper).ne' (hW.getElem_inj_iff.1 h)
  rw [hP]
  exact List.ext_getElem (by simp) fun m hm hm' => by simp [key m hm']

/-- The first entry of a list of values. -/
theorem head?_ofFn_succ {X : Type t} {n : ℕ} (g : Fin (n + 1) → X) :
    (List.ofFn g).head? = some (g 0) := by
  simp [List.ofFn_succ]

/-- The last entry of a list of values. -/
theorem getLast?_ofFn_succ {X : Type t} {n : ℕ} (g : Fin (n + 1) → X) :
    (List.ofFn g).getLast? = some (g (Fin.last n)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp), List.getElem_ofFn,
    Option.some.injEq]
  congr 1
  simp [Fin.ext_iff]

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ : Set E}

/-- The next dart in a spine is unique. -/
theorem IsNextIn.unique {x y z : D} (hy : IsNextIn M Γ x y) (hz : IsNextIn M Γ x z)
    (hyΓ : M.edge y ∈ Γ) (hzΓ : M.edge z ∈ Γ) : y = z := by
  obtain ⟨n, rfl, hn⟩ := hy
  obtain ⟨m, rfl, hm⟩ := hz
  rcases lt_trichotomy n m with h | rfl | h
  · exact absurd hyΓ (hm n h)
  · rfl
  · exact absurd hzΓ (hn m h)

variable {Γ' : Set E}

/-- The next dart of a spine that lies on a smaller spine is the next one there. -/
theorem IsNextIn.mono (hsub : Γ' ⊆ Γ) {x y : D} (h : IsNextIn M Γ x y) : IsNextIn M Γ' x y :=
  h.imp fun _ hn => hn.imp_right fun h' m hm hmem => h' m hm (hsub hmem)

/-- A dart off the smaller spine is skipped. -/
theorem IsNextIn.trans (hsub : Γ' ⊆ Γ) {x z y : D} (h : IsNextIn M Γ x z) (hz : M.edge z ∉ Γ')
    (h' : IsNextIn M Γ z y) : IsNextIn M Γ' x y := by
  obtain ⟨n, rfl, hn⟩ := h.mono hsub
  obtain ⟨m, rfl, hm⟩ := h'.mono hsub
  refine ⟨n + m + 1, ?_, fun i hi => ?_⟩
  · rw [← Function.iterate_add_apply]
    congr 1
    omega
  · rcases lt_trichotomy i n with hlt | rfl | hgt
    · exact hn i hlt
    · exact hz
    · obtain ⟨l, rfl⟩ : ∃ l, i = n + 1 + l := ⟨i - (n + 1), by omega⟩
      rw [show n + 1 + l + 1 = (l + 1) + (n + 1) by omega, Function.iterate_add_apply]
      exact hm l (by omega)

/-- A next dart is at the same vertex. -/
theorem IsNextIn.vert_eq {x y : D} (h : IsNextIn M Γ x y) : M.vert y = M.vert x := by
  obtain ⟨n, rfl, -⟩ := h
  generalize n + 1 = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', M.vert_rot_eq, ih]

end ShortProofs.TuraevViroExtended

end
