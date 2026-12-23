/-
Products of classes of disjoint curves of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Core

/-!
# Products of classes of disjoint curves of the once-punctured torus

The class of a system of disjoint lifted curves of the once-punctured torus is the product of the
classes of its curves: the vertical bands over disjoint curves are stacked one above the other
without meeting.

## Main results

* `Skein.Punctured.pClass_of_isEmpty`: the empty system has class `1`.
* `Skein.Punctured.IsPMulti.comp`, `Skein.Punctured.isPMulti_single`: subsystems and single
  curves are systems of lifted curves.
* `Skein.Punctured.pClass_succAbove`: the class of a system is the class of one of its curves
  times the class of the others.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of the empty system of curves is the unit. -/
theorem pClass_of_isEmpty (γ : Fin 0 → ℝ → ℝ × ℝ) : pClass o' R A γ = 1 := by
  rw [pClass_eq_mk_ofSet, pSet, iUnion_of_empty, empty_prod, FramedLink.ofSet_empty,
    SkeinAlgebra.one_def]

/-- A subsystem of a system of lifted curves is one. -/
theorem IsPMulti.comp {n m : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ) {e : Fin m → Fin n}
    (he : Function.Injective e) : IsPMulti fun j => γ (e j) :=
  ⟨fun j => hγ.1 (e j), fun i j s s' h => he (hγ.2 (e i) (e j) s s' h)⟩

/-- A single lifted simple closed curve is a system of curves. -/
theorem isPMulti_single {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (h : IsPLoop c w) : IsPMulti ![c] :=
  ⟨fun i => ⟨w, by rwa [Matrix.cons_val_fin_one]⟩, fun i j _ _ _ => Subsingleton.elim i j⟩

/-- The curves covered by a system of lifted curves are the curve covered by one of them together
with the curves covered by the others. -/
theorem pSet_succAbove {n : ℕ} (γ : Fin (n + 1) → ℝ → ℝ × ℝ) (i : Fin (n + 1)) :
    pSet γ = pSet ![γ i] ∪ pSet fun j => γ (i.succAbove j) := by
  ext x
  simp only [pSet, mem_iUnion, mem_range, mem_union, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨j, s, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j', rfl⟩
    · exact Or.inl ⟨0, s, rfl⟩
    · exact Or.inr ⟨j', s, rfl⟩
  · rintro (⟨-, s, rfl⟩ | ⟨j, s, rfl⟩)
    · exact ⟨i, s, rfl⟩
    · exact ⟨i.succAbove j, s, rfl⟩

/-- The curve covered by one curve of a system of lifted curves is disjoint from the curves
covered by the others. -/
theorem IsPMulti.disjoint_pSet_succAbove {n : ℕ} {γ : Fin (n + 1) → ℝ → ℝ × ℝ}
    (hγ : IsPMulti γ) (i : Fin (n + 1)) :
    Disjoint (pSet ![γ i]) (pSet fun j => γ (i.succAbove j)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [pSet, mem_iUnion, mem_range, Matrix.cons_val_fin_one] at hx hx'
  obtain ⟨-, s, rfl⟩ := hx
  obtain ⟨j, s', h⟩ := hx'
  exact Fin.succAbove_ne i j (hγ.proj_eq_imp h).1

/-- The class of a system of curves is the product of the class of one of them and of the class
of the others. -/
theorem pClass_succAbove {n : ℕ} {γ : Fin (n + 1) → ℝ → ℝ × ℝ} (hγ : IsPMulti γ)
    (i : Fin (n + 1)) :
    pClass o' R A γ = pClass o' R A ![γ i] * pClass o' R A fun j => γ (i.succAbove j) := by
  obtain ⟨w, hw⟩ := hγ.1 i
  rw [pClass_eq_mk_ofSet, pClass_eq_mk_ofSet, pClass_eq_mk_ofSet, pSet_succAbove γ i]
  exact SkeinAlgebra.mk_ofSet_union_prod o' R A (exists_framedLink_pSet (isPMulti_single hw))
    (exists_framedLink_pSet (hγ.comp Fin.succAbove_right_injective))
    (hγ.disjoint_pSet_succAbove i)

end Skein.Punctured
