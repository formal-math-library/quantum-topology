/-
The class of Muller of a lamination and its ordered bracelets.
-/
import Canon.Skein.Muller.QuantumBracelet
import Canon.Skein.MullerBracelet

/-!
# The class of a lamination and its bracelets

A bracelet of an integer lamination (`Skein.MullerSkein.IsBracelet`) is a product of the factors of
its curves in some order, so a lamination may have several.  The class of Muller
(`Skein.MullerSkein.IsBraceletClass`) weights each of them with a power of a square root `v` of the
parameter, and is one element.  The bracelets of a lamination with a class `x` are powers of `v`
times `x`, and at `v = 1` the class is the one bracelet.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.BraceletClass

open Skein Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S} {R : Type*} [CommRing R]

/-- A product of bracelet factors has an exponent. -/
theorem exists_isProduct {q : Rˣ} {μ : Set S →₀ ℕ} {y : MullerSkein o P R q}
    (h : IsBraceletProduct o P R q μ y) : ∃ n, IsQuantumBracelet.IsProduct o P R q μ n y := by
  obtain ⟨l, T, hl, hT, rfl⟩ := h
  choose γ η r h0 hC h using fun i : Fin l.length => hT (l.get i) (List.get_mem l i)
  refine ⟨_, l.length, l.get, γ, η, r, fun i => T (l.get i), ?_,
    fun i => ⟨hC i, h0 i, h i⟩, rfl, ?_⟩
  · rwa [List.ofFn_get]
  · conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]
    rfl

/-- A product with an exponent is a product of bracelet factors. -/
theorem isBraceletProduct {q : Rˣ} {μ : Set S →₀ ℕ} {n : ℤ} {y : MullerSkein o P R q}
    (h : IsQuantumBracelet.IsProduct o P R q μ n y) : IsBraceletProduct o P R q μ y := by
  classical
  obtain ⟨k, C, γ, η, r, T, hl, hT, -, rfl⟩ := h
  have hinj : Function.Injective C := List.nodup_ofFn.1 (hl.nodup_iff.2 (Finset.nodup_toList _))
  have hT' : ∀ i, Function.extend C T (fun _ => StatedTangle.empty I P Unit) (C i) = T i :=
    fun i => hinj.extend_apply T _ i
  refine ⟨List.ofFn C, Function.extend C T fun _ => StatedTangle.empty I P Unit, hl, ?_, ?_⟩
  · intro D hD
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' C D).1 hD
    rw [hT' i]
    exact ⟨γ i, η i, r i, (hT i).2.1, (hT i).1, (hT i).2.2⟩
  · rw [List.map_ofFn]
    congr 2
    funext i
    simp only [Function.comp_apply, hT' i]

/-- **The bracelets of a lamination are powers of `v` times its class.** -/
theorem exists_eq_smul_of_isBracelet {v : Rˣ} {μ : Set S →₀ ℕ} {x y : MullerSkein o P R (v ^ 2)}
    (hx : IsBraceletClass o P R v μ x) (hy : IsBracelet o P R (v ^ 2) μ y) :
    ∃ n : ℤ, y = ((v ^ n : Rˣ) : R) • x := by
  obtain ⟨n, hn⟩ := exists_isProduct hy.2
  refine ⟨-n, ?_⟩
  rw [hx.2.2.2 n y hn, smul_smul, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one,
    one_smul]

/-- A lamination with a class `x` has a bracelet that is a power of `v` times `x`. -/
theorem exists_isBracelet_smul {v : Rˣ} {μ : Set S →₀ ℕ} {x : MullerSkein o P R (v ^ 2)}
    (hx : IsBraceletClass o P R v μ x) :
    ∃ n : ℤ, IsBracelet o P R (v ^ 2) μ (((v ^ n : Rˣ) : R) • x) := by
  obtain ⟨n, y, hy⟩ := hx.2.2.1
  have h : IsBracelet o P R (v ^ 2) μ y := ⟨hx.2.1, isBraceletProduct hy⟩
  obtain ⟨m, rfl⟩ := exists_eq_smul_of_isBracelet hx h
  exact ⟨m, h⟩

/-- **At `v = 1` the class of a lamination of a marked surface is its only bracelet.** -/
theorem isBraceletClass_one_iff (hS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S)
    (μ : Set S →₀ ℕ) (x : MullerSkein o P R (1 ^ 2)) :
    IsBraceletClass o P R 1 μ x ↔ {y | IsBracelet o P R (1 ^ 2) μ y} = {x} := by
  have key : ∀ {x : MullerSkein o P R (1 ^ 2)}, IsBraceletClass o P R 1 μ x →
      ∀ y, IsBracelet o P R (1 ^ 2) μ y → y = x := fun {x} hx y hy => by
    obtain ⟨n, hn⟩ := exists_eq_smul_of_isBracelet hx hy
    rwa [one_zpow, Units.val_one, one_smul] at hn
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨fun hx => ⟨?_, key hx⟩, fun ⟨hx, h⟩ => ⟨hS, hx.1, ?_, fun n y hy => ?_⟩⟩
  · obtain ⟨n, hn⟩ := exists_isBracelet_smul hx
    rwa [one_zpow, Units.val_one, one_smul] at hn
  · obtain ⟨n, hn⟩ := exists_isProduct hx.2
    exact ⟨n, x, hn⟩
  · rw [one_zpow, Units.val_one, one_smul]
    exact (h y ⟨hx.1, isBraceletProduct hy⟩).symm

end SharedLemmasB.BraceletClass
