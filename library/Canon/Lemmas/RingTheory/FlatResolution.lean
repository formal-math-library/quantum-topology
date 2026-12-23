/-
Free resolutions of countably generated flat modules.
-/
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Logic.Denumerable
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Free resolutions of flat modules

A countably generated flat module over a noetherian ring is the union of the images of free modules
of finite rank, and each relation dies at the next step. The telescope of this sequence is a free
resolution.

## Main results

* `Module.Flat.exists_resolution`: a free resolution of length one.
-/

namespace Module.Flat

variable {B N : Type*} [CommRing B] [IsNoetherianRing B] [AddCommGroup N] [Module B N]
  [Module.Flat B N]

/-- A map from a free module to a flat module extends to one whose image is larger, after the
relations are killed. -/
private theorem exists_step {d : ℕ} (g : (Fin d →₀ B) →ₗ[B] N) (y : N) :
    ∃ (k : ℕ) (f : (Fin d →₀ B) →ₗ[B] Fin k →₀ B) (g' : (Fin k →₀ B) →ₗ[B] N),
      g' ∘ₗ f = g ∧ LinearMap.ker g ≤ LinearMap.ker f ∧ y ∈ LinearMap.range g' := by
  let x : ((Fin d →₀ B) × B) →ₗ[B] N := g.coprod (LinearMap.toSpanSingleton B N y)
  obtain ⟨k, a, g', h1, h2⟩ := exists_factorization_of_comp_eq_zero_of_free (K := LinearMap.ker x)
    (LinearMap.comp_ker_subtype x)
  refine ⟨k, a ∘ₗ LinearMap.inl B _ _, g', ?_, fun v hv => ?_, a (0, 1), ?_⟩
  · rw [← LinearMap.comp_assoc, ← h1, LinearMap.coprod_inl]
  · exact LinearMap.congr_fun h2 ⟨(v, 0), by simpa [x] using hv⟩
  · rw [← LinearMap.comp_apply, ← h1]
    simp [x]

omit [IsNoetherianRing B] [Module.Flat B N] in
/-- **The telescope** of a sequence of modules. -/
private theorem exists_telescope {F : ℕ → Type*} [∀ n, AddCommGroup (F n)] [∀ n, Module B (F n)]
    {f : ∀ n, F n →ₗ[B] F (n + 1)} {g : ∀ n, F n →ₗ[B] N} (hg : ∀ n, g (n + 1) ∘ₗ f n = g n)
    (hf : ∀ n, LinearMap.ker (g n) ≤ LinearMap.ker (f n)) (hN : ⨆ n, LinearMap.range (g n) = ⊤) :
    ∃ (φ : (Π₀ n, F n) →ₗ[B] Π₀ n, F n) (ψ : (Π₀ n, F n) →ₗ[B] N),
      Function.Injective φ ∧ Function.Exact φ ψ ∧ Function.Surjective ψ := by
  classical
  let σ : (Π₀ n, F n) →ₗ[B] Π₀ n, F n := DFinsupp.lsum ℕ fun n => DFinsupp.lsingle (n + 1) ∘ₗ f n
  let ψ : (Π₀ n, F n) →ₗ[B] N := DFinsupp.lsum ℕ g
  have hσ (n : ℕ) (x : F n) : σ (.single n x) = .single (n + 1) (f n x) := by simp [σ]
  have hψ (n : ℕ) (x : F n) : ψ (.single n x) = g n x := by simp [ψ]
  have hσ0 (x : Π₀ n, F n) : σ x 0 = 0 := by
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha n x y _ _ ih => simp [hσ, ih]
  have hσ1 (x : Π₀ n, F n) (n : ℕ) : σ x (n + 1) = f n (x n) := by
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha m x y _ _ ih =>
      rw [map_add, hσ, DFinsupp.add_apply, ih, DFinsupp.add_apply, map_add]
      obtain rfl | h := eq_or_ne n m
      · simp
      · rw [DFinsupp.single_eq_of_ne (by simpa using h), DFinsupp.single_eq_of_ne h, map_zero]
  have hψσ (x : Π₀ n, F n) : ψ (σ x) = ψ x := by
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha n x y _ _ ih =>
      rw [map_add, map_add, map_add, ih, hσ, hψ, hψ, ← hg n, LinearMap.comp_apply]
  refine ⟨LinearMap.id - σ, ψ, (injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun n => ?_,
    fun x => ⟨fun hx => ?_, ?_⟩, ?_⟩
  · have h1 := sub_eq_zero.1 hx
    rw [LinearMap.id_apply] at h1
    induction n with
    | zero => rw [h1, hσ0, DFinsupp.zero_apply]
    | succ n ih => rw [h1, hσ1, ih, DFinsupp.zero_apply, map_zero, DFinsupp.zero_apply]
  · -- all terms can be moved to one place
    have hmove {n m : ℕ} (h : n ≤ m) (v : F n) : ∃ y : F m,
        .single n v - .single m y ∈ LinearMap.range (LinearMap.id - σ) := by
      induction m, h using Nat.le_induction with
      | base => exact ⟨v, by simp⟩
      | succ m _ ih =>
        obtain ⟨y, hy⟩ := ih
        refine ⟨f m y, ?_⟩
        rw [← sub_add_sub_cancel _ (DFinsupp.single m y), ← hσ]
        exact add_mem hy ⟨.single m y, rfl⟩
    have hm (x : Π₀ n, F n) : ∃ m₀, ∀ m ≥ m₀, ∃ y : F m,
        x - .single m y ∈ LinearMap.range (LinearMap.id - σ) := by
      induction x using DFinsupp.induction with
      | h0 => exact ⟨0, fun m _ => ⟨0, by simp⟩⟩
      | ha n v x _ _ ih =>
        obtain ⟨m₀, h⟩ := ih
        refine ⟨max m₀ n, fun m hm => ?_⟩
        obtain ⟨y, hy⟩ := h m ((le_max_left _ _).trans hm)
        obtain ⟨y', hy'⟩ := hmove ((le_max_right _ _).trans hm) v
        refine ⟨y' + y, ?_⟩
        rw [DFinsupp.single_add, add_sub_add_comm]
        exact add_mem hy' hy
    obtain ⟨m, h⟩ := hm x
    obtain ⟨y, hy⟩ := h m le_rfl
    have h1 : f m y = 0 := hf m (by
      obtain ⟨x', hx'⟩ := hy
      have h2 := congrArg ψ hx'
      rw [LinearMap.sub_apply, map_sub, hψσ, LinearMap.id_apply, sub_self, map_sub, hx, hψ,
        zero_sub] at h2
      exact neg_eq_zero.1 h2.symm)
    have h2 : .single m y ∈ LinearMap.range (LinearMap.id - σ) :=
      ⟨.single m y, by rw [LinearMap.sub_apply, LinearMap.id_apply, hσ, h1]; simp⟩
    simpa using add_mem hy h2
  · rintro ⟨x, rfl⟩
    rw [LinearMap.sub_apply, map_sub, hψσ, LinearMap.id_apply, sub_self]
  · rw [← LinearMap.range_eq_top, ← top_le_iff, ← hN, iSup_le_iff]
    rintro n _ ⟨x, rfl⟩
    exact ⟨.single n x, hψ n x⟩

/-- **A countably generated flat module** over a noetherian ring has a free resolution of length
one. -/
theorem exists_resolution {b : ℕ → N} (hb : Submodule.span B (Set.range b) = ⊤) :
    ∃ (φ : (ℕ →₀ B) →ₗ[B] ℕ →₀ B) (ψ : (ℕ →₀ B) →ₗ[B] N),
      Function.Injective φ ∧ Function.Exact φ ψ ∧ Function.Surjective ψ := by
  choose K f g' hg hf hb' using fun (x : Σ k, (Fin k →₀ B) →ₗ[B] N) => exists_step x.2
  let s : ℕ → Σ k, (Fin k →₀ B) →ₗ[B] N := fun n => n.rec ⟨0, 0⟩ fun n x => ⟨K x (b n), g' x (b n)⟩
  obtain ⟨φ, ψ, hφ, h, hψ⟩ := exists_telescope (F := fun n => Fin (s n).1 →₀ B)
    (f := fun n => f (s n) (b n)) (g := fun n => (s n).2) (fun n => hg (s n) (b n))
    (fun n => hf (s n) (b n)) (by
      rw [← top_le_iff, ← hb, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact Submodule.mem_iSup_of_mem (n + 1) (hb' (s n) (b n)))
  -- a countable basis
  obtain ⟨e⟩ : Nonempty (((Σ n, Fin (s n).1) ⊕ ℕ) ≃ ℕ) := nonempty_equiv_of_countable
  let E : (ℕ →₀ B) ≃ₗ[B] (Π₀ n, Fin (s n).1 →₀ B) × (ℕ →₀ B) :=
    (Finsupp.domLCongr e.symm).trans ((Finsupp.sumFinsuppLEquivProdFinsupp B).trans
      ((sigmaFinsuppLequivDFinsupp B).prodCongr (.refl B _)))
  refine ⟨E.symm.toLinearMap ∘ₗ φ.prodMap .id ∘ₗ E.toLinearMap, ψ ∘ₗ .fst B _ _ ∘ₗ E.toLinearMap,
    E.symm.injective.comp ((hφ.prodMap Function.injective_id).comp E.injective), fun y => ?_,
    hψ.comp (Prod.fst_surjective.comp E.surjective)⟩
  refine (h (E y).1).trans ⟨fun ⟨x, hx⟩ => ⟨E.symm (x, (E y).2), ?_⟩, ?_⟩
  · simp [hx]
  · rintro ⟨x, rfl⟩
    exact ⟨(E x).1, by simp⟩

end Module.Flat
