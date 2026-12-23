/-
Boundary conditions of an open–closed theory with semisimple bulk algebra.
-/
import Canon.Lemmas.OpenClosedTFT.SemisimpleBulk
import Canon.Lemmas.Semisimple.Completeness
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Artinian.Ring

/-!
# Boundary conditions over a semisimple bulk algebra

In a linear category with nondegenerate traces `θ`, central maps `ι` from a bulk algebra, their
adjoints and the Cardy identity, the bulk algebra being a power of an algebraically closed field,
every object is a direct sum of copies of simple objects supported at the points of the spectrum
(Moore–Segal, §3).

## Main statements

* `OpenClosedTFT.BoundaryHyp.trace_comp_comp`: the trace of `η ↦ χ ≫ η ≫ ξ` on `a ⟶ b`.
* `OpenClosedTFT.BoundaryHyp.exists_simple_of_ne_zero`: a point where some object is supported
  carries a simple object, idempotents being split.
* `OpenClosedTFT.BoundaryHyp.exists_sum_eq_point`: `ι_b (ε_x)` splits through a simple object
  supported at `x`.
* `OpenClosedTFT.BoundaryHyp.nonempty_decomposition`: every object is a finite direct sum of
  simple supported objects, one for each point.
-/

open CategoryTheory Module

namespace OpenClosedTFT

universe u v w

variable (k : Type*) [Field k] (C : Type w) [CommRing C] [Algebra k C]
  (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B]

/-- The axioms of boundary conditions over the bulk algebra `(C, θC)`: traces `θ` with
nondegenerate cyclic pairings, central unital algebra maps `ι`, their adjoints `adj`, and the
Cardy identity in every pair of dual bases. -/
structure BoundaryHyp (θC : C →ₗ[k] k) (θ : ∀ a : B, (a ⟶ a) →ₗ[k] k)
    (ι : ∀ a : B, C →ₗ[k] (a ⟶ a)) (adj : ∀ a : B, (a ⟶ a) →ₗ[k] C) : Prop where
  /-- The bulk form is nondegenerate. -/
  bulk_nondegenerate : ∀ c, (∀ c', θC (c * c') = 0) → c = 0
  /-- Morphism spaces are finite-dimensional. -/
  finite : ∀ a b : B, FiniteDimensional k (a ⟶ b)
  /-- The trace is cyclic. -/
  cyclic : ∀ (a b : B) (ψ : a ⟶ b) (φ : b ⟶ a), θ a (ψ ≫ φ) = θ b (φ ≫ ψ)
  /-- The pairing of `a ⟶ b` and `b ⟶ a` is nondegenerate. -/
  nondegenerate : ∀ (a b : B) (ψ : a ⟶ b), (∀ φ : b ⟶ a, θ a (ψ ≫ φ) = 0) → ψ = 0
  /-- `ι` is unital. -/
  map_one : ∀ a, ι a 1 = 𝟙 a
  /-- `ι` is multiplicative. -/
  map_mul : ∀ a c d, ι a (c * d) = ι a c ≫ ι a d
  /-- `ι` is central. -/
  central : ∀ (a b : B) (c : C) (ψ : a ⟶ b), ι a c ≫ ψ = ψ ≫ ι b c
  /-- `adj` is adjoint to `ι`. -/
  adjoint : ∀ a ψ c, θC (adj a ψ * c) = θ a (ψ ≫ ι a c)
  /-- The Cardy identity. -/
  cardy : ∀ (a b : B) (n : ℕ) (ψ : Basis (Fin n) k (a ⟶ b)) (ψ' : Fin n → (b ⟶ a)),
    (∀ ν μ, θ b (ψ' ν ≫ ψ μ) = if μ = ν then 1 else 0) →
    ∀ χ : a ⟶ a, ∑ μ, ψ' μ ≫ χ ≫ ψ μ = ι b (adj a χ)

variable {k C B} {θC : C →ₗ[k] k} {θ : ∀ a : B, (a ⟶ a) →ₗ[k] k}
  {ι : ∀ a : B, C →ₗ[k] (a ⟶ a)} {adj : ∀ a : B, (a ⟶ a) →ₗ[k] C}

namespace BoundaryHyp

variable (H : BoundaryHyp k C B θC θ ι adj)
include H

/-- A basis of `a ⟶ b` has a dual family in `b ⟶ a`, which computes its coordinates. -/
theorem exists_dual_basis (a b : B) :
    ∃ (n : ℕ) (ψ : Basis (Fin n) k (a ⟶ b)) (ψ' : Fin n → (b ⟶ a)),
      (∀ ν μ, θ b (ψ' ν ≫ ψ μ) = if μ = ν then 1 else 0) ∧
        ∀ η μ, ψ.repr η μ = θ b (ψ' μ ≫ η) := by
  have := H.finite a b
  have := H.finite b a
  let P : ∀ x y : B, (y ⟶ x) →ₗ[k] Dual k (x ⟶ y) := fun x y =>
    (Linear.comp (S := k) y x y).compr₂ (θ y)
  have hP : ∀ x y, Function.Injective (P x y) := fun x y =>
    (injective_iff_map_eq_zero _).2 fun φ hφ =>
      H.nondegenerate y x φ fun ψ => by simpa [P] using LinearMap.congr_fun hφ ψ
  have hle : ∀ x y : B, finrank k (y ⟶ x) ≤ finrank k (x ⟶ y) := fun x y => by
    have := H.finite x y
    have := H.finite y x
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective (hP x y)
  have hs : Function.Surjective (P a b) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; exact le_antisymm (hle a b) (hle b a))).1 (hP a b)
  let ψ := Module.finBasis k (a ⟶ b)
  choose ψ' hψ' using fun ν => hs (ψ.coord ν)
  have hr : ∀ η μ, ψ.repr η μ = θ b (ψ' μ ≫ η) := fun η μ => by
    simpa [P] using (LinearMap.congr_fun (hψ' μ) η).symm
  refine ⟨_, ψ, ψ', fun ν μ => ?_, hr⟩
  rw [← hr, Basis.repr_self, Finsupp.single_apply]

/-- The trace of `η ↦ χ ≫ η ≫ ξ` on `a ⟶ b` is the bulk pairing of the adjoints of `χ` and
`ξ`. -/
theorem trace_comp_comp (a b : B) (χ : a ⟶ a) (ξ : b ⟶ b) :
    LinearMap.trace k (a ⟶ b) (Linear.leftComp k b χ ∘ₗ Linear.rightComp k a ξ) =
      θC (adj b ξ * adj a χ) := by
  obtain ⟨n, ψ, ψ', hd, hr⟩ := H.exists_dual_basis a b
  rw [LinearMap.trace_eq_matrix_trace k ψ, Matrix.trace, H.adjoint, ← H.cardy a b n ψ ψ' hd χ,
    Preadditive.comp_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [H.cyclic b b ξ, Matrix.diag_apply, LinearMap.toMatrix_apply, hr]
  simp [Category.assoc]

variable {X : Type*} [Fintype X] [DecidableEq X] (φ : C ≃ₐ[k] (X → k))

/-- The unit of an object is the sum of the images of the points. -/
theorem sum_point (a : B) : ∑ i, ι a (φ.symm (Pi.single i 1)) = 𝟙 a := by
  rw [← map_sum, ← map_sum, Finset.univ_sum_single (fun _ : X => (1 : k))]
  show ι a (φ.symm 1) = 𝟙 a
  rw [_root_.map_one, H.map_one]

omit [Fintype X] in
/-- On an object supported at the point `i`, `ι` is evaluation at `i`. -/
theorem ι_eq_smul {i : X} {a : B} (ha : ι a (φ.symm (Pi.single i 1)) = 𝟙 a) (c : C) :
    ι a c = φ c i • 𝟙 a := by
  calc ι a c = ι a c ≫ ι a (φ.symm (Pi.single i 1)) := by rw [ha, Category.comp_id]
    _ = φ c i • 𝟙 a := by rw [← H.map_mul, mul_symm_single, map_smul, ha]

omit [Fintype X] in
/-- On an object supported at the point `i`, the adjoint is a multiple of that point. -/
theorem adj_eq_smul {i : X} {a : B} (ha : ι a (φ.symm (Pi.single i 1)) = 𝟙 a) (χ : a ⟶ a) :
    adj a χ = (θ a χ / θC (φ.symm (Pi.single i 1))) • φ.symm (Pi.single i 1) := by
  refine sub_eq_zero.1 (H.bulk_nondegenerate _ fun c => ?_)
  rw [sub_mul, map_sub, sub_eq_zero, H.adjoint, H.ι_eq_smul φ ha, Linear.comp_smul,
    Category.comp_id, map_smul, smul_mul_assoc, map_smul, mul_comm (φ.symm _), mul_symm_single,
    map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have := weight_ne_zero φ H.bulk_nondegenerate i
  field_simp

omit [Fintype X] in
/-- The trace of `η ↦ χ ≫ η ≫ ξ` on the endomorphisms of an object supported at `i`. -/
theorem trace_supported {i : X} {a : B}
    (ha : ι a (φ.symm (Pi.single i 1)) = 𝟙 a) (χ ξ : a ⟶ a) :
    LinearMap.trace k (a ⟶ a) (Linear.leftComp k a χ ∘ₗ Linear.rightComp k a ξ) =
      θ a χ * θ a ξ / θC (φ.symm (Pi.single i 1)) := by
  rw [H.trace_comp_comp, H.adjoint, H.adj_eq_smul φ ha, map_smul, ha, Linear.comp_smul,
    Category.comp_id, map_smul, smul_eq_mul]
  ring

omit [Fintype X] in
/-- The endomorphism algebra of an object supported at one point is semisimple. -/
theorem isSemisimpleRing_end [CharZero k] {i : X} {a : B}
    (ha : ι a (φ.symm (Pi.single i 1)) = 𝟙 a) : IsSemisimpleRing (End a) := by
  have := H.finite a a
  have : FiniteDimensional k (End a) := H.finite a a
  have : IsArtinianRing (End a) := IsArtinianRing.of_finite k (End a)
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  by_cases h1 : 𝟙 a = 0
  · rw [← Category.comp_id (show a ⟶ a from ψ), h1, Limits.comp_zero]
  obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := End a)
  have hdim := H.trace_supported φ ha (𝟙 a) (𝟙 a)
  have hid : Linear.leftComp k a (𝟙 a) ∘ₗ Linear.rightComp k a (𝟙 a) = LinearMap.id := by
    ext; simp
  rw [hid, LinearMap.trace_id] at hdim
  have h1' : θ a (𝟙 a) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div, Nat.cast_eq_zero] at hdim
    have := finrank_zero_iff.1 hdim
    exact h1 (Subsingleton.elim _ _)
  refine H.nondegenerate a a ψ fun χ => ?_
  have hmem : (show End a from ψ ≫ χ) ∈ Ring.jacobson (End a) := by
    simpa [End.mul_def] using Ideal.mul_mem_left _ (show End a from χ) hψ
  have hnil : (show End a from ψ ≫ χ) ^ N = 0 := by
    have := Ideal.pow_mem_pow hmem N
    rwa [hN] at this
  have hL : IsNilpotent (Linear.leftComp k a (ψ ≫ χ) ∘ₗ Linear.rightComp k a (𝟙 a)) := by
    refine ⟨N, ?_⟩
    have key : ∀ n, ((Linear.leftComp k a (ψ ≫ χ) ∘ₗ Linear.rightComp k a (𝟙 a)) ^ n :
        Module.End k (a ⟶ a)) = Linear.leftComp k a ((show End a from ψ ≫ χ) ^ n : End a) := by
      intro n
      induction n with
      | zero => ext η; simp [End.one_def]
      | succ n ih =>
        ext η
        rw [pow_succ, Module.End.mul_apply, ih, pow_succ']
        simp [End.mul_def, Category.assoc]
    rw [key, hnil]
    ext η
    simp
  have ht := (LinearMap.isNilpotent_trace_of_isNilpotent hL).eq_zero
  rw [H.trace_supported φ ha, div_eq_zero_iff, mul_eq_zero] at ht
  exact (ht.resolve_right (weight_ne_zero φ H.bulk_nondegenerate i)).resolve_right h1'

omit [Fintype X] in
/-- An object supported at a point where some idempotent has one-dimensional corner contains a
simple object. -/
theorem exists_simple_of_corner [IsIdempotentComplete B] {i : X} {a : B}
    (ha : ι a (φ.symm (Pi.single i 1)) = 𝟙 a) {p : a ⟶ a} (hp : p ≫ p = p) (hp0 : p ≠ 0)
    (hcorner : ∀ f : a ⟶ a, ∃ c : k, p ≫ f ≫ p = c • p) :
    ∃ s : B, ι s (φ.symm (Pi.single i 1)) = 𝟙 s ∧ 𝟙 s ≠ 0 ∧
      ∀ f : s ⟶ s, ∃ c : k, f = c • 𝟙 s := by
  obtain ⟨s, j, e, hje, hej⟩ := IsIdempotentComplete.idempotents_split a p hp
  refine ⟨s, ?_, fun h => hp0 ?_, fun f => ?_⟩
  · rw [← Category.comp_id (ι s _), ← hje, ← Category.assoc, H.central s a, ha, Category.comp_id]
  · rw [← hej, ← Category.id_comp j, h, Limits.zero_comp, Limits.comp_zero]
  · obtain ⟨c, hc⟩ := hcorner (e ≫ f ≫ j)
    refine ⟨c, ?_⟩
    have hpj : j ≫ p = j := by rw [← hej, ← Category.assoc, hje, Category.id_comp]
    have hpe : p ≫ e = e := by rw [← hej, Category.assoc, hje, Category.comp_id]
    calc f = (j ≫ e) ≫ f ≫ (j ≫ e) := by simp [hje]
      _ = j ≫ (p ≫ (e ≫ f ≫ j) ≫ p) ≫ e := by
        simp [← hej, Category.assoc, reassoc_of% hje, hje]
      _ = c • 𝟙 s := by rw [hc, Linear.smul_comp, Linear.comp_smul, hpe, hje]

omit [Fintype X] in
/-- A point at which some object is supported carries a simple object. -/
theorem exists_simple_of_ne_zero [IsAlgClosed k] [CharZero k] [IsIdempotentComplete B] {i : X}
    {b : B} (hb : ι b (φ.symm (Pi.single i 1)) ≠ 0) :
    ∃ s : B, ι s (φ.symm (Pi.single i 1)) = 𝟙 s ∧ 𝟙 s ≠ 0 ∧
      ∀ f : s ⟶ s, ∃ c : k, f = c • 𝟙 s := by
  have hP : ι b (φ.symm (Pi.single i 1)) ≫ ι b (φ.symm (Pi.single i 1)) =
      ι b (φ.symm (Pi.single i 1)) := by
    rw [← H.map_mul, mul_symm_single]
    simp
  obtain ⟨a, j, e, hje, hej⟩ := IsIdempotentComplete.idempotents_split b _ hP
  have ha : ι a (φ.symm (Pi.single i 1)) = 𝟙 a := by
    rw [← Category.comp_id (ι a _), ← hje, ← Category.assoc, H.central a b, ← hej]
    simp [reassoc_of% hje, hje]
  have := H.isSemisimpleRing_end φ ha
  have : FiniteDimensional k (End a) := H.finite a a
  obtain ⟨n, d, hd, ⟨F⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (End a)
  cases n with
  | zero =>
    refine absurd ?_ hb
    have h1 : 𝟙 a = 0 := F.injective (funext fun q => q.elim0)
    rw [← hej, ← Category.id_comp j, h1, Limits.zero_comp, Limits.comp_zero]
  | succ n =>
    let z : Fin (d 0) := ⟨0, Nat.pos_of_ne_zero (NeZero.ne (d 0))⟩
    let E : (q : Fin (n + 1)) → Matrix (Fin (d q)) (Fin (d q)) k :=
      Pi.single 0 (Matrix.single z z 1)
    have hE : ∀ M, E * M * E = M 0 z z • E := fun M => by
      funext q
      by_cases hq : q = 0
      · subst hq
        simp [E, Matrix.single_mul_mul_single, Matrix.smul_single]
      · simp [E, hq]
    refine H.exists_simple_of_corner φ ha (p := (F.symm E : End a)) ?_ ?_ fun f => ?_
    · have h := hE 1
      rw [mul_one] at h
      have := congrArg F.symm h
      simpa [map_mul, End.mul_def] using this
    · intro h0
      have h := congrArg (fun M => M 0 z z) (congrArg F h0)
      simp [E] at h
    · refine ⟨F f 0 z z, ?_⟩
      have h := congrArg F.symm (hE (F f))
      simpa [map_mul, map_smul, End.mul_def, Category.assoc] using h

omit [Fintype X] in
/-- Two objects supported at different points have no morphisms between them. -/
theorem eq_zero_of_ne {i j : X} (hij : i ≠ j) {a b : B}
    (ha : ι a (φ.symm (Pi.single i 1)) = 𝟙 a) (hb : ι b (φ.symm (Pi.single j 1)) = 𝟙 b)
    (f : a ⟶ b) : f = 0 := by
  rw [← Category.id_comp f, ← ha, H.central a b, H.ι_eq_smul φ hb]
  simp [Ne.symm hij]

omit [Fintype X] in
/-- The image of a point in an object factors through any simple object supported at that point,
by morphisms which are orthonormal for composition. -/
theorem exists_sum_eq_point {i : X} {s : B} (hs : ι s (φ.symm (Pi.single i 1)) = 𝟙 s)
    (hs0 : 𝟙 s ≠ 0) (hscal : ∀ f : s ⟶ s, ∃ c : k, f = c • 𝟙 s) (b : B) :
    ∃ (n : ℕ) (p : Basis (Fin n) k (s ⟶ b)) (q : Fin n → (b ⟶ s)),
      (∀ μ ν, p μ ≫ q ν = if μ = ν then 𝟙 s else 0) ∧
        ∑ μ, q μ ≫ p μ = ι b (φ.symm (Pi.single i 1)) := by
  have ht : θ s (𝟙 s) ≠ 0 := fun h0 => hs0 <| H.nondegenerate s s _ fun χ => by
    obtain ⟨c, rfl⟩ := hscal χ
    simp [h0]
  have := H.finite s s
  have hdim := H.trace_supported φ hs (𝟙 s) (𝟙 s)
  have hid : Linear.leftComp k s (𝟙 s) ∘ₗ Linear.rightComp k s (𝟙 s) = LinearMap.id := by
    ext; simp
  have h1 : finrank k (s ⟶ s) = 1 := finrank_eq_one _ hs0 fun f => by
    obtain ⟨c, hc⟩ := hscal f
    exact ⟨c, hc.symm⟩
  rw [hid, LinearMap.trace_id, h1, Nat.cast_one] at hdim
  obtain ⟨n, ψ, ψ', hd, -⟩ := H.exists_dual_basis s b
  refine ⟨n, ψ, fun ν => θ s (𝟙 s) • ψ' ν, fun μ ν => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hscal (ψ μ ≫ ψ' ν)
    have h := H.cyclic s b (ψ μ) (ψ' ν)
    rw [hd, hc, map_smul, smul_eq_mul] at h
    rw [Linear.comp_smul, hc, smul_smul, mul_comm, h]
    split_ifs <;> simp
  · have h := H.cardy s b n ψ ψ' hd (𝟙 s)
    simp only [Category.id_comp, H.adj_eq_smul φ hs, map_smul] at h
    simp only [Linear.smul_comp, ← Finset.smul_sum]
    rw [h, smul_smul, ← mul_div_assoc, ← hdim, one_smul]

/-- Given a simple object at every point, every object is a finite direct sum of them. -/
theorem nonempty_decomposition (S : X → B) (hs : ∀ i, ι (S i) (φ.symm (Pi.single i 1)) = 𝟙 (S i))
    (hs0 : ∀ i, 𝟙 (S i) ≠ 0) (hscal : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i)) (b : B) :
    Nonempty (Semisimple.Decomposition S b) := by
  choose n p q hpq hsum using fun i => H.exists_sum_eq_point φ (hs i) (hs0 i) (hscal i) b
  let e := Fintype.equivFin (Σ i, Fin (n i))
  refine ⟨⟨_, fun j => (e.symm j).1, fun j => p _ (e.symm j).2, fun j => q _ (e.symm j).2,
    fun j => by rw [hpq, if_pos rfl], fun j j' hjj' => ?_, ?_⟩⟩
  · have hne : e.symm j ≠ e.symm j' := e.symm.injective.ne hjj'
    revert hne
    generalize e.symm j = x, e.symm j' = y
    obtain ⟨i, μ⟩ := x
    obtain ⟨i', ν⟩ := y
    intro hne
    by_cases hii : i = i'
    · subst hii
      rw [hpq, if_neg fun h => hne (congrArg (Sigma.mk i) h)]
    · exact H.eq_zero_of_ne φ hii (hs i) (hs i') _
  · rw [Equiv.sum_comp e.symm (fun x => q x.1 x.2 ≫ p x.1 x.2), Fintype.sum_sigma]
    simp only [hsum, H.sum_point φ]

end BoundaryHyp

end OpenClosedTFT
