import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.HilbertBasis
import Mathlib.Algebra.Group.Torsion
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Elements on the diagonal in noetherian modules with derivations

Let `R` be a commutative ring with a derivation `θ` that acts on an `R`-module, and let `f : R` act
on an element `x` like an endomorphism that commutes with this action. If the derivatives of `x` lie
in a noetherian submodule, a power of `θ f` kills `x`. So `x = 0` if such functions `θ f` have no
common zero, as on a smooth affine scheme.

* `SatakeTheory.CoarseFunctor.exists_pow_smul_eq_zero`: one derivation.
* `SatakeTheory.CoarseFunctor.eq_zero_of_span_eq_top`: functions without a common zero.
* `SatakeTheory.CoarseFunctor.apply_eq_zero_of_derivation`: the class of the diagonal vanishes if it
  comes from a module that finitely many elements generate under a noetherian ring and one function.
-/

open Finset
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The derivatives of a multiple of an element, up to derivatives of smaller order. -/
theorem pow_apply_smul_sub_mem {θ : Derivation ℤ R R} {d : AddMonoid.End H}
    (hd : ∀ (r : R) (y : H), d (r • y) = r • d y + θ r • y) (f : R) (x : H) (i : ℕ) :
    (d ^ (i + 1)) (f • x) - f • (d ^ (i + 1)) x - (i + 1) • θ f • (d ^ i) x ∈
      Submodule.span R ((fun j ↦ (d ^ j) x) '' (range i : Set ℕ)) := by
  have hp (i : ℕ) (y : H) : (d ^ (i + 1)) y = d ((d ^ i) y) := congr($(pow_succ' d i) y)
  induction i with
  | zero => simp [hd]
  | succ i ih =>
    set S : ℕ → Submodule R H := fun i ↦
      Submodule.span R ((fun j ↦ (d ^ j) x) '' (range i : Set ℕ))
    have hS {j i : ℕ} (h : j < i) : (d ^ j) x ∈ S i :=
      Submodule.subset_span ⟨j, by simpa using h, rfl⟩
    have hdS {y : H} (hy : y ∈ S i) : d y ∈ S (i + 1) := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj, rfl⟩ := hy
        exact hp j x ▸ hS (by simpa using hj)
      | zero => exact (map_zero d).symm ▸ zero_mem _
      | add y z _ _ hy hz => exact (map_add d y z).symm ▸ add_mem hy hz
      | smul r y hy h =>
        refine hd r y ▸ add_mem ((S _).smul_mem r h) ((S _).smul_mem _ (?_ : y ∈ S (i + 1)))
        exact Submodule.span_mono (Set.image_mono (by simp)) hy
    have h := add_mem (hdS ih) ((S (i + 1)).smul_mem (θ (θ f)) (nsmul_mem (hS i.lt_succ_self)
      (i + 1)))
    convert h using 1
    simp only [map_sub, map_nsmul, hp, hd]
    module

variable {A : Type*} [Ring A] [Algebra R A] [Module A H] [IsScalarTower R A H]
  {θ : Derivation ℤ R R} {d : AddMonoid.End H} {g : H →ₗ[A] H} {f : R} {x : H}

/-- **Elements on the diagonal** are killed by powers of the derivatives of functions, if their
derivatives lie in a noetherian submodule. -/
theorem exists_pow_smul_eq_zero [IsAddTorsionFree H]
    (hd : ∀ (r : R) (y : H), d (r • y) = r • d y + θ r • y)
    (hg : ∀ y, d (g y) = g (d y)) (hx : g x = f • x) {N : Submodule A H} [IsNoetherian A N]
    (hN : ∀ i : ℕ, (d ^ i) x ∈ N) : ∃ b : ℕ, θ f ^ b • x = 0 := by
  let S : ℕ → Submodule A H := fun b ↦
    Submodule.span A ((fun j ↦ (d ^ j) x) '' (range b : Set ℕ))
  have hS : Monotone S := fun b c h ↦ Submodule.span_mono (Set.image_mono (by simpa using h))
  have hsmul (r : R) (y : H) {P : Submodule A H} (hy : y ∈ P) : r • y ∈ P :=
    algebraMap_smul A r y ▸ P.smul_mem _ hy
  have hgp (i : ℕ) : g ((d ^ i) x) = (d ^ i) (f • x) := by
    rw [← hx]
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ']
      exact (hg _).symm.trans (congrArg d ih)
  have hT (i : ℕ) : ∃ y ∈ S i, g ((d ^ (i + 1)) x) - f • (d ^ (i + 1)) x =
      (i + 1) • θ f • (d ^ i) x + y := by
    refine ⟨_, ?_, (add_sub_cancel _ _).symm⟩
    rw [hgp]
    exact Submodule.span_subset_span R A _ (pow_apply_smul_sub_mem hd f x i)
  have hTS {b : ℕ} {y : H} (hy : y ∈ S (b + 1)) : g y - f • y ∈ S b := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      obtain _ | j := j
      · simp [hx]
      · obtain ⟨y, hy, h⟩ := hT j
        have hj : j < b := by simpa using hj
        have hx : (d ^ j) x ∈ S b := Submodule.subset_span ⟨j, by simpa using hj, rfl⟩
        exact h ▸ add_mem (nsmul_mem (hsmul _ _ hx) _) (hS hj.le hy)
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add, smul_add, add_sub_add_comm]
      exact add_mem hy hz
    | smul a y _ hy =>
      rw [map_smul, smul_comm f a y, ← smul_sub]
      exact (S b).smul_mem a hy
  have key (b : ℕ) : ∀ n m : ℕ, n ≠ 0 → n • θ f ^ m • (d ^ b) x ∈ S b →
      ∃ b : ℕ, θ f ^ b • x = 0 := by
    induction b with
    | zero => exact fun n m hn h ↦ ⟨m, (nsmul_eq_zero_iff_right hn).1 (by simpa [S] using h)⟩
    | succ b ih =>
      intro n m hn h
      obtain ⟨y, hy, e⟩ := hT b
      refine ih (n * (b + 1)) (m + 1) (by positivity) ?_
      have h := sub_mem (hTS h) (nsmul_mem (hsmul (θ f ^ m) y hy) n)
      convert h using 1
      rw [map_nsmul, g.map_smul_of_tower, sub_eq_iff_eq_add.1 e]
      module
  obtain ⟨b, hb⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherian A N›
    ⟨fun b ↦ (S b).comap N.subtype, fun b c h ↦ Submodule.comap_mono (hS h)⟩
  refine key b 1 0 one_ne_zero ?_
  rw [pow_zero, one_smul, one_smul]
  have h : (⟨(d ^ b) x, hN b⟩ : N) ∈ (S (b + 1)).comap N.subtype :=
    Submodule.subset_span ⟨b, by simp, rfl⟩
  exact (hb (b + 1) b.le_succ).ge h

/-- **Elements on the diagonal vanish** if functions without a common zero kill them up to
powers. -/
theorem eq_zero_of_span_eq_top {s : Set R} (hs : Ideal.span s = ⊤)
    (h : ∀ r ∈ s, ∃ b : ℕ, r ^ b • x = 0) : x = 0 := by
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R H x)
  have hI : I.radical = ⊤ := top_le_iff.1 (hs ▸ Ideal.span_le.2 h)
  simpa [I] using (Ideal.eq_top_iff_one _).1 (Ideal.radical_eq_top.1 hI)

section Operators

attribute [local instance] TensorProduct.Algebra.module

/-- Maps that are linear for two commuting actions are linear for the tensor product. -/
theorem map_tensor_smul {O E H H' : Type*} [CommRing O] [Ring E] [AddCommGroup H] [Module O H]
    [Module E H] [SMulCommClass O E H] [AddCommGroup H'] [Module O H'] [Module E H']
    [SMulCommClass O E H'] (u : H →ₗ[E] H') (hu : ∀ (r : O) y, u (r • y) = r • u y)
    (a : O ⊗[ℤ] E) (y : H) : u (a • y) = a • u y := by
  induction a using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg u (zero_smul (O ⊗[ℤ] E) y)).trans (map_zero u)).trans
      (zero_smul (O ⊗[ℤ] E) (u y)).symm
  | tmul r e =>
    rw [TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def, hu, map_smul]
  | add a b ha hb =>
    exact ((congrArg u (add_smul a b y)).trans (map_add u _ _)).trans <|
      (congrArg₂ _ ha hb).trans (add_smul a b _).symm

/-- **The class of the diagonal vanishes.** A ring `A` of operators acts on `M` and `M'`, the map
`φ` respects it, and the functions `f i`, whose derivatives `θ i (f i)` have no common zero, act on
the image of `x` like endomorphisms of `M'` that commute with `A`. If finitely many elements
generate `M` under a noetherian ring and one function `t`, then this image is zero. -/
theorem apply_eq_zero_of_derivation {E O A M M' ι : Type*} [Ring E] [IsNoetherianRing E]
    [CommRing O] [Ring A] [AddCommGroup M] [Module E M] [AddCommGroup M'] [Module E M']
    [IsAddTorsionFree M'] {ρ : A →+* Module.End E M} {ρ' : A →+* Module.End E M'} {φ : M →ₗ[E] M'}
    (hφ : ∀ a y, φ (ρ a y) = ρ' a (φ y)) {j : O →+* A} {t : O} {N : Submodule E M} (hN : N.FG)
    (h : ⨆ e : ℕ, N.map (ρ (j t) ^ e) = ⊤) {θ : ι → Derivation ℤ O O} {d : ι → A}
    (hd : ∀ i r, d i * j r = j r * d i + j (θ i r)) {f : ι → O}
    (hθ : Ideal.span (Set.range fun i ↦ θ i (f i)) = ⊤) {g : ι → Module.End E M'}
    (hg : ∀ i a y, g i (ρ' a y) = ρ' a (g i y)) {x : M}
    (hx : ∀ i, g i (φ x) = ρ' (j (f i)) (φ x)) : φ x = 0 := by
  let _ : Module O M := Module.compHom M (ρ.comp j)
  let _ : Module O M' := Module.compHom M' (ρ'.comp j)
  have : SMulCommClass O E M := ⟨fun r e y ↦ map_smul (ρ (j r)) e y⟩
  have : SMulCommClass O E M' := ⟨fun r e y ↦ map_smul (ρ' (j r)) e y⟩
  have : IsScalarTower O (O ⊗[ℤ] E) M' := ⟨fun r a y ↦ by
    refine (congrArg (· • y) (Algebra.smul_def r a)).trans ((mul_smul _ a y).trans ?_)
    exact (TensorProduct.Algebra.smul_def _ _ _).trans (congrArg (r • ·) (one_smul E _))⟩
  have : IsNoetherian (O ⊗[ℤ] E) M := isNoetherian_of_iSup_map_pow_eq_top (t := ρ (j t))
    (fun e ↦ ⟨1 ⊗ₜ e, fun y ↦ (TensorProduct.Algebra.smul_def _ _ _).trans (one_smul O _)⟩)
    ⟨t ⊗ₜ 1, fun y ↦ (TensorProduct.Algebra.smul_def _ _ _).trans
      (congrArg (ρ (j t)) (one_smul E y))⟩ hN h
  let φ' : M →ₗ[O ⊗[ℤ] E] M' := { φ with map_smul' := map_tensor_smul φ fun r ↦ hφ (j r) }
  let g' (i : ι) : M' →ₗ[O ⊗[ℤ] E] M' :=
    { g i with map_smul' := map_tensor_smul (g i) fun r ↦ hg i (j r) }
  refine eq_zero_of_span_eq_top hθ ?_
  rintro _ ⟨i, rfl⟩
  refine exists_pow_smul_eq_zero (θ := θ i) (d := (ρ' (d i)).toAddMonoidHom) (g := g' i)
    (N := LinearMap.range φ') (fun r y ↦ ?_) (fun y ↦ (hg _ _ _).symm) (hx i) fun n ↦ ?_
  · have := congr(ρ' $(hd i r) y)
    rwa [map_mul, map_add, map_mul] at this
  · induction n with
    | zero => exact ⟨x, rfl⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨ρ (d i) y, (hφ _ y).trans ((congrArg (ρ' (d i)) hy).trans ?_)⟩
      exact congr($(pow_succ' (M := AddMonoid.End M') (ρ' (d i)).toAddMonoidHom n) (φ x)).symm

end Operators

end SatakeTheory.CoarseFunctor
