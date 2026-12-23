/-
Covolumes of lattices along a long exact sequence.
-/
import Canon.Lemmas.Torsion.LatticeSequence
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Covolumes along a long exact sequence

For a finitely generated abelian group `X` with real coordinates `u`, the squared covolume
`Module.latticeVolume u c` is the squared determinant of the coordinates of lifts `c` of a basis
of `X / tors X`, divided by `|tors X| ^ 2`.  It is multiplicative in short exact sequences with
adapted coordinates (`Module.exists_latticeVolume_range`), so along a long exact sequence
`⋯ → A q → B q → C q → A (q + 1) → ⋯` with adapted coordinates the alternating product of
`vol (A q) vol (C q) / vol (B q)` is one (`Module.prod_latticeVolume_of_exact`).  This is the
gluing of torsions.
-/

noncomputable section

open Submodule Matrix

namespace Module

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The squared covolume of the lattice of `X` in the coordinates `u`, divided by the square of
the order of the torsion, computed on lifts `c` of a basis. -/
def latticeVolume {ι : Type*} [Fintype ι] [DecidableEq ι] (u : X →ₗ[ℤ] ι → ℝ) (c : ι → X) : ℝ :=
  ((Matrix.of fun i j => u (c j) i).det / Nat.card (torsion ℤ X)) ^ 2

/-- Real coordinates do not see torsion. -/
theorem real_coordinates_of_mem_torsion {ι : Type*} (u : X →ₗ[ℤ] ι → ℝ) {x : X}
    (h : x ∈ torsion ℤ X) : u x = 0 := by
  obtain ⟨r, hr⟩ := (mem_torsion_iff x).1 h
  have h' := congrArg u hr
  rw [Submonoid.smul_def, map_zsmul, map_zero, zsmul_eq_mul] at h'
  funext i
  have := congrFun h' i
  simp only [Pi.mul_apply, Pi.intCast_apply, Pi.zero_apply, mul_eq_zero, Int.cast_eq_zero] at this
  exact this.resolve_left (nonZeroDivisors.coe_ne_zero r)

/-- Real coordinates from the coordinates in a lattice basis. -/
theorem real_coordinates_eq_sum {ι μ : Type*} [Fintype μ] (u : X →ₗ[ℤ] ι → ℝ)
    (b : Basis μ ℤ (X ⧸ torsion ℤ X)) {c : μ → X}
    (hc : ∀ j, mkQ (torsion ℤ X) (c j) = b j) (x : X) (i : ι) :
    u x i = ∑ j, (b.repr (mkQ _ x) j : ℝ) * u (c j) i := by
  have h : x - ∑ j, b.repr (mkQ _ x) j • c j ∈ torsion ℤ X := by
    rw [← Quotient.mk_eq_zero, ← mkQ_apply, map_sub, map_sum]
    simp only [map_zsmul, hc]
    rw [b.sum_repr, sub_self]
  have h' := congrFun (real_coordinates_of_mem_torsion u h) i
  rw [map_sub, map_sum, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Finset.sum_apply] at h'
  rw [h']
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul]

variable [Module.Finite ℤ X] [Module.Finite ℤ Y] {ρ σ τ : ℕ}

omit [Module.Finite ℤ Y] in
/-- **A step of an exact sequence.**  Let `K` be the kernel of `g : X → Y`, with a lattice basis
indexed by the first part of the coordinates of `X`, and let `g` carry the second part of the
coordinates of `X` to the first part of those of `Y`.  Then the lattice of the range of `g` has
a basis indexed by that part and the squared covolumes multiply. -/
theorem exists_latticeVolume_range {g : X →ₗ[ℤ] Y} {uX : X →ₗ[ℤ] Fin ρ ⊕ Fin σ → ℝ}
    {uY : Y →ₗ[ℤ] Fin σ ⊕ Fin τ → ℝ} (hu : ∀ x i, uY (g x) (.inl i) = uX x (.inr i))
    {K : Submodule ℤ X} (hK : K = LinearMap.ker g)
    (bK : Basis (Fin ρ) ℤ (K ⧸ torsion ℤ K)) {k : Fin ρ → K}
    (hk : ∀ i, mkQ (torsion ℤ K) (k i) = bK i)
    (bX : Basis (Fin ρ ⊕ Fin σ) ℤ (X ⧸ torsion ℤ X)) {x : Fin ρ ⊕ Fin σ → X}
    (hx : ∀ i, mkQ (torsion ℤ X) (x i) = bX i) :
    ∃ (bI : Basis (Fin σ) ℤ (LinearMap.range g ⧸ torsion ℤ (LinearMap.range g)))
      (w : Fin σ → LinearMap.range g), (∀ i, mkQ (torsion ℤ (LinearMap.range g)) (w i) = bI i) ∧
        latticeVolume uX x =
          latticeVolume (LinearMap.funLeft ℤ ℝ Sum.inl ∘ₗ uX ∘ₗ K.subtype) k *
            latticeVolume (LinearMap.funLeft ℤ ℝ Sum.inl ∘ₗ uY ∘ₗ (LinearMap.range g).subtype)
              w := by
  classical
  have : Module.Free ℤ (LinearMap.range g ⧸ torsion ℤ (LinearMap.range g)) :=
    Module.free_of_finite_type_torsion_free'
  let b₀ := Module.finBasis ℤ (LinearMap.range g ⧸ torsion ℤ (LinearMap.range g))
  have hexact : LinearMap.range K.subtype = LinearMap.ker g.rangeRestrict := by
    rw [range_subtype, hK, LinearMap.ker_rangeRestrict]
  choose y hy using fun i => mkQ_surjective (torsion ℤ (LinearMap.range g)) (b₀ i)
  choose w₀ hw₀ using fun i => g.surjective_rangeRestrict (y i)
  obtain ⟨⟨e⟩, -⟩ := card_torsion_mul_det_of_exact (f := K.subtype) (g := g.rangeRestrict) bK bX
    b₀ K.injective_subtype g.surjective_rangeRestrict hexact hk (c := w₀)
    (fun i => by rw [hw₀, hy])
  have hcard : finrank ℤ (LinearMap.range g ⧸ torsion ℤ (LinearMap.range g)) = σ := by
    simpa using Fintype.card_congr e
  let bI := b₀.reindex (finCongr hcard)
  let w : Fin σ → LinearMap.range g := fun i => y ((finCongr hcard).symm i)
  have hw : ∀ i, mkQ (torsion ℤ (LinearMap.range g)) (w i) = bI i := fun i => by
    simp [w, bI, hy]
  refine ⟨bI, w, hw, ?_⟩
  let c : Fin σ → X := fun i => w₀ ((finCongr hcard).symm i)
  have hc : ∀ i, g.rangeRestrict (c i) = w i := fun i => hw₀ _
  obtain ⟨-, hdet⟩ := card_torsion_mul_det_of_exact (f := K.subtype) (g := g.rangeRestrict) bK bX
    bI K.injective_subtype g.surjective_rangeRestrict hexact hk (c := c)
    (fun i => by rw [hc, hw])
  set v := fun z => mkQ (torsion ℤ X) (Sum.elim (fun i => K.subtype (k i)) c z) with hv
  set MK : Matrix (Fin ρ) (Fin ρ) ℝ := Matrix.of fun i j => uX (k j : X) (.inl i) with hMK
  set MI : Matrix (Fin σ) (Fin σ) ℝ := Matrix.of fun i j => uY (w j : Y) (.inl i) with hMI
  set MX : Matrix (Fin ρ ⊕ Fin σ) (Fin ρ ⊕ Fin σ) ℝ := Matrix.of fun i j => uX (x j) i
  have hmul : MX * (bX.toMatrix v).map (Int.cast : ℤ → ℝ) =
      fromBlocks MK (Matrix.of fun i j => uX (c j) (.inl i)) 0 MI := by
    ext i j
    have e : (MX * (bX.toMatrix v).map (Int.cast : ℤ → ℝ)) i j =
        uX (Sum.elim (fun i => K.subtype (k i)) c j) i := by
      rw [real_coordinates_eq_sum uX bX hx _ i, mul_apply]
      exact Finset.sum_congr rfl fun z _ => by
        simp [MX, v, Basis.toMatrix_apply, mul_comm]
    rw [e]
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · rw [fromBlocks_apply₂₁, Matrix.zero_apply, ← hu, Sum.elim_inl,
        show g (K.subtype (k j)) = 0 from LinearMap.mem_ker.1 (hK ▸ (k j).2), map_zero]
      rfl
    · rw [fromBlocks_apply₂₂, hMI, of_apply, ← hc, ← hu]
      rfl
  have h₁ := congrArg Matrix.det hmul
  rw [det_mul, det_fromBlocks_zero₂₁] at h₁
  have h₂ := congrArg (Int.cast : ℤ → ℝ) hdet
  rw [det_mul, det_transpose] at h₂
  push_cast [Int.cast_det] at h₂
  have htX : (Nat.card (torsion ℤ X) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_torsion_pos X).ne'
  have htK : (Nat.card (torsion ℤ K) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_torsion_pos K).ne'
  have htI : (Nat.card (torsion ℤ (LinearMap.range g)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_torsion_pos _).ne'
  change (MX.det / _) ^ 2 = (MK.det / _) ^ 2 * (MI.det / _) ^ 2
  field_simp
  set P := ((bX.toMatrix v).map (Int.cast : ℤ → ℝ)).det
  linear_combination
    (Nat.card (torsion ℤ X) : ℝ) ^ 2 * (MX.det * P + MK.det * MI.det) * h₁ - MX.det ^ 2 * h₂

variable {A B C : ℕ → Type*} [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)]
  [∀ q, AddCommGroup (C q)] [∀ q, Module.Finite ℤ (A q)] [∀ q, Module.Finite ℤ (B q)]
  [∀ q, Module.Finite ℤ (C q)] {a : ∀ q, A q →ₗ[ℤ] B q} {b : ∀ q, B q →ₗ[ℤ] C q}
  {δ : ∀ q, C q →ₗ[ℤ] A (q + 1)} {r s t : ℕ → ℕ}

/-- **The gluing of torsions.**  Along a long exact sequence of finitely generated abelian
groups with real coordinates in which every map carries the second part of the coordinates to
the first part of the next ones, the alternating product of the squared covolumes is one. -/
theorem prod_latticeVolume_of_exact (hinj : Function.Injective (a 0))
    (hab : ∀ q, LinearMap.range (a q) = LinearMap.ker (b q))
    (hbδ : ∀ q, LinearMap.range (b q) = LinearMap.ker (δ q))
    (hδa : ∀ q, LinearMap.range (δ q) = LinearMap.ker (a (q + 1))) (hr : r 0 = 0)
    {uA : ∀ q, A q →ₗ[ℤ] Fin (r q) ⊕ Fin (s q) → ℝ}
    {uB : ∀ q, B q →ₗ[ℤ] Fin (s q) ⊕ Fin (t q) → ℝ}
    {uC : ∀ q, C q →ₗ[ℤ] Fin (t q) ⊕ Fin (r (q + 1)) → ℝ}
    (hua : ∀ q x i, uB q (a q x) (.inl i) = uA q x (.inr i))
    (hub : ∀ q x i, uC q (b q x) (.inl i) = uB q x (.inr i))
    (huδ : ∀ q x i, uA (q + 1) (δ q x) (.inl i) = uC q x (.inr i))
    (bA : ∀ q, Basis (Fin (r q) ⊕ Fin (s q)) ℤ (A q ⧸ torsion ℤ (A q)))
    (bB : ∀ q, Basis (Fin (s q) ⊕ Fin (t q)) ℤ (B q ⧸ torsion ℤ (B q)))
    (bC : ∀ q, Basis (Fin (t q) ⊕ Fin (r (q + 1))) ℤ (C q ⧸ torsion ℤ (C q)))
    {cA : ∀ q, Fin (r q) ⊕ Fin (s q) → A q} (hA : ∀ q i, mkQ _ (cA q i) = bA q i)
    {cB : ∀ q, Fin (s q) ⊕ Fin (t q) → B q} (hB : ∀ q i, mkQ _ (cB q i) = bB q i)
    {cC : ∀ q, Fin (t q) ⊕ Fin (r (q + 1)) → C q} (hC : ∀ q i, mkQ _ (cC q i) = bC q i)
    (hne : ∀ q, latticeVolume (uA q) (cA q) ≠ 0 ∧ latticeVolume (uB q) (cB q) ≠ 0)
    {n : ℕ} (hn : Subsingleton (A n)) :
    ∏ q ∈ Finset.range n, (latticeVolume (uA q) (cA q) * latticeVolume (uC q) (cC q) /
      latticeVolume (uB q) (cB q)) ^ ((-1 : ℤ) ^ q) = 1 := by
  classical
  suffices h : ∀ q, ∃ (K : Submodule ℤ (A q)) (_ : K = LinearMap.ker (a q))
      (bK : Basis (Fin (r q)) ℤ (K ⧸ torsion ℤ K)) (k : Fin (r q) → K),
      (∀ i, mkQ (torsion ℤ K) (k i) = bK i) ∧
        ∏ p ∈ Finset.range q, (latticeVolume (uA p) (cA p) * latticeVolume (uC p) (cC p) /
            latticeVolume (uB p) (cB p)) ^ ((-1 : ℤ) ^ p) =
          latticeVolume (LinearMap.funLeft ℤ ℝ Sum.inl ∘ₗ uA q ∘ₗ K.subtype) k ^
            (-(-1 : ℤ) ^ q) by
    obtain ⟨K, -, bK, k, -, h⟩ := h n
    have : IsEmpty (Fin (r n)) := ⟨fun i => bK.ne_zero i (Subsingleton.elim _ _)⟩
    rw [h, latticeVolume, det_isEmpty, Nat.card_of_subsingleton (0 : torsion ℤ K)]
    simp
  intro q
  induction q with
  | zero =>
    have hK : Subsingleton (LinearMap.ker (a 0)) := by
      rw [LinearMap.ker_eq_bot.2 hinj]
      infer_instance
    have : IsEmpty (Fin (r 0)) := by rw [hr]; infer_instance
    refine ⟨_, rfl, Basis.empty _, isEmptyElim, isEmptyElim, ?_⟩
    rw [Finset.range_zero, Finset.prod_empty, latticeVolume, det_isEmpty,
      Nat.card_of_subsingleton (0 : torsion ℤ (LinearMap.ker (a 0)))]
    simp
  | succ q ih =>
    obtain ⟨K, hK, bK, k, hk, ih⟩ := ih
    obtain ⟨bI, w, hw, h₁⟩ := exists_latticeVolume_range (hua q) hK bK hk (bA q) (hA q)
    obtain ⟨bJ, w', hw', h₂⟩ := exists_latticeVolume_range (hub q) (hab q) bI hw (bB q) (hB q)
    obtain ⟨bL, w'', hw'', h₃⟩ := exists_latticeVolume_range (hu := huδ q) (hK := hbδ q) bJ hw'
      (bC q) (hC q)
    refine ⟨_, hδa q, bL, w'', hw'', ?_⟩
    obtain ⟨hneA, hneB⟩ := hne q
    rw [h₁] at hneA
    rw [h₂] at hneB
    obtain ⟨hK0, hI0⟩ := mul_ne_zero_iff.1 hneA
    obtain ⟨-, hJ0⟩ := mul_ne_zero_iff.1 hneB
    rw [Finset.prod_range_succ, ih, h₁, h₂, h₃, pow_succ, mul_neg, mul_one, neg_neg,
      _root_.zpow_neg, ← div_eq_inv_mul, div_eq_iff (zpow_ne_zero _ hK0), ← mul_zpow]
    congr 1
    field_simp

end Module
