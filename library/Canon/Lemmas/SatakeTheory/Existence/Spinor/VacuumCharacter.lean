import Canon.Lemmas.SatakeTheory.Existence.Spinor.Spinors
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The character of a spinor on the vacuum

A spinor that preserves a Lagrangian submodule `L` multiplies the vacuum by a scalar.  The square of
this scalar is the norm of the spinor times the determinant of its action on `L`, read modulo the
vectors of `L` orthogonal to the isotropic half of any sufficiently large dual system.

## Main definitions

* `SatakeTheory.deepPart Q L f`: the vectors of `L` orthogonal to the vectors `f`.

## Main results

* `SatakeTheory.IsSpinor.exists_finset_sq_eq`: the square of the character.
-/

open CliffordAlgebra QuadraticMap

namespace SatakeTheory

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}
  {L : Submodule R V}

variable (Q L) in
/-- The vectors of `L` orthogonal to given vectors. -/
def deepPart {n : ℕ} (f : Fin n → V) : Submodule R V where
  carrier := {v | v ∈ L ∧ ∀ i, polar Q v (f i) = 0}
  add_mem' hv hw := ⟨add_mem hv.1 hw.1, fun i => by rw [polar_add_left, hv.2, hw.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun i => polar_zero_left _ _⟩
  smul_mem' r v hv := ⟨L.smul_mem r hv.1, fun i => by rw [polar_smul_left, hv.2, smul_zero]⟩

/-- An element of the Clifford algebra commutes, up to its parity, with the vectors orthogonal to
finitely many ones. -/
theorem exists_finset_ι_mul_eq (y : CliffordAlgebra Q) :
    ∃ F : Finset V, ∀ v : V, (∀ x ∈ F, polar Q v x = 0) → ι Q v * y = involute y * ι Q v := by
  classical
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r => exact ⟨∅, fun v _ => by rw [AlgHom.commutes, Algebra.commutes]⟩
  | add x y hx hy =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨G, hG⟩ := hy
    refine ⟨F ∪ G, fun v h => ?_⟩
    rw [mul_add, map_add, add_mul, hF v fun x hx => h x (Finset.mem_union_left _ hx),
      hG v fun x hx => h x (Finset.mem_union_right _ hx)]
  | ι_mul x m hx =>
    obtain ⟨F, hF⟩ := hx
    refine ⟨insert m F, fun v h => ?_⟩
    rw [← mul_assoc, eq_sub_of_add_eq (ι_mul_ι_add_swap v m), h m (Finset.mem_insert_self _ _),
      map_zero, zero_sub, neg_mul, mul_assoc, hF v fun x hx => h x (Finset.mem_insert_of_mem hx),
      map_mul, involute_ι, neg_mul, neg_mul, mul_assoc]

theorem polar_eq_zero_of_isotropic (hL : ∀ x ∈ L, Q x = 0) {v w : V} (hv : v ∈ L) (hw : w ∈ L) :
    polar Q v w = 0 := by
  rw [polar, hL _ (add_mem hv hw), hL v hv, hL w hw, sub_zero, sub_zero]

/-- The deep part is orthogonal to everything that the system reaches. -/
theorem polar_eq_zero_of_mem_deepPart (hL : ∀ x ∈ L, Q x = 0) {n : ℕ} {f : Fin n → V} {v w : V}
    (hv : v ∈ deepPart Q L f) (hw : w ∈ L ⊔ Submodule.span R (Set.range f)) :
    polar Q v w = 0 := by
  have : L ⊔ Submodule.span R (Set.range f) ≤ LinearMap.ker (polarBilin Q v) :=
    sup_le (fun w hw => polar_eq_zero_of_isotropic hL hv.1 hw)
      (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hv.2 i))
  exact this hw

variable (Q) in
/-- The product of vectors in the Clifford algebra. -/
def vectorProd {n : ℕ} (v : Fin n → V) : CliffordAlgebra Q :=
  (List.ofFn fun i => ι Q (v i)).prod

theorem vectorProd_succ {n : ℕ} (v : Fin (n + 1) → V) :
    vectorProd Q v = ι Q (v 0) * vectorProd Q fun i => v i.succ := by
  rw [vectorProd, List.ofFn_succ, List.prod_cons, vectorProd]

/-- A vector passes a product of vectors orthogonal to it with a sign. -/
theorem vectorProd_mul_ι {n : ℕ} {v : Fin n → V} {w : V} (h : ∀ i, polar Q (v i) w = 0) :
    vectorProd Q v * ι Q w = ((-1) ^ n : R) • (ι Q w * vectorProd Q v) := by
  induction n with
  | zero => simp [vectorProd]
  | succ n ih =>
    rw [vectorProd_succ, mul_assoc, ih fun i => h i.succ, ← mul_assoc (ι Q w),
      eq_sub_of_add_eq (ι_mul_ι_add_swap w (v 0)), polar_comm, h 0, map_zero, zero_sub,
      mul_smul_comm, neg_mul, smul_neg, pow_succ, mul_neg_one, neg_smul, neg_neg, mul_assoc]

/-- The products of vectors of an isotropic submodule, as an alternating map. -/
def wedgeProd (hL : ∀ x ∈ L, Q x = 0) (n : ℕ) : L [⋀^Fin n]→ₗ[R] CliffordAlgebra Q :=
  (ExteriorAlgebra.lift R ⟨ι Q ∘ₗ L.subtype, fun l => by
    simp [ι_sq_scalar, hL l l.2]⟩).toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti R n)

theorem wedgeProd_apply (hL : ∀ x ∈ L, Q x = 0) {n : ℕ} (v : Fin n → L) :
    wedgeProd hL n v = vectorProd Q fun i => (v i : V) := by
  simp [wedgeProd, vectorProd, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn,
    Function.comp_def]

/-- An alternating map on combinations of vectors multiplies by the determinant. -/
theorem alternatingMap_sum_smul {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P]
    [Module R P] {n : ℕ} (g : M [⋀^Fin n]→ₗ[R] P) (e : Fin n → M) (a : Matrix (Fin n) (Fin n) R) :
    g (fun i => ∑ j, a i j • e j) = a.det • g e := by
  let G := g.compLinearMap (Fintype.linearCombination R e)
  have hG (a : Fin n → Fin n → R) : G a = g fun i => ∑ j, a i j • e j := by
    simp [G, Fintype.linearCombination_apply]
  have h : G = (LinearMap.toSpanSingleton R _ (g e)).compAlternatingMap
      Matrix.detRowAlternating := by
    refine Module.Basis.ext_alternating (Pi.basisFun R (Fin n)) fun σ hσ => ?_
    obtain ⟨σ, rfl⟩ : ∃ τ : Equiv.Perm (Fin n), ⇑τ = σ :=
      ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ), rfl⟩
    refine (G.map_perm _ σ).trans (Eq.trans ?_ (AlternatingMap.map_perm _ _ σ).symm)
    refine congrArg _ ((hG _).trans ?_)
    have h1 : Matrix.detRowAlternating ⇑(Pi.basisFun R (Fin n)) = 1 :=
      (congrArg Matrix.det (Matrix.ext fun i j => by
        simp [Matrix.one_apply, Pi.single_apply, eq_comm])).trans Matrix.det_one
    rw [LinearMap.compAlternatingMap_apply, h1]
    simp [Pi.single_apply]
  exact (hG a).symm.trans (DFunLike.congr_fun h a)

/-- Combinations of vectors of an isotropic submodule multiply by the determinant. -/
theorem vectorProd_sum_smul (hL : ∀ x ∈ L, Q x = 0) {n : ℕ} {e : Fin n → V} (he : ∀ i, e i ∈ L)
    (M : Matrix (Fin n) (Fin n) R) :
    vectorProd Q (fun i => ∑ j, M i j • e j) = M.det • vectorProd Q e := by
  have h := alternatingMap_sum_smul (wedgeProd hL n) (fun j => ⟨e j, he j⟩) M
  simpa only [wedgeProd_apply, Submodule.coe_sum, Submodule.coe_smul] using h

section Deep

variable {n : ℕ} {f : Fin n → V} (hL : ∀ x ∈ L, Q x = 0)

include hL

/-- Vectors of `L` preserve the vectors killed by the deep part. -/
theorem ι_smul_mem_vacuumLine {K : Submodule R V} (hK : K ≤ L) {l : V} (hl : l ∈ L)
    {t : FockModule Q L} (ht : t ∈ vacuumLine Q L K) : ι Q l • t ∈ vacuumLine Q L K := fun v hv => by
  rw [ι_smul_ι_smul_of_polar_eq_zero (polar_eq_zero_of_isotropic hL (hK hv) hl), ht v hv,
    smul_zero, neg_zero]

/-- Products of vectors of `L` act on the vectors killed by a submodule through the quotient. -/
theorem vectorProd_smul_congr {K : Submodule R V} (hK : K ≤ L) {m : ℕ} {v w : Fin m → V}
    (hv : ∀ i, v i ∈ L) (hvw : ∀ i, v i - w i ∈ K) {t : FockModule Q L}
    (ht : t ∈ vacuumLine Q L K) :
    vectorProd Q v • t = vectorProd Q w • t ∧ vectorProd Q v • t ∈ vacuumLine Q L K := by
  induction m with
  | zero => simpa [vectorProd] using ht
  | succ m ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun i => hv i.succ) fun i => hvw i.succ
    rw [vectorProd_succ, vectorProd_succ, mul_smul, mul_smul]
    refine ⟨?_, ι_smul_mem_vacuumLine hL hK (hv 0) h₂⟩
    rw [← h₁, ← sub_eq_zero, ← sub_smul, ← map_sub]
    exact h₂ _ (hvw 0)

end Deep

namespace IsDualSystem

variable {n : ℕ} {e f : Fin n → V} (h : IsDualSystem Q L e f)

include h

omit h in
theorem _root_.SatakeTheory.deepPart_le : deepPart Q L f ≤ L := fun _ hv => hv.1

/-- A vector of `L` is its combination of the dual system up to the deep part. -/
theorem sub_sum_mem_deepPart {l : V} (hl : l ∈ L) :
    l - ∑ i, polar Q l (f i) • e i ∈ deepPart Q L f := by
  refine ⟨sub_mem hl (sum_mem fun i _ => L.smul_mem _ (h.mem i)), fun j => ?_⟩
  have : polar Q (∑ i, polar Q l (f i) • e i) (f j) = polar Q l (f j) := by
    change polarBilin Q (∑ i, polar Q l (f i) • e i) (f j) = _
    simp [h.polar_eq]
  rw [polar_sub_left, this, sub_self]

/-- The product of the vectors of a dual system sends what the deep part kills to vectors that `L`
kills. -/
theorem ι_smul_vectorProd_smul (hL : ∀ x ∈ L, Q x = 0) {l : V} (hl : l ∈ L) {t : FockModule Q L}
    (ht : t ∈ vacuumLine Q L (deepPart Q L f)) : ι Q l • vectorProd Q e • t = 0 := by
  have h₀ (i : Fin n) : ι Q (e i) * vectorProd Q e = 0 := by
    have := (wedgeProd hL (n + 1)).map_eq_zero_of_eq
      (Fin.cons ⟨e i, h.mem i⟩ fun j => ⟨e j, h.mem j⟩) (i := 0) (j := i.succ) (by simp)
      (Fin.succ_ne_zero i).symm
    rwa [wedgeProd_apply, vectorProd_succ] at this
  have h₁ := (vectorProd_smul_congr hL deepPart_le h.mem (w := e)
    (fun i => by rw [sub_self]; exact zero_mem _) ht).2 _ (h.sub_sum_mem_deepPart hl)
  rw [map_sub, sub_smul, sub_eq_zero] at h₁
  rw [h₁, smul_smul, map_sum, Finset.sum_mul, Finset.sum_eq_zero, zero_smul]
  intro i _
  rw [map_smul, smul_mul_assoc, h₀, smul_zero]

/-- The product of the vectors of a dual system has the vacuum as a value on what the deep part
kills. -/
theorem exists_vectorProd_smul_eq_vacuum :
    ∃ t ∈ vacuumLine Q L (deepPart Q L f), vectorProd Q e • t = vacuum Q L := by
  induction n with
  | zero => exact ⟨vacuum Q L, fun l hl => ι_smul_vacuum hl.1, by simp [vectorProd]⟩
  | succ n ih =>
    have h' : IsDualSystem Q L (fun i => e i.succ) fun i => f i.succ :=
      ⟨fun i => h.mem _, fun i => h.isotropic _, fun i j => h.polar_eq_zero _ _,
        fun i j => by simp [h.polar_eq]⟩
    obtain ⟨t, ht, het⟩ := ih h'
    refine ⟨((-1) ^ n : R) • ι Q (f 0) • t, fun l hl => ?_, ?_⟩
    · rw [smul_comm, ι_smul_ι_smul_of_polar_eq_zero (hl.2 0), ht l ⟨hl.1, fun i => hl.2 i.succ⟩,
        smul_zero, neg_zero, smul_zero]
    · have h₀ : vectorProd Q (fun i => e i.succ) * ι Q (f 0) = _ :=
        vectorProd_mul_ι fun i => by rw [h.polar_eq, if_neg (Fin.succ_ne_zero i)]
      rw [smul_comm, vectorProd_succ, mul_smul, smul_smul (vectorProd Q _), h₀, smul_assoc,
        mul_smul, het, smul_comm (ι Q (e 0)), smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        one_smul, ι_smul_ι_smul, ι_smul_vacuum (h.mem 0), smul_zero, sub_zero, h.polar_eq,
        if_pos rfl, one_smul]

end IsDualSystem

/-- The parity preserves the left ideal of a submodule. -/
theorem involute_mem_vectorIdeal {y : CliffordAlgebra Q} (hy : y ∈ vectorIdeal Q L) :
    involute y ∈ vectorIdeal Q L := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    rw [involute_ι]
    exact neg_mem (Submodule.subset_span ⟨l, hl, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ hy

/-- The reverse of an element of the left ideal of `L` kills what the deep part of a large dual
system kills, after multiplication by the vectors of the system. -/
theorem exists_finset_vectorProd_reverse_smul (hL : ∀ x ∈ L, Q x = 0) {y : CliffordAlgebra Q}
    (hy : y ∈ vectorIdeal Q L) : ∃ F : Finset V, ∀ {n : ℕ} {e f : Fin n → V},
      IsDualSystem Q L e f → (∀ x ∈ F, x ∈ L ⊔ Submodule.span R (Set.range f)) →
        ∀ t ∈ vacuumLine Q L (deepPart Q L f), vectorProd Q e • reverse y • t = 0 := by
  classical
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    refine ⟨∅, fun h _ t ht => ?_⟩
    rw [reverse_ι, smul_smul, vectorProd_mul_ι fun i => polar_eq_zero_of_isotropic hL (h.mem i) hl,
      smul_assoc, mul_smul, h.ι_smul_vectorProd_smul hL hl ht, smul_zero]
  | zero => exact ⟨∅, fun _ _ t _ => by rw [map_zero, zero_smul, smul_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨F, hF⟩ := hy
    obtain ⟨G, hG⟩ := hz
    refine ⟨F ∪ G, fun h h' t ht => ?_⟩
    rw [map_add, add_smul, smul_add, hF h (fun x hx => h' x (Finset.mem_union_left _ hx)) t ht,
      hG h (fun x hx => h' x (Finset.mem_union_right _ hx)) t ht, add_zero]
  | smul a y _ hy =>
    obtain ⟨F, hF⟩ := hy
    obtain ⟨G, hG⟩ := exists_finset_ι_mul_eq (reverse a)
    refine ⟨F ∪ G, fun h h' t ht => ?_⟩
    rw [smul_eq_mul, reverse.map_mul, mul_smul]
    refine hF h (fun x hx => h' x (Finset.mem_union_left _ hx)) _ fun v hv => ?_
    rw [smul_smul, hG v fun x hx => polar_eq_zero_of_mem_deepPart hL hv
      (h' x (Finset.mem_union_right _ hx)), mul_smul, ht v hv, smul_zero]

namespace IsSpinor

variable {ρ : V ≃ₗ[R] V} {ν ε : Rˣ} {c : (CliffordAlgebra Q)ˣ} (h : IsSpinor Q ρ ν ε c)

include h

/-- A spinor fixes the vectors orthogonal to finitely many ones. -/
theorem exists_finset_apply_eq [Invertible (2 : R)] :
    ∃ F : Finset V, ∀ v : V, (∀ x ∈ F, polar Q v x = 0) → ρ v = v := by
  obtain ⟨F, hF⟩ := exists_finset_ι_mul_eq (c : CliffordAlgebra Q)
  refine ⟨F, fun v hv => ι_injective_of_invertible_two Q ((Units.mul_left_inj c).1 ?_)⟩
  rw [h.ι_mul, hF v hv, h.involute_eq, smul_mul_assoc]

/-- A spinor that preserves `L` and the line of its vacuum is even. -/
theorem parity_eq_one [Invertible (2 : R)] (hL : IsLagrangian Q L) {χ : Rˣ}
    (hχ : (c : CliffordAlgebra Q) • vacuum Q L = (χ : R) • vacuum Q L) : ε = 1 := by
  have h₁ : (c : CliffordAlgebra Q) - algebraMap R _ χ ∈ vectorIdeal Q L :=
    smul_vacuum_eq_zero_iff.1 (by rw [sub_smul, algebraMap_smul, hχ, sub_self])
  have h₂ := smul_vacuum_eq_zero_iff.2 (involute_mem_vectorIdeal h₁)
  rw [map_sub, AlgHom.commutes, sub_smul, algebraMap_smul, h.involute_eq, Units.smul_def,
    smul_assoc, hχ, smul_smul, ← sub_smul] at h₂
  have h₃ := hL.eq_zero_of_smul_vacuum h₂
  refine mul_right_cancel (b := χ) (Units.ext ?_)
  rw [one_mul, Units.val_mul]
  exact sub_eq_zero.1 h₃

/-- An even spinor passes products of vectors. -/
theorem mul_vectorProd (hε : ε = 1) {n : ℕ} (v : Fin n → V) :
    c * vectorProd Q v = vectorProd Q (fun i => ρ (v i)) * c := by
  induction n with
  | zero => simp [vectorProd]
  | succ n ih =>
    rw [vectorProd_succ, vectorProd_succ, ← mul_assoc, h.mul_ι, hε, one_smul, mul_assoc, ih,
      mul_assoc]

/-- **The square of the character of a spinor on the vacuum** is the norm times the determinant on
the quotient by the deep part of any large dual system. -/
theorem exists_finset_sq_eq [Invertible (2 : R)] (hL : IsLagrangian Q L)
    (hρ : L.map (ρ : V →ₗ[R] V) = L) {χ : Rˣ}
    (hχ : (c : CliffordAlgebra Q) • vacuum Q L = (χ : R) • vacuum Q L) :
    ∃ F : Finset V, ∀ {n : ℕ} {e f : Fin n → V}, IsDualSystem Q L e f →
      (∀ x ∈ F, x ∈ L ⊔ Submodule.span R (Set.range f)) →
        (ν : R) * (Matrix.of fun i j => polar Q (ρ (e i)) (f j)).det = χ ^ 2 := by
  have hε := h.parity_eq_one hL hχ
  obtain ⟨F, hF⟩ := exists_finset_vectorProd_reverse_smul hL.isotropic (Q := Q) (L := L)
    (y := c - algebraMap R _ χ) (smul_vacuum_eq_zero_iff.1 (by
      rw [sub_smul, algebraMap_smul, hχ, sub_self]))
  refine ⟨F, fun {n e f} hef hFf => ?_⟩
  obtain ⟨t, ht, het⟩ := hef.exists_vectorProd_smul_eq_vacuum
  -- moving the reverse to the right
  have h₁ : vectorProd Q e • reverse (c : CliffordAlgebra Q) • t = (χ : R) • vacuum Q L := by
    have := hF hef hFf t ht
    rwa [map_sub, reverse.commutes, sub_smul, algebraMap_smul, smul_sub, smul_comm _ (χ : R), het,
      sub_eq_zero] at this
  -- moving the spinor to the right
  have h₂ : vectorProd Q (fun i => ρ (e i)) • t =
      (Matrix.of fun i j => polar Q (ρ (e i)) (f j)).det • vacuum Q L := by
    have hρe (i : Fin n) : ρ (e i) ∈ L := hρ ▸ Submodule.mem_map_of_mem (hef.mem i)
    rw [(vectorProd_smul_congr hL.isotropic deepPart_le hρe
      (fun i => hef.sub_sum_mem_deepPart (hρe i)) ht).1]
    have := vectorProd_sum_smul hL.isotropic hef.mem (Matrix.of fun i j => polar Q (ρ (e i)) (f j))
    simp only [Matrix.of_apply] at this
    rw [this, smul_assoc, het]
  have h₃ := congrArg ((c : CliffordAlgebra Q) • ·) h₁
  rw [smul_smul, h.mul_vectorProd hε, mul_smul, h.reverse_eq, Units.smul_def, smul_assoc,
    smul_comm _ (ν : R), smul_smul (c : CliffordAlgebra Q), Units.mul_inv, one_smul, smul_comm, h₂,
    smul_comm _ (χ : R), hχ, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul, ← pow_two] at h₃
  exact sub_eq_zero.1 (hL.eq_zero_of_smul_vacuum h₃)

end IsSpinor

end SatakeTheory
