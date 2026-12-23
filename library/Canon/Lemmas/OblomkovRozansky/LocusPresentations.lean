/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesCrossing
import Canon.Lemmas.OblomkovRozansky.InvariantFrame
import Canon.Lemmas.OblomkovRozansky.LocusComap
import Canon.OblomkovRozansky.Convolution

/-!
# The presentations of the stages of a generator

In the frame of the copy `c` the transition `u = g_c⁻¹ g_k` of a pair of copies and the `Y`'s are
coordinates. So the equations of `u` of a generator cut out, on the invariant functions, the
triangular or parabolic locus, and inside it the functions paired with the other equations cut out
the graph: the entries of `Y_c - u Y_k u⁻¹` eliminate those of `Y_c`, and the one of the crossing
is, up to a unit, the product of two coordinates.

## Main definitions

* `OblomkovRozansky.IsPairProjection`: maps of `𝒳_ℓ` to `𝒳_2` that keep a pair of copies.
* `OblomkovRozansky.triangularLocus`, `OblomkovRozansky.triangularGraph`: the loci of the unit.

## Main results

* `OblomkovRozansky.isRelativePresentation_transitionRows`: the first stage.
* `OblomkovRozansky.isRelativePresentation_unitDual`,
  `OblomkovRozansky.isRelativePresentation_stageDual`: the second stage.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky

section Polynomials

variable {σ : Type*} {D : MvPolynomial σ ℂ}

/-- A last member may be replaced by one that is a multiple of it, and divides a multiple of it,
on the zeros of the others, up to a divisor of `D`. -/
theorem CutsOutRegularly.replace_last {L : List (MvPolynomial σ ℂ)}
    {g g' d e e' : MvPolynomial σ ℂ}
    (hL : CutsOutRegularly D L) (h : CutsOutRegularly D (L ++ [g])) (hd : d ∣ D)
    (he : ∀ x, (∀ q ∈ L, eval x q = 0) → eval x D ≠ 0 → eval x (d * g') = eval x (e * g))
    (he' : ∀ x, (∀ q ∈ L, eval x q = 0) → eval x D ≠ 0 → eval x (d * g) = eval x (e' * g')) :
    CutsOutRegularly D (L ++ [g']) := by
  have hrel : ∀ a b, (∀ x, (∀ q ∈ L, eval x q = 0) → eval x D ≠ 0 → eval x a = eval x b) →
      ∃ m, D ^ m * (a - b) ∈ Ideal.ofList L := fun a b hab =>
    hL.cutsOut (a - b) fun x hx hD => by rw [map_sub, hab x hx hD, sub_self]
  obtain ⟨m₁, h₁⟩ := hrel _ _ he
  obtain ⟨m₂, h₂⟩ := hrel _ _ he'
  obtain ⟨c, rfl⟩ := hd
  constructor
  · intro p hp
    obtain ⟨m, hm⟩ := h.cutsOut p fun x hx hD => hp x (fun q hq => by
      rcases List.mem_append.1 hq with hq | hq
      · exact hx q (List.mem_append_left _ hq)
      · rw [List.mem_singleton.1 hq]
        have e₀ := he x (fun q hq => hx q (List.mem_append_left _ hq)) hD
        rw [map_mul, map_mul, hx g (List.mem_append_right _ (List.mem_singleton_self g)),
          mul_zero] at e₀
        rw [map_mul] at hD
        exact (mul_eq_zero.1 e₀).resolve_left (left_ne_zero_of_mul hD)) hD
    rw [setOf_mem_append_singleton, Ideal.span_insert, Submodule.mem_sup] at hm
    obtain ⟨y, hy, z, hz, hyz⟩ := hm
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    refine ⟨m + m₂ + 1, ?_⟩
    rw [setOf_mem_append_singleton, Ideal.span_insert, show (d * c) ^ (m + m₂ + 1) * p =
      (a * (d * c) ^ m₂ * c * e') * g' + (a * c * ((d * c) ^ m₂ * (d * g - e' * g')) +
        (d * c) ^ (m₂ + 1) * z) by
      linear_combination -((d * c) ^ (m₂ + 1)) * hyz]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      (add_mem (Ideal.mul_mem_left _ _ h₂) (Ideal.mul_mem_left _ _ hz))
  · refine regular_append_singleton hL.regular fun f hf => ?_
    have hg : ∀ f, g * f ∈ Ideal.ofList L → ∃ n, (d * c) ^ n * f ∈ Ideal.ofList L := fun f hf => by
      have := h.regular L.length (by simp) f
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        List.take_left] at this
      exact this hf
    obtain ⟨n₁, hn₁⟩ := hg ((d * c) ^ m₁ * e * f) (by
      rw [show g * ((d * c) ^ m₁ * e * f) = (d * c) ^ m₁ * d * (g' * f) -
        f * ((d * c) ^ m₁ * (d * g' - e * g)) by ring]
      exact sub_mem (Ideal.mul_mem_left _ _ hf) (Ideal.mul_mem_left _ _ h₁))
    obtain ⟨n₂, hn₂⟩ := hg ((d * c) ^ (m₁ + m₂) * (d * d - e' * e)) (by
      rw [show g * ((d * c) ^ (m₁ + m₂) * (d * d - e' * e)) =
        (d * c) ^ m₁ * d * ((d * c) ^ m₂ * (d * g - e' * g')) +
          (d * c) ^ m₂ * e' * ((d * c) ^ m₁ * (d * g' - e * g)) by ring]
      exact add_mem (Ideal.mul_mem_left _ _ h₂) (Ideal.mul_mem_left _ _ h₁))
    refine ⟨n₁ + n₂ + m₁ + m₂ + 2, ?_⟩
    rw [show (d * c) ^ (n₁ + n₂ + m₁ + m₂ + 2) * f =
      c ^ 2 * (d * c) ^ n₁ * f * ((d * c) ^ n₂ * ((d * c) ^ (m₁ + m₂) * (d * d - e' * e))) +
        c ^ 2 * (d * c) ^ n₂ * (d * c) ^ m₂ * e' * ((d * c) ^ n₁ * ((d * c) ^ m₁ * e * f)) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ hn₂) (Ideal.mul_mem_left _ _ hn₁)

end Polynomials

variable {n ℓ : ℕ}

/-- A map of `𝒳_ℓ` to `𝒳_2` that keeps `X` and the copies `c` and `k`. -/
structure IsPairProjection
    (φ : BorelSpace.Morphism (configurationSpace n ℓ) (configurationSpace n 2)) (c k : Fin ℓ) :
    Prop where
  ne : k ≠ c
  X_eq : ∀ z : (configurationSpace n ℓ).Point, (φ.toFun z).X = z.X
  g_zero : ∀ z : (configurationSpace n ℓ).Point, (φ.toFun z).g 0 = z.g c
  g_one : ∀ z : (configurationSpace n ℓ).Point, (φ.toFun z).g 1 = z.g k
  Y_zero : ∀ z : (configurationSpace n ℓ).Point, (φ.toFun z).Y 0 = z.Y c
  Y_one : ∀ z : (configurationSpace n ℓ).Point, (φ.toFun z).Y 1 = z.Y k

theorem isPairProjection_proj12 (n : ℕ) : IsPairProjection (proj12 n) 0 1 :=
  ⟨by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem isPairProjection_proj23 (n : ℕ) : IsPairProjection (proj23 n) 1 2 :=
  ⟨by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The points where `u` is upper triangular. -/
def triangularLocus (n : ℕ) :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point where
  carrier := {z | ∀ k l : Fin n, l < k → transition z k l = 0}
  smul_mem' s z hz k l h := by
    have hb : ∀ {M : Matrix (Fin n) (Fin n) ℂ}, (∀ p q : Fin n, q < p → M p q = 0) →
        M.BlockTriangular id := fun hM p q hpq => hM p q hpq
    rw [transition_smul]
    exact (((hb (borel_apply_eq_zero (s.2.1 0)).1).mul (hb hz)).mul
      (hb (borel_apply_eq_zero (s.2.1 1)).2)) h

instance : Fact ((configurationSpace n 2).IsClosedLocus (triangularLocus n)) :=
  ⟨fun _ h k l hlk => h _ (transition_mem k l).1 fun _ hy => hy k l hlk⟩

/-- The part of the triangular locus where `Ad g₁ Y₁ = Ad g₂ Y₂`. -/
def triangularGraph (n : ℕ) :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point where
  carrier := {z | z ∈ triangularLocus n ∧ adjointY 0 z = adjointY 1 z}
  smul_mem' s z hz := ⟨(triangularLocus n).smul_mem s hz.1, by
    rw [adjointY_smul, adjointY_smul, hz.2]⟩

theorem mem_triangularGraph {z : (configurationSpace n 2).Point} :
    z ∈ triangularGraph n ↔ z ∈ triangularLocus n ∧ adjointY 0 z = adjointY 1 z :=
  Iff.rfl

/-- The rows of `u` of the unit cut out the triangular locus. -/
theorem mem_triangularLocus_iff {z : (configurationSpace n 2).Point} :
    z ∈ triangularLocus n ↔ ∀ a ∉ framedRoots n, unitRow a z = 0 := by
  refine ⟨fun h a ha => ?_, fun h k l hkl => ?_⟩
  · rw [unitRow, if_neg (fun e => ha (mem_framedRoots.2 e))]
    exact h _ _ a.row_lt_col
  · simpa [unitRow] using h ⟨1, l, k, hkl⟩ (by simp [mem_framedRoots])

/-- The rows of `u` of a crossing cut out the parabolic locus. -/
theorem mem_parabolicLocus_iff {i : Fin (n - 1)} {z : (configurationSpace n 2).Point} :
    z ∈ parabolicLocus i ↔ ∀ a ∉ crossingRoots i, unitRow a z = 0 := by
  refine ⟨fun h a ha => ?_, fun h k l hkl hne => ?_⟩
  · rw [mem_crossingRoots, not_or] at ha
    rw [unitRow, if_neg ha.1]
    refine h _ _ a.row_lt_col fun e =>
      ha.2 (Root.ext ?_ (congrArg Prod.snd e) (congrArg Prod.fst e))
    exact Fin.eq_one_of_ne_zero _ ha.1
  · have ha : (⟨1, l, k, hkl⟩ : Root n 2) ∉ crossingRoots i := by
      rw [mem_crossingRoots]
      rintro (e | e)
      · simp at e
      · obtain ⟨-, e₁, e₂⟩ := Root.ext_iff.1 e
        exact hne (Prod.ext e₂ e₁)
    simpa [unitRow] using h _ ha

variable {φ : BorelSpace.Morphism (configurationSpace n ℓ) (configurationSpace n 2)} {c k : Fin ℓ}

variable (φ) in
/-- An invariant function pulled back. -/
abbrev pullInvariant {f : (configurationSpace n 2).Point → ℂ}
    (hf : f ∈ (configurationSpace n 2).leftInvariants) :
    (configurationSpace n ℓ).leftInvariants :=
  ⟨fun z => f (φ.toFun z), φ.comp_mem_leftInvariants hf⟩

/-- The matrix `Y_k` in the coordinates of a frame. -/
def frameYMatrix (c k : Fin ℓ) : Matrix (Fin n) (Fin n) (MvPolynomial (FrameVar n c) ℂ) :=
  Matrix.of fun r s => if h : r < s then X (frameYVar c ⟨k, r, s, h⟩) else 0

/-- The values of the coordinates of a frame at a point. -/
abbrev frameValues (c : Fin ℓ) (z : (configurationSpace n ℓ).Point) : FrameVar n c → ℂ :=
  fun v => coordValue v.toConfig (framePoint c z)

/-- The polynomial of the entry of `det u • (Y_c - u Y_k u⁻¹)` of a root. -/
def dualPoly (c k : Fin ℓ) (a : Root n 2) : MvPolynomial (FrameVar n c) ℂ :=
  (frameG c k).det * X (frameYVar c ⟨c, a.row, a.col, a.row_lt_col⟩) -
    (frameG c k * frameYMatrix c k * (frameG c k).adjugate :
      Matrix (Fin n) (Fin n) (MvPolynomial (FrameVar n c) ℂ)) a.row a.col

/-- The polynomial of `det u • (Y_k u⁻¹)_ii`, the function paired with the equation of a crossing
up to a unit. -/
def crossingPoly (c k : Fin ℓ) (i : Fin (n - 1)) : MvPolynomial (FrameVar n c) ℂ :=
  (frameYMatrix c k * (frameG c k).adjugate :
    Matrix (Fin n) (Fin n) (MvPolynomial (FrameVar n c) ℂ)) (leftStrand i) (leftStrand i)

theorem map_frameG (c k : Fin ℓ) (z : (configurationSpace n ℓ).Point) :
    (frameG c k).map (eval (frameValues c z)) = ((z.g c)⁻¹ * z.g k : GL (Fin n) ℂ).val :=
  Matrix.ext fun i j => (frameHom_apply _ z).symm.trans (frameHom_frameG k i j z)

theorem map_frameYMatrix (c k : Fin ℓ) (z : (configurationSpace n ℓ).Point) :
    (frameYMatrix c k).map (eval (frameValues c z)) = ConfigPoint.Y z k := by
  ext r s
  simp only [frameYMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · exact (frameHom_apply _ z).symm.trans (frameHom_frameYVar _ z)
  · rw [map_zero]
    exact (ConfigPoint.Y_strict z k r s (not_lt.1 h)).symm

namespace IsPairProjection

variable (hφ : IsPairProjection φ c k)
include hφ

theorem map_transition (z : (configurationSpace n ℓ).Point) :
    (frameG c k).map (eval (frameValues c z)) = transition (φ.toFun z) := by
  rw [map_frameG, transition, hφ.g_zero, hφ.g_one]

theorem eval_det (z : (configurationSpace n ℓ).Point) :
    eval (frameValues c z) (frameG c k).det = (transition (φ.toFun z)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hφ.map_transition]

theorem map_adjugate (z : (configurationSpace n ℓ).Point) :
    (frameG c k).adjugate.map (eval (frameValues c z)) =
      (transition (φ.toFun z)).det • transitionInv (φ.toFun z) := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hφ.map_transition]
  set u := transition (φ.toFun z)
  calc u.adjugate = u.adjugate * (u * transitionInv (φ.toFun z)) := by
        rw [mul_eq_one_comm.1 (transitionInv_mul_transition (φ.toFun z)), Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem Y_zero_eq (z : (configurationSpace n ℓ).Point) (r s : Fin n) :
    (φ.toFun z).Y 0 r s = ConfigPoint.Y z c r s :=
  congrFun (congrFun (hφ.Y_zero z) r) s

/-- The variable of an equation of `u`. -/
abbrev rowVar (a : Root n 2) : FrameVar n c :=
  frameGVar c hφ.ne a.col a.row

theorem frameHom_rowVar {a : Root n 2} (ha : a ∉ framedRoots n)
    (z : (configurationSpace n ℓ).Point) :
    (frameHom n c (X (hφ.rowVar a))).1 z = unitRow a (φ.toFun z) := by
  rw [← frameG_apply_of_ne hφ.ne, frameHom_apply, unitRow,
    if_neg (fun e => ha (mem_framedRoots.2 e))]
  exact congrFun (congrFun (hφ.map_transition z) a.col) a.row

variable {P : Finset (Root n 2)}

/-- The variables of the equations of `u` outside `P`. -/
def rowVars (P : Finset (Root n 2)) : List (FrameVar n c) :=
  ((Finset.univ : Finset {a // a ∉ P}).toList).map fun a => hφ.rowVar a.1

theorem mem_rowVars {v : FrameVar n c} :
    v ∈ hφ.rowVars P ↔ ∃ a ∉ P, hφ.rowVar a = v := by
  simp [rowVars]

theorem rowVars_nodup (hP : framedRoots n ⊆ P) : (hφ.rowVars P).Nodup := by
  refine (Finset.nodup_toList _).map fun a b h => Subtype.ext ?_
  simp only [rowVar, frameGVar, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
  have hc : ∀ a : {a // a ∉ P}, a.1.copy = 1 := fun a =>
    Fin.eq_one_of_ne_zero _ fun e => a.2 (hP (mem_framedRoots.2 e))
  exact Root.ext ((hc a).trans (hc b).symm) h.2.2 h.2.1

theorem diag_notMem_rowVars {k' : Fin ℓ} (hk : k' ≠ c) (i : Fin n) :
    frameGVar c hk i i ∉ hφ.rowVars P := fun h => by
  obtain ⟨a, -, e⟩ := hφ.mem_rowVars.1 h
  simp only [rowVar, frameGVar, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
  exact a.row_lt_col.ne (e.2.2.trans e.2.1.symm)

theorem cutsOutRegularly_rowVars (hP : framedRoots n ⊆ P) :
    CutsOutRegularly (frameDet n c) ((hφ.rowVars P).map X) :=
  cutsOutRegularly_variables (hφ.rowVars_nodup hP)
    (killVars_frameDet_ne_zero fun _ hk i => hφ.diag_notMem_rowVars hk i)

theorem forall_rowVars_iff (hP : framedRoots n ⊆ P) (z : (configurationSpace n ℓ).Point) :
    (∀ q ∈ (hφ.rowVars P).map X, (frameHom n c q).1 z = 0) ↔
      ∀ a ∉ P, unitRow a (φ.toFun z) = 0 := by
  simp only [List.forall_mem_map, mem_rowVars, forall_exists_index, and_imp]
  refine ⟨fun h a ha => ?_, fun h v a ha e => ?_⟩
  · rw [← hφ.frameHom_rowVar (fun e => ha (hP e))]
    exact h _ a ha rfl
  · subst e
    rw [hφ.frameHom_rowVar (fun e => ha (hP e))]
    exact h a ha

theorem frameHom_dualPoly (a : Root n 2) (z : (configurationSpace n ℓ).Point) :
    (frameHom n c (dualPoly c k a)).1 z =
      (frameHom n c (frameG c k).det).1 z * unitDual a (φ.toFun z) := by
  rw [frameHom_apply, frameHom_apply, dualPoly, map_sub, map_mul, unitDual, framedDifference,
    Matrix.sub_apply, mul_sub, ← frameHom_apply (X _), frameHom_frameYVar, hφ.Y_zero_eq,
    hφ.eval_det]
  congr 1
  show ((frameG c k * frameYMatrix c k * (frameG c k).adjugate).map (eval (frameValues c z)))
    a.row a.col = _
  rw [Matrix.map_mul, Matrix.map_mul, hφ.map_transition, map_frameYMatrix, hφ.map_adjugate,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← hφ.Y_one]

theorem associated_dualPoly (a : Root n 2) :
    Associated (frameHom n c (dualPoly c k a)) (pullInvariant φ (unitDual_mem a)) := by
  obtain ⟨u, hu⟩ := isUnit_of_dvd_unit (map_dvd (frameHom n c) (det_frameG_dvd k))
    (isUnit_frameHom_frameDet n c)
  refine ⟨u⁻¹, ?_⟩
  rw [Units.mul_inv_eq_iff_eq_mul, hu, mul_comm]
  exact Subtype.ext (_root_.funext fun z => hφ.frameHom_dualPoly a z)

/-- The entries of `u Y_k adj u` are free of the entries of `Y_c`. -/
theorem conj_mem_freeOf (r s : Fin n) {b : Root n ℓ} (hb : b.copy = c) :
    (frameG c k * frameYMatrix c k * (frameG c k).adjugate :
      Matrix (Fin n) (Fin n) (MvPolynomial (FrameVar n c) ℂ)) r s ∈
        freeOf ℂ (frameYVar c b) := by
  have hG : ∀ i j, frameG c k i j ∈ freeOf ℂ (frameYVar c b) := fun i j => by
    rw [frameG_apply_of_ne hφ.ne]
    exact X_mem_freeOf (by simp)
  have hY : ∀ i j, frameYMatrix c k i j ∈ freeOf ℂ (frameYVar c b) := fun i j => by
    simp only [frameYMatrix, Matrix.of_apply]
    split_ifs
    · refine X_mem_freeOf fun e => hφ.ne ?_
      simp only [Sum.inr.injEq] at e
      exact (congrArg Root.copy e).trans hb
    · exact zero_mem _
  rw [Matrix.mul_apply]
  refine sum_mem fun j _ => mul_mem ?_ (adjugate_mem _ hG j s)
  rw [Matrix.mul_apply]
  exact sum_mem fun i _ => mul_mem (hG r i) (hY i j)

theorem det_mem_freeOf {b : Root n ℓ} :
    (frameG c k).det ∈ freeOf ℂ (frameYVar c b) := by
  rw [Matrix.det_apply']
  refine sum_mem fun s _ => mul_mem (intCast_mem _ _) (Subalgebra.prod_mem _ fun j _ => ?_)
  rw [frameG_apply_of_ne hφ.ne]
  exact X_mem_freeOf (by simp)

/-- Appending the entries of `det u • (Y_c - u Y_k u⁻¹)` of distinct roots. -/
theorem cutsOutRegularly_append_dualPoly {L : List (MvPolynomial (FrameVar n c) ℂ)}
    (hL : CutsOutRegularly (frameDet n c) L)
    (hLv : ∀ b : Root n ℓ, b.copy = c → ∀ q ∈ L, q ∈ freeOf ℂ (frameYVar c b))
    {l : List (Root n 2)} (hl : l.Nodup) (hl0 : ∀ a ∈ l, a ∈ framedRoots n) :
    CutsOutRegularly (frameDet n c) (L ++ l.map (dualPoly c k)) := by
  refine hL.append_translations hl (fun a => frameYVar c ⟨c, a.row, a.col, a.row_lt_col⟩)
    (fun _ => (frameG c k).det) (dualPoly c k) (fun _ _ => det_frameG_dvd k)
    (fun _ _ => hφ.det_mem_freeOf) (fun a _ => hLv _ rfl) (fun a ha b hb hne => ?_)
    (fun a _ => ?_) (fun _ _ => frameDet_mem_freeOf_frameYVar _)
  · refine sub_mem (mul_mem hφ.det_mem_freeOf (X_mem_freeOf fun e => hne ?_))
      (hφ.conj_mem_freeOf _ _ rfl)
    simp only [Sum.inr.injEq, Root.ext_iff, true_and] at e
    exact Root.ext ((mem_framedRoots.1 (hl0 a ha)).trans (mem_framedRoots.1 (hl0 b hb)).symm)
      e.1.symm e.2.symm
  · rw [dualPoly, sub_sub_cancel_left]
    exact neg_mem (hφ.conj_mem_freeOf _ _ rfl)

theorem crossingPoly_mem_freeOf (i : Fin (n - 1)) {b : Root n ℓ} (hb : b.copy = c) :
    crossingPoly c k i ∈ freeOf ℂ (frameYVar c b) := by
  rw [crossingPoly, Matrix.mul_apply]
  refine sum_mem fun j _ => mul_mem ?_ (adjugate_mem _ (fun r s => ?_) j _)
  · simp only [frameYMatrix, Matrix.of_apply]
    split_ifs
    · refine X_mem_freeOf fun e => hφ.ne ?_
      simp only [Sum.inr.injEq] at e
      exact (congrArg Root.copy e).trans hb
    · exact zero_mem _
  · rw [frameG_apply_of_ne hφ.ne]
    exact X_mem_freeOf (by simp)

theorem rowVars_mem_freeOf {b : Root n ℓ} :
    ∀ q ∈ (hφ.rowVars P).map X, q ∈ freeOf ℂ (frameYVar c b) := fun q hq => by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
  obtain ⟨a, -, rfl⟩ := hφ.mem_rowVars.1 hv
  exact X_mem_freeOf (by simp)

end IsPairProjection

/-- **First stage**: the equations of `u` outside `P` present the pull back of their zeros. -/
theorem isRelativePresentation_transitionRows (hφ : IsPairProjection φ c k)
    {P : Finset (Root n 2)} (hP : framedRoots n ⊆ P)
    {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    (hZ : ∀ z, z ∈ Z ↔ ∀ a ∉ P, unitRow a z = 0)
    {row : Root n 2 → (configurationSpace n 2).Point → ℂ} (hrow : ∀ a ∉ P, row a = unitRow a)
    (hmem : ∀ a, row a ∈ (configurationSpace n 2).leftInvariants) :
    IsRelativePresentation (configurationSpace n ℓ) ⊤ (φ.preimageLocus Z)
      fun a : {a // a ∉ P} => pullInvariant φ (hmem a.1) := by
  have hnil : CutsOutRegularly (frameDet n c) (([] : List (FrameVar n c)).map X) :=
    cutsOutRegularly_variables List.nodup_nil (killVars_frameDet_ne_zero fun _ _ _ => by simp)
  refine (isInvariantCoordinates_frameHom n c).isRelativePresentation_of_cutsOutRegularly
    (U := []) hnil (Finset.nodup_toList (Finset.univ : Finset {a // a ∉ P}))
    (fun a => Finset.mem_toList.2 (Finset.mem_univ a)) (E := fun a => X (hφ.rowVar a.1))
    ?_ (fun a => Associated.of_eq (Subtype.ext (_root_.funext fun z => ?_))) (fun z => ?_)
    fun z => ?_
  · have h := hφ.cutsOutRegularly_rowVars hP
    rw [IsPairProjection.rowVars, List.map_map] at h
    simpa [Function.comp_def] using h
  · rw [hφ.frameHom_rowVar fun e => a.2 (hP e)]
    exact (congrFun (hrow a.1 a.2) (φ.toFun z)).symm
  · exact ⟨fun _ q hq => by simp at hq, fun _ => trivial⟩
  · rw [BorelSpace.Morphism.mem_preimageLocus, hZ]
    simp only [Subtype.forall]
    exact ⟨fun h => ⟨trivial, fun a ha => by rw [hrow a ha]; exact h a ha⟩,
      fun h a ha => by rw [← hrow a ha]; exact h.2 a ha⟩

/-- **Second stage of the unit**: the entries above the diagonal of `Y₁ - u Y₂ u⁻¹` present the
graph in the triangular locus. -/
theorem isRelativePresentation_unitDual (hφ : IsPairProjection φ c k) :
    IsRelativePresentation (configurationSpace n ℓ) (φ.preimageLocus (triangularLocus n))
      (φ.preimageLocus (triangularGraph n))
      fun a : {a // a ∈ framedRoots n} => pullInvariant φ (unitDual_mem a.1) := by
  refine (isInvariantCoordinates_frameHom n c).isRelativePresentation_of_cutsOutRegularly
    (hφ.cutsOutRegularly_rowVars (P := framedRoots n) subset_rfl)
    (Finset.nodup_toList (Finset.univ : Finset {a // a ∈ framedRoots n}))
    (fun a => Finset.mem_toList.2 (Finset.mem_univ a)) (E := fun a => dualPoly c k a.1)
    ?_ (fun a => hφ.associated_dualPoly a.1) (fun z => ?_) fun z => ?_
  · have h := hφ.cutsOutRegularly_append_dualPoly
      (hφ.cutsOutRegularly_rowVars (P := framedRoots n) subset_rfl)
      (fun b _ => hφ.rowVars_mem_freeOf) (l := ((Finset.univ : Finset {a // a ∈ framedRoots n})
        ).toList.map Subtype.val) ((Finset.nodup_toList _).map Subtype.val_injective)
      (fun a ha => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact b.2)
    rwa [List.map_map] at h
  · rw [BorelSpace.Morphism.mem_preimageLocus, mem_triangularLocus_iff,
      hφ.forall_rowVars_iff subset_rfl]
  · simp only [BorelSpace.Morphism.mem_preimageLocus, mem_triangularGraph]
    exact and_congr_right fun h => (forall_unitDual_eq_zero_iff h).symm

section Crossing

theorem framedRoots_subset_crossingRoots (i : Fin (n - 1)) : framedRoots n ⊆ crossingRoots i :=
  fun _ ha => mem_crossingRoots.2 (Or.inl (mem_framedRoots.1 ha))

variable {i : Fin (n - 1)}

/-- In a parabolic pair of inverse matrices, the entry below the diagonal of one is that of the
other times the determinant of the block. -/
theorem parabolic_inv_apply {M N : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ r s : Fin n, s < r → (r, s) ≠ (rightStrand i, leftStrand i) → M r s = 0)
    (hN : ∀ r s : Fin n, s < r → (r, s) ≠ (rightStrand i, leftStrand i) → N r s = 0)
    (h : M * N = 1) :
    N (rightStrand i) (leftStrand i) =
      -(N (leftStrand i) (leftStrand i) * N (rightStrand i) (rightStrand i) -
        N (leftStrand i) (rightStrand i) * N (rightStrand i) (leftStrand i)) *
        M (rightStrand i) (leftStrand i) := by
  have hlr := leftStrand_lt_rightStrand i
  have key : ∀ s, s = leftStrand i ∨ s = rightStrand i →
      M (rightStrand i) (leftStrand i) * N (leftStrand i) s +
        M (rightStrand i) (rightStrand i) * N (rightStrand i) s =
          if rightStrand i = s then 1 else 0 := fun s hs => by
    have h' := congrFun (congrFun h (rightStrand i)) s
    rw [Matrix.one_apply, Matrix.mul_apply, Finset.sum_eq_add_of_mem (leftStrand i) (rightStrand i)
      (Finset.mem_univ _) (Finset.mem_univ _) hlr.ne] at h'
    · exact h'
    intro r _ hr
    rcases lt_or_gt_of_ne hr.2 with hlt | hgt
    · rw [hM _ r hlt fun e => hr.1 (congrArg Prod.snd e), zero_mul]
    · rw [hN r s (hs.elim (fun e => e ▸ hlr.trans hgt) fun e => e ▸ hgt)
        fun e => hr.2 (congrArg Prod.fst e), mul_zero]
  have h₁ := key _ (Or.inl rfl)
  have h₂ := key _ (Or.inr rfl)
  rw [if_neg hlr.ne'] at h₁
  rw [if_pos rfl] at h₂
  linear_combination N (rightStrand i) (rightStrand i) * h₁ -
    N (rightStrand i) (leftStrand i) * h₂

variable (i) in
/-- The block minor of a matrix of polynomials at the two strands. -/
def blockMinor {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : R :=
  M (leftStrand i) (leftStrand i) * M (rightStrand i) (rightStrand i) -
    M (leftStrand i) (rightStrand i) * M (rightStrand i) (leftStrand i)

theorem eval_blockMinor {σ : Type*} (x : σ → ℂ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) :
    eval x (blockMinor i M) = blockMinor i (M.map (eval x)) := by
  simp [blockMinor]

namespace IsPairProjection

variable (hφ : IsPairProjection φ c k)
include hφ

theorem eval_crossingPoly (z : (configurationSpace n ℓ).Point) :
    eval (frameValues c z) (crossingPoly c k i) = (transition (φ.toFun z)).det *
      ((φ.toFun z).Y 1 * transitionInv (φ.toFun z) : Matrix (Fin n) (Fin n) ℂ)
        (leftStrand i) (leftStrand i) := by
  show ((frameYMatrix c k * (frameG c k).adjugate).map (eval (frameValues c z)))
    (leftStrand i) (leftStrand i) = _
  rw [Matrix.map_mul, map_frameYMatrix, hφ.map_adjugate, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, ← hφ.Y_one]

theorem frameHom_crossingPoly (z : (configurationSpace n ℓ).Point) :
    (frameHom n c (crossingPoly c k i)).1 z = -(frameHom n c (frameG c k).det).1 z *
      crossingDual i (φ.toFun z) := by
  rw [frameHom_apply, frameHom_apply, hφ.eval_det, hφ.eval_crossingPoly, crossingDual, neg_mul_neg]
  rfl

theorem associated_crossingPoly :
    Associated (frameHom n c (crossingPoly c k i)) (pullInvariant φ (crossingDual_mem i)) := by
  obtain ⟨u, hu⟩ := isUnit_of_dvd_unit (map_dvd (frameHom n c) (det_frameG_dvd k))
    (isUnit_frameHom_frameDet n c)
  refine ⟨(-u)⁻¹, ?_⟩
  rw [Units.mul_inv_eq_iff_eq_mul, Units.val_neg, hu, mul_comm]
  refine Subtype.ext (_root_.funext fun z => (hφ.frameHom_crossingPoly z).trans ?_)
  rfl

theorem crossingRoot_rowVar_notMem : hφ.rowVar (crossingRoot i) ∉ hφ.rowVars (crossingRoots i) :=
  fun h => by
  obtain ⟨a, ha, e⟩ := hφ.mem_rowVars.1 h
  simp only [rowVar, frameGVar, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
  rw [mem_crossingRoots, not_or] at ha
  exact ha.2 (Root.ext (Fin.eq_one_of_ne_zero _ ha.1) e.2.2 e.2.1)

/-- The equations of `u` of a crossing followed by the function paired with its equation. -/
theorem cutsOutRegularly_crossingPoly :
    CutsOutRegularly (frameDet n c)
      ((hφ.rowVars (crossingRoots i)).map X ++ [crossingPoly c k i]) := by
  have hP := framedRoots_subset_crossingRoots i
  have hU := hφ.cutsOutRegularly_rowVars hP
  have hprod := hU.append_mul (v := hφ.rowVar (crossingRoot i))
    (w := frameYVar c ⟨k, leftStrand i, rightStrand i, leftStrand_lt_rightStrand i⟩) (by simp)
    hφ.crossingRoot_rowVar_notMem (fun h => by
      obtain ⟨a, -, e⟩ := hφ.mem_rowVars.1 h
      simp at e)
    (killVars_frameDet_ne_zero fun k' hk j h => by
      rcases Set.mem_insert_iff.1 h with e | h
      · simp only [rowVar, frameGVar, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
        exact (leftStrand_lt_rightStrand i).ne (e.2.2.symm.trans e.2.1)
      · exact hφ.diag_notMem_rowVars hk j h)
    (killVars_frameDet_ne_zero fun k' hk j h => by
      rcases Set.mem_insert_iff.1 h with e | h
      · simp at e
      · exact hφ.diag_notMem_rowVars hk j h)
  have hpoint : ∀ x, (∀ q ∈ (hφ.rowVars (crossingRoots i)).map X, eval x q = 0) →
      eval x (frameDet n c) ≠ 0 → ∃ z : (configurationSpace n ℓ).Point,
        φ.toFun z ∈ parabolicLocus i ∧ ∀ p, eval (frameValues c z) p = eval x p := fun x hx hD => by
    obtain ⟨z, hz⟩ := exists_point_frame hD
    exact ⟨z, mem_parabolicLocus_iff.2 ((hφ.forall_rowVars_iff hP z).1 fun q hq =>
      (hz q).trans (hx q hq)), fun p => (frameHom_apply p z).symm.trans (hz p)⟩
  refine hU.replace_last hprod (d := (frameG c k).det)
    (e := -blockMinor i (frameG c k).adjugate)
    (e' := -blockMinor i (frameG c k)) (det_frameG_dvd k) (fun x hx hD => ?_) fun x hx hD => ?_
  all_goals
    obtain ⟨z, hzP, hz⟩ := hpoint x hx hD
    have hlow := mem_parabolicLocus.1 hzP
    have hinv := transitionInv_mul_transition (φ.toFun z)
    have e₁ : eval (frameValues c z) (X (hφ.rowVar (crossingRoot i))) =
        transition (φ.toFun z) (rightStrand i) (leftStrand i) := by
      rw [← hφ.map_transition, rowVar, ← frameG_apply_of_ne hφ.ne]
      rfl
    have e₂ : eval (frameValues c z)
        (X (frameYVar c ⟨k, leftStrand i, rightStrand i, leftStrand_lt_rightStrand i⟩)) =
          (φ.toFun z).Y 1 (leftStrand i) (rightStrand i) := by
      rw [← frameHom_apply, frameHom_frameYVar, hφ.Y_one]
    rw [← hz, ← hz]
    simp only [map_mul, map_neg, eval_blockMinor, hφ.map_transition, hφ.map_adjugate, hφ.eval_det,
      e₁, e₂, hφ.eval_crossingPoly,
      mul_parabolic_inv_apply (leftStrand_covBy_rightStrand i) hlow ((φ.toFun z).Y_strict 1) hinv
        le_rfl le_rfl, and_self, if_true]
    simp only [blockMinor, Matrix.smul_apply, smul_eq_mul]
  · linear_combination (transition (φ.toFun z)).det ^ 2 *
      (φ.toFun z).Y 1 (leftStrand i) (rightStrand i) *
        parabolic_inv_apply hlow
          (fun r s h h' => parabolic_inv_low (leftStrand_covBy_rightStrand i) hlow hinv h h')
          (mul_eq_one_comm.1 hinv)
  · linear_combination (transition (φ.toFun z)).det *
      (φ.toFun z).Y 1 (leftStrand i) (rightStrand i) *
        parabolic_inv_apply
          (fun r s h h' => parabolic_inv_low (leftStrand_covBy_rightStrand i) hlow hinv h h')
          hlow hinv

end IsPairProjection

/-- **Second stage of a crossing**: the functions paired with its equations present the graph in
the parabolic locus. -/
theorem isRelativePresentation_stageDual (hφ : IsPairProjection φ c k) :
    IsRelativePresentation (configurationSpace n ℓ) (φ.preimageLocus (parabolicLocus i))
      (φ.preimageLocus (parabolicGraph i))
      fun a : {a // a ∈ crossingRoots i} => pullInvariant φ (stageDual_mem (i := i) a.1) := by
  classical
  have hP := framedRoots_subset_crossingRoots i
  let r : {a // a ∈ crossingRoots i} := ⟨crossingRoot i, mem_crossingRoots.2 (Or.inr rfl)⟩
  let L₀ := ((Finset.univ : Finset {a // a ∈ crossingRoots i}).erase r).toList
  have hL₀ : ∀ a, a ∈ L₀ ↔ a ≠ r := fun a => by simp [L₀]
  have hne : ∀ a, a ≠ r → a.1 ≠ crossingRoot i := fun a h e => h (Subtype.ext e)
  have hfr : ∀ a, a ≠ r → a.1 ∈ framedRoots n := fun a h =>
    mem_framedRoots.2 ((mem_crossingRoots.1 a.2).resolve_right (hne a h))
  refine (isInvariantCoordinates_frameHom n c).isRelativePresentation_of_cutsOutRegularly
    (hφ.cutsOutRegularly_rowVars hP) (l := r :: L₀)
    (List.nodup_cons.2 ⟨fun h => (hL₀ r).1 h rfl, Finset.nodup_toList _⟩)
    (fun a => List.mem_cons.2 ((em (a = r)).imp_right (hL₀ a).2))
    (E := fun a => if a = r then crossingPoly c k i else dualPoly c k a.1)
    ?_ (fun a => ?_) (fun z => ?_) fun z => ?_
  · have h := hφ.cutsOutRegularly_append_dualPoly (hφ.cutsOutRegularly_crossingPoly (i := i))
      (fun b hb q hq => ?_) (l := L₀.map Subtype.val)
      ((Finset.nodup_toList _).map Subtype.val_injective)
      (fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact hfr b ((hL₀ b).1 hb))
    · rw [List.map_cons, if_pos rfl, List.map_congr_left fun a ha => if_neg ((hL₀ a).1 ha)]
      rwa [List.map_map, List.append_assoc, List.singleton_append] at h
    rcases List.mem_append.1 hq with hq | hq
    · exact hφ.rowVars_mem_freeOf q hq
    · rw [List.mem_singleton.1 hq]
      exact hφ.crossingPoly_mem_freeOf i hb
  · by_cases h : a = r
    · subst h
      simp only [if_true]
      convert hφ.associated_crossingPoly (i := i) using 1
      exact Subtype.ext (_root_.funext fun z => congrFun stageDual_crossingRoot (φ.toFun z))
    · simp only [if_neg h]
      convert hφ.associated_dualPoly a.1 using 1
      exact Subtype.ext (_root_.funext fun z => congrFun (stageDual_of_ne (hne a h)) (φ.toFun z))
  · rw [BorelSpace.Morphism.mem_preimageLocus, mem_parabolicLocus_iff, hφ.forall_rowVars_iff hP]
  · simp only [BorelSpace.Morphism.mem_preimageLocus]
    exact ⟨fun h => ⟨(mem_parabolicGraph.1 h).1,
      (mem_parabolicGraph_iff (mem_parabolicGraph.1 h).1).1 h⟩,
      fun h => (mem_parabolicGraph_iff h.1).2 h.2⟩

end Crossing

end OblomkovRozansky
