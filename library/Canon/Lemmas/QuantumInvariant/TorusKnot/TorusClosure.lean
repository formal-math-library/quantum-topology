/-
The quantum invariant of a torus knot as the trace of a torus braid.
-/
import Canon.Braid.Torus
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.Braid.WeightedExponent
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.QuantumInvariant.Knot

/-!
# The values of a torus knot

For coprime `m` and `n` the permutation of the torus braid on `m` strands with `n` twists is one
cycle, so its closure is a knot, whose blackboard framing is the exponent sum `(m - 1) n`.  So
the values of the quantum invariant of this knot are the trace of the braid, corrected by the
twist scalar for the change of framing.

## Main results

* `Braid.isFramedClosure_of_mk_eq_torusBraid`: a framed knot of framing `(m - 1) n` isotopic to
  a closure of the torus braid is the framed closure of a word of the torus braid.
* `QuantumInvariant.isLinkValue_torusBraid_closure_iff`: the values of the knot with any framing.
* `QuantumInvariant.isKnotValue_torusBraid_closure_iff`: the values of the knot without framing.
-/

open scoped Manifold

namespace Braid

variable {m : ℕ}

/-- A knot that is a closure of the torus braid on `m` strands with `n` twists is, with the
framing `(m - 1) n`, the framed closure of a word of this braid. -/
theorem isFramedClosure_of_mk_eq_torusBraid {n : ℤ} (hm : 0 < m)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsClosure (torusBraid m n) L₀)
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : L.toLink.IsotopicB L₀.toSphere) (hf : L.framing 0 = ((m : ℤ) - 1) * n) :
    ∃ (w : List (Fin (m - 1) × Bool)) (e : Fin 1 → ReshetikhinTuraev.Component w),
      BraidGroup.mk m (FreeGroup.mk w) = torusBraid m n ∧ IsFramedClosure w L e := by
  obtain ⟨w, L', hw, ⟨f, hf'⟩, hiso⟩ := h
  refine ⟨w, fun c => ReshetikhinTuraev.Component.mk w (f c), hw, f, L', hf',
    hL.trans hiso.toSphere.symm, fun _ => rfl, fun c => ?_⟩
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rw [linkingMatrix_self_eq_weightedExponent hf'.1 (lab := fun _ => (0 : Fin 1)) (fun _ => rfl)
      (fun d => (Subsingleton.elim d 0).symm),
    weightedExponent_one_eq_exponentSum _ (fun x y => if_pos
      ⟨Subsingleton.elim x 0, Subsingleton.elim y 0⟩), hw, toAdd_exponentSum_torusBraid, hf,
    Nat.cast_sub hm, mul_comm n]
  rfl

/-- For coprime `m` and `n` the permutation of a word of the torus braid on `m` strands with `n`
twists is one cycle: its closure has one component. -/
theorem subsingleton_component_of_mk_eq_torusBraid {n : ℤ} (hmn : Int.gcd m n = 1)
    {w : List (Fin (m - 1) × Bool)} (hw : BraidGroup.mk m (FreeGroup.mk w) = torusBraid m n) :
    Subsingleton (ReshetikhinTuraev.Component w) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := ReshetikhinTuraev.Component.mk_surjective w a
  obtain ⟨y, rfl⟩ := ReshetikhinTuraev.Component.mk_surjective w b
  rw [ReshetikhinTuraev.Component.mk_eq_mk_iff, strandPerm_eq_toPerm_inv, hw,
    Equiv.Perm.sameCycle_inv, sameCycle_toPerm_torusBraid_iff, hmn]
  exact Nat.modEq_one

end Braid

namespace QuantumInvariant

open QuantumGroup IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ)

/-- The state sum of a braid word for a single module is the trace of the word followed by
`K_{-2ρ}` on every factor, when every component has the colour of the module. -/
theorem braidValue_eq_trace_of_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (wt : I → ℤ) {n : ℕ}
    (c : Matrix (ι × ι) (ι × ι) K) (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) (hω : ∀ k, ω k wt = 1) :
    braidValue C s ρ (fun _ => wt) c w ω =
      (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
        wordOp c w).trace := by
  unfold braidValue Matrix.trace
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.prod_eq_one fun j _ => ?_, one_mul, Matrix.diag_apply]
  rw [hω, ite_self]

variable {C s}

/-- The values of the quantum invariant, coloured by `V_wt`, of a closure of the torus braid on
`m` strands with `n` twists, `m` and `n` coprime: when the trace of `K_{-2ρ}` on every factor
times the braid is `V` for every word of the braid, the framed knot with framing `f` has exactly
the value `θ_wt ^ (f - (m - 1) n) V`. -/
theorem isLinkValue_torusBraid_closure_iff (hs : ¬ IsOfFinOrder s) {wt : I → ℤ} {N : ℕ}
    (hN : 0 < N) (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K)
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    {m : ℕ} {n : ℤ} (hm : 0 < m) (hmn : Int.gcd m n = 1) {V : K}
    (hV : ∀ w : List (Fin (m - 1) × Bool),
      Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.torusBraid m n →
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
          wordOp (braiding C s ρ ρ w₀) w).trace = V)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL₀ : Braid.IsClosure (Braid.torusBraid m n) L₀) {f : ℤ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB L₀.toSphere) (hf : L.framing 0 = f) (x : K) :
    IsLinkValue C s L (fun _ => wt) x ↔
      x = (((s ^ IsKnotValue.scaledCasimir C wt) ^ (f - ((m : ℤ) - 1) * n) : Kˣ) : K) * V := by
  classical
  set L₁ : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    ⟨L.toLink, fun _ => ((m : ℤ) - 1) * n⟩ with hL₁
  obtain ⟨w, e, hw, hfc⟩ := Braid.isFramedClosure_of_mk_eq_torusBraid hm hL₀ (L := L₁) hL rfl
  have := Braid.subsingleton_component_of_mk_eq_torusBraid hmn hw
  have h1 : IsLinkValue C s L₁ (fun _ => wt) V := by
    refine ⟨hs, m, w, e, hfc, N, ρ, fun _ => wt, hρ, fun _ => ⟨⟨0, hN⟩, rfl⟩, w₀, hw₀, ?_⟩
    rw [braidValue_eq_trace_of_const C s ρ wt, hV w hw]
    exact fun k => if_pos ⟨0, Subsingleton.elim _ _, rfl⟩
  have h2 : IsLinkValue C s L (fun _ => wt)
      ((((s ^ IsKnotValue.scaledCasimir C wt) ^ (f - ((m : ℤ) - 1) * n) : Kˣ) : K) * V) := by
    have h3 := h1.of_framing L.framing
    simp only [Fin.prod_univ_one, hf] at h3
    exact h3
  exact ⟨fun h => h.unique h2, fun h => h ▸ h2⟩

/-- The values of the quantum invariant of a closure of the torus braid on `m` strands with `n`
twists, `m` and `n` coprime, without framing: exactly `θ_wt ^ (-(m - 1) n) V`. -/
theorem isKnotValue_torusBraid_closure_iff (hs : ¬ IsOfFinOrder s) {wt : I → ℤ} {N : ℕ}
    (hN : 0 < N) (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K)
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    {m : ℕ} {n : ℤ} (hm : 0 < m) (hmn : Int.gcd m n = 1) {V : K}
    (hV : ∀ w : List (Fin (m - 1) × Bool),
      Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.torusBraid m n →
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
          wordOp (braiding C s ρ ρ w₀) w).trace = V)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL₀ : Braid.IsClosure (Braid.torusBraid m n) L₀) (x : K) :
    IsKnotValue C s wt L₀ x ↔
      x = (((s ^ IsKnotValue.scaledCasimir C wt) ^ (-(((m : ℤ) - 1) * n)) : Kˣ) : K) * V := by
  have key := fun L hL y => isLinkValue_torusBraid_closure_iff hs hN ρ hρ hw₀ hm hmn hV hL₀
    (f := L.framing 0) L hL rfl y
  have hdef : ∀ f : ℤ, IsKnotValue.deframe C s wt f
      ((((s ^ IsKnotValue.scaledCasimir C wt) ^ (f - ((m : ℤ) - 1) * n) : Kˣ) : K) * V) =
      (((s ^ IsKnotValue.scaledCasimir C wt) ^ (-(((m : ℤ) - 1) * n)) : Kˣ) : K) * V := by
    intro f
    rw [IsKnotValue.deframe, ← mul_assoc, ← Units.val_mul, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 3
    ring
  constructor
  · rintro ⟨L, y, hL, hy, rfl⟩
    rw [(key L hL y).1 hy]
    exact hdef _
  · rintro rfl
    exact ⟨⟨L₀.toSphere, fun _ => 0⟩, _, Knot.Link.IsotopicB.refl _,
      (key _ (Knot.Link.IsotopicB.refl _) _).2 rfl, (hdef _).symm⟩

end QuantumInvariant
