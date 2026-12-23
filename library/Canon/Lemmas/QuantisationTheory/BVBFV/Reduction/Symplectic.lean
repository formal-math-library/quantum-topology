/-
The symplectic splitting behind a fibre integral.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Frame

/-!
# The splitting of the pairing under a fibre integral

Let `e`, `f` be orthogonal to the image of a matrix `M`, span everything with it, and let `e` be
isotropic and paired to `δ` with `f`.  Then the image of `M` meets its orthogonal only in zero,
the orthogonal is spanned by `e` and `f`, and the span of `e` is a Lagrangian subspace of it: the
pairing is the sum of those on two factors, and the integral runs over a Lagrangian of the second.
A reduction of residual fields carries the pairing of the smaller space to that of the image.

## Main results

* `QuantisationTheory.BVBFV.eq_zero_of_mem_image_of_orthogonal`: the image is a symplectic subspace.
* `QuantisationTheory.BVBFV.orthogonal_image_iff`: its orthogonal.
* `QuantisationTheory.BVBFV.mem_lagrangian_iff`: the lines are a Lagrangian of the orthogonal.
* `QuantisationTheory.BVBFV.coordinatePairing_reduction`: a reduction keeps the pairing.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Splitting

variable {n : ℕ} {ι ρ X : Type} [Fintype ι] [Fintype ρ] (deg : ρ → ℕ)

/-- The pairing of coordinates as a bilinear form. -/
def pairingForm (n : ℕ) : LinearMap.BilinForm ℝ (Bool × ι × ρ → ℝ) :=
  LinearMap.mk₂ ℝ (coordinatePairing n deg)
    (fun u v w => by
      simp only [coordinatePairing, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring)
    (fun c v w => by
      simp only [coordinatePairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring)
    (fun u v w => by
      simp only [coordinatePairing, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring)
    (fun c v w => by
      simp only [coordinatePairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring)

theorem coordinatePairing_symm (v w : Bool × ι × ρ → ℝ) :
    coordinatePairing n deg v w = coordinatePairing n deg w v :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

/-- The pairing is nondegenerate. -/
theorem eq_zero_of_coordinatePairing_eq_zero {v : Bool × ι × ρ → ℝ}
    (h : ∀ w, coordinatePairing n deg v w = 0) : v = 0 := by
  funext y
  obtain ⟨k, i, r⟩ := y
  have hv := h (componentVector (!k) i (Pi.single r 1))
  rw [coordinatePairing, Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun s _ => by
      simp [componentVector_apply, hj]) (by simp),
    Finset.sum_eq_single r (fun s _ hs => by simp [componentVector_apply, hs]) (by simp)] at hv
  have h0 : koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg r : ℤ))) ≠ 0 := fun e => by
    have := pairingSign_mul_self n (deg r)
    simp [pairingSign, e] at this
  cases k <;> simpa [componentVector_apply, h0] using hv

variable {deg} {m : ℕ} {M : X → Bool × ι × ρ → ℝ} {e f : Fin m → Bool × ι × ρ → ℝ}
  (horth : ∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧ coordinatePairing n deg (f r) (M x) = 0)
  (hspan : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤)

include horth hspan

/-- **The image meets its orthogonal in zero: it is a symplectic subspace.** -/
theorem eq_zero_of_mem_image_of_orthogonal {v : Bool × ι × ρ → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range M)) (h : ∀ x, coordinatePairing n deg v (M x) = 0) :
    v = 0 := by
  refine eq_zero_of_coordinatePairing_eq_zero (n := n) deg fun w => ?_
  show pairingForm deg n v w = 0
  have hle : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) ≤
      LinearMap.ker (pairingForm deg n v) := by
    have hz : ∀ (u : Bool × ι × ρ → ℝ), (∀ x, coordinatePairing n deg u (M x) = 0) →
        pairingForm deg n v u = 0 := fun u hu => by
      have : Submodule.span ℝ (Set.range M) ≤ LinearMap.ker ((pairingForm deg n).flip u) :=
        Submodule.span_le.2 fun _ ⟨x, hx⟩ => hx ▸ LinearMap.mem_ker.2
          ((coordinatePairing_symm deg _ _).trans (hu x))
      exact LinearMap.mem_ker.1 (this hv)
    refine Submodule.span_le.2 ?_
    rintro _ ((⟨x, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
    exacts [h x, hz _ fun x => (horth r x).1, hz _ fun x => (horth r x).2]
  exact LinearMap.mem_ker.1 (hle (hspan ▸ Submodule.mem_top))

/-- **The orthogonal of the image is spanned by the lines and their conjugates.** -/
theorem orthogonal_image_iff (v : Bool × ι × ρ → ℝ) :
    (∀ x, coordinatePairing n deg v (M x) = 0) ↔
      v ∈ Submodule.span ℝ (Set.range e ∪ Set.range f) := by
  have hef : Submodule.span ℝ (Set.range e ∪ Set.range f) ≤
      ⨅ x, LinearMap.ker ((pairingForm deg n).flip (M x)) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩) <;>
      refine (Submodule.mem_iInf _).2 fun x => LinearMap.mem_ker.2 ?_
    exacts [(horth r x).1, (horth r x).2]
  refine ⟨fun h => ?_, fun h x => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (hef h) x)⟩
  have htop : v ∈ Submodule.span ℝ (Set.range M ∪ (Set.range e ∪ Set.range f)) := by
    rw [← Set.union_assoc, hspan]; exact Submodule.mem_top
  rw [Submodule.span_union, Submodule.mem_sup] at htop
  obtain ⟨a, ha, b, hb, rfl⟩ := htop
  rw [eq_zero_of_mem_image_of_orthogonal horth hspan ha fun x => ?_, zero_add]
  · exact hb
  · have hb' := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (hef hb) x)
    have := h x
    change pairingForm deg n (a + b) (M x) = 0 at this
    rw [map_add, LinearMap.add_apply] at this
    change pairingForm deg n b (M x) = 0 at hb'
    rwa [hb', add_zero] at this

/-- **The lines span a Lagrangian subspace of the orthogonal**: it is isotropic and maximal. -/
theorem mem_lagrangian_iff
    (hdual : ∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
      coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0)
    (v : Bool × ι × ρ → ℝ) :
    v ∈ Submodule.span ℝ (Set.range e) ↔
      (∀ x, coordinatePairing n deg v (M x) = 0) ∧ ∀ r, coordinatePairing n deg v (e r) = 0 := by
  constructor
  · intro h
    refine ⟨(orthogonal_image_iff horth hspan v).2 (Submodule.span_mono Set.subset_union_left h),
      fun r => ?_⟩
    have : Submodule.span ℝ (Set.range e) ≤ LinearMap.ker ((pairingForm deg n).flip (e r)) :=
      Submodule.span_le.2 fun _ ⟨s, hs⟩ => hs ▸ LinearMap.mem_ker.2 (hdual s r).1
    exact LinearMap.mem_ker.1 (this h)
  · rintro ⟨h, he⟩
    have hv := (orthogonal_image_iff horth hspan v).1 h
    rw [Submodule.span_union, Submodule.mem_sup] at hv
    obtain ⟨a, ha, b, hb, rfl⟩ := hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hb
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ha
    suffices hc : ∀ s, c s = 0 by simpa [hc] using ha
    intro s
    have := he s
    change pairingForm deg n (∑ r, d r • e r + ∑ r, c r • f r) (e s) = 0 at this
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      show ∀ r, pairingForm deg n (e r) (e s) = 0 from fun r => (hdual r s).1,
      show ∀ r, pairingForm deg n (f r) (e s) = if s = r then 1 else 0 from
        fun r => (coordinatePairing_symm deg _ _).trans (hdual s r).2] at this
    simpa using this

end Splitting

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {ι : Type} [Fintype ι]

/-- **A reduction carries the pairing of the smaller space to that of its image.** -/
theorem coordinatePairing_reduction (hM : IsResidualReduction W W' M)
    (x x' : Bool × ι × W'.Res) :
    coordinatePairing n W.deg (componentMatrix ι M x) (componentMatrix ι M x') =
      coordinatePairing n W'.deg (componentVector x.1 x.2.1 (Pi.single x.2.2 1))
        (componentVector x'.1 x'.2.1 (Pi.single x'.2.2 1)) := by
  obtain ⟨k, i, t⟩ := x
  obtain ⟨k', j, t'⟩ := x'
  rw [componentMatrix_eq, componentMatrix_eq, coordinatePairing_componentVector,
    coordinatePairing_componentVector]
  refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
  rw [sum_pairingSign_mul (fun r hr => hM.1 k t r hr),
    sum_pairingSign_mul (deg := W'.deg) (p := W'.deg t)
      (fun r hr => Pi.single_eq_of_ne (fun e : r = t => hr (congrArg W'.deg e)) _)]
  refine congrArg _ ?_
  cases k <;> cases k' <;> first | exact absurd rfl h.1 | skip
  · refine ((Finset.sum_congr rfl fun r _ => mul_comm _ _).trans (hM.2.1 t' t)).trans ?_
    simp [Pi.single_apply, eq_comm]
  · refine (hM.2.1 t t').trans ?_
    simp [Pi.single_apply, eq_comm]

end QuantisationTheory.BVBFV
