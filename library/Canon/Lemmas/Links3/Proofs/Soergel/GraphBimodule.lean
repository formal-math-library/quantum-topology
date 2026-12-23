import Canon.Lemmas.Links3.Soergel.Reflection
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Cartan.GraphBimodule
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Regular functions on unions of graphs

The proofs work with the degree-preserving endomorphisms of the ring `R` of polynomials in `n`
variables, with the functions on the union of the graphs of a set of them, and with reflections.

## Main results

* `Published3.Links.GraphBimodule.exists_functionsEquiv`: the functions on a union of graphs are
  Soergel's bimodule `Published3.TwistedGraph.Functions`.
* `Published3.Links.GraphBimodule.isReflection_iff`: the reflections are the official ones if the
  characteristic is not two; in characteristic two there are no official ones.
* `Published3.Links.GraphBimodule.isReflection_one`: in characteristic two the identity counts as a
  reflection in the proofs.
-/

open MvPolynomial TensorProduct
open Soergel GraphBimodule

namespace Published3.Links.GraphBimodule

/-- **Functions on a union of graphs.** There is an isomorphism from the official bimodule of a set
of endomorphisms to that of the proofs; it sends the class of `t` in `R ⊗ R` to the function that
`t` gives on the graphs. -/
theorem exists_functionsEquiv {k : Type} [CommRing k] {n : ℕ} (I : Set (degreeEnd k n)) :
    ∃ e : TwistedGraph.Functions (Subtype.val '' I) ≃+ graphSpan I,
      ∀ t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k,
        (e (algebraMap _ _ t) : degreeEnd k n → MvPolynomial (Fin n) k) = graphEval I t := by
  have h : (RingHom.ker (TwistedGraph.restrict (k := k) (Subtype.val '' I))).toAddSubgroup =
      (graphEval I).toAddMonoidHom.ker := by
    ext t
    refine Iff.trans ?_ graphEval_eq_zero_iff.symm
    refine (RingHom.mem_ker).trans (funext_iff.trans ?_)
    exact ⟨fun h w hw => h ⟨w.1, w, hw, rfl⟩, fun h ⟨_, w, hw, hx⟩ => by subst hx; exact h w hw⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivRange (graphEval I).toAddMonoidHom), fun t => rfl⟩

variable {k : Type} [Field k] {n : ℕ}

/-- The polynomials of degree two are the linear forms, as the variables have degree two. -/
theorem mem_polyPiece_two_iff {f : MvPolynomial (Fin n) k} :
    f ∈ polyPiece k n 2 ↔ f.IsHomogeneous 1 := by
  refine (mem_polyPiece_iff k n).trans (forall_congr' fun d => imp_congr_right fun _ => ?_)
  change _ ↔ Finsupp.weight (fun _ => 1) d = 1
  rw [← Finsupp.degree_eq_weight_one]
  omega

/-- A reflection changes each variable by a multiple of the root. -/
theorem exists_map_X {σ : degreeEnd k n} {α : MvPolynomial (Fin n) k}
    (hσ : Soergel.GraphBimodule.IsReflection σ α) (j : Fin n) :
    ∃ c : k, σ.1 (X j) = X j - c • α := by
  obtain ⟨u, v, hu, hv, h⟩ := hσ.exists_decomp (X j)
  have hX : σ.1 (X j) = X j - α * (2 * v) := by
    rw [h, map_add, map_mul, hu, hv, hσ.map_root]
    ring
  by_cases h0 : 2 * v = 0
  · exact ⟨0, by rw [hX, h0]; simp⟩
  have h1 : (α * (2 * v)).IsHomogeneous 1 := by
    rw [show α * (2 * v) = X j - σ.1 (X j) by rw [hX]; ring]
    exact (homogeneousSubmodule (Fin n) k 1).sub_mem (isHomogeneous_X k j)
      (mem_polyPiece_two_iff.1 (σ.2 2 _ (mem_polyPiece_two_iff.2 (isHomogeneous_X k j))))
  have h2 := h1.totalDegree (mul_ne_zero hσ.root_ne_zero h0)
  rw [totalDegree_mul_of_isDomain hσ.root_ne_zero h0,
    (mem_polyPiece_two_iff.1 hσ.root_mem).totalDegree hσ.root_ne_zero] at h2
  have h3 := totalDegree_eq_zero_iff_eq_C.1 (by omega : (2 * v).totalDegree = 0)
  exact ⟨coeff 0 (2 * v), by rw [hX, smul_eq_C_mul, ← h3, mul_comm]⟩

/-- **Reflections.** A degree-preserving endomorphism is a reflection in the official sense if and
only if the characteristic is not two and it is a reflection for some root. -/
theorem isReflection_iff (σ : degreeEnd k n) : TwistedGraph.IsReflection σ.1 ↔
    (2 : k) ≠ 0 ∧ ∃ α, Soergel.GraphBimodule.IsReflection σ α := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h2, α, hσ⟩ => ?_⟩
  · obtain ⟨s, h1, h2, -⟩ := h
    obtain ⟨-, -, -, h, -⟩ := TwistedGraph.exists_reflection_form h1 h2
    exact h
  · obtain ⟨α, h0, h1, hα, hd⟩ := h.exists_root
    refine ⟨α, Subtype.ext (AlgHom.ext fun r => ?_), hα, h0, mem_polyPiece_two_iff.2 h1, hd⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := hd r
    change σ.1 (σ.1 _) = _
    simp only [map_add, map_mul, ha, hb, hα, map_neg, neg_neg]
    rfl
  · choose x hx using exists_map_X hσ
    obtain ⟨c, hc⟩ : ∃ c : Fin n → k, ∑ i, c i • X i = α := by
      rw [← Submodule.mem_span_range_iff_exists_fun, ← homogeneousSubmodule_one_eq_span_X]
      exact mem_polyPiece_two_iff.1 hσ.root_mem
    let g : Module.Dual k (Fin n → k) := ∑ i, c i • LinearMap.proj i
    have hg : TwistedGraph.formPoly g = α := by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [g, Pi.single_apply]
    let s : Module.End k (Fin n → k) := LinearMap.id - g.smulRight x
    have hs : ∀ v, s v = v - g v • x := fun v => rfl
    have hσs : σ.1 = TwistedGraph.pullback s := by
      ext j : 1
      rw [TwistedGraph.pullback_X_of_form hs, hg, hx]
    have hgx : g x = 2 := by
      have h1 : σ.1 α = α - g x • α := by
        conv_lhs => rw [← hc]
        simp only [map_sum, map_smul, hx, smul_sub, Finset.sum_sub_distrib]
        rw [hc]
        simp [g, Finset.sum_smul, smul_smul]
      rw [hσ.map_root] at h1
      have h3 : (g x - 2) • α = 0 := by linear_combination (norm := module) h1
      exact sub_eq_zero.1 ((smul_eq_zero_iff_left hσ.root_ne_zero).1 h3)
    rw [hσs]
    exact TwistedGraph.isReflection_of_form h2 hgx hs

/-- In characteristic two the identity is a reflection of the proofs for every linear form. -/
theorem isReflection_one (h2 : (2 : k) = 0) {α : MvPolynomial (Fin n) k} (h0 : α ≠ 0)
    (hα : α.IsHomogeneous 1) : Soergel.GraphBimodule.IsReflection 1 α where
  mul_self := one_mul 1
  map_root := by
    have h : α + α = 0 := by rw [← two_smul k, h2, zero_smul]
    exact eq_neg_of_add_eq_zero_left h
  root_ne_zero := h0
  root_mem := mem_polyPiece_two_iff.2 hα
  exists_decomp f := ⟨f, 0, rfl, map_zero _, by simp⟩

end Published3.Links.GraphBimodule
