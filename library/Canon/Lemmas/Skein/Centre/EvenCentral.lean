/-
The Chebyshev–Frobenius homomorphism maps the even skeins of a surface into the centre.
-/
import Canon.Skein.Even
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.ChebyshevFrobenius.EvenCrossings
import Canon.Lemmas.Skein.ChebyshevFrobenius.LevelTransverseFinite
import Canon.Lemmas.Skein.ChebyshevFrobenius.SkewTransparency
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Skein.Centre.WildSets

/-!
# The Chebyshev–Frobenius homomorphism maps the even skeins into the centre

Let `ξ` be a nonzero complex number such that `ξ ^ 4` is a primitive `N`-th root of unity, and
let `Ch` be a Chebyshev–Frobenius homomorphism of degree `N` from the skein algebra of an
oriented surface without boundary at `ξ ^ N²` to its skein algebra at `ξ`.  When
`ξ ^ (2 N) = 1` the whole image of `Ch` is central
(`Skein.KCF.exists_algHom_isChebyshevFrobenius_center`); in general `ξ ^ (2 N)` is a square root
of `1`, and `Ch` still sends the even skeins, the linear combinations of the classes of the even
diagrams, to central elements.

The proof follows the curves.  A set whose class is not `1` is a system of disjoint smooth simple
closed curves (`Skein.curveClass_eq_one_or_exists_isLoop`), its class is the product of the
classes of the curves and `Ch` threads the Chebyshev polynomial `T_N` along each of them.  A
simple closed curve `c` is moved to a parallel copy transverse to all the curves of the system
(`Skein.KCF.exists_level_forall_isTransverseAt`); each threaded curve then passes through `c` at
the cost of the sign `ξ ^ (2 N)` for every crossing
(`Skein.KCF.aeval_chebyshev_curveClass_mul_curveClass`), and the total number of crossings with
an even diagram is even (`Skein.KCF.even_sum_ncard_inter_of_isEvenDiagram`).  The classes of the
simple closed curves generate the skein algebra (`Skein.KCF.adjoin_curveClass_eq_top`).

## Main results

* `Skein.KCF.commute_map_curveClass_iUnion_of_isEvenDiagram`: the image of the class of an even
  system of disjoint simple closed curves commutes with the class of every simple closed curve.
* `Skein.KCF.map_curveClass_mem_center_of_isEvenDiagram`: the image of the class of an even
  diagram is central.
* `Skein.KCF.map_mem_center_of_mem_evenSubmodule`: the image of every even skein is central.
-/

open scoped Manifold ContDiff Topology
open Polynomial Set Filter

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- Transversality of two curves at a pair of parameters does not depend on their order. -/
theorem IsTransverseAt.symm {γ c : ℝ → S} {t t' : ℝ} (h : IsTransverseAt I γ c t t') :
    IsTransverseAt I c γ t' t := fun x y e => (h y x (by rw [add_comm]; exact e)).symm

/-- A Chebyshev–Frobenius map of degree `N` sends the class of a parametrised simple closed curve
to the Chebyshev polynomial `T_N` evaluated at the class of the curve. -/
theorem _root_.Skein.IsChebyshevFrobenius.map_curveClass_range_of_isLoop {R : Type*} [CommRing R]
    {o : Manifold.Orientation I S} {ε ζ : Rˣ} {N : ℕ}
    {Ch : SkeinModule (thickenedOrientation o) R ε →ₗ[R] SkeinModule (thickenedOrientation o) R ζ}
    (h : IsChebyshevFrobenius N Ch) {γ : ℝ → S} (hγ : IsLoop I γ) :
    Ch (curveClass o R ε (range γ)) = aeval (curveClass o R ζ (range γ)) (Chebyshev.C R N) := by
  obtain ⟨γ', hinj, hsm, himm, hr⟩ := exists_circle_of_periodic hγ.contMDiff hγ.periodic
    hγ.mfderiv_ne_zero hγ.eq_add_int
  have hint : ∀ z, I.IsInteriorPoint (γ' z) := fun z => by
    obtain ⟨t, ht⟩ : γ' z ∈ range γ := hr ▸ mem_range_self z
    exact ht ▸ hγ.isInteriorPoint t
  rw [← hr]
  exact h.map_curveClass γ' hinj hsm himm hint

/-- If every factor of a product passes through `y` up to a power of the scalar `s`, the product
passes through `y` up to the product of these powers. -/
theorem prod_ofFn_mul_eq_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (s : R)
    (y : A) : ∀ {n : ℕ} (a : Fin n → A) (m : Fin n → ℕ),
      (∀ i, a i * y = s ^ m i • (y * a i)) →
      (List.ofFn a).prod * y = s ^ (∑ i, m i) • (y * (List.ofFn a).prod)
  | 0, a, m, _ => by simp
  | n + 1, a, m, h => by
    have ih := prod_ofFn_mul_eq_smul s y (fun i : Fin n => a i.succ) (fun i => m i.succ)
      fun i => h i.succ
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, h 0,
      smul_mul_assoc, smul_smul, Fin.sum_univ_succ, mul_assoc, ← pow_add, add_comm]

/-- **Even diagrams are transparent after threading.**  The image under a Chebyshev–Frobenius
homomorphism of the class of an even system of disjoint simple closed curves commutes with the
class of every simple closed curve: each crossing of the curve with the system costs the sign
`ξ ^ (2 N)`, and the number of crossings is even. -/
theorem commute_map_curveClass_iUnion_of_isEvenDiagram (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    {Ch : SkeinModule (thickenedOrientation o) ℂ (ξ ^ N ^ 2) →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ ξ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : ∀ i, IsLoop I (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i)))
    (heven : Surface.IsEvenDiagram (⋃ i, range (γ i))) {c : ℝ → S} (hc : IsLoop I c) :
    Commute (Ch (curveClass o ℂ (ξ ^ N ^ 2) (⋃ i, range (γ i))))
      (curveClass o ℂ ξ (range c)) := by
  have hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k := by
    intro i j t t' h
    have hij : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hdisj hij) (mem_range_self t) (h ▸ mem_range_self t')
    subst hij
    exact ⟨rfl, (hγ i).eq_add_int t t' h⟩
  -- a parallel copy of `c` which is transverse to every curve of the system
  obtain ⟨τ, hτ, hτ0⟩ := exists_isBandFamily_of_isLoop hE o hc
  obtain ⟨v, hv, htr⟩ := exists_level_forall_isTransverseAt hE hτ hγ
  obtain ⟨hl, hcl⟩ := isLoop_level_and_curveClass_eq hτ hv.le o ℂ ξ
  have e : (range fun t => τ (t, 0)) = range c := congrArg range (funext hτ0)
  rw [← e, ← hcl]
  -- the image of the class of the system
  have hprod : Ch (curveClass o ℂ (ξ ^ N ^ 2) (⋃ i, range (γ i))) =
      (List.ofFn fun i => aeval (curveClass o ℂ ξ (range (γ i))) (Chebyshev.C ℂ N)).prod := by
    rw [curveClass_iUnion_range o ℂ (ξ ^ N ^ 2) (fun i => (hγ i).contMDiff)
      (fun i => (hγ i).periodic) (fun i => (hγ i).mfderiv_ne_zero) hinj
      (fun i => (hγ i).isInteriorPoint), map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i =>
      hCh.map_curveClass_range_of_isLoop (hγ i)))
  -- each curve of the system passes through the copy up to a sign
  have hskew := prod_ofFn_mul_eq_smul ((ξ : ℂ) ^ (2 * N))
    (curveClass o ℂ ξ (range fun t => τ (t, v)))
    (fun i => aeval (curveClass o ℂ ξ (range (γ i))) (Chebyshev.C ℂ N))
    (fun i => (range (γ i) ∩ range fun t => τ (t, v)).ncard) fun i =>
      aeval_chebyshev_curveClass_mul_curveClass hE o ξ hN hξ (hγ i) hl
        fun t t' h => (htr i t' t h.symm).symm
  -- the number of crossings is even
  obtain ⟨k, hk⟩ := even_sum_ncard_inter_of_isEvenDiagram hE o hγ hdisj heven hl
    fun i t t' h => (htr i t' t h.symm).symm
  have hs : ((ξ : ℂ) ^ (2 * N)) ^ (∑ i, (range (γ i) ∩ range fun t => τ (t, v)).ncard) = 1 := by
    rw [hk, ← two_mul, ← pow_mul, ← mul_assoc, show 2 * N * 2 = 4 * N by ring, pow_mul,
      pow_mul, hξ.pow_eq_one, one_pow]
  rw [hs, one_smul] at hskew
  rw [hprod]
  exact hskew

/-- **The threaded class of an even diagram is central.**  On a surface without boundary a
Chebyshev–Frobenius homomorphism sends the class of every even diagram to a central element of
the skein algebra.  A set with a class other than `1` is a system of disjoint smooth simple
closed curves, and the skein algebra is generated by the classes of the simple closed curves. -/
theorem map_curveClass_mem_center_of_isEvenDiagram [BoundarylessManifold I S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    {Ch : SkeinModule (thickenedOrientation o) ℂ (ξ ^ N ^ 2) →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ ξ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) {α : Set S} (hα : Surface.IsEvenDiagram α) :
    Ch (curveClass o ℂ (ξ ^ N ^ 2) α) ∈
      Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ξ) := by
  rcases curveClass_eq_one_or_exists_isLoop o ℂ (ξ ^ N ^ 2) α with h1 | ⟨n, γ, hγ, hdisj, hU⟩
  · rw [h1, map_one]
    exact one_mem _
  rw [inwardCopy_of_boundaryless] at hU
  rw [Subalgebra.mem_center_iff]
  intro y
  have hy : y ∈ Algebra.adjoin ℂ {x : SkeinModule (thickenedOrientation o) ℂ ξ |
      ∃ γ : C(Circle, S), Function.Injective γ ∧
        ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
        x = curveClass o ℂ ξ (Set.range γ)} := by
    rw [adjoin_curveClass_eq_top hE o ℂ ξ]
    trivial
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨γ', hinj', hsm', himm', rfl⟩ := hy
    obtain ⟨h2, e2⟩ := isLoop_comp_exp γ' hinj' hsm' himm'
      fun z => BoundarylessManifold.isInteriorPoint
    have key := commute_map_curveClass_iUnion_of_isEvenDiagram hE o ξ hN hξ hCh hγ hdisj
      (hU ▸ hα) h2
    rw [← hU, e2] at key
    exact key.symm.eq
  | algebraMap r => exact Algebra.commutes r _
  | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
  | mul y z _ _ hy hz => rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]

/-- **The Chebyshev–Frobenius homomorphism maps the even skeins into the centre.**  Let `ξ ^ 4`
be a primitive `N`-th root of unity.  On an oriented surface without boundary every
Chebyshev–Frobenius homomorphism of degree `N` from the skein algebra at `ξ ^ N²` to the skein
algebra at `ξ` sends the even skeins to central elements, whether `ξ ^ (2 N)` is `1` or `-1`. -/
theorem map_mem_center_of_mem_evenSubmodule [BoundarylessManifold I S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    {Ch : SkeinModule (thickenedOrientation o) ℂ (ξ ^ N ^ 2) →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ ξ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    {x : SkeinModule (thickenedOrientation o) ℂ (ξ ^ N ^ 2)}
    (hx : x ∈ evenSubmodule o ℂ (ξ ^ N ^ 2)) :
    Ch x ∈ Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ξ) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    exact map_curveClass_mem_center_of_isEvenDiagram hE o ξ hN hξ hCh hα
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [map_smul]
    exact Subalgebra.smul_mem _ hx r

end Skein.KCF
