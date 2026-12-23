/-
The solid angle part of a propagator.
-/
import Canon.Lemmas.Manifold.Propagator.InfinityFaces
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Mathlib.Topology.Separation.Regular

/-!
# The direction form of a framed end

On a compact three-manifold with a framing standard at infinity there is an antisymmetric form
`S` on the pairs of distinct finite points, closed near the diagonal and the lines at infinity,
such that adding any smooth form with zero pull-backs to these three gives the boundary values of
a propagator.

## Main results

* `Manifold.IsStandardAtInfinity.exists_directionForm_decomposition`: the form with its direction
  map.
* `Manifold.IsStandardAtInfinity.exists_directionForm`: the form with its boundary values.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the exchange of two points. -/
theorem mfderiv_pairSwap_apply (p : M × M) (v : E₃ × E₃) :
    mfderiv I₂ I₂ (Prod.swap : M × M → M × M) p v = (v.2, v.1) := by
  rw [show (Prod.swap : M × M → M × M) = fun q => (q.2, q.1) from rfl,
    mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_fst, mfderiv_snd]
  rfl

omit [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] in
/-- The pairs of distinct finite points form an open set. -/
theorem isOpen_finitePairs [T2Space M] (e : E₃ → M) : IsOpen (finitePairs e) :=
  (isOpen_ne_fun continuous_fst continuous_snd).inter
    ((isOpen_compl_singleton.preimage continuous_fst).inter
      (isOpen_compl_singleton.preimage continuous_snd))

omit [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] in
/-- The exchange preserves the pairs of distinct finite points. -/
theorem swap_mem_finitePairs {p : M × M} (hp : p ∈ finitePairs e) : p.swap ∈ finitePairs e :=
  ⟨hp.1.symm, hp.2.2, hp.2.1⟩

variable [T2Space M] [CompactSpace M]

/-- **The direction form with its decomposition**: antisymmetric, smooth at the pairs of distinct
finite points, closed there near the diagonal and the lines at infinity, and near these the solid
angle of an antisymmetric direction map, so that adding any smooth form with zero pull-backs to
these three gives a direction decomposition. -/
theorem IsStandardAtInfinity.exists_directionForm_decomposition
    (h : IsStandardAtInfinity o e r τ) :
    ∃ (S : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (G : M × M → E₃) (N : Set (M × M)),
      IsSmoothFormOn I₂ (finitePairs e) S ∧ pullback I₂ I₂ Prod.swap S = -S ∧
      IsOpen N ∧ (∀ p, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ N) ∧
      (∀ p ∈ N, p ∈ finitePairs e → extDeriv I₂ S p = 0) ∧
      (∀ p : M × M, G p.swap = -G p) ∧
      ∀ β, IsSmoothForm I₂ β → pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) β = 0 →
        pullback (𝓡 3) I₂ (fun x : M => (x, e 0)) β = 0 →
        pullback (𝓡 3) I₂ (fun x : M => (x, x)) β = 0 →
        IsDirectionDecomposition e r τ (S + β) G β N := by
  classical
  obtain ⟨G, R, hG, hanti, hGB, hdiag, hRo, hDR, hRs, hG0⟩ := h.exists_directionMap
  set D : Set (M × M) := {p | p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0}
  have hDc : IsClosed D := (isClosed_eq continuous_fst continuous_snd).union
    ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const))
  have hDs : ∀ p ∈ D, p.swap ∈ D := by
    rintro p (h' | h' | h') <;> simp [D, h']
  obtain ⟨V, hVo, hDV, hVR⟩ := normal_exists_closure_subset hDc hRo hDR
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I₂ hDc
    (hDV.trans (interior_maximal subset_closure hVo))
  set χ : M × M → ℝ := fun p => f p * f p.swap
  have hχ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ χ :=
    f.contMDiff.mul (f.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst))
  have hχR : tsupport χ ⊆ R := by
    refine (closure_minimal (fun p hp => ?_) isClosed_closure).trans hVR
    by_contra hpV
    exact hp (by simp [χ, hf0 p hpV])
  set S : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
    if p ∈ finitePairs e then χ p • directionAngle I₂ G p else 0 with hS
  set N : Set (M × M) := interior {p | χ p = 1}
  have hdA : IsSmoothFormOn I₂ (finitePairs e ∩ R) (directionAngle I₂ G) :=
    isSmoothFormOn_directionAngle ((isOpen_finitePairs e).inter hRo)
      (fun p hp => hG p hp.1.2.1 hp.1.2.2) fun p hp => hG0 p hp.2 hp.1.1 hp.1.2.1 hp.1.2.2
  have hSeq : ∀ p ∈ finitePairs e, S p = χ p • directionAngle I₂ G p := fun p hp => if_pos hp
  have hSs : IsSmoothFormOn I₂ (finitePairs e) S :=
    (hdA.fun_smul hχ hχR).congr (isOpen_finitePairs e) hSeq
  have hSanti : pullback I₂ I₂ Prod.swap S = -S := by
    funext p
    ext v
    rw [pullback_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
    by_cases hp : p ∈ finitePairs e
    · rw [hSeq _ hp, hSeq _ (swap_mem_finitePairs hp)]
      have hsw : MDifferentiableAt I₂ I₂ (Prod.swap : M × M → M × M) p :=
        mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
      have key : pullback I₂ I₂ Prod.swap (directionAngle I₂ G) p = -directionAngle I₂ G p := by
        rw [pullback_directionAngle_apply
          ((hG p.swap hp.2.2 hp.2.1).mdifferentiableAt (by simp)) hsw,
          show G ∘ Prod.swap = fun q => -G q from funext hanti, directionAngle_neg]
      have key' := congrArg (fun A => A v) key
      simp only [pullback_apply] at key'
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [key', show χ p.swap = χ p by simp [χ, mul_comm]]
      simp
    · have hp' : p.swap ∉ finitePairs e := fun h' => hp (by simpa using swap_mem_finitePairs h')
      simp [hS, if_neg hp, if_neg hp']
  have hDN : ∀ p, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ N := by
    intro p hp
    have h1 : ∀ q ∈ D, ∀ᶠ x in 𝓝 q, f x = 1 := eventually_nhdsSet_iff_forall.1 hf1
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [h1 p hp, (continuous_swap.tendsto p).eventually (h1 _ (hDs p hp))] with x a b
    show f x * f x.swap = 1
    rw [a, b, one_mul]
  have hNR : N ⊆ R := fun p hp => hχR (subset_tsupport _ (by
    rw [mem_support, show χ p = 1 from interior_subset (s := {p | χ p = 1}) hp]
    exact one_ne_zero))
  have hSN : ∀ p ∈ N, p ∈ finitePairs e → S p = directionAngle I₂ G p := fun p hN hp => by
    rw [hSeq p hp, show χ p = 1 from interior_subset (s := {p | χ p = 1}) hN, one_smul]
  refine ⟨S, G, N, hSs, hSanti, isOpen_interior, hDN, fun p hN hp => ?_, hanti,
    fun β hβ hl hr hd => ?_⟩
  · rw [extDeriv_congr_of_eqOn (isOpen_interior.inter (isOpen_finitePairs e))
      (fun q hq => hSN q hq.1 hq.2) (show p ∈ N ∩ finitePairs e from ⟨hN, hp⟩)]
    exact extDeriv_directionAngle ((isOpen_finitePairs e).inter hRo)
      (fun q hq => hG q hq.1.2.1 hq.1.2.2)
      (fun q hq => hG0 q hq.2 hq.1.1 hq.1.2.1 hq.1.2.2) ⟨hp, hNR hN⟩
  exact
    ⟨hSs.add (hβ.isSmoothFormOn _), hG, hGB, fun x => by
      have := hanti (x, x)
      rw [Prod.swap_prod_mk] at this
      exact (smul_eq_zero.1 ((two_smul ℝ (G (x, x))).trans
        (eq_neg_iff_add_eq_zero.1 this))).resolve_left two_ne_zero, hdiag, isOpen_interior, hDN,
      fun p hN hp => by rw [Pi.add_apply, hSN p hN hp], hβ, hl, hr, hd⟩

/-- **The direction form**: antisymmetric, smooth at the pairs of distinct finite points, closed
there near the diagonal and the lines at infinity, and with the boundary values of a propagator
after adding any smooth form with zero pull-backs to these three. -/
theorem IsStandardAtInfinity.exists_directionForm (h : IsStandardAtInfinity o e r τ) :
    ∃ (S : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (N : Set (M × M)),
      IsSmoothFormOn I₂ (finitePairs e) S ∧ pullback I₂ I₂ Prod.swap S = -S ∧
      IsOpen N ∧ (∀ p, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ N) ∧
      (∀ p ∈ N, p ∈ finitePairs e → extDeriv I₂ S p = 0) ∧
      ∀ β, IsSmoothForm I₂ β → pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) β = 0 →
        pullback (𝓡 3) I₂ (fun x : M => (x, e 0)) β = 0 →
        pullback (𝓡 3) I₂ (fun x : M => (x, x)) β = 0 →
        (∀ x₀, HasDiagonalValue (S + β) e τ x₀ ∧ HasFirstInfinityValue (S + β) e r x₀) ∧
        HasInfinityValue (S + β) e r ∧ HasFasterInfinityValue (S + β) e r := by
  obtain ⟨S, G, N, hS, hSa, hN, hDN, hSd, -, hdec⟩ := h.exists_directionForm_decomposition
  exact ⟨S, N, hS, hSa, hN, hDN, hSd, fun β hβ hl hr hd =>
    ⟨fun x₀ => ⟨(hdec β hβ hl hr hd).hasDiagonalValue h x₀,
      (hdec β hβ hl hr hd).hasFirstInfinityValue h x₀⟩,
      (hdec β hβ hl hr hd).hasInfinityValue h, (hdec β hβ hl hr hd).hasFasterInfinityValue h⟩⟩

end Manifold

end
