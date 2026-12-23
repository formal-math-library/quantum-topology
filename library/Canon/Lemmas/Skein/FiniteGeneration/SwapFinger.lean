/-
The fingered curves of the strip swap span the same skein classes as the curve.
-/
import Canon.Lemmas.Skein.FiniteGeneration.SwapPieces
import Canon.Lemmas.Skein.Fibred.CoreFamily
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.Fibred.Vertical

/-!
# The fingered curves and the curve of the strip swap

In the setting of the strip swap (`Skein.StripSwap.Setup`) the fingered curve at the time `1` is
the curve `K` with new heights: its four arcs are the two arcs into which the strands cut `K`
and the two strands.  So its shadow is the shadow of `K`, run through from the end of the first
strand, and the framed links with these two cores span the same submodule of the skein module:
the shadow of `K` is regular and has no crossings, and curves with the same embedded shadow
differ by moves along the fibres.  The fingered curves form a smooth family of core curves, so
the fingered curve at the time `0`, in which the strands are replaced by the arcs of the
smoothing of the crossing of the two connectors, spans the same submodule as well.

## Main results

* `Skein.Fibred.pieceCurve_eq_of_periodic`: a closed curve glued from consecutive arcs of a
  curve of period `1`, of total length `1`, is this curve.
* `Skein.StripSwap.Setup.fst_fingered_one`: the shadow of the fingered curve at the time `1`.
* `Skein.StripSwap.Setup.coreSpan_eq_coreSpan_fingered_one`,
  `Skein.StripSwap.Setup.coreSpan_eq_coreSpan_fingered_zero`: the curve `K` and the fingered
  curves at the times `1` and `0` have the same span of framed links.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

/-- **Gluing consecutive arcs of a closed curve.**  Let `g` be a curve of period `1` and let the
arcs `c p` of a cycle, of total length `1`, be the consecutive arcs of `g`: the `k`-th arc of the
cycle is `g` from the sum of the lengths of the arcs before it.  Then the curve glued from the
arcs is `g`. -/
theorem pieceCurve_eq_of_periodic {V P : Type*} [Fintype P] {c : P → ℝ → V} {ℓ : P → ℝ}
    (ν : Equiv.Perm P) (p₀ : P) (hℓ : ∀ p, 0 < ℓ p) {g : ℝ → V} (hg : ∀ s, g (s + 1) = g s)
    (hΛ : PieceGluing.offset ℓ ν p₀ (minimalPeriod ν p₀) = 1)
    (h : ∀ k < minimalPeriod ν p₀, ∀ y, 0 ≤ y → y < ℓ (ν^[k] p₀) →
      c (ν^[k] p₀) y = g (PieceGluing.offset ℓ ν p₀ k + y)) (s : ℝ) :
    pieceCurve c ℓ ν p₀ s = g s := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_length hℓ p₀
  obtain ⟨k, hk, y, hy0, hy, hky, hval⟩ :=
    PieceGluing.bandMap_eq_piece (R := fun p (q : ℝ × ℝ) => c p q.1) ν hm0 hm p₀
      (PieceGluing.minimalPeriod_pos ν p₀) s 0
  have hper : Function.Periodic g 1 := hg
  rw [pieceCurve, hval]
  show c (ν^[k] p₀) y = g s
  rw [h k hk y hy0 hy, ← hky, hΛ, one_mul]
  have h1 := hper.sub_int_mul_eq (x := s) ⌊s⌋
  rwa [mul_one] at h1

end Skein.Fibred

namespace Skein.StripSwap

open Skein.Fibred

/-- The four arcs of the fingered curve form one cycle of length four. -/
theorem minimalPeriod_finRotate_four : minimalPeriod (finRotate 4) (0 : Fin 4) = 4 := by
  have h4 : IsPeriodicPt (finRotate 4) 4 (0 : Fin 4) := by decide
  have hpos := h4.minimalPeriod_pos (by norm_num)
  have hle := Nat.le_of_dvd (by norm_num) h4.minimalPeriod_dvd
  have hmp := isPeriodicPt_minimalPeriod (finRotate 4) (0 : Fin 4)
  generalize minimalPeriod (finRotate 4) (0 : Fin 4) = n at *
  interval_cases n
  · exact absurd hmp (by decide)
  · exact absurd hmp (by decide)
  · exact absurd hmp (by decide)
  · rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

namespace Setup

variable (hS : Setup o K e P h sa sb)

include hS

/-- The curve `K`, run through from another parameter, is a core system. -/
theorem isCoreSystem_shift (a : ℝ) :
    IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun (_ : Fin 1) (s : ℝ) => K (a + s)) := by
  have haff : ∀ s : ℝ, HasDerivAt (fun x : ℝ => a + x) 1 s := fun s => by
    simpa using (hasDerivAt_id s).const_add a
  refine ⟨fun _ => (hS.core.1 0).comp (contDiff_const.add contDiff_id).contMDiff,
    fun _ s => ?_, fun _ s => ?_, fun _ _ s s' hss => ⟨Subsingleton.elim _ _, ?_⟩,
    fun _ s => hS.core.2.2.2.2 0 (a + s)⟩
  · show K (a + (s + 1)) = K (a + s)
    rw [← add_assoc]
    exact hS.core.2.1 0 (a + s)
  · have h3 : mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (K ∘ fun x : ℝ => a + x) s =
        (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) K (a + s)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => a + x) s) :=
      mfderiv_comp s ((hS.core.1 0).mdifferentiableAt (by simp))
        (haff s).differentiableAt.mdifferentiableAt
    show Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (K ∘ fun x : ℝ => a + x) s)
    rw [h3]
    refine (hS.core.2.2.1 0 (a + s)).comp ?_
    rw [mfderiv_eq_fderiv, (haff s).hasFDerivAt.fderiv]
    have hinj1 : Injective (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) := by
      intro x y hxy
      simpa using hxy
    exact hinj1
  · obtain ⟨k, hk⟩ := (hS.core.2.2.2.1 0 0 (a + s) (a + s') hss).2
    exact ⟨k, by linarith⟩

/-- The shadow of the curve `K`, run through from another parameter, is regular. -/
theorem isRegularOver_shift (a : ℝ) :
    IsRegularOver o Prod.fst (fun (_ : Fin 1) (s : ℝ) => K (a + s)) univ := by
  refine ⟨fun e₀ ψ₀ h₀ _ s _ hsrc => ?_, fun e₀ ψ₀ h₀ _ _ s s' _ _ hss hne => ?_,
    fun _ _ _ s s' s'' _ hss _ => Or.inl ⟨Subsingleton.elim _ _, ?_⟩⟩
  · have h1 := hS.regular.1 e₀ ψ₀ h₀ 0 (a + s) (mem_univ _) hsrc
    show deriv (fun s => e₀ (K (a + s)).1) s ≠ 0
    rw [deriv_comp_const_add (fun u => e₀ (K u).1) a s]
    exact h1
  · obtain ⟨k, hk⟩ := hS.eq_add_intCast hss
    exact absurd ⟨Subsingleton.elim _ _, k, by linarith⟩ hne
  · obtain ⟨k, hk⟩ := hS.eq_add_intCast hss
    exact ⟨k, by linarith⟩

/-- The shadow of the curve `K`, run through from another parameter, has no crossings. -/
theorem crossingSet_shift (a : ℝ) :
    crossingSet Prod.fst (fun (_ : Fin 1) (s : ℝ) => K (a + s)) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro y ⟨_, _, s, s', h1, h2, hne⟩
  obtain ⟨k, hk⟩ :=
    hS.eq_add_intCast (show (K (a + s)).1 = (K (a + s')).1 from h1.trans h2.symm)
  exact hne ⟨Subsingleton.elim _ _, k, by linarith⟩

/-- **The shadow of the fingered curve at the time `1`** is the shadow of the curve `K`, run
through from the end of the first strand. -/
theorem fst_fingered_one (s : ℝ) :
    (fingered K e P sa sb 1 s).1 = (K (sa + P.d + s)).1 := by
  have hd := P.d_pos
  have hper : ∀ σ, (K (σ + 1)).1 = (K σ).1 := fun σ => congrArg Prod.fst (hS.core.2.1 0 σ)
  show pieceCurve (fun p x => (fingerPiece K e P sa sb 1 p x).1) (fingerLength P sa sb)
    (finRotate 4) 0 s = (fun s => (K (sa + P.d + s)).1) s
  refine pieceCurve_eq_of_periodic (c := fun p x => (fingerPiece K e P sa sb 1 p x).1)
    (g := fun s => (K (sa + P.d + s)).1) (finRotate 4) 0 hS.fingerLength_pos (fun σ => ?_) ?_ ?_ s
  · show (K (sa + P.d + (σ + 1))).1 = (K (sa + P.d + σ)).1
    rw [← add_assoc]
    exact hper _
  · rw [minimalPeriod_finRotate_four]
    simp [PieceGluing.offset, Finset.sum_range_succ, fingerLength]
    ring
  · rw [minimalPeriod_finRotate_four]
    intro k hk y hy0 hy
    interval_cases k
    · show (arc K (sa + P.d) 2 y).1 = (K (sa + P.d + (PieceGluing.offset _ _ _ 0 + y))).1
      rw [PieceGluing.offset_zero, zero_add]
      rfl
    · have hy' : y < 2 * P.d := hy
      show (chartArc e P.d (fun t => 1 - (1 - 1) * (1 - P.κ (-P.w t))) (fun t => -P.hA t) y).1 =
        (K (sa + P.d + (PieceGluing.offset (fingerLength P sa sb) (finRotate 4) 0 1 + y))).1
      have hoff : PieceGluing.offset (fingerLength P sa sb) (finRotate 4) 0 1 =
          sb - sa - 2 * P.d := by
        simp [PieceGluing.offset, fingerLength]
      rw [chartArc_fst, hoff, sub_self, zero_mul, sub_zero,
        ← hS.strand_b (y - P.d) (abs_lt.2 ⟨by linarith, by linarith⟩)]
      congr 2
      ring
    · show (arc K (sb + P.d) (-2) y).1 =
        (K (sa + P.d + (PieceGluing.offset (fingerLength P sa sb) (finRotate 4) 0 2 + y))).1
      have hoff : PieceGluing.offset (fingerLength P sa sb) (finRotate 4) 0 2 = sb - sa := by
        simp [PieceGluing.offset, Finset.sum_range_succ, fingerLength]
      rw [hoff]
      show (K (sb + P.d + y)).1 = _
      congr 2
      ring
    · have hy' : y < 2 * P.d := hy
      show (chartArc e P.d (fun t => (1 - 1) * P.κ (P.w t)) P.hA y).1 =
        (K (sa + P.d + (PieceGluing.offset (fingerLength P sa sb) (finRotate 4) 0 3 + y))).1
      have hoff : PieceGluing.offset (fingerLength P sa sb) (finRotate 4) 0 3 =
          1 - 2 * P.d := by
        simp [PieceGluing.offset, Finset.sum_range_succ, fingerLength]
        ring
      rw [chartArc_fst, hoff, sub_self, zero_mul,
        ← hS.strand_a (y - P.d) (abs_lt.2 ⟨by linarith, by linarith⟩), ← hper (sa + (y - P.d))]
      congr 2
      ring

/-- **The fingered curve at the time `1` spans the same framed links as the curve.**  The
fingered curve at the time `1` is the curve `K` with other heights, so the framed links with
these two cores span the same submodule of the skein module. -/
theorem coreSpan_eq_coreSpan_fingered_one [T2Space F] (R : Type*) [CommRing R] (A : Rˣ) :
    coreSpan o R A (fun _ : Fin 1 => K) =
      coreSpan o R A (fun _ : Fin 1 => fingered K e P sa sb 1) := by
  have hshift := hS.isCoreSystem_shift (sa + P.d)
  have hrange : (⋃ _ : Fin 1, range K) = ⋃ _ : Fin 1, range fun s : ℝ => K (sa + P.d + s) := by
    refine iUnion_congr fun _ => ?_
    exact ((add_left_surjective (sa + P.d)).range_comp K).symm
  have hone := hS.isCoreFamily_fingered.2 1 ⟨zero_le_one, le_rfl⟩
  exact (coreSpan_eq_of_iUnion_range_eq o R A hS.core hshift hrange).trans
    (coreSpan_eq_of_proj_eq hS.fibred R A hshift (hS.isRegularOver_shift (sa + P.d))
      (hS.crossingSet_shift (sa + P.d)) hone.1 hone.2.1 hone.2.2.2.2
      fun _ s => hS.fst_fingered_one s)

/-- **The fingered curve at the time `0` spans the same framed links as the curve.**  The
fingered curves form a smooth family of core curves, which ends at the curve `K` with other
heights; so the framed links whose core is the fingered curve at the time `0`, in which the two
strands are replaced by the arcs of the smoothing of the crossing of the connectors, span the
same submodule of the skein module as those with the core `K`. -/
theorem coreSpan_eq_coreSpan_fingered_zero [T2Space F] (R : Type*) [CommRing R] (A : Rˣ) :
    coreSpan o R A (fun _ : Fin 1 => K) =
      coreSpan o R A (fun _ : Fin 1 => fingered K e P sa sb 0) :=
  (hS.coreSpan_eq_coreSpan_fingered_one R A).trans
    (coreSpan_eq_of_isCoreFamily o R A hS.isCoreFamily_fingered).symm

end Setup

end Skein.StripSwap
