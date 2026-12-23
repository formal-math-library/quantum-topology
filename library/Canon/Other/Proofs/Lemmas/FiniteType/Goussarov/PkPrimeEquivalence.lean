import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeTransitivity
import Canon.Other.Proofs.Lemmas.Manifold.Link.Complement
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Knots

/-!
# C_k-equivalent links are related by lower central series braids

In a connected manifold the relation of Habiro is an equivalence relation: the empty braid fits
into a small ball beside the link. The braid of a tree lies in the lower central series, so this
equivalence contains `C_k`-equivalence.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {o : ManifoldOrientation J M}

namespace BraidWord

omit [T2Space M] in
/-- A positive embedding precomposed with a positive homothety is positive. -/
lemma isPositiveEmbedding_comp_homothety {φ : V → M} (hφ : Skein.IsPositiveEmbedding o φ) (u : V)
    {r : ℝ} (hr : 0 < r) : Skein.IsPositiveEmbedding o fun v => φ (u + r • v) := by
  have hf : ContDiff ℝ ∞ fun v : V => u + r • v := contDiff_const.add (contDiff_id.const_smul r)
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving (hφ.2.1.comp hf.contMDiff)
    (hφ.1.injective.comp ((add_right_injective u).comp (smul_right_injective V hr.ne')))
    (hφ.isOrientationPreserving.comp (g := φ) (f := fun v => u + r • v) (fun x => ?_)
      (hφ.2.1.mdifferentiable (by simp))
      (hf.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)))
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
    (show HasFDerivAt (fun v : V => u + r • v) (r • ContinuousLinearMap.id ℝ V) x from
      ((hasFDerivAt_id x).const_smul r).const_add u).fderiv]
  simp [LinearMap.det_smul, pow_pos hr]

/-- Somewhere a box misses a link. -/
theorem exists_box_disjoint [Nonempty M] (o : ManifoldOrientation J M) (L : ProperLink J M c a)
    (m : ℕ) : ∃ e, Skein.IsPositiveEmbedding o e ∧ Disjoint L.image (e '' box m) := by
  obtain ⟨φ, hφ⟩ := Skein.exists_isPositiveEmbedding o finrank_euclideanSpace_fin
    (Classical.arbitrary M)
  obtain ⟨_, ⟨u, rfl⟩, -, hy⟩ := L.exists_mem_interior_notMem_image finrank_euclideanSpace_fin
    (hφ.1.isOpen_range.mem_nhds (mem_range_self 0))
  have hLc : IsClosed L.image :=
    (isClosed_iUnion_of_finite fun i => (Function.Periodic.compact_of_continuous
      (L.isProperLinkFamily.circle_periodic i) one_ne_zero
      (L.isProperLinkFamily.circle_smooth i).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun i => (isCompact_Icc.image_of_continuousOn
        (L.isProperLinkFamily.arc_smooth i).continuousOn).isClosed)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (hLc.isOpen_compl.preimage hφ.1.continuous) u hy
  obtain ⟨R, hR⟩ := (isCompact_box m).isBounded.exists_norm_le
  have hR1 : 0 < |R| + 1 := by positivity
  refine ⟨fun v => φ (u + (δ / (|R| + 1)) • v), isPositiveEmbedding_comp_homothety hφ u
    (div_pos hδ hR1), disjoint_left.2 ?_⟩
  rintro x hx ⟨v, hv, rfl⟩
  refine hball ?_ hx
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hδ hR1), div_mul_eq_mul_div, div_lt_iff₀ hR1]
  exact mul_lt_mul_of_pos_left (lt_of_le_of_lt ((hR v hv).trans (le_abs_self R)) (lt_add_one _)) hδ

end BraidWord

namespace ProperLink

open BraidWord

variable {k : ℕ} {L L' : ProperLink J M c a}

/-- Isotopic links are related by the empty braid. -/
theorem IsIsotopic.isPkPrimeEquivalent [Nonempty M] (o : ManifoldOrientation J M)
    (h : L.IsIsotopic L') : L.IsPkPrimeEquivalent o k L' := by
  obtain ⟨e, he, hdis⟩ := exists_box_disjoint o L 0
  refine ⟨L, L, .refl _, h, 0, [], by simp [BraidGroup.ofWord],
    by simp [BraidGroup.ofWord]; exact one_mem _, e, he, ?_, ?_, ?_⟩
  · rw [hdis.inter_eq]; simp [geometricBraid]
  · rw [hdis.inter_eq]; simp [geometricBraid]
  · exact agreeOutside_of_eq ((isCompact_box 0).image he.1.continuous).isClosed
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ => ⟨rfl, rfl⟩

/-- In a connected manifold `P'_k`-equivalence is an equivalence relation. -/
theorem isPkPrimeEquivalent_equivalence [ConnectedSpace M] (o : ManifoldOrientation J M) (k : ℕ) :
    Equivalence (IsPkPrimeEquivalent (c := c) (a := a) o k) :=
  ⟨fun L => IsIsotopic.isPkPrimeEquivalent o (.refl L), fun h => h.symm, fun h h' => h.trans h'⟩

/-- In a connected manifold `C_k`-equivalent links are `P'_k`-equivalent. -/
theorem IsCkEquivalent.isPkPrimeEquivalent [ConnectedSpace M] (h : L.IsCkEquivalent o k L') :
    L.IsPkPrimeEquivalent o k L' := by
  refine ((isPkPrimeEquivalent_equivalence o k).eqvGen_iff).1 (Relation.EqvGen.mono ?_ _ _ h)
  rintro g g' (⟨f, f', h₁, h₂, w, hT, hr | hr⟩ | hiso)
  · exact IsPkPrimeEquivalent.symm ⟨f', f, .symm _ _ h₂, .symm _ _ h₁, _, w,
      MonoidHom.mem_ker.2 hT.isPure, hT.mem_lowerCentralSeries, hr⟩
  · exact ⟨f, f', h₁, h₂, _, w, MonoidHom.mem_ker.2 hT.isPure, hT.mem_lowerCentralSeries, hr⟩
  · exact hiso.isPkPrimeEquivalent o

end ProperLink

end Canon
