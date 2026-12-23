import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.SmoothLoop
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# Smooth loops in open subsets of space

Every loop in an open subset of `ℝ³` is homotopic there to a continuously differentiable one.
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A loop in an open subset of space is homotopic in it to a continuously differentiable loop
through the base point. -/
theorem exists_contDiff_loop_of_isOpen {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {x : ↥U} (p : Path x x) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 γ ∧ Function.Periodic γ 1 ∧
      (∀ t, γ t ∈ U) ∧ ∃ q : Path x x,
        (∀ t : unitInterval, (q t : EuclideanSpace ℝ (Fin 3)) = γ t) ∧ p.Homotopic q := by
  set f : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (p.extend (Int.fract t) : ↥U) with hf
  have hfc : Continuous f := ContinuousOn.comp_fract''
    (f := fun t => ((p.extend t : ↥U) : EuclideanSpace ℝ (Fin 3)))
    (continuous_subtype_val.comp p.continuous_extend).continuousOn (by simp)
  have hfp : Function.Periodic f 1 := fun t => by simp only [hf, Int.fract_add_one]
  have hfI : ∀ t : unitInterval, f t = p t := fun t => by
    rcases eq_or_lt_of_le t.2.2 with h | h
    · obtain rfl : t = 1 := Subtype.ext h
      simp [hf]
    · simp only [hf, Int.fract_eq_self.2 ⟨t.2.1, h⟩, p.extend_apply t.2]
  have hsub : f '' Icc 0 1 ⊆ U := by
    rintro _ ⟨t, -, rfl⟩
    exact (p.extend _).2
  obtain ⟨ε, hε, hεU⟩ := (isCompact_Icc.image hfc).exists_thickening_subset_open hU hsub
  obtain ⟨g, hg, hgp, hg0, hgf⟩ := exists_periodic_contDiff_near hfc hfp (half_pos hε)
  have hline : ∀ (u : unitInterval) (t : ℝ), (1 - (u : ℝ)) • f t + (u : ℝ) • g t ∈ U := fun u t => by
    refine hεU (mem_thickening_iff.2 ⟨f t, ⟨Int.fract t, ⟨Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, by simp only [hf, Int.fract_fract]⟩, ?_⟩)
    rw [dist_eq_norm, show (1 - (u : ℝ)) • f t + (u : ℝ) • g t - f t = (u : ℝ) • (g t - f t) by
      module, norm_smul, Real.norm_of_nonneg u.2.1, ← dist_eq_norm]
    calc (u : ℝ) * dist (g t) (f t) ≤ dist (g t) (f t) :=
          mul_le_of_le_one_left dist_nonneg u.2.2
      _ < ε := (hgf t).trans_lt (half_lt_self hε)
  have hgU : ∀ t, g t ∈ U := fun t => by simpa using hline 1 t
  have hg0' : g 0 = x := hg0.trans (by simpa using hfI 0)
  have hg1 : g 1 = x := by simpa [hg0'] using hgp 0
  let q : Path x x :=
    { toFun := fun t => ⟨g t, hgU t⟩
      continuous_toFun := (hg.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext hg0'
      target' := Subtype.ext hg1 }
  refine ⟨g, hg, hgp, hgU, q, fun t => rfl, ⟨?_⟩⟩
  exact
    { toFun := fun z => ⟨(1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • g z.2, hline z.1 z.2⟩
      continuous_toFun := Continuous.subtype_mk (by
        have := hg.continuous
        fun_prop) _
      map_zero_left := fun t => Subtype.ext (by simp [hfI])
      map_one_left := fun t => Subtype.ext (by simp [q])
      prop' := fun u t ht => Subtype.ext <| by
        have h0 : f 0 = x := (hfI 0).trans (congrArg Subtype.val p.source)
        have h1 : f 1 = x := (hfI 1).trans (congrArg Subtype.val p.target)
        rcases ht with rfl | rfl
        · simp [hg0', h0, ← add_smul]
        · simp [hg1, h1, ← add_smul] }

/-- Every class of first homology of an open subset of space is the class of a continuously
differentiable loop. -/
theorem exists_contDiff_homologyClass {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {x : ↥U} (c : AbelianizedFundamentalGroup ↥U x) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 γ ∧ Function.Periodic γ 1 ∧
      (∀ t, γ t ∈ U) ∧ ∃ q : Path x x,
        (∀ t : unitInterval, (q t : EuclideanSpace ℝ (Fin 3)) = γ t) ∧
        abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = c := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul c)
  obtain rfl : abelianizedClass g = c := congrArg Additive.ofMul hg
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = g :=
    Quotient.inductionOn g fun p => ⟨p, rfl⟩
  obtain ⟨γ, hγ, hγp, hγU, q, hq, hpq⟩ := exists_contDiff_loop_of_isOpen hU p
  exact ⟨γ, hγ, hγp, hγU, q, hq,
    congrArg (fun r => abelianizedClass (FundamentalGroup.fromPath r))
      (Path.Homotopic.Quotient.eq.2 hpq).symm⟩

end Canon
