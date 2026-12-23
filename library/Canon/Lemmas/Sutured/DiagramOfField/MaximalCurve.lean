/-
Maximal integral curves of a gradient-like field.
-/
import Canon.Lemmas.Manifold.CurveReach
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.HeightAlongCurves

/-!
# Maximal integral curves of gradient-like fields

The integral curve of a gradient-like field through an interior point is either defined for all
positive times, and then tends to a zero higher up, or reaches `R₊` in finite time.  Likewise
backwards with `R₋`.

## Main results

* `Sutured.exists_endless_or_mem_boundary`: the alternative for a field with an increasing height.
* `Sutured.IsGradientLike.exists_forward`, `Sutured.IsGradientLike.exists_backward`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- The curve through an interior point of a field along whose curves a height increases is
endless, tending to a zero higher up, or ends on the boundary at height one. -/
theorem exists_endless_or_mem_boundary {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
    (hu : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    (hg : Continuous g) (hfin : {q | u q = 0}.Finite)
    (hlt : ∀ (c : ℝ → M) (a b : ℝ), a < b → IsMIntegralCurveOn c u (Icc a b) → u (c a) ≠ 0 →
      g (c a) < g (c b))
    (hint : ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → IsMIntegralCurveOn c u (Icc a b) → |g (c a)| < 1 →
      |g (c b)| < 1 → (c a ∈ (𝓡∂ 3).interior M ↔ c b ∈ (𝓡∂ 3).interior M))
    (hbd : ∀ q, |g q| ≤ 1) {q : M} (hq : q ∈ (𝓡∂ 3).interior M) (hgq : |g q| < 1)
    (h0 : u q ≠ 0) :
    (∃ (c : ℝ → M) (p : M), IsMIntegralCurveOn c u (Ici 0) ∧ c 0 = q ∧ u p = 0 ∧ g q < g p ∧
        Tendsto c atTop (𝓝 p)) ∨
      ∃ (c : ℝ → M) (T : ℝ), 0 < T ∧ IsMIntegralCurveOn c u (Icc 0 T) ∧ c 0 = q ∧
        c T ∈ (𝓡∂ 3).boundary M ∧ g (c T) = 1 := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hext : ∀ y ∈ (𝓡∂ 3).interior M, ∃ ε > (0 : ℝ), ∃ z, CurveReaches u y ε z := fun y hy => by
    obtain ⟨c, hc0, hc⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (0 : ℝ)
      ((hu.of_le (m := 1) (by simp)).contMDiffAt (x := y)) hy
    obtain ⟨ε, hε, hεc⟩ := isMIntegralCurveAt_iff'.1 hc
    refine ⟨ε / 2, half_pos hε, c (ε / 2), c, hεc.mono fun r hr => ?_, hc0, rfl⟩
    rw [uIcc_of_le (half_pos hε).le] at hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  set S : Set ℝ := {T | 0 ≤ T ∧ ∃ y, CurveReaches u q T y}
  obtain ⟨ε, hε, hεS⟩ := hext q hq
  have hεmem : ε ∈ S := ⟨hε.le, hεS⟩
  by_cases hS : BddAbove S
  · obtain ⟨T, -, hT, hTS⟩ := exists_seq_tendsto_sSup ⟨ε, hεmem⟩ hS
    choose y hy using fun n => (hTS n).2
    obtain ⟨z, hz, -⟩ := exists_curveReaches_of_tendsto hu (qs := fun _ => q) (ys := y) (ts := T)
      (.of_forall hy) (tendsto_const_nhds (f := (atTop : Filter ℕ))) hT
    set τ := sSup S
    have hτ : 0 < τ := hε.trans_le (le_csSup hS hεmem)
    have hzb : z ∈ (𝓡∂ 3).boundary M := by
      rw [← ModelWithCorners.compl_interior, mem_compl_iff]
      intro hzi
      obtain ⟨δ, hδ, z', hz'⟩ := hext z hzi
      have : τ + δ ≤ τ := le_csSup hS ⟨by linarith, z', hz.trans hu hz'⟩
      linarith
    obtain ⟨c, hc, hc0, rfl⟩ := hz
    rw [uIcc_of_le hτ.le] at hc
    refine Or.inr ⟨c, τ, hτ, hc, hc0, hzb, ?_⟩
    have hlt' : g q < g (c τ) := hc0 ▸ hlt c 0 τ hτ hc (hc0.symm ▸ h0)
    have habs : ¬|g (c τ)| < 1 := fun h => by
      have := (hint c 0 τ hτ.le hc (hc0.symm ▸ hgq) h).1 (hc0.symm ▸ hq)
      rw [← ModelWithCorners.compl_boundary] at this
      exact this hzb
    rcases abs_cases (g (c τ)) with ⟨e, _⟩ | ⟨e, _⟩
    · exact le_antisymm ((le_abs_self _).trans (hbd _)) (by linarith)
    · linarith [(abs_lt.1 hgq).1]
  · rw [not_bddAbove_iff] at hS
    choose T hTS hT using fun n : ℕ => hS n
    choose y hy using fun n => (hTS n).2
    obtain ⟨C, hC, hC0, -⟩ := exists_endless_of_tendsto hu (qs := fun _ => q) (ys := y) (ts := T)
      (.of_forall hy) (tendsto_const_nhds (f := (atTop : Filter ℕ)))
      (tendsto_atTop_mono (fun n => (hT n).le) tendsto_natCast_atTop_atTop)
    obtain ⟨p, hp, hgp, hlim⟩ :=
      exists_tendsto_zero_of_strict hu hg hfin hlt hC (hC0.symm ▸ h0)
    exact Or.inl ⟨C, p, hC, hC0, hp, hC0 ▸ hgp, hlim⟩

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {d : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {a b : Fin d → M}

/-- A boundary point at an extreme height of a gradient-like field is in `R₊` or in `R₋`. -/
theorem IsGradientLike.mem_rPlus_or_rMinus (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) (hf : |f q| = 1) : q ∈ γ.rPlus ∪ γ.rMinus := by
  rw [γ.boundary_eq, hT, union_empty] at hq
  refine hq.resolve_right fun h => ?_
  obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
  have hw : w (γ.collar i (z, t)) ≠ 0 := fun h0 => (hgl.abs_lt_one_of_zero h0).ne hf
  have hedge : γ.collar i (z, t) ∉ γ.edges := by
    rintro ⟨j, x, hx | hx⟩
    · exact not_le.2 ht.1
        ((γ.mem_rMinus_iff i (z, t)).1 (hx ▸ (γ.mem_rMinus_iff j (x, -1)).2 le_rfl))
    · exact not_le.2 ht.2
        ((γ.mem_rPlus_iff i (z, t)).1 (hx ▸ (γ.mem_rPlus_iff j (x, 1)).2 le_rfl))
  obtain ⟨κ, hκ, hκv⟩ := (hgl.2.2.2.2.2.2.2.2 _).2.2 i z t (Ioo_subset_Icc_self ht) rfl
  set c : ℝ → M := fun s => γ.collar i (z, s)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t :=
    (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
      (by simp)
  have hfd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) :=
    (hgl.2.1 _).mdifferentiableAt (by simp)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t)
  let e : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c t (1 : ℝ)
  have hext : IsLocalExtr (fun s => f (c s)) t := by
    have hb := hgl.2.2.2.2.2.2.1.1
    rcases (abs_eq one_pos.le).1 hf with e | e
    · exact Or.inr (.of_forall fun s => (hb (c s)).2.trans e.ge)
    · exact Or.inl (.of_forall fun s => e.le.trans (hb (c s)).1)
  have h0 : L e = 0 := by
    refine hext.hasDerivAt_eq_zero (Manifold.hasDerivAt_comp_of_hasMFDerivAt hfd
      (v := (show TangentSpace (𝓡∂ 3) (c t) from e)) (hc.hasMFDerivAt.congr_mfderiv ?_))
    exact ContinuousLinearMap.ext_ring (one_smul ℝ _).symm
  have hpos : 0 < L (κ • e) := by
    have := hgl.2.2.2.2.2.2.2.1 _ hedge hw
    exact this.trans_eq (congrArg L hκv)
  rw [map_smul, h0, smul_zero] at hpos
  exact lt_irrefl _ hpos

/-- **Forwards.**  The curve through an interior point that is not a zero tends to a zero higher up
or reaches `R₊`. -/
theorem IsGradientLike.exists_forward (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅) {q : M}
    (hq : q ∈ (𝓡∂ 3).interior M) (h0 : w q ≠ 0) :
    (∃ (c : ℝ → M) (p : M), IsMIntegralCurveOn c w (Ici 0) ∧ c 0 = q ∧ w p = 0 ∧ f q < f p ∧
        Tendsto c atTop (𝓝 p)) ∨
      ∃ (c : ℝ → M) (T : ℝ), 0 < T ∧ IsMIntegralCurveOn c w (Icc 0 T) ∧ c 0 = q ∧
        c T ∈ γ.rPlus ∧ f (c T) = 1 := by
  have hb := hgl.2.2.2.2.2.2.1.1
  refine (exists_endless_or_mem_boundary hgl.1 hgl.2.1.continuous hgl.finite_zeros
    (fun _ _ _ => hgl.height_lt hT) (fun _ _ _ => hgl.mem_interior_iff_of_abs_lt hT)
    (fun x => abs_le.2 (hb x)) hq
    (hgl.abs_lt_one_of_interior (fun _ => hgl.abs_lt_one_of_zero) hq) h0).imp_right ?_
  rintro ⟨c, T, h1, h2, h3, h4, h5⟩
  refine ⟨c, T, h1, h2, h3, (hgl.mem_rPlus_or_rMinus hT h4 (by rw [h5, abs_one])).resolve_right
    fun h => ?_, h5⟩
  rw [hgl.2.2.2.2.2.2.1.2.1 _ h] at h5
  norm_num at h5

/-- **Backwards.**  The curve through an interior point that is not a zero comes from a zero lower
down or from `R₋`. -/
theorem IsGradientLike.exists_backward (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅) {q : M}
    (hq : q ∈ (𝓡∂ 3).interior M) (h0 : w q ≠ 0) :
    (∃ (c : ℝ → M) (p : M), IsMIntegralCurveOn c w (Iic 0) ∧ c 0 = q ∧ w p = 0 ∧ f p < f q ∧
        Tendsto c atBot (𝓝 p)) ∨
      ∃ (c : ℝ → M) (T : ℝ), T < 0 ∧ IsMIntegralCurveOn c w (Icc T 0) ∧ c 0 = q ∧
        c T ∈ γ.rMinus ∧ f (c T) = -1 := by
  have hb := hgl.2.2.2.2.2.2.1.1
  have hrev : ∀ {c : ℝ → M} {s : Set ℝ}, IsMIntegralCurveOn c (fun x => -w x) s →
      IsMIntegralCurveOn (c ∘ fun u => u * (-1)) w {t | t * (-1) ∈ s} := fun hc => by
    simpa [Pi.smul_def, Pi.neg_def] using hc.comp_mul (-1)
  rcases exists_endless_or_mem_boundary
    (u := fun x => -w x) (g := fun x => -f x)
    (by simpa using hgl.1.const_smul_section (a := (-1 : ℝ))) hgl.2.1.continuous.neg
    (by simpa using hgl.finite_zeros) (fun _ _ _ => hgl.height_lt_neg hT)
    (fun c r r' h hc hr hr' => by
      have hc' : IsMIntegralCurveOn (c ∘ fun u => u * (-1)) w (Icc (-r') (-r)) :=
        (hrev hc).mono fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simpa using (hgl.mem_interior_iff_of_abs_lt hT (neg_le_neg h) hc' (by simpa using hr')
        (by simpa using hr)).symm)
    (fun x => by rw [abs_neg]; exact abs_le.2 (hb x)) hq
    (by rw [abs_neg]; exact hgl.abs_lt_one_of_interior (fun _ => hgl.abs_lt_one_of_zero) hq)
    (neg_ne_zero.2 h0) with
    ⟨c, p, hc, hc0, hp, hfp, hlim⟩ | ⟨c, T, hT0, hc, hc0, hcT, hfT⟩
  · refine Or.inl ⟨c ∘ fun u => u * (-1), p, (hrev hc).mono fun u (hu : u ≤ 0) => ?_, by simp [hc0],
      neg_eq_zero.1 hp, neg_lt_neg_iff.1 hfp, ?_⟩
    · show 0 ≤ u * (-1)
      linarith
    · simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop
  · have hf1 : f (c T) = -1 := by linarith
    refine Or.inr ⟨c ∘ fun u => u * (-1), -T, by linarith, (hrev hc).mono fun u hu => ?_,
      by simp [hc0], ?_, by simpa using hf1⟩
    · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · refine (hgl.mem_rPlus_or_rMinus hT (by simpa using hcT) (by simp [hf1])).resolve_left
        fun h => ?_
      have := hgl.2.2.2.2.2.2.1.2.2.1 _ h
      simp only [Function.comp_apply, mul_neg, mul_one, neg_neg] at this
      linarith

end Sutured
