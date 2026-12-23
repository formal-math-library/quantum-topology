import Canon.Lemmas.Checks.TangleBoxIsotopy
import Canon.Lemmas.Links3.Proofs.Tangle.SlabIsotopy
import Canon.Lemmas.Tangle.CircleShift
import Canon.Lemmas.Tangle.FramedStraighten
import Canon.Lemmas.Tangle.PresentsEven
import Canon.Lemmas.Tangle.ProductFreeIsotopy
import Canon.Lemmas.Tangle.TensorIsotopy
import Canon.Lemmas.Tangle.TransversalSingle

/-!
# Isotopy classes of tangles in the slab

Every oriented tangle in a box is isotopic to one that comes from a tangle in the slab, so the
isotopy classes of the tangles `Canon.Tangle n m` are those of the official tangles
`Published3.OrientedTangle n m`.

## Main results

* `Published3.Links.Slab.exists_isotopic_toOriented`: every official class contains a tangle that
  comes from the slab.
* `Published3.Links.Slab.isotopySetoid_eq_comap`: isotopy is the same relation.
* `Published3.Links.Slab.classMap_bijective`: the isotopy classes agree.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Published3.Links.Slab

variable {n m : ℕ}

/-- An arc that stays in an open set `U` for the parameters in `[0, 1]` can be changed outside
`[0, 1]`, by a smooth increasing change of parameter, so that it stays in `U`. -/
theorem exists_param_mem {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ) {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (h : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, 0 < deriv ρ t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ρ t = t) ∧
      ∀ t, γ (ρ t) ∈ U := by
  obtain ⟨ε₀, hε₀, h₀⟩ := Metric.isOpen_iff.1 (hU.preimage hγ) 0 (h 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 (hU.preimage hγ) 1 (h 1 ⟨zero_le_one, le_rfl⟩)
  obtain ⟨ρ, hρ, hd, he, hr⟩ := exists_compression (a := -ε₀) (a' := 0) (b' := 1) (b := 1 + ε₁)
    (by linarith) zero_le_one (by linarith)
  refine ⟨ρ, hρ, hd, he, fun t => ?_⟩
  obtain ⟨hl, hu⟩ : ρ t ∈ Ioo (-ε₀) (1 + ε₁) := hr ▸ mem_range_self t
  rcases le_total (ρ t) 0 with h' | h'
  · exact h₀ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos h']; linarith)
  · rcases le_total (ρ t) 1 with h'' | h''
    · exact h _ ⟨h', h''⟩
    · exact h₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h'')]; linarith)

/-- A smooth curve in the compressed space comes from a smooth curve in space. -/
theorem contDiff_chartInv_comp {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ t, γ t ∈ region n m) : ContDiff ℝ ∞ fun t => chartInv n m (γ t) :=
  contDiff_iff_contDiffAt.2 fun t => (contDiffAt_chartInv (h t)).comp t hγ.contDiffAt

/-- A regular curve in the compressed space comes from a regular curve in space. -/
theorem deriv_chartInv_comp_ne_zero {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ t, γ t ∈ region n m) {t : ℝ} (h0 : deriv γ t ≠ 0) :
    deriv (fun t => chartInv n m (γ t)) t ≠ 0 := by
  intro e
  have h1 := ((contDiff_chartInv_comp hγ h).differentiable (by simp) t).hasDerivAt
  have h2 := ((contDiff_chart (n := n) (m := m)).differentiable (by simp)
    _).hasFDerivAt.comp_hasDerivAt t h1
  rw [show (chart n m ∘ fun t => chartInv n m (γ t)) = γ from
    funext fun s => chart_chartInv (h s), e, map_zero] at h2
  exact h0 h2.deriv

/-- A tangle in the box of the right size, with the standard end points and vertical near them, is
the compression of a tangle in the slab. -/
theorem exists_toOriented_of_hasVerticalEnds {a c : ℕ} {S : TangleB a c}
    (hw : S.width = max (n : ℝ) m + 1) (hh : S.height = 1) (hv : S.HasVerticalEnds)
    (hr : range S.endPoint = (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 n ∪
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 m) :
    ∃ (T : Canon.Tangle n m) (S' : TangleB a c), (toOriented T).toSigma = ⟨a, c, S'⟩ ∧
      S.IsReparam S' := by
  have hend : TangleB.endLines S.width S.height ⊆ region n m := fun q hq => by
    obtain ⟨h1, h2, h3, -⟩ := hq
    exact ⟨⟨h1, hw ▸ h2⟩, by rw [h3]; norm_num⟩
  have hbox : TangleB.openBox S.width S.height ⊆ region n m := fun q hq =>
    ⟨⟨hq.1, hw ▸ hq.2.1⟩, hq.2.2.1, hq.2.2.2.1⟩
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S.arc i t ∈ region n m := fun i t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hend (S.arc_zero_mem i)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact hend (S.arc_one_mem i)
    · exact hbox (S.arc_mem_openBox i t ⟨h0, h1⟩)
  choose ρ hρ hρd hρe hρU using fun i =>
    exists_param_mem (S.arc_contDiff i).continuous isOpen_region (hmem i)
  have hcU : ∀ j t, S.circle j t ∈ region n m := fun j t => hbox (S.circle_mem_openBox j t)
  have hρc : ∀ i, ContDiff ℝ ∞ fun t => S.arc i (ρ i t) := fun i => (S.arc_contDiff i).comp (hρ i)
  have hγ : ∀ i t, chart n m (chartInv n m (S.arc i (ρ i t))) = S.arc i (ρ i t) := fun i t =>
    chart_chartInv (hρU i t)
  have hδ : ∀ j t, chart n m (chartInv n m (S.circle j t)) = S.circle j t := fun j t =>
    chart_chartInv (hcU j t)
  -- the end points
  have hb : Injective fun k : Fin n ⊕ Fin m => chart n m (Canon.tangleBoundaryPoint k) := by
    intro k l h
    simp only [chart_tangleBoundaryPoint] at h
    rcases k with k | k <;> rcases l with l | l <;> simp at h ⊢ <;> exact Fin.ext h
  let E : Fin a × Bool ≃ Fin n ⊕ Fin m := (Equiv.ofInjective _ S.endPoint_injective).trans
    ((Equiv.setCongr (hr.trans range_chart_tangleBoundaryPoint.symm)).trans
      (Equiv.ofInjective _ hb).symm)
  have hE : ∀ e, chart n m (Canon.tangleBoundaryPoint (E e)) = S.endPoint e := fun e =>
    congrArg Subtype.val ((Equiv.ofInjective _ hb).apply_symm_apply _)
  let T : Canon.Tangle n m :=
    { numArcs := a
      numCircles := c
      arc := fun i t => chartInv n m (S.arc i (ρ i t))
      circle := fun j t => chartInv n m (S.circle j t)
      contDiff_arc := fun i => contDiff_chartInv_comp (hρc i) (hρU i)
      contDiff_circle := fun j => contDiff_chartInv_comp (S.circle_contDiff j) (hcU j)
      periodic_circle := fun j t => congrArg (chartInv n m) (S.circle_periodic j t)
      deriv_arc_ne_zero := fun i t ht => deriv_chartInv_comp_ne_zero (hρc i) (hρU i) (by
        have h1 := ((S.arc_contDiff i).differentiable (by simp) (ρ i t)).hasDerivAt.scomp t
          ((hρ i).differentiable (by simp) t).hasDerivAt
        rw [hρe i t ht] at h1
        rw [show deriv (fun t => S.arc i (ρ i t)) t = _ from h1.deriv]
        exact smul_ne_zero (hρd i t).ne' (S.arc_deriv_ne_zero i t ht))
      deriv_circle_ne_zero := fun j t =>
        deriv_chartInv_comp_ne_zero (S.circle_contDiff j) (hcU j) (S.circle_deriv_ne_zero j t)
      injOn := by
        rintro ⟨i | j, t⟩ ht ⟨i' | j', t'⟩ ht' e
        · have h1 := congrArg (chart n m) e
          simp only [Sum.elim_inl, hγ] at h1
          rw [hρe i t ht, hρe i' t' ht'] at h1
          obtain ⟨rfl, rfl⟩ := S.arc_injective i i' t ht t' ht' h1
          rfl
        · have h1 := congrArg (chart n m) e
          simp only [Sum.elim_inl, Sum.elim_inr, hγ, hδ] at h1
          rw [hρe i t ht] at h1
          exact absurd h1 (S.arc_ne_circle i j' t ht t')
        · have h1 := congrArg (chart n m) e
          simp only [Sum.elim_inl, Sum.elim_inr, hγ, hδ] at h1
          rw [hρe i' t' ht'] at h1
          exact absurd h1.symm (S.arc_ne_circle i' j t' ht' t)
        · have h1 := congrArg (chart n m) e
          simp only [Sum.elim_inr, hδ] at h1
          obtain ⟨rfl, rfl⟩ := S.circle_injective j j' t ht t' ht' h1
          rfl
      arc_mem_slab := fun i t ht => by
        show (S.arc i (ρ i t)).2.2 ∈ Ioo (0 : ℝ) 1
        rw [hρe i t (Ioo_subset_Icc_self ht), ← hh]
        exact (S.arc_mem_openBox i t ht).2.2.2.2
      circle_mem_slab := fun j t => by
        show (S.circle j t).2.2 ∈ Ioo (0 : ℝ) 1
        rw [← hh]
        exact (S.circle_mem_openBox j t).2.2.2.2
      endpoint := (Equiv.prodCongr (Equiv.refl _) finTwoEquiv).trans E
      arc_endpoint := fun i b => chart_injective (n := n) (m := m) (by
        have hb' : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
        rw [hγ, Equiv.trans_apply, hE, hρe i _ hb']
        fin_cases b <;> simp [TangleB.endPoint, finTwoEquiv])
      vertical_near_endpoint := fun i b => by
        obtain ⟨δ, hδ, hpos⟩ := (hv.eventually_arc_eq.and self_mem_nhdsWithin).exists
        have hb' : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
        have hb'' : ((b : ℕ) : ℝ) = 0 ∨ ((b : ℕ) : ℝ) = 1 := by fin_cases b <;> simp
        refine ⟨δ, hpos, fun t ht htb => ?_⟩
        obtain ⟨h1, h2⟩ := hδ i _ hb'' t ht (by linarith [abs_nonneg (t - ((b : ℕ) : ℝ))])
        have h3 := (hδ i _ hb'' _ hb' (by simpa using (mem_Ioi.1 hpos).le)).2
        simp only [hρe i t ht, hρe i _ hb']
        exact ⟨congrArg (invFun (chartX n m)) h1, congrArg (invFun chartY) (h2.trans h3.symm)⟩ }
  refine ⟨T, place T isPlacement_chart, rfl, TangleB.isReparam_of_eqOn hw hh (fun i t ht => ?_)
    fun j t => ?_⟩
  · exact (hγ i t).trans (congrArg (S.arc i) (hρe i t ht))
  · exact hδ j t

/-- **Representatives in the slab.** Every oriented tangle in a box is isotopic to one that comes
from a tangle in the slab. -/
theorem exists_isotopic_toOriented (O : OrientedTangle n m) :
    ∃ T : Canon.Tangle n m, (OrientedTangle.isotopySetoid n m).r O (toOriented T) := by
  obtain ⟨a, c, S, hh, hr⟩ := O
  -- an isotopy in the box makes the arcs vertical near their end points
  obtain ⟨S₁, h₁, -, -, -, ht⟩ := S.exists_fixedEndIsotopic_transversal
  obtain ⟨S₂, h₂, hv⟩ := Checks.TangleBoxIsotopy.exists_isBoxIsotopic_hasVerticalEnds (T := S₁) ht
  have h₁₂ : S.FixedEndIsotopic S₂ := h₁.trans h₂.fixedEndIsotopic
  rw [h₁₂.range_endPoint_eq] at hr
  rw [h₁₂.height_eq] at hh
  -- a rescaling gives the box the right width
  have hlt : max (n : ℝ) m < S₂.width := by
    have key : ∀ (k : ℕ) (z : ℝ), (k ≠ 0 → ((k : ℝ), (0 : ℝ), z) ∈ range S₂.endPoint) →
        (k : ℝ) < S₂.width := by
      intro k z h
      rcases eq_or_ne k 0 with rfl | h0
      · simpa using S₂.width_pos
      · obtain ⟨e, he⟩ := h h0
        have := (S₂.endPoint_mem_endLines e).2.1
        rwa [he] at this
    rw [hr] at key
    exact max_lt (key n 0 fun h => Or.inl ⟨n, ⟨Nat.one_le_iff_ne_zero.2 h, le_rfl⟩, rfl⟩)
      (key m 1 fun h => Or.inr ⟨m, ⟨Nat.one_le_iff_ne_zero.2 h, le_rfl⟩, rfl⟩)
  obtain ⟨f, hf, hfl, hfr⟩ := TangleB.isIncrDiffeo_id.exists_glue
    (TangleB.isIncrDiffeo_add_const (max (n : ℝ) m + 1 - S₂.width)) hlt (by linarith)
  have hf0 : f 0 = 0 := hfl 0 (le_max_of_le_left (Nat.cast_nonneg n))
  have hends : (S₂.rescale f (fun z => z) hf TangleB.isIncrDiffeo_id hf0 rfl).endPoint =
      S₂.endPoint := funext fun e => by
    refine Prod.ext (hfl (S₂.endPoint e).1 ?_) rfl
    rcases hr ▸ mem_range_self (f := S₂.endPoint) e with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
    · rw [← he]
      exact le_max_of_le_left (Nat.cast_le.2 hk.2)
    · rw [← he]
      exact le_max_of_le_right (Nat.cast_le.2 hk.2)
  obtain ⟨T, S', hS', hre⟩ := exists_toOriented_of_hasVerticalEnds (n := n) (m := m)
    (S := S₂.rescale f (fun z => z) hf TangleB.isIncrDiffeo_id hf0 rfl)
    ((hfr _ le_rfl).trans (by ring)) hh (hv.rescale hf TangleB.isIncrDiffeo_id hf0 rfl)
    (hends ▸ hr)
  exact ⟨T, a, c, S, S', rfl, hS', (h₁₂.isotopic.trans (TangleB.IsRescaling.isotopic
    ⟨f, _, S₂.isRescalingVia_rescale hf TangleB.isIncrDiffeo_id hf0 rfl⟩)).trans
      hre.fixedEndIsotopic.isotopic⟩

/-- **Isotopy.** Two tangles in the slab are isotopic if and only if the oriented tangles in the box
are: the one setoid is the other, restricted to the tangles that come from the slab. -/
theorem isotopySetoid_eq_comap (n m : ℕ) :
    Canon.Tangle.isotopySetoid n m = (OrientedTangle.isotopySetoid n m).comap toOriented :=
  Setoid.ext fun _ _ => ⟨isotopic_of_isIsotopic, isIsotopic_of_isotopic⟩

/-- The map of isotopy classes given by the compression of the slab to a box. -/
def classMap (n m : ℕ) :
    Canon.OrientedTangleClass n m → Quotient (OrientedTangle.isotopySetoid n m) :=
  Quotient.map toOriented fun _ _ => isotopic_of_isIsotopic

/-- **Isotopy classes.** The isotopy classes of tangles in the slab are the official isotopy classes
of oriented tangles in a box. -/
theorem classMap_bijective (n m : ℕ) : Bijective (classMap n m) := by
  refine ⟨fun x y => ?_, fun y => ?_⟩
  · induction x using Quotient.inductionOn with | _ T
    induction y using Quotient.inductionOn with | _ T'
    exact fun h => Quotient.sound (isIsotopic_of_isotopic (Quotient.exact h))
  · induction y using Quotient.inductionOn with | _ O
    obtain ⟨T, hT⟩ := exists_isotopic_toOriented O
    exact ⟨⟦T⟧, (Quotient.sound hT).symm⟩

end Published3.Links.Slab
