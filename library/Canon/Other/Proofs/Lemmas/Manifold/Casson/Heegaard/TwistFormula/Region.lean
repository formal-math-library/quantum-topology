import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SmoothTuple.Differential
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TupleDegree
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.HandleConj
import Canon.Other.Proofs.Topology.SpecialUnitaryGroup

/-!
# The gauge region near commutator `-1`

The gauge region of two maps consists of the tuples at which half the trace of the commutator of
the first is less than `d - 1` and both first handles are on the positive sides of the gauge. For
targets near `1` no solution of the gauge system, the second map conjugated in any way, is on the
boundary of the sides; none is over the sphere of radius `d` if none is at the target `1`. So the
degree is kept by the homotopies which are constant over that sphere.

## Main definitions

* `Canon.CassonHeegaard.gaugeRegion`, `Canon.CassonHeegaard.closedGaugeRegion`

## Main results

* `Canon.CassonHeegaard.eventually_inGaugeSides`
* `Canon.CassonHeegaard.eventually_halfTrace_ne`
* `Canon.CassonHeegaard.tupleDegree_gaugeSystem_eq_of_homotopy`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ} {i₀ : Fin g}

/-- Half the trace of the commutator of the first handle of `F` is less than `d - 1`, and the
first handles of `F` and `H` are on the positive sides of the gauge. -/
def gaugeRegion (i₀ : Fin g) (d : ℝ)
    (F H : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)) :
    Set (SUTwoTuple (Fin g × Fin 2)) :=
  {z | halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ < d - 1 ∧
    (0 < (firstRow (F z (i₀, 0))).1.im ∧ 0 < (firstRow (F z (i₀, 1))).2.re) ∧
    0 < (firstRow (H z (i₀, 0))).1.im ∧ 0 < (firstRow (H z (i₀, 1))).2.re}

/-- The gauge region with the boundary. -/
def closedGaugeRegion (i₀ : Fin g) (d : ℝ)
    (F H : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)) :
    Set (SUTwoTuple (Fin g × Fin 2)) :=
  {z | halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≤ d - 1 ∧
    (0 ≤ (firstRow (F z (i₀, 0))).1.im ∧ 0 ≤ (firstRow (F z (i₀, 1))).2.re) ∧
    0 ≤ (firstRow (H z (i₀, 0))).1.im ∧ 0 ≤ (firstRow (H z (i₀, 1))).2.re}

theorem gaugeRegion_subset_closedGaugeRegion (d : ℝ)
    (F H : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)) :
    gaugeRegion i₀ d F H ⊆ closedGaugeRegion i₀ d F H :=
  fun _ h => ⟨h.1.le, ⟨h.2.1.1.le, h.2.1.2.le⟩, h.2.2.1.le, h.2.2.2.le⟩

theorem continuous_halfTrace : Continuous halfTrace :=
  Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0)

theorem continuous_firstRow : Continuous firstRow :=
  (continuous_subtype_val.matrix_elem 0 0).prodMk (continuous_subtype_val.matrix_elem 0 1)

theorem halfTrace_commutator_ne_one {C : SUTwoGroup} {d : ℝ} (hd : d ≤ 1)
    (h : halfTrace C ≤ d - 1) : C ≠ 1 := fun e => by
  rw [e, halfTrace_one] at h
  linarith

variable {X : Type*} [TopologicalSpace X] {d : ℝ}
  {F H : X → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}

theorem continuous_halfTrace_commutator (hF : Continuous (Function.uncurry F)) :
    Continuous fun p : X × SUTwoTuple (Fin g × Fin 2) =>
      halfTrace ⁅F p.1 p.2 (i₀, 0), F p.1 p.2 (i₀, 1)⁆ := by
  refine continuous_halfTrace.comp ?_
  simp only [commutatorElement_def]
  have h := fun j : Fin g × Fin 2 => (continuous_apply j).comp hF
  exact (((h (i₀, 0)).mul (h (i₀, 1))).mul (h (i₀, 0)).inv).mul (h (i₀, 1)).inv

/-- The gauge regions of continuous families form an open set. -/
theorem isOpen_gaugeRegion (hF : Continuous (Function.uncurry F))
    (hH : Continuous (Function.uncurry H)) :
    IsOpen {p : X × SUTwoTuple (Fin g × Fin 2) | p.2 ∈ gaugeRegion i₀ d (F p.1) (H p.1)} := by
  have h := fun (K : X → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2))
      (hK : Continuous (Function.uncurry K)) (j : Fin g × Fin 2) =>
    continuous_firstRow.comp ((continuous_apply j).comp hK)
  exact ((isOpen_lt (continuous_halfTrace_commutator hF) continuous_const).inter
    (((isOpen_lt continuous_const (Complex.continuous_im.comp (h F hF (i₀, 0)).fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp (h F hF (i₀, 1)).snd))).inter
    ((isOpen_lt continuous_const (Complex.continuous_im.comp (h H hH (i₀, 0)).fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp (h H hH (i₀, 1)).snd)))))

/-- The closed gauge regions of continuous families form a closed set. -/
theorem isClosed_closedGaugeRegion (hF : Continuous (Function.uncurry F))
    (hH : Continuous (Function.uncurry H)) :
    IsClosed {p : X × SUTwoTuple (Fin g × Fin 2) |
      p.2 ∈ closedGaugeRegion i₀ d (F p.1) (H p.1)} := by
  have h := fun (K : X → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2))
      (hK : Continuous (Function.uncurry K)) (j : Fin g × Fin 2) =>
    continuous_firstRow.comp ((continuous_apply j).comp hK)
  exact ((isClosed_le (continuous_halfTrace_commutator hF) continuous_const).inter
    (((isClosed_le continuous_const (Complex.continuous_im.comp (h F hF (i₀, 0)).fst)).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp (h F hF (i₀, 1)).snd))).inter
    ((isClosed_le continuous_const (Complex.continuous_im.comp (h H hH (i₀, 0)).fst)).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp (h H hH (i₀, 1)).snd)))))

theorem continuous_gauge : Continuous fun p : SUTwoGroup × SUTwoGroup => gauge p.1 p.2 := by
  have h := (IsSmoothValue.gauge (isSmoothValue_apply (0 : Fin 2))
    (isSmoothValue_apply (1 : Fin 2)))
  have hc := (IsSmoothFamily.continuous_uncurry (ι := Unit) fun _ => h)
  have hp : Continuous fun p : SUTwoGroup × SUTwoGroup =>
      ((0 : ℝ), fun i : Fin 2 => if i = 0 then p.1 else p.2) :=
    continuous_const.prodMk (continuous_pi fun i => by
      by_cases hi : i = 0
      · simpa [hi] using continuous_fst
      · simpa [hi] using continuous_snd)
  simpa [Function.comp_def] using ((continuous_apply ()).comp hc).comp hp

theorem continuous_gaugeSystem (hF : Continuous (Function.uncurry F))
    (hH : Continuous (Function.uncurry H)) :
    Continuous fun p : X × SUTwoTuple (Fin g × Fin 2) => gaugeSystem (F p.1) (H p.1) p.2 := by
  refine continuous_pi fun j => ?_
  have h := fun (K : X → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2))
      (hK : Continuous (Function.uncurry K)) (j : Fin g × Fin 2) => (continuous_apply j).comp hK
  obtain ⟨i, b⟩ := j
  by_cases hi : (i : ℕ) = 0
  · fin_cases b
    · simpa [gaugeSystem, hi] using! continuous_gauge.comp ((h F hF (i, 0)).prodMk (h F hF (i, 1)))
    · simpa [gaugeSystem, hi] using! continuous_gauge.comp ((h H hH (i, 0)).prodMk (h H hH (i, 1)))
  · simpa [gaugeSystem, hi] using! (h H hH (i, b)).inv.mul (h F hF (i, b))

theorem continuous_conjHandle {k : X → SUTwoGroup} {x : X → SUTwoTuple (Fin g × Fin 2)}
    (hk : Continuous k) (hx : Continuous x) : Continuous fun p => conjHandle (k p) (x p) := by
  refine continuous_pi fun j => ?_
  by_cases hj : (j.1 : ℕ) = 0
  · simp only [conjHandle, hj, if_true]
    exact (hk.mul ((continuous_apply j).comp hx)).mul hk.inv
  · simp only [conjHandle, hj, if_false]
    exact (continuous_apply j).comp hx

variable {F R : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}

/-- For targets near `1` no solution is on the boundary of the sides, and the commutator of the
second map is not `1`. -/
theorem eventually_inGaugeSides (hi₀ : (i₀ : ℕ) = 0) (hd : d ≤ 1) (hF : Continuous F)
    (hR : Continuous R) (hFr : ∀ z, relatorValue (F z) = 1) (hRr : ∀ z, relatorValue (R z) = 1) :
    ∀ᶠ η in 𝓝 (1 : SUTwoTuple (Fin g × Fin 2)), ∀ k, ∀ z,
      z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle k (R z)) →
      gaugeSystem F (fun z => conjHandle k (R z)) z = η →
        ((0 < (firstRow (F z (i₀, 0))).1.im ∧ 0 < (firstRow (F z (i₀, 1))).2.re) ∧
          0 < (firstRow (conjHandle k (R z) (i₀, 0))).1.im ∧
          0 < (firstRow (conjHandle k (R z) (i₀, 1))).2.re) ∧
        ⁅R z (i₀, 0), R z (i₀, 1)⁆ ≠ 1 := by
  have := CharacterVariety.compactSpace_suTwo
  have hF' : Continuous (Function.uncurry (fun _ : SUTwoGroup => F)) := hF.comp continuous_snd
  have hH' : Continuous (Function.uncurry (fun k z => conjHandle k (R z))) :=
    continuous_conjHandle continuous_fst (hR.comp continuous_snd)
  set S : Set (SUTwoGroup × SUTwoTuple (Fin g × Fin 2)) :=
    {p | p.2 ∈ closedGaugeRegion i₀ d F (fun z => conjHandle p.1 (R z))} ∩
      ({p | (firstRow (F p.2 (i₀, 0))).1.im ≤ 0} ∪ {p | (firstRow (F p.2 (i₀, 1))).2.re ≤ 0} ∪
        {p | (firstRow (conjHandle p.1 (R p.2) (i₀, 0))).1.im ≤ 0} ∪
        {p | (firstRow (conjHandle p.1 (R p.2) (i₀, 1))).2.re ≤ 0} ∪
        {p | ⁅R p.2 (i₀, 0), R p.2 (i₀, 1)⁆ = 1})
  have hS : IsClosed S := by
    have h := fun (K : SUTwoGroup → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2))
        (hK : Continuous (Function.uncurry K)) (j : Fin g × Fin 2) =>
      continuous_firstRow.comp ((continuous_apply j).comp hK)
    refine (isClosed_closedGaugeRegion hF' hH').inter ((((IsClosed.union ?_ ?_).union ?_).union
      ?_).union ?_)
    · exact isClosed_le (Complex.continuous_im.comp (h _ hF' (i₀, 0)).fst) continuous_const
    · exact isClosed_le (Complex.continuous_re.comp (h _ hF' (i₀, 1)).snd) continuous_const
    · exact isClosed_le (Complex.continuous_im.comp (h _ hH' (i₀, 0)).fst) continuous_const
    · exact isClosed_le (Complex.continuous_re.comp (h _ hH' (i₀, 1)).snd) continuous_const
    · have hR' := fun j : Fin g × Fin 2 =>
        (continuous_apply j).comp (hR.comp (continuous_snd (X := SUTwoGroup)))
      refine isClosed_eq ?_ continuous_const
      simp only [commutatorElement_def]
      exact (((hR' (i₀, 0)).mul (hR' (i₀, 1))).mul (hR' (i₀, 0)).inv).mul (hR' (i₀, 1)).inv
  set E := fun p : SUTwoGroup × SUTwoTuple (Fin g × Fin 2) =>
    gaugeSystem F (fun z => conjHandle p.1 (R z)) p.2
  have hE : IsClosed (E '' S) :=
    (hS.isCompact.image (continuous_gaugeSystem hF' hH')).isClosed
  have h1 : (1 : SUTwoTuple (Fin g × Fin 2)) ∉ E '' S := by
    rintro ⟨⟨k, z⟩, ⟨hz, hbad⟩, e⟩
    have e0 : gauge (F z (i₀, 0)) (F z (i₀, 1)) = 1 := by
      simpa [E, gaugeSystem, hi₀] using congrFun e (i₀, 0)
    have e1 : gauge (conjHandle k (R z) (i₀, 0)) (conjHandle k (R z) (i₀, 1)) = 1 := by
      simpa [E, gaugeSystem, hi₀] using congrFun e (i₀, 1)
    have hC : ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ 1 := halfTrace_commutator_ne_one hd hz.1
    have hCR : ⁅R z (i₀, 0), R z (i₀, 1)⁆ ≠ 1 := by
      rw [← commutator_eq_of_gaugeSystem hi₀ (hFr z) (hRr z) fun j hj => by
        simpa [E, gaugeSystem, conjHandle, hj] using congrFun e j]
      exact hC
    have hF1 := inGauge_of_nonneg e0 hz.2.1.1 hz.2.1.2 hC
    have hH1 := inGauge_of_nonneg e1 hz.2.2.1 hz.2.2.2 (by
      rw [commutator_conjHandle hi₀]
      exact fun h => hCR (by simpa [mul_assoc] using congrArg (fun x => k⁻¹ * x * k) h))
    rcases hbad with (((h | h) | h) | h) | h
    · exact h.not_gt hF1.2.1
    · exact h.not_gt hF1.2.2
    · exact h.not_gt hH1.2.1
    · exact h.not_gt hH1.2.2
    · exact hCR h
  filter_upwards [hE.isOpen_compl.mem_nhds h1] with η hη k z hz e
  by_contra hcon
  refine hη ⟨(k, z), ⟨hz, ?_⟩, e⟩
  simp only [mem_union, mem_ofPred_eq]
  by_contra hbad
  simp only [not_or, not_le] at hbad
  exact hcon ⟨⟨⟨hbad.1.1.1.1, hbad.1.1.1.2⟩, hbad.1.1.2, hbad.1.2⟩, hbad.2⟩

/-- For rotations and targets near `1` no solution is over the sphere of radius `d`, if none is
at the target `1`. -/
theorem eventually_halfTrace_ne (hF : Continuous F) (hR : Continuous R)
    (hfr : ∀ z ∈ closedGaugeRegion i₀ d F R, gaugeSystem F R z = 1 →
      halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ d - 1) :
    ∀ᶠ p : SUTwoGroup × SUTwoTuple (Fin g × Fin 2) in 𝓝 (1, 1), ∀ z,
      z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle p.1 (R z)) →
      gaugeSystem F (fun z => conjHandle p.1 (R z)) z = p.2 →
        halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ d - 1 := by
  have := CharacterVariety.compactSpace_suTwo
  have hF' : Continuous (Function.uncurry (fun _ : SUTwoGroup => F)) := hF.comp continuous_snd
  have hH' : Continuous (Function.uncurry (fun k z => conjHandle k (R z))) :=
    continuous_conjHandle continuous_fst (hR.comp continuous_snd)
  have hC : Continuous fun p : SUTwoGroup × SUTwoTuple (Fin g × Fin 2) =>
      halfTrace ⁅F p.2 (i₀, 0), F p.2 (i₀, 1)⁆ :=
    continuous_halfTrace_commutator (F := fun _ => F) (i₀ := i₀) hF'
  have hC' : IsClosed {p : SUTwoGroup × SUTwoTuple (Fin g × Fin 2) |
      halfTrace ⁅F p.2 (i₀, 0), F p.2 (i₀, 1)⁆ = d - 1} := isClosed_eq hC continuous_const
  set S : Set (SUTwoGroup × SUTwoTuple (Fin g × Fin 2)) :=
    {p | p.2 ∈ closedGaugeRegion i₀ d F (fun z => conjHandle p.1 (R z))} ∩
      {p | halfTrace ⁅F p.2 (i₀, 0), F p.2 (i₀, 1)⁆ = d - 1}
  have hS : IsClosed S :=
    (isClosed_closedGaugeRegion (F := fun _ => F) (H := fun k z => conjHandle k (R z)) (d := d)
      (i₀ := i₀) hF' hH').inter hC'
  set E := fun p : SUTwoGroup × SUTwoTuple (Fin g × Fin 2) =>
    (p.1, gaugeSystem F (fun z => conjHandle p.1 (R z)) p.2)
  have hgs : Continuous fun p : SUTwoGroup × SUTwoTuple (Fin g × Fin 2) =>
      gaugeSystem F (fun z => conjHandle p.1 (R z)) p.2 :=
    continuous_gaugeSystem (F := fun _ => F) (H := fun k z => conjHandle k (R z)) hF' hH'
  have hEc : Continuous E := continuous_fst.prodMk hgs
  have hE := (hS.isCompact.image hEc).isClosed
  have h1 : ((1 : SUTwoGroup), (1 : SUTwoTuple (Fin g × Fin 2))) ∈ (E '' S)ᶜ := by
    rintro ⟨⟨k, z⟩, ⟨hz, hd'⟩, e⟩
    obtain rfl : k = 1 := congrArg Prod.fst e
    simp only [E, mem_ofPred_eq, conjHandle_one] at hz e
    exact hfr z hz (congrArg Prod.snd e) hd'
  filter_upwards [hE.isOpen_compl.mem_nhds h1] with p hp z hz e hd'
  exact hp ⟨(p.1, z), ⟨hz, hd'⟩, Prod.ext rfl e⟩

/-- A homotopy by rotations of the first handle of the second map keeps the degree if over the
sphere of radius `d` it is, at solutions, one of the rotations without solutions there. -/
theorem tupleDegree_gaugeSystem_eq_of_homotopy (hF : IsSmoothFamily fun _ => F)
    (hR : IsSmoothFamily fun _ => R) {k : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoGroup}
    (hk : IsSmoothValue k) {γ : ℝ → SUTwoTuple (Fin g × Fin 2)}
    (hγ : IsSmoothFamily fun t (_ : SUTwoTuple (Fin g × Fin 2)) => γ t) {κ : ℝ → SUTwoGroup}
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l, ∀ z,
      z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle l (R z)) →
      gaugeSystem F (fun z => conjHandle l (R z)) z = γ t →
        (0 < (firstRow (F z (i₀, 0))).1.im ∧ 0 < (firstRow (F z (i₀, 1))).2.re) ∧
          0 < (firstRow (conjHandle l (R z) (i₀, 0))).1.im ∧
          0 < (firstRow (conjHandle l (R z) (i₀, 1))).2.re)
    (hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
      z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle (κ t) (R z)) →
      gaugeSystem F (fun z => conjHandle (κ t) (R z)) z = γ t →
        halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ d - 1)
    (hkκ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
      z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle (k t z) (R z)) →
      gaugeSystem F (fun z => conjHandle (k t z) (R z)) z = γ t →
        halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ = d - 1 → k t z = κ t) :
    tupleDegree (gaugeSystem F fun z => conjHandle (k 0 z) (R z))
        (gaugeRegion i₀ d F fun z => conjHandle (k 0 z) (R z)) (γ 0) =
      tupleDegree (gaugeSystem F fun z => conjHandle (k 1 z) (R z))
        (gaugeRegion i₀ d F fun z => conjHandle (k 1 z) (R z)) (γ 1) := by
  have := CharacterVariety.compactSpace_suTwo
  have hH : IsSmoothFamily fun t z => conjHandle (k t z) (R z) := IsSmoothFamily.conjHandle hk hR
  have hF' : Continuous (Function.uncurry (fun _ : ℝ => F)) := hF.continuous.comp continuous_snd
  have hH' : Continuous (Function.uncurry (fun t z => conjHandle (k t z) (R z))) :=
    hH.continuous_uncurry
  set H : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2) :=
    fun t z => conjHandle (k t z) (R z)
  have hΦ : IsSmoothFamily fun t => gaugeSystem F (H t) := hF.gaugeSystem hH
  have ho : IsOpen {p : ℝ × SUTwoTuple (Fin g × Fin 2) | p.2 ∈ gaugeRegion i₀ d F (H p.1)} :=
    isOpen_gaugeRegion (F := fun _ => F) (H := H) hF' hH'
  refine tupleDegree_eq_of_homotopy (Φ := fun t => gaugeSystem F (H t)) (γ := γ) hΦ
    (contDiff_quaternionTuple_of_isSmoothFamily hγ) ho ?_
  have hγc : Continuous γ :=
    hγ.continuous_uncurry.comp (continuous_id.prodMk (continuous_const (y := 1)))
  have hcl : IsClosed {p : ℝ × SUTwoTuple (Fin g × Fin 2) |
      p.2 ∈ closedGaugeRegion i₀ d F (H p.1)} :=
    isClosed_closedGaugeRegion (F := fun _ => F) (H := H) hF' hH'
  have hgs : Continuous fun p : ℝ × SUTwoTuple (Fin g × Fin 2) => gaugeSystem F (H p.1) p.2 :=
    continuous_gaugeSystem (F := fun _ => F) (H := H) hF' hH'
  have heq : IsClosed {p : ℝ × SUTwoTuple (Fin g × Fin 2) | gaugeSystem F (H p.1) p.2 = γ p.1} :=
    isClosed_eq hgs (hγc.comp continuous_fst)
  have hI : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set (SUTwoTuple (Fin g × Fin 2)))) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ
  have hC := hI.inter_right (hcl.inter heq)
  convert hC using 1
  ext ⟨t, z⟩
  constructor
  · rintro ⟨ht, hz, e⟩
    exact ⟨⟨ht, trivial⟩, gaugeRegion_subset_closedGaugeRegion d _ _ hz, e⟩
  · rintro ⟨⟨ht, -⟩, hz, e⟩
    refine ⟨ht, ⟨hz.1.lt_of_ne fun h => ?_, ?_⟩, e⟩
    · have hk' := hkκ t ht z hz e h
      refine hfr t ht z ⟨hz.1, hz.2.1, ?_⟩ ?_ h
      · simpa [H, hk'] using hz.2.2
      · rw [← e]
        funext j
        simp [H, gaugeSystem, hk']
    · exact hside t ht (k t z) z hz e

end Canon.CassonHeegaard

end
