/-
A fibre chart in which a given crossing of a system of closed curves and arcs is standard.
-/
import Canon.Lemmas.Skein.Fibred.StandardNear
import Canon.Lemmas.Skein.RelFibred.Curves
import Canon.Lemmas.Skein.RelFibred.Span.Defs

/-!
# A standard chart at a crossing of closed curves and arcs

Let `p : M → F` be a fibred map from an oriented three-manifold and let `g` be a system of germs
of bands along closed curves and arcs (`Skein.RelFibred.IsGermSystem`) whose centre lines have
regular shadows.  At every crossing of the shadows at which both parameters lie in the interior
of their windows, and for every neighbourhood `U` of the crossing in `F`, there is a fibre chart
in which the two branches through the crossing are the two cores of the standard crossing of the
skein relation (`Skein.RelFibred.IsStandardCoresOn`) and whose square `|x| ≤ 4`, `|y| ≤ 4` lies
over `U`.  This is `Skein.Fibred.exists_isStandardCores_near` for systems with arcs: the
construction is the same, and the column over a small disc about the crossing contains nothing
else of the curves because the parameters of each curve which are counted form a compact
interval.

## Main results

* `Skein.RelFibred.IsRegularOverOn.exists_isOpen_column`,
  `Skein.RelFibred.IsRegularOverOn.exists_pos_column`: over a small neighbourhood of a crossing
  the curves are the two short arcs through the crossing.
* `Skein.RelFibred.exists_isStandardCoresOn_near`: a standard chart at a given crossing of a
  system of germs, over a given neighbourhood, with the given two parameters on its two strands.
* `Skein.RelFibred.IsRelBandGerm.exists_isStandardCoresOn_near`: the same for a relative band
  germ.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

section Germs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {N : ℕ}

variable {g : Fin N → ℝ × ℝ → M} {per : Fin N → Bool}

omit [IsManifold I ∞ M] in
/-- Two parameters which name the same point have the same transverse line. -/
theorem IsGermSystem.apply_eq_of_sameParam (hg : IsGermSystem I g per) {x y : Fin N}
    {σ σ' : ℝ} (h : SameParam per x y σ σ') (t : ℝ) : g x (σ, t) = g y (σ', t) := by
  obtain ⟨rfl, rfl | ⟨hx, k, rfl⟩⟩ := h
  · rfl
  · have hper : Function.Periodic (fun s => g x (s, t)) 1 := fun s => hg.periodic x hx s t
    have := (hper.int_mul k) σ
    simpa using this.symm

/-- The parameters naming the same point as a parameter within `δ` of `t` form an open set. -/
theorem isOpen_setOf_exists_sameParam_abs_sub_lt (per : Fin N → Bool) (j : Fin N) (t δ : ℝ) :
    IsOpen {s : ℝ | ∃ s', SameParam per j j s' s ∧ |s' - t| < δ} := by
  have h : {s : ℝ | ∃ s', SameParam per j j s' s ∧ |s' - t| < δ} =
      {s : ℝ | |s - t| < δ} ∪ ⋃ k : ℤ, {s : ℝ | per j = true ∧ |s - k - t| < δ} := by
    ext s
    simp only [mem_ofPred_eq, mem_union, mem_iUnion]
    constructor
    · rintro ⟨s', ⟨-, rfl | ⟨hj, k, rfl⟩⟩, hs'⟩
      · exact Or.inl hs'
      · exact Or.inr ⟨k, hj, by simpa using hs'⟩
    · rintro (hs | ⟨k, hj, hs⟩)
      · exact ⟨s, sameParam_self _ _ _, hs⟩
      · exact ⟨s - k, ⟨rfl, Or.inr ⟨hj, k, by ring⟩⟩, hs⟩
  rw [h]
  refine (isOpen_lt (by fun_prop) continuous_const).union (isOpen_iUnion fun k => ?_)
  by_cases hj : per j = true
  · simpa [hj] using isOpen_lt (f := fun s : ℝ => |s - k - t|) (by fun_prop) continuous_const
  · simp [hj]

variable {o : Manifold.Orientation I M} {p : M → F}

/-- **The column over a crossing.**  If two different parameter points of a system of closed
curves and arcs with regular shadows have the same shadow, then this crossing has an open
neighbourhood `W` such that every point of the curves with shadow in `W` is named by a parameter
within `δ` of one of the two parameters of the crossing. -/
theorem IsRegularOverOn.exists_isOpen_column [T2Space F] {c : Fin N → ℝ → M}
    (hsame : ∀ x σ σ', SameParam per x x σ σ' → c x σ = c x σ')
    (hcont : ∀ x, ContinuousOn (fun σ => p (c x σ)) (Icc 0 1))
    (hreg : IsRegularOverOn o p c per univ) {i₁ i₂ : Fin N} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ window per i₁) (ht₂ : t₂ ∈ window per i₂)
    (h12 : p (c i₁ t₁) = p (c i₂ t₂)) (hne : ¬ SameParam per i₁ i₂ t₁ t₂) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ W : Set F, IsOpen W ∧ p (c i₁ t₁) ∈ W ∧ ∀ j, ∀ s ∈ window per j, p (c j s) ∈ W →
      (j = i₁ ∧ ∃ s', SameParam per j j s' s ∧ |s' - t₁| < δ) ∨
        (j = i₂ ∧ ∃ s', SameParam per j j s' s ∧ |s' - t₂| < δ) := by
  set U : Fin N → Set ℝ := fun j =>
    {s | (j = i₁ ∧ ∃ s', SameParam per j j s' s ∧ |s' - t₁| < δ) ∨
      (j = i₂ ∧ ∃ s', SameParam per j j s' s ∧ |s' - t₂| < δ)} with hU
  have hUopen : ∀ j, IsOpen (U j) := by
    intro j
    have h1 : IsOpen {s : ℝ | j = i₁ ∧ ∃ s', SameParam per j j s' s ∧ |s' - t₁| < δ} := by
      by_cases hj : j = i₁
      · simpa [hj] using isOpen_setOf_exists_sameParam_abs_sub_lt per i₁ t₁ δ
      · simp [hj]
    have h2 : IsOpen {s : ℝ | j = i₂ ∧ ∃ s', SameParam per j j s' s ∧ |s' - t₂| < δ} := by
      by_cases hj : j = i₂
      · simpa [hj] using isOpen_setOf_exists_sameParam_abs_sub_lt per i₂ t₂ δ
      · simp [hj]
    exact h1.union h2
  have hclosed : ∀ j, IsClosed ((fun s => p (c j s)) '' (Icc (0 : ℝ) 1 \ U j)) := fun j =>
    ((isCompact_Icc.diff (hUopen j)).image_of_continuousOn
      ((hcont j).mono sdiff_subset)).isClosed
  refine ⟨⋂ j, ((fun s => p (c j s)) '' (Icc (0 : ℝ) 1 \ U j))ᶜ,
    isOpen_iInter_of_finite fun j => (hclosed j).isOpen_compl, ?_, fun j s hs hsW => ?_⟩
  · -- no third parameter point lies over the crossing
    rw [mem_iInter]
    rintro j ⟨s, ⟨hs01, hsU⟩, hs⟩
    have hsw : s ∈ window per j := Icc_subset_window per j hs01
    have hs' : p (c i₂ t₂) = p (c j s) := by rw [← h12]; exact hs.symm
    apply hsU
    rcases hreg.2.2 i₁ i₂ j t₁ ht₁ t₂ ht₂ s hsw (mem_univ _) h12 hs' with h | h | h
    · exact absurd h hne
    · obtain rfl : i₂ = j := h.1
      exact Or.inr ⟨rfl, t₂, h, by simpa using hδ⟩
    · obtain rfl : i₁ = j := h.1
      exact Or.inl ⟨rfl, t₁, h, by simpa using hδ⟩
  · -- reduce the parameter to `[0, 1]`
    rw [mem_iInter] at hsW
    obtain ⟨σ₀, hσ₀, hσ₀s⟩ := exists_mem_Icc_sameParam per j hs
    have hpt : c j σ₀ = c j s := hsame j σ₀ s hσ₀s
    have hmem : σ₀ ∈ U j := by
      by_contra hcon
      exact hsW j ⟨σ₀, ⟨hσ₀, hcon⟩, by simp only [hpt]⟩
    rcases hmem with ⟨hj, s', hs', hd⟩ | ⟨hj, s', hs', hd⟩
    · exact Or.inl ⟨hj, s', hs'.trans hσ₀s, hd⟩
    · exact Or.inr ⟨hj, s', hs'.trans hσ₀s, hd⟩

/-- **The column over a small disc at a crossing.**  In the base chart `e` of a fibre chart
about a crossing of regular shadows of a system of closed curves and arcs there is a radius
`r > 0` such that every point of the curves whose shadow lies in the domain of `e` and, read in
`e`, within `r` of the crossing is named by a parameter within `δ` of one of the two parameters
of the crossing. -/
theorem IsRegularOverOn.exists_pos_column [T2Space F] {c : Fin N → ℝ → M}
    (hsame : ∀ x σ σ', SameParam per x x σ σ' → c x σ = c x σ')
    (hcont : ∀ x, ContinuousOn (fun σ => p (c x σ)) (Icc 0 1))
    (hreg : IsRegularOverOn o p c per univ)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFibreChart o p e ψ) {i₁ i₂ : Fin N} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ window per i₁) (ht₂ : t₂ ∈ window per i₂)
    (hsrc : p (c i₁ t₁) ∈ e.source) (h12 : p (c i₁ t₁) = p (c i₂ t₂))
    (hne : ¬ SameParam per i₁ i₂ t₁ t₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, ∀ s ∈ window per j, p (c j s) ∈ e.source →
      dist (e (p (c j s))) (e (p (c i₁ t₁))) ≤ r →
        (j = i₁ ∧ ∃ s', SameParam per j j s' s ∧ |s' - t₁| < δ) ∨
          (j = i₂ ∧ ∃ s', SameParam per j j s' s ∧ |s' - t₂| < δ) := by
  obtain ⟨W, hW, hyW, hcol⟩ := hreg.exists_isOpen_column hsame hcont ht₁ ht₂ h12 hne hδ
  have hopen : IsOpen (e.symm ⁻¹' W) := hW.preimage h.continuous_symm
  have hmem : e (p (c i₁ t₁)) ∈ e.symm ⁻¹' W := by
    rw [mem_preimage, e.left_inv hsrc]
    exact hyW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  refine ⟨ε / 2, half_pos hε, fun j s hs hjs hd => hcol j s hs ?_⟩
  have h1 : e (p (c j s)) ∈ e.symm ⁻¹' W := hball (Metric.mem_ball.2 (by linarith))
  rwa [mem_preimage, e.left_inv hjs] at h1

/-- **A standard chart at a given crossing, over a given neighbourhood.**  Let the centre lines
of a system of germs of bands along closed curves and arcs have regular shadows, continuous on
the unit interval, and let two different parameter points in the interior of their windows have
the same shadow.  Then in some fibre chart the centre lines are standard at this crossing, the
first parameter on the upper strand and the second on the lower strand, the parameters of the
two strands lie in the interior of their windows, and for every neighbourhood `U` of the
crossing the chart can be chosen so that its square `|x| ≤ 4`, `|y| ≤ 4` lies over `U`.
Nothing is moved: the chart is a fibre chart at the crossing followed by a map of `ℝ³` over a
diffeomorphism of the plane which carries the two coordinate axes, near the origin, to the
shadows of the two branches, and which on every vertical line is affine; the scale of the
diffeomorphism is small. -/
theorem exists_isStandardCoresOn_near [T2Space F] (hp : IsFibred o p)
    (hg : IsGermSystem I g per)
    (hcont : ∀ x, ContinuousOn (fun σ => p (g x (σ, 0))) (Icc 0 1))
    (hreg : IsRegularOverOn o p (fun x σ => g x (σ, 0)) per univ) {i₁ i₂ : Fin N} {s₁ s₂ : ℝ}
    (hs₁ : window per i₁ ∈ 𝓝 s₁) (hs₂ : window per i₂ ∈ 𝓝 s₂)
    (h12 : p (g i₁ (s₁, 0)) = p (g i₂ (s₂, 0))) (hne : ¬ SameParam per i₁ i₂ s₁ s₂)
    {U : Set F} (hU : U ∈ 𝓝 (p (g i₁ (s₁, 0)))) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 3) → M) (c₁ c₂ : ℝ),
      IsStandardCoresOn o p (fun x σ => g x (σ, 0)) per e φ i₁ i₂ s₁ c₁ s₂ c₂ ∧
        (∀ x ∈ Icc (-4 : ℝ) 4, window per i₁ ∈ 𝓝 (s₁ + c₁ * x)) ∧
        (∀ y ∈ Icc (-4 : ℝ) 4, window per i₂ ∈ 𝓝 (s₂ + c₂ * y)) ∧
        ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 → |q 1| ≤ 4 → p (φ q) ∈ U := by
  set c : Fin N → ℝ → M := fun x σ => g x (σ, 0) with hcdef
  have hw₁ : s₁ ∈ window per i₁ := mem_of_mem_nhds hs₁
  have hw₂ : s₂ ∈ window per i₂ := mem_of_mem_nhds hs₂
  have hsame : ∀ x σ σ', SameParam per x x σ σ' → c x σ = c x σ' :=
    fun x σ σ' h => hg.apply_eq_of_sameParam h 0
  -- smoothness and interior points at the parameters in the interior of the windows
  have hsm : ∀ x σ, window per x ∈ 𝓝 σ → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (c x) σ := by
    intro x σ hσ
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (g x) (σ, 0) :=
      hg.contMDiffAt x σ (mem_of_mem_nhds hσ) (window_mem_nhds_iff.1 hσ)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) σ :=
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    exact ContMDiffAt.comp σ (g := g x) h1 h2
  have hint : ∀ x σ, window per x ∈ 𝓝 σ → I.IsInteriorPoint (c x σ) := fun x σ hσ =>
    hg.isInteriorPoint x σ (mem_of_mem_nhds hσ) (window_mem_nhds_iff.1 hσ)
  have hwopen : ∀ x, IsOpen {σ : ℝ | window per x ∈ 𝓝 σ} := fun x => by
    have : {σ : ℝ | window per x ∈ 𝓝 σ} = interior (window per x) := by
      ext σ
      exact mem_interior_iff_mem_nhds.symm
    rw [this]
    exact isOpen_interior
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp _ (hint i₁ s₁ hs₁)
  have hsrc₂ : p (c i₂ s₂) ∈ e.source := h12 ▸ hsrc
  -- the two branches in the chart, as smooth curves of `ℝ³`
  have hbranch : ∀ (i : Fin N) (s : ℝ), window per i ∈ 𝓝 s → p (c i s) ∈ e.source →
      ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ γ ∧
        ∀ x, |x| ≤ r → window per i ∈ 𝓝 (s + x) ∧ ψ (γ x) = c i (s + x) ∧
          Reidemeister.shadowL (γ x) = e (p (c i (s + x))) := by
    intro i s hsw hs
    have hA : IsOpen {x : ℝ | window per i ∈ 𝓝 (s + x)} :=
      (hwopen i).preimage (continuous_const.add continuous_id)
    have hcA : ContinuousOn (fun x : ℝ => c i (s + x)) {x : ℝ | window per i ∈ 𝓝 (s + x)} :=
      fun x hx => ((hsm i (s + x) hx).continuousAt.comp
        (continuous_const.add continuous_id).continuousAt).continuousWithinAt
    have hU : IsOpen ({x : ℝ | window per i ∈ 𝓝 (s + x)} ∩
        (fun x : ℝ => c i (s + x)) ⁻¹' range ψ) :=
      hcA.isOpen_inter_preimage hA hψ.isOpen_range
    have h0 : (0 : ℝ) ∈ {x : ℝ | window per i ∈ 𝓝 (s + x)} ∩
        (fun x : ℝ => c i (s + x)) ⁻¹' range ψ := by
      refine ⟨by simpa using hsw, ?_⟩
      rw [mem_preimage, add_zero]
      exact hψ.mem_range _ (hint i s hsw) hs
    obtain ⟨γ, r, hr, hγ, heq⟩ := exists_contDiff_eq_of_abs_le hU h0
      fun x hx => (hψ.deriv_chart_shadow (σ := fun x => c i (s + x))
        (ContMDiffAt.comp x (g := c i) (hsm i (s + x) hx.1)
          (contMDiff_const.add contMDiff_id).contMDiffAt) hx.2).1
    refine ⟨γ, r, hr, hγ, fun x hx => ?_⟩
    obtain ⟨hxU, hgx⟩ := heq x hx
    rw [hgx]
    exact ⟨hxU.1, hψ.apply_fibreInv hxU.2, (hψ.chart_proj_fibreInv hxU.2).symm⟩
  obtain ⟨g₁, r₁, hr₁, hg₁, hb₁⟩ := hbranch i₁ s₁ hs₁ hsrc
  obtain ⟨g₂, r₂, hr₂, hg₂, hb₂⟩ := hbranch i₂ s₂ hs₂ hsrc₂
  have hb₁0 := (hb₁ 0 (by simpa using hr₁.le)).2
  have hb₂0 := (hb₂ 0 (by simpa using hr₂.le)).2
  rw [add_zero] at hb₁0 hb₂0
  -- the shadows of the two branches, and their straightening
  have hσ₁ : ContDiff ℝ ∞ fun x => Reidemeister.shadowL (g₁ x) :=
    Reidemeister.shadowL.contDiff.comp hg₁
  have hσ₂ : ContDiff ℝ ∞ fun x => Reidemeister.shadowL (g₂ x) :=
    Reidemeister.shadowL.contDiff.comp hg₂
  have h0 : Reidemeister.shadowL (g₁ 0) = Reidemeister.shadowL (g₂ 0) := by
    rw [hb₁0.2, hb₂0.2, h12]
  have hderiv : ∀ (i : Fin N) (s : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r →
      (∀ x, |x| ≤ r → window per i ∈ 𝓝 (s + x) ∧ ψ (γ x) = c i (s + x) ∧
        Reidemeister.shadowL (γ x) = e (p (c i (s + x)))) →
      deriv (fun x => Reidemeister.shadowL (γ x)) 0 = deriv (fun s => e (p (c i s))) s := by
    intro i s γ r hr hb
    have heq : (fun x => Reidemeister.shadowL (γ x)) =ᶠ[𝓝 0] fun x => e (p (c i (s + x))) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      exact (hb x hx.le).2.2
    rw [heq.deriv_eq, deriv_comp_const_add (fun s => e (p (c i s))) s 0, add_zero]
  have hdet : Diagram.planeDet (deriv (fun x => Reidemeister.shadowL (g₁ x)) 0)
      (deriv (fun x => Reidemeister.shadowL (g₂ x)) 0) ≠ 0 := by
    rw [hderiv i₁ s₁ g₁ r₁ hr₁ hb₁, hderiv i₂ s₂ g₂ r₂ hr₂ hb₂]
    exact Diagram.planeDet_ne_zero_of_linearIndependent
      (hreg.2.1 e ψ hψ i₁ i₂ s₁ hw₁ s₂ hw₂ (mem_univ _) hsrc h12 hne)
  obtain ⟨ψs, ρ, v₁, v₂, σ, -, -, hρ, hv₁, hv₂, hσ, hst₁, hst₂⟩ :=
    Diagram.exists_diffeomorph_family_straighten hσ₁ hσ₂ h0 hdet
  have hσσ : σ * σ = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 hσ with h | h <;> rw [h] <;> norm_num
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = Reidemeister.shadowL (g₁ 0) := ⟨_, rfl⟩
  rw [← ha₀] at hst₁ hst₂
  have ha₀e : a₀ = e (p (c i₁ s₁)) := ha₀.trans hb₁0.2
  have hDa : ψs 1 a₀ = a₀ := by
    have h := hst₁ 0 (by simpa using hρ.le)
    rw [← ha₀, mul_zero] at h
    rw [h]
    have hz : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i
      fin_cases i <;> simp
    rw [hz, add_zero]
  have hDsa : (ψs 1).symm a₀ = a₀ := by
    rw [← hDa, (ψs 1).symm_apply_apply, hDa]
  -- the scale
  obtain ⟨δ, hδ, hδ₁, hδ₂, hδρ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₁ ∧ δ ≤ r₂ ∧ δ ≤ ρ :=
    ⟨min (min r₁ r₂) ρ, lt_min (lt_min hr₁ hr₂) hρ, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨rc, hrc, hcol⟩ := hreg.exists_pos_column hsame hcont hψ hw₁ hw₂ hsrc h12 hne hδ
  obtain ⟨η, hη, hηD⟩ := Metric.continuousAt_iff.1
    ((ψs 1).symm.continuous.continuousAt (x := a₀)) rc hrc
  rw [hDsa] at hηD
  -- the points of the plane near `a₀` lie over the neighbourhood `U`
  obtain ⟨θ, hθ, hθU⟩ : ∃ θ : ℝ, 0 < θ ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), dist w a₀ < θ → e.symm ((ψs 1).symm w) ∈ U := by
    have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) => e.symm ((ψs 1).symm w)) a₀ :=
      (hψ.continuous_symm.comp (ψs 1).symm.continuous).continuousAt
    have hval : e.symm ((ψs 1).symm a₀) = p (c i₁ s₁) := by rw [hDsa, ha₀e, e.left_inv hsrc]
    have hmem : (fun w : EuclideanSpace ℝ (Fin 2) => e.symm ((ψs 1).symm w)) ⁻¹' U ∈ 𝓝 a₀ :=
      hcont.preimage_mem_nhds (by rw [hval]; exact hU)
    obtain ⟨θ, hθ, hball⟩ := Metric.mem_nhds_iff.1 hmem
    exact ⟨θ, hθ, fun w hw => hball (Metric.mem_ball.2 hw)⟩
  obtain ⟨l, hl, hl₁, hl₂, hlη, hlθ⟩ : ∃ l : ℝ, 0 < l ∧ 4 * l ≤ δ * v₁ ∧ 4 * l ≤ δ * v₂ ∧
      8 * l < η ∧ 8 * l < θ := by
    refine ⟨min (δ * v₁ / 4) (min (δ * v₂ / 4) (min (η / 16) (θ / 16))), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
        (by positivity)))
    · linarith [min_le_left (δ * v₁ / 4) (min (δ * v₂ / 4) (min (η / 16) (θ / 16)))]
    · linarith [(min_le_right (δ * v₁ / 4) (min (δ * v₂ / 4) (min (η / 16) (θ / 16)))).trans
        (min_le_left _ _)]
    · linarith [((min_le_right (δ * v₁ / 4) (min (δ * v₂ / 4) (min (η / 16) (θ / 16)))).trans
        (min_le_right _ _)).trans (min_le_left _ _)]
    · linarith [((min_le_right (δ * v₁ / 4) (min (δ * v₂ / 4) (min (η / 16) (θ / 16)))).trans
        (min_le_right _ _)).trans (min_le_right _ _)]
  -- the map of the plane, the slope and the height function
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = (g₁ 0 2 - g₂ 0 2) / 2 := ⟨_, rfl⟩
  have hβ : β ≠ 0 := by
    rw [hβdef]
    intro h
    have h2 : g₁ 0 2 = g₂ 0 2 := by linarith
    have hgg : g₁ 0 = g₂ 0 := by
      ext i
      fin_cases i
      · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h0
      · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h0
      · exact h2
    have hcc : c i₁ s₁ = c i₂ s₂ := by rw [← hb₁0.1, ← hb₂0.1, hgg]
    exact hne (hg.sameParam i₁ i₂ s₁ hw₁ s₂ hw₂ hcc)
  obtain ⟨k, hkdef⟩ : ∃ k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      k = fun z => (ψs 1).symm (a₀ + l • z) := ⟨_, rfl⟩
  obtain ⟨k', hk'def⟩ : ∃ k' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      k' = fun w => l⁻¹ • (ψs 1 w - a₀) := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : EuclideanSpace ℝ (Fin 2) → ℝ,
      α = fun z => g₁ (l * z 0 / v₁) 2 - β * hill (z 0) +
        (g₂ (σ * l * z 1 / v₂) 2 + β * hill (z 1)) - (g₁ 0 2 - β) := ⟨_, rfl⟩
  have hk : ContDiff ℝ ∞ k := by
    rw [hkdef]
    exact (ψs 1).symm.contDiff.comp (contDiff_const.add (contDiff_id.const_smul l))
  have hk' : ContDiff ℝ ∞ k' := by
    rw [hk'def]
    exact ((ψs 1).contDiff.sub contDiff_const).const_smul l⁻¹
  have hkk' : ∀ z, k' (k z) = z := by
    intro z
    rw [hkdef, hk'def]
    simp only [Diffeomorph.apply_symm_apply, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hl.ne', one_smul]
  have hk'k : ∀ w, k (k' w) = w := by
    intro w
    rw [hkdef, hk'def]
    simp only [smul_smul, mul_inv_cancel₀ hl.ne', one_smul, add_sub_cancel,
      Diffeomorph.symm_apply_apply]
  have hcoord : ∀ j : Fin 2, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have hthird : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ γ →
      ContDiff ℝ ∞ fun x => γ x 2 := fun hγ => contDiff_euclidean.1 hγ 2
  have hα : ContDiff ℝ ∞ α := by
    rw [hαdef]
    exact ((((hthird hg₁).comp ((contDiff_const.mul (hcoord 0)).div_const v₁)).sub
      (contDiff_const.mul (contDiff_hill.comp (hcoord 0)))).add
      (((hthird hg₂).comp ((contDiff_const.mul (hcoord 1)).div_const v₂)).add
        (contDiff_const.mul (contDiff_hill.comp (hcoord 1))))).sub contDiff_const
  have hα_apply : ∀ a b : ℝ, α !₂[a, b] = g₁ (l * a / v₁) 2 - β * hill a +
      (g₂ (σ * l * b / v₂) 2 + β * hill b) - (g₁ 0 2 - β) := by
    intro a b
    rw [hαdef]
    simp
  obtain ⟨τ, e', hτ, hchart⟩ := hψ.exists_comp_fibreShift hk hk' hkk' hk'k hα hβ
  have hττ : τ * τ = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 hτ with h | h <;> rw [h] <;> norm_num
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hττ; norm_num at hττ
  have hhillτ : ∀ y : ℝ, hill (τ * y) = hill y := by
    intro y
    rcases (abs_eq (zero_le_one' ℝ)).1 hτ with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, hill_neg]
  -- the two strands in the new chart
  have hϑ₁ : ∀ x : ℝ, |x| ≤ 4 → |l * x / v₁| ≤ δ := by
    intro x hx
    rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos hv₁, div_le_iff₀ hv₁]
    nlinarith
  have hϑ₂ : ∀ y : ℝ, |y| ≤ 4 → |σ * τ * l * y / v₂| ≤ δ := by
    intro y hy
    rw [abs_div, abs_mul, abs_mul, abs_mul, hσ, hτ, abs_of_pos hl, abs_of_pos hv₂,
      div_le_iff₀ hv₂]
    nlinarith
  have hover : ∀ x : ℝ, |x| ≤ 4 → ψ (fibreShift k α β !₂[x, 0, hill x]) =
      c i₁ (s₁ + l / v₁ * x) := by
    intro x hx
    have hϑ := hϑ₁ x hx
    have hD := hst₁ (l * x / v₁) (hϑ.trans hδρ)
    have hkx : k !₂[x, 0] = Reidemeister.shadowL (g₁ (l * x / v₁)) := by
      rw [hkdef]
      change (ψs 1).symm (a₀ + l • (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))) = _
      have e1 : a₀ + l • (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) =
          a₀ + !₂[v₁ * (l * x / v₁), 0] := by
        congr 1
        ext i
        fin_cases i
        · simp
          field_simp
        · simp
      rw [e1, ← hD, (ψs 1).symm_apply_apply]
    have hpt : fibreShift k α β !₂[x, 0, hill x] = g₁ (l * x / v₁) := by
      ext i
      fin_cases i
      · simp [fibreShift, hkx]
      · simp [fibreShift, hkx]
      · simp [fibreShift, hα_apply, hill_zero, hβdef]
        ring
    rw [hpt, (hb₁ _ (hϑ.trans hδ₁)).2.1]
    congr 2
    ring
  have hunder : ∀ y : ℝ, |y| ≤ 4 → ψ (fibreShift k α β !₂[0, τ * y, -hill y]) =
      c i₂ (s₂ + σ * τ * l / v₂ * y) := by
    intro y hy
    have hϑ := hϑ₂ y hy
    have hD := hst₂ (σ * τ * l * y / v₂) (hϑ.trans hδρ)
    have e2 : σ * v₂ * (σ * τ * l * y / v₂) = l * (τ * y) := by
      have h : σ * v₂ * (σ * τ * l * y / v₂) = σ * σ * (τ * l * y) := by
        field_simp
      rw [h, hσσ]
      ring
    have hky : k !₂[0, τ * y] = Reidemeister.shadowL (g₂ (σ * τ * l * y / v₂)) := by
      rw [hkdef]
      change (ψs 1).symm (a₀ + l • (!₂[0, τ * y] : EuclideanSpace ℝ (Fin 2))) = _
      have e1 : a₀ + l • (!₂[0, τ * y] : EuclideanSpace ℝ (Fin 2)) =
          a₀ + !₂[0, σ * v₂ * (σ * τ * l * y / v₂)] := by
        congr 1
        ext i
        fin_cases i
        · simp
        · simp [e2]
      rw [e1, ← hD, (ψs 1).symm_apply_apply]
    have hpt : fibreShift k α β !₂[0, τ * y, -hill y] = g₂ (σ * τ * l * y / v₂) := by
      ext i
      fin_cases i
      · simp [fibreShift, hky]
      · simp [fibreShift, hky]
      · have e3 : σ * l * (τ * y) / v₂ = σ * τ * l * y / v₂ := by ring
        simp [fibreShift, hα_apply, hill_zero, hhillτ, e3]
    rw [hpt, (hb₂ _ (hϑ.trans hδ₂)).2.1]
    congr 2
    ring
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσσ; norm_num at hσσ
  have hφ : ∀ q : EuclideanSpace ℝ (Fin 3),
      p (ψ (fibreShift k α β !₂[q 0, τ * q 1, q 2])) = e.symm (k !₂[q 0, τ * q 1]) := by
    intro q
    rw [hψ.proj, shadow_fibreShift]
    simp
  have hvec3 : ∀ a b d : ℝ,
      (!₂[(!₂[a, b, d] : EuclideanSpace ℝ (Fin 3)) 0,
        τ * (!₂[a, b, d] : EuclideanSpace ℝ (Fin 3)) 1,
        (!₂[a, b, d] : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) =
        !₂[a, τ * b, d] := by
    intro a b d
    ext j
    fin_cases j <;> simp
  have hnorm : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 → |q 1| ≤ 4 →
      ‖(!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 8 := by
    intro q hq0 hq1
    have hsplit : (!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2)) =
        !₂[q 0, 0] + !₂[0, τ * q 1] := by
      ext j
      fin_cases j <;> simp
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [Diagram.norm_vec_zero_right, Diagram.norm_vec_zero_left, abs_mul, hτ, one_mul]
    linarith
  have hwin₁ : ∀ x ∈ Icc (-4 : ℝ) 4, window per i₁ ∈ 𝓝 (s₁ + l / v₁ * x) := by
    intro x hx
    have h := (hb₁ _ ((hϑ₁ x (abs_le.2 hx)).trans hδ₁)).1
    have e1 : s₁ + l * x / v₁ = s₁ + l / v₁ * x := by ring
    rwa [e1] at h
  have hwin₂ : ∀ y ∈ Icc (-4 : ℝ) 4, window per i₂ ∈ 𝓝 (s₂ + σ * τ * l / v₂ * y) := by
    intro y hy
    have h := (hb₂ _ ((hϑ₂ y (abs_le.2 hy)).trans hδ₂)).1
    have e1 : s₂ + σ * τ * l * y / v₂ = s₂ + σ * τ * l / v₂ * y := by ring
    rwa [e1] at h
  refine ⟨e', _, l / v₁, σ * τ * l / v₂, ⟨hchart, (div_pos hl hv₁).ne',
    div_ne_zero (mul_ne_zero (mul_ne_zero hσ0 hτ0) hl.ne') hv₂.ne',
    fun x hx => ⟨mem_of_mem_nhds (hwin₁ x hx), ?_⟩,
    fun y hy => ⟨mem_of_mem_nhds (hwin₂ y hy), ?_⟩, fun i s hsw q hq0 hq1 hpq => ?_⟩,
    hwin₁, hwin₂, fun q hq0 hq1 => ?_⟩
  · show c i₁ _ = ψ (fibreShift k α β _)
    rw [hvec3, mul_zero]
    exact (hover x (abs_le.2 hx)).symm
  · show c i₂ _ = ψ (fibreShift k α β _)
    rw [hvec3]
    exact (hunder y (abs_le.2 hy)).symm
  · have hpq' : p (c i s) = e.symm (k !₂[q 0, τ * q 1]) := hpq.trans (hφ q)
    have htar : k !₂[q 0, τ * q 1] ∈ e.target := by
      rw [hψ.target_eq]
      trivial
    have hs : p (c i s) ∈ e.source := by
      rw [hpq']
      exact e.map_target htar
    have hw : e (p (c i s)) = k !₂[q 0, τ * q 1] := by rw [hpq', e.right_inv htar]
    have hnorm := hnorm q hq0 hq1
    have hdist : dist (e (p (c i s))) (e (p (c i₁ s₁))) ≤ rc := by
      rw [hw, ← ha₀e, hkdef]
      refine (hηD ?_).le
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
      have h8 : l * ‖(!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ l * 8 :=
        mul_le_mul_of_nonneg_left hnorm hl.le
      linarith
    have hDw : ∀ w : EuclideanSpace ℝ (Fin 2), w = k !₂[q 0, τ * q 1] →
        ψs 1 w = a₀ + l • (!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2)) := by
      intro w hw'
      rw [hw', hkdef]
      exact (ψs 1).apply_symm_apply _
    rcases hcol i s hsw hs hdist with ⟨rfl, s', hs's, hm⟩ | ⟨rfl, s', hs's, hm⟩
    · left
      have hper : c i s = c i (s₁ + (s' - s₁)) := by
        rw [← hsame i s' s hs's]
        congr 1
        ring
      have hsh := (hb₁ _ (hm.le.trans hδ₁)).2.2
      rw [← hper, hw] at hsh
      have hvec : (!₂[v₁ * (s' - s₁), 0] : EuclideanSpace ℝ (Fin 2)) =
          l • (!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2)) :=
        add_left_cancel ((hst₁ _ (hm.le.trans hδρ)).symm.trans (hDw _ hsh))
      have e0 : v₁ * (s' - s₁) = l * q 0 := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hvec
      have e1 : (0 : ℝ) = l * (τ * q 1) := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hvec
      have hq1' : q 1 = 0 := by
        rcases mul_eq_zero.1 e1.symm with h | h
        · exact absurd h hl.ne'
        · exact (mul_eq_zero.1 h).resolve_left hτ0
      refine ⟨hq1', ?_⟩
      show c i s = ψ (fibreShift k α β _)
      rw [hvec3, mul_zero, hover (q 0) hq0, hper]
      congr 2
      field_simp
      linarith
    · right
      have hper : c i s = c i (s₂ + (s' - s₂)) := by
        rw [← hsame i s' s hs's]
        congr 1
        ring
      have hsh := (hb₂ _ (hm.le.trans hδ₂)).2.2
      rw [← hper, hw] at hsh
      have hvec : (!₂[0, σ * v₂ * (s' - s₂)] : EuclideanSpace ℝ (Fin 2)) =
          l • (!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2)) :=
        add_left_cancel ((hst₂ _ (hm.le.trans hδρ)).symm.trans (hDw _ hsh))
      have e0 : (0 : ℝ) = l * q 0 := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hvec
      have e1 : σ * v₂ * (s' - s₂) = l * (τ * q 1) := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hvec
      have hq0' : q 0 = 0 := (mul_eq_zero.1 e0.symm).resolve_left hl.ne'
      refine ⟨hq0', ?_⟩
      show c i s = ψ (fibreShift k α β _)
      have hpar : (s' - s₂) * v₂ = σ * τ * l * q 1 := by
        linear_combination σ * e1 - v₂ * (s' - s₂) * hσσ
      rw [hvec3, hunder (q 1) hq1, hper]
      congr 2
      rw [div_mul_eq_mul_div, eq_div_iff hv₂.ne']
      exact hpar
  · rw [hφ q, hkdef]
    refine hθU _ ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
    have h8 : l * ‖(!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ l * 8 :=
      mul_le_mul_of_nonneg_left (hnorm q hq0 hq1) hl.le
    linarith

end Germs

/-! ### Relative band germs -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

/-- **A standard chart at a crossing of a relative band germ.**  At a crossing of the shadows of
the centre lines of a relative band germ with regular shadows, at two parameters in the interior
of their windows, there is a fibre chart in which the centre lines are standard, whose origin
lies over the crossing and whose square `|x| ≤ 4`, `|y| ≤ 4` lies over a given neighbourhood of
the crossing. -/
theorem IsRelBandGerm.exists_isStandardCoresOn_near (hba : IsRelBandGerm I s χ δ b a)
    (hp : IsSmoothlyFibred o p) (hpc : Continuous p)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    {x₁ x₂ : Fin (n + m)} {σ₁ σ₂ : ℝ} (hσ₁ : window (relPer n m) x₁ ∈ 𝓝 σ₁)
    (hσ₂ : window (relPer n m) x₂ ∈ 𝓝 σ₂)
    (h12 : p (relGerm b a x₁ (σ₁, 0)) = p (relGerm b a x₂ (σ₂, 0)))
    (hne : ¬ SameParam (relPer n m) x₁ x₂ σ₁ σ₂) {U : Set F}
    (hU : U ∈ 𝓝 (p (relGerm b a x₁ (σ₁, 0)))) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 3) → W) (y₁ y₂ : Fin (n + m)) (t₁ c₁ t₂ c₂ : ℝ),
      IsStandardCoresOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) e φ y₁ y₂ t₁ c₁ t₂ c₂ ∧
      p (φ 0) = p (relGerm b a x₁ (σ₁, 0)) ∧
      ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 → |q 1| ≤ 4 → p (φ q) ∈ U := by
  obtain ⟨e, φ, c₁, c₂, hstd, -, -, hsq⟩ := RelFibred.exists_isStandardCoresOn_near hp.1
    hba.isGermSystem
    (fun x => hpc.comp_continuousOn ((hba.continuousOn_core x).mono (Icc_subset_window _ _)))
    hreg hσ₁ hσ₂ h12 hne hU
  refine ⟨e, φ, x₁, x₂, σ₁, c₁, σ₂, c₂, hstd, ?_, hsq⟩
  have h0 := (hstd.strand_over 0 ⟨by norm_num, by norm_num⟩).2
  rw [mul_zero, add_zero] at h0
  rw [h0, hstd.chart.proj, hstd.chart.proj]
  simp

end Skein.RelFibred
