/-
The word of a line is unique.
-/
import Canon.Lemmas.TQFT.Defect.FoldingWord
import Canon.Lemmas.TQFT.Defect.SignedLift
import Canon.Lemmas.TQFT.Defect.StarCylinder
import Canon.Lemmas.TQFT.Defect.StarTransitions

/-!
# The word of a line is unique

A chart of a stratification of space from a star cylinder reads a word at each line. Inside, the
strata are a line, the pages of a book and the rest, so the change between two such charts is a
star chart of the book of the first, and the transition theorems for star charts apply. A mirror
accounts for charts that reverse the orientation.

* `OrientedStratification.IsFolding.unique`: a line has one word if the labels are constant on the
  strata.
-/

open Set Filter Topology SignedModel OrientedStratified OrientedStratified.Stratification
  StratifiedModel
open OrientedStratified.Stratification.Book (polar continuous_polar onPage_iff isOpen_inWedge
  onPageAt_congr_wedge index index_congr)
open scoped ContDiff Manifold

noncomputable section

universe u

namespace OrientedStratification

/-- The product of the standard basis. -/
private def vol (j : ℕ) : ExteriorAlgebra ℝ (Fin j → ℝ) :=
  ExteriorAlgebra.ιMulti ℝ j (Pi.basisFun ℝ (Fin j))

variable {L : ℕ → Type u} {s : OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ)}

/-- The map `φ` is an immersion at `v` whose frame has the sign `σ` for the orientation of the
stratum. -/
private structure HasFrame (s : OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ)) {j : ℕ}
    (φ : (Fin j → ℝ) → Fin 3 → ℝ) (σ : ℤˣ) (v : Fin j → ℝ) : Prop where
  contDiffAt : ContDiffAt ℝ ∞ φ v
  injective : Function.Injective (fderiv ℝ φ v)
  orient : ∃ c : ℝ, 0 < c ∧ s.orient (φ v) =
    (c * sign σ) • ExteriorAlgebra.map (fderiv ℝ φ v).toLinearMap (vol j)

private theorem HasFrame.change {j : ℕ} {φ φ' : (Fin j → ℝ) → Fin 3 → ℝ} {σ σ' : ℤˣ}
    {v : Fin j → ℝ} {k : (Fin j → ℝ) → Fin j → ℝ} (h : s.HasFrame φ σ v)
    (h' : s.HasFrame φ' σ' (k v)) (hk : ContinuousAt k v) (heq : φ' ∘ k =ᶠ[𝓝 v] φ) :
    ContDiffAt ℝ ∞ k v ∧ 0 < sign (σ * σ') * (fderiv ℝ k v).det := by
  have hks := contDiffAt_of_comp_immersion h.contDiffAt h'.contDiffAt h'.injective hk heq
  refine ⟨hks, ?_⟩
  have hcomp : (fderiv ℝ φ' (k v)).comp (fderiv ℝ k v) = fderiv ℝ φ v := by
    rw [← fderiv_comp v (h'.contDiffAt.differentiableAt (by simp)) (hks.differentiableAt (by simp))]
    exact heq.fderiv_eq
  obtain ⟨c, hc, ho⟩ := h.orient
  obtain ⟨c', hc', ho'⟩ := h'.orient
  rw [show φ' (k v) = φ v from heq.self_of_nhds, ho, ← hcomp, ContinuousLinearMap.toLinearMap_comp,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, vol, ExteriorAlgebra.map_ιMulti_eq_det_smul,
    map_smul, smul_smul] at ho'
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ φ' (k v)).toLinearMap
    (LinearMap.ker_eq_bot.2 h'.injective)
  have h0 : ExteriorAlgebra.map (fderiv ℝ φ' (k v)).toLinearMap
      (ExteriorAlgebra.ιMulti ℝ j (Pi.basisFun ℝ (Fin j))) ≠ 0 :=
    (map_ne_zero_iff _ (ExteriorAlgebra.map_injective ⟨G, hG⟩)).2
      (ExteriorAlgebra.ιMulti_basis_ne_zero _)
  have h1 : c * sign σ * (fderiv ℝ k v).det = c' * sign σ' := smul_left_injective ℝ h0 ho'
  rw [sign_mul]
  have h2 : c * (sign σ * sign σ' * (fderiv ℝ k v).det) = c' := by
    linear_combination sign σ' * h1 + c' * SignedModel.sign_mul_self σ'
  exact (mul_pos_iff_of_pos_left hc).1 (h2 ▸ hc')

/-- A chart in which the strata are a line, the pages of a book and the rest, with the signs `η`,
`ε`, `ζ` for the frames (up), (outward, up) and the standard one, and with the labels `T` of the
pages and `B` of the rest when there is no page. -/
private structure IsBookChart (s : OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ)) {p : ℕ}
    (ε : Fin p → ℤˣ) (η ζ : ℤˣ) (T : Fin p → Σ j, L j) (B : Σ j, L j)
    (Φ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)) : Prop where
  line_iff : ∀ y ∈ Φ.source, (s.label (Φ y)).1 = 1 ↔ y 0 = 0 ∧ y 1 = 0
  sheet_iff : ∀ y ∈ Φ.source, (s.label (Φ y)).1 = 2 ↔ ∃ α : Fin p, OnPage α y
  bulk_iff : ∀ y ∈ Φ.source, (s.label (Φ y)).1 = 3 ↔
    ¬(y 0 = 0 ∧ y 1 = 0) ∧ ∀ α : Fin p, ¬ OnPage α y
  line : ∀ v : Fin 1 → ℝ, ![0, 0, v 0] ∈ Φ.source → s.HasFrame (fun v => Φ ![0, 0, v 0]) η v
  sheet : ∀ (α : Fin p) (v : Fin 2 → ℝ), 0 < v 0 → polar (v 0) (pageAngle α) (v 1) ∈ Φ.source →
    s.HasFrame (fun v => Φ (polar (v 0) (pageAngle α) (v 1))) (ε α) v
  bulk : ∀ y ∈ Φ.source, (s.label (Φ y)).1 = 3 → s.HasFrame Φ ζ y
  sheet_label : ∀ α, ∀ y ∈ Φ.source, OnPage α y → s.label (Φ y) = T α
  bulk_label : p = 0 → ∀ y ∈ Φ.source, ¬(y 0 = 0 ∧ y 1 = 0) → s.label (Φ y) = B

/-- The points off the line and the pages of a book are dense. -/
private theorem dense_bulk (p : ℕ) :
    Dense {a : Fin 3 → ℝ | ¬(a 0 = 0 ∧ a 1 = 0) ∧ ∀ α : Fin p, ¬ OnPage α a} := by
  have hd : Dense (range (pageEmb 0) ∪ ⋃ α : Fin p, range (pageEmb (pageAngle α)))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    have h1 : ∀ φ, dimH (range (pageEmb φ)) ≤ 2 := fun φ => by
      simpa using (pageEmb φ).contDiff.dimH_range_le
    rw [dimH_union, dimH_iUnion]
    refine lt_of_le_of_lt (sup_le (h1 0) (iSup_le fun α => h1 _)) ?_
    simp
    norm_num
  refine hd.mono ?_
  intro a ha
  refine ⟨fun h0 => ha (.inl ⟨![0, a 2], ?_⟩), fun α ⟨r, _, h0, h1⟩ =>
    ha (.inr (mem_iUnion.2 ⟨α, ![r, a 2], ?_⟩))⟩
  · ext i
    fin_cases i <;> simp [pageEmb_apply, polar, h0.1, h0.2]
  · ext i
    fin_cases i <;> simp [pageEmb_apply, polar, h0, h1]

/-- A page is open in the union of the pages. -/
private theorem eventually_onPage {p : ℕ} {α : Fin p} {y : Fin 3 → ℝ} (h : OnPage α y) :
    ∀ᶠ z in 𝓝 y, ∀ γ : Fin p, OnPage γ z → OnPage α z := by
  filter_upwards [(isOpen_inWedge p _).mem_nhds ((onPage_iff α y).1 h).1] with z hz γ hγ
  exact (onPage_iff α z).2 (onPageAt_congr_wedge hz ((onPage_iff γ z).1 hγ))

private theorem polar_pageCoords {p : ℕ} {α : Fin p} {y : Fin 3 → ℝ} (h : OnPage α y) :
    0 < pageCoords α y 0 ∧ polar (pageCoords α y 0) (pageAngle α) (pageCoords α y 1) = y := by
  obtain ⟨r, hr, h0, h1⟩ := h
  have hr' : pageCoords α y 0 = r := by
    simp only [pageCoords, Matrix.cons_val_zero, h0, h1]
    linear_combination r * Real.sin_sq_add_cos_sq (pageAngle α)
  refine ⟨hr'.symm ▸ hr, ?_⟩
  rw [hr']
  ext i
  fin_cases i <;> simp [polar, pageCoords, h0, h1]

private theorem onPage_polar {p : ℕ} (α : Fin p) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    OnPage α (polar r (pageAngle α) z) := ⟨r, hr, rfl, rfl⟩

private theorem pageCoords_polar {p : ℕ} (α : Fin p) (r z : ℝ) :
    pageCoords α (polar r (pageAngle α) z) = ![r, z] := by
  ext i
  fin_cases i
  · simp [pageCoords, polar]
    linear_combination r * Real.sin_sq_add_cos_sq (pageAngle α)
  · simp [pageCoords, polar]

section BookChart

variable {p p' : ℕ} {ε : Fin p → ℤˣ} {ε' : Fin p' → ℤˣ} {η η' ζ ζ' : ℤˣ} {T : Fin p → Σ j, L j}
  {T' : Fin p' → Σ j, L j} {B B' : Σ j, L j} {Φ Φ' : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
  {y : Fin 3 → ℝ}

private theorem apply_trans_symm (hy : y ∈ (Φ ≫ₕ Φ'.symm).source) :
    (Φ ≫ₕ Φ'.symm) y ∈ Φ'.source ∧ Φ' ((Φ ≫ₕ Φ'.symm) y) = Φ y :=
  ⟨Φ'.map_target hy.2, Φ'.right_inv hy.2⟩

private theorem eventually_apply_trans_symm (hy : y ∈ (Φ ≫ₕ Φ'.symm).source) :
    ∀ᶠ z in 𝓝 y, z ∈ (Φ ≫ₕ Φ'.symm).source ∧ (Φ ≫ₕ Φ'.symm) z ∈ Φ'.source ∧
      Φ' ((Φ ≫ₕ Φ'.symm) z) = Φ z :=
  ((Φ ≫ₕ Φ'.symm).open_source.eventually_mem hy).mono fun _ hz => ⟨hz, apply_trans_symm hz⟩

private theorem IsBookChart.bulk_change (h : s.IsBookChart ε η ζ T B Φ)
    (h' : s.IsBookChart ε' η' ζ T' B' Φ') (hy : y ∈ (Φ ≫ₕ Φ'.symm).source)
    (hb : (s.label (Φ y)).1 = 3) : ContDiffAt ℝ ∞ (Φ ≫ₕ Φ'.symm) y ∧
      0 < sign (ζ * ζ) * (fderiv ℝ (Φ ≫ₕ Φ'.symm) y).det := by
  obtain ⟨h1, h2⟩ := apply_trans_symm hy
  exact (h.bulk y hy.1 hb).change (h'.bulk _ h1 (h2 ▸ hb)) ((Φ ≫ₕ Φ'.symm).continuousAt hy)
    ((eventually_apply_trans_symm hy).mono fun z hz => hz.2.2)

/-- The change between two book charts with bulk of one sign preserves orientation. -/
private theorem IsBookChart.isOrientationPreservingAt (h : s.IsBookChart ε η ζ T B Φ)
    (h' : s.IsBookChart ε' η' ζ T' B' Φ') (hy : y ∈ (Φ ≫ₕ Φ'.symm).source) :
    IsOrientationPreservingAt (Φ ≫ₕ Φ'.symm) y := by
  set g := Φ ≫ₕ Φ'.symm with hg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 g.open_source y hy
  obtain ⟨a, ha, hay⟩ := (dense_bulk p).exists_dist_lt y (show 0 < r / 3 by linarith)
  have hsub : Metric.ball a (2 * (r / 3)) ⊆ g.source :=
    (Metric.ball_subset_ball' (by rw [dist_comm]; linarith)).trans hball
  have has : a ∈ g.source := hsub (Metric.mem_ball_self (by linarith))
  obtain ⟨h1, h2⟩ := h.bulk_change h' has ((h.bulk_iff a has.1).2 ha)
  rw [Int.units_mul_self, sign_one, one_mul] at h2
  exact (isOrientationPreservingAt_of_hasFDerivAt (h1.differentiableAt (by simp)).hasFDerivAt
    ((g.open_source.eventually_mem has).mono fun z hz => g.continuousAt hz) h2).of_injOn
    (fun z hz => (g.continuousAt (hsub hz)).continuousWithinAt) (g.injOn.mono hsub)
    (Metric.mem_ball.2 hay)

/-- Along the line the change between two book charts is smooth of sign `η * η'`. -/
private theorem IsBookChart.line_change (h : s.IsBookChart ε η ζ T B Φ)
    (h' : s.IsBookChart ε' η' ζ T' B' Φ') {v : Fin 1 → ℝ}
    (hv : ![0, 0, v 0] ∈ (Φ ≫ₕ Φ'.symm).source) :
    ContDiffAt ℝ ∞ (fun v : Fin 1 → ℝ => ![(Φ ≫ₕ Φ'.symm) ![0, 0, v 0] 2]) v ∧
      0 < sign (η * η') *
        (fderiv ℝ (fun v : Fin 1 → ℝ => ![(Φ ≫ₕ Φ'.symm) ![0, 0, v 0] 2]) v).det := by
  set g := Φ ≫ₕ Φ'.symm with hg
  have hi : Continuous fun v : Fin 1 → ℝ => (![0, 0, v 0] : Fin 3 → ℝ) := by fun_prop
  have hax : ∀ z ∈ g.source, z 0 = 0 ∧ z 1 = 0 → ![0, 0, g z 2] = g z := fun z hz h0 => by
    obtain ⟨h1, h2⟩ := apply_trans_symm hz
    obtain ⟨h3, h4⟩ := (h'.line_iff _ h1).1 (h2 ▸ (h.line_iff z hz.1).2 h0)
    ext i
    fin_cases i
    exacts [h3.symm, h4.symm, rfl]
  refine (h.line v hv.1).change (k := fun v : Fin 1 → ℝ => ![g ![0, 0, v 0] 2])
    (h'.line _ ?_) ?_ ?_
  · show ![0, 0, g ![0, 0, v 0] 2] ∈ Φ'.source
    rw [hax _ hv ⟨rfl, rfl⟩]
    exact (apply_trans_symm hv).1
  · have h1 : ContinuousAt (fun v : Fin 1 → ℝ => g ![0, 0, v 0]) v :=
      ContinuousAt.comp (f := fun v : Fin 1 → ℝ => (![0, 0, v 0] : Fin 3 → ℝ)) (g.continuousAt hv)
        hi.continuousAt
    refine continuousAt_pi.2 fun i => ?_
    rw [Subsingleton.elim i 0]
    show ContinuousAt (fun v : Fin 1 → ℝ => g ![0, 0, v 0] 2) v
    exact continuousAt_pi.1 h1 2
  · filter_upwards [hi.continuousAt.eventually (g.open_source.mem_nhds hv)] with w hw
    show Φ' ![0, 0, g ![0, 0, w 0] 2] = Φ ![0, 0, w 0]
    rw [hax _ hw ⟨rfl, rfl⟩]
    exact (apply_trans_symm hw).2

/-- Along matched pages the change between two book charts is smooth of sign `ε α * ε' β`. -/
private theorem IsBookChart.sheet_change (h : s.IsBookChart ε η ζ T B Φ)
    (h' : s.IsBookChart ε' η' ζ T' B' Φ') {α : Fin p} {β : Fin p'} {v : Fin 2 → ℝ} (hv0 : 0 < v 0)
    (hv : polar (v 0) (pageAngle α) (v 1) ∈ (Φ ≫ₕ Φ'.symm).source)
    (hβ : OnPage β ((Φ ≫ₕ Φ'.symm) (polar (v 0) (pageAngle α) (v 1)))) :
    ContDiffAt ℝ ∞ (fun v : Fin 2 → ℝ =>
        pageCoords β ((Φ ≫ₕ Φ'.symm) (polar (v 0) (pageAngle α) (v 1)))) v ∧
      0 < sign (ε α * ε' β) * (fderiv ℝ (fun v : Fin 2 → ℝ =>
        pageCoords β ((Φ ≫ₕ Φ'.symm) (polar (v 0) (pageAngle α) (v 1)))) v).det := by
  set g := Φ ≫ₕ Φ'.symm with hg
  have hi : Continuous fun v : Fin 2 → ℝ => polar (v 0) (pageAngle α) (v 1) :=
    (pageEmb (pageAngle α)).continuous
  have hgc : ContinuousAt (fun v : Fin 2 → ℝ => g (polar (v 0) (pageAngle α) (v 1))) v :=
    ContinuousAt.comp (f := fun v : Fin 2 → ℝ => polar (v 0) (pageAngle α) (v 1))
      (g.continuousAt hv) hi.continuousAt
  obtain ⟨h1, h2⟩ := polar_pageCoords hβ
  refine (h.sheet α v hv0 hv.1).change
    (k := fun v : Fin 2 → ℝ => pageCoords β (g (polar (v 0) (pageAngle α) (v 1))))
    (h'.sheet β _ h1 ?_) ?_ ?_
  · rw [h2]
    exact (apply_trans_symm hv).1
  · have hc : Continuous fun z : Fin 3 → ℝ => pageCoords β z := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp [pageCoords] <;> fun_prop
    exact hc.continuousAt.comp hgc
  · filter_upwards [hi.continuousAt.eventually (g.open_source.mem_nhds hv),
      hgc.eventually (eventually_onPage hβ),
      (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hv0] with w hw hw' hw0
    obtain ⟨h3, h4⟩ := apply_trans_symm hw
    obtain ⟨γ, hγ⟩ := (h'.sheet_iff _ h3).1 (h4 ▸ (h.sheet_iff _ hw.1).2 ⟨α, onPage_polar α hw0 _⟩)
    show Φ' (polar (pageCoords β (g (polar (w 0) (pageAngle α) (w 1))) 0) (pageAngle β)
      (pageCoords β (g (polar (w 0) (pageAngle α) (w 1))) 1)) = Φ (polar (w 0) (pageAngle α) (w 1))
    rw [(polar_pageCoords (hw' γ hγ)).2]
    exact h4

/-- The change of coordinates `g` as a chart of space, with the height in the exponential. -/
private def changeChart (g : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)) :
    OpenPartialHomeomorph (Euc 3) (SignedModel (halfSpace 3)) :=
  (eucChart 3 ≫ₕ signedLift 1 g) ≫ₕ interiorChange 3

private theorem mem_changeChart_source {g : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    {y : Euc 3} : y ∈ (changeChart g).source ↔ y.ofLp ∈ g.source := by
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    exact mem_signedLift_source.1 h
  · exact fun h => ⟨⟨trivial, mem_signedLift_source.2 h⟩, trivial⟩

private theorem coords_changeChart (g : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)) (y : Euc 3) :
    coords (changeChart g) y = mapLast 2 Real.exp (g y.ofLp) := rfl

private theorem mapLast_two (v : Fin 3 → ℝ) :
    mapLast 2 Real.exp v = ![v 0, v 1, Real.exp (v 2)] := by
  ext i
  fin_cases i <;> rfl

private theorem onPage_mapLast {p : ℕ} {α : Fin p} {v : Fin 3 → ℝ} :
    OnPage α (mapLast 2 Real.exp v) ↔ OnPage α v := Iff.rfl

/-- The change between two book charts is a star chart of the book of the first. -/
private theorem IsBookChart.isStarChart (h : s.IsBookChart ε η ζ T B Φ)
    (h' : s.IsBookChart ε' η' ζ T' B' Φ') {x : Euc 3} (hx : x.ofLp ∈ (Φ ≫ₕ Φ'.symm).source)
    (h0 : x 0 = 0 ∧ x 1 = 0) : (BookSpace.strat ε η).toHalf.IsStarChart ε' η' x
      (changeChart (Φ ≫ₕ Φ'.symm)) := by
  set g := Φ ≫ₕ Φ'.symm with hg
  have hsymm : g.symm = Φ' ≫ₕ Φ.symm := by
    rw [hg, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hlift : signedLift 1 g ∈ degreeGroupoid (fullSpace 3) :=
    signedLift_mem_degreeGroupoid (fun v hv => h.isOrientationPreservingAt h' hv) fun v hv => by
      rw [hsymm]
      refine h'.isOrientationPreservingAt h ?_
      rw [← hsymm]
      exact hv
  have hline : ∀ y : Euc 3, y.ofLp ∈ g.source →
      (y ∈ (BookSpace.strat ε η).toHalf.stratum 1 ↔ g y.ofLp 0 = 0 ∧ g y.ofLp 1 = 0) :=
    fun y hy => by
      obtain ⟨h1, h2⟩ := apply_trans_symm hy
      rw [BookSpace.mem_stratum_one, ← h'.line_iff _ h1, h2]
      exact (h.line_iff _ hy.1).symm
  have hsheet : ∀ y : Euc 3, y.ofLp ∈ g.source →
      (y ∈ (BookSpace.strat ε η).toHalf.stratum 2 ↔ ∃ β : Fin p', OnPage β (g y.ofLp)) :=
    fun y hy => by
      obtain ⟨h1, h2⟩ := apply_trans_symm hy
      rw [BookSpace.mem_stratum_two, ← h'.sheet_iff _ h1, h2]
      exact (h.sheet_iff _ hy.1).symm
  have hbulk : ∀ y : Euc 3, y.ofLp ∈ g.source →
      (y ∈ (BookSpace.strat ε η).toHalf.stratum 3 ↔
        ¬(g y.ofLp 0 = 0 ∧ g y.ofLp 1 = 0) ∧ ∀ β : Fin p', ¬ OnPage β (g y.ofLp)) := fun y hy => by
    obtain ⟨h1, h2⟩ := apply_trans_symm hy
    rw [BookSpace.mem_stratum_three, ← h'.bulk_iff _ h1, h2]
    exact (h.bulk_iff _ hy.1).symm
  have hof : Continuous fun y : Euc 3 => y.ofLp := PiLp.continuous_ofLp 2 _
  refine
    { positive := ⟨MaximalAtlas.trans_mem_push _ _ (interiorChange_source 3)
        (Stratification.toHalf_mem_degreeGroupoid 3) (MaximalAtlas.trans_mem _
          (BookSpace.mem_single (eucChart 3) fun _ => mem_univ _) hlift),
        mem_changeChart_source.2 hx, fun y _ => rfl⟩
      mem_axis := (hline x hx).1 (BookSpace.mem_stratum_one.2 h0)
      line_iff := fun y hy => hline y (mem_changeChart_source.1 hy)
      sheet_iff := fun y hy => hsheet y (mem_changeChart_source.1 hy)
      bulk_iff := fun y hy => hbulk y (mem_changeChart_source.1 hy)
      line_coords := fun y hy hy1 => ?_
      sheet_coords := fun y hy β hβ => ?_
      bulk_coords := fun y hy hy3 => ?_ }
  · replace hy := mem_changeChart_source.1 hy
    have hb : (BookSpace.strat ε η).HasCoordinates 1 η (fun z => ![z 2]) y :=
      ⟨hy1, BookSpace.lineChart η, BookSpace.mem_single (BookSpace.lineChart η) fun _ => trivial,
        trivial, Eventually.of_forall fun z => ⟨rfl, funext fun i => by
          rw [Subsingleton.elim i 0]; rfl⟩⟩
    have hax : ∀ z ∈ (BookSpace.strat ε η).stratum 1, (![0, 0, z 2] : Fin 3 → ℝ) = z.ofLp :=
      fun z hz => by
        obtain ⟨h1, h2⟩ := (BookSpace.mem_stratum_one (ε := ε) (η := η)).1 hz
        ext i
        fin_cases i
        exacts [h1.symm, h2.symm, rfl]
    have hi : Continuous fun v : Fin 1 → ℝ => (![0, 0, v 0] : Fin 3 → ℝ) := by fun_prop
    have hk : ∀ᶠ v : Fin 1 → ℝ in 𝓝 ![y 2], ![0, 0, v 0] ∈ g.source :=
      hi.continuousAt.eventually (g.open_source.mem_nhds (by
        show ![0, 0, y 2] ∈ g.source
        rwa [hax y hy1]))
    refine (hb.change (σ' := η') (q' := fun z => ![g z.ofLp 2])
      (hk.mono fun v hv => h.line_change h' hv) (Eventually.of_forall fun z hz => ?_)).toHalf.congr
      (Eventually.of_forall fun z _ => ?_)
    · show ![g ![0, 0, z 2] 2] = _
      rw [hax z hz]
    · ext i
      rw [Subsingleton.elim i 0]
      rfl
  · replace hy := mem_changeChart_source.1 hy
    rw [coords_changeChart, onPage_mapLast] at hβ
    obtain ⟨α, hα⟩ := BookSpace.mem_stratum_two.1 ((hsheet y hy).2 ⟨β, hβ⟩)
    have hy2 : y ∈ (BookSpace.strat ε η).stratum 2 :=
      (BookSpace.mem_stratum_two (ε := ε) (η := η)).2 ⟨α, hα⟩
    have hb : (BookSpace.strat ε η).HasCoordinates 2 (ε α) (fun z => pageCoords α z.ofLp) y :=
      ⟨hy2, BookSpace.pageChart ε α, BookSpace.pageChart_mem ε α,
        hα, Eventually.of_forall fun z => ⟨rfl, rfl⟩⟩
    obtain ⟨h1, h2⟩ := polar_pageCoords (y := y.ofLp) hα
    have hy' : polar (pageCoords α y.ofLp 0) (pageAngle α) (pageCoords α y.ofLp 1) ∈ g.source := by
      rwa [h2]
    have hi : Continuous fun v : Fin 2 → ℝ => polar (v 0) (pageAngle α) (v 1) :=
      (pageEmb (pageAngle α)).continuous
    have hgc : ContinuousAt (fun v : Fin 2 → ℝ => g (polar (v 0) (pageAngle α) (v 1)))
        (pageCoords α y.ofLp) :=
      ContinuousAt.comp (f := fun v : Fin 2 → ℝ => polar (v 0) (pageAngle α) (v 1))
        (g.continuousAt hy') hi.continuousAt
    have hβ' : OnPage β
        (g (polar (pageCoords α y.ofLp 0) (pageAngle α) (pageCoords α y.ofLp 1))) := by
      rwa [h2]
    have hk : ∀ᶠ v : Fin 2 → ℝ in 𝓝 (pageCoords α y.ofLp), 0 < v 0 ∧
        polar (v 0) (pageAngle α) (v 1) ∈ g.source ∧
        OnPage β (g (polar (v 0) (pageAngle α) (v 1))) := by
      filter_upwards [hi.continuousAt.eventually (g.open_source.mem_nhds hy'),
        hgc.eventually (eventually_onPage hβ'),
        (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds h1] with w hw hw' hw0
      obtain ⟨h3, h4⟩ := apply_trans_symm hw
      obtain ⟨γ, hγ⟩ := (h'.sheet_iff _ h3).1
        (h4 ▸ (h.sheet_iff _ hw.1).2 ⟨α, onPage_polar α hw0 _⟩)
      exact ⟨hw0, hw, hw' γ hγ⟩
    refine (hb.change (σ' := ε' β) (q' := fun z => pageCoords β (g z.ofLp))
      (hk.mono fun v hv => h.sheet_change h' hv.1 hv.2.1 hv.2.2) ?_).toHalf.congr
      (Eventually.of_forall fun z _ => ?_)
    · filter_upwards [hof.continuousAt.eventually (eventually_onPage (y := y.ofLp) hα)]
        with z hz hz2
      obtain ⟨γ, hγ⟩ := (BookSpace.mem_stratum_two (ε := ε) (η := η)).1 hz2
      show pageCoords β
        (g (polar (pageCoords α z.ofLp 0) (pageAngle α) (pageCoords α z.ofLp 1))) = _
      rw [(polar_pageCoords (hz γ hγ)).2]
    · ext i
      fin_cases i <;> rfl
  · replace hy := mem_changeChart_source.1 hy
    have hb : (BookSpace.strat ε η).HasCoordinates 3 1 (fun z => z.ofLp) y := by
      have : Nonempty (stratumOf (BookSpace.skeleton p) 3) := ⟨⟨y, hy3⟩⟩
      let ι := (BookSpace.isOpen_stratum_three (p := p)).isOpenEmbedding_subtypeVal
        |>.toOpenPartialHomeomorph Subtype.val
      refine ⟨hy3, ι ≫ₕ eucChart 3, ?_, ⟨mem_univ _, trivial⟩,
        Eventually.of_forall fun z => ⟨rfl, rfl⟩⟩
      show ι ≫ₕ eucChart 3 ∈ ((eucAtlas 3 (smoothGroupoid (fullSpace 3))).comap Subtype.val
        BookSpace.isOpen_stratum_three.isOpenEmbedding_subtypeVal.isLocalHomeomorph).charts
      unfold MaximalAtlas.comap
      exact MaximalAtlas.subset_generate _ _ ⟨eucChart 3,
        BookSpace.mem_single (eucChart 3) fun _ => mem_univ _, fun _ _ => trivial, fun _ _ => rfl⟩
    have hk : ∀ᶠ v in 𝓝 y.ofLp, v ∈ g.source ∧ (s.label (Φ v)).1 = 3 := by
      have hto : Continuous fun v : Fin 3 → ℝ => WithLp.toLp 2 v := PiLp.continuous_toLp 2 _
      filter_upwards [g.open_source.mem_nhds hy, hto.continuousAt.eventually
        (BookSpace.isOpen_stratum_three.mem_nhds (show WithLp.toLp 2 y.ofLp ∈ _ from hy3))]
        with v hv hv'
      exact ⟨hv, (h.bulk_iff v hv.1).2 ((BookSpace.mem_stratum_three (ε := ε) (η := η)).1 hv')⟩
    refine (hb.change (σ' := 1) (q' := fun z => g z.ofLp) (hk.mono fun v hv => ?_)
      (Eventually.of_forall fun z _ => rfl)).toHalf.congr (Eventually.of_forall fun z _ => rfl)
    have := h.bulk_change h' hv.1 hv.2
    rwa [Int.units_mul_self] at this

/-- The word that a book chart reads. -/
private def bookWord (ε : Fin p → ℤˣ) (η ζ : ℤˣ) (T : Fin p → Σ j, L j) (B : Σ j, L j) :
    (Σ j, L j) ⊕ Cycle ((Σ j, L j) × ℤˣ) :=
  if p = 0 then .inl B else .inr (if ζ = 1 then loopWord ε η T else (loopWord ε η T).reverse)

/-- Two book charts at a point of a line with bulk of one sign read one word. -/
private theorem IsBookChart.word_eq_of_bulk (h : s.IsBookChart ε η ζ T B Φ)
    (h' : s.IsBookChart ε' η' ζ T' B' Φ') {x : Fin 3 → ℝ} (hx : x ∈ Φ.target) (hx' : x ∈ Φ'.target)
    (h1 : (s.label x).1 = 1) : bookWord ε η ζ T B = bookWord ε' η' ζ T' B' := by
  let a : Euc 3 := WithLp.toLp 2 (Φ.symm x)
  have ha : a.ofLp ∈ (Φ ≫ₕ Φ'.symm).source := ⟨Φ.map_target hx, by
    show Φ (Φ.symm x) ∈ Φ'.target
    rwa [Φ.right_inv hx]⟩
  have ha' : a.ofLp ∈ (Φ ≫ₕ Φ.symm).source := ⟨Φ.map_target hx, Φ.map_source (Φ.map_target hx)⟩
  have h0 : a 0 = 0 ∧ a 1 = 0 := (h.line_iff _ (Φ.map_target hx)).1 (by rwa [Φ.right_inv hx])
  have he := h.isStarChart h ha' h0
  have he' := h.isStarChart h' ha h0
  obtain rfl := he.card_eq he'
  rcases Nat.eq_zero_or_pos p with hp | hp
  · simp only [bookWord, if_pos hp]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Φ ≫ₕ Φ'.symm).open_source _ ha
    obtain ⟨y, hy, hya⟩ := (dense_bulk p).exists_dist_lt a.ofLp hr
    have hys := hball (Metric.mem_ball'.2 hya)
    obtain ⟨h2, h3⟩ := apply_trans_symm hys
    rw [← h.bulk_label hp y hys.1 hy.1, ← h3, h'.bulk_label hp _ h2]
    refine ((h'.bulk_iff _ h2).1 ?_).1
    rw [h3]
    exact (h.bulk_iff y hys.1).2 hy
  · have hpos : 0 < coords (changeChart (Φ ≫ₕ Φ.symm)) a 2 := Real.exp_pos _
    obtain ⟨-, f, hf⟩ := he.exists_pageMap he' hp
    have key : loopWord ε' η' T' = loopWord ε η T := by
      refine loopWord_eq hp (f 0) fun m => ?_
      have hidx : index hp (f 0 + (η * η' : ℤˣ) * m) = index hp (f m) := by
        refine index_congr hp ?_
        have := dvd_neg.2 (he.order_eq he' hpos hp hp hf m)
        rwa [show -(f m - f 0 - (η * η' : ℤˣ) * m) = f 0 + (η * η' : ℤˣ) * m - f m by ring] at this
      rw [hidx]
      refine ⟨?_, he.sign_eq he' hpos hp hp (hf m)⟩
      obtain ⟨y, ⟨hys, -, hy⟩, hy', hys'⟩ := ((he.frequently_page hp m).and_eventually
        ((hf m).and ((changeChart (Φ ≫ₕ Φ'.symm)).open_source.mem_nhds he'.mem_source))).exists
      have hym := (hy.onPage hp)
      have hym' := ((hy' hy).onPage hp)
      rw [coords_changeChart, onPage_mapLast] at hym hym'
      have hy1 := mem_changeChart_source.1 hys
      obtain ⟨h2, h3⟩ := apply_trans_symm (mem_changeChart_source.1 hys')
      rw [show (Φ ≫ₕ Φ.symm) y.ofLp = y.ofLp from Φ.left_inv hy1.1] at hym
      rw [← h'.sheet_label _ _ h2 hym', h3, h.sheet_label _ _ hy1.1 hym]
    simp only [bookWord, key, if_neg hp.ne']

/-- The page opposite to `α` in a vertical mirror through page `0`. -/
private def opp {p : ℕ} (α : Fin p) : Fin p := ⟨(p - α) % p, Nat.mod_lt _ α.pos⟩

private theorem pageAngle_opp {p : ℕ} (α : Fin p) :
    Real.cos (pageAngle (opp α)) = Real.cos (pageAngle α) ∧
      Real.sin (pageAngle (opp α)) = -Real.sin (pageAngle α) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast α.pos.ne'
  rcases Nat.eq_zero_or_pos (α : ℕ) with h | h
  · have : pageAngle (opp α) = 0 ∧ pageAngle α = 0 := by simp [pageAngle, opp, h]
    simp [this]
  · have h1 : (p - (α : ℕ)) % p = p - α := Nat.mod_eq_of_lt (by omega)
    have h2 : pageAngle (opp α) = 2 * Real.pi - pageAngle α := by
      simp only [pageAngle, opp, h1, Nat.cast_sub α.isLt.le]
      field_simp
    rw [h2, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    exact ⟨rfl, rfl⟩

private theorem opp_opp {p : ℕ} (α : Fin p) : opp (opp α) = α := by
  refine Fin.ext ?_
  simp only [opp]
  rcases Nat.eq_zero_or_pos (α : ℕ) with h | h
  · simp [h]
  · rw [Nat.mod_eq_of_lt (show p - (α : ℕ) < p by omega), Nat.sub_sub_self α.isLt.le,
      Nat.mod_eq_of_lt α.isLt]

/-- The mirror `y₁ ↦ -y₁`. -/
private def mirror : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = 1 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

private theorem mirror_apply (v : Fin 3 → ℝ) : mirror v = ![v 0, -v 1, v 2] := by
  ext i
  fin_cases i <;> simp [mirror]

private theorem det_mirror : (mirror : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det = -1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  rw [Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, mirror_apply]

private theorem onPage_mirror {p : ℕ} {α : Fin p} {v : Fin 3 → ℝ} :
    OnPage α (mirror v) ↔ OnPage (opp α) v := by
  simp only [OnPage, mirror_apply, pageAngle_opp]
  refine exists_congr fun r => and_congr_right fun _ => and_congr Iff.rfl ?_
  show -v 1 = _ ↔ _
  constructor <;> intro h <;> linarith

/-- The mirror image of a book chart has the other sign on the bulk and the pages in the other
order. -/
private theorem IsBookChart.reflect (h : s.IsBookChart ε η ζ T B Φ) :
    s.IsBookChart (ε ∘ opp) η (-ζ) (T ∘ opp) B
      (mirror.toHomeomorph.toOpenPartialHomeomorph ≫ₕ Φ) := by
  have hm0 : ∀ y : Fin 3 → ℝ, mirror y 0 = y 0 := fun y => by rw [mirror_apply]; rfl
  have hm1 : ∀ y : Fin 3 → ℝ, mirror y 1 = 0 ↔ y 1 = 0 := fun y => by
    rw [mirror_apply]
    exact neg_eq_zero
  have hpage : ∀ y : Fin 3 → ℝ, (∃ α : Fin p, OnPage α (mirror y)) ↔ ∃ α : Fin p, OnPage α y :=
    fun y => ⟨fun ⟨α, hα⟩ => ⟨_, onPage_mirror.1 hα⟩, fun ⟨α, hα⟩ =>
      ⟨opp α, onPage_mirror.2 (by rwa [opp_opp])⟩⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun v hv => ?_, fun α v hv0 hv => ?_,
    fun y hy hb => ?_, fun α y hy hα => ?_, fun hp y hy h0 => ?_⟩
  · rw [← hm0 y, ← hm1 y]
    exact h.line_iff _ hy.2
  · rw [← hpage]
    exact h.sheet_iff _ hy.2
  · rw [← hm0 y, ← hm1 y, ← not_exists, ← hpage, not_exists]
    exact h.bulk_iff _ hy.2
  · have he : ∀ v : Fin 1 → ℝ, mirror ![0, 0, v 0] = ![0, 0, v 0] := fun v => by
      rw [mirror_apply]
      ext i
      fin_cases i <;> simp
    have hv' : mirror ![0, 0, v 0] ∈ Φ.source := hv.2
    rw [he] at hv'
    have := h.line v hv'
    rwa [show (fun v : Fin 1 → ℝ => Φ ![0, 0, v 0]) = fun v : Fin 1 → ℝ =>
      (mirror.toHomeomorph.toOpenPartialHomeomorph ≫ₕ Φ) ![0, 0, v 0] from
      funext fun v => congrArg Φ (he v).symm] at this
  · have he : ∀ v : Fin 2 → ℝ, mirror (polar (v 0) (pageAngle α) (v 1)) =
        polar (v 0) (pageAngle (opp α)) (v 1) := fun v => by
      rw [mirror_apply, polar, polar, (pageAngle_opp α).1, (pageAngle_opp α).2]
      ext i
      fin_cases i <;> simp
    have hv' : mirror (polar (v 0) (pageAngle α) (v 1)) ∈ Φ.source := hv.2
    rw [he] at hv'
    have := h.sheet (opp α) v hv0 hv'
    rwa [show (fun v : Fin 2 → ℝ => Φ (polar (v 0) (pageAngle (opp α)) (v 1))) =
      fun v : Fin 2 → ℝ => (mirror.toHomeomorph.toOpenPartialHomeomorph ≫ₕ Φ)
        (polar (v 0) (pageAngle α) (v 1)) from funext fun v => congrArg Φ (he v).symm] at this
  · obtain ⟨h1, h2, c, hc, h3⟩ := h.bulk (mirror y) hy.2 hb
    have hd : fderiv ℝ (mirror.toHomeomorph.toOpenPartialHomeomorph ≫ₕ Φ) y =
        (fderiv ℝ Φ (mirror y)).comp (mirror : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) := by
      rw [← (mirror : (Fin 3 → ℝ) ≃L[ℝ] Fin 3 → ℝ).fderiv (x := y)]
      exact fderiv_comp y (h1.differentiableAt (by simp)) mirror.differentiableAt
    refine ⟨h1.comp y mirror.contDiff.contDiffAt, ?_, c, hc, ?_⟩
    · rw [hd]
      exact h2.comp mirror.injective
    · rw [hd, ContinuousLinearMap.toLinearMap_comp, ← ExteriorAlgebra.map_comp_map,
        AlgHom.comp_apply, vol, ExteriorAlgebra.map_ιMulti_eq_det_smul, map_smul, smul_smul]
      have hdet : LinearMap.det (mirror : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).toLinearMap = -1 :=
        det_mirror
      rw [hdet, show c * sign (-ζ) * -1 = c * sign ζ by simp [sign]]
      exact h3
  · exact h.sheet_label (opp α) _ hy.2 (onPage_mirror.1 (by
      have h1 : mirror (mirror y) = y := by
        rw [mirror_apply, mirror_apply]
        ext i
        fin_cases i <;> simp
      show OnPage α (mirror (mirror y))
      rwa [h1]))
  · exact h.bulk_label hp _ hy.2 fun h1 => h0 ⟨hm0 y ▸ h1.1, (hm1 y).1 h1.2⟩

private theorem cycle_opp {A : Type u} (F : Fin p → A) :
    (↑(List.ofFn (F ∘ opp)) : Cycle A) = (↑(List.ofFn F) : Cycle A).reverse := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [Cycle.reverse_coe, Cycle.coe_eq_coe]
    refine List.IsRotated.symm ⟨p - 1, List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
    simp only [List.getElem_rotate, List.getElem_reverse, List.getElem_ofFn, List.length_reverse,
      List.length_ofFn, Function.comp_apply]
    simp only [List.length_ofFn] at h2
    refine congrArg F (Fin.ext ?_)
    simp only [opp]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [zero_add, Nat.mod_eq_of_lt (show p - 1 < p by omega)]
      simp
    · rw [show i + (p - 1) = i - 1 + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i - 1 < p by omega), Nat.mod_eq_of_lt (show p - i < p by omega)]
      omega

private theorem bookWord_reflect : bookWord (ε ∘ opp) η (-ζ) (T ∘ opp) B = bookWord ε η ζ T B := by
  have h := cycle_opp fun α => (T α, -(ε α * η))
  have h' : (↑(List.ofFn fun α => ((T ∘ opp) α, -((ε ∘ opp) α * η))) : Cycle ((Σ j, L j) × ℤˣ)) =
      (↑(List.ofFn fun α => (T α, -(ε α * η))) : Cycle ((Σ j, L j) × ℤˣ)).reverse := h
  simp only [bookWord, loopWord, ← Cycle.reverse_coe, h']
  rcases Int.units_eq_one_or ζ with rfl | rfl <;> rcases Int.units_eq_one_or η with rfl | rfl <;>
    simp

/-- Two book charts at a point of a line read one word. -/
private theorem IsBookChart.word_eq (h : s.IsBookChart ε η ζ T B Φ)
    (h' : s.IsBookChart ε' η' ζ' T' B' Φ') {x : Fin 3 → ℝ} (hx : x ∈ Φ.target) (hx' : x ∈ Φ'.target)
    (h1 : (s.label x).1 = 1) : bookWord ε η ζ T B = bookWord ε' η' ζ' T' B' := by
  by_cases hζ : ζ' = ζ
  · subst hζ
    exact h.word_eq_of_bulk h' hx hx' h1
  · have hζ' : -ζ' = ζ := by
      rcases Int.units_eq_one_or ζ with rfl | rfl <;>
        rcases Int.units_eq_one_or ζ' with rfl | rfl <;> simp_all
    subst hζ'
    rw [← bookWord_reflect (ε := ε')]
    exact h.word_eq_of_bulk h'.reflect hx ⟨hx', trivial⟩ h1

end BookChart

/-- What a stratumwise chart says at a point of the model. -/
private def IsChartAt (s : OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ))
    (X : StratifiedModel L 3) (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) : Prop :=
  s.label (φ y) = X.strat.label y ∧ ∃ ψ : (Fin 3 → ℝ) → Fin 3 → ℝ,
    ψ =ᶠ[𝓝[connectedComponentIn
      (X.carrier ∩ {z | (X.strat.label z).1 = (X.strat.label y).1}) y] y] φ ∧
    ContMDiffWithinAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ ψ X.carrier y ∧
    Function.Injective (mfderivWithin 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ψ X.carrier y) ∧
    ∃ c : ℝ, 0 < c ∧ s.orient (φ y) = c • ExteriorAlgebra.map
      (show (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ from
        mfderivWithin 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ψ X.carrier y).toLinearMap (X.strat.orient y)

/-- The frame of a stratum of the model, read by a chart. -/
private theorem IsChartAt.hasFrame {X : StratifiedModel L 3} {φ : (Fin 3 → ℝ) → Fin 3 → ℝ} {j : ℕ}
    {i : (Fin j → ℝ) →L[ℝ] Fin 3 → ℝ} {v : Fin j → ℝ} (h : s.IsChartAt X φ (i v))
    (hi : Function.Injective i) {σ : ℤˣ} (hmem : X.carrier ∈ 𝓝 (i v))
    (hdim : ∀ᶠ w in 𝓝 v, (X.strat.label (i w)).1 = (X.strat.label (i v)).1)
    (hor : ∃ r : ℝ, 0 < r ∧ X.strat.orient (i v) =
      (r * sign σ) • ExteriorAlgebra.map i.toLinearMap (vol j)) :
    s.HasFrame (fun w => φ (i w)) σ v := by
  obtain ⟨-, ψ, hψ, hs, hinj, c, hc, ho⟩ := h
  have hs' : ContDiffAt ℝ ∞ ψ (i v) := (contMDiffWithinAt_iff_contDiffWithinAt.1 hs).contDiffAt hmem
  have hd : (show (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ from
      mfderivWithin 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ψ X.carrier (i v)) = fderiv ℝ ψ (i v) := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhds hmem]
  rw [hd] at ho
  have hinj' : Function.Injective (fderiv ℝ ψ (i v)) := by
    rw [← hd]
    exact hinj
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((i.continuous.continuousAt.eventually hmem).and hdim)
  have hev : (fun w => φ (i w)) =ᶠ[𝓝 v] fun w => ψ (i w) := by
    have hS : i '' Metric.ball v δ ⊆ connectedComponentIn
        (X.carrier ∩ {z | (X.strat.label z).1 = (X.strat.label (i v)).1}) (i v) :=
      ((convex_ball v δ).isPreconnected.image _
        i.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (Metric.mem_ball_self hδ)) fun _ ⟨w, hw, h⟩ => h ▸ hball w hw
    have ht : Tendsto i (𝓝 v) (𝓝[connectedComponentIn
        (X.carrier ∩ {z | (X.strat.label z).1 = (X.strat.label (i v)).1}) (i v)] (i v)) :=
      tendsto_nhdsWithin_iff.2 ⟨i.continuous.tendsto v, mem_of_superset (Metric.ball_mem_nhds v hδ)
        fun w hw => hS (mem_image_of_mem _ hw)⟩
    exact (ht.eventually hψ).mono fun w hw => hw.symm
  have hfd : fderiv ℝ (fun w => φ (i w)) v = (fderiv ℝ ψ (i v)).comp i := by
    rw [hev.fderiv_eq]
    exact (fderiv_comp v (hs'.differentiableAt (by simp)) i.differentiableAt).trans
      (by rw [i.fderiv])
  obtain ⟨r, hr, ho'⟩ := hor
  refine ⟨(hs'.comp v i.contDiff.contDiffAt).congr_of_eventuallyEq hev, ?_, c * r,
    mul_pos hc hr, ?_⟩
  · rw [hfd]
    exact hinj'.comp hi
  · rw [hfd, ho, ho', map_smul, smul_smul, ContinuousLinearMap.toLinearMap_comp,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, mul_assoc]

/-- The height on the line as a linear map into space. -/
private def lineEmb : (Fin 1 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![0, 0, v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

private theorem lineEmb_apply (v : Fin 1 → ℝ) : lineEmb v = ![0, 0, v 0] := rfl

private theorem exists_openPartialHomeomorph {X U : Set (Fin 3 → ℝ)}
    {φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hinj : InjOn φ X) (hemb : IsEmbedding (X.domRestrict φ))
    (hU : IsOpen U) (hUX : U ⊆ X) :
    ∃ Φ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ), (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) = φ ∧
      Φ.source = U ∩ φ ⁻¹' interior (φ '' X) := by
  have hc : ContinuousOn φ X := continuousOn_iff_continuous_domRestrict.2 hemb.continuous
  have hV : IsOpen (U ∩ φ ⁻¹' interior (φ '' X)) :=
    (hc.mono hUX).isOpen_inter_preimage hU isOpen_interior
  have hVX : U ∩ φ ⁻¹' interior (φ '' X) ⊆ X := inter_subset_left.trans hUX
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict ((hinj.mono hVX).toPartialEquiv φ _)
    (hc.mono hVX) ?_ hV, rfl, rfl⟩
  refine isOpenMap_iff_nhds_le.2 fun z => ?_
  have hz : (z : Fin 3 → ℝ) ∈ U ∩ φ ⁻¹' interior (φ '' X) := z.2
  have h1 : map (X.domRestrict φ) (𝓝 ⟨z, hVX hz⟩) = 𝓝 (φ z) := by
    rw [hemb.map_nhds_eq, range_domRestrict]
    exact nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hz.2)
  have h2 : map (X.domRestrict φ) (𝓝 ⟨z, hVX hz⟩) = map φ (𝓝 z) := by
    rw [show X.domRestrict φ = φ ∘ Subtype.val from rfl, ← Filter.map_map, map_nhds_subtype_val,
      nhdsWithin_eq_nhds.2 (mem_of_superset (hV.mem_nhds hz) hVX)]
  have h3 : map ((U ∩ φ ⁻¹' interior (φ '' X)).domRestrict φ) (𝓝 ⟨z, hz⟩) = map φ (𝓝 z) := by
    rw [show (U ∩ φ ⁻¹' interior (φ '' X)).domRestrict φ = φ ∘ Subtype.val from rfl,
      ← Filter.map_map, map_nhds_subtype_val, nhdsWithin_eq_nhds.2 (hV.mem_nhds hz)]
  exact (h1.symm.trans (h2.trans h3.symm)).le

/-- Along a connected piece of a stratum of the model the labels are constant. -/
private theorem label_eq_of_isPreconnected (hs : ∀ x, ∀ y ∈ s.stratum x, s.label y = s.label x)
    {φ : (Fin 3 → ℝ) → Fin 3 → ℝ} {S : Set (Fin 3 → ℝ)} (hc : ContinuousOn φ S)
    (hS : IsPreconnected S) {j : ℕ} (hj : ∀ y ∈ S, (s.label (φ y)).1 = j) {y z : Fin 3 → ℝ}
    (hy : y ∈ S) (hz : z ∈ S) : s.label (φ y) = s.label (φ z) :=
  hs _ _ ((hS.image φ hc).subset_connectedComponentIn (mem_image_of_mem φ hz)
    (fun _ ⟨w, hw, h⟩ => h ▸ (hj w hw).trans (hj z hz).symm) (mem_image_of_mem φ hy))

private theorem starFoldWord_eq {p : ℕ} (ε : Fin (p + 2) → ℤˣ) (lab : (Fin 3 → ℝ) → Σ j, L j) :
    starFoldWord p ε lab = bookWord (fun α => ε α.castSucc.castSucc) (ε (Fin.last p).castSucc)
      (ε (Fin.last (p + 1))) (fun α => lab (starRayPoint p α)) (lab ![1 / 2, 0, 1 / 2]) := by
  simp only [starFoldWord, bookWord, loopWord]
  rcases Int.units_eq_one_or (ε (Fin.last p).castSucc) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε (Fin.last (p + 1))) with h2 | h2 <;> simp [h1, h2]

private theorem pageEmb_injective (φ : ℝ) : Function.Injective (pageEmb φ) := fun v w h => by
  have h1 := congrArg (frame φ) h
  rw [pageEmb_apply, pageEmb_apply, frame_polar, frame_polar] at h1
  ext i
  fin_cases i
  · simpa using congrFun h1 0
  · simpa using congrFun h1 1

private theorem map_lineEmb_vol : ExteriorAlgebra.map lineEmb.toLinearMap (vol 1) =
    ExteriorAlgebra.ι ℝ (Pi.single 2 1) := by
  rw [vol, ExteriorAlgebra.map_apply_ιMulti]
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  congr 1
  ext i
  fin_cases i <;> simp [lineEmb_apply]

private theorem map_pageEmb_vol (φ : ℝ) : ExteriorAlgebra.map (pageEmb φ).toLinearMap (vol 2) =
    ExteriorAlgebra.ι ℝ ![Real.cos φ, Real.sin φ, 0] * ExteriorAlgebra.ι ℝ (Pi.single 2 1) := by
  rw [vol, ExteriorAlgebra.map_apply_ιMulti]
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  congr 2
  · ext i
    fin_cases i <;> simp [pageEmb_apply, polar]
  · ext i
    fin_cases i <;> simp [pageEmb_apply, polar, Matrix.vecTail]

/-- A stratumwise chart from a star cylinder is a book chart inside. -/
private theorem isBookChart_of_chart (hs : ∀ x, ∀ y ∈ s.stratum x, s.label y = s.label x) {p : ℕ}
    {ε : Fin (p + 2) → ℤˣ} {J : Set ℝ} {lab : (Fin 3 → ℝ) → Σ j, L j}
    (hlab : ∀ y, (lab y).1 = ((starCylinder p ε J).strat.label y).1)
    {φ : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : Set (Fin 3 → ℝ)}
    (hU : U = {y | y 0 ^ 2 + y 1 ^ 2 < 1 ∧ y 2 ∈ Ioo 0 1})
    (hUC : U ⊆ (starCylinder p ε J).carrier) (hUo : IsOpen U)
    (hφ : ∀ y ∈ (starCylinder p ε J).carrier,
      s.IsChartAt ⟨(starCylinder p ε J).carrier, lab, (starCylinder p ε J).strat.orient⟩ φ y)
    (hc : ContinuousOn φ U) {Φ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    (hΦ : (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) = φ) (hΦU : Φ.source ⊆ U) :
    s.IsBookChart (fun α : Fin p => ε α.castSucc.castSucc) (ε (Fin.last p).castSucc)
      (ε (Fin.last (p + 1))) (fun α => lab (starRayPoint p α)) (lab ![1 / 2, 0, 1 / 2]) Φ := by
  classical
  have hdim : ∀ y, (lab y).1 = if y 0 = 0 ∧ y 1 = 0 then 1 else if ∃ α : Fin p, OnPage α y then 2
      else 3 := fun y => (hlab y).trans starCylinder_label_fst
  have hdim1 : ∀ y : Fin 3 → ℝ, y 0 = 0 ∧ y 1 = 0 → (lab y).1 = 1 := fun y h => by
    rw [hdim, if_pos h]
  have hdim2 : ∀ (y : Fin 3 → ℝ) (α : Fin p), OnPage α y → (lab y).1 = 2 := fun y α h => by
    rw [hdim, if_neg (not_axis_of_onPage h), if_pos ⟨α, h⟩]
  have hdim3 : ∀ y : Fin 3 → ℝ, ¬(y 0 = 0 ∧ y 1 = 0) ∧ (∀ α : Fin p, ¬ OnPage α y) →
      (lab y).1 = 3 := fun y h => by
    rw [hdim, if_neg h.1, if_neg (not_exists.2 h.2)]
  have hl : ∀ y ∈ U, s.label (φ y) = lab y := fun y hy => (hφ y (hUC hy)).1
  have hnhds : ∀ y ∈ U, (starCylinder p ε J).carrier ∈ 𝓝 y := fun y hy =>
    mem_of_superset (hUo.mem_nhds hy) hUC
  subst hΦ
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun v hv => ?_, fun α v hv0 hv => ?_,
    fun y hy hb => ?_, fun α y hy hα => ?_, fun hp y hy h0 => ?_⟩
  · rw [hl y (hΦU hy), hdim]
    split_ifs <;> simp_all
  · rw [hl y (hΦU hy), hdim]
    split_ifs with h1 h2
    · refine iff_of_false (by simp) fun ⟨α, hα⟩ => not_axis_of_onPage hα h1
    · simp [h2]
    · simp [h2]
  · rw [hl y (hΦU hy), hdim]
    split_ifs with h1 h2 <;> simp_all
  · refine (hφ _ (hUC (hΦU hv))).hasFrame (i := lineEmb) (v := v) ?_ (hnhds _ (hΦU hv))
      (Eventually.of_forall fun w => ?_) ⟨1, one_pos, ?_⟩
    · intro a b h
      ext i
      rw [Subsingleton.elim i 0]
      exact congrFun h 2
    · exact (hdim1 _ ⟨rfl, rfl⟩).trans (hdim1 _ ⟨rfl, rfl⟩).symm
    · rw [map_lineEmb_vol, one_mul]
      exact starCylinder_orient_axis (J := J) ⟨rfl, rfl⟩
  · refine (hφ _ (hUC (hΦU hv))).hasFrame (i := pageEmb (pageAngle α)) (v := v)
      (pageEmb_injective _) (hnhds _ (hΦU hv)) ?_ ⟨v 0, hv0, ?_⟩
    · filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hv0] with w hw
      exact (hdim2 _ α (onPage_polar α hw _)).trans (hdim2 _ α (onPage_polar α hv0 _)).symm
    · rw [map_pageEmb_vol, mul_comm, mul_smul, ← smul_mul_assoc (v 0), ← map_smul]
      refine (starCylinder_orient_page (J := J) (onPage_polar α hv0 _)).trans ?_
      congr 3
      ext i
      fin_cases i <;> simp [polar]
  · rw [hl y (hΦU hy)] at hb
    have hbulk : ¬(y 0 = 0 ∧ y 1 = 0) ∧ ∀ α : Fin p, ¬ OnPage α y := by
      refine ⟨fun h => ?_, fun α h => ?_⟩
      · rw [hdim1 y h] at hb
        omega
      · rw [hdim2 y α h] at hb
        omega
    refine (hφ _ (hUC (hΦU hy))).hasFrame (i := ContinuousLinearMap.id ℝ _) (v := y)
      Function.injective_id (hnhds _ (hΦU hy)) ?_ ⟨1, one_pos, ?_⟩
    · have hto : Continuous fun v : Fin 3 → ℝ => WithLp.toLp 2 v := PiLp.continuous_toLp 2 _
      have h3 : WithLp.toLp 2 y ∈ stratumOf (BookSpace.skeleton p) 3 :=
        (BookSpace.mem_stratum_three (ε := fun _ => 1) (η := 1)).2 hbulk
      filter_upwards [hto.continuousAt.eventually (BookSpace.isOpen_stratum_three.mem_nhds h3)]
        with w hw
      exact (hdim3 _ ((BookSpace.mem_stratum_three (ε := fun _ => 1) (η := 1)).1 hw)).trans hb.symm
    · rw [one_mul]
      refine (starCylinder_orient_bulk (J := J) hbulk.1 hbulk.2).trans (congrArg _ ?_)
      exact (DFunLike.congr_fun ExteriorAlgebra.map_id _).symm
  · have hbox : IsPreconnected (Set.pi univ fun _ : Fin 2 => Ioo (0 : ℝ) 1) :=
      (convex_pi fun _ _ => convex_Ioo 0 1).isPreconnected
    have hsub : pageEmb (pageAngle α) '' (Set.pi univ fun _ : Fin 2 => Ioo (0 : ℝ) 1) ⊆ U := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hU]
      refine ⟨?_, hw 1 trivial⟩
      have h0 := hw 0 trivial
      have e := Real.sin_sq_add_cos_sq (pageAngle α)
      show (w 0 * Real.cos (pageAngle α)) ^ 2 + (w 0 * Real.sin (pageAngle α)) ^ 2 < 1
      rw [show (w 0 * Real.cos (pageAngle α)) ^ 2 + (w 0 * Real.sin (pageAngle α)) ^ 2 = w 0 ^ 2 by
        linear_combination w 0 ^ 2 * e]
      nlinarith [h0.1, h0.2]
    have hmem : ∀ z ∈ U, OnPage α z →
        z ∈ pageEmb (pageAngle α) '' (Set.pi univ fun _ : Fin 2 => Ioo (0 : ℝ) 1) := by
      intro z hz hα
      obtain ⟨h1, h2⟩ := polar_pageCoords hα
      refine ⟨pageCoords α z, fun i _ => ?_, h2⟩
      rw [hU] at hz
      fin_cases i
      · refine ⟨h1, ?_⟩
        obtain ⟨r, hr, h3, h4⟩ := hα
        have e := Real.sin_sq_add_cos_sq (pageAngle α)
        have h5 : pageCoords α z 0 = r := by
          simp only [pageCoords, Matrix.cons_val_zero, h3, h4]
          linear_combination r * e
        have h6 := hz.1
        rw [h3, h4, show (r * Real.cos (pageAngle α)) ^ 2 + (r * Real.sin (pageAngle α)) ^ 2 =
          r ^ 2 by linear_combination r ^ 2 * e] at h6
        show pageCoords α z 0 < 1
        rw [h5]
        nlinarith
      · exact hz.2
    have hrayU : starRayPoint p α ∈ U := hsub ⟨![1 / 2, 1 / 2], fun i _ => by
      fin_cases i <;> constructor <;> norm_num, by
        ext i
        fin_cases i <;> simp [pageEmb_apply, polar, starRayPoint, pageAngle] <;> ring⟩
    rw [← hl _ hrayU]
    refine label_eq_of_isPreconnected hs (hc.mono hsub)
      (hbox.image _ (pageEmb _).continuous.continuousOn) (j := 2) ?_ (hmem y (hΦU hy) hα)
      (hmem _ hrayU (onPage_starRayPoint α))
    rintro _ ⟨w, hw, rfl⟩
    rw [hl _ (hsub (mem_image_of_mem _ hw))]
    exact hdim2 _ α (onPage_polar α (hw 0 trivial).1 _)
  · subst hp
    let P : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun q => polar q.1 q.2.1 q.2.2
    have hbox : IsPreconnected (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
      isPreconnected_Ioo.prod (isPreconnected_univ.prod isPreconnected_Ioo)
    have hsq : ∀ r θ : ℝ, (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := fun r θ => by
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    have hsub : P '' (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) ⊆ U := by
      rintro _ ⟨⟨r, θ, z⟩, ⟨hr, -, hz⟩, rfl⟩
      rw [hU]
      refine ⟨?_, hz⟩
      show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1
      rw [hsq]
      nlinarith [hr.1, hr.2]
    have hmem : ∀ z ∈ U, ¬(z 0 = 0 ∧ z 1 = 0) →
        z ∈ P '' (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := fun z hz h0 => by
      have h1 := Book.eq_polar 0 z
      rw [hU] at hz
      have h2 : 0 < ‖Book.rot 0 z‖ := norm_pos_iff.2 fun h2 => h0
        ⟨by simpa [Book.rot] using congrArg Complex.re h2,
          by simpa [Book.rot] using congrArg Complex.im h2⟩
      refine ⟨(‖Book.rot 0 z‖, 0 + Complex.arg (Book.rot 0 z), z 2), ⟨⟨h2, ?_⟩, trivial, hz.2⟩,
        h1.symm⟩
      have h3 := hz.1
      rw [h1] at h3
      have h4 : ‖Book.rot 0 z‖ ^ 2 < 1 := by
        rw [← hsq ‖Book.rot 0 z‖ (0 + Complex.arg (Book.rot 0 z))]
        exact h3
      show ‖Book.rot 0 z‖ < 1
      nlinarith
    have hray : (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) ∈ U := by
      rw [hU]
      refine ⟨?_, ?_⟩
      · show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 < 1
        norm_num
      · show (1 / 2 : ℝ) ∈ Ioo 0 1
        constructor <;> norm_num
    rw [← hl _ hray]
    refine label_eq_of_isPreconnected hs (hc.mono hsub) (hbox.image _ continuous_polar.continuousOn)
      (j := 3) ?_ (hmem y (hΦU hy) h0) (hmem _ hray fun h => by have := h.1; norm_num at this)
    rintro _ ⟨⟨r, θ, z⟩, hw, rfl⟩
    rw [hl _ (hsub (mem_image_of_mem _ hw))]
    refine hdim3 _ ⟨fun h => ?_, fun α => α.elim0⟩
    have h5 := hsq r θ
    rw [show r * Real.cos θ = 0 from h.1, show r * Real.sin θ = 0 from h.2] at h5
    have := hw.1.1
    nlinarith

variable {x : Fin 3 → ℝ} {w w' : (Σ j, L j) ⊕ Cycle ((Σ j, L j) × ℤˣ)}

/-- A word read at a point of a line is read in a book chart that covers the line near the point up
to finitely many points. -/
private theorem IsFolding.exists_isBookChart (hs : ∀ x, ∀ y ∈ s.stratum x, s.label y = s.label x)
    (h : s.IsFolding 𝓘(ℝ, Fin 3 → ℝ) x w) :
    ∃ (p : ℕ) (ε : Fin p → ℤˣ) (η ζ : ℤˣ) (T : Fin p → Σ j, L j) (B : Σ j, L j)
      (Φ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)), s.IsBookChart ε η ζ T B Φ ∧
      w = bookWord ε η ζ T B ∧ (∀ O ∈ 𝓝 x, ∀ F : Set (Fin 3 → ℝ), F.Finite →
        ∃ y ∈ O, y ∉ F ∧ (s.label y).1 = 1 ∧ y ∈ Φ.target) ∧
      ∃ F : Set (Fin 3 → ℝ), F.Finite ∧
        ∀ᶠ y in 𝓝 x, (s.label y).1 = 1 → y ∉ F → y ∈ Φ.target := by
  classical
  obtain ⟨hx, X, ⟨p, ε, J, hJ, lab, hlab, rfl, rfl⟩, φ, -, hinj, hemb, hnhds, hφ⟩ := h
  rw [nhdsWithin_univ] at hnhds
  have hJ1 : Ioo 0 1 ⊆ J ∧ J ⊆ Icc 0 1 := by
    simp only [unitIntervals, mem_insert_iff, mem_singleton_iff] at hJ
    rcases hJ with rfl | rfl | rfl | rfl
    exacts [⟨Ioo_subset_Icc_self, Subset.rfl⟩, ⟨Ioo_subset_Ico_self, Ico_subset_Icc_self⟩,
      ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩, ⟨Subset.rfl, Ioo_subset_Icc_self⟩]
  have hcar : ∀ y, y ∈ (starCylinder p ε J).carrier ↔ y 0 ^ 2 + y 1 ^ 2 < 1 ∧ y 2 ∈ J :=
    fun y => Iff.rfl
  let U : Set (Fin 3 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < 1 ∧ y 2 ∈ Ioo 0 1}
  have hUC : U ⊆ (starCylinder p ε J).carrier := fun y hy => ⟨hy.1, hJ1.1 hy.2⟩
  have hUo : IsOpen U := (isOpen_lt (f := fun y : Fin 3 → ℝ => y 0 ^ 2 + y 1 ^ 2) (by fun_prop)
    continuous_const).inter (isOpen_Ioo.preimage (continuous_apply (2 : Fin 3)))
  have hc : ContinuousOn φ (starCylinder p ε J).carrier :=
    continuousOn_iff_continuous_domRestrict.2 hemb.continuous
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_openPartialHomeomorph hinj hemb hUo hUC
  have hmem : ∀ z ∈ U, φ z ∈ interior (φ '' (starCylinder p ε J).carrier) → φ z ∈ Φ.target :=
    fun z hz hz' => by
      rw [← hΦ]
      exact Φ.map_source (hΦs ▸ ⟨hz, hz'⟩)
  have haxis : ∀ z ∈ (starCylinder p ε J).carrier, (s.label (φ z)).1 = 1 ↔ z 0 = 0 ∧ z 1 = 0 :=
    fun z hz => by
      rw [show s.label (φ z) = lab z from (hφ z hz).1, hlab, starCylinder_label_fst]
      split_ifs <;> simp_all
  refine ⟨p, _, _, _, _, _, Φ, isBookChart_of_chart hs hlab rfl hUC hUo hφ (hc.mono hUC) hΦ
    (hΦs ▸ inter_subset_left), starFoldWord_eq ε lab, fun O hO F hF => ?_,
    φ '' {![0, 0, 0], ![0, 0, 1]}, (toFinite _).image _, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_of_mem_nhds hnhds
    obtain ⟨ha0, ha1⟩ := (haxis a ha).1 hx
    have hia : (![0, 0, a 2] : Fin 3 → ℝ) = a := by
      ext i
      fin_cases i
      exacts [ha0.symm, ha1.symm, rfl]
    have hi : Continuous fun t : ℝ => (![0, 0, t] : Fin 3 → ℝ) := by fun_prop
    have hmaps : MapsTo (fun t : ℝ => (![0, 0, t] : Fin 3 → ℝ)) (Ioo 0 1) U := fun t ht =>
      ⟨by simp, ht⟩
    have ht : Tendsto (fun t : ℝ => φ ![0, 0, t]) (𝓝[Ioo 0 1] (a 2)) (𝓝 (φ a)) := by
      refine (hc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (hi.tendsto' (a 2) a hia).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht => hUC (hmaps ht)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (ht.eventually (inter_mem hO (interior_mem_nhds.2 hnhds)))
    have ha2 : a 2 ∈ Icc (0 : ℝ) 1 := hJ1.2 ha.2
    have hlt : max 0 (a 2 - δ) < min 1 (a 2 + δ) := by
      refine max_lt (lt_min one_pos ?_) (lt_min ?_ ?_) <;> linarith [ha2.1, ha2.2]
    have hsub : ∀ t ∈ Ioo (max 0 (a 2 - δ)) (min 1 (a 2 + δ)), t ∈ Ioo (0 : ℝ) 1 ∧
        φ ![0, 0, t] ∈ O ∩ interior (φ '' (starCylinder p ε J).carrier) := fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      rw [max_lt_iff] at h1
      rw [lt_min_iff] at h2
      have h3 : t ∈ Ioo (0 : ℝ) 1 := ⟨h1.1, h2.1⟩
      refine ⟨h3, hball ⟨?_, h3⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [h1.2, h2.2]
    have hinf :
        ((fun t : ℝ => φ ![0, 0, t]) '' Ioo (max 0 (a 2 - δ)) (min 1 (a 2 + δ))).Infinite :=
      (Ioo_infinite hlt).image fun t ht t' ht' h =>
        congrFun (hinj (hUC (hmaps (hsub t ht).1)) (hUC (hmaps (hsub t' ht').1)) h) 2
    obtain ⟨_, ⟨t, ht, rfl⟩, htF⟩ := (hinf.sdiff hF).nonempty
    obtain ⟨h1, h2, h3⟩ := hsub t ht
    exact ⟨_, h2, htF, (haxis _ (hUC (hmaps h1))).2 ⟨rfl, rfl⟩, hmem _ (hmaps h1) h3⟩
  · filter_upwards [interior_mem_nhds.2 hnhds] with y hy hy1 hyF
    obtain ⟨z, hz, rfl⟩ := interior_subset hy
    obtain ⟨h0, h1⟩ := (haxis z hz).1 hy1
    have hz' : ∀ t : ℝ, z 2 = t → (![0, 0, t] : Fin 3 → ℝ) = z := fun t ht => by
      ext i
      fin_cases i
      exacts [h0.symm, h1.symm, ht.symm]
    have hz2 : z 2 ∈ Icc (0 : ℝ) 1 := hJ1.2 hz.2
    refine hmem z ⟨hz.1, lt_of_le_of_ne hz2.1 fun h => hyF ⟨_, .inl rfl, ?_⟩,
      lt_of_le_of_ne hz2.2 fun h => hyF ⟨_, .inr rfl, ?_⟩⟩ hy
    · rw [hz' 0 h.symm]
    · rw [hz' 1 h]

/-- The word of a line is unique when the labels are constant on the strata. -/
theorem IsFolding.unique (hs : ∀ x, ∀ y ∈ s.stratum x, s.label y = s.label x)
    (h : s.IsFolding 𝓘(ℝ, Fin 3 → ℝ) x w) (h' : s.IsFolding 𝓘(ℝ, Fin 3 → ℝ) x w') : w = w' := by
  obtain ⟨p, ε, η, ζ, T, B, Φ, hΦ, rfl, hA, -⟩ := h.exists_isBookChart hs
  obtain ⟨p', ε', η', ζ', T', B', Φ', hΦ', rfl, -, F, hF, hB⟩ := h'.exists_isBookChart hs
  obtain ⟨y, hy, hyF, hy1, hyΦ⟩ := hA _ hB F hF
  exact hΦ.word_eq hΦ' hyΦ (hy hy1 hyF) hy1

end OrientedStratification
