/-
The bulk strata around a line are read off the surfaces around it.
-/
import Canon.Lemmas.TQFT.Defect.FoldingMap

/-!
# The bulk strata around a line

* `IsStarChart.exists_sectors`: bulk strata in the sectors and wall charts on the pages.
* `IsFolding.chain`: in the word of a line the target of a signed surface is the source of the
  next one.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped Real

noncomputable section

universe u

theorem Cycle.chain_ofFn {A : Type*} {r : A → A → Prop} {p : ℕ} (hp : 0 < p) {f : ℤ → A}
    (hper : ∀ m m', (p : ℤ) ∣ m' - m → f m' = f m) (hr : ∀ m, r (f m) (f (m + 1))) :
    Cycle.Chain r (↑(List.ofFn fun i : Fin p => f i) : Cycle A) := by
  have hne : (List.ofFn fun i : Fin p => f i) ≠ [] := by simp; omega
  rw [Cycle.chain_ne_nil r hne]
  have e : (List.ofFn fun i : Fin p => f i).getLast hne :: (List.ofFn fun i : Fin p => f i) =
      List.ofFn fun i : Fin (p + 1) => f ((i : ℤ) - 1) := by
    rw [List.ofFn_succ]
    congr 1
    · rw [List.getLast_eq_getElem, List.getElem_ofFn]
      refine hper _ _ ?_
      simp [show 1 ≤ p by omega]
    · simp
  rw [e, List.isChain_iff_getElem]
  intro i hi
  simp only [List.getElem_ofFn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  simpa using hr ((i : ℤ) - 1)

namespace OrientedStratified.Stratification

open Book

variable {X : Type u} [TopologicalSpace X] {S : Stratification halfSpace 3 X}
  {e : OpenPartialHomeomorph X (SignedModel (halfSpace 3))} {x : X} {p : ℕ}
  {ε : Fin p → ℤˣ} {η : ℤˣ} {y : X}

/-- Near an inner point of a page a star chart turns into a wall chart of the sign of the page. -/
theorem IsStarChart.exists_wallChart (h : S.IsStarChart ε η x e) (hp : 0 < p) (m : ℤ)
    (hy : y ∈ e.source) (hym : OnPageAt p m (coords e y)) :
    ∃ e', S.IsWallChart (ε (index hp m)) y e' ∧
      ∀ z, coords e' z = toWall (pageAt p m) (coords e z) := by
  let U : Set X := e.source ∩ coords e ⁻¹' {v | InWedge p (pageAt p m) v}
  have hU : IsOpen U := (continuous_subtype_val.comp continuous_snd).comp_continuousOn
    e.continuousOn |>.isOpen_inter_preimage e.open_source (isOpen_inWedge p _)
  let L := linearModel (toWall (pageAt p m)) (toWall_last _) 1
  let e' := (e.restrOpen U hU).trans L.toOpenPartialHomeomorph
  have hsrc : e'.source = U := by
    ext z
    simp [e', U]
  have hdet : 0 < sign 1 * (toWall (pageAt p m) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det := by
    simp [det_toWall, SignedModel.sign_one]
  have hrestr : e.restrOpen U hU ∈ S.orientation.charts := by
    have := S.orientation.restr_mem h.positive.1 hU
    rwa [show e.restr U = e.restrOpen U hU by
      ext z <;> simp [OpenPartialHomeomorph.restr, hU.interior_eq]] at this
  have hy2 : y ∈ S.stratum 2 := (h.sheet_iff_page hy).2 ⟨hp, m, hym⟩
  refine ⟨e', ⟨⟨S.orientation.trans_mem hrestr (linearModel_mem_degreeGroupoid hdet),
    hsrc ▸ ⟨hy, hym.1⟩, fun z hz => ?_⟩, hy2, fun z hz => ?_⟩, fun z => rfl⟩
  · rw [hsrc] at hz
    simp [e', L, linearModel, h.positive.2.2 z hz.1]
  · rw [hsrc] at hz
    obtain ⟨hz, hzm⟩ := hz
    have him : z ∈ S.stratum 2 ↔ (rot (pageAt p m) (coords e z)).im = 0 :=
      ⟨fun h0 => let ⟨_, i, hi⟩ := (h.sheet_iff_page hz).1 h0
        (onPageAt_congr_wedge hzm hi).2, fun h0 => (h.sheet_iff_page hz).2 ⟨hp, m, hzm, h0⟩⟩
    have hco : coords e' z 0 = -(rot (pageAt p m) (coords e z)).im := toWall_apply_zero _ _
    refine ⟨by rw [hco, neg_eq_zero]; exact him, ⟨fun h3 => ?_, fun h0 => ?_⟩, fun h2 => ?_,
      fun h3 => ?_⟩
    · rw [hco, Ne, neg_eq_zero, ← him]
      exact fun h2 => absurd (S.stratum_unique h3 h2) (by omega)
    · rw [hco, Ne, neg_eq_zero] at h0
      refine (h.bulk_iff_page hz).2 ⟨hzm.off_axis, fun _ i hi => h0 ?_⟩
      exact (onPageAt_congr_wedge hzm hi).2
    · refine (h.sheet_coords_frame hp hz ⟨hzm, him.1 h2⟩).congr (Eventually.of_forall fun w _ => ?_)
      show ![toWall (pageAt p m) (coords e w) 1, toWall (pageAt p m) (coords e w) 2] = _
      exact toWall_tail _ _
    · have := (h.bulk_coords z hz h3).linear (toWall (pageAt p m)) (toWall_last _) hdet
      rw [one_mul] at this
      exact this

/-- The bulk strata in the sectors around an axis point, and the sides of the pages. -/
theorem IsStarChart.exists_sectors (h : S.IsStarChart ε η x e) (hp : 0 < p) (T : Fin p → Set X)
    (hT : ∀ α, T α ∈ S.strataOfDim 2)
    (hev : ∀ᶠ y in 𝓝 x, ∀ α, OnPage α (coords e y) → y ∈ T α) :
    ∃ B : ℤ → Set X, ∀ m, B m ∈ S.strataOfDim 3 ∧
      S.IsSourceTarget (ε (index hp m)) (T (index hp m)) (B m) (B (m - 1)) := by
  have key : ∀ k, ∃ B ∈ S.strataOfDim 3,
      ∀ᶠ y in 𝓝 x, InWedge p (sectorAt p k) (coords e y) → y ∈ B := by
    intro k
    obtain ⟨A, hA, hAm, hev'⟩ := h.positive.exists_piece h.mem_axis univ_mem (sectorAt p k)
      (isPreconnected_Ioo (a := -(π / p)) (b := π / p))
    have hA3 : A ⊆ S.stratum 3 := fun a ha => by
      obtain ⟨-, hae, r, hr, t, ht, heq⟩ := hAm a ha
      refine h.bulk_of_inWedge hae (k := k) ?_
      rw [heq]
      exact inWedge_polar hr (abs_lt.2 ht)
    have hmem : ∀ {z}, (∀ r > 0, ∀ t ∈ Ioo (-(π / p)) (π / p),
        coords e z = polar r (sectorAt p k + t) (coords e z 2) → z ∈ A) →
        InWedge p (sectorAt p k) (coords e z) → z ∈ A := fun hz hzk => by
      obtain ⟨r, hr, t, ht, heq⟩ := hzk.eq_polar
      exact hz r hr t ht heq
    obtain ⟨y₀, ⟨-, -, hy₀⟩, hy₀'⟩ := ((h.frequently_sector hp k).and_eventually hev').exists
    refine ⟨_, mem_strataOfDim (hA3 (hmem hy₀' hy₀)), ?_⟩
    filter_upwards [hev'] with z hz hzk
    exact hA.subset_connectedComponentIn (hmem hy₀' hy₀) hA3 (hmem hz hzk)
  choose B hB hBev using key
  refine ⟨B, fun m => ⟨hB m, hT _, hB m, hB (m - 1), ?_⟩⟩
  obtain ⟨y, ⟨hy, -, hym⟩, hyT, h1⟩ := ((h.frequently_page hp m).and_eventually
    (hev.and ((hBev m).and (hBev (m - 1))).eventually_nhds)).exists
  obtain ⟨e', he', hco⟩ := h.exists_wallChart hp m hy hym
  refine ⟨y, hyT _ (hym.onPage hp), e', he', ?_⟩
  filter_upwards [h1, (continuousAt_coords hy).eventually ((isOpen_inWedge p _).mem_nhds hym.1)]
    with z hz hzm
  rw [hco, toWall_apply_zero, neg_lt_zero, Left.neg_pos_iff]
  exact ⟨fun h0 => hz.1 (inWedge_next hzm h0), fun h0 => hz.2 (inWedge_prev hzm h0)⟩

/-- In the word read around a line the target of each signed surface is the source of the next. -/
theorem IsFolding.chain {s : Set X} {c : Cycle (Set X × ℤˣ)} (h : S.IsFolding s (.inr c)) :
    c.Chain fun a b => ∃ β γ δ, S.IsSourceTarget a.2 a.1 β γ ∧ S.IsSourceTarget b.2 b.1 γ δ := by
  obtain ⟨-, x, -, p, ε, η, e, he, ⟨-, β, -, hw, -⟩ | ⟨hp, T, hT, hw, hev⟩⟩ := h
  · simp at hw
  obtain rfl := Sum.inr_injective hw
  have hp : 0 < p := Nat.pos_of_ne_zero hp
  obtain ⟨B, hB⟩ := he.exists_sectors hp T hT hev
  let f : ℤ → Set X × ℤˣ := fun m => (T (index hp m), -(ε (index hp m) * η))
  have per : ∀ m m', (p : ℤ) ∣ m' - m → f m' = f m := fun m m' hm => by
    simp only [f, index_congr hp hm]
  have e' : (List.ofFn fun α => (T α, -(ε α * η))) = List.ofFn fun i : Fin p => f i := by
    simp only [f, index_natCast]
  simp only [loopWord, e']
  rcases Int.units_eq_one_or η with rfl | rfl
  · rw [if_pos rfl]
    refine Cycle.chain_ofFn hp per fun m => ⟨B (m - 1), B m, B (m + 1), ?_, ?_⟩
    · simp only [f, mul_one]
      exact isSourceTarget_neg_iff.2 (hB m).2
    · simp only [f, mul_one]
      refine isSourceTarget_neg_iff.2 ?_
      simpa using (hB (m + 1)).2
  · rw [if_neg (show (-1 : ℤˣ) ≠ 1 by decide), reverse_ofFn]
    refine Cycle.chain_ofFn (f := fun m => f ((p : ℤ) - 1 - m)) hp
      (fun m m' hm => per _ _ (by
        rw [show (p : ℤ) - 1 - m' - ((p : ℤ) - 1 - m) = -(m' - m) by ring]
        exact dvd_neg.2 hm)) fun m => ⟨B ((p : ℤ) - 1 - m), B ((p : ℤ) - 1 - m - 1),
      B ((p : ℤ) - 1 - m - 1 - 1), ?_, ?_⟩
    · simp only [f, mul_neg, mul_one, neg_neg]
      exact (hB _).2
    · simp only [f, mul_neg, mul_one, neg_neg]
      rw [show (p : ℤ) - 1 - (m + 1) = (p : ℤ) - 1 - m - 1 by ring]
      exact (hB _).2

end OrientedStratified.Stratification
