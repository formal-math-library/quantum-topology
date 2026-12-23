import Canon.Lemmas.Knot.SeifertAlgorithm.Picture
import Canon.Lemmas.Knot.SeifertAlgorithm.RectangleDisc
import Canon.Published3.SeifertAlgorithm.HalfTwistedBand

/-!
# The models of the half-twisted bands

The proofs about Seifert's algorithm use models `M : BandModel` of the surface near a crossing. A
model fixes the strands over the diagonals of a square, the arcs of the smoothing and the band
`M.X`, with some conditions of smoothness.

## Main results

* `Published3.Links.SeifertAlgorithm.isHalfTwistedBand_bandModel`: the band of a model is a
  half-twisted band.
* `Published3.Links.SeifertAlgorithm.exists_bandModel_iff`: the half-twisted bands between the
  strands that satisfy the conditions of smoothness are the bands of models.
-/

open Set Knot.SeifertAlgorithm

namespace Published3.Links.SeifertAlgorithm

/-- The window of the models: the square with the half side `3 / 4`. -/
noncomputable def window (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[3 / 4 * p.1, 3 / 4 * p.2]

/-- The window is injective. -/
theorem injective_window : Function.Injective window := fun p q h => by
  have h0 : 3 / 4 * p.1 = 3 / 4 * q.1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : 3 / 4 * p.2 = 3 / 4 * q.2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  exact Prod.ext (by linarith) (by linarith)

/-- The window is continuous. -/
theorem continuous_window : Continuous window :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

/-- The coordinates of a point over the window. -/
theorem lift_window (a b z : ℝ) : lift (window (4 / 3 * a, b)) z = !₂[a, 3 / 4 * b, z] := by
  have h : 3 / 4 * (4 / 3 * a) = a := by ring
  exact congrArg (fun c => !₂[c, 3 / 4 * b, z]) h

/-- **The band of a model is half-twisted.** -/
theorem isHalfTwistedBand_bandModel (M : BandModel) :
    IsHalfTwistedBand window (fun y => M.ζo (3 / 4 * y)) (fun y => M.ζu (3 / 4 * y)) univ M.X := by
  classical
  -- the chain of the band is matched with the four sides of the square
  have hS := Surface.isMarked_image_rectangle (X := ℝ × ℝ) (a := -1) (b := 1) (c := -1) (d := 1)
    (by norm_num) (by norm_num) (Φ := id) continuousOn_id (injOn_id _)
    ⟨fun s => (-1, -1 + s * (1 - -1)), by fun_prop⟩ ⟨fun s => (-1 + s * (1 - -1), 1), by fun_prop⟩
    ⟨fun s => (1, 1 - s * (1 - -1)), by fun_prop⟩ ⟨fun s => (1 - s * (1 - -1), -1), by fun_prop⟩
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  rw [image_id] at hS
  obtain ⟨e, he⟩ := hS.exists_homeomorph_disc M.isMarked rfl
  let β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    if h : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 then e ⟨p, h⟩ else 0
  have hβ : ∀ p (h : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), β p = e ⟨p, h⟩ := fun p h => dif_pos h
  have hs : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 →
      (1 + x) / 2 ∈ Icc (0 : ℝ) 1 ∧ (1 - x) / 2 ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have key := fun i hi s => (hβ _ (hS.subset _ (List.getElem_mem hi) ⟨s, rfl⟩)).trans (he i hi s _)
  have hl : ∀ y ∈ Icc (-1 : ℝ) 1, β (-1, y) = !₂[-M.ρ (3 / 4 * -y), 3 / 4 * -y, 0] := by
    intro y hy
    have e1 : yParam (unitInterval.symm ⟨(1 + y) / 2, (hs hy).1⟩) = 3 / 4 * -y := by
      rw [yParam, unitInterval.coe_symm_eq]
      ring
    rw [← e1]
    refine Eq.trans (congrArg β ?_) (key 0 (by simp) ⟨(1 + y) / 2, (hs hy).1⟩)
    refine Prod.ext rfl ?_
    show y = -1 + (1 + y) / 2 * (1 - -1)
    ring
  have ht : ∀ x ∈ Icc (-1 : ℝ) 1, β (x, 1) = !₂[3 / 4 * x, 3 / 4 * x, M.ζo (3 / 4 * x)] := by
    intro x hx
    have e1 : yParam ⟨(1 + x) / 2, (hs hx).1⟩ = 3 / 4 * x := by
      rw [yParam]
      ring
    rw [← e1]
    refine Eq.trans (congrArg β ?_) (key 1 (by simp) ⟨(1 + x) / 2, (hs hx).1⟩)
    refine Prod.ext ?_ rfl
    show x = -1 + (1 + x) / 2 * (1 - -1)
    ring
  have hr : ∀ y ∈ Icc (-1 : ℝ) 1, β (1, y) = !₂[M.ρ (3 / 4 * y), 3 / 4 * y, 0] := by
    intro y hy
    have e1 : yParam (unitInterval.symm ⟨(1 - y) / 2, (hs hy).2⟩) = 3 / 4 * y := by
      rw [yParam, unitInterval.coe_symm_eq]
      ring
    rw [← e1]
    refine Eq.trans (congrArg β ?_) (key 2 (by simp) ⟨(1 - y) / 2, (hs hy).2⟩)
    refine Prod.ext rfl ?_
    show y = 1 - (1 - y) / 2 * (1 - -1)
    ring
  have hb : ∀ y ∈ Icc (-1 : ℝ) 1, β (-y, -1) = lift (window (-y, y)) (M.ζu (3 / 4 * y)) := by
    intro y hy
    have e1 : yParam ⟨(1 + y) / 2, (hs hy).1⟩ = 3 / 4 * y := by
      rw [yParam]
      ring
    show _ = !₂[3 / 4 * -y, 3 / 4 * y, M.ζu (3 / 4 * y)]
    rw [mul_neg, ← e1]
    refine Eq.trans (congrArg β ?_) (key 3 (by simp) ⟨(1 + y) / 2, (hs hy).1⟩)
    refine Prod.ext ?_ rfl
    show -y = 1 - (1 + y) / 2 * (1 - -1)
    ring
  have hn : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → -x ∈ Icc (-1 : ℝ) 1 := fun h =>
    ⟨by linarith [h.2], by linarith [h.1]⟩
  have hρ : ∀ y ∈ Icc (-1 : ℝ) 1, 0 < 4 / 3 * M.ρ (3 / 4 * y) ∧ 4 / 3 * M.ρ (3 / 4 * y) ≤ 1 :=
    fun y hy => ⟨by linarith [M.ρ_pos (3 / 4 * y)], by
      linarith [M.ρ_le (3 / 4 * y) (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)]⟩
  refine ⟨continuous_window.continuousOn, injective_window.injOn, β, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp e.continuous).congr fun p => (hβ p p.2).symm)
  · intro p hp q hq h
    rw [hβ p hp, hβ q hq] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hβ p hp ▸ (e ⟨p, hp⟩).2
    · intro hq
      obtain ⟨p, hp⟩ := e.surjective ⟨q, hq⟩
      exact ⟨p, p.2, (hβ p p.2).trans (congrArg Subtype.val hp)⟩
  · intro q hq
    obtain ⟨h1, h2, -⟩ := M.subset q hq
    obtain ⟨h3, h4⟩ := abs_le.1 (h2.trans (M.ρ_le _ h1))
    obtain ⟨h5, h6⟩ := abs_le.1 h1
    refine ⟨(4 / 3 * q 0, 4 / 3 * q 1),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    ext i
    fin_cases i
    · show 3 / 4 * (4 / 3 * q 0) = q 0
      ring
    · show 3 / 4 * (4 / 3 * q 1) = q 1
      ring
  · ext q
    constructor
    · rintro ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (ht x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, 1), ⟨hx, rfl⟩, ht x hx⟩
  · ext q
    constructor
    · rintro ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨-x, hn hx, (hb _ (hn hx)).symm.trans (by rw [neg_neg])⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(-y, -1), ⟨hn hy, rfl⟩, hb y hy⟩
  · exact fun y hy => ⟨(4 / 3 * M.ρ (3 / 4 * y), y), ⟨⟨by linarith [hρ y hy], (hρ y hy).2⟩, hy⟩,
      (hρ y hy).1, mem_univ _, (hr y hy).trans (lift_window _ _ _).symm⟩
  · refine fun y hy => ⟨(4 / 3 * -M.ρ (3 / 4 * -y), -y), ⟨⟨?_, ?_⟩, hn hy⟩, ?_,
      mem_univ _, (hl y hy).trans (lift_window _ _ _).symm⟩ <;> linarith [hρ _ (hn hy)]

/-- An end of a half-twisted band between the strands of a model covers the arc of the smoothing on
its side, if the band meets the plane in the two arcs. -/
theorem exists_end_eq (M : BandModel) {β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {κ : ℝ}
    (hκ : κ = 1 ∨ κ = -1) (cβ : ContinuousOn (fun y => β (κ, y)) (Icc (-1) 1))
    (ht : ∃ y ∈ Icc (-1 : ℝ) 1, lift (window (y, y)) (M.ζo (3 / 4 * y)) = β (κ, 1))
    (hb : ∃ y ∈ Icc (-1 : ℝ) 1, lift (window (-y, y)) (M.ζu (3 / 4 * y)) = β (κ, -1))
    (hκ' : ∀ y ∈ Icc (-1 : ℝ) 1, β (κ, y) 2 = 0 ∧ 0 < κ * β (κ, y) 0 ∧
      |β (κ, y) 0| = M.ρ (β (κ, y) 1)) {y : ℝ} (hy : |y| ≤ 3 / 4) :
    ∃ t ∈ Icc (-1 : ℝ) 1, β (κ, t) = !₂[κ * M.ρ y, y, 0] := by
  -- a strand meets the plane of the diagram only in its two end points
  have hend : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → ¬ |3 / 4 * x| < 3 / 4 → x = 1 ∨ x = -1 := by
    intro x hx h
    rw [abs_lt, not_and_or, not_lt, not_lt] at h
    exact h.symm.imp (fun h => by linarith [hx.2]) fun h => by linarith [hx.1]
  have h1 : β (κ, 1) 1 = 3 / 4 * κ := by
    obtain ⟨x, hx, e⟩ := ht
    obtain ⟨h1, h2, -⟩ := hκ' 1 (by norm_num)
    rw [← e] at h1 h2 ⊢
    change M.ζo (3 / 4 * x) = 0 at h1
    change 0 < κ * (3 / 4 * x) at h2
    change 3 / 4 * x = 3 / 4 * κ
    rcases hend hx fun h => (M.ζo_pos _ h).ne' h1 with rfl | rfl <;> rcases hκ with rfl | rfl <;>
      linarith
  have h2 : β (κ, -1) 1 = -(3 / 4 * κ) := by
    obtain ⟨x, hx, e⟩ := hb
    obtain ⟨h1, h2, -⟩ := hκ' (-1) (by norm_num)
    rw [← e] at h1 h2 ⊢
    change M.ζu (3 / 4 * x) = 0 at h1
    change 0 < κ * (3 / 4 * -x) at h2
    change 3 / 4 * x = -(3 / 4 * κ)
    rcases hend hx fun h => (M.ζu_pos _ h).ne' h1 with rfl | rfl <;> rcases hκ with rfl | rfl <;>
      linarith
  have cf : ContinuousOn (fun y => β (κ, y) 1) (uIcc (-1) 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact ((continuous_apply (1 : Fin 3)).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn cβ
  obtain ⟨t, ht', rfl⟩ := intermediate_value_uIcc cf (show y ∈ _ by
    rw [h1, h2, mem_uIcc]
    obtain ⟨h3, h4⟩ := abs_le.1 hy
    rcases hκ with rfl | rfl
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩)
  rw [uIcc_of_le (by norm_num)] at ht'
  obtain ⟨h3, h4, h5⟩ := hκ' t ht'
  refine ⟨t, ht', ?_⟩
  ext i
  fin_cases i
  · show β (κ, t) 0 = κ * M.ρ (β (κ, t) 1)
    rw [← h5]
    rcases hκ with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [abs_of_neg (by linarith)]
      ring
  · rfl
  · exact h3

/-- **The models among the half-twisted bands.** Let the strands and the arcs of the smoothing be
those of a model. A set is the band of a model over them exactly when it is a half-twisted band
between the strands that lies between the walls over the two arcs, agrees with the walls near the
plane, is a smooth surface above the plane and has the strands as its smooth edge there. -/
theorem exists_bandModel_iff (M : BandModel) {X : Set (EuclideanSpace ℝ (Fin 3))} :
    (∃ N : BandModel, N.ρ = M.ρ ∧ N.ζo = M.ζo ∧ N.ζu = M.ζu ∧ N.ε₀ = M.ε₀ ∧ N.X = X) ↔
      IsHalfTwistedBand window (fun y => M.ζo (3 / 4 * y)) (fun y => M.ζu (3 / 4 * y)) univ X ∧
        (∀ q ∈ X, |q 0| ≤ M.ρ (q 1) ∧ 0 ≤ q 2 ∧ q 2 ≤ 1) ∧
        (∀ q : EuclideanSpace ℝ (Fin 3), q 2 ≤ M.ε₀ →
          (q ∈ X ↔ |q 1| ≤ 3 / 4 ∧ |q 0| = M.ρ (q 1) ∧ 0 ≤ q 2 ∧ q 2 ≤ M.ζo (q 1))) ∧
        (∀ q ∈ X, 0 < q 2 → q ∉ strands M.ζo M.ζu → Knot.IsSurfaceAt X q) ∧
        ∀ q ∈ strands M.ζo M.ζu, 0 < q 2 →
          Knot.IsSurfaceWithEdgeAt X (strands M.ζo M.ζu) q := by
  constructor
  · rintro ⟨N, h1, h2, h3, h4, rfl⟩
    have h := isHalfTwistedBand_bandModel N
    rw [← h1, ← h2, ← h3, ← h4]
    exact ⟨h, fun q hq => (N.subset q hq).2, N.low, N.isSurfaceAt, N.isSurfaceWithEdgeAt⟩
  · rintro ⟨⟨-, -, β, cβ, iβ, rfl, hw, ht, hb, hr, hl⟩, h1, h2, h3, h4⟩
    have hn : ∀ {x : ℝ}, |x| ≤ 3 / 4 → 4 / 3 * x ∈ Icc (-1 : ℝ) 1 := fun h =>
      ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
    have h34 : ∀ x : ℝ, 3 / 4 * (4 / 3 * x) = x := fun x => by ring
    have ho : ∀ y : ℝ, |y| ≤ 3 / 4 → (!₂[y, y, M.ζo y] : EuclideanSpace ℝ (Fin 3)) ∈
        β '' (Icc (-1) 1 ×ˢ {1}) := fun y hy => ht.symm ▸ ⟨4 / 3 * y, hn hy,
      (lift_window _ _ _).trans (by simp only [h34])⟩
    have hu : ∀ y : ℝ, |y| ≤ 3 / 4 → (!₂[-y, y, M.ζu y] : EuclideanSpace ℝ (Fin 3)) ∈
        β '' (Icc (-1) 1 ×ˢ {-1}) := fun y hy => hb.symm ▸ ⟨4 / 3 * y, hn hy,
      (congrArg (fun x => lift (window (x, _)) _) (mul_neg _ _).symm).trans
        ((lift_window _ _ _).trans (by simp only [h34]))⟩
    have hend : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) →
        (∀ y ∈ Icc (-1 : ℝ) 1, ∃ p ∈ Diagram.PlaneDiagram.square,
          0 < κ * p.1 ∧ β (κ, y) = lift (window p) 0) →
        ∀ y : ℝ, |y| ≤ 3 / 4 → ∃ t ∈ Icc (-1 : ℝ) 1, β (κ, t) = !₂[κ * M.ρ y, y, 0] := by
      intro κ hκ h y hy
      have hκ1 : κ ∈ Icc (-1 : ℝ) 1 := by rcases hκ with rfl | rfl <;> norm_num
      refine exists_end_eq M hκ (cβ.comp (by fun_prop) fun y hy => ⟨hκ1, hy⟩)
        (ht.subset ⟨(κ, 1), ⟨hκ1, rfl⟩, rfl⟩) (hb.subset ⟨(κ, -1), ⟨hκ1, rfl⟩, rfl⟩)
        (fun y hy => ?_) hy
      obtain ⟨p, -, hp, e⟩ := h y hy
      have h5 : β (κ, y) 2 = 0 := by
        rw [e]
        rfl
      refine ⟨h5, ?_, ((h2 _ (h5.trans_le M.ε₀_pos.le)).1 ⟨_, ⟨hκ1, hy⟩, rfl⟩).2.1⟩
      rw [e]
      change 0 < κ * (3 / 4 * p.1)
      linarith
    refine ⟨{ M with
      X := β '' Diagram.PlaneDiagram.square
      subset := fun q hq => ⟨?_, h1 q hq⟩
      low := h2
      strands_subset := ?_
      isSurfaceAt := h3
      isSurfaceWithEdgeAt := h4
      isMarked := ?_ }, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨p, hp, e⟩ := hw q hq
      have e1 : 3 / 4 * p.2 = q 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
      rw [← e1]
      exact abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    · rintro q ⟨y, hy, rfl | rfl⟩
      · exact image_mono (prod_mono subset_rfl (by norm_num)) (ho y hy)
      · exact image_mono (prod_mono subset_rfl (by norm_num)) (hu y hy)
    · have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      have m2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      have hI : ∀ s : unitInterval, -1 + (s : ℝ) * (1 - -1) ∈ Icc (-1 : ℝ) 1 ∧
          1 - (s : ℝ) * (1 - -1) ∈ Icc (-1 : ℝ) 1 := fun s =>
        ⟨⟨by linarith [s.2.1], by linarith [s.2.2]⟩, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩⟩
      have hS := Surface.isMarked_image_rectangle (a := -1) (b := 1) (c := -1) (d := 1)
        (by norm_num) (by norm_num) cβ iβ
        ⟨fun s => β (-1, -1 + s * (1 - -1)), cβ.comp_continuous (by fun_prop) fun s =>
          ⟨m2, (hI s).1⟩⟩
        ⟨fun s => β (-1 + s * (1 - -1), 1), cβ.comp_continuous (by fun_prop) fun s =>
          ⟨(hI s).1, m1⟩⟩
        ⟨fun s => β (1, 1 - s * (1 - -1)), cβ.comp_continuous (by fun_prop) fun s =>
          ⟨m1, (hI s).2⟩⟩
        ⟨fun s => β (1 - s * (1 - -1), -1), cβ.comp_continuous (by fun_prop) fun s =>
          ⟨(hI s).2, m2⟩⟩ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
      have hs : ∀ x ∈ Icc (-1 : ℝ) 1, (∃ s : unitInterval, -1 + (s : ℝ) * (1 - -1) = x) ∧
          ∃ s : unitInterval, 1 - (s : ℝ) * (1 - -1) = x := fun x hx =>
        ⟨⟨⟨(1 + x) / 2, by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩,
          ⟨⟨(1 - x) / 2, by linarith [hx.2], by linarith [hx.1]⟩, by ring⟩⟩
      refine hS.of_subset M.isMarked.isClosedChain ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
        iUnion_iUnion_eq_left]
      refine union_subset_union ?_ (union_subset_union ?_ (union_subset_union ?_ ?_))
      · rintro _ ⟨s, rfl⟩
        obtain ⟨t, ht, e⟩ := hend (-1) (Or.inr rfl) (fun y hy => (hl y hy).imp fun p hp =>
          ⟨hp.1, by linarith [hp.2.1], hp.2.2.2⟩) _ (abs_yParam_le (unitInterval.symm s))
        obtain ⟨s', rfl⟩ := (hs t ht).1
        exact ⟨s', e.trans (by rw [neg_one_mul]; rfl)⟩
      · rintro _ ⟨s, rfl⟩
        obtain ⟨⟨x, _⟩, ⟨hx, rfl⟩, e⟩ := ho _ (abs_yParam_le s)
        obtain ⟨s', rfl⟩ := (hs x hx).1
        exact ⟨s', e⟩
      · rintro _ ⟨s, rfl⟩
        obtain ⟨t, ht, e⟩ := hend 1 (Or.inl rfl) (fun y hy => (hr y hy).imp fun p hp =>
          ⟨hp.1, by linarith [hp.2.1], hp.2.2.2⟩) _ (abs_yParam_le (unitInterval.symm s))
        obtain ⟨s', rfl⟩ := (hs t ht).2
        exact ⟨s', e.trans (by rw [one_mul]; rfl)⟩
      · rintro _ ⟨s, rfl⟩
        obtain ⟨⟨x, _⟩, ⟨hx, rfl⟩, e⟩ := hu _ (abs_yParam_le s)
        obtain ⟨s', rfl⟩ := (hs x hx).2
        exact ⟨s', e⟩

end Published3.Links.SeifertAlgorithm
