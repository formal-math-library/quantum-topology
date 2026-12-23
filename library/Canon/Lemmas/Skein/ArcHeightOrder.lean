/-
Two arcs of a boundary tangle which leave one boundary edge for two other edges: which of the
two ends higher over the common edge is invariant under isotopy.
-/
import Canon.Lemmas.Skein.BigonTriangleExchange
import Canon.Lemmas.Skein.EdgeWordBasic

/-!
# The height order of two arcs over a shared boundary edge

Let `C`, `D`, `D'` be boundary edges of a surface `S`, connected components of its boundary.  A
tangle of the thickened surface with ends over the boundary *has an arc from `C` to `D` above an
arc from `C` to `D'`* when two of its arcs join `C` to `D` and `C` to `D'` and the end of the
first over `C` is higher than the end of the second over `C`.  During an isotopy an end stays
over its edge and two ends over one edge keep the order of their heights, so this property is
invariant under isotopy.  No labels of the ends are used: it tells tangles apart whose ends
carry no state.

In the strip without the point `(1, 1/2)` of its right edge, the two parallel arcs at the
levels `0` and `1` have the property, for the left edge and the upper and the lower right edge,
exactly when the arc at the level `1` has the higher left end.  So two such pairs of arcs in
which the order of the heights of the left ends differs are not isotopic.

## Main definitions and statements

* `Skein.StatedTangle.HasArcAbove C D D' T`: the property.
* `Skein.StatedTangle.hasArcAbove_iff`: the property in a parametrisation.
* `Skein.StatedTangle.IsotopicB.hasArcAbove_iff`, `Skein.StatedTangle.hasArcAbove_iff_of_eqvGen`:
  invariance under isotopy.
* `Skein.BigonTriangle.hasArcAbove_pairTangle_iff`: the two parallel arcs of the strip without
  a point.
* `Skein.BigonTriangle.not_eqvGen_pairTangle`: two pairs of parallel arcs with the two orders
  of the heights of their left ends are not isotopic.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {L : Type*} {C D D' : Set S}

/-- The tangle `T` *has an arc from `C` to `D` above an arc from `C` to `D'`*: there are end
points `p`, `q`, `p'`, `q'` of `T`, over `C`, `D`, `C`, `D'`, such that `p` and `q` lie on one
component of `T`, `p'` and `q'` lie on another one, and `p` is higher than `p'`. -/
def StatedTangle.HasArcAbove (C D D' : Set S) (T : StatedTangle I (I.boundary S) L) : Prop :=
  ∃ p ∈ T.endPoints, ∃ q ∈ T.endPoints, ∃ p' ∈ T.endPoints, ∃ q' ∈ T.endPoints,
    Joined T.1.1 p q ∧ Joined T.1.1 p' q' ∧ ¬Joined T.1.1 p p' ∧
      p.1 ∈ C ∧ q.1 ∈ D ∧ p'.1 ∈ C ∧ q'.1 ∈ D' ∧ p'.2 < p.2

omit [T2Space S] in
/-- A connected component of the boundary is a boundary edge: it lies in the boundary and is
the component of each of its points. -/
theorem isEdge_connectedComponentIn (x : S) :
    ∀ y ∈ connectedComponentIn (I.boundary S) x,
      y ∈ I.boundary S ∧
        connectedComponentIn (I.boundary S) y = connectedComponentIn (I.boundary S) x :=
  fun _ hy => ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy).symm⟩

/-- **The property in a parametrisation.**  A tangle has an arc from the boundary edge `C` to
`D` above an arc from `C` to `D'` exactly when two different rectangles of a parametrisation
have ends over `C` and `D`, and over `C` and `D'`, the end over `C` of the first being the
higher one. -/
theorem StatedTangle.hasArcAbove_iff {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ}
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {T : StatedTangle I (I.boundary S) L} (h : IsTangleParam I (I.boundary S) c a)
    (hB : T.1.1 = bandSystemSet c a) :
    T.HasArcAbove C D D' ↔ ∃ e₁ e₂ e₁' e₂' : Fin m × Bool,
      e₁.1 = e₂.1 ∧ e₁'.1 = e₂'.1 ∧ e₁.1 ≠ e₁'.1 ∧ IsEdgeEnd C a e₁ ∧ IsEdgeEnd D a e₂ ∧
        IsEdgeEnd C a e₁' ∧ IsEdgeEnd D' a e₂' ∧ endHeight a e₁' < endHeight a e₁ := by
  have hedge : ∀ {F : Set S} {p : S × ℝ} {e : Fin m × Bool}, p ∈ endSegment a e → p.1 ∈ F →
      IsEdgeEnd F a e := by
    intro F p e hp hF
    unfold IsEdgeEnd
    rw [← h.fst_eq_of_mem_endSegment hp]
    exact hF
  constructor
  · rintro ⟨p, hp, q, hq, p', hp', q', hq', hj, hj', hnj, hpC, hqD, hp'C, hq'D', hlt⟩
    obtain ⟨e₁, he₁⟩ := (StatedTangle.mem_endPoints_iff_of_fst h hB).1 hp
    obtain ⟨e₂, he₂⟩ := (StatedTangle.mem_endPoints_iff_of_fst h hB).1 hq
    obtain ⟨e₁', he₁'⟩ := (StatedTangle.mem_endPoints_iff_of_fst h hB).1 hp'
    obtain ⟨e₂', he₂'⟩ := (StatedTangle.mem_endPoints_iff_of_fst h hB).1 hq'
    rw [hB] at hj hj' hnj
    have hne : e₁.1 ≠ e₁'.1 := fun he => hnj ((h.joined_endSegment_iff he₁ he₁').2 he)
    have hC₁ : IsEdgeEnd C a e₁ := hedge he₁ hpC
    have hC₁' : IsEdgeEnd C a e₁' := hedge he₁' hp'C
    refine ⟨e₁, e₂, e₁', e₂', (h.joined_endSegment_iff he₁ he₂).1 hj,
      (h.joined_endSegment_iff he₁' he₂').1 hj', hne, hC₁, hedge he₂ hqD, hC₁',
      hedge he₂' hq'D', ?_⟩
    exact (h.snd_lt_snd_iff_of_connectedComponentIn_eq
      (fun he => hne (congrArg Prod.fst he).symm) (hC₁'.connectedComponentIn_eq hC hC₁) he₁'
      he₁).1 hlt
  · rintro ⟨e₁, e₂, e₁', e₂', h12, h12', hne, hC₁, hD₂, hC₁', hD₂', hlt⟩
    have hm : ∀ e : Fin m × Bool, a e.1 (endParam e.2, 0) ∈ T.endPoints := fun e =>
      (StatedTangle.mem_endPoints_iff_of_fst h hB).2 ⟨e, endMid_mem a e⟩
    refine ⟨_, hm e₁, _, hm e₂, _, hm e₁', _, hm e₂', ?_, ?_, ?_, hC₁, hD₂, hC₁', hD₂', hlt⟩
    · rw [hB]
      exact (h.joined_endSegment_iff (endMid_mem a e₁) (endMid_mem a e₂)).2 h12
    · rw [hB]
      exact (h.joined_endSegment_iff (endMid_mem a e₁') (endMid_mem a e₂')).2 h12'
    · rw [hB]
      exact fun hj => hne ((h.joined_endSegment_iff (endMid_mem a e₁) (endMid_mem a e₁')).1 hj)

/-- **Invariance under isotopy.**  During an isotopy the ends stay over their boundary edges,
and two ends over one edge keep the order of their heights: isotopic tangles have an arc from
`C` to `D` above an arc from `C` to `D'` together. -/
theorem StatedTangle.IsotopicB.hasArcAbove_iff
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (hD : ∀ x ∈ D, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = D)
    (hD' : ∀ x ∈ D', x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = D')
    {T T' : StatedTangle I (I.boundary S) L} (hT : T.IsotopicB T') :
    T.HasArcAbove C D D' ↔ T'.HasArcAbove C D D' := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT0, hT1⟩ := hT
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [StatedTangle.hasArcAbove_iff hC (hpar 0 h0) (congrArg Prod.fst hT0),
    StatedTangle.hasArcAbove_iff hC (hpar 1 h1) (congrArg Prod.fst hT1)]
  have key : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ u₁ ∈ Icc (0 : ℝ) 1,
      (∃ e₁ e₂ e₁' e₂' : Fin m × Bool, e₁.1 = e₂.1 ∧ e₁'.1 = e₂'.1 ∧ e₁.1 ≠ e₁'.1 ∧
        IsEdgeEnd C (a u₀) e₁ ∧ IsEdgeEnd D (a u₀) e₂ ∧ IsEdgeEnd C (a u₀) e₁' ∧
          IsEdgeEnd D' (a u₀) e₂' ∧ endHeight (a u₀) e₁' < endHeight (a u₀) e₁) →
      ∃ e₁ e₂ e₁' e₂' : Fin m × Bool, e₁.1 = e₂.1 ∧ e₁'.1 = e₂'.1 ∧ e₁.1 ≠ e₁'.1 ∧
        IsEdgeEnd C (a u₁) e₁ ∧ IsEdgeEnd D (a u₁) e₂ ∧ IsEdgeEnd C (a u₁) e₁' ∧
          IsEdgeEnd D' (a u₁) e₂' ∧ endHeight (a u₁) e₁' < endHeight (a u₁) e₁ := by
    rintro u₀ hu₀ u₁ hu₁ ⟨e₁, e₂, e₁', e₂', h12, h12', hne, hC₁, hD₂, hC₁', hD₂', hlt⟩
    exact ⟨e₁, e₂, e₁', e₂', h12, h12', hne,
      isEdgeEnd_of_deformation hC hsm hpar e₁ hu₀ hu₁ hC₁,
      isEdgeEnd_of_deformation hD hsm hpar e₂ hu₀ hu₁ hD₂,
      isEdgeEnd_of_deformation hC hsm hpar e₁' hu₀ hu₁ hC₁',
      isEdgeEnd_of_deformation hD' hsm hpar e₂' hu₀ hu₁ hD₂',
      endHeight_lt_of_deformation hC hsm hpar hu₀ hu₁ hC₁' hC₁ hlt⟩
  exact ⟨key 0 h0 1 h1, key 1 h1 0 h0⟩

/-- Tangles joined by a chain of isotopies have an arc from `C` to `D` above an arc from `C` to
`D'` together. -/
theorem StatedTangle.hasArcAbove_iff_of_eqvGen
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (hD : ∀ x ∈ D, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = D)
    (hD' : ∀ x ∈ D', x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = D')
    {T T' : StatedTangle I (I.boundary S) L}
    (h : Relation.EqvGen StatedTangle.IsotopicB T T') :
    T.HasArcAbove C D D' ↔ T'.HasArcAbove C D D' := by
  induction h with
  | rel _ _ h => exact h.hasArcAbove_iff hC hD hD'
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### The two parallel arcs of the strip without a point -/

namespace BigonTriangle

variable {L : Type*} {m : ℕ}

/-- **The ends of ribbons over a boundary edge.**  An end of a ribbon lies over the boundary
edge of the boundary point `x₀` exactly when the point under it has the first coordinate of
`x₀` and, on the right edge, lies on the same side of the removed point. -/
theorem isEdgeEnd_ribbonBand_iff {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    {x₀ : surface} (hx₀ : x₀ ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) (e : Fin m × Bool) :
    IsEdgeEnd (connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x₀)
        (fun j => ribbonBand (X j) (Y j) (H j)) e ↔
      ((x₀ : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = X e.1 (endParam e.2) ∧
        (((x₀ : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
          (1 / 2 < (x₀ : Icc (0 : ℝ) 1 × ℝ).2 ↔ 1 / 2 < Y e.1 (endParam e.2))) := by
  have ht : endParam e.2 ∈ Icc (0 : ℝ) 1 := by
    cases e.2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hy : curve (X e.1) (Y e.1) (endParam e.2) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface :=
    (h.isTangleParam fun i : Fin 0 => i.elim0).end_mem e
  have key : IsEdgeEnd (connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x₀)
        (fun j => ribbonBand (X j) (Y j) (H j)) e ↔
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x₀ =
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
          (curve (X e.1) (Y e.1) (endParam e.2)) :=
    ⟨fun he => connectedComponentIn_eq he, fun he => by
      show curve (X e.1) (Y e.1) (endParam e.2) ∈ _
      rw [he]
      exact mem_connectedComponentIn hy⟩
  rw [key, connectedComponentIn_eq_iff hx₀ hy, h.curve_fst e.1 ht, h.curve_snd e.1 ht]

/-- **The two parallel arcs.**  Let `x` be a point of the left edge of the surface, `y` a point
of its upper right edge and `y'` a point of its lower right edge.  The two parallel arcs at the
levels `0` and `1` have an arc from the edge of `x` to the edge of `y` above an arc from the
edge of `x` to the edge of `y'` exactly when the left end of the arc at the level `1` is the
higher one. -/
theorem hasArcAbove_pairTangle_iff {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hr : Fin 2 → ℝ) (σ : Fin 2 → Bool → L) {x y y' : surface}
    (hx : ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0)
    (hy : ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1) (hy2 : 1 / 2 < (y : Icc (0 : ℝ) 1 × ℝ).2)
    (hy' : ((y' : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1) (hy2' : (y' : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2) :
    (pairTangle hl hL hr σ).HasArcAbove
        (connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x)
        (connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) y)
        (connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) y') ↔
      hl 0 < hl 1 := by
  have hfam := isRibbonFamily_pair hL hr
  have hn : ¬1 / 2 < (y' : Icc (0 : ℝ) 1 × ℝ).2 := not_lt.2 hy2'.le
  have hy2s : (2 : ℝ)⁻¹ < (y : Icc (0 : ℝ) 1 × ℝ).2 := by rwa [one_div] at hy2
  have hns : ¬(2 : ℝ)⁻¹ < (y' : Icc (0 : ℝ) 1 × ℝ).2 := by rwa [one_div] at hn
  have hC : ∀ e : Fin 2 × Bool,
      IsEdgeEnd (connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x)
        (fun j => ribbonBand ((fun (_ : Fin 2) t => t) j)
          ((fun j _ => (![0, 1] : Fin 2 → ℝ) j) j) ((fun j t => hl j + (hr j - hl j) * t) j))
        e ↔ e.2 = false := by
    rintro ⟨j, b⟩
    rw [isEdgeEnd_ribbonBand_iff hfam ((mem_boundary_iff _).2 (Or.inl hx)), hx]
    cases b <;> simp [endParam]
  have hD : ∀ e : Fin 2 × Bool,
      IsEdgeEnd (connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) y)
        (fun j => ribbonBand ((fun (_ : Fin 2) t => t) j)
          ((fun j _ => (![0, 1] : Fin 2 → ℝ) j) j) ((fun j t => hl j + (hr j - hl j) * t) j))
        e ↔ e = (1, true) := by
    rintro ⟨j, b⟩
    rw [isEdgeEnd_ribbonBand_iff hfam ((mem_boundary_iff _).2 (Or.inr hy)), hy]
    fin_cases j <;> cases b <;> simp [endParam, hy2s]
    norm_num
  have hD' : ∀ e : Fin 2 × Bool,
      IsEdgeEnd (connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) y')
        (fun j => ribbonBand ((fun (_ : Fin 2) t => t) j)
          ((fun j _ => (![0, 1] : Fin 2 → ℝ) j) j) ((fun j t => hl j + (hr j - hl j) * t) j))
        e ↔ e = (0, true) := by
    rintro ⟨j, b⟩
    rw [isEdgeEnd_ribbonBand_iff hfam ((mem_boundary_iff _).2 (Or.inr hy')), hy']
    fin_cases j <;> cases b <;> simp [endParam, hns]
    norm_num
  have hheight : ∀ j : Fin 2, endHeight
      (fun j => ribbonBand ((fun (_ : Fin 2) t => t) j)
        ((fun j _ => (![0, 1] : Fin 2 → ℝ) j) j) ((fun j t => hl j + (hr j - hl j) * t) j))
      (j, false) = hl j := by
    intro j
    simp [endHeight, ribbonBand, verticalBand, endParam]
  refine (StatedTangle.hasArcAbove_iff (isEdge_connectedComponentIn _)
    (hfam.isTangleParam fun i : Fin 0 => i.elim0) rfl).trans ?_
  constructor
  · rintro ⟨⟨j₁, b₁⟩, e₂, ⟨j₁', b₁'⟩, e₂', h12, h12', -, hC₁, hD₂, hC₁', hD₂', hlt⟩
    obtain rfl := (hD e₂).1 hD₂
    obtain rfl := (hD' e₂').1 hD₂'
    obtain rfl : b₁ = false := (hC _).1 hC₁
    obtain rfl : b₁' = false := (hC _).1 hC₁'
    obtain rfl : j₁ = 1 := h12
    obtain rfl : j₁' = 0 := h12'
    rwa [hheight, hheight] at hlt
  · intro hlt
    refine ⟨(1, false), (1, true), (0, false), (0, true), rfl, rfl, by decide, (hC _).2 rfl,
      (hD _).2 rfl, (hC _).2 rfl, (hD' _).2 rfl, ?_⟩
    rwa [hheight, hheight]

/-- **Two parallel arcs with the other order of their left ends are not isotopic**: no chain
of isotopies joins two parallel arcs in which the arc at the level `1` has the higher left end
to two parallel arcs in which it has the lower left end, whatever the labels. -/
theorem not_eqvGen_pairTangle {hl hl' : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hL' : ∀ i j, i ≠ j → 1 ≤ |hl' i - hl' j|) (hr hr' : Fin 2 → ℝ) (σ σ' : Fin 2 → Bool → L)
    (h : hl 0 < hl 1) (h' : hl' 1 < hl' 0) :
    ¬Relation.EqvGen StatedTangle.IsotopicB (pairTangle hl hL hr σ)
      (pairTangle hl' hL' hr' σ') := by
  intro he
  have hmem : ∀ {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1), (t = 1 → y ≠ 1 / 2) →
      (toSurface (⟨t, ht⟩, y) : Icc (0 : ℝ) 1 × ℝ) = (⟨t, ht⟩, y) := fun _ hy =>
    coe_toSurface ((mem_surface_iff _).2 hy)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx := hmem (y := 0) h0 fun h => absurd h zero_ne_one
  have hy := hmem (y := 1) h1 fun _ => by norm_num
  have hy' := hmem (y := 0) h1 fun _ => by norm_num
  have e := StatedTangle.hasArcAbove_iff_of_eqvGen
    (isEdge_connectedComponentIn (I := (𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (toSurface (⟨0, h0⟩, 0)))
    (isEdge_connectedComponentIn (I := (𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (toSurface (⟨1, h1⟩, 1)))
    (isEdge_connectedComponentIn (I := (𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (toSurface (⟨1, h1⟩, 0))) he
  rw [hasArcAbove_pairTangle_iff hL hr σ (by rw [hx]) (by rw [hy]) (by rw [hy]; norm_num)
      (by rw [hy']) (by rw [hy']; norm_num),
    hasArcAbove_pairTangle_iff hL' hr' σ' (by rw [hx]) (by rw [hy]) (by rw [hy]; norm_num)
      (by rw [hy']) (by rw [hy']; norm_num)] at e
  exact lt_asymm (e.1 h) h'

end BigonTriangle

end Skein
