/-
The middle polygons of the parallel cells and the segments across them.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.MiddleCells
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatBase

/-!
# The middle polygons of parallel cells

The corners of a cell between two discs are the ends of its segments across, one in each gap it
meets on the edges of the complex.  Cells with a segment in the same gap have the same segment,
perhaps turned over, and where they share a face of the middle polygons they turn it over alike.
The faces of such a cell are those of the middle polygon, at one end or at both.

## Main definitions and results

* `LowDimensionalTopology.Tower.fibreEnd`, `LowDimensionalTopology.Tower.fibreMid`: the segments and their middles.
* `LowDimensionalTopology.Tower.exists_flip_of_fibreMid_eq`, `exists_flip_of_face`: common segments agree.
* `LowDimensionalTopology.Tower.isFaceOf_iff_of_between`: the faces are products.
* `LowDimensionalTopology.Tower.card_between_le`: as many cells as discs at most.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N} {t u : τ}
  {p : Position x t} {q : Position x u} {k l : Fin 7}

/-- The end of a segment across a cell, among the weights on the labels. -/
def fibreEnd (V : τ → Fin 4 → Fin N) (p : Position x t) (k : Fin 7) (c : CrossingEdge k × Bool) :
    Fin N → ℝ :=
  placeMap V t (edgePoint c.1.1.1 c.1.1.2 (cornerRatio p k c))

/-- The middle of a segment across a cell: a corner of the middle polygon. -/
def fibreMid (V : τ → Fin 4 → Fin N) (p : Position x t) (k : Fin 7) (e : CrossingEdge k) :
    Fin N → ℝ :=
  placeMap V t
    (edgePoint e.1.1 e.1.2 (((gapIndex p k e.1.1 : ℝ) + 1 / 2) / edgeGaps x t e.1.1 e.1.2))

/-- Two points inside edges are one only on one edge, at one place. -/
theorem eq_or_swap_of_edgePoint_eq (hV : ∀ t, Function.Injective (V t)) {a b a' b' : Fin 4}
    (hab : a ≠ b) (hab' : a' ≠ b') {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (he : placeMap V t (edgePoint a b r) = placeMap V u (edgePoint a' b' r')) :
    V t a = V u a' ∧ V t b = V u b' ∧ r = r' ∨ V t a = V u b' ∧ V t b = V u a' ∧ r = 1 - r' := by
  rw [placeMap_edgePoint, placeMap_edgePoint] at he
  have hne := (hV t).ne hab
  have hne' := (hV u).ne hab'
  have ha := congrFun he (V t a)
  have hb := congrFun he (V t b)
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
    Pi.single_eq_of_ne hne.symm, add_zero, zero_add] at ha hb
  have key : ∀ v, v ≠ V u a' → v ≠ V u b' →
      (Pi.single (V u a') (1 - r') : Fin N → ℝ) v + (Pi.single (V u b') r' : Fin N → ℝ) v = 0 :=
    fun v h₁ h₂ => by simp [h₁, h₂]
  have hA : V t a = V u a' ∨ V t a = V u b' := by
    by_contra g
    rw [not_or] at g
    rw [key _ g.1 g.2] at ha
    linarith [hr.2]
  have hB : V t b = V u a' ∨ V t b = V u b' := by
    by_contra g
    rw [not_or] at g
    rw [key _ g.1 g.2] at hb
    linarith [hr.1]
  rcases hA with g₁ | g₁ <;> rcases hB with g₂ | g₂
  · exact absurd (g₁.trans g₂.symm) hne
  · exact Or.inl ⟨g₁, g₂, by simp [g₁, hne'] at ha; linarith⟩
  · exact Or.inr ⟨g₁, g₂, by simp [g₁, hne'.symm] at ha; linarith⟩
  · exact absurd (g₁.trans g₂.symm) hne

variable (h : IsLabelledNumbers V x) (hk : IsBetween p k)
include h hk

/-- The place of a point of a gap on its edge. -/
theorem gapRatio_mem_Ioo (e : CrossingEdge k) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ((gapIndex p k e.1.1 : ℝ) + σ) / edgeGaps x t e.1.1 e.1.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := gapIndex_succ_lt h.numbers hk e
  have h₀' : (1 : ℝ) ≤ gapIndex p k e.1.1 := by exact_mod_cast h₀
  have h₁' : (gapIndex p k e.1.1 : ℝ) + 1 < edgeGaps x t e.1.1 e.1.2 := by exact_mod_cast h₁
  have hn : (0 : ℝ) < edgeGaps x t e.1.1 e.1.2 := by linarith
  exact ⟨div_pos (by linarith [hσ.1]) hn, by rw [div_lt_one hn]; linarith [hσ.2]⟩

/-- **Cells with a point at the same place of a gap share the whole gap.** -/
theorem gap_match {e : CrossingEdge k} {e' : CrossingEdge l} {σ σ' : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hσ' : σ' ∈ Ioo (0 : ℝ) 1)
    (he : placeMap V t (edgePoint e.1.1 e.1.2
        (((gapIndex p k e.1.1 : ℝ) + σ) / edgeGaps x t e.1.1 e.1.2)) =
      placeMap V u (edgePoint e'.1.1 e'.1.2
        (((gapIndex q l e'.1.1 : ℝ) + σ') / edgeGaps x u e'.1.1 e'.1.2))) :
    ∃ f : Bool, σ' = (if f then 1 - σ else σ) ∧ ∀ ρ : ℝ,
      placeMap V t (edgePoint e.1.1 e.1.2
          (((gapIndex p k e.1.1 : ℝ) + ρ) / edgeGaps x t e.1.1 e.1.2)) =
        placeMap V u (edgePoint e'.1.1 e'.1.2
          (((gapIndex q l e'.1.1 : ℝ) + (if f then 1 - ρ else ρ)) /
            edgeGaps x u e'.1.1 e'.1.2)) := by
  have hr := gapRatio_mem_Ioo h hk e (Ioo_subset_Icc_self hσ)
  obtain ⟨-, hi⟩ := gapIndex_succ_lt h.numbers hk e
  set n := edgeGaps x t e.1.1 e.1.2
  set i := gapIndex p k e.1.1
  set i' := gapIndex q l e'.1.1
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- integers differ by less than one
  have hint : ∀ z w : ℤ, |(z : ℝ) - w| < 1 → z = w := fun z w g => by
    have : |z - w| < 1 := by exact_mod_cast g
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
  rcases eq_or_swap_of_edgePoint_eq h.label_injective e.ne e'.ne hr he with
    ⟨g₁, g₂, g₃⟩ | ⟨g₁, g₂, g₃⟩
  · have hnn : edgeGaps x u e'.1.1 e'.1.2 = n := (h.edgeGaps_eq _ _ _ _ _ _ g₁ g₂).symm
    rw [hnn] at g₃ ⊢
    rw [div_left_inj' hn] at g₃
    obtain hii : (i : ℤ) = i' := hint _ _ (by
      rw [abs_lt]; push_cast; constructor <;> linarith [hσ.1, hσ.2, hσ'.1, hσ'.2])
    have hii' : (i : ℝ) = i' := by exact_mod_cast hii
    refine ⟨false, by simp only [Bool.false_eq_true, if_false]; linarith, fun ρ => ?_⟩
    simp only [placeMap_edgePoint, g₁, g₂, hii', Bool.false_eq_true, if_false]
  · have hnn : edgeGaps x u e'.1.1 e'.1.2 = n := by
      rw [edgeGaps_comm]
      exact (h.edgeGaps_eq _ _ _ _ _ _ g₁ g₂).symm
    rw [hnn] at g₃ ⊢
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hn] at g₃
    obtain hii : (i : ℤ) + i' + 1 = n := hint _ _ (by
      rw [abs_lt]; push_cast; constructor <;> linarith [hσ.1, hσ.2, hσ'.1, hσ'.2])
    have hii' : (i : ℝ) + i' + 1 = n := by exact_mod_cast hii
    refine ⟨true, by simp only [if_true]; linarith, fun ρ => ?_⟩
    have hρ : ((i' : ℝ) + (1 - ρ)) / n = 1 - (i + ρ) / n := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hn]; linarith
    simp only [placeMap_edgePoint, g₁, g₂, if_true, hρ, sub_sub_cancel]
    exact add_comm _ _

/-- **Cells with a segment in the same gap have the same segment.** -/
theorem exists_flip_of_fibreMid_eq {e : CrossingEdge k} {e' : CrossingEdge l}
    (hmid : fibreMid V p k e = fibreMid V q l e') :
    ∃ f : Bool, ∀ s, fibreEnd V p k (e, s) = fibreEnd V q l (e', xor s f) := by
  obtain ⟨f, -, hf⟩ := gap_match h hk ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hmid
  refine ⟨f, fun s => (hf (if s then 1 / 4 else 3 / 4)).trans ?_⟩
  cases s <;> cases f <;> norm_num [fibreEnd, cornerRatio]

/-- Segments with a common end are one. -/
theorem fibreMid_eq_of_fibreEnd_eq {c : CrossingEdge k × Bool} {c' : CrossingEdge l × Bool}
    (hend : fibreEnd V p k c = fibreEnd V q l c') : fibreMid V p k c.1 = fibreMid V q l c'.1 := by
  obtain ⟨f, -, hf⟩ := gap_match h hk (σ := if c.2 then 1 / 4 else 3 / 4)
    (σ' := if c'.2 then 1 / 4 else 3 / 4)
    (by split_ifs <;> constructor <;> norm_num) (by split_ifs <;> constructor <;> norm_num) hend
  refine (hf (1 / 2)).trans ?_
  cases f <;> norm_num [fibreMid]

variable (hne : (cutBody (positionCuts p)).Nonempty)
include hne

/-- The ends are the corners of the cell. -/
theorem fibreEnd_eq (c : CrossingEdge k × Bool) :
    fibreEnd V p k c =
      placeMap V t (cutPoint _ (betweenCorner h.numbers hk hne c)) := by
  rw [cutPoint_betweenCorner, fibreEnd]

/-- Different segments have different ends. -/
theorem fibreEnd_injective : Function.Injective (fibreEnd V p k) := fun c c' he => by
  rw [fibreEnd_eq h hk hne, fibreEnd_eq h hk hne] at he
  exact (betweenCorner_bijective h.numbers hk hne).1 (h.isCellFamily.corner_injective ⟨t, p⟩
    (placeMap_injective h.label_injective t he))

open scoped Classical in
/-- The edges across a cell in a face of the middle polygon, given by corners of the tetrahedron
that they avoid. -/
def baseFace (k : Fin 7) (R : Finset (Fin 4)) : Finset (CrossingEdge k) :=
  Finset.univ.filter fun e => e.1.1 ∉ R ∧ e.1.2 ∉ R

open scoped Classical in
/-- **The faces of a cell are faces of its middle polygon, at one end or at both.** -/
theorem isFaceOf_iff_of_between (C : Finset (Fin N → ℝ)) :
    IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1) ⟨t, p⟩ C ↔
      ∃ (R : Finset (Fin 4)) (U : Finset Bool), U.Nonempty ∧ (baseFace k R).Nonempty ∧
        C = (baseFace k R ×ˢ U).image (fibreEnd V p k) := by
  have himage : ∀ S : Finset (Fin 4 ⊕ PositionSide p),
      Retriangulate.faceSet positionSides positionPoint
          (fun a : Σ t, Position x t => placeMap V a.1) ⟨t, p⟩ S =
        (Finset.univ.filter fun c : CrossingEdge k × Bool =>
          S ⊆ cutSides (positionCuts p) (betweenCorner h.numbers hk hne c)).image
            (fibreEnd V p k) := by
    intro S
    ext w
    simp only [Retriangulate.faceSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨c, rfl⟩ := (betweenCorner_bijective h.numbers hk hne).2 j
      exact ⟨c, (Finset.mem_filter.1 hj).2, fibreEnd_eq h hk hne c⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, Finset.mem_filter.2 ⟨@Finset.mem_univ _ (_) _, hc⟩, (fibreEnd_eq h hk hne c).symm⟩
  constructor
  · rintro ⟨S, ⟨j, hj⟩, rfl⟩
    obtain ⟨c₀, rfl⟩ := (betweenCorner_bijective h.numbers hk hne).2 j
    have hc₀ := (subset_cutSides_betweenCorner h.numbers hk hne S c₀).1 hj
    refine ⟨Finset.univ.filter fun a => .inl a ∈ S,
      Finset.univ.filter fun s => ∀ i, .inr i ∈ S → i = betweenSide hk s,
      ⟨c₀.2, by simpa using hc₀.2⟩, ⟨c₀.1, ?_⟩, ?_⟩
    · simpa [baseFace] using ⟨fun g => (hc₀.1 _ g).1 rfl, fun g => (hc₀.1 _ g).2 rfl⟩
    rw [himage]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, baseFace,
      subset_cutSides_betweenCorner]
    exact ⟨fun g => ⟨⟨fun g' => (g.1 _ g').1 rfl, fun g' => (g.1 _ g').2 rfl⟩, g.2⟩,
      fun g => ⟨fun a ha => ⟨fun e => g.1.1 (e ▸ ha), fun e => g.1.2 (e ▸ ha)⟩, g.2⟩⟩
  · rintro ⟨R, U, ⟨s₀, hs₀⟩, ⟨e₀, he₀⟩, rfl⟩
    set S : Finset (Fin 4 ⊕ PositionSide p) := R.image .inl ∪
      if U = Finset.univ then ∅ else {.inr (betweenSide hk s₀)} with hS
    have hinl : ∀ a, .inl a ∈ S ↔ a ∈ R := fun a => by
      rw [hS]; split_ifs <;> simp
    have hinr : ∀ c : CrossingEdge k × Bool,
        (∀ i, .inr i ∈ S → i = betweenSide hk c.2) ↔ c.2 ∈ U := fun c => by
      by_cases hU : U = Finset.univ
      · simp [hS, hU]
      · have hU' : ∀ s, s ∈ U ↔ s = s₀ := fun s => by
          refine ⟨fun hs => by_contra fun g => hU (Finset.eq_univ_of_forall fun z => ?_),
            fun g => g ▸ hs₀⟩
          cases s <;> cases s₀ <;> cases z <;> simp_all
        have hside : ∀ a b, betweenSide hk a = betweenSide hk b → a = b := fun a b g => by
          cases a <;> cases b <;> simp [betweenSide] at g ⊢
        simp only [hS, if_neg hU, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
          exists_false, false_or, Finset.mem_singleton, Sum.inr.injEq, forall_eq, hU']
        exact ⟨fun g => (hside _ _ g).symm, fun g => by rw [g]⟩
    have hmem : ∀ c : CrossingEdge k × Bool,
        S ⊆ cutSides (positionCuts p) (betweenCorner h.numbers hk hne c) ↔
          c ∈ baseFace k R ×ˢ U := by
      intro c
      rw [subset_cutSides_betweenCorner, Finset.mem_product, hinr]
      refine and_congr_left' ?_
      simp only [hinl, baseFace, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun g => ⟨fun g' => (g _ g').1 rfl, fun g' => (g _ g').2 rfl⟩,
        fun g a ha => ⟨fun e => g.1 (e ▸ ha), fun e => g.2 (e ▸ ha)⟩⟩
    refine ⟨S, ⟨betweenCorner h.numbers hk hne (e₀, s₀),
      (hmem (e₀, s₀)).2 (Finset.mk_mem_product he₀ hs₀)⟩, ?_⟩
    rw [himage]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]

/-- **Cells turn the segments of a common face of their middle polygons alike.** -/
theorem exists_flip_of_face (hl : IsBetween q l) (hneq : (cutBody (positionCuts q)).Nonempty)
    {R : Finset (Fin 4)} (hR : (baseFace k R).Nonempty)
    (hcommon : ∀ e ∈ baseFace k R, ∃ e', fibreMid V p k e = fibreMid V q l e') :
    ∃ f : Bool, ∀ e ∈ baseFace k R, ∃ e', ∀ s, fibreEnd V p k (e, s) =
      fibreEnd V q l (e', xor s f) := by
  have hcell : ∀ c : CrossingEdge l × Bool, fibreEnd V q l c ∈
      cell positionForm (fun _ => sumOne) (fun a : Σ t, Position x t => placeMap V a.1) ⟨u, q⟩ :=
    fun c => by
      rw [fibreEnd_eq h hl hneq]
      exact ⟨_, ⟨(cutPoint_mem_cutBody _).1, (cutPoint_mem_cutBody _).2⟩, rfl⟩
  obtain ⟨e₁, he₁⟩ := hR
  have : Nonempty (CrossingEdge l) := ⟨(hcommon e₁ he₁).choose⟩
  have hR : (baseFace k R).Nonempty := ⟨e₁, he₁⟩
  choose! e' f hf using fun e he =>
    let ⟨e', he'⟩ := hcommon e he
    (⟨e', exists_flip_of_fibreMid_eq h hk he'⟩ :
      ∃ e', ∃ f : Bool, ∀ s, fibreEnd V p k (e, s) = fibreEnd V q l (e', xor s f))
  have hC := h.isCellFamily.isFaceOf_of_subset (p := ⟨u, q⟩)
    ((isFaceOf_iff_of_between h hk hne _).2 ⟨R, {true}, Finset.singleton_nonempty _, hR, rfl⟩)
    fun w hw => by
      obtain ⟨⟨e, s⟩, he, rfl⟩ := Finset.mem_image.1 hw
      rw [hf e (Finset.mem_product.1 he).1]
      exact hcell _
  obtain ⟨R', U, ⟨s₀, hs₀⟩, -, hU⟩ := (isFaceOf_iff_of_between h hl hneq _).1 hC
  refine ⟨!s₀, fun e he => ⟨e' e, fun s => ?_⟩⟩
  have hmem : fibreEnd V p k (e, true) ∈ (baseFace l R' ×ˢ U).image (fibreEnd V q l) :=
    hU ▸ Finset.mem_image_of_mem _ (Finset.mk_mem_product he (Finset.mem_singleton_self true))
  obtain ⟨⟨e₂, s₂⟩, he₂, heq⟩ := Finset.mem_image.1 hmem
  rw [hf e he true] at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (fibreEnd_injective h hl hneq heq)
  obtain ⟨he₂, hs₂⟩ := Finset.mem_product.1 he₂
  have hs : xor true (f e) = s₀ := by
    by_contra g
    have hboth : ∀ s, s ∈ U := fun s => by
      cases s <;> cases s₀ <;> cases f e <;> simp_all
    have hall : fibreEnd V p k (e, false) ∈
        (baseFace k R ×ˢ {true}).image (fibreEnd V p k) := by
      rw [hU, hf e he false]
      exact Finset.mem_image_of_mem _ (Finset.mk_mem_product he₂ (hboth _))
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 hall
    rw [fibreEnd_injective h hk hne hce] at hc
    simp at hc
  rw [hf e he s]
  cases s <;> cases hfe : f e <;> cases s₀ <;> simp_all

omit hk hne in
/-- **A tetrahedron has at most as many cells between two discs as discs.** -/
theorem card_between_le (t : τ) :
    Nat.card {p : Position x t //
      (cutBody (positionCuts p)).Nonempty ∧ ∃ k, IsBetween p k} ≤ ∑ k : Fin 10, x (t, k) := by
  classical
  choose g hg using fun p : {p : Position x t //
      (cutBody (positionCuts p)).Nonempty ∧ ∃ k, IsBetween p k} => p.2.2
  let φ : {p : Position x t // (cutBody (positionCuts p)).Nonempty ∧ ∃ k, IsBetween p k} →
      Σ k : Fin 10, Fin (x (t, k)) := fun p =>
    ⟨(g p).castLE (by norm_num), ⟨(p.1 (g p) : ℕ) - 1, by have := (hg p).2; omega⟩⟩
  have hinj : Function.Injective φ := fun p p' e => by
    simp only [φ, Sigma.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    have hgk : g p' = g p := Fin.ext (congrArg Fin.val e₁).symm
    have hv := (Fin.heq_ext_iff (congrArg (fun k => x (t, k)) e₁)).1 e₂
    have hp' := hg p'
    simp only [hgk] at hv hp'
    have hv' : (p.1 (g p) : ℕ) - 1 = (p'.1 (g p) : ℕ) - 1 := hv.trans (by rw [hgk])
    refine Subtype.ext (eq_of_between h.numbers (hg p) (Fin.ext ?_) p.2.1 p'.2.1)
    have := (hg p).1
    have := hp'.1
    omega
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective φ hinj

end LowDimensionalTopology.Tower
