import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.ChainCoordinates
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.NestedBoxes
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.Cells
import Mathlib.Topology.Order.Lattice

/-!
# Points of a realisation with constant boxes

For nested boxes a cell point depends on its times only through the coordinates of its chain.
This gives for every generator a map from the simplex `s ≥ 0, ∑ s ≤ 1` on the coordinates of its
vertex times the common coordinates of the boxes to the realisation: where a coordinate is zero
it is the map of the lower generator whose box has the point, and where the sum is one or the
point is on the boundary of the box it is the base point.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set

open CubePlus

namespace BurnsideCubeFunctor.NestedBoxes

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (N : F.NestedBoxes k)

/-- The point of a chain below a vertex, with times and a point of the wedge at the vertex. -/
def cellClass {u : CubeVertex n} {m : ℕ} (c : Fin m → CubePlus n) (hc : ∀ i, c i < vertex u)
    (hd : ∀ i j, i < j → c j < c i) (t : Fin m → I) (z : SphereWedge k (F.obj u)) :
    N.refinement.Realization :=
  Quot.mk _ (.inl ⟨⟨vertex u, m, c, hc, hd⟩, t, z⟩)

/-- A cell at the base of the wedge is the base point. -/
theorem cellClass_base {u : CubeVertex n} {m : ℕ} (c : Fin m → CubePlus n)
    (hc : ∀ i, c i < vertex u) (hd : ∀ i j, i < j → c j < c i) (t : Fin m → I) :
    N.cellClass c hc hd t SphereWedge.base = SpatialRefinement.Realization.basePoint N.refinement :=
  Quot.sound (.inr (.inr ⟨⟨vertex u, m, c, hc, hd⟩, t, rfl, rfl⟩))

/-- A time one may be dropped from a cell. -/
theorem cellClass_one {u : CubeVertex n} {m : ℕ} (c : Fin (m + 1) → CubePlus n)
    (hc : ∀ i, c i < vertex u) (hd : ∀ i j, i < j → c j < c i) (t : Fin (m + 1) → I)
    (l : Fin (m + 1)) (h : t l = 1) (z : SphereWedge k (F.obj u)) :
    N.cellClass c hc hd t z = N.cellClass (c ∘ l.succAbove) (fun _ => hc _)
      (fun _ _ hij => hd _ _ (Fin.strictMono_succAbove l hij)) (t ∘ l.succAbove) z :=
  Quot.sound (.inl ⟨_, m, c, hc, hd, l, t, z, h, rfl, rfl⟩)

/-- A cell with star time zero is the base point. -/
theorem cellClass_star {u : CubeVertex n} {m : ℕ} (c : Fin m → CubePlus n)
    (hc : ∀ i, c i < vertex u) (hd : ∀ i j, i < j → c j < c i) (t : Fin m → I)
    (h : starTime c t = 0) (z : SphereWedge k (F.obj u)) :
    N.cellClass c hc hd t z = SpatialRefinement.Realization.basePoint N.refinement := by
  obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 h
  rcases hv : c l with - | v
  · have ht : t l = 0 := Subtype.ext (by simpa [hv, starFactor] using hl)
    refine (Quot.sound (.inr (.inl ⟨⟨vertex u, m, c, hc, hd⟩, l, t, z, ht, rfl, rfl⟩))).trans ?_
    have key : ∀ (C : ChainBelow (CubePlus n)) (t' : Fin C.length → I), C.top = star →
        ∀ p : N.refinement.diagram.space C.top, Quot.mk N.refinement.diagram.CellRel
          (.inl ⟨C, t', p⟩) = SpatialRefinement.Realization.basePoint N.refinement := by
      rintro ⟨_, C⟩ t' rfl ⟨⟩
      exact Quot.sound (.inr (.inr ⟨⟨star, C⟩, t', rfl, rfl⟩))
    exact key _ _ hv _
  · simp [hv, starFactor] at hl

/-- A time zero at a vertex moves a cell over to that vertex. -/
theorem cellClass_zero {u v : CubeVertex n} {m : ℕ} (c : Fin m → CubePlus n)
    (hc : ∀ i, c i < vertex u) (hd : ∀ i j, i < j → c j < c i) (t : Fin m → I) (l : Fin m)
    (hl : c l = vertex v) (hvu : v < u) (h : t l = 0) (z : SphereWedge k (F.obj u)) :
    N.cellClass c hc hd t z =
      N.cellClass (u := v) (fun j : Fin (m - (l + 1)) => c ⟨l + 1 + j, by omega⟩)
        (fun j => hl ▸ hd l ⟨l + 1 + j, by omega⟩ (by simp only [Fin.lt_def]; omega))
        (fun i j hij => hd ⟨l + 1 + i, by omega⟩ ⟨l + 1 + j, by omega⟩
          (by simp only [Fin.lt_def] at hij ⊢; omega))
        (fun j => t ⟨l + 1 + j, by omega⟩) (SphereWedge.boxMap F.tgt (N.boxes hvu) z) := by
  refine (Quot.sound (.inr (.inl ⟨⟨vertex u, m, c, hc, hd⟩, l, t, z, h, rfl, rfl⟩))).trans ?_
  have : ∀ (a : CubePlus n) (ha : a = vertex v) (m' : ℕ) (c' : Fin m' → CubePlus n)
      (h₁ : ∀ i, c' i < a) (h₂ : ∀ i j, i < j → c' j < c' i) (t' : Fin m' → I) (m₀ : ℕ)
      (c₀ : Fin m₀ → CubePlus n) (h₀ : IsChainBetween (vertex u) c₀ a) (t₀ : Fin m₀ → I),
      Quot.mk N.refinement.diagram.CellRel
        (.inl ⟨⟨a, m', c', h₁, h₂⟩, t', N.refinement.diagram.map h₀ (t₀, z)⟩) =
      N.cellClass (u := v) c' (fun i => ha ▸ h₁ i) h₂ t'
        (SphereWedge.boxMap F.tgt (N.boxes hvu) z) := by
    rintro _ rfl m' c' h₁ h₂ t' m₀ c₀ h₀ t₀
    rfl
  exact this (c l) hl (m - (l + 1)) _ (ChainBelow.drop ⟨vertex u, m, c, hc, hd⟩ l).lt_top
    (ChainBelow.drop ⟨vertex u, m, c, hc, hd⟩ l).anti _ _ _ _ _

/-- Times that do not vanish reduce to times strictly inside. -/
theorem exists_inner {u : CubeVertex n} (z : SphereWedge k (F.obj u)) : ∀ {m : ℕ}
    (c : Fin m → CubePlus n) (hc : ∀ i, c i < vertex u) (hd : ∀ i j, i < j → c j < c i)
    (t : Fin m → I), (∀ l, t l ≠ 0) →
    ∃ (m' : ℕ) (c' : Fin m' → CubePlus n) (hc' : ∀ i, c' i < vertex u)
      (hd' : ∀ i j, i < j → c' j < c' i) (t' : Fin m' → I),
      (∀ l, (0 : ℝ) < t' l ∧ (t' l : ℝ) < 1) ∧ (∀ i, coord c' t' i = coord c t i) ∧
      starTime c' t' = starTime c t ∧ N.cellClass c' hc' hd' t' z = N.cellClass c hc hd t z := by
  intro m
  induction m with
  | zero => exact fun c hc hd t _ => ⟨0, c, hc, hd, t, fun l => l.elim0, fun _ => rfl, rfl, rfl⟩
  | succ m ih =>
    intro c hc hd t h0
    by_cases h1 : ∃ l, t l = 1
    · obtain ⟨l, hl⟩ := h1
      obtain ⟨m', c', hc', hd', t', hin, hcoord, hstar, heq⟩ := ih (c ∘ l.succAbove) (fun _ => hc _)
        (fun _ _ hij => hd _ _ (Fin.strictMono_succAbove l hij)) (t ∘ l.succAbove) fun _ => h0 _
      exact ⟨m', c', hc', hd', t', hin, fun i => (hcoord i).trans (coord_succAbove c t l hl i),
        hstar.trans (starTime_succAbove c t l hl),
        heq.trans (N.cellClass_one c hc hd t l hl z).symm⟩
    · exact ⟨m + 1, c, hc, hd, t, fun l =>
        ⟨lt_of_le_of_ne (t l).2.1 fun h => h0 l (Subtype.ext h.symm),
        lt_of_le_of_ne (t l).2.2 fun h => h1 ⟨l, Subtype.ext h⟩⟩, fun _ => rfl, rfl, rfl⟩

/-- Cells on chains that agree entry by entry are equal. -/
theorem cellClass_congr {u : CubeVertex n} {m m' : ℕ} (e : m = m') {c : Fin m → CubePlus n}
    {c' : Fin m' → CubePlus n} (hc : ∀ i, c i < vertex u) (hd : ∀ i j, i < j → c j < c i)
    (hc' : ∀ i, c' i < vertex u) (hd' : ∀ i j, i < j → c' j < c' i) {t : Fin m → I}
    {t' : Fin m' → I} (h₁ : ∀ l, c' (l.cast e) = c l) (h₂ : ∀ l, t' (l.cast e) = t l)
    (z : SphereWedge k (F.obj u)) : N.cellClass c hc hd t z = N.cellClass c' hc' hd' t' z := by
  subst e
  obtain rfl : c' = c := funext h₁
  obtain rfl : t' = t := funext h₂
  rfl

/-- For times that are not zero the point depends only on the coordinates. -/
theorem cellClass_eq_of_ne_zero {u : CubeVertex n} (z : SphereWedge k (F.obj u)) {m m' : ℕ}
    {c : Fin m → CubePlus n} {c' : Fin m' → CubePlus n} (hc : ∀ i, c i < vertex u)
    (hd : ∀ i j, i < j → c j < c i) (hc' : ∀ i, c' i < vertex u)
    (hd' : ∀ i j, i < j → c' j < c' i) {t : Fin m → I} {t' : Fin m' → I} (ht : ∀ l, t l ≠ 0)
    (ht' : ∀ l, t' l ≠ 0) (hcoord : ∀ i, u i = true → coord c t i = coord c' t' i)
    (hstar : starTime c t = starTime c' t') :
    N.cellClass c hc hd t z = N.cellClass c' hc' hd' t' z := by
  obtain ⟨m₁, c₁, hc₁, hd₁, t₁, hi₁, hw₁, hs₁, he₁⟩ := N.exists_inner z c hc hd t ht
  obtain ⟨m₂, c₂, hc₂, hd₂, t₂, hi₂, hw₂, hs₂, he₂⟩ := N.exists_inner z c' hc' hd' t' ht'
  obtain ⟨e, h₁, h₂⟩ := chain_ext hc₁ hd₁ hc₂ hd₂ hi₁ hi₂
    (fun i hi => by rw [hw₁, hw₂, hcoord i hi]) (by rw [hs₁, hs₂, hstar])
  rw [← he₁, ← he₂]
  exact N.cellClass_congr e _ _ _ _ h₁ h₂ z

/-- A point depends only on the coordinates and the time of the added object. -/
theorem cellClass_eq {u : CubeVertex n} (z : SphereWedge k (F.obj u)) {m m' : ℕ}
    {c : Fin m → CubePlus n} {c' : Fin m' → CubePlus n} (hc : ∀ i, c i < vertex u)
    (hd : ∀ i j, i < j → c j < c i) (hc' : ∀ i, c' i < vertex u)
    (hd' : ∀ i j, i < j → c' j < c' i) {t : Fin m → I} {t' : Fin m' → I}
    (hcoord : ∀ i, u i = true → coord c t i = coord c' t' i)
    (hstar : starTime c t = starTime c' t') :
    N.cellClass c hc hd t z = N.cellClass c' hc' hd' t' z := by
  classical
  by_cases hs : starTime c t = 0
  · rw [N.cellClass_star c hc hd t hs z, N.cellClass_star c' hc' hd' t' (hstar ▸ hs) z]
  by_cases hz : ∀ i, u i = true → coord c t i ≠ 0
  · have key : ∀ {m : ℕ} {c : Fin m → CubePlus n}, (∀ i, c i < vertex u) → ∀ {t : Fin m → I},
        starTime c t ≠ 0 → (∀ i, u i = true → coord c t i ≠ 0) → ∀ l, t l ≠ 0 := by
      intro m c hc t hs hz l hl
      rcases hv : c l with - | v
      · exact hs (Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hv, hl, starFactor]))
      · obtain ⟨i, hu, hi⟩ := exists_bit_of_lt
          (vertex_lt_vertex.1 (by simpa only [hv, vertex] using hc l))
        exact hz i hu (Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hv, hl, coordFactor, hi]))
    exact N.cellClass_eq_of_ne_zero z hc hd hc' hd' (key hc hs hz)
      (key hc' (hstar ▸ hs) fun i hi => hcoord i hi ▸ hz i hi) hcoord hstar
  push Not at hz
  let v : CubeVertex n := fun i => u i && decide (coord c t i ≠ 0)
  have hvu : v < u := by
    obtain ⟨i, hu, hi⟩ := hz
    refine lt_of_le_of_ne (fun i => by simp only [v]; cases u i <;> simp) fun h => ?_
    simpa [v, hu, hi] using congrFun h i
  -- push both points to the vertex of the coordinates that are not zero
  have key : ∀ {m : ℕ} {c : Fin m → CubePlus n} (hc : ∀ i, c i < vertex u)
      (hd : ∀ i j, i < j → c j < c i) {t : Fin m → I}, starTime c t ≠ 0 →
      (∀ i, v i = (u i && decide (coord c t i ≠ 0))) →
      ∃ (m₁ : ℕ) (c₁ : Fin m₁ → CubePlus n) (hc₁ : ∀ i, c₁ i < vertex v)
        (hd₁ : ∀ i j, i < j → c₁ j < c₁ i) (t₁ : Fin m₁ → I),
        (∀ l, t₁ l ≠ 0) ∧ (∀ i, v i = true → coord c₁ t₁ i = coord c t i) ∧
        starTime c₁ t₁ = starTime c t ∧ N.cellClass c hc hd t z =
          N.cellClass c₁ hc₁ hd₁ t₁ (SphereWedge.boxMap F.tgt (N.boxes hvu) z) := by
    intro m c hc hd t hs hv
    obtain ⟨j, hju, hj⟩ : ∃ j, u j = true ∧ coord c t j = 0 := by
      obtain ⟨-, j, hj⟩ := Pi.lt_def.1 hvu
      refine ⟨j, ?_⟩
      rw [hv j] at hj
      revert hj
      cases u j <;> by_cases h : coord c t j = 0 <;> simp [h]
    obtain ⟨l₀, -, hl₀⟩ := Finset.prod_eq_zero_iff.1 hj
    have hnev : ∀ l, t l = 0 → ∃ x, c l = vertex x := fun l hl => by
      rcases hx : c l with - | x
      · exact absurd (Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hx, hl, starFactor])) hs
      · exact ⟨x, rfl⟩
    have hne : (Finset.univ.filter fun l => t l = 0).Nonempty := by
      refine ⟨l₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext ?_⟩⟩
      revert hl₀
      rcases c l₀ with - | x <;> simp only [coordFactor] <;> try split_ifs
      all_goals simp
    obtain ⟨l, hl, hlast⟩ := Finset.exists_max_image _ id hne
    have hl0 : t l = 0 := (Finset.mem_filter.1 hl).2
    obtain ⟨x, hx⟩ := hnev l hl0
    have hafter : ∀ l', l < l' → t l' ≠ 0 := fun l' hlt h =>
      hlt.not_ge (hlast l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    have hpre : ∀ i, x i = true → ∀ l', l' ≤ l → coordFactor (c l') i (t l') = 1 := by
      intro i hi l' hle
      rcases hx' : c l' with - | x'
      · rfl
      · have hle' : vertex x ≤ vertex x' := by
          rcases hle.eq_or_lt with rfl | hlt
          · rw [hx] at hx'
            exact le_of_eq hx'
          · have := (hd l' l hlt).le
            rwa [hx, hx'] at this
        simp [coordFactor, bit_of_le hle' hi]
    have hxv : x = v := by
      funext i
      rw [hv i]
      have hxu := bit_of_le (i := i) ((hx ▸ (hc l).le : vertex x ≤ vertex u))
      rcases hi : x i with - | -
      · rcases hu : u i with - | -
        · rfl
        · have : coord c t i = 0 := Finset.prod_eq_zero (Finset.mem_univ l)
            (by simp [hx, vertex, coordFactor, hi, hl0])
          simp [this]
      · have : coord c t i ≠ 0 := Finset.prod_ne_zero_iff.2 fun l' _ => by
          rcases le_or_gt l' l with h | h
          · rw [hpre i hi l' h]
            exact one_ne_zero
          · exact (coordFactor_pos _ _ (lt_of_le_of_ne (t l').2.1
              fun e => hafter l' h (Subtype.ext e.symm))).ne'
        simp [hxu hi, this]
    subst hxv
    refine ⟨_, _, _, _, fun j => t ⟨l + 1 + j, by omega⟩,
      fun j => hafter ⟨l + 1 + j, by omega⟩ (by simp only [Fin.lt_def]; omega), fun i hi => ?_, ?_,
      N.cellClass_zero c hc hd t l hx hvu hl0 z⟩
    · exact prod_drop l (fun l' => coordFactor (c l') i (t l')) (hpre i hi)
    · refine prod_drop l (fun l' => starFactor (c l') (t l')) fun l' hle => ?_
      rcases hx' : c l' with - | x'
      · exfalso
        rcases hle.eq_or_lt with rfl | hlt
        · rw [hx] at hx'
          cases hx'
        · exact not_lt_star (hx' ▸ hd l' l hlt)
      · rfl
  obtain ⟨m₁, c₁, hc₁, hd₁, t₁, hn₁, hw₁, hs₁, he₁⟩ := key hc hd hs fun i => rfl
  obtain ⟨m₂, c₂, hc₂, hd₂, t₂, hn₂, hw₂, hs₂, he₂⟩ := key hc' hd' (hstar ▸ hs) fun i => by
    simp only [v]
    rcases hu : u i with - | -
    · rfl
    · rw [hcoord i hu]
  rw [he₁, he₂]
  exact N.cellClass_eq_of_ne_zero _ hc₁ hd₁ hc₂ hd₂ hn₁ hn₂
    (fun i hi => by
      rw [hw₁ i hi, hw₂ i hi, hcoord i (by revert hi; simp only [v]; cases u i <;> simp)])
    (by rw [hs₁, hs₂, hstar])

/-- Coordinates at the top vertex with a time of the added object that a chain can have. -/
abbrev Times (u : CubeVertex n) : Type :=
  {d : ({i : Fin n // u i = true} → I) × I // (d.2 : ℝ) < 1 → ∃ i, d.1 i = 1}

/-- The chains below a vertex, with their lengths bounded. -/
abbrev BoundedChain (u : CubeVertex n) : Type :=
  Σ m : Fin (Fintype.card (CubePlus n) + 1),
    {c : Fin m → CubePlus n // (∀ i, c i < vertex u) ∧ ∀ i j, i < j → c j < c i}

/-- Every admissible tuple of times comes from a chain of bounded length. -/
theorem exists_boundedChain {u : CubeVertex n} (d : Times u) :
    ∃ (C : BoundedChain u) (t : Fin C.1 → I),
      (∀ i (hi : u i = true), coord C.2.1 t i = d.1.1 ⟨i, hi⟩) ∧ starTime C.2.1 t = d.1.2 := by
  obtain ⟨m, c, t, hc, hd, hw, hs⟩ := exists_chain (u := u)
    (fun i => if h : u i = true then d.1.1 ⟨i, h⟩ else 1) d.1.2 fun h => by
      obtain ⟨⟨i, hi⟩, e⟩ := d.2 h
      exact ⟨i, hi, by rw [dif_pos hi, e]⟩
  have hm := HomotopyCoherentDiagram.length_le_card (P := CubePlus n) ⟨vertex u, m, c, hc, hd⟩
  exact ⟨⟨⟨m, Nat.lt_succ_of_le hm⟩, c, hc, hd⟩, t,
    fun i hi => (hw i hi).trans (by rw [dif_pos hi]), hs⟩

/-- The point of a vertex with given coordinates, time of the added object and point of the
wedge. -/
def timesPoint {u : CubeVertex n} (d : Times u) (z : SphereWedge k (F.obj u)) :
    N.refinement.Realization :=
  N.cellClass (exists_boundedChain d).choose.2.1 (exists_boundedChain d).choose.2.2.1
    (exists_boundedChain d).choose.2.2.2 (exists_boundedChain d).choose_spec.choose z

/-- Any chain with the given times gives the point of the times. -/
theorem timesPoint_eq {u : CubeVertex n} (d : Times u) (z : SphereWedge k (F.obj u)) {m : ℕ}
    (c : Fin m → CubePlus n) (hc : ∀ i, c i < vertex u) (hd : ∀ i j, i < j → c j < c i)
    (t : Fin m → I) (hw : ∀ i (hi : u i = true), coord c t i = d.1.1 ⟨i, hi⟩)
    (hs : starTime c t = d.1.2) : N.timesPoint d z = N.cellClass c hc hd t z :=
  N.cellClass_eq z _ _ _ _
    (fun i hi => ((exists_boundedChain d).choose_spec.choose_spec.1 i hi).trans (hw i hi).symm)
    ((exists_boundedChain d).choose_spec.choose_spec.2.trans hs.symm)

/-- The base of the wedge gives the base point at all times. -/
theorem timesPoint_base {u : CubeVertex n} (d : Times u) :
    N.timesPoint d SphereWedge.base = SpatialRefinement.Realization.basePoint N.refinement :=
  N.cellClass_base _ _ _ _

/-- The star time zero gives the base point. -/
theorem timesPoint_star {u : CubeVertex n} (d : Times u) (z : SphereWedge k (F.obj u))
    (h : d.1.2 = 0) :
    N.timesPoint d z = SpatialRefinement.Realization.basePoint N.refinement :=
  N.cellClass_star _ _ _ _ ((exists_boundedChain d).choose_spec.choose_spec.2.trans
    (by rw [h]; rfl)) z

/-- Coordinates equal to zero push the point to the lower vertex. -/
theorem timesPoint_drop {u v : CubeVertex n} (hvu : v < u) (d : Times u) (d' : Times v)
    (z : SphereWedge k (F.obj u)) (hzero : ∀ i (hi : u i = true), v i = false → d.1.1 ⟨i, hi⟩ = 0)
    (hkeep : ∀ i (hi : u i = true) (hv : v i = true), d'.1.1 ⟨i, hv⟩ = d.1.1 ⟨i, hi⟩)
    (hstar : d'.1.2 = d.1.2) :
    N.timesPoint d z = N.timesPoint d' (SphereWedge.boxMap F.tgt (N.boxes hvu) z) := by
  obtain ⟨⟨m, c, hc, hd⟩, t, hw, hs⟩ := exists_boundedChain d'
  have hvu' := vertex_lt_vertex.2 hvu
  have hc' : ∀ i, (Fin.cons (vertex v) c : Fin (m + 1) → CubePlus n) i < vertex u :=
    Fin.cases hvu' fun i => (hc i).trans hvu'
  have hd' : ∀ i j, i < j → (Fin.cons (vertex v) c : Fin (m + 1) → CubePlus n) j <
      (Fin.cons (vertex v) c : Fin (m + 1) → CubePlus n) i := by
    intro i j hij
    cases j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      cases i using Fin.cases with
      | zero => simpa using hc j
      | succ i => simpa using hd i j (Fin.succ_lt_succ_iff.1 hij)
  rw [N.timesPoint_eq d z (Fin.cons (vertex v) c) hc' hd' (Fin.cons 0 t) (fun i hi => ?_)
      (by rw [starTime_cons, hs, hstar]; simp [starFactor, vertex]),
    N.timesPoint_eq d' _ c hc hd t hw hs,
    N.cellClass_zero _ hc' hd' _ 0 rfl hvu rfl z]
  · refine (N.cellClass_congr (m := m) (by simp) hc hd _ _ (fun l => ?_) (fun l => ?_) _).symm
    all_goals
      show (Fin.cons _ _ : Fin ((m : ℕ) + 1) → _) _ = _
      refine Eq.trans (congrArg _ (Fin.ext ?_ : _ = l.succ)) (Fin.cons_succ ..)
      simp [Nat.add_comm]
  · rw [coord_cons]
    rcases hv : v i with - | -
    · simp [coordFactor, vertex, hv, hzero i hi hv]
    · simp [coordFactor, vertex, hv, hw i hv, hkeep i hi hv]

/-- A time less than one at the added object leaves a coordinate one. -/
theorem exists_coord_one {u : CubeVertex n} {m : ℕ} {c : Fin m → CubePlus n}
    (hc : ∀ i, c i < vertex u) (hd : ∀ i j, i < j → c j < c i) (t : Fin m → I)
    (h : starTime c t < 1) : ∃ i, u i = true ∧ coord c t i = 1 := by
  obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ, starFactor (c l) (t l : ℝ) ≠ 1 := by
    by_contra hn
    push Not at hn
    exact h.ne (Finset.prod_eq_one hn)
  rcases hv : c l with - | v
  swap
  · exact absurd (by simp [hv, starFactor]) hl
  have hlst : c l = (CubePlus.star : CubePlus n) := hv
  -- the least vertex above the added object
  obtain ⟨w, hwu, hstar, hw⟩ : ∃ w, vertex w ≤ vertex u ∧ (star : CubePlus n) < vertex w ∧
      ∀ l', l' = l ∨ vertex w ≤ c l' := by
    rcases Nat.eq_zero_or_pos (l : ℕ) with h0 | h0
    · refine ⟨u, le_rfl, hlst ▸ hc l, fun l' => .inl ?_⟩
      rcases lt_trichotomy l l' with h | h | h
      · exact absurd (hlst ▸ hd l l' h) not_lt_star
      · exact h.symm
      · exact absurd h (by simp only [Fin.lt_def]; omega)
    · have hlt : (⟨l - 1, by omega⟩ : Fin m) < l := by simp only [Fin.lt_def]; omega
      have hp := hd _ l hlt
      rw [hv] at hp
      obtain ⟨w, hw⟩ : ∃ w, c ⟨l - 1, by omega⟩ = vertex w := by
        rcases hp' : c ⟨l - 1, by omega⟩ with - | w
        · rw [hp'] at hp
          exact absurd hp not_lt_star
        · exact ⟨w, rfl⟩
      rw [hw] at hp
      refine ⟨w, hw ▸ (hc _).le, hp, fun l' => ?_⟩
      rcases lt_trichotomy l' l with h | h | h
      · refine .inr ?_
        rcases (show l' ≤ ⟨l - 1, by omega⟩ by
          simp only [Fin.le_def]; simp only [Fin.lt_def] at h; omega).eq_or_lt with e | e
        · rw [e, hw]
        · exact hw ▸ (hd _ _ e).le
      · exact .inl h
      · exact absurd (hlst ▸ hd l l' h) not_lt_star
  obtain ⟨i, hi⟩ : ∃ i, w i = true := by
    by_contra hn
    push Not at hn
    rcases hstar.le with ⟨_, _, h, -⟩ | ⟨-, h⟩
    · cases h
    · exact h w rfl (funext fun i => Bool.eq_false_iff.2 (hn i))
  refine ⟨i, bit_of_le hwu hi, Finset.prod_eq_one fun l' _ => ?_⟩
  rcases hw l' with rfl | h
  · simp [hv, coordFactor]
  · rcases hl' : c l' with - | x
    · rfl
    · simp [coordFactor, bit_of_le (hl' ▸ h) hi]

/-- A coordinate is continuous in the times. -/
theorem continuous_coord {m : ℕ} (c : Fin m → CubePlus n) (i : Fin n) :
    Continuous fun t : Fin m → I => coord c t i := by
  refine continuous_finsetProd _ fun l _ => ?_
  rcases c l with - | v
  · exact continuous_const
  · rcases hi : v i with - | -
    · simp only [coordFactor, hi, Bool.false_eq_true, if_false]
      exact continuous_subtype_val.comp (continuous_apply l)
    · simpa [coordFactor, hi] using continuous_const

/-- The star time is continuous in the times. -/
theorem continuous_starTime {m : ℕ} (c : Fin m → CubePlus n) :
    Continuous fun t : Fin m → I => starTime c t := by
  refine continuous_finsetProd _ fun l _ => ?_
  rcases c l with - | v
  · exact continuous_subtype_val.comp (continuous_apply l)
  · exact continuous_const

/-- The point of times is continuous in the times and the wedge point. -/
theorem continuous_timesPoint {u : CubeVertex n} :
    Continuous fun q : Times u × SphereWedge k (F.obj u) => N.timesPoint q.1 q.2 := by
  have : T2Space (SphereWedge k (F.obj u)) := SphereWedge.t2Space
  let f : (Σ C : BoundedChain u, (Fin C.1 → I)) × SphereWedge k (F.obj u) →
      Times u × SphereWedge k (F.obj u) := fun q =>
    (⟨(fun i => ⟨coord q.1.1.2.1 q.1.2 i.1, coord_mem _ _ _⟩,
        ⟨starTime q.1.1.2.1 q.1.2, starTime_mem _ _⟩), fun h => by
      obtain ⟨i, hi, e⟩ := exists_coord_one q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 h
      exact ⟨⟨i, hi⟩, Subtype.ext e⟩⟩, q.2)
  have hf : Continuous f := by
    refine (Continuous.subtype_mk ?_ _).prodMk continuous_snd
    refine Continuous.comp (g := fun a : Σ C : BoundedChain u, (Fin C.1 → I) =>
      ((fun i : {i : Fin n // u i = true} => (⟨coord a.1.2.1 a.2 i.1, coord_mem _ _ _⟩ : I)),
        (⟨starTime a.1.2.1 a.2, starTime_mem _ _⟩ : I))) ?_ continuous_fst
    exact continuous_sigma fun C =>
      (continuous_pi fun i : {i : Fin n // u i = true} =>
        (continuous_coord C.2.1 i.1).subtype_mk _).prodMk
        ((continuous_starTime C.2.1).subtype_mk _)
  have hsurj : Function.Surjective f := fun ⟨d, z⟩ => by
    obtain ⟨C, t, hw, hs⟩ := exists_boundedChain d
    refine ⟨(⟨C, t⟩, z), Prod.ext (Subtype.ext (Prod.ext (funext fun i => Subtype.ext ?_)
      (Subtype.ext hs))) rfl⟩
    exact hw i.1 i.2
  rw [(hf.isClosedMap.isQuotientMap hf hsurj).continuous_iff]
  have hg : ((fun q : Times u × SphereWedge k (F.obj u) => N.timesPoint q.1 q.2) ∘ f) =
      fun q => N.cellClass q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 q.2 :=
    funext fun q => N.timesPoint_eq _ _ _ _ _ _ (fun i _ => rfl) rfl
  rw [hg]
  refine continuous_quot_mk.comp (continuous_inl.comp ?_)
  refine Continuous.comp (f := Homeomorph.sigmaProdDistrib)
    (g := fun q : Σ C : BoundedChain u, (Fin C.1 → I) × SphereWedge k (F.obj u) =>
      (⟨⟨vertex u, q.1.1, q.1.2⟩, q.2⟩ : Σ C : ChainBelow (CubePlus n),
        (Fin C.length → I) × N.refinement.diagram.space C.top)) ?_ (Homeomorph.continuous _)
  exact continuous_sigma fun C => @continuous_sigmaMk (ChainBelow (CubePlus n))
    (fun C : ChainBelow (CubePlus n) => (Fin C.length → I) × N.refinement.diagram.space C.top) _
    ⟨vertex u, C.1, C.2⟩

end BurnsideCubeFunctor.NestedBoxes

namespace CubePlus

variable {n : ℕ} {u v : CubeVertex n}

/-- The largest coordinate at a vertex, zero at least. -/
def simplexMax (u : CubeVertex n) (s : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun o : Option (Fin n) =>
    o.elim 0 fun i => if u i then s i else 0

/-- The sum of the coordinates at a vertex. -/
def simplexSum (u : CubeVertex n) (s : Fin n → ℝ) : ℝ :=
  ∑ i, if u i then s i else 0

/-- A point of the simplex on the coordinates of a vertex. -/
abbrev SimplexPoint (u : CubeVertex n) : Type :=
  {s : Fin n → ℝ // (∀ i, u i = true → 0 ≤ s i) ∧ simplexSum u s ≤ 1}

/-- The largest coordinate is nonnegative. -/
theorem simplexMax_nonneg (u : CubeVertex n) (s : Fin n → ℝ) : 0 ≤ simplexMax u s :=
  Finset.le_sup' (fun o : Option (Fin n) => o.elim 0 fun i => if u i then s i else 0)
    (Finset.mem_univ none)

/-- A coordinate of the vertex is at most the largest. -/
theorem le_simplexMax {s : Fin n → ℝ} {i : Fin n} (h : u i = true) : s i ≤ simplexMax u s := by
  refine le_trans ?_ (Finset.le_sup' (fun o : Option (Fin n) => o.elim 0 fun i =>
    if u i then s i else 0) (Finset.mem_univ (some i)))
  simp [h]

/-- The largest coordinate is attained or zero. -/
theorem exists_eq_simplexMax (u : CubeVertex n) (s : Fin n → ℝ) :
    simplexMax u s = 0 ∨ ∃ i, u i = true ∧ simplexMax u s = s i := by
  obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun o : Option (Fin n) => o.elim 0 fun i => if u i then s i else 0
  rcases o with - | i
  · exact .inl ho
  · rcases hi : u i with - | -
    · exact .inl (ho.trans (by simp [hi]))
    · exact .inr ⟨i, hi, ho.trans (by simp [hi])⟩

/-- The denominator of the time of the added object. -/
def simplexDen (u : CubeVertex n) (s : Fin n → ℝ) : ℝ :=
  simplexMax u s + 1 - simplexSum u s

/-- The denominator of the coordinates. -/
def simplexScale (u : CubeVertex n) (s : Fin n → ℝ) : ℝ :=
  max (simplexDen u s) (2 * simplexMax u s)

/-- The denominator of the times is positive. -/
theorem simplexDen_pos (s : SimplexPoint u) : 0 < simplexDen u s.1 := by
  rcases s.2.2.eq_or_lt with h | h
  · have hpos : 0 < simplexMax u s.1 := by
      by_contra hn
      rw [not_lt] at hn
      have : simplexSum u s.1 ≤ 0 := Finset.sum_nonpos fun i _ => by
        split_ifs with hi
        exacts [(le_simplexMax hi).trans hn, le_rfl]
      linarith
    rw [simplexDen, h]
    linarith
  · rw [simplexDen]
    linarith [simplexMax_nonneg u s.1]

/-- The scale of the times is positive. -/
theorem simplexScale_pos (s : SimplexPoint u) : 0 < simplexScale u s.1 :=
  (simplexDen_pos s).trans_le (le_max_left _ _)

/-- The times of a point of the simplex. -/
def simplexTimes (s : SimplexPoint u) : BurnsideCubeFunctor.NestedBoxes.Times u :=
  ⟨(fun i => projIcc 0 1 zero_le_one (2 * s.1 i.1 / simplexScale u s.1),
    projIcc 0 1 zero_le_one (2 - simplexScale u s.1 / simplexDen u s.1)), fun h => by
      have hD := simplexDen_pos s
      have hlt : simplexDen u s.1 < 2 * simplexMax u s.1 := by
        by_contra hn
        rw [not_lt] at hn
        dsimp only at h
        rw [simplexScale, max_eq_left hn, div_self hD.ne',
          projIcc_of_right_le _ (by norm_num)] at h
        exact lt_irrefl _ h
      rcases exists_eq_simplexMax u s.1 with h0 | ⟨i, hi, he⟩
      · linarith
      · refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
        dsimp only
        rw [simplexScale, max_eq_right hlt.le, ← he, div_self (by linarith),
          projIcc_of_right_le _ le_rfl]
        rfl⟩

/-- The largest coordinate is continuous. -/
theorem continuous_simplexMax (u : CubeVertex n) : Continuous (simplexMax u) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun o _ => by
    rcases o with - | i
    · exact continuous_const
    · exact continuous_if_const _ (fun _ => continuous_apply i) fun _ => continuous_const

/-- The sum of the coordinates is continuous. -/
theorem continuous_simplexSum (u : CubeVertex n) : Continuous (simplexSum u) :=
  continuous_finsetSum _ fun i _ =>
    continuous_if_const _ (fun _ => continuous_apply i) fun _ => continuous_const

/-- The times of a simplex point are continuous. -/
theorem continuous_simplexTimes : Continuous (simplexTimes (u := u)) := by
  have hden : Continuous fun s : SimplexPoint u => simplexDen u s.1 :=
    (((continuous_simplexMax u).add continuous_const).sub (continuous_simplexSum u)).comp
      continuous_subtype_val
  have hscale : Continuous fun s : SimplexPoint u => simplexScale u s.1 :=
    hden.max (continuous_const.mul ((continuous_simplexMax u).comp continuous_subtype_val))
  refine Continuous.subtype_mk ((continuous_pi fun i => ?_).prodMk ?_) _
  · exact continuous_projIcc.comp ((continuous_const.mul
      ((continuous_apply i.1).comp continuous_subtype_val)).div hscale
        fun s => (simplexScale_pos s).ne')
  · exact continuous_projIcc.comp
      (continuous_const.sub (hscale.div hden fun s => (simplexDen_pos s).ne'))

/-- On the face of a smaller vertex the sums agree. -/
theorem simplexSum_eq_of_lt (hvu : v < u) {s : Fin n → ℝ}
    (h : ∀ i, u i = true → v i = false → s i = 0) : simplexSum v s = simplexSum u s := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle := hvu.le i
  revert hle
  rcases hv : v i with - | - <;> rcases hu : u i with - | - <;> simp [h i, hu, hv]

/-- On the face of a smaller vertex the largest coordinates agree. -/
theorem simplexMax_eq_of_lt (hvu : v < u) {s : Fin n → ℝ}
    (h : ∀ i, u i = true → v i = false → s i = 0) : simplexMax v s = simplexMax u s := by
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun o => ?_)
  rcases o with - | i
  · rfl
  have hle := hvu.le i
  revert hle
  rcases hv : v i with - | - <;> rcases hu : u i with - | - <;> simp [h i, hu, hv]

/-- A point of the simplex on a face is one of the simplex of the lower vertex. -/
def SimplexPoint.drop (hvu : v < u) (s : SimplexPoint u)
    (h : ∀ i, u i = true → v i = false → s.1 i = 0) : SimplexPoint v :=
  ⟨s.1, fun i hi => s.2.1 i (le_antisymm le_top (hi ▸ hvu.le i)),
    (simplexSum_eq_of_lt hvu h).trans_le s.2.2⟩

end CubePlus

namespace BurnsideCubeFunctor.NestedBoxes

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (N : F.NestedBoxes k)

/-- The map of the prism of a generator: a point of the simplex of its vertex and a point in the
common coordinates. -/
def prism {u : CubeVertex n} (x : F.obj u) (s : SimplexPoint u) (p : Fin k → ℝ) :
    N.refinement.Realization :=
  N.timesPoint (simplexTimes s) (N.point x p)

/-- The prism of an element is continuous. -/
theorem continuous_prism {u : CubeVertex n} (x : F.obj u) :
    Continuous fun q : SimplexPoint u × (Fin k → ℝ) => N.prism x q.1 q.2 :=
  N.continuous_timesPoint.comp ((continuous_simplexTimes.comp continuous_fst).prodMk
    ((N.continuous_point x).comp continuous_snd))

/-- The prism goes to the base point where the coordinates sum to one. -/
theorem prism_sum {u : CubeVertex n} (x : F.obj u) (s : SimplexPoint u) (p : Fin k → ℝ)
    (h : simplexSum u s.1 = 1) :
    N.prism x s p = SpatialRefinement.Realization.basePoint N.refinement := by
  refine N.timesPoint_star _ _ ?_
  show projIcc 0 1 zero_le_one (2 - simplexScale u s.1 / simplexDen u s.1) = 0
  have hD := simplexDen_pos s
  have hden : simplexDen u s.1 = simplexMax u s.1 := by rw [simplexDen, h]; ring
  rw [projIcc_of_le_left]
  · rfl
  rw [simplexScale, hden, max_eq_right (by linarith [simplexMax_nonneg u s.1]),
    mul_div_assoc, div_self (hden ▸ hD.ne')]
  norm_num

/-- The prism goes to the base point on the boundary of the box. -/
theorem prism_boundary {u : CubeVertex n} (x : F.obj u) (s : SimplexPoint u) {p : Fin k → ℝ}
    {i : Fin k} (h : p i = (N.box x).lower i ∨ p i = (N.box x).upper i) :
    N.prism x s p = SpatialRefinement.Realization.basePoint N.refinement := by
  rw [prism, N.point_of_eq h, timesPoint_base]

/-- On a face of zero coordinates the prism is that of the lower vertex after the box map. -/
theorem prism_face {u v : CubeVertex n} (hvu : v < u) (x : F.obj u) (s : SimplexPoint u)
    (h : ∀ i, u i = true → v i = false → s.1 i = 0) (p : Fin k → ℝ) :
    N.prism x s p = N.timesPoint (simplexTimes (s.drop hvu h))
      (SphereWedge.boxMap F.tgt (N.boxes hvu) (N.point x p)) := by
  have hM := simplexMax_eq_of_lt hvu h
  have hD : simplexDen v s.1 = simplexDen u s.1 := by
    rw [simplexDen, simplexDen, hM, simplexSum_eq_of_lt hvu h]
  have hE : simplexScale v s.1 = simplexScale u s.1 := by
    rw [simplexScale, simplexScale, hD, hM]
  refine N.timesPoint_drop hvu _ _ _ (fun i hu hv => ?_) (fun i hu hv => ?_) ?_
  · show projIcc 0 1 zero_le_one (2 * s.1 i / simplexScale u s.1) = 0
    rw [h i hu hv, mul_zero, zero_div, projIcc_left]
    rfl
  · show projIcc 0 1 zero_le_one (2 * s.1 i / simplexScale v s.1) =
      projIcc 0 1 zero_le_one (2 * s.1 i / simplexScale u s.1)
    rw [hE]
  · show projIcc 0 1 zero_le_one (2 - simplexScale v s.1 / simplexDen v s.1) =
      projIcc 0 1 zero_le_one (2 - simplexScale u s.1 / simplexDen u s.1)
    rw [hE, hD]

/-- On such a face a point of the box of a span's target lies on the prism of the target. -/
theorem prism_face_of_mem {u v : CubeVertex n} (hvu : v < u) (a : F.hom u v hvu)
    (s : SimplexPoint u) (h : ∀ i, u i = true → v i = false → s.1 i = 0) {p : Fin k → ℝ}
    (hp : p ∈ (N.box (F.tgt a)).toSet) :
    N.prism (F.src a) s p = N.prism (F.tgt a) (s.drop hvu h) p := by
  rw [N.prism_face hvu _ s h, N.boxMap_point hvu a hp]
  rfl

/-- On such a face the other points of the box go to the base point. -/
theorem prism_face_of_notMem {u v : CubeVertex n} (hvu : v < u) (x : F.obj u)
    (s : SimplexPoint u) (h : ∀ i, u i = true → v i = false → s.1 i = 0) {p : Fin k → ℝ}
    (hx : p ∈ (N.box x).toSet)
    (hp : ∀ a : F.hom u v hvu, F.src a = x → p ∉ (N.box (F.tgt a)).openSet) :
    N.prism x s p = SpatialRefinement.Realization.basePoint N.refinement := by
  rw [N.prism_face hvu x s h, N.boxMap_point_of_notMem hvu hx hp, timesPoint_base]

end BurnsideCubeFunctor.NestedBoxes

end Canon.LinkHomology

end
