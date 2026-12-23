/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.LoneBandModel
import Canon.Lemmas.Surface.TypeClosingDisc

/-!
# Surfaces with boundary as the disc with bands and a closing disc

Every compact orientable surface of genus `g` with `n` boundary circles is the model
`Surface.BandModel.loneCarrier g n` of `Canon/Lemmas/Surface/LoneBandModel.lean`, the unit disc
with `2 g` crossed bands and `n` lone bands, with a disc glued along its large boundary circle:
the `n` boundary circles of the surface are the small circles of the lone bands.

For the gluing of boundary circles the small circle of a lone band is cut into eight arcs
(`Surface.BandModel.holeChain8`), beginning at the middle of its part on the unit circle: two
halves of that part, at the two ends of the list, and six equal pieces of the inner side of the
band.  Both the half turn and the reflection of the circle in its first point then map arcs onto
arcs.

## Main definitions

* `Surface.BandModel.holeChain8`: the small circle of a lone band in eight arcs.

## Main statements

* `Surface.BandModel.isMarked_loneCarrier_holeChain8`: it is a marked circle of the model.
* `Surface.BandModel.exists_loneModel`: a surface of type `(g, n, 0)` with parametrised
  boundary circles is homeomorphic to the model closed by a disc, the boundary circles going to
  the small circles of the lone bands, arc by arc, up to the orientation of each circle.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- Cutting an arc of the boundary circle of an embedded disc into `m` arcs: the `a`-th piece is
the arc between the corresponding angles. -/
theorem discArc_comp_subInterval (e : C(closedBall (0 : ℂ) 1, X)) (θ₀ θ₁ : ℝ) {m a : ℕ}
    (h : a < m) :
    (discArc e θ₀ θ₁).comp (subInterval m a h) =
      discArc e (θ₀ + a * ((θ₁ - θ₀) / m)) (θ₀ + (a + 1) * ((θ₁ - θ₀) / m)) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt h).ne'
  refine ContinuousMap.ext fun s => ?_
  show e ⟨(angleArc θ₀ θ₁ (subInterval m a h s) : ℂ), _⟩ =
    e ⟨(angleArc (θ₀ + a * ((θ₁ - θ₀) / m)) (θ₀ + (a + 1) * ((θ₁ - θ₀) / m)) s : ℂ),
      _⟩
  congr 3
  show Circle.exp _ = Circle.exp _
  congr 1
  rw [coe_subInterval]
  field_simp
  ring

namespace BandModel

variable {G : ℕ}

/-! ### The small circle of a lone band in eight arcs -/

/-- The small boundary circle cut off by the band `H` of the handle `i`, in eight arcs, from the
middle of its part on the unit circle: the second half of the arcs `1`, `2`, `3`, the inner side
of the band in six equal pieces, and the first half of the arcs `1`, `2`, `3`. -/
def holeChain8 (G : ℕ) (i : Fin G) : List C(unitInterval, ℂ × ℝ) :=
  [discArc disc (step G * (8 * i + 5 / 2)) (step G * (8 * i + 4))] ++
    subdivideArc 6 ((bandH G i).comp squareLeft) ++
    [discArc disc (step G * (8 * i + 1)) (step G * (8 * i + 5 / 2))]

/-- The arcs `1`, `2`, `3` of a handle are the three thirds of one arc of the unit circle. -/
theorem subdivideArc_three_discArc (i : Fin G) :
    subdivideArc 3 (discArc disc (step G * (8 * i + 1)) (step G * (8 * i + 4))) =
      [arc G i 1, arc G i 2, arc G i 3] := by
  have key : ∀ (a : ℕ) (h : a < 3),
      (discArc disc (step G * (8 * i + 1)) (step G * (8 * i + 4))).comp (subInterval 3 a h) =
        arc G i (1 + a) := by
    intro a h
    rw [discArc_comp_subInterval, arc]
    congr 1 <;> · push_cast; ring
  simp only [subdivideArc, List.ofFn_succ, List.ofFn_zero]
  exact congrArg₂ List.cons (key 0 (by norm_num)) (congrArg₂ List.cons (key 1 (by norm_num))
    (congrArg₂ List.cons (key 2 (by norm_num)) rfl))

/-- The two halves of the arc of the unit circle made of the arcs `1`, `2`, `3` of a handle. -/
theorem subdivideArc_two_discArc (i : Fin G) :
    subdivideArc 2 (discArc disc (step G * (8 * i + 1)) (step G * (8 * i + 4))) =
      [discArc disc (step G * (8 * i + 1)) (step G * (8 * i + 5 / 2)),
        discArc disc (step G * (8 * i + 5 / 2)) (step G * (8 * i + 4))] := by
  have key₀ := discArc_comp_subInterval disc (step G * (8 * i + 1)) (step G * (8 * i + 4))
    (m := 2) (a := 0) (by norm_num)
  have key₁ := discArc_comp_subInterval disc (step G * (8 * i + 1)) (step G * (8 * i + 4))
    (m := 2) (a := 1) (by norm_num)
  simp only [subdivideArc, List.ofFn_succ, List.ofFn_zero]
  refine congrArg₂ List.cons (key₀.trans ?_) (congrArg₂ List.cons (key₁.trans ?_) rfl)
  · congr 1 <;> · push_cast; ring
  · congr 1 <;> · push_cast; ring

/-- The eight arcs cover the small circle. -/
theorem iUnion_range_holeChain8 (i : Fin G) :
    ⋃ d ∈ holeChain8 G i, range d = ⋃ d ∈ holeChain G i, range d := by
  have h3 := iUnion_range_subdivideArc
    (c := discArc disc (step G * (8 * i + 1)) (step G * (8 * i + 4))) (m := 3) (by norm_num)
  have h2 := iUnion_range_subdivideArc
    (c := discArc disc (step G * (8 * i + 1)) (step G * (8 * i + 4))) (m := 2) (by norm_num)
  have h6 := iUnion_range_subdivideArc (c := (bandH G i).comp squareLeft) (m := 6) (by norm_num)
  rw [subdivideArc_three_discArc] at h3
  rw [subdivideArc_two_discArc] at h2
  have e1 : ⋃ d ∈ holeChain G i, range d =
      (⋃ d ∈ [arc G i 1, arc G i 2, arc G i 3], range d) ∪
        range ((bandH G i).comp squareLeft) := by
    ext x
    simp [holeChain, or_assoc]
  have e2 : ⋃ d ∈ holeChain8 G i, range d =
      (⋃ d ∈ [discArc disc (step G * (8 * i + 1)) (step G * (8 * i + 5 / 2)),
        discArc disc (step G * (8 * i + 5 / 2)) (step G * (8 * i + 4))], range d) ∪
        ⋃ d ∈ subdivideArc 6 ((bandH G i).comp squareLeft), range d := by
    ext x
    simp only [holeChain8, mem_iUnion, exists_prop, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, mem_union]
    constructor
    · rintro ⟨d, (rfl | hd) | rfl, hx⟩
      · exact Or.inl ⟨_, Or.inr rfl, hx⟩
      · exact Or.inr ⟨d, hd, hx⟩
      · exact Or.inl ⟨_, Or.inl rfl, hx⟩
    · rintro (⟨d, rfl | rfl, hx⟩ | ⟨d, hd, hx⟩)
      · exact ⟨_, Or.inr rfl, hx⟩
      · exact ⟨_, Or.inl (Or.inl rfl), hx⟩
      · exact ⟨d, Or.inl (Or.inr hd), hx⟩
  rw [e1, e2, h3, h2, h6]

/-- The small circle of a lone band, in eight arcs, is a boundary circle of the model. -/
theorem isMarked_loneCarrier_holeChain8 {g n : ℕ} (j : Fin n) :
    IsMarked (loneCarrier g n) (holeChain8 (g + n) (Fin.natAdd g j)) g n := by
  set i : Fin (g + n) := Fin.natAdd g j with hi
  set big := discArc disc (step (g + n) * (8 * i + 1)) (step (g + n) * (8 * i + 4)) with hbig
  set L := (bandH (g + n) i).comp squareLeft with hL
  have h₀ : IsMarked (loneCarrier g n) ([] ++ subdivideArc 3 big ++ [L]) g n := by
    rw [hbig, subdivideArc_three_discArc]
    exact isMarked_loneCarrier_holeChain j
  have h₁ : IsMarked (loneCarrier g n) ([] ++ subdivideArc 2 big ++ [L]) g n :=
    (isMarked_subdivideArc_iff (by norm_num) (by simp)).2
      ((isMarked_subdivideArc_iff (by norm_num) (by simp)).1 h₀)
  rw [hbig, subdivideArc_two_discArc] at h₁
  have h₂ := (isMarked_subdivideArc_iff (c := L) (m := 6) (l₂ := []) (by norm_num)
    (by simp)).2 h₁
  have h₃ := h₂.rotate 1
  have hl : ([] ++ [discArc disc (step (g + n) * (8 * i + 1)) (step (g + n) * (8 * i + 5 / 2)),
      discArc disc (step (g + n) * (8 * i + 5 / 2)) (step (g + n) * (8 * i + 4))] ++
      subdivideArc 6 L ++ []).rotate 1 = holeChain8 (g + n) i := by
    simp [holeChain8, List.rotate_cons_succ, hL]
  rwa [hl] at h₃

/-- The small circle of a lone band is cut into eight arcs. -/
theorem length_holeChain8 (i : Fin G) : (holeChain8 G i).length = 8 := by
  simp [holeChain8, length_subdivideArc]

/-! ### The model closed by a disc -/

/-- **Every surface with boundary is the disc with bands closed by a disc.**  Let `S` be a
surface of type `(g, n, 0)`, with `g + n > 0`, whose boundary circles are parametrised by `γ k`,
`k < n`.  Then `S` is homeomorphic to a compact Hausdorff space `Q` which contains the model
`Surface.BandModel.loneCarrier g n` as the complement of an open disc `cap`, in such a way that
the `i`-th arc of the large boundary circle `Surface.BandModel.outerChain g n` of the model is
the arc of the unit circle of the disc between the angles `2π i / r` and `2π (i + 1) / r`, where
`r` is the number of arcs, and the boundary circle `γ k` goes to the small circle of the `k`-th
lone band: there are parametrisations `δ k` of the small circles, running through the `j`-th
arc of `Surface.BandModel.holeChain8` between the angles `2π j / 8` and `2π (j + 1) / 8`, with
`γ k z ↦ δ k z` or `γ k z ↦ δ k z⁻¹`. -/
theorem exists_loneModel {g n : ℕ} (hG : 0 < g + n) {S : Type*} [TopologicalSpace S]
    (hS : IsOfType S g n 0) {γ : Fin n → Circle → S} (hγc : ∀ i, Continuous (γ i))
    (hγi : ∀ i, Injective (γ i)) (hγb : ∀ i z, ¬ IsPlanarAt (γ i z))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : CompactSpace Q)
      (inc : C(↥(loneCarrier g n), Q)) (cap : EuclideanSpace ℝ (Fin 2) → Q) (Φ : S ≃ₜ Q)
      (ε : Fin n → ℤˣ) (δ : Fin n → Circle → ↥(loneCarrier g n)),
      Injective inc ∧ IsOpenEmbedding cap ∧ range inc = (cap '' ball 0 1)ᶜ ∧
      (∀ (i : ℕ) (hi : i < (outerChain g n).length) (s : unitInterval)
        (hs : (outerChain g n)[i] s ∈ loneCarrier g n),
        inc ⟨(outerChain g n)[i] s, hs⟩ = cap (circlePlane
          (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / (outerChain g n).length)))) ∧
      (∀ (k : Fin n) (j : ℕ) (hj : j < 8) (s : unitInterval),
        ((δ k (Circle.exp (2 * Real.pi * ((j : ℝ) + s) / 8)) : ↥(loneCarrier g n)) :
          ℂ × ℝ) =
          ((holeChain8 (g + n) (Fin.natAdd g k))[j]'(by rw [length_holeChain8]; exact hj)) s) ∧
      ∀ k z, Φ (γ k z) = inc (δ k (z ^ ((ε k : ℤˣ) : ℤ))) := by
  classical
  have hmk := isMarked_loneCarrier_outerChain hG
  -- the circles of the model
  obtain ⟨c₀, hc₀c, hc₀i, hc₀r, hc₀l⟩ := hmk.isClosedChain.exists_circle
  have hδ : ∀ k : Fin n, ∃ δ : Circle → ℂ × ℝ, Continuous δ ∧ Injective δ ∧
      range δ = ⋃ d ∈ holeChain8 (g + n) (Fin.natAdd g k), range d ∧
      ∀ (j : ℕ) (hj : j < (holeChain8 (g + n) (Fin.natAdd g k)).length) (s : unitInterval),
        δ (Circle.exp (2 * Real.pi * ((j : ℝ) + s) /
          (holeChain8 (g + n) (Fin.natAdd g k)).length)) =
          (holeChain8 (g + n) (Fin.natAdd g k))[j] s := fun k =>
    (isMarked_loneCarrier_holeChain8 k).isClosedChain.exists_circle
  choose δ₀ hδc hδi hδr hδl using hδ
  have hc₀u : ∀ z, c₀ z ∈ ⋃ d ∈ outerChain g n, range d := fun z =>
    hc₀r ▸ mem_range_self z
  have hδu : ∀ k z, δ₀ k z ∈ ⋃ d ∈ holeChain8 (g + n) (Fin.natAdd g k), range d :=
    fun k z => hδr k ▸ mem_range_self z
  have hc₀A : ∀ z, c₀ z ∈ loneCarrier g n := fun z => by
    obtain ⟨d, hd, hz⟩ := mem_iUnion₂.1 (hc₀u z)
    exact hmk.subset d hd hz
  have hδA : ∀ k z, δ₀ k z ∈ loneCarrier g n := fun k z => by
    obtain ⟨d, hd, hz⟩ := mem_iUnion₂.1 (hδu k z)
    exact (isMarked_loneCarrier_holeChain8 k).subset d hd hz
  let c : Fin (n + 1) → Circle → ↥(loneCarrier g n) :=
    Fin.cases (fun z => ⟨c₀ z, hc₀A z⟩) fun k z => ⟨δ₀ k z, hδA k z⟩
  have hcc : ∀ i, Continuous (c i) := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact hc₀c.subtype_mk _
    · exact (hδc k).subtype_mk _
  have hci : ∀ i, Injective (c i) := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact fun z w h => hc₀i (congrArg Subtype.val h)
    · exact fun z w h => hδi k (congrArg Subtype.val h)
  have hcb : ∀ i z, ¬ IsPlanarAt (c i z) := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact fun z => hmk.not_isPlanarAt _ (hc₀u z)
    · exact fun z => (isMarked_loneCarrier_holeChain8 k).not_isPlanarAt _ (hδu k z)
  have hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := by
    have h0 : ∀ k : Fin n, Disjoint (range (c 0)) (range (c k.succ)) := by
      intro k
      rw [disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      have hw' : δ₀ k w = c₀ z := congrArg Subtype.val hw
      have h1 : c₀ z ∈ ⋃ d ∈ holeChain (g + n) (Fin.natAdd g k), range d := by
        rw [← iUnion_range_holeChain8, ← hw']
        exact hδu k w
      exact disjoint_left.1 (disjoint_holeChain_outerChain (g := g) k) h1 (hc₀u z)
    intro i j hij
    revert hij
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun k' => ?_) j
    · exact fun h => absurd rfl h
    · exact fun _ => h0 k'
    · exact fun _ => (h0 k).symm
    · intro hkk'
      have hne : k ≠ k' := fun e => hkk' (congrArg Fin.succ e)
      rw [disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      have hw' : δ₀ k' w = δ₀ k z := congrArg Subtype.val hw
      have h1 : δ₀ k z ∈ ⋃ d ∈ holeChain (g + n) (Fin.natAdd g k), range d := by
        rw [← iUnion_range_holeChain8]
        exact hδu k z
      have h2 : δ₀ k z ∈ ⋃ d ∈ holeChain (g + n) (Fin.natAdd g k'), range d := by
        rw [← iUnion_range_holeChain8, ← hw']
        exact hδu k' w
      exact disjoint_left.1 (disjoint_holeChain_holeChain (g := g) hne) h1 h2
  -- the surface as a complement of discs of the standard surface
  obtain ⟨D, Pt, hD, hDd, hDP, hcard, ⟨Φ₀⟩⟩ := id hS
  have hQ : IsOfType ↥((⋃ j, D j '' ball 0 1) ∪ (Pt : Set (standard g)))ᶜ g n 0 :=
    ⟨D, Pt, hD, hDd, hDP, hcard, ⟨Homeomorph.refl _⟩⟩
  obtain ⟨e, d, ε, he, hd, hr, h0, hsucc⟩ :=
    hmk.isOfType.exists_embedding_compl_disc_of_circles hQ hcc hci hcb hcd
      (γ := fun k z => Φ₀ (γ k z)) (fun k => Φ₀.continuous.comp (hγc k))
      (fun k => Φ₀.injective.comp (hγi k))
      (fun k z => fun h => hγb k z ((isPlanarAt_homeomorph_iff Φ₀).1 h))
      (fun i j hij => by
        show Disjoint _ _
        rw [disjoint_left]
        rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
        exact disjoint_left.1 (hγd hij) ⟨z, rfl⟩ ⟨w, Φ₀.injective hw⟩)
  refine ⟨_, inferInstance, hQ.t2Space, hQ.compactSpace, ⟨e, he.continuous⟩, d, Φ₀, ε,
    fun k => c k.succ, he.injective, hd, hr, ?_, ?_, ?_⟩
  · intro i hi s hs
    have h1 : (⟨(outerChain g n)[i] s, hs⟩ : ↥(loneCarrier g n)) =
        c 0 (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / (outerChain g n).length)) :=
      Subtype.ext (hc₀l i hi s).symm
    show e _ = _
    rw [h1, h0]
  · intro k j hj s
    have h1 := hδl k j (by rw [length_holeChain8]; exact hj) s
    simp only [length_holeChain8, Nat.cast_ofNat] at h1
    exact h1
  · intro k z
    have h1 := hsucc k (z ^ ((ε k : ℤˣ) : ℤ))
    have hpow : (z ^ ((ε k : ℤˣ) : ℤ)) ^ ((ε k : ℤˣ) : ℤ) = z := by
      rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
    rw [hpow] at h1
    exact h1.symm

end BandModel

end Surface
