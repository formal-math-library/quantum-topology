/-
Positions of the points of a cube complex near a vertex.
-/
import Canon.Lemmas.FurtherTheory.CubeComplex.Link
import Canon.Lemmas.Geometry.OrthantSpace.Basic
import Canon.Lemmas.Topology.CubeComplex.Development
import Canon.Lemmas.Topology.CubeComplex.LengthMetric
import Canon.Lemmas.Topology.CubeComplex.LinkCondition.Corner
import Canon.Lemmas.Topology.CubeComplex.Sides
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Positions near a vertex
-/

noncomputable section

open FurtherTheory.CubeComplexes (EndsAtVertex endsAt_one origin_of_mem_endsAt)
open Function Geometry Set

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X) {l m n : ℕ}

/-- The graph of adjacent ends at a vertex. -/
def linkGraph (v : X) : SimpleGraph (EndsAtVertex K v) where
  Adj a b := K.Adjacent a.1 b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The cone on the link of a vertex: the orthant space of the graph of adjacent ends. -/
abbrev VertexCone (v : X) : Type u := OrthantSpace (K.linkGraph v) univ

/-- The point `u` of the cone on the link of `v` has the coordinates `w` at the corner `c` of the
cube `e`, which is a corner at `v`. -/
structure HasPosition {v : X} (u : K.VertexCone v) (e : K.cell n) (c : Fin n → Bool)
    (w : Cube n) : Prop where
  fromCorner_zero : K.fromCorner e c 0 = v
  lt_one : ∀ i, (w i : ℝ) < 1
  weight_eq : ∀ (a : EndsAtVertex K v) (i : Fin n), a.1 = K.side e c i → u.weight a = w i
  exists_side : ∀ a : EndsAtVertex K v, u.weight a ≠ 0 → ∃ i, a.1 = K.side e c i

variable {K}

variable {v : X}

/-- The sides at a corner of a nonpositively curved complex, as ends at the vertex. -/
def sidesAt (hK : K.IsNonpositivelyCurved) {e : K.cell n} {c : Fin n → Bool}
    (hv : K.fromCorner e c 0 = v) : Fin n ↪ EndsAtVertex K v where
  toFun i := ⟨K.side e c i, by rw [K.origin_side, ← K.fromCorner_zero, hv]⟩
  inj' _ _ h := Labelling.side_injective hK e c (congrArg Subtype.val h)

/-- Coordinates at a corner belong to a point of the orthant space. -/
theorem exists_hasPosition (hK : K.IsNonpositivelyCurved) {e : K.cell n} {c : Fin n → Bool}
    (hv : K.fromCorner e c 0 = v) {w : Cube n} (hw : ∀ i, (w i : ℝ) < 1) :
    ∃ u : K.VertexCone v, K.HasPosition u e c w := by
  set f : EndsAtVertex K v → ℝ := extend (sidesAt hK hv) (fun i => (w i : ℝ)) 0
  have hf : ∀ i, f (sidesAt hK hv i) = w i := (sidesAt hK hv).injective.extend_apply _ _
  have hsupp : support f ⊆ range (sidesAt hK hv) := fun a ha => by
    by_contra hc
    exact ha (extend_apply' _ _ _ hc)
  refine ⟨⟨f, (finite_range _).subset hsupp, subset_univ _, fun a ha b hb hab => ?_, fun a => ?_⟩,
    hv, hw, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hsupp ha
    obtain ⟨j, rfl⟩ := hsupp hb
    exact Labelling.adjacent_side hK e c fun h => hab (h ▸ rfl)
  · by_cases ha : f a = 0
    · exact ha.ge
    · obtain ⟨i, rfl⟩ := hsupp ha
      exact (w i).2.1.trans_eq (hf i).symm
  · intro a i ha
    obtain rfl : a = sidesAt hK hv i := Subtype.ext ha
    exact hf i
  · intro a ha
    obtain ⟨i, rfl⟩ := hsupp ha
    exact ⟨i, rfl⟩

/-- The position at a face on which the other coordinates vanish. -/
theorem HasPosition.face {u : K.VertexCone v} {e : K.cell n} {c : Fin n → Bool}
    {ι : Fin m ↪ Fin n} {e₀ : K.cell m} {c₀ : Fin m → Bool} {w : Cube m}
    (h : K.HasPosition u e c (extend ι w 0)) (hf : K.IsCornerFace e c ι e₀ c₀) :
    K.HasPosition u e₀ c₀ w where
  fromCorner_zero := hf.fromCorner_zero.symm.trans h.fromCorner_zero
  lt_one i := by simpa [ι.injective.extend_apply] using h.lt_one (ι i)
  weight_eq a i ha := by
    rw [h.weight_eq a (ι i) (ha.trans (hf.side_eq i).symm), ι.injective.extend_apply]
  exists_side a ha := by
    obtain ⟨j, hj⟩ := h.exists_side a ha
    by_cases hi : ∃ i, ι i = j
    · obtain ⟨i, rfl⟩ := hi
      exact ⟨i, hj.trans (hf.side_eq i)⟩
    · rw [h.weight_eq a j hj, extend_apply' _ _ _ hi] at ha
      exact absurd rfl ha

/-- The position at a cube with a given face. -/
theorem HasPosition.of_face (hK : K.IsNonpositivelyCurved) {u : K.VertexCone v}
    {e : K.cell n} {c : Fin n → Bool} {ι : Fin m ↪ Fin n} {e₀ : K.cell m} {c₀ : Fin m → Bool}
    {w : Cube m} (h : K.HasPosition u e₀ c₀ w) (hf : K.IsCornerFace e c ι e₀ c₀) :
    K.HasPosition u e c (extend ι w 0) where
  fromCorner_zero := hf.fromCorner_zero.trans h.fromCorner_zero
  lt_one j := by
    by_cases hi : ∃ i, ι i = j
    · obtain ⟨i, rfl⟩ := hi
      rw [ι.injective.extend_apply]
      exact h.lt_one i
    · rw [extend_apply' _ _ _ hi]
      exact one_pos
  weight_eq a j ha := by
    by_cases hi : ∃ i, ι i = j
    · obtain ⟨i, rfl⟩ := hi
      rw [ι.injective.extend_apply]
      exact h.weight_eq a i (ha.trans (hf.side_eq i))
    · rw [extend_apply' _ _ _ hi]
      by_contra hne
      obtain ⟨i, hai⟩ := h.exists_side a hne
      exact hi ⟨i, Labelling.side_injective hK e c ((hf.side_eq i).trans (hai.symm.trans ha))⟩
  exists_side a ha := by
    obtain ⟨i, hi⟩ := h.exists_side a ha
    exact ⟨ι i, hi.trans (hf.side_eq i).symm⟩

/-- **A position near a vertex is seen in every cube through the point.** -/
theorem HasPosition.lift (hK : K.IsNonpositivelyCurved) {u : K.VertexCone v}
    {e : K.cell n} {c : Fin n → Bool} {w : Cube n} (h : K.HasPosition u e c w) {e' : K.cell l}
    {p : Cube l} (hp : K.fromCorner e c w = K.map e' p) :
    ∃ (c' : Fin l → Bool) (w' : Cube l), K.HasPosition u e' c' w' ∧
      p = fun j => turn (c' j) (w' j) := by
  obtain ⟨m, e₀, c₀, w₀, ι, c', ι', -, hf, hf', rfl, hp'⟩ := exists_cornerFace_of_eq h.lt_one hp
  exact ⟨c', _, (h.face hf).of_face hK hf', hp'⟩

/-- With positive coordinates the ends at the corner are the vertices of the orthant of the
point. -/
theorem HasPosition.endsAt_eq {u : K.VertexCone v} {e : K.cell n} {c : Fin n → Bool}
    {w : Cube n} (h : K.HasPosition u e c w) (hw : ∀ i, 0 < (w i : ℝ)) :
    K.endsAt e c = Subtype.val '' support u.weight := by
  rw [endsAt_eq_range]
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨K.side e c i, by rw [K.origin_side, ← K.fromCorner_zero, h.fromCorner_zero]⟩, ?_, rfl⟩
    rw [mem_support, h.weight_eq _ i rfl]
    exact (hw i).ne'
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := h.exists_side a ha
    exact ⟨i, hi.symm⟩

/-- A cube and a corner at which the point has positive coordinates are unique. -/
theorem HasPosition.eq_of_pos (hK : K.IsNonpositivelyCurved) {u : K.VertexCone v}
    {e : K.cell n} {c : Fin n → Bool} {w : Cube n} {e' : K.cell m} {c' : Fin m → Bool} {w' : Cube m}
    (h : K.HasPosition u e c w) (h' : K.HasPosition u e' c' w') (hw : ∀ i, 0 < (w i : ℝ))
    (hw' : ∀ i, 0 < (w' i : ℝ)) :
    (⟨n, e, c, w⟩ : Σ n, K.cell n × (Fin n → Bool) × Cube n) = ⟨m, e', c', w'⟩ := by
  have hends := (h.endsAt_eq hw).trans (h'.endsAt_eq hw').symm
  obtain rfl : n = m := by
    have := congrArg Set.ncard hends
    rwa [endsAt_eq_range, endsAt_eq_range, Set.ncard_range_of_injective
      (Labelling.side_injective hK e c), Set.ncard_range_of_injective
      (Labelling.side_injective hK e' c'), Nat.card_fin, Nat.card_fin] at this
  obtain ⟨rfl, rfl⟩ : e = e' ∧ c = c' := by
    cases n with
    | zero =>
      have := K.eq_of_interior_eq (x := corner c) (y := corner c') (fun i => i.elim0)
        (fun i => i.elim0) (e := e) (f := e')
        (by rw [← K.fromCorner_zero, ← K.fromCorner_zero, h.fromCorner_zero, h'.fromCorner_zero])
      simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at this
      exact ⟨this.1, Subsingleton.elim _ _⟩
    | succ n => exact hK.2.1 n e e' c c' hends
  congr
  funext i
  have hi : (K.side e c i).origin = v := by
    rw [K.origin_side, ← K.fromCorner_zero, h.fromCorner_zero]
  exact Subtype.ext ((h.weight_eq ⟨_, hi⟩ i rfl).symm.trans (h'.weight_eq ⟨_, hi⟩ i rfl))

/-- Every point with a position has one with positive coordinates. -/
theorem HasPosition.exists_isInterior {u : K.VertexCone v} {e : K.cell n}
    {c : Fin n → Bool} {w : Cube n} (h : K.HasPosition u e c w) :
    ∃ (m : ℕ) (e₀ : K.cell m) (c₀ : Fin m → Bool) (w₀ : Cube m), K.HasPosition u e₀ c₀ w₀ ∧
      IsInterior w₀ ∧ K.fromCorner e c w = K.fromCorner e₀ c₀ w₀ := by
  obtain ⟨m, e₀, c₀, w₀, ι, -, -, hw₀, hf, -, rfl, -⟩ :=
    exists_cornerFace_of_eq h.lt_one (e' := e) rfl
  exact ⟨m, e₀, c₀, w₀, h.face hf, hw₀, hf w₀⟩

/-- The position determines the point. -/
theorem HasPosition.fromCorner_eq (hK : K.IsNonpositivelyCurved)
    {u : K.VertexCone v} {e : K.cell n} {c : Fin n → Bool} {w : Cube n}
    {e' : K.cell m} {c' : Fin m → Bool} {w' : Cube m} (h : K.HasPosition u e c w)
    (h' : K.HasPosition u e' c' w') : K.fromCorner e c w = K.fromCorner e' c' w' := by
  obtain ⟨k, e₀, c₀, w₀, h₀, hw₀, hp⟩ := h.exists_isInterior
  obtain ⟨k', e₁, c₁, w₁, h₁, hw₁, hp'⟩ := h'.exists_isInterior
  have := h₀.eq_of_pos hK h₁ (fun i => (hw₀ i).1) fun i => (hw₁ i).1
  rw [hp, hp']
  simp only [Sigma.mk.injEq] at this
  obtain ⟨rfl, he⟩ := this
  simp only [heq_eq_eq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rfl

/-- Two points of one orthant have positions at one corner. -/
theorem HasPosition.exists_of_joined (hK : K.IsNonpositivelyCurved)
    {u u' : K.VertexCone v} {e : K.cell n} {c : Fin n → Bool} {w : Cube n}
    (h : K.HasPosition u e c w) (hj : OrthantSpace.Joined u u') (hu' : ∀ a, u'.weight a < 1) :
    ∃ (k : ℕ) (e₁ : K.cell k) (c₁ : Fin k → Bool) (w₁ w₂ : Cube k),
      K.HasPosition u e₁ c₁ w₁ ∧ K.HasPosition u' e₁ c₁ w₂ := by
  have hu : ∀ a, u.weight a < 1 := fun a => by
    by_cases ha : u.weight a = 0
    · rw [ha]
      exact one_pos
    · obtain ⟨i, hi⟩ := h.exists_side a ha
      rw [h.weight_eq a i hi]
      exact h.lt_one i
  set t : Finset K.End := (u.finite.union u'.finite).toFinset.map (Embedding.subtype _)
  have hmem : ∀ {a}, a ∈ t → ∃ b ∈ support u.weight ∪ support u'.weight, b.1 = a := fun ha => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, (Finite.mem_toFinset _).1 hb, rfl⟩
  rcases t.eq_empty_or_nonempty with ht | ht
  · rw [Finset.map_eq_empty, Finite.toFinset_eq_empty, union_empty_iff, support_eq_empty_iff,
      support_eq_empty_iff] at ht
    obtain rfl : u = u' := OrthantSpace.ext (ht.1.trans ht.2.symm)
    exact ⟨n, e, c, w, w, h, h⟩
  have hpair : (t : Set K.End).Pairwise K.Adjacent := by
    intro a ha b hb hab
    obtain ⟨a, ha', rfl⟩ := hmem ha
    obtain ⟨b, hb', rfl⟩ := hmem hb
    exact hj ha' hb' fun h => hab (h ▸ rfl)
  obtain ⟨k, e₁, c₁, hends⟩ := hK.2.2 t ht hpair
  have hv : K.fromCorner e₁ c₁ 0 = v := by
    obtain ⟨a, ha⟩ := ht
    have := origin_of_mem_endsAt K (hends ▸ ha : a ∈ K.endsAt e₁ c₁)
    obtain ⟨a, -, rfl⟩ := hmem ha
    rw [K.fromCorner_zero, ← this]
    exact a.2
  have pos : ∀ z : K.VertexCone v, (∀ a, z.weight a < 1) →
      support z.weight ⊆ support u.weight ∪ support u'.weight →
        ∃ w, K.HasPosition z e₁ c₁ w := fun z hz hsub => by
    refine ⟨fun i => ⟨z.weight (sidesAt hK hv i), z.nonneg _, (hz _).le⟩, hv, fun i => hz _,
      fun a i ha => ?_, fun a ha => ?_⟩
    · obtain rfl : a = sidesAt hK hv i := Subtype.ext ha
      rfl
    · have : a.1 ∈ K.endsAt e₁ c₁ := by
        rw [hends, Finset.mem_coe]
        exact Finset.mem_map_of_mem _ ((Finite.mem_toFinset _).2 (hsub ha))
      rw [endsAt_eq_range] at this
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi.symm⟩
  obtain ⟨w₁, h₁⟩ := pos u hu subset_union_left
  obtain ⟨w₂, h₂⟩ := pos u' hu' subset_union_right
  exact ⟨k, e₁, c₁, w₁, w₂, h₁, h₂⟩

/-- Two points with positions at one corner lie in one orthant. -/
theorem HasPosition.joined (hK : K.IsNonpositivelyCurved) {u u' : K.VertexCone v}
    {e : K.cell n} {c : Fin n → Bool} {w w' : Cube n} (h : K.HasPosition u e c w)
    (h' : K.HasPosition u' e c w') : OrthantSpace.Joined u u' := by
  have key : ∀ a ∈ support u.weight ∪ support u'.weight, ∃ i, a.1 = K.side e c i := fun a ha =>
    ha.elim (h.exists_side a) (h'.exists_side a)
  intro a ha b hb hab
  obtain ⟨i, hi⟩ := key a ha
  obtain ⟨j, hj⟩ := key b hb
  change K.Adjacent a.1 b.1
  rw [hi, hj]
  refine Labelling.adjacent_side hK e c ?_
  rintro rfl
  exact hab (Subtype.ext (hi.trans hj.symm))

/-- In one cube the distance of two points is that of their positions. -/
theorem HasPosition.norm_vec_sub (hK : K.IsNonpositivelyCurved)
    {u u' : K.VertexCone v} {e : K.cell n} {c : Fin n → Bool} {w w' : Cube n}
    (h : K.HasPosition u e c w) (h' : K.HasPosition u' e c w') :
    ‖u.vec - u'.vec‖ = dist (WithLp.toLp 2 w : EuclideanCube n) (WithLp.toLp 2 w') := by
  refine (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).1 ?_
  have hsub : support u.weight ∪ support u'.weight ⊆
      Finset.univ.map (sidesAt hK h.fromCorner_zero) := fun a ha => by
    obtain ⟨i, hi⟩ := ha.elim (h.exists_side a) (h'.exists_side a)
    exact Finset.mem_map.2 ⟨i, Finset.mem_univ i, Subtype.ext hi.symm⟩
  rw [OrthantSpace.sq_norm_vec_sub hsub, Finset.sum_map, EuclideanCube.sq_dist_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [h.weight_eq _ i rfl, h'.weight_eq _ i rfl]

/-- The coordinates at a corner determine the position. -/
theorem HasPosition.eq {u u' : K.VertexCone v} {e : K.cell n} {c : Fin n → Bool}
    {w : Cube n} (h : K.HasPosition u e c w) (h' : K.HasPosition u' e c w) : u = u' := by
  refine OrthantSpace.ext <| funext fun a => ?_
  by_cases ha : ∃ i, a.1 = K.side e c i
  · obtain ⟨i, hi⟩ := ha
    rw [h.weight_eq a i hi, h'.weight_eq a i hi]
  · rw [not_not.1 fun h0 => ha (h.exists_side a h0), not_not.1 fun h0 => ha (h'.exists_side a h0)]

/-- A position whose coordinates vanish where those of `u` do is one at the corners of `u`. -/
theorem HasPosition.of_weight_eq_zero {u u₀ : K.VertexCone v} {e : K.cell n}
    {c : Fin n → Bool} {w : Cube n} (h : K.HasPosition u e c w) (h₁ : ∀ a, u₀.weight a < 1)
    (h₀ : ∀ a, u.weight a = 0 → u₀.weight a = 0) : ∃ w₀, K.HasPosition u₀ e c w₀ := by
  have hv : ∀ i, (K.side e c i).origin = v := fun i => by
    rw [K.origin_side, ← K.fromCorner_zero, h.fromCorner_zero]
  refine ⟨fun i => ⟨u₀.weight ⟨_, hv i⟩, u₀.nonneg _, (h₁ _).le⟩, h.fromCorner_zero, fun i => h₁ _,
    fun a i ha => ?_, fun a ha => h.exists_side a fun h' => ha (h₀ a h')⟩
  obtain rfl : a = ⟨_, hv i⟩ := Subtype.ext ha
  rfl

/-- Points with positions at one point of the complex, near a given position, are equal. -/
theorem HasPosition.exists_forall_eq (hK : K.IsNonpositivelyCurved)
    {u₀ : K.VertexCone v} (h₀ : ∀ a, u₀.weight a < 1) :
    ∃ δ > 0, ∀ u u' : K.VertexCone v, dist u u₀ < δ → dist u' u₀ < δ →
      ∀ {m l : ℕ} {e : K.cell m} {c : Fin m → Bool} {w : Cube m} {e' : K.cell l}
        {c' : Fin l → Bool} {w' : Cube l}, K.HasPosition u e c w → K.HasPosition u' e' c' w' →
          K.fromCorner e c w = K.fromCorner e' c' w' → u = u' := by
  set Z : Set ℝ := insert 0 (insert 1 (u₀.weight '' support u₀.weight ∪
    (fun a => 1 - u₀.weight a) '' support u₀.weight)) with hZ
  have hmem : ∀ (b : Bool) a, (if b then 1 - u₀.weight a else u₀.weight a) ∈ Z := fun b a => by
    by_cases ha : u₀.weight a = 0
    · cases b <;> simp [hZ, ha]
    · cases b
      · exact .inr (.inr (.inl ⟨a, by simpa using ha, rfl⟩))
      · exact .inr (.inr (.inr ⟨a, by simpa using ha, rfl⟩))
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ x ∈ Z, ∀ y ∈ Z, |x - y| < 2 * δ → x = y := by
    obtain ⟨δ, -, hδ, hδZ⟩ := ENNReal.lt_iff_exists_real_btwn.1
      (show 0 < Z.einfsep from ((((u₀.finite.image _).union (u₀.finite.image _)).insert _).insert
        _).einfsep_pos)
    have hδ' : 0 < δ := ENNReal.ofReal_pos.1 hδ
    refine ⟨δ / 2, half_pos hδ', fun x hx y hy hxy => ?_⟩
    by_contra hne
    have := hδZ.trans_le (einfsep_le_edist_of_mem hx hy hne)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ'.le, Real.dist_eq] at this
    linarith
  refine ⟨δ, hδ, fun u u' hu hu' {m l e c w e' c' w'} h h' heq => ?_⟩
  have near : ∀ {z : K.VertexCone v}, dist z u₀ < δ → ∀ a, z.weight a = 0 →
      u₀.weight a = 0 := fun {z} hz a ha => by
    have := (OrthantSpace.abs_weight_sub_le_dist z u₀ a).trans_lt hz
    rw [ha, abs_sub_comm] at this
    exact hgap _ (hmem false a) 0 (.inl rfl) (by simpa using this.trans (by linarith))
  obtain ⟨k, e₁, c₁, w₁, h₁, hw₁, hp⟩ := h.exists_isInterior
  obtain ⟨k', e₂, c₂, w₂, h₂, hw₂, hp'⟩ := h'.exists_isInterior
  have he := K.eq_of_interior_eq (fun i => turn_mem_Ioo (c₁ i) (hw₁ i))
    (fun i => turn_mem_Ioo (c₂ i) (hw₂ i)) (hp.symm.trans (heq.trans hp'))
  simp only [Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq] at he
  obtain ⟨rfl, hq⟩ := he
  obtain ⟨x₁, hx₁⟩ := h₁.of_weight_eq_zero h₀ (near hu)
  obtain ⟨x₂, hx₂⟩ := h₂.of_weight_eq_zero h₀ (near hu')
  -- the two preimages of the centre in the cube of the point coincide
  have side : ∀ {z : K.VertexCone v} {d : Fin k → Bool} {y y₀ : Cube k},
      dist z u₀ < δ → K.HasPosition z e₁ d y → K.HasPosition u₀ e₁ d y₀ → ∀ i,
        ((turn (d i) (y₀ i) : unitInterval) : ℝ) ∈ Z ∧
          |((turn (d i) (y₀ i) : unitInterval) : ℝ) - turn (d i) (y i)| < δ :=
    fun {z d y y₀} hz hy hy₀ i => by
      have hv : (K.side e₁ d i).origin = v := by
        rw [K.origin_side, ← K.fromCorner_zero, hy.fromCorner_zero]
      have e₀ := hy₀.weight_eq ⟨_, hv⟩ i rfl
      rw [abs_turn_sub, coe_turn, ← e₀, ← hy.weight_eq ⟨_, hv⟩ i rfl, abs_sub_comm]
      exact ⟨hmem _ _, (OrthantSpace.abs_weight_sub_le_dist z u₀ _).trans_lt hz⟩
  have hx : (fun i => turn (c₁ i) (x₁ i)) = fun i => turn (c₂ i) (x₂ i) := funext fun i => by
    obtain ⟨m₁, d₁⟩ := side hu h₁ hx₁ i
    obtain ⟨m₂, d₂⟩ := side hu' h₂ hx₂ i
    refine Subtype.ext (hgap _ m₁ _ m₂ ?_)
    rw [congrFun hq i] at d₁
    rw [abs_sub_comm] at d₂
    linarith [abs_sub_le ((turn (c₁ i) (x₁ i) : unitInterval) : ℝ) (turn (c₂ i) (w₂ i))
      (turn (c₂ i) (x₂ i))]
  obtain ⟨j, φ, e₀, y, hy, hφy, hφ⟩ := K.exists_rep e₁ fun i => turn (c₁ i) (x₁ i)
  obtain ⟨d₁, rfl, hy₁⟩ := Subcube.exists_applyCorner_eq hx₁.lt_one hφy
  obtain ⟨d₂, rfl, hy₂⟩ := Subcube.exists_applyCorner_eq hx₂.lt_one (hφy.trans hx)
  have := HasPosition.eq_of_pos hK ((hy₁ ▸ hx₁).face (hφ.isCornerFace d₁))
    ((hy₂ ▸ hx₂).face (hφ.isCornerFace d₂)) (fun i => (turn_mem_Ioo _ (hy i)).1)
    fun i => (turn_mem_Ioo _ (hy i)).1
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at this
  obtain ⟨rfl, -⟩ := this
  obtain rfl : w₁ = w₂ := funext fun i => by
    rw [← turn_turn (φ.applyCorner d₁ i) (w₁ i), congrFun hq i, turn_turn]
  exact h₁.eq h₂

end CubeComplex
