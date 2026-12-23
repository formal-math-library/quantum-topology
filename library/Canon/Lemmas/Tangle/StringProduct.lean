/-
Products of tangles whose arcs run from the points of the top face over given points to the
points of the bottom face under them: such a product has as many arcs as its factors and no
closed curve, its arcs run in the same way, two such tangles have fixed-end isotopic
representatives with a product, these products are associative up to fixed-end isotopy, and
vertical strands are a unit up to isotopy.
-/
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.ProductClass
import Canon.Lemmas.Tangle.ProductCongruence
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.IdentityLaw
import Canon.Lemmas.Tangle.StrandExamples

/-!
# Products of descending strings

A tangle `L` with `n` arcs and no closed curve *descends over* the points `p 0, …, p (n - 1)`
when its `i`-th arc runs from `(p i, 0, height)` to `(p i, 0, 0)`.  The lemmas of this file take
that condition as a hypothesis, written out, on the factors of a product.

* `TangleB.IsProduct.arcs_eq_of_descending`, `TangleB.IsProduct.circles_eq_zero_of_descending`:
  a product of two such tangles has `n` arcs and no closed curve.
* `TangleB.IsProduct.exists_perm_of_descending`: its arcs descend over the same points, up to
  their numbering.
* `TangleB.exists_isProduct_of_descending`: two such tangles of the same width are fixed-end
  isotopic to tangles of the same kind that have a product of the same kind.
* `TangleB.fixedEndIsotopic_of_isProduct_assoc`: the two ways of multiplying three classes give
  fixed-end isotopic tangles.
* `TangleB.exists_isProduct_vertical_of_descending`: vertical strands are a two-sided unit, up
  to isotopy.
* `TangleB.isProduct_twoHelix_double`: two equal twists of two strands compose to the double
  twist.
-/

open Set

namespace TangleB

variable {n a c : ℕ} {p : Fin n → ℝ} {T₁ T₂ : TangleB n 0} {T : TangleB a c}

/-- The points over which the arcs of a tangle start are distinct. -/
theorem injective_of_arc_zero {L : TangleB n 0} (hL : ∀ i, L.arc i 0 = (p i, 0, L.height)) :
    Function.Injective p := by
  intro i j hij
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact (L.arc_injective i j 0 h0 0 h0 (by rw [hL i, hL j, hij])).1

/-- In a product of two tangles whose arcs descend over the points `p`, the arc of the lower
factor under `p j` and the arc of the upper factor over it, moved up, lie on one arc of the
product: the arc that starts at the point of the top face over `p j`. -/
theorem IsProduct.subset_arc_of_descending
    (h₁ : ∀ i, T₁.arc i 0 = (p i, 0, T₁.height) ∧ T₁.arc i 1 = (p i, 0, 0))
    (h₂ : ∀ i, T₂.arc i 0 = (p i, 0, T₂.height) ∧ T₂.arc i 1 = (p i, 0, 0))
    (h : IsProduct T₁ T₂ T) (j : Fin n) {i : Fin a} (hi : T.arc i 0 = (p j, 0, T.height)) :
    T₂.arc j '' Icc (0 : ℝ) 1 ∪
      (fun q : ℝ × ℝ × ℝ => q + (0, 0, T₂.height)) '' (T₁.arc j '' Icc (0 : ℝ) 1) ⊆
        T.arc i '' Icc (0 : ℝ) 1 := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hshift : Continuous fun q : ℝ × ℝ × ℝ => q + (0, 0, T₂.height) :=
    continuous_id.add continuous_const
  -- the two arcs meet at the point of the middle level over `p j`
  have hmid : T₂.arc j 0 = T₁.arc j 1 + (0, 0, T₂.height) := by
    rw [(h₂ j).1, (h₁ j).2]
    simp
  have hconn : IsPreconnected (T₂.arc j '' Icc (0 : ℝ) 1 ∪
      (fun q : ℝ × ℝ × ℝ => q + (0, 0, T₂.height)) '' (T₁.arc j '' Icc (0 : ℝ) 1)) := by
    refine IsPreconnected.union (T₂.arc j 0) ⟨0, z0, rfl⟩ ⟨T₁.arc j 1, ⟨1, z1, rfl⟩, hmid.symm⟩
      (isPreconnected_Icc.image _ (T₂.arc_contDiff j).continuous.continuousOn) ?_
    exact (isPreconnected_Icc.image _ (T₁.arc_contDiff j).continuous.continuousOn).image _
      hshift.continuousOn
  have hsub : T₂.arc j '' Icc (0 : ℝ) 1 ∪
      (fun q : ℝ × ℝ × ℝ => q + (0, 0, T₂.height)) '' (T₁.arc j '' Icc (0 : ℝ) 1) ⊆
        ⋃ m, T.component m := by
    rw [← carrier_eq_iUnion_component, h.carrier_eq]
    refine union_subset_union ?_ (image_mono ?_)
    · exact fun q hq => Or.inl (mem_iUnion.2 ⟨j, hq⟩)
    · exact fun q hq => Or.inl (mem_iUnion.2 ⟨j, hq⟩)
  refine subset_of_isPreconnected_of_subset_iUnion T.isClosed_component
    (fun _ _ => T.eq_of_component_inter_nonempty) hconn hsub (m₀ := Sum.inl i) ⟨T.arc i 0, ?_, ?_⟩
  · refine Or.inr ⟨T₁.arc j 0, ⟨0, z0, rfl⟩, ?_⟩
    rw [hi, (h₁ j).1, h.height_eq]
    simp
  · exact ⟨0, z0, rfl⟩

/-- In a product of two tangles whose arcs descend over the points `p`, the arc that starts at
the point of the top face over `p j` ends at the point of the bottom face under it. -/
theorem IsProduct.arc_one_of_descending
    (h₁ : ∀ i, T₁.arc i 0 = (p i, 0, T₁.height) ∧ T₁.arc i 1 = (p i, 0, 0))
    (h₂ : ∀ i, T₂.arc i 0 = (p i, 0, T₂.height) ∧ T₂.arc i 1 = (p i, 0, 0))
    (h : IsProduct T₁ T₂ T) (j : Fin n) {i : Fin a} (hi : T.arc i 0 = (p j, 0, T.height)) :
    T.arc i 1 = (p j, 0, 0) := by
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨t, ht, e⟩ := h.subset_arc_of_descending h₁ h₂ j hi (Or.inl ⟨1, z1, rfl⟩)
  rw [(h₂ j).2] at e
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, hi] at e
    exact absurd (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e) T.height_pos.ne'
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [← h1, e]
  · have hbox := T.arc_mem_openBox i t ⟨h0, h1⟩
    rw [e] at hbox
    exact absurd hbox.2.2.2.2.1 (lt_irrefl _)

/-- Every arc of a product of two tangles whose arcs descend over the points `p` starts at the
point of the top face over one of these points. -/
theorem IsProduct.exists_arc_zero_of_descending
    (h₁ : ∀ i, T₁.arc i 0 = (p i, 0, T₁.height) ∧ T₁.arc i 1 = (p i, 0, 0))
    (h₂ : ∀ i, T₂.arc i 0 = (p i, 0, T₂.height) ∧ T₂.arc i 1 = (p i, 0, 0))
    (h : IsProduct T₁ T₂ T) (i : Fin a) : ∃ j, T.arc i 0 = (p j, 0, T.height) := by
  obtain ⟨-, -, hy, hz⟩ := T.arc_zero_mem i
  have e : T.arc i 0 = ((T.arc i 0).1, 0, (T.arc i 0).2.2) := Prod.ext rfl (Prod.ext hy rfl)
  rcases hz with hz | hz
  · -- an arc of the product that starts on the bottom face is an arc of the lower factor
    rw [hz] at e
    obtain ⟨i', hi'⟩ := (h.exists_arc_bot_iff _ (Or.inl rfl)).1 ⟨i, e⟩
    rw [(h₂ i').1] at hi'
    exact absurd (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hi') T₂.height_pos.ne'
  · rw [hz] at e
    obtain ⟨j, hj⟩ := (h.exists_arc_top_iff _ (Or.inl rfl)).1 ⟨i, e⟩
    rw [(h₁ j).1] at hj
    have hx : p j = (T.arc i 0).1 := congrArg Prod.fst hj
    exact ⟨j, by rw [e, hx]⟩

/-- A product of two tangles whose arcs descend over the same points has no closed curve. -/
theorem IsProduct.circles_eq_zero_of_descending
    (h₁ : ∀ i, T₁.arc i 0 = (p i, 0, T₁.height) ∧ T₁.arc i 1 = (p i, 0, 0))
    (h₂ : ∀ i, T₂.arc i 0 = (p i, 0, T₂.height) ∧ T₂.arc i 1 = (p i, 0, 0))
    (h : IsProduct T₁ T₂ T) : c = 0 := by
  by_contra hc
  obtain ⟨k⟩ : Nonempty (Fin c) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
  have hmem : T.circle k 0 ∈ T.carrier := Or.inr (mem_iUnion.2 ⟨k, 0, rfl⟩)
  rw [h.carrier_eq] at hmem
  -- the point lies on an arc of a factor, hence on an arc of the product
  obtain ⟨j, hj⟩ : ∃ j, T.circle k 0 ∈ T₂.arc j '' Icc (0 : ℝ) 1 ∪
      (fun q : ℝ × ℝ × ℝ => q + (0, 0, T₂.height)) '' (T₁.arc j '' Icc (0 : ℝ) 1) := by
    rcases hmem with hmem | ⟨q, hq, e⟩
    · rcases hmem with hmem | hmem
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
        exact ⟨j, Or.inl hj⟩
      · obtain ⟨j', -⟩ := mem_iUnion.1 hmem
        exact j'.elim0
    · rcases hq with hq | hq
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
        exact ⟨j, Or.inr ⟨q, hj, e⟩⟩
      · obtain ⟨j', -⟩ := mem_iUnion.1 hq
        exact j'.elim0
  obtain ⟨i, hi⟩ := (h.exists_arc_top_iff (p j) (Or.inl rfl)).2 ⟨j, (h₁ j).1⟩
  obtain ⟨t, ht, e⟩ := h.subset_arc_of_descending h₁ h₂ j hi hj
  exact T.arc_ne_circle i k t ht 0 e

/-- A product of two tangles with `n` arcs that descend over the same points has `n` arcs. -/
theorem IsProduct.arcs_eq_of_descending
    (h₁ : ∀ i, T₁.arc i 0 = (p i, 0, T₁.height) ∧ T₁.arc i 1 = (p i, 0, 0))
    (h₂ : ∀ i, T₂.arc i 0 = (p i, 0, T₂.height) ∧ T₂.arc i 1 = (p i, 0, 0))
    (h : IsProduct T₁ T₂ T) : a = n := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  choose f hf using h.exists_arc_zero_of_descending h₁ h₂
  have hinj : Function.Injective f := by
    intro i i' e
    exact (T.arc_injective i i' 0 z0 0 z0 (by rw [hf i, hf i', e])).1
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := (h.exists_arc_top_iff (p j) (Or.inl rfl)).2 ⟨j, (h₁ j).1⟩
    refine ⟨i, injective_of_arc_zero (fun i => (h₁ i).1) ?_⟩
    exact congrArg Prod.fst ((hf i).symm.trans hi)
  simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩

/-- The arcs of a product of two tangles whose arcs descend over the points `p` descend over the
same points, up to their numbering. -/
theorem IsProduct.exists_perm_of_descending {T : TangleB n 0}
    (h₁ : ∀ i, T₁.arc i 0 = (p i, 0, T₁.height) ∧ T₁.arc i 1 = (p i, 0, 0))
    (h₂ : ∀ i, T₂.arc i 0 = (p i, 0, T₂.height) ∧ T₂.arc i 1 = (p i, 0, 0))
    (h : IsProduct T₁ T₂ T) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      T.arc i 0 = (p (σ i), 0, T.height) ∧ T.arc i 1 = (p (σ i), 0, 0) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  choose f hf using h.exists_arc_zero_of_descending h₁ h₂
  have hinj : Function.Injective f := by
    intro i i' e
    exact (T.arc_injective i i' 0 z0 0 z0 (by rw [hf i, hf i', e])).1
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩,
    fun i => ⟨hf i, h.arc_one_of_descending h₁ h₂ (f i) (hf i)⟩⟩

/-! ### Renumbering the arcs -/

/-- The tangle `L` with its arcs renumbered: the `i`-th arc of `L.permArcs σ` is the arc `σ i`
of `L`. -/
def permArcs (L : TangleB n 0) (σ : Equiv.Perm (Fin n)) : TangleB n 0 :=
  ofStrands L.width L.height L.width_pos L.height_pos (fun i => L.arc (σ i))
    (fun i => L.arc_contDiff (σ i)) (fun i => L.arc_deriv_ne_zero (σ i))
    (fun i i' t ht t' ht' e =>
      ⟨σ.injective (L.arc_injective (σ i) (σ i') t ht t' ht' e).1,
        (L.arc_injective (σ i) (σ i') t ht t' ht' e).2⟩)
    (fun i => L.arc_mem_openBox (σ i)) (fun i => L.arc_zero_mem (σ i))
    (fun i => L.arc_one_mem (σ i))

/-- The arcs of a renumbered tangle. -/
theorem permArcs_arc (L : TangleB n 0) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (L.permArcs σ).arc i = L.arc (σ i) :=
  rfl

/-- Renumbering the arcs is a change of parametrisation. -/
theorem isReparam_permArcs (L : TangleB n 0) (σ : Equiv.Perm (Fin n)) :
    L.IsReparam (L.permArcs σ) :=
  ⟨σ.symm, 1, fun _ t => t, fun j => j.elim0, rfl, rfl,
    fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t _ => by
      show L.arc (σ (σ.symm i)) t = L.arc i t
      rw [Equiv.apply_symm_apply]⟩,
    fun j => j.elim0⟩

/-! ### Products of classes -/

/-- A tangle whose arcs descend over the points `p` is fixed-end isotopic to a tangle of the same
kind with straight ends whose arcs are vertical at their end points. -/
theorem exists_fixedEndIsotopic_straight_of_descending {L : TangleB n 0}
    (hL : ∀ i, L.arc i 0 = (p i, 0, L.height) ∧ L.arc i 1 = (p i, 0, 0)) :
    ∃ S : TangleB n 0, L.FixedEndIsotopic S ∧ S.HasStraightEnds ∧
      (∀ i, ((deriv (S.arc i) 0).1 = 0 ∧ (deriv (S.arc i) 0).2.1 = 0) ∧
        (deriv (S.arc i) 1).1 = 0 ∧ (deriv (S.arc i) 1).2.1 = 0) ∧
      ∀ i, S.arc i 0 = (p i, 0, S.height) ∧ S.arc i 1 = (p i, 0, 0) := by
  obtain ⟨R, hLR, -, hRh, hRe, hRt⟩ := exists_fixedEndIsotopic_transversal L
  obtain ⟨S, hRS, hS, hSe, hSv⟩ := exists_fixedEndIsotopic_hasStraightEnds R hRt
  refine ⟨S, hLR.trans hRS, hS, hSv, fun i => ⟨?_, ?_⟩⟩
  · rw [(hSe i).1, (hRe i).1, (hL i).1, ← hRS.height_eq, hRh]
  · rw [(hSe i).2, (hRe i).2, (hL i).2]

/-- For two tangles with straight ends whose arcs descend over the points `p` and are vertical
at their end points, the lower ends of the first are the upper ends of the second, with the same
directions. -/
theorem ends_iff_of_descending {S₁ S₂ : TangleB n 0} (hs₁ : S₁.HasStraightEnds)
    (hs₂ : S₂.HasStraightEnds)
    (hv₁ : ∀ i, ((deriv (S₁.arc i) 0).1 = 0 ∧ (deriv (S₁.arc i) 0).2.1 = 0) ∧
      (deriv (S₁.arc i) 1).1 = 0 ∧ (deriv (S₁.arc i) 1).2.1 = 0)
    (hv₂ : ∀ i, ((deriv (S₂.arc i) 0).1 = 0 ∧ (deriv (S₂.arc i) 0).2.1 = 0) ∧
      (deriv (S₂.arc i) 1).1 = 0 ∧ (deriv (S₂.arc i) 1).2.1 = 0)
    (h₁ : ∀ i, S₁.arc i 0 = (p i, 0, S₁.height) ∧ S₁.arc i 1 = (p i, 0, 0))
    (h₂ : ∀ i, S₂.arc i 0 = (p i, 0, S₂.height) ∧ S₂.arc i 1 = (p i, 0, 0)) (x : ℝ)
    (v : ℝ × ℝ × ℝ) :
    ((x, 0, 0), v) ∈ S₁.orientedCarrier ↔ ((x, 0, S₂.height), v) ∈ S₂.orientedCarrier := by
  have z : ∀ {q q' : ℝ × ℝ × ℝ}, q = q' → q.2.2 = q'.2.2 := fun e => congrArg (fun q => q.2.2) e
  refine ends_iff_of_hasStraightEnds hs₁ hs₂ hv₁ hv₂ (fun x => ?_) (fun x => ?_) x v
  · -- no arc of the first starts on its bottom face, and none of the second ends on its top face
    constructor
    · rintro ⟨i, e⟩
      rw [(h₁ i).1] at e
      exact absurd (z e) S₁.height_pos.ne'
    · rintro ⟨i, e⟩
      rw [(h₂ i).2] at e
      exact absurd (z e) S₂.height_pos.ne
  · constructor
    · rintro ⟨i, e⟩
      rw [(h₁ i).2] at e
      have hx : p i = x := congrArg Prod.fst e
      exact ⟨i, by rw [(h₂ i).1, hx]⟩
    · rintro ⟨i, e⟩
      rw [(h₂ i).1] at e
      have hx : p i = x := congrArg Prod.fst e
      exact ⟨i, by rw [(h₁ i).2, hx]⟩

/-- Two tangles with straight ends, of the same width, whose arcs descend over the points `p`
and whose ends match, have a product with `n` arcs and no closed curve, with straight ends,
whose arcs descend over `p`. -/
theorem exists_isProduct_of_straight_descending {S₁ S₂ : TangleB n 0} (hw : S₁.width = S₂.width)
    (hends : ∀ x v, ((x, 0, 0), v) ∈ S₁.orientedCarrier ↔
      ((x, 0, S₂.height), v) ∈ S₂.orientedCarrier)
    (hs₁ : S₁.HasStraightEnds) (hs₂ : S₂.HasStraightEnds)
    (h₁ : ∀ i, S₁.arc i 0 = (p i, 0, S₁.height) ∧ S₁.arc i 1 = (p i, 0, 0))
    (h₂ : ∀ i, S₂.arc i 0 = (p i, 0, S₂.height) ∧ S₂.arc i 1 = (p i, 0, 0)) :
    ∃ S : TangleB n 0, S.HasStraightEnds ∧ IsProduct S₁ S₂ S ∧
      ∀ i, S.arc i 0 = (p i, 0, S.height) ∧ S.arc i 1 = (p i, 0, 0) := by
  obtain ⟨m, k, R, hR, hP⟩ := exists_isProduct_of_hasStraightEnds hw hends hs₁ hs₂
  obtain rfl : m = n := hP.arcs_eq_of_descending h₁ h₂
  obtain rfl : k = 0 := hP.circles_eq_zero_of_descending h₁ h₂
  obtain ⟨σ, hσ⟩ := hP.exists_perm_of_descending h₁ h₂
  refine ⟨R.permArcs σ.symm, fun i => hR (σ.symm i), ?_, fun i => ?_⟩
  · exact (isProduct_congr (IsReparam.refl S₁) (IsReparam.refl S₂) (R.isReparam_permArcs _)).1 hP
  · have e := hσ (σ.symm i)
    rw [Equiv.apply_symm_apply] at e
    exact e

/-- Two tangles of the same width whose arcs descend over the points `p` are fixed-end isotopic
to tangles of the same kind that have a product, with `n` arcs and no closed curve, of the same
kind. -/
theorem exists_isProduct_of_descending (hw : T₁.width = T₂.width)
    (h₁ : ∀ i, T₁.arc i 0 = (p i, 0, T₁.height) ∧ T₁.arc i 1 = (p i, 0, 0))
    (h₂ : ∀ i, T₂.arc i 0 = (p i, 0, T₂.height) ∧ T₂.arc i 1 = (p i, 0, 0)) :
    ∃ S₁ S₂ S : TangleB n 0, T₁.FixedEndIsotopic S₁ ∧ T₂.FixedEndIsotopic S₂ ∧
      IsProduct S₁ S₂ S ∧
      (∀ i, S₁.arc i 0 = (p i, 0, S₁.height) ∧ S₁.arc i 1 = (p i, 0, 0)) ∧
      (∀ i, S₂.arc i 0 = (p i, 0, S₂.height) ∧ S₂.arc i 1 = (p i, 0, 0)) ∧
      ∀ i, S.arc i 0 = (p i, 0, S.height) ∧ S.arc i 1 = (p i, 0, 0) := by
  obtain ⟨S₁, i₁, hs₁, hv₁, e₁⟩ := exists_fixedEndIsotopic_straight_of_descending h₁
  obtain ⟨S₂, i₂, hs₂, hv₂, e₂⟩ := exists_fixedEndIsotopic_straight_of_descending h₂
  obtain ⟨S, -, hS, e⟩ := exists_isProduct_of_straight_descending
    (i₁.width_eq.symm.trans (hw.trans i₂.width_eq))
    (ends_iff_of_descending hs₁ hs₂ hv₁ hv₂ e₁ e₂) hs₁ hs₂ e₁ e₂
  exact ⟨S₁, S₂, S, i₁, i₂, hS, e₁, e₂, e⟩

/-- **The product of classes is associative.**  Let `L₁`, `L₂`, `L₃` be tangles of the same
width whose arcs descend over the points `p`.  Let `B` be a product of representatives of the
classes of `A` and `L₃`, where `A` is a product of representatives of the classes of `L₁` and
`L₂`; and let `D` be a product of representatives of the classes of `L₁` and `C`, where `C` is a
product of representatives of the classes of `L₂` and `L₃`.  Then `B` and `D` are fixed-end
isotopic.  The classes are those of fixed-end isotopy. -/
theorem fixedEndIsotopic_of_isProduct_assoc {L₁ L₂ L₃ : TangleB n 0} (hw₁₂ : L₁.width = L₂.width)
    (hw₂₃ : L₂.width = L₃.width)
    (h₁ : ∀ i, L₁.arc i 0 = (p i, 0, L₁.height) ∧ L₁.arc i 1 = (p i, 0, 0))
    (h₂ : ∀ i, L₂.arc i 0 = (p i, 0, L₂.height) ∧ L₂.arc i 1 = (p i, 0, 0))
    (h₃ : ∀ i, L₃.arc i 0 = (p i, 0, L₃.height) ∧ L₃.arc i 1 = (p i, 0, 0))
    {S₁ S₂ A A' S₃ B : TangleB n 0} (hS₁ : L₁.FixedEndIsotopic S₁) (hS₂ : L₂.FixedEndIsotopic S₂)
    (hA : IsProduct S₁ S₂ A) (hA' : A.FixedEndIsotopic A') (hS₃ : L₃.FixedEndIsotopic S₃)
    (hB : IsProduct A' S₃ B)
    {R₂ R₃ C C' R₁ D : TangleB n 0} (hR₂ : L₂.FixedEndIsotopic R₂) (hR₃ : L₃.FixedEndIsotopic R₃)
    (hC : IsProduct R₂ R₃ C) (hC' : C.FixedEndIsotopic C') (hR₁ : L₁.FixedEndIsotopic R₁)
    (hD : IsProduct R₁ C' D) : B.FixedEndIsotopic D := by
  -- representatives with straight vertical ends, and their products
  obtain ⟨Q₁, i₁, hs₁, hv₁, e₁⟩ := exists_fixedEndIsotopic_straight_of_descending h₁
  obtain ⟨Q₂, i₂, hs₂, hv₂, e₂⟩ := exists_fixedEndIsotopic_straight_of_descending h₂
  obtain ⟨Q₃, i₃, hs₃, hv₃, e₃⟩ := exists_fixedEndIsotopic_straight_of_descending h₃
  have hw₁₂' : Q₁.width = Q₂.width := i₁.width_eq.symm.trans (hw₁₂.trans i₂.width_eq)
  have hw₂₃' : Q₂.width = Q₃.width := i₂.width_eq.symm.trans (hw₂₃.trans i₃.width_eq)
  have hends₂₃ := ends_iff_of_descending hs₂ hs₃ hv₂ hv₃ e₂ e₃
  obtain ⟨P₁₂, hs₁₂, hP₁₂, e₁₂⟩ := exists_isProduct_of_straight_descending hw₁₂'
    (ends_iff_of_descending hs₁ hs₂ hv₁ hv₂ e₁ e₂) hs₁ hs₂ e₁ e₂
  obtain ⟨P₂₃, -, hP₂₃, -⟩ := exists_isProduct_of_straight_descending hw₂₃' hends₂₃ hs₂ hs₃ e₂ e₃
  obtain ⟨P, -, hP, -⟩ := exists_isProduct_of_straight_descending
    (hP₁₂.width_right.trans hw₂₃') (fun x v => (hP₁₂.bottom_iff x v).trans (hends₂₃ x v))
    hs₁₂ hs₃ e₁₂ e₃
  have hP' : IsProduct Q₁ P₂₃ P := (hP₁₂.assoc hP₂₃).1 hP
  -- every product of representatives is fixed-end isotopic to the product of these
  have jA : A.FixedEndIsotopic P₁₂ :=
    hA.fixedEndIsotopic_congr hP₁₂ (hS₁.symm.trans i₁) (hS₂.symm.trans i₂)
  have jB : B.FixedEndIsotopic P :=
    hB.fixedEndIsotopic_congr hP (hA'.symm.trans jA) (hS₃.symm.trans i₃)
  have jC : C.FixedEndIsotopic P₂₃ :=
    hC.fixedEndIsotopic_congr hP₂₃ (hR₂.symm.trans i₂) (hR₃.symm.trans i₃)
  have jD : D.FixedEndIsotopic P :=
    hD.fixedEndIsotopic_congr hP' (hR₁.symm.trans i₁) (hC'.symm.trans jC)
  exact jB.trans jD.symm

/-! ### Vertical strands as a unit -/

section Vertical

variable {U : TangleB n 0}

/-- The velocity of vertical strands that descend at constant speed. -/
theorem deriv_arc_of_vertical (hU : ∀ i t, U.arc i t = (p i, 0, U.height * (1 - t))) (i : Fin n)
    (t : ℝ) : deriv (U.arc i) t = (0, 0, -U.height) := by
  have e : U.arc i = fun s : ℝ => ((p i, 0, U.height) : ℝ × ℝ × ℝ) + s • (0, 0, -U.height) := by
    funext s
    rw [hU]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    ring
  rw [e]
  have hd : HasDerivAt (fun s : ℝ => ((p i, 0, U.height) : ℝ × ℝ × ℝ) + s • (0, 0, -U.height))
      ((1 : ℝ) • ((0, 0, -U.height) : ℝ × ℝ × ℝ)) t :=
    ((hasDerivAt_id t).smul_const _).const_add _
  rw [hd.deriv, one_smul]

/-- Vertical strands that descend at constant speed have straight ends. -/
theorem hasStraightEnds_of_vertical (hU : ∀ i t, U.arc i t = (p i, 0, U.height * (1 - t))) :
    U.HasStraightEnds := by
  intro i
  refine ⟨⟨1, one_pos, fun t _ => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [deriv_arc_of_vertical hU, hU, hU]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    ring
  · rw [deriv_arc_of_vertical hU, hU, hU]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    ring
  · rw [deriv_arc_of_vertical hU, deriv_arc_of_vertical hU]

/-- All velocities of vertical strands are vertical. -/
theorem vertical_of_vertical (hU : ∀ i t, U.arc i t = (p i, 0, U.height * (1 - t))) :
    ∀ q ∈ U.orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0 := by
  rintro q (⟨i, t, -, k, -, rfl⟩ | ⟨j, -⟩)
  · rw [deriv_arc_of_vertical hU]
    simp
  · exact j.elim0

/-- **Vertical strands are a two-sided unit.**  Let the arcs of `L` descend over the points `p`,
and let `U` consist of the vertical strands over these points, in a box of the same width.  Then
`L` is fixed-end isotopic to a tangle `S`, whose arcs descend over `p`, that has a product with
`U` below it and a product with `U` above it; the arcs of both products descend over `p`, and
both are isotopic to `L`. -/
theorem exists_isProduct_vertical_of_descending {L : TangleB n 0} (hw : L.width = U.width)
    (hL : ∀ i, L.arc i 0 = (p i, 0, L.height) ∧ L.arc i 1 = (p i, 0, 0))
    (hU : ∀ i t, U.arc i t = (p i, 0, U.height * (1 - t))) :
    ∃ S T T' : TangleB n 0, L.FixedEndIsotopic S ∧
      (∀ i, S.arc i 0 = (p i, 0, S.height) ∧ S.arc i 1 = (p i, 0, 0)) ∧
      IsProduct S U T ∧ IsProduct U S T' ∧
      (∀ i, T.arc i 0 = (p i, 0, T.height) ∧ T.arc i 1 = (p i, 0, 0)) ∧
      (∀ i, T'.arc i 0 = (p i, 0, T'.height) ∧ T'.arc i 1 = (p i, 0, 0)) ∧
      T.IsotopicB L ∧ T'.IsotopicB L := by
  obtain ⟨S, iS, hs, hv, e⟩ := exists_fixedEndIsotopic_straight_of_descending hL
  have hsU := hasStraightEnds_of_vertical hU
  have hvU : ∀ i, ((deriv (U.arc i) 0).1 = 0 ∧ (deriv (U.arc i) 0).2.1 = 0) ∧
      (deriv (U.arc i) 1).1 = 0 ∧ (deriv (U.arc i) 1).2.1 = 0 := fun i => by
    rw [deriv_arc_of_vertical hU, deriv_arc_of_vertical hU]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have eU : ∀ i, U.arc i 0 = (p i, 0, U.height) ∧ U.arc i 1 = (p i, 0, 0) := fun i => by
    rw [hU, hU]
    simp
  have hwS : S.width = U.width := iS.width_eq.symm.trans hw
  obtain ⟨T, -, hT, eT⟩ := exists_isProduct_of_straight_descending hwS
    (ends_iff_of_descending hs hsU hv hvU e eU) hs hsU e eU
  obtain ⟨T', -, hT', eT'⟩ := exists_isProduct_of_straight_descending hwS.symm
    (ends_iff_of_descending hsU hs hvU hv eU e) hsU hs eU e
  exact ⟨S, T, T', iS, e, hT, hT', eT, eT',
    (hT.isotopic_of_vertical_right (vertical_of_vertical hU)).trans iS.symm.isotopic,
    (hT'.isotopic_of_vertical_left (vertical_of_vertical hU)).trans iS.symm.isotopic⟩

end Vertical

/-! ### An explicit product -/

/-- **Two equal twists compose to the double twist.**  Let `a` be a multiple of a full turn.
The two strands that turn through the angle `2 a` while they descend through the height `2 h`
are a product of the two strands that turn through the angle `a` while they descend through the
height `h` with themselves. -/
theorem isProduct_twoHelix_double (h : ℝ) (hh : 0 < h) (hh2 : 0 < 2 * h) (a : ℝ)
    (ha : Real.sin a = 0) (ha2 : Real.sin (2 * a) = 0) (hcos : Real.cos a = 1) :
    IsProduct (twoHelix h hh a ha) (twoHelix h hh a ha) (twoHelix (2 * h) hh2 (2 * a) ha2) := by
  have z : ∀ {q q' : ℝ × ℝ × ℝ}, q = q' → q.2.2 = q'.2.2 := fun e => congrArg (fun q => q.2.2) e
  have harc : ∀ i, (twoHelix h hh a ha).arc i = helixStrand (1 / 2) (twoHelixRadius i) h a :=
    fun i => rfl
  have h0 : ∀ i, (twoHelix h hh a ha).arc i 0 = (1 / 2 + twoHelixRadius i, 0, h) := fun i => by
    rw [harc, helixStrand_zero]
  have h1 : ∀ i, (twoHelix h hh a ha).arc i 1 = (1 / 2 + twoHelixRadius i, 0, 0) := fun i => by
    rw [harc, helixStrand_one, ha, hcos]
    simp
  -- the strands have the same velocity at both ends
  have hd : ∀ i, deriv ((twoHelix h hh a ha).arc i) 1 = deriv ((twoHelix h hh a ha).arc i) 0 :=
    fun i => by
      rw [harc, deriv_helixStrand, deriv_helixStrand]
      simp [ha, hcos]
  refine ⟨rfl, rfl, two_mul h, fun x v => ?_, ?_⟩
  · rw [mem_orientedCarrier_face_iff _ (Or.inl rfl), mem_orientedCarrier_face_iff _ (Or.inr rfl)]
    constructor
    · rintro ⟨i, t, rfl | rfl, e, k, hk, rfl⟩
      · rw [h0] at e
        exact absurd (z e) hh.ne'
      · rw [h1] at e
        have hx : 1 / 2 + twoHelixRadius i = x := congrArg Prod.fst e
        exact ⟨i, 0, Or.inl rfl, by rw [h0, hx]; rfl, k, hk, by rw [hd]⟩
    · rintro ⟨i, t, rfl | rfl, e, k, hk, rfl⟩
      · rw [h0] at e
        have hx : 1 / 2 + twoHelixRadius i = x := congrArg Prod.fst e
        exact ⟨i, 1, Or.inr rfl, by rw [h1, hx], k, hk, by rw [hd]⟩
      · rw [h1] at e
        exact absurd (z e) hh.ne
  · rw [orientedCarrier_eq_iUnion_arc, orientedCarrier_eq_iUnion_arc, image_iUnion,
      ← iUnion_union_distrib]
    refine iUnion_congr fun i => ?_
    refine curveRays_Icc_of_double (0, 0, h) (fun t => ?_) (fun t => ?_)
    · rw [twoHelix_arc, twoHelix_arc]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, add_zero]
        rw [show 2 * a * t = a * (2 * t) by ring]
      · simp only [Prod.snd_add, Prod.fst_add, add_zero]
        rw [show 2 * a * t = a * (2 * t) by ring]
      · simp only [Prod.snd_add]
        ring
    · rw [twoHelix_arc, twoHelix_arc]
      have hc : Real.cos (a * (2 * t - 1)) = Real.cos (2 * a * t) := by
        rw [show a * (2 * t - 1) = 2 * a * t - a by ring, Real.cos_sub, ha, hcos]
        ring
      have hs : Real.sin (a * (2 * t - 1)) = Real.sin (2 * a * t) := by
        rw [show a * (2 * t - 1) = 2 * a * t - a by ring, Real.sin_sub, ha, hcos]
        ring
      rw [hc, hs]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show 2 * h * (1 - t) = h * (1 - (2 * t - 1))
      ring

end TangleB
