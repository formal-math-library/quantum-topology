/-
The height order of the ends of a boundary tangle over a connected end locus.
-/
import Canon.Skein.TangleMonoid
import Canon.Skein.TangleRelations
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.MarkedHalfPlane

/-!
# Which labels lie on top

When the end locus `X` of stated boundary tangles is connected, all the end points of a tangle
have pairwise distinct heights, and an isotopy cannot exchange the heights of two ends.  So the
property that some end labelled `l` lies above all the ends labelled `l'` is invariant under
isotopy.  It depends only on the ends of a tangle, and the three tangles of a skein triple have
the same ends; hence, when `A + A⁻¹ = 1`, its indicator function induces a linear form on the
skein module of tangles.  This form tells the two stacks of a tangle with ends labelled `l` and a
tangle with ends labelled `l'` apart: the stacking product is not commutative.

## Main definitions and statements

* `Skein.StatedTangle.HasEndAbove l l' T`: some end of `T` labelled `l` lies above all the ends
  of `T` labelled `l'`.
* `Skein.StatedTangle.IsotopicB.hasEndAbove_iff`: invariance under isotopy.
* `Skein.TangleSkein.endAboveFunctional`: the linear form on the skein module of tangles.
* `Skein.StatedTangle.hasEndAbove_stack`, `Skein.StatedTangle.not_hasEndAbove_stack`: the two
  stacks.
* `Skein.isPreconnected_boundary_halfPlane`: the boundary line of the half-plane is connected.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- A stated boundary tangle without points is the empty tangle. -/
theorem StatedTangle.eq_empty_of_fst_eq_empty {T : StatedTangle I X L} (h : T.1.1 = ∅) :
    T = StatedTangle.empty I X L := by
  refine Subtype.ext (Prod.ext h (funext fun l => ?_))
  have hT := T.iUnion_ends_eq_inter_boundary
  rw [h, empty_inter] at hT
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  have : p ∈ {p | ∃ l, p ∈ T.1.2 l} := ⟨l, hp⟩
  rw [hT] at this
  exact this

/-- A tangle with one arc both of whose ends are labelled `ε` has no end with another label. -/
theorem arcTangle_snd_eq_empty {a : ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) {ε l : L}
    (hl : ε ≠ l) : (arcTangle h ε ε).1.2 l = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  change p ∈ bandEnds (fun _ : Fin 1 => a) (fun _ b => bif b then ε else ε) l at hp
  obtain ⟨s, -, ⟨e, -⟩ | ⟨e, -⟩⟩ := (mem_bandEnds_fin_one _ _ _ p).1 hp
  · exact hl e
  · exact hl e

/-- A tangle with one arc both of whose ends are labelled `ε` has an end labelled `ε`. -/
theorem arcTangle_snd_nonempty {a : ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) (ε : L) :
    ((arcTangle h ε ε).1.2 ε).Nonempty := by
  refine ⟨a (0, 0), ?_⟩
  change a (0, 0) ∈ bandEnds (fun _ : Fin 1 => a) (fun _ b => bif b then ε else ε) ε
  exact (mem_bandEnds_fin_one _ _ _ _).2 ⟨0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- The stated boundary tangle `T` *has an end labelled `l` above the ends labelled `l'`*: some
end point labelled `l` is higher than every end point labelled `l'`. -/
def StatedTangle.HasEndAbove (l l' : L) (T : StatedTangle I X L) : Prop :=
  ∃ p ∈ T.1.2 l, ∀ p' ∈ T.1.2 l', p'.2 < p.2

/-- Tangles with the same ends have an end labelled `l` above the ends labelled `l'` together. -/
theorem StatedTangle.hasEndAbove_congr {l l' : L} {T T' : StatedTangle I X L}
    (h : T.1.2 = T'.1.2) : T.HasEndAbove l l' ↔ T'.HasEndAbove l l' := by
  unfold StatedTangle.HasEndAbove
  rw [h]

/-- **The height order of ends is invariant under isotopy.**  When the end locus is connected,
two end points with different labels never have the same height during an isotopy, so an end
labelled `l` that lies above all ends labelled `l'` stays above them. -/
theorem StatedTangle.IsotopicB.hasEndAbove_iff (hX : IsPreconnected X) {l l' : L} (hl : l ≠ l')
    {T T' : StatedTangle I X L} (h : T.IsotopicB T') :
    T.HasEndAbove l l' ↔ T'.HasEndAbove l l' := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have hcont : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      ContinuousOn (fun u : ℝ => (a u e.1 (endParam e.2, s)).2) (Icc 0 1) := by
    intro e s hs
    refine continuous_snd.comp_continuousOn ?_
    exact (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, s)))
      (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 hs⟩
  have key : ∀ e e' : Fin m × Bool, σ e.1 e.2 = l → σ e'.1 e'.2 = l' →
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
      ((a 0 e'.1 (endParam e'.2, s')).2 < (a 0 e.1 (endParam e.2, s)).2 ↔
        (a 1 e'.1 (endParam e'.2, s')).2 < (a 1 e.1 (endParam e.2, s)).2) := by
    intro e e' he he' s hs s' hs'
    have hne : ∀ u ∈ Icc (0 : ℝ) 1,
        (a u e.1 (endParam e.2, s)).2 - (a u e'.1 (endParam e'.2, s')).2 ≠ 0 := by
      intro u hu h0
      have hp := hpar u hu
      have hr := endParam_mem_bandRect e.2 hs
      have hr' := endParam_mem_bandRect e'.2 hs'
      have hmem : a u e.1 (endParam e.2, s) ∈ bandSystemSet (c u) (a u) :=
        Or.inr (mem_iUnion.2 ⟨e.1, _, hr, rfl⟩)
      have hmem' : a u e'.1 (endParam e'.2, s') ∈ bandSystemSet (c u) (a u) :=
        Or.inr (mem_iUnion.2 ⟨e'.1, _, hr', rfl⟩)
      have hb := (hp.1.2.2.2.2.1 e.1 _ hr).2 (endParam_mem e.2)
      have hb' := (hp.1.2.2.2.2.1 e'.1 _ hr').2 (endParam_mem e'.2)
      have hx : (a u e.1 (endParam e.2, s)).1 ∈ X := (hp.2.1 e.1 _ (endParam_mem e.2) s hs).1
      have hx' : (a u e'.1 (endParam e'.2, s')).1 ∈ X :=
        (hp.2.1 e'.1 _ (endParam_mem e'.2) s' hs').1
      have heq := hp.2.2.2 _ hmem _ hmem' hb hb'
        (by rw [hX.connectedComponentIn hx, hX.connectedComponentIn hx']) (sub_eq_zero.1 h0)
      obtain ⟨hj, hq⟩ := hp.1.2.2.2.1 e.1 e'.1 _ hr _ hr' heq
      have hee : e = e' := Prod.ext hj (endParam_injective (congrArg Prod.fst hq))
      exact hl (by rw [← he, ← he', hee])
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hc := (hcont e s hs).sub (hcont e' s' hs')
    rw [← sub_pos, ← sub_pos (b := (a 1 e'.1 (endParam e'.2, s')).2)]
    exact ⟨pos_of_continuousOn_of_ne_zero hc hne h0 h1,
      pos_of_continuousOn_of_ne_zero hc hne h1 h0⟩
  have tr : ∀ (u : ℝ) (U : StatedTangle I X L), U.1.2 = bandEnds (a u) σ →
      (U.HasEndAbove l l' ↔ ∃ e : Fin m × Bool, σ e.1 e.2 = l ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
        ∀ e' : Fin m × Bool, σ e'.1 e'.2 = l' → ∀ s' ∈ Icc (-1 : ℝ) 1,
          (a u e'.1 (endParam e'.2, s')).2 < (a u e.1 (endParam e.2, s)).2) := by
    intro u U hU
    unfold StatedTangle.HasEndAbove
    rw [hU]
    constructor
    · rintro ⟨p, hp, hall⟩
      obtain ⟨e, he, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
      exact ⟨e, he, s, hs, fun e' he' s' hs' =>
        hall _ (mem_bandEnds_iff.2 ⟨e', he', s', hs', rfl⟩)⟩
    · rintro ⟨e, he, s, hs, hall⟩
      refine ⟨_, mem_bandEnds_iff.2 ⟨e, he, s, hs, rfl⟩, fun p' hp' => ?_⟩
      obtain ⟨e', he', s', hs', rfl⟩ := mem_bandEnds_iff.1 hp'
      exact hall e' he' s' hs'
  rw [tr 0 T (congrArg Prod.snd hT), tr 1 T' (congrArg Prod.snd hT')]
  constructor
  · rintro ⟨e, he, s, hs, hall⟩
    exact ⟨e, he, s, hs, fun e' he' s' hs' =>
      (key e e' he he' s hs s' hs').1 (hall e' he' s' hs')⟩
  · rintro ⟨e, he, s, hs, hall⟩
    exact ⟨e, he, s, hs, fun e' he' s' hs' =>
      (key e e' he he' s hs s' hs').2 (hall e' he' s' hs')⟩

/-- In the stack of a tangle with an end labelled `l` and no end labelled `l'` above a tangle
without ends labelled `l`, an end labelled `l` lies above the ends labelled `l'`. -/
theorem StatedTangle.hasEndAbove_stack {l l' : L} {T₁ T₂ : StatedTangle I X L}
    (h₁ : (T₁.1.2 l).Nonempty) (h₁' : T₁.1.2 l' = ∅) :
    (T₁.stack T₂).HasEndAbove l l' := by
  obtain ⟨p, hp⟩ := h₁
  refine ⟨Prod.map id Height.up p, Or.inl (mem_image_of_mem _ hp), ?_⟩
  rintro p' (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · rw [h₁'] at hq
    exact absurd hq (notMem_empty q)
  · exact (Height.down_neg q.2).trans (Height.up_pos p.2)

/-- In the stack of a tangle without ends labelled `l` above a tangle without ends labelled
`l'`, when the upper tangle has an end labelled `l'`, no end labelled `l` lies above the ends
labelled `l'`. -/
theorem StatedTangle.not_hasEndAbove_stack {l l' : L} {T₁ T₂ : StatedTangle I X L}
    (h₂ : T₂.1.2 l = ∅) (h₂' : (T₂.1.2 l').Nonempty) :
    ¬(T₂.stack T₁).HasEndAbove l l' := by
  obtain ⟨q', hq'⟩ := h₂'
  rintro ⟨p, hp, hall⟩
  have hlt := hall (Prod.map id Height.up q') (Or.inl (mem_image_of_mem _ hq'))
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [h₂] at hq
    exact absurd hq (notMem_empty q)
  · exact absurd ((Height.down_neg q.2).trans (Height.up_pos q'.2)) (not_lt.2 hlt.le)

section Weight

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **A weight that depends only on the ends respects the skein relations at `A + A⁻¹ = 1`.**
The three tangles of a skein triple have the same ends, and so do a tangle and its union with a
trivial loop; hence the weighted sum of every skein relator of tangles vanishes. -/
theorem StatedTangle.linearCombination_of_ends (o : Manifold.Orientation I S) {R : Type*}
    [CommRing R] {A : Rˣ} (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (w : StatedTangle.Class I X L → R)
    (hw : ∀ T T' : StatedTangle I X L, T.1.2 = T'.1.2 → w (Quot.mk _ T) = w (Quot.mk _ T'))
    {ρ : StatedTangle.Class I X L →₀ R} (hρ : ρ ∈ tangleSkeinRelators o X L R A) :
    Finsupp.linearCombination R w ρ = 0 := by
  have hu : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  rcases hρ with ⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩
  · have ⟨_, _, _, _, _, _, _, _, h0, hi⟩ := h
    refine (RelatorFunctional.linearCombination_triple _ (Quot.mk _ Tp) (Quot.mk _ T0)
      (Quot.mk _ Ti) _ _).trans ?_
    rw [← hw Tp T0 h0, ← hw Tp Ti hi]
    linear_combination (-w (Quot.mk _ Tp)) * hA
  · have ⟨_, _, _, _, hs⟩ := h
    refine (linearCombination_single_add_smul _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    rw [hw T' T hs]
    linear_combination w (Quot.mk _ T) * (((A : R) + ((A⁻¹ : Rˣ) : R) + 1) * hA - 2 * hu)

open Classical in
/-- The indicator function, on isotopy classes of stated boundary tangles with a connected end
locus, of the tangles with an end labelled `l` above the ends labelled `l'`. -/
def StatedTangle.endAboveWeight (hX : IsPreconnected X) {l l' : L} (hl : l ≠ l') (R : Type*)
    [CommRing R] : StatedTangle.Class I X L → R :=
  Quot.lift (fun T => if T.HasEndAbove l l' then 1 else 0) fun _ _ h => by
    simp only [h.hasEndAbove_iff hX hl]

open Classical in
/-- The linear form on the skein module of tangles with a connected end locus, for
`A + A⁻¹ = 1`, that sends the class of a tangle to `1` if some end labelled `l` lies above all
ends labelled `l'`, and to `0` otherwise. -/
def TangleSkein.endAboveFunctional (o : Manifold.Orientation I S) (hX : IsPreconnected X)
    {l l' : L} (hl : l ≠ l') {R : Type*} [CommRing R] {A : Rˣ}
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) : TangleSkein o X L R A →ₗ[R] R :=
  RelatorFunctional.lift (tangleSkeinRelators o X L R A) (StatedTangle.endAboveWeight hX hl R)
    fun _ hρ => StatedTangle.linearCombination_of_ends o hA _
      (fun _ _ h => if_congr (StatedTangle.hasEndAbove_congr h) rfl rfl) hρ

open Classical in
/-- The value of the linear form `Skein.TangleSkein.endAboveFunctional` on the class of a
tangle. -/
theorem TangleSkein.endAboveFunctional_mk (o : Manifold.Orientation I S) (hX : IsPreconnected X)
    {l l' : L} (hl : l ≠ l') {R : Type*} [CommRing R] {A : Rˣ}
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (T : StatedTangle I X L) :
    TangleSkein.endAboveFunctional o hX hl hA (TangleSkein.mk o X L R A T) =
      if T.HasEndAbove l l' then 1 else 0 := by
  refine (RelatorFunctional.lift_mk_single _ (Quot.mk _ T) 1).trans ?_
  rw [one_mul]
  rfl

end Weight

/-- The boundary line of the closed half-plane is connected. -/
theorem isPreconnected_boundary_halfPlane :
    IsPreconnected ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  have hc : Continuous fun t : ℝ => HalfPlaneBand.pt 0 t :=
    (𝓡∂ 2).continuous_symm.comp (by fun_prop)
  have he : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = range fun t : ℝ => HalfPlaneBand.pt 0 t := by
    ext x
    rw [Manifold.mem_boundary_euclideanHalfSpace_iff]
    constructor
    · intro hx
      refine ⟨x.val 1, ?_⟩
      apply EuclideanHalfSpace.ext
      rw [HalfPlaneBand.pt_val]
      ext i
      fin_cases i
      · simpa using hx.symm
      · simp
    · rintro ⟨t, rfl⟩
      rw [HalfPlaneBand.pt_val_zero, max_self]
  rw [he]
  exact isPreconnected_range hc

end Skein
