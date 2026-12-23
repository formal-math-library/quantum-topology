/-
The order of the heights of the ends of a stated tangle over one component of the end locus.
-/
import Canon.Skein.BoundaryTangle
import Mathlib.Topology.Order.IntermediateValue

/-!
# The height order of the ends of a stated tangle

Two ends of a stated tangle over one connected component of the end locus never reach the same
height during an isotopy, so the property that the ends with one label lie below the ends with
another label over the same component is an invariant of the isotopy class.

## Main statements

* `Skein.StatedTangle.forall_snd_lt_of_isotopicB`: the invariance under one isotopy.
* `Skein.StatedTangle.forall_snd_lt_of_class_eq`: the invariance on the isotopy class.
* `Skein.StatedTangle.nonempty_ends_of_class_eq`: so is the set of labels that occur.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- **Ends over one component keep their order of heights.**  At one time of an isotopy let every
end labelled `l` be below every end labelled `l'` over the same component of the end locus.  Then
this holds at every time. -/
theorem forall_snd_lt_of_family {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → L}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u)) {l l' : L} (hll : l ≠ l')
    {u₀ u₁ : ℝ} (h₀ : u₀ ∈ Icc (0 : ℝ) 1) (h₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (h : ∀ p ∈ bandEnds (a u₀) σ l, ∀ q ∈ bandEnds (a u₀) σ l',
      connectedComponentIn X p.1 = connectedComponentIn X q.1 → p.2 < q.2) :
    ∀ p ∈ bandEnds (a u₁) σ l, ∀ q ∈ bandEnds (a u₁) σ l',
      connectedComponentIn X p.1 = connectedComponentIn X q.1 → p.2 < q.2 := by
  -- an end is given by a rectangle and one of its two sides
  have hends : ∀ (u : ℝ) (k : L) (p : S × ℝ), p ∈ bandEnds (a u) σ k ↔
      ∃ (j : Fin m) (b : Bool), σ j b = k ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
        a u j (bif b then 1 else 0, s) = p := by
    intro u k p
    constructor
    · rintro ⟨j, s, hs, ⟨hk, hp⟩ | ⟨hk, hp⟩⟩
      exacts [⟨j, false, hk, s, hs, hp⟩, ⟨j, true, hk, s, hs, hp⟩]
    · rintro ⟨j, b, hk, s, hs, hp⟩
      cases b
      exacts [⟨j, s, hs, Or.inl ⟨hk, hp⟩⟩, ⟨j, s, hs, Or.inr ⟨hk, hp⟩⟩]
  intro p hp q hq hpq
  obtain ⟨j, b, hjb, s, hs, rfl⟩ := (hends u₁ l p).1 hp
  obtain ⟨k, b', hkb, s', hs', rfl⟩ := (hends u₁ l' q).1 hq
  set t : ℝ := bif b then 1 else 0 with ht
  set t' : ℝ := bif b' then 1 else 0 with ht'
  have htmem : t ∈ ({0, 1} : Set ℝ) := by cases b <;> simp [ht]
  have htmem' : t' ∈ ({0, 1} : Set ℝ) := by cases b' <;> simp [ht']
  have hrect : ∀ {x y : ℝ}, x ∈ ({0, 1} : Set ℝ) → y ∈ Icc (-1 : ℝ) 1 → (x, y) ∈ bandRect := by
    rintro x y (rfl | rfl) hy <;> exact ⟨⟨by norm_num, by norm_num⟩, hy⟩
  have hcont : ∀ (i : Fin m) (x y : ℝ), x ∈ ({0, 1} : Set ℝ) → y ∈ Icc (-1 : ℝ) 1 →
      ContinuousOn (fun u => a u i (x, y)) (Icc 0 1) := fun i x y hx hy =>
    (hsm.2 i).continuousOn.comp (f := fun u : ℝ => (u, (x, y))) (by fun_prop)
      fun u _ => ⟨mem_univ _, hrect hx hy⟩
  -- the component of an end does not depend on the time
  have hcomp : ∀ (i : Fin m) (x y : ℝ), x ∈ ({0, 1} : Set ℝ) → y ∈ Icc (-1 : ℝ) 1 →
      ∀ u ∈ Icc (0 : ℝ) 1, connectedComponentIn X (a u i (x, y)).1 =
        connectedComponentIn X (a u₁ i (x, y)).1 := by
    intro i x y hx hy u hu
    have hpre : IsPreconnected ((fun u => (a u i (x, y)).1) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (continuous_fst.comp_continuousOn (hcont i x y hx hy))
    have hsub : (fun u => (a u i (x, y)).1) '' Icc 0 1 ⊆ X := by
      rintro _ ⟨v, hv, rfl⟩
      exact ((hpar v hv).2.1 i x hx y hy).1
    exact (connectedComponentIn_eq
      (hpre.subset_connectedComponentIn (mem_image_of_mem _ h₁) hsub
        (mem_image_of_mem _ hu))).symm
  -- the difference of the two heights is never zero
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, (a u k (t', s')).2 - (a u j (t, s)).2 ≠ 0 := by
    intro u hu he
    obtain ⟨⟨-, -, -, hinj, hbdy, -⟩, -, -, hdist⟩ := hpar u hu
    have e := hdist _ (Or.inr (mem_iUnion.2 ⟨j, _, hrect htmem hs, rfl⟩)) _
      (Or.inr (mem_iUnion.2 ⟨k, _, hrect htmem' hs', rfl⟩))
      ((hbdy j _ (hrect htmem hs)).2 htmem)
      ((hbdy k _ (hrect htmem' hs')).2 htmem')
      (by rw [hcomp j t s htmem hs u hu, hcomp k t' s' htmem' hs' u hu, hpq])
      (sub_eq_zero.1 he).symm
    obtain ⟨rfl, e2⟩ := hinj j k _ (hrect htmem hs) _ (hrect htmem' hs') e
    have e3 : t = t' := congrArg Prod.fst e2
    have e4 : b = b' := by
      rw [ht, ht'] at e3
      cases b <;> cases b' <;> simp at e3 ⊢
    exact hll (hjb.symm.trans (e4 ▸ hkb))
  have h0pos : 0 < (a u₀ k (t', s')).2 - (a u₀ j (t, s)).2 := by
    refine sub_pos.2 (h _ ((hends u₀ l _).2 ⟨j, b, hjb, s, hs, rfl⟩) _
      ((hends u₀ l' _).2 ⟨k, b', hkb, s', hs', rfl⟩) ?_)
    rw [hcomp j t s htmem hs u₀ h₀, hcomp k t' s' htmem' hs' u₀ h₀, hpq]
  have hf : ContinuousOn (fun u => (a u k (t', s')).2 - (a u j (t, s)).2) (Icc 0 1) :=
    (continuous_snd.comp_continuousOn (hcont k t' s' htmem' hs')).sub
      (continuous_snd.comp_continuousOn (hcont j t s htmem hs))
  by_contra hlt
  obtain ⟨u, hu, hu0⟩ := isPreconnected_Icc.intermediate_value h₁ h₀ hf
    ⟨sub_nonpos.2 (not_lt.1 hlt), h0pos.le⟩
  exact hne u hu hu0

/-- An isotopy keeps the ends labelled `l` below the ends labelled `l'` over the same component
of the end locus, in either direction. -/
theorem StatedTangle.forall_snd_lt_of_isotopicB {T T' : StatedTangle I X L}
    (hT : T.IsotopicB T') {l l' : L} (hll : l ≠ l') :
    (∀ p ∈ T.1.2 l, ∀ q ∈ T.1.2 l',
        connectedComponentIn X p.1 = connectedComponentIn X q.1 → p.2 < q.2) ↔
      ∀ p ∈ T'.1.2 l, ∀ q ∈ T'.1.2 l',
        connectedComponentIn X p.1 = connectedComponentIn X q.1 → p.2 < q.2 := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, e, e'⟩ := hT
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [congrArg Prod.snd e, congrArg Prod.snd e']
  exact ⟨forall_snd_lt_of_family hsm hpar hll h0 h1, forall_snd_lt_of_family hsm hpar hll h1 h0⟩

/-- **The height order over one component is an invariant of the isotopy class.** -/
theorem StatedTangle.forall_snd_lt_of_class_eq {T T' : StatedTangle I X L}
    (hT : (Quot.mk _ T : StatedTangle.Class I X L) = Quot.mk _ T') {l l' : L} (hll : l ≠ l')
    (h : ∀ p ∈ T.1.2 l, ∀ q ∈ T.1.2 l',
      connectedComponentIn X p.1 = connectedComponentIn X q.1 → p.2 < q.2) :
    ∀ p ∈ T'.1.2 l, ∀ q ∈ T'.1.2 l',
      connectedComponentIn X p.1 = connectedComponentIn X q.1 → p.2 < q.2 := by
  suffices H : ∀ A B : StatedTangle I X L, Relation.EqvGen StatedTangle.IsotopicB A B →
      ((∀ p ∈ A.1.2 l, ∀ q ∈ A.1.2 l',
          connectedComponentIn X p.1 = connectedComponentIn X q.1 → p.2 < q.2) ↔
        ∀ p ∈ B.1.2 l, ∀ q ∈ B.1.2 l',
          connectedComponentIn X p.1 = connectedComponentIn X q.1 → p.2 < q.2) from
    (H _ _ (Quot.eqvGen_exact hT)).1 h
  intro A B hAB
  induction hAB with
  | rel A B h => exact StatedTangle.forall_snd_lt_of_isotopicB h hll
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The labels that occur are an invariant of the isotopy class.** -/
theorem StatedTangle.nonempty_ends_of_class_eq {T T' : StatedTangle I X L}
    (hT : (Quot.mk _ T : StatedTangle.Class I X L) = Quot.mk _ T') {l : L}
    (h : (T.1.2 l).Nonempty) : (T'.1.2 l).Nonempty := by
  suffices H : ∀ A B : StatedTangle I X L, Relation.EqvGen StatedTangle.IsotopicB A B →
      ((A.1.2 l).Nonempty ↔ (B.1.2 l).Nonempty) from (H _ _ (Quot.eqvGen_exact hT)).1 h
  intro A B hAB
  induction hAB with
  | rel A B h =>
    obtain ⟨n, m, c, a, σ, -, -, e, e'⟩ := h
    rw [congrArg Prod.snd e, congrArg Prod.snd e']
    constructor
    all_goals
      rintro ⟨_, j, s, hs, ⟨hl, -⟩ | ⟨hl, -⟩⟩
      · exact ⟨_, j, s, hs, Or.inl ⟨hl, rfl⟩⟩
      · exact ⟨_, j, s, hs, Or.inr ⟨hl, rfl⟩⟩
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- An end of a stated tangle is part of its bands. -/
theorem StatedTangle.ends_subset_bands (T : StatedTangle I X L) (l : L) : T.1.2 l ⊆ T.1.1 := by
  obtain ⟨n, m, c, a, σ, -, hB, he⟩ := T.2
  rw [hB, he]
  rintro _ ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨⟨le_rfl, zero_le_one⟩, hs⟩, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨⟨zero_le_one, le_rfl⟩, hs⟩, rfl⟩)

end Skein
