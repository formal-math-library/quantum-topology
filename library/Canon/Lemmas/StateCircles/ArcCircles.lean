import Canon.Lemmas.StateCircles.TwoCycles
import Canon.Lemmas.Surface.ArcChainCircle

/-!
# Arcs that join points in pairs make up circles

Finitely many points are joined in pairs by arcs in two ways, `α` and `τ`, and the arcs have no
other points in common.  The union of the arcs is then a disjoint union of circles, one for each
class of the points under `α` and `τ`.  This is how the arcs of a link diagram and the arcs that
smooth its crossings make up the circles of a state.

* `StateCircles.IsArcSystem`: points joined in pairs by arcs in two ways;
* `StateCircles.IsArcSystem.exists_circles`: the circles;
* `StateCircles.nonempty_homeomorph_iUnion_range`: disjoint copies of a compact space in a
  Hausdorff space, as one homeomorphism.
-/

open Set Function Equiv

noncomputable section

namespace StateCircles

variable {V X : Type*} [TopologicalSpace X]

/-- Finitely many disjoint copies of the compact space `K` in a Hausdorff space are together
homeomorphic to a product with a finite set. -/
theorem nonempty_homeomorph_iUnion_range [T2Space X] {ι K : Type*} [Finite ι] [TopologicalSpace K]
    [CompactSpace K] {γ : ι → K → X} (hγ : ∀ i, Continuous (γ i))
    (hinj : Injective fun p : ι × K => γ p.1 p.2) {N : ℕ} (hN : Nat.card ι = N) :
    Nonempty (Fin N × K ≃ₜ ↥(⋃ i, range (γ i))) := by
  let e : Fin N ≃ ι := (finCongr hN.symm).trans (Finite.equivFin ι).symm
  let F : Fin N × K → X := fun p => γ (e p.1) p.2
  have hF : Continuous F := by
    refine continuous_prod_of_discrete_left.2 fun i => hγ (e i)
  have hFi : Injective F := fun p q h => by
    have h' := @hinj (e p.1, p.2) (e q.1, q.2) h
    exact Prod.ext (e.injective (congrArg Prod.fst h')) (congrArg (fun z => z.2) h')
  have hr : range F = ⋃ i, range (γ i) := by
    ext x
    simp only [mem_range, mem_iUnion, F, Prod.exists]
    exact ⟨fun ⟨i, z, h⟩ => ⟨e i, z, h⟩, fun ⟨i, z, h⟩ => ⟨e.symm i, z, by simpa using h⟩⟩
  exact ⟨((hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)⟩

/-- The points `e v` are joined in pairs in two ways: the arc `A v` runs from `e v` to `e (α v)`
and the arc `B v` from `e v` to `e (τ v)`, and arcs that belong to different pairs meet in end
points only. -/
structure IsArcSystem (α τ : Perm V) (e : V → X) (A B : V → C(unitInterval, X)) : Prop where
  injective : Injective e
  injective_left : ∀ v, Injective (A v)
  injective_right : ∀ v, Injective (B v)
  left_zero : ∀ v, A v 0 = e v
  left_one : ∀ v, A v 1 = e (α v)
  right_zero : ∀ v, B v 0 = e v
  right_one : ∀ v, B v 1 = e (τ v)
  range_left : ∀ v, range (A (α v)) = range (A v)
  range_right : ∀ v, range (B (τ v)) = range (B v)
  left_left : ∀ v w s t, A v s = A w t → w = v ∨ w = α v
  right_right : ∀ v w s t, B v s = B w t → w = v ∨ w = τ v
  left_right : ∀ v w s t, A v s = B w t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)

variable {α τ : Perm V} {e : V → X} {A B : V → C(unitInterval, X)}

/-- Equal end points of the two kinds of arcs belong to one class. -/
theorem IsArcSystem.rel_of_left_right (h : IsArcSystem α τ e A B) {v w : V} {s t : unitInterval}
    (hst : A v s = B w t) : circleSetoid α τ v w := by
  have hv := circleSetoid_apply_left α τ v
  have hw := circleSetoid_apply_right α τ w
  obtain ⟨rfl | rfl, rfl | rfl⟩ := h.left_right v w s t hst
  · rw [h.left_zero, h.right_zero] at hst
    exact h.injective hst ▸ Setoid.refl' _ _
  · rw [h.left_zero, h.right_one] at hst
    exact h.injective hst ▸ Setoid.symm' _ hw
  · rw [h.left_one, h.right_zero] at hst
    exact Setoid.trans' _ hv (h.injective hst ▸ Setoid.refl' _ _)
  · rw [h.left_one, h.right_one] at hst
    exact Setoid.trans' _ hv (h.injective hst ▸ Setoid.symm' _ hw)

/-- The `i`-th arc of the walk from `v` that follows `A` and `B` in turn. -/
private def walkArc (α τ : Perm V) (A B : V → C(unitInterval, X)) (v : V) (i : ℕ) :
    C(unitInterval, X) :=
  if i % 2 = 0 then A ((τ * α)^[i / 2] v) else B (α ((τ * α)^[i / 2] v))

private theorem walkArc_even (v : V) (a : ℕ) :
    walkArc α τ A B v (2 * a) = A ((τ * α)^[a] v) := by
  rw [walkArc, if_pos (by omega), Nat.mul_div_cancel_left _ two_pos]

private theorem walkArc_odd (v : V) (a : ℕ) :
    walkArc α τ A B v (2 * a + 1) = B (α ((τ * α)^[a] v)) := by
  rw [walkArc, if_neg (by omega), show (2 * a + 1) / 2 = a by omega]

/-- The walk of `τ α` from `v` never meets the walk in the other direction. -/
private theorem iterate_ne (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hτ : ∀ x, τ (τ x) = x)
    (hτf : ∀ x, τ x ≠ x) (v : V) (a b : ℕ) : (τ * α)^[a] v ≠ α ((τ * α)^[b] v) := by
  intro h
  refine not_sameCycle_alpha hα hαf hτ hτf ((τ * α)^[b] v) ?_
  rw [← h, Perm.iterate_eq_pow, Perm.iterate_eq_pow]
  exact Perm.sameCycle_pow_left.2 (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))

/-- The arcs along the walk from `v`, up to its return, form a closed chain. -/
private theorem IsArcSystem.isClosedChain [Finite V] (h : IsArcSystem α τ e A B)
    (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hτ : ∀ x, τ (τ x) = x) (hτf : ∀ x, τ x ≠ x)
    (v : V) : Surface.IsClosedChain
      (List.ofFn fun i : Fin (2 * minimalPeriod (τ * α) v) => walkArc α τ A B v i) := by
  set m := minimalPeriod (τ * α) v with hm
  have hm0 : 0 < m := minimalPeriod_pos_of_mem_periodicPts
    ((τ * α).injective.mem_periodicPts v)
  have hne := iterate_ne hα hαf hτ hτf v
  have hper : (τ * α)^[m] v = v := iterate_minimalPeriod
  have hinj : ∀ a b, a < m → b < m → (τ * α)^[a] v = (τ * α)^[b] v → a = b := fun a b ha hb hab =>
    iterate_injOn_Iio_minimalPeriod ha hb hab
  have hstep : ∀ a, τ (α ((τ * α)^[a] v)) = (τ * α)^[a + 1] v := fun a =>
    (iterate_succ_apply' (τ * α) a v).symm
  refine Surface.isClosedChain_iff.2 ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [List.getElem_ofFn]
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' i
    · exact walkArc_even (α := α) (τ := τ) (A := A) (B := B) v a ▸ h.injective_left _
    · exact walkArc_odd (α := α) (τ := τ) (A := A) (B := B) v a ▸ h.injective_right _
  · intro i hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [walkArc_even, walkArc_odd, h.left_one, h.right_zero]
    · change walkArc α τ A B v (2 * a + 1) 1 = walkArc α τ A B v (2 * (a + 1)) 0
      rw [walkArc_even, walkArc_odd, h.right_one, h.left_zero, hstep]
  · rw [List.getElem_ofFn, List.getElem_ofFn]
    simp only [List.length_ofFn]
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, walkArc_odd, h.right_one, hstep,
      Nat.sub_add_cancel hm0, hper, show (0 : ℕ) = 2 * 0 by rfl, walkArc_even, h.left_zero]
    rfl
  · intro i j hij hj s t hst
    rw [List.getElem_ofFn, List.getElem_ofFn] at hst
    simp only [List.length_ofFn] at hj ⊢
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' i <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [walkArc_even, walkArc_even] at hst
      rcases h.left_left _ _ _ _ hst with e | e
      · have := hinj b a (by omega) (by omega) e
        omega
      · exact absurd e (hne _ _)
    · rw [walkArc_even, walkArc_odd] at hst
      obtain ⟨rfl | rfl, rfl | rfl⟩ := h.left_right _ _ _ _ hst
      · rw [h.left_zero, h.right_zero] at hst
        exact absurd (h.injective hst) (hne _ _)
      · rw [h.left_zero, h.right_one, hstep] at hst
        have e := h.injective hst
        rcases Nat.lt_or_ge (b + 1) m with hb | hb
        · have := hinj a (b + 1) (by omega) hb e
          omega
        · have hb' : b + 1 = m := by omega
          rw [hb'] at e
          have := hinj a 0 (by omega) hm0 (e.trans hper)
          exact Or.inr ⟨rfl, rfl, by omega, by omega⟩
      · rw [h.left_one, h.right_zero] at hst
        have := hinj a b (by omega) (by omega) (α.injective (h.injective hst))
        exact Or.inl ⟨rfl, rfl, by omega⟩
      · rw [h.left_one, h.right_one, hstep] at hst
        exact absurd (h.injective hst).symm (hne _ _)
    · rw [walkArc_odd, walkArc_even] at hst
      obtain ⟨rfl | rfl, rfl | rfl⟩ := h.left_right _ _ _ _ hst.symm
      · rw [h.left_zero, h.right_zero] at hst
        exact absurd (h.injective hst).symm (hne _ _)
      · rw [h.left_zero, h.right_one, hstep] at hst
        have := hinj (a + 1) b (by omega) (by omega) (h.injective hst)
        exact Or.inl ⟨rfl, rfl, by omega⟩
      · rw [h.left_one, h.right_zero] at hst
        have := hinj a b (by omega) (by omega) (α.injective (h.injective hst))
        omega
      · rw [h.left_one, h.right_one, hstep] at hst
        exact absurd (h.injective hst) (hne _ _)
    · rw [walkArc_odd, walkArc_odd] at hst
      rcases h.right_right _ _ _ _ hst with e | e
      · have := hinj b a (by omega) (by omega) (α.injective e)
        omega
      · rw [hstep] at e
        exact absurd e.symm (hne _ _)

/-- The arcs of the chain from `v` cover the arcs at all points of its class. -/
private theorem IsArcSystem.iUnion_range_walkArc [Finite V] (h : IsArcSystem α τ e A B)
    (hα : ∀ x, α (α x) = x) (hτ : ∀ x, τ (τ x) = x) (v : V) :
    ⋃ c ∈ List.ofFn fun i : Fin (2 * minimalPeriod (τ * α) v) => walkArc α τ A B v i, range c =
      ⋃ w ∈ {w | circleSetoid α τ v w}, (range (A w) ∪ range (B w)) := by
  set m := minimalPeriod (τ * α) v with hm
  have hm0 : 0 < m := minimalPeriod_pos_of_mem_periodicPts
    ((τ * α).injective.mem_periodicPts v)
  have hcyc : ∀ a, (τ * α).SameCycle v ((τ * α)^[a] v) := fun a => by
    rw [Perm.iterate_eq_pow]
    exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
  refine subset_antisymm (iUnion₂_subset fun c hc => ?_) (iUnion₂_subset fun w hw => ?_)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' (i : ℕ)
    · rw [ha, walkArc_even]
      exact subset_union_left.trans (subset_biUnion_of_mem (u := fun w => range (A w) ∪ range (B w))
        ((circleSetoid_iff_sameCycle hα hτ _ _).2 (Or.inl (hcyc a))))
    · rw [ha, walkArc_odd]
      exact subset_union_right.trans (subset_biUnion_of_mem
        (u := fun w => range (A w) ∪ range (B w)) ((circleSetoid_iff_sameCycle hα hτ _ _).2
          (Or.inr ((sameCycle_alpha_iff hα hτ _ _).2 (hcyc a)))))
  · have key : ∀ y, (τ * α).SameCycle v y → range (A y) ∪ range (B (α y)) ⊆
        ⋃ c ∈ List.ofFn fun i : Fin (2 * m) => walkArc α τ A B v i, range c := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ : ∃ a < m, (τ * α)^[a] v = y := by
        obtain ⟨a, ha⟩ := hy.exists_nat_pow_eq
        refine ⟨a % m, Nat.mod_lt _ hm0, ?_⟩
        rw [hm, iterate_mod_minimalPeriod_eq, Perm.iterate_eq_pow, ha]
      refine union_subset ?_ ?_
      · exact subset_biUnion_of_mem (u := fun c : C(unitInterval, X) => range c)
          (List.mem_ofFn.2 ⟨⟨2 * a, by omega⟩, walkArc_even v a⟩)
      · exact subset_biUnion_of_mem (u := fun c : C(unitInterval, X) => range c)
          (List.mem_ofFn.2 ⟨⟨2 * a + 1, by omega⟩, walkArc_odd v a⟩)
    rcases (circleSetoid_iff_sameCycle hα hτ _ _).1 hw with hw | hw
    · refine union_subset (subset_union_left.trans (key w hw)) ?_
      have h1 := key ((τ * α).symm w) (Perm.sameCycle_symm_apply_right.2 hw)
      have h2 : α ((τ * α).symm w) = τ w := by
        rw [← hτ (α _), ← Perm.mul_apply τ α, Equiv.apply_symm_apply]
      rw [h2, h.range_right] at h1
      exact subset_union_right.trans h1
    · have h1 := key (α w) ((sameCycle_alpha_iff hα hτ _ _).1 (by rwa [hα]))
      rwa [hα, h.range_left] at h1

/-- **Arcs that join points in pairs make up circles.**  If finitely many points are joined in
pairs by arcs in two ways `α`, `τ`, and the arcs meet in end points only, then the union of the
arcs is a union of disjoint embedded circles, one for each class of the points under `α` and
`τ`; the circle of a class contains the arcs at its points. -/
theorem IsArcSystem.exists_circles [Finite V] [T2Space X] (h : IsArcSystem α τ e A B)
    (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hτ : ∀ x, τ (τ x) = x) (hτf : ∀ x, τ x ≠ x) :
    ∃ γ : Quotient (circleSetoid α τ) → Circle → X, (∀ q, Continuous (γ q)) ∧
      (Injective fun p : Quotient (circleSetoid α τ) × Circle => γ p.1 p.2) ∧
      ⋃ q, range (γ q) = (⋃ v, range (A v)) ∪ ⋃ v, range (B v) ∧
      ∀ v, range (A v) ∪ range (B v) ⊆ range (γ (Quotient.mk _ v)) := by
  choose γ hγ hγi hγr hγs using fun q : Quotient (circleSetoid α τ) =>
    (h.isClosedChain hα hαf hτ hτf q.out).exists_circle
  have hmem : ∀ q x, x ∈ range (γ q) ↔
      ∃ w, Quotient.mk _ w = q ∧ (x ∈ range (A w) ∨ x ∈ range (B w)) := by
    intro q x
    rw [hγr, h.iUnion_range_walkArc hα hτ]
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop, mem_union]
    refine exists_congr fun w => and_congr_left' ⟨fun hw => ?_, fun hw => ?_⟩
    · exact (Quotient.sound hw).symm.trans q.out_eq
    · exact Quotient.exact (q.out_eq.trans hw.symm)
  have hrel : ∀ {v w : V} {x : X}, x ∈ range (A v) ∨ x ∈ range (B v) →
      x ∈ range (A w) ∨ x ∈ range (B w) → circleSetoid α τ v w := by
    rintro v w x (⟨s, rfl⟩ | ⟨s, rfl⟩) (⟨t, ht⟩ | ⟨t, ht⟩)
    · rcases h.left_left _ _ _ _ ht.symm with rfl | rfl
      · exact Setoid.refl' _ _
      · exact circleSetoid_apply_left α τ v
    · exact h.rel_of_left_right ht.symm
    · exact Setoid.symm' _ (h.rel_of_left_right ht)
    · rcases h.right_right _ _ _ _ ht.symm with rfl | rfl
      · exact Setoid.refl' _ _
      · exact circleSetoid_apply_right α τ v
  refine ⟨γ, hγ, ?_, ?_, fun v x hx => (hmem _ x).2 ⟨v, rfl, hx⟩⟩
  · rintro ⟨q, z⟩ ⟨q', z'⟩ hz
    change γ q z = γ q' z' at hz
    obtain ⟨w, rfl, hw⟩ := (hmem q _).1 ⟨z, rfl⟩
    obtain ⟨w', rfl, hw'⟩ := (hmem q' _).1 ⟨z', rfl⟩
    obtain e : (Quotient.mk _ w : Quotient (circleSetoid α τ)) = Quotient.mk _ w' :=
      Quotient.sound (hrel hw (hz ▸ hw'))
    rw [← e] at hz ⊢
    exact congrArg _ (hγi _ hz)
  · ext x
    simp only [mem_iUnion, hmem, mem_union]
    exact ⟨fun ⟨q, w, _, hw⟩ => hw.imp (fun h => ⟨w, h⟩) fun h => ⟨w, h⟩,
      fun hx => hx.elim (fun ⟨w, h⟩ => ⟨_, w, rfl, Or.inl h⟩) fun ⟨w, h⟩ => ⟨_, w, rfl, Or.inr h⟩⟩

end StateCircles
