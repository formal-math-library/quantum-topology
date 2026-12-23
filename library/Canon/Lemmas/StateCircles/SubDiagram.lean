import Canon.Lemmas.StateCircles.Ladder
import Canon.Lemmas.Perm.FirstReturn

/-!
# A diagram with strands that pass through everything, and the diagram without them

Setting of `Canon.Lemmas.StateCircles.Ladder`.  Let a diagram on darts `H` contain the darts of
a second diagram, along an injection `φ : H' → H` that respects the two smoothings, and let both
strands pass through every crossing of the first diagram that is not a crossing of the second.
If every arc of the second diagram is an arc of the first, followed straight across the
crossings that are not crossings of the second, then every state of the second diagram has the
closed curves of the corresponding state of the first diagram, except for the closed curves of
the first diagram that do not meet the second at all (`StateCircles.numCircles_subdiagram`), and
the Kauffman state sums agree up to the factor of these curves
(`StateCircles.stateSumAt_subdiagram`).
-/

open Finset

namespace Setoid

variable {X Y : Type*}

/-- The classes of an equivalence relation that contain no value of a map `f` are the classes of
the relation restricted to the points that are related to no value of `f`. -/
theorem card_not_range_eq_card_quotient_comap (r : Setoid X) (f : Y → X) :
    Nat.card {q : Quotient r // ∀ y, q ≠ Quotient.mk r (f y)} =
      Nat.card (Quotient (r.comap (Subtype.val : {x // ∀ y, ¬ r x (f y)} → X))) := by
  symm
  let g : Quotient (r.comap (Subtype.val : {x // ∀ y, ¬ r x (f y)} → X)) →
      {q : Quotient r // ∀ y, q ≠ Quotient.mk r (f y)} := fun q =>
    ⟨Quotient.map Subtype.val (fun _ _ h => h) q, by
      induction q using Quotient.inductionOn with
      | h x => exact fun y hy => x.2 y (Quotient.exact hy)⟩
  refine Nat.card_eq_of_bijective g ⟨?_, ?_⟩
  · intro q q' hqq'
    induction q using Quotient.inductionOn with
    | h x =>
    induction q' using Quotient.inductionOn with
    | h x' =>
    have h1 : Quotient.mk r x.1 = Quotient.mk r x'.1 := congrArg Subtype.val hqq'
    have h2 : r x.1 x'.1 := Quotient.exact h1
    exact Quotient.sound h2
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h x =>
    exact ⟨Quotient.mk _ ⟨x, fun y hy => hq y (Quotient.sound hy)⟩, rfl⟩

end Setoid

namespace StateCircles

variable {H H' C C' : Type*}

/-- If two pairings agree on a union of curves of the first, the curves of the first inside it
are curves of the second. -/
theorem circleSetoid_of_agree_on {α τ₁ τ₂ : H → H} {K : Set H}
    (hK : (circleSetoid α τ₁).IsSaturated K) (h : ∀ x ∈ K, τ₁ x = τ₂ x) {x y : H} (hx : x ∈ K)
    (hxy : circleSetoid α τ₁ x y) : circleSetoid α τ₂ x y := by
  have key : ∀ u v, Relation.EqvGen (fun x y => y = α x ∨ y = τ₁ x) u v →
      (u ∈ K → circleSetoid α τ₂ u v) ∧ (v ∈ K → circleSetoid α τ₂ u v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      have hsat : u ∈ K ↔ v ∈ K :=
        ⟨hK u v (Relation.EqvGen.rel _ _ huv), hK v u (Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ huv))⟩
      have h1 : u ∈ K → circleSetoid α τ₂ u v := by
        intro hu
        rcases huv with rfl | rfl
        · exact circleSetoid_apply_left α τ₂ u
        · rw [h u hu]
          exact circleSetoid_apply_right α τ₂ u
      exact ⟨h1, fun hv => h1 (hsat.2 hv)⟩
    | refl u => exact ⟨fun _ => Setoid.refl' _ _, fun _ => Setoid.refl' _ _⟩
    | symm u v _ ih =>
      exact ⟨fun hv => Setoid.symm' _ (ih.2 hv), fun hu => Setoid.symm' _ (ih.1 hu)⟩
    | trans u v w h1 h2 ih1 ih2 =>
      have hsat1 : u ∈ K ↔ v ∈ K := ⟨hK u v h1, hK v u (Relation.EqvGen.symm _ _ h1)⟩
      have hsat2 : v ∈ K ↔ w ∈ K := ⟨hK v w h2, hK w v (Relation.EqvGen.symm _ _ h2)⟩
      exact ⟨fun hu => Setoid.trans' _ (ih1.1 hu) (ih2.1 (hsat1.1 hu)),
        fun hw => Setoid.trans' _ (ih1.2 (hsat2.2 hw)) (ih2.2 hw)⟩
  exact (key x y hxy).1 hx

variable {α a b : H → H} {α' : H' → H'}

/-- Two darts of a diagram inside another lie on one closed curve exactly when their images
do. -/
theorem circleSetoid_subdiagram_iff [Finite H] (hα : ∀ x, α (α x) = x)
    (hα' : ∀ x, α' (α' x) = x) {φ : H' → H} (hφ : Function.Injective φ)
    {τ : H → H} {τ' : H' → H'} (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ' (τ' x) = x)
    (hφτ : ∀ x', φ (τ' x') = τ (φ x')) (hpass : ∀ x, x ∉ Set.range φ → τ x = a (b x))
    (hret : ∀ x', ∃ n : ℕ, φ (α' x') = α ((fun y => a (b (α y)))^[n] (φ x')) ∧
      ∀ i < n, α ((fun y => a (b (α y)))^[i] (φ x')) ∉ Set.range φ) :
    ∀ x y, circleSetoid α' τ' x y ↔ circleSetoid α τ (φ x) (φ y) := by
  classical
  -- the curves of the second diagram are curves of the first
  let αP : Equiv.Perm H := Function.Involutive.toPerm α hα
  let τP : Equiv.Perm H := Function.Involutive.toPerm τ hτ
  let αP' : Equiv.Perm H' := Function.Involutive.toPerm α' hα'
  let τP' : Equiv.Perm H' := Function.Involutive.toPerm τ' hτ'
  have hfr : ∀ x, ∃ n : ℕ, 0 < n ∧ ((αP * τP) ^ n) (φ x) = φ ((αP' * τP') x) ∧
      ∀ i : ℕ, 0 < i → i < n → ((αP * τP) ^ i) (φ x) ∉ Set.range φ := by
    intro x
    obtain ⟨n, hn, hlt⟩ := hret (τ' x)
    have step : ∀ i, i ≤ n → ((αP * τP) ^ (i + 1)) (φ x) =
        α ((fun y => a (b (α y)))^[i] (φ (τ' x))) := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [zero_add, pow_one, Function.iterate_zero, id]
        show α (τ (φ x)) = α (φ (τ' x))
        rw [hφτ]
      | succ i ih =>
        intro hi
        rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hi),
          Function.iterate_succ_apply']
        show α (τ (α ((fun y => a (b (α y)))^[i] (φ (τ' x))))) = _
        rw [hpass _ (hlt i hi)]
    refine ⟨n + 1, Nat.succ_pos n, ?_, ?_⟩
    · rw [step n le_rfl, ← hn]
      rfl
    · intro i hi0 hin
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hi0)
      rw [step j (by omega)]
      exact hlt j (by omega)
  have hfwd : ∀ x y, (αP' * τP').SameCycle x y → (αP * τP).SameCycle (φ x) (φ y) := by
    intro x y hxy
    refine Equiv.Perm.SameCycle.rel_of_forall_rel_apply
      (r := fun u v => (αP * τP).SameCycle (φ u) (φ v))
      ⟨fun u => Equiv.Perm.SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ hxy
    intro u
    obtain ⟨n, -, hn, -⟩ := hfr u
    exact ⟨n, by rw [zpow_natCast, hn]⟩
  have hiff : ∀ x y, (αP' * τP').SameCycle x y ↔ (αP * τP).SameCycle (φ x) (φ y) :=
    fun x y => ⟨hfwd x y, Equiv.Perm.sameCycle_of_first_return _ _ φ hφ hfr x y⟩
  intro x y
  have e1 := Equiv.Perm.eqvGen_involutions_iff (ε := αP') (σ := τP') hα' hτ' x y
  have e2 := Equiv.Perm.eqvGen_involutions_iff (ε := αP) (σ := τP) hα hτ (φ x) (φ y)
  have e3 : τP (φ x) = φ (τP' x) := (hφτ x).symm
  rw [e3, ← hiff, ← hiff] at e2
  exact e1.trans e2.symm

/-- **The closed curves of a diagram and of a diagram inside it.**  Let `φ` embed the darts of a
second diagram, let `τ'` be a pairing of these and `τ` a pairing of all darts that agrees with
`τ'` on the darts of the second diagram and lets both strands pass elsewhere, and let every arc
of the second diagram be an arc of the first followed straight across the crossings outside the
second diagram.  Then the first diagram has the closed curves of the second, and those closed
curves of its strands that do not meet the second diagram. -/
theorem numCircles_subdiagram [Finite H] (hα : ∀ x, α (α x) = x) (hα' : ∀ x, α' (α' x) = x)
    {φ : H' → H} (hφ : Function.Injective φ)
    (hrange : ∀ x, x ∈ Set.range φ → a (b x) ∈ Set.range φ)
    {τ : H → H} {τ' : H' → H'} (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ' (τ' x) = x)
    (hφτ : ∀ x', φ (τ' x') = τ (φ x')) (hpass : ∀ x, x ∉ Set.range φ → τ x = a (b x))
    (hret : ∀ x', ∃ n : ℕ, φ (α' x') = α ((fun y => a (b (α y)))^[n] (φ x')) ∧
      ∀ i < n, α ((fun y => a (b (α y)))^[i] (φ x')) ∉ Set.range φ) :
    numCircles α τ = numCircles α' τ' + Nat.card (Quotient ((circleSetoid α (a ∘ b)).comap
      (Subtype.val : {x // ∀ x', ¬ circleSetoid α (a ∘ b) x (φ x')} → H))) := by
  classical
  have P1 := circleSetoid_subdiagram_iff hα hα' hφ hτ hτ' hφτ hpass hret
  -- the curves that miss the second diagram
  set rτ := circleSetoid α τ with hrτ
  set rp := circleSetoid α (a ∘ b) with hrp
  have hrangeτ : ∀ x, x ∈ Set.range φ → τ x ∈ Set.range φ := by
    rintro _ ⟨x', rfl⟩
    exact ⟨τ' x', hφτ x'⟩
  have hrange' : ∀ x, a (b x) ∈ Set.range φ → x ∈ Set.range φ := by
    intro x hx
    by_contra hcon
    have h1 := hrangeτ _ hx
    rw [← hpass x hcon, hτ] at h1
    exact hcon h1
  have satp : ∀ x, (∀ x', ¬ rp x (φ x')) → rτ.IsSaturated {y | rp x y} := by
    intro x hx
    have hmiss : ∀ y, rp x y → y ∉ Set.range φ := by
      rintro _ hy ⟨x', rfl⟩
      exact hx x' hy
    refine isSaturated_circleSetoid (fun u => ?_) fun u => ?_
    · exact ⟨fun h => Setoid.trans' _ h (circleSetoid_apply_left α _ u),
        fun h => Setoid.trans' _ h (Setoid.symm' _ (circleSetoid_apply_left α _ u))⟩
    · constructor
      · intro h
        show rp x (τ u)
        rw [hpass u (hmiss u h)]
        exact Setoid.trans' _ h (circleSetoid_apply_right α _ u)
      · intro h
        have h1 : u ∉ Set.range φ := fun hu => hmiss _ h (hrangeτ u hu)
        have h2 : rp x (τ u) := h
        rw [hpass u h1] at h2
        exact Setoid.trans' _ h2 (Setoid.symm' _ (circleSetoid_apply_right α _ u))
  have satτ : ∀ x, (∀ x', ¬ rτ x (φ x')) → rp.IsSaturated {y | rτ x y} := by
    intro x hx
    have hmiss : ∀ y, rτ x y → y ∉ Set.range φ := by
      rintro _ hy ⟨x', rfl⟩
      exact hx x' hy
    refine isSaturated_circleSetoid (fun u => ?_) fun u => ?_
    · exact ⟨fun h => Setoid.trans' _ h (circleSetoid_apply_left α _ u),
        fun h => Setoid.trans' _ h (Setoid.symm' _ (circleSetoid_apply_left α _ u))⟩
    · constructor
      · intro h
        show rτ x (a (b u))
        rw [← hpass u (hmiss u h)]
        exact Setoid.trans' _ h (circleSetoid_apply_right α _ u)
      · intro h
        have h0 : rτ x (a (b u)) := h
        have h1 : u ∉ Set.range φ := fun hu => hmiss _ h0 (hrange u hu)
        rw [← hpass u h1] at h0
        exact Setoid.trans' _ h0 (Setoid.symm' _ (circleSetoid_apply_right α _ u))
  have hC : ∀ x, (∀ x', ¬ rτ x (φ x')) ↔ (∀ x', ¬ rp x (φ x')) := by
    intro x
    constructor
    · intro hx x' hrel
      exact hx x' (satτ x hx x (φ x') hrel (Setoid.refl' rτ x))
    · intro hx x' hrel
      exact hx x' (satp x hx x (φ x') hrel (Setoid.refl' rp x))
  have hAB : ∀ x, (∀ x', ¬ rτ x (φ x')) → ∀ y, rτ x y ↔ rp x y := by
    intro x hx y
    have hx' := (hC x).1 hx
    constructor
    · intro h
      have hK : rτ.IsSaturated {y | rτ x y} := fun u v huv hu => Setoid.trans' _ hu huv
      refine circleSetoid_of_agree_on hK (fun u hu => ?_) (Setoid.refl' rτ x) h
      exact hpass u fun ⟨x', hx''⟩ => hx x' (hx'' ▸ hu)
    · intro h
      have hK : rp.IsSaturated {y | rp x y} := fun u v huv hu => Setoid.trans' _ hu huv
      refine circleSetoid_of_agree_on hK (fun u hu => ?_) (Setoid.refl' rp x) h
      exact (hpass u fun ⟨x', hx''⟩ => hx' x' (hx'' ▸ hu)).symm
  -- the count
  have hcount := Setoid.card_quotient_eq_add_card_not_range rτ (circleSetoid α' τ') φ P1
  rw [Setoid.card_not_range_eq_card_quotient_comap] at hcount
  have hcongr : Nat.card (Quotient (rτ.comap
      (Subtype.val : {x // ∀ x', ¬ rτ x (φ x')} → H))) =
      Nat.card (Quotient (rp.comap (Subtype.val : {x // ∀ x', ¬ rp x (φ x')} → H))) := by
    refine Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight hC) ?_)
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact hAB x hx y
  unfold numCircles
  rw [hcount, hcongr]

variable {cr : H → C} {a' b' : H' → H'} {cr' : H' → C'} [DecidableEq C] [DecidableEq C']

/-- **The state sum of a diagram and of a diagram inside it.**  Let `φ` embed the darts and `ι`
the crossings of a second diagram, respecting the two smoothings, let both strands pass through
the crossings of the first diagram outside the second, and let every arc of the second diagram
be an arc of the first followed straight across these crossings.  Then the state sum of the
first diagram over the crossings of the second is the state sum of the second diagram, times one
factor `-A² - A⁻²` for every closed curve of the strands of the first diagram that does not meet
the second. -/
theorem stateSumAt_subdiagram [Finite H] {R : Type*} [CommRing R] (A : Rˣ)
    (hS : IsSmoothingPair α a b cr) (hS' : IsSmoothingPair α' a' b' cr')
    {φ : H' → H} (hφ : Function.Injective φ) {ι : C' → C} (hι : Function.Injective ι)
    (hcr : ∀ x, cr (φ x) = ι (cr' x)) (ha : ∀ x, φ (a' x) = a (φ x))
    (hb : ∀ x, φ (b' x) = b (φ x)) (g₀ : C → Fin 3) (g₀' : C' → Fin 3) (L' : Finset C')
    (hg : ∀ c', c' ∉ L' → g₀ (ι c') = g₀' c')
    (hpass : ∀ x, x ∉ Set.range φ → cr x ∉ L'.image ι ∧ g₀ (cr x) = 2)
    (hret : ∀ x', ∃ n : ℕ, φ (α' x') = α ((fun y => a (b (α y)))^[n] (φ x')) ∧
      ∀ i < n, α ((fun y => a (b (α y)))^[i] (φ x')) ∉ Set.range φ) :
    stateSumAt A α a b cr g₀ (L'.image ι) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ Nat.card (Quotient ((circleSetoid α (a ∘ b)).comap
          (Subtype.val : {x // ∀ x', ¬ circleSetoid α (a ∘ b) x (φ x')} → H))) *
        stateSumAt A α' a' b' cr' g₀' L' := by
  unfold stateSumAt
  rw [Finset.powerset_image, Finset.sum_image fun T₁ _ T₂ _ h => Finset.image_injective hι h,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' hT' => ?_
  have hstate : ∀ c', liveState g₀ (L'.image ι) (T'.image ι) (ι c') = liveState g₀' L' T' c' := by
    intro c'
    unfold liveState
    by_cases hc : c' ∈ L'
    · rw [if_pos (Finset.mem_image_of_mem ι hc), if_pos hc]
      by_cases hcT : c' ∈ T'
      · rw [if_pos (Finset.mem_image_of_mem ι hcT), if_pos hcT]
      · rw [if_neg hcT, if_neg]
        intro h
        obtain ⟨c'', hc'', e⟩ := Finset.mem_image.1 h
        exact hcT (hι e ▸ hc'')
    · rw [if_neg hc, if_neg, hg c' hc]
      intro h
      obtain ⟨c'', hc'', e⟩ := Finset.mem_image.1 h
      exact hc (hι e ▸ hc'')
  have hφτ : ∀ x', φ (triPairing a' b' cr' (liveState g₀' L' T') x') =
      triPairing a b cr (liveState g₀ (L'.image ι) (T'.image ι)) (φ x') := by
    intro x'
    have hst := hstate (cr' x')
    rw [← hcr] at hst
    unfold triPairing
    rw [hst]
    split_ifs
    · exact ha x'
    · exact hb x'
    · rw [ha, hb]
  have hpass' : ∀ x, x ∉ Set.range φ →
      triPairing a b cr (liveState g₀ (L'.image ι) (T'.image ι)) x = a (b x) := by
    intro x hx
    refine triPairing_two ?_
    rw [liveState_of_notMem_live (hpass x hx).1, (hpass x hx).2]
  have hrange : ∀ x, x ∈ Set.range φ → a (b x) ∈ Set.range φ := by
    rintro _ ⟨x', rfl⟩
    exact ⟨a' (b' x'), by rw [ha, hb]⟩
  rw [numCircles_subdiagram hS.α_α hS'.α_α hφ hrange (fun x => hS.triPairing_triPairing _ x)
    (fun x => hS'.triPairing_triPairing _ x) hφτ hpass' hret,
    Finset.card_image_of_injective _ hι, Finset.card_image_of_injective _ hι, pow_add]
  ring

section Passes

variable {α a b : H → H} {S : Set H}

/-- Following arcs from the dart `u` and passing straight across the crossings at their ends
leads to the dart `v`, all the arcs followed ending outside the set `S`. -/
def Passes (α a b : H → H) (S : Set H) (u v : H) : Prop :=
  ∃ n : ℕ, (fun y => a (b (α y)))^[n] u = v ∧ ∀ i < n, α ((fun y => a (b (α y)))^[i] u) ∉ S

/-- A dart passes to itself in zero steps. -/
theorem Passes.refl (α a b : H → H) (S : Set H) (u : H) : Passes α a b S u u :=
  ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- A dart whose partner lies outside `S` passes to the next dart. -/
theorem Passes.step {u : H} (hu : α u ∉ S) : Passes α a b S u (a (b (α u))) :=
  ⟨1, rfl, fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hu⟩

/-- Passing is transitive. -/
theorem Passes.trans {u v w : H} (h1 : Passes α a b S u v) (h2 : Passes α a b S v w) :
    Passes α a b S u w := by
  obtain ⟨n₁, rfl, h1⟩ := h1
  obtain ⟨n₂, rfl, h2⟩ := h2
  refine ⟨n₂ + n₁, Function.iterate_add_apply _ n₂ n₁ u, fun i hi => ?_⟩
  by_cases hlt : i < n₁
  · exact h1 i hlt
  · have e : i = (i - n₁) + n₁ := by omega
    rw [e, Function.iterate_add_apply]
    exact h2 (i - n₁) (by omega)

/-- Darts joined by arcs and passages straight across crossings lie on one strand. -/
theorem Passes.circleSetoid_rel {u v : H} (hp : Passes α a b S u v) :
    circleSetoid α (a ∘ b) u v := by
  obtain ⟨n, rfl, -⟩ := hp
  induction n with
  | zero => exact (circleSetoid α (a ∘ b)).refl u
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (circleSetoid α (a ∘ b)).trans ih
      ((circleSetoid α (a ∘ b)).trans (circleSetoid_apply_left α (a ∘ b) _)
        (circleSetoid_apply_right α (a ∘ b) _))

/-- The form in which `StateCircles.stateSumAt_subdiagram` asks for the arcs of the smaller
diagram. -/
theorem Passes.exists_return {φ : H' → H} {x' y' : H'} {v : H}
    (hp : Passes α a b (Set.range φ) (φ x') v) (hv : α v = φ y') :
    ∃ n : ℕ, φ y' = α ((fun y => a (b (α y)))^[n] (φ x')) ∧
      ∀ i < n, α ((fun y => a (b (α y)))^[i] (φ x')) ∉ Set.range φ := by
  obtain ⟨n, rfl, hn⟩ := hp
  exact ⟨n, hv.symm, hn⟩

end Passes

end StateCircles
