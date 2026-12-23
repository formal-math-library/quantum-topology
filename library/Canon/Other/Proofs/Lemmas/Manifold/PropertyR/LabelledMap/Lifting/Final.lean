import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Follows
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Shift
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Sides

/-!
# The last lift: a type on a set of labels whose edges out end at up switches of one parity

Let the up switches of a type `τ` have one parity `p` and its down switches another, and let
every edge leaving the labels `M` end at an up switch. If a type `σ` which follows `τ` off `M`
fails, so does a type constant on each stretch free of `M`: its value there is the parity of the
first switch of the stretch, if an up, or of the lower end otherwise, when the same rule at the
other end agrees and no up switch of `τ` lies in the stretch; it is `p` otherwise.

A dart is honest when the new type at it is its parity, and no edge in a uniform region has two
honest ends. So each falling side and each bad removed edge has a dishonest end, which has a
removed down switch of its own.

## Main results

* `Canon.LabelledGraph.Fails.exists_fails_of_follows`
-/

open Finset

namespace Canon

namespace LabelledGraph

variable {m : ℕ} [NeZero m] {M P : Finset (ZMod m)} {τ σ π : ZMod m → Bool} {p : Bool}
  {t : ℤˣ} {a c i j x : ZMod m} {α : Type*}

omit [NeZero m] in
/-- A function with equal values below and at a label has equal values on its two sides. -/
private theorem apply_side {f : ZMod m → α} (h : f (i - 1) = f i) (s : ℤˣ) :
    f (side s i) = f i := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [h]

/-- A function which changes only in a set is constant between a label and its neighbour
there. -/
private theorem apply_side_neighbour {f : ZMod m → α} (hf : ∀ i ∉ P, f (i - 1) = f i)
    (hP : P.Nonempty) (s : ℤˣ) (i : ZMod m) :
    f (side s i) = f (side (-s) (neighbour P s i)) := by
  classical
  have h := side_eq_side_neighbour (τ := fun c => decide (f c = f (side s i)))
    (fun j hj => by_contra fun hn => mem_switchSet.1 hj (by simp [hf j hn])) hP s i
  simpa [eq_comm] using h

/-- The end on one side of the stretch free of `M` which holds a corner: the lower end for
`t = 1`. -/
private noncomputable def stretchEnd (M : Finset (ZMod m)) (t : ℤˣ) (c : ZMod m) : ZMod m :=
  if t = 1 then firstPoint M (-1) c else firstPoint M 1 (c + 1)

/-- The ends of a stretch change only in `M`. -/
private theorem stretchEnd_sub_one (hM : M.Nonempty) (hi : i ∉ M) (t : ℤˣ) :
    stretchEnd M t (i - 1) = stretchEnd M t i := by
  rcases Int.units_eq_one_or t with rfl | rfl
  · have h : i + (((-1 : ℤˣ) : ℤ) : ZMod m) = i - 1 := by simp [sub_eq_add_neg]
    simp only [stretchEnd, if_true]
    rw [firstPoint_of_notMem (s := -1) hM hi, h]
  · simp [stretchEnd, firstPoint_of_notMem (s := 1) hM hi]

omit [NeZero m] in
/-- Next to a point of `M` that point is the end of the stretch. -/
private theorem stretchEnd_side (ha : a ∈ M) (t : ℤˣ) :
    stretchEnd M t (side t a) = a := by
  rcases Int.units_eq_one_or t with rfl | rfl <;> simp [stretchEnd, firstPoint_of_mem ha]

/-- The parity read at one end of a stretch: that of the end, unless the first switch seen from
there is an up. -/
private noncomputable def endParity (π σ : ZMod m → Bool) (M : Finset (ZMod m)) (t : ℤˣ)
    (a : ZMod m) : Bool :=
  if σ (side t a) = decide (t = 1) then π a else π (neighbour (M ∪ switchSet σ) t a)

/-- An up switch of `τ` lies above a label before the next point of `M`. -/
private def HasUp (τ : ZMod m → Bool) (M : Finset (ZMod m)) (x : ZMod m) : Prop :=
  ∃ n : ℕ, 0 < n ∧ x + n ∈ upSet τ ∧ ∀ k : ℕ, 0 < k → k ≤ n → x + k ∉ M

open scoped Classical in
/-- The type of the last lift. -/
private noncomputable def finalType (π τ σ : ZMod m → Bool) (M : Finset (ZMod m)) (p : Bool)
    (c : ZMod m) : Bool :=
  if endParity π σ M 1 (stretchEnd M 1 c) = endParity π σ M (-1) (stretchEnd M (-1) c) ∧
      ¬ HasUp τ M (stretchEnd M 1 c) then
    endParity π σ M 1 (stretchEnd M 1 c)
  else p

/-- The last lift switches only in `M`. -/
private theorem finalType_sub_one (hM : M.Nonempty) (hi : i ∉ M) :
    finalType π τ σ M p (i - 1) = finalType π τ σ M p i := by
  unfold finalType
  rw [stretchEnd_sub_one hM hi 1, stretchEnd_sub_one hM hi (-1)]

/-- Off `M` the last lift is `p` at the up switches of `τ`. -/
private theorem finalType_of_mem_upSet (hM : M.Nonempty) (hi : i ∉ M) (hu : i ∈ upSet τ) :
    finalType π τ σ M p i = p := by
  refine if_neg fun h => h.2 ?_
  obtain ⟨n, hn, hmem, hlt⟩ := exists_firstPoint_eq hM (-1) i
  have e : firstPoint M (-1) i = i - n := by rw [hn]; simp [sub_eq_add_neg]
  have hn0 : 0 < n := by
    rcases n with _ | n
    · simp at hmem; exact absurd hmem hi
    · omega
  refine ⟨n, hn0, by simpa [stretchEnd, e] using hu, fun k hk hkn => ?_⟩
  have h' := hlt (n - k) (by omega)
  simp only [stretchEnd, if_pos, e]
  convert h' using 2
  rw [Nat.cast_sub hkn]
  simp
  ring

/-- Above a label below an up switch of `τ`, the next switch of `σ` is that switch or is below
it. -/
private theorem HasUp.step (hf : Follows τ σ M) (h : HasUp τ M x) :
    neighbour (M ∪ switchSet σ) 1 x ∉ M ∧
      (neighbour (M ∪ switchSet σ) 1 x ∈ upSet τ ∨
        HasUp τ M (neighbour (M ∪ switchSet σ) 1 x)) := by
  obtain ⟨n, hn, hu, hM⟩ := h
  have huP : x + n ∈ M ∪ switchSet σ :=
    mem_union_right _ (mem_switchSet.2
      (mem_upSet.1 (hf.mem_upSet_of_mem _ (hM n hn le_rfl) hu)).1)
  obtain ⟨k, hk, -, hlt⟩ :=
    exists_firstPoint_eq ⟨_, huP⟩ (1 : ℤˣ) (x + (((1 : ℤˣ) : ℤ) : ZMod m))
  have e : neighbour (M ∪ switchSet σ) 1 x = x + (k + 1 : ℕ) := by
    rw [neighbour, hk]; push_cast; simp; ring
  have hkn : k + 1 ≤ n := by
    by_contra hc
    refine hlt (n - 1) (by omega) ?_
    convert huP using 1
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; simp
  rw [e]
  refine ⟨hM _ (by omega) hkn, ?_⟩
  rcases hkn.eq_or_lt with h | h
  · exact Or.inl (h ▸ hu)
  · refine Or.inr ⟨n - (k + 1), by omega, ?_, fun l hl hln => ?_⟩
    · convert hu using 1
      rw [add_assoc, ← Nat.cast_add]
      congr 2
      omega
    · rw [add_assoc, ← Nat.cast_add]
      exact hM _ (by omega) (by omega)

/-- The end of a stretch at which the parity read differs from the last lift. -/
private def BadEnd (π τ σ : ZMod m → Bool) (M : Finset (ZMod m)) (p : Bool) (t : ℤˣ)
    (a : ZMod m) : Prop :=
  a ∈ M ∧ endParity π σ M t a ≠ finalType π τ σ M p (side t a)

/-- The down switch claimed from the end of a stretch: its first one. -/
private noncomputable def claim (σ : ZMod m → Bool) (M : Finset (ZMod m)) (t : ℤˣ)
    (a : ZMod m) : ZMod m :=
  if σ (side t a) = decide (t = 1) then neighbour (M ∪ switchSet σ) t a
  else neighbour (M ∪ switchSet σ) t (neighbour (M ∪ switchSet σ) t a)

omit [NeZero m] in
/-- The value of a type on one side of one of its switches. -/
private theorem side_switch (h : Switches σ i) (s : ℤˣ) :
    σ (side s i) = decide (s = 1) ↔ σ i = true := by
  rw [side_eq_of_switches h]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

omit [NeZero m] in
/-- The two signs differ. -/
private theorem decide_neg (t : ℤˣ) : decide (-t = 1) = !decide (t = 1) := by
  rcases Int.units_eq_one_or t with rfl | rfl <;> decide

/-- Off `M` a down switch of `σ` is no up switch of `τ`. -/
private theorem notMem_upSet (hf : Follows τ σ M) (hj : j ∉ M)
    (h : j ∈ downSet σ) : j ∉ upSet τ := fun hu => by
  have h₁ := (mem_downSet.1 (hf.mem_downSet_of_mem j hj h)).2
  rw [(mem_upSet.1 hu).2] at h₁
  simp at h₁

/-- If the parities read at both ends of a stretch agree and no up switch of `τ` is in it, the
last lift is this parity there. -/
private theorem finalType_side (ha : a ∈ M)
    (hj : stretchEnd M (-t) (side t a) = j)
    (hpar : endParity π σ M t a = endParity π σ M (-t) j)
    (hno : ¬ HasUp τ M (stretchEnd M 1 (side t a))) :
    finalType π τ σ M p (side t a) = endParity π σ M t a := by
  have h₁ := stretchEnd_side ha t
  rw [finalType]
  rcases Int.units_eq_one_or t with rfl | rfl
  · rw [h₁] at hno
    rw [h₁, hj]
    exact if_pos ⟨hpar, hno⟩
  · rw [neg_neg] at hj hpar
    rw [hj] at hno ⊢
    rw [h₁]
    exact (if_pos ⟨hpar.symm, hno⟩).trans hpar.symm

/-- What lies at a bad end: the parity there is not `p`, the first switch up is no up switch of
`τ`, and the claimed label is a down switch off `M`. -/
private theorem BadEnd.spec (hp : ∀ i ∈ upSet τ, π i = p) (hf : Follows τ σ M)
    (h : BadEnd π τ σ M p t a) :
    finalType π τ σ M p (side t a) = p ∧ claim σ M t a ∉ M ∧ claim σ M t a ∈ downSet σ ∧
      (σ (side t a) ≠ decide (t = 1) →
        neighbour (M ∪ switchSet σ) t a ∉ M ∧ neighbour (M ∪ switchSet σ) t a ∈ upSet σ ∧
          neighbour (M ∪ switchSet σ) t a ∉ upSet τ) := by
  obtain ⟨ha, hne⟩ := h
  set P := M ∪ switchSet σ with hPdef
  have hM : M.Nonempty := ⟨a, ha⟩
  have hP : P.Nonempty := ⟨a, mem_union_left _ ha⟩
  have hσP : switchSet σ ⊆ P := subset_union_right
  have hρ : finalType π τ σ M p (side t a) = p := by
    rw [finalType]
    split_ifs with hc
    · exfalso
      rcases Int.units_eq_one_or t with rfl | rfl
      · exact hne (by rw [finalType, if_pos hc, stretchEnd_side ha])
      · exact hne (by rw [finalType, if_pos hc, hc.1, stretchEnd_side ha])
    · rfl
  have hP' : ∀ i ∉ P, i ∉ M := fun i hi h => hi (mem_union_left _ h)
  have hends : ∀ s, stretchEnd M s (side t a) = stretchEnd M s (side (-t) (neighbour P t a)) :=
    fun s => apply_side_neighbour (f := stretchEnd M s)
      (fun i hi => stretchEnd_sub_one hM (hP' i hi) s) hP t a
  have hσj := side_eq_side_neighbour hσP hP t a
  set j := neighbour P t a with hj
  have hja : neighbour P (-t) j = a := neighbour_neighbour (mem_union_left _ ha) rfl
  have hjM : j ∉ M := fun hjM => by
    have hend : stretchEnd M (-t) (side t a) = j := (hends _).trans (stretchEnd_side hjM _)
    refine hne (finalType_side ha hend ?_ ?_).symm
    · rw [endParity, endParity, ← hPdef, ← hj, hja, ← hσj, decide_neg]
      generalize σ (side t a) = v
      generalize decide (t = 1) = b
      cases v <;> cases b <;> simp
    · intro hu
      rcases Int.units_eq_one_or t with rfl | rfl
      · rw [stretchEnd_side ha] at hu
        exact (hu.step hf).1 hjM
      · rw [neg_neg] at hend hja
        rw [hend] at hu
        exact (hu.step hf).1 (hja.symm ▸ ha)
  have hjsw : Switches σ j :=
    mem_switchSet.1 ((mem_union.1 (neighbour_mem hP t a)).resolve_left hjM)
  have hjt := side_switch hjsw (-t)
  rw [← hσj, decide_neg] at hjt
  refine ⟨hρ, ?_⟩
  by_cases hA : σ (side t a) = decide (t = 1)
  · rw [claim, if_pos hA, ← hPdef, ← hj]
    refine ⟨hjM, mem_downSet.2 ⟨hjsw, ?_⟩, fun h => (h hA).elim⟩
    rw [hA] at hjt
    simpa using hjt
  have hjup : j ∈ upSet σ := mem_upSet.2 ⟨hjsw, hjt.1 (Bool.eq_not_of_ne hA)⟩
  have hpend : endParity π σ M t a = π j := by rw [endParity, if_neg hA]
  have hjτ : j ∉ upSet τ := fun h => hne (by rw [hpend, hp j h, hρ])
  rw [claim, if_neg hA, ← hPdef, ← hj]
  have hσk := side_eq_side_neighbour hσP hP t j
  have hends' : ∀ s, stretchEnd M s (side t a) = stretchEnd M s (side (-t) (neighbour P t j)) := by
    intro s
    rw [hends, apply_side (stretchEnd_sub_one hM hjM s),
      ← apply_side (stretchEnd_sub_one hM hjM s) t]
    exact apply_side_neighbour (f := stretchEnd M s)
      (fun i hi => stretchEnd_sub_one hM (hP' i hi) s) hP t j
  set k := neighbour P t j with hk
  have hkj : neighbour P (-t) k = j :=
    neighbour_neighbour (mem_union_right _ (mem_switchSet.2 hjsw)) rfl
  have hjσ : σ (side t j) = decide (t = 1) := (side_switch hjsw t).2 (mem_upSet.1 hjup).2
  have hkM : k ∉ M := fun hkM => by
    have hend : stretchEnd M (-t) (side t a) = k := (hends' _).trans (stretchEnd_side hkM _)
    refine hne (finalType_side ha hend ?_ ?_).symm
    · rw [hpend, endParity, ← hPdef, hkj, if_neg]
      rw [← hσk, hjσ, decide_neg]
      cases decide (t = 1) <;> simp
    · intro hu
      rcases Int.units_eq_one_or t with rfl | rfl
      · rw [stretchEnd_side ha] at hu
        exact (((hu.step hf).2.resolve_left hjτ).step hf).1 hkM
      · rw [neg_neg] at hend hkj hja
        rw [hend] at hu
        have h₁ := (hu.step hf).2
        rw [← hPdef, hkj] at h₁
        exact ((h₁.resolve_left hjτ).step hf).1 (hja.symm ▸ ha)
  have hksw : Switches σ k :=
    mem_switchSet.1 ((mem_union.1 (neighbour_mem hP t j)).resolve_left hkM)
  refine ⟨hkM, mem_downSet.2 ⟨hksw, ?_⟩, fun _ => ⟨hjM, hjup, hjτ⟩⟩
  have hkt := side_switch hksw (-t)
  rw [← hσk, hjσ, decide_neg] at hkt
  simpa using hkt

/-- A function which changes only in `M` and at up switches of `τ` has the same value at a bad
end and at the claimed label. -/
private theorem BadEnd.apply_claim (hp : ∀ i ∈ upSet τ, π i = p) (hf : Follows τ σ M)
    (h : BadEnd π τ σ M p t a) {f : ZMod m → α}
    (hfc : ∀ i ∉ M, i ∉ upSet τ → f (i - 1) = f i) : f (side t a) = f (claim σ M t a) := by
  obtain ⟨-, hcM, hcd, hB⟩ := h.spec hp hf
  have hfP : ∀ i ∉ M ∪ switchSet σ, f (i - 1) = f i := fun i hi => by
    simp only [mem_union, not_or] at hi
    exact hfc i hi.1 fun hu =>
      hi.2 (mem_switchSet.2 (mem_upSet.1 (hf.mem_upSet_of_mem i hi.1 hu)).1)
  have hP : (M ∪ switchSet σ).Nonempty := ⟨a, mem_union_left _ h.1⟩
  have hstep := fun i => apply_side_neighbour hfP hP t i
  have hlast := apply_side (hfc _ hcM (notMem_upSet hf hcM hcd)) (-t)
  by_cases hA : σ (side t a) = decide (t = 1)
  · rw [claim, if_pos hA] at hlast ⊢
    rw [hstep, hlast]
  · obtain ⟨h₁, -, h₃⟩ := hB hA
    rw [claim, if_neg hA] at hlast ⊢
    rw [hstep, apply_side (hfc _ h₁ h₃), ← apply_side (hfc _ h₁ h₃) t, hstep, hlast]

/-- The label from which a down switch is claimed on one side. -/
private theorem BadEnd.eq_of_claim (hp : ∀ i ∈ upSet τ, π i = p) (hf : Follows τ σ M)
    (h : BadEnd π τ σ M p t a) :
    a = if neighbour (M ∪ switchSet σ) (-t) (claim σ M t a) ∈ M then
        neighbour (M ∪ switchSet σ) (-t) (claim σ M t a)
      else neighbour (M ∪ switchSet σ) (-t)
        (neighbour (M ∪ switchSet σ) (-t) (claim σ M t a)) := by
  have haP : a ∈ M ∪ switchSet σ := mem_union_left _ h.1
  by_cases hA : σ (side t a) = decide (t = 1)
  · rw [claim, if_pos hA, neighbour_neighbour haP rfl, if_pos h.1]
  · obtain ⟨h₁, h₂, -⟩ := (h.spec hp hf).2.2.2 hA
    rw [claim, if_neg hA, neighbour_neighbour
      (mem_union_right _ (mem_switchSet.2 (mem_upSet.1 h₂).1)) rfl,
      if_neg h₁, neighbour_neighbour haP rfl]

/-- No down switch is claimed from both sides. -/
private theorem BadEnd.claim_ne (hp : ∀ i ∈ upSet τ, π i = p) (hf : Follows τ σ M)
    (h : BadEnd π τ σ M p 1 a) {b : ZMod m} (h' : BadEnd π τ σ M p (-1) b) :
    claim σ M 1 a ≠ claim σ M (-1) b := fun he => by
  obtain ⟨hρ, hcM, hcd, hB⟩ := h.spec hp hf
  obtain ⟨hρ', -, -, hB'⟩ := h'.spec hp hf
  have hM : M.Nonempty := ⟨a, h.1⟩
  have hj := notMem_upSet hf hcM hcd
  have hup : HasUp τ M a := by
    by_contra hno
    have hb : stretchEnd M (-1) (side 1 a) = b := by
      rw [h.apply_claim hp hf (fun i hi _ => stretchEnd_sub_one hM hi _), he,
        ← h'.apply_claim hp hf (fun i hi _ => stretchEnd_sub_one hM hi _),
        stretchEnd_side h'.1]
    have hne := h.2
    have hne' := h'.2
    rw [hρ] at hne
    rw [hρ'] at hne'
    refine h.2 (finalType_side h.1 hb ?_ (by rwa [stretchEnd_side h.1])).symm
    revert hne hne'
    cases endParity π σ M 1 a <;> cases endParity π σ M (-1) b <;> cases p <;> simp
  -- climb the stretch from `a`
  have hj' : HasUp τ M (claim σ M 1 a) := by
    by_cases hA : σ (side 1 a) = decide ((1 : ℤˣ) = 1)
    · rw [claim, if_pos hA] at hj ⊢
      exact (hup.step hf).2.resolve_left hj
    · obtain ⟨-, -, h₃⟩ := hB hA
      rw [claim, if_neg hA] at hj ⊢
      exact (((hup.step hf).2.resolve_left h₃).step hf).2.resolve_left hj
  rw [he] at hj'
  have hbP : b ∈ M ∪ switchSet σ := mem_union_left _ h'.1
  by_cases hA : σ (side (-1) b) = decide ((-1 : ℤˣ) = 1)
  · rw [claim, if_pos hA] at hj'
    have h₁ := (hj'.step hf).1
    have e := neighbour_neighbour hbP (rfl : neighbour (M ∪ switchSet σ) (-1) b = _)
    rw [neg_neg] at e
    rw [e] at h₁
    exact h₁ h'.1
  · obtain ⟨-, h₂, h₃⟩ := hB' hA
    rw [claim, if_neg hA] at hj'
    have h₁ := (hj'.step hf).2
    have e := neighbour_neighbour hbP (rfl : neighbour (M ∪ switchSet σ) (-1) b = _)
    have e' := neighbour_neighbour (mem_union_right _ (mem_switchSet.2 (mem_upSet.1 h₂).1))
      (rfl : neighbour (M ∪ switchSet σ) (-1) (neighbour (M ∪ switchSet σ) (-1) b) = _)
    rw [neg_neg] at e e'
    rw [e'] at h₁
    have h₅ := ((h₁.resolve_left h₃).step hf).1
    rw [e] at h₅
    exact h₅ h'.1

variable {V : Type*} [Fintype V] {Γ : LabelledGraph V m} {G : Type*} [Fintype G]
  {S : Finset (ZMod m)} {q : Bool}

open scoped Classical in
/-- **The last lift.** If the up switches of `τ` have one parity, as have its down switches, a
type following it off `M` fails on labels holding `M`, and the edges leaving `M` end at up
switches of `τ`, then some type fails on `M`, periodic whenever the data are. -/
theorem Fails.exists_fails_of_follows (h : Γ.Fails G σ S) (hMS : M ⊆ S) (hM : M.Nonempty)
    (hf : Follows τ σ M) (hU : ∀ i ∈ upSet τ, Γ.parity i = p)
    (hD : ∀ i ∈ downSet τ, Γ.parity i = q)
    (hexit : ∀ d : GraphDart V m, d.2 ∈ M → (Γ.edge d).2 ∈ M ∨ (Γ.edge d).2 ∈ upSet τ) :
    ∃ ρ, Γ.Fails G ρ M ∧ ∀ k : ZMod m, Function.Periodic Γ.parity k → Function.Periodic τ k →
      Function.Periodic σ k → (∀ i, i + k ∈ M ↔ i ∈ M) → Function.Periodic ρ k := by
  set π := Γ.parity
  set ρ := finalType π τ σ M p with hρdef
  refine ⟨ρ, h.lift hMS (fun i hi => by_contra fun hn => hi (finalType_sub_one hM hn)) ?_,
    fun k hπ hτ hσ hMk c => ?_⟩
  swap
  · -- periodicity
    set P := M ∪ switchSet σ with hPdef
    have hPk : ∀ i, i + k ∈ P ↔ i ∈ P := fun i => by
      rw [hPdef, mem_union, mem_union, hMk, add_mem_switchSet hσ]
    have hend : ∀ t c, stretchEnd M t (c + k) = stretchEnd M t c + k := fun t c => by
      unfold stretchEnd
      split_ifs
      · exact firstPoint_add hMk _ _
      · rw [add_right_comm]; exact firstPoint_add hMk _ _
    have hpar : ∀ t a, endParity π σ M t (a + k) = endParity π σ M t a := fun t a => by
      simp only [endParity, ← hPdef, side_add, neighbour_add hPk, hσ _, hπ _]
    have hup : ∀ a, HasUp τ M (a + k) ↔ HasUp τ M a := fun a => by
      simp [HasUp, add_right_comm a k, hMk, switches_add hτ, hτ _]
    simp only [hρdef, finalType, hend, hpar, hup]
  intro R x hx
  -- darts of the region
  have hkeep : ∀ d, d ∈ Γ.touching M → d.2 ∉ M → d.2 ∈ upSet τ := fun d hd hn => by
    have he := (Γ.mem_touching.1 hd).resolve_left hn
    have := hexit _ he
    rw [Γ.edge_edge] at this
    exact this.resolve_left hn
  have hconst : ∀ d : GraphDart V m, d.2 ∉ M →
      ρ (Γ.after d).2 = ρ d.2 ∧ ρ (Γ.before d).2 = ρ d.2 := fun d hd => by
    cases hs : Γ.sign d.1 <;>
      simp [after, before, hs, hρdef, finalType_sub_one (π := π) (τ := τ) (σ := σ) (p := p) hM hd]
  -- the two ends are not both honest
  have hhonest : ∀ c c' d, c.1 = d.1 → c'.1 = (Γ.edge d).1 → R.region c = x → R.region c' = x →
      ρ c.2 = π d.2 → ρ c'.2 = π (Γ.edge d).2 → False := fun c c' d h₁ h₂ hc hc' e₁ e₂ => by
    have := hx.2 c c' hc hc'
    simp only [value, h₁, h₂, e₁, e₂] at this
    exact Γ.parity_rule d this
  set E : Finset (V × ℤˣ × ZMod m) :=
    {e | BadEnd π τ σ M p e.2.1 e.2.2 ∧ R.region (e.1, side e.2.1 e.2.2) = x} with hE
  set EA : Finset (V × ℤˣ × ZMod m) :=
    {e ∈ E | σ (side e.2.1 e.2.2) = decide (e.2.1 = 1)} with hEA
  set EB : Finset (V × ℤˣ × ZMod m) :=
    {e ∈ E | ¬ σ (side e.2.1 e.2.2) = decide (e.2.1 = 1)} with hEB
  -- falling sides
  have hfall : (R.fallSides σ x).card ≤ EA.card := by
    let g : V × ℤˣ × ZMod m → GraphDart V m := fun e =>
      if Γ.sign e.1 = decide (e.2.1 = 1) then (e.1, e.2.2) else Γ.edge (e.1, e.2.2)
    refine (card_le_card fun d hd => ?_).trans (card_image_le (s := EA) (f := g))
    simp only [Regions.fallSides, mem_filter] at hd
    obtain ⟨hdK, hdx, hT, hF⟩ := hd
    have hdx' : R.region (Γ.before (Γ.edge d)) = x := (R.region_side d).symm.trans hdx
    have hlazy : ∀ {e : GraphDart V m}, e ∈ Γ.touching M → ∀ c, e.2 ∉ M → c = ρ e.2 →
        c = π e.2 := fun he c hn hc => by
      rw [hc, hU _ (hkeep _ he hn)]
      exact finalType_of_mem_upSet hM hn (hkeep _ he hn)
    by_cases hh : ρ (Γ.after d).2 = π d.2
    · have hh' : ρ (Γ.before (Γ.edge d)).2 ≠ π (Γ.edge d).2 :=
        hhonest (Γ.after d) (Γ.before (Γ.edge d)) d rfl rfl hdx hdx' hh
      have heM : (Γ.edge d).2 ∈ M := by
        by_contra hn
        exact hh' (hlazy ((Γ.edge_mem_touching d).2 hdK) _ hn (hconst _ hn).2)
      set t : ℤˣ := if Γ.sign (Γ.edge d).1 then -1 else 1 with ht
      have hc : Γ.before (Γ.edge d) = ((Γ.edge d).1, side t (Γ.edge d).2) := by
        cases hs : Γ.sign (Γ.edge d).1 <;> simp [ht, before, hs]
      have hdec : decide (t = 1) = !Γ.sign (Γ.edge d).1 := by
        cases hs : Γ.sign (Γ.edge d).1 <;> simp [ht, hs]
      rw [hc] at hh' hdx' hF
      have hσt : σ (side t (Γ.edge d).2) = decide (t = 1) := by
        revert hF
        rw [hdec, value]
        cases Γ.sign (Γ.edge d).1 <;> cases σ (side t (Γ.edge d).2) <;> simp
      refine mem_image.2 ⟨((Γ.edge d).1, t, (Γ.edge d).2), ?_, ?_⟩
      · simp only [hEA, hE, mem_filter, mem_univ, true_and]
        exact ⟨⟨⟨heM, by rw [endParity, if_pos hσt]; exact Ne.symm hh'⟩, hdx'⟩, hσt⟩
      · simp [g, hdec, Γ.edge_edge]
    · have hdM : d.2 ∈ M := by
        by_contra hn
        exact hh (hlazy hdK _ hn (hconst _ hn).1)
      set t : ℤˣ := if Γ.sign d.1 then 1 else -1 with ht
      have hc : Γ.after d = (d.1, side t d.2) := by
        cases hs : Γ.sign d.1 <;> simp [ht, after, hs]
      have hdec : decide (t = 1) = Γ.sign d.1 := by
        cases hs : Γ.sign d.1 <;> simp [ht, hs]
      rw [hc] at hh hdx hT
      have hσt : σ (side t d.2) = decide (t = 1) := by
        revert hT
        rw [hdec, value]
        cases Γ.sign d.1 <;> cases σ (side t d.2) <;> simp
      refine mem_image.2 ⟨(d.1, t, d.2), ?_, ?_⟩
      · simp only [hEA, hE, mem_filter, mem_univ, true_and]
        exact ⟨⟨⟨hdM, by rw [endParity, if_pos hσt]; exact Ne.symm hh⟩, hdx⟩, hσt⟩
      · simp [g, hdec]
  -- removed endpoints
  have hoff : ∀ d : GraphDart V m, d ∉ Γ.touching M → d.2 ∉ M ∧ (Γ.edge d).2 ∉ M :=
    fun d hd => by simpa using hd
  have hremoved : ∀ (v : V) (i : ZMod m), i ∉ M → i ∉ upSet τ →
      R.region (v, i - 1) = R.region (v, i) ∧ (v, i) ∉ Γ.touching M := fun v i hi hu => by
    have hd : (v, i) ∉ Γ.touching M := fun hd => hu (hkeep _ hd hi)
    have h' := R.region_removed _ hd
    cases hs : Γ.sign v <;> simp [after, before, hs] at h' <;> simp [h', hd]
  set B : Finset (GraphDart V m) :=
    {d ∈ R.badEnds σ x | if σ d.2 then ρ d.2 ≠ π d.2 else ρ d.2 ≠ p} with hB
  have hbad : (R.badEnds σ x).card ≤ 2 * B.card := by
    refine (card_le_card (t := B ∪ B.image Γ.edge) fun d hd => ?_).trans
      ((card_union_le _ _).trans (by have := card_image_le (s := B) (f := Γ.edge); omega))
    have hd' := hd
    simp only [Regions.badEnds, mem_filter, mem_univ, true_and] at hd'
    obtain ⟨hdK, hdx, hsw, hsw', hval⟩ := hd'
    have hex : Γ.edge d ∈ R.badEnds σ x := by
      simp only [Regions.badEnds, mem_filter, mem_univ, true_and]
      simp only [Γ.edge_mem_touching, Bad, Γ.edge_edge, R.region_after_edge hdK]
      exact ⟨hdK, hdx, hsw', hsw, hval.symm⟩
    obtain ⟨hn, hn'⟩ := hoff d hdK
    by_contra hne
    simp only [hB, mem_union, mem_filter, mem_image, not_or, not_exists, not_and] at hne
    have h₁ := hne.1 hd
    have h₂ := fun h => hne.2 (Γ.edge d) ⟨hex, h⟩ (Γ.edge_edge d)
    rw [← hval] at h₂
    cases hv : σ d.2 <;> simp only [hv, if_true, Bool.false_eq_true, if_false, not_not] at h₁ h₂
    · have key := hx.2 (Γ.after d) (Γ.after (Γ.edge d)) hdx
        ((R.region_after_edge hdK).trans hdx)
      have hq : ∀ i, i ∉ M → Switches σ i → σ i = false → π i = q := fun i hi hs hv =>
        hD i (hf.mem_downSet_of_mem i hi (mem_downSet.2 ⟨hs, hv⟩))
      have hq₁ := hq _ hn hsw hv
      have hq₂ := hq _ hn' hsw' (hval ▸ hv)
      have hpr := Γ.parity_rule d
      simp only [value, (hconst _ hn).1, (hconst _ hn').1,
        show (Γ.after d).1 = d.1 from rfl,
        show (Γ.after (Γ.edge d)).1 = (Γ.edge d).1 from rfl] at key
      rw [h₁] at key
      rw [show ρ (Γ.edge d).2 = p from of_not_not h₂] at key
      rw [show Γ.parity d.2 = q from hq₁, show Γ.parity (Γ.edge d).2 = q from hq₂] at hpr
      revert key hpr
      cases (Γ.sign d.1) <;> cases (Γ.sign (Γ.edge d).1) <;> cases p <;> cases q <;> simp
    · exact hhonest (Γ.after d) (Γ.after (Γ.edge d)) d rfl rfl hdx
        ((R.region_after_edge hdK).trans hdx) ((hconst _ hn).1.trans h₁)
        ((hconst _ hn').1.trans (of_not_not h₂))
  set BU : Finset (GraphDart V m) := {d ∈ B | σ d.2 = true} with hBU
  set BD : Finset (GraphDart V m) := {d ∈ B | ¬ σ d.2 = true} with hBD
  have hBup : BU.card ≤ EB.card := by
    refine (card_le_card fun d hd => ?_).trans (card_image_le (s := EB)
      (f := fun e => (e.1, neighbour (M ∪ switchSet σ) e.2.1 e.2.2)))
    simp only [hBU, hB, mem_filter, Regions.badEnds, mem_univ, true_and] at hd
    obtain ⟨⟨⟨hdK, hdx, hsw, -⟩, hdis⟩, hv⟩ := hd
    rw [if_pos hv] at hdis
    obtain ⟨hn, -⟩ := hoff d hdK
    have hnu : d.2 ∉ upSet τ := fun hu => hdis (by
      rw [hU _ hu]; exact finalType_of_mem_upSet hM hn hu)
    obtain ⟨s, hs⟩ := hf.extremal _ hn (mem_upSet.2 ⟨hsw, hv⟩) hnu
    set a := neighbour (M ∪ switchSet σ) s d.2 with ha
    have had : neighbour (M ∪ switchSet σ) (-s) a = d.2 :=
      neighbour_neighbour (mem_union_right _ (mem_switchSet.2 hsw)) rfl
    have hfd : ∀ {β : Type} (f : ZMod m → β), (∀ i ∉ M, i ∉ upSet τ → f (i - 1) = f i) →
        f (side (-s) a) = f d.2 := fun f hfc => by
      rw [← apply_side (hfc _ hn hnu) s]
      refine (apply_side_neighbour (P := M ∪ switchSet σ) (fun i hi => ?_)
        ⟨a, mem_union_left _ hs⟩ s d.2).symm
      simp only [mem_union, not_or] at hi
      exact hfc i hi.1 fun hu =>
        hi.2 (mem_switchSet.2 (mem_upSet.1 (hf.mem_upSet_of_mem i hi.1 hu)).1)
    have hσa : σ (side (-s) a) ≠ decide (-s = 1) := by
      have h₁ := side_eq_side_neighbour (τ := σ) (P := M ∪ switchSet σ) subset_union_right
        ⟨a, mem_union_left _ hs⟩ s d.2
      rw [(side_switch hsw s).2 hv, ← ha] at h₁
      rw [← h₁, decide_neg]
      cases decide (s = 1) <;> simp
    have hregion : R.region (d.1, side (-s) a) = x := by
      have h₁ := hremoved d.1
      have h₂ : decide (R.region (d.1, side (-s) a) = x) = decide (R.region (d.1, d.2) = x) :=
        hfd (fun i => decide (R.region (d.1, i) = x)) fun i hi hu => by rw [(h₁ i hi hu).1]
      have h₃ : R.region (d.1, d.2) = x := by
        rw [← hdx]
        cases hs : Γ.sign d.1 <;> simp [after, hs, (h₁ _ hn hnu).1]
      simpa [h₃] using h₂
    refine mem_image.2 ⟨(d.1, -s, a), ?_, by simp [had]⟩
    simp only [hEB, hE, mem_filter, mem_univ, true_and]
    refine ⟨⟨⟨hs, ?_⟩, hregion⟩, hσa⟩
    rw [endParity, if_neg hσa, had,
      hfd (finalType π τ σ M p) fun i hi _ => finalType_sub_one hM hi]
    exact Ne.symm hdis
  -- the claimed downs
  have hclaim : E.card ≤ ({d ∈ R.downEnds σ x | ρ d.2 = p} : Finset _).card := by
    refine card_le_card_of_injOn (fun e => (e.1, claim σ M e.2.1 e.2.2)) (fun e he => ?_) ?_
    · simp only [hE, mem_coe, mem_filter, mem_univ, true_and] at he
      obtain ⟨hbe, hreg⟩ := he
      obtain ⟨hρp, hcM, hcd, -⟩ := hbe.spec hU hf
      have hcu := notMem_upSet hf hcM hcd
      obtain ⟨h₁, h₂⟩ := hremoved e.1 _ hcM hcu
      have hreg' := hbe.apply_claim hU hf (f := fun i => R.region (e.1, i))
        fun i hi hu => (hremoved e.1 i hi hu).1
      have hρc := hbe.apply_claim hU hf (f := ρ) fun i hi _ => finalType_sub_one hM hi
      simp only [Regions.downEnds, mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨⟨h₂, ?_, mem_downSet.1 hcd⟩, hρc.symm.trans hρp⟩
      cases hs : Γ.sign e.1 <;> simp [after, hs, h₁, ← hreg', hreg]
    · rintro ⟨v, t, a⟩ he ⟨v', t', a'⟩ he' heq
      simp only [hE, mem_coe, mem_filter, mem_univ, true_and] at he he'
      simp only [Prod.mk.injEq] at heq ⊢
      refine ⟨heq.1, ?_⟩
      by_cases ht : t = t'
      · subst ht
        exact ⟨rfl, by rw [he.1.eq_of_claim hU hf, he'.1.eq_of_claim hU hf, heq.2]⟩
      · exfalso
        rcases Int.units_eq_one_or t with rfl | rfl <;>
          rcases Int.units_eq_one_or t' with rfl | rfl
        exacts [ht rfl, he.1.claim_ne hU hf he'.1 heq.2, he'.1.claim_ne hU hf he.1 heq.2.symm,
          ht rfl]
  have hBdown : BD.card ≤ ({d ∈ R.downEnds σ x | ¬ ρ d.2 = p} : Finset _).card := by
    refine card_le_card fun d hd => ?_
    simp only [hBD, hB, mem_filter, Regions.badEnds, mem_univ, true_and] at hd
    obtain ⟨⟨⟨hdK, hdx, hsw, -⟩, hdis⟩, hv⟩ := hd
    rw [if_neg hv] at hdis
    simp only [Regions.downEnds, mem_filter, mem_univ, true_and]
    exact ⟨⟨hdK, hdx, hsw, by simpa using hv⟩, hdis⟩
  have h₁ : EA.card + EB.card = E.card := card_filter_add_card_filter_not (s := E) _
  have h₂ : BU.card + BD.card = B.card := card_filter_add_card_filter_not (s := B) _
  have h₃ := card_filter_add_card_filter_not (s := R.downEnds σ x) (fun d => ρ d.2 = p)
  omega

end LabelledGraph

end Canon
