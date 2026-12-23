/-
Surfaces with closed seams up to fringe moves.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SeamedDisc
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.SeamFolding
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Closed seams up to fringe moves

Between ends without marks two connected surfaces without dots are related by fringe moves exactly
if they have the same Euler characteristic and, in every cyclic group, heights with the same values
at the ends.

Folding leads to a surface whose regions lie in a row or in a cycle.  In a row they are told apart
by an integral height, whose values small seams widen to any interval; in a cycle by a height in the
cyclic group with as many elements.  So two surfaces with the same heights fold to surfaces with the
same regions and seams.

## Main definitions and results

* `FurtherTheory.Fringe.IsLadder`: surfaces whose regions are told apart by a height.
* `FurtherTheory.Fringe.exists_isLadder_int`, `Fringe.exists_isLadder_zmod`: folded surfaces.
* `FurtherTheory.Fringe.related_iff_circles`: the criterion.
-/

noncomputable section

open scoped Classical

open CategoryTheory Sum Function Relation ClarkMorrisonWalker LocalPicture DisorientedSurface

namespace FurtherTheory.Fringe

variable {S T : DisorientedSmoothing} {A : Type} [AddCommGroupWithOne A]

/-- Functions on the regions of two surfaces have the same values at the circles of the ends. -/
def SameEnds {Y Y' : DisorientedSurface S T} (h : Y.Region → A) (h' : Y'.Region → A) : Prop :=
  (∀ c, h (Y.regionOf (inl c)) = h' (Y'.regionOf (inl c))) ∧
    ∀ c, h (Y.regionOf (inr (inl c))) = h' (Y'.regionOf (inr (inl c)))

/-- A height on one surface gives one on another, if this has all boundary values of the first. -/
theorem exists_sameEnds [IsEmpty (EndMark S T)] {Y Y' : DisorientedSurface S T}
    (H : ∀ a b, HasHeight (A := A) Y a b → HasHeight Y' a b) {h : Y.Region → A}
    (hh : IsHeight Y h) : ∃ h' : Y'.Region → A, IsHeight Y' h' ∧ SameEnds h h' := by
  obtain ⟨h', hh', ⟨h₁, -⟩, h₂, -⟩ := H (Sum.elim (fun c => h (Y.regionOf (inl c))) fun _ => 0)
    (Sum.elim (fun c => h (Y.regionOf (inr (inl c)))) fun _ => 0)
    ⟨h, hh, ⟨fun _ => rfl, fun m => isEmptyElim (α := EndMark S T) (inl m)⟩, fun _ => rfl,
      fun m => isEmptyElim (α := EndMark S T) (inr m)⟩
  exact ⟨h', hh', fun c => (h₁ c).symm, fun c => (h₂ c).symm⟩

/-- Two heights on a connected surface differ by a constant. -/
theorem sub_eq_sub {Y : DisorientedSurface S T} [Subsingleton Y.Component] {h h' : Y.Region → A}
    (hh : IsHeight Y h) (hh' : IsHeight Y h') (r r' : Y.Region) : h r - h' r = h r' - h' r' :=
  congrArg (Quot.lift (fun r => h r - h' r) (by
    rintro _ _ ⟨z, rfl, rfl⟩
    rw [hh z, hh' z, add_sub_add_right_eq_sub])) (Subsingleton.elim (Y.compOf r) (Y.compOf r'))

/-- In a connected folded surface seams lead up or down from each region to each other. -/
theorem reflTransGen_or {M : DisorientedSurface S T} [Subsingleton M.Component]
    (hi : ∀ b, Injective fun w => M.regionOf (inr (inr (w, b)))) (r r' : M.Region) :
    ReflTransGen M.Adjacent r r' ∨ ReflTransGen M.Adjacent r' r := by
  have h : EqvGen M.Adjacent r r' :=
    Quot.eqvGen_exact (Subsingleton.elim (M.compOf r) (M.compOf r'))
  have hr : Relator.RightUnique M.Adjacent := by
    rintro _ _ _ ⟨z, rfl, rfl⟩ ⟨z', h, rfl⟩
    rw [hi true h]
  have hl : Relator.RightUnique (swap M.Adjacent) := by
    rintro _ _ _ ⟨z, rfl, rfl⟩ ⟨z', rfl, h⟩
    rw [hi false h]
  induction h with
  | rel _ _ h => exact .inl (.single h)
  | refl => exact .inl .refl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' =>
    rcases ih with ih | ih <;> rcases ih' with ih' | ih'
    · exact .inl (ih.trans ih')
    · exact (ReflTransGen.total_of_right_unique hl ih.swap ih'.swap).symm.imp (·.swap) (·.swap)
    · exact ReflTransGen.total_of_right_unique hr ih ih'
    · exact .inr (ih'.trans ih)

/-- A surface without dots whose regions are told apart by a height `k`, with exactly one seam
between any two regions whose heights differ by one. -/
structure IsLadder (M : DisorientedSurface S T) (k : M.Region → A) : Prop where
  /-- There are no dots. -/
  dots : ∀ r, M.dots r = 0
  /-- The function is a height. -/
  isHeight : IsHeight M k
  /-- It tells the regions apart. -/
  injective : Injective k
  /-- At most one fringe points into each region. -/
  seam_injective : Injective fun z => M.regionOf (inr (inr (z, true)))
  /-- There is a seam between regions whose heights differ by one. -/
  adjacent : ∀ r r', k r = k r' + 1 → M.Adjacent r r'

/-- The seams of such a surface are given by the regions at their fringes. -/
def IsLadder.seamEquiv {M : DisorientedSurface S T} {k : M.Region → A} (h : IsLadder M k) :
    M.Seam ≃ {r // ∃ r', k r = k r' + 1} :=
  .ofBijective (fun z => ⟨M.regionOf (inr (inr (z, true))), _, h.isHeight z⟩)
    ⟨fun _ _ e => h.seam_injective (congrArg Subtype.val e), fun ⟨r, r', hr⟩ => by
      obtain ⟨z, hz, -⟩ := h.adjacent r r' hr
      exact ⟨z, Subtype.ext hz.symm⟩⟩

/-- Such connected surfaces are related by fringe moves if their heights have the same values, in
all and at the ends, and the Euler characteristics agree. -/
theorem IsLadder.related [IsEmpty (EndMark S T)] {M M' : DisorientedSurface S T}
    [Subsingleton M.Component] {k : M.Region → A} {k' : M'.Region → A} (h : IsLadder M k)
    (h' : IsLadder M' k') (hr : Set.range k = Set.range k') (he : SameEnds k k')
    (hχ : M.eulerChar = M'.eulerChar) :
    Related (DisorientedCobordism.mk M) (DisorientedCobordism.mk M') := by
  let eR : M.Region ≃ M'.Region := (Equiv.ofInjective k h.injective).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective k' h'.injective).symm)
  have hR : ∀ r, k' (eR r) = k r := fun r => Equiv.apply_ofInjective_symm h'.injective _
  have hR' : ∀ r, (∃ r', k r = k r' + 1) ↔ ∃ r', k' (eR r) = k' r' + 1 := fun r => by
    simp only [← eR.exists_congr_right, hR]
  let eZ : M.Seam ≃ M'.Seam := h.seamEquiv.trans ((eR.subtypeEquiv hR').trans h'.seamEquiv.symm)
  have hz : ∀ z, M'.regionOf (inr (inr (eZ z, true))) = eR (M.regionOf (inr (inr (z, true)))) :=
    fun z => congrArg Subtype.val (h'.seamEquiv.apply_symm_apply
      (eR.subtypeEquiv hR' (h.seamEquiv z)))
  refine related_of_equiv h.dots h'.dots eZ eR ?_ hχ
  rintro (c | c | ⟨z, _ | _⟩) <;> refine h'.injective ((hR _).trans ?_)
  · exact he.1 c
  · exact he.2 c
  · refine add_right_cancel ((h.isHeight z).symm.trans (Eq.trans ?_ (h'.isHeight (eZ z))))
    rw [hz, hR]
  · exact (hR _).symm.trans (congrArg k' (hz z).symm)

section folded

variable {Y M : DisorientedSurface S T} {φ : Y.Seam → M.Seam} {κ : Y.Region → M.Region}
  (hκ : Surjective κ)
  (hp : ∀ p, M.regionOf (Sum.map id (Sum.map id (Prod.map φ id)) p) = κ (Y.regionOf p))

include hκ hp

/-- A surface with merged regions is connected if the first is. -/
theorem subsingleton_component_of_surjective [Subsingleton Y.Component] :
    Subsingleton M.Component := by
  let f : Y.Component → M.Component := Quot.lift (fun r => M.compOf (κ r)) (by
    rintro _ _ ⟨z, rfl, rfl⟩
    rw [← hp, ← hp]
    exact Quot.sound ⟨φ z, rfl, rfl⟩)
  have hf : Surjective f := Quot.ind fun r => by
    obtain ⟨r, rfl⟩ := hκ r
    exact ⟨Y.compOf r, rfl⟩
  exact hf.subsingleton

omit hκ in
/-- Heights on a connected surface descend to merged regions. -/
theorem exists_height_comp [Subsingleton Y.Component]
    (hM : Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk M))
    [IsEmpty (EndMark S T)] {h : Y.Region → A} (hh : IsHeight Y h) :
    ∃ k : M.Region → A, IsHeight M k ∧ ∀ r, k (κ r) = h r := by
  obtain ⟨k, hk, -⟩ := exists_sameEnds (fun a b => (cobordismHasHeight_iff hM).1) hh
  have hk' : IsHeight Y fun r => k (κ r) := fun z =>
    (congrArg k (hp _)).symm.trans ((hk (φ z)).trans
      (congrArg (k · + 1) (hp (inr (inr (z, false))))))
  rcases isEmpty_or_nonempty Y.Region with hY | ⟨⟨r₀⟩⟩
  · exact ⟨k, hk, isEmptyElim⟩
  · refine ⟨fun r => k r - (k (κ r₀) - h r₀), fun z => ?_, fun r => ?_⟩
    · beta_reduce
      rw [hk z, sub_add_eq_add_sub]
    · beta_reduce
      rw [← sub_eq_sub hk' hh r r₀, sub_sub_cancel]

end folded

/-- In a connected folded surface integral heights tell the regions apart. -/
theorem isLadder_of_int {M : DisorientedSurface S T} [Subsingleton M.Component]
    (hd : ∀ r, M.dots r = 0) (hi : ∀ b, Injective fun w => M.regionOf (inr (inr (w, b))))
    {k : M.Region → ℤ} (hk : IsHeight M k) : IsLadder M k := by
  have hlt : ∀ {r r'}, ReflTransGen M.Adjacent r r' → r = r' ∨ k r' < k r := fun h => by
    induction h with
    | refl => exact .inl rfl
    | tail _ h ih =>
      obtain ⟨z, rfl, rfl⟩ := h
      have := hk z
      rcases ih with rfl | ih <;> right <;> omega
  have hinj : Injective k := fun r r' h => by
    rcases reflTransGen_or hi r r' with h' | h' <;> rcases hlt h' with e | e
    exacts [e, absurd h e.ne', e.symm, absurd h e.ne]
  refine ⟨hd, hk, hinj, hi true, fun r r' h => ?_⟩
  rcases reflTransGen_or hi r r' with h' | h'
  · rcases h'.cases_head with rfl | ⟨c, hc, hc'⟩
    · omega
    · obtain ⟨z, rfl, rfl⟩ := hc
      have := hk z
      rw [hinj (show k r' = k (M.regionOf (inr (inr (z, false)))) by omega)]
      exact ⟨z, rfl, rfl⟩
  · rcases hlt h' with rfl | e <;> omega

/-- **A small seam added**: this is a fringe move. -/
theorem related_withSeamedDisc (Y : DisorientedSurface S T) (r : Y.Region) (b : Bool) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk (Y.withSeamedDisc r b)) :=
  .symm _ _ ((Pair.seamDisc b).related (Y.puncture_comp_seamDisc r b)
    (Y.puncture_comp_disc r))

section widen

variable {Y : DisorientedSurface S T} {h : Y.Region → ℤ}

variable (h) in
/-- Fringe moves lead to a connected surface that has a height with the given values in all, and at
the ends those of `h`. -/
def Reaches (H : Set ℤ) : Prop :=
  ∃ (M : DisorientedSurface S T) (k : M.Region → ℤ),
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk M) ∧ (∀ r, M.dots r = 0) ∧
      Subsingleton M.Component ∧ IsHeight M k ∧ SameEnds h k ∧ Set.range k = H

/-- A small seam adds a value next to a given one. -/
theorem Reaches.insert {H : Set ℤ} (hH : Reaches h H) {x : ℤ} (hx : x ∈ H) (b : Bool) :
    Reaches h (insert (x + if b then 1 else -1) H) := by
  obtain ⟨M, k, hM, hd, hM₁, hk, ⟨he, he'⟩, rfl⟩ := hH
  obtain ⟨r, rfl⟩ := hx
  let N := M.withSeamedDisc r b
  let k' : N.Region → ℤ := fun q => q.elim (k r + if b then 1 else -1) k
  have hN : ∀ r', N.compOf (some r') = N.compOf (some r) := fun r' =>
    congrArg (Quot.lift (fun r => N.compOf (some r)) (by
      rintro _ _ ⟨z, rfl, rfl⟩
      exact Quot.sound ⟨inl z, rfl, rfl⟩)) (Subsingleton.elim (M.compOf r') (M.compOf r))
  have hN' : ∀ q, N.compOf q = N.compOf (some r) := by
    rintro (_ | r')
    · cases b
      · exact (Quot.sound ⟨inr (), rfl, rfl⟩).symm
      · exact Quot.sound ⟨inr (), rfl, rfl⟩
    · exact hN r'
  refine ⟨N, k', .trans _ _ _ hM (related_withSeamedDisc M r b), ?_, ⟨Quot.ind fun q => Quot.ind
    fun q' => (hN' q).trans (hN' q').symm⟩, ?_, ⟨he, he'⟩, ?_⟩
  · rintro (_ | r')
    exacts [rfl, hd r']
  · rintro (z | _)
    · exact hk z
    · cases b
      · show k r = k r + -1 + 1
        ring
      · rfl
  · exact Set.ext fun x => (Option.exists (p := fun q => k' q = x)).trans (or_congr_left eq_comm)

/-- Small seams above and below one of its regions widen the values of a height. -/
theorem reaches_Icc [Subsingleton Y.Component] (hd : ∀ r, Y.dots r = 0) (hh : IsHeight Y h)
    (r : Y.Region) {a b : ℤ} (ha : ∀ r, a ≤ h r) (hb : ∀ r, h r ≤ b) : Reaches h (Set.Icc a b) := by
  have h₁ : ∀ i : ℕ, Reaches h (Set.range h ∪ Set.Icc (h r) (h r + i)) := fun i => by
    induction i with
    | zero => exact ⟨Y, h, .refl _, hd, inferInstance, hh, ⟨fun _ => rfl, fun _ => rfl⟩, by simp⟩
    | succ i ih =>
      convert ih.insert (x := h r + i) (.inr ⟨by omega, le_rfl⟩) true using 1
      ext x
      by_cases hx : x ∈ Set.range h
      · simp [hx]
      · simp only [Set.mem_union, hx, Set.mem_Icc, Set.mem_insert_iff, false_or, if_true]
        omega
  have h₂ : ∀ i j : ℕ, Reaches h (Set.range h ∪ Set.Icc (h r - j) (h r + i)) := fun i j => by
    induction j with
    | zero => simpa using h₁ i
    | succ j ih =>
      convert ih.insert (x := h r - j) (.inr ⟨le_rfl, by omega⟩) false using 1
      ext x
      by_cases hx : x ∈ Set.range h
      · simp [hx]
      · simp only [Set.mem_union, hx, Set.mem_Icc, Set.mem_insert_iff, false_or,
          Bool.false_eq_true, if_false]
        omega
  have h₃ := h₂ (b - h r).toNat (h r - a).toNat
  rwa [Int.toNat_of_nonneg (sub_nonneg.2 (hb r)), Int.toNat_of_nonneg (sub_nonneg.2 (ha r)),
    sub_sub_cancel, add_sub_cancel, Set.union_eq_right.2 (Set.range_subset_iff.2 fun r =>
      Set.mem_Icc.2 ⟨ha r, hb r⟩)] at h₃

end widen

/-- An integral height with any bounds leads to a surface with one region for each value between
them. -/
theorem exists_isLadder_int [IsEmpty (EndMark S T)] {Y : DisorientedSurface S T} {h : Y.Region → ℤ}
    [Subsingleton Y.Component] (hd : ∀ r, Y.dots r = 0) (hh : IsHeight Y h) (r : Y.Region) {a b : ℤ}
    (ha : ∀ r, a ≤ h r) (hb : ∀ r, h r ≤ b) :
    ∃ (M : DisorientedSurface S T) (k : M.Region → ℤ),
      Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk M) ∧
        Subsingleton M.Component ∧ IsLadder M k ∧ SameEnds h k ∧ Set.range k = Set.Icc a b := by
  obtain ⟨N, l, hN, hd₁, hN₁, hl, he, hr⟩ := reaches_Icc hd hh r ha hb
  obtain ⟨M, φ, κ, hM, hd₂, -, hκ, hp, hi⟩ := exists_folded N hd₁
  have hM₁ := subsingleton_component_of_surjective hκ hp
  obtain ⟨k, hk, hkκ⟩ := exists_height_comp hp hM hl
  refine ⟨M, k, .trans _ _ _ hN hM, hM₁, isLadder_of_int hd₂ hi hk, ⟨fun c => ?_, fun c => ?_⟩, ?_⟩
  · exact (he.1 c).trans ((hkκ _).symm.trans (congrArg k (hp (inl c)).symm))
  · exact (he.2 c).trans ((hkκ _).symm.trans (congrArg k (hp (inr (inl c))).symm))
  · rw [← hr, ← hκ.range_comp k]
    exact congrArg Set.range (funext hkκ)

/-- If no fringe points into some region of a connected folded surface, there is an integral
height. -/
theorem exists_int_height {M : DisorientedSurface S T} [Subsingleton M.Component]
    (hi : ∀ b, Injective fun w => M.regionOf (inr (inr (w, b)))) {r₀ : M.Region}
    (hr₀ : ∀ z, M.regionOf (inr (inr (z, true))) ≠ r₀) : ∃ k : M.Region → ℤ, IsHeight M k := by
  have h₀ : ∀ {r}, ReflTransGen M.Adjacent r₀ r → r₀ = r := fun h => by
    rcases h.cases_head with h | ⟨c, ⟨z, hz, -⟩, -⟩
    exacts [h, absurd hz.symm (hr₀ z)]
  have h₁ : ∀ r, ReflTransGen M.Adjacent r r₀ := fun r => by
    rcases reflTransGen_or hi r r₀ with h | h
    exacts [h, h₀ h ▸ .refl]
  refine ⟨fun r => Set.ncard {x | ReflTransGen M.Adjacent r x}, fun z => ?_⟩
  have hu : ∀ {r c}, M.Adjacent r c → r = M.regionOf (inr (inr (z, true))) →
      c = M.regionOf (inr (inr (z, false))) := by
    rintro _ _ ⟨w, rfl, rfl⟩ h
    rw [hi true h]
  have hc : ¬ReflTransGen M.Adjacent (M.regionOf (inr (inr (z, false))))
      (M.regionOf (inr (inr (z, true)))) := fun hc => by
    have : ∀ x, ReflTransGen M.Adjacent (M.regionOf (inr (inr (z, true)))) x →
        ReflTransGen M.Adjacent x (M.regionOf (inr (inr (z, true)))) := fun x hx => by
      induction hx with
      | refl => exact .refl
      | tail _ h ih =>
        rcases ih.cases_head with e | ⟨c, hc', hc''⟩
        · rwa [hu h e]
        · obtain ⟨w, rfl, rfl⟩ := h
          obtain ⟨w', h, rfl⟩ := hc'
          rwa [hi true h]
    exact hr₀ z (h₀ (this _ (h₁ _))).symm
  have hs : {x | ReflTransGen M.Adjacent (M.regionOf (inr (inr (z, true)))) x} =
      insert (M.regionOf (inr (inr (z, true))))
        {x | ReflTransGen M.Adjacent (M.regionOf (inr (inr (z, false)))) x} := by
    ext x
    refine ReflTransGen.cases_head_iff.trans (or_congr eq_comm ⟨?_, fun h => ⟨_, ⟨z, rfl, rfl⟩, h⟩⟩)
    rintro ⟨c, hc, h⟩
    rwa [hu hc rfl] at h
  beta_reduce
  rw [hs, Set.ncard_insert_of_notMem (Set.notMem_ofPred_iff.2 hc), Nat.cast_succ]

/-- **Seams in a cycle**: a connected folded surface without integral heights has as many regions as
a cyclic group has elements, told apart by a height in this group. -/
theorem exists_isLadder_zmod {M : DisorientedSurface S T} [Subsingleton M.Component]
    (hd : ∀ r, M.dots r = 0) (hi : ∀ b, Injective fun w => M.regionOf (inr (inr (w, b))))
    (r₀ : M.Region) (hk : ¬∃ k : M.Region → ℤ, IsHeight M k) :
    ∃ (n : ℕ) (k : M.Region → ZMod n), IsLadder M k ∧ Surjective k := by
  have hs : Surjective fun w => M.regionOf (inr (inr (w, true))) := fun r => by
    by_contra h
    exact hk (exists_int_height hi (not_exists.1 h))
  let e := Equiv.ofBijective _ ⟨hi true, hs⟩
  let e' := Equiv.ofBijective _
    ⟨hi false, (Finite.injective_iff_surjective_of_equiv e).1 (hi false)⟩
  let σ : Equiv.Perm M.Region := e'.symm.trans e
  have hσ : ∀ z, σ (M.regionOf (inr (inr (z, false)))) = M.regionOf (inr (inr (z, true))) :=
    fun z => congrArg e (e'.symm_apply_apply z)
  have ho : ∀ r, r ∈ MulAction.orbit (Subgroup.zpowers σ) r₀ := fun r =>
    (congrArg (r ∈ ·) (congrArg (Quot.lift (fun r => MulAction.orbit (Subgroup.zpowers σ) r) (by
      rintro _ _ ⟨z, rfl, rfl⟩
      exact MulAction.orbit_eq_iff.2 ⟨⟨σ, Subgroup.mem_zpowers σ⟩, hσ z⟩))
        (Subsingleton.elim (M.compOf r) (M.compOf r₀)))).mp (MulAction.mem_orbit_self r)
  let o := MulAction.orbitZPowersEquiv σ r₀
  have hko : ∀ r, o ⟨σ r, ho _⟩ = o ⟨r, ho r⟩ + 1 := fun r => by
    obtain ⟨i, hi⟩ := ZMod.intCast_surjective (o ⟨r, ho r⟩)
    have h₁ : o.symm i = _ := MulAction.orbitZPowersEquiv_symm_apply' σ r₀ i
    have h₂ : o.symm (i + 1 : ℤ) = _ := MulAction.orbitZPowersEquiv_symm_apply' σ r₀ (i + 1)
    rw [add_comm i 1, zpow_one_add, mul_smul, ← h₁, hi, o.symm_apply_apply, Int.cast_add,
      Int.cast_one, hi, add_comm] at h₂
    rw [← o.eq_symm_apply, h₂]
    rfl
  refine ⟨_, fun r => o ⟨r, ho r⟩,
    ⟨hd, fun z => ?_, fun r r' h => ?_, hi true, fun r r' h => ?_⟩, ?_⟩
  · rw [← hko]
    exact congrArg o (Subtype.ext (hσ z).symm)
  · exact congrArg Subtype.val (o.injective h)
  · obtain ⟨z, rfl⟩ := e'.surjective r'
    refine ⟨z, ?_, rfl⟩
    rw [← hko] at h
    exact (congrArg Subtype.val (o.injective h)).trans (hσ z)
  · intro x
    obtain ⟨⟨r, hr⟩, rfl⟩ := o.surjective x
    exact ⟨r, rfl⟩

/-- The period of the seams in a cycle divides that of every height. -/
theorem IsLadder.dvd {M : DisorientedSurface S T} {n m : ℕ} {k : M.Region → ZMod n}
    (h : IsLadder M k) (hk : Surjective k) {l : M.Region → ZMod m} (hl : IsHeight M l) : m ∣ n := by
  have key : ∀ i : ℕ, l (surjInv hk i) = l (surjInv hk 0) + i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨z, hz, hz'⟩ := h.adjacent (surjInv hk (i + 1 : ℕ)) (surjInv hk i) (by
        rw [surjInv_eq hk, surjInv_eq hk, Nat.cast_succ])
      rw [hz, hl z, ← hz', ih, Nat.cast_succ, add_assoc]
  have h₁ := key n
  rw [ZMod.natCast_self, eq_comm, add_eq_left] at h₁
  exact (ZMod.natCast_eq_zero_iff n m).1 h₁

/-- In a connected surface every height tells the regions apart if one does. -/
theorem IsLadder.congr {M : DisorientedSurface S T} [Subsingleton M.Component] {k l : M.Region → A}
    (h : IsLadder M k) (hl : IsHeight M l) : IsLadder M l := by
  have hs := sub_eq_sub h.isHeight hl
  refine ⟨h.dots, hl, fun r r' e => h.injective ?_, h.seam_injective, fun r r' e =>
    h.adjacent r r' ?_⟩
  · have := hs r r'
    rwa [e, sub_left_inj] at this
  · rw [sub_eq_iff_eq_add.1 (hs r r'), e, ← add_assoc, sub_add_cancel]

/-- **Closed seams up to fringe moves**: connected surfaces between ends without marks are related
exactly if they have the same Euler characteristic and, in every cyclic group, heights with the same
values at the ends. -/
theorem related_iff_circles [IsEmpty (EndMark S T)] {Y Y' : DisorientedSurface S T}
    [Subsingleton Y.Component] [Nonempty Y.Component] [Subsingleton Y'.Component]
    [Nonempty Y'.Component] (hd : ∀ r, Y.dots r = 0) (hd' : ∀ r, Y'.dots r = 0) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y') ↔
      Y.eulerChar = Y'.eulerChar ∧
        ∀ (n : ℕ) a b, HasHeight (A := ZMod n) Y a b ↔ HasHeight Y' a b := by
  refine ⟨fun h => ⟨cobordismEuler_eq h, fun n a b => cobordismHasHeight_iff h⟩, fun ⟨hχ, H⟩ => ?_⟩
  obtain ⟨r₀, -⟩ := Quot.exists_rep (Classical.arbitrary Y.Component)
  obtain ⟨r₀', -⟩ := Quot.exists_rep (Classical.arbitrary Y'.Component)
  by_cases hZ : ∃ h : Y.Region → ℤ, IsHeight Y h
  · obtain ⟨h, hh⟩ := hZ
    obtain ⟨h', hh', he⟩ := exists_sameEnds (A := ℤ) (fun a b => (H 0 a b).1) hh
    obtain ⟨b, hb⟩ := ((Set.finite_range h).union (Set.finite_range h')).bddAbove
    obtain ⟨a, ha⟩ := ((Set.finite_range h).union (Set.finite_range h')).bddBelow
    obtain ⟨M, k, hM, _, hk, hek, hr⟩ := exists_isLadder_int hd hh r₀
      (fun r => ha (.inl ⟨r, rfl⟩)) fun r => hb (.inl ⟨r, rfl⟩)
    obtain ⟨M', k', hM', _, hk', hek', hr'⟩ := exists_isLadder_int hd' hh' r₀'
      (fun r => ha (.inr ⟨r, rfl⟩)) fun r => hb (.inr ⟨r, rfl⟩)
    refine .trans _ _ _ hM (.trans _ _ _ (hk.related hk' (hr.trans hr'.symm)
      ⟨fun c => ?_, fun c => ?_⟩ ?_) (.symm _ _ hM'))
    · exact (hek.1 c).symm.trans ((he.1 c).trans (hek'.1 c))
    · exact (hek.2 c).symm.trans ((he.2 c).trans (hek'.2 c))
    · exact (cobordismEuler_eq hM).symm.trans (hχ.trans (cobordismEuler_eq hM'))
  · have hZ' : ¬∃ h : Y'.Region → ℤ, IsHeight Y' h := fun ⟨h, hh⟩ =>
      hZ ((exists_sameEnds (A := ℤ) (fun a b => (H 0 a b).2) hh).imp fun _ h => h.1)
    obtain ⟨M, φ, κ, hM, hdM, -, hκ, hp, hi⟩ := exists_folded Y hd
    obtain ⟨M', φ', κ', hM', hdM', -, hκ', hp', hi'⟩ := exists_folded Y' hd'
    have := subsingleton_component_of_surjective hκ hp
    have := subsingleton_component_of_surjective hκ' hp'
    have hH : ∀ (n : ℕ) a b, HasHeight (A := ZMod n) M a b ↔ HasHeight M' a b := fun n a b =>
      (cobordismHasHeight_iff hM).symm.trans ((H n a b).trans (cobordismHasHeight_iff hM'))
    obtain ⟨n, k, hk, hks⟩ := exists_isLadder_zmod hdM hi (κ r₀) fun ⟨h, hh⟩ => hZ
      ((exists_sameEnds (A := ℤ) (fun a b => (cobordismHasHeight_iff hM).2) hh).imp fun _ h => h.1)
    obtain ⟨n', k', hk', hks'⟩ := exists_isLadder_zmod hdM' hi' (κ' r₀') fun ⟨h, hh⟩ => hZ'
      ((exists_sameEnds (A := ℤ) (fun a b => (cobordismHasHeight_iff hM').2) hh).imp fun _ h => h.1)
    obtain ⟨l', hl', he⟩ := exists_sameEnds (fun a b => (hH n a b).1) hk.isHeight
    obtain ⟨l, hl, -⟩ := exists_sameEnds (fun a b => (hH n' a b).2) hk'.isHeight
    obtain rfl := Nat.dvd_antisymm (hk'.dvd hks' hl') (hk.dvd hks hl)
    have hls : Surjective l' := fun x => by
      obtain ⟨r, hr⟩ := hks' (x + (k' (κ' r₀') - l' (κ' r₀')))
      rw [← sub_eq_sub hk'.isHeight hl' r, add_sub, eq_sub_iff_add_eq, add_comm x] at hr
      exact ⟨r, add_left_cancel hr⟩
    refine .trans _ _ _ hM (.trans _ _ _ (hk.related (hk'.congr hl')
      (hks.range_eq.trans hls.range_eq.symm) he ?_) (.symm _ _ hM'))
    exact (cobordismEuler_eq hM).symm.trans (hχ.trans (cobordismEuler_eq hM'))

end FurtherTheory.Fringe
