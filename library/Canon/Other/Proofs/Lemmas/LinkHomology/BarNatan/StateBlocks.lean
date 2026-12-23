import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalStates
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Splitting

/-!
# The cube of resolutions in blocks

Fixing the smoothings of a few crossings splits the cube of resolutions into blocks, each listed
by the states of the outer crossings. After a change of signs the edges inside each block carry
the signs of the cube of the outer crossings, and those between neighbouring blocks carry the
parity of the number of outer crossings smoothed to `1`.
-/

namespace Canon

open BarNatan CategoryTheory

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  (o : O ↪ Fin D.numCrossings) {σ τ : Finset (Fin D.numCrossings)} {B B' : Finset O}

/-- The change of signs in the block of a local state: the pairs of crossings of a state, not
both local, that stand in the wrong order. -/
def blockSign (σ : Finset (Fin D.numCrossings)) (B : Finset O) : ℕ :=
  ((B ×ˢ B).filter fun x => x.1 < x.2 ∧ o x.2 < o x.1).card +
    ((B ×ˢ σ).filter fun x => x.2 < o x.1).card

variable {o}

omit [Fintype O] [LinearOrder O] in
theorem card_filter_joinState (hσ : ∀ i, o i ∉ σ) (c : Fin D.numCrossings) :
    ((D.joinState o σ B).filter fun l => l < c).card =
      (B.filter fun j => o j < c).card + (σ.filter fun l => l < c).card := by
  rw [joinState, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_map,
    Finset.card_map]
  · rfl
  · refine Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun x hx => ?_)
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    exact hσ i

omit [Fintype O] in
/-- An outer edge gets the sign of the outer cube. -/
theorem neg_one_pow_blockSign_insert (k : Type*) [CommRing k] (hσ : ∀ i, o i ∉ σ) {i : O}
    (hi : i ∉ B) :
    (-1 : k) ^ (blockSign o σ B + blockSign o σ (insert i B)) *
        (-1) ^ ((D.joinState o σ B).filter fun l => l < o i).card =
      (-1) ^ (B.filter fun j => j < i).card := by
  have h₁ : blockSign o σ (insert i B) = blockSign o σ B +
      ((B.filter fun j => j < i ∧ o i < o j).card + (B.filter fun j => i < j ∧ o j < o i).card +
        (σ.filter fun l => l < o i).card) := by
    simp only [blockSign, Finset.card_filter, Finset.sum_product, Finset.sum_insert hi,
      Finset.sum_add_distrib]
    simp
    omega
  have h₂ : (B.filter fun j => o j < o i).card =
      (B.filter fun j => j < i ∧ o j < o i).card + (B.filter fun j => i < j ∧ o j < o i).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun c _ h h' => h.1.asymm h'.1)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hj, h⟩ => ?_, ?_⟩
    · rcases lt_or_gt_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) with h' | h'
      exacts [.inl ⟨hj, h', h⟩, .inr ⟨hj, h', h⟩]
    · rintro (⟨hj, -, h⟩ | ⟨hj, -, h⟩) <;> exact ⟨hj, h⟩
  have h₃ : (B.filter fun j => j < i).card =
      (B.filter fun j => j < i ∧ o j < o i).card + (B.filter fun j => j < i ∧ o i < o j).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun c _ h h' => h.2.asymm h'.2)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hj, h⟩ => ?_, ?_⟩
    · rcases lt_or_gt_of_ne (show o j ≠ o i from fun e => hi (o.injective e ▸ hj)) with h' | h'
      exacts [.inl ⟨hj, h, h'⟩, .inr ⟨hj, h, h'⟩]
    · rintro (⟨hj, h, -⟩ | ⟨hj, h, -⟩) <;> exact ⟨hj, h⟩
  rw [← pow_add]
  refine neg_one_pow_congr ?_
  rw [h₁, card_filter_joinState hσ, h₂, h₃]
  simp only [Nat.even_add]
  tauto

omit [Fintype O] in
/-- An edge at a local crossing gets the parity of the outer state. -/
theorem neg_one_pow_blockSign_local (k : Type*) [CommRing k] (hσ : ∀ i, o i ∉ σ)
    {c : Fin D.numCrossings} (hc : ∀ i, o i ≠ c) (hcσ : c ∉ σ) :
    (-1 : k) ^ (blockSign o σ B + blockSign o (insert c σ) B) *
        (-1) ^ ((D.joinState o σ B).filter fun l => l < c).card =
      (-1) ^ (B.card + (σ.filter fun l => l < c).card) := by
  have h₁ : blockSign o (insert c σ) B =
      blockSign o σ B + (B.filter fun j => c < o j).card := by
    simp only [blockSign, Finset.card_filter, Finset.sum_product, Finset.sum_insert hcσ,
      Finset.sum_add_distrib]
    omega
  have h₂ : B.card = (B.filter fun j => o j < c).card + (B.filter fun j => c < o j).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h h' => h.asymm h')]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, ← and_or_left]
    exact ⟨fun h => ⟨h, lt_or_gt_of_ne (hc j)⟩, And.left⟩
  rw [← pow_add]
  refine neg_one_pow_congr ?_
  rw [h₁, card_filter_joinState hσ, h₂]
  simp only [Nat.even_add]
  tauto

omit [Fintype O] [LinearOrder O] in
theorem preimage_joinState (hσ : ∀ i, o i ∉ σ) (B : Finset O) (i : O) :
    o i ∈ D.joinState o σ B ↔ i ∈ B := by
  simp [joinState, hσ i]

omit [Fintype O] [LinearOrder O] in
theorem mem_joinState_of_local {c : Fin D.numCrossings} (hc : ∀ i, o i ≠ c) :
    c ∈ D.joinState o σ B ↔ c ∈ σ := by
  simp [joinState, hc]

omit [Fintype O] in
theorem joinState_insert (i : O) :
    D.joinState o σ (insert i B) = insert (o i) (D.joinState o σ B) := by
  simp [joinState, Finset.map_insert, Finset.insert_union]

omit [Fintype O] [LinearOrder O] in
theorem joinState_insert_local (c : Fin D.numCrossings) :
    D.joinState o (insert c σ) B = insert c (D.joinState o σ B) := by
  simp [joinState, Finset.union_insert]

omit [Fintype O] [LinearOrder O] in
theorem card_joinState (hσ : ∀ i, o i ∉ σ) (B : Finset O) :
    (D.joinState o σ B).card = B.card + σ.card := by
  rw [joinState, Finset.card_union_of_disjoint, Finset.card_map]
  refine Finset.disjoint_left.2 fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
  exact hσ i

omit [Fintype O] in
/-- An edge between two extensions of one local state changes one outer crossing. -/
theorem covBy_joinState_iff (hσ : ∀ i, o i ∉ σ) :
    D.joinState o σ B ⋖ D.joinState o σ B' ↔ B ⋖ B' := by
  rw [Finset.covBy_iff_exists_insert, Finset.covBy_iff_exists_insert]
  constructor
  · rintro ⟨c, hc, h⟩
    have hmem : c ∈ D.joinState o σ B' := h ▸ Finset.mem_insert_self c _
    rcases Finset.mem_union.1 hmem with hcB | hcσ
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hcB
      refine ⟨i, fun hi => hc ((preimage_joinState hσ B i).2 hi), Finset.ext fun j => ?_⟩
      rw [← preimage_joinState hσ B' j, ← h]
      simp only [Finset.mem_insert, preimage_joinState hσ, o.injective.eq_iff]
    · exact absurd (Finset.mem_union_right _ hcσ) hc
  · rintro ⟨i, hi, rfl⟩
    exact ⟨o i, fun h => hi ((preimage_joinState hσ B i).1 h), (joinState_insert i).symm⟩

omit [Fintype O] [LinearOrder O] in
/-- An edge between extensions of two local states changes one crossing in all. -/
theorem covBy_joinState_local (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) (hne : σ ≠ τ)
    (h : D.joinState o σ B ⋖ D.joinState o τ B') : B = B' ∧ σ ⋖ τ := by
  obtain ⟨c, hc, h⟩ := Finset.covBy_iff_exists_insert.1 h
  by_cases hout : ∃ i, o i = c
  · obtain ⟨i, rfl⟩ := hout
    refine absurd (Finset.ext fun x => ?_) hne
    by_cases hx : ∃ j, o j = x
    · obtain ⟨j, rfl⟩ := hx
      simp [hσ j, hτ j]
    · rw [← mem_joinState_of_local (σ := τ) (B := B') (not_exists.1 hx), ← h, Finset.mem_insert,
        mem_joinState_of_local (not_exists.1 hx)]
      exact ⟨.inr, fun h => h.resolve_left fun e => hx ⟨i, e.symm⟩⟩
  · refine ⟨Finset.ext fun j => ?_, Finset.covBy_iff_exists_insert.2
      ⟨c, fun h' => hc (Finset.mem_union_right _ h'), Finset.ext fun x => ?_⟩⟩
    · rw [← preimage_joinState hτ B' j, ← h, Finset.mem_insert, preimage_joinState hσ]
      exact ⟨.inr, fun h => h.resolve_left fun e => hout ⟨j, e⟩⟩
    · by_cases hx : ∃ j, o j = x
      · obtain ⟨j, rfl⟩ := hx
        simp [hσ j, hτ j, show o j ≠ c from fun e => hout ⟨j, e⟩]
      · rw [← mem_joinState_of_local (σ := τ) (B := B') (not_exists.1 hx), ← h, Finset.mem_insert,
          Finset.mem_insert, mem_joinState_of_local (not_exists.1 hx)]

variable (k : Type*) [CommRing k] (hD : D.IsPlanar) (o)

/-- The states that extend one local state. -/
noncomputable abbrev blockStates (σ : Finset (Fin D.numCrossings)) : Mat_ (UndottedCob k b) :=
  ⟨Finset O, fun B => ⟨stateSmoothing hD (D.joinState o σ B)⟩⟩

/-- The edges between two blocks, after the change of signs. -/
noncomputable def blockEntry (σ τ : Finset (Fin D.numCrossings)) :
    blockStates o k hD σ ⟶ blockStates o k hD τ :=
  fun B B' => ((-1) ^ (blockSign o σ B + blockSign o τ B') : k) •
    edgeEntry k hD (D.joinState o σ B) (D.joinState o τ B')

variable {o k}

theorem blockEntry_insert (hσ : ∀ i, o i ∉ σ) {i : O} (hi : i ∉ B)
    (h : D.joinState o σ B ⋖ D.joinState o σ (insert i B)) :
    blockEntry o k hD σ σ B (insert i B) = ((-1) ^ (B.filter fun j => j < i).card : k) •
      UndottedCob.ofCobordism (stateSaddle hD h) (isUndotted_stateSaddle hD h) := by
  have hc : o i ∉ D.joinState o σ B := fun h' => hi ((preimage_joinState hσ B i).1 h')
  refine (congrArg _ (edgeEntry_eq hD h (a := o i)
    (by rw [joinState_insert, Finset.insert_sdiff_cancel hc]))).trans ((smul_smul _ _ _).trans ?_)
  rw [neg_one_pow_blockSign_insert k hσ hi]
  rfl

theorem blockEntry_of_not_covBy (hσ : ∀ i, o i ∉ σ) (h : ¬B ⋖ B') :
    blockEntry o k hD σ σ B B' = 0 := by
  rw [blockEntry, edgeEntry_of_not_covBy (mt (covBy_joinState_iff hσ).1 h), smul_zero]

theorem blockEntry_eq_zero (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) (hne : σ ≠ τ) (h : ¬σ ⋖ τ) :
    blockEntry o k hD σ τ = 0 := by
  refine Mat_.hom_ext _ _ fun B B' => ?_
  show blockEntry o k hD σ τ B B' = _
  rw [blockEntry, edgeEntry_of_not_covBy fun hc => h (covBy_joinState_local hσ hτ hne hc).2,
    smul_zero]
  rfl

theorem supportedIn_blockEntry (σ τ : Finset (Fin D.numCrossings)) (p : ℤ) :
    Mat_.SupportedIn (M := blockStates o k hD σ) (N := blockStates o k hD τ)
      (fun B => ((D.joinState o σ B).card : ℤ) - p) (fun B => ((D.joinState o τ B).card : ℤ) - p) 1
      (blockEntry o k hD σ τ) := fun B B' h => by
  rw [blockEntry, edgeEntry_of_not_covBy fun hc => h ?_, smul_zero]
  obtain ⟨c, hc, hB'⟩ := Finset.covBy_iff_exists_insert.1 hc
  dsimp only
  rw [← hB', Finset.card_insert_of_notMem hc]
  omega

/-- Edges at a local crossing form a diagonal matrix. -/
theorem blockEntry_local (hσ : ∀ i, o i ∉ σ) {c : Fin D.numCrossings} (hc : ∀ i, o i ≠ c)
    (hcσ : c ∉ σ) (h : ∀ B, D.joinState o σ B ⋖ D.joinState o (insert c σ) B) :
    blockEntry o k hD σ (insert c σ) =
      Mat_.diagonal (X := fun B => (⟨stateSmoothing hD (D.joinState o σ B)⟩ : UndottedCob k b))
        (Y := fun B => ⟨stateSmoothing hD (D.joinState o (insert c σ) B)⟩)
        fun B => ((-1) ^ (B.card + (σ.filter fun l => l < c).card) : k) •
          UndottedCob.ofCobordism (stateSaddle hD (h B)) (isUndotted_stateSaddle hD (h B)) := by
  refine Mat_.hom_ext _ _ fun B B' => ?_
  show blockEntry o k hD σ (insert c σ) B B' = _
  by_cases hB : B = B'
  · subst hB
    refine ((congrArg _ (edgeEntry_eq hD (h B) (a := c)
      (by rw [joinState_insert_local, Finset.insert_sdiff_cancel
        (mt (mem_joinState_of_local hc).1 hcσ)]))).trans (smul_smul _ _ _)).trans ?_
    rw [Mat_.diagonal_self, neg_one_pow_blockSign_local k hσ hc hcσ]
    rfl
  · have hτ : ∀ i, o i ∉ insert c σ := fun i => by simp [hc i, hσ i]
    rw [Mat_.diagonal_of_ne _ hB, blockEntry, edgeEntry_of_not_covBy fun h' => hB
      (covBy_joinState_local hσ hτ (fun e => hcσ (e ▸ Finset.mem_insert_self c σ)) h').1,
      smul_zero]

variable {κ : Type} [DecidableEq κ] {loc : κ → Finset (Fin D.numCrossings)}

omit [Fintype O] [LinearOrder O] [DecidableEq κ] in
/-- Every state extends exactly one of a full list of local states. -/
theorem bijective_joinState (hout : ∀ a i, o i ∉ loc a) (hinj : Function.Injective loc)
    (hsurj : ∀ L, (∀ i, o i ∉ L) → ∃ a, loc a = L) :
    Function.Bijective fun x : (_ : κ) × Finset O => D.joinState o (loc x.1) x.2 := by
  constructor
  · rintro ⟨a, B⟩ ⟨a', B'⟩ h
    dsimp only at h
    obtain rfl : a = a' := hinj <| Finset.ext fun x => by
      by_cases hx : ∃ j, o j = x
      · obtain ⟨j, rfl⟩ := hx
        simp [hout a j, hout a' j]
      · rw [← mem_joinState_of_local (B := B) (not_exists.1 hx), h,
          mem_joinState_of_local (not_exists.1 hx)]
    obtain rfl : B = B' := Finset.ext fun i => by
      rw [← preimage_joinState (hout a) B i, h, preimage_joinState (hout a)]
    rfl
  · intro S
    classical
    obtain ⟨a, ha⟩ := hsurj (S.filter fun x => ∀ i, o i ≠ x) fun i h =>
      (Finset.mem_filter.1 h).2 i rfl
    refine ⟨⟨a, S.preimage o o.injective.injOn⟩, Finset.ext fun x => ?_⟩
    dsimp only
    by_cases hx : ∃ j, o j = x
    · obtain ⟨j, rfl⟩ := hx
      simp [joinState, hout a j]
    · rw [mem_joinState_of_local (not_exists.1 hx), ha]
      simp [not_exists.1 hx]

variable (h : Function.Bijective fun x : (_ : κ) × Finset O => D.joinState o (loc x.1) x.2)

/-- The sign of a power of `-1` as an automorphism. -/
@[simps]
noncomputable def negOnePowIso (X : UndottedCob k b) (m : ℕ) : X ≅ X where
  hom := ((-1) ^ m : k) • 𝟙 X
  inv := ((-1) ^ m : k) • 𝟙 X
  hom_inv_id := by simp [smul_smul, ← pow_add, Even.neg_one_pow (⟨m, rfl⟩ : Even (m + m))]
  inv_hom_id := by simp [smul_smul, ← pow_add, Even.neg_one_pow (⟨m, rfl⟩ : Even (m + m))]

variable (k) in
/-- All states as the biproduct of the blocks of a full list of local states. -/
noncomputable def stateSplitting : Limits.Bicone fun a => blockStates o k hD (loc a) :=
  Mat_.splitting (allStates k hD) (Equiv.ofBijective _ h)
    (fun a B => (⟨stateSmoothing hD (D.joinState o (loc a) B)⟩ : UndottedCob k b))
    fun x => negOnePowIso _ (blockSign o (loc x.1) x.2)

theorem stateSplitting_total [Fintype κ] :
    ∑ a, (stateSplitting k hD h).π a ≫ (stateSplitting k hD h).ι a =
      𝟙 (stateSplitting k hD h).pt :=
  Mat_.splitting_total _ _ _ _

theorem supportedIn_stateSplitting_π (deg : Finset (Fin D.numCrossings) → ℤ) (a : κ) :
    Mat_.SupportedIn deg (fun B => deg (D.joinState o (loc a) B)) 0
      ((stateSplitting k hD h).π a) :=
  Mat_.supportedIn_splitting_π (deg := deg) (deg' := fun a B => deg (D.joinState o (loc a) B))
    (allStates k hD) _ _ _ a fun _ => (add_zero _).symm

theorem supportedIn_stateSplitting_ι (deg : Finset (Fin D.numCrossings) → ℤ) (a : κ) :
    Mat_.SupportedIn (fun B => deg (D.joinState o (loc a) B)) deg 0
      ((stateSplitting k hD h).ι a) :=
  Mat_.supportedIn_splitting_ι (deg := deg) (deg' := fun a B => deg (D.joinState o (loc a) B))
    (allStates k hD) _ _ _ a fun _ => (add_zero _).symm

theorem stateSplitting_entry (a a' : κ) :
    (stateSplitting k hD h).entry (edgeMatrix k hD) a a' =
      blockEntry o k hD (loc a) (loc a') := by
  refine Mat_.hom_ext _ _ fun B B' => (Mat_.splitting_entry _ _ _ _ _ _ _ _ _).trans ?_
  simp [blockEntry, edgeMatrix, smul_smul, ← pow_add, add_comm]

end UnorientedVirtualTangleDiagram

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {σ : Finset (Fin D.numCrossings)} {k : Type*} [CommRing k]

variable (k) in
/-- A block that is the whole cube, as all the states. -/
noncomputable def wholeBlockIso (hD : D.IsPlanar)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D.joinState o σ x.2) :
    blockStates o k hD σ ≅ allStates k hD :=
  let W := stateSplitting (loc := fun _ : Unit => σ) k hD hwhole
  { hom := W.ι ()
    inv := W.π ()
    hom_inv_id := (W.ι_π () ()).trans (dif_pos rfl)
    inv_hom_id := (Fintype.sum_unique _).symm.trans (stateSplitting_total hD hwhole) }

/-- A block that is the whole cube has the matrix of all edges. -/
theorem blockEntry_comp_wholeBlockIso (hD : D.IsPlanar)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D.joinState o σ x.2) :
    blockEntry o k hD σ σ ≫ (wholeBlockIso k hD hwhole).hom =
      (wholeBlockIso k hD hwhole).hom ≫ edgeMatrix k hD := by
  have h := (Limits.Bicone.ι_comp_eq_sum (b := stateSplitting (loc := fun _ : Unit => σ)
      k hD hwhole)
    (d := edgeMatrix k hD) (stateSplitting_total hD hwhole) ()).trans (Fintype.sum_unique _)
  rw [stateSplitting_entry (loc := fun _ : Unit => σ)] at h
  exact h.symm

end UnorientedVirtualTangleDiagram

end Canon
