/-
The labels of the parallel cells in the list of a cut complex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatLinks
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.ChainList

/-!
# The parallel cells in the list of chains

The faces of the parallel cells have labels in any list of the chains of faces, and these labels
are a product with an interval over the base, in the sense of `Bundle.ProductLabels.IsPartOf`.

## Main definitions and results

* `LowDimensionalTopology.Tower.baseLabels`: the labels.
* `LowDimensionalTopology.Tower.isPartOf_baseLabels`: they are a part of the list.
* `LowDimensionalTopology.Tower.mem_range_baseLabels_iff`: they are the labels of the faces of rooms.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}
  {cells : List (List (List ℕ × List ℕ))} {point : List ℕ → Fin N → ℝ}
  {code : ∀ p : Σ t, Position x t, Fin 4 ⊕ PositionSide p.2 → ℕ}
  (hl : IsCellListing positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1)
    cells point code)
include hl

/-- A face of a cell has a label. -/
theorem exists_label {c : Σ t, Position x t} {C : Finset (Fin N → ℝ)}
    (hC : IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1) c C) :
    ∃ a, IsCellListing.labelFace cells point a = C := by
  classical
  obtain ⟨S, ⟨j, hj⟩, rfl⟩ := hC
  obtain ⟨F, hF, hmem⟩ := hl.exists_flag_of_chain (j := j) (𝒮 := {S}) (by simpa using hj) (by simp)
  obtain ⟨D, hD, hDe⟩ := hmem S (Finset.mem_singleton_self _)
  exact ⟨⟨_, Nat.succ_lt_succ (List.idxOf_lt_length_iff.2 (mem_allFaces.2 ⟨F, hF, hD⟩))⟩,
    (IsCellListing.labelFace_idxOf (mem_allFaces.2 ⟨F, hF, hD⟩) _).trans hDe⟩

/-- A listed simplex names nested faces of one cell. -/
theorem exists_cell_of_member {m : List ℕ} (hm : m ∈ (chainList cells).2) :
    ∃ c : Σ t, Position x t,
      (∀ j ∈ m, ∃ a : Fin ((chainList cells).1 + 1), (a : ℕ) = j ∧ IsFaceOf positionSides
        positionPoint (fun a : Σ t, Position x t => placeMap V a.1) c
          (IsCellListing.labelFace cells point a)) ∧
      ∀ a b : Fin ((chainList cells).1 + 1), (a : ℕ) ∈ m → (b : ℕ) ∈ m →
        IsCellListing.labelFace cells point a ⊆ IsCellListing.labelFace cells point b ∨
          IsCellListing.labelFace cells point b ⊆ IsCellListing.labelFace cells point a := by
  classical
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hm
  obtain ⟨c, i₀, S, hS, hmono, hlen, himg⟩ := hl.exists_flag hF
  have hlab : ∀ a : Fin ((chainList cells).1 + 1),
      (a : ℕ) ∈ F.map (fun C => (allFaces cells).idxOf C + 1) →
        ∃ i : Fin 4, IsCellListing.labelFace cells point a =
          Retriangulate.faceSet positionSides positionPoint
            (fun a : Σ t, Position x t => placeMap V a.1) c (S i) := by
    intro a ha
    obtain ⟨C, hC, hCa⟩ := List.mem_map.1 ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hC
    refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
    rw [← himg, List.getD_eq_getElem _ _ hi]
    convert IsCellListing.labelFace_idxOf (mem_allFaces.2 ⟨F, hF, List.getElem_mem hi⟩)
      (hCa ▸ a.isLt)
    exact hCa.symm
  refine ⟨c, fun j hj => ?_, fun a b ha hb => ?_⟩
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hj
    refine ⟨⟨_, Nat.succ_lt_succ (List.idxOf_lt_length_iff.2 (mem_allFaces.2 ⟨F, hF, hC⟩))⟩, rfl,
      ?_⟩
    obtain ⟨i, hi⟩ := hlab ⟨_, Nat.succ_lt_succ
      (List.idxOf_lt_length_iff.2 (mem_allFaces.2 ⟨F, hF, hC⟩))⟩ hj
    exact ⟨S i, ⟨i₀, (hS i).1⟩, hi.symm⟩
  · obtain ⟨i, hi⟩ := hlab a ha
    obtain ⟨i', hi'⟩ := hlab b hb
    rw [hi, hi']
    have hanti : ∀ {X Y : Finset (Fin 4 ⊕ PositionSide c.2)}, X ⊆ Y →
        Retriangulate.faceSet positionSides positionPoint
            (fun a : Σ t, Position x t => placeMap V a.1) c Y ⊆
          Retriangulate.faceSet positionSides positionPoint
            (fun a : Σ t, Position x t => placeMap V a.1) c X := fun hXY =>
      Finset.image_subset_image fun k hk => by
        simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hXY.trans hk
    rcases le_total i i' with hii | hii
    · exact Or.inr (hanti (hmono _ _ hii))
    · exact Or.inl (hanti (hmono _ _ hii))

variable (h : IsLabelledNumbers V x)
include h

/-- The label over the cell of a kind of a flag at a level. -/
def RoomFlag.label (φ : RoomFlag x) (k : Fin 3) (l : Bundle.Level) :
    Fin ((chainList cells).1 + 1) :=
  (exists_label hl (φ.isFaceOf_overFace h k l)).choose

theorem RoomFlag.labelFace_label (φ : RoomFlag x) (k : Fin 3) (l : Bundle.Level) :
    IsCellListing.labelFace cells point (φ.label hl h k l) = φ.overFace V k l :=
  (exists_label hl (φ.isFaceOf_overFace h k l)).choose_spec

theorem RoomFlag.label_eq_iff {φ ψ : RoomFlag x} {k k' : Fin 3} {l l' : Bundle.Level} :
    φ.label hl h k l = ψ.label hl h k' l' ↔ φ.overFace V k l = ψ.overFace V k' l' := by
  rw [← φ.labelFace_label hl h, ← ψ.labelFace_label hl h]
  exact ⟨congrArg _, fun g => hl.labelFace_spec.1 g⟩

omit hl in
open scoped Classical in
/-- Whether the flag across has the ends exchanged. -/
def RoomFlag.turn (φ : RoomFlag x) : Bool :=
  if hc : ∃ ψ, φ.IsAcross ψ V then (RoomFlag.exists_turn h hc.choose_spec).choose else false

omit hl in
/-- The faces over the flag across. -/
theorem RoomFlag.overFace_across (φ : RoomFlag x) {k : Fin 3} (hk : k ≠ 2) (l : Bundle.Level) :
    (φ.across V).overFace V k l = φ.overFace V k (Bundle.flipLevel (φ.turn h) l) := by
  unfold RoomFlag.turn RoomFlag.across
  split_ifs with hc
  · exact (RoomFlag.exists_turn h hc.choose_spec).choose_spec k hk l
  · cases l <;> simp [Bundle.flipLevel]

variable (htwo : IsTriangleAtMostTwo V)

/-- **The labels of the parallel cells.** -/
def baseLabels : Bundle.ProductLabels (baseSurface h htwo) ((chainList cells).1 + 1) where
  lab φ := φ.label hl h
  twist φ := φ.turn h
  lab_sv φ k hk := funext fun l => (RoomFlag.label_eq_iff hl h).2 <| by
    show φ.changeVertex.overFace V k l = φ.overFace V k l
    refine RoomFlag.overFace_eq_of_midSet_eq h (φ := φ.changeVertex) (ψ := φ) rfl ?_ l
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
    exacts [absurd rfl hk, φ.midSet_one_changeVertex,
      RoomFlag.midSet_two_eq (φ := φ.changeVertex) (ψ := φ) rfl]
  lab_se φ k hk := funext fun l => (RoomFlag.label_eq_iff hl h).2 <| by
    show φ.changeEdge.overFace V k l = φ.overFace V k l
    refine RoomFlag.overFace_eq_of_midSet_eq h (φ := φ.changeEdge) (ψ := φ) rfl ?_ l
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
    exacts [rfl, absurd rfl hk, RoomFlag.midSet_two_eq (φ := φ.changeEdge) (ψ := φ) rfl]
  lab_sf φ k hk l := (RoomFlag.label_eq_iff hl h).2 (φ.overFace_across h hk l)
  lab_injective φ := fun p q e => by
    obtain ⟨e₁, e₂⟩ := φ.overFace_injective h ((RoomFlag.label_eq_iff hl h).1 e)
    exact Prod.ext e₁ e₂

include htwo

/-- A label is in the product if its face is over a cell of a flag. -/
theorem mem_range_baseLabels_iff {a : Fin ((chainList cells).1 + 1)} :
    a ∈ (baseLabels hl h htwo).range ↔
      ∃ (φ : RoomFlag x) (k : Fin 3) (l : Bundle.Level),
        IsCellListing.labelFace cells point a = φ.overFace V k l := by
  constructor
  · rintro ⟨φ, k, l, rfl⟩
    exact ⟨φ, k, l, φ.labelFace_label hl h k l⟩
  · rintro ⟨φ, k, l, e⟩
    exact ⟨φ, k, l, hl.labelFace_spec.1 ((φ.labelFace_label hl h k l).trans e.symm)⟩

/-- A face of a room has its label in the product. -/
theorem mem_range_baseLabels_of_room (r : Room x) {a : Fin ((chainList cells).1 + 1)}
    (ha : IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1)
      ⟨r.tet, r.pos⟩ (IsCellListing.labelFace cells point a)) :
    a ∈ (baseLabels hl h htwo).range := by
  obtain ⟨φ, -, k, l, e⟩ := exists_overFace_of_isFaceOf h r ha
  exact (mem_range_baseLabels_iff hl h htwo).2 ⟨φ, k, l, e⟩

/-- A cell of the base with a face in a cell that is no room is special. -/
theorem isSpecial_of_core (φ : RoomFlag x) (k₀ : Fin 3) (l : Bundle.Level) {w : τ}
    {q : Position x w} (hq : IsCore q)
    (hmem : ∀ y ∈ φ.overFace V k₀ l, y ∈ cell positionForm (fun _ => sumOne)
      (fun a : Σ t, Position x t => placeMap V a.1) ⟨w, q⟩) :
    (baseLabels hl h htwo).IsSpecial (chainList cells).2 k₀ φ := by
  classical
  have hC := h.isCellFamily.isFaceOf_of_subset (φ.isFaceOf_overFace h k₀ l) hmem
  obtain ⟨S, ⟨j, hj⟩, hS⟩ := hC
  obtain ⟨b, hb⟩ := exists_label hl (c := ⟨w, q⟩) ⟨∅, ⟨j, Finset.empty_subset _⟩, rfl⟩
  have hsub : φ.overFace V k₀ l ⊆ IsCellListing.labelFace cells point b := by
    rw [hb, ← hS]
    refine Finset.image_subset_image fun i hi => ?_
    simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Finset.empty_subset _
  obtain ⟨m, hm, hmm⟩ := hl.exists_member h.isCellFamily (s := {φ.label hl h k₀ l, b})
    (Finset.insert_nonempty _ _) ⟨fun a ha => by
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact ⟨⟨φ.room.tet, φ.room.pos⟩, by
          rw [φ.labelFace_label hl h]; exact φ.isFaceOf_overFace h k₀ l⟩
      · obtain rfl := Finset.mem_singleton.1 ha
        exact ⟨⟨w, q⟩, ∅, ⟨j, Finset.empty_subset _⟩, hb.symm⟩,
      fun a ha a' ha' => by
        rw [Finset.mem_insert, Finset.mem_singleton] at ha ha'
        rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
        · exact Or.inl subset_rfl
        · rw [φ.labelFace_label hl h]; exact Or.inl hsub
        · rw [φ.labelFace_label hl h]; exact Or.inr hsub
        · exact Or.inl subset_rfl⟩
  refine ⟨m, hm, ⟨_, hmm b (by simp), fun i hi hib => ?_⟩, l, hmm _ (by simp [baseLabels])⟩
  obtain rfl : i = b := Fin.ext hib
  obtain ⟨ψ, k, l', e⟩ := (mem_range_baseLabels_iff hl h htwo).1 hi
  obtain ⟨S', hS', hface⟩ := ψ.isFaceOf_overFace h k l'
  have hq' := eq_of_corners_mem h ψ.room (c := ⟨w, q⟩) (by
    obtain ⟨y, hy⟩ := φ.overFace_nonempty (V := V) k₀ l
    exact ⟨y, hb.subset (hsub hy)⟩) fun y hy => by
      rw [← hb, e, ← hface] at hy
      exact (h.isCellFamily.mem_of_mem_faceSet hy).2
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 hq'
  obtain rfl := eq_of_heq he
  exact hq _ ψ.room.between

omit htwo hl h in
/-- Cells of the base and levels, each after those below it. -/
def cellLevels : List (Fin 3 × Bundle.Level) :=
  [(0, some false), (0, some true), (0, none), (1, some false), (1, some true), (1, none),
    (2, some false), (2, some true), (2, none)]

omit htwo hl h in
/-- Every cell and level is listed. -/
theorem mem_cellLevels : ∀ p : Fin 3 × Bundle.Level, p ∈ cellLevels := by
  decide

/-- **The labels are a part of the list of chains.** -/
theorem isPartOf_baseLabels (hlink : IsEdgeLinked V) :
    (baseLabels hl h htwo).IsPartOf (chainList cells).2 := by
  classical
  set L := baseLabels hl h htwo with hL
  have hface : ∀ {φ ψ : RoomFlag x} {k k' : Fin 3} {l l' : Bundle.Level},
      L.lab φ k l = L.lab ψ k' l' → φ.overFace V k l = ψ.overFace V k' l' :=
    fun e => (RoomFlag.label_eq_iff hl h).1 e
  have hspec : ∀ φ k, L.IsSpecial (chainList cells).2 k φ → k ≠ 2 := by
    rintro φ k ⟨m, hm, ⟨j, hj, hout⟩, l, hlm⟩ rfl
    obtain ⟨⟨w, q⟩, hfaces, -⟩ := exists_cell_of_member hl hm
    obtain ⟨a, ha, hCa⟩ := hfaces _ hlm
    obtain rfl : a = φ.label hl h 2 l := Fin.ext ha
    rw [φ.labelFace_label hl h] at hCa
    obtain ⟨s, hs⟩ := levelEnds_nonempty l
    obtain ⟨S, -, hS⟩ := hCa
    have hroom := eq_of_forall_fibreEnd_mem h φ.room s (w := w) (q := q) fun e => by
      refine (h.isCellFamily.mem_of_mem_faceSet (S := S) ?_).2
      rw [hS]
      exact (RoomFlag.fibreEnd_mem_overFace_iff h φ).2 ⟨Finset.mem_univ _, hs⟩
    obtain ⟨b, rfl, hCb⟩ := hfaces j hj
    rw [hroom] at hCb
    exact hout b (mem_range_baseLabels_of_room hl h htwo φ.room hCb) rfl
  refine ⟨fun φ c hc => ?_, fun m hm ⟨i, hi, him⟩ => ?_, fun φ ψ k k' l l' e =>
    (RoomFlag.image_mid_eq_of_overFace_eq h (hface e)).2.1, fun φ ψ k l l' e => ?_,
    fun φ ψ k l l' e => (RoomFlag.image_mid_eq_of_overFace_eq h (hface e)).2.2, hspec⟩
  · let s : Finset (Fin ((chainList cells).1 + 1)) :=
      insert (φ.label hl h 2 none) (c.map fun p => φ.label hl h p.1 p.2).toFinset
    have hs : ∀ a ∈ s, ∃ p : Fin 3 × Bundle.Level, (p = (2, none) ∨ p ∈ c) ∧
        φ.label hl h p.1 p.2 = a := by
      intro a ha
      simp only [s, Finset.mem_insert, List.mem_toFinset, List.mem_map] at ha
      rcases ha with rfl | ⟨p, hp, rfl⟩
      exacts [⟨(2, none), Or.inl rfl, rfl⟩, ⟨p, Or.inr hp, rfl⟩]
    obtain ⟨m, hm, hmm⟩ := hl.exists_member h.isCellFamily (s := s) (Finset.insert_nonempty _ _)
      ⟨fun a ha => by
        obtain ⟨p, -, rfl⟩ := hs a ha
        exact ⟨⟨φ.room.tet, φ.room.pos⟩, by
          rw [φ.labelFace_label hl h]; exact φ.isFaceOf_overFace h _ _⟩,
      fun a ha b hb => by
        obtain ⟨p, hp, rfl⟩ := hs a ha
        obtain ⟨p', hp', rfl⟩ := hs b hb
        rw [φ.labelFace_label hl h, φ.labelFace_label hl h]
        have htop : ∀ p : Fin 3 × Bundle.Level, Bundle.IsBelow p (2, none) := fun p =>
          ⟨Fin.le_last _, Or.inl rfl⟩
        rcases hp with rfl | hp
        · exact Or.inr (φ.overFace_mono (htop _))
        rcases hp' with rfl | hp'
        · exact Or.inl (φ.overFace_mono (htop _))
        exact (List.Pairwise.forall_of_forall_of_flip
          (R := fun p q => Bundle.IsBelow p q ∨ Bundle.IsBelow q p)
          (fun p _ => Or.inl ⟨le_rfl, Or.inr rfl⟩) (hc.imp fun g => Or.inl g)
          (hc.imp fun g => Or.inr g) hp hp').imp φ.overFace_mono φ.overFace_mono⟩
    exact ⟨m, hm, fun p hp => hmm _ (Finset.mem_insert_of_mem
      (List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩)))⟩
  · obtain ⟨c, hfaces, hnest⟩ := exists_cell_of_member hl hm
    obtain ⟨a₀, ha₀, hmax⟩ := (Finset.univ.filter fun a : Fin ((chainList cells).1 + 1) =>
      a ∈ L.range ∧ (a : ℕ) ∈ m).exists_max_image
        (fun a => (IsCellListing.labelFace cells point a).card)
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, him⟩⟩
    obtain ⟨-, hr₀, hm₀⟩ := Finset.mem_filter.1 ha₀
    obtain ⟨ψ, k₀, l₀, e₀⟩ := (mem_range_baseLabels_iff hl h htwo).1 hr₀
    obtain ⟨φ, -, hφ⟩ := exists_flag_of_nested h ψ.room (φ₀ := ψ) rfl
      {C | ∃ a, (a ∈ L.range ∧ (a : ℕ) ∈ m) ∧ IsCellListing.labelFace cells point a = C}
      (by
        rintro C ⟨a, ⟨ha, ham⟩, rfl⟩
        obtain ⟨χ, k, l, e⟩ := (mem_range_baseLabels_iff hl h htwo).1 ha
        obtain ⟨S, -, hS⟩ := ψ.isFaceOf_overFace h k₀ l₀
        rw [e]
        refine h.isCellFamily.isFaceOf_of_subset (χ.isFaceOf_overFace h k l) fun y hy =>
          (h.isCellFamily.mem_of_mem_faceSet (S := S) ?_).2
        rw [hS, ← e₀]
        rw [← e] at hy
        rcases hnest a a₀ ham hm₀ with g | g
        · exact g hy
        · rwa [Finset.eq_of_subset_of_card_le g
            (hmax a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, ham⟩))])
      (by rintro C ⟨a, ha, rfl⟩ D ⟨b, hb, rfl⟩; exact hnest a b ha.2 hb.2)
    refine ⟨φ, cellLevels.filter fun p => decide ((φ.label hl h p.1 p.2 : ℕ) ∈ m), ?_, ?_⟩
    · have hpair : cellLevels.Pairwise fun p q =>
          Bundle.IsBelow p q ∨ Bundle.IsBelow q p → Bundle.IsBelow p q := by
        unfold cellLevels Bundle.IsBelow
        decide
      refine (hpair.filter _).imp_of_mem fun {p q} hp hq g => g ?_
      have hp' := of_decide_eq_true (List.mem_filter.1 hp).2
      have hq' := of_decide_eq_true (List.mem_filter.1 hq).2
      refine (hnest _ _ hp' hq').imp ?_ ?_ <;> rw [φ.labelFace_label hl h, φ.labelFace_label hl h]
      exacts [φ.isBelow_of_overFace_subset h, φ.isBelow_of_overFace_subset h]
    · ext a
      simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro ha
        obtain ⟨k, l, e⟩ := hφ _ ⟨a, ha, rfl⟩
        have : φ.label hl h k l = a :=
          hl.labelFace_spec.1 ((φ.labelFace_label hl h k l).trans e.symm)
        exact ⟨(k, l), ⟨mem_cellLevels _, by rw [this]; exact ha.2⟩, this⟩
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        exact ⟨⟨φ, p.1, p.2, rfl⟩, hp⟩
  · obtain ⟨hmid, -, -⟩ := RoomFlag.image_mid_eq_of_overFace_eq h (hface e)
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
    · rw [RoomFlag.midSet_zero, RoomFlag.midSet_zero, Finset.singleton_inj] at hmid
      refine (RoomFlag.cellOf_zero_eq_or_core h htwo hlink hmid).imp_right ?_
      rintro ⟨w, q, hq, hmem⟩
      refine ⟨isSpecial_of_core hl h htwo φ 0 (some false) hq fun y hy => ?_,
        isSpecial_of_core hl h htwo ψ 0 (some false) hq fun y hy => ?_⟩ <;>
        obtain ⟨⟨d, s⟩, hd, rfl⟩ := Finset.mem_image.1 hy <;>
        obtain rfl := Finset.mem_singleton.1 (Finset.mem_product.1 hd).1
      · exact hmem s
      · obtain ⟨f, hf⟩ := exists_flip_of_fibreMid_eq h ψ.room.between hmid.symm
        rw [hf s]
        exact hmem _
    · exact Or.inl (RoomFlag.cellOf_one_eq h htwo hmid)
    · refine Or.inl (RoomFlag.cellOf_two_eq h htwo ?_)
      obtain ⟨s, hs⟩ := levelEnds_nonempty l'
      obtain ⟨S, -, hS⟩ := φ.isFaceOf_overFace h 2 l
      exact Room.ext' h.numbers (eq_of_forall_fibreEnd_mem h ψ.room s (w := φ.room.tet)
        (q := φ.room.pos) fun d => (h.isCellFamily.mem_of_mem_faceSet (S := S) (by
          rw [hS, hface e]
          exact (RoomFlag.fibreEnd_mem_overFace_iff h ψ).2 ⟨Finset.mem_univ _, hs⟩)).2)

/-- A label over a side is over one side. -/
theorem cellOf_one_eq_of_lab_eq {φ ψ : RoomFlag x} {l l' : Bundle.Level}
    (he : (baseLabels hl h htwo).lab φ 1 l = (baseLabels hl h htwo).lab ψ 1 l') :
    (baseSurface h htwo).cellOf 1 φ = (baseSurface h htwo).cellOf 1 ψ :=
  RoomFlag.cellOf_one_eq h htwo
    (RoomFlag.image_mid_eq_of_overFace_eq h ((RoomFlag.label_eq_iff hl h).1 he)).1

/-- One label over corners of one side or polygon is over one corner. -/
theorem cellOf_zero_eq_of_lab_eq {φ ψ : RoomFlag x} {l l' : Bundle.Level} {k : Fin 3} (hk : k ≠ 0)
    (he : (baseLabels hl h htwo).lab φ 0 l = (baseLabels hl h htwo).lab ψ 0 l')
    (hc : (baseSurface h htwo).cellOf k φ = (baseSurface h htwo).cellOf k ψ) :
    (baseSurface h htwo).cellOf 0 φ = (baseSurface h htwo).cellOf 0 ψ := by
  set B := baseSurface h htwo
  obtain ⟨hmid, -, -⟩ :=
    RoomFlag.image_mid_eq_of_overFace_eq h ((RoomFlag.label_eq_iff hl h).1 he)
  rw [RoomFlag.midSet_zero, RoomFlag.midSet_zero, Finset.singleton_inj] at hmid
  -- sameness of a corner is carried around the cell
  have hne : φ.otherMid V ≠ φ.mid V := fun g =>
    φ.otherEdge_spec.1 (fibreMid_injective h φ.room g)
  have hinv : ∀ a b, B.SameCell 1 a b → ∀ c₀,
      ((a.mid V = φ.mid V → B.cellOf 0 a = c₀) ∧
        (a.otherMid V = φ.mid V → B.cellOf 0 (B.sv a) = c₀)) ↔
      ((b.mid V = φ.mid V → B.cellOf 0 b = c₀) ∧
        (b.otherMid V = φ.mid V → B.cellOf 0 (B.sv b) = c₀)) := by
    intro a b hab c₀
    induction hab with
    | rel a b hab =>
      rcases hab with ⟨-, rfl⟩ | ⟨g, -⟩ | ⟨-, rfl⟩
      · rw [B.sv_sv, show (B.sv a).mid V = a.otherMid V from rfl,
          show (B.sv a).otherMid V = a.mid V from a.otherMid_changeVertex]
        exact And.comm
      · exact absurd rfl g
      · have hac : (B.sf a).mid V = a.mid V ∧ (B.sf a).otherMid V = a.otherMid V :=
          (a.across_cases V).elim (fun g => g.2) fun g => by
            show (a.across V).mid V = _ ∧ _
            rw [g.1]; exact ⟨rfl, congrArg (fun c => c.otherMid V) g.1⟩
        have hsf : ∀ b, B.cellOf 0 (B.sf b) = B.cellOf 0 b := fun b =>
          (B.cellOf_eq_iff.2 (.rel _ _ (Or.inr (Or.inr ⟨by decide, rfl⟩)))).symm
        rw [hac.1, hac.2, B.sv_sf, hsf, hsf]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
  · exact absurd rfl hk
  · exact (((hinv φ ψ (B.cellOf_eq_iff.1 hc) (B.cellOf 0 φ)).1
      ⟨fun _ => rfl, fun g => absurd g hne⟩).1 hmid.symm).symm
  · have hroom : ∀ a b, B.SameCell 2 a b → a.room = b.room := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨g, -⟩
        exacts [rfl, rfl, absurd rfl g]
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    rcases RoomFlag.eq_or_eq_changeEdge h (hroom _ _ (B.cellOf_eq_iff.1 hc)) hmid with rfl | rfl
    · rfl
    · exact B.cellOf_eq_iff.2 (.rel _ _ (Or.inr (Or.inl ⟨by decide, rfl⟩)))

/-- **A special cell is on the boundary.** -/
theorem exists_across_eq_self_of_special (hlink : IsEdgeLinked V) {φ : RoomFlag x} {k : Fin 3}
    (hφ : (baseLabels hl h htwo).IsSpecial (chainList cells).2 k φ) :
    ∃ ψ, (baseSurface h htwo).cellOf k ψ = (baseSurface h htwo).cellOf k φ ∧
      (baseSurface h htwo).sf ψ = ψ := by
  classical
  have hk := (isPartOf_baseLabels hl h htwo hlink).special_ne φ k hφ
  obtain ⟨m, hm, ⟨j, hj, hout⟩, l, hlm⟩ := hφ
  obtain ⟨⟨w, q⟩, hfaces, -⟩ := exists_cell_of_member hl hm
  have hq : IsCore q := by
    intro k' hk'
    obtain ⟨b, rfl, S, ⟨i, hi⟩, hS⟩ := hfaces j hj
    exact hout b (mem_range_baseLabels_of_room hl h htwo
      ⟨w, q, k', hk', ⟨_, cutPoint_mem_cutBody i⟩⟩ ⟨S, ⟨i, hi⟩, hS⟩) rfl
  obtain ⟨a, ha, hCa⟩ := hfaces _ hlm
  obtain rfl : a = φ.label hl h k l := Fin.ext ha
  rw [φ.labelFace_label hl h] at hCa
  obtain ⟨S, -, hS⟩ := hCa
  obtain ⟨s, hs⟩ := levelEnds_nonempty l
  have hmem : ∀ e ∈ φ.corners k, fibreEnd V φ.room.pos φ.room.typ (e, s) ∈
      cell positionForm (fun _ => sumOne) (fun a : Σ t, Position x t => placeMap V a.1) ⟨w, q⟩ :=
    fun e he => (h.isCellFamily.mem_of_mem_faceSet (S := S) (by
      rw [hS]
      exact (RoomFlag.fibreEnd_mem_overFace_iff h φ).2 ⟨he, hs⟩)).2
  have hedge : φ.edge ∈ φ.corners k :=
    φ.corners_mono (Fin.zero_le k) (Finset.mem_singleton_self _)
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
  · obtain ⟨⟨b₁, hb₁⟩, b₂, hb₂⟩ := mem_range_of_fibreEnd_mem h φ.room _ (hmem _ hedge)
    rcases RoomFlag.exists_flag_or_core_of_path h htwo φ (hlink φ.room.tet w φ.edge.1.1 φ.edge.1.2
      b₁ b₂ φ.edge.ne hb₁.symm hb₂.symm) with ⟨χ, rfl, hχm, -⟩ | ⟨η, hηc, hη, -⟩
    swap
    · exact ⟨η, hηc, hη⟩
    exfalso
    obtain ⟨f, hf⟩ := exists_flip_of_fibreMid_eq h φ.room.between hχm.symm
    obtain ⟨y, hy, hye⟩ := hmem _ hedge
    obtain ⟨-, z, hz, hze⟩ := fibreEnd_mem_cell h χ.room (χ.edge, xor s f)
    obtain rfl : z = y :=
      placeMap_injective h.label_injective _ (hze.trans ((hf s).symm.trans hye.symm))
    obtain rfl : χ.room.pos = q := eq_pos_of_mem h χ.room.between hz hy
    exact hq χ.room.typ χ.room.between
  · refine ⟨φ, rfl, RoomFlag.across_eq_self_of_core h htwo φ hq (fun b hb => ?_) (hmem _ hedge)⟩
    have hside := fun e he => mem_range_of_fibreEnd_mem h φ.room (e, s) (hmem e he)
    rcases φ.otherEdge_spec.2.2.1 b with g | g | g | g | g
    · exact absurd g hb
    all_goals subst g
    exacts [(hside _ hedge).1, (hside _ hedge).2,
      (hside φ.otherEdge (by simp [RoomFlag.corners])).1,
      (hside φ.otherEdge (by simp [RoomFlag.corners])).2]
  · exact absurd rfl hk

end LowDimensionalTopology.Tower
