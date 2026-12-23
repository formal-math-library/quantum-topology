/-
The sides of periodic lines in the walls of a lift.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PeriodicBand
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PeriodicLine

/-!
# Periodic walls

In the lift of a naming let every trace curve be infinite, the twins lie apart, and the
translations that keep a wall commute.  A line has two sides in its wall, neither of them small,
that is with finitely many orbits of a translation.  Two lines do not cross, so one of the four
intersections of their sides is empty, and the regions between a line and a translate of it are
small.

## Main definitions

* `LowDimensionalTopology.Tower.Carried.IsPeriodicWalls`: the hypotheses on the lift.
* `LowDimensionalTopology.Tower.Carried.IsWallSet`, `LowDimensionalTopology.Tower.Carried.endSet`: sets of patches of a
  wall and the traces where they end.
* `LowDimensionalTopology.Tower.Carried.IsLineSide`: a side of a line.

## Main results

* `LowDimensionalTopology.Tower.Carried.IsLineSide.subset_or_disjoint`: lines do not cross.
* `LowDimensionalTopology.Tower.Carried.IsLineSide.not_hasFiniteOrbits`: sides are not small.
* `LowDimensionalTopology.Tower.Carried.exists_band`: a line and a translate bound a small set.
* `LowDimensionalTopology.Tower.Carried.hasFiniteOrbits_of_pair`: what keeps two lines is small.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.Carried

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}

/-- A region or trace of the lift. -/
abbrev Site (G : Type) (x : τ × Fin 10 → ℕ) : Type :=
  CellFlag (liftCoordinates G x) × ℕ

variable (hκ hx) in
/-- Flags in one wall of the lift. -/
def wallSetoid : Setoid (CellFlag (liftCoordinates G x)) :=
  flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))

variable (N hκ) in
/-- The lift is an exact simply connected surface whose trace curves are infinite, whose twins lie
in different walls, and in which the translations that keep a wall commute. -/
structure IsPeriodicWalls : Prop where
  /-- The translations are read off the edges. -/
  placed : IsEdgePlaced g κ
  /-- No translation is an involution. -/
  noInvolution : ∀ a : G, a * a = 1 → a = 1
  /-- The lift is exact. -/
  surface : IsExactSurface (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
  /-- The lift is simply connected. -/
  simplyConnected : IsFlipSimplyConnected ![endPerm (liftCoordinates G x),
    sidePerm (liftCoordinates G x), (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)]
  /-- No trace curve closes up. -/
  infinite : ∀ p, (N.lift hκ).IsTrace p.1 p.2 → {q | (N.lift hκ).traceSetoid p q}.Infinite
  /-- Twins lie apart. -/
  twins : ∀ p, (N.lift hκ).IsTrace p.1 p.2 →
    ¬ wallSetoid hx hκ ((N.lift hκ).twin p).1 p.1
  /-- The translations of one wall commute. -/
  commute : ∀ ψ a b, wallSetoid hx hκ ψ (translate a ψ) → wallSetoid hx hκ ψ (translate b ψ) →
    Commute a b

variable (N hκ) in
/-- The regions of the wall of a flag. -/
def wallRegions (ψ : CellFlag (liftCoordinates G x)) : Set (Site G x) :=
  {r | (N.lift hκ).IsRegion r.1 r.2 ∧ wallSetoid hx hκ ψ r.1}

variable (N hκ) in
/-- The traces where a set of regions ends. -/
def endSet (K : Set (Site G x)) : Set (Site G x) :=
  {r | (N.lift hκ).IsTrace r.1 r.2 ∧ ¬ (r ∈ K ↔ (r.1, r.2 + 1) ∈ K)}

variable (N hκ) in
/-- A union of patches in the wall of a flag. -/
structure IsWallSet (ψ : CellFlag (liftCoordinates G x)) (K : Set (Site G x)) : Prop where
  /-- A patch is in it as a whole. -/
  patch : ∀ a b, (N.lift hκ).patchSetoid a b → (a ∈ K ↔ b ∈ K)
  /-- It lies in the wall. -/
  subset : K ⊆ wallRegions N hκ ψ

variable {ψ : CellFlag (liftCoordinates G x)} {K L : Set (Site G x)} {p q r : Site G x}

/-- An end has one side in the set. -/
theorem mem_endSet_iff (hr : (N.lift hκ).IsTrace r.1 r.2) (j : Bool) :
    r ∈ endSet N hκ K ↔ ¬ (traceSide r j ∈ K ↔ traceSide r (!j) ∈ K) := by
  obtain ⟨φ, v⟩ := r
  simp only [endSet, Set.mem_ofPred_eq, hr, true_and]
  rcases eq_or_ne j (decide (v % 2 = 1)) with rfl | h
  · rw [Naming.traceSide_lower, Naming.traceSide_upper]
  · rw [Bool.eq_not_of_ne h, Bool.not_not, Naming.traceSide_lower, Naming.traceSide_upper]
    exact not_congr iff_comm

/-- The regions beside a trace are in its wall. -/
theorem traceSide_mem_wallRegions (hr : (N.lift hκ).IsTrace r.1 r.2)
    (hW : wallSetoid hx hκ ψ r.1) (j : Bool) : traceSide r j ∈ wallRegions N hκ ψ :=
  ⟨(N.lift hκ).isRegion_traceSide hr j, hW⟩

/-- The wall is a union of patches. -/
theorem isWallSet_wallRegions : IsWallSet N hκ ψ (wallRegions N hκ ψ) where
  patch _ _ h := and_congr ((N.lift hκ).isRegion_iff_of_patch h)
    ⟨fun h' => Setoid.trans' _ h' (Naming.flagSetoid_of_patchSetoid h),
      fun h' => Setoid.trans' _ h' (Setoid.symm' _ (Naming.flagSetoid_of_patchSetoid h))⟩
  subset := subset_rfl

namespace IsWallSet

/-- Intersections. -/
theorem inter (hK : IsWallSet N hκ ψ K) (hL : IsWallSet N hκ ψ L) : IsWallSet N hκ ψ (K ∩ L) :=
  ⟨fun a b h => and_congr (hK.patch a b h) (hL.patch a b h), fun _ h => hK.subset h.1⟩

/-- Unions. -/
theorem union (hK : IsWallSet N hκ ψ K) (hL : IsWallSet N hκ ψ L) : IsWallSet N hκ ψ (K ∪ L) :=
  ⟨fun a b h => or_congr (hK.patch a b h) (hL.patch a b h),
    fun _ h => h.elim (fun h => hK.subset h) fun h => hL.subset h⟩

/-- Differences. -/
theorem diff (hK : IsWallSet N hκ ψ K) (hL : IsWallSet N hκ ψ L) : IsWallSet N hκ ψ (K \ L) :=
  ⟨fun a b h => and_congr (hK.patch a b h) (not_congr (hL.patch a b h)),
    fun _ h => hK.subset h.1⟩

/-- The sides of the traces of one curve are alike. -/
theorem mem_iff_of_traceSetoid (hK : IsWallSet N hκ ψ K) (h : (N.lift hκ).traceSetoid p q)
    (j : Bool) : traceSide p j ∈ K ↔ traceSide q j ∈ K :=
  hK.patch _ _ ((N.lift hκ).patchSetoid_traceSide h j)

/-- An end lies in the wall. -/
theorem wall_of_mem_endSet (hK : IsWallSet N hκ ψ K) (h : r ∈ endSet N hκ K) :
    wallSetoid hx hκ ψ r.1 := by
  by_cases ha : r ∈ K
  · exact (hK.subset ha).2
  · by_contra hW
    exact h.2 (iff_of_false ha fun hb => hW (hK.subset hb).2)

/-- **Without ends a set is empty or the wall.** -/
theorem eq_empty_or_wall (hK : IsWallSet N hκ ψ K) (h : ∀ r, r ∉ endSet N hκ K) :
    K = ∅ ∨ K = wallRegions N hκ ψ := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨a, ha⟩ := hne
    refine Or.inr (Set.Subset.antisymm hK.subset fun b hb => ?_)
    have e := Naming.eq_on_component (M := N.lift hκ) (F := fun c => decide (c ∈ K))
      (fun c d hcd => decide_eq_decide.2 (hK.patch c d hcd))
      (fun φ v _ hv => decide_eq_decide.2 (not_not.1 fun hne => h (φ, v) ⟨hv, hne⟩))
      (hK.subset ha).1 hb.1 (hK.subset ha).2 hb.2
    exact (decide_eq_decide.1 e).1 ha
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)

end IsWallSet

variable (N hκ) in
/-- A side of the line of a trace in the wall of a flag. -/
structure IsLineSide (ψ : CellFlag (liftCoordinates G x)) (p : Site G x) (K : Set (Site G x)) :
    Prop extends IsWallSet N hκ ψ K where
  /-- It ends at this line alone. -/
  endSet_eq : ∀ r, (N.lift hκ).IsTrace r.1 r.2 →
    (r ∈ endSet N hκ K ↔ (N.lift hκ).traceSetoid p r)

namespace IsLineSide

variable (hK : IsLineSide N hκ ψ p K)
include hK

/-- Elsewhere the two sides of a trace are alike. -/
theorem mem_iff_not (hr : (N.lift hκ).IsTrace r.1 r.2) (hne : ¬ (N.lift hκ).traceSetoid p r)
    (i j : Bool) : traceSide r i ∈ K ↔ traceSide r j ∈ K := by
  have h : traceSide r i ∈ K ↔ traceSide r (!i) ∈ K :=
    not_not.1 fun h => hne ((hK.endSet_eq r hr).1 ((mem_endSet_iff hr i).2 h))
  rcases Bool.eq_or_eq_not j i with rfl | rfl
  exacts [Iff.rfl, h]

variable (hp : (N.lift hκ).IsTrace p.1 p.2)
include hp

/-- Exactly one side of the line is in it. -/
theorem mem_not_iff (j : Bool) : traceSide p (!j) ∈ K ↔ traceSide p j ∉ K := by
  have h := (mem_endSet_iff hp j).1 ((hK.endSet_eq p hp).2 (Setoid.refl' _ _))
  tauto

/-- The line is in the wall. -/
theorem wall : wallSetoid hx hκ ψ p.1 :=
  hK.wall_of_mem_endSet ((hK.endSet_eq p hp).2 (Setoid.refl' _ _))

omit hp in
/-- The other side. -/
theorem compl : IsLineSide N hκ ψ p (wallRegions N hκ ψ \ K) where
  toIsWallSet := isWallSet_wallRegions.diff hK.toIsWallSet
  endSet_eq r hr := by
    refine Iff.trans ?_ (hK.endSet_eq r hr)
    by_cases hW : wallSetoid hx hκ ψ r.1
    · simp only [endSet, Set.mem_ofPred_eq, hr, true_and, Set.mem_sdiff,
        show r ∈ wallRegions N hκ ψ from ⟨hr.isRegion.1, hW⟩,
        show (r.1, r.2 + 1) ∈ wallRegions N hκ ψ from ⟨hr.isRegion.2, hW⟩]
      tauto
    · exact iff_of_false (fun h => hW ((isWallSet_wallRegions.diff hK.toIsWallSet
        ).wall_of_mem_endSet h)) fun h => hW (hK.wall_of_mem_endSet h)

/-- **A side has two kinds of lines beside it.** -/
theorem subset_or_disjoint (hq : (N.lift hκ).IsTrace q.1 q.2) (hL : IsLineSide N hκ ψ q L)
    (hne : ¬ (N.lift hκ).traceSetoid p q) (hout : traceSide q true ∉ K) :
    K ⊆ L ∨ Disjoint K L := by
  have hqK : ∀ j, traceSide q j ∉ K := fun j h => hout ((hK.mem_iff_not hq hne true j).2 h)
  have key : ∀ M : Set (Site G x), IsLineSide N hκ ψ q M → (∀ j, traceSide p j ∉ M) →
      K ∩ M = ∅ := by
    intro M hM hpM
    have hnone : ∀ r, r ∉ endSet N hκ (K ∩ M) := fun r h => by
      have hr := h.1
      have hend := (mem_endSet_iff hr true).1 h
      simp only [Set.mem_inter_iff, Bool.not_true] at hend
      by_cases hrp : (N.lift hκ).traceSetoid p r
      · have e : ∀ j, traceSide r j ∉ M := fun j h' =>
          hpM j ((hM.mem_iff_of_traceSetoid hrp j).2 h')
        simp [e] at hend
      by_cases hrq : (N.lift hκ).traceSetoid q r
      · have e : ∀ j, traceSide r j ∉ K := fun j h' =>
          hqK j ((hK.mem_iff_of_traceSetoid hrq j).2 h')
        simp [e] at hend
      exact hend (and_congr (hK.mem_iff_not hr hrp true false) (hM.mem_iff_not hr hrq true false))
    rcases (hK.toIsWallSet.inter hM.toIsWallSet).eq_empty_or_wall hnone with h | h
    · exact h
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, traceSide q j ∈ M := by
        by_cases h' : traceSide q true ∈ M
        exacts [⟨_, h'⟩, ⟨!true, (hM.mem_not_iff hq true).2 h'⟩]
      exact hqK j (h.ge (hM.subset hj)).1
  have hpq : ¬ (N.lift hκ).traceSetoid q p := fun h => hne (Setoid.symm' _ h)
  by_cases hpL : traceSide p true ∈ L
  · have h := key _ (hL.compl) fun j h => h.2 ((hL.mem_iff_not hp hpq true j).1 hpL)
    exact Or.inl fun a ha => not_not.1 fun h' =>
      Set.eq_empty_iff_forall_notMem.1 h a ⟨ha, hK.subset ha, h'⟩
  · have h := key L hL fun j h => hpL ((hL.mem_iff_not hp hpq true j).2 h)
    exact Or.inr (Set.disjoint_iff_inter_eq_empty.2 h)

/-- **A side is not small.** -/
theorem not_hasFiniteOrbits [Finite τ] (hP : IsPeriodicWalls N hκ) (k : G) :
    ¬ HasFiniteOrbits k (Prod.fst '' K) := by
  classical
  intro hfin
  obtain ⟨a, n, f, hf, hf0⟩ := Naming.exists_periodicLine (N := N) (hκ := hκ) hP.noInvolution hp
    (hP.infinite p hp)
  let F : Site G x → Bool := fun c => decide (c ∈ K)
  have hF : {c | F c = true} = K := Set.ext fun c => decide_eq_true_iff
  have hjump : ∀ c, (N.lift hκ).IsTrace c.1 c.2 → (jumpsIn F c ↔ c ∈ Set.range f) := by
    intro c hc
    rw [hf.range_eq, hf0, Set.mem_ofPred_eq, ← hK.endSet_eq c hc]
    simp [jumpsIn, F, endSet, hc]
  have hpatch : ∀ c d, (N.lift hκ).patchSetoid c d → F c = F d := fun c d h =>
    decide_eq_decide.2 (hK.patch c d h)
  have hregion : ∀ c, F c = true → (N.lift hκ).IsRegion c.1 c.2 := fun c h =>
    (hK.subset (of_decide_eq_true h)).1
  refine hf.not_side hP.placed hpatch hregion (fun c => hf.periodic_of_jump hpatch hregion
    (fun c h => ?_) (fun c hc => ?_) c) (k' := k) (hF ▸ hfin) hjump
  · rw [hf0]
    exact Setoid.trans' _ (Setoid.symm' _ (hK.wall hp)) (hK.subset (of_decide_eq_true h)).2
  · rw [hjump c hc, hjump _ ((N.isTrace_translate hκ a c).2 hc)]
    exact ⟨fun ⟨i, hi⟩ => ⟨i - n, translateRegion_injective a (by
        rw [hf.shift, sub_add_cancel, hi])⟩, fun ⟨i, hi⟩ => ⟨i + n, by rw [← hf.shift, hi]⟩⟩

end IsLineSide

/-- **Every line has a side.** -/
theorem exists_lineSide (hP : IsPeriodicWalls N hκ)
    (hW : wallSetoid hx hκ ψ p.1) : ∃ K, IsLineSide N hκ ψ p K := by
  classical
  obtain ⟨q, hq, hqe, hqs, hqt⟩ := Naming.exists_crossingParity (N := N.lift hκ)
    (C := {r | (N.lift hκ).traceSetoid p r}) hP.surface
    fun a b hab (ha : (N.lift hκ).traceSetoid p a) =>
      Setoid.trans' (N.lift hκ).traceSetoid ha (Relation.EqvGen.rel a b hab)
  have hqpatch : ∀ a b, (N.lift hκ).patchSetoid a b → q a = q b := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨φ, v⟩ := a
      rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
      exacts [(hqe φ v hs).symm, (hqs φ v hs).symm, (hqt φ v hs).symm]
    | refl a => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hset : IsWallSet N hκ ψ {r | r ∈ wallRegions N hκ ψ ∧ q r = 1} :=
    ⟨fun a b h => and_congr (isWallSet_wallRegions.patch a b h) (by rw [hqpatch a b h]),
      fun _ h => h.1⟩
  refine ⟨_, hset, ?_⟩
  rintro ⟨φ, v⟩ hr
  by_cases hW' : wallSetoid hx hκ ψ φ
  · simp only [endSet, Set.mem_ofPred_eq, hr, true_and,
      show (φ, v) ∈ wallRegions N hκ ψ from ⟨hr.isRegion.1, hW'⟩,
      show (φ, v + 1) ∈ wallRegions N hκ ψ from ⟨hr.isRegion.2, hW'⟩, hq, Set.mem_ofPred_eq]
    generalize q (φ, v) = a
    by_cases hC : (N.lift hκ).traceSetoid p (φ, v) <;>
      simp only [hC, if_true, if_false, iff_true, iff_false] <;> revert a <;> decide
  · exact iff_of_false (fun h => hW' (hset.wall_of_mem_endSet h))
      fun h => hW' (Setoid.trans' _ hW (Naming.flagSetoid_of_traceSetoid h))

/-- Translations keep the walls or exchange them. -/
theorem wallSetoid_translate (t : G) {φ χ : CellFlag (liftCoordinates G x)}
    (h : wallSetoid hx hκ φ χ) : wallSetoid hx hκ (translate t φ) (translate t χ) :=
  flagSetoid_translate (hx := hx) hκ t h

/-- A translation that keeps a wall moves each of its flags in it. -/
theorem wallSetoid_translate_self (t : G) {φ χ : CellFlag (liftCoordinates G x)}
    (h : wallSetoid hx hκ φ χ) (ht : wallSetoid hx hκ φ (translate t φ)) :
    wallSetoid hx hκ χ (translate t χ) :=
  Setoid.trans' _ (Setoid.trans' _ (Setoid.symm' _ h) ht) (wallSetoid_translate t h)

/-- **A line and a translate in its wall bound a small set.** -/
theorem exists_band [Finite τ] (hP : IsPeriodicWalls N hκ) (hp : (N.lift hκ).IsTrace p.1 p.2)
    {t : G} (hψ : wallSetoid hx hκ ψ p.1) (ht : wallSetoid hx hκ p.1 (translate t p.1))
    (hne : ¬ (N.lift hκ).traceSetoid p (translateRegion t p)) :
    ∃ k U, IsWallSet N hκ ψ U ∧ HasFiniteOrbits k (Prod.fst '' U) ∧
      ∀ r, (N.lift hκ).IsTrace r.1 r.2 → (r ∈ endSet N hκ U ↔
        (N.lift hκ).traceSetoid p r ∨ (N.lift hκ).traceSetoid (translateRegion t p) r) := by
  obtain ⟨k, n, f, hf, hf0⟩ := Naming.exists_periodicLine (N := N) (hκ := hκ) hP.noInvolution hp
    (hP.infinite p hp)
  have hk : Commute k t := hP.commute p.1 k t (by
    rw [← hf0]
    exact (hf.flagSetoid_translate_iff (f 0).1).2 (Setoid.refl' _ _)) ht
  have hrange : Set.range f = {r | (N.lift hκ).traceSetoid p r} := hf0 ▸ hf.range_eq
  have hstep' : ∀ i, (N.lift hκ).TraceStep (translateRegion t (f i))
      (translateRegion t (f (i + 1))) := fun i => N.traceStep_translate hκ t (hf.step i)
  have hrange' : Set.range (fun i => translateRegion t (f i)) =
      {r | (N.lift hκ).traceSetoid (translateRegion t p) r} := by
    ext r
    refine ⟨?_, fun hr => ?_⟩
    · rintro ⟨i, rfl⟩
      exact N.traceSetoid_translate hκ t ((Set.ext_iff.1 hrange (f i)).1 ⟨i, rfl⟩)
    · have h := N.traceSetoid_translate hκ t⁻¹ hr
      rw [translateRegion_inv_translateRegion] at h
      obtain ⟨i, hi⟩ := (Set.ext_iff.1 hrange _).2 h
      refine ⟨i, ?_⟩
      show translateRegion t (f i) = r
      rw [hi, translateRegion_mul, mul_inv_cancel, translateRegion_one]
  obtain ⟨U, hU⟩ := Naming.exists_periodicBand (N := N) (hκ := hκ) hP.surface hP.simplyConnected
    (f := f) (f' := fun i => translateRegion t (f i)) hf.inj
    ((translateRegion_injective t).comp hf.inj) hf.step hstep'
    (fun a b hab ha => by
      rw [hrange, hrange'] at ha ⊢
      rcases ha with ha | ha
      exacts [Or.inl (Setoid.trans' (N.lift hκ).traceSetoid ha (Relation.EqvGen.rel a b hab)),
        Or.inr (Setoid.trans' (N.lift hκ).traceSetoid ha (Relation.EqvGen.rel a b hab))])
    (by
      rw [hrange, hrange']
      exact Set.disjoint_left.2 fun r h h' => hne (Setoid.trans' _ h (Setoid.symm' _ h')))
    hf.pos hf.shift
    (fun i => by rw [translateRegion_mul, hk.eq, ← translateRegion_mul, hf.shift])
    (by rw [hf0]; exact ht)
  have hset : IsWallSet N hκ ψ ({r | U r = true} ∩ wallRegions N hκ ψ) :=
    ⟨fun a b h => and_congr (by show U a = true ↔ U b = true; rw [hU.patch a b h])
      (isWallSet_wallRegions.patch a b h), fun _ h => h.2⟩
  refine ⟨k, _, hset, hU.finite.mono (Set.image_mono Set.inter_subset_left), fun r hr => ?_⟩
  obtain ⟨φ, v⟩ := r
  by_cases hW' : wallSetoid hx hκ ψ φ
  · have h := hU.jump φ v hr
    rw [hrange, hrange'] at h
    refine Iff.trans ?_ h
    simp only [endSet, Set.mem_ofPred_eq, hr, true_and, Set.mem_inter_iff,
      show (φ, v) ∈ wallRegions N hκ ψ from ⟨hr.isRegion.1, hW'⟩,
      show (φ, v + 1) ∈ wallRegions N hκ ψ from ⟨hr.isRegion.2, hW'⟩, and_true, ne_eq]
    exact not_congr Bool.eq_iff_iff.symm
  · refine iff_of_false (fun h => hW' (hset.wall_of_mem_endSet h)) fun h => hW' ?_
    rcases h with h | h
    · exact Setoid.trans' _ hψ (Naming.flagSetoid_of_traceSetoid h)
    · exact Setoid.trans' _ hψ (Setoid.trans' _ ht (Naming.flagSetoid_of_traceSetoid h))

/-- The translations that keep a line are finitely many up to those of the line. -/
theorem exists_line_cosets {k : G} {n : ℕ} {f : ℤ → Site G x}
    (hf : N.IsPeriodicLine hκ k n f) :
    ∃ S : Set G, S.Finite ∧ ∀ a, (N.lift hκ).traceSetoid (f 0) (translateRegion a (f 0)) →
      ∃ m : ℤ, ∃ s ∈ S, a = k ^ m * s := by
  have key : ∀ a b : G, translateRegion a (f 0) = translateRegion b (f 0) → a = b := fun a b h =>
    (inv_mul_eq_one.1 (eq_one_of_translate_eq (k := b⁻¹ * a) (ψ := (f 0).1) (by
      rw [translate_mul, show translate a (f 0).1 = translate b (f 0).1 from congrArg Prod.fst h,
        translate_inv_translate]))).symm
  refine ⟨(fun s => translateRegion s (f 0)) ⁻¹' (f '' Set.Ico (0 : ℤ) n),
    Set.Finite.preimage (fun a _ b _ h => key a b h) ((Set.finite_Ico _ _).image f), fun a ha => ?_⟩
  obtain ⟨i, hi⟩ := (Set.ext_iff.1 hf.range_eq _).2 ha
  have hn : (n : ℤ) ≠ 0 := by have := hf.pos; omega
  refine ⟨i / n, k ^ (-(i / n)) * a, ⟨i % n,
    ⟨Int.emod_nonneg i hn, Int.emod_lt_of_pos i (by have := hf.pos; omega)⟩, ?_⟩,
    by rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]⟩
  show f (i % n) = translateRegion (k ^ (-(i / n)) * a) (f 0)
  rw [← translateRegion_mul, ← hi, hf.shift_zpow]
  congr 1
  have := Int.emod_add_mul_ediv i n
  linarith

/-- **A set kept only by translations that keep two lines is small.** -/
theorem hasFiniteOrbits_of_pair [Finite τ] (hP : IsPeriodicWalls N hκ)
    (hp : (N.lift hκ).IsTrace p.1 p.2) (hK : ∀ r ∈ K, (N.lift hκ).IsRegion r.1 r.2)
    (hpair : ∀ r ∈ K, ∀ t, translateRegion t r ∈ K → wallSetoid hx hκ p.1 (translate t p.1) ∧
      ((N.lift hκ).traceSetoid p (translateRegion t p) ∨
        (N.lift hκ).traceSetoid q (translateRegion t p))) :
    ∃ k, wallSetoid hx hκ p.1 (translate k p.1) ∧
      ¬ HasFiniteOrbits k {χ | wallSetoid hx hκ p.1 χ} ∧ HasFiniteOrbits k (Prod.fst '' K) := by
  classical
  obtain ⟨k, n, f, hf, hf0⟩ := Naming.exists_periodicLine (N := N) (hκ := hκ) hP.noInvolution hp
    (hP.infinite p hp)
  subst hf0
  have hkW : wallSetoid hx hκ (f 0).1 (translate k (f 0).1) :=
    (hf.flagSetoid_translate_iff (f 0).1).2 (Setoid.refl' _ _)
  refine ⟨k, hkW, hf.not_hasFiniteOrbits hP.placed hP.surface, ?_⟩
  obtain ⟨S, hS, hcoset⟩ := exists_line_cosets hf
  -- a translation to the second line, if there is one
  let E : Set G := {b | wallSetoid hx hκ (f 0).1 (translate b (f 0).1) ∧
    (N.lift hκ).traceSetoid q (translateRegion b (f 0))}
  obtain ⟨b, hb⟩ : ∃ b, E.Nonempty → b ∈ E := by
    rcases E.eq_empty_or_nonempty with h | ⟨b, hb⟩
    exacts [⟨1, fun h' => absurd h' (by simp [h])⟩, ⟨b, fun _ => hb⟩]
  let S' : Set G := S ∪ (b * ·) '' S
  have hS' : S'.Finite := hS.union (hS.image _)
  have hmem : ∀ r ∈ K, ∀ t, translateRegion t r ∈ K → ∃ m : ℤ, ∃ s ∈ S', t = k ^ m * s := by
    intro r hr t ht
    obtain ⟨htW, h | h⟩ := hpair r hr t ht
    · obtain ⟨m, s, hs, rfl⟩ := hcoset t h
      exact ⟨m, s, Or.inl hs, rfl⟩
    · obtain ⟨hbW, hbq⟩ := hb ⟨t, htW, h⟩
      have h' := N.traceSetoid_translate hκ b⁻¹ (Setoid.trans' _ (Setoid.symm' _ hbq) h)
      rw [translateRegion_inv_translateRegion, translateRegion_mul] at h'
      obtain ⟨m, s, hs, e⟩ := hcoset _ h'
      refine ⟨m, b * s, Or.inr ⟨s, hs, rfl⟩, ?_⟩
      rw [inv_mul_eq_iff_eq_mul.1 e, ← mul_assoc, ← mul_assoc,
        ((hP.commute _ k b hkW hbW).zpow_left m).eq]
  -- one region of the set over each region below
  let B : Set (CellFlag x × ℕ) := (fun r => (flagBelow r.1, r.2)) '' K
  have hBfin : B.Finite := (N.finite_regions (T := Set.univ) Set.finite_univ).subset (by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨trivial, (N.isRegion_lift hκ r.1 r.2).1 (hK r hr)⟩)
  have hex : ∀ c ∈ B, ∃ r ∈ K, (flagBelow r.1, r.2) = c := fun c hc => hc
  choose rep hrepK hrep using hex
  refine HasFiniteOrbits.of_finite (R := ⋃ c : B, (fun s => translate s (rep c c.2).1) '' S')
    (have := hBfin.to_subtype; Set.finite_iUnion fun _ => hS'.image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  have hc : (flagBelow r.1, r.2) ∈ B := ⟨r, hr, rfl⟩
  obtain ⟨t, ht⟩ := exists_eq_translate (congrArg Prod.fst (hrep _ hc))
  have htr : translateRegion t (rep _ hc) = r :=
    Prod.ext ht.symm (congrArg Prod.snd (hrep _ hc) :)
  obtain ⟨m, s, hs, rfl⟩ := hmem _ (hrepK _ hc) t (htr.symm ▸ hr)
  refine ⟨translate s (rep _ hc).1, Set.mem_iUnion.2 ⟨⟨_, hc⟩, s, hs, rfl⟩, m, ?_⟩
  exact (translate_mul _ _ _).symm.trans ht.symm

end LowDimensionalTopology.Tower.Carried
