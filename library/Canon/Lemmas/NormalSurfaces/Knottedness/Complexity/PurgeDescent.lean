/-
A purge does not raise the potential.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Shrinking
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Plate
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Restrict
import Canon.Lemmas.NormalSurfaces.Knottedness.RestTable

/-!
# The potential through a purge

Plates are prisms between two lakes, so plating shrinks the core, and so do the ungluing, the
leaving out and the truncation that follow it in a purge.  Hence a purge keeps the core cells
small, does not raise the potential, and keeps it only when every core cell is outside the
collapsed groups and the product part.

## Main results

* `PatternedComplex.PlateData.isShrinking_plated`.
* `PatternedComplex.IsPurgedBy.stagePotential_le_and`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

open scoped Classical

variable {C : PatternedComplex}

namespace PlateData

variable (D : C.PlateData)

/-- The cell of a kept dart is kept. -/
theorem cellDarts_subset_kept {x : Fin C.size} (hx : x ∈ D.kept) : cellDarts x ⊆ D.kept :=
  cellDarts_subset_of_closed D.rot_mem D.flip_mem hx

/-- The darts of the plate of a side. -/
noncomputable def plateDarts (i : Fin D.sides) : Finset (Fin (C.plated D).size) :=
  ({v | (∃ k j, D.succ.SameCycle i k ∧ v = .side (k, j)) ∨
      ∃ k f, D.succ.SameCycle i k ∧ v = .cover k f} : Finset D.PlateDart).map
    D.dartNumber.toEmbedding

/-- The darts of a plate by their names. -/
theorem mem_plateDarts_iff {i : Fin D.sides} {v : D.PlateDart} :
    D.dartNumber v ∈ D.plateDarts i ↔ (∃ k j, D.succ.SameCycle i k ∧ v = .side (k, j)) ∨
      ∃ k f, D.succ.SameCycle i k ∧ v = .cover k f := by
  rw [plateDarts, Finset.mem_map_equiv]
  simp

/-- A plate is one cell. -/
theorem cellDarts_plate (i : Fin D.sides) :
    cellDarts (C := C.plated D) (D.dartNumber (.cover i false)) = D.plateDarts i := by
  refine (cellDarts_subset_of_closed (fun e he => ?_) (fun e he => ?_) ?_).antisymm fun e he => ?_
  · obtain ⟨v, rfl⟩ := D.dartNumber.surjective e
    rw [plated_rot_apply, mem_plateDarts_iff]
    rcases D.mem_plateDarts_iff.1 he with ⟨k, j, hk, rfl⟩ | ⟨k, f, hk, rfl⟩
    · fin_cases j <;> simp [plateFlip, plateNext, Perm.sameCycle_apply_right,
        Perm.sameCycle_symm_apply_right, hk]
    · cases f <;> simp [plateFlip, plateNext, hk]
  · obtain ⟨v, rfl⟩ := D.dartNumber.surjective e
    rw [plated_flip_apply, mem_plateDarts_iff]
    rcases D.mem_plateDarts_iff.1 he with ⟨k, j, hk, rfl⟩ | ⟨k, f, hk, rfl⟩
    · fin_cases j <;> simp [plateFlip, Perm.sameCycle_apply_right,
        Perm.sameCycle_symm_apply_right, hk]
    · cases f <;> simp [plateFlip, hk]
  · exact D.mem_plateDarts_iff.2 (Or.inr ⟨i, false, Perm.SameCycle.refl _ _, rfl⟩)
  · let K := cellDarts (C := C.plated D) (D.dartNumber (.cover i false))
    have hnext : ∀ v, D.dartNumber v ∈ K → D.dartNumber (D.plateNext v) ∈ K := fun v hv => by
      rw [← plated_next_apply]
      exact next_mem_cellDarts hv
    have hflip : ∀ v, D.dartNumber v ∈ K → D.dartNumber (D.plateFlip v) ∈ K := fun v hv => by
      rw [← plated_flip_apply]
      exact flip_mem_cellDarts hv
    have hcover : ∀ k, D.succ.SameCycle i k → D.dartNumber (.cover k false) ∈ K := fun k hk => by
      obtain ⟨n, rfl⟩ := hk.exists_nat_pow_eq
      clear hk
      induction n with
      | zero => exact PatternedComplex.mem_cellDarts.2 (Setoid.refl' _ _)
      | succ n ih =>
        have := hnext _ ih
        rwa [pow_succ', Perm.mul_apply]
    have hsides : ∀ k, D.succ.SameCycle i k → ∀ j, D.dartNumber (.side (k, j)) ∈ K := by
      intro k hk j
      have h₀ := hflip _ (hcover k hk)
      have h₃ := hnext _ h₀
      have h₂ := hnext _ h₃
      have h₁ := hnext _ h₂
      fin_cases j
      exacts [h₀, h₁, h₂, h₃]
    obtain ⟨v, rfl⟩ := D.dartNumber.surjective e
    rcases D.mem_plateDarts_iff.1 he with ⟨k, j, hk, rfl⟩ | ⟨k, _ | _, hk, rfl⟩
    exacts [hsides k hk j, hcover k hk, hflip _ (hsides k hk 2)]

/-- **A plate is a prism between two lakes.** -/
theorem isPrismCell_plate (i : Fin D.sides) :
    IsPrismCell (C := C.plated D) (D.dartNumber (.cover i false)) := by
  let V : Finset D.PlateDart :=
    {v | ∃ k, D.succ.SameCycle i k ∧ (v = .side (k, 1) ∨ v = .side (k, 3))}
  have hV : ∀ {v}, D.dartNumber v ∈ V.map D.dartNumber.toEmbedding ↔
      ∃ k, D.succ.SameCycle i k ∧ (v = .side (k, 1) ∨ v = .side (k, 3)) := fun {v} => by
    rw [Finset.mem_map_equiv]
    simp [V]
  refine ⟨V.map D.dartNumber.toEmbedding, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [D.cellDarts_plate]
    ext e
    obtain ⟨v, rfl⟩ := D.dartNumber.surjective e
    rw [mem_productDarts_iff, plated_rot_apply, plated_rot_apply, hV, hV, hV, mem_plateDarts_iff]
    rcases v with d | ⟨k, j⟩ | ⟨k, f⟩
    · simp [plateFlip, plateNext]
    · fin_cases j <;> simp [plateFlip, plateNext, Perm.sameCycle_apply_right,
        Perm.sameCycle_symm_apply_right, show (-1 : Fin 4) = 3 from rfl]
    · cases f <;> simp [plateFlip, plateNext, show (-1 : Fin 4) = 3 from rfl]
  all_goals
    intro e he
    obtain ⟨v, rfl⟩ := D.dartNumber.surjective e
    obtain ⟨k, hk, rfl | rfl⟩ := hV.1 he
  all_goals simp [V, plated_flip_apply, plated_kind_apply, plateFlip, plateNext,
    plateKind, Perm.sameCycle_apply_right, Perm.sameCycle_symm_apply_right, hk,
    D.dartNumber.injective.eq_iff, show (-1 : Fin 4) = 3 from rfl]

/-- A core cell of a plated complex is no plate. -/
theorem exists_old_of_isCore {e : Fin (C.plated D).size} (he : (C.plated D).IsCore e) :
    ∃ x : D.kept, D.dartNumber (.old x) = e := by
  obtain ⟨v, rfl⟩ := D.dartNumber.surjective e
  have key : ∀ k, D.dartNumber v ∈ D.plateDarts k → False := fun k hk => by
    rw [← D.cellDarts_plate, PatternedComplex.mem_cellDarts] at hk
    exact he ((D.isPrismCell_plate k).congr hk)
  rcases v with x | ⟨k, j⟩ | ⟨k, f⟩
  · exact ⟨x, rfl⟩
  · exact (key k (D.mem_plateDarts_iff.2 (Or.inl ⟨k, j, Perm.SameCycle.refl _ _, rfl⟩))).elim
  · exact (key k (D.mem_plateDarts_iff.2 (Or.inr ⟨k, f, Perm.SameCycle.refl _ _, rfl⟩))).elim

/-- The kept dart of a dart of a core cell with plates. -/
noncomputable def coreOrigin (e : {e // (C.plated D).IsCore e}) : Fin C.size :=
  (D.exists_old_of_isCore e.2).choose.1

/-- A core dart with plates is its kept dart. -/
theorem dartNumber_coreOrigin (e : {e // (C.plated D).IsCore e}) :
    ∃ h : D.coreOrigin e ∈ D.kept, D.dartNumber (.old ⟨D.coreOrigin e, h⟩) = e.1 :=
  ⟨_, (D.exists_old_of_isCore e.2).choose_spec⟩

/-- **Plating shrinks**: kept cells stay as they are, and plates are prisms. -/
theorem isShrinking_plated :
    IsShrinking (C := C) (C' := C.plated D) fun e => D.coreOrigin e := by
  have key : ∀ x (hx : x ∈ D.kept), ∃ g : Fin C.size → Fin (C.plated D).size,
      (∀ y (hy : y ∈ D.kept), g y = D.dartNumber (.old ⟨y, hy⟩)) ∧ IsCellMap g x := by
    intro x hx
    let g : Fin C.size → Fin (C.plated D).size := fun y =>
      if hy : y ∈ D.kept then D.dartNumber (.old ⟨y, hy⟩) else D.dartNumber (.old ⟨x, hx⟩)
    have hg : ∀ y (hy : y ∈ D.kept), g y = D.dartNumber (.old ⟨y, hy⟩) := fun y hy => dif_pos hy
    have hK := D.cellDarts_subset_kept hx
    refine ⟨g, hg, fun a ha b hb e => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => Or.inl ?_⟩
    · rw [hg a (hK ha), hg b (hK hb)] at e
      simpa using D.dartNumber.injective e
    · rw [hg y (hK hy), hg _ (D.rot_mem _ (hK hy)), plated_rot_apply]
      simp [plateFlip, plateNext, C.flip_flip]
    · rw [hg y (hK hy), hg _ (D.flip_mem _ (hK hy)), plated_flip_apply]
      rfl
    · rw [hg y (hK hy), plated_kind_apply]
      rfl
  have hcore : ∀ x (hx : x ∈ D.kept), (C.plated D).IsCore (D.dartNumber (.old ⟨x, hx⟩)) →
      C.IsCore x := fun x hx he hp => by
    obtain ⟨g, hg, hm⟩ := key x hx
    have := hm.isPrismCell hp
    rw [hg x hx] at this
    exact he this
  refine ⟨fun e => ?_, fun e hw => ?_, fun e e' h => ?_⟩
  · obtain ⟨hx, he⟩ := D.dartNumber_coreOrigin e
    exact hcore _ hx (he ▸ e.2)
  · obtain ⟨hx, he⟩ := D.dartNumber_coreOrigin e
    obtain ⟨g, hg, hm⟩ := key _ hx
    have h₁ := hm.weight_le
    have h₂ := hm.cellRank_le hw fun y hy hk hc => by
      have hy' := D.cellDarts_subset_kept hx hy
      rw [hg y hy', plated_glue_apply] at hc
      by_cases hq : ∃ z, D.IsCorner z y
      · obtain ⟨z, hz⟩ := hq
        rw [D.plateGlue_corner hz] at hc
        obtain ⟨w, hw'⟩ := D.exists_old_of_isCore hc
        simp at hw'
      · rw [D.plateGlue_old hy' hq] at hc
        exact hcore _ _ hc
    rw [hg _ hx, he] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · obtain ⟨hx, he⟩ := D.dartNumber_coreOrigin e
    obtain ⟨hx', he'⟩ := D.dartNumber_coreOrigin e'
    obtain ⟨g, hg, hm⟩ := key _ hx
    have := Finset.mem_image_of_mem g (PatternedComplex.mem_cellDarts.2 h)
    rw [← hm.cellDarts_eq, hg _ hx, hg _ hx', he, he'] at this
    exact PatternedComplex.mem_cellDarts.1 this

end PlateData

/-- **A purge keeps the core cells small and does not raise the potential**; it keeps the
potential only when every core cell is kept outside the product part. -/
theorem IsPurgedBy.stagePotential_le_and {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    {C' : PatternedComplex} (h : C.IsPurgedBy V rs C') (hsph : C.IsSpherical)
    (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120) :
    (∀ e, C'.IsCore e → weight (cellDarts e) ≤ 120) ∧
      C'.stagePotential ≤ C.stagePotential ∧
      (C'.stagePotential = C.stagePotential →
        ∀ d, C.IsCore d → d ∈ C.keptDarts rs ∧ d ∉ C.productDarts V) := by
  obtain ⟨hV, -, D, W, hW, L, hL, hE, hplates, -, hLmem, -, htable⟩ := h
  obtain rfl := table_injective htable
  have hR : (((C.plated D).unglue hW).restrict L hL).IsSpherical := by
    have hPl : (C.plated D).IsSpherical := PlateData.isSpherical_plated hsph
    exact IsSpherical.restrict hL hPl
  have hall := (D.isShrinking_plated.trans (isShrinking_unglue hW)).trans
    ((isShrinking_restrict hL).trans (isShrinking_truncateSeamed hR hE))
  obtain ⟨hle, heq⟩ := hall.stagePotential_le_and hw
  refine ⟨hall.weight_le hw, hle, fun he d hd => ?_⟩
  obtain ⟨e, hde⟩ := heq he d hd
  -- the successor comes from a kept dart outside the product part
  let T : Finset (Fin C.size) := {x | x ∈ D.kept ∧ x ∉ C.productDarts V}
  have hclosed : ∀ x, (C.rot x ∈ C.productDarts V ↔ x ∈ C.productDarts V) ∧
      (C.flip x ∈ C.productDarts V ↔ x ∈ C.productDarts V) := fun x =>
    ⟨⟨fun hx => C.rot_rot_rot x ▸ rot_mem_productDarts (rot_mem_productDarts hx),
      rot_mem_productDarts⟩,
      fun hx => C.flip_flip x ▸ hV.flip_mem_productDarts hx, hV.flip_mem_productDarts⟩
  have hsub : ∀ x ∈ T, cellDarts x ⊆ T := fun x hx =>
    cellDarts_subset_of_closed (fun y hy => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨D.rot_mem y hy.1, fun hh => hy.2 ((hclosed y).1.1 hh)⟩) (fun y hy => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨D.flip_mem y hy.1, fun hh => hy.2 ((hclosed y).2.1 hh)⟩) hx
  have hdT : d ∈ T := by
    refine hsub _ ?_ (PatternedComplex.mem_cellDarts.2 (Setoid.symm' _ hde))
    obtain ⟨hx, hxe⟩ := D.dartNumber_coreOrigin _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, fun hprod => ?_⟩
    have hmem := (D.mem_productDarts_old (P := C.productDarts V) ⟨_, hx⟩).2 hprod
    rw [hxe] at hmem
    exact (hLmem _).1 (List.get_mem L _) hmem
  obtain ⟨-, hdk, hdP⟩ := Finset.mem_filter.1 hdT
  exact ⟨hplates.kept_eq ▸ hdk, hdP⟩

end NormalSurfaces.Knottedness.PatternedComplex
