/-
The tube between two discs with two edges, one wound once more around it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeMap

/-!
# The tube cut along two edges

The tube between the 2-cells `f` and `g` has one edge `e` from the first side of `f` to that of
`g`.  A second edge `e'` that runs once more around the tube cuts it into a 2-cell named `f`, with
the sides of `f`, `e'` and `e`, and a 2-cell named `g`, with the sides of `g`, `e'` and `e`.
Erasing `e'` gives back the tube, and so does erasing `e`, with `e'` in its place.

## Main definitions

* `windMap`, `windOrientation`: the decomposition and the orientation of its edges.
* `windInclusion`: the darts of the tube with `e'` in the place of `e`.

## Main results

* `walk_windMap_left`, `walk_windMap_right`, `walk_windMap_of_ne`: the sides of the 2-cells.
* `windMap_isEdgeErasure`, `windMap_isEdgeErasure_inclusion`: the two erasures.
-/

universe t

namespace ShortProofs.TuraevViroExtended

open CombinatorialMapB Equiv Function

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {f g : F} (h : f ≠ g)

/-- The rotation of the tube with the two edges: the second edge follows the first at both of
its ends. -/
noncomputable def windRot : Perm ((D ⊕ Bool) ⊕ Bool) :=
  open Classical in chordRot (tubeMap M base h) (Sum.inr false) (Sum.inr true)

/-- The step along the sides of the tube with the two edges. -/
noncomputable def windStep : Perm ((D ⊕ Bool) ⊕ Bool) :=
  (windRot M base h)⁻¹ * Perm.sumCongr (tubeMap M base h).flip boolNot

open Classical in
/-- A step from an old dart reaches the second edge at the first sides of the two 2-cells. -/
theorem windStep_inl_inl (a : D) :
    windStep M base h (Sum.inl (Sum.inl a)) =
      if (M.rot⁻¹ * M.flip) a = base.1 f then Sum.inr false
      else if (M.rot⁻¹ * M.flip) a = base.1 g then Sum.inr true
      else Sum.inl (Sum.inl ((M.rot⁻¹ * M.flip) a)) := by
  refine (chordMap_faceStep_inl (tubeMap M base h) (by simp) _).trans ?_
  rw [tubeMap_step, tubeStep_inl M base h]
  split_ifs <;> simp_all

/-- The first edge from the first 2-cell goes on to the first side of the second one. -/
theorem windStep_inl_inr_false :
    windStep M base h (Sum.inl (Sum.inr false)) = Sum.inl (Sum.inl (base.1 g)) := by
  classical
  refine (chordMap_faceStep_inl (tubeMap M base h) (by simp) _).trans ?_
  rw [tubeMap_step, tubeStep_inr_false]
  simp

/-- The first edge from the second 2-cell goes on to the first side of the first one. -/
theorem windStep_inl_inr_true :
    windStep M base h (Sum.inl (Sum.inr true)) = Sum.inl (Sum.inl (base.1 f)) := by
  classical
  refine (chordMap_faceStep_inl (tubeMap M base h) (by simp) _).trans ?_
  rw [tubeMap_step, tubeStep_inr_true M base h]
  simp

/-- The second edge from the first 2-cell goes on to the first edge, backwards. -/
theorem windStep_inr_false : windStep M base h (Sum.inr false) = Sum.inl (Sum.inr true) := by
  classical
  exact chordMap_faceStep_inr_false (tubeMap M base h)

/-- The second edge from the second 2-cell goes on to the first edge. -/
theorem windStep_inr_true : windStep M base h (Sum.inr true) = Sum.inl (Sum.inr false) := by
  classical
  exact chordMap_faceStep_inr_true (tubeMap M base h) (by simp)

/-- Short of the first return, the walk from a first side stays among the old darts. -/
theorem iterate_windStep_base (c : F) {i : ℕ}
    (hi : i < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c)) :
    (⇑(windStep M base h))^[i] (Sum.inl (Sum.inl (base.1 c))) =
      Sum.inl (Sum.inl ((⇑(M.rot⁻¹ * M.flip))^[i] (base.1 c))) := by
  classical
  induction i with
  | zero => rfl
  | succ i ih =>
    have hne : ∀ a : F, (⇑(M.rot⁻¹ * M.flip))^[i + 1] (base.1 c) ≠ base.1 a := fun a e => by
      obtain rfl : a = c := by
        rw [← base.2 a, ← e, face_iterate, base.2]
      exact not_le.2 hi (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos i) e)
    have hf := hne f
    have hg := hne g
    rw [iterate_succ_apply'] at hf hg
    rw [iterate_succ_apply', ih (by omega), windStep_inl_inl, if_neg hf, if_neg hg,
      iterate_succ_apply']

/-- The step back from the last side of a 2-cell. -/
theorem windStep_iterate_pred (c : F) {n : ℕ}
    (hn : minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c) = n + 1) :
    (M.rot⁻¹ * M.flip) ((⇑(M.rot⁻¹ * M.flip))^[n] (base.1 c)) = base.1 c :=
  (iterate_succ_apply' _ n _).symm.trans
    (by rw [Nat.succ_eq_add_one, ← hn]; exact iterate_minimalPeriod)

/-- After the sides of the first 2-cell comes the second edge. -/
theorem iterate_windStep_period :
    (⇑(windStep M base h))^[minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f)]
      (Sum.inl (Sum.inl (base.1 f))) = Sum.inr false := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts
    ((M.rot⁻¹ * M.flip).injective.mem_periodicPts (base.1 f))).ne'
  rw [hn, iterate_succ_apply', iterate_windStep_base M base h f (by omega), windStep_inl_inl,
    if_pos (windStep_iterate_pred M base f hn)]

/-- After the sides of the second 2-cell comes the second edge, backwards. -/
theorem iterate_windStep_period' :
    (⇑(windStep M base h))^[minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 g)]
      (Sum.inl (Sum.inl (base.1 g))) = Sum.inr true := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts
    ((M.rot⁻¹ * M.flip).injective.mem_periodicPts (base.1 g))).ne'
  have hper := windStep_iterate_pred M base g hn
  rw [hn, iterate_succ_apply', iterate_windStep_base M base h g (by omega), windStep_inl_inl,
    if_neg fun e => base_ne M base h (e.symm.trans hper), if_pos hper]

/-- The 2-cell of a dart. -/
def windFace (f g : F) : (D ⊕ Bool) ⊕ Bool → F :=
  Sum.elim (Sum.elim M.face fun i => bif i then f else g) fun i => bif i then g else f

/-- The vertices of the old darts are joined as in the tube. -/
theorem sameCycle_windRot {a b : D ⊕ Bool} (hab : (tubeMap M base h).rot.SameCycle a b) :
    (windRot M base h).SameCycle (Sum.inl a) (Sum.inl b) := by
  classical
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    refine ih.trans ?_
    rw [pow_succ', Perm.mul_apply]
    set c := ((tubeMap M base h).rot ^ n) a
    have hne : (Sum.inr false : D ⊕ Bool) ≠ Sum.inr true := by simp
    by_cases h1 : c = Sum.inr false
    · refine ⟨((2 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pow_two, Perm.mul_apply, h1, windRot, chordRot_inl_left _ hne,
        chordRot_inr_false]
    · by_cases h2 : c = Sum.inr true
      · refine ⟨((2 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, pow_two, Perm.mul_apply, h2, windRot, chordRot_inl_right,
          chordRot_inr_true _ hne]
      · refine ⟨((1 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, pow_one, windRot, chordRot_inl_of_ne _ h1 h2]

include h in
/-- Every dart lies in the walk from the first side of its 2-cell. -/
theorem sameCycle_windStep (z : (D ⊕ Bool) ⊕ Bool) :
    (windStep M base h).SameCycle (Sum.inl (Sum.inl (base.1 (windFace M f g z)))) z := by
  have key : ∀ (c w : (D ⊕ Bool) ⊕ Bool) (i : ℕ), (⇑(windStep M base h))^[i] c = w →
      (windStep M base h).SameCycle c w := fun c w i e => by
    rw [← e, Perm.iterate_eq_pow]
    exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
  have hfalse := key _ _ _ (iterate_windStep_period M base h)
  have htrue := key _ _ _ (iterate_windStep_period' M base h)
  rcases z with (a | (_ | _)) | (_ | _)
  · have hsc : (M.rot⁻¹ * M.flip).SameCycle (base.1 (M.face a)) a :=
      (M.face_eq_iff _ _).1 (base.2 _)
    obtain ⟨i, hi⟩ := hsc.exists_nat_pow_eq
    rw [← Perm.iterate_eq_pow, ← iterate_mod_minimalPeriod_eq] at hi
    exact key _ _ _ ((iterate_windStep_base M base h (M.face a) (Nat.mod_lt _
      (minimalPeriod_pos_of_mem_periodicPts
        ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)))).trans
      (congrArg (Sum.inl ∘ Sum.inl) hi))
  · exact htrue.trans (key _ _ 1 (windStep_inr_true M base h))
  · exact hfalse.trans (key _ _ 1 (windStep_inr_false M base h))
  · exact hfalse
  · exact htrue

/-- The start of a dart. -/
def windVert (f g : F) : (D ⊕ Bool) ⊕ Bool → V :=
  Sum.elim (tubeVert M base f g) fun i => M.vert (bif i then base.1 g else base.1 f)

/-- The tube between `f` and `g` cut along two edges, the second wound once more around it. -/
noncomputable def windMap :
    CombinatorialMapB ((D ⊕ Bool) ⊕ Bool) V ((E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1}) F where
  rot := windRot M base h
  flip := Perm.sumCongr (tubeMap M base h).flip boolNot
  vert := windVert M base f g
  edge := Sum.map (tubeMap M base h).edge fun _ => PUnit.unit
  face := windFace M f g
  flip_flip := by
    rintro (a | (_ | _)) <;> simp [(tubeMap M base h).flip_flip]
  flip_ne := by
    rintro (a | (_ | _)) <;> simp [(tubeMap M base h).flip_ne]
  vert_surjective := fun v =>
    (M.vert_surjective v).elim fun a ha => ⟨Sum.inl (Sum.inl a), ha⟩
  edge_surjective := by
    rintro (e | ⟨⟩)
    · exact ((tubeMap M base h).edge_surjective e).elim fun a ha =>
        ⟨Sum.inl a, congrArg Sum.inl ha⟩
    · exact ⟨Sum.inr false, rfl⟩
  face_surjective := fun a => ⟨Sum.inl (Sum.inl (base.1 a)), base.2 a⟩
  vert_eq_iff z z' := by
    classical
    have hne : (Sum.inr false : D ⊕ Bool) ≠ Sum.inr true := by simp
    constructor
    · have hsc : ∀ z, (windRot M base h).SameCycle z
          (Sum.inl (Sum.elim id (fun i => (Sum.inr i : D ⊕ Bool)) z)) := by
        rintro (a | (_ | _))
        · exact Perm.SameCycle.refl _ _
        · refine Perm.SameCycle.symm ⟨((1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, pow_one, windRot]
          exact chordRot_inl_left _ hne
        · refine Perm.SameCycle.symm ⟨((1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, pow_one, windRot]
          exact chordRot_inl_right _
      intro e
      refine (hsc z).trans ((sameCycle_windRot M base h
        (((tubeMap M base h).vert_eq_iff _ _).1 ?_)).trans (hsc z').symm)
      rcases z with a | (_ | _) <;> rcases z' with b | (_ | _) <;> exact e
    · intro e
      refine (mem_of_sameCycle_of_mapsTo
        (S := {w | windVert M base f g w = windVert M base f g z}) (fun w hw => ?_) rfl e).symm
      refine Eq.trans ?_ hw
      have hv : ∀ z, windVert M base f g z = Sum.elim (tubeMap M base h).vert (fun i =>
          (tubeMap M base h).vert (bif i then Sum.inr true else Sum.inr false)) z := by
        rintro (a | (_ | _)) <;> rfl
      rw [hv, hv]
      exact sumElim_vert_chordRot (tubeMap M base h) hne w
  edge_eq_iff z z' := by
    rcases z with a | (_ | _) <;> rcases z' with b | (_ | _) <;>
      simp [(tubeMap M base h).edge_eq_iff]
  face_eq_iff z z' := by
    classical
    constructor
    · intro e
      refine (sameCycle_windStep M base h z).symm.trans ?_
      rw [e]
      exact sameCycle_windStep M base h z'
    · intro e
      refine (mem_of_sameCycle_of_mapsTo (S := {w | windFace M f g w = windFace M f g z})
        (fun w hw => ?_) rfl e).symm
      refine Eq.trans ?_ hw
      change windFace M f g (windStep M base h w) = _
      have hstep : ∀ a, M.face ((M.rot⁻¹ * M.flip) a) = M.face a := fun a => face_iterate M a 1
      rcases w with (a | (_ | _)) | (_ | _)
      · rw [windStep_inl_inl]
        split_ifs with h1 h2
        · exact (base.2 f).symm.trans ((congrArg M.face h1.symm).trans (hstep a))
        · exact (base.2 g).symm.trans ((congrArg M.face h2.symm).trans (hstep a))
        · exact hstep a
      · simp [windStep_inl_inr_false, windFace, base.2]
      · simp [windStep_inl_inr_true, windFace, base.2]
      · simp [windStep_inr_false, windFace]
      · simp [windStep_inr_true, windFace]

variable {M} in
/-- The orientation of the edges: both new edges run from the first 2-cell to the second. -/
def windOrientation (o : StringNet.Orientation M) : StringNet.Orientation (windMap M base h) :=
  ⟨Sum.elim (tubeOrientation base o h).1 fun i => !i, by
    rintro (a | (_ | _)) <;> first | exact (tubeOrientation base o h).2 a | rfl⟩

/-- The darts of the tube with the second edge in the place of the first. -/
def windInclusion : D ⊕ Bool → (D ⊕ Bool) ⊕ Bool :=
  Sum.map Sum.inl id

/-- The step along the sides of the tube with the two edges. -/
theorem windMap_step :
    (windMap M base h).rot⁻¹ * (windMap M base h).flip = windStep M base h :=
  rfl

/-- The list of the first iterates of a first side. -/
theorem iterate_windStep_list_base (c : F) :
    List.iterate (windStep M base h) (Sum.inl (Sum.inl (base.1 c)))
        (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c)) =
      (StringNet.walk M (base.1 c)).map (Sum.inl ∘ Sum.inl) := by
  refine List.ext_getElem (by simp [StringNet.walk]) fun i hi _ => ?_
  simp only [StringNet.walk, List.getElem_iterate, List.getElem_map, Function.comp_apply]
  exact iterate_windStep_base M base h c (lt_of_lt_of_le hi (le_of_eq (List.length_iterate _ _ _)))

/-- A list of iterates that returns and has no repetition is the walk. -/
theorem walk_windMap_of_iterate {z : (D ⊕ Bool) ⊕ Bool} {n : ℕ}
    {L : List ((D ⊕ Bool) ⊕ Bool)} (hn : 0 < n) (hz : (⇑(windStep M base h))^[n] z = z)
    (hL : List.iterate (windStep M base h) z n = L) (hnd : L.Nodup) :
    StringNet.walk (windMap M base h) z = L := by
  dsimp only [StringNet.walk]
  rw [windMap_step, minimalPeriod_eq_of_nodup_iterate hn hz (by rw [hL]; exact hnd), hL]

/-- The sides of an old 2-cell of the tube with the two edges are different darts. -/
theorem nodup_map_walk (c : F) :
    ((StringNet.walk M (base.1 c)).map
      (Sum.inl ∘ Sum.inl : D → (D ⊕ Bool) ⊕ Bool)).Nodup :=
  (nodup_iterate_minimalPeriod _ _).map (Sum.inl_injective.comp Sum.inl_injective)

/-- **The sides of the first 2-cell**: those of `f`, the second edge, the first edge backwards. -/
theorem walk_windMap_left :
    StringNet.walk (windMap M base h) (Sum.inl (Sum.inl (base.1 f))) =
      (StringNet.walk M (base.1 f)).map (Sum.inl ∘ Sum.inl) ++
        [Sum.inr false, Sum.inl (Sum.inr true)] := by
  set n := minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f) with hn
  refine walk_windMap_of_iterate M base h (n := n + 2) (by omega) ?_ ?_ ?_
  · rw [show n + 2 = 2 + n by omega, iterate_add_apply, hn, iterate_windStep_period,
      iterate_succ_apply, windStep_inr_false, iterate_one, windStep_inl_inr_true]
  · rw [List.iterate_add, hn, iterate_windStep_period, iterate_windStep_list_base]
    simp [List.iterate, windStep_inr_false]
  · refine List.nodup_append'.2 ⟨nodup_map_walk M base f, by simp,
      List.disjoint_left.2 fun z hz => ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
    simp

/-- **The sides of the second 2-cell**: those of `g`, the second edge backwards, the first edge. -/
theorem walk_windMap_right :
    StringNet.walk (windMap M base h) (Sum.inl (Sum.inl (base.1 g))) =
      (StringNet.walk M (base.1 g)).map (Sum.inl ∘ Sum.inl) ++
        [Sum.inr true, Sum.inl (Sum.inr false)] := by
  set n := minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 g) with hn
  refine walk_windMap_of_iterate M base h (n := n + 2) (by omega) ?_ ?_ ?_
  · rw [show n + 2 = 2 + n by omega, iterate_add_apply, hn, iterate_windStep_period',
      iterate_succ_apply, windStep_inr_true, iterate_one, windStep_inl_inr_false]
  · rw [List.iterate_add, hn, iterate_windStep_period', iterate_windStep_list_base]
    simp [List.iterate, windStep_inr_true]
  · refine List.nodup_append'.2 ⟨nodup_map_walk M base g, by simp,
      List.disjoint_left.2 fun z hz => ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
    simp

/-- **The sides of the other 2-cells.** -/
theorem walk_windMap_of_ne {c : F} (hf : c ≠ f) (hg : c ≠ g) :
    StringNet.walk (windMap M base h) (Sum.inl (Sum.inl (base.1 c))) =
      (StringNet.walk M (base.1 c)).map (Sum.inl ∘ Sum.inl) := by
  classical
  set n := minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c) with hn
  have hpos : 0 < n := minimalPeriod_pos_of_mem_periodicPts
    ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)
  refine walk_windMap_of_iterate M base h (n := n) hpos ?_
    (iterate_windStep_list_base M base h c) (nodup_map_walk M base c)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hper := windStep_iterate_pred M base c (hn ▸ hm)
  rw [hm, iterate_succ_apply', iterate_windStep_base M base h c (by omega), windStep_inl_inl,
    hper, if_neg fun e => hf ((base.2 c).symm.trans ((congrArg M.face e).trans (base.2 f))),
    if_neg fun e => hg ((base.2 c).symm.trans ((congrArg M.face e).trans (base.2 g)))]

section Erasure

variable (hv : M.vert (base.1 f) ≠ M.vert (base.1 g))
include hv

/-- Erasing the second edge gives back the tube. -/
theorem windMap_isEdgeErasure :
    (windMap M base h).IsEdgeErasure (tubeMap M base h) Sum.inl (Sum.inr false) := by
  classical
  have hE := chordMap_isEdgeErasure (tubeMap M base h) (x := Sum.inr false) (y := Sum.inr true)
    rfl hv
  exact ⟨hv, h, hE.injective, hE.range_eq, hE.flip_apply, hE.rot_apply⟩

/-- Erasing the first edge gives back the tube, with the second edge in the place of the first. -/
theorem windMap_isEdgeErasure_inclusion :
    (windMap M base h).IsEdgeErasure (tubeMap M base h) windInclusion
      (Sum.inl (Sum.inr true)) := by
  classical
  have hne : (Sum.inr false : D ⊕ Bool) ≠ Sum.inr true := by simp
  refine ⟨fun e => hv e.symm, h, ?_, ?_, ?_, ?_⟩
  · exact Sum.map_injective.2 ⟨Sum.inl_injective, injective_id⟩
  · ext z
    rcases z with (a | (_ | _)) | (_ | _) <;> simp [windInclusion, windMap, tubeMap]
  · rintro (a | (_ | _)) <;> rfl
  · have hbase := base_ne M base h
    rintro (a | (_ | _))
    · by_cases h1 : a = base.1 f
      · subst h1
        refine ⟨1, ?_, fun m hm => ?_⟩
        · change windInclusion (tubeRot M base f g (Sum.inl _)) =
            windRot M base h (windRot M base h (Sum.inl (Sum.inl _)))
          rw [windRot, chordRot_inl_of_ne (tubeMap M base h) (by simp) (by simp)]
          change _ = chordRot _ _ _ (Sum.inl (tubeRot M base f g (Sum.inl _)))
          rw [tubeRot, chordRot_inl_left M hbase, chordRot_inl_left _ hne]
          rfl
        · obtain rfl : m = 0 := by omega
          refine Or.inr ?_
          change windRot M base h (Sum.inl (Sum.inl _)) = _
          rw [windRot, chordRot_inl_of_ne (tubeMap M base h) (by simp) (by simp)]
          exact congrArg Sum.inl (chordRot_inl_left M hbase)
      · by_cases h2 : a = base.1 g
        · subst h2
          refine ⟨1, ?_, fun m hm => ?_⟩
          · change windInclusion (tubeRot M base f g (Sum.inl _)) =
              windRot M base h (windRot M base h (Sum.inl (Sum.inl _)))
            rw [windRot, chordRot_inl_of_ne (tubeMap M base h) (by simp) (by simp)]
            change _ = chordRot _ _ _ (Sum.inl (tubeRot M base f g (Sum.inl _)))
            rw [tubeRot, chordRot_inl_right M, chordRot_inl_right]
            rfl
          · obtain rfl : m = 0 := by omega
            refine Or.inl ?_
            change windRot M base h (Sum.inl (Sum.inl _)) = _
            rw [windRot, chordRot_inl_of_ne (tubeMap M base h) (by simp) (by simp)]
            exact congrArg Sum.inl (chordRot_inl_right M)
        · refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
          change windInclusion (tubeRot M base f g (Sum.inl a)) =
            windRot M base h (Sum.inl (Sum.inl a))
          rw [windRot, chordRot_inl_of_ne (tubeMap M base h) (by simp) (by simp)]
          change _ = Sum.inl (tubeRot M base f g (Sum.inl a))
          rw [tubeRot, chordRot_inl_of_ne M h1 h2]
          rfl
    · refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
      change windInclusion (tubeRot M base f g (Sum.inr false)) = windRot M base h (Sum.inr false)
      rw [windRot, chordRot_inr_false, tubeRot, chordRot_inr_false]
      change _ = Sum.inl (tubeRot M base f g (Sum.inr false))
      rw [tubeRot, chordRot_inr_false]
      rfl
    · refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
      change windInclusion (tubeRot M base f g (Sum.inr true)) = windRot M base h (Sum.inr true)
      rw [windRot, chordRot_inr_true _ hne, tubeRot, chordRot_inr_true M hbase]
      change _ = Sum.inl (tubeRot M base f g (Sum.inr true))
      rw [tubeRot, chordRot_inr_true M hbase]
      rfl

end Erasure

end ShortProofs.TuraevViroExtended
