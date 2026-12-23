/-
The cell decomposition with a tube between two embedded discs.
-/
import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.CombinatorialMap.Erasure
import Canon.StringNet.Basic

/-!
# The cell decomposition with a tube between two discs

Two different 2-cells `f`, `g` of a cell decomposition, with first sides `x` and `y`, are
replaced by the tube between them, cut open along a new edge from the start of `x` to the start
of `y`.  The result has the old vertices, one more edge and one 2-cell less; the tube is the
2-cell `f`, whose sides are those of `f`, the new edge, those of `g` and the new edge again.

## Main definitions

* `tubeMap`, `tubeOrientation`, `tubeBase`: the decomposition, the orientation of its edges and
  the first sides of its 2-cells.

## Main results

* `walk_tubeMap`: the sides of the tube.
* `walk_tubeMap_of_ne`: the sides of the other 2-cells.
-/

universe t

namespace ShortProofs.TuraevViroExtended

open CombinatorialMapB Equiv Function

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {f g : F}

section Step

/-- The rotation of the decomposition with the tube. -/
noncomputable def tubeRot (f g : F) : Perm (D ⊕ Bool) :=
  open Classical in chordRot M (base.1 f) (base.1 g)

variable (h : f ≠ g)

include h in
/-- The first sides of the two 2-cells are different darts. -/
theorem base_ne : base.1 f ≠ base.1 g :=
  fun e => h ((base.2 f).symm.trans ((congrArg M.face e).trans (base.2 g)))

/-- The step along the sides in the decomposition with the tube. -/
noncomputable def tubeStep (f g : F) : Perm (D ⊕ Bool) :=
  (tubeRot M base f g)⁻¹ * Perm.sumCongr M.flip boolNot

include h in
open Classical in
/-- A step from an old dart reaches the new edge at the first sides of the two 2-cells. -/
theorem tubeStep_inl (a : D) :
    tubeStep M base f g (Sum.inl a) =
      if (M.rot⁻¹ * M.flip) a = base.1 f then Sum.inr false
      else if (M.rot⁻¹ * M.flip) a = base.1 g then Sum.inr true
      else Sum.inl ((M.rot⁻¹ * M.flip) a) :=
  chordMap_faceStep_inl M (base_ne M base h) a

/-- The new edge from the first 2-cell goes on to the first side of the second one. -/
theorem tubeStep_inr_false : tubeStep M base f g (Sum.inr false) = Sum.inl (base.1 g) := by
  classical
  exact chordMap_faceStep_inr_false M

include h in
/-- The new edge from the second 2-cell goes on to the first side of the first one. -/
theorem tubeStep_inr_true : tubeStep M base f g (Sum.inr true) = Sum.inl (base.1 f) := by
  classical
  exact chordMap_faceStep_inr_true M (base_ne M base h)

include h in
/-- Up to the first return, the walk from a first side of one of the two 2-cells stays among
the old darts. -/
theorem iterate_tubeStep_inl (a : D) (i : ℕ)
    (hi : ∀ j < i, (⇑(M.rot⁻¹ * M.flip))^[j + 1] a ≠ base.1 f ∧
      (⇑(M.rot⁻¹ * M.flip))^[j + 1] a ≠ base.1 g) :
    (⇑(tubeStep M base f g))^[i] (Sum.inl a) = Sum.inl ((⇑(M.rot⁻¹ * M.flip))^[i] a) := by
  classical
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := hi i (Nat.lt_succ_self i)
    rw [iterate_succ_apply'] at h1
    rw [iterate_succ_apply', ih fun j hj => hi j (Nat.lt_succ_of_lt hj), tubeStep_inl M base h,
      if_neg h1.1, if_neg h1.2, iterate_succ_apply']

/-- The iterates of a dart stay in its 2-cell. -/
theorem face_iterate (a : D) (i : ℕ) :
    M.face ((⇑(M.rot⁻¹ * M.flip))^[i] a) = M.face a := by
  rw [M.face_eq_iff, Perm.iterate_eq_pow]
  exact Perm.sameCycle_pow_left.2 (Perm.SameCycle.refl _ _)

include h in
/-- The walk inside one of the two 2-cells, short of the first return. -/
theorem iterate_tubeStep_base {a : F} (ha : a = f ∨ a = g) {i : ℕ}
    (hi : i < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 a)) :
    (⇑(tubeStep M base f g))^[i] (Sum.inl (base.1 a)) =
      Sum.inl ((⇑(M.rot⁻¹ * M.flip))^[i] (base.1 a)) := by
  refine iterate_tubeStep_inl M base h _ _ fun j hj => ?_
  have hself : (⇑(M.rot⁻¹ * M.flip))^[j + 1] (base.1 a) ≠ base.1 a := fun e =>
    not_le.2 (lt_of_le_of_lt hj hi)
      ((IsPeriodicPt.minimalPeriod_le (Nat.succ_pos j) e))
  have hface : ∀ c : F, c ≠ a → (⇑(M.rot⁻¹ * M.flip))^[j + 1] (base.1 a) ≠ base.1 c :=
    fun c hc e => hc (by rw [← base.2 c, ← e, face_iterate, base.2 a])
  rcases ha with rfl | rfl
  exacts [⟨hself, hface g (Ne.symm h)⟩, ⟨hface f h, hself⟩]

include h in
/-- After the sides of the first 2-cell comes the new edge. -/
theorem iterate_tubeStep_period :
    (⇑(tubeStep M base f g))^[minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f)]
      (Sum.inl (base.1 f)) = Sum.inr false := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts
    ((M.rot⁻¹ * M.flip).injective.mem_periodicPts (base.1 f))).ne'
  have hper : (M.rot⁻¹ * M.flip) ((⇑(M.rot⁻¹ * M.flip))^[n] (base.1 f)) = base.1 f :=
    (iterate_succ_apply' _ n _).symm.trans (hn ▸ iterate_minimalPeriod)
  rw [hn, iterate_succ_apply', iterate_tubeStep_base M base h (Or.inl rfl) (by omega),
    tubeStep_inl M base h, if_pos hper]

include h in
/-- After the sides of the second 2-cell comes the new edge, backwards. -/
theorem iterate_tubeStep_period' :
    (⇑(tubeStep M base f g))^[minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 g)]
      (Sum.inl (base.1 g)) = Sum.inr true := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts
    ((M.rot⁻¹ * M.flip).injective.mem_periodicPts (base.1 g))).ne'
  have hper : (M.rot⁻¹ * M.flip) ((⇑(M.rot⁻¹ * M.flip))^[n] (base.1 g)) = base.1 g :=
    (iterate_succ_apply' _ n _).symm.trans (hn ▸ iterate_minimalPeriod)
  rw [hn, iterate_succ_apply', iterate_tubeStep_base M base h (Or.inr rfl) (by omega),
    tubeStep_inl M base h, if_neg fun e => base_ne M base h (e.symm.trans hper), if_pos hper]

include h in
/-- The list of the darts met from the first side of the first 2-cell to the first return. -/
theorem iterate_tubeStep_list :
    List.iterate (tubeStep M base f g) (Sum.inl (base.1 f))
        (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f) +
          (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 g) + 1 + 1)) =
      (List.iterate (⇑(M.rot⁻¹ * M.flip)) (base.1 f)
            (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f))).map Sum.inl ++
        Sum.inr false :: ((List.iterate (⇑(M.rot⁻¹ * M.flip)) (base.1 g)
            (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 g))).map Sum.inl ++ [Sum.inr true]) := by
  rw [List.iterate_add, iterate_tubeStep_period M base h]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_iterate, List.getElem_map]
    exact iterate_tubeStep_base M base h (Or.inl rfl)
      (lt_of_lt_of_le hi (le_of_eq (List.length_iterate _ _ _)))
  · change Sum.inr false :: List.iterate _ (tubeStep M base f g (Sum.inr false)) _ = _
    rw [tubeStep_inr_false, List.iterate_add, iterate_tubeStep_period' M base h]
    refine congrArg₂ List.cons rfl (congrArg₂ (· ++ ·) ?_ rfl)
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_iterate, List.getElem_map]
    exact iterate_tubeStep_base M base h (Or.inr rfl)
      (lt_of_lt_of_le hi (le_of_eq (List.length_iterate _ _ _)))

include h in
/-- Every dart of the tube is an iterate of the first side of the first 2-cell. -/
theorem sameCycle_tubeStep {z : D ⊕ Bool} (hz : ∀ a, z = Sum.inl a → M.face a = f ∨ M.face a = g) :
    (tubeStep M base f g).SameCycle (Sum.inl (base.1 f)) z := by
  have key : ∀ (c w : D ⊕ Bool) (i : ℕ), (⇑(tubeStep M base f g))^[i] c = w →
      (tubeStep M base f g).SameCycle c w := fun c w i e => by
    rw [← e, Perm.iterate_eq_pow]
    exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
  have hfalse := key _ _ _ (iterate_tubeStep_period M base h)
  have hg : (tubeStep M base f g).SameCycle (Sum.inl (base.1 f)) (Sum.inl (base.1 g)) :=
    hfalse.trans (key _ _ 1 (by rw [iterate_one, tubeStep_inr_false]))
  have hin : ∀ a c : _, (c = f ∨ c = g) → M.face a = c →
      (tubeStep M base f g).SameCycle (Sum.inl (base.1 c)) (Sum.inl a) := by
    intro a c hc ha
    have hsc : (M.rot⁻¹ * M.flip).SameCycle (base.1 c) a :=
      (M.face_eq_iff _ _).1 ((base.2 c).trans ha.symm)
    obtain ⟨i, hi⟩ := hsc.exists_nat_pow_eq
    rw [← Perm.iterate_eq_pow, ← iterate_mod_minimalPeriod_eq] at hi
    refine key _ _ _ ((iterate_tubeStep_base M base h hc (Nat.mod_lt _ ?_)).trans
      (congrArg Sum.inl hi))
    exact minimalPeriod_pos_of_mem_periodicPts ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)
  rcases z with a | (_ | _)
  · rcases hz a rfl with ha | ha
    · exact hin a f (Or.inl rfl) ha
    · exact hg.trans (hin a g (Or.inr rfl) ha)
  · exact hfalse
  · exact hg.trans (key _ _ _ (iterate_tubeStep_period' M base h))

include h in
/-- Away from the two 2-cells the walk is the old one. -/
theorem iterate_tubeStep_of_ne {a : D} (hf : M.face a ≠ f) (hg : M.face a ≠ g) (i : ℕ) :
    (⇑(tubeStep M base f g))^[i] (Sum.inl a) = Sum.inl ((⇑(M.rot⁻¹ * M.flip))^[i] a) :=
  iterate_tubeStep_inl M base h a i fun j _ =>
    ⟨fun e => hf ((face_iterate M a (j + 1)).symm.trans ((congrArg M.face e).trans (base.2 f))),
      fun e => hg ((face_iterate M a (j + 1)).symm.trans ((congrArg M.face e).trans (base.2 g)))⟩

include h in
/-- The vertices of the old darts are joined as before. -/
theorem sameCycle_tubeRot {a b : D} (hab : M.rot.SameCycle a b) :
    (tubeRot M base f g).SameCycle (Sum.inl a) (Sum.inl b) := by
  classical
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    refine ih.trans ?_
    rw [pow_succ', Perm.mul_apply]
    set c := (M.rot ^ n) a
    have hne := base_ne M base h
    by_cases h1 : c = base.1 f
    · refine ⟨((2 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pow_two, Perm.mul_apply, h1, tubeRot, chordRot_inl_left M hne,
        chordRot_inr_false]
    · by_cases h2 : c = base.1 g
      · refine ⟨((2 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, pow_two, Perm.mul_apply, h2, tubeRot, chordRot_inl_right,
          chordRot_inr_true M hne]
      · refine ⟨((1 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, pow_one, tubeRot, chordRot_inl_of_ne M h1 h2]

end Step

/-- The start of a dart of the decomposition with the tube. -/
def tubeVert (f g : F) : D ⊕ Bool → V :=
  Sum.elim M.vert fun i => M.vert (bif i then base.1 g else base.1 f)

/-- The 2-cell of a dart of the decomposition with the tube: the tube is named `f`. -/
noncomputable def tubeFace (h : f ≠ g) (z : D ⊕ Bool) : {a : F // a ≠ g} :=
  open Classical in
  if hz : Sum.elim M.face (fun _ => f) z = g then ⟨f, h⟩
  else ⟨Sum.elim M.face (fun _ => f) z, hz⟩

/-- The value of the 2-cell of a dart. -/
theorem coe_tubeFace (h : f ≠ g) [DecidableEq F] (z : D ⊕ Bool) :
    (tubeFace M h z : F) =
      if Sum.elim M.face (fun _ => f) z = g then f else Sum.elim M.face (fun _ => f) z := by
  rw [tubeFace]
  split_ifs <;> rfl

/-- A combinatorial map with a tube between the 2-cells `f` and `g`. -/
noncomputable def tubeMap (h : f ≠ g) :
    CombinatorialMapB (D ⊕ Bool) V (E ⊕ PUnit.{t + 1}) {a : F // a ≠ g} where
  rot := tubeRot M base f g
  flip := Perm.sumCongr M.flip boolNot
  vert := tubeVert M base f g
  edge := Sum.map M.edge fun _ => PUnit.unit
  face := tubeFace M h
  flip_flip := by rintro (a | (_ | _)) <;> simp [M.flip_flip]
  flip_ne := by rintro (a | (_ | _)) <;> simp [M.flip_ne]
  vert_surjective := fun v => (M.vert_surjective v).elim fun a ha => ⟨Sum.inl a, ha⟩
  edge_surjective := by
    rintro (e | ⟨⟩)
    · exact (M.edge_surjective e).elim fun a ha => ⟨Sum.inl a, congrArg Sum.inl ha⟩
    · exact ⟨Sum.inr false, rfl⟩
  face_surjective := by
    classical
    rintro ⟨a, ha⟩
    refine ⟨Sum.inl (base.1 a), Subtype.ext ?_⟩
    simp [coe_tubeFace, base.2, ha]
  vert_eq_iff z z' := by
    classical
    have hne := base_ne M base h
    constructor
    · have hsc : ∀ z, (tubeRot M base f g).SameCycle z (Sum.inl
          (Sum.elim id (fun i => bif i then base.1 g else base.1 f) z)) := by
        rintro (a | (_ | _))
        · exact Perm.SameCycle.refl _ _
        · refine Perm.SameCycle.symm ⟨((1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, pow_one, tubeRot]
          exact chordRot_inl_left M hne
        · refine Perm.SameCycle.symm ⟨((1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, pow_one, tubeRot]
          exact chordRot_inl_right M
      intro e
      refine (hsc z).trans ((sameCycle_tubeRot M base h ((M.vert_eq_iff _ _).1 ?_)).trans
        (hsc z').symm)
      rcases z with a | (_ | _) <;> rcases z' with b | (_ | _) <;> exact e
    · intro e
      refine (mem_of_sameCycle_of_mapsTo (S := {w | tubeVert M base f g w = tubeVert M base f g z})
        (fun w hw => ?_) rfl e).symm
      exact (sumElim_vert_chordRot M hne w).trans hw
  edge_eq_iff z z' := by
    rcases z with a | (_ | _) <;> rcases z' with b | (_ | _) <;> simp [M.edge_eq_iff]
  face_eq_iff z z' := by
    classical
    constructor
    · intro e
      have e' := congrArg Subtype.val e
      simp only [coe_tubeFace] at e'
      by_cases hz : ∀ a, z = Sum.inl a → M.face a = f ∨ M.face a = g
      · have hz' : ∀ a, z' = Sum.inl a → M.face a = f ∨ M.face a = g := by
          intro b hb
          subst hb
          have : (if Sum.elim M.face (fun _ => f) z = g then f
              else Sum.elim M.face (fun _ => f) z) = f := by
            rcases z with a | _
            · rcases hz a rfl with ha | ha <;> simp [ha, h]
            · simp [h]
          rw [this] at e'
          simp only [Sum.elim_inl] at e'
          by_cases hb : M.face b = g
          · exact Or.inr hb
          · exact Or.inl (e'.trans (if_neg hb)).symm
        exact (sameCycle_tubeStep M base h hz).symm.trans (sameCycle_tubeStep M base h hz')
      · push Not at hz
        obtain ⟨a, rfl, hf, hg⟩ := hz
        simp only [Sum.elim_inl] at e'
        have e'' := (if_neg hg).symm.trans e'
        rcases z' with b | _
        · simp only [Sum.elim_inl] at e''
          by_cases hb : M.face b = g
          · exact absurd (e''.trans (if_pos hb)) hf
          · obtain ⟨i, hi⟩ :=
              ((M.face_eq_iff a b).1 (e''.trans (if_neg hb))).exists_nat_pow_eq
            rw [← Perm.iterate_eq_pow] at hi
            refine ⟨(i : ℤ), ?_⟩
            rw [zpow_natCast, ← Perm.iterate_eq_pow]
            exact (iterate_tubeStep_of_ne M base h hf hg i).trans (congrArg Sum.inl hi)
        · simp only [Sum.elim_inr] at e''
          exact absurd (e''.trans (if_neg h)) hf
    · intro e
      refine (mem_of_sameCycle_of_mapsTo (S := {w | tubeFace M h w = tubeFace M h z})
        (fun w hw => ?_) rfl e).symm
      refine Eq.trans (Subtype.ext ?_) hw
      change (tubeFace M h (tubeStep M base f g w) : F) = _
      have hstep : ∀ a, M.face ((M.rot⁻¹ * M.flip) a) = M.face a := fun a => face_iterate M a 1
      rcases w with a | (_ | _)
      · rw [tubeStep_inl M base h]
        split_ifs with h1 h2
        · have : M.face a = f := by rw [← hstep a, h1, base.2]
          simp [coe_tubeFace, this, h]
        · have : M.face a = g := by rw [← hstep a, h2, base.2]
          simp [coe_tubeFace, this, h]
        · simp only [coe_tubeFace, Sum.elim_inl, hstep]
          congr
      · simp [tubeStep_inr_false, coe_tubeFace, base.2, h]
      · simp [tubeStep_inr_true M base h, coe_tubeFace, base.2, h]

variable {M} in
/-- The orientation of the edges: the new edge runs from the first 2-cell to the second. -/
def tubeOrientation (o : StringNet.Orientation M) (h : f ≠ g) :
    StringNet.Orientation (tubeMap M base h) :=
  ⟨Sum.elim o.1 fun i => !i, by rintro (a | (_ | _)) <;> first | exact o.2 a | rfl⟩

/-- The first sides of the 2-cells: the old ones, for the tube that of the first 2-cell. -/
noncomputable def tubeBase (h : f ≠ g) :
    {b : {a : F // a ≠ g} → D ⊕ Bool // ∀ a, (tubeMap M base h).face (b a) = a} :=
  ⟨fun a => Sum.inl (base.1 a.1), fun a => Subtype.ext <| by
    classical
    change (tubeFace M h (Sum.inl (base.1 a.1)) : F) = a.1
    simp [coe_tubeFace, base.2, a.2]⟩

/-- The step along the sides of the decomposition with the tube. -/
theorem tubeMap_step (h : f ≠ g) :
    (tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip = tubeStep M base f g :=
  rfl

/-- The number of sides of the tube. -/
theorem minimalPeriod_tubeMap (h : f ≠ g) :
    minimalPeriod (⇑((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip)) (Sum.inl (base.1 f)) =
      minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f) +
        (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 g) + 1 + 1) := by
  rw [tubeMap_step]
  have hn : 0 < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f) :=
    minimalPeriod_pos_of_mem_periodicPts ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)
  set n := minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f) with hn'
  set m := minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 g) with hm'
  set φ := tubeStep M base f g with hφ
  have h1 : ∀ i, φ^[n + (1 + i)] (Sum.inl (base.1 f)) = φ^[i] (Sum.inl (base.1 g)) := fun i => by
    rw [show n + (1 + i) = (i + 1) + n by omega, iterate_add_apply, hn',
      iterate_tubeStep_period M base h, iterate_succ_apply, tubeStep_inr_false]
  refine minimalPeriod_eq_of_nodup_iterate (by omega) ?_ ?_
  · rw [show n + (m + 1 + 1) = 1 + (n + (1 + m)) by omega, iterate_add_apply, h1, hm',
      iterate_tubeStep_period' M base h, iterate_one, tubeStep_inr_true M base h]
  · rw [hφ, hn', hm', iterate_tubeStep_list M base h]
    have hface : ∀ (c : F) (p : ℕ) (d : D),
        d ∈ List.iterate (⇑(M.rot⁻¹ * M.flip)) (base.1 c) p → M.face d = c := by
      intro c p d hd
      obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hd
      rw [face_iterate, base.2]
    refine List.nodup_append'.2 ⟨(nodup_iterate_minimalPeriod _ _).map Sum.inl_injective,
      List.nodup_cons.2 ⟨by simp, List.nodup_append'.2
        ⟨(nodup_iterate_minimalPeriod _ _).map Sum.inl_injective, List.nodup_singleton _,
          by simp⟩⟩, List.disjoint_left.2 fun z hz hz' => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hz
    rcases List.mem_cons.1 hz' with e | hz'
    · exact Sum.inl_ne_inr e
    rcases List.mem_append.1 hz' with hz' | hz'
    · obtain ⟨d', hd', e⟩ := List.mem_map.1 hz'
      exact h ((hface f _ d hd).symm.trans (Sum.inl_injective e ▸ hface g _ d' hd'))
    · exact Sum.inl_ne_inr (List.mem_singleton.1 hz')

/-- **The sides of the tube.** -/
theorem walk_tubeMap (h : f ≠ g) :
    StringNet.walk (tubeMap M base h) (Sum.inl (base.1 f)) =
      (StringNet.walk M (base.1 f)).map Sum.inl ++
        Sum.inr false :: ((StringNet.walk M (base.1 g)).map Sum.inl ++ [Sum.inr true]) := by
  dsimp only [StringNet.walk]
  rw [minimalPeriod_tubeMap, tubeMap_step, iterate_tubeStep_list M base h]

/-- The number of sides of a 2-cell away from the tube. -/
theorem minimalPeriod_tubeMap_of_ne (h : f ≠ g) {a : F} (hf : a ≠ f) (hg : a ≠ g) :
    minimalPeriod (⇑((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip)) (Sum.inl (base.1 a)) =
      minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 a) := by
  rw [tubeMap_step]
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt,
    iterate_tubeStep_of_ne M base h (by rwa [base.2]) (by rwa [base.2])]
  exact Sum.inl_injective.eq_iff

/-- **The sides of the other 2-cells.** -/
theorem walk_tubeMap_of_ne (h : f ≠ g) {a : F} (hf : a ≠ f) (hg : a ≠ g) :
    StringNet.walk (tubeMap M base h) (Sum.inl (base.1 a)) =
      (StringNet.walk M (base.1 a)).map Sum.inl := by
  dsimp only [StringNet.walk]
  rw [minimalPeriod_tubeMap_of_ne M base h hf hg, tubeMap_step]
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_iterate, List.getElem_map]
  exact iterate_tubeStep_of_ne M base h (by rwa [base.2]) (by rwa [base.2]) i

end ShortProofs.TuraevViroExtended
