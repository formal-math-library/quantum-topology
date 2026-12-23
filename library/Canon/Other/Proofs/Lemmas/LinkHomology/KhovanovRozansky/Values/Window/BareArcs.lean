import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KoszulCohomology
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerExtension
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatStages

/-!
# Classes between codes of a bare arc

Between codes of one arc without circles the unit and the trace are inverse to each other, and the
two ends of the arc act alike up to homotopy. So a class that raises the exponent of absorbed maps
by `i`, on the side of the units or on that of the traces, is a non-zero multiple of the `i`th
power of an end followed by that isomorphism.

## Main results

* `TotalClasses.dot_boundaryPartner`;
* `TotalClasses.unit_comp_counit`, `TotalClasses.counit_comp_unit`;
* `TotalClasses.exists_eq_smul_of_raisesExponent`,
  `TotalClasses.exists_eq_smul_of_raisesExponent_op`.
-/

noncomputable section

open CategoryTheory MvPolynomial Opposite

namespace Canon.LinkHomology.KhovanovRozansky

namespace Marking

variable {b : ℕ} {T₀ T : VirtualTangleDiagram b} [IsEmpty (Fin T₀.numCrossings)]
  [IsEmpty (Fin T.numCrossings)]

/-- A code of arcs only has no marks inside. -/
lemma isEmpty_internalMark_minimal (h : T.numFreeCircles = 0) :
    IsEmpty (minimal T).InternalMark :=
  ⟨fun m => by
    rcases m with ⟨x, k⟩ | ⟨f, -⟩
    · have : (minimal T).edgeMarks x = 0 := by simp [minimal, onInnerEdges, ← inr_edgeStart T]
      exact absurd k.2 (by omega)
    · exact (Fin.cast h f).elim0⟩

/-- Exterior multiplication by the row of an arc is a map of parity one. -/
lemma isStateMap_rowHomotopy (n : ℕ) (r : Fin (minimal T).numRows) :
    (minimal T).IsStateMap (minimal T) n 1 0 (1 - n)
      (LinearMap.pi fun s => ((koszulTerm
        (Pi.single r 1 : Fin (minimal T).numRows → (minimal T).Ring)
        0 r).restrictScalars (MvPolynomial (Fin b) ℚ)).comp (LinearMap.proj s)) := by
  classical
  intro p₀ i j v hv
  refine (minimal T).isStateHomogeneous_iff.2 fun s S => ?_
  obtain ⟨hq, hh, hc, hr⟩ := AddsCircles.quantumShift_eq_zero (U := T) n s
  have hv' := (minimal T).isStateHomogeneous_iff.1 hv s (symmDiff S {r})
  rw [hq, hh, hc, hr] at hv'
  rw [hq, hh, hc, hr, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply]
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, Pi.zero_apply]
  by_cases hS : r ∈ S
  swap
  · rw [if_neg hS, mul_zero, zero_mul]
    exact ⟨fun h => absurd rfl h, hasTotalDegree_zero _⟩
  have hcard : S.card = (symmDiff S {r}).card + 1 := by
    rw [show symmDiff S {r} = S.erase r by
      ext x; by_cases hx : x = r <;> simp [Finset.mem_symmDiff, hx, hS],
      Finset.card_erase_add_one hS]
  rw [if_pos hS, mul_one, koszulSign]
  refine ⟨fun hne => ?_, ?_⟩
  · obtain ⟨hp, hi⟩ := hv'.1 fun h0 => hne (by rw [h0, mul_zero])
    exact ⟨by rw [hcard, Nat.cast_add, hp, Nat.cast_one], by rw [← hi, add_zero]⟩
  · rcases neg_one_pow_eq_or (minimal T).Ring (S.filter fun x => r < x).card with e | e <;>
      rw [e]
    · rw [one_mul]
      exact hv'.2.congr (by rw [hcard]; push_cast; ring)
    · rw [neg_one_mul]
      exact hv'.2.neg.congr (by rw [hcard]; push_cast; ring)

end Marking

namespace TotalClasses

attribute [local instance] ModuleActions.linearOpposite

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

open Marking

variable {b n : ℕ} {T₀ T T' : VirtualTangleDiagram b} [IsEmpty (Fin T₀.numCrossings)]
  [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]

/-- The two ends of an arc act alike. -/
theorem dot_boundaryPartner (j : Fin b) :
    dot (ofCode n T) (C (X (boundaryPartner T j))) = dot (ofCode n T) (C (X j)) := by
  wlog hj : T.isInward j = true generalizing j
  · have hb := this (boundaryPartner T j) (by simpa [isInward_boundaryPartner] using hj)
    rwa [boundaryPartner_partner, eq_comm] at hb
  have hmem : (boundaryPartner T j, j) ∈ arcEnds T :=
    List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, hj⟩, rfl⟩
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hmem
  let r : Fin (minimal T).numRows := ⟨k, by rw [numRows_minimal]; omega⟩
  have hr : ∀ s, (minimal T).second s r = C (X (boundaryPartner T j) - X j) := fun s => by
    obtain ⟨-, ⟨_, -, e₂⟩ | ⟨hge, -⟩⟩ := rows_minimal T n s r
    · rw [e₂]
      simp only [r, e]
    · exact absurd hk (not_lt.2 hge)
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  have hd : HasTotalDegree (C (X (boundaryPartner T j) - X j) : (minimal T).Ring) 2 := by
    rw [map_sub]
    exact (hasTotalDegree_C_X _).sub (hasTotalDegree_C_X _)
  set K : (minimal T).StateChain →ₗ[MvPolynomial (Fin b) ℚ] (minimal T).StateChain :=
    LinearMap.pi fun s => ((koszulTerm (Pi.single r 1 : Fin (minimal T).numRows → (minimal T).Ring)
      0 r).restrictScalars (MvPolynomial (Fin b) ℚ)).comp (LinearMap.proj s)
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨0, 2, ?_, K, ?_, ?_⟩)
  · refine ⟨fun p₀ i l v hv => (minimal T).isStateHomogeneous_iff.2 fun s S => ⟨fun hne => ?_, ?_⟩,
      LinearMap.ext fun v => funext fun s => ?_⟩
    · rw [add_zero, add_zero]
      exact ((minimal T).isStateHomogeneous_iff.1 hv s S).1 fun h => hne (by simp [h])
    · exact (hd.mul ((minimal T).isStateHomogeneous_iff.1 hv s S).2).congr (by ring)
    · simp [stateTotal_apply]
  · rw [zero_add, show (2 : ℤ) - (n + 1) = 1 - n by ring]
    exact isStateMap_rowHomotopy n r
  · refine LinearMap.ext fun v => funext fun s => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ZMod.val_zero, pow_zero, one_smul,
      Submodule.subtype_apply, scaleBy_apply, Pi.add_apply, Pi.smul_apply, stateTotal_apply]
    show C (X (boundaryPartner T j) - X j) • v s = _
    rw [← hr s, ← koszulDifferential_koszulTerm_single ((minimal T).first n s)]
    simp [K, stateTotal_apply]

/-- All dots of a code of one arc are those of any of its ends. -/
theorem dot_eq_of_one_arc (hone : numArcs T.isInward = 1) (h0 : T.numFreeCircles = 0)
    (m : (minimal T).InternalMark ⊕ Fin b) (j : Fin b) :
    dot (ofCode n T) ((minimal T).pointVariable m) = dot (ofCode n T) (C (X j)) := by
  have := isEmpty_internalMark_minimal (T := T) h0
  rcases m with m | i
  · exact isEmptyElim m
  have hpick : ∀ x, ∃ y, T.isInward y = true ∧
      dot (ofCode n T) (C (X x)) = dot (ofCode n T) (C (X y)) := fun x => by
    by_cases hx : T.isInward x = true
    · exact ⟨x, hx, rfl⟩
    · exact ⟨_, by simpa [isInward_boundaryPartner] using hx, (dot_boundaryPartner x).symm⟩
  have huniq : ∀ x y, T.isInward x = true → T.isInward y = true → x = y := fun x y hx hy => by
    have := (inwardEnd T.isInward).symm.injective.eq_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
    have hs : Subsingleton (Fin (numArcs T.isInward)) := by rw [hone]; infer_instance
    exact congrArg Subtype.val (this.1 (Subsingleton.elim _ _))
  obtain ⟨x, hx, ex⟩ := hpick i
  obtain ⟨y, hy, ey⟩ := hpick j
  show dot (ofCode n T) (C (X i)) = _
  rw [ex, ey, huniq x y hx hy]

variable (h : AddsCircles T₀ T) (hn : 1 ≤ n)

/-- Without circles the unit followed by the trace is the identity. -/
theorem unit_comp_counit (h0 : T.numFreeCircles = 0) :
    (unit h : ofCode n T₀ ⟶ _) ≫ counit h hn = 𝟙 _ := by
  have := isEmpty_internalMark_minimal (T := T) h0
  have := isEmpty_internalMark_minimal (T := T₀) h.numFreeCircles_eq
  show ofMap _ (comp_mem_totalMorphisms (h.isTotalMorphism_circlesCounit hn).mem
    h.isTotalMorphism_circlesUnit.mem) = _
  rw [id_eq_ofMap]
  refine ofMap_congr _ _ (LinearMap.ext fun v => funext fun s => funext fun S₀ => ?_)
  obtain rfl : s = ∅ := Subsingleton.elim _ _
  show C ((h.circlesUnit v ∅ (h.withCircles S₀)).coeff _) = _
  rw [h.circlesUnit_apply_withCircles, Subsingleton.elim (AddsCircles.topExponent n) 0,
    coeff_zero_C]
  exact ((v ∅ S₀).eq_C_of_isEmpty).symm

/-- Without circles the trace followed by the unit is the identity. -/
theorem counit_comp_unit (h0 : T.numFreeCircles = 0) :
    counit h hn ≫ (unit h : ofCode n T₀ ⟶ _) = 𝟙 _ := by
  have := isEmpty_internalMark_minimal (T := T) h0
  have := isEmpty_internalMark_minimal (T := T₀) h.numFreeCircles_eq
  show ofMap _ (comp_mem_totalMorphisms h.isTotalMorphism_circlesUnit.mem
    (h.isTotalMorphism_circlesCounit hn).mem) = _
  rw [id_eq_ofMap]
  refine ofMap_congr _ _ (LinearMap.ext fun v => funext fun s => funext fun S => ?_)
  obtain rfl : s = ∅ := Subsingleton.elim _ _
  have hS : circleRows T ⊆ S := by
    have : circleRows T = ∅ := Finset.card_eq_zero.1 (h.card_circleRows.trans h0)
    simp [this]
  obtain ⟨S₀, rfl⟩ : ∃ S₀, h.withCircles S₀ = S := ⟨_, h.withCircles_filter hS⟩
  rw [LinearMap.comp_apply, h.circlesUnit_apply_withCircles, LinearMap.id_apply]
  show C ((C ((v ∅ (h.withCircles S₀)).coeff _)).coeff 0) = _
  rw [coeff_zero_C, Subsingleton.elim (AddsCircles.topExponent n) 0]
  exact ((v ∅ (h.withCircles S₀)).eq_C_of_isEmpty).symm

/-- The unit of a code of arcs to itself is the identity. -/
theorem unit_self (h : AddsCircles T T) : (unit h : ofCode n T ⟶ _) = 𝟙 _ := by
  have := isEmpty_internalMark_minimal (T := T) h.numFreeCircles_eq
  show ofMap _ _ = _
  rw [id_eq_ofMap]
  refine ofMap_congr _ _ (LinearMap.ext fun v => funext fun s => funext fun S => ?_)
  obtain rfl : s = ∅ := Subsingleton.elim _ _
  have hS : h.withCircles S = S := by
    ext r
    have hr : h.arcRow r = r := Fin.ext (h.val_arcRow r)
    conv_lhs => rw [← hr]
    exact h.arcRow_mem_withCircles
  rw [← hS, h.circlesUnit_apply_withCircles, hS, LinearMap.id_apply]
  exact ((v ∅ S).eq_C_of_isEmpty).symm

variable {f : ofCode n T ⟶ ofCode n T'} {i : ℕ} (j : Fin b)

/-- A class between codes of a bare arc that raises by `i` on the side of the units is a multiple
of the `i`th power of an end followed by their isomorphism, not by zero. -/
theorem exists_eq_smul_of_raisesExponent (hone : numArcs T.isInward = 1) (hs : AddsCircles T T)
    (hn : 1 ≤ n) (h' : AddsCircles T T') (h0' : T'.numFreeCircles = 0)
    (hf : AbsorbingStage.RaisesExponent (dot (ofCode n T) (C (X j)))
      (S := unitStage hs) (S' := unitStage h') f i) :
    ∃ c : ℚ, c ≠ 0 ∧
      f = c • ((dot (ofCode n T) (C (X j)) ^ i : End (ofCode n T)) ≫ unit h') := by
  have h0 := hs.numFreeCircles_eq
  have habs : (unitStage h').IsAbsorbed (dot (ofCode n T) (C (X j))) (counit h' hn) 0 := by
    refine ⟨?_, 1, one_ne_zero, by simp [unit_comp_counit h' hn h0', End.one_def]⟩
    rintro _ ⟨m, rfl⟩
    have := isEmpty_internalMark_minimal (T := T') h0'
    rcases m with m | k
    · exact isEmptyElim m
    rw [← dot_eq_of_one_arc hone h0 (.inr k) j]
    show ofMap _ _ ≫ ofMap _ _ = ofMap _ _ ≫ ofMap _ _
    rw [ofMap_comp, ofMap_comp]
    refine ofMap_congr _ _ (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, scaleBy_apply, pointVariable, Sum.elim_inr]
    rw [InnerTangle.C_smul_stateChain, map_smul, InnerTangle.C_smul_stateChain]
  obtain ⟨-, c, hc, hu⟩ := hf _ _ habs
  refine ⟨c, hc, ?_⟩
  rw [zero_add, show (unitStage hs).unit = 𝟙 _ from unit_self hs] at hu
  rw [Category.id_comp] at hu
  rw [← Linear.smul_comp, ← hu, Category.assoc, counit_comp_unit h' hn h0', Category.comp_id]

/-- The same on the side of the traces. -/
theorem exists_eq_smul_of_raisesExponent_op (hs : AddsCircles T T)
    (h' : AddsCircles T T') (h0' : T'.numFreeCircles = 0) (hone : numArcs T.isInward = 1)
    (hf : AbsorbingStage.RaisesExponent (dot (ofCode n T) (C (X j))).op
      (S := counitStage h' hn) (S' := counitStage hs hn) f.op i) :
    ∃ c : ℚ, c ≠ 0 ∧
      f = c • ((dot (ofCode n T) (C (X j)) ^ i : End (ofCode n T)) ≫ unit h') := by
  have h0 := hs.numFreeCircles_eq
  have hid : counit hs hn = 𝟙 _ := by
    have e := unit_comp_counit hs hn h0
    rwa [unit_self, Category.id_comp] at e
  have habs : (counitStage hs hn).IsAbsorbed (dot (ofCode n T) (C (X j))).op
      (𝟙 (op (ofCode n T))) 0 := by
    refine ⟨?_, 1, one_ne_zero, by simp [hid, End.one_def]⟩
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    show (dot (ofCode n T) ((minimal T).pointVariable m)).op ≫ _ = _
    rw [dot_eq_of_one_arc hone h0 m j]
    simp
  obtain ⟨-, c, hc, hu⟩ := hf _ _ habs
  refine ⟨c, hc, ?_⟩
  rw [zero_add, ← op_pow, Category.comp_id] at hu
  have e : f ≫ counit h' hn = c • (dot (ofCode n T) (C (X j)) ^ i : End (ofCode n T)) :=
    congrArg Quiver.Hom.unop hu
  rw [← Linear.smul_comp, ← e, Category.assoc, counit_comp_unit h' hn h0', Category.comp_id]

end TotalClasses

end Canon.LinkHomology.KhovanovRozansky

end
