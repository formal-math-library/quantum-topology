import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Operators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lee homology of a knot diagram

The two classes of Lee homology of a planar knot diagram come from the two colourings of the
oriented resolution. Their sum and difference lie in the two residues of the quantum degree
modulo `4`, and multiplication by `x` at a marked point exchanges them up to sign, so their
degrees differ by two.
-/

open Finset Matrix

namespace Canon

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

lemma monochrome_eq_empty {k : D.SlotColouring} (hk : D.IsAlternatingColouring k.1) :
    monochrome k = ∅ := by
  refine eq_empty_of_forall_notMem fun c hc => ?_
  have h := (mem_filter.1 hc).2 2
  rw [show k.1 (c, 2) = !k.1 (c, 0) from hk.2 (c, 0)] at h
  exact Bool.not_ne_self _ h

/-- The coloured state with every colour exchanged. -/
def ColouredState.flip (i : D.ColouredState) : D.ColouredState := ⟨i.1, fun C => !i.2 C⟩

lemma ColouredState.monochrome_flip {i : D.ColouredState} (hi : monochrome i.key = ∅) :
    monochrome i.flip.key = ∅ :=
  monochrome_eq_empty (i.isAlternatingColouring hi).comp_not

end UnorientedDiagram

namespace LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {D : LinkDiagram}

/-- The chain of a surviving state. -/
def stateCycle (hD : D.IsPlanar) (i : D.SurvivingState) :
    LinearMap.ker (leeDifferential D) :=
  ⟨survivorChain D (Pi.single i 1),
    leeDifferential_survivorChain hD.hasSaddles hD.leeGeneratorMatrix_mul_self _⟩

lemma coe_stateCycle (hD : D.IsPlanar) (i : D.SurvivingState) :
    (stateCycle hD i : KhovanovGenerator D.toUnorientedDiagram → ℚ) =
      D.leeBasisMatrix i.1 := by
  show survivorChain D (Pi.single i 1) = _
  have h : extendSurvivors D (Pi.single i 1) = Pi.single i.1 1 := by
    funext j
    by_cases hj : j = i.1
    · subst hj
      simp [extendSurvivors, i.2]
    · by_cases hm : monochrome j.key = ∅
      · simp [extendSurvivors, hm, hj, Subtype.ext_iff]
      · simp [extendSurvivors, hm, hj]
  rw [survivorChain_apply, h, single_one_vecMul]
  rfl

lemma planarSurvivorEquiv_single (hD : D.IsPlanar) (i : D.SurvivingState) :
    planarSurvivorEquiv hD (Pi.single i 1) = leeClass D (stateCycle hD i) := rfl

lemma markedClassMap_stateCycle (hD : D.IsPlanar)
    (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) (i : D.SurvivingState) :
    markedClassMap hD e (leeClass D (stateCycle hD i)) =
      markedSign e i.1 • leeClass D (stateCycle hD i) := by
  obtain ⟨z', hz', hF⟩ :=
    leeHomologyMap_leeClass _ (leeDifferential_markedMul hD e) (stateCycle hD i)
  rw [markedClassMap, hF, ← map_smul]
  congr 1
  refine Subtype.ext ?_
  rw [hz', SetLike.val_smul, coe_stateCycle]
  funext g
  have h := congrFun (congrFun (leeBasisMatrix_mul_markedMulMatrix (D := D.toUnorientedDiagram) e)
    i.1) g
  rw [mul_apply, diagonal_mul] at h
  exact h

lemma exists_residue_le (c j : ℤ) : ∃ k, (4 : ℤ) ∣ k - c ∧ j ≤ k ∧ k < j + 4 :=
  ⟨j + (c - j) % 4, by omega, by omega, by omega⟩

/-- The number of labels `1` gives the quantum degree on the oriented resolution. -/
lemma quantumDegree_eq (B : Finset (Fin D.numCrossings))
    (hB : B = univ.filter fun c => D.isPositive c = false) (l : D.Circle B → KhovanovLabel) :
    (⟨B, l⟩ : KhovanovGenerator D.toUnorientedDiagram).quantumDegree =
      (D.numPositive : ℤ) - D.numNegative - Fintype.card (D.Circle B) +
        2 * ((univ.filter fun C => l C = .one).card : ℕ) := by
  have hcard : B.card = D.numNegative := by rw [hB]; rfl
  have hdeg : ∀ C, (l C).degree = 2 * (if l C = .one then 1 else 0) - 1 := fun C => by
    cases l C <;> simp [KhovanovLabel.degree]
  simp only [quantumDegree, bracketDegree, hcard, hdeg, sum_sub_distrib, ← mul_sum, sum_boole,
    sum_const, card_univ, nsmul_one]
  ring

lemma prod_label_sign {ι : Type*} [Fintype ι] (l : ι → KhovanovLabel) :
    (∏ i, if l i = .one then (-1 : ℚ) else 1) = (-1) ^ (univ.filter fun i => l i = .one).card := by
  rw [prod_ite, prod_const_one, mul_one, prod_const]

lemma residuePart_stateCycle (hD : D.IsPlanar) (i j : D.SurvivingState) (hij : j.1 = i.1.flip)
    (hi : i.1.1 = univ.filter fun c => D.isPositive c = false) :
    residuePart D ((D.numPositive : ℤ) - D.numNegative - Fintype.card (D.Circle i.1.1))
        (stateCycle hD i) = (1 / 2 : ℚ) • ((stateCycle hD i).1 + stateCycle hD j) ∧
      residuePart D ((D.numPositive : ℤ) - D.numNegative - Fintype.card (D.Circle i.1.1))
        (stateCycle hD j) = (1 / 2 : ℚ) • ((stateCycle hD i).1 + stateCycle hD j) ∧
      residuePart D ((D.numPositive : ℤ) - D.numNegative - Fintype.card (D.Circle i.1.1) + 2)
        (stateCycle hD i) = (1 / 2 : ℚ) • ((stateCycle hD i).1 - stateCycle hD j) ∧
      residuePart D ((D.numPositive : ℤ) - D.numNegative - Fintype.card (D.Circle i.1.1) + 2)
        (stateCycle hD j) = (1 / 2 : ℚ) • ((stateCycle hD j).1 - stateCycle hD i) := by
  classical
  obtain ⟨⟨B, c⟩, hm⟩ := i
  obtain ⟨j, hm'⟩ := j
  subst hij
  simp only [coe_stateCycle]
  suffices key : ∀ g : KhovanovGenerator D.toUnorientedDiagram,
      let x := D.leeBasisMatrix ⟨B, c⟩ g
      let y := D.leeBasisMatrix (ColouredState.flip ⟨B, c⟩) g
      let q := (D.numPositive : ℤ) - D.numNegative - Fintype.card (D.Circle B)
      ((x = 0 ∧ y = 0) ∨ ((4 : ℤ) ∣ g.quantumDegree - q ∧
        ¬ (4 : ℤ) ∣ g.quantumDegree - (q + 2) ∧ y = x) ∨
        (¬ (4 : ℤ) ∣ g.quantumDegree - q ∧ (4 : ℤ) ∣ g.quantumDegree - (q + 2) ∧ y = -x)) by
    refine ⟨funext fun g => ?_, funext fun g => ?_, funext fun g => ?_, funext fun g => ?_⟩ <;>
      simp only [residuePart_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] <;>
      rcases key g with ⟨hx, hy⟩ | ⟨h1, h2, hy⟩ | ⟨h1, h2, hy⟩
    all_goals first
      | (rw [hx, hy]; simp)
      | (rw [if_pos h1, hy]; ring)
      | (rw [if_neg h1, hy]; ring)
      | (rw [if_pos h2, hy]; ring)
      | (rw [if_neg h2, hy]; ring)
  rintro ⟨B', l⟩
  simp only
  by_cases hB : B = B'
  swap
  · exact .inl ⟨leeBasisMatrix_of_ne (i := ⟨B, c⟩) hB,
      leeBasisMatrix_of_ne (i := ColouredState.flip ⟨B, c⟩) hB⟩
  subst hB
  right
  have hy : D.leeBasisMatrix (ColouredState.flip ⟨B, c⟩) ⟨B, l⟩ =
      (-1) ^ (univ.filter fun C => l C = .one).card * leeWeightProd c l := by
    rw [ColouredState.flip, leeBasisMatrix_mk, leeWeightProd_not, prod_label_sign]
  rw [leeBasisMatrix_mk, hy, quantumDegree_eq B hi l]
  rcases Nat.even_or_odd (univ.filter fun C => l C = .one).card with h | h
  · refine .inl ⟨?_, ?_, by rw [h.neg_one_pow, one_mul]⟩ <;>
      obtain ⟨k, hk⟩ := h <;> rw [hk] <;> push_cast <;> omega
  · refine .inr ⟨?_, ?_, by rw [h.neg_one_pow, neg_one_mul]⟩ <;>
      obtain ⟨k, hk⟩ := h <;> rw [hk] <;> push_cast <;> omega

/-- The two degrees when there is a generator in each of two residues. -/
lemma sMin_sMax_of_residues (hD : D.IsPlanar) {c c' : ℤ} {u w : leeHomology D} {s t : ℤ}
    (hspan : ∀ a, ∃ α β : ℚ, a = α • u + β • w)
    (hu : residueClassMap hD c u = u) (hu' : residueClassMap hD c' u = 0)
    (hw : residueClassMap hD c w = 0) (hw' : residueClassMap hD c' w = w)
    (hs : HasFiltrationDegree D u s) (ht : HasFiltrationDegree D w t) (hst : s < t) :
    sMin D = s ∧ sMax D = t := by
  refine ⟨IsLeast.csInf_eq ⟨⟨u, hs⟩, ?_⟩, IsGreatest.csSup_eq ⟨⟨w, ht⟩, ?_⟩⟩
  · rintro j ⟨a, ha⟩
    obtain ⟨α, β, rfl⟩ := hspan a
    exact (ha.mem_iff s).1 (add_mem (Submodule.smul_mem _ _ hs.1)
      (Submodule.smul_mem _ _ ((ht.mem_iff s).2 hst.le)))
  · rintro j ⟨a, ha⟩
    obtain ⟨α, β, rfl⟩ := hspan a
    by_contra hlt
    have hproj : ∀ d, residueClassMap hD d (α • u + β • w) ∈ leeHomologyFiltration D j :=
      fun d => by
      obtain ⟨k, hk, hjk, hkj⟩ := exists_residue_le d j
      exact leeHomologyFiltration_antitone D hjk (residueClassMap_mem hD hk hkj ha.1)
    have hu2 := hproj c
    have hw2 := hproj c'
    rw [map_add, map_smul, map_smul, hu, hw, smul_zero, add_zero] at hu2
    rw [map_add, map_smul, map_smul, hu', hw', smul_zero, zero_add] at hw2
    have hα : α = 0 := by
      by_contra h
      have := (hs.mem_iff j).1 ((Submodule.smul_mem_iff _ h).1 hu2)
      omega
    have hβ : β = 0 := by
      by_contra h
      have := (ht.mem_iff j).1 ((Submodule.smul_mem_iff _ h).1 hw2)
      omega
    exact ha.ne_zero (by simp [hα, hβ])

/-- A planar knot diagram has an oriented coloured state and its flip as its only survivors. -/
lemma exists_knot_states (hD : D.IsPlanar) (hK : D.numComponents = 1) :
    ∃ i j : D.SurvivingState, j.1 = i.1.flip ∧
      i.1.1 = (univ.filter fun c => D.isPositive c = false) ∧ i ≠ j ∧
      (∀ k, k = i ∨ k = j) ∧
      Nonempty ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) := by
  classical
  obtain ⟨col, hcol, hsm⟩ := LinkDiagram.exists_orientedColouring hD
  obtain ⟨i, hi, hB⟩ := exists_colouredState (univ.filter fun c => D.isPositive c = false)
    (col, fun _ => false) hcol.1 hsm
  have hm : monochrome i.key = ∅ := monochrome_eq_empty (by rw [hi]; exact hcol)
  have he : Nonempty ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) := by
    by_contra h
    rw [not_nonempty_iff, isEmpty_sum] at h
    obtain ⟨h₁, h₂⟩ := h
    have hfree : D.numFreeCircles = 0 := (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
    rw [UnorientedDiagram.numComponents, numClassesUnder, univ_eq_empty, image_empty, card_empty,
      hfree] at hK
    omega
  have hne : (⟨i, hm⟩ : D.SurvivingState) ≠ ⟨i.flip, i.monochrome_flip hm⟩ := by
    intro h
    obtain ⟨x⟩ := he
    obtain ⟨B, c⟩ := i
    have h' : c = fun C => !c C := by
      simpa [ColouredState.flip] using congrArg Subtype.val h
    exact Bool.not_ne_self _ (congrFun h' (D.circleOf B x)).symm
  refine ⟨⟨i, hm⟩, ⟨i.flip, i.monochrome_flip hm⟩, rfl, hB, hne, fun k => ?_, he⟩
  have hcard : Fintype.card D.SurvivingState = 2 := by
    rw [card_survivingState hcol, hK, pow_one]
  have h2 : ({⟨i, hm⟩, ⟨i.flip, i.monochrome_flip hm⟩} : Finset D.SurvivingState) = univ :=
    eq_univ_of_card _ (by rw [card_pair hne, hcard])
  simpa using (Finset.ext_iff.1 h2 k).2 (mem_univ k)

/-- The degrees of the generators of the Lee homology of a knot diagram. -/
theorem leeHomology_knot (hD : D.IsPlanar) (hK : D.numComponents = 1) :
    (∃ b : Module.Basis (Fin 2) ℚ (leeHomology D),
      HasFiltrationDegree D (b 0) (sMin D) ∧ HasFiltrationDegree D (b 1) (sMax D)) ∧
    sMax D = sMin D + 2 ∧ Odd (sMin D) := by
  classical
  obtain ⟨i, j, hij, hB, hne, hall, ⟨e⟩⟩ := exists_knot_states hD hK
  set q := (D.numPositive : ℤ) - D.numNegative - Fintype.card (D.Circle i.1.1) with hq
  obtain ⟨hii, hij', hij₂, hjj⟩ := residuePart_stateCycle hD i j hij hB
  set x := leeClass D (stateCycle hD i) with hx
  set y := leeClass D (stateCycle hD j) with hy
  have hres : ∀ (k : ℤ) (z w : LinearMap.ker (leeDifferential D)),
      residuePart D k z = w → residueClassMap hD k (leeClass D z) = leeClass D w := by
    intro k z w h
    obtain ⟨z', hz', hF⟩ := leeHomologyMap_leeClass _ (leeDifferential_residuePart hD k) z
    rw [residueClassMap, hF, show z' = w from Subtype.ext (hz'.trans h)]
  have hxE : residueClassMap hD q x = (1 / 2 : ℚ) • (x + y) :=
    (hres q _ ((1 / 2 : ℚ) • (stateCycle hD i + stateCycle hD j)) hii).trans (by simp [x, y])
  have hyE : residueClassMap hD q y = (1 / 2 : ℚ) • (x + y) :=
    (hres q _ ((1 / 2 : ℚ) • (stateCycle hD i + stateCycle hD j)) hij').trans (by simp [x, y])
  have hxO : residueClassMap hD (q + 2) x = (1 / 2 : ℚ) • (x - y) :=
    (hres _ _ ((1 / 2 : ℚ) • (stateCycle hD i - stateCycle hD j)) hij₂).trans (by simp [x, y])
  have hyO : residueClassMap hD (q + 2) y = (1 / 2 : ℚ) • (y - x) :=
    (hres _ _ ((1 / 2 : ℚ) • (stateCycle hD j - stateCycle hD i)) hjj).trans (by simp [x, y])
  set u := x + y with hu_def
  set w := x - y with hw_def
  have hu : residueClassMap hD q u = u := by rw [hu_def, map_add, hxE, hyE]; module
  have hu' : residueClassMap hD (q + 2) u = 0 := by rw [hu_def, map_add, hxO, hyO]; module
  have hw : residueClassMap hD q w = 0 := by rw [hw_def, map_sub, hxE, hyE]; module
  have hw' : residueClassMap hD (q + 2) w = w := by rw [hw_def, map_sub, hxO, hyO]; module
  -- `u` and `w` are non-zero and span
  have hinj := (planarSurvivorEquiv hD).injective
  have hu0 : u ≠ 0 := fun h => by
    have h' : Pi.single (M := fun _ : D.SurvivingState => ℚ) i 1 + Pi.single j 1 = 0 := by
      apply hinj
      rw [map_add, map_zero, planarSurvivorEquiv_single, planarSurvivorEquiv_single]
      exact h
    simpa [hne] using congrFun h' i
  have hw0 : w ≠ 0 := fun h => by
    have h' : Pi.single (M := fun _ : D.SurvivingState => ℚ) i 1 - Pi.single j 1 = 0 := by
      apply hinj
      rw [map_sub, map_zero, planarSurvivorEquiv_single, planarSurvivorEquiv_single]
      exact h
    simpa [hne] using congrFun h' i
  have hspan : ∀ a, ∃ α β : ℚ, a = α • u + β • w := by
    intro a
    obtain ⟨f, rfl⟩ := (planarSurvivorEquiv hD).surjective a
    refine ⟨(f i + f j) / 2, (f i - f j) / 2, ?_⟩
    have hf : f = f i • Pi.single i (1 : ℚ) + f j • Pi.single j 1 := by
      funext k
      rcases hall k with rfl | rfl <;> simp [hne, hne.symm]
    conv_lhs => rw [hf]
    rw [map_add, map_smul, map_smul, planarSurvivorEquiv_single, planarSurvivorEquiv_single]
    module
  -- multiplication by `x` exchanges them
  have hsign : markedSign e j.1 = -markedSign e i.1 := by
    rw [hij, markedSign_eq, markedSign_eq]
    show colourSign (!i.1.2 (D.circleOf i.1.1 e)) = _
    cases i.1.2 (D.circleOf i.1.1 e) <;> simp [colourSign]
  have hXu : markedClassMap hD e u = markedSign e i.1 • w := by
    rw [hu_def, hw_def, map_add, markedClassMap_stateCycle, markedClassMap_stateCycle, hsign]
    module
  have hXw : markedClassMap hD e w = markedSign e i.1 • u := by
    rw [hu_def, hw_def, map_sub, markedClassMap_stateCycle, markedClassMap_stateCycle, hsign]
    module
  have hsn : markedSign e i.1 ≠ 0 := colourSign_ne_zero _
  obtain ⟨s, hs⟩ := exists_hasFiltrationDegree hu0
  obtain ⟨t, ht⟩ := exists_hasFiltrationDegree hw0
  have hts : s + -2 ≤ t := by
    have := markedClassMap_mem hD e hs.1
    rwa [hXu, Submodule.smul_mem_iff _ hsn, ht.mem_iff] at this
  have hst : t + -2 ≤ s := by
    have := markedClassMap_mem hD e ht.1
    rwa [hXw, Submodule.smul_mem_iff _ hsn, hs.mem_iff] at this
  have hsmod := dvd_degree_of_residueClassMap_eq hD hs hu
  have htmod := dvd_degree_of_residueClassMap_eq hD ht hw'
  have hodd : Odd q := by
    have h := D.even_numSeifertCircles_add
    have hn : D.numPositive + D.numNegative = D.numCrossings := by
      rw [LinkDiagram.numPositive, LinkDiagram.numNegative]
      conv_rhs => rw [← Fintype.card_fin D.numCrossings, ← card_univ,
        ← card_filter_add_card_filter_not (s := univ) fun c => D.isPositive c = true]
      simp
    have hc : Fintype.card (D.Circle i.1.1) = D.numSeifertCircles := by
      rw [card_circle, hB]
      rfl
    rw [hK] at h
    rw [Int.odd_iff]
    rw [Nat.even_iff] at h
    omega
  have hfin : Module.finrank ℚ (leeHomology D) = 2 := by
    rw [finrank_leeHomology_of_isPlanar hD, hK, pow_one]
  -- a basis from a pair in the two residues
  have hbasis : ∀ {c c' : ℤ} {a a' : leeHomology D}, residueClassMap hD c a = a →
      residueClassMap hD c a' = 0 → a ≠ 0 → a' ≠ 0 →
      ∃ b : Module.Basis (Fin 2) ℚ (leeHomology D), b 0 = a ∧ b 1 = a' := by
    intro c c' a a' h1 h2 ha ha'
    have hli : LinearIndependent ℚ ![a, a'] := by
      rw [LinearIndependent.pair_iff]
      intro α β h
      have h' := congrArg (residueClassMap hD c) h
      rw [map_add, map_smul, map_smul, h1, h2, smul_zero, add_zero, map_zero] at h'
      have hα : α = 0 := (smul_eq_zero.1 h').resolve_right ha
      rw [hα, zero_smul, zero_add] at h
      exact ⟨hα, (smul_eq_zero.1 h).resolve_right ha'⟩
    exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin]), by simp, by simp⟩
  rw [Int.odd_iff] at hodd
  rcases lt_or_gt_of_ne (show s ≠ t by omega) with h | h
  · obtain ⟨h1, h2⟩ := sMin_sMax_of_residues hD hspan hu hu' hw hw' hs ht h
    obtain ⟨b, hb0, hb1⟩ := hbasis (c' := q) hu hw hu0 hw0
    rw [h1, h2]
    exact ⟨⟨b, hb0 ▸ hs, hb1 ▸ ht⟩, by omega, Int.odd_iff.2 (by omega)⟩
  · obtain ⟨h1, h2⟩ := sMin_sMax_of_residues hD (u := w) (w := u)
      (fun a => by obtain ⟨α, β, rfl⟩ := hspan a; exact ⟨β, α, add_comm _ _⟩)
      hw' hw hu' hu ht hs h
    obtain ⟨b, hb0, hb1⟩ := hbasis (c' := q) hw' hu' hw0 hu0
    rw [h1, h2]
    exact ⟨⟨b, hb0 ▸ ht, hb1 ▸ hs⟩, by omega, Int.odd_iff.2 (by omega)⟩

end LinkHomology

end Canon
