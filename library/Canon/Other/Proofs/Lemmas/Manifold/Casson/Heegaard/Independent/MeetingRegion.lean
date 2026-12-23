import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Jacobian
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.NormalTube

/-!
# A region of unknowns whose zeros are the meetings of a family

Let a smooth family of pairs of maps meet, over the unit interval, in a compact set of an invariant
open set of pairs of irreducible tuples. Then an invariant open set of unknowns with compact closure
holds the vectors of all these meetings, and the equation of each time has no other zero in its
closure.

## Main results

* `Canon.CassonHeegaard.exists_meetingRegion`
-/

noncomputable section

open Matrix Set Quaternion Function Filter Topology
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

open CharacterVariety (nearOne nearOneRe nearOneMatrix coe_nearOne)

variable {g : ℕ}

/-- Tuples are determined continuously by their entries. -/
theorem isInducing_entries {ι : Type*} : IsInducing (entries (ι := ι)) := by
  have h : IsInducing fun (A : SUTwoGroup) (r c : Fin 2) =>
      (A : Matrix (Fin 2) (Fin 2) ℂ) r c := IsInducing.subtypeVal
  exact IsInducing.piMap (f := fun _ : ι => fun (A : SUTwoGroup) (r c : Fin 2) =>
    (A : Matrix (Fin 2) (Fin 2) ℂ) r c) fun _ => h

theorem conjugate_inv_conjugate {ι : Type*} (k : SUTwoGroup) (x : SUTwoTuple ι) :
    conjugate k⁻¹ (conjugate k x) = x := by
  funext i; simp [conjugate, mul_assoc]

/-- A family is continuous on irreducible tuples. -/
theorem IsEquivariantFamily.continuousOn
    {f : ℝ → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hf : IsEquivariantFamily f) :
    ContinuousOn (uncurry f) {q : ℝ × SUTwoTuple (Fin g) | IsIrreducibleTuple q.2} := by
  obtain ⟨F, hF, hFf⟩ := hf.smooth
  refine isInducing_entries.continuousOn_iff.2 ((hF.continuous.comp
    (continuous_fst.prodMk (isInducing_entries.continuous.comp continuous_snd))).continuousOn.congr
      fun q hq => (hFf q.1 q.2 hq).symm)

theorem systemAct_meetingVector (k : SUTwoGroup) (u v : SUTwoTuple (Fin g)) :
    systemAct g k *ᵥ meetingVector u v = meetingVector (conjugate k u) (conjugate k v) := by
  funext p
  rcases p with ⟨i, r⟩ | j | l
  · have e := congrArg (fun q => quatCoords q r) (member_systemAct k i (meetingVector u v))
    refine (Eq.trans ?_ e).trans ?_
    · show _ = quatCoords (quatCoords.symm _) r
      rw [LinearEquiv.apply_symm_apply]
    · rw [member_meetingVector]
      rcases i with i | i <;>
        simp [meetingVector, conjugate, toQuaternion_inv]
  · exact congrFun (scale_systemAct k (meetingVector u v)) j
  · refine (congrFun (multiplier_systemAct k (meetingVector u v)) l).trans ?_
    rw [multiplier_meetingVector, mulVec_zero]
    rfl

/-- A vector with unit quaternions, scalars one and multiplier zero is that of its directions. -/
theorem eq_meetingVector_directions {z : Unknown g → ℝ} (h1 : ∀ i, ‖member i z‖ = 1)
    (hs : ∀ j, scale z j = 1) (hm : multiplier z = 0) :
    z = meetingVector (directions z).1 (directions z).2 := by
  have hne : ∀ i, member i z ≠ 0 := fun i h => by simpa [h] using h1 i
  funext p
  rcases p with ⟨i, r⟩ | j | l
  · have e : toQuaternion (Sum.elim (directions z).1 (directions z).2 i) = member i z := by
      rcases i with i | i <;>
        simp only [directions, Sum.elim_inl, Sum.elim_inr] <;>
        rw [toQuaternion_ofQuaternion (hne _), unitize_of_norm_eq_one (h1 _)]
    show z _ = quatCoords (toQuaternion _) r
    rw [e]
    show _ = quatCoords (quatCoords.symm _) r
    rw [LinearEquiv.apply_symm_apply]
  · exact hs j
  · exact congrFun hm l

theorem toQuaternion_nearOne {n : Fin 3 → ℝ} (h : ∑ m, n m ^ 2 ≤ 1) :
    toQuaternion (nearOne n) = (nearOneRe n : ℍ[ℝ]) + imQuaternion n := by
  rw [toQuaternion_apply, coe_nearOne h]
  ext <;> simp [matrixQuaternion, nearOneMatrix, CharacterVariety.ofCoords]

/-- A zero with small normal is the product of the second value with the point above the opposite
normal. -/
theorem eq_mul_nearOne {A B : SUTwoGroup} {ρ : ℝ} {n : Fin 3 → ℝ} (hρ : 0 < ρ)
    (hn : ∑ m, n m ^ 2 < 1)
    (h : toQuaternion A - ρ • toQuaternion B + toQuaternion B * imQuaternion n = 0) :
    A = B * nearOne (-n) ∧ (n = 0 → ρ = 1) := by
  have hA : toQuaternion A = toQuaternion B * ((ρ : ℍ[ℝ]) + imQuaternion (-n)) := by
    rw [map_neg, mul_add, mul_coe_eq_smul, mul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq,
      ← sub_eq_zero, ← h]
    abel
  have hnorm : normSq ((ρ : ℍ[ℝ]) + imQuaternion (-n)) = 1 := by
    have := congrArg normSq hA
    rwa [map_mul, normSq_eq_norm_mul_self, norm_toQuaternion, normSq_eq_norm_mul_self,
      norm_toQuaternion, one_mul, one_mul, eq_comm] at this
  have hs : ρ ^ 2 + ∑ m, n m ^ 2 = 1 := by
    rw [← hnorm, normSq_def', Fin.sum_univ_three]
    simp
    ring
  have hre : nearOneRe (-n) = ρ := by
    rw [nearOneRe, show 1 - ∑ m, (-n) m ^ 2 = ρ ^ 2 by simp; linarith, Real.sqrt_sq hρ.le]
  refine ⟨toQuaternion_injective ?_, fun h0 => ?_⟩
  · rw [map_mul, toQuaternion_nearOne (by simpa using hn.le), hre, hA]
  · rw [← hre, h0, nearOneRe]
    simp

/-- Conjugation of pairs of tuples is continuous. -/
theorem continuous_conjugate_prod {ι : Type*} :
    Continuous fun q : SUTwoGroup × (SUTwoTuple ι × SUTwoTuple ι) =>
      (conjugate q.1 q.2.1, conjugate q.1 q.2.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · have h : Continuous fun q : SUTwoGroup × (SUTwoTuple ι × SUTwoTuple ι) => q.2.1 i :=
      (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    simp only [conjugate]
    fun_prop
  · have h : Continuous fun q : SUTwoGroup × (SUTwoTuple ι × SUTwoTuple ι) => q.2.2 i :=
      (continuous_apply i).comp (continuous_snd.comp continuous_snd)
    simp only [conjugate]
    fun_prop

/-- Conjugation of pairs of tuples by one element is continuous. -/
theorem continuous_conjugate_pair {ι : Type*} (k : SUTwoGroup) :
    Continuous fun q : SUTwoTuple ι × SUTwoTuple ι => (conjugate k q.1, conjugate k q.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · have h : Continuous fun q : SUTwoTuple ι × SUTwoTuple ι => q.1 i :=
      (continuous_apply i).comp continuous_fst
    simp only [conjugate]
    fun_prop
  · have h : Continuous fun q : SUTwoTuple ι × SUTwoTuple ι => q.2 i :=
      (continuous_apply i).comp continuous_snd
    simp only [conjugate]
    fun_prop

/-- Inside an open invariant set of pairs a compact set has a compact invariant neighbourhood. -/
theorem exists_invariant_compact_between {W K : Set (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))}
    (hW : IsOpen W) (hWc : ∀ p ∈ W, ∀ k, (conjugate k p.1, conjugate k p.2) ∈ W) (hK : IsCompact K)
    (hKW : K ⊆ W) :
    ∃ L, IsCompact L ∧ L ⊆ W ∧ K ⊆ interior L ∧
      ∀ k, ∀ p ∈ interior L, (conjugate k p.1, conjugate k p.2) ∈ interior L := by
  have := CharacterVariety.compactSpace_suTwo
  obtain ⟨L₀, hL₀, hKL, hLW⟩ := exists_compact_between hK hW hKW
  let conj₂ : SUTwoGroup × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) →
      SUTwoTuple (Fin g) × SUTwoTuple (Fin g) := fun q => (conjugate q.1 q.2.1, conjugate q.1 q.2.2)
  have hc : Continuous conj₂ := continuous_conjugate_prod
  have hmul : ∀ (a b : SUTwoGroup) (x : SUTwoTuple (Fin g)),
      conjugate a (conjugate b x) = conjugate (a * b) x := fun a b x => by
    funext i; simp [conjugate, mul_assoc]
  refine ⟨conj₂ '' (univ ×ˢ L₀), (isCompact_univ.prod hL₀).image hc,
    image_subset_iff.2 fun q hq => hWc _ (hLW hq.2) q.1,
    hKL.trans (interior_mono fun p hp =>
      ⟨(1, p), ⟨trivial, hp⟩, Prod.ext (funext fun i => by simp [conj₂, conjugate])
        (funext fun i => by simp [conj₂, conjugate])⟩), fun k p hp => ?_⟩
  have hk : Continuous fun q : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) =>
      (conjugate k⁻¹ q.1, conjugate k⁻¹ q.2) := continuous_conjugate_pair k⁻¹
  set L := conj₂ '' ((univ : Set SUTwoGroup) ×ˢ L₀) with hLdef
  have hsub : (fun q : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) =>
      (conjugate k⁻¹ q.1, conjugate k⁻¹ q.2)) ⁻¹' interior L ⊆ L := ?_
  · refine interior_maximal hsub (isOpen_interior.preimage hk) ?_
    rw [mem_preimage, conjugate_inv_conjugate, conjugate_inv_conjugate]
    exact hp
  intro q hq
  obtain ⟨⟨l, r⟩, hr, he⟩ := interior_subset hq
  refine ⟨(k * l, r), ⟨trivial, hr.2⟩, Prod.ext ?_ ?_⟩
  · show conjugate (k * l) r.1 = q.1
    rw [← hmul, show conjugate l r.1 = conjugate k⁻¹ q.1 from congrArg Prod.fst he, hmul,
      mul_inv_cancel]
    funext i; simp [conjugate]
  · show conjugate (k * l) r.2 = q.2
    rw [← hmul, show conjugate l r.2 = conjugate k⁻¹ q.2 from congrArg Prod.snd he, hmul,
      mul_inv_cancel]
    funext i; simp [conjugate]

/-- The parameters of an unknown: the norms of its quaternions, their directions, the scalars and
the multiplier. -/
abbrev UnknownData (g : ℕ) : Type :=
  (Fin g ⊕ Fin g → ℝ) × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) × (Fin g × Fin 2 → ℝ) ×
    (Fin 3 → ℝ)

/-- The unknown with given parameters. -/
def unknownOfData (a : UnknownData g) : Unknown g → ℝ :=
  Sum.elim (fun p => a.1 p.1 * quatCoords (toQuaternion (Sum.elim a.2.1.1 a.2.1.2 p.1)) p.2)
    (Sum.elim a.2.2.1 a.2.2.2)

theorem continuous_unknownOfData : Continuous (unknownOfData (g := g)) := by
  have hrow : ∀ r : Fin 4, Continuous fun A : SUTwoGroup => quatCoords (toQuaternion A) r := by
    intro r
    refine (continuous_apply r).comp ((LinearMap.continuous_of_finiteDimensional
      quatCoords.toLinearMap).comp ?_)
    show Continuous fun A : SUTwoGroup =>
      rowQuaternion ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    exact (LinearMap.continuous_of_finiteDimensional rowQuaternion).comp
      ((continuous_subtype_val.matrix_elem 0 0).prodMk (continuous_subtype_val.matrix_elem 0 1))
  refine continuous_pi fun p => ?_
  rcases p with ⟨i, r⟩ | j | l
  · show Continuous fun a : UnknownData g =>
      a.1 i * quatCoords (toQuaternion (Sum.elim a.2.1.1 a.2.1.2 i)) r
    refine ((continuous_apply i).comp continuous_fst).mul ((hrow r).comp ?_)
    rcases i with i | i
    · exact (continuous_apply i).comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
    · exact (continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
  · exact (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  · exact (continuous_apply l).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

theorem member_unknownOfData (a : UnknownData g) (i : Fin g ⊕ Fin g) :
    member i (unknownOfData a) = a.1 i • toQuaternion (Sum.elim a.2.1.1 a.2.1.2 i) := by
  rw [← quatCoords.symm_apply_apply (a.1 i • _), map_smul]
  rfl

theorem directions_unknownOfData {a : UnknownData g} (ha : ∀ i, 0 < a.1 i) :
    directions (unknownOfData a) = a.2.1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · refine toQuaternion_injective ?_
    simp only [directions, member_unknownOfData]
    rw [toQuaternion_ofQuaternion (smul_ne_zero (ha _).ne' (toQuaternion_ne_zero _)),
      unitize_smul (ha _), unitize_of_norm_eq_one (norm_toQuaternion _)]
    rfl

theorem unknownOfData_mem {a : UnknownData g} (ha : ∀ i, 0 < a.1 i)
    (h1 : IsIrreducibleTuple a.2.1.1) (h2 : IsIrreducibleTuple a.2.1.2) :
    unknownOfData a ∈ systemDomain g := by
  have hne : ∀ i, member i (unknownOfData a) ≠ 0 := fun i => by
    rw [member_unknownOfData]
    exact smul_ne_zero (ha i).ne' (toQuaternion_ne_zero _)
  rw [← directions_unknownOfData ha] at h1 h2
  obtain ⟨i, j, hij⟩ := (isIrreducibleTuple_iff _).1 h1
  obtain ⟨k, l, hkl⟩ := (isIrreducibleTuple_iff _).1 h2
  exact ⟨hne, ⟨i, j, fun e => hij ((commute_ofQuaternion_iff (hne _) (hne _)).2 e)⟩,
    ⟨k, l, fun e => hkl ((commute_ofQuaternion_iff (hne _) (hne _)).2 e)⟩⟩

/-- An unknown of the domain is given by its parameters. -/
theorem unknownOfData_self {z : Unknown g → ℝ} (hz : ∀ i, member i z ≠ 0) :
    unknownOfData (fun i => ‖member i z‖, directions z, scale z, multiplier z) = z := by
  funext p
  rcases p with ⟨i, r⟩ | j | l
  · have e : toQuaternion (Sum.elim (directions z).1 (directions z).2 i) =
        unitize (member i z) := by
      rcases i with i | i <;> exact toQuaternion_ofQuaternion (hz _)
    show ‖member i z‖ * quatCoords (toQuaternion _) r = _
    rw [e, unitize, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hz i)), one_mul]
    show quatCoords (quatCoords.symm _) r = _
    rw [LinearEquiv.apply_symm_apply]
  · rfl
  · rfl

/-- With a small multiplier and positive norms and scalars, the equation vanishes only at the
vectors of meetings. -/
theorem eq_meetingVector_of_meetingEquation_eq_zero
    {F H : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} {a : UnknownData g}
    (ha : ∀ i, 0 < a.1 i) (hs : ∀ j, 0 < a.2.2.1 j)
    (hF : relatorValue (F a.2.1.1) = 1) (hH : relatorValue (H a.2.1.2) = 1)
    (hsmall : ∀ j, ∑ m, (((relatorDifferential (H a.2.1.2))ᵀ *ᵥ a.2.2.2) (j, m)) ^ 2 < 1)
    (hzero : relatorValue (H a.2.1.2) = 1 → relatorValue (fun j => H a.2.1.2 j * nearOne fun m =>
      -((relatorDifferential (H a.2.1.2))ᵀ *ᵥ a.2.2.2) (j, m)) = 1 → a.2.2.2 = 0)
    (h0 : meetingEquation F H (unknownOfData a) = 0) :
    F a.2.1.1 = H a.2.1.2 ∧ unknownOfData a = meetingVector a.2.1.1 a.2.1.2 := by
  set y := H a.2.1.2 with hy
  have hE : ∀ j, toQuaternion (F a.2.1.1 j) - a.2.2.1 j • toQuaternion (y j) +
      toQuaternion (y j) * normalQuaternion y a.2.2.2 j = 0 := fun j => by
    refine quatCoords.injective ?_
    funext r
    have h1 := congrFun h0 (Sum.inl (j, r))
    simp only [meetingEquation, directions_unknownOfData ha, Sum.elim_inl, ← hy] at h1
    rw [map_zero]
    exact h1
  have hcase := fun j => eq_mul_nearOne (hs j) (hsmall j) (hE j)
  have hv0 : a.2.2.2 = 0 := hzero hH (by
    rw [← hF]
    exact congrArg relatorValue (funext fun j => (hcase j).1).symm)
  have hn0 : ∀ j, (fun m => ((relatorDifferential y)ᵀ *ᵥ a.2.2.2) (j, m)) = 0 := fun j => by
    funext m; simp [hv0]
  refine ⟨funext fun j => ?_, ?_⟩
  · rw [(hcase j).1, hn0 j, neg_zero, CharacterVariety.nearOne_zero, mul_one]
  · have hunit : ∀ i, ‖member i (unknownOfData a)‖ = 1 := fun i => by
      have := congrFun h0 (Sum.inr i)
      simp only [meetingEquation, Sum.elim_inr, Pi.zero_apply, sub_eq_zero,
        normSq_eq_norm_mul_self] at this
      nlinarith [norm_nonneg (member i (unknownOfData a))]
    rw [eq_meetingVector_directions hunit (fun j => (hcase j).2 (hn0 j)) hv0,
      directions_unknownOfData ha]

variable {f h : ℝ → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
  {W : Set (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))}

/-- An invariant open set with compact closure in the domain holds the vectors of the meetings, and
has no other zero in its closure. -/
theorem exists_meetingRegion (hf : IsEquivariantFamily f) (hh : IsEquivariantFamily h)
    (hW : IsOpen W) (hWc : ∀ p ∈ W, ∀ k, (conjugate k p.1, conjugate k p.2) ∈ W)
    (hWi : ∀ p ∈ W, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2)
    (hK : IsCompact {q : ℝ × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) |
      q.1 ∈ Icc 0 1 ∧ q.2 ∈ W ∧ f q.1 q.2.1 = h q.1 q.2.2}) :
    ∃ Ω : Set (Unknown g → ℝ), IsOpen Ω ∧ (∀ k, ∀ z ∈ Ω, systemAct g k *ᵥ z ∈ Ω) ∧
      IsCompact (closure Ω) ∧ closure Ω ⊆ systemDomain g ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closure Ω, meetingEquation (f t) (h t) z = 0 →
        z ∈ Ω ∧ ∃ p ∈ W, f t p.1 = h t p.2 ∧ z = meetingVector p.1 p.2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ W, f t p.1 = h t p.2 →
        meetingVector p.1 p.2 ∈ Ω ∧ meetingEquation (f t) (h t) (meetingVector p.1 p.2) = 0 := by
  obtain ⟨L, hL, hLW, hKL, hW₀⟩ := exists_invariant_compact_between hW hWc
    (hK.image continuous_snd) (image_subset_iff.2 fun q hq => hq.2.1)
  have hV : IsCompact ((fun q : ℝ × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) => h q.1 q.2.2) ''
      (Icc 0 1 ×ˢ L)) :=
    (isCompact_Icc.prod hL).image_of_continuousOn (hh.continuousOn.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun q hq => (hWi _ (hLW hq.2)).2)
  obtain ⟨δ, hδ, htube⟩ := exists_pos_forall_relatorValue_normal hV
    (by rintro _ ⟨q, hq, rfl⟩; exact (hh.mem _ _ (hWi _ (hLW hq.2)).2).2)
  set S : Set (Unknown g → ℝ) := {z | ∀ i, (1 : ℝ) / 2 < ‖member i z‖ ∧ ‖member i z‖ < 2} ∩
    {z | ∀ j, scale z j ∈ Ioo (1 / 2 : ℝ) 2} ∩ {z | multiplier z ⬝ᵥ multiplier z < δ ^ 2} with hS
  set Ω := S ∩ (systemDomain g ∩ directions ⁻¹' interior L)
  have hdot : Continuous fun z : Unknown g → ℝ => multiplier z ⬝ᵥ multiplier z :=
    have hmu : Continuous fun z : Unknown g → ℝ => multiplier z :=
      continuous_pi fun l => continuous_apply _
    hmu.dotProduct hmu
  have hSo : IsOpen S := by
    have hmemc : ∀ i : Fin g ⊕ Fin g, Continuous (member (g := g) i) := fun i =>
      LinearMap.continuous_of_finiteDimensional _
    simp only [hS, ofPred_forall]
    exact ((isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (hmemc i).norm).inter
        (isOpen_lt (hmemc i).norm continuous_const)).inter
      (isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply _))).inter
        (isOpen_lt hdot continuous_const)
  have hdir : ContinuousOn (directions (g := g)) (systemDomain g) :=
    (isInducing_entries.continuousOn_iff.2 contDiffOn_entries_directions.1.continuousOn).prodMk
      (isInducing_entries.continuousOn_iff.2 contDiffOn_entries_directions.2.continuousOn)
  let B : Set (UnknownData g) :=
    pi univ (fun _ => Icc (1 / 2 : ℝ) 2) ×ˢ L ×ˢ pi univ (fun _ => Icc (1 / 2 : ℝ) 2) ×ˢ
      Metric.closedBall 0 δ
  have hB : IsCompact B := (isCompact_univ_pi fun _ => isCompact_Icc).prod (hL.prod
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall 0 δ)))
  have hBpos : ∀ a ∈ B, (∀ i, 0 < a.1 i) ∧ ∀ j, 0 < a.2.2.1 j := fun a ha =>
    ⟨fun i => lt_of_lt_of_le (by norm_num) (ha.1 i trivial).1,
      fun j => lt_of_lt_of_le (by norm_num) (ha.2.2.1 j trivial).1⟩
  have hdotle : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v < δ ^ 2 → ‖v‖ ≤ δ := fun v hv => by
    refine (pi_norm_le_iff_of_nonneg hδ.le).2 fun m => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq (le_trans ?_ hv.le) hδ.le
    rw [sq]
    exact Finset.single_le_sum (f := fun m => v m * v m) (fun m _ => mul_self_nonneg _)
      (Finset.mem_univ m)
  have hclosed : closure Ω ⊆ unknownOfData '' B := by
    refine closure_minimal ?_ (hB.image continuous_unknownOfData).isClosed
    rintro z ⟨⟨⟨hn, hs⟩, hm⟩, hzD, hzW⟩
    exact ⟨(fun i => ‖member i z‖, directions z, scale z, multiplier z), ⟨fun i _ =>
       ⟨(hn i).1.le, (hn i).2.le⟩, interior_subset hzW,
      fun j _ => ⟨(hs j).1.le, (hs j).2.le⟩, mem_closedBall_zero_iff.2 (hdotle _ hm)⟩,
      unknownOfData_self hzD.1⟩
  have hmeet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ W, f t p.1 = h t p.2 →
      meetingVector p.1 p.2 ∈ Ω ∧ meetingEquation (f t) (h t) (meetingVector p.1 p.2) = 0 := by
    intro t ht p hp hm
    refine ⟨⟨⟨⟨fun i => ?_, fun j => ?_⟩, ?_⟩, meetingVector_mem (hWi p hp).1 (hWi p hp).2, ?_⟩, ?_⟩
    · rw [member_meetingVector, norm_toQuaternion]; norm_num
    · rw [mem_Ioo, scale_meetingVector]; norm_num
    · rw [mem_ofPred_eq, multiplier_meetingVector, zero_dotProduct]; positivity
    · rw [mem_preimage, directions_meetingVector]
      exact hKL ⟨(t, p), ⟨ht, hp, hm⟩, rfl⟩
    · rw [meetingEquation_meetingVector, hm]
      funext q
      rcases q with ⟨j, r⟩ | i <;> simp
  refine ⟨Ω, hSo.inter (hdir.isOpen_inter_preimage isOpen_systemDomain isOpen_interior),
    fun k z hz => ?_, (hB.image continuous_unknownOfData).of_isClosed_subset isClosed_closure
      hclosed, ?_, fun t ht z hz h0 => ?_, hmeet⟩
  · obtain ⟨⟨⟨hn, hs⟩, hm⟩, hzD, hzW⟩ := hz
    refine ⟨⟨⟨fun i => ?_, fun j => ?_⟩, ?_⟩, systemDomain_act k hzD, ?_⟩
    · rw [member_systemAct, norm_mul, norm_mul, _root_.norm_star, norm_toQuaternion, one_mul,
        mul_one]
      exact hn i
    · rw [scale_systemAct]; exact hs j
    · rw [mem_ofPred_eq, multiplier_systemAct, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
        adMatrix_transpose, ← adMatrix_mul, inv_mul_cancel, adMatrix_one, one_mulVec]
      exact hm
    · rw [mem_preimage, directions_systemAct k hzD.1]
      exact hW₀ k _ hzW
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := hclosed hz
    exact unknownOfData_mem (hBpos a ha).1 (hWi _ (hLW ha.2.1)).1 (hWi _ (hLW ha.2.1)).2
  · obtain ⟨a, ha, rfl⟩ := hclosed hz
    have hp := hLW ha.2.1
    obtain ⟨hsmall, hzero⟩ := htube _ ⟨(t, a.2.1), ⟨ht, ha.2.1⟩, rfl⟩ a.2.2.2
      (mem_closedBall_zero_iff.1 ha.2.2.2)
    obtain ⟨hfh, he⟩ := eq_meetingVector_of_meetingEquation_eq_zero (hBpos a ha).1 (hBpos a ha).2
      (hf.mem t _ (hWi _ hp).1).1 (hh.mem t _ (hWi _ hp).2).1 hsmall hzero h0
    exact ⟨he ▸ (hmeet t ht _ hp hfh).1, a.2.1, hp, hfh, he⟩

end Canon.CassonHeegaard

end
