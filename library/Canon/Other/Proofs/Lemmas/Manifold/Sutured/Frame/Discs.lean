import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# The discs of a frame and their two sides

The part of a piece off the cores and the discs of a frame in it are compact. About each point of a
disc the piece reads, by the height, the core through the point if there is one, and `Im disc`, as a
product with convex factors. So the discs are locally connected, finitely many, and near each point
the piece less the discs has two sides, each of which holds an open sector off the cores and comes
arbitrarily near every point of the disc there.

## Main results

* `Canon.Sutured.Frame.exists_disc_box`
* `Canon.Sutured.Frame.finite_discs`
* `Canon.Sutured.Frame.isCompact_of_mem_discs`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} (F : Frame O P)

/-- Each core is continuous. -/
theorem continuous_core (i : Fin F.card) : Continuous (F.core i) :=
  (F.isStage i).isCompactSide.contMDiff.continuous

/-- The part of the piece off the cores is compact. -/
theorem isCompact_offCores : IsCompact (offCores P F.core) := by
  have h : offCores P F.core = P.side ∩ ⋂ i, {x | F.core i x ≤ 0} := by
    ext x
    simp [offCores, Piece.side]
  rw [h]
  exact P.isCompact_side.inter_right
    (isClosed_iInter fun i => isClosed_le (F.continuous_core i) continuous_const)

/-- The discs together are compact. -/
theorem isCompact_discSet : IsCompact (discSet P F.core F.disc) :=
  F.isCompact_offCores.inter_right (isClosed_singleton.preimage F.contMDiff.continuous)

/-- A disc is the component of the discs of each of its points. -/
theorem eq_of_mem_discs {D : Set N} (hD : D ∈ F.discs) {x : N} (hx : x ∈ D) :
    connectedComponentIn (discSet P F.core F.disc) x = D := by
  obtain ⟨y, -, rfl⟩ := hD
  exact (connectedComponentIn_eq hx).symm

/-- A disc lies among the discs. -/
theorem subset_discSet {D : Set N} (hD : D ∈ F.discs) : D ⊆ discSet P F.core F.disc := by
  obtain ⟨y, -, rfl⟩ := hD
  exact connectedComponentIn_subset _ _

/-- The discs are preconnected. -/
theorem isPreconnected_of_mem_discs {D : Set N} (hD : D ∈ F.discs) : IsPreconnected D := by
  obtain ⟨y, -, rfl⟩ := hD
  exact isPreconnected_connectedComponentIn

/-- The discs are compact. -/
theorem isCompact_of_mem_discs {D : Set N} (hD : D ∈ F.discs) : IsCompact D := by
  obtain ⟨y, hy, rfl⟩ := hD
  obtain ⟨e⟩ := F.isDisc y hy
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  exact isCompact_iff_compactSpace.2 e.symm.compactSpace

/-- A disc reaches one core at most. -/
theorem eq_of_core_eq_zero_of_mem_disc {D : Set N} (hD : D ∈ F.discs) {i j : Fin F.card} {y z : N}
    (hy : y ∈ D) (hi : F.core i y = 0) (hz : z ∈ D) (hj : F.core j z = 0) : j = i := by
  by_contra hne
  have hcl : ∀ k, IsClosed {w | F.core k w = 0} := fun k =>
    isClosed_eq (F.continuous_core k) continuous_const
  have hpre : IsPreconnected (D ∩ {w | ∃ k, F.core k w = 0}) :=
    F.eq_of_mem_discs hD hy ▸ F.isPreconnected_bottom y (F.subset_discSet hD hy)
  obtain ⟨w, -, hwi, hwu⟩ := isPreconnected_closed_iff.1 hpre _
    (⋃ k ∈ {k | k ≠ i}, {w | F.core k w = 0}) (hcl i)
    ((toFinite _).isClosed_biUnion fun k _ => hcl k)
    (fun w hw => by
      obtain ⟨-, k, hk⟩ := hw
      by_cases h : k = i
      · exact .inl (h ▸ hk)
      · exact .inr (mem_biUnion (show k ∈ {k | k ≠ i} from h) hk))
    ⟨y, ⟨hy, i, hi⟩, hi⟩ ⟨z, ⟨hz, j, hj⟩, mem_biUnion (show j ∈ {k | k ≠ i} from hne) hj⟩
  obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 hwu
  exact (F.disjoint hk).le_bot ⟨(show F.core k w = 0 from hwk).ge,
    (show F.core i w = 0 from hwi).ge⟩

/-- A disc meets the edge of each core in a connected set. -/
theorem isPreconnected_inter_coreZero {D : Set N} (hD : D ∈ F.discs) (i : Fin F.card) :
    IsPreconnected (D ∩ {y | F.core i y = 0}) := by
  rcases (D ∩ {y | F.core i y = 0}).eq_empty_or_nonempty with he | ⟨y, hy, hi⟩
  · exact he ▸ isPreconnected_empty
  rw [show D ∩ {y | F.core i y = 0} = D ∩ {y | ∃ j, F.core j y = 0} from
    Subset.antisymm (inter_subset_inter_right _ fun z hz => ⟨i, hz⟩) fun z ⟨hz, j, hj⟩ =>
      ⟨hz, show F.core i z = 0 from F.eq_of_core_eq_zero_of_mem_disc hD hy hi hz hj ▸ hj⟩]
  exact F.eq_of_mem_discs hD hy ▸ F.isPreconnected_bottom y (F.subset_discSet hD hy)

/-- The conditions that cut the part off the cores out of the manifold. -/
private def constraint (j : Option (Fin F.card)) (y : N) : ℝ :=
  j.elim (P.height y) fun i => -F.core i y

private theorem mem_offCores_iff {y : N} :
    y ∈ offCores P F.core ↔ ∀ j, 0 ≤ F.constraint j y := by
  simp [offCores, constraint, Option.forall]

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
private theorem contMDiff_constraint (j : Option (Fin F.card)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.constraint j) := by
  cases j with
  | none => exact P.isCompactSide.contMDiff
  | some i => exact (F.isStage i).isCompactSide.contMDiff.neg

omit [IsManifold (𝓡 3) ∞ N] in
private theorem surjective_of_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {H : N → V} {G : N → W} {x : N}
    (hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) H x) (L : V →L[ℝ] W) (hL : Surjective L)
    (hG : G = L ∘ H) (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) H x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, W) G x) := by
  rw [hG, (L.hasFDerivAt.hasMFDerivAt.comp x hH.hasMFDerivAt).mfderiv]
  exact hL.comp h

omit [IsManifold (𝓡 3) ∞ N] in
private theorem core_eq_of_eq_zero {z : N} {i j : Fin F.card} (hi : F.core i z = 0)
    (hj : F.core j z = 0) : i = j := by
  by_contra h
  exact (F.disjoint h).le_bot ⟨hi.ge, hj.ge⟩

omit [IsManifold (𝓡 3) ∞ N] in
private theorem surjective_active {z : N} (hz : z ∈ discSet P F.core F.disc) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ({j // F.constraint j z = 0} → ℝ))
      (fun y => ((F.disc y).im, fun j : {j // F.constraint j z = 0} => F.constraint j.1 y)) z) := by
  let J := {j // F.constraint j z = 0}
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hmd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : N → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ H → MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) H z :=
    fun hH => (hH z).mdifferentiableAt (by simp)
  by_cases hk : ∃ i, F.core i z = 0
  · obtain ⟨i, hi⟩ := hk
    have hj : ∀ j : J, j.1 = none ∨ j.1 = some i := by
      rintro ⟨_ | i', h⟩
      · exact .inl rfl
      · exact .inr (congrArg some (F.core_eq_of_eq_zero (neg_eq_zero.1 h) hi))
    have hsome : F.constraint (some i) z = 0 := by simp [constraint, hi]
    by_cases h0 : P.height z = 0
    · let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × (J → ℝ) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (ContinuousLinearMap.pi fun j => j.1.elim (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
            fun _ => -(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      refine surjective_of_comp (hmd (P.isCompactSide.contMDiff.prodMk_space
        ((F.isStage i).isCompactSide.contMDiff.prodMk_space ht))) L (fun w => ?_) ?_
        (F.transverse_mouth i z hz h0 hi)
      · refine ⟨(w.2 ⟨none, h0⟩, -w.2 ⟨some i, hsome⟩, w.1), Prod.ext rfl (funext fun j => ?_)⟩
        rcases hj j with h | h <;> obtain ⟨j, hj'⟩ := j <;> subst h <;> simp [L]
      · funext y
        refine Prod.ext rfl (funext fun j => ?_)
        rcases hj j with h | h <;> obtain ⟨j, hj'⟩ := j <;> subst h <;> rfl
    · have hj' : ∀ j : J, j.1 = some i := fun j =>
        (hj j).resolve_left fun h => h0 (by simpa [constraint, h] using j.2)
      let L : ℝ × ℝ →L[ℝ] ℝ × (J → ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.pi fun _ => -ContinuousLinearMap.fst ℝ ℝ ℝ)
      refine surjective_of_comp (hmd ((F.isStage i).isCompactSide.contMDiff.prodMk_space ht)) L
        (fun w => ?_) ?_ (F.transverse_core i z hz hi)
      · refine ⟨(-w.2 ⟨some i, hsome⟩, w.1), Prod.ext rfl (funext fun j => ?_)⟩
        obtain ⟨j, hjz⟩ := j
        obtain rfl := hj' ⟨j, hjz⟩
        simp [L]
      · funext y
        refine Prod.ext rfl (funext fun j => ?_)
        obtain ⟨j, hjz⟩ := j
        obtain rfl := hj' ⟨j, hjz⟩
        rfl
  · push Not at hk
    have hj : ∀ j : J, j.1 = none := by
      rintro ⟨_ | i', h⟩
      exacts [rfl, absurd (neg_eq_zero.1 h) (hk i')]
    by_cases h0 : P.height z = 0
    · let L : ℝ × ℝ →L[ℝ] ℝ × (J → ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ)
      refine surjective_of_comp (hmd (P.isCompactSide.contMDiff.prodMk_space ht)) L
        (fun w => ?_) ?_ (F.transverse_edge z hz h0)
      · refine ⟨(w.2 ⟨none, h0⟩, w.1), Prod.ext rfl (funext fun j => ?_)⟩
        obtain ⟨j, hjz⟩ := j
        obtain rfl := hj ⟨j, hjz⟩
        simp [L]
      · funext y
        refine Prod.ext rfl (funext fun j => ?_)
        obtain ⟨j, hjz⟩ := j
        obtain rfl := hj ⟨j, hjz⟩
        rfl
    · have : IsEmpty J := ⟨fun j => h0 (by simpa [constraint, hj j] using j.2)⟩
      let L : ℝ →L[ℝ] ℝ × (J → ℝ) := (ContinuousLinearMap.id ℝ ℝ).prod 0
      refine surjective_of_comp (hmd ht) L (fun w => ⟨w.1, Prod.ext rfl (Subsingleton.elim _ _)⟩)
        (funext fun y => Prod.ext rfl (Subsingleton.elim _ _)) fun t => ?_
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) z
      obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
        by_contra! h
        exact F.regular z hz (ContinuousLinearMap.ext h)
      let t' : ℝ := t
      exact ⟨(t' / D v) • v, show D _ = t' by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

/-- Near a point of a disc: the discs are connected, and the piece less the discs is two
preconnected sides, each with an open sector off the cores that comes near every point of the disc
there. -/
theorem exists_disc_box {z : N} (hz : z ∈ discSet P F.core F.disc) {U : Set N} (hU : U ∈ 𝓝 z) :
    ∃ W : Set N, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ IsPreconnected (W ∩ discSet P F.core F.disc) ∧
      ∀ s : ℝ, s ≠ 0 → ∃ A R : Set N, IsPreconnected A ∧ IsPreconnected R ∧
        R = W ∩ {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ 0 < s * (F.disc y).im} ∧ R ⊆ A ∧
        A = W ∩ P.side ∩
          {y | 0 < s * (F.disc y).im ∨ ((F.disc y).im = 0 ∧ ∃ i, 0 < F.core i y)} ∧
        (∀ y ∈ A, y ∉ discSet P F.core F.disc) ∧
        ∀ z' ∈ W ∩ discSet P F.core F.disc, z' ∈ closure R := by
  classical
  let J := {j // F.constraint j z = 0}
  let G : N → ℝ × (J → ℝ) := fun y => ((F.disc y).im, fun j => F.constraint j.1 y)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × (J → ℝ)) ∞ G :=
    (Complex.imCLM.contMDiff.comp F.contMDiff).prodMk_space
      (contMDiff_pi_space.2 fun j => F.contMDiff_constraint j.1)
  have hnn := F.mem_offCores_iff.1 hz.1
  have hnhd : U ∩ {y | 0 < (F.disc y).re} ∩
      (⋂ j ∈ {j | F.constraint j z ≠ 0}, {y | 0 < F.constraint j y}) ∈ 𝓝 z := by
    refine inter_mem (inter_mem hU ?_) ((biInter_mem (toFinite _)).2 fun j hj => ?_)
    · exact (isOpen_lt continuous_const (Complex.continuous_re.comp
        F.contMDiff.continuous)).mem_nhds
        (by simp [show F.disc z = 1 from hz.2])
    · exact (isOpen_lt continuous_const (F.contMDiff_constraint j).continuous).mem_nhds
        (lt_of_le_of_ne (hnn j) (Ne.symm hj))
  obtain ⟨W, hW, hzW, hWU, -, -, hbox⟩ := exists_submersion_box hG (F.surjective_active hz) hnhd
  have hre : ∀ y ∈ W, 0 < (F.disc y).re := fun y hy => (hWU hy).1.2
  have hpos : ∀ y ∈ W, ∀ j, F.constraint j z ≠ 0 → 0 < F.constraint j y := fun y hy j hj =>
    mem_iInter₂.1 (hWU hy).2 j hj
  -- how the discs and the part off the cores read in the box
  have hoff : ∀ y ∈ W, (y ∈ offCores P F.core ↔ ∀ j : J, 0 ≤ (G y).2 j) := fun y hy => by
    rw [F.mem_offCores_iff]
    refine ⟨fun h j => h j.1, fun h j => ?_⟩
    by_cases hj : F.constraint j z = 0
    exacts [h ⟨j, hj⟩, (hpos y hy j hj).le]
  have hdisc : ∀ y ∈ W, y ∈ discSet P F.core F.disc ↔
      ((G y).1 = 0 ∧ ∀ j : J, 0 ≤ (G y).2 j) := fun y hy => by
    refine ⟨fun h => ⟨by simp [G, show F.disc y = 1 from h.2], (hoff y hy).1 h.1⟩, fun h => ?_⟩
    have hoffy := (hoff y hy).2 h.2
    refine ⟨hoffy, ?_⟩
    have hn := F.norm_eq_one y hoffy
    have him : (F.disc y).im = 0 := h.1
    have h1 : (F.disc y).re * (F.disc y).re + (F.disc y).im * (F.disc y).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
    refine Complex.ext ?_ (by simpa using him)
    rw [Complex.one_re]
    nlinarith [hre y hy]
  refine ⟨W, hW, hzW, fun y hy => (hWU hy).1.1, ?_, fun s hs => ?_⟩
  · have hC : Convex ℝ {v : ℝ × (J → ℝ) | v.1 = 0 ∧ ∀ j, 0 ≤ v.2 j} :=
      ((convex_singleton (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ (J → ℝ))).inter
        ((convex_Ici (0 : J → ℝ)).linear_preimage (LinearMap.snd ℝ ℝ (J → ℝ)))
    convert (hbox _ hC).1 using 1
    ext y
    exact ⟨fun h => ⟨h.1, (hdisc y h.1).1 h.2⟩, fun h => ⟨h.1, (hdisc y h.1).2 h.2⟩⟩
  let A := W ∩ P.side ∩
    {y | 0 < s * (F.disc y).im ∨ ((F.disc y).im = 0 ∧ ∃ i, 0 < F.core i y)}
  let R := W ∩ {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ 0 < s * (F.disc y).im}
  let CA : Set (ℝ × (J → ℝ)) := {v | (∀ j : J, j.1 = none → 0 ≤ v.2 j) ∧
    (0 < s * v.1 ∨ (v.1 = 0 ∧ ∃ j : J, j.1 ≠ none ∧ v.2 j < 0))}
  let CR : Set (ℝ × (J → ℝ)) := {v | 0 < s * v.1 ∧ ∀ j, 0 < v.2 j}
  have hA : A = W ∩ G ⁻¹' CA := by
    ext y
    constructor
    · rintro ⟨⟨hy, hy0⟩, h⟩
      refine ⟨hy, fun j hj => ?_, h.imp id fun ⟨h1, i, hi⟩ => ⟨h1, ?_⟩⟩
      · obtain ⟨j, hjz⟩ := j
        obtain rfl : j = none := hj
        exact hy0
      · have hiz : F.constraint (some i) z = 0 := by
          by_contra hne
          exact hi.not_gt (neg_pos.1 (hpos y hy _ hne))
        exact ⟨⟨some i, hiz⟩, Option.some_ne_none i, neg_neg_of_pos hi⟩
    · rintro ⟨hy, hnone, h⟩
      refine ⟨⟨hy, ?_⟩, h.imp id fun ⟨h1, ⟨j, hjz⟩, hjn, hj⟩ => ⟨h1, ?_⟩⟩
      · by_cases hn : F.constraint none z = 0
        exacts [hnone ⟨none, hn⟩ rfl, (hpos y hy none hn).le]
      · cases j with
        | none => exact absurd rfl hjn
        | some i => exact ⟨i, neg_neg_iff_pos.1 hj⟩
  have hR : R = W ∩ G ⁻¹' CR := by
    ext y
    constructor
    · rintro ⟨hy, h0, hk, hs'⟩
      refine ⟨hy, hs', fun j => ?_⟩
      obtain ⟨_ | i, hjz⟩ := j
      exacts [h0, neg_pos.2 (hk i)]
    · rintro ⟨hy, hs', h⟩
      have hall : ∀ j, 0 < F.constraint j y := fun j => by
        by_cases hj : F.constraint j z = 0
        exacts [h ⟨j, hj⟩, hpos y hy j hj]
      exact ⟨hy, hall none, fun i => neg_pos.1 (hall (some i)), hs'⟩
  have hone : ∀ j j' : J, j.1 ≠ none → j'.1 ≠ none → j = j' := by
    rintro ⟨_ | i, hi⟩ ⟨_ | i', hi'⟩ h h'
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd rfl h'
    · simp [F.core_eq_of_eq_zero (neg_eq_zero.1 hi) (neg_eq_zero.1 hi')]
  have hCR : Convex ℝ CR := by
    rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ a b ha hb hab
    refine ⟨?_, fun j => convex_Ioi (0 : ℝ) (hv' j) (hw' j) ha hb hab⟩
    have := convex_Ioi (0 : ℝ) hv hw ha hb hab
    simp only [mem_Ioi, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at this ⊢
    linarith
  have hCA : Convex ℝ CA := by
    rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ a b ha hb hab
    refine ⟨fun j hj => convex_Ici (0 : ℝ) (hv j hj) (hw j hj) ha hb hab, ?_⟩
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hw'
    rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simpa using hv'
    rcases hv' with hv' | ⟨hv', j, hj, hjv⟩ <;> rcases hw' with hw' | ⟨hw', j', hj', hjw⟩
    · exact .inl (by nlinarith [mul_pos ha' hv', mul_pos hb' hw'])
    · exact .inl (by rw [hw']; nlinarith [mul_pos ha' hv'])
    · exact .inl (by rw [hv']; nlinarith [mul_pos hb' hw'])
    · refine .inr ⟨by rw [hv', hw']; ring, j, hj, ?_⟩
      rw [← hone j j' hj hj'] at hjw
      nlinarith [mul_neg_of_pos_of_neg ha' hjv, mul_neg_of_pos_of_neg hb' hjw]
  refine ⟨A, R, hA ▸ (hbox CA hCA).1, hR ▸ (hbox CR hCR).1, rfl, ?_, rfl, ?_, fun z' hz' => ?_⟩
  · exact fun y hy => ⟨⟨hy.1, hy.2.1.le⟩, .inl hy.2.2.2⟩
  · rintro y ⟨⟨hy, -⟩, h | ⟨-, i, hi⟩⟩ hD
    · simp [show F.disc y = 1 from hD.2] at h
    · exact (hD.1.2 i).not_gt hi
  · rw [hR]
    refine (hbox CR hCR).2 z' hz'.1 ?_
    obtain ⟨h1, h2⟩ := (hdisc z' hz'.1).1 hz'.2
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun r => ((r / s, fun _ => r) : ℝ × (J → ℝ)) + G z') ?_ ?_
    · have : Continuous fun r : ℝ => ((r / s, fun _ => r) : ℝ × (J → ℝ)) + G z' := by fun_prop
      have h0 := this.tendsto 0
      simp only [zero_div] at h0
      rw [show ((0 : ℝ), fun _ : J => (0 : ℝ)) = (0 : ℝ × (J → ℝ)) from rfl, zero_add] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      refine ⟨?_, fun j => ?_⟩
      · simp only [Prod.fst_add, h1, add_zero]
        rwa [mul_div_cancel₀ _ hs]
      · simp only [Prod.snd_add, Pi.add_apply]
        linarith [h2 j]

/-- The discs are finitely many. -/
theorem finite_discs : F.discs.Finite := by
  choose! W hW hzW _ hconn _ using fun z (hz : z ∈ discSet P F.core F.disc) =>
    F.exists_disc_box hz (U := univ) univ_mem
  obtain ⟨t, ht, hfin, hcov⟩ := F.isCompact_discSet.elim_finite_subcover_image
    (fun z hz => hW z hz) fun z hz => mem_biUnion hz (hzW z hz)
  refine (hfin.image fun z => connectedComponentIn (discSet P F.core F.disc) z).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy)
  exact ⟨z, hz, connectedComponentIn_eq ((hconn z (ht hz)).subset_connectedComponentIn
    ⟨hzW z (ht hz), ht hz⟩ inter_subset_right ⟨hyz, hy⟩)⟩

end Canon.Sutured.Frame

end
