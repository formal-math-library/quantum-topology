import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs

/-!
# The regions of a frame

The regions are the components of the open set of points of the piece strictly off the edge, the
cores and the discs. At a point off the discs on the boundary of this set it lies on one side: small
boxes meet it in preconnected sets that come near every point of the boundary there.

## Main definitions

* `Canon.Sutured.Frame.regionSet`

## Main results

* `Canon.Sutured.Frame.isOpen_regionSet`
* `Canon.Sutured.Frame.exists_regionSet_box`
* `Canon.Sutured.Frame.mem_closure_regionSet`
* `Canon.Sutured.Frame.finite_regions`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} (F : Frame O P)

/-- The points of the piece strictly off the edge, the cores and the discs. -/
def regionSet : Set N :=
  {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y ≠ 1}

/-- The regions are the components of the region set. -/
theorem regions_eq : F.regions = connectedComponentIn F.regionSet '' F.regionSet := rfl

/-- The region set is open. -/
theorem isOpen_regionSet : IsOpen F.regionSet := by
  have h : F.regionSet = {y | 0 < P.height y} ∩
      ((⋂ i, {y | F.core i y < 0}) ∩ F.disc ⁻¹' {1}ᶜ) := by
    ext y
    simp [regionSet]
  rw [h]
  exact (isOpen_lt continuous_const P.continuous_height).inter
    ((isOpen_iInter_of_finite fun i => isOpen_lt (F.continuous_core i) continuous_const).inter
      (isOpen_compl_singleton.preimage F.contMDiff.continuous))

/-- The region set lies off the cores in the piece and off the discs. -/
theorem regionSet_subset : F.regionSet ⊆ offCores P F.core \ discSet P F.core F.disc :=
  fun _ hy => ⟨⟨hy.1.le, fun i => (hy.2.1 i).le⟩, fun h => hy.2.2 h.2⟩

private theorem surjective_of_ne_zero {f : N → ℝ} {z : N}
    (h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f z ≠ 0) : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f z) := by
  intro t
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f z
  obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
    by_contra! h'
    exact h (ContinuousLinearMap.ext h')
  let t' : ℝ := t
  exact ⟨(t' / D v) • v, show D _ = t' by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- Near a point off the discs the region set meets small boxes in preconnected sets that come near
each point off the cores there. -/
theorem exists_regionSet_box {z : N} (hz : z ∈ offCores P F.core)
    (hzD : z ∉ discSet P F.core F.disc) {U : Set N} (hU : U ∈ 𝓝 z) :
    ∃ W : Set N, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ IsPreconnected (W ∩ F.regionSet) ∧
      ∀ z' ∈ W ∩ offCores P F.core, z' ∈ closure (W ∩ F.regionSet) := by
  classical
  have hne : F.disc z ≠ 1 := fun h => hzD ⟨hz, h⟩
  let fn : Option (Fin F.card) → N → ℝ := fun j y => j.elim (P.height y) fun i => -F.core i y
  have hfn : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fn j) := by
    rintro (_ | i)
    exacts [P.isCompactSide.contMDiff, (F.isStage i).isCompactSide.contMDiff.neg]
  let J := {j // fn j z = 0}
  let G : N → J → ℝ := fun y j => fn j.1 y
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, J → ℝ) ∞ G := contMDiff_pi_space.2 fun j => hfn j.1
  have hmd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : N → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ H → MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) H z :=
    fun hH => (hH z).mdifferentiableAt (by simp)
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, J → ℝ) G z) := by
    have hcomp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : N → V}
        (_ : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ H) (L : V →L[ℝ] (J → ℝ)), Surjective L → G = L ∘ H →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) H z) →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, J → ℝ) G z) := by
      intro V _ _ H hH L hL hGL h
      rw [hGL, (L.hasFDerivAt.hasMFDerivAt.comp z (hmd hH).hasMFDerivAt).mfderiv]
      exact hL.comp h
    by_cases hk : ∃ i, F.core i z = 0
    · obtain ⟨i, hi⟩ := hk
      have hj : ∀ j : J, j.1 = none ∨ j.1 = some i := by
        rintro ⟨_ | i', h⟩
        · exact .inl rfl
        · refine .inr (congrArg some ?_)
          by_contra hne'
          exact (F.disjoint hne').le_bot ⟨(neg_eq_zero.1 h).ge, hi.ge⟩
      have hsome : fn (some i) z = 0 := by simp [fn, hi]
      by_cases h0 : P.height z = 0
      · let L : ℝ × ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun j =>
          j.1.elim (ContinuousLinearMap.fst ℝ ℝ ℝ) fun _ => -ContinuousLinearMap.snd ℝ ℝ ℝ
        refine hcomp (P.isCompactSide.contMDiff.prodMk_space
          (F.isStage i).isCompactSide.contMDiff) L
          (fun w => ⟨(w ⟨none, h0⟩, -w ⟨some i, hsome⟩), funext fun j => ?_⟩) ?_
          (F.core_transverse i z h0 hi)
        · rcases hj j with h | h <;> obtain ⟨j, hj'⟩ := j <;> subst h <;> simp [L]
        · funext y j
          rcases hj j with h | h <;> obtain ⟨j, hj'⟩ := j <;> subst h <;> rfl
      · have hj' : ∀ j : J, j.1 = some i := fun j =>
          (hj j).resolve_left fun h => h0 (by simpa [fn, h] using j.2)
        let L : ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun _ => -ContinuousLinearMap.id ℝ ℝ
        refine hcomp (F.isStage i).isCompactSide.contMDiff L
          (fun w => ⟨-w ⟨some i, hsome⟩, funext fun j => ?_⟩) ?_
          (surjective_of_ne_zero ((F.isStage i).isCompactSide.regular z hi))
        · obtain ⟨j, hjz⟩ := j
          obtain rfl := hj' ⟨j, hjz⟩
          simp [L]
        · funext y j
          obtain ⟨j, hjz⟩ := j
          obtain rfl := hj' ⟨j, hjz⟩
          rfl
    · push Not at hk
      have hj : ∀ j : J, j.1 = none := by
        rintro ⟨_ | i', h⟩
        exacts [rfl, absurd (neg_eq_zero.1 h) (hk i')]
      by_cases h0 : P.height z = 0
      · let L : ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
        refine hcomp P.isCompactSide.contMDiff L
          (fun w => ⟨w ⟨none, h0⟩, funext fun j => ?_⟩) ?_
          (surjective_of_ne_zero (P.isCompactSide.regular z h0))
        · obtain ⟨j, hjz⟩ := j
          obtain rfl := hj ⟨j, hjz⟩
          simp [L]
        · funext y j
          obtain ⟨j, hjz⟩ := j
          obtain rfl := hj ⟨j, hjz⟩
          rfl
      · have : IsEmpty J := ⟨fun j => h0 (by simpa [fn, hj j] using j.2)⟩
        exact fun w => ⟨0, funext fun j => (IsEmpty.false (α := J) j).elim⟩
  have hnn : ∀ j, 0 ≤ fn j z := by
    rintro (_ | i)
    exacts [hz.1, neg_nonneg.2 (hz.2 i)]
  have hnhd : U ∩ F.disc ⁻¹' {1}ᶜ ∩ (⋂ j ∈ {j | fn j z ≠ 0}, {y | 0 < fn j y}) ∈ 𝓝 z := by
    refine inter_mem (inter_mem hU ?_) ((biInter_mem (toFinite _)).2 fun j hj => ?_)
    · exact (isOpen_compl_singleton.preimage F.contMDiff.continuous).mem_nhds hne
    · exact (isOpen_lt continuous_const (hfn j).continuous).mem_nhds
        (lt_of_le_of_ne (hnn j) (Ne.symm hj))
  obtain ⟨W, hW, hzW, hWU, -, -, hbox⟩ := exists_submersion_box hG hsurj hnhd
  have hR : W ∩ F.regionSet = W ∩ G ⁻¹' (univ.pi fun _ => Ioi 0) := by
    ext y
    refine ⟨fun ⟨hy, h0, hk, _⟩ => ⟨hy, fun j _ => ?_⟩, fun ⟨hy, h⟩ => ⟨hy, ?_⟩⟩
    · obtain ⟨_ | i, hjz⟩ := j
      exacts [h0, neg_pos.2 (hk i)]
    · have hall : ∀ j, 0 < fn j y := fun j => by
        by_cases hj : fn j z = 0
        exacts [h ⟨j, hj⟩ (mem_univ _), mem_iInter₂.1 (hWU hy).2 j hj]
      exact ⟨hall none, fun i => neg_pos.1 (hall (some i)), (hWU hy).1.2⟩
  have hC := hbox _ (convex_pi (𝕜 := ℝ) (s := univ) (t := fun _ : J => Ioi (0 : ℝ))
    fun _ _ => convex_Ioi 0)
  refine ⟨W, hW, hzW, fun y hy => (hWU hy).1.1, hR ▸ hC.1, fun z' hz' => ?_⟩
  rw [hR]
  refine hC.2 z' hz'.1 ?_
  rw [closure_pi_set]
  intro j _
  simp only [closure_Ioi, mem_Ici]
  obtain ⟨_ | i, hjz⟩ := j
  exacts [hz'.2.1, neg_nonneg.2 (hz'.2.2 i)]

/-- Each point off the cores is in the closure of the region set. -/
theorem mem_closure_regionSet {z : N} (hz : z ∈ offCores P F.core) :
    z ∈ closure F.regionSet := by
  by_cases hzD : z ∈ discSet P F.core F.disc
  · obtain ⟨W, -, hzW, -, -, hside⟩ := F.exists_disc_box hzD (U := univ) univ_mem
    obtain ⟨A, R, -, -, hR, -, -, -, hcl⟩ := hside 1 one_ne_zero
    refine closure_mono ?_ (hcl z ⟨hzW, hzD⟩)
    rw [hR]
    rintro y ⟨-, h0, hk, ht⟩
    exact ⟨h0, hk, fun h => by simp [h] at ht⟩
  · obtain ⟨W, -, hzW, -, -, hcl⟩ := F.exists_regionSet_box hz hzD (U := univ) univ_mem
    exact closure_mono inter_subset_right (hcl z ⟨hzW, hz⟩)

/-- A frame has finitely many regions. -/
theorem finite_regions : F.regions.Finite := by
  rw [regions_eq]
  set R₀ := F.regionSet
  have hone : ∀ S : Set N, IsPreconnected S → S ⊆ R₀ →
      (connectedComponentIn R₀ '' S).Subsingleton := by
    rintro S hS hSR _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact connectedComponentIn_eq (hS.subset_connectedComponentIn ha hSR hb)
  have hloc : ∀ z ∈ offCores P F.core, ∃ W : Set N, IsOpen W ∧ z ∈ W ∧
      (connectedComponentIn R₀ '' (W ∩ R₀)).Finite := by
    intro z hz
    by_cases hzD : z ∈ discSet P F.core F.disc
    · have hre : {y : N | 0 < (F.disc y).re} ∈ 𝓝 z :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)).mem_nhds
          (show 0 < (F.disc z).re by simp [show F.disc z = 1 from hzD.2])
      obtain ⟨W, hW, hzW, hWU, -, hside⟩ := F.exists_disc_box hzD hre
      obtain ⟨-, Rp, -, hRp, hRpe, -⟩ := hside 1 one_ne_zero
      obtain ⟨-, Rm, -, hRm, hRme, -⟩ := hside (-1) (by norm_num)
      have hsub : ∀ (s : ℝ) (R : Set N), R = W ∩ {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧
          0 < s * (F.disc y).im} → R ⊆ R₀ := by
        rintro s R rfl y ⟨-, h0, hk, ht⟩
        exact ⟨h0, hk, fun h => by simp [h] at ht⟩
      refine ⟨W, hW, hzW, (((hone _ hRp (hsub 1 _ hRpe)).finite.union
        (hone _ hRm (hsub _ _ hRme)).finite)).subset ?_⟩
      rintro _ ⟨y, ⟨hyW, hy⟩, rfl⟩
      rcases lt_trichotomy (F.disc y).im 0 with h | h | h
      · exact .inr ⟨y, hRme ▸ ⟨hyW, hy.1, hy.2.1, by linarith⟩, rfl⟩
      · refine absurd ?_ hy.2.2
        have hoff := (F.regionSet_subset hy).1
        have h1 : (F.disc y).re * (F.disc y).re + (F.disc y).im * (F.disc y).im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, F.norm_eq_one y hoff, one_pow]
        refine Complex.ext ?_ (by simpa using h)
        rw [h] at h1
        rw [Complex.one_re]
        nlinarith [show 0 < (F.disc y).re from hWU hyW]
      · exact .inl ⟨y, hRpe ▸ ⟨hyW, hy.1, hy.2.1, by linarith⟩, rfl⟩
    · obtain ⟨W, hW, hzW, -, hWR, -⟩ := F.exists_regionSet_box hz hzD (U := univ) univ_mem
      exact ⟨W, hW, hzW, (hone _ hWR inter_subset_right).finite⟩
  choose! W hWo hzW hWfin using hloc
  obtain ⟨t, htsub, htfin, hcov⟩ := F.isCompact_offCores.elim_finite_subcover_image hWo
    (fun z hz => mem_biUnion hz (hzW z hz))
  refine (htfin.biUnion fun z hz => hWfin z (htsub hz)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov (F.regionSet_subset hy).1)
  exact mem_biUnion hz ⟨y, ⟨hyz, hy⟩, rfl⟩

end Canon.Sutured.Frame

end
