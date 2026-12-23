/-
Systems of loops cut by closed cells into arcs, and homotopies between them.
-/
import Canon.Lemmas.Jordan.Arc
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Connected

/-!
# Systems of loops cut by closed cells

A system of disjoint simple loops which lies in finitely many closed cells, and meets the common
part of two cells in finitely many marked points, is cut into arcs when every component of its
part in a cell contains exactly two marked points.  Let two such systems be given, the cells of
the first lying in those of the second, and paths which carry the marked points of the first to
those of the second, inside the cells and compatibly with the pairings.  Then the systems are
homotopic: in each cell the arcs are moved straight onto one another, corrected linearly along
the arcs so that the ends follow the paths.

## Main results

* `Skein.isArc_connectedComponentIn`: the pieces of a system of loops in a closed cell are arcs.
* `Skein.exists_homotopy_arc`: two arcs of a closed cell are homotopic along given paths of
  their ends.
* `Skein.exists_homotopy_of_cells`: the homotopy between two systems cut into arcs.
-/

open Set Metric Topology Filter

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [T2Space F]

section Loops

variable {n : ℕ} {γ : Fin n → ℝ → F}

/-- A preconnected subset of a system of disjoint loops lies in one of them. -/
theorem exists_subset_range_of_isPreconnected (hγ : ∀ i, Continuous (γ i))
    (hγp : ∀ i, Function.Periodic (γ i) 1)
    (hγi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k) {T : Set F}
    (hT : IsPreconnected T) {x : F} (hx : x ∈ T) (hsub : T ⊆ ⋃ i, range (γ i)) :
    ∃ i, T ⊆ range (γ i) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨i, fun y hy => ?_⟩
  by_contra hyi
  have hcl : ∀ j, IsClosed (range (γ j)) := fun j =>
    ((hγp j).compact_of_continuous one_ne_zero (hγ j)).isClosed
  have hcov : T ⊆ range (γ i) ∪ ⋃ j : {j // j ≠ i}, range (γ j) := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hz)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  obtain ⟨z, -, ⟨s, hs⟩, hz⟩ := isPreconnected_closed_iff.1 hT _ _ (hcl i)
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hcl j) hcov ⟨x, hx, hi⟩
    ⟨y, hy, (hcov hy).resolve_left hyi⟩
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hz
  exact j.2 (hγi _ _ t s (ht.trans hs.symm)).1

/-- **The pieces of loops in a closed cell are arcs.**  A component of the part of a system of
disjoint loops in a closed set `K`, which contains only the two of the marked points `a`, `b`,
off which `K` is a neighbourhood in the system, and which does not contain a whole loop, is an
arc from `a` to `b`. -/
theorem isArc_connectedComponentIn (hγ : ∀ i, Continuous (γ i))
    (hγp : ∀ i, Function.Periodic (γ i) 1)
    (hγi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k) {C K P : Set F}
    (hC : C = ⋃ i, range (γ i)) (hK : IsClosed K)
    (hP : ∀ x ∈ C ∩ K, x ∉ P → K ∈ 𝓝[C] x) {x a b : F} (hne : a ≠ b)
    (hcomp : connectedComponentIn (C ∩ K) x ∩ P = {a, b}) {T : Set F} (hT : IsPreconnected T)
    (haT : a ∈ T) (hTC : T ⊆ C) (hTK : ¬ T ⊆ K) :
    Jordan.IsArc (connectedComponentIn (C ∩ K) x) a b := by
  set J := connectedComponentIn (C ∩ K) x
  have haJ : a ∈ J := (hcomp.symm ▸ mem_insert a {b} : a ∈ J ∩ P).1
  have hbJ : b ∈ J := (hcomp.symm ▸ mem_insert_of_mem a rfl : b ∈ J ∩ P).1
  have hJsub : J ⊆ C ∩ K := connectedComponentIn_subset _ _
  have hxK : x ∈ C ∩ K := connectedComponentIn_nonempty_iff.1 ⟨a, haJ⟩
  have hJpre : IsPreconnected J := isPreconnected_connectedComponentIn
  obtain ⟨i, hi⟩ := exists_subset_range_of_isPreconnected hγ hγp hγi hJpre haJ
    (hC ▸ hJsub.trans inter_subset_left)
  obtain ⟨i', hi'⟩ := exists_subset_range_of_isPreconnected hγ hγp hγi hT haT (hC ▸ hTC)
  obtain rfl : i' = i := by
    obtain ⟨s, hs⟩ := hi haJ
    obtain ⟨t, ht⟩ := hi' haT
    exact (hγi _ _ t s (ht.trans hs.symm)).1
  obtain ⟨y, hyT, hyK⟩ := not_subset.1 hTK
  obtain ⟨t₀, ht₀⟩ := hi' hyT
  have ht₀J : γ i' t₀ ∉ J := fun h => hyK (ht₀ ▸ (hJsub h).2)
  -- the loop cut open at a point outside `K`
  have hinj : ∀ δ > 0, InjOn (γ i') (Icc (t₀ + δ) (t₀ + 1)) := by
    intro δ hδ s hs t ht hst
    obtain ⟨-, k, hk⟩ := hγi _ _ s t hst
    have h1 : (-1 : ℝ) < k := by linarith [hs.2, ht.1]
    have h2 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    have : k = 0 := by omega
    simp [this] at hk
    exact hk.symm
  set S := Icc t₀ (t₀ + 1) ∩ γ i' ⁻¹' J
  have hJcl : IsClosed J := by
    have hCc : IsClosed C := hC ▸ isClosed_iUnion_of_finite fun j =>
      ((hγp j).compact_of_continuous one_ne_zero (hγ j)).isClosed
    refine isClosed_of_closure_subset ?_
    exact hJpre.closure.subset_connectedComponentIn (subset_closure
      (mem_connectedComponentIn hxK)) (closure_minimal hJsub (hCc.inter hK))
  have hScl : IsCompact S := isCompact_Icc.inter_right (hJcl.preimage (hγ i'))
  have hlift : ∀ z ∈ J, ∃ t ∈ S, γ i' t = z := by
    intro z hz
    obtain ⟨t, ht⟩ := hi hz
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos t t₀
    have hval : γ i' (t + k • (1 : ℝ)) = z := by
      rw [← ht, zsmul_eq_mul, mul_one]
      simpa using ((hγp i').int_mul k) t
    exact ⟨_, ⟨Ico_subset_Icc_self hk, show γ i' _ ∈ J from hval ▸ hz⟩, hval⟩
  have hne' : S.Nonempty := (hlift a haJ).elim fun t ht => ⟨t, ht.1⟩
  obtain ⟨m, hm, hmle⟩ := hScl.exists_isLeast hne'
  obtain ⟨M, hM, hMle⟩ := hScl.exists_isGreatest hne'
  have hm0 : t₀ < m := lt_of_le_of_ne hm.1.1 fun he => ht₀J (he ▸ hm.2)
  have hM1 : M < t₀ + 1 := lt_of_le_of_ne hM.1.2 fun he => ht₀J (by
    rw [← hγp i' t₀, ← he]
    exact hM.2)
  have hSsub : S ⊆ Icc m M := fun t ht => ⟨hmle ht, hMle ht⟩
  have hSpre : IsPreconnected S := by
    have hinj' : InjOn (γ i') (Icc m M) := (hinj (m - t₀) (by linarith)).mono
      (Icc_subset_Icc (by linarith) hM1.le)
    have himg : γ i' '' S = J := Subset.antisymm (image_subset_iff.2 fun t ht => ht.2)
      fun z hz => (hlift z hz).elim fun t ht => ⟨t, ht⟩
    have hχ := Jordan.continuousOn_invFunOn isCompact_Icc (hγ i').continuousOn hinj'
    rw [← himg] at hJpre
    have := hJpre.image _ (hχ.mono (image_mono hSsub))
    rwa [(hinj'.leftInvOn_invFunOn).image_image' hSsub] at this
  have hSeq : S = Icc m M := hSsub.antisymm (hSpre.Icc_subset hm hM)
  -- the component does not end off the marked points
  have hend : ∀ t ∈ S, γ i' t ∉ P → ∀ᶠ s in 𝓝 t, γ i' s ∈ J := by
    intro t ht htP
    have h1 : ∀ᶠ s in 𝓝 t, γ i' s ∈ K := by
      have h2 : Tendsto (γ i') (𝓝 t) (𝓝[C] γ i' t) :=
        tendsto_nhdsWithin_iff.2 ⟨(hγ i').continuousAt,
          Eventually.of_forall fun s => hC.symm ▸ mem_iUnion.2 ⟨i', mem_range_self s⟩⟩
      exact h2.eventually (hP _ (hJsub ht.2) htP)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun s hs => ?_⟩
    have hsub : γ i' '' ball t ε ⊆ C ∩ K := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hC.symm ▸ mem_iUnion.2 ⟨i', mem_range_self u⟩, hball u hu⟩
    have hpre : IsPreconnected (γ i' '' ball t ε) :=
      (convex_ball t ε).isPreconnected.image _ (hγ i').continuousOn
    rw [show J = connectedComponentIn (C ∩ K) (γ i' t) from connectedComponentIn_eq ht.2]
    exact hpre.subset_connectedComponentIn (mem_image_of_mem _ (mem_ball_self hε)) hsub
      (mem_image_of_mem _ hs)
  have hmP : γ i' m ∈ P := by
    by_contra h
    obtain ⟨s, hs, hsm, hs0⟩ := ((hend m hm h).filter_mono (nhdsWithin_le_nhds (s := Iio m))
      |>.and (eventually_nhdsWithin_of_forall fun s (hs : s < m) => hs)
      |>.and ((lt_mem_nhds hm0).filter_mono nhdsWithin_le_nhds)).exists |>.imp fun s h =>
      (⟨h.1.1, h.1.2, h.2⟩ : γ i' s ∈ J ∧ s < m ∧ t₀ < s)
    exact not_le.2 hsm (hmle ⟨⟨hs0.le, by linarith [hm.1.2]⟩, hs⟩)
  have hMP : γ i' M ∈ P := by
    by_contra h
    obtain ⟨s, hs, hsm, hs0⟩ := ((hend M hM h).filter_mono (nhdsWithin_le_nhds (s := Ioi M))
      |>.and (eventually_nhdsWithin_of_forall fun s (hs : M < s) => hs)
      |>.and ((gt_mem_nhds hM1).filter_mono nhdsWithin_le_nhds)).exists |>.imp fun s h =>
      (⟨h.1.1, h.1.2, h.2⟩ : γ i' s ∈ J ∧ M < s ∧ s < t₀ + 1)
    exact not_le.2 hsm (hMle ⟨⟨by linarith [hM.1.1], hs0.le⟩, hs⟩)
  have hJimg : γ i' '' Icc m M = J := hSeq ▸ Subset.antisymm
    (image_subset_iff.2 fun t ht => ht.2) fun z hz => (hlift z hz).elim fun t ht => ⟨t, ht⟩
  have hmM : m < M := by
    refine lt_of_le_of_ne (hmle hM) fun he => hne ?_
    rw [← hJimg, ← he, Icc_self, image_singleton, mem_singleton_iff] at haJ hbJ
    rw [haJ, hbJ]
  have harc := Jordan.IsArc.of_Icc hmM (hγ i').continuousOn
    ((hinj (m - t₀) (by linarith)).mono (Icc_subset_Icc (by linarith) hM1.le))
  rw [hJimg] at harc
  have hm' : γ i' m ∈ ({a, b} : Set F) := hcomp ▸ ⟨hm.2, hmP⟩
  have hM' : γ i' M ∈ ({a, b} : Set F) := hcomp ▸ ⟨hM.2, hMP⟩
  rcases hm' with h1 | h1 <;> rcases hM' with h2 | h2
  · exact absurd (h1.trans h2.symm) harc.ne
  · rwa [← h1, ← show γ i' M = b from h2]
  · rw [← show γ i' m = b from h1, ← h2]
    exact harc.symm
  · exact absurd ((show γ i' m = b from h1).trans (show γ i' M = b from h2).symm) harc.ne

end Loops

/-- The radial retraction of the plane onto the closed unit disc. -/
theorem exists_retraction_closedBall : ∃ r : ℂ → ℂ, Continuous r ∧
    (∀ z, r z ∈ closedBall (0 : ℂ) 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, r z = z := by
  refine ⟨fun z => (max 1 ‖z‖)⁻¹ • z, ?_, fun z => ?_, fun z hz => ?_⟩
  · exact ((continuous_const.max continuous_norm).inv₀ fun z =>
      (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)),
      inv_mul_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)), mul_one]
    exact le_max_right _ _
  · rw [mem_closedBall_zero_iff] at hz
    simp [max_eq_left hz]

/-- An arc of a closed cell is homotopic in it to another one, by a homotopy which moves the ends
along given paths of the cell and ends with a bijection of the first arc onto the second. -/
theorem exists_homotopy_arc {φ : ℂ → F} (hφ : ContinuousOn φ (closedBall 0 1))
    (hinj : InjOn φ (closedBall 0 1)) {J J' : Set F} {pa pb : ℝ → F}
    (hJ : Jordan.IsArc J (pa 0) (pb 0)) (hJ' : Jordan.IsArc J' (pa 1) (pb 1))
    (hs : J ⊆ φ '' closedBall 0 1) (hs' : J' ⊆ φ '' closedBall 0 1)
    (hpa : ContinuousOn pa (Icc 0 1)) (hpb : ContinuousOn pb (Icc 0 1))
    (hma : MapsTo pa (Icc 0 1) (φ '' closedBall 0 1))
    (hmb : MapsTo pb (Icc 0 1) (φ '' closedBall 0 1)) :
    ∃ H : ℝ × F → F, ContinuousOn H (Icc 0 1 ×ˢ J) ∧ (∀ x ∈ J, H (0, x) = x) ∧
      InjOn (fun x => H (1, x)) J ∧ (fun x => H (1, x)) '' J = J' ∧
      (∀ u ∈ Icc (0 : ℝ) 1, H (u, pa 0) = pa u) ∧ ∀ u ∈ Icc (0 : ℝ) 1, H (u, pb 0) = pb u := by
  obtain ⟨g, hg, hgi, rfl, hga, hgb⟩ := hJ
  obtain ⟨g', hg', hgi', rfl, hga', hgb'⟩ := hJ'
  obtain ⟨r, hr, hrm, hrid⟩ := exists_retraction_closedBall
  set χ := Function.invFunOn φ (closedBall (0 : ℂ) 1)
  set σ := Function.invFunOn g (Icc (0 : ℝ) 1)
  have hσc : ContinuousOn σ (g '' Icc 0 1) := Jordan.continuousOn_invFunOn isCompact_Icc hg hgi
  have hσm : MapsTo σ (g '' Icc 0 1) (Icc 0 1) := fun x hx => Function.invFunOn_mem hx
  have hσg : ∀ t ∈ Icc (0 : ℝ) 1, σ (g t) = t := fun t ht => hgi.leftInvOn_invFunOn ht
  have hχc := Jordan.continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hφ hinj
  have hχm : ∀ y ∈ φ '' closedBall 0 1, χ y ∈ closedBall (0 : ℂ) 1 := fun y hy =>
    Function.invFunOn_mem hy
  have hχφ : ∀ y ∈ φ '' closedBall 0 1, φ (χ y) = y := fun y hy => Function.invFunOn_eq hy
  -- the deviation of a path from the straight one
  let d : (ℝ → F) → ℝ → ℂ := fun p u => χ (p u) - ((1 - u) • χ (p 0) + u • χ (p 1))
  let H : ℝ × F → F := fun p => φ (r ((1 - p.1) • χ p.2 + p.1 • χ (g' (σ p.2)) +
    ((1 - σ p.2) • d pa p.1 + σ p.2 • d pb p.1)))
  have hd0 : ∀ p, d p 0 = 0 := fun p => by simp [d]
  have hd1 : ∀ p, d p 1 = 0 := fun p => by simp [d]
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, H (1, g t) = g' t := fun t ht => by
    simp only [H, hd1, smul_zero, add_zero, sub_self, zero_smul, zero_add, one_smul, hσg t ht,
      hrid _ (hχm _ (hs' (mem_image_of_mem g' ht)))]
    exact hχφ _ (hs' (mem_image_of_mem g' ht))
  refine ⟨H, hφ.comp ?_ fun p _ => hrm _, fun x hx => ?_, ?_, ?_, fun u hu => ?_, fun u hu => ?_⟩
  · refine hr.comp_continuousOn ?_
    set S : Set (ℝ × F) := Icc (0 : ℝ) 1 ×ˢ (g '' Icc 0 1)
    have hsnd : MapsTo (Prod.snd : ℝ × F → F) S (g '' Icc 0 1) := fun p hp => hp.2
    have hfst : MapsTo (Prod.fst : ℝ × F → ℝ) S (Icc 0 1) := fun p hp => hp.1
    have hσ2 : ContinuousOn (fun p : ℝ × F => σ p.2) S := hσc.comp continuousOn_snd hsnd
    have hd : ∀ p : ℝ → F, ContinuousOn p (Icc 0 1) → MapsTo p (Icc 0 1) (φ '' closedBall 0 1) →
        ContinuousOn (fun q : ℝ × F => d p q.1) S := fun p hp hpm =>
      ((hχc.comp hp hpm).comp continuousOn_fst hfst).sub
        (((continuousOn_const.sub continuousOn_fst).smul continuousOn_const).add
          (continuousOn_fst.smul continuousOn_const))
    exact (((continuousOn_const.sub continuousOn_fst).smul
      ((hχc.mono hs).comp continuousOn_snd hsnd)).add
      (continuousOn_fst.smul ((hχc.mono hs').comp (hg'.comp hσ2 fun p hp => hσm (hsnd hp))
        fun p hp => mem_image_of_mem g' (hσm (hsnd hp))))).add
      (((continuousOn_const.sub hσ2).smul (hd pa hpa hma)).add (hσ2.smul (hd pb hpb hmb)))
  · simp only [H, hd0, smul_zero, add_zero, sub_zero, one_smul, zero_smul,
      hrid _ (hχm x (hs hx))]
    exact hχφ x (hs hx)
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ he
    simp only [h1 t ht, h1 t' ht'] at he
    rw [hgi' ht ht' he]
  · rw [image_image]
    exact image_congr h1
  · have hσ0 : σ (pa 0) = 0 := hga ▸ hσg 0 (left_mem_Icc.2 zero_le_one)
    simp only [H, hσ0, hga', sub_zero, one_smul, zero_smul,
      add_zero, d, add_sub_cancel, hrid _ (hχm _ (hma hu))]
    exact hχφ _ (hma hu)
  · have hσ1 : σ (pb 0) = 1 := hgb ▸ hσg 1 (right_mem_Icc.2 zero_le_one)
    simp only [H, hσ1, hgb', sub_self, one_smul, zero_smul,
      zero_add, d, add_sub_cancel, hrid _ (hχm _ (hmb hu))]
    exact hχφ _ (hmb hu)

omit [T2Space F] in
/-- Homotopies of finitely many arcs which move their ends along paths depending on the end
alone, the arcs meeting only in ends, form a homotopy of their union. -/
theorem exists_homotopy_of_arcs {ι : Type*} [Finite ι] {J J' : ι → Set F} {a b : ι → F}
    {H : ι → ℝ × F → F} {π : F → ℝ → F} (hJ : ∀ i, IsClosed (J i))
    (hH : ∀ i, ContinuousOn (H i) (Icc 0 1 ×ˢ J i)) (hH0 : ∀ i, ∀ x ∈ J i, H i (0, x) = x)
    (hH1 : ∀ i, InjOn (fun x => H i (1, x)) (J i))
    (hHJ : ∀ i, (fun x => H i (1, x)) '' J i = J' i)
    (hHa : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, H i (u, a i) = π (a i) u)
    (hHb : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, H i (u, b i) = π (b i) u)
    (hπ : InjOn (fun x => π x 1) (⋃ i, {a i, b i}))
    (hab : ∀ i, a i ∈ J i ∧ b i ∈ J i)
    (hmeet : ∀ i j, i ≠ j → J i ∩ J j ⊆ {a i, b i})
    (hmeet' : ∀ i j, i ≠ j → J' i ∩ J' j ⊆ {π (a i) 1, π (b i) 1}) :
    ∃ φ : ℝ × F → F, ContinuousOn φ (Icc 0 1 ×ˢ ⋃ i, J i) ∧
      (∀ x ∈ ⋃ i, J i, φ (0, x) = x) ∧ InjOn (fun x => φ (1, x)) (⋃ i, J i) ∧
      (fun x => φ (1, x)) '' (⋃ i, J i) = ⋃ i, J' i := by
  classical
  let φ : ℝ × F → F := fun p => if h : ∃ i, p.2 ∈ J i then H h.choose p else p.2
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hend : ∀ i, ∀ x ∈ ({a i, b i} : Set F), ∀ u ∈ Icc (0 : ℝ) 1, H i (u, x) = π x u := by
    rintro i x (rfl | rfl) u hu
    · exact hHa i u hu
    · exact hHb i u hu
  have hφ : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ J i, φ p = H i p := by
    rintro i ⟨u, x⟩ ⟨hu, hx⟩
    have h : ∃ i, x ∈ J i := ⟨i, hx⟩
    simp only [φ, dif_pos h]
    by_cases hij : h.choose = i
    · rw [hij]
    · rw [hend _ x (hmeet _ _ hij ⟨h.choose_spec, hx⟩) u hu,
        hend _ x (hmeet _ _ (Ne.symm hij) ⟨hx, h.choose_spec⟩) u hu]
  refine ⟨φ, ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [prod_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => isClosed_Icc.prod (hJ i)) fun i => (hH i).congr (hφ i)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hφ i _ ⟨left_mem_Icc.2 zero_le_one, hi⟩]
    exact hH0 i x hi
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    simp only [hφ i (1, x) ⟨h01, hi⟩, hφ j (1, y) ⟨h01, hj⟩] at he
    rcases eq_or_ne i j with rfl | hij
    · exact hH1 i hi hj he
    · have hz : ∀ {k l : ι}, k ≠ l → ∀ {w w' : F}, w ∈ J k → w' ∈ J l →
          H k (1, w) = H l (1, w') → w ∈ ({a k, b k} : Set F) := by
        intro k l hkl w w' hw hw' heq
        have h1 : H k (1, w) ∈ J' k := hHJ k ▸ mem_image_of_mem (fun x => H k (1, x)) hw
        have h2 : H k (1, w) ∈ J' l := heq ▸ (hHJ l ▸ mem_image_of_mem (fun x => H l (1, x)) hw')
        rcases hmeet' k l hkl ⟨h1, h2⟩ with h | h
        · exact Or.inl (hH1 k hw (hab k).1 (h.trans (hHa k 1 h01).symm))
        · exact Or.inr (hH1 k hw (hab k).2
            ((show H k (1, w) = π (b k) 1 from h).trans (hHb k 1 h01).symm))
      have hxe := hz hij hi hj he
      have hye := hz hij.symm hj hi he.symm
      rw [hend i x hxe 1 h01, hend j y hye 1 h01] at he
      exact hπ (mem_iUnion.2 ⟨i, hxe⟩) (mem_iUnion.2 ⟨j, hye⟩) he
  · rw [image_iUnion]
    exact iUnion_congr fun i =>
      (image_congr fun x hx => hφ i (1, x) ⟨h01, hx⟩).trans (hHJ i)

/-- A piece of a system of loops, cut by closed cells, in the cell `k`, is an arc between its
two marked points. -/
theorem isArc_component_of_cells {κ : Type*} [Finite κ] {n : ℕ} {γ : Fin n → ℝ → F}
    (hγ : ∀ i, Continuous (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (hγi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k) {C : Set F}
    (hC : C = ⋃ i, range (γ i)) {K P : κ → Set F} (hK : ∀ k, IsClosed (K k))
    (hPfin : ∀ k, (P k).Finite) (hcov : C ⊆ ⋃ k, K k) (hsub : ∀ k, P k ⊆ C ∩ K k)
    (hoff : ∀ k l, k ≠ l → C ∩ K k ∩ K l ⊆ P k) (htwo : ∀ k, ∀ p ∈ P k, ∃ l, l ≠ k ∧ p ∈ P l)
    (hpair : ∀ k, ∀ x ∈ C ∩ K k, ∃ a b, a ≠ b ∧
      connectedComponentIn (C ∩ K k) x ∩ P k = {a, b})
    {k : κ} {x : F} {a b : F} (hne : a ≠ b)
    (hcomp : connectedComponentIn (C ∩ K k) x ∩ P k = {a, b}) :
    Jordan.IsArc (connectedComponentIn (C ∩ K k) x) a b := by
  have ha : a ∈ connectedComponentIn (C ∩ K k) x ∧ a ∈ P k :=
    (hcomp.symm ▸ mem_insert a {b} : a ∈ connectedComponentIn (C ∩ K k) x ∩ P k)
  obtain ⟨l, hlk, hal⟩ := htwo k a ha.2
  refine isArc_connectedComponentIn hγ hγp hγi hC (hK k) (fun y hy hyP => ?_) hne hcomp
    (T := connectedComponentIn (C ∩ K l) a) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn (hsub l hal))
    ((connectedComponentIn_subset _ _).trans inter_subset_left) fun hTK => ?_
  · have hopen : IsOpen (⋃ l : {l // l ≠ k}, K l)ᶜ :=
      (isClosed_iUnion_of_finite fun l : {l // l ≠ k} => hK l).isOpen_compl
    have hy' : y ∈ (⋃ l : {l // l ≠ k}, K l)ᶜ := fun h => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact hyP (hoff k l l.2.symm ⟨hy, hl⟩)
    refine mem_of_superset (inter_mem_nhdsWithin C (hopen.mem_nhds hy')) ?_
    rintro z ⟨hzC, hz⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov hzC)
    by_contra hzk
    exact hz (mem_iUnion.2 ⟨⟨l, fun he => hzk (he ▸ hl)⟩, hl⟩)
  · obtain ⟨c, d, hcd, hT⟩ := hpair l a (hsub l hal)
    set T := connectedComponentIn (C ∩ K l) a
    have hfin : T ⊆ P l := fun z hz =>
      hoff l k hlk ⟨(connectedComponentIn_subset _ _ hz), hTK hz⟩
    have hsing : T.Subsingleton := not_nontrivial_iff.1 fun h =>
      (isPreconnected_connectedComponentIn.infinite_of_nontrivial h) ((hPfin l).subset hfin)
    exact hcd (hsing (hT.symm ▸ mem_insert c {d} : c ∈ T ∩ P l).1
      (hT.symm ▸ mem_insert_of_mem c rfl : d ∈ T ∩ P l).1)

/-- **Two systems of loops cut into arcs with corresponding pairings are homotopic.**  The
cells `K₀ k` of the first lie in the cells `K k` of the second, and the paths `π p` carry its
marked points to those of the second, pair to pair. -/
theorem exists_homotopy_of_cells {κ : Type*} [Finite κ] {n n' : ℕ} {γ : Fin n → ℝ → F}
    {γ' : Fin n' → ℝ → F}
    (hγ : ∀ i, Continuous (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (hγi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hγ' : ∀ i, Continuous (γ' i)) (hγp' : ∀ i, Function.Periodic (γ' i) 1)
    (hγi' : ∀ i j s t, γ' i s = γ' j t → i = j ∧ ∃ k : ℤ, t = s + k) {C C' : Set F}
    (hC : C = ⋃ i, range (γ i)) (hC' : C' = ⋃ i, range (γ' i)) {K₀ K P P' : κ → Set F}
    {φ : κ → ℂ → F} (hφ : ∀ k, ContinuousOn (φ k) (closedBall 0 1))
    (hinj : ∀ k, InjOn (φ k) (closedBall 0 1)) (himg : ∀ k, φ k '' closedBall 0 1 = K k)
    (hK₀ : ∀ k, IsClosed (K₀ k)) (hK₀K : ∀ k, K₀ k ⊆ K k) {π : F → ℝ → F}
    (hπ : ∀ k, ∀ p ∈ P k, ContinuousOn (π p) (Icc 0 1) ∧ MapsTo (π p) (Icc 0 1) (K k) ∧
      π p 0 = p)
    (hπP : ∀ k, (fun p => π p 1) '' P k = P' k) (hπi : InjOn (fun p => π p 1) (⋃ k, P k))
    (hPfin : ∀ k, (P k).Finite) (htwo : ∀ k, ∀ p ∈ P k, ∃ l, l ≠ k ∧ p ∈ P l)
    (hcov : C ⊆ ⋃ k, K₀ k) (hcov' : C' ⊆ ⋃ k, K k)
    (hsub : ∀ k, P k ⊆ C ∩ K₀ k) (hsub' : ∀ k, P' k ⊆ C' ∩ K k)
    (hoff : ∀ k l, k ≠ l → C ∩ K₀ k ∩ K₀ l ⊆ P k)
    (hoff' : ∀ k l, k ≠ l → C' ∩ K k ∩ K l ⊆ P' k)
    (hpair : ∀ k, ∀ x ∈ C ∩ K₀ k, ∃ a b, a ≠ b ∧
      connectedComponentIn (C ∩ K₀ k) x ∩ P k = {a, b})
    (hpair' : ∀ k, ∀ x ∈ C' ∩ K k, ∃ a b, a ≠ b ∧
      connectedComponentIn (C' ∩ K k) x ∩ P' k = {a, b})
    (hsame : ∀ k, ∀ p ∈ P k, (fun p => π p 1) '' (connectedComponentIn (C ∩ K₀ k) p ∩ P k) =
      connectedComponentIn (C' ∩ K k) (π p 1) ∩ P' k) :
    ∃ φ : ℝ × F → F, ContinuousOn φ (Icc 0 1 ×ˢ C) ∧ (∀ x ∈ C, φ (0, x) = x) ∧
      InjOn (fun x => φ (1, x)) C ∧ (fun x => φ (1, x)) '' C = C' := by
  have hK : ∀ k, IsClosed (K k) := fun k =>
    himg k ▸ ((isCompact_closedBall _ _).image_of_continuousOn (hφ k)).isClosed
  have hP'fin : ∀ k, (P' k).Finite := fun k => hπP k ▸ (hPfin k).image _
  have htwo' : ∀ k, ∀ p ∈ P' k, ∃ l, l ≠ k ∧ p ∈ P' l := by
    intro k p hp
    obtain ⟨q, hq, rfl⟩ : p ∈ (fun p => π p 1) '' P k := (hπP k).symm ▸ hp
    obtain ⟨l, hl, hql⟩ := htwo k q hq
    exact ⟨l, hl, hπP l ▸ mem_image_of_mem (fun p => π p 1) hql⟩
  -- the arcs, indexed by their pairs of marked points
  let pr : κ → F → Set F := fun k p => connectedComponentIn (C ∩ K₀ k) p ∩ P k
  let ι := Σ k, ↥(pr k '' P k)
  have : ∀ k, Finite ↥(pr k '' P k) := fun k => ((hPfin k).image _).to_subtype
  let p : ι → F := fun i => i.2.2.choose
  have hp : ∀ i : ι, p i ∈ P i.1 ∧ pr i.1 (p i) = i.2.1 := fun i => i.2.2.choose_spec
  choose a b hab hpab using fun i : ι => hpair i.1 (p i) (hsub i.1 (hp i).1)
  have habP : ∀ i, a i ∈ P i.1 ∧ b i ∈ P i.1 := fun i =>
    ⟨((hpab i).symm ▸ mem_insert (a i) {b i} :
      a i ∈ connectedComponentIn (C ∩ K₀ i.1) (p i) ∩ P i.1).2,
    ((hpab i).symm ▸ mem_insert_of_mem (a i) rfl :
      b i ∈ connectedComponentIn (C ∩ K₀ i.1) (p i) ∩ P i.1).2⟩
  let J : ι → Set F := fun i => connectedComponentIn (C ∩ K₀ i.1) (p i)
  let J' : ι → Set F := fun i => connectedComponentIn (C' ∩ K i.1) (π (p i) 1)
  have hJ : ∀ i, Jordan.IsArc (J i) (a i) (b i) := fun i =>
    isArc_component_of_cells hγ hγp hγi hC hK₀ hPfin hcov hsub hoff htwo hpair
      (hab i) (hpab i)
  have hpab' : ∀ i, J' i ∩ P' i.1 = {π (a i) 1, π (b i) 1} := fun i => by
    rw [← hsame i.1 _ (hp i).1, hpab i, image_pair]
  have hab' : ∀ i, π (a i) 1 ≠ π (b i) 1 := fun i h =>
    hab i (hπi (mem_iUnion.2 ⟨i.1, (habP i).1⟩) (mem_iUnion.2 ⟨i.1, (habP i).2⟩) h)
  have hJ' : ∀ i, Jordan.IsArc (J' i) (π (a i) 1) (π (b i) 1) := fun i =>
    isArc_component_of_cells hγ' hγp' hγi' hC' hK hP'fin hcov' hsub' hoff' htwo' hpair'
      (hab' i) (hpab' i)
  choose H hH hH0 hH1 hHJ hHa hHb using fun i : ι => exists_homotopy_arc (hφ i.1) (hinj i.1)
    (pa := π (a i)) (pb := π (b i)) (J := J i) (J' := J' i)
    (by rw [(hπ _ _ (habP i).1).2.2, (hπ _ _ (habP i).2).2.2]; exact hJ i) (hJ' i)
    (by rw [himg]
        exact (connectedComponentIn_subset _ _).trans (inter_subset_right.trans (hK₀K _)))
    (by rw [himg]; exact (connectedComponentIn_subset _ _).trans inter_subset_right)
    (hπ _ _ (habP i).1).1 (hπ _ _ (habP i).2).1
    (by rw [himg]; exact (hπ _ _ (habP i).1).2.1) (by rw [himg]; exact (hπ _ _ (habP i).2).2.1)
  have hext : ∀ i j : ι, i.1 = j.1 → (i.2 : Set F) = j.2 → i = j := by
    rintro ⟨k, s, hs⟩ ⟨l, t, ht⟩ (rfl : k = l) (rfl : s = t)
    rfl
  have hmeet : ∀ i j, i ≠ j → J i ∩ J j ⊆ {a i, b i} := by
    rintro i j hij z ⟨hzi, hzj⟩
    rw [← hpab i]
    by_cases hk : i.1 = j.1
    · refine absurd (hext i j hk ?_) hij
      rw [← (hp i).2, ← (hp j).2]
      simp only [pr, connectedComponentIn_eq hzi]
      rw [hk, ← connectedComponentIn_eq hzj]
    · exact ⟨hzi, hoff i.1 j.1 hk
        ⟨connectedComponentIn_subset _ _ hzi, (connectedComponentIn_subset _ _ hzj).2⟩⟩
  have hmeet' : ∀ i j, i ≠ j → J' i ∩ J' j ⊆ {π (a i) 1, π (b i) 1} := by
    rintro i j hij z ⟨hzi, hzj⟩
    rw [← hpab' i]
    by_cases hk : i.1 = j.1
    · refine absurd (hext i j hk ?_) hij
      rw [← (hp i).2, ← (hp j).2]
      have hi : pr i.1 (p i) ⊆ ⋃ k, P k := inter_subset_right.trans (subset_iUnion P i.1)
      have hj : pr j.1 (p j) ⊆ ⋃ k, P k := inter_subset_right.trans (subset_iUnion P j.1)
      refine (hπi.image_eq_image_iff hi hj).1 ?_
      simp only [pr]
      rw [hsame _ _ (hp i).1, hsame _ _ (hp j).1, connectedComponentIn_eq hzi, hk,
        ← connectedComponentIn_eq hzj]
    · exact ⟨hzi, hoff' i.1 j.1 hk
        ⟨connectedComponentIn_subset _ _ hzi, (connectedComponentIn_subset _ _ hzj).2⟩⟩
  have hπab : InjOn (fun x => π x 1) (⋃ i, {a i, b i}) := hπi.mono (iUnion_subset fun i => by
    rintro x (rfl | rfl)
    · exact mem_iUnion.2 ⟨i.1, (habP i).1⟩
    · exact mem_iUnion.2 ⟨i.1, (habP i).2⟩)
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦJ⟩ := exists_homotopy_of_arcs (fun i => (hJ i).isCompact.isClosed)
    hH hH0 hH1 hHJ (a := a) (b := b) (π := π)
    (fun i u hu => by rw [← hHa i u hu, (hπ _ _ (habP i).1).2.2])
    (fun i u hu => by rw [← hHb i u hu, (hπ _ _ (habP i).2).2.2])
    hπab (fun i => ⟨(hJ i).left_mem, (hJ i).right_mem⟩) hmeet hmeet'
  -- the arcs cover both systems
  have hU : ⋃ i, J i = C := by
    refine Subset.antisymm (iUnion_subset fun i => (connectedComponentIn_subset _ _).trans
      inter_subset_left) fun x hx => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
    obtain ⟨c, d, -, hcd⟩ := hpair k x ⟨hx, hk⟩
    have hc : c ∈ connectedComponentIn (C ∩ K₀ k) x ∩ P k := hcd.symm ▸ mem_insert c {d}
    let i : ι := ⟨k, pr k c, mem_image_of_mem _ hc.2⟩
    have hmem : p i ∈ connectedComponentIn (C ∩ K₀ k) c :=
      ((show pr k (p i) = pr k c from (hp i).2) ▸
        ⟨mem_connectedComponentIn (hsub k (hp i).1), (hp i).1⟩ : p i ∈ pr k c).1
    refine mem_iUnion.2 ⟨i, ?_⟩
    show x ∈ connectedComponentIn (C ∩ K₀ k) (p i)
    rw [← connectedComponentIn_eq hmem, ← connectedComponentIn_eq hc.1]
    exact mem_connectedComponentIn ⟨hx, hk⟩
  have hU' : ⋃ i, J' i = C' := by
    refine Subset.antisymm (iUnion_subset fun i => (connectedComponentIn_subset _ _).trans
      inter_subset_left) fun x hx => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov' hx)
    obtain ⟨c, d, -, hcd⟩ := hpair' k x ⟨hx, hk⟩
    have hc : c ∈ connectedComponentIn (C' ∩ K k) x ∩ P' k := hcd.symm ▸ mem_insert c {d}
    obtain ⟨c₀, hc₀, hc₀c⟩ : c ∈ (fun p => π p 1) '' P k := (hπP k).symm ▸ hc.2
    let i : ι := ⟨k, pr k c₀, mem_image_of_mem _ hc₀⟩
    have hmem : π (p i) 1 ∈ connectedComponentIn (C' ∩ K k) c := by
      have h : p i ∈ pr k c₀ := (show pr k (p i) = pr k c₀ from (hp i).2) ▸
        ⟨mem_connectedComponentIn (hsub k (hp i).1), (hp i).1⟩
      have h2 := mem_image_of_mem (fun p => π p 1) h
      simp only [pr] at h2
      rw [hsame k c₀ hc₀] at h2
      exact hc₀c ▸ h2.1
    refine mem_iUnion.2 ⟨i, ?_⟩
    show x ∈ connectedComponentIn (C' ∩ K k) (π (p i) 1)
    rw [← connectedComponentIn_eq hmem, ← connectedComponentIn_eq hc.1]
    exact mem_connectedComponentIn ⟨hx, hk⟩
  rw [hU] at hΦ hΦ0 hΦ1 hΦJ
  exact ⟨Φ, hΦ, hΦ0, hΦ1, hΦJ.trans hU'⟩

end Skein
