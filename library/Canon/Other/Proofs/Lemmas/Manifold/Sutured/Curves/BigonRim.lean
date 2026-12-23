import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Topology.CircleArcs

/-!
# Bigons from two closed sets over a rim

The rim of a disc covered by two closed sets, the first of which meets it in a proper connected
part, is that of a bigon of these sets, as soon as each common point is a limit of the rest of the
rim on both sides: then the common points are exactly the two corners.

## Main results

* `Canon.Sutured.exists_isBigon_of_rim`
-/

noncomputable section

open Set Metric Filter Function Complex
open scoped Real Topology

namespace Canon.Sutured

variable {X : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X} {G : ℂ → X}

/-- A rim covered by two closed sets is a bigon rim when the first meets it in a connected proper
part and every common point is a limit of rim points off each of them. -/
theorem exists_isBigon_of_rim (hG : IsDiscMap G) (hA : IsClosed A) (hB : IsClosed B)
    (hrim : G '' sphere 0 1 ⊆ A ∪ B) (hconn : IsPreconnected (A ∩ G '' sphere 0 1))
    (hne : (A ∩ G '' sphere 0 1).Nonempty) (hproper : ¬ G '' sphere 0 1 ⊆ A)
    (hcl : ∀ x ∈ A ∩ B ∩ G '' sphere 0 1,
      x ∈ closure (G '' sphere 0 1 \ A) ∧ x ∈ closure (G '' sphere 0 1 \ B)) :
    ∃ g : ℂ → X, IsBigon A B g ∧ g '' closedBall 0 1 = G '' closedBall 0 1 ∧
      g '' ball 0 1 = G '' ball 0 1 ∧
      ∀ z : ℂ, ‖z‖ = 1 → g z ∈ A → g z ∈ B → z = 1 ∨ z = -1 := by
  set S := G '' sphere 0 1 with hS
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀A⟩ := not_subset.1 hproper
  obtain ⟨w, -, hw⟩ := exists_anglePoint_eq 0 (mem_sphere_zero_iff_norm.1 hz₀)
  have hπ := Real.two_pi_pos
  set γ : ℝ → X := fun t => G (anglePoint t) with hγdef
  have hmem : ∀ t, anglePoint t ∈ sphere (0 : ℂ) 1 := fun t => by simp
  have hγS : ∀ t, γ t ∈ S := fun t => mem_image_of_mem G (hmem t)
  have hγc : Continuous γ := hG.continuousOn.comp_continuous continuous_anglePoint fun t =>
    sphere_subset_closedBall (hmem t)
  have hper : ∀ t, γ (t + 2 * π) = γ t := fun t => by simp [hγdef, anglePoint_add_two_pi]
  have hinj : ∀ c, ∀ s ∈ Ico c (c + 2 * π), ∀ t ∈ Ico c (c + 2 * π), γ s = γ t → s = t :=
    fun c s hs t ht h => by
      rcases eq_or_eq_of_anglePoint_eq (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht)
          (hG.injOn (sphere_subset_closedBall (hmem s)) (sphere_subset_closedBall (hmem t)) h)
        with e | ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · exact absurd e ht.2.ne
      · exact absurd e hs.2.ne
  have hall : ∀ c, ∀ x ∈ S, ∃ t ∈ Ico c (c + 2 * π), γ t = x := by
    rintro c _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, rfl⟩ := exists_anglePoint_eq c (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨t, ht, rfl⟩
  have hwA : γ w ∉ A := by simpa [hγdef, hw] using hz₀A
  -- the parameters of the first part
  set T := Icc w (w + 2 * π) ∩ γ ⁻¹' A
  have hTin : ∀ t ∈ T, t ∈ Ioo w (w + 2 * π) := fun t ⟨ht, htA⟩ =>
    ⟨ht.1.lt_of_ne fun e => hwA (e ▸ htA), ht.2.lt_of_ne fun e => hwA (hper w ▸ e ▸ htA)⟩
  have hTc : IsCompact T := isCompact_Icc.inter_right (hA.preimage hγc)
  have hTne : T.Nonempty := by
    obtain ⟨x, hxA, hxS⟩ := hne
    obtain ⟨t, ht, rfl⟩ := hall w x hxS
    exact ⟨t, Ico_subset_Icc_self ht, hxA⟩
  set a := sInf T
  set b := sSup T
  have haT : a ∈ T := hTc.sInf_mem hTne
  have hbT : b ∈ T := hTc.sSup_mem hTne
  have haI := hTin a haT
  have hbI := hTin b hbT
  have hab : a ≤ b := csInf_le hTc.bddBelow hbT
  have hTI : Icc a b ⊆ Ioo w (w + 2 * π) := Icc_subset_Ioo haI.1 hbI.2
  have hmid : ∀ t ∈ Icc a b, γ t ∈ A := fun t ht => by
    by_contra htA
    have hclosed : ∀ c d, IsClosed (γ '' (T ∩ Icc c d)) := fun c d =>
      ((hTc.inter_right isClosed_Icc).image hγc).isClosed
    obtain ⟨y, -, ⟨s₁, ⟨hs₁T, hs₁⟩, rfl⟩, ⟨s₂, ⟨hs₂T, hs₂⟩, he⟩⟩ :=
      isPreconnected_closed_iff.1 hconn _ _ (hclosed a t) (hclosed t b) (fun x hx => by
        obtain ⟨s, hs, rfl⟩ := hall w x hx.2
        have hsT : s ∈ T := ⟨Ico_subset_Icc_self hs, hx.1⟩
        exact (le_total s t).imp
          (fun h => mem_image_of_mem γ ⟨hsT, csInf_le hTc.bddBelow hsT, h⟩)
          fun h => mem_image_of_mem γ ⟨hsT, h, le_csSup hTc.bddAbove hsT⟩)
        ⟨γ a, ⟨haT.2, hγS a⟩, mem_image_of_mem γ ⟨haT, le_rfl, ht.1⟩⟩
        ⟨γ b, ⟨hbT.2, hγS b⟩, mem_image_of_mem γ ⟨hbT, ht.2, le_rfl⟩⟩
    have := hinj w s₂ (Ioo_subset_Ico_self (hTin _ hs₂T)) s₁ (Ioo_subset_Ico_self (hTin _ hs₁T)) he
    exact htA (le_antisymm hs₁.2 (this ▸ hs₂.1) ▸ hs₁T.2)
  have hout : ∀ t ∈ Icc (b - 2 * π) a, γ t ∈ B := by
    have hopen : ∀ t ∈ Ioo (b - 2 * π) a, γ t ∈ B := fun t ht => by
      refine (hrim (hγS t)).resolve_left fun htA => ?_
      rcases lt_or_ge t w with h | h
      · have : t + 2 * π ∈ T := ⟨⟨by linarith [ht.1, hbI.1], by linarith⟩,
          show γ (t + 2 * π) ∈ A by rwa [hper]⟩
        linarith [le_csSup hTc.bddAbove this, ht.1]
      · exact (csInf_le hTc.bddBelow (show t ∈ T from ⟨⟨h, by linarith [ht.2, haI.2]⟩, htA⟩)).not_gt
          ht.2
    intro t ht
    have hne' : b - 2 * π < a := by linarith [haI.1, hbI.2]
    refine (hB.preimage hγc).closure_subset_iff.2 hopen ?_
    rw [closure_Ioo hne'.ne]
    exact ht
  -- off the ends only one of the sets
  have hoff : ∀ t ∈ Ioo a b, γ t ∉ B := fun t ht htB => by
    have h1 := (hcl _ ⟨⟨hmid t (Ioo_subset_Icc_self ht), htB⟩, hγS t⟩).1
    have h2 : S \ A ⊆ γ '' Icc (b - 2 * π) a := by
      rintro x ⟨hxS, hxA⟩
      obtain ⟨s, hs, rfl⟩ := hall (b - 2 * π) x hxS
      rcases le_or_gt s a with h | h
      · exact mem_image_of_mem γ ⟨hs.1, h⟩
      · exact absurd (hmid s ⟨h.le, by linarith [hs.2]⟩) hxA
    obtain ⟨s, hs, hst⟩ := closure_minimal h2 (isCompact_Icc.image hγc).isClosed h1
    have := hinj (b - 2 * π) s ⟨hs.1, by linarith [hs.2, ht.1, ht.2]⟩ t
      ⟨by linarith [ht.1, haI.1, hbI.2], by linarith [ht.2]⟩ hst
    linarith [ht.1, hs.2]
  have hab' : a < b := hab.lt_of_ne fun e => by
    have ha : γ a ∈ A ∩ B ∩ S := ⟨⟨haT.2, hout a ⟨by linarith, le_rfl⟩⟩, hγS a⟩
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, (hcl _ ha).2⟩
    obtain ⟨s, hs, rfl⟩ := hall (b - 2 * π) y hy.1
    exact hy.2 (hout s ⟨hs.1, by linarith [hs.2]⟩)
  have houtA : ∀ t ∈ Ioo (b - 2 * π) a, γ t ∉ A := fun t ht htA => by
    obtain ⟨s, hs, hst⟩ := hall w (γ t) (hγS t)
    have hsT : s ∈ T := ⟨Ico_subset_Icc_self hs, show γ s ∈ A by rwa [hst]⟩
    have := hinj (b - 2 * π) t ⟨ht.1.le, by linarith [ht.2]⟩
    rcases (le_csSup hTc.bddAbove hsT).eq_or_lt with e | e
    · have := this (b - 2 * π) ⟨le_rfl, by linarith⟩ (by
        rw [← hst, ← hper (b - 2 * π), e, sub_add_cancel])
      linarith [ht.1]
    · have := this s ⟨by linarith [csInf_le hTc.bddBelow hsT, ht.1, ht.2], by linarith⟩ hst.symm
      linarith [csInf_le hTc.bddBelow hsT, ht.2]
  -- the two arcs
  set u : ℝ → X := fun s => γ (a + s * (b - a)) with hu
  set v : ℝ → X := fun s => γ (a - s * (2 * π - (b - a))) with hv
  have hL : 0 < 2 * π - (b - a) := by linarith [haI.1, hbI.2]
  have hua : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc a b := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hva : ∀ s ∈ Icc (0 : ℝ) 1, a - s * (2 * π - (b - a)) ∈ Icc (b - 2 * π) a := fun s hs =>
    ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
  have hui : InjOn u (Icc 0 1) := fun s hs t ht h => by
    have := hinj w _ (Ioo_subset_Ico_self (hTI (hua s hs))) _
      (Ioo_subset_Ico_self (hTI (hua t ht))) h
    exact mul_right_cancel₀ (sub_pos.2 hab').ne' (add_left_cancel this)
  have hvi : InjOn v (Icc 0 1) := fun s hs t ht h => by
    have := hinj (b - 2 * π) _ ⟨(hva s hs).1, by linarith [(hva s hs).2]⟩ _
      ⟨(hva t ht).1, by linarith [(hva t ht).2]⟩ h
    exact mul_right_cancel₀ hL.ne' (sub_right_inj.1 this)
  have huv1 : u 1 = v 1 := by
    simp only [hu, hv, one_mul, add_sub_cancel]
    rw [← hper (a - (2 * π - (b - a)))]
    congr 1
    ring
  have hends : ∀ t ∈ Ioo (0 : ℝ) 1, u t ∉ B := fun t ht =>
    hoff _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hends' : ∀ t ∈ Ioo (0 : ℝ) 1, v t ∉ A := fun t ht =>
    houtA _ ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have huA : MapsTo u (Icc 0 1) A := fun s hs => hmid _ (hua s hs)
  have hvB : MapsTo v (Icc 0 1) B := fun s hs => hout _ (hva s hs)
  obtain ⟨g, hg, hcb, hb, hg1, hg2⟩ := exists_isBigon_of_arcs hG (a := u) (b := v)
    (hγc.comp (by fun_prop : Continuous fun s => a + s * (b - a))).continuousOn
    (hγc.comp (by fun_prop : Continuous fun s => a - s * (2 * π - (b - a)))).continuousOn hui hvi
    (by simp [hu, hv]) huv1 (fun t ht h => hends t ht (hvB.image_subset h)) (by
      refine (union_subset ?_ ?_).antisymm fun x hx => ?_
      · rintro _ ⟨s, -, rfl⟩; exact hγS _
      · rintro _ ⟨s, -, rfl⟩; exact hγS _
      obtain ⟨t, ht, rfl⟩ := hall (b - 2 * π) x hx
      rcases le_or_gt t a with h | h
      · refine .inr ⟨(a - t) / (2 * π - (b - a)), ⟨div_nonneg (by linarith) hL.le,
          (div_le_one hL).2 (by linarith [ht.1])⟩, ?_⟩
        simp only [hv]
        congr 1
        field_simp
        ring
      · refine .inl ⟨(t - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [ht.2])⟩, ?_⟩
        simp only [hu]
        congr 1
        field_simp [(sub_pos.2 hab').ne']
        ring)
  refine ⟨g, hg.mono huA.image_subset hvB.image_subset, hcb, hb, fun z hz hzA hzB => ?_⟩
  have hzc : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have hcorner : ∀ t : ℝ, t = 0 ∨ t = 1 → g z = u t → z = 1 ∨ z = -1 := fun t ht h => by
    rcases ht with rfl | rfl
    · exact .inl (hg.isDiscMap.injOn hzc (by simp) (h.trans hg1.symm))
    · exact .inr (hg.isDiscMap.injOn hzc (by simp) (h.trans hg2.symm))
  rcases le_total 0 z.im with hi | hi
  · obtain ⟨t, ht, htz⟩ := hg.upper ⟨hz, hi⟩
    refine hcorner t ?_ htz.symm
    by_contra! h
    exact hends t ⟨ht.1.lt_of_ne' h.1, ht.2.lt_of_ne h.2⟩ (htz ▸ hzB)
  · obtain ⟨t, ht, htz⟩ := hg.lower ⟨hz, hi⟩
    rcases (ht.1.eq_or_lt : 0 = t ∨ 0 < t) with rfl | h0
    · exact hcorner 0 (.inl rfl) (by rw [← htz]; simp [hu, hv])
    rcases ht.2.eq_or_lt with rfl | h1
    · exact hcorner 1 (.inr rfl) (by rw [← htz, huv1])
    exact absurd (htz ▸ hzA) (hends' t ⟨h0, h1⟩)

end Canon.Sutured

end
