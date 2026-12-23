import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption

/-!
# Absorbing a piece attached along the boundary

Let a compact manifold with boundary lie in a Hausdorff space, and let a piece be attached to it
along a compact part of its boundary: the points below the graph of a height over that part, which
is positive at most on an open part of the boundary. Then the manifold is carried onto the union
by pushing out along a collar, and its boundary onto what is left of it and the graph.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.exists_absorb`
-/

noncomputable section

open Set Function Topology

namespace Canon

/-- A compact manifold with a piece attached along its boundary is carried onto by the manifold. -/
theorem IsTopologicalManifoldWithBoundary.exists_absorb {X : Type*} [TopologicalSpace X]
    [T2Space X] {n : ℕ} [NeZero n] {U : Set X} (hU : IsTopologicalManifoldWithBoundary n U)
    (hUc : IsCompact U) {R : Type*} [TopologicalSpace R] [CompactSpace R] {g : C(R, ℝ)}
    (hg : ∀ x, 0 ≤ g x) {μ : R × ℝ → X} (hμ : ContinuousOn μ {p | p.2 ∈ Icc 0 (g p.1)})
    (hμi : InjOn μ {p | p.2 ∈ Icc 0 (g p.1)})
    (hμb : ∀ x, μ (x, 0) ∈ Subtype.val '' manifoldBoundary n U)
    (hμU : ∀ x τ, τ ∈ Ioc 0 (g x) → μ (x, τ) ∉ U)
    (hopen : IsOpen {y : manifoldBoundary n U | ∃ x, g x ≠ 0 ∧ μ (x, 0) = (y : U)}) :
    ∃ f : X → X, ContinuousOn f U ∧ InjOn f U ∧
      f '' U = U ∪ μ '' {p | p.2 ∈ Icc 0 (g p.1)} ∧
      f '' (Subtype.val '' manifoldBoundary n U) =
        (Subtype.val '' manifoldBoundary n U \ range fun x => μ (x, 0)) ∪
          range fun x => μ (x, g x) := by
  classical
  have hcU : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  obtain ⟨c, hc, hc0, hcb⟩ := hU.exists_boundaryCollar
  set D : Set (R × ℝ) := {p | p.2 ∈ Icc 0 (g p.1)}
  have hD0 : ∀ x, (x, (0 : ℝ)) ∈ D := fun x => ⟨le_rfl, hg x⟩
  choose y hy hye using hμb
  set r : R → manifoldBoundary n U := fun x => ⟨y x, hy x⟩
  have hrv : ∀ x, ((r x : U) : X) = μ (x, 0) := hye
  have hrc : Continuous r := by
    refine Continuous.subtype_mk (IsEmbedding.subtypeVal.continuous_iff.2 ?_) _
    rw [show Subtype.val ∘ y = fun x => μ (x, 0) from funext hye]
    exact hμ.comp_continuous (continuous_id.prodMk continuous_const) hD0
  have hri : Injective r := fun a b h => congrArg Prod.fst
    (hμi (hD0 a) (hD0 b) (by rw [← hrv, ← hrv, h]))
  set H : Set ℝ := Icc 0 (1 / 2)
  let lift : H → Ico (0 : ℝ) 1 := fun s => ⟨s, s.2.1, by linarith [s.2.2]⟩
  let ι : R × H → U := fun p => c (r p.1, lift p.2)
  have hιc : Continuous ι := hc.continuous.comp
    ((hrc.comp continuous_fst).prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hιi : Injective ι := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective h)
    exact Prod.ext (hri h1) (Subtype.ext (congrArg Subtype.val h2 :))
  have hι := hιc.isClosedEmbedding hιi
  -- the stretched height
  let σ : R × H → ℝ := fun p => (p.2 : ℝ) + g p.1 * (2 * p.2 - 1)
  have hσc : Continuous σ := by fun_prop
  have hσle : ∀ p, σ p ≤ p.2 := fun p => by
    have := mul_nonpos_of_nonneg_of_nonpos (hg p.1) (by linarith [p.2.2.2] :
      2 * (p.2 : ℝ) - 1 ≤ 0)
    simp only [σ]
    linarith
  have hσge : ∀ p, -g p.1 ≤ σ p := fun p => by
    simp only [σ]
    nlinarith [p.2.2.1, hg p.1, mul_nonneg (hg p.1) p.2.2.1]
  let up : R × H → X := fun p => c (r p.1, ⟨max (σ p) 0, le_max_right _ _,
    max_lt (by linarith [hσle p, p.2.2.2]) one_pos⟩)
  let down : R × H → X := fun p => μ (p.1, min (max (-σ p) 0) (g p.1))
  let φ : R × H → X := fun p => if 0 ≤ σ p then up p else down p
  have hφc : Continuous φ := by
    refine Continuous.if_le ?_ ?_ continuous_const hσc fun p hp => ?_
    · exact continuous_subtype_val.comp (hc.continuous.comp ((hrc.comp continuous_fst).prodMk
        ((hσc.max continuous_const).subtype_mk _)))
    · exact hμ.comp_continuous (continuous_fst.prodMk
        ((hσc.neg.max continuous_const).min (g.continuous.comp continuous_fst)))
        fun p => ⟨le_min (le_max_right _ _) (hg _), min_le_right _ _⟩
    · simp only [up, down, ← hp, neg_zero, max_self, min_eq_left (hg p.1), hc0, hrv]
  have hφup : ∀ p (hp : 0 ≤ σ p), φ p = ι (p.1, ⟨σ p, hp, (hσle p).trans p.2.2.2⟩) :=
      fun p hp => by
    simp only [φ, if_pos hp, up, ι, lift]
    congr 3
    exact Subtype.ext (max_eq_left hp)
  have hφdown : ∀ p, σ p < 0 → φ p = μ (p.1, -σ p) ∧ -σ p ∈ Ioc 0 (g p.1) := fun p hp => by
    refine ⟨?_, neg_pos.2 hp, by linarith [hσge p]⟩
    simp only [φ, if_neg (not_le.2 hp), down]
    rw [max_eq_left (neg_nonneg.2 hp.le), min_eq_left (by linarith [hσge p])]
  -- the map
  let fU : U → X := fun z => if hz : ∃ p, ι p = z then φ hz.choose else z
  have hfι : ∀ p, fU (ι p) = φ p := fun p => by
    have h : ∃ q, ι q = ι p := ⟨p, rfl⟩
    simp only [fU, dif_pos h, hιi h.choose_spec]
  have hfoff : ∀ z, z ∉ range ι → fU z = z := fun z hz => dif_neg hz
  let f : X → X := fun z => if hz : z ∈ U then fU ⟨z, hz⟩ else z
  have hfU : ∀ z : U, f z = fU z := fun z => dif_pos z.2
  have hσ0 : ∀ p, (g p.1 = 0 ∨ (p.2 : ℝ) = 1 / 2) → φ p = (ι p : X) := fun p hp => by
    have hσp : σ p = p.2 := by
      rcases hp with h | h <;> simp [σ, h]
    rw [hφup p (hσp ▸ p.2.2.1)]
    exact congrArg (fun q => ((ι q : U) : X)) (Prod.ext rfl (Subtype.ext hσp))
  have hcont : Continuous fU := by
    have hcl : Continuous fun z : range ι => fU z := by
      rw [show (fun z : range ι => fU z) = φ ∘ hι.isEmbedding.toHomeomorph.symm from funext fun z => by
        obtain ⟨_, p, rfl⟩ := z
        rw [hfι]
        exact congrArg φ (hι.isEmbedding.toHomeomorph.symm_apply_apply p).symm]
      exact hφc.comp (Homeomorph.continuous _)
    have hoff : ∀ z ∈ closure (range ι)ᶜ, fU z = z := fun z hz => by
      by_cases hzr : z ∈ range ι
      · obtain ⟨p, rfl⟩ := hzr
        rw [hfι]
        refine hσ0 p ?_
        by_contra hp
        simp only [not_or] at hp
        set O : Set (manifoldBoundary n U × Ico (0 : ℝ) 1) :=
          {q | (∃ x, g x ≠ 0 ∧ μ (x, 0) = (q.1 : U)) ∧ (q.2 : ℝ) < 1 / 2}
        have hO : IsOpen O := (hopen.preimage continuous_fst).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
        refine mem_closure_iff.1 hz (c '' O) (hc.isOpenMap _ hO)
          ⟨_, ⟨⟨p.1, hp.1, (hrv _).symm⟩, lt_of_le_of_ne p.2.2.2 hp.2⟩, rfl⟩ |>.elim ?_
        rintro _ ⟨⟨q, ⟨⟨x, -, hx⟩, hq⟩, rfl⟩, hn⟩
        refine hn ⟨(x, ⟨q.2, q.2.2.1, hq.le⟩), ?_⟩
        exact congrArg c (Prod.ext (Subtype.ext (Subtype.ext ((hrv x).trans hx))) rfl)
      · exact hfoff z hzr
    rw [← continuousOn_univ, ← union_compl_self (range ι)]
    refine (((continuousOn_iff_continuous_domRestrict.2 hcl).union_of_isClosed
      (continuous_subtype_val.continuousOn.congr hoff) hι.isClosed_range isClosed_closure)).mono ?_
    exact union_subset_union_right _ subset_closure
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hcont.congr fun z => (hfU z).symm
  · intro a ha b hb hab
    rw [show f a = fU ⟨a, ha⟩ from hfU ⟨a, ha⟩, show f b = fU ⟨b, hb⟩ from hfU ⟨b, hb⟩] at hab
    suffices ∀ u v : U, fU u = fU v → u = v from congrArg Subtype.val (this _ _ hab)
    clear hab
    have hkey : ∀ p, (∃ q, φ p = (ι q : X) ∧ (q.2 : ℝ) = σ p ∧ q.1 = p.1) ∨
        (φ p ∉ U ∧ φ p = μ (p.1, -σ p) ∧ -σ p ∈ Ioc 0 (g p.1)) := fun p => by
      rcases le_or_gt 0 (σ p) with hp | hp
      · exact .inl ⟨_, hφup p hp, rfl, rfl⟩
      · obtain ⟨h1, h2⟩ := hφdown p hp
        exact .inr ⟨h1 ▸ hμU _ _ h2, h1, h2⟩
    have hσi : ∀ p q, p.1 = q.1 → σ p = σ q → p = q := fun p q h1 h2 => by
      refine Prod.ext h1 (Subtype.ext ?_)
      simp only [σ, h1] at h2
      nlinarith [mul_pos (by linarith [hg q.1] : (0 : ℝ) < 1 + 2 * g q.1) one_pos]
    intro u v huv
    by_cases hu : u ∈ range ι <;> by_cases hv : v ∈ range ι
    · obtain ⟨p, rfl⟩ := hu
      obtain ⟨q, rfl⟩ := hv
      rw [hfι, hfι] at huv
      refine congrArg ι ?_
      rcases hkey p with ⟨p', hp, hp2, hp1⟩ | ⟨hpU, hp, hpσ⟩ <;>
        rcases hkey q with ⟨q', hq, hq2, hq1⟩ | ⟨hqU, hq, hqσ⟩
      · obtain rfl := hιi (Subtype.ext ((hp.symm.trans huv).trans hq))
        exact hσi p q (hp1.symm.trans hq1) (hp2.symm.trans hq2)
      · exact absurd (huv ▸ hp.symm ▸ (ι p').2 : φ q ∈ U) hqU
      · exact absurd (huv.symm ▸ hq.symm ▸ (ι q').2 : φ p ∈ U) hpU
      · have he := hμi ⟨hpσ.1.le, hpσ.2⟩ ⟨hqσ.1.le, hqσ.2⟩ (hp.symm.trans (huv.trans hq))
        exact hσi p q (Prod.ext_iff.1 he).1 (neg_injective (Prod.ext_iff.1 he).2)
    · obtain ⟨p, rfl⟩ := hu
      rw [hfι, hfoff v hv] at huv
      rcases hkey p with ⟨q, hq, -⟩ | ⟨hpU, -⟩
      · exact absurd ⟨q, Subtype.ext (hq.symm.trans huv)⟩ hv
      · exact absurd (huv ▸ v.2 : φ p ∈ U) hpU
    · obtain ⟨p, rfl⟩ := hv
      rw [hfι, hfoff u hu] at huv
      rcases hkey p with ⟨q, hq, -⟩ | ⟨hpU, -⟩
      · exact absurd ⟨q, Subtype.ext (hq.symm.trans huv.symm)⟩ hu
      · exact absurd (huv ▸ u.2 : φ p ∈ U) hpU
    · rw [hfoff u hu, hfoff v hv] at huv
      exact Subtype.ext huv
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [show f z = fU ⟨z, hz⟩ from hfU ⟨z, hz⟩]
      by_cases hzr : (⟨z, hz⟩ : U) ∈ range ι
      · obtain ⟨p, hp⟩ := hzr
        rw [← hp, hfι]
        rcases le_or_gt 0 (σ p) with h | h
        · exact .inl (hφup p h ▸ (ι _).2)
        · exact .inr ⟨_, ⟨(hφdown p h).2.1.le, (hφdown p h).2.2⟩, (hφdown p h).1.symm⟩
      · exact .inl (by rw [hfoff _ hzr]; exact hz)
    · have hmid : ∀ x (a : ℝ), a ∈ Icc (-g x) (1 / 2) → ∃ p : R × H, p.1 = x ∧ σ p = a :=
        fun x a ha => by
        have hd : 0 < 1 + 2 * g x := by linarith [hg x]
        refine ⟨(x, ⟨(a + g x) / (1 + 2 * g x), div_nonneg (by linarith [ha.1]) hd.le, ?_⟩),
          rfl, ?_⟩
        · rw [div_le_iff₀ hd]
          linarith [ha.2]
        · show (a + g x) / (1 + 2 * g x) + g x * (2 * ((a + g x) / (1 + 2 * g x)) - 1) = a
          linear_combination div_mul_cancel₀ (a + g x) hd.ne'
      rintro z (hz | ⟨⟨x, τ⟩, hτ, rfl⟩)
      · by_cases hzr : (⟨z, hz⟩ : U) ∈ range ι
        · obtain ⟨q, hq⟩ := hzr
          obtain ⟨p, hp1, hp2⟩ := hmid q.1 q.2 ⟨by linarith [q.2.2.1, hg q.1], q.2.2.2⟩
          refine ⟨_, (ι p).2, ?_⟩
          rw [hfU, hfι, hφup p (hp2 ▸ q.2.2.1)]
          have hw : ((p.1, ⟨σ p, hp2 ▸ q.2.2.1, (hσle p).trans p.2.2.2⟩) : R × H) = q :=
            Prod.ext hp1 (Subtype.ext hp2)
          rw [hw, hq]
        · exact ⟨z, hz, (hfU ⟨z, hz⟩).trans (hfoff _ hzr)⟩
      · obtain ⟨p, hp1, hp2⟩ := hmid x (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        refine ⟨_, (ι p).2, ?_⟩
        rw [hfU, hfι]
        rcases hτ.1.eq_or_lt with h0 | h0
        · obtain rfl : τ = 0 := h0.symm
          rw [hφup p (by simp [hp2])]
          simp only [ι, lift, ← hrv, hp1]
          refine congrArg Subtype.val (Eq.trans (congrArg (fun t => c (r x, t)) ?_) (hc0 (r x)))
          exact Subtype.ext (by simp [hp2])
        · rw [(hφdown p (by linarith)).1, hp1, hp2, neg_neg]
  · have hfoot : ∀ x, f (r x : U) = μ (x, g x) := fun x => by
      have hrx : ι (x, ⟨0, by norm_num [H]⟩) = (r x : U) := hc0 _
      rw [hfU, ← hrx, hfι]
      rcases (hg x).eq_or_lt with h0 | h0
      · rw [hσ0 _ (.inl h0.symm), hrx, hrv, ← h0]
      · obtain ⟨h1, -⟩ := hφdown (x, ⟨0, by norm_num [H]⟩) (by simp [σ, h0])
        simpa [σ] using h1
    have hrest : ∀ u : U, u ∈ manifoldBoundary n U → (∀ x, μ (x, 0) ≠ u) → f u = u :=
      fun u hu hne => by
      rw [hfU]
      refine hfoff u ?_
      rintro ⟨p, hp⟩
      have h0 := hcb (r p.1, lift p.2) (by rw [show c (r p.1, lift p.2) = u from hp]; exact hu)
      refine hne p.1 ?_
      rw [← hp, ← hrv]
      exact congrArg Subtype.val ((hc0 _).symm.trans
        (congrArg c (Prod.ext rfl (Subtype.ext h0.symm))))
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      by_cases hne : ∀ x, μ (x, 0) ≠ u
      · exact .inl ⟨⟨u, hu, (hrest u hu hne).symm⟩, by
          rintro ⟨x, hx⟩
          exact hne x (hx.trans (hrest u hu hne))⟩
      · obtain ⟨x, hx⟩ := not_forall_not.1 hne
        refine .inr ⟨x, ?_⟩
        show μ (x, g x) = f u
        rw [← hfoot x, show (r x : U) = u from Subtype.ext ((hrv x).trans hx)]
    · rintro z (⟨⟨u, hu, rfl⟩, hne⟩ | ⟨x, rfl⟩)
      · exact ⟨u, mem_image_of_mem _ hu, hrest u hu fun x hx => hne ⟨x, hx⟩⟩
      · exact ⟨_, mem_image_of_mem _ (r x).2, hfoot x⟩

end Canon

end
