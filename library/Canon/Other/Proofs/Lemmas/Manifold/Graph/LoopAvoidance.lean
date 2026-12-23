import Canon.Other.Proofs.Lemmas.Manifold.Loop.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Avoid

/-!
# Moving a loop off a ribbon graph

A closed curve is moved off a ribbon graph inside an open set that holds all points where it meets
the graph and in which every coupon it could meet lies: the coupons are shrunk into small squares
off the curve, which is moved the opposite way, and then the curve is moved off the strands. The
same is done for a curve in a manifold that a map carries to that of the graph, injectively and
locally diffeomorphically off a closed set covered by curves, which the curve is moved off as well.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_isIsotopicToIdIn_loop_off`
* `Canon.EmbeddedRibbonGraph.exists_isIsotopicToIdIn_loop_off_preimage`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.EmbeddedRibbonGraph

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

/-- A closed curve is moved off a ribbon graph by an isotopy supported in an open set that holds
the points where it meets the graph, if each coupon lies in the set or is disjoint from it. -/
theorem exists_isIsotopicToIdIn_loop_off (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) {V : Set M}
    (hV : IsOpen V)
    (hQ : ∀ q, T.coupon q '' Icc 0 1 ⊆ V ∨ Disjoint (T.coupon q '' Icc 0 1) V)
    {d : ℝ → M} (hd : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ d) (hper : Periodic d 1)
    (hdV : range d ∩ T.image ⊆ V) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) V h ∧ ∀ t, h (d t) ∉ T.image := by
  classical
  have hfix : ∀ {h : M → M}, IsIsotopicToIdIn (𝓡 3) V h → ∀ t, h (d t) ∈ T.image → h (d t) ∈ V :=
    fun {h} hh t hm => by
      by_contra hV'
      have he : h (d t) = d t := hh.bijective.1 (hh.apply_of_notMem hV')
      rw [he] at hm hV'
      exact hV' (hdV ⟨mem_range_self t, hm⟩)
  set c₀ : ℝ × ℝ := (1 / 2, 1 / 2)
  have hc₀ : c₀ ∈ Icc (0 : ℝ × ℝ) 1 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [c₀]
  set In := {q // T.coupon q '' Icc 0 1 ⊆ V}
  -- off the centres of the coupons in the set
  obtain ⟨h₁, hh₁, hd₁⟩ := exists_isIsotopicToIdIn_disjoint_periodic_of_inter_subset
    (K := range fun q : In => T.coupon q c₀) (k := fun (q : In) _ => T.coupon q c₀)
    (finite_range _).isClosed (fun _ => contMDiff_const)
    (by rintro _ ⟨q, rfl⟩; exact mem_iUnion.2 ⟨q, 0, rfl⟩) hV
    (c := fun _ : Unit => d) (fun _ => hd) (fun _ => hper)
    fun _ => inter_subset_right.trans (range_subset_iff.2 fun q => q.2 ⟨c₀, hc₀, rfl⟩)
  set d₁ : ℝ → M := fun t => h₁ (d t)
  have hd₁c : IsClosed (range d₁) := by
    have hp : Periodic d₁ 1 := fun t => congrArg h₁ (hper t)
    exact (hp.image_Icc one_pos 0 ▸
      isCompact_Icc.image (hh₁.contMDiff.continuous.comp hd.continuous)).isClosed
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ q : In, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      T.coupon q (c₀ + μ • (p - c₀)) ∉ range d₁ := eventually_all.2 fun q =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun p _ => by
      have hcont : Continuous fun x : ℝ × (ℝ × ℝ) => T.coupon q (c₀ + x.1 • (x.2 - c₀)) :=
        (T.smooth_coupon q).continuous.comp (by fun_prop)
      refine hcont.continuousAt.eventually_mem (hd₁c.isOpen_compl.mem_nhds ?_)
      rintro ⟨t, ht⟩
      exact (hd₁ ()).notMem_of_mem_left ⟨d t, mem_range_self t, rfl⟩
        ⟨q, by simpa [d₁] using ht.symm⟩
  obtain ⟨μ, hμ, hμ0, hμ1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  -- the coupons shrunk, the curve moved the opposite way
  obtain ⟨σ, hσ, hσc⟩ := Skein.exists_shrink_pieces (f := fun q : In => T.coupon q)
    (fun q => T.smooth_coupon q) (K := fun _ => Icc 0 1) (fun _ => isCompact_Icc)
    (fun _ => Icc_prod_eq (0 : ℝ × ℝ) 1 ▸ (convex_Icc _ _).prod (convex_Icc _ _))
    (c := fun _ => c₀) (fun _ => by
      refine mem_interior_iff_mem_nhds.2 ?_
      rw [Icc_prod_eq]
      exact prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
        (Icc_mem_nhds (by norm_num) (by norm_num)))
    (fun q => T.immersed_coupon q)
    (fun a ha b hb e => by
      have := T.injOn_coupon (x₁ := ((a.1 : _), a.2)) ha (x₂ := ((b.1 : _), b.2)) hb e
      exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (congrArg Prod.snd this :)) hV
    (fun q => q.2) hμ0 hμ1
  obtain ⟨ρ, hρ, -, hσρ⟩ := hσ.exists_inverse
  have hh₂ := hρ.comp hh₁
  have hoffQ : ∀ q, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ t, ρ (h₁ (d t)) ≠ T.coupon q p :=
      fun q p hp t e => by
    have hm : ρ (h₁ (d t)) ∈ T.coupon q '' Icc 0 1 := ⟨p, hp, e.symm⟩
    rcases hQ q with hin | hout
    · refine hμ ⟨q, hin⟩ p hp ⟨t, ?_⟩
      rw [← hσc ⟨q, hin⟩ p hp, ← e]
      exact (hσρ _).symm
    · refine disjoint_left.1 hout hm (hfix hh₂ t ?_)
      rw [comp_apply, e]
      exact T.coupon_mem_image q hp
  -- off the strands
  set Q := ⋃ q, T.coupon q '' Icc (0 : ℝ × ℝ) 1
  have hQc : IsClosed Q :=
    (isCompact_iUnion fun q => isCompact_Icc.image (T.smooth_coupon q).continuous).isClosed
  let l : T.Strand → ℝ → M := fun e t => T.curve e ((1 - Real.cos t) / 2)
  have hsin : ∀ t : ℝ, (1 - Real.cos t) / 2 ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨by linarith [Real.cos_le_one t], by linarith [Real.neg_one_le_cos t]⟩
  have hl : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (l e) := fun e => by
    suffices he : ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (T.curve e) (Icc 0 1) from
      he.comp_contMDiff ((contDiff_const.sub Real.contDiff_cos).div_const 2).contMDiff hsin
    rcases e with i | i
    · exact (T.isFramedLinkBand.contMDiff_proj i).contMDiffOn
    · exact (Bundle.contMDiff_proj (IB := 𝓡 3)
        (TangentSpace (𝓡 3) : M → Type _)).comp_contMDiffOn (T.smooth_edge i)
  set S := ⋃ e, range (l e)
  have hSc : IsClosed S := isClosed_iUnion_of_finite fun e => by
    have hp : Periodic (l e) (2 * Real.pi) := fun t => by simp [l, Real.cos_add_two_pi]
    exact (hp.image_Icc Real.two_pi_pos 0 ▸ isCompact_Icc.image (hl e).continuous).isClosed
  have hsub : T.image ⊆ S ∪ Q := by
    rintro x (hx | hx)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (0 : ℝ) 1, T.curve e t = T.curve e s := by
        rcases e with i | i
        · obtain ⟨s, hs, hts⟩ :=
            Periodic.exists_mem_Ico₀ (T.isFramedLinkBand.periodic i) one_pos t
          exact ⟨s, Ico_subset_Icc_self hs, congrArg (fun q => q.proj) hts⟩
        · exact ⟨t, ht, rfl⟩
      refine .inl (mem_iUnion.2 ⟨e, Real.arccos (1 - 2 * s), ?_⟩)
      rw [hst]
      show T.curve e _ = _
      rw [Real.cos_arccos (by linarith [hs.2]) (by linarith [hs.1])]
      ring_nf
    · exact .inr hx
  have hSsub : S ⊆ T.image := iUnion_subset fun e => range_subset_iff.2 fun t =>
    .inl (mem_iUnion.2 ⟨e, _, by rcases e with i | i; exacts [trivial, hsin t], rfl⟩)
  obtain ⟨h₃, hh₃, hd₃⟩ := exists_isIsotopicToIdIn_disjoint_periodic_of_inter_subset hSc hl
    subset_rfl (hV.sdiff hQc) (c := fun _ : Unit => fun t => ρ (h₁ (d t)))
    (fun _ => hh₂.contMDiff.comp hd) (fun _ t => congrArg (fun x => ρ (h₁ x)) (hper t))
    fun _ => by
      rintro _ ⟨⟨t, rfl⟩, hm⟩
      exact ⟨hfix hh₂ t (hSsub hm), fun h => by
        obtain ⟨q, p, hp, e⟩ := mem_iUnion.1 h
        exact hoffQ q p hp t e.symm⟩
  refine ⟨h₃ ∘ (ρ ∘ h₁), (hh₃.mono sdiff_subset).comp hh₂, fun t hm => ?_⟩
  rcases hsub hm with hm | hm
  · exact (hd₃ ()).notMem_of_mem_left ⟨_, mem_range_self t, rfl⟩ hm
  · have he : h₃ (ρ (h₁ (d t))) = ρ (h₁ (d t)) :=
      hh₃.bijective.1 (hh₃.apply_of_notMem fun h => h.2 hm)
    obtain ⟨q, p, hp, e⟩ := mem_iUnion.1 hm
    exact hoffQ q p hp t (he.symm.trans e.symm)

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A closed curve is moved, by an isotopy supported in an open set, off a closed set covered by
countably many curves and off the preimage of a ribbon graph under a map that is an injective
local diffeomorphism off that set, if outside the open set the curve is off both. -/
theorem exists_isIsotopicToIdIn_loop_off_preimage (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M)
    {Φ : N → M} {Z : Set N} (hZ : IsClosed Z) {ι : Type*} [Countable ι] {k : ι → ℝ → N}
    (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) (hZk : Z ⊆ ⋃ j, range (k j))
    (hΦ : ∀ y ∉ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ y) (hinj : InjOn Φ Zᶜ)
    {W : Set N} (hW : IsOpen W)
    (hQ : ∀ q, T.coupon q '' Icc 0 1 ⊆ Φ '' (W \ Z) ∨
      Disjoint (T.coupon q '' Icc 0 1) (Φ '' (W \ Z)))
    {c : ℝ → N} (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c) (hper : Periodic c 1)
    (hout : ∀ t, c t ∉ W → c t ∉ Z ∧ Φ (c t) ∉ T.image) :
    ∃ g, IsIsotopicToIdIn (𝓡 3) W g ∧ ∀ t, g (c t) ∉ Z ∧ Φ (g (c t)) ∉ T.image := by
  classical
  have : Nonempty N := ⟨c 0⟩
  have : Nonempty M := ⟨Φ (c 0)⟩
  -- off the set
  obtain ⟨g₁, hg₁, hd₁⟩ := exists_isIsotopicToIdIn_disjoint_periodic_of_inter_subset hZ hk hZk hW
    (c := fun _ : Unit => c) (fun _ => hc) (fun _ => hper) fun _ => by
      rintro _ ⟨⟨t, rfl⟩, hm⟩
      by_contra h
      exact (hout t h).1 hm
  have hoff : ∀ t, g₁ (c t) ∉ Z := fun t =>
    (hd₁ ()).notMem_of_mem_left ⟨c t, mem_range_self t, rfl⟩
  -- off the graph, in the image
  set U := W \ Z
  have hU : IsOpen U := hW.sdiff hZ
  have hΦU : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ y := fun y hy => hΦ y hy.2
  have hiU : InjOn Φ U := hinj.mono fun y hy => hy.2
  have hV := (isOpen_image_and_contMDiffAt_invFunOn hU hΦU hiU).1
  have hd : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => Φ (g₁ (c t)) := fun t =>
    (hΦ _ (hoff t)).contMDiffAt.comp t ((hg₁.contMDiff.comp hc) t)
  obtain ⟨h, hh, hhoff⟩ := T.exists_isIsotopicToIdIn_loop_off hV hQ hd
    (fun t => congrArg (fun y => Φ (g₁ y)) (hper t)) (by
      rintro _ ⟨⟨t, rfl⟩, hm⟩
      by_contra hn
      have hcW : g₁ (c t) ∉ W := fun h => hn ⟨_, ⟨h, hoff t⟩, rfl⟩
      have he : g₁ (c t) = c t := hg₁.bijective.1 (hg₁.apply_of_notMem hcW)
      exact (hout t (he ▸ hcW)).2 (he ▸ hm))
  -- carried back
  set η := invFunOn Φ U
  obtain ⟨g₂, hg₂, hg₂e⟩ := hh.exists_push hV (f := η)
    (by
      rintro _ ⟨y, hy, rfl⟩
      refine (hΦU y hy).of_comp_right
        (((Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph y).congr_of_eventuallyEq ?_)
      filter_upwards [hU.mem_nhds hy] with z hz using hiU.leftInvOn_invFunOn hz)
    (invFunOn_injOn_image Φ U)
  have hηU : η '' (Φ '' U) = U := hiU.invFunOn_image subset_rfl
  rw [hηU] at hg₂
  refine ⟨g₂ ∘ g₁, (hg₂.mono sdiff_subset).comp hg₁, fun t => ?_⟩
  set y := g₁ (c t)
  show g₂ y ∉ Z ∧ Φ (g₂ y) ∉ T.image
  by_cases hy : y ∈ U
  · have hyV : Φ y ∈ Φ '' U := ⟨y, hy, rfl⟩
    have hhV : h (Φ y) ∈ Φ '' U := hh.mapsTo hyV
    have he := hg₂e _ hyV
    rw [show η (Φ y) = y from hiU.leftInvOn_invFunOn hy] at he
    rw [he]
    exact ⟨(invFunOn_mem hhV).2, by rw [invFunOn_eq hhV]; exact hhoff t⟩
  · rw [hg₂.apply_of_notMem hy]
    refine ⟨hoff t, ?_⟩
    have hne : Φ y ∉ Φ '' U := by
      rintro ⟨y', hy', e⟩
      exact hy (show y ∈ U from (show y' = y from hinj hy'.2 (hoff t) e) ▸ hy')
    rw [← hh.apply_of_notMem hne]
    exact hhoff t

end Canon.EmbeddedRibbonGraph

end
