/-
The nodal limit of a branched family.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Canon.Lemmas.StableMappingClass.Moduli.Compact.EndAssemble
import Canon.Lemmas.StableMappingClass.Moduli.Compact.TreeGenus
import Canon.Lemmas.StableMappingClass.Moduli.Compact.TreePieces

/-!
# The nodal limit of a branched family

The bodies of the cluster tree of the branch values, joined at paired ends, form a nodal curve with
marks at centres of caps.  In coordinates at these ends, turned so that the necks match, the
members of the family are eventually nearly within it outside discs of any radius, by maps
holomorphic on the collars.

## Main results

* `StableMappingClass.Moduli.ClusterBodies.exists_nodalCurve`: the curve and the coordinates.
* `StableMappingClass.Moduli.IsBranchedFamily.exists_nodalLimit`: a branched family has a nodal
  limit along every ultrafilter on which no two of its branch values agree.
-/

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

open Cluster

variable {α : Type*} {g n m : ℕ} {D : α → StableNodalCurve g n} {f : ∀ a, (D a).carrier → ℂ}
  {P : ∀ a, Finset (D a).carrier} {z : Fin m → α → ℂ} {d : ℕ} {l : Ultrafilter α} {δ : ℝ}

namespace ClusterBodies

variable (B : ClusterBodies D f P z d l δ)

/-- Where the tree separates the necks have positive inner radii below a sixteenth. -/
theorem endModulus_mem (hδ : 0 < δ) (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) {a : α}
    (hD : IsSeparated l z δ d a) {s : B.End} (hs : B.IsUpperEnd s) :
    0 < B.endModulus s a ∧ B.endModulus s a < 1 / 16 := by
  obtain ⟨T, hT, hcard⟩ := hs
  obtain ⟨hk, hkd⟩ := B.deg_mem s.1 s.2
  obtain ⟨hTc, -, -⟩ := isCluster_of_mem_children hz s.1.2.1 s.1.2.2 T.2
  have ht : 0 < neckModulus z δ s.1.1 T.1 a := div_pos (hD.radius_pos _ hTc hcard)
    (mul_pos (pow_pos hδ 2) (hD.radius_pos _ s.1.2.1 s.1.2.2))
  simp only [endModulus, hT, Option.elim_some]
  refine ⟨Real.rpow_pos_of_pos ht _, ?_⟩
  refine lt_of_pow_lt_pow_left₀ (B.deg s.1 s.2) (by norm_num) ?_
  rw [Real.rpow_inv_natCast_pow ht.le hk.ne']
  exact (hD.modulus_lt _ s.1.2.1 s.1.2.2 T.1 T.2).trans_le
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkd)

/-- The necks become long. -/
theorem tendsto_endModulus (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) {s : B.End}
    (hs : B.IsUpperEnd s) : Tendsto (B.endModulus s) l (𝓝 0) := by
  obtain ⟨T, hT, -⟩ := hs
  obtain ⟨hTc, hTS, -⟩ := isCluster_of_mem_children hz s.1.2.1 s.1.2.2 T.2
  have h := (hTc.tendsto_radius_div_radius hz hTS).div_const (δ ^ 2)
  rw [zero_div] at h
  have hk : (0 : ℝ) < (B.deg s.1 s.2 : ℝ)⁻¹ := by
    have := (B.deg_mem s.1 s.2).1
    positivity
  have h2 := h.rpow_const (p := (B.deg s.1 s.2 : ℝ)⁻¹) (Or.inr hk.le)
  rw [Real.zero_rpow hk.ne'] at h2
  refine h2.congr fun a => ?_
  simp only [endModulus, hT, Option.elim_some, neckModulus, div_div, mul_comm]

/-- **The nodal curve of the tree.**  Given eventual pieces with constant pairing, rotations and
mark ends, the bodies form a nodal curve, with one node for every lower end, near which the family
eventually is. -/
theorem exists_nodalCurve (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) (hδ : 0 < δ)
    (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖)
    {π : {s // B.IsLowerEnd s} ≃ {s // B.IsUpperEnd s}} {η : {s // B.IsLowerEnd s} → ℂ}
    {mk : Fin n → B.End} (hev : ∀ᶠ a in l, ∃ Γ, B.IsTreePieces π η mk a Γ)
    (hgenus : (∑ᶠ K : ConnectedComponents (Σ S, B.carrier S),
        Surface.genus {x // ConnectedComponents.mk x = K}) +
          Nat.card {s // B.IsLowerEnd s} + 1 =
        g + Nat.card (ConnectedComponents (Σ S, B.carrier S))) :
    ∃ (C : NodalCurve n) (z' : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ),
      IsCoordinateSystem (Sum.elim C.branch C.mark) z' ∧
      (∑ᶠ K : ConnectedComponents C.carrier, Surface.genus {x // ConnectedComponents.mk x = K}) +
          C.nodes + 1 = g + Nat.card (ConnectedComponents C.carrier) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ a in l, ∃ h : C.carrier → (D a).carrier,
        IsNearlyWithinBy z' r ε (D a) h ∧
          ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((z' s).symm '' ring r (1 / 2)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  obtain ⟨a₀, Γ₀, hΓ₀⟩ := hev.exists
  have hη : ∀ c, ‖η c‖ = 1 := fun c =>
    Complex.norm_eq_one_of_pow_eq_one (hΓ₀.deg_eq c).2 (B.deg_mem _ _).1.ne'
  -- the coordinates
  let rot : B.End → ℂ := fun s => if h : B.IsLowerEnd s then η ⟨s, h⟩ else 1
  have hrot : ∀ s, ‖rot s‖ = 1 := fun s => by
    by_cases h : B.IsLowerEnd s <;> simp [rot, h, hη]
  have hrot0 : ∀ s, rot s ≠ 0 := fun s h => by simpa [h] using hrot s
  let e : B.End → OpenPartialHomeomorph (Σ S, B.carrier S) ℂ := fun s =>
    ((B.chart s.1 s.2).lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := s.1))).transHomeomorph
      (affineHomeomorph 0 (hrot0 s))
  have hesymm : ∀ s u, (e s).symm u = ⟨s.1, (B.chart s.1 s.2).symm ((rot s)⁻¹ * u)⟩ := fun s u => by
    change ((B.chart s.1 s.2).lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := s.1))).symm
      ((rot s)⁻¹ * (-0 + u)) = _
    rw [neg_zero, zero_add]
    rfl
  have hnorm : ∀ s (u : ℂ), ‖(rot s)⁻¹ * u‖ = ‖u‖ := fun s u => by simp [hrot s]
  have hball : ∀ s (r : ℝ) (x : Σ S, B.carrier S), x ∈ (e s).symm '' closedBall 0 r ↔
      ∃ v, ‖v‖ ≤ r ∧ (⟨s.1, (B.chart s.1 s.2).symm v⟩ : Σ S, B.carrier S) = x := by
    intro s r x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(rot s)⁻¹ * u, (hnorm s u).le.trans (mem_closedBall_zero_iff.1 hu), (hesymm s u).symm⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨rot s * v, mem_closedBall_zero_iff.2 (by simp [hrot s, hv]), ?_⟩
      rw [hesymm, inv_mul_cancel_left₀ (hrot0 s)]
  have he : ∀ s, e s ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Σ S, B.carrier S) ∧
      (e s).target = ball 0 1 := fun s => by
    refine ⟨transHomeomorph_affine_mem_maximalAtlas
      (lift_sigmaMk_mem_maximalAtlas (B.chart_mem s.1 s.2).1) 0 _, ?_⟩
    ext u
    change (rot s)⁻¹ * (-0 + u) ∈ (B.chart s.1 s.2).target ↔ _
    rw [(B.chart_mem s.1 s.2).2, neg_zero, zero_add, mem_ball_zero_iff, mem_ball_zero_iff, hnorm]
  have hsrc : ∀ s, (e s).source = Sigma.mk s.1 '' (B.chart s.1 s.2).source := fun _ => rfl
  have hed : Pairwise (Disjoint on fun s => (e s).source) := by
    rintro ⟨S, b⟩ ⟨S', b'⟩ hne
    simp only [onFun, hsrc]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨rfl, hxy'⟩ := Sigma.mk.inj_iff.1 hxy
    obtain rfl := eq_of_heq hxy'
    exact Set.disjoint_left.1 (B.chart_disjoint S' fun h => hne (by rw [h])) hx hy
  -- the nodes and the marks
  have := Fintype.ofFinite {s // B.IsLowerEnd s}
  let q := (Fintype.equivFin {s // B.IsLowerEnd s}).symm
  let σ : (Fin (Fintype.card {s // B.IsLowerEnd s}) × Bool) ⊕ Fin n → B.End :=
    Sum.elim (fun kb => if kb.2 then (q kb.1).1 else (π (q kb.1)).1) mk
  have hσ : Injective σ := by
    have hul : ∀ (c : {s // B.IsLowerEnd s}) (u : {s // B.IsUpperEnd s}), c.1 ≠ u.1 :=
      fun c u h => IsUpperEnd.not_isLowerEnd B u.2 (h ▸ c.2)
    rintro (⟨k, _ | _⟩ | i) (⟨k', _ | _⟩ | i') h <;>
      simp only [σ, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false] at h
    · rw [q.injective (π.injective (Subtype.ext h))]
    · exact absurd h.symm (hul _ _)
    · exact absurd (h ▸ (π (q k)).2) (hΓ₀.mark_eq i').1
    · exact absurd h (hul _ _)
    · rw [q.injective (Subtype.ext h)]
    · exact absurd (h ▸ (q k).2) (hΓ₀.mark_eq i').2.1
    · exact absurd (h ▸ (π (q k')).2) (hΓ₀.mark_eq i).1
    · exact absurd (h ▸ (q k').2) (hΓ₀.mark_eq i).2.1
    · rw [(D a₀).injective_mark (((hΓ₀.mark_eq i).2.2.symm.trans
        (congrArg (fun s => Γ₀ s 0) h)).trans (hΓ₀.mark_eq i').2.2)]
  have hcap : ∀ s ∉ range (σ ∘ Sum.inl), ¬B.IsUpperEnd s ∧ ¬B.IsLowerEnd s := fun s hs =>
    ⟨fun h => hs ⟨(q.symm (π.symm ⟨s, h⟩), false), by simp [σ]⟩,
      fun h => hs ⟨(q.symm ⟨s, h⟩, true), by simp [σ]⟩⟩
  have hcentre : ∀ s t, (e s).symm 0 = (e t).symm 0 → s = t := fun s t h =>
    by_contra fun hne => Set.disjoint_left.1 (hed hne)
      ((e s).map_target ((he s).2.symm ▸ mem_ball_self one_pos))
      (h ▸ (e t).map_target ((he t).2.symm ▸ mem_ball_self one_pos))
  let C : NodalCurve n :=
    { carrier := Σ S, B.carrier S
      topologicalSpace := inferInstance
      chartedSpace := inferInstance
      riemannSurface := inferInstance
      compactSpace := inferInstance
      nodes := Fintype.card {s // B.IsLowerEnd s}
      node := fun k => ((e (σ (.inl (k, false)))).symm 0, (e (σ (.inl (k, true)))).symm 0)
      mark := fun i => (e (σ (.inr i))).symm 0
      injective_branch := by
        rintro ⟨k, _ | _⟩ ⟨k', _ | _⟩ h <;>
          exact Sum.inl_injective (hσ (hcentre _ _ h))
      injective_mark := fun i i' h => Sum.inr_injective (hσ (hcentre _ _ h))
      mark_ne_branch := by
        rintro i ⟨k, _ | _⟩ h <;> exact absurd (hσ (hcentre _ _ h)) (by simp) }
  refine ⟨C, fun s => shrink (e (σ s)), ?_, ?_, fun r hr ε hε => ?_⟩
  · have hp : Sum.elim C.branch C.mark = fun s => (e (σ s)).symm 0 := by
      funext s
      rcases s with ⟨k, _ | _⟩ | i <;> rfl
    rw [hp]
    exact isCoordinateSystem_shrink he hed hσ
  · change _ + Fintype.card {s // B.IsLowerEnd s} + 1 = _
    rw [← Nat.card_eq_fintype_card]
    exact hgenus
  have hmaps := eventually_all.2 fun S : Body l z => B.eventually_map S ε hε
  have hlong : ∀ᶠ a in l, ∀ k : Fin C.nodes,
      16 / 9 * B.endModulus (π (q k)).1 a < min r (2 / 3) ^ 4 := eventually_all.2 fun k => by
    have h := (B.tendsto_endModulus hz (π (q k)).2).const_mul (16 / 9 : ℝ)
    rw [mul_zero] at h
    exact h.eventually_lt_const (pow_pos (lt_min hr.1 (by norm_num)) 4)
  filter_upwards [hev, hmaps, hlong, eventually_isSeparated hz hm hδ hδ' hsep d]
    with a ⟨Γ, hΓ⟩ hB hlong hD
  let h : (Σ S, B.carrier S) → (D a).carrier := fun x => (B.map x.1 a x.2 : (D a).carrier)
  have hsub : ∀ (x : Σ S, B.carrier S), (∀ s, x ∉ (e s).symm '' closedBall 0 (1 / 4)) →
      ∀ b, x.2 ∉ (B.chart x.1 b).symm '' closedBall 0 (1 / 4) := by
    rintro ⟨S, y⟩ hx b ⟨v, hv, hvy⟩
    exact hx ⟨S, b⟩
      ((hball ⟨S, b⟩ _ _).2 ⟨v, mem_closedBall_zero_iff.1 hv, congrArg (Sigma.mk S) hvy⟩)
  have hUo : ∀ S, IsOpen {y : B.carrier S | ∀ b, y ∉ (B.chart S b).symm '' closedBall 0 (1 / 4)} :=
    fun S => by
      simp only [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun b => (((isCompact_closedBall _ _).image_of_continuousOn
        ((B.chart S b).continuousOn_symm.mono ?_)).isClosed).isOpen_compl
      rw [(B.chart_mem S b).2]
      exact closedBall_subset_ball (by norm_num)
  have hloc : ∀ x ∈ {x | ∀ s, x ∉ (e s).symm '' closedBall 0 (1 / 4)},
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h x ∧ HasDilatationLE h {x} ε := by
    rintro ⟨S, y⟩ hx
    obtain ⟨-, hC1, hdil, -⟩ := hB S
    have hy : y ∈ {y : B.carrier S | ∀ b, y ∉ (B.chart S b).symm '' closedBall 0 (1 / 4)} :=
      hsub ⟨S, y⟩ hx
    exact contMDiffAt_and_hasDilatationLE_sigmaMk (f := h)
      (hC1.contMDiffAt ((hUo S).mem_nhds hy))
      fun y' hy' L hL => hdil y' (by rw [hy']; exact hy) L hL
  have hbody : ∀ x ∈ (⋃ s, (e s).source)ᶜ, x.2 ∈ (⋃ b, (B.chart x.1 b).source)ᶜ := by
    rintro ⟨S, y⟩ hx hy
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    exact hx (mem_iUnion.2 ⟨⟨S, b⟩, hsrc ⟨S, b⟩ ▸ mem_image_of_mem _ hb⟩)
  have himage : ∀ x ∈ (⋃ s, (e s).source)ᶜ,
      h x ∉ P a ∧ f a (h x) ∈ body l z δ x.1.1 a := fun x hx =>
    (hB x.1).2.2.2.subset (mem_image_of_mem (fun y => (B.map x.1 a y : (D a).carrier)) (hbody x hx))
  have hnot : ∀ s, ¬B.IsLowerEnd s → Disjoint (h '' (⋃ s, (e s).source)ᶜ)
      (Γ s '' B.endDomain s a) := fun s hs => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨u, hu, hux⟩
    rcases hΓ.notMem_body s hs u hu x.1 with h1 | h1 <;> rw [hux] at h1
    exacts [(himage x hx).1 h1, h1 (himage x hx).2]
  have hA : ∀ k, ¬B.IsLowerEnd (π (q k)).1 := fun k =>
    IsUpperEnd.not_isLowerEnd B (π (q k)).2
  have hring : ∀ k, ring (B.endModulus (π (q k)).1 a) 1 = B.endDomain (π (q k)).1 a := fun k =>
    (B.endDomain_eq_ring (π (q k)).2 a).symm
  have hdisc : ∀ s : {s // s ∉ range (σ ∘ Sum.inl)}, ball (0 : ℂ) 1 = B.endDomain s.1 a :=
    fun s => (B.endDomain_cap (hcap s.1 s.2).1 a).symm
  have hrotnot : ∀ s, ¬B.IsLowerEnd s → rot s = 1 := fun s hs => dif_neg hs
  refine isNearlyWithin_of_ends he hed hσ (hf.nodes_eq a) hε.le (h := h)
    (fun x hx => (hloc x hx).1.contMDiffWithinAt) (fun x hx L hL => (hloc x hx).2 x rfl L hL) ?_
    (fun k => Γ (π (q k)).1) (fun k => B.endModulus (π (q k)).1 a)
    (fun k => B.endModulus_mem hδ hz hD (π (q k)).2)
    (fun k u hu => hΓ.regular _ (hA k) u (hring k ▸ hu))
    (fun k => hring k ▸ hΓ.injOn _ (hA k)) ?_ ?_ (fun s => Γ s.1)
    (fun s u hu => hΓ.regular _ (hcap s.1 s.2).2 u (hdisc s ▸ hu))
    (fun s => hdisc s ▸ hΓ.injOn _ (hcap s.1 s.2).2)
    (fun s i hsi => by rw [← hsi]; exact (hΓ.mark_eq i).2.2) ?_ ?_ ?_ ?_ hr hlong
  · intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := himage x hx
    obtain ⟨hy1, hy2⟩ := himage y hy
    rw [hxy] at hx2
    obtain ⟨S, x'⟩ := x
    obtain ⟨S', y'⟩ := y
    obtain rfl : S' = S :=
      Subtype.ext ((hD.owner S.1 S.2.1 S.2.2 _ (Or.inl hx2)).2.1 S'.1 S'.2.1 S'.2.2 (Or.inl hy2))
    have hsub' : (⋃ b, (B.chart S' b).source)ᶜ ⊆ (⋃ b, (B.chart S' b).symm ''
        {u | ‖u‖ < 1 ∧ ‖u‖ ^ B.deg S' b ≤ bodyRadius d})ᶜ := by
      refine compl_subset_compl.2 (iUnion_mono fun b => ?_)
      rintro _ ⟨u, hu, rfl⟩
      exact (B.chart S' b).map_target ((B.chart_mem S' b).2.symm ▸ mem_ball_zero_iff.2 hu.1)
    exact congrArg (Sigma.mk S') ((hB S').1.injOn (hsub' (hbody ⟨S', x'⟩ hx))
      (hsub' (hbody ⟨S', y'⟩ hy)) (Subtype.val_injective hxy))
  · intro k u hu
    change h ((e (π (q k)).1).symm u) = _
    rw [hesymm, hrotnot _ (hA k), inv_one, one_mul]
    exact hΓ.map_eq _ (hA k) u hu
  · intro k u hu
    change h ((e (q k).1).symm u) = _
    rw [hesymm]
    refine (hΓ.map_eq_lower (q k) _ ?_).trans ?_
    · simpa only [ring, mem_ofPred, hnorm] using hu
    · simp only [rot, dif_pos (q k).2]
      rw [mul_inv_cancel_left₀ fun h0 => by simpa [h0] using hη (q k)]
  · intro s u hu
    rw [hesymm, hrotnot _ (hcap s.1 s.2).2, inv_one, one_mul]
    exact hΓ.map_eq _ (hcap s.1 s.2).2 u hu
  · have key : ∀ c : Fin C.nodes ⊕ {s // s ∉ range (σ ∘ Sum.inl)},
        ∃ s, ¬B.IsLowerEnd s ∧ Sum.elim (fun k => (π (q k)).1) (fun t => t.1) c = s :=
      fun c => ⟨_, by rcases c with k | t; exacts [hA k, (hcap t.1 t.2).2], rfl⟩
    have hinj : Injective (Sum.elim (fun k : Fin C.nodes => (π (q k)).1)
        fun t : {s // s ∉ range (σ ∘ Sum.inl)} => t.1) :=
      (Subtype.val_injective.comp (π.injective.comp q.injective)).sumElim Subtype.val_injective
        fun k t h => (hcap t.1 t.2).1 (h ▸ (π (q k)).2)
    intro c c' hcc
    obtain ⟨s, hs, rfl⟩ := key c
    obtain ⟨s', hs', rfl⟩ := key c'
    have hdis := hΓ.disjoint _ _ hs hs' (hinj.ne hcc)
    rcases c with k | t <;> rcases c' with k' | t' <;>
      simp only [onFun, Sum.elim_inl, Sum.elim_inr, hring, ← hdisc] at hdis ⊢ <;> exact hdis
  · rintro (k | t)
    · simp only [Sum.elim_inl, hring]
      exact hnot _ (hA k)
    · simpa only [Sum.elim_inr, ← hdisc] using hnot _ (hcap t.1 t.2).2
  · refine eq_univ_of_forall fun y => ?_
    rcases hΓ.cover y with ⟨S, hyP, hyS⟩ | ⟨s, hs, hy⟩
    · obtain ⟨x, hx, rfl⟩ := (hB S).2.2.2.symm.subset
        (show y ∈ {y | y ∉ P a ∧ f a y ∈ body l z δ S.1 a} from ⟨hyP, hyS⟩)
      refine Or.inl (Or.inl ⟨⟨S, x⟩, fun hx' => ?_, rfl⟩)
      obtain ⟨⟨S', b⟩, hb⟩ := mem_iUnion.1 hx'
      rw [hsrc] at hb
      obtain ⟨y', hy', hyx⟩ := hb
      obtain ⟨rfl, hyx'⟩ := Sigma.mk.inj_iff.1 hyx
      obtain rfl := eq_of_heq hyx'
      exact hx (mem_iUnion.2 ⟨b, hy'⟩)
    · by_cases hu : B.IsUpperEnd s
      · refine Or.inl (Or.inr (mem_iUnion.2 ⟨q.symm (π.symm ⟨s, hu⟩), ?_⟩))
        simpa [B.endDomain_eq_ring hu] using hy
      · have hns : s ∉ range (σ ∘ Sum.inl) := by
          rintro ⟨⟨k, _ | _⟩, rfl⟩
          exacts [hu (π (q k)).2, hs (q k).2]
        refine Or.inr (mem_iUnion.2 ⟨⟨s, hns⟩, ?_⟩)
        rwa [B.endDomain_cap hu a] at hy

end ClusterBodies

/-- **The nodal limit of a branched family.**  If the branch values are eventually distinct and
those of the marks are constantly labelled, there are a nodal curve of genus `g` and coordinates
near which the members eventually are. -/
theorem IsBranchedFamily.exists_nodalLimit (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) (lab : Fin n → Fin m)
    (hlab : ∀ᶠ a in l, ∀ i, f a ((D a).mark i) = z (lab i) a) :
    ∃ (C : NodalCurve n) (z' : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ),
      IsCoordinateSystem (Sum.elim C.branch C.mark) z' ∧
      (∑ᶠ K : ConnectedComponents C.carrier, Surface.genus {x // ConnectedComponents.mk x = K}) +
          C.nodes + 1 = g + Nat.card (ConnectedComponents C.carrier) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ a in l, ∃ h : C.carrier → (D a).carrier,
        IsNearlyWithinBy z' r ε (D a) h ∧
          ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((z' s).symm '' ring r (1 / 2)) := by
  obtain ⟨δ, hδ, hδ', hsep⟩ := exists_separation (l := l) (z := z)
  obtain ⟨B⟩ := hf.nonempty_clusterBodies hz hδ hδ' hsep
  obtain ⟨π, η, mk, hev⟩ := hf.exists_treePieces hz hm hδ hδ' hsep B lab hlab
  exact B.exists_nodalCurve hf hz hm hδ hδ' hsep hev
    (hf.genus_count_of_clusterBodies hz hm hδ hδ' hsep B π)

end StableMappingClass.Moduli
