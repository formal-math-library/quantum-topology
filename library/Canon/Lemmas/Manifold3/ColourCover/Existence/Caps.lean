/-
The caps at the vertices of a triangulated closed surface are discs.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.ColourCover.Existence.Tiles
import Canon.Lemmas.Topology.LineOrCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Caps are discs

The points with coordinate `7/10` at a vertex of a triangulated closed surface form a connected
curve without end points, which is compact, so a circle, and the cap is a cone on it.

## Main results

* `Manifold3.SurfaceTiles.exists_disc_cap`.
-/

noncomputable section

open Set Topology TopManifold
open AbstractSimplicialComplex (closedFace)
open scoped unitInterval

namespace Manifold3.SurfaceTiles

variable {ι : Type} [Fintype ι] (K : AbstractSimplicialComplex ι)

/-- The curve round a vertex. -/
def linkSet (v : ι) : Set K.stdRealization := {y | (y : ι → ℝ) v = 7 / 10}

variable {K} (hK : IsTopologicalManifold 2 K.stdRealization)
  (hb : boundary 2 K.stdRealization = ∅)

/-- The link is compact. -/
theorem isCompact_linkSet (v : ι) : IsCompact (linkSet K v) :=
  (isClosed_eq (continuous_coord v) continuous_const).isCompact

include hK hb

/-- An injective continuous map of an open part of the surface into the plane is a chart. -/
theorem exists_openPartialHomeomorph {O : Set K.stdRealization} (hO : IsOpen O)
    {f : K.stdRealization → ℝ × ℝ} (hf : ContinuousOn f O) (hi : InjOn f O)
    (hne : O.Nonempty) :
    ∃ Ψ : OpenPartialHomeomorph K.stdRealization (ℝ × ℝ), Ψ.source = O ∧ EqOn Ψ f O := by
  have : Nonempty K.stdRealization := ⟨hne.some⟩
  have hopen : ∀ V ⊆ O, IsOpen V → IsOpen (f '' V) := fun V hVO hV => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph K.stdRealization (EuclideanSpace ℝ (Fin 2)),
        x ∈ Φ.source := by
      rcases hK.2.2 x with h | ⟨_, Φ, h, h0⟩
      · exact h
      · exact absurd (show x ∈ boundary 2 K.stdRealization from ⟨Φ, h, h0⟩) (by simp [hb])
    let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    let D : Set (ℝ × ℝ) := L '' (Φ '' (Φ.source ∩ V))
    have hD : IsOpen D := L.toHomeomorph.isOpenMap _
      (Φ.isOpen_image_of_subset_source (Φ.open_source.inter hV) inter_subset_left)
    let g : ℝ × ℝ → ℝ × ℝ := fun p => f (Φ.symm (L.symm p))
    have hmaps : ∀ p ∈ D, L.symm p ∈ Φ.target ∧ Φ.symm (L.symm p) ∈ V := by
      rintro _ ⟨_, ⟨z, ⟨hz, hzV⟩, rfl⟩, rfl⟩
      rw [L.symm_apply_apply, Φ.left_inv hz]
      exact ⟨Φ.map_source hz, hzV⟩
    have hgc : ContinuousOn g D :=
      hf.comp (Φ.continuousOn_symm.comp L.symm.continuous.continuousOn fun p hp => (hmaps p hp).1)
        fun p hp => hVO (hmaps p hp).2
    have hgi : InjOn g D := fun p hp q hq e => L.symm.injective
      (Φ.symm.injOn (hmaps p hp).1 (hmaps q hq).1 (hi (hVO (hmaps p hp).2) (hVO (hmaps q hq).2) e))
    refine Filter.mem_of_superset ((Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hD hgc hgi).mem_nhds
      ⟨L (Φ x), ⟨_, ⟨x, ⟨hΦ, hx⟩, rfl⟩, rfl⟩, ?_⟩) ?_
    · simp [g, Φ.left_inv hΦ]
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, (hmaps p hp).2, rfl⟩
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f O) hf ?_ hO, rfl,
    fun _ _ => rfl⟩
  intro V hV
  show IsOpen (O.domRestrict f '' V)
  rw [show O.domRestrict f '' V = f '' (Subtype.val '' V) from (image_image f Subtype.val V).symm]
  exact hopen _ (Subtype.coe_image_subset O V) (hO.isOpenMap_subtype_val V hV)

variable [DecidableEq ι]

/-- Round a vertex the link is a line. -/
theorem exists_arc_linkSet {v : ι} (y : linkSet K v) :
    ∃ g : ℝ → linkSet K v, IsOpenEmbedding g ∧ y ∈ range g := by
  have hy : (y.1 : ι → ℝ) v = 7 / 10 := y.2
  obtain ⟨O, f, hO, hyO, hf, hi, hspec⟩ := exists_planarMap hK hb (y := y.1) (v := v)
    (fun i => by
      rcases eq_or_ne i v with rfl | hiv
      · exact le_rfl
      · linarith [add_le_one y.1 hiv]) hy.le
  obtain ⟨Ψ, hΨs, hΨ⟩ := exists_openPartialHomeomorph hK hb hO hf hi ⟨_, hyO⟩
  have hsnd : ∀ z ∈ Ψ.source, (Ψ z).2 = (z : ι → ℝ) v - 7 / 10 := fun z hz => by
    rw [hΨs] at hz
    rw [hΨ hz]
    exact (hspec z hz).2.2
  rw [← hΨs] at hyO
  have hy0 : Ψ y.1 = ((Ψ y.1).1, 0) := Prod.ext rfl (by rw [hsnd _ hyO, hy, sub_self])
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ψ.open_target _ (Ψ.map_source hyO)
  let φ := OpenPartialHomeomorph.univBall (Ψ y.1).1 r
  have hφt : φ.target = Metric.ball (Ψ y.1).1 r := OpenPartialHomeomorph.univBall_target _ hr
  have hin : ∀ s : ℝ, φ s ∈ Metric.ball (Ψ y.1).1 r := fun s =>
    hφt ▸ φ.map_source (by simp [φ])
  have htgt : ∀ a ∈ Metric.ball (Ψ y.1).1 r, (a, (0 : ℝ)) ∈ Ψ.target := fun a ha => hball (by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ha ?_
    rw [show (Ψ y.1).2 = 0 from congrArg Prod.snd hy0, dist_self]
    exact hr)
  let g : ℝ → linkSet K v := fun s => ⟨Ψ.symm (φ s, 0), by
    show _ = (7 : ℝ) / 10
    have h := hsnd _ (Ψ.map_target (htgt _ (hin s)))
    rw [Ψ.right_inv (htgt _ (hin s))] at h
    linarith⟩
  have hgc : Continuous g := by
    refine (Ψ.continuousOn_symm.comp_continuous
      ((φ.continuousOn.comp_continuous continuous_id fun s => by simp [φ]).prodMk continuous_const)
      fun s => htgt _ (hin s)).subtype_mk _
  let U : Set (linkSet K v) :=
    {z | z.1 ∈ Ψ.source ∧ (Ψ z.1).1 ∈ Metric.ball (Ψ y.1).1 r}
  have hU : IsOpen U :=
    (Ψ.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_fst)).preimage
      continuous_subtype_val
  let inv : U → ℝ := fun z => φ.symm (Ψ z.1.1).1
  have hinvc : Continuous inv :=
    φ.continuousOn_symm.comp_continuous (continuous_fst.comp (Ψ.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun z => z.2.1))
      fun z => by rw [hφt]; exact z.2.2
  have hgU : ∀ s, g s ∈ U := fun s => ⟨Ψ.map_target (htgt _ (hin s)), by
    show (Ψ (Ψ.symm (φ s, 0))).1 ∈ _
    rw [Ψ.right_inv (htgt _ (hin s))]
    exact hin s⟩
  have hleft : ∀ s, inv ⟨g s, hgU s⟩ = s := fun s => by
    show φ.symm (Ψ (Ψ.symm (φ s, 0))).1 = s
    rw [Ψ.right_inv (htgt _ (hin s))]
    exact φ.left_inv (by simp [φ])
  have hright : ∀ z : U, g (inv z) = z.1 := fun z => Subtype.ext (by
    show Ψ.symm (φ (φ.symm (Ψ z.1.1).1), 0) = z.1.1
    rw [φ.right_inv (by rw [hφt]; exact z.2.2)]
    have h0 : (Ψ z.1.1).2 = 0 := by
      rw [hsnd _ z.2.1, show (z.1.1 : ι → ℝ) v = 7 / 10 from z.1.2, sub_self]
    rw [← h0]
    exact Ψ.left_inv z.2.1)
  let e : ℝ ≃ₜ U :=
    { toFun := fun s => ⟨g s, hgU s⟩
      invFun := inv
      left_inv := hleft
      right_inv := fun z => Subtype.ext (hright z)
      continuous_toFun := hgc.subtype_mk _
      continuous_invFun := hinvc }
  refine ⟨g, hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  refine ⟨inv ⟨y, hyO, Metric.mem_ball_self hr⟩, ?_⟩
  exact hright ⟨y, hyO, Metric.mem_ball_self hr⟩

omit hb in
/-- The link is connected, and not empty. -/
theorem connectedSpace_linkSet (v : ι) : ConnectedSpace (linkSet K v) := by
  classical
  let V := {c // v ≠ c ∧ ({v, c} : Finset ι) ∈ FinePattern.smallFaces K}
  -- the point of the link on an edge, and the segments between them
  let S : ι → ι → ℝ → ι → ℝ := fun c d s k => if k = v then 7 / 10 else
    if k = c then 3 / 10 - s else if k = d then s else 0
  have hSv : ∀ c d s, S c d s v = 7 / 10 := fun c d s => if_pos rfl
  have hS : ∀ c d : ι, v ≠ c → v ≠ d → c ≠ d → ({v, c, d} : Finset ι) ∈ K.faces →
      ∀ s ∈ Icc (0 : ℝ) (3 / 10), S c d s ∈ closedFace ({v, c, d} : Finset ι) := by
    intro c d hvc hvd hcd _ s hs
    have hz : ∀ k, k ∉ ({v, c, d} : Finset ι) → S c d s k = 0 := fun k hk => by
      simp only [mem_triple, not_or] at hk
      simp [S, hk.1, hk.2.1, hk.2.2]
    refine ⟨⟨fun k => ?_, ?_⟩, hz⟩
    · simp only [S]
      split_ifs <;> linarith [hs.1, hs.2]
    · rw [← Finset.sum_subset (Finset.subset_univ {v, c, d}) fun k _ => hz k,
        Finset.sum_insert (by simp [hvc, hvd]), Finset.sum_pair hcd]
      simp [S, hvc.symm, hvd.symm, hcd.symm]
      ring
  obtain ⟨t, ht, hvt, h3⟩ := FinePattern.exists_triangle_superset K hK (K.singleton_mem v)
  have hP : ∀ c : V, ∃ p : linkSet K v, ∀ k,
      (p.1 : ι → ℝ) k = if k = v then 7 / 10 else if k = c.1 then 3 / 10 else 0 := by
    rintro ⟨c, hvc, hc⟩
    let Q : ι → ℝ := fun k => if k = v then 7 / 10 else if k = c then 3 / 10 else 0
    have hQ : Q ∈ closedFace ({v, c} : Finset ι) := by
      refine ⟨⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
      · simp only [Q]
        split_ifs <;> norm_num
      · rw [← Finset.sum_subset (Finset.subset_univ {v, c}) fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [Q, hk.1, hk.2], Finset.sum_pair hvc]
        simp [Q, hvc.symm]
        norm_num
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [Q, hk.1, hk.2]
    exact ⟨⟨⟨Q, AbstractSimplicialComplex.closedFace_subset_realization K hc.1 hQ⟩, if_pos rfl⟩,
      fun _ => rfl⟩
  choose P hP using hP
  have : PreconnectedSpace (Icc (0 : ℝ) (3 / 10)) := Subtype.preconnectedSpace isPreconnected_Icc
  have hseg : ∀ (c d : V), (FinePattern.linkGraph (FinePattern.smallFaces K) v).Adj c d →
      ∃ γ : C(Icc (0 : ℝ) (3 / 10), linkSet K v), (∀ s k, (γ s).1.1 k = S c.1 d.1 s k) ∧
        γ ⟨0, by norm_num⟩ = P c ∧ γ ⟨3 / 10, by norm_num⟩ = P d := by
    rintro c d ⟨hne, hf, -⟩
    have hcd : c.1 ≠ d.1 := fun h => hne (Subtype.ext h)
    let γ : C(Icc (0 : ℝ) (3 / 10), linkSet K v) :=
      ⟨fun s => ⟨⟨S c.1 d.1 s, AbstractSimplicialComplex.closedFace_subset_realization K hf
          (hS c.1 d.1 c.2.1 d.2.1 hcd hf s s.2)⟩, hSv _ _ _⟩, by
        refine ((continuous_pi fun k => ?_).subtype_mk _).subtype_mk _
        simp only [S]
        split_ifs <;> fun_prop⟩
    refine ⟨γ, fun _ _ => rfl, ?_, ?_⟩ <;> refine Subtype.ext (Subtype.ext (funext fun k => ?_))
    · show S c.1 d.1 0 k = _
      rw [hP]
      simp only [S, sub_zero]
      split_ifs <;> rfl
    · show S c.1 d.1 (3 / 10) k = _
      rw [hP]
      simp only [S, sub_self]
      rcases eq_or_ne k v with rfl | hkv
      · simp
      rcases eq_or_ne k c.1 with rfl | hkc
      · simp [hkv, hcd]
      · simp [hkv, hkc]
  obtain ⟨a, ha, hav⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({v} : Finset ι).card < t.card by rw [h3]; norm_num)
  rw [Finset.mem_singleton] at hav
  let c₀ : V := ⟨a, Ne.symm hav, (K.isRelLowerSet_faces ht).2
    (Finset.insert_subset (hvt (Finset.mem_singleton_self v)) (Finset.singleton_subset_iff.2 ha))
    (Finset.insert_nonempty _ _), .inl (Finset.card_pair (Ne.symm hav))⟩
  have hvert : ∀ c : V, P c ∈ connectedComponent (P c₀) := fun c => by
    suffices key : ∀ {c e : V}, (FinePattern.linkGraph (FinePattern.smallFaces K) v).Walk c e →
        P c ∈ connectedComponent (P e) from
      key (FinePattern.linkGraph_preconnected_of_surface K hK v c c₀).some
    intro c e w
    induction w with
    | nil => exact mem_connectedComponent
    | @cons c d e h w ih =>
      obtain ⟨γ, -, h0, h1⟩ := hseg c d h
      refine connectedComponent_eq ih ▸ ?_
      exact (isPreconnected_range γ.continuous).subset_connectedComponent ⟨_, h1⟩ ⟨_, h0⟩
  have hall : ∀ y : linkSet K v, y ∈ connectedComponent (P c₀) := fun y => by
    have hyv : (y.1 : ι → ℝ) v = 7 / 10 := y.2
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.1.2
    obtain ⟨u, hu, hsu, hu3⟩ := FinePattern.exists_triangle_superset K hK hs
    have hvu : v ∈ u := hsu (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys
      (by rw [hyv]; norm_num))
    obtain ⟨c, d, hcd, hcd'⟩ := Finset.card_eq_two.1
      (show (u.erase v).card = 2 by rw [Finset.card_erase_of_mem hvu, hu3])
    have hc : c ∈ u.erase v := hcd' ▸ Finset.mem_insert_self c _
    have hd : d ∈ u.erase v := hcd' ▸ by simp
    rw [Finset.mem_erase] at hc hd
    have hu' : u = {v, c, d} := by rw [← Finset.insert_erase hvu, hcd']
    have hedge : ∀ i ∈ u, i ≠ v → ({v, i} : Finset ι) ∈ FinePattern.smallFaces K := fun i hi hne =>
      ⟨(K.isRelLowerSet_faces hu).2 (Finset.insert_subset hvu (Finset.singleton_subset_iff.2 hi))
        (Finset.insert_nonempty _ _), .inl (Finset.card_pair hne.symm)⟩
    let C : V := ⟨c, hc.1.symm, hedge c hc.2 hc.1⟩
    let D : V := ⟨d, hd.1.symm, hedge d hd.2 hd.1⟩
    obtain ⟨γ, hγ, h0, -⟩ := hseg C D
      ⟨fun h => hcd (congrArg Subtype.val h), hu' ▸ hu, .inr (hu' ▸ hu3)⟩
    have hout : ∀ k, k ∉ ({v, c, d} : Finset ι) → (y.1 : ι → ℝ) k = 0 := fun k hk =>
      hys.2 k fun h => hk (hu' ▸ hsu h)
    have hsum := add_add_eq_one y.1 hc.1.symm hd.1.symm hcd hout
    have hyc := nonneg y.1 c
    have hy : γ ⟨(y.1 : ι → ℝ) d, nonneg y.1 d, by linarith⟩ = y := by
      refine Subtype.ext (Subtype.ext (funext fun k => ?_))
      rw [hγ]
      simp only [S, C, D]
      split_ifs with h1 h2 h3
      · rw [h1, hyv]
      · rw [h2]; linarith
      · rw [h3]
      · exact (hout k (by simp [h1, h2, h3])).symm
    refine connectedComponent_eq (hvert C) ▸ ?_
    exact (isPreconnected_range γ.continuous).subset_connectedComponent ⟨_, h0⟩ ⟨_, hy⟩
  exact connectedSpace_iff_connectedComponent.2 ⟨P c₀, eq_univ_of_forall hall⟩

/-- **The link is a circle.** -/
theorem nonempty_homeomorph_linkSet (v : ι) : Nonempty (Circle ≃ₜ linkSet K v) := by
  have : CompactSpace (linkSet K v) := isCompact_iff_compactSpace.1 (isCompact_linkSet v)
  have := connectedSpace_linkSet hK v
  have h := OpenArc.nonempty_homeomorph_real_or_circle (X := linkSet K v)
    (exists_arc_linkSet hK hb (v := v))
  rcases h with h | h <;> obtain ⟨e⟩ := h
  · have : CompactSpace ℝ := e.compactSpace
    exact absurd this (not_compactSpace_iff.2 inferInstance)
  · exact ⟨e.symm⟩

/-- **A cap is a disc.** -/
theorem exists_disc_cap (v : ι) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 → K.stdRealization, IsEmbedding e ∧ range e = cap K v := by
  classical
  obtain ⟨γ⟩ := nonempty_homeomorph_linkSet hK hb v
  let δ : ι → ℝ := Pi.single v 1
  let F : Circle × I → ι → ℝ := fun p k => δ k + (p.2 : ℝ) * ((γ p.1).1.1 k - δ k)
  have hγv : ∀ u, (γ u).1.1 v = 7 / 10 := fun u => (γ u).2
  have hFv : ∀ p, F p v = 1 - 3 / 10 * (p.2 : ℝ) := fun p => by
    simp only [F, δ, Pi.single_eq_same, hγv]
    ring
  have hFmem : ∀ p, F p ∈ K.stdRealization := fun p => by
    obtain ⟨s, hs, hγs⟩ := mem_iUnion₂.1 (γ p.1).1.2
    have hv : v ∈ s := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hγs
      (by rw [hγv]; norm_num)
    refine AbstractSimplicialComplex.closedFace_subset_realization K hs ?_
    have h := AbstractSimplicialComplex.convex_closedFace s
      (AbstractSimplicialComplex.single_mem_closedFace hv) hγs (sub_nonneg.2 p.2.2.2) p.2.2.1
      (sub_add_cancel _ _)
    convert h using 1
    funext k
    simp only [F, δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let G : Circle × I → K.stdRealization := fun p => ⟨F p, hFmem p⟩
  have hGc : Continuous G := by
    refine (continuous_pi fun k => continuous_const.add
      ((continuous_subtype_val.comp continuous_snd).mul (Continuous.sub ?_ continuous_const)))
      |>.subtype_mk _
    exact (continuous_coord k).comp
      (continuous_subtype_val.comp (γ.continuous.comp continuous_fst))
  let π : Circle × I → Metric.closedBall (0 : ℂ) 1 := fun p => ⟨(p.2 : ℝ) * (p.1 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg p.2.2.1]
    exact p.2.2.2⟩
  have hπc : Continuous π := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hπn : ∀ p, ‖(π p : ℂ)‖ = p.2 := fun p => by
    show ‖((p.2 : ℝ) : ℂ) * (p.1 : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg p.2.2.1]
  have hπs : Function.Surjective π := fun z => by
    rcases eq_or_ne (z : ℂ) 0 with hz | hz
    · exact ⟨(1, 0), Subtype.ext (by simp [π, hz])⟩
    · have hz' : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 hz
      refine ⟨(⟨(z : ℂ) / ‖(z : ℂ)‖, ?_⟩, ⟨‖(z : ℂ)‖, hz'.le, mem_closedBall_zero_iff.1 z.2⟩), ?_⟩
      · refine mem_sphere_zero_iff_norm.2 ?_
        rw [norm_div, Complex.norm_real, norm_norm, div_self hz'.ne']
      · refine Subtype.ext ?_
        show ((‖(z : ℂ)‖ : ℝ) : ℂ) * ((z : ℂ) / ‖(z : ℂ)‖) = z
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hz'.ne')
  have hG : ∀ p q, G p = G q ↔ π p = π q := fun p q => by
    constructor
    · intro e
      have e' := fun k => congrFun (congrArg Subtype.val e) k
      have hv := e' v
      simp only [G, hFv] at hv
      have hr : p.2 = q.2 := Subtype.ext (by linarith)
      rcases eq_or_ne (p.2 : ℝ) 0 with h0 | h0
      · exact Subtype.ext (by simp [π, ← hr, h0])
      have : γ p.1 = γ q.1 := Subtype.ext (Subtype.ext (funext fun k => by
        have := e' k
        simp only [G, F, ← hr] at this
        exact sub_left_inj.1 (mul_left_cancel₀ h0 (add_left_cancel this))))
      rw [show p = q from Prod.ext (γ.injective this) hr]
    · intro e
      have hn := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) e
      simp only [hπn] at hn
      rcases eq_or_ne (p.2 : ℝ) 0 with h0 | h0
      · exact Subtype.ext (funext fun k => by simp [G, F, ← hn, h0])
      have hu : p.1 = q.1 := Subtype.ext (by
        have e' := congrArg Subtype.val e
        simp only [π, ← hn] at e'
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) e')
      rw [show p = q from Prod.ext hu (Subtype.ext hn)]
  choose sec hsec using hπs
  let e : Metric.closedBall (0 : ℂ) 1 → K.stdRealization := fun z => G (sec z)
  have hcomp : e ∘ π = G := funext fun p => (hG _ _).2 (hsec _)
  have hec : Continuous e := by
    rw [(hπc.isClosedMap.isQuotientMap hπc fun z => ⟨_, hsec z⟩).continuous_iff, hcomp]
    exact hGc
  have hei : Function.Injective e := fun z w h => by
    rw [← hsec z, ← hsec w]
    exact (hG _ _).1 h
  refine ⟨e, (hec.isClosedEmbedding hei).isEmbedding, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    show (7 : ℝ) / 10 ≤ F (sec z) v
    rw [hFv]
    linarith [(sec z).2.2.2]
  · intro y (hy : (7 : ℝ) / 10 ≤ (y : ι → ℝ) v)
    obtain ⟨p, rfl⟩ : ∃ p, G p = y := by
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
      have hvs : v ∈ s :=
        AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys (by linarith)
      rcases eq_or_ne ((y : ι → ℝ) v) 1 with h1 | h1
      · refine ⟨(1, 0), Subtype.ext (funext fun k => ?_)⟩
        show δ k + (0 : ℝ) * _ = (y : ι → ℝ) k
        rcases eq_or_ne k v with rfl | hk
        · simp [δ, h1]
        · have := add_le_one y hk
          simp only [δ, Pi.single_eq_of_ne hk, zero_mul, add_zero]
          linarith [nonneg y k]
      have hlt : (y : ι → ℝ) v < 1 := lt_of_le_of_ne
        ((Finset.single_le_sum (fun k _ => nonneg y k) (Finset.mem_univ v)).trans
          (sum_eq_one y).le) h1
      set r := (1 - (y : ι → ℝ) v) / (3 / 10) with hr
      have hr0 : 0 < r := div_pos (by linarith) (by norm_num)
      have hr1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
      let w : ι → ℝ := fun k => δ k + ((y : ι → ℝ) k - δ k) / r
      have hwv : w v = 7 / 10 := by
        simp only [w, δ, Pi.single_eq_same, hr]
        field_simp [(show (1 : ℝ) - (y : ι → ℝ) v ≠ 0 by linarith)]
        ring
      have hw : w ∈ closedFace s := by
        refine ⟨⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
        · rcases eq_or_ne k v with rfl | hk
          · rw [hwv]; norm_num
          · simp only [w, δ, Pi.single_eq_of_ne hk, sub_zero, zero_add]
            exact div_nonneg (nonneg y k) hr0.le
        · simp only [w, δ, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
            Finset.sum_pi_single', sum_eq_one]
          simp
        · have hkv : k ≠ v := fun h => hk (h ▸ hvs)
          simp [w, δ, Pi.single_eq_of_ne hkv, hys.2 k hk]
      refine ⟨(γ.symm ⟨⟨w, AbstractSimplicialComplex.closedFace_subset_realization K hs hw⟩, hwv⟩,
        ⟨r, hr0.le, hr1⟩), Subtype.ext (funext fun k => ?_)⟩
      show δ k + r * ((γ (γ.symm _)).1.1 k - δ k) = (y : ι → ℝ) k
      rw [γ.apply_symm_apply]
      simp only [w]
      field_simp
      ring
    exact ⟨π p, congrFun hcomp p⟩

end Manifold3.SurfaceTiles
