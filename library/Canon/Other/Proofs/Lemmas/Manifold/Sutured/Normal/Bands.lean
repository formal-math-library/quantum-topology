import Canon.Other.Proofs.Lemmas.Floer.Heegaard.DiscSystem
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Bands

/-!
# The bands of the suture function

The band `|sign| ≤ 1` about the filled sutures is a family of bands. The closure of a component of
the edge outside it is the part of its core in a component off the filled sutures, and it has a
boundary circle for each side of a suture towards that component.

## Main results

* `Canon.Sutured.Piece.exists_isBands_sign`
* `Canon.Sutured.Piece.exists_bands_of_component`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] (P : Piece N)

/-- The band about the filled sutures is a family of bands, each an open part of the band of all
the sutures. -/
theorem exists_isBands_sign : ∃ b : P.filledCircles → Circle × ℝ → N, P.IsBands b ∧
    (∀ C z, ∀ t ∈ Icc (-1 : ℝ) 1, P.sign (b C (z, t)) = t) ∧
    P.filledBand 1 = ⋃ C, b C '' (univ ×ˢ Icc (-1) 1) ∧
    ∀ C, ∃ O, IsOpen O ∧ O ∩ {z ∈ P.edge | |P.sign z| ≤ 1} = b C '' (univ ×ˢ Icc (-1) 1) := by
  obtain ⟨e, hes, he0⟩ := P.exists_band
  have := isCompact_iff_compactSpace.1 P.isCompact_sutures
  have := P.hasArcs_sutures.locallyConnectedSpace
  choose r hr hrC using fun C : P.filledCircles => C.2
  have hS : ∀ C : P.filledCircles, (C : Set N) = connectedComponentIn P.sutures (r C) := fun C =>
    (hrC C).symm.trans (connectedComponentIn_filled (hr C))
  choose ψ hψ using fun C : P.filledCircles => (⟨(P.nonempty_homeomorph_circle_of_mem_sutures
    (P.filled_subset (hr C))).some.symm.trans (Homeomorph.setCongr (hS C).symm), trivial⟩ :
      ∃ _ : Circle ≃ₜ (C : Set N), True)
  have hCS : ∀ C : P.filledCircles, (C : Set N) ⊆ P.sutures := fun C =>
    (filledCircle_subset C).trans P.filled_subset
  let q : ∀ _ : P.filledCircles, Circle × ℝ → P.sutures × Icc (-1 : ℝ) 1 := fun C p =>
    (⟨ψ C p.1, hCS C (ψ C p.1).2⟩, projIcc (-1) 1 (by norm_num) p.2)
  let b : P.filledCircles → Circle × ℝ → N := fun C p => e (q C p)
  have hbc : ∀ C, Continuous (b C) := fun C => continuous_subtype_val.comp
    (e.continuous.comp (((continuous_subtype_val.comp ((ψ C).continuous.comp continuous_fst)
      ).subtype_mk _).prodMk (continuous_projIcc.comp continuous_snd)))
  have hq : ∀ C {p : Circle × ℝ}, p.2 ∈ Icc (-1 : ℝ) 1 → ((q C p).2 : ℝ) = p.2 := fun C p hp => by
    simp [q, projIcc_of_mem _ hp]
  have hsign : ∀ C z, ∀ t ∈ Icc (-1 : ℝ) 1, P.sign (b C (z, t)) = t := fun C z t ht =>
    (hes _).trans (hq C ht)
  have himg : ∀ C (s : Set ℝ), s ⊆ Icc (-1 : ℝ) 1 →
      b C '' (univ ×ˢ s) = Subtype.val '' (e '' {x | (x.1 : N) ∈ (C : Set N) ∧ (x.2 : ℝ) ∈ s}) := by
    intro C s hs
    ext y
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨e (q C p), ⟨_, ⟨(ψ C p.1).2, (hq C (hs hp)).symm ▸ hp⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
      refine ⟨((ψ C).symm ⟨x, hx⟩, t), ⟨trivial, ht⟩, congrArg (fun w => (e w : N)) ?_⟩
      exact Prod.ext (Subtype.ext (by simp [q])) (Subtype.ext (hq C (hs ht)))
  have hclop : ∀ C : P.filledCircles,
      IsOpen {x : P.sutures × Icc (-1 : ℝ) 1 | (x.1 : N) ∈ (C : Set N)} := fun C => by
    have : {x : P.sutures | (x : N) ∈ (C : Set N)} =
        connectedComponent ⟨r C, P.filled_subset (hr C)⟩ := by
      ext x
      show (x : N) ∈ (C : Set N) ↔ _
      rw [hS C, connectedComponentIn_eq_image (show r C ∈ P.sutures from P.filled_subset (hr C))]
      exact Subtype.val_injective.mem_set_image
    exact (this ▸ isOpen_connectedComponent).preimage continuous_fst
  have hO : ∀ C, ∃ O, IsOpen O ∧
      O ∩ {z ∈ P.edge | |P.sign z| ≤ 1} = b C '' (univ ×ˢ Icc (-1) 1) := fun C => by
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (e.isOpenMap _ (hclop C))
    refine ⟨O, hO, ?_⟩
    rw [himg C _ subset_rfl, inter_comm]
    refine (Subtype.image_preimage_coe _ O).symm.trans ?_
    refine (congrArg (image Subtype.val) hOe).trans ?_
    congr 2
    ext x
    simp only [mem_ofPred_eq]
    exact ⟨fun h => ⟨h, x.2.2⟩, And.left⟩
  have hb : P.IsBands b := by
    refine ⟨fun C => (hbc C).continuousOn, fun C p hp p' hp' h => ?_,
      fun C p _ => (e (q C p)).2.1, fun C => ?_, fun C z t ht => by rw [hsign C z t ht],
      fun C D hCD => disjoint_left.2 ?_, fun C => ?_⟩
    · have h' := Prod.ext_iff.1 (e.injective (Subtype.ext h))
      refine Prod.ext ((ψ C).injective (Subtype.ext
        (congrArg (fun x : P.sutures => (x : N)) h'.1 :))) ?_
      rw [← hq C hp.2, ← hq C hp'.2]
      exact congrArg Subtype.val h'.2
    · rw [himg C {0} (by norm_num)]
      ext y
      constructor
      · rintro ⟨_, ⟨⟨x, ⟨t, ht⟩⟩, ⟨hx, rfl⟩, rfl⟩, rfl⟩
        exact (he0 x).symm ▸ hx
      · intro hy
        exact ⟨_, ⟨(⟨y, hCS C hy⟩, ⟨0, by norm_num⟩), ⟨hy, rfl⟩, rfl⟩, he0 _⟩
    · rintro _ ⟨p, -, rfl⟩ ⟨p', -, h⟩
      refine hCD ?_
      have h' := congrArg (fun x : P.sutures × Icc (-1 : ℝ) 1 => (x.1 : N))
        (e.injective (Subtype.ext h))
      change (ψ D p'.1 : N) = ψ C p.1 at h'
      have h₁ : (ψ C p.1 : N) ∈ connectedComponentIn P.sutures (r C) := hS C ▸ (ψ C p.1).2
      have h₂ : (ψ C p.1 : N) ∈ connectedComponentIn P.sutures (r D) := hS D ▸ h' ▸ (ψ D p'.1).2
      exact Subtype.ext (by rw [hS C, hS D, connectedComponentIn_eq h₁, connectedComponentIn_eq h₂])
    · obtain ⟨O, hO, hOb⟩ := hO C
      refine isOpen_induced_iff.2 ⟨O ∩ {z | |P.sign z| < 1},
        hO.inter (isOpen_lt P.continuous_sign.abs continuous_const), Set.ext fun x => ?_⟩
      constructor
      · rintro ⟨hxO, hx⟩
        obtain ⟨p, hp, hpx⟩ := hOb.subset ⟨hxO, x.2, le_of_lt hx⟩
        refine ⟨p, ⟨trivial, ?_⟩, hpx⟩
        have hx' : |P.sign (b C p)| < 1 := hpx.symm ▸ hx
        rw [hsign C p.1 p.2 hp.2, abs_lt] at hx'
        exact hx'
      · rintro ⟨p, hp, hpx⟩
        refine ⟨(hOb.superset ⟨p, ⟨trivial, Ioo_subset_Icc_self hp.2⟩, hpx⟩).1, ?_⟩
        show |P.sign x| < 1
        rw [← hpx, hsign C p.1 p.2 (Ioo_subset_Icc_self hp.2), abs_lt]
        exact hp.2
  refine ⟨b, hb, hsign, ?_, hO⟩
  -- each component of the band at a filled suture is one of these
  have hband : ∀ C, b C '' (univ ×ˢ Icc (-1) 1) ⊆ {z ∈ P.edge | |P.sign z| ≤ 1} := fun C => by
    rintro _ ⟨p, hp, rfl⟩
    exact (e (q C p)).2
  have hconn : ∀ C, IsPreconnected (b C '' (univ ×ˢ Icc (-1) 1)) := fun C =>
    (isPreconnected_univ.prod isPreconnected_Icc).image _ (hbc C).continuousOn
  refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, hy⟩
    let C : P.filledCircles := ⟨_, mem_image_of_mem _ hx⟩
    obtain ⟨O, hO, hOb⟩ := hO C
    refine mem_iUnion.2 ⟨C, hOb.subset ⟨?_, connectedComponentIn_subset _ _ hy⟩⟩
    have hxC : x ∈ b C '' (univ ×ˢ Icc (-1) 1) :=
      image_mono
        (prod_mono_right (by norm_num)) ((hb.zero C).superset (mem_connectedComponentIn hx))
    have hcl : IsClosed (b C '' (univ ×ˢ Icc (-1) 1)) :=
      ((isCompact_univ.prod isCompact_Icc).image (hbc C)).isClosed
    by_contra hyO
    obtain ⟨w, hw, hwC, hwO⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      _ Oᶜ hcl hO.isClosed_compl
      (fun w hw => (em (w ∈ O)).imp
        (fun h => hOb.subset ⟨h, connectedComponentIn_subset _ _ hw⟩) id)
      ⟨x, mem_connectedComponentIn (hband C hxC), hxC⟩ ⟨y, hy, hyO⟩
    exact hwO (hOb.superset hwC).1
  · obtain ⟨C, hC⟩ := mem_iUnion.1 hy
    refine ⟨r C, hr C, (hconn C).subset_connectedComponentIn ?_ (hband C) hC⟩
    exact image_mono (prod_mono_right (by norm_num))
      ((hb.zero C).superset (hrC C ▸ mem_connectedComponentIn (hr C)))

omit [T2Space N] in
/-- Near a boundary circle of the band the core is the closure of a connected part of the edge
outside the band. -/
private theorem exists_nhds_rim {b : P.filledCircles → Circle × ℝ → N} (hb : P.IsBands b)
    (hsign : ∀ C z, ∀ t ∈ Icc (-1 : ℝ) 1, P.sign (b C (z, t)) = t)
    (hfB : P.filledBand 1 = ⋃ C, b C '' (univ ×ˢ Icc (-1) 1))
    (hO : ∀ C, ∃ O, IsOpen O ∧ O ∩ {z ∈ P.edge | |P.sign z| ≤ 1} = b C '' (univ ×ˢ Icc (-1) 1))
    (C : P.filledCircles) (σ : Bool) (z : Circle) :
    ∃ O, IsOpen O ∧ b C (z, sideSign σ) ∈ O ∧ ∃ V, IsPreconnected V ∧ V ⊆ P.edge \ P.filledBand 1 ∧
      O ∩ (P.edge \ P.filledBand 1) ⊆ V ∧ O ∩ P.bandCore b ⊆ closure V := by
  set q := b C (z, sideSign σ)
  have hqe : P.height q = 0 := hb.mapsTo C ⟨trivial, sideSign_mem σ⟩
  have hqs : P.sign q = sideSign σ := hsign C z _ (sideSign_mem σ)
  have hσ : sideSign σ * sideSign σ = 1 := by cases σ <;> simp [sideSign]
  obtain ⟨e, hqe', he⟩ := exists_submersionChart
    (P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign)
    (P.transverse q hqe (by rw [hqs]; cases σ <;> simp [sideSign])) (k := 1) (by simp)
  obtain ⟨U, hU, hUb⟩ := hO C
  have hqU : q ∈ U := (hUb.superset ⟨(z, sideSign σ), ⟨trivial, sideSign_mem σ⟩, rfl⟩).1
  have hev : ∀ᶠ w in 𝓝 (e q), w ∈ e.target ∧ e.symm w ∈ U ∧ 0 < sideSign σ * w.1.2 := by
    refine (e.open_target.eventually_mem (e.map_source hqe')).and (Eventually.and ?_ ?_)
    · exact (e.continuousAt_symm (e.map_source hqe')).preimage_mem_nhds
        (hU.mem_nhds (by rwa [e.left_inv hqe']))
    · refine (isOpen_lt continuous_const (continuous_const.mul
        (continuous_snd.comp continuous_fst))).eventually_mem ?_
      show 0 < sideSign σ * (e q).1.2
      rw [he q hqe', hqs, hσ]
      exact one_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set D := Metric.ball (e q) ε ∩ {w | w.1.1 = 0 ∧ 1 < sideSign σ * w.1.2}
  have hD : Convex ℝ D := by
    refine (convex_ball _ _).inter (Convex.inter ?_ ?_)
    · exact (convex_singleton (0 : ℝ)).linear_preimage
        ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 1))))
    · exact (convex_Ioi (1 : ℝ)).linear_preimage (sideSign σ •
        (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 1))))
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e q) ε,
    e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hqe', Metric.mem_ball_self hε⟩,
    e.symm '' D, hD.isPreconnected.image _ (e.continuousOn_symm.mono fun w hw => (hball w hw.1).1),
    ?_, ?_, ?_⟩
  · rintro _ ⟨w, ⟨hw, hw0, hw1⟩, rfl⟩
    have hsrc := e.map_target (hball w hw).1
    have h := he _ hsrc
    rw [e.right_inv (hball w hw).1, Prod.ext_iff] at h
    refine ⟨h.1.symm.trans hw0, fun hf => ?_⟩
    obtain ⟨D, p, hp, hpw⟩ := mem_iUnion.1 (hfB.subset hf)
    have hp2 : w.1.2 = p.2 := by rw [h.2, ← hpw]; exact hsign D p.1 p.2 hp.2
    rw [hp2] at hw1
    cases σ <;> simp [sideSign] at hw1 <;> linarith [hp.2.1, hp.2.2]
  · rintro x ⟨⟨hxs, hxb⟩, hxe, hxB⟩
    refine ⟨e x, ⟨hxb, ?_⟩, e.left_inv hxs⟩
    have h := hball (e x) hxb
    rw [he x hxs] at h
    rw [mem_ofPred_eq, he x hxs]
    refine ⟨hxe, not_le.1 fun hle => ?_⟩
    have habs : |P.sign x| ≤ 1 := by
      rw [abs_le]
      cases σ <;> simp [sideSign] at hle h <;> constructor <;> linarith [h.2.2]
    exact hxB (hfB ▸ mem_iUnion.2 ⟨C, hUb.subset ⟨by simpa [e.left_inv hxs] using (hball _ hxb).2.1,
      hxe, habs⟩⟩)
  · rintro x ⟨⟨hxs, hxb⟩, hxc⟩
    have h := hball (e x) hxb
    have hle : 1 ≤ sideSign σ * P.sign x := not_lt.1 fun hlt => by
      have h3 := h.2.2
      rw [he x hxs] at h3
      have habs : |P.sign x| < 1 := by
        rw [abs_lt]
        cases σ <;> simp [sideSign] at hlt h3 <;> constructor <;> linarith
      obtain ⟨⟨w, u⟩, ⟨-, hu⟩, hwu⟩ :=
        hUb.subset ⟨by simpa [e.left_inv hxs] using h.2.1, hxc.1, habs.le⟩
      refine hxc.2 (mem_iUnion.2 ⟨C, (w, u), ⟨trivial, ?_⟩, hwu⟩)
      rw [← hwu, hsign C w u hu, abs_lt] at habs
      exact habs
    let c : ℝ → (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) := fun s =>
      ((0, P.sign x + sideSign σ * s), (e x).2)
    have hc0 : c 0 = e x := Prod.ext
      (by rw [he x hxs]; exact Prod.ext (hxc.1 : P.height x = 0).symm (by simp [c])) rfl
    have hev' : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ D := by
      have hcc : Continuous c := by fun_prop
      filter_upwards [nhdsWithin_le_nhds ((hcc.tendsto 0).eventually
        (Metric.isOpen_ball.eventually_mem
          (show c 0 ∈ Metric.ball (e q) ε by rw [hc0]; exact hxb))),
        self_mem_nhdsWithin] with s hs hs0
      refine ⟨hs, rfl, ?_⟩
      show 1 < sideSign σ * (P.sign x + sideSign σ * s)
      rw [mul_add, ← mul_assoc, hσ, one_mul]
      linarith [show (0 : ℝ) < s from hs0]
    refine mem_closure_of_tendsto (f := e.symm ∘ c) ?_ (hev'.mono fun s hs => mem_image_of_mem _ hs)
    have : Tendsto c (𝓝[>] 0) (𝓝 (e x)) :=
      hc0 ▸ ((show Continuous c by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := (e.continuousAt_symm (e.map_source hxs)).tendsto.comp this
    rwa [e.left_inv hxs] at h2

omit [IsManifold (𝓡 3) ∞ N] in
/-- The closure less the component consists of a circle for each side. -/
private theorem ncard_components_rim {b : P.filledCircles → Circle × ℝ → N} {y : N}
    (hb : P.IsBands b) (hsign : ∀ C z, ∀ t ∈ Icc (-1 : ℝ) 1, P.sign (b C (z, t)) = t)
    (heq : closure (connectedComponentIn (P.edge \ P.filledBand 1) y) =
      P.offFilled y ∩ P.bandCore b)
    (hKcl : ∀ x ∈ P.edge \ P.filledBand 1,
      x ∈ closure (connectedComponentIn (P.edge \ P.filledBand 1) y) →
        x ∈ connectedComponentIn (P.edge \ P.filledBand 1) y)
    (hcore : ∀ x ∈ P.bandCore b, x ∉ P.edge \ P.filledBand 1 → ∃ p : P.filledCircles × Bool,
      x ∈ b p.1 '' (univ ×ˢ {sideSign p.2}))
    (hrimS : ∀ p : P.filledCircles × Bool, ∀ x ∈ b p.1 '' (univ ×ˢ {sideSign p.2}),
      x ∉ P.edge \ P.filledBand 1) [Finite P.filledCircles] :
    (connectedComponentIn (closure (connectedComponentIn (P.edge \ P.filledBand 1) y) \
        connectedComponentIn (P.edge \ P.filledBand 1) y) ''
      (closure (connectedComponentIn (P.edge \ P.filledBand 1) y) \
        connectedComponentIn (P.edge \ P.filledBand 1) y)).ncard = (P.bandSides b y).ncard := by
  set K := connectedComponentIn (P.edge \ P.filledBand 1) y
  let rim : P.filledCircles × Bool → Set N := fun p => b p.1 '' (univ ×ˢ {sideSign p.2})
  have hclK : closure K ⊆ P.offFilled y ∩ P.bandCore b := heq.subset
  let R : P.bandSides b y → Set N := fun p => rim p.1
  have hrest : closure K \ K = ⋃ p, R p := by
    ext x
    constructor
    · rintro ⟨hx, hxK⟩
      obtain ⟨p, hp⟩ := hcore x (hclK hx).2 fun hxS => hxK (hKcl x hxS hx)
      obtain ⟨⟨z, t⟩, ⟨-, rfl : t = _⟩, rfl⟩ := id hp
      exact mem_iUnion.2 ⟨⟨p, hb.half_mem_one.1 (hclK hx).1⟩, hp⟩
    · rintro hx
      obtain ⟨⟨p, hp⟩, hxp⟩ := mem_iUnion.1 hx
      refine ⟨?_, fun h => hrimS p x hxp (connectedComponentIn_subset _ _ h)⟩
      obtain ⟨⟨z, t⟩, ⟨-, rfl : t = _⟩, rfl⟩ := id hxp
      rw [heq]
      refine ⟨hb.half_mem_one.2 hp, hb.mapsTo p.1 ⟨trivial, sideSign_mem p.2⟩, fun hU => ?_⟩
      obtain ⟨D, ⟨w, u⟩, ⟨-, hu⟩, hwu⟩ := mem_iUnion.1 hU
      have h1 := congrArg P.sign hwu
      rw [hsign D w u (Ioo_subset_Icc_self hu), hsign p.1 z _ (sideSign_mem p.2)] at h1
      subst h1
      rcases p with ⟨C', _ | _⟩ <;> simp [sideSign] at hu
  have hRd : Pairwise (Disjoint on R) := by
    rintro ⟨⟨C, σ⟩, hp⟩ ⟨⟨D, τ⟩, hq⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨z, t⟩, ⟨-, rfl : t = _⟩, rfl⟩ ⟨⟨w, u⟩, ⟨-, rfl : u = _⟩, h⟩
    obtain rfl : C = D := by_contra fun hCD => disjoint_left.1 (hb.disjoint hCD)
      ⟨(z, _), ⟨trivial, sideSign_mem σ⟩, rfl⟩ ⟨(w, _), ⟨trivial, sideSign_mem τ⟩, h⟩
    have h1 := congrArg P.sign h
    rw [hsign C w _ (sideSign_mem τ), hsign C z _ (sideSign_mem σ)] at h1
    refine hne (Subtype.ext (Prod.ext rfl ?_))
    cases σ <;> cases τ <;> first | rfl | (exfalso; simp [sideSign] at h1; linarith)
  have hne : ∀ p : P.bandSides b y, b p.1.1 (1, sideSign p.1.2) ∈ R p := fun p =>
    ⟨(1, _), ⟨trivial, rfl⟩, rfl⟩
  have hsub : ∀ p : P.bandSides b y,
      (univ : Set Circle) ×ˢ {sideSign p.1.2} ⊆ univ ×ˢ Icc (-1 : ℝ) 1 := fun p =>
    prod_mono_right (singleton_subset_iff.2 (sideSign_mem p.1.2))
  have hRc : ∀ p, IsClosed (R p) := fun p =>
    ((isCompact_univ.prod isCompact_singleton).image_of_continuousOn
      ((hb.continuousOn p.1.1).mono (hsub p))).isClosed
  have hRp : ∀ p, IsPreconnected (R p) := fun p =>
    (isPreconnected_univ.prod isPreconnected_singleton).image _
      ((hb.continuousOn p.1.1).mono (hsub p))
  have hcomp : ∀ p, ∀ x ∈ R p, connectedComponentIn (⋃ p, R p) x = R p := fun p x hx =>
    Floer.Heegaard.connectedComponentIn_iUnion_eq (P := R) hRc hRp hRd hx
  rw [hrest, show connectedComponentIn (⋃ p, R p) '' (⋃ p, R p) = range R from ?_,
    ncard_range_of_injective (show Injective R from fun p p' h => by_contra fun hpp =>
      disjoint_left.1 (hRd hpp) (hne p) (show _ ∈ R p' from h ▸ hne p)), Nat.card_coe_set_eq]
  ext Z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    exact ⟨p, (hcomp p x hp).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨p, hne p⟩, hcomp p _ (hne p)⟩

/-- The closure of a component of the edge outside the band is the part of a core in a component
off the filled sutures, and it has a boundary circle for each side towards that component. -/
theorem exists_bands_of_component {y : N} (hy : y ∈ P.edge \ P.filledBand 1) :
    ∃ b, P.IsBands b ∧
      closure (connectedComponentIn (P.edge \ P.filledBand 1) y) =
        P.offFilled y ∩ P.bandCore b ∧
      (connectedComponentIn (closure (connectedComponentIn (P.edge \ P.filledBand 1) y) \
          connectedComponentIn (P.edge \ P.filledBand 1) y) ''
        (closure (connectedComponentIn (P.edge \ P.filledBand 1) y) \
          connectedComponentIn (P.edge \ P.filledBand 1) y)).ncard =
        (P.bandSides b y).ncard := by
  obtain ⟨b, hb, hsign, hfB, hO⟩ := P.exists_isBands_sign
  have := P.finite_filledCircles.to_subtype
  set S := P.edge \ P.filledBand 1
  set K := connectedComponentIn S y
  let rim : P.filledCircles × Bool → Set N := fun p => b p.1 '' (univ ×ˢ {sideSign p.2})
  have hSW : S ⊆ P.edge \ P.filled := fun x hx => ⟨hx.1, fun h => hx.2 (hfB ▸
    mem_of_subset_of_mem (iUnion_mono fun C => image_mono (prod_mono_right Ioo_subset_Icc_self))
      (hb.filled_subset h))⟩
  have hScore : S ⊆ P.bandCore b := fun x hx => ⟨hx.1, fun h => hx.2 (hfB ▸
    mem_of_subset_of_mem (iUnion_mono fun C => image_mono (prod_mono_right Ioo_subset_Icc_self))
      h)⟩
  have hrimS : ∀ p, ∀ x ∈ rim p, x ∉ S := fun p x hx h => h.2 (hfB ▸ mem_iUnion.2
    ⟨p.1, image_mono (prod_mono_right (singleton_subset_iff.2 (sideSign_mem p.2))) hx⟩)
  have hcore : ∀ x ∈ P.bandCore b, x ∉ S → ∃ p, x ∈ rim p := by
    intro x hx hxS
    obtain ⟨C, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 (hfB.subset (not_not.1 fun h => hxS ⟨hx.1, h⟩))
    have hnot : t ∉ Ioo (-1 : ℝ) 1 := fun h => hx.2 (mem_iUnion.2 ⟨C, (z, t), ⟨trivial, h⟩, rfl⟩)
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact ⟨(C, false), (z, -1), ⟨trivial, rfl⟩, rfl⟩
    · exact ⟨(C, true), (z, 1), ⟨trivial, rfl⟩, rfl⟩
    · exact absurd h hnot
  have hnear : ∀ p, ∀ x ∈ rim p, ∃ O, IsOpen O ∧ x ∈ O ∧ ∃ V, IsPreconnected V ∧ V ⊆ S ∧
      O ∩ S ⊆ V ∧ O ∩ P.bandCore b ⊆ closure V := by
    rintro ⟨C, σ⟩ _ ⟨⟨z, t⟩, ⟨-, rfl : t = sideSign σ⟩, rfl⟩
    exact P.exists_nhds_rim hb hsign hfB hO C σ z
  have hyW : y ∈ P.edge \ P.filled := hSW hy
  have hKoff : K ⊆ P.offFilled y := connectedComponentIn_mono y hSW
  have hclK : closure K ⊆ P.offFilled y ∩ P.bandCore b :=
    hb.isCompact_inter.isClosed.closure_subset_iff.2 fun x hx =>
      ⟨hKoff hx, hScore (connectedComponentIn_subset _ _ hx)⟩
  have hKcl : ∀ x ∈ S, x ∈ closure K → x ∈ K := fun x hxS hx =>
    (isPreconnected_connectedComponentIn.subset_closure (subset_insert x K)
      (insert_subset hx subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_connectedComponentIn hy))
      (insert_subset hxS (connectedComponentIn_subset _ _)) (mem_insert _ _)
  have heq : closure K = P.offFilled y ∩ P.bandCore b := by
    set A := P.offFilled y ∩ P.bandCore b
    have : ConnectedSpace A := isConnected_iff_connectedSpace.1 (hb.isConnected_inter hyW)
    have hyA : y ∈ A := ⟨mem_connectedComponentIn hyW, hScore hy⟩
    have hop : IsOpen ((↑) ⁻¹' closure K : Set A) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro ⟨x, hxA⟩ (hx : x ∈ closure K)
      by_cases hxS : x ∈ S
      · have hSo : IsOpen ((↑) ⁻¹' S : Set P.edge) := by
          have hcl : IsClosed (P.filledBand 1) := hfB ▸ isClosed_iUnion_of_finite fun C =>
            ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hb.continuousOn C)).isClosed
          rw [show ((↑) ⁻¹' S : Set P.edge) = ((↑) ⁻¹' P.filledBand 1)ᶜ from
            Set.ext fun w => ⟨fun h => h.2, fun h => ⟨w.2, h⟩⟩]
          exact (hcl.preimage continuous_subtype_val).isOpen_compl
        obtain ⟨O, hO, hOK⟩ :=
          isOpen_induced_iff.1 (isOpen_connectedComponentIn_edge sdiff_subset hSo y)
        have hxO : x ∈ O := (Set.ext_iff.1 hOK ⟨x, hxS.1⟩).2 (hKcl x hxS hx)
        exact mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds hxO) fun w hw =>
          subset_closure ((Set.ext_iff.1 hOK ⟨(w : N), w.2.2.1⟩).1 hw)
      · obtain ⟨p, hp⟩ := hcore x hxA.2 hxS
        obtain ⟨O, hO, hxO, V, hV, hVS, hOV, hOc⟩ := hnear p x hp
        obtain ⟨u, huO, huK⟩ := mem_closure_iff.1 hx O hO hxO
        have hVK : V ⊆ K := fun v hv => by
          have huS := connectedComponentIn_subset _ _ huK
          rw [show K = connectedComponentIn S u from connectedComponentIn_eq huK]
          exact hV.subset_connectedComponentIn (hOV ⟨huO, huS⟩) hVS hv
        exact mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds hxO) fun w hw =>
          closure_mono hVK (hOc ⟨hw, w.2.2⟩)
    have := IsClopen.eq_univ ⟨isClosed_closure.preimage continuous_subtype_val, hop⟩
      ⟨⟨y, hyA⟩, subset_closure (mem_connectedComponentIn hy)⟩
    exact hclK.antisymm fun x hx => (Set.ext_iff.1 this ⟨x, hx⟩).2 trivial
  refine ⟨b, hb, heq, P.ncard_components_rim hb hsign heq (fun x hxS hx => hKcl x hxS hx)
    hcore hrimS⟩

end Canon.Sutured.Piece

end
