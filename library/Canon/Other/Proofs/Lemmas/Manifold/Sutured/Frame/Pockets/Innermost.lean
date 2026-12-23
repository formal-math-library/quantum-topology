import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Circles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Patches
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.HalfDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LevelArcs
import Canon.Other.Proofs.Lemmas.Topology.Plane.InnermostLeaf

/-!
# An innermost half disc in a patch

A patch of a pocket with one arc of the piece is a disc that the discs cross in disjoint arcs, the
pocket may hold discs. An innermost one beyond a given crossing cuts off a half disc of the sheet
that meets the discs only in its straight side.

## Main results

* `Canon.Sutured.Frame.IsPocket.exists_innermost_halfDisc`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Frame

/-- A component of a compact part of a set that stays off a closed set, next to which alone the set
leaves the part, is a component of the whole set. -/
private theorem connectedComponentIn_eq_of_eventually {X : Type*} [TopologicalSpace X] [T2Space X]
    {K S A : Set X} (hK : IsCompact K) (hKS : K ⊆ S) (hA : IsClosed A) {x : X} (hx : x ∈ K)
    (hd : Disjoint (connectedComponentIn K x) A)
    (hopen : ∀ y ∈ K, y ∉ A → ∀ᶠ v in 𝓝 y, v ∈ S → v ∈ K) :
    connectedComponentIn S x = connectedComponentIn K x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x hKS)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set x' : K := ⟨x, hx⟩
  have hdis : (Subtype.val ⁻¹' A : Set K) ∩
      ⋂ s : {s : Set K // IsClopen s ∧ x' ∈ s}, (s : Set K) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen, eq_empty_iff_forall_notMem]
    exact fun u hu => disjoint_left.1 hd
      ((connectedComponentIn_eq_image hx).ge (mem_image_of_mem _ hu.2)) hu.1
  obtain ⟨J, hJ⟩ := (hA.preimage continuous_subtype_val).isCompact.elim_finite_subfamily_closed _
    (fun s => s.2.1.1) hdis
  set Q : Set K := ⋂ s ∈ J, (s : Set K)
  have hQ : IsClopen Q := isClopen_biInter_finset fun s _ => s.2.1
  have hxQ : x' ∈ Q := mem_iInter₂.2 fun s _ => s.2.2
  set T : Set X := Subtype.val '' Q
  have hTc : IsClosed T := (hQ.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hev : ∀ y ∈ T, ∀ᶠ v in 𝓝 y, v ∈ S → v ∈ T := by
    rintro _ ⟨y, hy, rfl⟩
    have hyA : (y : X) ∉ A := fun h => eq_empty_iff_forall_notMem.1 hJ y ⟨h, hy⟩
    obtain ⟨O, hO, hOQ⟩ := isOpen_induced_iff.1 hQ.isOpen
    filter_upwards [hopen y y.2 hyA, hO.mem_nhds (hOQ.ge hy)] with v hv hvO hvS
    exact ⟨⟨v, hv hvS⟩, hOQ.le hvO, rfl⟩
  have hsub : connectedComponentIn S x ⊆ T := fun v hv => by
    by_contra hvT
    obtain ⟨z, hzC, hzi, hzT⟩ := isPreconnected_connectedComponentIn (interior {v | v ∈ S → v ∈ T})
      Tᶜ isOpen_interior hTc.isOpen_compl
      (fun z _ => (em (z ∈ T)).imp (fun h => mem_interior_iff_mem_nhds.2 (hev z h)) id)
      ⟨x, mem_connectedComponentIn (hKS hx), mem_interior_iff_mem_nhds.2
        (hev x ⟨x', hxQ, rfl⟩)⟩ ⟨v, hv, hvT⟩
    exact hzT ((show z ∈ S → z ∈ T from interior_subset hzi)
      (connectedComponentIn_subset _ _ hzC))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hKS hx)) (hsub.trans ?_)
  rintro _ ⟨y, -, rfl⟩
  exact y.2

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Near a point of a sheet and the discs off the cores both are read by imaginary parts. -/
private theorem eventually_sheet_iff (hφ : P.IsSheet φ) {x : N}
    (hx : x ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1}) (hneg : ∀ i, F.core i x < 0) :
    ∀ᶠ y in 𝓝 x, (y ∈ P.sheet φ ↔ 0 ≤ P.height y ∧ (φ y).im = 0) ∧
      (y ∈ discSet P F.core F.disc ↔ 0 ≤ P.height y ∧ (F.disc y).im = 0) := by
  filter_upwards [F.eventually_mem_discSet_iff hx.1, continuousAt_const.eventually_lt
    (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt
    (show (0 : ℝ) < (φ x).re by simp [show φ x = 1 from hx.2])] with y hy hre
  exact ⟨⟨fun h => ⟨h.1, by simp [show φ y = 1 from h.2]⟩,
      fun h => ⟨h.1, hφ.eq_one_of_im_eq_zero h.1 h.2 hre.le⟩⟩,
    hy.trans ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun i hi => absurd hi (hneg i).ne, h.2⟩⟩⟩

omit [T2Space N] [SigmaCompactSpace N] in
/-- Small boxes about a point of the sheet and the discs off the cores: on either side of the discs
the sheet is connected there and comes up to the point. -/
private theorem exists_sheet_box (h : F.IsTransversal φ) (hφ : P.IsSheet φ) {x : N}
    (hx : x ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1}) (hneg : ∀ i, F.core i x < 0) {U : Set N}
    (hU : U ∈ 𝓝 x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      (∀ y ∈ W, y ∈ P.sheet φ → ((F.disc y).im = 0 ↔ y ∈ discSet P F.core F.disc)) ∧
      ∀ σ : ℝ, σ ≠ 0 → IsPreconnected (W ∩ P.sheet φ ∩ {y | 0 < σ * (F.disc y).im}) ∧
        x ∈ closure (W ∩ P.sheet φ ∩ {y | 0 < σ * (F.disc y).im}) := by
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hφx : φ x = 1 := hx.2
  have hdx : F.disc x = 1 := hx.1.2
  have hpos : ∀ σ : ℝ, Convex ℝ {r : ℝ | 0 < σ * r} := fun σ =>
    convex_halfSpace_gt (LinearMap.mul ℝ ℝ σ).isLinear 0
  have hcl : ∀ σ : ℝ, σ ≠ 0 → (0 : ℝ) ∈ closure {r : ℝ | 0 < σ * r} := fun σ hσ => by
    have : Tendsto (fun t : ℝ => σ⁻¹ * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (σ⁻¹)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto this ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show 0 < σ * (σ⁻¹ * t)
    rwa [mul_inv_cancel_left₀ hσ]
  have hU' := inter_mem hU (eventually_sheet_iff hφ hx hneg)
  by_cases h0 : P.height x = 0
  · obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space (hφ.contMDiff_im.prodMk_space hd))
      (h.transverse_edge x hx.1 h0 hx.2) hU'
    refine ⟨W, hW, hxW, fun y hy => (hWU hy).1, fun y hy hys =>
      ⟨fun hd0 => (hWU hy).2.2.2 ⟨hys.1, hd0⟩, fun hyd => ((hWU hy).2.2.1 hyd).2⟩,
      fun σ hσ => ?_⟩
    have he : W ∩ P.sheet φ ∩ {y | 0 < σ * (F.disc y).im} =
        W ∩ (fun y => (P.height y, (φ y).im, (F.disc y).im)) ⁻¹'
          (Ici (0 : ℝ) ×ˢ (({0} : Set ℝ) ×ˢ {r : ℝ | 0 < σ * r})) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun ⟨⟨hy, hys⟩, hyd⟩ => ⟨hy, ((hWU hy).2.1.1 hys).1, ((hWU hy).2.1.1 hys).2, hyd⟩,
        fun ⟨hy, h1, h2, h3⟩ => ⟨⟨hy, (hWU hy).2.1.2 ⟨h1, h2⟩⟩, h3⟩⟩
    rw [he]
    obtain ⟨hc, hclos⟩ := hbox _ ((convex_Ici 0).prod ((convex_singleton (0 : ℝ)).prod (hpos σ)))
    refine ⟨hc, hclos x hxW ?_⟩
    rw [closure_prod_eq, closure_prod_eq]
    simp [h0, hφx, hdx, hcl σ hσ]
  · have h0' : 0 < P.height x := hx.1.1.1.lt_of_ne' h0
    obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
      (hφ.contMDiff_im.prodMk_space hd) (h.transverse x hx.1 hx.2)
      (inter_mem hU' ((isOpen_lt continuous_const P.continuous_height).mem_nhds h0'))
    refine ⟨W, hW, hxW, fun y hy => (hWU hy).1.1, fun y hy hys =>
      ⟨fun hd0 => (hWU hy).1.2.2.2 ⟨hys.1, hd0⟩, fun hyd => ((hWU hy).1.2.2.1 hyd).2⟩,
      fun σ hσ => ?_⟩
    have he : W ∩ P.sheet φ ∩ {y | 0 < σ * (F.disc y).im} =
        W ∩ (fun y => ((φ y).im, (F.disc y).im)) ⁻¹'
          (({0} : Set ℝ) ×ˢ {r : ℝ | 0 < σ * r}) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun ⟨⟨hy, hys⟩, hyd⟩ => ⟨hy, ((hWU hy).1.2.1.1 hys).2, hyd⟩,
        fun ⟨hy, h2, h3⟩ => ⟨⟨hy, (hWU hy).1.2.1.2
          ⟨(show 0 < P.height y from (hWU hy).2).le, h2⟩⟩, h3⟩⟩
    rw [he]
    obtain ⟨hc, hclos⟩ := hbox _ ((convex_singleton (0 : ℝ)).prod (hpos σ))
    refine ⟨hc, hclos x hxW ?_⟩
    rw [closure_prod_eq]
    simp [hφx, hdx, hcl σ hσ]

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [T2Space N] in
private theorem upper_subset : {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ closedBall (0 : ℂ) 1 := fun _ hw =>
  mem_closedBall_zero_iff.2 hw.1.le

omit [SigmaCompactSpace N] in
/-- The side of the discs on which a leaf cut off by an arc of them lies is the same all along
the arc. -/
private theorem exists_side (h : F.IsTransversal φ) (hφ : P.IsSheet φ) {f g : ℂ → N}
    (hf : IsDiscMap f) (hg : IsDiscMap g) (hsheet : f '' closedBall 0 1 ⊆ P.sheet φ)
    (hgf : g '' closedBall 0 1 ⊆ f '' closedBall 0 1) {C : Set N}
    (hCg : g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = C) (hCc : IsPreconnected C) {α : Icc (0 : ℝ) 1 ≃ₜ C}
    (hα : ∀ t, P.height (α t) = 0 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    (hCS : C ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1}) (hneg : ∀ x ∈ C, ∀ i, F.core i x < 0)
    (hin : ∀ x ∈ C, P.height x ≠ 0 → x ∈ f '' ball 0 1)
    (hlocal : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} → y ∈ C)
    (hopen : ∀ x ∈ g '' closedBall 0 1, x ∉ C →
      ∀ᶠ y in 𝓝 x, y ∈ P.sheet φ → y ∈ g '' closedBall 0 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ C, ∀ᶠ y in 𝓝 x,
      y ∈ P.sheet φ → (y ∈ g '' closedBall 0 1 ↔ 0 ≤ s * (F.disc y).im) := by
  set K' := g '' closedBall 0 1
  have hK' : IsClosed K' := hg.isCompact_image.isClosed
  have hCK : C ⊆ K' := hCg ▸ image_mono upper_subset
  -- inside it is not a neighbourhood in the sheet
  have hint : ∀ x ∈ C, P.height x ≠ 0 → ¬ ∀ᶠ y in 𝓝 x, y ∈ P.sheet φ → y ∈ K' := by
    intro x hx hx0 hev
    obtain ⟨w, hw, hwx⟩ := hin x hx hx0
    obtain ⟨z, hz, hzx⟩ := hCg.ge hx
    set ψ : ℂ → ℂ := fun v => invFunOn f (closedBall 0 1) (g v)
    have hψ : IsDiscMap ψ :=
      ⟨(continuousOn_invFunOn (isCompact_closedBall _ _) hf.continuousOn hf.injOn).comp
        hg.continuousOn fun v hv => hgf (mem_image_of_mem g hv),
        fun v hv v' hv' e => hg.injOn hv hv' (by
          replace e : invFunOn f (closedBall 0 1) (g v) = invFunOn f (closedBall 0 1) (g v') := e
          rw [← invFunOn_eq (hgf (mem_image_of_mem g hv)), e,
            invFunOn_eq (hgf (mem_image_of_mem g hv'))])⟩
    refine hψ.notMem_interior hasPlaneCharts_plane hz.1 (mem_interior_iff_mem_nhds.2 ?_)
    have hψz : ψ z = w := by
      show invFunOn f _ (g z) = w
      rw [hzx, ← hwx]
      exact hf.injOn.leftInvOn_invFunOn (ball_subset_closedBall hw)
    rw [hψz]
    have hfc : ContinuousAt f w := hf.continuousOn.continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall)
    filter_upwards [hfc.eventually (hwx.symm ▸ hev), isOpen_ball.mem_nhds hw] with v hv hvb
    obtain ⟨v', hv', e⟩ := hv (hsheet (mem_image_of_mem f (ball_subset_closedBall hvb)))
    refine ⟨v', hv', ?_⟩
    show invFunOn f _ (g v') = v
    rw [e]
    exact hf.injOn.leftInvOn_invFunOn (ball_subset_closedBall hvb)
  have hball : ∀ y ∈ g '' ball 0 1, y ∉ C := by
    rintro _ ⟨v, hv, rfl⟩ hvC
    obtain ⟨u, hu, he⟩ := hCg.ge hvC
    obtain rfl := hg.injOn (upper_subset hu) (ball_subset_closedBall hv) he
    exact (mem_ball_zero_iff.1 hv).ne hu.1
  have hside : ∀ x ∈ C, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ y in 𝓝 x,
      y ∈ P.sheet φ → (y ∈ K' ↔ 0 ≤ s * (F.disc y).im) := by
    intro x hx
    obtain ⟨W, hW, hxW, hWC, hiff, hbox⟩ := exists_sheet_box h hφ (hCS hx) (hneg x hx) (hlocal x hx)
    have hzero : ∀ y ∈ W, y ∈ P.sheet φ → (F.disc y).im = 0 → y ∈ C := fun y hy hys hd =>
      hWC hy ⟨(hiff y hy hys).1 hd, hys.2⟩
    set H : ℝ → Set N := fun σ => W ∩ P.sheet φ ∩ {y | 0 < σ * (F.disc y).im}
    have hhalf : ∀ σ : ℝ, σ ≠ 0 → H σ ⊆ K' ∨ Disjoint (H σ) K' := fun σ hσ => by
      by_contra hno
      rw [not_or, not_subset, not_disjoint_iff] at hno
      obtain ⟨⟨a, ha, haK⟩, b, hb, hbK⟩ := hno
      have hopen' : ∀ y ∈ H σ, y ∈ K' → y ∈ interior {v | v ∈ P.sheet φ → v ∈ K'} :=
        fun y hy hyK => mem_interior_iff_mem_nhds.2 (hopen y hyK fun hyC =>
          absurd hy.2 (by simp [show F.disc y = 1 from (hCS hyC).1.2]))
      obtain ⟨y, hyH, hyi, hyK⟩ := (hbox σ hσ).1 _ _ isOpen_interior hK'.isOpen_compl
        (fun y hy => (em (y ∈ K')).imp (hopen' y hy) id) ⟨b, hb, hopen' b hb hbK⟩ ⟨a, ha, haK⟩
      exact hyK ((show y ∈ P.sheet φ → y ∈ K' from interior_subset hyi) hyH.1.2)
    rcases hhalf 1 one_ne_zero with hp | hp <;> rcases hhalf (-1) (by norm_num) with hn | hn
    · exfalso
      have hall : ∀ y ∈ W, y ∈ P.sheet φ → y ∈ K' := fun y hy hys => by
        rcases lt_trichotomy (F.disc y).im 0 with hd | hd | hd
        · exact hn ⟨⟨hy, hys⟩, by simpa using hd⟩
        · exact hCK (hzero y hy hys hd)
        · exact hp ⟨⟨hy, hys⟩, by simpa using hd⟩
      -- an inner point of the arc lies in the box
      obtain ⟨t, ht⟩ := α.surjective ⟨x, hx⟩
      have hpre : IsOpen {r : Icc (0 : ℝ) 1 | (α r : N) ∈ W} :=
        hW.preimage (continuous_subtype_val.comp α.continuous)
      obtain ⟨r, hrW, hr⟩ : ∃ r : Icc (0 : ℝ) 1, (α r : N) ∈ W ∧ (r : ℝ) ∈ Ioo 0 1 := by
        have hd : Dense {r : Icc (0 : ℝ) 1 | (r : ℝ) ∈ Ioo 0 1} := fun r => by
          rw [closure_subtype,
            show {r : Icc (0 : ℝ) 1 | (r : ℝ) ∈ Ioo 0 1} = Subtype.val ⁻¹' Ioo 0 1 from rfl,
            Subtype.image_preimage_val, inter_eq_right.2 Ioo_subset_Icc_self,
            closure_Ioo zero_ne_one]
          exact r.2
        exact hd.inter_open_nonempty _ hpre ⟨t, show (α t : N) ∈ W by rw [ht]; exact hxW⟩
      refine hint (α r) (α r).2 (fun h0 => ?_) ((hW.eventually_mem hrW).mono hall)
      rcases (hα r).1 h0 with e | e
      exacts [hr.1.ne' e, hr.2.ne e]
    · refine ⟨1, .inl rfl, (hW.eventually_mem hxW).mono fun y hy hys => ⟨fun hyK => ?_, ?_⟩⟩
      · rw [one_mul]
        exact le_of_not_gt fun hd => disjoint_left.1 hn ⟨⟨hy, hys⟩, by simpa using hd⟩ hyK
      · intro hd
        rcases hd.eq_or_lt with hd | hd
        exacts [hCK (hzero y hy hys (by simpa using hd.symm)), hp ⟨⟨hy, hys⟩, hd⟩]
    · refine ⟨-1, .inr rfl, (hW.eventually_mem hxW).mono fun y hy hys => ⟨fun hyK => ?_, ?_⟩⟩
      · exact le_of_not_gt fun hd => disjoint_left.1 hp ⟨⟨hy, hys⟩, by simpa using hd⟩ hyK
      · intro hd
        rcases hd.eq_or_lt with hd | hd
        exacts [hCK (hzero y hy hys (by simpa using hd.symm)), hn ⟨⟨hy, hys⟩, hd⟩]
    · exfalso
      obtain ⟨u, hu, rfl⟩ := hCg.ge hx
      obtain ⟨y, hyW, hyb⟩ := mem_closure_iff.1 (hg.mem_closure_image_ball hu.1.le) W hW hxW
      have hyK : y ∈ K' := image_mono ball_subset_closedBall hyb
      have hys : y ∈ P.sheet φ := hsheet (hgf hyK)
      rcases lt_trichotomy (F.disc y).im 0 with hd | hd | hd
      · exact disjoint_left.1 hn ⟨⟨hyW, hys⟩, by simpa using hd⟩ hyK
      · exact hball y hyb (hzero y hyW hys hd)
      · exact disjoint_left.1 hp ⟨⟨hyW, hys⟩, by simpa using hd⟩ hyK
  -- the side is the same along the arc
  set V : ℝ → Set N := fun s => {x | ∀ᶠ y in 𝓝 x,
    y ∈ P.sheet φ → (y ∈ K' ↔ 0 ≤ s * (F.disc y).im)}
  have hV : ∀ s, IsOpen (V s) := fun s => isOpen_setOfPred_eventually_nhds
  have hboth : C ∩ (V 1 ∩ V (-1)) = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨hx, h₁, h₂⟩ => by
    obtain ⟨W, hW, hxW, hWU, -, hbox⟩ := exists_sheet_box h hφ (hCS hx) (hneg x hx)
      (inter_mem h₁ h₂)
    obtain ⟨y, ⟨hy, hys⟩, hyd⟩ : (W ∩ P.sheet φ ∩ {y | 0 < (1 : ℝ) * (F.disc y).im}).Nonempty :=
      closure_nonempty_iff.1 ⟨x, (hbox 1 one_ne_zero).2⟩
    obtain ⟨e₁, e₂⟩ := hWU hy
    have := ((e₂ hys).1 ((e₁ hys).2 (le_of_lt hyd)))
    simp only [mem_ofPred_eq] at hyd
    linarith
  have hcov : C ⊆ V 1 ∪ V (-1) := fun x hx => by
    obtain ⟨s, rfl | rfl, hs⟩ := hside x hx
    exacts [.inl hs, .inr hs]
  by_cases h1 : C ⊆ V 1
  · exact ⟨1, .inl rfl, h1⟩
  refine ⟨-1, .inr rfl, fun x hx => ?_⟩
  by_contra hx1
  obtain ⟨a, ha, ha1⟩ := not_subset.1 h1
  obtain ⟨y, hy⟩ := hCc (V 1) (V (-1)) (hV 1) (hV (-1)) hcov
    ⟨x, hx, (hcov hx).resolve_right hx1⟩ ⟨a, ha, (hcov ha).resolve_left ha1⟩
  exact hboth.le hy

/-- A disc of the sheet whose lower half circle is its part of the edge, off the sutures, open in
the sheet off the upper one, which no component of the sheet on the discs from elsewhere meets. -/
private structure IsSheetHalf (F : Frame O P) (φ : N → ℂ) (f : ℂ → N) : Prop where
  isDiscMap : IsDiscMap f
  subset_sheet : f '' closedBall 0 1 ⊆ P.sheet φ
  inter_edge : f '' closedBall 0 1 ∩ P.edge = f '' {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0}
  off_sutures : Disjoint (f '' closedBall 0 1) P.sutures
  eventually_mem : ∀ x ∈ f '' closedBall 0 1, x ∉ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} →
    ∀ᶠ y in 𝓝 x, y ∈ P.sheet φ → y ∈ f '' closedBall 0 1
  disjoint_component : ∀ x ∈ f '' closedBall 0 1 ∩ discSet P F.core F.disc,
    x ∉ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} →
    Disjoint (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x)
      (f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A point of a sheet off which the cores lie has all of them negative. -/
private theorem core_neg_of_sheet (hpos : F.IsTransversal φ) {x : N} (hx : x ∈ P.sheet φ)
    (i : Fin F.card) : F.core i x < 0 :=
  lt_of_not_ge fun h' => hpos.off_cores i x hx.1 h' hx.2

omit [SigmaCompactSpace N] in
/-- Of the crossings through some given points in a half of the sheet one cuts off a smaller half
that meets none of the others, on one side of the discs. -/
private theorem IsSheetHalf.exists_leaf {f : ℂ → N} (H : IsSheetHalf F φ f)
    (hpos : F.IsTransversal φ) (hφ : P.IsSheet φ) {Y : Set N} (hY : Y.Nonempty)
    (hYK : ∀ y ∈ Y, y ∈ f '' closedBall 0 1 ∩ discSet P F.core F.disc ∧
      y ∉ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) :
    ∃ y ∈ Y, ∃ g : ℂ → N, IsSheetHalf F φ g ∧ g '' closedBall 0 1 ⊆ f '' closedBall 0 1 ∧
      g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} =
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) y ∧
      (∀ v ∈ g '' closedBall 0 1, v ∉ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∧
      (∀ v ∈ g '' closedBall 0 1, v ∉ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} →
        g '' closedBall 0 1 ∈ 𝓝[f '' closedBall 0 1] v) ∧
      (∀ y' ∈ Y, g '' closedBall 0 1 ∩
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) y' ⊆
          g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ v ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}, ∀ᶠ q in 𝓝 v,
        q ∈ P.sheet φ → (q ∈ g '' closedBall 0 1 ↔ 0 ≤ s * (F.disc q).im) := by
  classical
  obtain ⟨hf, hsheet, hedge, hoff, hopen, hup⟩ := H
  set K := f '' closedBall 0 1
  set A := f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  set S := discSet P F.core F.disc ∩ φ ⁻¹' {1}
  set Z := {x ∈ K ∩ discSet P F.core F.disc | x ∉ A}
  have hYZ : Y ⊆ Z := fun y hy => hYK y hy
  have hKd : IsCompact (K ∩ discSet P F.core F.disc) :=
    hf.isCompact_image.inter_right F.isCompact_discSet.isClosed
  have hKS : K ∩ discSet P F.core F.disc ⊆ S := fun x hx => ⟨hx.2, (hsheet hx.1).2⟩
  have hAc : IsClosed A := by
    have hc : IsCompact (sphere (0 : ℂ) 1 ∩ {w | 0 ≤ w.im}) :=
      (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    rw [show A = f '' (sphere (0 : ℂ) 1 ∩ {w | 0 ≤ w.im}) from
      congrArg (f '' ·) (Set.ext fun w => by simp)]
    exact (hc.image_of_continuousOn
      (hf.continuousOn.mono fun w hw => sphere_subset_closedBall hw.1)).isClosed
  have hcomp : ∀ x ∈ Z, connectedComponentIn S x ⊆ K ∩ discSet P F.core F.disc ∧
      Disjoint (connectedComponentIn S x) A := fun x hx => by
    refine ⟨?_, hup x hx.1 hx.2⟩
    rw [connectedComponentIn_eq_of_eventually hKd hKS hAc hx.1
      ((hup x hx.1 hx.2).mono_left (connectedComponentIn_mono _ hKS))
      fun y hy hyA => (hopen y hy.1 hyA).mono fun v hv hvS => ⟨hv ⟨hvS.1.1.1, hvS.2⟩, hvS.1⟩]
    exact connectedComponentIn_subset _ _
  have hnhds : ∀ x ∈ K ∩ discSet P F.core F.disc,
      connectedComponentIn S x ∈ 𝓝[S] x := fun x hx =>
    F.isCoredDiscSystem.connectedComponentIn_mem_nhdsWithin hφ hpos.transverse
      hpos.transverse_edge (hKS hx) (core_neg_of_sheet hpos (hsheet hx.1))
  obtain ⟨T, -, hTcov⟩ := hKd.elim_nhdsWithin_subcover _
    fun x hx => nhdsWithin_mono x hKS (hnhds x hx)
  set 𝒞 := connectedComponentIn S '' Y
  have : Finite 𝒞 := ((T.finite_toSet.image (connectedComponentIn S)).subset (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hTcov (hYZ hx).1)
    exact ⟨z, hz, connectedComponentIn_eq hxz⟩)).to_subtype
  have : Nonempty 𝒞 := (hY.image _).to_subtype
  choose x hxY hxC using fun c : 𝒞 => c.2
  have hxZ : ∀ c, x c ∈ Z := fun c => hYZ (hxY c)
  choose α hα using fun c : 𝒞 => hpos.exists_arc_param hφ (hKS (hxZ c).1).1 (hKS (hxZ c).1).2
  set pt : 𝒞 → ℝ → N := fun c t => α c (projIcc 0 1 zero_le_one t)
  have hpt : ∀ c t, pt c t ∈ connectedComponentIn S (x c) := fun c t => (α c _).2
  have hptK : ∀ c t, pt c t ∈ K := fun c t => ((hcomp _ (hxZ c)).1 (hpt c t)).1
  have hptA : ∀ c t, pt c t ∉ A := fun c t => disjoint_left.1 (hcomp _ (hxZ c)).2 (hpt c t)
  set u : 𝒞 → ℝ → ℂ := fun c t => invFunOn f (closedBall 0 1) (pt c t)
  have hum : ∀ c t, u c t ∈ closedBall (0 : ℂ) 1 := fun c t => invFunOn_mem (hptK c t)
  have hfu : ∀ c t, f (u c t) = pt c t := fun c t => invFunOn_eq (hptK c t)
  have hptimg : ∀ c, pt c '' Icc 0 1 = connectedComponentIn S (x c) := fun c => by
    refine Subset.antisymm (image_subset_iff.2 fun t _ => hpt c t) fun y hy => ?_
    obtain ⟨t, ht⟩ := (α c).surjective ⟨y, hy⟩
    exact ⟨t, t.2, by simp only [pt, projIcc_val, ht]⟩
  have himg : ∀ c, f '' (u c '' Icc 0 1) = connectedComponentIn S (x c) := fun c => by
    rw [← image_comp, ← hptimg c]
    exact image_congr fun t _ => hfu c t
  have hrim : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      (‖u c t‖ = 1 ↔ t = 0 ∨ t = 1) ∧ (‖u c t‖ = 1 → (u c t).im < 0) := fun c t ht => by
    have hedge' : pt c t ∈ P.edge ↔ t = 0 ∨ t = 1 :=
      (hα c _).trans (by rw [projIcc_of_mem zero_le_one ht])
    have hlow : ‖u c t‖ = 1 → (u c t).im < 0 := fun h1 => lt_of_not_ge fun h' =>
      hptA c t ⟨_, ⟨h1, h'⟩, hfu c t⟩
    refine ⟨⟨fun h1 => hedge'.1 (hedge.ge ⟨_, ⟨h1, (hlow h1).le⟩, hfu c t⟩).2, fun he => ?_⟩, hlow⟩
    obtain ⟨w, hw, hwe⟩ := hedge.le ⟨hptK c t, hedge'.2 he⟩
    rw [← hf.injOn (mem_closedBall_zero_iff.2 hw.1.le) (hum c t) (hwe.trans (hfu c t).symm)]
    exact hw.1
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hu : ∀ c, IsDiscArc (u c) := fun c =>
    { continuousOn := (continuousOn_invFunOn (isCompact_closedBall _ _) hf.continuousOn
        hf.injOn).comp ((continuous_subtype_val.comp (α c).continuous).comp
          continuous_projIcc).continuousOn fun t _ => hptK c t
      injOn := fun a ha b hb e => by
        have := (α c).injective
          (Subtype.ext ((hfu c a).symm.trans ((congrArg f e).trans (hfu c b))))
        simpa [projIcc_of_mem _ ha, projIcc_of_mem _ hb] using this
      norm_zero := (hrim c 0 h0I).1.2 (.inl rfl)
      norm_one := (hrim c 1 h1I).1.2 (.inr rfl)
      mapsTo := fun t ht => mem_ball_zero_iff.2 <| (mem_closedBall_zero_iff.1 (hum c t)).lt_of_ne
        fun e => ((hrim c t (Ioo_subset_Icc_self ht)).1.1 e).elim ht.1.ne' ht.2.ne }
  have hd : Pairwise (Disjoint on fun c => u c '' Icc 0 1) := fun c d hcd => disjoint_left.2
    fun w hwc hwd => hcd <| Subtype.ext <| by
      rw [← hxC c, ← hxC d, connectedComponentIn_eq ((himg c).le (mem_image_of_mem f hwc)),
        connectedComponentIn_eq ((himg d).le (mem_image_of_mem f hwd))]
  obtain ⟨c, g, hg, hgf, hgu, hgl, hglow, hgchord, hgnhd⟩ := hf.exists_innermost_leaf hu hd
    (fun c => (hrim c 0 h0I).2 (hu c).norm_zero) fun c => (hrim c 1 h1I).2 (hu c).norm_one
  set C := connectedComponentIn S (x c)
  rw [himg c] at hgu
  have hgA : ∀ y ∈ g '' closedBall 0 1, y ∉ A := by
    rintro y hy ⟨w, hw, rfl⟩
    obtain ⟨w', hw', he⟩ := hglow (hgl.le
      ⟨hy, mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hw.1)⟩)
    obtain rfl := hf.injOn (mem_closedBall_zero_iff.2 hw'.1.le) (upper_subset hw) he
    exact hw'.2.not_ge hw.2
  have hevg : ∀ y ∈ g '' closedBall 0 1, y ∉ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} →
      ∀ᶠ v in 𝓝 y, v ∈ P.sheet φ → v ∈ g '' closedBall 0 1 := fun y hy hyC => by
    filter_upwards [hopen y (hgf hy) (hgA y hy),
      mem_nhdsWithin_iff_eventually.1 (hgnhd y hy hyC)] with v h1 h2 hv
    exact h2 (h1 hv)
  refine ⟨x c, hxY c, g, ⟨hg, hgf.trans hsheet, ?_, hoff.mono_left hgf, hevg,
    fun y hy hyC => disjoint_left.2 fun v hv hvC => hyC ?_⟩, hgf, hgu, hgA, hgnhd,
    fun y' hy' => ?_, ?_⟩
  · refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨w, hw, rfl⟩ := hedge.le ⟨hgf hy.1, hy.2⟩
      exact hgl.le ⟨hy.1, mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hw.1)⟩
    · obtain ⟨w, hw, rfl⟩ := hglow hy
      exact ⟨(hgl.ge hy).1, (hedge.ge ⟨w, ⟨hw.1, hw.2.le⟩, rfl⟩).2⟩
  · rw [hgu, connectedComponentIn_eq (hgu.le hvC), ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn ⟨hy.2, (hsheet (hgf hy.1)).2⟩
  · let d : 𝒞 := ⟨_, mem_image_of_mem _ hy'⟩
    have := hgchord d
    rwa [himg d, hxC d] at this
  · obtain ⟨s, hs, hside⟩ := exists_side hpos hφ hf hg hsheet hgf hgu
      isPreconnected_connectedComponentIn (hα c) (connectedComponentIn_subset _ _)
      (fun y hy => core_neg_of_sheet hpos (hsheet ((hcomp _ (hxZ c)).1 hy).1))
      (fun y hy hy0 => by
        obtain ⟨w, hw, rfl⟩ := ((hcomp _ (hxZ c)).1 hy).1
        refine mem_image_of_mem f (mem_ball_zero_iff.2
          ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h1 => ?_))
        rcases le_total 0 w.im with h' | h'
        · exact disjoint_left.1 (hcomp _ (hxZ c)).2 hy ⟨w, ⟨h1, h'⟩, rfl⟩
        · exact hy0 (hedge.ge ⟨w, ⟨h1, h'⟩, rfl⟩).2)
      (fun y hy => by
        have := mem_nhdsWithin_iff_eventually.1 (hnhds y ((hcomp _ (hxZ c)).1 hy))
        rwa [← connectedComponentIn_eq hy] at this)
      fun y hy hyC => hevg y hy fun h' => hyC (hgu.le h')
    exact ⟨s, hs, fun v hv => hside v (hgu.le hv)⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A half of the sheet that meets the discs in one crossing only is a half disc. -/
private theorem IsSheetHalf.isHalfDisc {g : ℂ → N} (H : IsSheetHalf F φ g)
    (hpos : F.IsTransversal φ) {y : N} {s : ℝ} (hy : y ∈ discSet P F.core F.disc)
    (hs : s = 1 ∨ s = -1)
    (hclean : g '' closedBall 0 1 ∩ discSet P F.core F.disc ⊆
      g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hgu : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} =
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) y)
    (hside : ∀ v ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}, ∀ᶠ q in 𝓝 v,
      q ∈ P.sheet φ → (q ∈ g '' closedBall 0 1 ↔ 0 ≤ s * (F.disc q).im)) :
    F.IsHalfDisc φ (connectedComponentIn (discSet P F.core F.disc) y) s g where
  mem_discs := mem_image_of_mem _ hy
  sign_eq := hs
  isDiscMap := H.isDiscMap
  subset_sheet := H.subset_sheet
  inter_discSet := hclean.antisymm fun _ hv =>
    ⟨image_mono upper_subset hv, (connectedComponentIn_subset _ _ (hgu.le hv)).1⟩
  arc_subset := hgu.le.trans (connectedComponentIn_mono _ inter_subset_left)
  inter_edge := H.inter_edge
  core_neg := fun _ hv => core_neg_of_sheet hpos (H.subset_sheet hv)
  off_sutures := H.off_sutures
  transverse := fun v hv => hpos.transverse v (connectedComponentIn_subset _ _ (hgu.le hv)).1
    (connectedComponentIn_subset _ _ (hgu.le hv)).2
  transverse_edge := fun v hv h0 => hpos.transverse_edge v
    (connectedComponentIn_subset _ _ (hgu.le hv)).1 h0
    (connectedComponentIn_subset _ _ (hgu.le hv)).2
  eventually_mem := H.eventually_mem
  eventually_mem_arc := hside

omit [SigmaCompactSpace N] in
/-- A half of the sheet that a disc crosses holds a half disc. -/
private theorem IsSheetHalf.exists_clean {f : ℂ → N} (H : IsSheetHalf F φ f)
    (hpos : F.IsTransversal φ) (hφ : P.IsSheet φ)
    (hne : ¬ f '' closedBall 0 1 ∩ discSet P F.core F.disc ⊆
      f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) :
    ∃ D s g, F.IsHalfDisc φ D s g ∧ g '' closedBall 0 1 ⊆ f '' closedBall 0 1 := by
  obtain ⟨x, hx⟩ := not_subset.1 hne
  set Y := {v ∈ f '' closedBall 0 1 ∩ discSet P F.core F.disc |
    v ∉ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}}
  obtain ⟨y, hy, g, hg, hgf, hgu, hgA, -, hgY, s, hs, hside⟩ :=
    H.exists_leaf hpos hφ (Y := Y) ⟨x, hx⟩ fun _ hv => hv
  exact ⟨_, s, g, hg.isHalfDisc hpos hy.1.2 hs (fun v hv => hgY v ⟨⟨hgf hv.1, hv.2⟩, hgA v hv.1⟩
    ⟨hv.1, mem_connectedComponentIn ⟨hv.2, (hg.subset_sheet hv.1).2⟩⟩) hgu hside, hgf⟩

namespace IsPocket

variable {z : N} {s σ : ℝ} {R : Set N}

omit [SigmaCompactSpace N] in
/-- The crossing through a point of the piece is the part of its patch in the closure of the
piece, if the patch has no other. -/
private theorem component_eq (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ)
    (hpos : F.IsTransversal φ) {p : N} (hp : p ∈ closure (F.openPiece φ z) ∩ φ ⁻¹' {1})
    (honly : connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∩ closure (F.openPiece φ z) ⊆
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) p) :
    connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∩ closure (F.openPiece φ z) =
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) p := by
  have hKd : closure (F.openPiece φ z) ⊆ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed
  have hpS : p ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} := ⟨hKd hp.1, hp.2⟩
  set G := closure R ∩ φ ⁻¹' {1} ∩ closure (F.openPiece φ z)
  have hev : ∀ y ∈ G, ∀ᶠ v in 𝓝 y, v ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} → v ∈ G := fun y hy => by
    filter_upwards [h.eventually_mem_closure_arc hφ hpos hy.2 hy.1.2,
      h.eventually_mem_closure_piece hφ hpos hy.2 hy.1.2] with v hv hvK hvS
    have hvR := hv.2 ⟨hvS.1.1.1, by simp [show φ v = 1 from hvS.2],
      by simp [show F.disc v = 1 from hvS.1.2]⟩
    exact ⟨⟨hvR, hvS.2⟩, hvK hvR (by simp [show F.disc v = 1 from hvS.1.2])⟩
  have hpG : p ∈ G := by
    refine ⟨⟨?_, hp.2⟩, hp.1⟩
    exact ((h.eventually_mem_closure_arc hφ hpos hp.1 hp.2).self_of_nhds).2
      ⟨hpS.1.1.1, by simp [show φ p = 1 from hp.2], by simp [show F.disc p = 1 from hpS.1.2]⟩
  have hGc : IsClosed G := (h.isCompact_patches hφ).isClosed.inter isClosed_closure
  have hsub : connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) p ⊆ G := fun v hv => by
    by_contra hvG
    obtain ⟨u, hu, hui, huG⟩ := isPreconnected_connectedComponentIn
      (interior {v | v ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} → v ∈ G}) Gᶜ isOpen_interior
      hGc.isOpen_compl
      (fun u _ => (em (u ∈ G)).imp (fun hu => mem_interior_iff_mem_nhds.2 (hev u hu)) id)
      ⟨p, mem_connectedComponentIn hpS, mem_interior_iff_mem_nhds.2 (hev p hpG)⟩ ⟨v, hv, hvG⟩
    exact huG ((show u ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} → u ∈ G from interior_subset hui)
      (connectedComponentIn_subset _ _ hu))
  exact honly.antisymm fun v hv =>
    ⟨isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hpS) (hsub.trans inter_subset_left) hv, (hsub hv).2⟩

/-- A patch with one arc of the piece is a disc with this arc as upper half circle and its part of
the edge as lower one. -/
private theorem exists_patch_param [SimplyConnectedSpace N] (h : F.IsPocket φ z s σ R)
    (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ) (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    {p : N} (hp : p ∈ closure (F.openPiece φ z) ∩ φ ⁻¹' {1})
    (honly : connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∩ closure (F.openPiece φ z) ⊆
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) p) :
    ∃ f : ℂ → N, IsDiscMap f ∧
      f '' closedBall 0 1 = connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∧
      f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} =
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) p ∧
      f '' {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} =
        connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∩ P.edge := by
  classical
  have hA := h.component_eq hφ hpos hp honly
  set C := connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p
  set A := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) p
  have hpS : p ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} := ⟨closure_minimal
    (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hp.1, hp.2⟩
  have hpC : p ∈ C := (hA.ge (mem_connectedComponentIn hpS)).1
  obtain ⟨g, hg, hgi, hgr⟩ := h.exists_patch hφ hpos hm hinc (connectedComponentIn_subset _ _ hpC)
  obtain ⟨α, hα⟩ := hpos.exists_arc_param hφ hpS.1 hpS.2
  have hAr : A ⊆ g '' sphere 0 1 := fun v hv => hgr.ge ⟨(hA.ge hv).1, .inr (hA.ge hv).2⟩
  set E := invFunOn g (sphere (0 : ℂ) 1)
  set γ : ℝ → ℂ := fun t => E (α (projIcc 0 1 zero_le_one t) : N)
  have hgE : ∀ t, g (γ t) = (α (projIcc 0 1 zero_le_one t) : N) := fun t =>
    invFunOn_eq (hAr (α _).2)
  have hγn : ∀ t, ‖γ t‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.1 (invFunOn_mem (hAr (α _).2))
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (continuousOn_invFunOn (isCompact_sphere _ _) (hg.continuousOn.mono sphere_subset_closedBall)
      (hg.injOn.mono sphere_subset_closedBall)).comp
      ((continuous_subtype_val.comp α.continuous).comp continuous_projIcc).continuousOn
      fun t _ => hAr (α _).2
  have hγi : InjOn γ (Icc 0 1) := fun a ha b hb e => by
    have := α.injective (Subtype.ext ((hgE a).symm.trans ((congrArg g e).trans (hgE b))))
    simpa [projIcc_of_mem _ ha, projIcc_of_mem _ hb] using this
  have hγA : g '' (γ '' Icc 0 1) = A := by
    rw [← image_comp]
    refine Subset.antisymm (image_subset_iff.2 fun t _ => ?_) fun v hv => ?_
    · show g (γ t) ∈ A
      exact hgE t ▸ (α _).2
    · obtain ⟨t, ht⟩ := α.surjective ⟨v, hv⟩
      exact ⟨t, t.2, (hgE t).trans (by rw [projIcc_val, ht])⟩
  obtain ⟨w₀, hw₀⟩ := exists_angle_notMem_image hγc hγi
  obtain ⟨a, b, hwa, hab, hbw, hQ⟩ := exists_Icc_image_anglePoint
    (isCompact_Icc.image_of_continuousOn hγc) (isPreconnected_Icc.image _ hγc)
    ⟨_, mem_image_of_mem γ (left_mem_Icc.2 zero_le_one), _,
      mem_image_of_mem γ (right_mem_Icc.2 zero_le_one),
      fun e => zero_ne_one (hγi (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e)⟩
    (by rintro _ ⟨t, -, rfl⟩; exact hγn t) hw₀
  set θ : ℝ → N := fun r => g (anglePoint r)
  have hθc : Continuous θ := hg.continuousOn.comp_continuous continuous_anglePoint fun r =>
    mem_closedBall_zero_iff.2 (norm_anglePoint r).le
  have hper : ∀ r, θ (r + 2 * π) = θ r := fun r => congrArg g (anglePoint_add_two_pi r)
  have hinjθ : ∀ {u v : ℝ}, v ≤ u + 2 * π → InjOn θ (Ico u v) := fun {u v} hv r hr r' hr' e => by
    obtain ⟨k, hk⟩ := anglePoint_eq_iff.1 (hg.injOn
      (mem_closedBall_zero_iff.2 (norm_anglePoint r).le)
      (mem_closedBall_zero_iff.2 (norm_anglePoint r').le) e)
    have hk' : |(k : ℝ) * (2 * π)| < 1 * (2 * π) :=
      abs_lt.2 ⟨by linarith [hr.1, hr'.2], by linarith [hr.2, hr'.1]⟩
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hk'
    have : |k| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hk' Real.two_pi_pos.le
    rw [show k = 0 from Int.abs_lt_one_iff.1 this] at hk
    simpa using hk
  have hθA : θ '' Icc a b = A := by
    rw [show θ '' Icc a b = g '' (anglePoint '' Icc a b) from image_comp g anglePoint _, ← hQ, hγA]
  have hoffA : ∀ r ∈ Ioo (b - 2 * π) a, θ r ∉ A := fun r hr hrA => by
    rw [← hθA] at hrA
    obtain ⟨r', hr', e⟩ := hrA
    have := hinjθ (u := b - 2 * π + (r - (b - 2 * π)) / 2) le_rfl
      ⟨by linarith [hr.1, hr'.1, hr.2], by linarith [hr'.2, hr.1]⟩
      ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩ e
    linarith [hr'.1, hr.2]
  have hedge : ∀ r ∈ Icc (b - 2 * π) a, θ r ∈ C ∧ P.height (θ r) = 0 := fun r hr => by
    have hC : ∀ r, θ r ∈ C := fun r => (hgr.le (mem_image_of_mem g
      (mem_sphere_zero_iff_norm.2 (norm_anglePoint r)))).1
    refine ⟨hC r, ?_⟩
    have hz : MapsTo θ (Ioo (b - 2 * π) a) {v | P.height v = 0} := fun r hr => by
      obtain ⟨hrC, hre | hrK⟩ := hgr.le (mem_image_of_mem g
        (mem_sphere_zero_iff_norm.2 (norm_anglePoint r)))
      · exact hre
      · exact absurd (hA.le ⟨hrC, hrK⟩) (hoffA r hr)
    refine (isClosed_eq P.continuous_height continuous_const).closure_subset_iff.2
      hz.image_subset (image_closure_subset_closure_image hθc ⟨r, ?_, rfl⟩)
    rwa [closure_Ioo (by linarith : b - 2 * π ≠ a)]
  set ua : ℝ → N := fun t => θ (a + t * (b - a))
  set ub : ℝ → N := fun t => θ (a - t * (a + 2 * π - b))
  have hua : ua '' Icc 0 1 = θ '' Icc a b := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht => mem_image_of_mem θ
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩) ?_
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨(r - a) / (b - a), ⟨div_nonneg (by linarith [hr.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hr.2])⟩, ?_⟩
    show θ (a + (r - a) / (b - a) * (b - a)) = θ r
    rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0), add_sub_cancel]
  have hub : ub '' Icc 0 1 = θ '' Icc (b - 2 * π) a := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht => mem_image_of_mem θ
      ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩) ?_
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨(a - r) / (a + 2 * π - b), ⟨div_nonneg (by linarith [hr.2]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hr.1])⟩, ?_⟩
    show θ (a - (a - r) / (a + 2 * π - b) * (a + 2 * π - b)) = θ r
    rw [div_mul_cancel₀ _ (by linarith : a + 2 * π - b ≠ 0), sub_sub_cancel]
  obtain ⟨f, hf, hfc, hfb, hfa⟩ := exists_isBigon_param hg (a := ua) (b := ub)
    (hθc.comp (by fun_prop)).continuousOn (hθc.comp (by fun_prop)).continuousOn
    (fun t ht t' ht' e => by
      have := hinjθ (u := a) (v := a + 2 * π) le_rfl ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        ⟨by nlinarith [ht'.1], by nlinarith [ht'.2]⟩ e
      exact mul_right_cancel₀ (by linarith : b - a ≠ 0) (add_left_cancel this))
    (fun t ht t' ht' e => by
      have := hinjθ (u := b - 2 * π) (v := b) (by linarith)
        ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩ ⟨by nlinarith [ht'.2], by nlinarith [ht'.1]⟩ e
      exact mul_right_cancel₀ (by linarith : a + 2 * π - b ≠ 0) (by linarith))
    (by simp [ua, ub])
    (by
      show θ (a + 1 * (b - a)) = θ (a - 1 * (a + 2 * π - b))
      rw [one_mul, one_mul, add_sub_cancel, ← hper (a - (a + 2 * π - b))]
      congr 1
      ring)
    (fun t ht hmem => by
      obtain ⟨r, hr, e⟩ := hub.le hmem
      have hlt : a < a + t * (b - a) ∧ a + t * (b - a) < b :=
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      rcases hr.1.eq_or_lt with h' | h'
      · rw [← h', show θ (b - 2 * π) = θ b from (hper _).symm.trans (by rw [sub_add_cancel])] at e
        exact hlt.2.ne' (hinjθ (u := a) (v := a + 2 * π) le_rfl ⟨hab.le, by linarith⟩
          ⟨hlt.1.le, by linarith⟩ e)
      · rcases hr.2.eq_or_lt with rfl | h''
        · exact hlt.1.ne (hinjθ (u := r) (v := r + 2 * π) le_rfl ⟨le_rfl, by linarith⟩
            ⟨hlt.1.le, by linarith⟩ e)
        · exact hoffA r ⟨h', h''⟩ (e ▸ hθA ▸ hua ▸ mem_image_of_mem ua (Ioo_subset_Icc_self ht)))
    (by
      rw [hua, hub]
      refine Subset.antisymm (union_subset ?_ ?_) ?_
      · exact image_subset_iff.2 fun r _ => mem_image_of_mem g
          (mem_sphere_zero_iff_norm.2 (norm_anglePoint r))
      · exact image_subset_iff.2 fun r _ => mem_image_of_mem g
          (mem_sphere_zero_iff_norm.2 (norm_anglePoint r))
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨r, hr, rfl⟩ := exists_anglePoint_eq a (mem_sphere_zero_iff_norm.1 hv)
        by_cases hrb : r ≤ b
        · exact .inl ⟨r, ⟨hr.1, hrb⟩, rfl⟩
        · refine .inr ⟨r - 2 * π, ⟨by linarith, by linarith [hr.2]⟩, ?_⟩
          show θ (r - 2 * π) = θ r
          rw [← hper (r - 2 * π), sub_add_cancel])
  have hfu : f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} = A := by
    refine Subset.antisymm ((hf.upper.image_subset).trans (hua.trans hθA).le) fun v hv => ?_
    obtain ⟨t, ht, rfl⟩ := hua.ge (hθA.ge hv)
    refine ⟨_, ⟨Circle.norm_coe _, ?_⟩, hfa t ht⟩
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [ht.2, Real.pi_pos])
  refine ⟨f, hf.isDiscMap, hfc.trans hgi, hfu, ?_⟩
  refine Subset.antisymm (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨r, hr, e⟩ := hub.le (hf.lower.image_subset hv)
    exact e ▸ hedge r hr
  obtain ⟨w, hw, rfl⟩ := (hfc.trans hgi).ge hv.1
  have hw1 : ‖w‖ = 1 := (mem_closedBall_zero_iff.1 hw).eq_or_lt.resolve_right fun hlt => by
    obtain ⟨u, hu, hue⟩ := hfb.le (mem_image_of_mem f (mem_ball_zero_iff.2 hlt))
    obtain ⟨u', hu', hue'⟩ := hgr.ge ⟨hv.1, .inl hv.2⟩
    obtain rfl := hg.injOn (ball_subset_closedBall hu) (sphere_subset_closedBall hu')
      (hue.trans hue'.symm)
    exact (mem_ball_zero_iff.1 hu).ne (mem_sphere_zero_iff_norm.1 hu')
  refine ⟨w, ⟨hw1, not_lt.1 fun hlt => ?_⟩, rfl⟩
  have hends : ∀ q : ℂ, ‖q‖ = 1 → 0 ≤ q.im → P.height (f q) = 0 →
      f q = α 0 ∨ f q = α 1 := fun q hq hq0 hh => by
    obtain ⟨t, ht⟩ := α.surjective ⟨f q, hfu.le ⟨q, ⟨hq, hq0⟩, rfl⟩⟩
    have ht' : (α t : N) = f q := congrArg Subtype.val ht
    rcases (hα t).1 (ht' ▸ hh) with e | e
    · exact .inl (ht'.symm.trans (congrArg (fun r => (α r : N)) (Subtype.ext e)))
    · exact .inr (ht'.symm.trans (congrArg (fun r => (α r : N)) (Subtype.ext e)))
  have hh : ∀ q : ℂ, ‖q‖ = 1 → q.im ≤ 0 → P.height (f q) = 0 := fun q hq hq0 => by
    obtain ⟨r, hr, e⟩ := hub.le (hf.lower ⟨hq, hq0⟩)
    exact e ▸ (hedge r hr).2
  have key : ∀ q q' : ℂ, ‖q‖ = 1 → ‖q'‖ = 1 → f q = f q' → q = q' := fun q q' hq hq' e =>
    hf.isDiscMap.injOn (mem_closedBall_zero_iff.2 hq.le) (mem_closedBall_zero_iff.2 hq'.le) e
  have h1 := hends 1 norm_one (by simp) (hh 1 norm_one (by simp))
  have h2 := hends (-1) (by simp) (by simp) (hh (-1) (by simp) (by simp))
  rcases hends w hw1 hlt.le hv.2 with e | e <;> rcases h1 with e₁ | e₁ <;>
    rcases h2 with e₂ | e₂
  all_goals first
    | (have := key w 1 hw1 norm_one (e.trans e₁.symm); simp [this] at hlt)
    | (have := key w (-1) hw1 (by simp) (e.trans e₂.symm); simp [this] at hlt)
    | (have := key 1 (-1) norm_one (by simp) (e₁.trans e₂.symm); norm_num at this)

/-- **An innermost half disc.** In a patch with one arc of the piece lies a half disc of the sheet,
clean of the discs, beyond any given crossing as seen from that arc. -/
theorem exists_innermost_halfDisc [SimplyConnectedSpace N]
    (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ) (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    {p x : N} (hp : p ∈ closure (F.openPiece φ z) ∩ φ ⁻¹' {1})
    (honly : connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∩ closure (F.openPiece φ z) ⊆
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) p)
    (hx : x ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∩ discSet P F.core F.disc) :
    ∃ D s' f, F.IsHalfDisc φ D s' f ∧
      f '' closedBall 0 1 ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∧
      ∀ T, IsPreconnected T → T ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p → p ∈ T →
        (T ∩ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}).Nonempty →
        (T ∩ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x).Nonempty := by
  have hA := h.component_eq hφ hpos hp honly
  obtain ⟨f, hf, hfC, hfA, hfE⟩ := h.exists_patch_param hφ hpos hm hinc hp honly
  set C := connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p
  have hCG : C ⊆ closure R ∩ φ ⁻¹' {1} := connectedComponentIn_subset _ _
  have hsheet : C ⊆ P.sheet φ := fun y hy => ⟨closure_minimal
    (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
    (isClosed_le continuous_const P.continuous_height) (hCG hy).1, (hCG hy).2⟩
  have hpS : p ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} := ⟨closure_minimal
    (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hp.1, hp.2⟩
  have hxS : x ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} := ⟨hx.2, (hCG hx.1).2⟩
  have H : IsSheetHalf F φ f := by
    refine ⟨hf, hfC.le.trans hsheet, by rw [hfC, hfE], ?_, fun y hy hyA => ?_,
      fun y hy hyA => disjoint_left.2 fun v hv hvA => hyA ?_⟩
    · rw [hfC]
      exact disjoint_left.2 fun y hy hys => by
        simpa [hys.2] using h.sign_pos_of_mem_closure hφ hpos (hCG hy).1 hys.1
    · rw [hfC] at hy
      filter_upwards [h.eventually_mem_patches hφ hpos (hCG hy)
          fun hK => hyA (hfA.ge (hA.le ⟨hy, hK⟩)),
        h.eventually_mem_patch hφ hpos hy] with v hv hvC hvs
      exact hfC.ge (hvC (hv.2 ⟨by simp [show φ v = 1 from hvs.2], hvs.1⟩))
    · rw [hfA, connectedComponentIn_eq (hfA.le hvA), ← connectedComponentIn_eq hv]
      exact mem_connectedComponentIn ⟨hy.2, (hsheet (hfC.le hy.1)).2⟩
  by_cases hxA : x ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  · have hpx : p ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x :=
      connectedComponentIn_eq (hfA.le hxA) ▸ mem_connectedComponentIn hpS
    by_cases hclean : f '' closedBall 0 1 ∩ discSet P F.core F.disc ⊆
        f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
    · refine ⟨_, s, f, H.isHalfDisc hpos hpS.1 h.sign_eq hclean hfA fun v hv => ?_, hfC.le,
        fun T _ _ hpT _ => ⟨p, hpT, hpx⟩⟩
      have hvK := hA.ge (hfA.le hv)
      filter_upwards [h.eventually_mem_patches_arc hφ hpos hvK.2 (hCG hvK.1).2,
        h.eventually_mem_patch hφ hpos hvK.1] with u hu huC hus
      rw [hfC]
      exact ⟨fun huC' => (hu.1 (hCG huC')).2.2,
        fun hud => huC (hu.2 ⟨by simp [show φ u = 1 from hus.2], hus.1, hud⟩)⟩
    · obtain ⟨D, s', g, hg, hgf⟩ := H.exists_clean hpos hφ hclean
      exact ⟨D, s', g, hg, hgf.trans hfC.le, fun T _ _ hpT _ => ⟨p, hpT, hpx⟩⟩
  obtain ⟨y, rfl, g₁, H₁, hg₁f, hg₁u, hg₁A, hg₁n, -, s₁, hs₁, hside₁⟩ :=
    H.exists_leaf hpos hφ (Y := {x}) (singleton_nonempty x) fun y hy => by
      rw [mem_singleton_iff] at hy
      exact hy ▸ ⟨⟨hfC.ge hx.1, hx.2⟩, hxA⟩
  obtain ⟨D, s', g, hg, hgg⟩ :
      ∃ D s' g, F.IsHalfDisc φ D s' g ∧ g '' closedBall 0 1 ⊆ g₁ '' closedBall 0 1 := by
    by_cases hclean : g₁ '' closedBall 0 1 ∩ discSet P F.core F.disc ⊆
        g₁ '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
    · exact ⟨_, s₁, g₁, H₁.isHalfDisc hpos hxS.1 hs₁ hclean hg₁u hside₁, subset_rfl⟩
    · exact H₁.exists_clean hpos hφ hclean
  refine ⟨D, s', g, hg, hgg.trans (hg₁f.trans hfC.le), fun T hT hTC hpT ⟨v, hvT, hvu⟩ => ?_⟩
  by_contra hne
  set K₁ := g₁ '' closedBall 0 1
  have hin : ∀ u ∈ T, u ∈ K₁ → u ∈ interior {u | u ∈ f '' closedBall 0 1 → u ∈ K₁} :=
    fun u huT hu => mem_interior_iff_mem_nhds.2 <| mem_nhdsWithin_iff_eventually.1 <|
      hg₁n u hu fun h' => hne ⟨u, huT, hg₁u.le h'⟩
  have hvK : v ∈ K₁ := hgg (image_mono upper_subset hvu)
  have hpK : p ∉ K₁ := fun hpK => hg₁A p hpK (hfA.ge (mem_connectedComponentIn hpS))
  obtain ⟨u, huT, hui, huK⟩ := hT _ K₁ᶜ isOpen_interior
    H₁.isDiscMap.isCompact_image.isClosed.isOpen_compl
    (fun u hu => (em (u ∈ K₁)).imp (hin u hu) id) ⟨v, hvT, hin v hvT hvK⟩ ⟨p, hpT, hpK⟩
  exact huK ((show u ∈ f '' closedBall 0 1 → u ∈ K₁ from interior_subset hui)
    (hfC.ge (hTC huT)))

end IsPocket

end Canon.Sutured.Frame

end
