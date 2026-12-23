import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Discs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.LiftOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Moved
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Systems

/-!
# A stabilised side is presented by the same word one genus up

A setting and a word presenting a side give, for a stabilisation of the side, a setting one genus
up with the surface of the stabilised side and a word presenting it, with the same layered link.

## Main results

* `LayeredSetting.exists_stabilised`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F F' : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  [IsManifold (𝓡 2) ∞ F']

/-- The lift of a positive band in the outside is positive. -/
private theorem IsLevelMap.isPositive_lift [T2Space F] [Nonempty F']
    {π : EuclideanSpace ℝ (Fin 2) → F} {h : PlaneLine → ℝ} {B : ℝ} {k : F' → F × ℝ}
    (K : IsLevelMap π h B k) {o : ManifoldOrientation (𝓡 2) F}
    {o' : ManifoldOrientation (𝓡 2) F'}
    (hι : ∀ p ∈ bentOutside π B, PreservesOrientationAt o o' (outsideLift k) p)
    {b : SignedBand F} (hb : range b.band ⊆ bentOutside π B) (hbo : b.IsPositive o)
    {b' : SignedBand F'} (hband : b'.band = outsideLift k ∘ b.band) : b'.IsPositive o' :=
      fun p => by
  have hp : b.band p ∈ bentOutside π B := hb (mem_range_self p)
  have hd : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (outsideLift k ∘ b.band) p =
      (differential (𝓡 2) (𝓡 2) (outsideLift k) (b.band p)).comp
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p) :=
    mfderiv_comp p ((K.isLocalDiffeomorphAt_lift hp).mdifferentiableAt (by simp))
      (b.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
  rw [hband, hd]
  exact PreservesOrientation.comp (hbo p) (hι _ hp)

omit [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 2) ∞ F'] in
/-- A layered link carried along a lift over which the collars agree is isotopic to itself. -/
private theorem LayerCollar.isKirbyEquivalent_pushed (c : LayerCollar F) (c' : LayerCollar F')
    {ι : F → F'} {O : Set F} (hagree : ∀ p ∈ O, ∀ t, c'.toFun (ι p, t) = c.toFun (p, t))
    {w : List (SignedBand F)} {w' : List (SignedBand F')} (hp : IsPushedWord ι w w')
    (hw : ∀ b ∈ w, range b.band ⊆ O) :
    (c.layeredLink w).IsKirbyEquivalent (c'.layeredLink w') := by
  have hlen : w.length = w'.length := hp.length_eq
  have hget : ∀ (i : ℕ) (hi : i < w.length) (hi' : i < w'.length),
      c'.thickBand w'[i] i = c.thickBand w[i] i ∧ w'[i].sign = w[i].sign := fun i hi hi' => by
    obtain ⟨hband, hsign⟩ := List.Forall₂.get hp hi hi'
    refine ⟨funext fun q => ?_, hsign⟩
    simp only [LayerCollar.thickBand]
    rw [show w'[i].band = ι ∘ w[i].band from hband]
    exact hagree _ (hw _ (List.getElem_mem hi) (mem_range_self q.1)) _
  refine .rel _ _ (.inl (SpatialFramedLink.IsIsotopic.isIsotopicUnoriented
    ⟨finCongr hlen, c.isIsotopicVia_of_bands (L := c.layeredLink w) (L' := c'.layeredLink w')
      (finCongr hlen) (fun i _ => w[(i : ℕ)]'i.isLt) (fun i _ => ((i : ℕ) : ℝ))
      (fun i => (w[(i : ℕ)]'i.isLt).isAnnularBand.contMDiff.comp contMDiff_snd) (fun _ _ => rfl)
      (fun _ => contDiff_const)
      (fun u i j s t hij e => absurd (Fin.ext (Nat.cast_injective e)) hij)
      (fun i => rfl) (fun i => rfl) (fun i => ?_) fun i => ?_⟩))
  all_goals
    have hi' : (i : ℕ) < w'.length := hlen ▸ i.isLt
    obtain ⟨h1, h2⟩ := hget i i.isLt hi'
    funext t
  · exact congrFun h1 ((t, 0), 0)
  · show fderiv ℝ (c'.thickBand (w'[(i : ℕ)]'hi') (i : ℕ)) ((t, 0), 0)
      (LayerCollar.turn (w'[(i : ℕ)]'hi').sign t) = _
    rw [h1, h2]

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F'] in
/-- Curves read along two maps which agree over the outside have one image. -/
private theorem image_lift_eq {X : Type*} {k : F' → F × ℝ} [Nonempty F']
    {π : EuclideanSpace ℝ (Fin 2) → F} {B : ℝ} {f : F' → X} {c : F × ℝ → X}
    (hf : ∀ p ∈ bentOutside π B, f (outsideLift k p) = c (p, 0)) {S : Set F}
    (hS : S ⊆ bentOutside π B) : f '' (outsideLift k '' S) = (fun p => c (p, 0)) '' S := by
  rw [image_image]
  exact image_congr fun p hp => hf p (hS hp)

/-- A stabilisation of a presented side is presented one genus up by a word with the same layered
link up to Kirby equivalence. -/
theorem LayeredSetting.exists_stabilised {g : ℕ} (s : LayeredSetting g)
    {M : ClosedOrientedManifold 3} {w : List (SignedBand s.surface.carrier)}
      (hgood : s.IsGoodWord w)
    {U V : Set M.carrier} (hw : s.Presents w M.orientation U) (hst : IsStabilisationSet U V)
    (S' : ClosedOrientedManifold 2) [ConnectedSpace S'.carrier] {C' : S'.carrier × ℝ → M.carrier}
    (hC' : IsSideCollar C' V)
    (hC'o : IsOrientationPreserving (S'.orientation.prod ManifoldOrientation.real) M.orientation C')
    (v : CutVertex (g + 1) S'.carrier) :
    ∃ (s' : LayeredSetting (g + 1)) (w' : List (SignedBand s'.surface.carrier)),
      s'.IsGoodWord w' ∧ s'.Presents w' M.orientation V ∧
        (s.collar.layeredLink w).IsKirbyEquivalent (s'.collar.layeredLink w') := by
  have := s.connectedSpace
  obtain ⟨C, hC, hCo, hdlow, hdhigh⟩ := hw
  obtain ⟨π₀, e, h, B, a, b, H₀, hB, hV, haT, hbT, ⟨s₀, t₀, hst₀, hmeet, hind⟩, hdA, hdB⟩ :=
    hst.exists_bentOver hC
  -- the bend is moved off the curves and the narrowed word
  obtain ⟨gm, W, hgm, hγ, hW0, hW1, hWs, hWsign, hWcore, hWpos⟩ :=
    exists_moved_plane H₀.isLocalDiffeomorph_plane H₀.injective_plane B
      (Sum.elim s.low.curve s.high.curve) w
  set π := gm ∘ π₀
  have hlow : ∀ i, (s.low.curve i).range ⊆ bentOutside π B := fun i => hγ (.inl i)
  have hhigh : ∀ i, (s.high.curve i).range ⊆ bentOutside π B := fun i => hγ (.inr i)
  have hgs : IsCompactlyIsotopicToId (𝓡 2) gm.symm := by
    obtain ⟨ψ, hψ, hl, -⟩ := hgm.isIsotopicToIdIn_univ.exists_inverse
    rw [show ⇑gm.symm = ψ from funext fun x => by
      conv_rhs => rw [← gm.apply_symm_apply x]
      exact (hl _).symm]
    exact hψ.isCompactlyIsotopicToId
  set C₁ : s.surface.carrier × ℝ → M.carrier := fun z => C (gm.symm z.1, z.2)
  have hC₁ : IsSideCollar C₁ U := hC.comp_isotopy gm.symm
  have H₁ : IsBentOver C₁ U V π e h B := H₀.comp_isotopy gm.symm
  have hC₁o : IsOrientationPreserving (s.surface.orientation.prod ManifoldOrientation.real)
      M.orientation C₁ :=
    IsOrientationPreserving.comp (g := C) (f := Prod.map gm.symm id) hCo
      (IsOrientationPreserving.prodMap hgs.isOrientationPreserving (isOrientationPreserving_id _)
        (gm.symm.mdifferentiable (by simp)) mdifferentiable_id)
      (hC.isLocalDiffeomorph.mdifferentiable (by simp))
      ((gm.symm.contMDiff.prodMap contMDiff_id).mdifferentiable (by simp))
  -- the surface of the stabilised side parametrises the bent level
  obtain ⟨k, hk, hki, hkd, hkr, hkin, hkout⟩ := H₁.exists_levelMap hC₁ hC'
  have K : IsLevelMap π h B k :=
    ⟨H₁.isLocalDiffeomorph_plane, H₁.injective_plane, H₁.isBentPlane, hk, hki, hkd, hkr⟩
  have hrel : ∀ p ∈ bentOutside π B, C' (outsideLift k p, 0) = C₁ (p, 0) := fun p hp => by
    have hkp := K.apply_lift hp
    by_cases hr : C' (outsideLift k p, 0) ∈ range e
    · obtain ⟨z, hz⟩ := hr
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hkin _ z hz.symm).symm.trans hkp)
      rw [← hz, show z = (z.1, 0) from Prod.ext rfl h2, H₁.plane, show π z.1 = p from h1]
    · rw [(hkout _ hr).1, hkp]
  have hι := fun p hp => K.preservesOrientationAt_lift H₁ hC₁ hC' hC₁o hC'o hrel (p := p) hp
  -- the two curves of the bend
  have hfr : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier},
      c.range ⊆ e '' {z | h z = 0 ∧ planeLineSq z < B} → c.range ⊆ frontier V := fun hc x hx => by
    obtain ⟨z, hz, rfl⟩ := hc hx
    exact ((H₁.mem_frontier_iff hV hC₁.isOpen).2 z).2 hz.1
  obtain ⟨a', ha'⟩ := hC'.exists_curve a (hfr haT)
  obtain ⟨b', hb'⟩ := hC'.exists_curve b (hfr hbT)
  have hab : a'.MeetsOnce b' := hC'.meetsOnce ha' hb' hst₀ hmeet hind
  have hcurve : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier} {c' : SimpleClosedCurve (𝓡 2) S'.carrier},
      c.range ⊆ e '' {z | h z = 0 ∧ planeLineSq z < B} → (∀ t, C' (c' t, 0) = c t) →
      (∀ q ∈ c'.range, (k q).1 ∉ bentOutside π B) ∧
        k '' c'.range = (fun z : PlaneLine => (π z.1, z.2)) '' (e ⁻¹' c.range) ∧
        (∀ z ∈ e ⁻¹' c.range, planeLineSq z < B) ∧
        (fun q => C' (q, 0)) '' c'.range = e '' (e ⁻¹' c.range) := by
    intro c c' hc hc'
    have hz : ∀ t, ∃ z, e z = c t ∧ planeLineSq z < B ∧ k (c' t) = (π z.1, z.2) := fun t => by
      obtain ⟨z, hz, hzt⟩ := hc (mem_range_self t)
      exact ⟨z, hzt, hz.2, hkin _ z ((hc' t).trans hzt.symm)⟩
    refine ⟨?_, ?_, fun z hz' => ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩ hO
      obtain ⟨z, -, hzB, hkz⟩ := hz t
      refine hO ⟨z.1, show ‖z.1‖ ^ 2 ≤ B + 2 from ?_, (congrArg Prod.fst hkz).symm⟩
      simp only [planeLineSq] at hzB
      nlinarith [sq_nonneg z.2]
    · ext y
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        obtain ⟨z, hzt, -, hkz⟩ := hz t
        exact ⟨z, ⟨t, hzt.symm⟩, hkz.symm⟩
      · rintro ⟨z, ⟨t, ht⟩, rfl⟩
        exact ⟨c' t, mem_range_self t, hkin _ z ((hc' t).trans ht)⟩
    · obtain ⟨w, hw, hwz⟩ := hc hz'
      exact H₁.injective hwz ▸ hw.2
    · rw [image_preimage_eq_of_subset (hc.trans (image_subset_range _ _)), SimpleClosedCurve.range,
        SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext hc')
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := hcurve haT ha'
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := hcurve hbT hb'
  have hba : b'.MeetsOnce a' :=
    ⟨fun u u' huu => Set.pair_comm (a'.velocity u') (b'.velocity u) ▸ hab.1 u' u huu.symm,
      by rw [inter_comm]; exact hab.2⟩
  obtain ⟨x', hx0, hxs⟩ := K.exists_cutVertex hB S'.orientation v hlow ha₁ hb₁ hab
  obtain ⟨y', hy0, hys⟩ := K.exists_cutVertex hB S'.orientation v hhigh hb₁ ha₁ hba
  have hxr : ∀ i : Fin g, (x'.curve i.succ).range = outsideLift k '' (s.low.curve i).range :=
    fun i => (congrArg Set.range (hxs i)).trans (range_comp _ _)
  have hyr : ∀ i : Fin g, (y'.curve i.succ).range = outsideLift k '' (s.high.curve i).range :=
    fun i => (congrArg Set.range (hys i)).trans (range_comp _ _)
  -- the setting in space
  set E : PlaneLine → EuclideanSpace ℝ (Fin 3) := fun z => s.collar.toFun (π z.1, z.2)
  obtain ⟨HS, J, hJ, hside, hJ0, hJout⟩ := s.isSideCollar.exists_layerCollar
    K.isLocalDiffeomorph_plane K.injective_plane K.isBentPlane hk hki hkd hkr
  let c' : LayerCollar S'.carrier :=
    ⟨s.collar.toFun ∘ J, hside.isLocalDiffeomorph, hside.injective⟩
  have hagree : ∀ p ∈ bentOutside π B, ∀ t,
      c'.toFun (outsideLift k p, t) = s.collar.toFun (p, t) := fun p hp t => by
    show s.collar.toFun (J (outsideLift k p, t)) = _
    rw [hJout _ (by rw [K.apply_lift hp]; exact hp), K.apply_lift hp]
  have hnew : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier} {q : SimpleClosedCurve (𝓡 2) S'.carrier},
      k '' q.range = (fun z : PlaneLine => (π z.1, z.2)) '' (e ⁻¹' c.range) →
      (fun q => c'.toFun (q, 0)) '' q.range = E '' (e ⁻¹' c.range) := fun {c q} hq => by
    rw [show (fun q => c'.toFun (q, 0)) = s.collar.toFun ∘ k from
      funext fun q => congrArg s.collar.toFun (hJ0 q), image_comp, hq, image_image]
  have hspace : ∀ {x : CutVertex g s.surface.carrier} {z : CutVertex (g + 1) S'.carrier}
      {c : SimpleClosedCurve (𝓡 3) M.carrier},
      (∀ i, (x.curve i).range ⊆ bentOutside π B) →
      k '' (z.curve 0).range = (fun z : PlaneLine => (π z.1, z.2)) '' (e ⁻¹' c.range) →
      (∀ i : Fin g, (z.curve i.succ).range = outsideLift k '' (x.curve i).range) →
      (Fin.cons (E '' (e ⁻¹' c.range)) fun i => (fun p => s.collar.toFun (p, 0)) ''
        (x.curve i).range) =
        fun i => (fun q => c'.toFun (q, 0)) '' (z.curve i).range := fun {x z c} hx h0 hs =>
          funext fun i => by
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero, hnew h0]
    | succ i => rw [Fin.cons_succ, hs,
        image_lift_eq (c := s.collar.toFun) (fun p hp => hagree p hp 0) (hx i)]
  have hne : ∃ p, p ∈ bentOutside π B := by
    obtain ⟨-, p, hp, -⟩ := K.isPreconnected_compl_lift hB isClosed_empty (empty_subset _)
      (by rw [compl_empty]; exact isPreconnected_univ)
    exact ⟨p, hp⟩
  obtain ⟨p₀, hp₀⟩ := hne
  let s' : LayeredSetting (g + 1) :=
    { surface := S'
      connectedSpace := inferInstance
      collar := c'
      preservesOrientation := IsOrientationPreserving.comp (g := s.collar.toFun) (f := J)
        s.preservesOrientation (K.isOrientationPreserving_collar hι hJ hJout hp₀)
        (s.collar.isLocalDiffeomorph.mdifferentiable (by simp)) (hJ.mdifferentiable (by simp))
      lowSide := bentSide s.lowSide E h B
      isSideCollar := hside
      low := x'
      high := y'
      boundDisjointDiscsIn_low := by
        rw [← hspace (x := s.low) (c := a) hlow (by rw [hx0]; exact ha₂) hxr]
        exact (HS.boundDisjointDiscsIn_cons s.isSideCollar hlow ha₃).1 s.boundDisjointDiscsIn_low
          hdA
      boundDisjointDiscsIn_high := by
        rw [← hspace (x := s.high) (c := b) hhigh (by rw [hy0]; exact hb₂) hyr]
        exact (HS.boundDisjointDiscsIn_cons s.isSideCollar hhigh hb₃).2 s.boundDisjointDiscsIn_high
          hdB
      meetsOnce := fun i => by
        cases i using Fin.cases with
        | zero => rw [hx0, hy0]; exact hab
        | succ i => exact K.meetsOnce (hlow i) (hhigh i) (hxs i) (hys i) (s.meetsOnce i)
      disjoint := fun i j hij => by
        have hmiss : ∀ {q : SimpleClosedCurve (𝓡 2) S'.carrier} {S : Set s.surface.carrier},
            (∀ y ∈ q.range, (k y).1 ∉ bentOutside π B) → S ⊆ bentOutside π B →
            Disjoint q.range (outsideLift k '' S) := fun hq hS => disjoint_left.2 <| by
          rintro _ hy ⟨y, hyS, rfl⟩
          exact hq _ hy (by rw [K.apply_lift (hS hyS)]; exact hS hyS)
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact absurd rfl hij
        · rw [hx0, hyr]; exact hmiss ha₁ (hhigh _)
        · rw [hy0, hxr]; exact (hmiss hb₁ (hlow _)).symm
        · rw [hxr, hyr]
          exact (s.disjoint _ _ fun e' => hij (congrArg Fin.succ e')).image K.injOn_lift (hlow _)
            (hhigh _) }
  -- the word
  set w₁ := W.map (· 1) with hw₁
  have hw₁O : ∀ b ∈ w₁, range b.band ⊆ bentOutside π B := by
    simp only [hw₁, List.forall_mem_map]
    exact hW1
  obtain ⟨w', hw'⟩ := K.exists_word w₁ hw₁O
  obtain ⟨hcomm, hfix⟩ := K.toDiffeomorph_lift hw' hw₁O
  obtain ⟨hh, hhi, hT⟩ := TwistWord.exists_isotopy_of_families W hWs hWsign
  rw [hW0, ← hw₁] at hT
  refine ⟨s', w', ?_, ⟨C', hC', hC'o, ?_, ?_⟩, ?_⟩
  · intro b' hb'
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hb'
    have hn₁ : n < w₁.length := hw'.length_eq ▸ hn
    obtain ⟨hband, -⟩ := List.Forall₂.get hw' hn₁ hn
    have hAW : n < W.length := by simpa [hw₁] using hn₁
    have hA : w₁[n] = W[n] 1 := by simp [hw₁]
    have hA0 : W[n] 0 ∈ w := by
      rw [← hW0]
      exact List.mem_map.2 ⟨_, List.getElem_mem hAW, rfl⟩
    obtain ⟨hpos, hconn⟩ := hgood _ hA0
    have hO := hw₁O _ (List.getElem_mem hn₁)
    refine ⟨K.isPositive_lift hι hO (hA ▸ hWpos _ (List.getElem_mem hAW) _ hpos 1) hband, ?_⟩
    have hcore : (w₁[n]).core.range = (W[n] 0).core.range := by
      rw [hA]
      exact congrArg Set.range (funext (hWcore _ (List.getElem_mem hAW) 1))
    rw [show (w'[n]).core.range = outsideLift k '' (w₁[n]).core.range by
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
      exact congrArg Set.range (funext fun t => congrFun hband (t, 0))]
    refine (K.isPreconnected_compl_lift hB ?_ ?_ (hcore ▸ hconn)).1
    · rw [SimpleClosedCurve.range, ← (w₁[n]).core.periodic.image_Icc one_pos 0]
      exact (isCompact_Icc.image (w₁[n]).core.contMDiff_toFun.continuous).isClosed
    · rintro _ ⟨t, rfl⟩
      exact hO (mem_range_self _)
  · -- the lower discs
    have hO₁ : ∀ i, TwistWord.toDiffeomorph w₁ '' (s.low.curve i).range ⊆ bentOutside π B :=
      fun i => by
        rintro _ ⟨p, hp, rfl⟩
        exact (hcomm p (hlow i hp)).1
    refine (congrArg (BoundDisjointDiscsIn _) (funext fun i => ?_)).mpr
      ((H₁.boundDisjointDiscsIn_cons hC₁ hO₁ ha₃).1 ?_ hdA)
    · cases i using Fin.cases with
      | zero =>
        change (fun q => C' (q, 0)) '' (TwistWord.toDiffeomorph w' '' (x'.curve 0).range) = _
        rw [hx0, image_congr (s := a'.range) (g := id) (fun q hq => hfix q fun p hp e' =>
          ha₁ q hq (by rw [← e', K.apply_lift hp]; exact hp)), image_id, ha₄, Fin.cons_zero]
      | succ i =>
        change (fun q => C' (q, 0)) '' (TwistWord.toDiffeomorph w' '' (x'.curve i.succ).range) = _
        rw [hxr, image_image (g := TwistWord.toDiffeomorph w'), image_congr
          (f := fun p => TwistWord.toDiffeomorph w' (outsideLift k p)) fun p hp =>
            (hcomm p (hlow i hp)).2, ← image_image (g := outsideLift k),
          image_lift_eq (c := C₁) hrel (hO₁ i), Fin.cons_succ]
    · refine (congrArg (BoundDisjointDiscsIn _) (funext fun i => ?_)).mpr
        ((hC.boundDisjointDiscsIn_isotopy
        (hgs.isIsotopicToIdIn_univ.comp hhi.isIsotopicToIdIn_univ).isCompactlyIsotopicToId _).1
          hdlow)
      rw [hT]
      simp only [image_image]
      rfl
  · -- the upper discs
    refine (congrArg (BoundDisjointDiscsIn _) (funext fun i => ?_)).mpr
      ((H₁.boundDisjointDiscsIn_cons hC₁ hhigh hb₃).2 ?_ hdB)
    · cases i using Fin.cases with
      | zero =>
        change (fun q => C' (q, 0)) '' (y'.curve 0).range = _
        rw [hy0, hb₄, Fin.cons_zero]
      | succ i =>
        change (fun q => C' (q, 0)) '' (y'.curve i.succ).range = _
        rw [hyr, image_lift_eq (c := C₁) hrel (hhigh i), Fin.cons_succ]
    · refine (congrArg (BoundDisjointDiscsIn _) (funext fun i => ?_)).mpr
        ((hC.boundDisjointDiscsIn_isotopy hgs _).2 hdhigh)
      rw [image_image]
  · refine .trans _ _ _ (hW0 ▸ s.collar.equivalent_of_families W hWs hWsign) ?_
    exact s.collar.isKirbyEquivalent_pushed c' hagree hw' hw₁O

end Canon
