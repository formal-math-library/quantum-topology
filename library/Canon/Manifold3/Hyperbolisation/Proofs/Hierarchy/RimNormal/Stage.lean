/-
Surfaces without shortcuts meet lifted cusps of every shape as cuts ask.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.CuspLines
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.CuspModel

/-!
# Surfaces without shortcuts and lifted cusps

Let a two-sided surface have essential rim circles, no shortcut along the frontier of an injective
cusp part made of tori, annuli and discs, and only trivial bigons along the boundary. Then the rim
avoids the discs, crosses the frontier at sides only, each of its arcs runs between two lifted
sides, and a lifted surface meets each lifted cusp component in one line or arc at most.

## Main definitions

* `Manifold3.Hyperbolisation.IsRimStage C B K Q L`: the hypotheses on surface and cusp part.

## Main results

* `Manifold3.Hyperbolisation.IsRimStage.inter_subset`: crossings at sides.
* `Manifold3.Hyperbolisation.IsRimStage.span`: every arc runs between two sides.
* `Manifold3.Hyperbolisation.IsRimStage.once`: one line or arc in a lifted cusp component.
-/

noncomputable section

open Set Metric Function Topology Filter Complex Jordan
open scoped Real

namespace Manifold3.Hyperbolisation

variable {M : Type} [TopologicalSpace M]

/-- The surface of `C` has essential rim circles in the boundary `B`, only trivial bigons there and
no shortcut along the frontier `Q` of the cusp part `K`, whose components are tori, annuli between
sides and discs. -/
structure IsRimStage (C : Canon.TwoSidedCut M) (B K Q L : Set M) : Prop where
  rimmed : IsRimmedCut C B
  bigons : HasRimBigons C.surface B
  crossing : IsFrontierCrossing C Q
  shortcut : HasNoShortcut C.surface Q
  chart : ∀ x : B, ∃ e : OpenPartialHomeomorph B ℂ, x ∈ e.source
  isClosed : IsClosed K
  subset : K ⊆ B
  frontier : Q = K ∩ closure (B \ K)
  injective : IsPi1Injective K
  cases : HasCuspCases K Q
  isOpen_inner : ∀ x ∈ K, ∃ O, IsOpen O ∧ connectedComponentIn K x \ Q = B ∩ O
  sides_subset : L ⊆ Q
  annulus_sides : ∀ z ∈ Q, z ∈ L ∨ Nonempty (closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn K z)

namespace IsRimStage

variable {C : Canon.TwoSidedCut M} {B K Q L : Set M} (h : IsRimStage C B K Q L)
include h

/-- The frontier lies in the cusp part. -/
theorem frontier_mem {z : M} (hz : z ∈ Q) : z ∈ K := (h.frontier.le hz).1

/-- The frontier is closed. -/
theorem isClosed_frontier : IsClosed Q := h.frontier ▸ h.isClosed.inter isClosed_closure

/-- A lifted frontier component in a compact set is compact. -/
theorem isCompact_component {W : Type} [TopologicalSpace W] {p : W → M} (hp : Continuous p)
    {w : W} {R : Set W} (hR : IsCompact R)
    (hsub : connectedComponentIn (p ⁻¹' Q) w ⊆ R) :
    IsCompact (connectedComponentIn (p ⁻¹' Q) w) := by
  refine hR.of_isClosed_subset ?_ hsub
  by_cases hw : w ∈ p ⁻¹' Q
  · rw [connectedComponentIn_eq_image hw]
    exact (h.isClosed_frontier.preimage hp).isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hw]
    exact isClosed_empty

variable [T2Space M]

/-- The rim crosses the frontier. -/
theorem crosses {z : M} (hz : z ∈ Q ∩ C.surface) :
    z ∈ closure ((K ∩ (C.surface ∩ B)) \ {z}) ∧ z ∈ closure ((C.surface ∩ B) \ K) :=
  mem_closure_of_both_sides h.chart h.isClosed h.subset h.frontier h.crossing hz
    (h.cases.mem_closure_inner (h.frontier_mem hz.1) hz.1)

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
include hloc

variable {W : Type} [TopologicalSpace W] {p : W → M} (hp : Canon.IsUniversalCover p)
include hp

/-- Two crossings of one lifted surface with one lifted frontier line are one. -/
theorem eq_of_line {x y : W} (hxS : p x ∈ C.surface)
    (hy : y ∈ connectedComponentIn (p ⁻¹' C.surface) x) {A : Set W} (hA : IsPreconnected A)
    (hAQ : A ⊆ p ⁻¹' Q) (hxA : x ∈ A) (hyA : y ∈ A) : y = x :=
  (eq_of_component_eq hloc h.crossing h.shortcut hp ⟨hAQ hxA, hxS⟩ hy
    (hA.subset_connectedComponentIn hxA hAQ hyA)).1

omit hloc [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- **The lifted piece of the rim in the cusp part**: a whole lifted rim circle without crossing,
or an arc with two ends. -/
theorem rim_dichotomy {w : W} (hw : p w ∈ C.surface ∩ K) :
    (Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w) (p ⁻¹' Q) ∧
      connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w =
        connectedComponentIn (p ⁻¹' (C.surface ∩ B)) w) ∨
    ∃ a b, a ≠ b ∧ connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w ∩ p ⁻¹' Q = {a, b} := by
  have hc := hp.isCoveringMap.continuous
  have hwB : p w ∈ C.surface ∩ B := ⟨hw.1, h.subset hw.2⟩
  obtain ⟨e, he, her, U, hU, heU⟩ := h.rimmed.circle (p w) hwB
  have himg : ∀ {Z : Set M}, p w ∈ Z →
      p '' connectedComponentIn (p ⁻¹' Z) w ⊆ connectedComponentIn Z (p w) := fun hwZ =>
    (isPreconnected_connectedComponentIn.image p hc.continuousOn).subset_connectedComponentIn
      ⟨w, mem_connectedComponentIn hwZ, rfl⟩
      ((image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset _ _))
  have heB : range e ⊆ C.surface ∩ B := her ▸ connectedComponentIn_subset _ _
  have hmono : connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w ⊆
      connectedComponentIn (p ⁻¹' (C.surface ∩ B)) w :=
    connectedComponentIn_mono w (preimage_mono (inter_subset_inter_right _ h.subset))
  have hZe : connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w ⊆ p ⁻¹' range e := fun y hy =>
    her.ge (himg hwB ⟨y, hmono hy, rfl⟩)
  by_cases hd : Disjoint (range e) Q
  · refine Or.inl ⟨disjoint_left.2 fun y hy hyQ => hd.le_bot ⟨hZe hy, hyQ⟩, hmono.antisymm ?_⟩
    have heK : range e ⊆ K := fun y hy => by_contra fun hyK => by
      obtain ⟨q, hq, hqK, hqc⟩ := exists_mem_closure_compl (Z := Subtype.val ⁻¹' K)
        (s := (Subtype.val ⁻¹' range e : Set B))
        (by
          rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset
            (fun z hz => Subtype.range_coe.ge (heB hz).2)]
          exact isPreconnected_range he.continuous)
        (h.isClosed.preimage continuous_subtype_val)
        (x := ⟨p w, hwB.2⟩) (her.ge (mem_connectedComponentIn hwB)) hw.2
        (y := ⟨y, (heB hy).2⟩) hy hyK
      refine hd.le_bot ⟨hq, h.frontier.ge ⟨hqK, ?_⟩⟩
      exact closure_mono (s := Subtype.val '' (Subtype.val ⁻¹' K : Set B)ᶜ)
        (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩)
        (image_closure_subset_closure_image continuous_subtype_val ⟨q, hqc, rfl⟩)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hwB) fun y hy => ?_
    exact ⟨(connectedComponentIn_subset _ _ hy).1, heK (her.ge (himg hwB ⟨y, hy, rfl⟩))⟩
  right
  obtain ⟨q, hqe, hqQ⟩ := not_disjoint_iff.1 hd
  have hlocal : ∀ {A : Set M} {z : M}, z ∈ range e → z ∈ closure A →
      z ∈ closure (U ∩ A) := fun hz hA => hU.inter_closure ⟨(heU.le hz).2, hA⟩
  have hsub : ∀ x, x ∈ U → x ∈ C.surface ∩ B → x ∈ range e := fun x hx hx' => heU.ge ⟨hx', hx⟩
  have hout : ∃ u, e u ∉ K := by
    obtain ⟨_, hx, hxB, hxK⟩ := mem_closure_iff.1 (h.crosses ⟨hqQ, (heB hqe).1⟩).2 U hU
      (heU.le hqe).2
    obtain ⟨u, rfl⟩ := hsub _ hx hxB
    exact ⟨u, hxK⟩
  obtain ⟨a, b, hab, hαQ⟩ := exists_pair_component he h.isClosed
    (h.crossing.finite.subset (inter_subset_inter_right _ fun x hx => (heB hx).1)) hout
    (fun x hx => h.frontier.ge ⟨hx.1, closure_mono (sdiff_subset_sdiff_left
      fun y hy => (heB hy).2) hx.2⟩)
    (fun z hz => by
      obtain ⟨hin, hout⟩ := h.crosses ⟨hz.1, (heB hz.2).1⟩
      have h1 : U ∩ ((C.surface ∩ B) \ K) ⊆ range e \ K := fun x hx =>
        ⟨hsub x hx.1 hx.2.1, hx.2.2⟩
      have h2 : U ∩ ((K ∩ (C.surface ∩ B)) \ {z}) ⊆ (range e ∩ K) \ {z} := fun x hx =>
        ⟨⟨hsub x hx.1 hx.2.1.2, hx.2.1.1⟩, hx.2.2⟩
      exact ⟨closure_mono h1 (hlocal hz.2 hout), closure_mono h2 (hlocal hz.2 hin)⟩)
    (⟨her.ge (mem_connectedComponentIn hwB), hw.2⟩ : p w ∈ range e ∩ K)
  -- the circle without a point outside is an arc
  obtain ⟨u, hu⟩ := hout
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  let f : Ioo θ (θ + 2 * π) → M := fun t => e (Circle.exp t)
  have hf : IsEmbedding f := he.comp (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (by fun_prop) (fun s t hst => Subtype.ext ?_)
    (isOpenMap_circleExp.comp isOpen_Ioo.isOpenMap_subtype_val)).isEmbedding
  swap
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hst
    have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, s.2.2, t.2.1]
    have h2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, s.2.1, t.2.2]
    have : k < 1 := by exact_mod_cast h1
    have : -1 < k := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    simpa using hk
  have : ContractibleSpace (Ioo θ (θ + 2 * π)) := (convex_Ioo _ _).contractibleSpace
    (nonempty_Ioo.2 (by linarith [Real.pi_pos]))
  have : LocallyPathConnectedSpace (Ioo θ (θ + 2 * π)) := isOpen_Ioo.locallyPathConnectedSpace
  have := hf.toHomeomorph.symm.contractibleSpace
  have := hf.toHomeomorph.symm.isOpenEmbedding.locallyPathConnectedSpace
  have hfr : range f ∩ K = range e ∩ K := by
    refine Subset.antisymm (inter_subset_inter_left _ ?_) ?_
    · rintro _ ⟨t, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨⟨v, rfl⟩, hv⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective v
      obtain ⟨t, ht, hts⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos s θ
      rw [hts] at hv ⊢
      exact ⟨⟨⟨t, ht.1.lt_of_ne fun h' => hu (h' ▸ hv), ht.2⟩, rfl⟩, hv⟩
  have hwf : p w ∈ range f ∩ K := hfr.ge ⟨her.ge (mem_connectedComponentIn hwB), hw.2⟩
  obtain ⟨σ, hσp, hσw, hσr⟩ := exists_section_component hp.isCoveringMap hwf.1
  have hω := connectedComponentIn_preimage_eq_image (B := K) hc hσp hwf hσw hσr
  have hZ : connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w =
      connectedComponentIn (p ⁻¹' (range f ∩ K)) w := by
    rw [hfr]
    exact Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hw)
        fun y hy => ⟨hZe hy, (connectedComponentIn_subset _ _ hy).2⟩)
      (connectedComponentIn_mono w (preimage_mono (inter_subset_inter_left _
        fun y hy => (heB hy).1)))
  rw [hZ, hω]
  rw [← hfr] at hαQ
  have hα : connectedComponentIn (range f ∩ K) (p w) ⊆ range f :=
    (connectedComponentIn_subset _ _).trans inter_subset_left
  obtain ⟨haα, haQ⟩ := hαQ.ge (Or.inl rfl : a ∈ ({a, b} : Set M))
  obtain ⟨hbα, hbQ⟩ := hαQ.ge (Or.inr rfl : b ∈ ({a, b} : Set M))
  refine ⟨σ ⟨a, hα haα⟩, σ ⟨b, hα hbα⟩,
    fun h' => hab (by simpa only [hσp] using congrArg p h'), ?_⟩
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    rw [mem_preimage, hσp] at hz
    rcases hαQ.le ⟨hx, hz⟩ with h' | h'
    · exact .inl (congrArg σ (Subtype.ext h'))
    · exact .inr (congrArg σ (Subtype.ext h'))
  · rintro (rfl | rfl)
    · exact ⟨⟨_, haα, rfl⟩, by rw [mem_preimage, hσp]; exact haQ⟩
    · exact ⟨⟨_, hbα, rfl⟩, by rw [mem_preimage, hσp]; exact hbQ⟩

omit hp in
/-- **Crossings at sides only.** -/
theorem inter_subset (hW : ∃ (W : Type) (_ : TopologicalSpace W) (p : W → M),
      Canon.IsUniversalCover p) : Q ∩ C.surface ⊆ L := by
  refine inter_subset_sides hloc h.crossing h.shortcut hW fun z hz =>
    (h.annulus_sides z hz).imp id ?_
  rintro ⟨e⟩ W _ p hp w rfl
  obtain ⟨φ, -, -, hφr⟩ := exists_lifted_disc hp h.injective (h.frontier_mem hz) e
  exact h.isCompact_component hp.isCoveringMap.continuous (hφr ▸ isCompact_range φ.continuous)
    (connectedComponentIn_mono w (preimage_mono fun x => h.frontier_mem))

/-- **Every arc runs between two lifted sides.** -/
theorem span (hQS : Q ∩ C.surface ⊆ L) {w : W} (hw : p w ∈ C.surface ∩ K) :
    Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w)
        (p ⁻¹' (L ∪ closure (B \ K))) ∨
      ∃ a b, connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w ∩ p ⁻¹' L = {a, b} ∧
        connectedComponentIn (p ⁻¹' L) a ≠ connectedComponentIn (p ⁻¹' L) b := by
  rcases h.rim_dichotomy hp hw with ⟨hd, -⟩ | ⟨a, b, hab, hZ⟩
  · refine Or.inl (disjoint_left.2 fun y hy hy' => hd.le_bot ⟨hy, ?_⟩)
    exact hy'.elim (fun hL => h.sides_subset hL)
      fun hc => h.frontier.ge ⟨(connectedComponentIn_subset _ _ hy).2, hc⟩
  refine Or.inr ⟨a, b, Subset.antisymm
    (fun y hy => hZ.le ⟨hy.1, h.sides_subset hy.2⟩)
    (fun y hy => ⟨(hZ.ge hy).1,
      hQS ⟨(hZ.ge hy).2, (connectedComponentIn_subset _ _ (hZ.ge hy).1).1⟩⟩), fun hsame => ?_⟩
  obtain ⟨ha, haQ⟩ := hZ.ge (Or.inl rfl : a ∈ ({a, b} : Set W))
  obtain ⟨hb, hbQ⟩ := hZ.ge (Or.inr rfl : b ∈ ({a, b} : Set W))
  have hbS := connectedComponentIn_subset _ _ hb
  refine hab (h.eq_of_line hloc hp (connectedComponentIn_subset _ _ ha).1 ?_
    isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans (preimage_mono h.sides_subset))
    (mem_connectedComponentIn (show a ∈ p ⁻¹' L from
      hQS ⟨haQ, (connectedComponentIn_subset _ _ ha).1⟩))
    (hsame ▸ mem_connectedComponentIn (show b ∈ p ⁻¹' L from hQS ⟨hbQ, hbS.1⟩))).symm
  exact connectedComponentIn_mono a (preimage_mono inter_subset_left)
    ((connectedComponentIn_eq ha).le hb)

/-- **The rim avoids discs.** -/
theorem disc_avoided {w : W} (hw : p w ∈ C.surface ∩ K)
    (e : closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn K (p w)) : False := by
  obtain ⟨φ, hφ, hφe, hφr⟩ := exists_lifted_disc hp h.injective hw.2 e
  rcases h.rim_dichotomy hp hw with ⟨hd, hZ⟩ | ⟨a, b, hab, hZ⟩
  · -- a rim circle in a disc is null
    obtain ⟨c, hc, hcr, -⟩ := h.rimmed.circle (p w) ⟨hw.1, h.subset hw.2⟩
    have hcS : ∀ u, c u ∈ C.surface ∩ B := fun u =>
      connectedComponentIn_subset _ _ (hcr.le (mem_range_self u))
    obtain ⟨Γ, -, hΓe, hΓr, -⟩ := exists_lifted_circle hp.isCoveringMap hc (Q := C.surface ∩ B)
      (w := w) ⟨hw.1, h.subset hw.2⟩ hcr
    have hcK : ∀ u, c u ∈ connectedComponentIn K (p w) := fun u => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      obtain ⟨x, hx⟩ := hφr.ge (connectedComponentIn_mono w (preimage_mono inter_subset_right)
        (hZ.ge (hΓr.le (mem_range_self t))))
      rw [← hΓe, ← hx, hφe]
      exact (e x).2
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    let d : C(Circle, closedBall (0 : ℂ) 1) := ⟨fun u => e.symm ⟨c u, hcK u⟩, by fun_prop⟩
    let j : C(closedBall (0 : ℂ) 1, B) :=
      ⟨fun x => ⟨e x, h.subset (connectedComponentIn_subset _ _ (e x).2)⟩, by fun_prop⟩
    refine h.rimmed.essential ⟨fun u => ⟨c u, (hcS u).2⟩, by fun_prop⟩
      (hc.codRestrict B _) (fun u => (hcS u).1) ?_
    have hjd : j.comp d = ⟨fun u => ⟨c u, (hcS u).2⟩, by fun_prop⟩ :=
      ContinuousMap.ext fun u => Subtype.ext (by simp [j, d])
    rw [← hjd]
    exact ((id_nullhomotopic _).comp_left d).comp_right j
  · obtain ⟨ha, haQ⟩ := hZ.ge (Or.inl rfl : a ∈ ({a, b} : Set W))
    have haS := connectedComponentIn_subset _ _ ha
    refine (eq_of_component_eq hloc h.crossing h.shortcut hp ⟨haQ, haS.1⟩
      (mem_connectedComponentIn haS.1) (mem_connectedComponentIn haQ)).2 ?_
    refine h.isCompact_component hp.isCoveringMap.continuous
      (hφr ▸ isCompact_range φ.continuous) ?_
    rw [connectedComponentIn_eq (connectedComponentIn_mono w
      (preimage_mono inter_subset_right) ha)]
    exact connectedComponentIn_mono a (preimage_mono fun x => h.frontier_mem)

/-- **In an annulus no line is beside an arc.** -/
theorem annulus_arc_not_line {φ : C(ℝ × Icc (-1 : ℝ) 1, W)} {G : AddSubgroup ℂ}
    (hφ : IsEmbedding φ) (hG : ∀ g, g ∈ G ↔ g.re = 0 ∧ Circle.exp g.im = 1)
    (hQ : ∀ x, p (φ x) ∈ Q ↔ |(x.2 : ℝ)| = 1) (hplane : IsCuspPlane p B (φ.comp planeToStrip) G)
    (hr : range (φ.comp planeToStrip) = range φ \ p ⁻¹' Q) {w v a b : W} (hab : a ≠ b)
    (hZ : connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w ∩ p ⁻¹' Q = {a, b})
    (hwr : connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w ⊆ range φ)
    (hv : p v ∈ C.surface ∩ K) (hvd : Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) v)
      (p ⁻¹' Q))
    (hveq : connectedComponentIn (p ⁻¹' (C.surface ∩ K)) v =
      connectedComponentIn (p ⁻¹' (C.surface ∩ B)) v)
    (hvr : connectedComponentIn (p ⁻¹' (C.surface ∩ K)) v ⊆ range φ) : False := by
  set Zw := connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w
  set Zv := connectedComponentIn (p ⁻¹' (C.surface ∩ K)) v
  have hsub : Zv ⊆ range (φ.comp planeToStrip) := fun y hy =>
    hr.ge ⟨hvr hy, fun hyQ => hvd.le_bot ⟨hy, hyQ⟩⟩
  obtain ⟨z₀, hz₀⟩ := hsub (mem_connectedComponentIn hv)
  obtain ⟨F, u, hF, hu, hu0, hFu, hFi, hFr⟩ := hplane.exists_line h.rimmed hp.isCoveringMap
    (z := z₀) (by rw [hz₀]; exact hv.1) (by rw [hz₀, ← hveq]; exact hsub)
  rw [hz₀, ← hveq] at hFr
  -- the strip as a vertical strip of the plane
  let j : ℝ × Icc (-1 : ℝ) 1 → ℂ := fun x => (x.2 : ℝ) + x.1 * I
  have hj : Injective j := fun x y hxy => by
    have hre := congrArg Complex.re hxy
    have him := congrArg Complex.im hxy
    simp [j] at hre him
    exact Prod.ext him (Subtype.ext hre)
  set F' : ℝ → ℂ := fun t => j (planeToStrip (F t)) with hF'
  obtain ⟨hu1, hu2⟩ := (hG u).1 hu
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hu2
  have hF'c : Continuous F' := by fun_prop
  have hre : ∀ t, (F' t).re = 2 / π * Real.arctan (F t).re := fun t => by
    simp [F', j, planeToStrip, -Complex.ofReal_arctan, -Complex.ofReal_mul]
  have him : ∀ t, (F' t).im = (F t).im := fun t => by
    simp [F', j, planeToStrip, -Complex.ofReal_arctan, -Complex.ofReal_mul]
  have hper : ∀ t, F' (t + 1) = F' t + k * (2 * π * I) := fun t =>
    Complex.ext (by simp [hre, hFu, hu1]) (by simp [him, hFu, hk])
  have hinj : ∀ s t, cexp (F' s) = cexp (F' t) → ∃ n : ℤ, t = s + n := fun s t hst => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hst
    have h1 := congrArg Complex.re hn
    have h2 := congrArg Complex.im hn
    simp [hre, him, Real.pi_ne_zero] at h1 h2
    refine hFi s t ((hG _).2 ⟨by simp [h1], Circle.exp_eq_one.2 ⟨-n, ?_⟩⟩)
    simp only [sub_im, h2]
    push_cast
    ring
  have hk0 : k ≠ 0 := fun h0 => hu0 (Complex.ext hu1 (by simp [hk, h0]))
  obtain ⟨F₁, hF₁, hF₁r, hF₁p, hF₁i⟩ := exists_reparam_period hF'c hk0 hper hinj
  obtain ⟨hJ, hJ0, hJpre⟩ := isJordanCurve_exp_line hF₁ hF₁p hF₁i
  -- the arc with its ends continued to infinity
  obtain ⟨ha, haQ⟩ := hZ.ge (Or.inl rfl : a ∈ ({a, b} : Set W))
  obtain ⟨hb, hbQ⟩ := hZ.ge (Or.inr rfl : b ∈ ({a, b} : Set W))
  obtain ⟨xa, rfl⟩ := hwr ha
  obtain ⟨xb, rfl⟩ := hwr hb
  have hA : IsPreconnected (φ ⁻¹' Zw) := by
    rw [← hφ.isInducing.isPreconnected_image, image_preimage_eq_of_subset hwr]
    exact isPreconnected_connectedComponentIn
  -- equal second coordinates would be one frontier line
  have hne : (xa.2 : ℝ) ≠ xb.2 := fun heq => hab.symm <| by
    refine h.eq_of_line hloc hp (connectedComponentIn_subset _ _ ha).1 ?_
      (A := φ '' (univ ×ˢ {xa.2})) ((isPreconnected_univ.prod isPreconnected_singleton).image _
        φ.continuous.continuousOn) ?_ ⟨xa, ⟨trivial, rfl⟩, rfl⟩
      ⟨xb, ⟨trivial, Subtype.ext heq.symm⟩, rfl⟩
    · exact connectedComponentIn_mono _ (preimage_mono inter_subset_left)
        ((connectedComponentIn_eq ha).le hb)
    · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
      rw [mem_singleton_iff] at hx
      rw [mem_preimage, hQ, hx]
      exact (hQ xa).1 haQ
  obtain ⟨xl, xr, hxl, hxr, hl1, hr1⟩ : ∃ xl xr, φ xl ∈ Zw ∧ φ xr ∈ Zw ∧ (xl.2 : ℝ) = -1 ∧
      (xr.2 : ℝ) = 1 := by
    rcases (abs_eq zero_le_one).1 ((hQ xa).1 haQ) with h1 | h1 <;>
      rcases (abs_eq zero_le_one).1 ((hQ xb).1 hbQ) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨xb, xa, hb, ha, h2, h1⟩
    · exact ⟨xa, xb, ha, hb, h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne
  set s : Set ℂ := ((fun t : ℝ => j xr + t) '' Ici 0) ∪ j '' (φ ⁻¹' Zw) ∪
    ((fun t : ℝ => j xl - t) '' Ici 0)
  have hs : IsPreconnected s := by
    refine IsPreconnected.union (j xl) (Or.inr ⟨xl, hxl, rfl⟩) ⟨0, self_mem_Ici, by simp⟩
      (IsPreconnected.union (j xr) ⟨0, self_mem_Ici, by simp⟩ ⟨xr, hxr, rfl⟩
        (isPreconnected_Ici.image _ (by fun_prop)) (hA.image _ (by fun_prop)))
      (isPreconnected_Ici.image _ (by fun_prop))
  obtain ⟨z, hzs, hzJ⟩ := exists_exp_mem_of_unbounded hJ hJ0 hs
    (fun R => ⟨_, Or.inr ⟨|R|, mem_Ici.2 (abs_nonneg R), rfl⟩, by
      simp [j, hl1]; linarith [neg_abs_le R]⟩)
    (fun R => ⟨_, Or.inl (Or.inl ⟨|R|, mem_Ici.2 (abs_nonneg R), rfl⟩), by
      simp [j, hr1]; linarith [le_abs_self R]⟩)
  obtain ⟨t, ht⟩ := hF₁r.le (hJpre.le hzJ)
  have hbd : |z.re| < 1 := by
    have hmem : planeToStrip (F t) ∈ {x : ℝ × Icc (-1 : ℝ) 1 | |(x.2 : ℝ)| < 1} :=
      range_planeToStrip ▸ mem_range_self _
    rw [← ht]
    simpa [F', j] using hmem
  rcases hzs with (⟨r, hr0, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨r, hr0, rfl⟩
  · simp [j, hr1] at hbd
    linarith [(abs_lt.1 hbd).2, mem_Ici.1 hr0]
  · have hxv : φ x ∈ Zv := by
      rw [← hj ht]
      exact hFr.le (mem_range_self t)
    have : Zw = Zv := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hxv).symm
    exact hvd.le_bot ⟨this ▸ ha, haQ⟩
  · simp [j, hl1] at hbd
    linarith [(abs_lt.1 hbd).1, mem_Ici.1 hr0]

/-- **One piece of each lifted rim in a lifted cusp component.** -/
theorem mem_component_of_mem_inter {x y : W} (hx : p x ∈ C.surface ∩ K)
    (hyS : y ∈ connectedComponentIn (p ⁻¹' C.surface) x)
    (hyK : y ∈ connectedComponentIn (p ⁻¹' K) x) :
    y ∈ connectedComponentIn (p ⁻¹' (C.surface ∩ K)) x := by
  have hcomp : ∀ {z : W}, z ∈ connectedComponentIn (p ⁻¹' K) x →
      connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z ⊆ connectedComponentIn (p ⁻¹' K) x :=
    fun hz => connectedComponentIn_eq hz ▸
      connectedComponentIn_mono _ (preimage_mono inter_subset_right)
  have hmem : ∀ {z : W}, z ∈ connectedComponentIn (p ⁻¹' K) x → p z ∈ C.surface →
      p z ∈ C.surface ∩ K := fun hz hzS =>
    ⟨hzS, connectedComponentIn_subset (p ⁻¹' K) _ hz⟩
  have hself := mem_connectedComponentIn (F := p ⁻¹' K) (x := x) hx.2
  have hyS' : p y ∈ C.surface := connectedComponentIn_subset (p ⁻¹' C.surface) _ hyS
  rcases h.cases (p x) hx.2 with ⟨hd, ⟨e⟩⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · -- a torus
    obtain ⟨φ, G, hφ, hφr⟩ :=
      exists_torus_plane hp h.injective h.subset hx.2 hd e (h.isOpen_inner _ hx.2)
    have hoff : ∀ z ∈ connectedComponentIn (p ⁻¹' K) x, p z ∉ Q := fun z hz =>
      disjoint_left.1 hd <| by
        rw [← connectedComponentIn_preimage_component hp.isCoveringMap.continuous K hx.2] at hz
        exact connectedComponentIn_subset (p ⁻¹' connectedComponentIn K (p x)) _ hz
    have hline : ∀ z ∈ connectedComponentIn (p ⁻¹' K) x, p z ∈ C.surface →
        connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z =
          connectedComponentIn (p ⁻¹' (C.surface ∩ B)) z := fun z hz hzS => by
      rcases h.rim_dichotomy hp (hmem hz hzS) with ⟨-, he⟩ | ⟨a, b, -, hab⟩
      · exact he
      · obtain ⟨ha, haQ⟩ := hab.ge (Or.inl rfl : a ∈ ({a, b} : Set W))
        exact absurd haQ (hoff a (hcomp hz ha))
    obtain ⟨z, hz⟩ := hφr.ge hself
    obtain ⟨z', hz'⟩ := hφr.ge hyK
    subst hz hz'
    rw [hline _ hself hx.1]
    exact hφ.mem_component_of_mem hloc h.rimmed h.bigons hp
      (fun z'' hz'' => by
        have hmem'' := hφr.le (mem_range_self z'')
        rw [← hline _ hmem'' hz'', hφr]
        exact hcomp hmem'') hx.1 hyS
  · -- an annulus
    obtain ⟨φ, G, hφ, hφr, hG, hQ, hplane, hr⟩ :=
      exists_annulus_strip hp h.injective h.subset hx.2 e he (h.isOpen_inner _ hx.2)
    rw [← hφr] at hr hcomp hmem hself hyK
    rcases h.rim_dichotomy hp hx with ⟨hd, heq⟩ | ⟨a, b, hab, hZ⟩
    · -- only lines
      have hline : ∀ z ∈ range φ, p z ∈ C.surface →
          Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z) (p ⁻¹' Q) ∧
          connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z =
            connectedComponentIn (p ⁻¹' (C.surface ∩ B)) z := fun z hz hzS => by
        rcases h.rim_dichotomy hp (hmem hz hzS) with he | ⟨a, b, hab, hZ⟩
        · exact he
        · exact (h.annulus_arc_not_line hloc hp hφ hG hQ hplane hr hab hZ (hcomp hz) hx hd heq
            (hcomp hself)).elim
      have hin : ∀ z ∈ range φ, p z ∈ C.surface → z ∈ range (φ.comp planeToStrip) := fun z hz hzS =>
        hr.ge ⟨hz, fun hzQ => (hline z hz hzS).1.le_bot
          ⟨mem_connectedComponentIn (hmem hz hzS), hzQ⟩⟩
      obtain ⟨z, hz⟩ := hin x hself hx.1
      obtain ⟨z', hz'⟩ := hin y hyK hyS'
      subst hz hz'
      rw [heq]
      exact hplane.mem_component_of_mem hloc h.rimmed h.bigons hp
        (fun z'' hz'' => by
          obtain ⟨h1, h2⟩ := hline _ (hr.le (mem_range_self z'')).1 hz''
          rw [← h2]
          exact fun y' hy' => hr.ge ⟨hcomp (hr.le (mem_range_self z'')).1 hy',
            fun hyQ => h1.le_bot ⟨hy', hyQ⟩⟩) hx.1 hyS
    · -- only arcs
      rcases h.rim_dichotomy hp (hmem hyK hyS') with ⟨hd, heq⟩ | ⟨a', b', hab', hZ'⟩
      · exact (h.annulus_arc_not_line hloc hp hφ hG hQ hplane hr hab hZ (hcomp hself)
          (hmem hyK hyS') hd heq (hcomp hyK)).elim
      obtain ⟨ha, haQ⟩ := hZ.ge (Or.inl rfl : a ∈ ({a, b} : Set W))
      obtain ⟨hb, hbQ⟩ := hZ.ge (Or.inr rfl : b ∈ ({a, b} : Set W))
      obtain ⟨ha', haQ'⟩ := hZ'.ge (Or.inl rfl : a' ∈ ({a', b'} : Set W))
      obtain ⟨xa, rfl⟩ := hcomp hself ha
      obtain ⟨xb, rfl⟩ := hcomp hself hb
      obtain ⟨xc, rfl⟩ := hcomp hyK ha'
      have hmono := fun z : W => connectedComponentIn_mono z
        (preimage_mono (f := p) (inter_subset_left (s := C.surface) (t := K)))
      -- all three on the lifted surface, two on one frontier line
      have hone : ∀ x₁ x₂, φ x₁ ∈ p ⁻¹' C.surface → φ x₁ ∈ p ⁻¹' Q →
          φ x₂ ∈ connectedComponentIn (p ⁻¹' C.surface) (φ x₁) → x₂.2 = x₁.2 →
            φ x₂ = φ x₁ := by
        intro x₁ x₂ hS hQ₁ hT hsame
        refine h.eq_of_line hloc hp hS hT
          (A := φ '' (univ ×ˢ {x₁.2})) ((isPreconnected_univ.prod isPreconnected_singleton).image _
            φ.continuous.continuousOn) ?_ ⟨x₁, ⟨trivial, rfl⟩, rfl⟩ ⟨x₂, ⟨trivial, hsame⟩, rfl⟩
        rintro _ ⟨x', ⟨-, hx'⟩, rfl⟩
        rw [mem_singleton_iff] at hx'
        rw [mem_preimage, hQ, hx']
        exact (hQ x₁).1 hQ₁
      have hTa : connectedComponentIn (p ⁻¹' C.surface) (φ xa) =
          connectedComponentIn (p ⁻¹' C.surface) x := (connectedComponentIn_eq (hmono x ha)).symm
      have hTb : connectedComponentIn (p ⁻¹' C.surface) (φ xb) =
          connectedComponentIn (p ⁻¹' C.surface) x := (connectedComponentIn_eq (hmono x hb)).symm
      have hTc : φ xc ∈ connectedComponentIn (p ⁻¹' C.surface) x :=
        connectedComponentIn_eq hyS ▸ hmono y ha'
      have habne : xa.2 ≠ xb.2 := fun hsame => hab (hone xa xb
        (connectedComponentIn_subset _ _ ha).1 haQ (hTa ▸ hmono x hb) hsame.symm).symm
      have hc : xc.2 = xa.2 ∨ xc.2 = xb.2 := by
        have h1 := (hQ xa).1 haQ
        have h2 := (hQ xb).1 hbQ
        have h3 := (hQ xc).1 haQ'
        rw [Ne, Subtype.ext_iff] at habne
        rw [Subtype.ext_iff, Subtype.ext_iff]
        rcases (abs_eq zero_le_one).1 h1 with h1 | h1 <;>
          rcases (abs_eq zero_le_one).1 h2 with h2 | h2 <;>
          rcases (abs_eq zero_le_one).1 h3 with h3 | h3 <;>
          simp [h1, h2, h3] at habne ⊢
      have hmeet : φ xc ∈ connectedComponentIn (p ⁻¹' (C.surface ∩ K)) x := by
        rcases hc with hc | hc
        · rw [hone xa xc (connectedComponentIn_subset _ _ ha).1 haQ (hTa ▸ hTc) hc]
          exact ha
        · rw [hone xb xc (connectedComponentIn_subset _ _ hb).1 hbQ (hTb ▸ hTc) hc]
          exact hb
      rw [connectedComponentIn_eq hmeet, ← connectedComponentIn_eq ha']
      exact mem_connectedComponentIn (hmem hyK hyS')
  · exact (h.disc_avoided hloc hp hx e).elim

/-- **One line or arc of a lifted surface in a lifted cusp component.** -/
theorem once (u v : W) : IsPreconnected (connectedComponentIn (p ⁻¹' C.surface) u ∩
    connectedComponentIn (p ⁻¹' K) v) := by
  rcases eq_empty_or_nonempty (connectedComponentIn (p ⁻¹' C.surface) u ∩
    connectedComponentIn (p ⁻¹' K) v) with he | ⟨x, hxu, hxv⟩
  · rw [he]
    exact isPreconnected_empty
  have hx : p x ∈ C.surface ∩ K :=
    ⟨connectedComponentIn_subset (p ⁻¹' C.surface) _ hxu,
      connectedComponentIn_subset (p ⁻¹' K) _ hxv⟩
  rw [connectedComponentIn_eq hxu, connectedComponentIn_eq hxv]
  convert isPreconnected_connectedComponentIn (F := p ⁻¹' (C.surface ∩ K)) (x := x) using 1
  exact Subset.antisymm (fun y hy => h.mem_component_of_mem_inter hloc hp hx hy.1 hy.2)
    (subset_inter (connectedComponentIn_mono _ (preimage_mono inter_subset_left))
      (connectedComponentIn_mono _ (preimage_mono inter_subset_right)))

end IsRimStage

end Manifold3.Hyperbolisation

end
