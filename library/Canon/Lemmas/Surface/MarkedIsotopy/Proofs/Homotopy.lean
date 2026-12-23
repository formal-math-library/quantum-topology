/-
Smooth isotopies from homotopies, on surfaces with marked points.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Surface.MarkedIsotopy.Proofs.Closed
import Canon.Lemmas.Surface.MarkedIsotopy.Proofs.Points

/-!
# From homotopies to smooth isotopies on surfaces with marked points

Let `P` be a finite set of interior points of a compact oriented surface, which may have several
components, and `φ` a diffeomorphism that is the identity near `P`. Let a homotopy lead from the
identity to `φ` that keeps the boundary and the complement of `P`, and let points near every marked
point run through null-homotopic loops off `P`. Then `φ` is smoothly isotopic to the identity, and
the isotopy fixes a neighbourhood of `P` and the boundary points that the homotopy fixes.

## Main results

* `Surface.exists_mem_isotopyGroup_of_homotopy`.
-/

open Set Function Filter Topology Manifold
open StableMappingClass.EarleEells StatementNotions.OpenModuli
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A surface has no isolated points. -/
theorem nhdsNE_neBot_of_surface (x : S) : (𝓝[≠] x).NeBot := by
  refine ⟨fun h => ?_⟩
  rw [← isOpen_singleton_iff_punctured_nhds] at h
  obtain ⟨W, hWo, ⟨y, hy⟩, hWt, hW⟩ := (𝓡∂ 2).exists_isOpen_symm_mem_interior x (h.mem_nhds rfl)
  have := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 2)) y
  exact infinite_of_mem_nhds y (hWo.mem_nhds hy) (Set.Subsingleton.finite fun a ha b hb =>
    (extChartAt (𝓡∂ 2) x).symm.injOn (hWt ha) (hWt hb) ((hW a ha).1.trans (hW b hb).1.symm))

variable [CompactSpace S] [T2Space S]

/-- **From homotopies to smooth isotopies, with marked points.** -/
theorem exists_mem_isotopyGroup_of_homotopy (o : Manifold.Orientation (𝓡∂ 2) S) {P : Set S}
    (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hφ : ∀ p ∈ P, ∀ᶠ x in 𝓝 p, φ x = x)
    {F : I × S → S} (hF : Continuous F) (h0 : ∀ x, F (0, x) = x) (h1 : ∀ x, F (1, x) = φ x)
    (hFb : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, F (t, x) ∈ (𝓡∂ 2).boundary S)
    (hFP : ∀ t, ∀ x ∉ P, F (t, x) ∉ P)
    (htrack : ∀ p ∈ P, ∃ᶠ x in 𝓝[≠] p, ∃ G : C(I × I, S), (∀ t, G (0, t) = F (t, x)) ∧
      (∀ t, G (1, t) = x) ∧ (∀ s, G (s, 0) = x ∧ G (s, 1) = x) ∧ ∀ w, G w ∉ P) :
    ∃ U : Set S, IsOpen U ∧ P ⊆ U ∧ φ.toEquiv ∈ isotopyGroup (𝓡∂ 2)
      (U ∪ {b | b ∈ (𝓡∂ 2).boundary S ∧ ∀ t, F (t, b) = b}) := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hfin : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  -- the components without boundary and without marked points
  let T' : Set (ConnectedComponents S) :=
    {i | Disjoint (connectedComponent (Quot.out i)) ((𝓡∂ 2).boundary S ∪ P)}
  let T : Set S := ConnectedComponents.mk ⁻¹' T'
  have hT : IsClopen T := (isClopen_discrete T').preimage ConnectedComponents.continuous_coe
  have hq : ∀ i : ConnectedComponents S, ((Quot.out i : S) : ConnectedComponents S) = i :=
    Quot.out_eq
  have hout : ∀ x : S, connectedComponent (Quot.out (x : ConnectedComponents S)) =
      connectedComponent x := fun x => ConnectedComponents.coe_eq_coe.1 (hq _)
  have hcomp : ∀ t (x : S), ((F (t, x) : S) : ConnectedComponents S) = x := fun t x =>
    ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range (hF.comp
      (continuous_id.prodMk continuous_const))).subset_connectedComponent ⟨0, h0 x⟩ ⟨t, rfl⟩)
  have hTd : ∀ x ∈ T, x ∉ (𝓡∂ 2).boundary S ∪ P := fun x hx h =>
    disjoint_left.1 (show Disjoint _ _ from hx) (hout x ▸ mem_connectedComponent) h
  -- on them the smooth isotopy comes from the closed case
  have hA : ∀ i : ConnectedComponents S, ∃ A : Move (𝓡∂ 2) ℝ S, (∀ y, A.toFun (0, y) = y) ∧
      (i ∈ T' → ∀ y : S, (y : ConnectedComponents S) = i → A.toFun (1, y) = φ y) ∧
      ∀ t, ∀ y ∉ {y : S | (y : ConnectedComponents S) = i ∧ i ∈ T'}, A.toFun (t, y) = y :=
    fun i => by
    by_cases hi : i ∈ T'
    · obtain ⟨A, hA0, hA1, hAoff⟩ := exists_move_of_closed_component o hF h0 h1
        (x := Quot.out i) ((show Disjoint _ _ from hi).mono_right subset_union_left)
      have hmem : ∀ y : S, (y : ConnectedComponents S) = i ↔ y ∈ connectedComponent (Quot.out i) :=
        fun y => by rw [← ConnectedComponents.coe_eq_coe', hq]
      exact ⟨A, hA0, fun _ y hy => hA1 y ((hmem y).1 hy), fun t y hy =>
        hAoff t y fun h => hy ⟨(hmem y).2 h, hi⟩⟩
    · exact ⟨Move.refl _ _ _, fun _ => rfl, fun h => absurd h hi, fun _ _ _ => rfl⟩
  choose A hA0 hA1 hAoff using hA
  obtain ⟨B, hB, hBoff⟩ := exists_move_of_disjoint (R := fun i =>
    {y : S | (y : ConnectedComponents S) = i ∧ i ∈ T'}) (fun i j hij =>
      disjoint_left.2 fun y hy hy' => hij (hy.1.symm.trans hy'.1)) A hAoff
  have hBT : ∀ t, ∀ x ∉ T, B.toFun (t, x) = x := fun t x hx =>
    hBoff t x fun i hi => hx (show _ ∈ T' from hi.1 ▸ hi.2)
  have hB1 : ∀ x ∈ T, B.toFun (1, x) = φ x := fun x hx =>
    (hB _ 1 x ⟨rfl, hx⟩).trans (hA1 _ hx x rfl)
  have hB0 : ∀ x, B.toFun (0, x) = x := fun x => by
    by_cases hx : x ∈ T
    · exact (hB _ 0 x ⟨rfl, hx⟩).trans (hA0 _ x)
    · exact hBT 0 x hx
  have hBmem : ∀ x, B.invFun (1, x) ∈ T ↔ x ∈ T := fun x => by
    constructor
    · intro h
      have h2 := hcomp 1 (B.invFun (1, x))
      rw [h1, ← hB1 _ h, B.right_inv] at h2
      exact show _ ∈ T' from h2 ▸ h
    · intro h
      by_contra h'
      have h2 := hBT 1 _ h'
      rw [B.right_inv] at h2
      exact h' (h2 ▸ h)
  -- what is left is the identity on them
  let ψ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S := (member B 1).symm.trans φ
  have hψT : ∀ x ∈ T, ψ x = x := fun x hx =>
    (hB1 _ ((hBmem x).2 hx)).symm.trans (B.right_inv 1 x)
  have hψ : ∀ x ∉ T, ψ x = φ x := fun x hx => congrArg φ (invFun_eq_of_toFun_eq B (hBT 1 x hx))
  -- each of them gets an auxiliary marked point
  let Q : Set S := {q | q ∈ T ∧ Quot.out (q : ConnectedComponents S) = q}
  have hQ : Q.Finite := (finite_range fun i : ConnectedComponents S => (Quot.out i : S)).subset
    fun q hq => ⟨_, hq.2⟩
  have hTF : ∀ t x, F (t, x) ∈ T ↔ x ∈ T := fun t x => by
    show _ ∈ T' ↔ _ ∈ T'
    rw [hcomp]
  let F' : I × S → S := fun w => if w.2 ∈ T then w.2 else F w
  have hF'T : ∀ t, ∀ x ∈ T, F' (t, x) = x := fun t x hx => if_pos hx
  have hF' : ∀ t, ∀ x ∉ T, F' (t, x) = F (t, x) := fun t x hx => if_neg hx
  have hF'c : Continuous F' := by
    refine Continuous.if (fun w hw => ?_) continuous_snd hF
    have h2 := (hT.preimage (continuous_snd : Continuous (Prod.snd : I × S → S))).frontier_eq
    exact absurd (h2.subset hw) (notMem_empty w)
  have hbT : ∀ x ∈ (𝓡∂ 2).boundary S, x ∉ T := fun x hx hxT => hTd x hxT (Or.inl hx)
  have hPT : ∀ x ∈ P, x ∉ T := fun x hx hxT => hTd x hxT (Or.inr hx)
  obtain ⟨U, hU, hPU, hUψ⟩ := exists_mem_isotopyGroup_of_components o (P := P ∪ Q) (hP.union hQ)
    (union_subset hPi fun q hq => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint q).2 fun hqb =>
      hbT q hqb hq.1)
    (fun x => by
      by_cases hx : x ∈ T
      · refine ⟨Quot.out (x : ConnectedComponents S), ?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
        · rw [← hout x]
          exact mem_connectedComponent
        · show _ ∈ T'
          rw [hq]
          exact hx
        · rw [hq]
      · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.1 (show ¬ Disjoint _ _ from hx)
        exact ⟨y, hout x ▸ hy, hy'.imp_right Or.inl⟩)
    (φ := ψ)
    (fun p hp => by
      rcases hp with hp | hp
      · filter_upwards [hφ p hp, hT.compl.isOpen.mem_nhds (hPT p hp)] with x hx hxT
        rw [hψ x hxT, hx]
      · filter_upwards [hT.isOpen.mem_nhds hp.1] with x hx
        exact hψT x hx)
    (F := F') hF'c
    (fun x => by
      by_cases hx : x ∈ T
      · exact hF'T 0 x hx
      · rw [hF' 0 x hx, h0])
    (fun x => by
      by_cases hx : x ∈ T
      · rw [hF'T 1 x hx, hψT x hx]
      · rw [hF' 1 x hx, h1, hψ x hx])
    (fun t x hx => by
      rw [hF' t x (hbT x hx)]
      exact hFb t x hx)
    (fun t x hx => by
      by_cases hxT : x ∈ T
      · rwa [hF'T t x hxT]
      · rw [hF' t x hxT]
        exact fun h => h.elim (hFP t x fun h => hx (Or.inl h)) fun h => hxT ((hTF t x).1 h.1))
    (fun p hp => by
      rcases hp with hp | hp
      · refine ((htrack p hp).and_eventually (eventually_nhdsWithin_of_eventually_nhds
          (hT.compl.isOpen.mem_nhds (hPT p hp)))).mono ?_
        rintro x ⟨⟨G, hG0, hG1, hGe, hGP⟩, hxT⟩
        refine ⟨G, fun t => by rw [hF' t x hxT, hG0], hG1, hGe, fun w hw => ?_⟩
        rcases hw with hw | hw
        · exact hGP w hw
        · exact hxT (hG1 0 ▸ eq_univ_iff_forall.1
            ((hT.preimage G.continuous).eq_univ ⟨w, hw.1⟩) (1, 0))
      · have := nhdsNE_neBot_of_surface p
        refine Eventually.frequently ?_
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := p)))] with x hxp hx
        have hx' : (x : ConnectedComponents S) = p := ConnectedComponents.coe_eq_coe'.2 hx
        have hxT : x ∈ T := show _ ∈ T' from hx' ▸ hp.1
        refine ⟨ContinuousMap.const _ x, fun t => (hF'T t x hxT).symm, fun _ => rfl,
          fun _ => ⟨rfl, rfl⟩, fun w hw => ?_⟩
        rcases hw with hw | hw
        · exact hPT x hw hxT
        · exact hxp (hw.2.symm.trans ((congrArg Quot.out hx').trans hp.2)))
  refine ⟨U ∩ Tᶜ, hU.inter hT.compl.isOpen, fun p hp => ⟨hPU (Or.inl hp), hPT p hp⟩, ?_⟩
  have h2 : (member B 1).toEquiv ∈ isotopyGroup (𝓡∂ 2)
      (U ∩ Tᶜ ∪ {b | b ∈ (𝓡∂ 2).boundary S ∧ ∀ t, F (t, b) = b}) :=
    ⟨B, hB0, fun _ => rfl, fun t x hx => hBT t x (hx.elim And.right fun h => hbT x h.1)⟩
  have h3 : ψ.toEquiv ∈ isotopyGroup (𝓡∂ 2)
      (U ∩ Tᶜ ∪ {b | b ∈ (𝓡∂ 2).boundary S ∧ ∀ t, F (t, b) = b}) := by
    obtain ⟨K, hK0, hK1, hK⟩ := hUψ
    exact ⟨K, hK0, hK1, fun t x hx => hK t x (hx.imp And.left fun h =>
      ⟨h.1, fun t => (hF' t x (hbT x h.1)).trans (h.2 t)⟩)⟩
  convert mul_mem h3 h2 using 1
  exact Equiv.ext fun x => congrArg φ (B.left_inv 1 x).symm

end Surface
