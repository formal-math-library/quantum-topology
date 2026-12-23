import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Count
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CutCores
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CutDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.RimBigons
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SameSigns

/-!
# The frames of children

Let a frame be in position for a sheet that is injective on fundamental groups in the open piece.
At small widths the discs in a child are the pieces of discs there and the cores are those that
reach it: this is a frame of the child. The same holds for any family of these pieces that holds
all that reach a core, if its pieces cross twice and what is off them is simply connected.

## Main results

* `Canon.Sutured.Piece.IsChildOfWidth.connectedComponentIn_inter_side`
* `Canon.Sutured.Frame.IsTransversal.eventually_exists_frame`
* `Canon.Sutured.Frame.IsPositioned.eventually_exists_childFrame`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A component of a part of a cut is its component inside the child that holds the point. -/
theorem Piece.IsChildOfWidth.connectedComponentIn_inter_side {P' : Piece N} {ε : ℝ}
    (hc : P.IsChildOfWidth φ ε P') {S : Set N} (hS : S ⊆ {y | 0 ≤ P.cutHeight φ ε y}) {x : N}
    (hxS : x ∈ S) (hx : x ∈ P'.side) :
    connectedComponentIn (P'.side ∩ S) x = connectedComponentIn S x := by
  refine (connectedComponentIn_mono x inter_subset_right).antisymm ?_
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxS) fun y hy => ⟨?_, connectedComponentIn_subset _ _ hy⟩
  obtain ⟨-, ⟨x₀, -, hside⟩, -⟩ := hc
  rw [hside, connectedComponentIn_eq (hside ▸ hx)]
  exact connectedComponentIn_mono x hS hy

/-- Where a component of `A` meets `B ∩ Z` in a preconnected set, so does a component of `A ∩ B`
meet `Z`. -/
private theorem isPreconnected_component_inter {X : Type*} [TopologicalSpace X] {A B Z : Set X}
    {x : X} (h : IsPreconnected (connectedComponentIn A x ∩ B ∩ Z)) :
    IsPreconnected (connectedComponentIn (A ∩ B) x ∩ Z) := by
  rcases (connectedComponentIn (A ∩ B) x ∩ Z).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · exact he ▸ isPreconnected_empty
  have hmem : ∀ w ∈ connectedComponentIn (A ∩ B) x, w ∈ connectedComponentIn A x ∩ B := fun w hw =>
    ⟨connectedComponentIn_mono x inter_subset_left hw, (connectedComponentIn_subset _ _ hw).2⟩
  convert h using 1
  refine Subset.antisymm (fun w hw => ⟨hmem w hw.1, hw.2⟩) fun w hw => ⟨?_, hw.2⟩
  rw [connectedComponentIn_eq hy.1]
  exact h.subset_connectedComponentIn ⟨hmem y hy.1, hy.2⟩
    (show _ ⊆ A ∩ B from fun v hv => ⟨connectedComponentIn_subset _ _ hv.1.1, hv.1.2⟩) hw

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A preconnected part of a cut that meets a child lies in it. -/
theorem Piece.IsChildOfWidth.subset_side_of_isPreconnected {P' : Piece N} {ε : ℝ}
    (hc : P.IsChildOfWidth φ ε P') {S : Set N}
    (hS : IsPreconnected S) (hS' : S ⊆ {y | 0 ≤ P.cutHeight φ ε y})
    (hne : (S ∩ P'.side).Nonempty) : S ⊆ P'.side := by
  obtain ⟨-, ⟨x₀, -, hside⟩, -⟩ := hc
  obtain ⟨y, hyS, hy⟩ := hne
  rw [hside] at hy ⊢
  rw [connectedComponentIn_eq hy]
  exact hS.subset_connectedComponentIn hyS hS'

namespace Frame.IsTransversal

variable (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include hφ hpos

omit [T2Space N] [SigmaCompactSpace N] in
/-- At small width the new sutures are transversal to the discs. -/
private theorem eventually_surjective_sutures :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ discSet P F.core F.disc,
      P.cutHeight φ δ y = 0 → P.cutSign φ y = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun z => (Piece.cutGauge φ z * P.height z, P.cutSign φ z, (F.disc z).im)) y) := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ D ∈ F.discs,
      ∀ y ∈ D ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0},
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun z => (Piece.cutGauge φ z * P.height z, P.cutSign φ z, (F.disc z).im)) y) :=
    (eventually_all_finite F.finite_discs).2 fun D hD =>
      F.eventually_surjective_crossings hφ hD hpos.off_cores
        (fun x hx => hpos.off_sutures x (F.subset_discSet hD hx.1) hx.2)
        fun x hx => hpos.transverse_edge x (F.subset_discSet hD hx)
  filter_upwards [h] with δ hδ y hy h0 hs
  exact hδ _ ⟨y, hy, rfl⟩ y ⟨mem_connectedComponentIn hy, h0, hs⟩

/-- At small widths each child has a frame with the cores that reach it and any family `A` of
pieces of the discs in it, cut out by `ψ`, that holds the pieces at the cores, if the others in it
cross twice and the regions off it are simply connected. -/
theorem eventually_exists_frame :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' → ∀ (ψ : N → ℂ) (A : Set N),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ →
      A ⊆ P'.side ∩ discSet P F.core F.disc →
      (∀ x ∈ A,
        connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ ε y}) x ⊆ A) →
      (∀ x ∈ P'.side ∩ discSet P F.core F.disc, (∃ i, F.core i x = 0) → x ∈ A) →
      (∀ x ∈ P'.side ∩ offCores P F.core,
        ‖ψ x‖ = 1 ∧ (ψ x = 1 ↔ x ∈ A) ∧ (x ∈ A → ψ =ᶠ[𝓝 x] F.disc)) →
      (∀ x ∈ A, (∀ i, Disjoint (connectedComponentIn
          (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ ε y}) x) {y | F.core i y = 0}) →
        2 ≤ (connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ ε y}) x ∩
          {y | P.cutHeight φ ε y = 0 ∧ P.cutSign φ y = 0}).ncard) →
      (∀ x ∈ {y | 0 < P.cutHeight φ ε y ∧ ∀ i, F.core i y < 0} \ A, x ∈ P'.side →
        SimplyConnectedSpace (connectedComponentIn
          ({y | 0 < P.cutHeight φ ε y ∧ ∀ i, F.core i y < 0} \ A) x)) →
      ∃ F' : Frame O P', F'.disc = ψ ∧
        (∃ e : Fin F'.card → Fin F.card, Injective e ∧
          (∀ j, F'.core j = F.core (e j) ∧ F'.label j = F.label (e j)) ∧
          range e = {i | ({x | 0 ≤ F.core i x} ∩ P'.side).Nonempty}) ∧
        discSet P' F'.core F'.disc = A := by
  classical
  obtain ⟨η₀, hη₀, hreg⟩ := hpos.exists_regular hφ
  filter_upwards [Ioo_mem_nhdsGT hη₀, hpos.eventually_cut_cores hφ,
    hpos.eventually_isDisc_pieces hφ, hpos.eventually_surjective_sutures hφ,
    hpos.eventually_deformation_core hφ]
    with ε hε ⟨hconn, hmouth, hoff, hcollar, hbottom⟩ hdiscs hsut hdef P' hc ψ A hψs hAsub hAcomp
      hAcore hψ htwo hregions
  let S := {i : Fin F.card | ({x | 0 ≤ F.core i x} ∩ P'.side).Nonempty}
  let e : Fin (Fintype.card S) → Fin F.card := fun j => ((Fintype.equivFin S).symm j : Fin F.card)
  have hmemS : ∀ j, ({x | 0 ≤ F.core (e j) x} ∩ P'.side).Nonempty := fun j =>
    ((Fintype.equivFin S).symm j).2
  have heS : ∀ i ∈ S, ∃ j, e j = i := fun i hi =>
    ⟨Fintype.equivFin S ⟨i, hi⟩, by simp [e]⟩
  have heinj : Injective e := Subtype.val_injective.comp (Fintype.equivFin S).symm.injective
  -- the child in the piece
  have hside : ∀ {x}, x ∈ P'.side → 0 ≤ P.cutHeight φ ε x ∧ 0 < P.height x := fun hx =>
    ⟨hc.cutHeight_nonneg hx, (hc.side_subset hx).1⟩
  have hcut : ∀ {x}, P'.height x = 0 → x ∈ P'.side ∧ P.cutHeight φ ε x = 0 := fun hx =>
    hc.edge_eq.le hx
  have hopen : ∀ {x}, x ∈ P'.side → P'.height =ᶠ[𝓝 x] P.cutHeight φ ε := fun hx => by
    obtain ⟨-, -, ⟨U, hU, hsub, he⟩, -⟩ := hc
    exact eventually_of_mem (hU.mem_nhds (hsub hx)) he
  have hneg : ∀ {x}, x ∈ P'.side → ∀ i, i ∉ S → F.core i x < 0 := fun hx i hi =>
    not_le.1 fun h => hi ⟨_, h, hx⟩
  have hoffCores : offCores P' (fun j => F.core (e j)) = P'.side ∩ offCores P F.core := by
    ext x
    refine ⟨fun ⟨h0, hk⟩ => ⟨h0, (hside h0).2.le, fun i => ?_⟩,
      fun ⟨h0, hk⟩ => ⟨h0, fun j => hk.2 (e j)⟩⟩
    by_cases hi : i ∈ S
    · obtain ⟨j, rfl⟩ := heS i hi
      exact hk j
    · exact (hneg h0 i hi).le
  have hψA : ∀ {x}, x ∈ A → ψ =ᶠ[𝓝 x] F.disc := fun hx =>
    (hψ _ ⟨(hAsub hx).1, (hAsub hx).2.1⟩).2.2 hx
  have hnear : ∀ {x}, x ∈ A → (fun y => (ψ y).im) =ᶠ[𝓝 x] fun y => (F.disc y).im := fun hx =>
    (hψA hx).mono fun y hy => congrArg Complex.im hy
  have hdiscSet : discSet P' (fun j => F.core (e j)) ψ = A := by
    rw [discSet, hoffCores]
    ext x
    exact ⟨fun hx => (hψ x hx.1).2.1.1 hx.2, fun hx =>
      ⟨⟨(hAsub hx).1, (hAsub hx).2.1⟩, (hψ x ⟨(hAsub hx).1, (hAsub hx).2.1⟩).2.1.2 hx⟩⟩
  have hA : ∀ {x}, x ∈ P'.side ∩ discSet P F.core F.disc →
      x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ ε y} := fun hx =>
    ⟨hx.2, (hside hx.1).1⟩
  have hcomp : ∀ x ∈ A, connectedComponentIn A x =
      connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ ε y}) x := fun x hx =>
    (connectedComponentIn_mono x fun y hy => hA (hAsub hy)).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hA (hAsub hx))) (hAcomp x hx))
  have hcoreSide : ∀ j, {x | 0 ≤ P.height x ∧ 0 ≤ F.core (e j) x ∧ 0 ≤ P.cutHeight φ ε x} ⊆
      P'.side := fun j => hc.subset_side_of_isPreconnected (hconn _).2 (fun x hx => hx.2.2) (by
    obtain ⟨y, hy, hy'⟩ := hmemS j
    exact ⟨y, ⟨(hside hy').2.le, hy, (hside hy').1⟩, hy'⟩)
  -- transversality
  have hu : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y => Piece.cutGauge φ y * P.height y) x := fun x =>
    (((Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff) x).mdifferentiableAt
      (by simp)
  have hk : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := fun i =>
    (F.isStage i).isCompactSide.contMDiff
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hshift : ∀ {x}, P'.height x = 0 →
      P'.height =ᶠ[𝓝 x] fun y => Piece.cutGauge φ y * P.height y - ε := fun hx =>
    hopen (hcut hx).1
  have hreg' : ∀ {x}, P'.height x = 0 →
      (∀ i, F.core i x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P'.height y, F.core i y)) x)) ∧
      (x ∈ discSet P F.core F.disc → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P'.height y, (F.disc y).im)) x)) ∧
      (∀ i, x ∈ discSet P F.core F.disc → F.core i x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P'.height y, F.core i y, (F.disc y).im)) x)) := by
    intro x hx
    obtain ⟨hxs, hx0⟩ := hcut hx
    have hxu : Piece.cutGauge φ x * P.height x = ε := sub_eq_zero.1 hx0
    obtain ⟨-, r1, r2, r3⟩ := hreg x (hside hxs).2.le (hxu ▸ hε.1) (hxu ▸ hε.2.le)
    exact ⟨fun i hi => surjective_mfderiv_shift (hshift hx) (hu x)
        ((hk i x).mdifferentiableAt (by simp)) (r1 i hi),
      fun hD => surjective_mfderiv_shift (hshift hx) (hu x)
        ((ht x).mdifferentiableAt (by simp)) (r2 hD),
      fun i hD hi => surjective_mfderiv_shift (hshift hx) (hu x)
        ((((hk i).prodMk_space ht) x).mdifferentiableAt (by simp)) (r3 i hD hi)⟩
  -- the part of a core in the child is a retract of its part in the piece, along paths in it
  have hpush : ∀ j, ∃ r : N → N, Continuous r ∧ (∀ x ∈ P'.side, r x = x) ∧
      (∀ x, 0 ≤ P.height x → 0 ≤ F.core (e j) x → r x ∈ P'.side ∧ 0 ≤ F.core (e j) (r x)) ∧
      ∀ γ : C(Circle, P.side), (∀ z, 0 ≤ F.core (e j) (γ z)) →
        ∀ γ' : C(Circle, P.side), (∀ z, (γ' z : N) = r (γ z)) → γ.Homotopic γ' := fun j => by
    obtain ⟨H, hH, hH0, hfix, hmove, -⟩ := hdef (e j) ε hε.1.le le_rfl
    refine ⟨fun x => H (1, x), hH.comp (continuous_const.prodMk continuous_id),
      fun x hx => hfix x (sub_nonneg.1 (hside hx).1) 1, fun x hx hk => ?_,
      fun γ hγk γ' hγ' => ⟨{
        toFun := fun q => ⟨H (q.1, γ q.2),
          ((hmove _ (γ q.2).2 (hγk q.2)).2 q.1 q.1.2).1⟩
        continuous_toFun := (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).subtype_mk _
        map_zero_left := fun z => Subtype.ext (by simp [hH0])
        map_one_left := fun z => Subtype.ext (by simp [hγ']) }⟩⟩
    obtain ⟨h1, h2⟩ := hmove x hx hk
    obtain ⟨h3, h4, -⟩ := h2 1 ⟨zero_le_one, le_rfl⟩
    exact ⟨hcoreSide j ⟨h3, h4, sub_nonneg.2 h1⟩, h4⟩
  refine ⟨{
    card := Fintype.card S
    core := fun j => F.core (e j)
    label := fun j => F.label (e j)
    disc := ψ
    isStage_label := fun j => F.isStage_label (e j)
    isShrunk := fun j => F.isShrunk (e j)
    disjoint := fun _ _ h => F.disjoint (heinj.ne h)
    core_transverse := fun j x h0 hi => (hreg' h0).1 (e j) hi
    mouth := fun j => ?_
    mouth_off_sutures := fun j x h0 hi hs => ?_
    discsRetreat := fun j f hf hfO hfS => by
      obtain ⟨r, hr, hrfix, hrm, -⟩ := hpush j
      obtain ⟨f', hf', hf'S, he⟩ := F.discsRetreat (e j) f hf
        (fun z hz => (hside (hfO hz)).2.le) fun z hz => ⟨(hside (hfS hz).1).2.le, (hfS hz).2⟩
      exact ⟨r ∘ f', hr.comp_continuousOn hf', fun z hz => hrm _ (hf'S hz).1 (hf'S hz).2,
        fun z hz => by rw [comp_apply, he hz, hrfix _ (hfS hz).1]⟩
    exists_loop := fun j => by
      obtain ⟨r, hr, -, hrm, hhom⟩ := hpush j
      obtain ⟨f, hf, hfm, hno⟩ := F.exists_loop (e j)
      refine ⟨r ∘ f, hr.comp_continuousOn hf, fun z hz => hrm _ (hfm hz).1 (hfm hz).2,
        fun ⟨g, hg, hgm, hge⟩ => hno ?_⟩
      have hmem : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 :=
        fun z => mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
      have hc : Continuous fun z : Circle => f z := hf.comp_continuous continuous_subtype_val hmem
      let γ : C(Circle, P.side) := ⟨fun z => ⟨f z, (hfm (hmem z)).1⟩, hc.subtype_mk _⟩
      let γ' : C(Circle, P.side) :=
        ⟨fun z => ⟨r (f z), (hside (hrm _ (hfm (hmem z)).1 (hfm (hmem z)).2).1).2.le⟩,
          (hr.comp hc).subtype_mk _⟩
      obtain ⟨y, hy⟩ := Chartwise.nullhomotopic_of_disc hg
        (fun z hz => (hside (hgm hz)).2.le) γ' fun z => (hge (hmem z)).symm
      obtain ⟨g', hg', hg'm, hg'e⟩ := Chartwise.exists_disc_of_nullhomotopic γ
        ⟨y, (hhom γ (fun z => (hfm (hmem z)).2) γ' fun z => rfl).trans hy⟩
      exact ⟨g', hg', hg'm, fun z hz => hg'e ⟨z, mem_sphere_zero_iff_norm.2 (by simpa using hz)⟩⟩
    contMDiff := hψs
    norm_eq_one := fun x hx => (hψ x (hoffCores.le hx)).1
    regular := fun x hx => by
      rw [(hnear (hdiscSet.le hx)).mfderiv_eq]
      exact F.regular x (hAsub (hdiscSet.le hx)).2
    transverse_edge := fun x hx h0 => by
      rw [((EventuallyEq.refl (𝓝 x) P'.height).prodMk (hnear (hdiscSet.le hx))).mfderiv_eq]
      exact (hreg' h0).2.1 (hAsub (hdiscSet.le hx)).2
    transverse_sutures := fun x hx h0 hs => ?_
    transverse_core := fun j x hx hi => by
      rw [((EventuallyEq.refl (𝓝 x) (F.core (e j))).prodMk (hnear (hdiscSet.le hx))).mfderiv_eq]
      exact F.transverse_core (e j) x (hAsub (hdiscSet.le hx)).2 hi
    transverse_mouth := fun j x hx h0 hi => by
      rw [((EventuallyEq.refl (𝓝 x) P'.height).prodMk
        ((EventuallyEq.refl (𝓝 x) (F.core (e j))).prodMk
        (hnear (hdiscSet.le hx)))).mfderiv_eq]
      exact (hreg' h0).2.2 (e j) (hAsub (hdiscSet.le hx)).2 hi
    isDisc := fun x hx => ?_
    simplyConnected := fun x h0 hk hd => ?_
    isPreconnected_collar := fun j => ?_
    isPreconnected_bottom := fun x hx => ?_
    two_le_crossings := fun x hx hd => ?_ }, rfl,
    ⟨e, heinj, fun _ => ⟨rfl, rfl⟩,
      Subset.antisymm (range_subset_iff.2 hmemS) fun i hi => heS i hi⟩,
    hdiscSet⟩
  · obtain ⟨d⟩ := hmouth (e j)
    refine ⟨(Homeomorph.setCongr ?_).trans d⟩
    ext x
    refine ⟨fun h => ⟨(hcut h.1).2, (hside (hcut h.1).1).2.le, h.2⟩, fun h => ⟨?_, h.2.2⟩⟩
    have hxs := hcoreSide j ⟨h.2.1, h.2.2, h.1.ge⟩
    show P'.height x = 0
    rw [hc.height_eq hxs]
    exact h.1
  · obtain ⟨hxs, hx0⟩ := hcut h0
    exact hoff (e j) x (hside hxs).2.le hi hx0 ((hc.sutures_eq.le ⟨h0, hs⟩).2)
  · -- the suture function may take the place of the one of the cut
    obtain ⟨hxs, hx0⟩ := hcut h0
    have hcs : P.cutSign φ x = 0 := (hc.sutures_eq.le ⟨h0, hs⟩).2
    have hcsd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (P.cutSign φ) x :=
      (Piece.contMDiff_cutSign hφ.contMDiff x).mdifferentiableAt (by simp)
    rw [((EventuallyEq.refl (𝓝 x) P'.height).prodMk ((EventuallyEq.refl (𝓝 x) P'.sign).prodMk
      (hnear (hdiscSet.le hx)))).mfderiv_eq]
    refine surjective_mfderiv_congr_on_zeros P'.isCompactSide.contMDiff
      (Piece.contMDiff_cutSign hφ.contMDiff) ((P'.contMDiff_sign x).mdifferentiableAt (by simp))
      ((ht x).mdifferentiableAt (by simp)) h0 hcs
      (Eventually.of_forall fun y hy hy' => (hc.sutures_eq.ge ⟨hy, hy'⟩).2)
      (surjective_mfderiv_shift (hshift h0) (hu x)
        ((hcsd.prodMk_space ((ht x).mdifferentiableAt (by simp))))
        (hsut x (hAsub (hdiscSet.le hx)).2 hx0 hcs))
      (P'.transverse x h0 (by rw [hs, abs_zero]; exact zero_le_one))
  · have hx' := hdiscSet.le hx
    rw [hdiscSet, hcomp x hx']
    exact hdiscs x (hA (hAsub hx'))
  · have hxs : x ∈ P'.side := h0.le
    have hmem : ∀ {y}, y ∈ P'.side → (∀ i, F.core i y < 0) → y ∈ P'.side ∩ offCores P F.core :=
      fun hy hk => ⟨hy, (hside hy).2.le, fun i => (hk i).le⟩
    have hset : {y | 0 < P'.height y ∧ (∀ j, F.core (e j) y < 0) ∧ ψ y ≠ 1} =
        P'.side ∩ ({y | 0 < P.cutHeight φ ε y ∧ ∀ i, F.core i y < 0} \ A) := by
      ext y
      constructor
      · rintro ⟨hy, hyk, hyd⟩
        have hys : y ∈ P'.side := hy.le
        have hk : ∀ i, F.core i y < 0 := fun i => by
          by_cases hi : i ∈ S
          · obtain ⟨j', rfl⟩ := heS i hi
            exact hyk j'
          · exact hneg hys i hi
        exact ⟨hys, ⟨hc.height_eq hys ▸ hy, hk⟩, fun hyA => hyd ((hψ y (hmem hys hk)).2.1.2 hyA)⟩
      · rintro ⟨hys, ⟨hy, hk⟩, hyA⟩
        exact ⟨(hc.height_eq hys).symm ▸ hy, fun j' => hk (e j'),
          fun h => hyA ((hψ y (hmem hys hk)).2.1.1 h)⟩
    have hx' := hset.le ⟨h0, hk, hd⟩
    rw [hset, hc.connectedComponentIn_inter_side (fun y hy => show (0 : ℝ) ≤ P.cutHeight φ ε y from
      le_of_lt hy.1.1) hx'.2 hxs]
    exact hregions x hx'.2 hxs
  · have hψd : ∀ y ∈ P'.side, F.core (e j) y = 0 → (ψ y = 1 ↔ F.disc y = 1) := fun y hy hk => by
      have hy' : y ∈ P'.side ∩ offCores P F.core := ⟨hy, (hside hy).2.le, fun i => by
        rcases eq_or_ne i (e j) with rfl | hne
        · exact hk.le
        · exact (not_le.1 fun hi => (F.disjoint hne).le_bot ⟨hi, hk.ge⟩).le⟩
      exact (hψ y hy').2.1.trans ⟨fun h => (hAsub h).2.2,
        fun h => hAcore y ⟨hy, hy'.2, h⟩ ⟨e j, hk⟩⟩
    have hset : {x | 0 < P'.height x ∧ F.core (e j) x = 0 ∧ ψ x ≠ 1} =
        {x | 0 < P.cutHeight φ ε x ∧ F.core (e j) x = 0 ∧ F.disc x ≠ 1} := by
      ext y
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨hc.height_eq (show y ∈ P'.side from h1.le) ▸ h1, h2,
        fun h => h3 ((hψd y h1.le h2).2 h)⟩, fun ⟨h1, h2, h3⟩ => ?_⟩
      have hys : y ∈ P'.side := hcoreSide j ⟨(pos_of_mul_pos_right (hε.1.trans (sub_pos.1 h1))
        (Complex.normSq_nonneg _)).le, h2.ge, h1.le⟩
      exact ⟨(hc.height_eq hys).symm ▸ h1, h2, fun h => h3 ((hψd y hys h2).1 h)⟩
    exact hset ▸ hcollar (e j)
  · have hx' := hdiscSet.le hx
    rw [hdiscSet, hcomp x hx']
    convert isPreconnected_component_inter (hbottom x (hAsub hx').2).1 using 1
    ext y
    refine and_congr_right fun hy => ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨i, hi⟩ => ?_⟩
    rw [← hcomp x hx'] at hy
    obtain ⟨j, rfl⟩ := heS i ⟨y, hi.ge, (hAsub (connectedComponentIn_subset _ _ hy)).1⟩
    exact ⟨j, hi⟩
  · have hx' := hdiscSet.le hx
    rw [hdiscSet, hcomp x hx'] at hd ⊢
    refine (htwo x hx' fun i => ?_).trans_eq (congrArg Set.ncard ?_)
    · by_cases hi : i ∈ S
      · obtain ⟨j, rfl⟩ := heS i hi
        exact hd j
      · refine disjoint_left.2 fun y hy hy' => ?_
        rw [← hcomp x hx'] at hy
        exact (hneg (hAsub (connectedComponentIn_subset _ _ hy)).1 i hi).ne hy'
    · ext y
      refine ⟨fun hy => ⟨hy.1, ?_⟩,
        fun hy => ⟨hy.1, (hcut hy.2.1).2, (hc.sutures_eq.le hy.2).2⟩⟩
      have hys : y ∈ P'.side := by
        have h := hy.1
        rw [← hcomp x hx'] at h
        exact (hAsub (connectedComponentIn_subset _ _ h)).1
      exact hc.sutures_eq.ge ⟨show P'.height y = 0 from (hc.height_eq hys).trans hy.2.1, hy.2.2⟩

end Frame.IsTransversal

/-- At small widths each child has a frame with the same disc function and the cores that reach
it. -/
theorem Frame.IsPositioned.eventually_exists_childFrame (hφ : P.IsSheet φ) (hpos : F.IsPositioned φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' → ∃ F' : Frame O P',
      F'.disc = F.disc ∧
      (∃ e : Fin F'.card → Fin F.card, Injective e ∧
        (∀ j, F'.core j = F.core (e j) ∧ F'.label j = F.label (e j)) ∧
        range e = {i | ({x | 0 ≤ F.core i x} ∩ P'.side).Nonempty}) ∧
      discSet P' F'.core F'.disc = P'.side ∩ discSet P F.core F.disc := by
  filter_upwards [hpos.toIsTransversal.eventually_exists_frame hφ,
    hpos.eventually_simplyConnected_pieces hφ hinc, hpos.two_le_crossings]
    with ε hframe hregions htwo P' hc
  have hA : ∀ {x}, x ∈ P'.side ∩ discSet P F.core F.disc →
      x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ ε y} := fun hx =>
    ⟨hx.2, hc.cutHeight_nonneg hx.1⟩
  refine hframe P' hc F.disc _ F.contMDiff subset_rfl (fun x hx => ?_) (fun _ hx _ => hx)
    (fun x hx => ⟨F.norm_eq_one x hx.2, ⟨fun h => ⟨hx.1, hx.2, h⟩, fun h => h.2.2⟩,
      fun _ => .rfl⟩) (fun x hx => htwo x (hA hx)) fun x hx hxs => ?_
  · rw [← hc.connectedComponentIn_inter_side inter_subset_right (hA hx) hx.1]
    exact (connectedComponentIn_subset _ _).trans fun y hy => ⟨hy.1, hy.2.1⟩
  set U := {y | 0 < P.cutHeight φ ε y ∧ ∀ i, F.core i y < 0}
  have hset : P'.side ∩ (U \ (P'.side ∩ discSet P F.core F.disc)) =
      P'.side ∩ (F.regionSet ∩ {y | 0 < P.cutHeight φ ε y}) := by
    ext y
    refine and_congr_right fun hy => ⟨fun ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨⟨(hc.side_subset hy).1, h2, fun h => h3 ⟨hy, ⟨(hc.side_subset hy).1.le,
        fun i => (h2 i).le⟩, h⟩⟩, h1⟩, fun ⟨h1, h2⟩ => ⟨⟨h2, h1.2.1⟩, fun h => h1.2.2 h.2.2⟩⟩
  have hx' := (hset.le ⟨hxs, hx⟩).2
  rw [← hc.connectedComponentIn_inter_side (fun y hy => show (0 : ℝ) ≤ P.cutHeight φ ε y from
      le_of_lt hy.1.1) hx hxs, hset, hc.connectedComponentIn_inter_side
      (fun y hy => show (0 : ℝ) ≤ P.cutHeight φ ε y from le_of_lt hy.2) hx' hxs]
  exact hregions x hx'

end Canon.Sutured

end
