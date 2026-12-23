import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Minimal
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.SideLoops
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.NormalDisc

/-!
# The patches of a pocket

The components of the sheet in the closure of a pocket are its patches. Each is a disc whose rim
is where it meets the edge or the closure of the piece of the pocket: loops in an open patch bound
discs in the open piece, and the sheet less the arcs of the piece is injective in the sheet.

## Main results

* `Canon.Sutured.Frame.IsPocket.eventually_mem_patches`,
  `Canon.Sutured.Frame.IsPocket.eventually_mem_patches_arc`
* `Canon.Sutured.Frame.IsPocket.exists_constraint`
* `Canon.Sutured.Frame.IsPocket.eventually_mem_patch`, `Canon.Sutured.Frame.IsPocket.exists_patch`
* `Canon.Sutured.Frame.IsPocket.subsingleton_fundamentalGroup_openPatches`
* `Canon.Sutured.Frame.IsPocket.not_disjoint_patch`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} {φ : N → ℂ}

namespace Frame.IsPocket

variable [T2Space N] [SigmaCompactSpace N] {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include h hφ

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The patches are compact. -/
theorem isCompact_patches : IsCompact (closure R ∩ φ ⁻¹' {1}) :=
  h.isCompact_closure.inter_right (isClosed_singleton.preimage hφ.contMDiff.continuous)

include hpos

omit [SigmaCompactSpace N] in
/-- Off the piece the patches fill the level. -/
theorem eventually_mem_patches {x : N} (hx : x ∈ closure R ∩ φ ⁻¹' {1})
    (hxK : x ∉ closure (F.openPiece φ z)) :
    ∀ᶠ y in 𝓝 x, y ∈ closure R ∩ φ ⁻¹' {1} ↔ (φ y).im = 0 ∧ 0 ≤ P.height y := by
  have h1 : φ x = 1 := hx.2
  filter_upwards [h.eventually_mem_closure_sheet hφ hpos hx.1 h1 hxK,
    continuousAt_const.eventually_lt
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt
      (show (0 : ℝ) < (φ x).re by simp [h1])] with y hy hre
  refine ⟨fun hG => ⟨by simp [show φ y = 1 from hG.2], (hy.1 hG.1).1⟩, fun hv => ⟨?_, ?_⟩⟩
  · exact hy.2 ⟨hv.2, by simp [hv.1]⟩
  · exact hφ.eq_one_of_im_eq_zero hv.2 hv.1 hre.le

omit [SigmaCompactSpace N] in
/-- At the piece the patches are one half of the level. -/
theorem eventually_mem_patches_arc {x : N} (hxK : x ∈ closure (F.openPiece φ z)) (h1 : φ x = 1) :
    ∀ᶠ y in 𝓝 x, y ∈ closure R ∩ φ ⁻¹' {1} ↔
      (φ y).im = 0 ∧ 0 ≤ P.height y ∧ 0 ≤ s * (F.disc y).im := by
  filter_upwards [h.eventually_mem_closure_arc hφ hpos hxK h1,
    continuousAt_const.eventually_lt
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt
      (show (0 : ℝ) < (φ x).re by simp [h1])] with y hy hre
  refine ⟨fun hG => ⟨by simp [show φ y = 1 from hG.2], (hy.1 hG.1).1, (hy.1 hG.1).2.2⟩,
    fun hv => ⟨?_, ?_⟩⟩
  · exact hy.2 ⟨hv.2.1, by simp [hv.1], hv.2.2⟩
  · exact hφ.eq_one_of_im_eq_zero hv.2.1 hv.1 hre.le

/-- A function that is `s * Im disc` on a closed set that meets the patches only in the closure of
the piece, and positive on the patches off the piece. -/
theorem exists_constraint {A : Set N} (hA : IsClosed A)
    (hAK : ∀ x ∈ A, x ∈ closure R ∩ φ ⁻¹' {1} → x ∈ closure (F.openPiece φ z)) :
    ∃ e : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ e ∧
      (∀ x ∈ A, e =ᶠ[𝓝 x] fun y => s * (F.disc y).im) ∧
      ∀ x ∈ closure R ∩ φ ⁻¹' {1}, x ∉ closure (F.openPiece φ z) → 0 < e x := by
  have := Manifold.metrizableSpace (𝓡 3) N
  set U := interior {y | y ∈ closure R ∩ φ ⁻¹' {1} →
    0 ≤ s * (F.disc y).im ∧ ((F.disc y).im = 0 → y ∈ closure (F.openPiece φ z))}
  have hAU : A ⊆ U := fun x hxA => mem_interior_iff_mem_nhds.2 <| by
    by_cases hx : x ∈ closure R ∩ φ ⁻¹' {1}
    · filter_upwards [h.eventually_mem_patches_arc hφ hpos (hAK x hxA hx) hx.2,
        h.eventually_mem_closure_piece hφ hpos (hAK x hxA hx) hx.2] with y hy hyK hG
      exact ⟨(hy.1 hG).2.2, hyK hG.1⟩
    · filter_upwards [(h.isCompact_patches hφ).isClosed.isOpen_compl.mem_nhds hx] with y hy hG
      exact absurd hG hy
  obtain ⟨V, hV, hAV, hVU⟩ := normal_exists_closure_subset hA isOpen_interior hAU
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    (isOpen_interior (s := {y | y ∈ closure R ∩ φ ⁻¹' {1} → 0 ≤ s * (F.disc y).im ∧
      ((F.disc y).im = 0 → y ∈ closure (F.openPiece φ z))})).isClosed_compl isClosed_closure
    (disjoint_compl_left.mono_right hVU)
  refine ⟨fun y => χ y * (s * (F.disc y).im) + (1 - χ y), ?_, fun x hx => ?_, fun x hx hxK => ?_⟩
  · exact (χ.contMDiff.mul (contMDiff_const.mul
      (Complex.imCLM.contMDiff.comp F.contMDiff))).add (contMDiff_const.sub χ.contMDiff)
  · filter_upwards [hV.mem_nhds (hAV hx)] with y hy
    simp [show χ y = 1 from hχ1 (subset_closure hy)]
  obtain ⟨hc0, hc1⟩ := hχ x
  by_cases hxU : x ∈ U
  · obtain ⟨hsd, hzero⟩ := interior_subset hxU hx
    have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
    have hpos' := lt_of_le_of_ne hsd fun he =>
      hxK (hzero ((mul_eq_zero.1 he.symm).resolve_left hs))
    show 0 < χ x * (s * (F.disc x).im) + (1 - χ x)
    rcases hc0.lt_or_eq with h0 | h0
    · linarith [mul_pos h0 hpos']
    · simp [← h0]
  · simp [show χ x = 0 from hχ0 hxU]

/-- The patches form a surface, whose boundary is where they meet the edge or the piece. -/
private theorem isTopologicalManifoldWithBoundary_patches :
    IsTopologicalManifoldWithBoundary 2 (closure R ∩ φ ⁻¹' {1} : Set N) ∧
      manifoldBoundary 2 (closure R ∩ φ ⁻¹' {1} : Set N) =
        {x : (closure R ∩ φ ⁻¹' {1} : Set N) |
          P.height x = 0 ∨ (x : N) ∈ closure (F.openPiece φ z)} := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hφc := hφ.contMDiff.continuous
  set G := closure R ∩ φ ⁻¹' {1}
  obtain ⟨e, he, heA, hepos⟩ := h.exists_constraint hφ hpos
    (A := closure (F.openPiece φ z)) isClosed_closure fun _ hx _ => hx
  have hside : ∀ x ∈ G, 0 ≤ P.height x := fun x hx => closure_minimal
    (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
    (isClosed_le continuous_const P.continuous_height) hx.1
  have hdisc : ∀ x ∈ closure (F.openPiece φ z), x ∈ discSet P F.core F.disc := fun x hx =>
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hx
  have hezero : ∀ x ∈ G, e x = 0 ↔ x ∈ closure (F.openPiece φ z) := fun x hx =>
    ⟨fun h0 => by_contra fun hK => (hepos x hx hK).ne' h0, fun hK => by
      rw [(heA x hK).self_of_nhds]
      simp [show F.disc x = 1 from (hdisc x hK).2]⟩
  let σ' : Bool → N → ℝ := fun j => bif j then P.height else e
  have hσ' : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ' j) := by
    rintro (_ | _)
    exacts [he, P.isCompactSide.contMDiff]
  refine (isTopologicalManifoldWithBoundary_corneredLevel hφ.contMDiff_im hσ' ?_ ?_).imp id
    fun hb => hb.trans ?_
  · intro x hx
    have hh : ∀ᶠ y in 𝓝 x, P.height x ≠ 0 → 0 < P.height y := by
      by_cases h0 : P.height x = 0
      · exact Eventually.of_forall fun _ h' => absurd h0 h'
      · exact (P.continuous_height.continuousAt.eventually_const_lt
          (lt_of_le_of_ne (hside x hx) (Ne.symm h0))).mono fun _ hy _ => hy
    by_cases hxK : x ∈ closure (F.openPiece φ z)
    · filter_upwards [h.eventually_mem_patches_arc hφ hpos hxK hx.2, heA x hxK, hh]
        with y hy hye hyh
      refine hy.trans ⟨fun hy' => ⟨hy'.1, ?_⟩, fun hy' => ⟨hy'.1, ?_, ?_⟩⟩
      · rintro (_ | _) -
        exacts [(show 0 ≤ e y by rw [hye]; exact hy'.2.2), hy'.2.1]
      · by_cases h0 : P.height x = 0
        exacts [hy'.2 true h0, (hyh h0).le]
      · exact hye ▸ hy'.2 false ((hezero x hx).2 hxK)
    · filter_upwards [h.eventually_mem_patches hφ hpos hx hxK, hh] with y hy hyh
      refine hy.trans ⟨fun hy' => ⟨hy'.1, ?_⟩, fun hy' => ⟨hy'.1, ?_⟩⟩
      · rintro (_ | _) h0
        exacts [absurd h0 (hepos x hx hxK).ne', hy'.2]
      · by_cases h0 : P.height x = 0
        exacts [hy'.2 true h0, (hyh h0).le]
  · intro x hx c v
    have h1 : φ x = 1 := hx.2
    have hmv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
      (hφ.contMDiff_im x).mdifferentiableAt (by simp)
    have hmh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x :=
      (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
    have hd' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
      Complex.imCLM.contMDiff.comp F.contMDiff
    have hmd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x :=
      (hd' x).mdifferentiableAt (by simp)
    by_cases hxK : x ∈ closure (F.openPiece φ z)
    · have key : ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x w = (s * v false : ℝ) →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) e x w = (v false : ℝ) := fun w hw => by
        rw [(heA x hxK).mfderiv_eq]
        refine (DFunLike.congr_fun ((ContinuousLinearMap.mul ℝ ℝ s).hasFDerivAt.hasMFDerivAt.comp x
          hmd.hasMFDerivAt).mfderiv w).trans ?_
        refine (congrArg (ContinuousLinearMap.mul ℝ ℝ s) hw).trans ?_
        show s * (s * v false) = v false
        rw [← mul_assoc, h.mul_self_sign, one_mul]
      by_cases h0 : P.height x = 0
      · obtain ⟨w, hwh, hwv, hwd⟩ := exists_mfderiv_triple hmh hmv hmd
          (hpos.transverse_edge x (hdisc x hxK) h0 h1) (v true) c (s * v false)
        refine ⟨w, hwv, ?_⟩
        rintro (_ | _) -
        exacts [key w hwd, hwh]
      · obtain ⟨w, hwv, hwd⟩ := exists_mfderiv_pair hmv hmd
          (hpos.transverse x (hdisc x hxK) h1) c (s * v false)
        refine ⟨w, hwv, ?_⟩
        rintro (_ | _) hj
        exacts [key w hwd, absurd hj h0]
    · by_cases h0 : P.height x = 0
      · obtain ⟨w, hwh, hwv⟩ := exists_mfderiv_pair hmh hmv (hφ.transverse x h0 h1) (v true) c
        refine ⟨w, hwv, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj (hepos x hx hxK).ne', hwh]
      · obtain ⟨w, hwv⟩ := exists_mfderiv_single (hφ.regular x (hside x hx) h1) c
        refine ⟨w, hwv, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj (hepos x hx hxK).ne', absurd hj h0]
  · ext x
    constructor
    · rintro ⟨_ | _, hj⟩
      exacts [.inr ((hezero _ x.2).1 hj), .inl hj]
    · rintro (h0 | hK)
      exacts [⟨true, h0⟩, ⟨false, (hezero _ x.2).2 hK⟩]

/-- Near a point of a patch no other patch passes. -/
theorem eventually_mem_patch {x y : N}
    (hy : y ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x) :
    ∀ᶠ v in 𝓝 y, v ∈ closure R ∩ φ ⁻¹' {1} →
      v ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x := by
  obtain ⟨hX, -⟩ := h.isTopologicalManifoldWithBoundary_patches hφ hpos
  have := hX.locallyPathConnectedSpace
  set G := closure R ∩ φ ⁻¹' {1}
  have hx : x ∈ G := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  obtain ⟨W, hW, hWC⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : G)))
  obtain ⟨v, hv, rfl⟩ := (connectedComponentIn_eq_image hx).le hy
  filter_upwards [hW.mem_nhds (hWC.ge hv : v ∈ Subtype.val ⁻¹' W)] with u hu huG
  exact (connectedComponentIn_eq_image hx).ge ⟨⟨u, huG⟩, hWC.le hu, rfl⟩

variable [SimplyConnectedSpace N]

/-- The open patches have no essential loops, if the open sheet is injective on fundamental
groups. -/
theorem subsingleton_fundamentalGroup_openPatches
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) {G : Set N}
    (hGs : G ⊆ closure R ∩ φ ⁻¹' {1}) (hGc : IsClosed G)
    (hGo : ∀ x ∈ G, ∀ᶠ y in 𝓝 x, y ∈ closure R ∩ φ ⁻¹' {1} → y ∈ G) :
    ∀ x : ↥((G \ closure (F.openPiece φ z)) ∩ {y | 0 < P.height y}), Subsingleton
      (FundamentalGroup ↥((G \ closure (F.openPiece φ z)) ∩ {y | 0 < P.height y}) x) := by
  set K := closure (F.openPiece φ z)
  set S := (G \ K) ∩ {y | 0 < P.height y}
  set L := {y | 0 < P.height y ∧ φ y = 1}
  set Γ := {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1}
  have hK1 : ∀ y ∈ K, F.disc y = 1 := fun y hy => (closure_minimal
    (fun v hv => (F.openPiece_subset φ z hv).1) F.isCompact_discSet.isClosed hy :
      y ∈ discSet P F.core F.disc).2
  have harcs : ∀ y ∈ Γ ∩ K, ∀ᶠ v in 𝓝 y, v ∈ Γ → v ∈ K := fun y hy => by
    filter_upwards [h.eventually_mem_closure_arc hφ hpos hy.2 hy.1.2.1,
      h.eventually_mem_closure_piece hφ hpos hy.2 hy.1.2.1] with v hv hvK hvΓ
    exact hvK (hv.2 ⟨hvΓ.1.le, by simp [hvΓ.2.1], by simp [hvΓ.2.2]⟩) (by simp [hvΓ.2.2])
  have hSL : S ⊆ L \ (Γ ∩ K) := fun y hy =>
    ⟨⟨hy.2, (hGs hy.1.1).2⟩, fun hg => hy.1.2 hg.2⟩
  have hLK : ∀ y ∈ L \ (Γ ∩ K), y ∉ K := fun y hy hK => hy.2 ⟨⟨hy.1.1, hy.1.2, hK1 y hK⟩, hK⟩
  intro x
  have hinj₁ := fundamentalGroup_map_injective_of_relClopen hSL
    (fun y hy => ⟨⟨closure_minimal (fun v hv => hv.1.1) hGc hy.1, hLK y hy.2⟩, hy.2.1.1⟩)
    (fun y hy => by
      filter_upwards [h.eventually_mem_patches hφ hpos (hGs hy.1.1) hy.1.2, hGo y hy.1.1]
        with v hv hvG hvL
      exact ⟨⟨hvG (hv.2 ⟨by simp [show φ v = 1 from hvL.1.2], hvL.1.1.le⟩), hLK v hvL⟩,
        hvL.1.1⟩) x
  constructor
  intro p q
  refine hinj₁ ?_
  refine hpos.injective_sheet_diff hφ isClosed_closure harcs _ ?_
  refine hinc _ ?_
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with | mk δ =>
  let ι : C(S, {y | 0 < P.height y}) := ⟨fun y => ⟨y, y.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hnull : ∀ η : Path x x, (η.map ι.continuous).Homotopic (Path.refl (ι x)) := fun η =>
    h.homotopic_refl_of_mem_closure hφ hpos _ fun t => (hGs (η t).2.1.1).1
  exact Path.Homotopic.Quotient.eq.2 ((hnull γ).trans (hnull δ).symm)

/-- Each component of the patches is a disc whose rim is where it meets the edge or the piece. -/
theorem exists_patch (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) {x : N}
    (hx : x ∈ closure R ∩ φ ⁻¹' {1}) :
    ∃ g : ℂ → N, IsDiscMap g ∧
      g '' closedBall 0 1 = connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x ∧
      g '' sphere 0 1 = connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x ∩
        (P.edge ∪ closure (F.openPiece φ z)) := by
  obtain ⟨hX, hbd⟩ := h.isTopologicalManifoldWithBoundary_patches hφ hpos
  set G := closure R ∩ φ ⁻¹' {1}
  have := hX.locallyPathConnectedSpace
  have hGc : IsCompact G := h.isCompact_patches hφ
  have : CompactSpace G := isCompact_iff_compactSpace.1 hGc
  set Cx := connectedComponent (⟨x, hx⟩ : G)
  have : CompactSpace Cx := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hopen : IsOpenEmbedding (Subtype.val : Cx → G) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  let ι : Cx ≃ₜ connectedComponentIn G x := (IsEmbedding.subtypeVal.homeomorphImage Cx).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm)
  have hint : ∀ w : G, w ∈ manifoldInterior 2 G ↔
      (w : N) ∈ (G \ closure (F.openPiece φ z)) ∩ {y | 0 < P.height y} := fun w => by
    rw [← not_iff_not]
    refine (Set.ext_iff.1 hbd w).trans ⟨fun hb hw => hb.elim hw.2.ne' hw.1.2, fun hw => ?_⟩
    by_contra hb
    simp only [mem_ofPred_eq, not_or] at hb
    exact hw ⟨⟨w.2, hb.2⟩, lt_of_le_of_ne (closure_minimal
      (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
      (isClosed_le continuous_const P.continuous_height) w.2.1) (Ne.symm hb.1)⟩
  have hloops : ∀ w : G, Subsingleton (FundamentalGroup G w) := by
    let e : manifoldInterior 2 G ≃ₜ
        ↥((G \ closure (F.openPiece φ z)) ∩ {y | 0 < P.height y}) :=
      { toFun := fun y => ⟨y.1.1, (hint _).1 y.2⟩
        invFun := fun y => ⟨⟨y, y.2.1.1⟩, (hint ⟨y, y.2.1.1⟩).2 y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    refine subsingleton_fundamentalGroup_of_interior hX fun y => ?_
    have := h.subsingleton_fundamentalGroup_openPatches hφ hpos hinc Subset.rfl hGc.isClosed
      (fun _ _ => Eventually.of_forall fun _ hv => hv) (e y)
    exact ⟨fun p q => (bijective_fundamentalGroup_map_homeomorph e y).1 (this.elim _ _)⟩
  have hE : IsPathConnected (connectedComponentIn G x) :=
    connectedComponentIn_eq_image hx ▸
      (isOpen_connectedComponent.isConnected_iff_isPathConnected.1
        isConnected_connectedComponent).image continuous_subtype_val
  have : SimplyConnectedSpace (connectedComponentIn G x) :=
    simplyConnectedSpace_connectedComponentIn hloops hE
  have : SimplyConnectedSpace Cx := ι.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨b, hb, hbb⟩ : ∃ w ∈ Cx, w ∈ manifoldBoundary 2 G := by
    by_contra! hne
    -- a closed patch would be a component of the sheet off the edge
    obtain ⟨w, hwC, hw0⟩ := hm x ⟨closure_minimal
      (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
      (isClosed_le continuous_const P.continuous_height) hx.1, hx.2⟩
    obtain ⟨W, hW, hWC⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : G)))
    set E := connectedComponentIn G x
    set U := interior {v | v ∈ P.sheet φ → v ∈ G} ∩ W
    have hEin : ∀ v ∈ E, v ∈ (G \ closure (F.openPiece φ z)) ∩ {y | 0 < P.height y} ∧ v ∈ W := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := (connectedComponentIn_eq_image hx).le hu
      exact ⟨(hint v).1 (not_not.1 (hne v hv)), hWC.ge hv⟩
    have hEU : E ⊆ U := fun v hv => by
      obtain ⟨⟨⟨hvG, hvK⟩, -⟩, hvW⟩ := hEin v hv
      exact ⟨mem_interior_iff_mem_nhds.2 ((h.eventually_mem_patches hφ hpos hvG hvK).mono
        fun u hu hus => hu.2 ⟨by simp [show φ u = 1 from hus.2], hus.1⟩), hvW⟩
    have hUE : P.sheet φ ∩ U ⊆ E := fun v hv => by
      have hvG : v ∈ G := interior_subset hv.2.1 hv.1
      exact (connectedComponentIn_eq_image hx).ge ⟨⟨v, hvG⟩, hWC.le hv.2.2, rfl⟩
    have hsub : connectedComponentIn (P.sheet φ) x ⊆ E := fun v hv => by
      by_contra hvE
      obtain ⟨u, hu, huU, huE⟩ := isPreconnected_connectedComponentIn U Eᶜ
        (isOpen_interior.inter hW)
        (isCompact_iff_compactSpace.2 ι.compactSpace).isClosed.isOpen_compl
        (fun u _ => (em (u ∈ E)).imp (fun h => hEU h) id)
        ⟨x, mem_connectedComponentIn (show x ∈ P.sheet φ from ⟨closure_minimal
          (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
          (isClosed_le continuous_const P.continuous_height) hx.1, hx.2⟩),
          hEU (mem_connectedComponentIn hx)⟩ ⟨v, hv, hvE⟩
      exact huE (hUE ⟨connectedComponentIn_subset _ _ hu, huU⟩)
    exact ((hEin w (hsub hwC)).1.2).ne' hw0
  obtain ⟨d⟩ := nonempty_homeomorph_closedBall_of_simplyConnected (hX.of_isOpenEmbedding hopen)
    ⟨⟨b, hb⟩, (mem_manifoldBoundary_iff_of_isOpenEmbedding hopen ⟨b, hb⟩).1 hbb⟩
  obtain ⟨g, hg, hgi, hgr⟩ := exists_isDiscMap_of_homeomorph_closedBall (ι.symm.trans d)
  refine ⟨g, hg, hgi, hgr.trans ?_⟩
  rw [← image_manifoldBoundary ι]
  ext y
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨(ι w).2, hbd.le ((mem_manifoldBoundary_iff_of_isOpenEmbedding hopen w).2 hw)⟩
  · rintro ⟨hyC, hy⟩
    refine ⟨⟨y, hyC⟩, ⟨ι.symm ⟨y, hyC⟩, ?_, ι.apply_symm_apply _⟩, rfl⟩
    refine (mem_manifoldBoundary_iff_of_isOpenEmbedding hopen _).1 (hbd.ge ?_)
    rw [mem_ofPred_eq, show ((ι.symm ⟨y, hyC⟩).1 : N) = y from
      congrArg Subtype.val (ι.apply_symm_apply ⟨y, hyC⟩)]
    exact hy

/-- If the sheet has normal rim, every patch meets the closure of the piece: a patch off it would
be a disc component of the sheet off the sutures. -/
theorem not_disjoint_patch (hN : IsOrientableManifold 3 N) (hn : P.HasNormalRim φ) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) {x : N}
    (hx : x ∈ closure R ∩ φ ⁻¹' {1}) :
    ¬ Disjoint (connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x)
      (closure (F.openPiece φ z)) := by
  intro hK
  obtain ⟨g, hg, hgC, -⟩ := h.exists_patch hφ hpos hm hinc hx
  set C := connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCR : ∀ y ∈ C, y ∈ closure R ∧ φ y = 1 := fun y hy =>
    connectedComponentIn_subset (closure R ∩ φ ⁻¹' {1}) x hy
  have hCs : C ⊆ P.sheet φ := fun y hy => ⟨closure_minimal
    (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
    (isClosed_le continuous_const P.continuous_height) (hCR y hy).1, (hCR y hy).2⟩
  have hCc : IsClosed C := hgC ▸ hg.isCompact_image.isClosed
  have hopen : ∀ y ∈ C, ∀ᶠ v in 𝓝 y, v ∈ P.sheet φ → v ∈ C := fun y hy => by
    filter_upwards [h.eventually_mem_patches hφ hpos (hCR y hy) (disjoint_left.1 hK hy),
      h.eventually_mem_patch hφ hpos hy] with v hv hvC hvs
    exact hvC (hv.2 ⟨by simp [show φ v = 1 from hvs.2], hvs.1⟩)
  -- so the patch is a component of the sheet
  have hcomp : C = connectedComponentIn (P.sheet φ) x := by
    refine Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hCs) fun v hv => ?_
    by_contra hvC
    obtain ⟨u, hu, hu1, hu2⟩ := isPreconnected_connectedComponentIn
      (interior {v | v ∈ P.sheet φ → v ∈ C}) Cᶜ isOpen_interior hCc.isOpen_compl
      (fun u _ => (em (u ∈ C)).imp (fun hu => mem_interior_iff_mem_nhds.2 (hopen u hu)) id)
      ⟨x, mem_connectedComponentIn (hCs hxC), mem_interior_iff_mem_nhds.2 (hopen x hxC)⟩
      ⟨v, hv, hvC⟩
    exact hu2 (interior_subset (s := {v | v ∈ P.sheet φ → v ∈ C}) hu1
      (connectedComponentIn_subset _ _ hu))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have he := ((continuousOn_iff_continuous_domRestrict.1 hg.continuousOn).isClosedEmbedding
    hg.injOn.injective).isEmbedding
  obtain ⟨y, hyC, hys⟩ := hn.sheet_disc_meets_sutures hN hP hne hφ hm (hCs hxC)
    ⟨((Homeomorph.setCongr ((range_domRestrict _ _).trans (hgC.trans hcomp))).symm.trans
      he.toHomeomorph.symm)⟩
  rw [← hcomp] at hyC
  simpa [show P.sign y = 0 from hys.2] using
    h.sign_pos_of_mem_closure hφ hpos (hCR y hyC).1 hys.1

end Frame.IsPocket

end Canon.Sutured

end
