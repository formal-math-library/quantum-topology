import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.DiscSurface
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Loops
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.BandPush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.TubeLoops
import Canon.Other.Proofs.Lemmas.Topology.LoopsOfComponents

/-!
# Discs and regions of a frame cut at small width

Let a frame be in position for a sheet. The discs off the sheet have no essential loops, and at
small widths what of them lies in the cut is a surface with boundary onto which their compact
parts deform. So the pieces into which the cut divides the discs are discs. If the open sheet is
injective on fundamental groups in the open piece, the pieces of the regions are likewise simply
connected.

## Main results

* `Canon.subsingleton_fundamentalGroup_of_interior`
* `Canon.Sutured.surjective_mfderiv_shift`
* `Canon.Sutured.Frame.isTopologicalManifoldWithBoundary_discSet`
* `Canon.Sutured.Frame.IsTransversal.eventually_isTopologicalManifoldWithBoundary_discSet_cut`
* `Canon.Sutured.Frame.IsTransversal.eventually_isDisc_pieces`
* `Canon.Sutured.Frame.IsTransversal.eventually_simplyConnected_pieces`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- A surface with boundary whose interior has no essential loops has none. -/
theorem subsingleton_fundamentalGroup_of_interior {X : Type*} [TopologicalSpace X]
    (hX : IsTopologicalManifoldWithBoundary 2 X)
    (h : ∀ y : manifoldInterior 2 X, Subsingleton (FundamentalGroup (manifoldInterior 2 X) y))
    (x : X) : Subsingleton (FundamentalGroup X x) := by
  suffices key : ∀ γ : Path x x, γ.Homotopic (Path.refl x) by
    refine ⟨fun p q => ?_⟩
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with | mk δ =>
    exact Path.Homotopic.Quotient.eq.2 ((key γ).trans (key δ).symm)
  intro γ
  obtain ⟨F, hF0, -, -, hF1⟩ :=
    hX.exists_push_into_interior isOpen_univ (isCompact_range γ.continuous) (subset_univ _)
  let x₀ : range γ := ⟨x, 0, γ.source⟩
  let δ : Path x₀ x₀ :=
    { toFun := fun t => ⟨γ t, t, rfl⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let f : C(range γ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g' : C(range γ, manifoldInterior 2 X) := ⟨fun z => ⟨F (1, z), hF1 z z.2⟩,
    (F.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let g : C(range γ, X) := ⟨fun z => (g' z : X), continuous_subtype_val.comp g'.continuous⟩
  have hfg : f.Homotopic g := ⟨{
    toFun := fun p => F (p.1, p.2)
    continuous_toFun := F.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
    map_zero_left := fun z => hF0 z
    map_one_left := fun z => rfl }⟩
  have hg : (Path.Homotopic.Quotient.mk δ).map g = .refl (g x₀) := by
    have h₁ := Path.Homotopic.Quotient.eq.1 ((h (g' x₀)).elim
      (Path.Homotopic.Quotient.mk (δ.map g'.continuous))
      (Path.Homotopic.Quotient.mk (Path.refl (g' x₀))))
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.eq]
    exact h₁.map ⟨Subtype.val, continuous_subtype_val⟩
  have hf := map_eq_refl_of_homotopic hfg _ hg
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.eq] at hf
  exact hf

namespace Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ : N → ℂ}

/-- A function that is near a point another less a constant may take its place in a transversality
condition. -/
theorem surjective_mfderiv_shift
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : N → ℝ} {G : N → V} {z : N} {c : ℝ}
    (hfg : f =ᶠ[𝓝 z] fun y => g y - c) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g z)
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G z)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (g y, G y)) z)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (f y, G y)) z) := by
  have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (g y, G y)) z := hg.prodMk_space hG
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) ((g z, G z) : ℝ × V)).add_const ((-c, 0) : ℝ × V)
    ).hasMFDerivAt.comp z hm.hasMFDerivAt
  have heq : (fun y => (f y, G y)) =ᶠ[𝓝 z]
      (fun p : ℝ × V => p + (-c, 0)) ∘ fun y => (g y, G y) :=
    hfg.mono fun y hy => Prod.ext (hy.trans (sub_eq_add_neg _ _)) (add_zero _).symm
  rw [heq.mfderiv_eq]
  exact (hd.mfderiv.trans (ContinuousLinearMap.id_comp _)).symm ▸ h

namespace Frame

variable (F : Frame O P) [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The cores are smooth. -/
private theorem contMDiff_core (i : Fin F.card) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) :=
  (F.isStage i).isCompactSide.contMDiff

/-- The discs form a surface bounded by their edges and bottoms. -/
theorem isTopologicalManifoldWithBoundary_discSet :
    IsTopologicalManifoldWithBoundary 2 (discSet P F.core F.disc) ∧
      manifoldBoundary 2 (discSet P F.core F.disc) =
        {x : discSet P F.core F.disc | P.height x = 0 ∨ ∃ i, F.core i x = 0} := by
  have h := isTopologicalManifoldWithBoundary_ones_inter F.contMDiff_core F.disjoint F.contMDiff
    F.norm_eq_one F.regular F.transverse_core P.isCompactSide.contMDiff
    (fun _ h => h) F.transverse_edge fun i x hx h0 hi => F.transverse_mouth i x hx h0 hi
  rwa [show discSet P F.core F.disc ∩ {y | 0 ≤ P.height y} = discSet P F.core F.disc from
    inter_eq_left.2 fun y hy => hy.1.1] at h

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The discs have no essential loops. -/
private theorem subsingleton_discSet (x : discSet P F.core F.disc) :
    Subsingleton (FundamentalGroup (discSet P F.core F.disc) x) := by
  refine subsingleton_fundamentalGroup_of_components (fun y hy => ?_) x
  obtain ⟨e⟩ := F.isDisc y hy
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- The open discs have no essential loops. -/
theorem subsingleton_fundamentalGroup_openDiscs
    (x : {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y = 1}) :
    Subsingleton (FundamentalGroup
      {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y = 1} x) := by
  obtain ⟨hX, hbd⟩ := F.isTopologicalManifoldWithBoundary_discSet
  revert x
  set D₀ := {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y = 1}
  intro x
  have hint : ∀ y : discSet P F.core F.disc, y ∈ manifoldInterior 2 _ ↔ (y : N) ∈ D₀ := fun y => by
    rw [← not_iff_not]
    refine (Set.ext_iff.1 hbd y).trans ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨i, hi⟩) h'
      exacts [h'.1.ne' h, (h'.2.1 i).ne hi]
    · by_contra hne
      simp only [mem_ofPred_eq, not_or, not_exists] at hne
      exact h ⟨lt_of_le_of_ne y.2.1.1 (Ne.symm hne.1),
        fun i => lt_of_le_of_ne (y.2.1.2 i) (hne.2 i), y.2.2⟩
  let e : D₀ ≃ₜ manifoldInterior 2 (discSet P F.core F.disc) :=
    { toFun := fun y => ⟨⟨y, ⟨y.2.1.le, fun i => (y.2.2.1 i).le⟩, y.2.2.2⟩, (hint _).2 y.2⟩
      invFun := fun y => ⟨y.1.1, (hint _).1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have : Subsingleton (FundamentalGroup (manifoldInterior 2 (discSet P F.core F.disc)) (e x)) :=
    ⟨fun p q => hX.interior_map_injective _ ((F.subsingleton_discSet _).elim _ _)⟩
  exact ⟨fun p q => (bijective_fundamentalGroup_map_homeomorph e x).1
    (@Subsingleton.elim _ this _ _)⟩

end Frame

namespace Frame.IsTransversal

variable {F : Frame O P} [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
include hφ in
/-- Loops off the sheet are pushed into the cut by the deformations off the cores. -/
private theorem exists_push {η δ : ℝ} (hδ : 0 < δ) (hδη : δ < η) {U : Set N}
    (hU : U ⊆ offCores P F.core) (hU' : ∀ y ∈ U, 0 < Piece.cutGauge φ y * P.height y)
    (hdef : ∀ a, 0 < a → ∀ b, a ≤ b → b ≤ η →
      ∃ H : ℝ × N → N, Continuous H ∧ (∀ x, H (0, x) = x) ∧
        (∀ x, b ≤ Piece.cutGauge φ x * P.height x → ∀ t, H (t, x) = x) ∧
        ∀ x ∈ offCores P F.core, a ≤ Piece.cutGauge φ x * P.height x →
          b ≤ Piece.cutGauge φ (H (1, x)) * P.height (H (1, x)) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
            H (t, x) ∈ offCores P F.core ∧
            a ≤ Piece.cutGauge φ (H (t, x)) * P.height (H (t, x)) ∧
            (H (t, x) ∈ discSet P F.core F.disc ↔ x ∈ discSet P F.core F.disc) ∧
            ∀ i, F.core i (H (t, x)) = 0 ↔ F.core i x = 0)
    {K L : Set N} (hK : IsCompact K) (hKU : K ⊆ U) (hL : IsCompact L)
    (hLV : ∀ y ∈ L, δ < Piece.cutGauge φ y * P.height y) :
    ∃ r : N → N, Continuous r ∧ EqOn r id L ∧ ∀ x ∈ K,
      δ < Piece.cutGauge φ (r x) * P.height (r x) ∧ r x ∈ offCores P F.core ∧
      (r x ∈ discSet P F.core F.disc ↔ x ∈ discSet P F.core F.disc) ∧
      ∀ i, F.core i (r x) = 0 ↔ F.core i x = 0 := by
  have hu : Continuous fun y => Piece.cutGauge φ y * P.height y :=
    (Piece.contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height
  obtain ⟨a, ha, haK⟩ := hK.exists_forall_le' hu.continuousOn fun y hy => hU' y (hKU hy)
  obtain ⟨b, hb, hbL⟩ := hL.exists_forall_le' hu.continuousOn hLV
  obtain ⟨H, hH, -, hfix, hmove⟩ := hdef (min a (min b η))
    (lt_min ha (lt_min (hδ.trans hb) (hδ.trans hδη))) (min b η) (min_le_right _ _)
    (min_le_right _ _)
  refine ⟨fun x => H (1, x), hH.comp (continuous_const.prodMk continuous_id),
    fun y hy => hfix y ((min_le_left _ _).trans (hbL y hy)) 1, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hmove x (hU (hKU hx)) ((min_le_left _ _).trans (haK x hx))
  obtain ⟨h3, -, h4, h5⟩ := h2 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨(lt_min hb hδη).trans_le h1, h3, h4, h5⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- Above a positive height of the cuts one is in the piece and off the sheet. -/
private theorem pos_of_lt {δ : ℝ} (hδ : 0 ≤ δ) {y : N}
    (hy : δ < Piece.cutGauge φ y * P.height y) : 0 < P.height y ∧ φ y ≠ 1 := by
  have h1 : 0 < Piece.cutGauge φ y * P.height y := hδ.trans_lt hy
  refine ⟨pos_of_mul_pos_right h1 (Complex.normSq_nonneg _), fun h => ?_⟩
  simp [Piece.cutGauge, h] at h1

include hφ hpos

/-- At small widths what the cut leaves of the discs is a surface bounded by the edge of the cut
and the cores. -/
theorem eventually_isTopologicalManifoldWithBoundary_discSet_cut :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsTopologicalManifoldWithBoundary 2
          ↥(discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) ∧
        manifoldBoundary 2 ↥(discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) =
          {x : ↥(discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) |
            P.cutHeight φ δ x = 0 ∨ ∃ i, F.core i x = 0} := by
  obtain ⟨η₀, hη₀, hreg⟩ := hpos.exists_regular hφ
  filter_upwards [Ioo_mem_nhdsGT hη₀] with δ hδ
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.cutHeight φ δ) := Piece.contMDiff_cutHeight hφ.contMDiff δ
  -- transversality at the edge of the cut
  have hu : ∀ z, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Piece.cutGauge φ y * P.height y) z :=
    fun z => (((Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff)
      z).mdifferentiableAt (by simp)
  have hshift : ∀ z, P.cutHeight φ δ =ᶠ[𝓝 z] fun y => Piece.cutGauge φ y * P.height y - δ :=
    fun z => .rfl
  have hedge : ∀ z, z ∈ discSet P F.core F.disc → P.cutHeight φ δ z = 0 →
      (Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (Piece.cutGauge φ y * P.height y, (F.disc y).im)) z)) ∧
      ∀ i, F.core i z = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (Piece.cutGauge φ y * P.height y, F.core i y, (F.disc y).im)) z) := by
    intro z hz h0
    have hu : Piece.cutGauge φ z * P.height z = δ := sub_eq_zero.1 h0
    obtain ⟨-, -, r2, r3⟩ := hreg z hz.1.1 (hu ▸ hδ.1)
      (hu ▸ hδ.2.le)
    exact ⟨r2 hz, fun i => r3 i hz⟩
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  exact isTopologicalManifoldWithBoundary_ones_inter F.contMDiff_core
    F.disjoint F.contMDiff F.norm_eq_one F.regular F.transverse_core hf
    (fun y hy => (pos_of_lt le_rfl (hδ.1.trans_le (sub_nonneg.1 hy))).1.le)
    (fun z hz h0 => surjective_mfderiv_shift (hshift z) (hu z) ((ht z).mdifferentiableAt (by simp))
      (hedge z hz h0).1)
    fun i z hz h0 hi => surjective_mfderiv_shift (hshift z) (hu z)
      ((((F.isStage i).isCompactSide.contMDiff.prodMk_space ht) z).mdifferentiableAt (by simp))
      ((hedge z hz h0).2 i hi)

/-- At small widths the pieces into which the cut divides the discs are discs. -/
theorem eventually_isDisc_pieces :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y},
      Nonempty (connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x ≃ₜ
        closedBall (0 : ℂ) 1) := by
  obtain ⟨η, hη, hdef⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hpos.eventually_deformation_offCores hφ)
  filter_upwards [Ioo_mem_nhdsGT hη,
    hpos.eventually_isTopologicalManifoldWithBoundary_discSet_cut hφ] with δ hδ ⟨hX, hbd⟩ x hx
  have hδη : δ < η := hδ.2
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.cutHeight φ δ) := Piece.contMDiff_cutHeight hφ.contMDiff δ
  set A := discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}
  -- no essential loops
  set D₀ := {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y = 1}
  set V := D₀ ∩ {y | δ < Piece.cutGauge φ y * P.height y}
  have hVloops : ∀ z : V, Subsingleton (FundamentalGroup V z) := by
    refine subsingleton_fundamentalGroup_of_push
      (U := D₀ \ {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1})
      (fun y hy => ⟨hy.1, fun h => (pos_of_lt hδ.1.le hy.2).2 h.2.1⟩)
      (fun z => ⟨fun p q => hpos.fundamentalGroup_map_injective_discs_diff hφ z
        ((F.subsingleton_fundamentalGroup_openDiscs _).elim _ _)⟩) fun K L hK hKU hL hLV => ?_
    obtain ⟨r, hr, hfix, hmove⟩ := exists_push hφ hδ.1 hδη
      (U := D₀ \ {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1})
      (fun y hy => ⟨hy.1.1.le, fun i => (hy.1.2.1 i).le⟩)
      (fun y hy => mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 fun h =>
        hy.2 ⟨hy.1.1, h, hy.1.2.2⟩)) hy.1.1) (fun a ha b hab hb => hdef ⟨hη, le_rfl⟩ a ha b hab hb)
      hK hKU hL fun y hy => (hLV hy).2
    refine ⟨r, hr, hfix, fun y hy => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hmove y hy
    have hD : y ∈ discSet P F.core F.disc :=
      ⟨⟨(hKU hy).1.1.le, fun i => ((hKU hy).1.2.1 i).le⟩, (hKU hy).1.2.2⟩
    exact ⟨⟨(pos_of_lt hδ.1.le h1).1, fun i => lt_of_le_of_ne (h2.2 i)
      fun h => ((hKU hy).1.2.1 i).ne ((h4 i).1 h), (h3.2 hD).2⟩, h1⟩
  have hint : ∀ z : A, z ∈ manifoldInterior 2 A ↔ (z : N) ∈ V := fun z => by
    rw [← not_iff_not]
    refine (Set.ext_iff.1 hbd z).trans ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨i, hi⟩) h'
      exacts [h'.2.ne' (sub_eq_zero.1 h), (h'.1.2.1 i).ne hi]
    · by_contra hne
      simp only [mem_ofPred_eq, not_or, not_exists] at hne
      have hu : δ < Piece.cutGauge φ z * P.height z :=
        lt_of_le_of_ne (sub_nonneg.1 z.2.2) fun e => hne.1 (sub_eq_zero.2 e.symm)
      exact h ⟨⟨(pos_of_lt hδ.1.le hu).1,
        fun i => lt_of_le_of_ne (z.2.1.1.2 i) (hne.2 i), z.2.1.2⟩, hu⟩
  let e : manifoldInterior 2 A ≃ₜ V :=
    { toFun := fun y => ⟨y.1.1, (hint _).1 y.2⟩
      invFun := fun y => ⟨⟨y, ⟨⟨y.2.1.1.le, fun i => (y.2.1.2.1 i).le⟩, y.2.1.2.2⟩,
        show 0 ≤ P.cutHeight φ δ y from sub_nonneg.2 (le_of_lt y.2.2)⟩, (hint _).2 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hAloops : ∀ z : A, Subsingleton (FundamentalGroup A z) :=
    subsingleton_fundamentalGroup_of_interior hX fun y => by
      have := hVloops (e y)
      exact ⟨fun p q => (bijective_fundamentalGroup_map_homeomorph e y).1 (this.elim _ _)⟩
  -- the component is a compact simply connected surface
  have := hX.locallyPathConnectedSpace
  set E := connectedComponentIn A x
  set Cz := connectedComponent (⟨x, hx⟩ : A)
  have hEC : E = Subtype.val '' Cz := connectedComponentIn_eq_image hx
  let ι : Cz ≃ₜ E := (IsEmbedding.subtypeVal.homeomorphImage Cz).trans
    (Homeomorph.setCongr hEC.symm)
  have hopen : IsOpenEmbedding (Subtype.val : Cz → A) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have hE : IsPathConnected E := hEC ▸ (isOpen_connectedComponent.isConnected_iff_isPathConnected.1
    isConnected_connectedComponent).image continuous_subtype_val
  have : SimplyConnectedSpace E := simplyConnectedSpace_connectedComponentIn hAloops hE
  have : SimplyConnectedSpace Cz := ι.toHomotopyEquiv.simplyConnectedSpace
  have hcl : IsClosed {y | 0 ≤ P.cutHeight φ δ y} := isClosed_le continuous_const hf.continuous
  have : CompactSpace A := isCompact_iff_compactSpace.1 (F.isCompact_discSet.inter_right hcl)
  have : CompactSpace Cz := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  by_cases hb : ∃ z ∈ Cz, z ∈ manifoldBoundary 2 A
  · obtain ⟨z, hz, hzb⟩ := hb
    obtain ⟨d⟩ := nonempty_homeomorph_closedBall_of_simplyConnected (hX.of_isOpenEmbedding hopen)
      ⟨⟨z, hz⟩, (mem_manifoldBoundary_iff_of_isOpenEmbedding hopen ⟨z, hz⟩).1 hzb⟩
    exact ⟨ι.symm.trans d⟩
  -- a piece without boundary is a whole disc
  push Not at hb
  set D := connectedComponentIn (discSet P F.core F.disc) x
  have hED : E ⊆ D := connectedComponentIn_mono x inter_subset_left
  have hDE : D ⊆ E := by
    obtain ⟨W, hW, hWC⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : A)))
    set U := W ∩ {y | δ < Piece.cutGauge φ y * P.height y}
    have hU : IsOpen U := hW.inter (isOpen_lt continuous_const
      ((Piece.contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height))
    have hEU : E ⊆ U := by
      rw [hEC]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hWC.ge hz, ((hint z).1 (not_not.1 (hb z hz))).2⟩
    have hUE : D ∩ U ⊆ E := by
      rintro y ⟨hyD, hyW, hyu⟩
      have hyA : y ∈ A := ⟨connectedComponentIn_subset _ _ hyD,
        show 0 ≤ P.cutHeight φ δ y from sub_nonneg.2 (le_of_lt hyu)⟩
      rw [hEC]
      exact ⟨⟨y, hyA⟩, hWC.le hyW, rfl⟩
    intro y hy
    by_contra hyE
    obtain ⟨w, hwD, hwU, hwE⟩ := isPreconnected_connectedComponentIn U Eᶜ hU
      (isCompact_iff_compactSpace.2 ι.compactSpace).isClosed.isOpen_compl
      (fun w _ => (em (w ∈ E)).imp (fun h => hEU h) id)
      ⟨x, mem_connectedComponentIn hx.1, hEU (mem_connectedComponentIn hx)⟩ ⟨y, hy, hyE⟩
    exact hwE (hUE ⟨hwD, hwU⟩)
  rw [hED.antisymm hDE]
  exact F.isDisc x hx.1

/-- If the open sheet is injective on fundamental groups in the open piece, then at small widths
the pieces into which the cut divides the regions are simply connected. -/
theorem eventually_simplyConnected_pieces
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ F.regionSet ∩ {y | 0 < P.cutHeight φ δ y},
      SimplyConnectedSpace
        (connectedComponentIn (F.regionSet ∩ {y | 0 < P.cutHeight φ δ y}) x) := by
  obtain ⟨η, hη, hdef⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hpos.eventually_deformation_offCores hφ)
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ x hx
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hV : IsOpen (F.regionSet ∩ {y | 0 < P.cutHeight φ δ y}) :=
    F.isOpen_regionSet.inter (isOpen_lt continuous_const
      (Piece.continuous_cutHeight hφ.contMDiff.continuous δ))
  refine simplyConnectedSpace_connectedComponentIn (subsingleton_fundamentalGroup_of_push
    (U := F.regionSet \ φ ⁻¹' {1})
    (fun y hy => ⟨hy.1, fun h => (pos_of_lt hδ.1.le (sub_pos.1 hy.2)).2 h⟩)
    (hpos.subsingleton_fundamentalGroup_regionSet_diff hφ hinc) fun K L hK hKU hL hLV => ?_)
    (hV.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hx))
  obtain ⟨r, hr, hfix, hmove⟩ := exists_push hφ hδ.1 hδ.2 (U := F.regionSet \ φ ⁻¹' {1})
    (fun y hy => (F.regionSet_subset hy.1).1)
    (fun y hy => mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 hy.2)) hy.1.1)
    (fun a ha b hab hb => hdef ⟨hη, le_rfl⟩ a ha b hab hb) hK hKU hL
    fun y hy => sub_pos.1 (hLV hy).2
  refine ⟨r, hr, hfix, fun y hy => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hmove y hy
  exact ⟨⟨(pos_of_lt hδ.1.le h1).1, fun i => lt_of_le_of_ne (h2.2 i)
    fun h => ((hKU hy).1.2.1 i).ne ((h4 i).1 h),
    fun h => (hKU hy).1.2.2 (h3.1 ⟨h2, h⟩).2⟩, show 0 < P.cutHeight φ δ (r y) from sub_pos.2 h1⟩

end Frame.IsTransversal

end Sutured

end Canon

end
