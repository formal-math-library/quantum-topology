import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.BigonRemoval
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Transversality
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap
import Mathlib.Topology.Separation.Lemmas

/-!
# Sutures and rim moved off their bigons against levels

Finitely many levels meet the edge in a curve system. A diffeomorphism that keeps the height,
is the identity near a set straight against the levels and outside an open set about the rest of
the edge pulls the sutures off their bigons with the levels without changing the index of a level.
A second one, for levels transversal to the rim, does the same to the circles of the rim outside
that set while it keeps the sutures.

## Main definitions

* `Canon.Sutured.Piece.IsStraightAgainst`

## Main results

* `Canon.Sutured.Piece.IsCurve.of_components`, `Canon.Sutured.Piece.isCurve_levels`
* `Canon.Sutured.Piece.exists_sutures_position`, `Canon.Sutured.Piece.exists_rim_position`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

/-- A bigon with the levels in a finite set is one with a single level of them. -/
theorem HasBigon.exists_level {X : Type*} [TopologicalSpace X] {U A E : Set X} {z : X → ℝ}
    (hz : Continuous z) {L : Finset ℝ} (h : HasBigon U A (E ∩ z ⁻¹' (L : Set ℝ))) :
    ∃ r ∈ L, HasBigon U A (E ∩ z ⁻¹' {r}) := by
  obtain ⟨g, hg, hgU⟩ := h
  set D : Set ℂ := {v | ‖v‖ = 1 ∧ v.im ≤ 0}
  have h1 : (1 : ℂ) ∈ D := by simp [D]
  refine ⟨z (g 1), (hg.lower h1).2, g, ⟨hg.isDiscMap, hg.upper, fun v hv => ⟨(hg.lower hv).1, ?_⟩⟩,
    hgU⟩
  -- along the lower side the height takes values in a finite set
  have hexp : MapsTo (fun a : ℝ => (Circle.exp a : ℂ)) (Icc Real.pi (2 * Real.pi)) D := by
    intro a ha
    refine ⟨Circle.norm_coe _, ?_⟩
    show (Circle.exp a : ℂ).im ≤ 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := a - Real.pi) (by linarith [ha.1])
      (by linarith [ha.2])
    rw [Real.sin_sub_pi] at this
    linarith
  have hcont : ContinuousOn (fun a : ℝ => z (g (Circle.exp a : ℂ))) (Icc Real.pi (2 * Real.pi)) :=
    hz.comp_continuousOn (hg.isDiscMap.continuousOn.comp (by fun_prop)
      fun a ha => mem_closedBall_zero_iff.2 (hexp ha).1.le)
  have hfin : ((fun a : ℝ => z (g (Circle.exp a : ℂ))) '' Icc Real.pi (2 * Real.pi)).Finite :=
    L.finite_toSet.subset (image_subset_iff.2 fun a ha => (hg.lower (hexp ha)).2)
  have hsub := (Set.Finite.countable hfin).isTotallyDisconnected _ subset_rfl
    (isPreconnected_Icc.image _ hcont)
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ Icc Real.pi (2 * Real.pi), (Circle.exp a : ℂ) = v := by
    rcases lt_or_ge v.arg 0 with h | h
    · refine ⟨v.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg v], by linarith⟩, ?_⟩
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.coe_exp]
      simpa [hv.1] using Complex.norm_mul_exp_arg_mul_I v
    · have hre : v.arg = 0 ∨ v.arg = Real.pi := by
        have him : v.im = 0 := le_antisymm hv.2 (Complex.arg_nonneg_iff.1 h)
        rcases le_or_gt 0 v.re with hre | hre
        · exact .inl (Complex.arg_eq_zero_iff.2 ⟨hre, him⟩)
        · exact .inr (Complex.arg_eq_pi_iff.2 ⟨hre, him⟩)
      rcases hre with hre | hre
      · refine ⟨2 * Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
        rw [Circle.exp_two_pi, ← Circle.exp_zero, Circle.coe_exp, ← hre]
        simpa [hv.1] using Complex.norm_mul_exp_arg_mul_I v
      · refine ⟨Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
        rw [Circle.coe_exp, ← hre]
        simpa [hv.1] using Complex.norm_mul_exp_arg_mul_I v
  have h2 : (Circle.exp (2 * Real.pi) : ℂ) = 1 := by rw [Circle.exp_two_pi]; rfl
  have := hsub (mem_image_of_mem _ ha) (mem_image_of_mem _
    (right_mem_Icc.2 (by linarith [Real.pi_pos]) : 2 * Real.pi ∈ Icc Real.pi (2 * Real.pi)))
  simpa [h2] using this

/-- Subtracting a constant changes no differential. -/
private theorem surjective_mfderiv_sub_const {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : N → V} {x : N} (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G x) (c : V)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => G y - c) x) := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) (G x)).sub_const c).hasMFDerivAt).comp x hG.hasMFDerivAt
  rw [show (fun y => G y - c) = (fun v => id v - c) ∘ G from rfl, h.mfderiv]
  exact surjective_id.comp hs

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {L : Finset ℝ}
  {A A' B F W : Set N}

/-- A union of components of a curve system is a curve system, and open in it. -/
theorem IsCurve.of_components (hA : P.IsCurve A) (hsub : A' ⊆ A)
    (hc : ∀ x ∈ A', connectedComponentIn A x ⊆ A') :
    P.IsCurve A' ∧ ∀ x ∈ A', ∃ O, IsOpen O ∧ x ∈ O ∧ A' ∩ O = A ∩ O := by
  have hloc : ∀ x ∈ A', ∃ O, IsOpen O ∧ x ∈ O ∧ A' ∩ O = A ∩ O := fun x hx => by
    obtain ⟨O, hO, hxO, hOc⟩ := hA.exists_nhds_subset_component (hsub hx)
    exact ⟨O, hO, hxO, Subset.antisymm (inter_subset_inter_left _ hsub)
      fun y hy => ⟨hc x hx (hOc hy), hy.2⟩⟩
  refine ⟨⟨hsub.trans hA.subset_edge, isClosed_of_closure_subset fun x hx => ?_, fun x hx => ?_⟩,
    hloc⟩
  · have hxA : x ∈ A := closure_minimal hsub hA.isClosed hx
    obtain ⟨O, hO, hxO, hOc⟩ := hA.exists_nhds_subset_component hxA
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hx O hO hxO
    refine hc y hy ?_
    rw [← connectedComponentIn_eq (hOc ⟨hsub hy, hyO⟩)]
    exact mem_connectedComponentIn hxA
  · obtain ⟨O, hO, hxO, hOe⟩ := hloc x hx
    obtain ⟨q, U, hU, hxU, hq, hAU, hs⟩ := hA.regular x (hsub hx)
    refine ⟨q, U ∩ O, hU.inter hO, ⟨hxU, hxO⟩, hq, ?_, hs⟩
    ext y
    have h1 := Set.ext_iff.1 hAU y
    have h2 := Set.ext_iff.1 hOe y
    simp only [mem_inter_iff, mem_preimage] at h1 h2 ⊢
    tauto

omit [IsManifold (𝓡 3) ∞ N] in
/-- The circles of the rim that are not parallel to filled sutures are whole circles. -/
theorem connectedComponentIn_rim_subset_diff_parallel {x : N}
    (hx : x ∈ P.rim φ \ {y | P.IsParallelToFilled φ y}) :
    connectedComponentIn (P.rim φ) x ⊆ P.rim φ \ {y | P.IsParallelToFilled φ y} := fun _ hy =>
  ⟨connectedComponentIn_subset _ _ hy, fun ⟨_, c, hc, hi, hm, h0, h1⟩ =>
    hx.2 ⟨hx.1, c, hc, hi, hm, h0.trans (connectedComponentIn_eq hy).symm, h1⟩⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- Finitely many regular levels meet the edge in a curve system. -/
theorem isCurve_levels (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hL : ∀ r ∈ L, P.IsRegularLevel z r) : P.IsCurve (P.edge ∩ z ⁻¹' (L : Set ℝ)) where
  subset_edge := inter_subset_left
  isClosed := (isClosed_eq P.continuous_height continuous_const).inter
    (L.finite_toSet.isClosed.preimage hz.continuous)
  regular x hx := by
    refine ⟨fun y => z y - z x, z ⁻¹' ((L : Set ℝ) \ {z x})ᶜ,
      (L.finite_toSet.sdiff.isClosed.isOpen_compl).preimage hz.continuous,
      fun h => h.2 rfl, hz.sub contMDiff_const, ?_, ?_⟩
    · ext y
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_sdiff, mem_singleton_iff,
        sub_eq_zero, not_and, not_not]
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.2 h.1.2⟩, fun h => ⟨⟨h.1.1, h.2 ▸ hx.2⟩, h.1.2⟩⟩
    · have h := surjective_mfderiv_sub_const
        (((P.isCompactSide.contMDiff.prodMk_space hz) x).mdifferentiableAt (by simp))
        ((0 : ℝ), z x) ((hL (z x) hx.2).transverse x hx.1 rfl)
      rwa [show (fun y => (P.height y, z y - z x)) =
        fun y => (P.height y, z y) - ((0 : ℝ), z x) from
          funext fun y => Prod.ext (sub_zero _).symm rfl]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A system given near each point on the levels by a function transversal to them crosses them. -/
theorem crosses_levels (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hA : ∀ x ∈ A, z x ∈ L → ∃ (q : N → ℝ) (U : Set N), IsOpen U ∧ x ∈ U ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q ∧ A ∩ U = P.edge ∩ U ∩ q ⁻¹' {0} ∧
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, q y, z y)) x)) :
    P.Crosses A (P.edge ∩ z ⁻¹' (L : Set ℝ)) := by
  intro x hx
  obtain ⟨q, U, hU, hxU, hq, hAU, hs⟩ := hA x hx.1 hx.2.2
  refine ⟨q, fun y => z y - z x, U ∩ z ⁻¹' ((L : Set ℝ) \ {z x})ᶜ,
    hU.inter ((L.finite_toSet.sdiff.isClosed.isOpen_compl).preimage hz.continuous),
    ⟨hxU, fun h => h.2 rfl⟩, hq, hz.sub contMDiff_const, ?_, ?_, ?_⟩
  · ext y
    have h1 := Set.ext_iff.1 hAU y
    simp only [mem_inter_iff, mem_preimage] at h1 ⊢
    tauto
  · ext y
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_sdiff, mem_singleton_iff,
      sub_eq_zero, not_and, not_not]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.2.2 h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2 ▸ hx.2.2⟩, h.1.2⟩⟩
  · have h := surjective_mfderiv_sub_const
      (((P.isCompactSide.contMDiff.prodMk_space (hq.prodMk_space hz)) x).mdifferentiableAt
        (by simp))
      ((0 : ℝ), (0 : ℝ), z x) hs
    rwa [show (fun y => (P.height y, q y, z y - z x)) =
      fun y => (P.height y, q y, z y) - ((0 : ℝ), (0 : ℝ), z x) from
        funext fun y => Prod.ext (sub_zero _).symm (Prod.ext (sub_zero _).symm rfl)]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A motion that keeps the height gives the sutures of the pullback by its inverse, with the
index of each level. -/
private theorem exists_comap (T : LinkMotion (𝓡 3) N)
    (hT : ∀ s x, P.height (T.toFun s x) = P.height x)
    (hTF : ∀ s, ∀ x ∈ F, T.toFun s =ᶠ[𝓝 x] id) (hTW : ∀ s, ∀ x ∉ W, T.toFun s x = x)
    (hfF : P.filled ⊆ F) :
    ∃ e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x, P.height (e x) = P.height x) ∧
      (∀ x ∈ F, e =ᶠ[𝓝 x] id) ∧ (∀ x ∉ W, e x = x) ∧
      (∀ S : Set N, e ⁻¹' S = T.toFun 1 '' S) ∧ (P.comap e).edge = P.edge ∧
      (P.comap e).filled = P.filled ∧ ∀ r, (P.comap e).levelIndex z r = P.levelIndex z r := by
  have hinj : ∀ s, Injective (T.toFun s) := fun s => LeftInverse.injective (T.left_inv s)
  have hfix : ∀ s, ∀ x ∈ F, T.invFun s x = x := fun s x hx => by
    conv_lhs => rw [← show T.toFun s x = x from (hTF s x hx).self_of_nhds]
    exact T.left_inv s x
  let e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := T.invFun 1
      invFun := T.toFun 1
      left_inv := T.right_inv 1
      right_inv := T.left_inv 1
      contMDiff_toFun := T.contMDiff_invFun_apply 1
      contMDiff_invFun := T.contMDiff_toFun_apply 1 }
  have he : ∀ x, P.height (e x) = P.height x := fun x => by
    conv_rhs => rw [← T.right_inv 1 x, hT]
    rfl
  have hpre : ∀ S : Set N, e ⁻¹' S = T.toFun 1 '' S := fun S =>
    (image_eq_preimage_of_inverse (T.left_inv 1) (T.right_inv 1) ▸ rfl)
  have hedge : (P.comap e).edge = P.edge := Set.ext fun x => by
    show P.height (e x) = 0 ↔ P.height x = 0
    rw [he]
  have hfilled : (P.comap e).filled = P.filled := by
    rw [comap_filled, hpre]
    exact (image_congr fun x hx => (hTF 1 x (hfF hx)).self_of_nhds).trans (image_id _)
  have hev : ∀ x ∈ F, e =ᶠ[𝓝 x] id := fun x hx => by
    have hc : Tendsto (T.invFun 1) (𝓝 x) (𝓝 x) := by
      simpa [hfix 1 x hx] using (T.contMDiff_invFun_apply 1).continuous.tendsto x
    filter_upwards [hc.eventually (hTF 1 x hx)] with y hy
    show T.invFun 1 y = y
    exact (T.right_inv 1 y ▸ hy).symm
  refine ⟨e, he, hev, fun x hx => ?_, hpre, hedge, hfilled, fun r => ?_⟩
  · show T.invFun 1 x = x
    conv_lhs => rw [← hTW 1 x hx]
    exact T.left_inv 1 x
  · refine Pattern.index_sutures_image (p := P.pattern) (q := (P.comap e).pattern)
      (h := ⟨fun a => T.toFun a.1 a.2, T.contMDiff_toFun.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩)
      (h' := ⟨fun a => T.invFun a.1 a.2, T.contMDiff_invFun.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩)
      hedge (Set.ext fun x => ?_) hfilled (fun t x => T.left_inv t x) (fun t x => T.right_inv t x)
      T.zero (fun t x => ?_) (fun t x hx => (hTF t x (hfF hx)).self_of_nhds) ?_
    · show 0 ≤ P.height (e x) ↔ 0 ≤ P.height x
      rw [he]
    · show P.height (T.toFun t x) = 0 ↔ P.height x = 0
      rw [hT]
    · exact hpre P.sutures

/-- A closed part of the edge which holds the filled sutures, misses the others and is straight
against the levels: connected pieces of it, each in the levels or off them, join it to the filled
sutures. -/
structure IsStraightAgainst (P : Piece N) (z : N → ℝ) (L : Finset ℝ) (F : Set N) : Prop where
  isClosed : IsClosed F
  subset_edge : F ⊆ P.edge
  filled_subset : P.filled ⊆ F
  disjoint_sutures : Disjoint (P.sutures \ P.filled) F
  straight : ∀ x ∈ F, ∃ K ⊆ F, IsPreconnected K ∧ x ∈ K ∧ (K ∩ P.filled).Nonempty ∧
    (K ⊆ P.edge ∩ z ⁻¹' (L : Set ℝ) ∨ Disjoint K (P.edge ∩ z ⁻¹' (L : Set ℝ)))

/-- Sutures that cross levels cross them transversally. -/
private theorem sutures_transverse_of_crosses (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hL : ∀ r ∈ L, P.IsRegularLevel z r)
    (h : P.Crosses (P.sutures \ P.filled) (P.edge ∩ z ⁻¹' (L : Set ℝ))) {x : N}
    (hh : P.height x = 0) (hs : P.sign x = 0) (hf : x ∉ P.filled) (hzL : z x ∈ L) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x) := by
  refine h.surjective_mfderiv P.contMDiff_sign hz ⟨⟨⟨hh, hs⟩, hf⟩, hh, hzL⟩ hh ?_
    (Eventually.of_forall fun y hy hyz => ⟨hy, (hyz ▸ hzL : z y ∈ L)⟩)
    (P.transverse x hh (by rw [hs, abs_zero]; exact zero_le_one)) ((hL _ hzL).transverse x hh rfl)
  filter_upwards [P.isClosed_filled.isOpen_compl.mem_nhds hf] with y hy hy0 hys
  exact ⟨⟨hy0, hys.trans hs⟩, hy⟩

variable [T2Space N]

/-- **First round.** Sutures are moved off their bigons with finitely many levels by a
diffeomorphism that keeps height and indices and is the identity near a straight set. -/
theorem exists_sutures_position (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hL : ∀ r ∈ L, P.IsRegularLevel z r)
    (hst : ∀ x, P.height x = 0 → P.sign x = 0 → z x ∈ L →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hF : P.IsStraightAgainst z L F) (hW : IsOpen W) (hWU : P.edge \ F ⊆ W) :
    ∃ e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x, P.height (e x) = P.height x) ∧
      (∀ x ∈ F, e =ᶠ[𝓝 x] id) ∧ (∀ x ∉ W, e x = x) ∧
      (P.comap e).IsStraightAgainst z L F ∧
      ∀ r ∈ L, (P.comap e).IsRegularLevel z r ∧
        (∀ x, (P.comap e).height x = 0 → (P.comap e).sign x = 0 → z x = r →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
            (fun y => ((P.comap e).height y, (P.comap e).sign y, z y)) x)) ∧
        (P.comap e).levelIndex z r = P.levelIndex z r ∧
        ¬ HasBigon ((P.comap e).edge \ (P.comap e).filled)
          ((P.comap e).sutures \ (P.comap e).filled) ((P.comap e).edge ∩ z ⁻¹' {r}) := by
  set B := P.edge ∩ z ⁻¹' (L : Set ℝ)
  have hB : P.IsCurve B := isCurve_levels hz hL
  have hAB : P.Crosses (P.sutures \ P.filled) B := crosses_levels hz fun x hx hzx =>
    ⟨P.sign, P.filledᶜ, P.isClosed_filled.isOpen_compl, hx.2, P.contMDiff_sign,
      Set.ext fun y => ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2⟩,
        fun h => ⟨⟨⟨h.1.1, h.2⟩, h.1.2⟩, h.1.2⟩⟩, hst x hx.1.1 hx.1.2 hzx⟩
  have hempty : P.IsCurve (∅ : Set N) :=
    ⟨empty_subset _, isClosed_empty, fun _ h => absurd h (notMem_empty _)⟩
  obtain ⟨T, hT, hTF, hTW, -, -, -, hcr, -, -, -, hno⟩ := exists_motion_not_hasBigon
    P.isCurve_sutures_diff_filled hB hempty hF.isClosed hF.subset_edge hF.disjoint_sutures
    hF.straight hAB (fun _ h => absurd h.2 (notMem_empty _))
    (fun _ h => absurd h.1 (notMem_empty _)) (inter_empty _)
    (fun g _ _ hg => absurd (hg (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp)) (notMem_empty _))
    (fun ⟨g, hg, _⟩ => absurd (hg.upper (show (1 : ℂ) ∈ _ by simp)) (notMem_empty _))
    (fun ⟨g, hg, _⟩ => absurd (hg.lower (show (1 : ℂ) ∈ _ by simp)) (notMem_empty _)) hW hWU
  obtain ⟨e, he, heF, heW, hpre, hedge, hfilled, hidx⟩ :=
    exists_comap (z := z) T hT hTF hTW hF.filled_subset
  have hsut : (P.comap e).sutures \ (P.comap e).filled = T.toFun 1 '' (P.sutures \ P.filled) := by
    rw [comap_sutures, comap_filled, ← preimage_sdiff, hpre]
  have hreg : ∀ r ∈ L, (P.comap e).IsRegularLevel z r := fun r hr => ⟨(hL r hr).regular,
    fun x hx hzx => by
      rw [comap_height, show P.height ∘ e = P.height from funext he] at hx ⊢
      exact (hL r hr).transverse x hx hzx⟩
  have hcr' : (P.comap e).Crosses ((P.comap e).sutures \ (P.comap e).filled)
      ((P.comap e).edge ∩ z ⁻¹' (L : Set ℝ)) := fun x hx => by
    rw [hsut, hedge] at hx
    obtain ⟨q, p, U, h1, h2, h3, h4, h5, h6, h7⟩ := hcr x hx
    refine ⟨q, p, U, h1, h2, h3, h4, ?_, ?_, ?_⟩
    · rw [hsut, hedge]; exact h5
    · rw [hedge]; exact h6
    · rwa [show (P.comap e).height = P.height from funext he]
  refine ⟨e, he, heF, heW, ⟨hF.isClosed, hedge.symm ▸ hF.subset_edge,
    hfilled.symm ▸ hF.filled_subset, ?_, ?_⟩, fun r hr => ⟨hreg r hr, fun x hx hs hzx => ?_,
    hidx r, ?_⟩⟩
  · rw [comap_sutures, comap_filled, ← preimage_sdiff]
    refine disjoint_left.2 fun x hx hxF => disjoint_left.1 hF.disjoint_sutures ?_ hxF
    have hx' : e x ∈ P.sutures \ P.filled := hx
    rwa [(heF x hxF).self_of_nhds] at hx'
  · rw [hedge, hfilled]
    exact hF.straight
  · by_cases hxf : x ∈ (P.comap e).filled
    · have hxP : x ∈ P.filled := hfilled ▸ hxf
      have hev := heF x (hF.filled_subset hxP)
      have : (fun y => ((P.comap e).height y, (P.comap e).sign y, z y)) =ᶠ[𝓝 x]
          fun y => (P.height y, P.sign y, z y) := hev.mono fun y hy => by
        simp [show e y = y from hy]
      rw [this.mfderiv_eq]
      exact hst x (P.filled_subset hxP).1 (P.filled_subset hxP).2 (hzx ▸ hr)
    · exact sutures_transverse_of_crosses hz hreg hcr' hx hs hxf (hzx ▸ hr)
  · rw [hsut, hedge, hfilled]
    exact fun h => hno (h.mono subset_rfl subset_rfl
      (inter_subset_inter_right _ fun y hy => show z y ∈ L by rwa [show z y = r from hy]))

/-- **Second round.** For levels transversal to the rim and free of bigons with the sutures, the
rim outside the straight set is moved off its bigons with them. -/
theorem exists_rim_position (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hφ : P.IsSheet φ)
    (hn : P.HasNormalRim φ) (hs : NoTrivialCircle (P.edge \ P.filled) (P.sutures \ P.filled))
    (hL : ∀ r ∈ L, P.IsRegularLevel z r)
    (hst : ∀ x, P.height x = 0 → P.sign x = 0 → z x ∈ L →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hrim : ∀ x, P.height x = 0 → φ x = 1 → z x ∈ L →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x))
    (hoff : ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → z x ∉ L)
    (hsb : ∀ r ∈ L,
      ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ z ⁻¹' {r}))
    (hF : P.IsStraightAgainst z L F) (hpar : ∀ x, P.IsParallelToFilled φ x → x ∈ F)
    (hAF : Disjoint (P.rim φ \ {x | P.IsParallelToFilled φ x}) F)
    (hW : IsOpen W) (hWU : P.edge \ F ⊆ W) :
    ∃ e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x, P.height (e x) = P.height x) ∧
      (∀ x ∈ F, e =ᶠ[𝓝 x] id) ∧ (∀ x ∉ W, e x = x) ∧
      ∀ r ∈ L, (P.comap e).IsRegularLevel z r ∧
        (∀ x, (P.comap e).height x = 0 → (P.comap e).sign x = 0 → z x = r →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
            (fun y => ((P.comap e).height y, (P.comap e).sign y, z y)) x)) ∧
        (P.comap e).levelIndex z r = P.levelIndex z r ∧
        (∀ x, (P.comap e).height x = 0 → (φ ∘ e) x = 1 → z x = r →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
            (fun y => ((P.comap e).height y, ((φ ∘ e) y).im, z y)) x)) ∧
        (∀ x, (P.comap e).height x = 0 → (P.comap e).sign x = 0 → (φ ∘ e) x = 1 → z x ≠ r) ∧
        ¬ HasBigon ((P.comap e).edge \ (P.comap e).filled)
          ((P.comap e).sutures \ (P.comap e).filled) ((P.comap e).edge ∩ z ⁻¹' {r}) ∧
        ¬ HasBigon ((P.comap e).edge \ (P.comap e).filled)
          ((P.comap e).rim (φ ∘ e) \ {x | (P.comap e).IsParallelToFilled (φ ∘ e) x})
          ((P.comap e).edge ∩ z ⁻¹' {r}) := by
  set B := P.edge ∩ z ⁻¹' (L : Set ℝ)
  set A := P.rim φ \ {x | P.IsParallelToFilled φ x}
  set C := P.sutures \ P.filled
  have hB : P.IsCurve B := isCurve_levels hz hL
  obtain ⟨hrimC, -, hRC⟩ := isCurve_rim hφ
  obtain ⟨hA, hAO⟩ := hrimC.of_components sdiff_subset
    fun x hx => connectedComponentIn_rim_subset_diff_parallel (φ := φ) hx
  have hre : ∀ y, P.height y = 0 → 0 < (φ y).re → (φ y).im = 0 → φ y = 1 := fun y hy hr hi =>
    hφ.eq_one_of_im_eq_zero hy.ge hi hr.le
  have hRo : IsOpen {y | 0 < (φ y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  have hRB : P.Crosses (P.rim φ) B := crosses_levels hz fun x hx hzx =>
    ⟨fun y => (φ y).im, _, hRo, show 0 < (φ x).re by rw [hx.2]; simp, hφ.contMDiff_im,
      Set.ext fun y => ⟨fun h => ⟨⟨h.1.1, h.2⟩, by
          show (φ y).im = 0
          rw [h.1.2]; rfl⟩,
        fun h => ⟨⟨h.1.1, hre y h.1.1 h.1.2 h.2⟩, h.1.2⟩⟩, hrim x hx.1 hx.2 hzx⟩
  have hAB : P.Crosses A B := hRB.congr_left (inter_subset_inter_left _ sdiff_subset)
    fun x hx => hAO x hx.1
  have hAC : P.Crosses A C := hRC.congr_left (inter_subset_inter_left _ sdiff_subset)
    fun x hx => hAO x hx.1
  have hCB : P.Crosses C B := crosses_levels hz fun x hx hzx =>
    ⟨P.sign, P.filledᶜ, P.isClosed_filled.isOpen_compl, hx.2, P.contMDiff_sign,
      Set.ext fun y => ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2⟩,
        fun h => ⟨⟨⟨h.1.1, h.2⟩, h.1.2⟩, h.1.2⟩⟩, hst x hx.1.1 hx.1.2 hzx⟩
  have hsubF : P.edge \ F ⊆ P.edge \ P.filled := sdiff_subset_sdiff_right hF.filled_subset
  obtain ⟨T, hT, hTF, hTW, hTC, -, -, hcrB, -, htri, -, hno⟩ := exists_motion_not_hasBigon
    hA hB P.isCurve_sutures_diff_filled hF.isClosed hF.subset_edge hAF hF.straight hAB hAC hCB
    (eq_empty_of_forall_notMem fun x hx => hoff x hx.1.1.1.1 hx.2.1.2 hx.1.1.1.2 hx.1.2.2)
    (hs.mono hsubF subset_rfl)
    (fun h => by
      obtain ⟨r, hr, hr'⟩ := (h.mono hsubF subset_rfl subset_rfl).exists_level hz.continuous
      exact hsb r hr hr')
    (fun h => hn.2.1 (h.mono hsubF sdiff_subset subset_rfl)) hW hWU
  obtain ⟨e, he, heF, heW, hpre, hedge, hfilled, hidx⟩ :=
    exists_comap (z := z) T hT hTF hTW hF.filled_subset
  have hheight : (P.comap e).height = P.height := funext he
  have hsut : (P.comap e).sutures \ (P.comap e).filled = C := by
    rw [comap_sutures, comap_filled, ← preimage_sdiff, hpre, hTC]
  have hpar' : {x | (P.comap e).IsParallelToFilled (φ ∘ e) x} =
      e ⁻¹' {x | P.IsParallelToFilled φ x} := Set.ext fun x => isParallelToFilled_comap
  have hA' : (P.comap e).rim (φ ∘ e) \ {x | (P.comap e).IsParallelToFilled (φ ∘ e) x} =
      T.toFun 1 '' A := by
    rw [hpar', comap_rim, ← preimage_sdiff, hpre]
  have hreg : ∀ r ∈ L, (P.comap e).IsRegularLevel z r := fun r hr => ⟨(hL r hr).regular,
    fun x hx hzx => by
      rw [hheight] at hx ⊢
      exact (hL r hr).transverse x hx hzx⟩
  have hCB' : (P.comap e).Crosses ((P.comap e).sutures \ (P.comap e).filled)
      ((P.comap e).edge ∩ z ⁻¹' (L : Set ℝ)) := fun x hx => by
    rw [hsut, hedge] at hx
    obtain ⟨q, p, U, h1, h2, h3, h4, h5, h6, h7⟩ := hCB x hx
    refine ⟨q, p, U, h1, h2, h3, h4, ?_, ?_, ?_⟩
    · rw [hsut, hedge]; exact h5
    · rw [hedge]; exact h6
    · rwa [hheight]
  refine ⟨e, he, heF, heW, fun r hr => ⟨hreg r hr, fun x hx hs' hzx => ?_, hidx r,
    fun x hx h1 hzx => ?_, fun x hx hs' h1 hzx => ?_, ?_, ?_⟩⟩
  · by_cases hxf : x ∈ (P.comap e).filled
    · have hxP : x ∈ P.filled := hfilled ▸ hxf
      have : (fun y => ((P.comap e).height y, (P.comap e).sign y, z y)) =ᶠ[𝓝 x]
          fun y => (P.height y, P.sign y, z y) :=
        (heF x (hF.filled_subset hxP)).mono fun y hy => by simp [show e y = y from hy]
      rw [this.mfderiv_eq]
      exact hst x (P.filled_subset hxP).1 (P.filled_subset hxP).2 (hzx ▸ hr)
    · exact sutures_transverse_of_crosses hz hreg hCB' hx hs' hxf (hzx ▸ hr)
  · have hx0 : P.height x = 0 := hheight ▸ hx
    have hex : e x ∈ P.rim φ := ⟨(he x).trans hx0, h1⟩
    by_cases hp : P.IsParallelToFilled φ (e x)
    · have hxF : x ∈ F := by
        have hf := (heF _ (hpar _ hp)).self_of_nhds
        rw [show x = e x from e.injective hf.symm]
        exact hpar _ hp
      have hxe : e x = x := (heF x hxF).self_of_nhds
      have : (fun y => ((P.comap e).height y, ((φ ∘ e) y).im, z y)) =ᶠ[𝓝 x]
          fun y => (P.height y, (φ y).im, z y) :=
        (heF x hxF).mono fun y hy => by simp [show e y = y from hy]
      rw [this.mfderiv_eq]
      exact hrim x hx0 (hxe ▸ h1) (hzx ▸ hr)
    · have hψ : (P.comap e).IsSheet (φ ∘ e) := hφ.comap e
      obtain ⟨O, hO, hxO, hOe⟩ := hAO _ ⟨hex, hp⟩
      have hmem : x ∈ T.toFun 1 '' A := hpre A ▸ (⟨hex, hp⟩ : e x ∈ A)
      have hcr : (P.comap e).Crosses (T.toFun 1 '' A) ((P.comap e).edge ∩ z ⁻¹' (L : Set ℝ)) :=
        fun y hy => by
          rw [hedge] at hy
          obtain ⟨q, p, U, a1, a2, a3, a4, a5, a6, a7⟩ := hcrB y hy
          refine ⟨q, p, U, a1, a2, a3, a4, ?_, ?_, ?_⟩
          · rw [hedge]; exact a5
          · rw [hedge]; exact a6
          · rwa [hheight]
      refine hcr.surjective_mfderiv hψ.contMDiff_im hz ⟨hmem, hx, (hzx ▸ hr : z x ∈ L)⟩ hx ?_
        (Eventually.of_forall fun y hy hyz => ⟨hy, (hyz.trans hzx ▸ hr : z y ∈ L)⟩)
        (hψ.transverse x hx h1) ((hreg _ (hzx ▸ hr)).transverse x hx rfl)
      filter_upwards [(hRo.inter hO).preimage e.continuous |>.mem_nhds
        ⟨show 0 < (φ (e x)).re by rw [hex.2]; simp, hxO⟩] with y hy hy0 hyi
      have hey : e y ∈ P.rim φ := ⟨(he y).trans (hheight ▸ hy0),
        hre _ ((he y).trans (hheight ▸ hy0)) hy.1 (hyi.trans (by rw [h1]; rfl))⟩
      exact hpre A ▸ (hOe.ge ⟨hey, hy.2⟩).1
  · have hex : e x ∈ P.rim φ := ⟨(he x).trans (hheight ▸ hx), h1⟩
    by_cases hp : P.IsParallelToFilled φ (e x)
    · have hf := (heF _ (hpar _ hp)).self_of_nhds
      have hxe : x = e x := e.injective hf.symm
      exact hoff x (hheight ▸ hx) (by rw [hxe]; exact hs') (by rw [hxe]; exact h1) (hzx ▸ hr)
    · have hxC : x ∈ C := by
        rw [← hsut]
        exact ⟨⟨hx, hs'⟩, fun hf => hφ.ne_one_of_filled (e x) hf h1⟩
      have hx0 : P.height x = 0 := hheight ▸ hx
      exact notMem_empty x (htri ▸ ⟨⟨hpre A ▸ (⟨hex, hp⟩ : e x ∈ A),
        hx0, (hzx ▸ hr : z x ∈ L)⟩, hxC⟩)
  · rw [hsut, hedge, hfilled]
    exact hsb r hr
  · rw [hA', hedge, hfilled]
    exact fun h => hno (h.mono subset_rfl subset_rfl
      (inter_subset_inter_right _ fun y hy => show z y ∈ L by rwa [show z y = r from hy]))

end Piece

end Canon.Sutured

end
