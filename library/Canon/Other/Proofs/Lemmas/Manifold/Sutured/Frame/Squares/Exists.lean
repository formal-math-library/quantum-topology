import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Punctured
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.CoreEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.EdgeDiscs
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Every core of a frame has a square

If no disc reached a core, its edge in the piece would face a simply connected region and so be a
disc, and with the mouth it would make a sphere. The part of the core in the piece would then be a
retract of the manifold less a point of the mouth. In a simply connected manifold this makes its
loops null-homotopic, but one of them bounds no disc in the piece.

## Main results

* `Canon.Sutured.Frame.exists_mem_discSet_core_eq_zero`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {O : Set N} {P : Piece N}
  (F : Frame O P) (i : Fin F.card)

/-- If no disc reaches a core, its edge in the piece is a disc with the rim on the mouth. -/
private theorem exists_edge_disc (hno : ∀ x ∈ discSet P F.core F.disc, F.core i x ≠ 0) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      f '' closedBall 0 1 = {x | 0 ≤ P.height x ∧ F.core i x = 0} ∧
      f '' sphere 0 1 = {x | P.height x = 0 ∧ F.core i x = 0} := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have := Manifold.metrizableSpace (𝓡 3) N
  have hh := P.isCompactSide.contMDiff
  have hk := (F.isStage i).isCompactSide.contMDiff
  set E : Set N := {x | 0 ≤ P.height x ∧ F.core i x = 0}
  have hE : IsClosed E := (isClosed_le continuous_const hh.continuous).inter
    (isClosed_eq hk.continuous continuous_const)
  obtain ⟨b, hb0, hb1, hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hE F.isCompact_discSet.isClosed (disjoint_left.2 fun x hx hx' => hno x hx' hx.2)
  obtain ⟨C, hC⟩ := F.isCompact_discSet.bddAbove_image hh.continuous.continuousOn
  -- the piece lowered below zero on the discs
  let l : N → ℝ := fun x => P.height x - (max C 0 + 1) * b x
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l := hh.sub (contMDiff_const.mul b.contMDiff)
  have hlP : ∀ x, 0 ≤ l x → 0 ≤ P.height x := fun x hx => by
    have hx' : 0 ≤ P.height x - (max C 0 + 1) * b x := hx
    nlinarith [(hb x).1, le_max_right C 0]
  have heq : ∀ x ∈ E, l =ᶠ[𝓝 x] P.height := fun x hx =>
    (hb0.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by simp [l, hy]
  have hsq : ∀ D ∈ F.squares, ∀ x ∈ D, l x < 0 := fun D hD x hx => by
    have hxs := F.subset_discSet hD.1 hx
    have : b x = 1 := (hb1.self_of_nhdsSet x hxs)
    have hxC : P.height x ≤ C := hC (mem_image_of_mem _ hxs)
    simp only [l, this, mul_one]
    linarith [le_max_left C 0]
  have hset : {y | F.core i y = 0 ∧ 0 ≤ l y} = E := by
    ext y
    exact ⟨fun h => ⟨hlP y h.2, h.1⟩, fun h => ⟨h.2, (heq y h).self_of_nhds ▸ h.1⟩⟩
  obtain ⟨x₀, hx₀⟩ := (F.isConnected_edge_core i).1
  obtain ⟨d⟩ := F.nonempty_homeomorph_edge_lowered hl hlP hsq
    (fun x hk0 hl0 => by
      have hx : x ∈ E := ⟨hlP x hl0.ge, hk0⟩
      rw [((heq x hx).prodMk (EventuallyEq.refl _ (F.core i))).mfderiv_eq]
      exact F.core_transverse i x ((heq x hx).self_of_nhds ▸ hl0) hk0)
    (fun y hy hy0 hly => absurd ((heq y ⟨hy0, hy⟩).self_of_nhds ▸ hy0) hly.not_ge)
    hx₀.2 ((heq x₀ hx₀).self_of_nhds ▸ hx₀.1)
  have hcomp : connectedComponentIn E x₀ = E := (connectedComponentIn_subset E x₀).antisymm
    ((F.isConnected_edge_core i).2.subset_connectedComponentIn hx₀ subset_rfl)
  rw [hset, hcomp] at d
  obtain ⟨f, hf, hfi, hfE, hfs⟩ := exists_map_of_homeomorph_disc d
  obtain ⟨-, hEb⟩ := isTopologicalManifoldWithBoundary_corneredLevel (A := E) (ι := Unit)
    (σ := fun _ => P.height) hk (fun _ => hh) (fun x hx => by
      rcases hx.1.eq_or_lt with h | h
      · exact Eventually.of_forall fun y => ⟨fun hy => ⟨hy.2, fun _ _ => hy.1⟩,
          fun hy => ⟨hy.2 () h.symm, hy.1⟩⟩
      · filter_upwards [hh.continuous.continuousAt.eventually_const_lt h] with y hy
        exact ⟨fun hy' => ⟨hy'.2, fun _ _ => hy'.1⟩, fun hy' => ⟨hy.le, hy'.1⟩⟩)
    fun x hx c v => by
      by_cases h : P.height x = 0
      · obtain ⟨w, h1, h2⟩ := exists_mfderiv_pair ((hh x).mdifferentiableAt (by simp))
          ((hk x).mdifferentiableAt (by simp)) (F.core_transverse i x h hx.2) (v ()) c
        exact ⟨w, h2, fun _ _ => h1⟩
      · obtain ⟨w, hw⟩ := exists_mfderiv_single
          ((F.isStage i).isCompactSide.regular x hx.2) c
        exact ⟨w, hw, fun _ h' => absurd h' h⟩
  refine ⟨f, hf, hfi, hfE, hfs.trans ?_⟩
  rw [hEb]
  ext x
  refine ⟨?_, fun hx => ⟨⟨x, hx.1.ge, hx.2⟩, ⟨(), hx.1⟩, rfl⟩⟩
  rintro ⟨y, ⟨-, hy⟩, rfl⟩
  exact ⟨hy, y.2.2⟩

/-- If no disc reaches a core, its part in the piece is a retract, over its open part, of the
manifold less a point of the mouth. -/
private theorem exists_retraction_compl_point
    (hno : ∀ x ∈ discSet P F.core F.disc, F.core i x ≠ 0) :
    ∃ (p : N) (r : C(({p}ᶜ : Set N), {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x})),
      P.height p = 0 ∧
        ∀ x : ({p}ᶜ : Set N), 0 < P.height x.1 → 0 < F.core i x.1 → (r x : N) = x := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have := Manifold.metrizableSpace (𝓡 3) N
  have hh := P.continuous_height
  have hk := F.continuous_core i
  obtain ⟨a, b, ha, hb, hbM, hab, hM⟩ := F.exists_mouth_map i
  obtain ⟨f, hf, hfi, hfE, hfs⟩ := F.exists_edge_disc i hno
  set E : Set N := {x | 0 ≤ P.height x ∧ F.core i x = 0}
  have hdi : ContinuousOn (invFunOn f (closedBall 0 1)) E :=
    hfE ▸ continuousOn_invFunOn (isCompact_closedBall _ _) hf hfi
  set di := invFunOn f (closedBall 0 1)
  have hdiE : ∀ {x}, x ∈ E → f (di x) = x ∧ ‖di x‖ ≤ 1 := fun {x} hx =>
    ⟨invFunOn_eq (hfE.ge hx), mem_closedBall_zero_iff.1 (invFunOn_mem (hfE.ge hx))⟩
  have hdis : ∀ {x}, x ∈ E → P.height x = 0 → ‖di x‖ = 1 := fun {x} hx h0 => by
    obtain ⟨z, hz, rfl⟩ := hfs.ge ⟨h0, hx.2⟩
    rw [show di (f z) = z from hfi.leftInvOn_invFunOn (sphere_subset_closedBall hz)]
    exact mem_sphere_zero_iff_norm.1 hz
  set p := b 0
  set U : Set N := {p}ᶜ
  have hane : ∀ x : U, P.height x.1 = 0 → 0 ≤ F.core i x.1 → a x.1 ≠ 0 := fun x h0 hk0 h =>
    x.2 ((hM x h0 hk0).1.symm.trans (congrArg b h))
  -- the sphere less the point, read in the plane
  let σ : U → ℂ := fun x => ‖a x.1‖⁻¹ • di (b (‖a x.1‖⁻¹ • a x.1))
  have hunit : ∀ x : U, P.height x.1 = 0 → 0 ≤ F.core i x.1 →
      ‖‖a x.1‖⁻¹ • a x.1‖ = 1 := fun x h0 hk0 => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hane x h0 hk0))]
  have hσE : ∀ x : U, P.height x.1 = 0 → 0 ≤ F.core i x.1 →
      b (‖a x.1‖⁻¹ • a x.1) ∈ E ∧ P.height (b (‖a x.1‖⁻¹ • a x.1)) = 0 := fun x h0 hk0 => by
    have hn := hunit x h0 hk0
    refine ⟨⟨(hbM _).1.ge, ((hM _ (hbM _).1 (hbM _).2).2.2).2 ?_⟩, (hbM _).1⟩
    rw [hab _ hn.le, hn]
  let S : Set U := {x | P.height x.1 = 0 ∧ 0 ≤ F.core i x.1 ∨ F.core i x.1 = 0 ∧ 0 ≤ P.height x.1}
  let B₁ : Set U := {x | P.height x.1 = 0 ∧ 0 ≤ F.core i x.1}
  let B₂ : Set U := {x | F.core i x.1 = 0 ∧ 0 ≤ P.height x.1}
  have hc : Continuous (Subtype.val : U → N) := continuous_subtype_val
  have hB₁ : IsClosed B₁ :=
    (isClosed_eq (hh.comp hc) continuous_const).inter (isClosed_le continuous_const (hk.comp hc))
  have hB₂ : IsClosed B₂ :=
    (isClosed_eq (hk.comp hc) continuous_const).inter (isClosed_le continuous_const (hh.comp hc))
  let κ : U → ℂ := fun x => if F.core i x.1 = 0 then di x.1 else σ x
  have hκ₁ : ContinuousOn κ B₁ := by
    have hn : ContinuousOn (fun x : U => ‖a x.1‖⁻¹) B₁ :=
      (ha.comp hc).norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 (hane x hx.1 hx.2)
    refine ContinuousOn.congr (f := σ) (hn.smul (hdi.comp (hb.comp_continuousOn
      (hn.smul (ha.comp hc).continuousOn)) fun x hx => (hσE x hx.1 hx.2).1)) fun x hx => ?_
    show (if _ then _ else _) = _
    split_ifs with h0
    · obtain ⟨h1, -, h2⟩ := hM x hx.1 hx.2
      simp only [σ, h2.1 h0, inv_one, one_smul, h1]
    · rfl
  have hκ₂ : ContinuousOn κ B₂ :=
    (hdi.comp hc.continuousOn fun x hx => ⟨hx.2, hx.1⟩).congr fun x hx => if_pos hx.1
  have hS : IsClosed S := hB₁.union hB₂
  obtain ⟨τ, hτ⟩ := ContinuousMap.exists_restrict_eq hS
    ⟨S.domRestrict κ, (hκ₁.union_of_isClosed hκ₂ hB₁ hB₂).domRestrict⟩
  -- back to the sphere
  let f' : ℂ → N := fun z => f (Chartwise.discRetraction z)
  have hf' : Continuous f' :=
    hf.comp_continuous Chartwise.continuous_discRetraction Chartwise.discRetraction_mem
  have hf'E : ∀ z, f' z ∈ E := fun z => hfE.le (mem_image_of_mem f (Chartwise.discRetraction_mem z))
  let g : ℂ → N := fun z => if ‖z‖ ≤ 1 then f' z else b (‖z‖⁻¹ • a (f' z))
  have hg : Continuous g := by
    refine continuous_if_le continuous_norm continuous_const hf'.continuousOn
      (hb.comp_continuousOn ((continuous_norm.continuousOn.inv₀ fun z hz => ?_).smul
        (ha.comp hf').continuousOn)) fun z hz => ?_
    · exact (zero_lt_one.trans_le hz).ne'
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
      have hf'z : f' z = f z := congrArg f
        (Chartwise.discRetraction_of_mem (sphere_subset_closedBall hzs))
      have h0 := hfs.le (mem_image_of_mem f hzs)
      rw [hf'z, hz, inv_one, one_smul, (hM _ h0.1 h0.2.ge).1]
  have hgH : ∀ z, 0 ≤ P.height (g z) ∧ 0 ≤ F.core i (g z) := fun z => by
    simp only [g]
    split_ifs
    exacts [⟨(hf'E z).1, (hf'E z).2.ge⟩, ⟨(hbM _).1.ge, (hbM _).2⟩]
  have hgκ : ∀ x ∈ S, g (κ x) = x := fun x hx => by
    by_cases h0 : F.core i x.1 = 0
    · have hxE : x.1 ∈ E := ⟨hx.elim (·.1.ge) (·.2), h0⟩
      obtain ⟨h1, h2⟩ := hdiE hxE
      simp only [κ, g, if_pos h0, if_pos h2, f', Chartwise.discRetraction_of_mem
        (mem_closedBall_zero_iff.2 h2), h1]
    · obtain ⟨h1, h2⟩ : P.height x.1 = 0 ∧ 0 ≤ F.core i x.1 := hx.resolve_right fun h => h0 h.1
      obtain ⟨hba, hle, hiff⟩ := hM x h1 h2
      have hlt : ‖a x.1‖ < 1 := hle.lt_of_ne fun h => h0 (hiff.2 h)
      have hρ : 0 < ‖a x.1‖ := norm_pos_iff.2 (hane x h1 h2)
      obtain ⟨hwE, hw0⟩ := hσE x h1 h2
      set u := di (b (‖a x.1‖⁻¹ • a x.1))
      have hu : ‖u‖ = 1 := hdis hwE hw0
      have hn : ‖σ x‖ = ‖a x.1‖⁻¹ := by
        show ‖‖a x.1‖⁻¹ • u‖ = _
        rw [norm_smul, hu, mul_one, norm_inv, norm_norm]
      have hgt : 1 < ‖σ x‖ := by rw [hn]; exact (one_lt_inv₀ hρ).2 hlt
      simp only [κ, g, if_neg h0, if_neg hgt.not_ge, f']
      rw [show Chartwise.discRetraction (σ x) = u by
        rw [Chartwise.discRetraction, max_eq_right hgt.le, hn, inv_inv]
        exact smul_inv_smul₀ hρ.ne' u, (hdiE hwE).1,
        hab _ (hunit x h1 h2).le, hn, inv_inv, smul_inv_smul₀ hρ.ne', hba]
  let H : Set U := {x | 0 ≤ P.height x.1 ∧ 0 ≤ F.core i x.1}
  let H' : Set U := {x | P.height x.1 ≤ 0 ∨ F.core i x.1 ≤ 0}
  let r : U → N := fun x => if x ∈ H then x else g (τ x)
  have hrS : ∀ x ∈ H ∩ H', x.1 = g (τ x) := fun x ⟨⟨h1, h2⟩, h⟩ => by
    have hxS : x ∈ S := h.imp (fun h => ⟨le_antisymm h h1, h2⟩) fun h => ⟨le_antisymm h h2, h1⟩
    rw [show τ x = κ x from DFunLike.congr_fun hτ (⟨x, hxS⟩ : S), hgκ x hxS]
  have hr : Continuous r := by
    refine continuousOn_univ.1 ?_
    rw [show (univ : Set U) = H ∪ H' from (eq_univ_of_forall fun x => ?_).symm]
    · refine ContinuousOn.union_of_isClosed (hc.continuousOn.congr fun x hx => if_pos hx)
        ((hg.comp τ.continuous).continuousOn.congr fun x hx => ?_)
        ((isClosed_le continuous_const (hh.comp hc)).inter
          (isClosed_le continuous_const (hk.comp hc)))
        ((isClosed_le (hh.comp hc) continuous_const).union
          (isClosed_le (hk.comp hc) continuous_const))
      show (if _ then _ else _) = _
      split_ifs with h
      exacts [hrS x ⟨h, hx⟩, rfl]
    · rcases le_total 0 (P.height x.1) with h | h
      · exact (le_total 0 (F.core i x.1)).imp (fun h' => ⟨h, h'⟩) fun h' => .inr h'
      · exact .inr (.inl h)
  have hrC : ∀ x, r x ∈ {y | 0 ≤ P.height y ∧ 0 ≤ F.core i y} := fun x => by
    simp only [r]
    split_ifs with h
    exacts [h, hgH _]
  exact ⟨p, ⟨fun x => ⟨r x, hrC x⟩, hr.subtype_mk hrC⟩, (hbM 0).1,
    fun x h1 h2 => if_pos (show x ∈ H from ⟨h1.le, h2.le⟩)⟩

/-- In a simply connected manifold some disc reaches each core of a frame. -/
theorem exists_mem_discSet_core_eq_zero [SimplyConnectedSpace N] :
    ∃ x ∈ discSet P F.core F.disc, F.core i x = 0 := by
  by_contra! hno
  obtain ⟨p, r, hp, hr⟩ := F.exists_retraction_compl_point i hno
  obtain ⟨Φ, hΦ, hΦ0, hΦh, -, hΦk, -⟩ := F.exists_coreFlow
  obtain ⟨Ψ, hΨ, hΨ0, hΨmono, hΨh, hΨk⟩ := F.exists_edgeFlow
  obtain ⟨f, hf, hfC, hno'⟩ := F.exists_loop i
  have hS : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  have hfc : Continuous fun u : Circle => f u := hf.comp_continuous continuous_subtype_val hS
  let m : ℝ × N → N := fun q => Ψ q.1 (Φ q.1 q.2)
  have hm : Continuous m := hΨ.comp (continuous_fst.prodMk hΦ)
  have hΦ' : ∀ t x, 0 ≤ P.height x → 0 ≤ P.height (Φ t x) := fun t x hx => by
    rcases hx.eq_or_lt with h | h
    exacts [((hΦh t x).2.2 h.symm).ge, ((hΦh t x).1.2 h).le]
  have hmP : ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ P.height x → 0 ≤ P.height (m (t, x)) :=
    fun t ht x hx => (hΦ' t x hx).trans (hΨmono _ _ ht)
  have hm1 : ∀ u : Circle, 0 < P.height (m (1, f u)) ∧ 0 < F.core i (m (1, f u)) := fun u =>
    ⟨hΨh _ _ one_pos (hΦ' _ _ (hfC (hS u)).1),
      (hΨk i _ _).2.1 (hΦk i 1 _ one_pos (hfC (hS u)).2)⟩
  have hmc : Continuous fun u : Circle => m (1, f u) := hm.comp (continuous_const.prodMk hfc)
  let γ : C(Circle, P.side) := ⟨fun u => ⟨f u, (hfC (hS u)).1⟩, hfc.subtype_mk _⟩
  let γ' : C(Circle, P.side) := ⟨fun u => ⟨m (1, f u), (hm1 u).1.le⟩, hmc.subtype_mk _⟩
  have hhom : γ.Homotopic γ' := ⟨{
    toFun := fun q => ⟨m (q.1, f q.2), hmP _ q.1.2.1 _ (hfC (hS q.2)).1⟩
    continuous_toFun := (hm.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hfc.comp continuous_snd))).subtype_mk _
    map_zero_left := fun u => Subtype.ext (by simp [m, hΦ0, hΨ0, γ])
    map_one_left := fun u => rfl }⟩
  -- a loop that misses a point is null-homotopic off it
  let U : Set N := {p}ᶜ
  have hE3 : 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  let e := chartAt (EuclideanSpace ℝ (Fin 3)) p
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (e.open_target.mem_nhds (e.map_source (mem_chart_source _ p)))
  let c := (OpenPartialHomeomorph.univBall (e p) ε).trans e.symm
  have hcs : c.source = univ := eq_univ_of_forall fun v => by
    refine ⟨by simp, hball ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target (e p) hε]
    exact (OpenPartialHomeomorph.univBall (e p) ε).map_source (by simp)
  have hc0 : c 0 = p := by simp [c, e]
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1
    (hU.isConnected_iff_isPathConnected.1 ⟨⟨_, fun h => (hm1 1).1.ne'
      ((congrArg P.height (h : m (1, f (1 : Circle)) = p)).trans hp)⟩, by
      rw [show U = univ \ {p} from compl_eq_univ_sdiff _]
      exact isPreconnected_diff_singleton (E := EuclideanSpace ℝ (Fin 3))
        (by rw [← Module.finrank_eq_rank]; exact_mod_cast
          (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)) isOpen_univ
        isPreconnected_univ p⟩)
  let γU : C(Circle, U) :=
    ⟨fun u => ⟨m (1, f u), fun h => (hm1 u).1.ne' ((congrArg P.height h).trans hp)⟩,
      hmc.subtype_mk _⟩
  have hinj := (bijective_map_compl_singleton hE3 (c.isOpenEmbedding hcs) hU (by rw [hc0])
    (fun x hx => by
      obtain ⟨W, hW, hxW, hWU, hsc⟩ := exists_simplyConnected_nhds x U (hU.mem_nhds hx)
      exact ⟨W, hWU, hW, hxW, hsc⟩) (γU 1)).1
  have hnull : γU.Nullhomotopic := nullhomotopic_of_injective
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, N)) γU hinj
    (nullhomotopic_of_simplyConnectedSpace _)
  let ι : C({x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}, P.side) :=
    ⟨fun y => ⟨y, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hγ' : γ'.Nullhomotopic := by
    rw [show γ' = (ι.comp r).comp γU from
      ContinuousMap.ext fun u => Subtype.ext
        (show (γU u : N) = r (γU u) from (hr (γU u) (hm1 u).1 (hm1 u).2).symm)]
    exact hnull.comp_right _
  obtain ⟨c₀, hc₀⟩ := hγ'
  obtain ⟨g, hg, hgS, hge⟩ := Chartwise.exists_disc_of_nullhomotopic γ ⟨c₀, hhom.trans hc₀⟩
  exact hno' ⟨g, hg, hgS, fun v hv => hge ⟨v, mem_sphere_zero_iff_norm.2 (by simpa using hv)⟩⟩

end Canon.Sutured.Frame

end
