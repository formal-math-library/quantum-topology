import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Closure
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.LoopDiscs
import Canon.Other.Proofs.Lemmas.Topology.LoopsFromSide

/-!
# Loops in the closure of a pocket

The pocket is near each point of its closure one connected part, and loops in it bound discs in the
open cut. So a loop in its closure, also one that runs along the edge and the sheet, bounds a disc
in the piece, and one off the edge is null-homotopic in the open piece.

## Main results

* `Canon.Sutured.Frame.IsPocket.exists_isPathConnected_inter`
* `Canon.Sutured.Frame.IsPocket.exists_disc_of_loop`
* `Canon.Sutured.Frame.IsPocket.homotopic_refl_of_mem_closure`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Frame.IsPocket

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include h hφ hpos

omit [SigmaCompactSpace N] in
/-- Near each point of its closure the pocket is one connected part. -/
theorem exists_isPathConnected_inter {x : N} (hx : x ∈ closure R) {V : Set N} (hV : V ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ V ∧ IsPathConnected (W ∩ R) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hφc := hφ.contMDiff.continuous
  have key : ∀ W, IsOpen W → x ∈ W → W ⊆ V → IsPreconnected (W ∩ R) →
      ∃ W ∈ 𝓝 x, W ⊆ V ∧ IsPathConnected (W ∩ R) := fun W hW hxW hWV hWR =>
    ⟨W, hW.mem_nhds hxW, hWV, (hW.inter (h.isOpen hφc)).isConnected_iff_isPathConnected.1
      ⟨mem_closure_iff.1 hx W hW hxW, hWR⟩⟩
  have hhalf : ∀ c : ℝ, Convex ℝ {a : ℝ | 0 < c * a} := fun c =>
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c)
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hxs : 0 ≤ P.height x := closure_minimal
    (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
    (isClosed_le continuous_const P.continuous_height) hx
  by_cases hxU : x ∈ P.openCut φ
  · rcases h.closure_inter_openCut hφc ⟨hx, hxU⟩ with hxR | hxK
    · obtain ⟨W, hWs, hW, hxW, hWc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
        inferInstance x _ (inter_mem hV ((h.isOpen hφc).mem_nhds hxR))
      refine key W hW hxW (fun y hy => (hWs hy).1) ?_
      rw [inter_eq_left.2 fun y hy => (hWs hy).2]
      exact hWc.isPreconnected
    · have hxS := (F.openPiece_subset φ z hxK).1
      obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box hd
        (surjective_mfderiv_of_ne_zero (F.regular x hxS))
        (inter_mem hV (h.eventually_near hφc hxK))
      refine key W hW hxW (fun y hy => (hWU hy).1) ?_
      convert (hbox _ (hhalf s)).1 using 1
      ext y
      exact and_congr_right fun hy => (hWU hy).2
  by_cases h1 : φ x = 1
  · by_cases hxK : x ∈ closure (F.openPiece φ z)
    · have hxS : x ∈ discSet P F.core F.disc :=
        closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hxK
      obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox (hφ.contMDiff_im.prodMk_space hd) hxs
        (fun _ => hpos.transverse x hxS h1) (fun h0 => hpos.transverse_edge x hxS h0 h1)
        (inter_mem hV (h.eventually_mem_iff_arc hφ hpos hxK h1))
      refine key W hW hxW (fun y hy => (hWU hy).1) ?_
      convert (hbox _ ((hhalf (-σ)).prod (hhalf s))).1 using 1
      ext y
      exact and_congr_right fun hy => (hWU hy).2.trans (and_congr_right fun _ => by simp)
    · obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox hφ.contMDiff_im hxs
        (fun _ => surjective_mfderiv_of_ne_zero (hφ.regular x hxs h1))
        (fun h0 => hφ.transverse x h0 h1)
        (inter_mem hV (h.eventually_mem_iff_sheet hφ hpos hx hxs h1 hxK))
      refine key W hW hxW (fun y hy => (hWU hy).1) ?_
      convert (hbox _ (hhalf (-σ))).1 using 1
      ext y
      exact and_congr_right fun hy => (hWU hy).2.trans (and_congr_right fun _ => by simp)
  have h0 : P.height x = 0 := le_antisymm (not_lt.1 fun h' => hxU (Piece.mem_openCut h' h1)) hxs
  by_cases hxK : x ∈ closure (F.openPiece φ z)
  · have hxS : x ∈ discSet P F.core F.disc :=
      closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hxK
    obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox hd hxs (fun hne => absurd h0 hne)
      (fun _ => F.transverse_edge x hxS h0)
      (inter_mem hV (h.eventually_mem_iff_edge_piece hφ hpos hxK h0 h1))
    refine key W hW hxW (fun y hy => (hWU hy).1) ?_
    convert (hbox _ (hhalf s)).1 using 1
    ext y
    exact and_congr_right fun hy => (hWU hy).2
  · obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box P.isCompactSide.contMDiff
      (surjective_mfderiv_of_ne_zero (P.isCompactSide.regular x h0))
      (inter_mem hV (h.eventually_mem_iff_edge hφ hx h0 h1 hxK))
    refine key W hW hxW (fun y hy => (hWU hy).1) ?_
    convert (hbox _ (convex_Ioi 0)).1 using 1
    ext y
    exact and_congr_right fun hy => (hWU hy).2

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] hpos in
/-- A loop in the pocket is null-homotopic in each set that holds the open cut. -/
private theorem homotopic_refl_of_range_subset [SimplyConnectedSpace N] {A : Set N}
    (hA : P.openCut φ ⊆ A) ⦃y : A⦄ (η : Path y y) (hη : range η ⊆ Subtype.val ⁻¹' R) :
    η.Homotopic (Path.refl y) := by
  set ℓη : ℝ → N := fun t => ((η.map continuous_subtype_val).extend ∘ Int.fract) t
  have hc : Continuous ℓη :=
    ContinuousOn.comp_fract'' (η.map continuous_subtype_val).continuous_extend.continuousOn
    (by simp)
  have hper : Periodic ℓη 1 := fun t => by simp [ℓη, comp_apply]
  obtain ⟨f, hf, hfη⟩ := exists_disc_of_simplyConnected hc hper
  have hfR : MapsTo f (sphere 0 1) R := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    have e : w = Complex.exp (2 * π * Complex.I * ((w.arg / (2 * π) : ℝ) : ℂ)) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, hw, Complex.ofReal_one, one_mul]
      congr 1
      push_cast
      field_simp
    rw [e, hfη]
    exact hη ⟨_, rfl⟩
  obtain ⟨g, hg, hgU, hgf⟩ := h.exists_disc hφ.contMDiff.continuous
    (hf.mono sphere_subset_closedBall) hfR
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let G : C(closedBall (0 : ℂ) 1, A) :=
    ⟨fun w => ⟨g w, hA (hgU w.2)⟩,
      (hg.comp_continuous continuous_subtype_val fun w => w.2).subtype_mk _⟩
  let turn : unitInterval → closedBall (0 : ℂ) 1 := fun θ =>
    ⟨Complex.exp (2 * π * Complex.I * (θ : ℝ)), mem_closedBall_zero_iff.2 (norm_exp_turn _).le⟩
  let c : Path (turn 0) (turn 0) :=
    Path.mk ⟨turn, by fun_prop⟩ rfl (Subtype.ext (by simp [turn, Complex.exp_two_pi_mul_I]))
  have he : ∀ θ : unitInterval, G (c θ) = η θ := fun θ => Subtype.ext <| by
    show g (turn θ : ℂ) = _
    rw [hgf (mem_sphere_zero_iff_norm.2 (norm_exp_turn _)), hfη]
    rcases θ.2.2.eq_or_lt with h1 | h1
    · simp [ℓη, show θ = 1 from Subtype.ext h1]
    · simp [ℓη, Int.fract_eq_self.2 ⟨θ.2.1, h1⟩]
  have hy : y = G (turn 0) := (η.source.symm.trans (he 0).symm).trans (congrArg G c.source)
  have hh := (SimplyConnectedSpace.paths_homotopic c (Path.refl _)).map G
  rw [show η = (c.map G.continuous).cast hy hy from Path.ext (funext fun θ => (he θ).symm)]
  have hh' := hh.pathCast hy hy
  convert hh' using 1
  exact Path.ext (funext fun _ => hy)

omit [SigmaCompactSpace N] in
/-- A loop in the closure of the pocket off the edge is null-homotopic in the open piece. -/
theorem homotopic_refl_of_mem_closure [SimplyConnectedSpace N] {y : {v | 0 < P.height v}}
    (η : Path y y) (hη : ∀ t, (η t : N) ∈ closure R) : η.Homotopic (Path.refl y) := by
  have hX : IsOpen {v | 0 < P.height v} := isOpen_lt continuous_const P.continuous_height
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := hX.locallyPathConnectedSpace
  refine homotopic_refl_of_localSide (h.homotopic_refl_of_range_subset hφ
    (A := {v | 0 < P.height v}) fun v hv => Piece.pos_of_mem_openCut hv) η ?_ fun x _ => ?_
  · rintro x ⟨t, rfl⟩ V hV
    rw [nhds_subtype, mem_comap] at hV
    obtain ⟨V', hV', hVV⟩ := hV
    obtain ⟨W, hW, hWV, hWR⟩ := h.exists_isPathConnected_inter hφ hpos (hη t) hV'
    refine ⟨Subtype.val ⁻¹' W, by rw [nhds_subtype]; exact preimage_mem_comap hW,
      (preimage_mono hWV).trans hVV, ?_⟩
    rw [← preimage_inter]
    refine (IsEmbedding.subtypeVal.isInducing.isPathConnected_iff).2 ?_
    rwa [image_preimage_eq_of_subset]
    exact fun v hv => ⟨⟨v, Piece.pos_of_mem_openCut (h.subset hv.2).1⟩, rfl⟩
  · obtain ⟨B, hBX, hB, hxB, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 3) (x : N) _
      (hX.mem_nhds x.2)
    refine ⟨Subtype.val ⁻¹' B, (hB.preimage continuous_subtype_val).mem_nhds hxB,
      fun u v p q hp hq => ?_⟩
    have := hs.simplyConnectedSpace
    let p' : Path (⟨u, by simpa using hp ⟨0, rfl⟩⟩ : B) ⟨v, by simpa using hp ⟨1, rfl⟩⟩ :=
      { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
        source' := Subtype.ext (congrArg Subtype.val p.source :)
        target' := Subtype.ext (congrArg Subtype.val p.target :) }
    let q' : Path (⟨u, by simpa using hp ⟨0, rfl⟩⟩ : B) ⟨v, by simpa using hp ⟨1, rfl⟩⟩ :=
      { toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
        source' := Subtype.ext (congrArg Subtype.val q.source :)
        target' := Subtype.ext (congrArg Subtype.val q.target :) }
    exact (SimplyConnectedSpace.paths_homotopic p' q').map
      ⟨Set.inclusion hBX, continuous_inclusion _⟩

omit [SigmaCompactSpace N] in
/-- A loop in the closure of the pocket bounds a disc in the piece. -/
theorem exists_disc_of_loop [SimplyConnectedSpace N] {ℓ : ℝ → N} (hℓ : Continuous ℓ)
    (hp : Periodic ℓ 1) (hℓR : ∀ t, ℓ t ∈ closure R) :
    ∃ D : ℂ → N, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) P.side ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = ℓ t := by
  have := P.isCompactSide.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace P.side := this
  have hRs : closure R ⊆ P.side := closure_minimal
    (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
    (isClosed_le continuous_const P.continuous_height)
  let ℓ' : ℝ → P.side := fun t => ⟨ℓ t, hRs (hℓR t)⟩
  have hℓ' : Continuous ℓ' := hℓ.subtype_mk _
  have hp' : Periodic ℓ' 1 := fun t => Subtype.ext (hp t)
  have h10 : ℓ' 1 = ℓ' 0 := by simpa using hp' 0
  obtain ⟨cs, -⟩ := P.isCompactSide.exists_sideManifold
  let : ChartedSpace (EuclideanHalfSpace 3) P.side := cs
  obtain ⟨K⟩ := homotopic_refl_of_localSide (h.homotopic_refl_of_range_subset hφ
      (A := P.side) fun v hv => (Piece.pos_of_mem_openCut hv).le)
    (Path.mk ⟨fun θ : unitInterval => ℓ' θ, hℓ'.comp continuous_subtype_val⟩ rfl
      (by simpa using h10) :
      Path (ℓ' 0) (ℓ' 0))
    (by
      rintro x ⟨θ, rfl⟩ V hV
      rw [nhds_subtype, mem_comap] at hV
      obtain ⟨V', hV', hVV⟩ := hV
      obtain ⟨W, hW, hWV, hWR⟩ := h.exists_isPathConnected_inter hφ hpos (hℓR θ) hV'
      refine ⟨Subtype.val ⁻¹' W, by rw [nhds_subtype]; exact preimage_mem_comap hW,
        (preimage_mono hWV).trans hVV, ?_⟩
      rw [← preimage_inter]
      refine (IsEmbedding.subtypeVal.isInducing.isPathConnected_iff).2 ?_
      rwa [image_preimage_eq_of_subset]
      exact (inter_subset_right.trans subset_closure).trans (hRs.trans Subtype.range_coe.superset))
    (fun x _ => by
      obtain ⟨B, -, hB, hxB, hs⟩ :=
        exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) x univ univ_mem
      refine ⟨B, hB.mem_nhds hxB, fun u v p q hp hq => ?_⟩
      have := hs.simplyConnectedSpace
      let p' : Path (⟨u, p.source ▸ hp ⟨0, rfl⟩⟩ : B) ⟨v, p.target ▸ hp ⟨1, rfl⟩⟩ :=
        { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
          source' := Subtype.ext p.source
          target' := Subtype.ext p.target }
      let q' : Path (⟨u, p.source ▸ hp ⟨0, rfl⟩⟩ : B) ⟨v, p.target ▸ hp ⟨1, rfl⟩⟩ :=
        { toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
          source' := Subtype.ext q.source
          target' := Subtype.ext q.target }
      exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨_, continuous_subtype_val⟩)
  obtain ⟨D, hD, -, hDt⟩ := exists_loopDisc_of_square (s := univ)
    ⟨fun q => K (unitInterval.symm q.1, q.2), by fun_prop⟩ (fun θ => by simp) (fun ρ => by simp)
    (fun _ => mem_univ _) hp' (fun θ => by simp)
  exact ⟨fun w => D w, continuous_subtype_val.comp_continuousOn hD, fun w _ => (D w).2,
    fun t => congrArg Subtype.val (hDt t)⟩

end Canon.Sutured.Frame.IsPocket

end
