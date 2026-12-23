/-
Diffeomorphisms of a surface that are the identity on discs, and isotopies that fix the discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Isotopy
import Canon.Lemmas.Surface.MarkedIsotopy.Implant

/-!
# From homotopies off the centres of discs to isotopies that fix the discs

Let `φ` be a diffeomorphism of a compact oriented surface that is the identity on finitely many
disjoint discs, and let a homotopy lead from the identity to `φ` that keeps the boundary and the
complement of the centres. If the points of the unit circles run through null-homotopic loops off
the centres, then `φ` is smoothly isotopic to the identity relative to the discs, as long as every
component of the surface has boundary or a disc.

## Main results

* `Surface.mem_isotopyGroup_of_discs`.
-/

open Set Function Filter Topology Metric Manifold
open StableMappingClass.EarleEells StatementNotions.OpenModuli
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S] {ι : Type*} [Finite ι] {e : ι → ℂ → S}

/-- **Isotopies that fix discs.** -/
theorem mem_isotopyGroup_of_discs (o : Manifold.Orientation (𝓡∂ 2) S)
    (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (e i)) (hinj : ∀ i, Injective (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hb : ∀ x : S, (connectedComponent x ∩
      ((𝓡∂ 2).boundary S ∪ range fun i => e i 0)).Nonempty)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hφ : ∀ i, ∀ z ∈ ball (0 : ℂ) 2, φ (e i z) = e i z)
    {F : I × S → S} (hF : Continuous F) (h0 : ∀ x, F (0, x) = x) (h1 : ∀ x, F (1, x) = φ x)
    (hFb : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, F (t, x) ∈ (𝓡∂ 2).boundary S)
    (hFc : ∀ t, ∀ x ∉ range fun i => e i 0, F (t, x) ∉ range fun i => e i 0)
    (htrack : ∀ i, ∀ z ∈ sphere (0 : ℂ) 1, ∃ G : C(I × I, S), (∀ t, G (0, t) = F (t, e i z)) ∧
      (∀ t, G (1, t) = e i z) ∧ (∀ s, G (s, 0) = e i z ∧ G (s, 1) = e i z) ∧
      ∀ w, G w ∉ range fun i => e i 0) :
    φ.toEquiv ∈ isotopyGroup (𝓡∂ 2) ((⋃ i, e i '' ball 0 1) ∪
      {b | b ∈ (𝓡∂ 2).boundary S ∧ ∀ t, F (t, b) = b}) := by
  classical
  obtain ⟨_, _, hval, hbij, hbd, hlift⟩ := exists_manifold_discComplement he hinj hd
  obtain ⟨r, hr, hrL, hrid⟩ := exists_retraction_discComplement he hinj hd
  have := isCompact_iff_compactSpace.1 (isClosed_discComplement he).isCompact
  -- the diffeomorphism and the boundary of what is left
  have hfix : ∀ x ∉ discComplement e, φ x = x := fun x hx => by
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
    exact hφ i z (ball_subset_ball one_le_two hz)
  have hφL : ∀ x, φ x ∈ discComplement e ↔ x ∈ discComplement e := fun x =>
    ⟨fun h => by_contra fun hx => hx (hfix x hx ▸ h), fun h => by_contra fun hx =>
      hx ((φ.injective (hfix _ hx)).symm ▸ h)⟩
  have hint : ∀ i z, e i z ∉ (𝓡∂ 2).boundary S := fun i z =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((he i z).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  have hbL : ∀ x ∈ (𝓡∂ 2).boundary S, x ∈ discComplement e := fun x hx h => by
    obtain ⟨i, z, -, rfl⟩ := mem_iUnion.1 h
    exact hint i z hx
  have hcL : ∀ x ∈ discComplement e, x ∉ range fun i => e i 0 := by
    rintro _ hx ⟨i, rfl⟩
    exact hx (mem_iUnion.2 ⟨i, 0, mem_ball_self one_pos, rfl⟩)
  let φL : discComplement e ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ discComplement e :=
    { toFun := fun x => ⟨φ x, (hφL x).2 x.2⟩
      invFun := fun x => ⟨φ.symm x, (hφL _).1 (by rw [φ.apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (φ.apply_symm_apply x)
      contMDiff_toFun := fun x => hlift ((φ.contMDiff.comp hval) x)
      contMDiff_invFun := fun x => hlift ((φ.symm.contMDiff.comp hval) x) }
  -- the old boundary moves along the homotopy, the circles stand still
  obtain ⟨h, hhF, hhc, hh⟩ : ∃ h : I × (𝓡∂ 2).boundary (discComplement e) →
      (𝓡∂ 2).boundary (discComplement e),
      (∀ t (b : (𝓡∂ 2).boundary (discComplement e)), (b : S) ∈ (𝓡∂ 2).boundary S →
        (h (t, b) : S) = F (t, b)) ∧
      (∀ t (b : (𝓡∂ 2).boundary (discComplement e)), (b : S) ∉ (𝓡∂ 2).boundary S →
        h (t, b) = b) ∧ Continuous h := by
    let h' : I × (𝓡∂ 2).boundary (discComplement e) → S := fun w =>
      if (w.2 : S) ∈ (𝓡∂ 2).boundary S then F (w.1, w.2) else w.2
    have hex : ∀ w, ∃ y : (𝓡∂ 2).boundary (discComplement e), (y : S) = h' w :=
      fun w => by
        by_cases hw : (w.2 : S) ∈ (𝓡∂ 2).boundary S
        · have h1 := hFb w.1 _ hw
          exact ⟨⟨⟨_, hbL _ h1⟩, (hbd _).2 (Or.inl h1)⟩, (if_pos hw).symm⟩
        · exact ⟨w.2, (if_neg hw).symm⟩
    choose h hh using hex
    have hcl : IsClopen {w : I × (𝓡∂ 2).boundary (discComplement e) |
        (w.2 : S) ∈ (𝓡∂ 2).boundary S} := by
      have hv : Continuous fun w : I × (𝓡∂ 2).boundary (discComplement e) =>
          (w.2 : S) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      refine ⟨((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).preimage hv, ?_⟩
      have hc : IsClosed (⋃ i, e i '' sphere 0 1) := isClosed_iUnion_of_finite fun i =>
        ((isCompact_sphere 0 1).image (he i).contMDiff.continuous).isClosed
      convert hc.isOpen_compl.preimage hv using 1
      ext w
      refine ⟨fun hw hw' => ?_, fun hw => ((hbd _).1 w.2.2).resolve_right hw⟩
      obtain ⟨i, z, -, hz⟩ := mem_iUnion.1 hw'
      exact hint i z (hz ▸ hw)
    refine ⟨h, fun t b hbS => (hh (t, b)).trans (if_pos hbS),
      fun t b hbS => Subtype.ext (Subtype.ext ((hh (t, b)).trans (if_neg hbS))), ?_⟩
    rw [IsInducing.subtypeVal.continuous_iff, IsInducing.subtypeVal.continuous_iff]
    refine Continuous.congr (f := h') ?_ fun w => (hh w).symm
    refine Continuous.if (fun w hw => ?_) (hF.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    rw [hcl.frontier_eq] at hw
    exact absurd hw (notMem_empty w)
  obtain ⟨N, hN0, hN1, hNG, hNfix, hNX⟩ := exists_straightening
    (o.comap Subtype.val (hval.of_le (by simp)) hbij) φL hh
    (fun b => by
      by_cases hbS : (b : S) ∈ (𝓡∂ 2).boundary S
      · exact Subtype.ext (Subtype.ext ((hhF 0 b hbS).trans (h0 b)))
      · exact hhc 0 b hbS)
    (fun b => by
      by_cases hbS : (b : S) ∈ (𝓡∂ 2).boundary S
      · exact Subtype.ext ((hhF 1 b hbS).trans (h1 b))
      · obtain ⟨i, z, hz, hzb⟩ := mem_iUnion.1 (((hbd b).1 b.2).resolve_left hbS)
        rw [hhc 1 b hbS]
        refine Subtype.ext ?_
        show (b : S) = φ b
        rw [← hzb, hφ i z (sphere_subset_closedBall.trans (closedBall_subset_ball one_lt_two) hz)])
  -- the homotopy, pushed off the discs, shows that the paths are kept
  let k : I × (𝓡∂ 2).boundary (discComplement e) → discComplement e := fun w =>
    ⟨r (F (w.1, w.2)), hrL _ (hFc _ _ (hcL _ (w.2 : discComplement e).2))⟩
  have hkeep : KeepsPaths (φL.trans (member N 1)).toHomeomorph := by
    refine keepsPaths_of_motion (h := k) (fun x y p => ?_) hN0 fun b => ?_
    · refine ⟨⟨fun w => ⟨r (F (w.1, p w.2)), hrL _ (hFc _ _ (hcL _ (p w.2).2))⟩,
        (hr.comp_continuous (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp
          (p.continuous.comp continuous_snd)))) fun w => hFc _ _ (hcL _ (p w.2).2)).subtype_mk _⟩,
        fun u => Subtype.ext ?_, fun u => Subtype.ext ?_, fun t => Subtype.ext ?_,
        fun t => Subtype.ext ?_⟩
      · show r (F (0, p u)) = p u
        rw [h0, hrid _ (p u).2]
      · show r (F (1, p u)) = φ (p u)
        rw [h1, hrid _ ((hφL _).2 (p u).2)]
      · show r (F (t, p 0)) = r (F (t, x))
        rw [p.source]
      · show r (F (t, p 1)) = r (F (t, y))
        rw [p.target]
    · by_cases hbS : (b : S) ∈ (𝓡∂ 2).boundary S
      · obtain ⟨G, hG0, hG⟩ := hNG b
        refine ⟨G, fun t => (hG0 t).trans (congrArg (fun y => N.toFun (t, y)) (Subtype.ext ?_)), hG⟩
        show (h (t, b) : S) = r (F (t, b))
        rw [hhF t b hbS, hrid _ (hbL _ (hFb t _ hbS))]
      · obtain ⟨i, z, hz, hzb⟩ := mem_iUnion.1 (((hbd b).1 b.2).resolve_left hbS)
        obtain ⟨G, hG0, hG1, hGe, hGc⟩ := htrack i z hz
        have hstay : ∀ (t : I) w, G w = e i z →
            N.toFun (t, ⟨r (G w), hrL _ (hGc w)⟩) = b := fun t w hw => by
          rw [← hNfix b (fun t => hhc t b hbS) t]
          refine congrArg (fun y => N.toFun (t, y)) (Subtype.ext ?_)
          show r (G w) = b
          rw [hw, hzb, hrid _ (b : discComplement e).2]
        refine ⟨⟨fun w => N.toFun (w.2, ⟨r (G w), hrL _ (hGc w)⟩), N.contMDiff_toFun.continuous.comp
          ((continuous_subtype_val.comp continuous_snd).prodMk
            ((hr.comp_continuous G.continuous hGc).subtype_mk _))⟩, fun t => ?_,
          fun t => hstay t (1, t) (hG1 t), fun s => ⟨hstay 0 (s, 0) (hGe s).1,
            hstay 1 (s, 1) (hGe s).2⟩⟩
        refine congrArg (fun y => N.toFun (t, y)) (Subtype.ext ?_)
        show r (G (0, t)) = r (F (t, b))
        rw [hG0, hzb]
  obtain ⟨W, hW, hbW, K, hK0, hK1, hKW⟩ := hkeep.exists_mem_isotopyGroup
    (o.comap Subtype.val (hval.of_le (by simp)) hbij)
    (nonempty_component_inter_boundary he hbd hb) hN1
  have hA : ∀ t x, (N.symm.mul K).toFun (t, x) = N.invFun (t, K.toFun (t, x)) := fun _ _ => rfl
  -- the isotopy of what is left is the identity near the circles
  obtain ⟨B, hB, hBoff⟩ := exists_move_of_discComplement he hval hbij hbd (N.symm.mul K)
    fun x hx => by
      have hxb : x ∈ (𝓡∂ 2).boundary (discComplement e) := (hbd x).2 (Or.inr hx)
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hx
      have hO : Subtype.val ⁻¹' (e i '' ball 0 2) ∈ 𝓝 x :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (((he i).isLocalHomeomorph.isOpenMap _ isOpen_ball).mem_nhds
            ⟨z, sphere_subset_closedBall.trans (closedBall_subset_ball one_lt_two) hz, hzx⟩)
      filter_upwards [hW.mem_nhds (hbW hxb), hNX x hxb (by
        filter_upwards [hO] with y hy
        obtain ⟨w, hw, hwy⟩ := hy
        refine ⟨Subtype.ext ?_, fun hyb t => hhc t _ (hwy ▸ hint i w)⟩
        show φ y = y
        rw [← hwy, hφ i w hw])] with y hyW hyN t
      rw [hA, hKW t y hyW, invFun_eq_of_toFun_eq N (hyN t)]
  refine ⟨B, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · by_cases hx : x ∈ discComplement e
    · rw [hB 0 ⟨x, hx⟩, hA, hK0, invFun_eq_of_toFun_eq N (hN0 _)]
    · exact hBoff 0 x hx
  · by_cases hx : x ∈ discComplement e
    · rw [hB 1 ⟨x, hx⟩, hA, hK1]
      exact congrArg Subtype.val (N.left_inv 1 (φL ⟨x, hx⟩))
    · exact (hBoff 1 x hx).trans (hfix x hx).symm
  · rcases hx with hx | ⟨hxb, hxF⟩
    · exact hBoff t x (not_not.2 hx)
    · have hxL : (⟨x, hbL x hxb⟩ : discComplement e) ∈ (𝓡∂ 2).boundary (discComplement e) :=
        (hbd _).2 (Or.inl hxb)
      have hN : N.toFun (t, ⟨x, hbL x hxb⟩) = ⟨x, hbL x hxb⟩ :=
        hNfix ⟨⟨x, hbL x hxb⟩, hxL⟩ (fun t => Subtype.ext (Subtype.ext
          ((hhF t ⟨⟨x, hbL x hxb⟩, hxL⟩ hxb).trans (hxF t)))) t
      rw [hB t ⟨x, hbL x hxb⟩, hA, hKW t _ (hbW hxL), invFun_eq_of_toFun_eq N hN]

end Surface
