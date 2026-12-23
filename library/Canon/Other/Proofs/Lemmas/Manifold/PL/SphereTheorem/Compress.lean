import Canon.Other.Proofs.Lemmas.Manifold.PL.CollarLevel
import Canon.Other.Proofs.Lemmas.Manifold.PL.CutAlongDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopTheorem
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.CompressUpstairs
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.LevelTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Side
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SlabExterior

/-!
# Compressing a separating surface

A separating surface which is not injective on fundamental groups bounds, on one side, an embedded
disc with essential rim. Cutting along it gives a separating surface of larger Euler
characteristic; as this is at most two, some separating surface is injective on fundamental groups.
-/

open Set Topology Geometry
open scoped Manifold

namespace Canon.SphereTheorem

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsPLManifold (𝓡∂ 3) M] {X : Type*} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : X → M} {K : SimplicialComplex ℝ E} {ρ : E → M}
  {P : E → ℝ} {S : Set E} {h : X → ℝ} {η : ℝ}

/-- A singular disc whose rim is moved by a homotopy is one for the moved rim. -/
theorem exists_continuousOn_plBall {Y : Type*} [TopologicalSpace Y] {f : (Fin 2 → ℝ) → Y}
    (hf : Continuous f) {G : ℝ × plSphere 1 → Y} (hG : Continuous G)
    (hG1 : ∀ w : plSphere 1, G (1, w) = f w) {C : Set Y}
    (hfC : ∀ w ∈ plBall 2, f w ∈ C) (hGC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, G (t, w) ∈ C) :
    ∃ g, ContinuousOn g (plBall 2) ∧ MapsTo g (plBall 2) C ∧
      ∀ w : plSphere 1, g w = G (0, w) := by
  classical
  have hsph : ∀ {w : Fin 2 → ℝ}, w ≠ 0 → ‖w‖⁻¹ • w ∈ plSphere 1 := fun {w} hw ↦ by
    have hn : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm hw
    have hball : ‖w‖⁻¹ • w ∈ plBall 2 := by
      rw [plBall_eq_closedBall, mem_closedBall_zero_iff, hn]
    refine ⟨hball, ?_⟩
    by_contra hne
    push Not at hne
    exact hn.not_lt ((pi_norm_lt_iff one_pos).2 fun i ↦ by
      rw [Real.norm_eq_abs]; exact lt_of_le_of_ne (hball i) (hne i))
  have hone : ∀ w : plSphere 1, ‖(w : Fin 2 → ℝ)‖ = 1 := fun w ↦ by
    obtain ⟨i, hi⟩ := w.2.2
    refine le_antisymm ?_ (by rw [← hi, ← Real.norm_eq_abs]; exact norm_le_pi_norm _ i)
    rw [← mem_closedBall_zero_iff, ← plBall_eq_closedBall]
    exact w.2.1
  set g : (Fin 2 → ℝ) → Y := fun w ↦
    if ‖w‖ ≤ 1 / 2 then f ((2 : ℝ) • w)
    else if hw : w = 0 then f 0 else G (2 - 2 * ‖w‖, ⟨_, hsph hw⟩) with hg
  have hin : ∀ w : Fin 2 → ℝ, ‖w‖ ≤ 1 / 2 → g w = f ((2 : ℝ) • w) := fun w hw ↦ if_pos hw
  have hout : ∀ w : Fin 2 → ℝ, 1 / 2 ≤ ‖w‖ → ∀ hw : w ≠ 0,
      g w = G (2 - 2 * ‖w‖, ⟨_, hsph hw⟩) := by
    intro w hw hw0
    rcases hw.eq_or_lt with hw' | hw'
    · rw [hin w hw'.ge, show (2 : ℝ) - 2 * ‖w‖ = 1 by linarith, hG1]
      simp [← hw']
    · rw [hg]
      exact (if_neg (not_le.2 hw')).trans (dif_neg hw0)
  have hne : ∀ {w : Fin 2 → ℝ}, 1 / 2 ≤ ‖w‖ → w ≠ 0 := fun {w} hw h0 ↦ by
    rw [h0, norm_zero] at hw; linarith
  refine ⟨g, ?_, fun w hw ↦ ?_, fun w ↦ ?_⟩
  · refine ContinuousOn.mono ?_ (fun w _ ↦ le_total ‖w‖ (1 / 2) :
      plBall 2 ⊆ {w | ‖w‖ ≤ 1 / 2} ∪ {w | 1 / 2 ≤ ‖w‖})
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    · exact (hf.comp (continuous_const_smul (2 : ℝ))).continuousOn.congr fun w hw ↦ hin w hw
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have hc : Continuous fun w : {w : Fin 2 → ℝ | 1 / 2 ≤ ‖w‖} ↦
          G (2 - 2 * ‖(w : Fin 2 → ℝ)‖, ⟨_, hsph (hne w.2)⟩) :=
        hG.comp ((continuous_const.sub (continuous_const.mul
          (continuous_norm.comp continuous_subtype_val))).prodMk (Continuous.subtype_mk
            (((continuous_norm.comp continuous_subtype_val).inv₀ fun w ↦
              norm_ne_zero_iff.2 (hne w.2)).smul continuous_subtype_val) _))
      exact hc.congr fun w ↦ (hout w w.2 (hne w.2)).symm
  · have hw1 : ‖w‖ ≤ 1 := by rwa [← mem_closedBall_zero_iff, ← plBall_eq_closedBall]
    rcases le_total ‖w‖ (1 / 2) with hw2 | hw2
    · rw [hin w hw2]
      refine hfC _ ?_
      rw [plBall_eq_closedBall, mem_closedBall_zero_iff, norm_smul, Real.norm_two]
      linarith
    · rw [hout w hw2 (hne hw2)]
      exact hGC _ ⟨by linarith, by linarith⟩ _
  · rw [hout w (by rw [hone]; norm_num) (hne (by rw [hone]; norm_num))]
    simp [hone w]

/-- A separating surface which is not injective on fundamental groups gives one of larger Euler
characteristic. -/
theorem IsSeparatingSurface.exists_larger [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hS : IsSeparatingSurface p K ρ P S h) (hp : IsCoveringMap p) {ι : C(S, M)}
    (hι : ∀ y : S, ι y = ρ y) {x : S} (hx : ¬ Function.Injective (FundamentalGroup.map ι x)) :
    ∃ (κ : Type) (_ : Fintype κ) (K' : SimplicialComplex ℝ (κ → ℝ)) (hK' : K'.faces.Finite)
      (ρ' : (κ → ℝ) → M) (P' : (κ → ℝ) → ℝ) (S' : Set (κ → ℝ)) (h' : X → ℝ),
      IsSeparatingSurface p K' ρ' P' S' h' ∧ crossingSum hS.finite S < crossingSum hK' S' := by
  classical
  obtain ⟨η, hη, hP⟩ := hS.exists_le_abs
  obtain ⟨ε, f, γ, hε, hf, hfm, hfγ, hγ⟩ := hS.exists_side_disc hη hP hι hx
  obtain ⟨δ, κ, hκ, L, ρ', hδ, hδη, hL, hLm, hρ', hρi, hLo, hLi, hLd, hLc, hlev⟩ :=
    hS.exists_slab_exterior hη hP ((isCompact_plBall 2).image hf)
      (image_subset_iff.2 fun w _ ↦ (hfm w).1)
      (disjoint_left.2 fun z ⟨w, _, e⟩ hz ↦ (hfm w).2 (e ▸ hz))
  have hsε : ε * ε = 1 := by rw [← abs_mul_abs_self ε, hε, one_mul]
  obtain ⟨hB₀b, ⟨U, hU, hUB⟩, hχ⟩ := hlev (ε * δ) (by rw [abs_mul, hε, one_mul, abs_of_pos hδ])
  set B₀ := L.space ∩ ρ' ⁻¹'
    (ρ '' {y | y ∈ levelBand K P η S ∧ vertexMap K P y = ε * δ}) with hB₀
  have hKc : IsCompact K.space := hS.finite.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hLcpt : IsCompact L.space := hL.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hsame := Canon.continuousOn_invFunOn hKc hS.isPLMapOn.1 hS.injOn
  have hsame' := Canon.continuousOn_invFunOn hLcpt hρ'.1 hρi
  have hinv : ∀ {y}, y ∈ K.space → Function.invFunOn ρ K.space (ρ y) = y := fun hy ↦
    hS.injOn.leftInvOn_invFunOn hy
  have hlevel : ∀ (y : S) {t : ℝ}, |t| < η →
      levelFlow K P y t ∈ levelBand K P η S ∧ vertexMap K P (levelFlow K P y t) = t ∧
        levelFlow K P (levelFlow K P y t) 0 = y := by
    intro y t ht
    obtain ⟨hy, hy0⟩ := hS.mem_level y.2
    have hy' : |vertexMap K P (y : E)| < η := by rwa [hy0, abs_zero]
    refine ⟨levelFlow_mem_levelBand hP y.2 hy hy0 ht, (levelFlow_spec hP hy hy' ht).2.1, ?_⟩
    rw [levelFlow_levelFlow hP hy hy' ht, ← hy0, levelFlow_self]
  have hεδ : |ε * δ| < η := by rw [abs_mul, hε, one_mul, abs_of_pos hδ]; linarith
  have hεt : ∀ {s : ℝ}, 0 < s → s ≤ η / 2 → |ε * s| = s ∧ |ε * s| < η := fun {s} hs hs' ↦ by
    rw [abs_mul, hε, one_mul, abs_of_pos hs]; exact ⟨rfl, by linarith⟩
  have hflowc : ∀ {Y : Type} [TopologicalSpace Y] (a : C(Y, S)) {b : Y → ℝ},
      Continuous b → (∀ y, |b y| < η) → Continuous fun y ↦ ρ (levelFlow K P (a y) (b y)) := by
    intro Y _ a b hb hbη
    refine hS.isPLMapOn.1.comp_continuous ((continuousOn_levelFlow hP hS.finite).comp_continuous
      ((continuous_subtype_val.comp a.continuous).prodMk hb) fun y ↦
        ⟨⟨(hS.mem_level (a y).2).1, ?_⟩, trivial⟩) fun y ↦ (hlevel (a y) (hbη y)).1.1
    show |vertexMap K P (a y : E)| < η
    rw [(hS.mem_level (a y).2).2, abs_zero]
    exact hη
  -- the disc with rim at the small level, in the coordinates
  have hlvl : ∀ t : ℝ, min 1 (max 0 t) ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hlvl' : ∀ t : ℝ, δ ≤ δ + min 1 (max 0 t) * (η / 2 - δ) ∧
      δ + min 1 (max 0 t) * (η / 2 - δ) ≤ η / 2 := fun t ↦
    ⟨by nlinarith [(hlvl t).1], by nlinarith [(hlvl t).2]⟩
  let G : ℝ × plSphere 1 → M := fun z ↦
    ρ (levelFlow K P (γ z.2) (ε * (δ + min 1 (max 0 z.1) * (η / 2 - δ))))
  have hGc : Continuous G := hflowc (γ.comp ContinuousMap.snd) (by fun_prop) fun z ↦
    (hεt (hδ.trans_le (hlvl' z.1).1) (hlvl' z.1).2).2
  obtain ⟨F, hFc, hFL, hFrim⟩ := exists_continuousOn_plBall hf hGc (C := ρ' '' L.space)
    (fun w ↦ by simp [G, hfγ]) (fun w hw ↦ hLc (.inl (mem_image_of_mem f hw))) fun t _ w ↦ by
      obtain ⟨h₁, h₂⟩ := hεt (hδ.trans_le (hlvl' t).1) (hlvl' t).2
      obtain ⟨hm, hv, -⟩ := hlevel (γ w) h₂
      exact hLc (.inr ⟨_, ⟨hm, by rw [hv, h₁]; exact (hlvl' t).1,
        by rw [hv, h₁]; exact (hlvl' t).2⟩, rfl⟩)
  set f₁ := Function.invFunOn ρ' L.space ∘ F
  have hf₁ : ContinuousOn f₁ (plBall 2) := hsame'.comp hFc hFL
  have hf₁L : MapsTo f₁ (plBall 2) L.space := fun w hw ↦ Function.invFunOn_mem (hFL hw)
  have hf₁ρ : ∀ w : plSphere 1, ρ' (f₁ w) = ρ (levelFlow K P (γ w) (ε * δ)) := fun w ↦ by
    show ρ' (Function.invFunOn ρ' L.space (F w)) = _
    rw [Function.invFunOn_eq (hFL (plSphere_subset_plBall 1 w.2)), hFrim]
    simp [G]
  have hf₁B : MapsTo f₁ (plSphere 1) B₀ := fun w hw ↦
    ⟨hf₁L (plSphere_subset_plBall 1 hw),
      _, ⟨(hlevel (γ ⟨w, hw⟩) hεδ).1, (hlevel (γ ⟨w, hw⟩) hεδ).2.1⟩, (hf₁ρ ⟨w, hw⟩).symm⟩
  obtain ⟨g, hg, hgL, hgrim⟩ := exists_piecewiseAffine_singular_disc hL hLm hU hf₁ hf₁L
    fun w hw ↦ by rw [inter_comm, ← hUB]; exact hf₁B hw
  have hgrim' : ∀ w : plSphere 1, g w ∈ plBoundary 3 L.space ∩ U := fun w ↦
    hgrim w w.2 (right_mem_segment ℝ _ _)
  -- back to the surface
  have hproj : ∀ {z : κ → ℝ}, z ∈ B₀ → Function.invFunOn ρ K.space (ρ' z) ∈ levelBand K P η S := by
    rintro z ⟨-, y, ⟨hy, -⟩, e⟩
    rw [← e, hinv hy.1]
    exact hy
  let proj : C(B₀, S) := ⟨fun z ↦ ⟨levelFlow K P (Function.invFunOn ρ K.space (ρ' z)) 0,
      (hproj z.2).2.2⟩, by
    refine Continuous.subtype_mk ((continuousOn_levelFlow hP hS.finite).comp_continuous
      ((Continuous.prodMk ?_ continuous_const) : Continuous fun z : B₀ ↦
        (Function.invFunOn ρ K.space (ρ' z), (0 : ℝ)))
      fun z ↦ ⟨⟨(hproj z.2).1, (hproj z.2).2.1⟩, trivial⟩) _
    exact hsame.comp_continuous (hρ'.1.comp_continuous continuous_subtype_val fun z ↦ z.2.1)
      fun z ↦ by
        obtain ⟨y, ⟨hy, -⟩, e⟩ := z.2.2
        exact ⟨y, hy.1, e⟩⟩
  have hprojγ : ∀ w : plSphere 1, proj ⟨f₁ w, hf₁B w.2⟩ = γ w := fun w ↦ Subtype.ext <| by
    show levelFlow K P (Function.invFunOn ρ K.space (ρ' (f₁ w))) 0 = _
    rw [hf₁ρ, hinv (hlevel (γ w) hεδ).1.1]
    exact (hlevel (γ w) hεδ).2.2
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have := Subtype.connectedSpace hS.isConnected
  have hφL : ∀ y : S, ρ (levelFlow K P y (ε * δ)) ∈ ρ' '' L.space := fun y ↦
    hLc (.inr ⟨_, ⟨(hlevel y hεδ).1, by rw [(hlevel y hεδ).2.1, (hεt hδ hδη.le).1], by
      rw [(hlevel y hεδ).2.1, (hεt hδ hδη.le).1]; exact hδη.le⟩, rfl⟩)
  have hφ : Continuous fun y : S ↦ Function.invFunOn ρ' L.space (ρ (levelFlow K P y (ε * δ))) :=
    hsame'.comp_continuous (hflowc (ContinuousMap.id S) continuous_const fun _ ↦ hεδ) hφL
  have hrange : B₀ = range fun y : S ↦
      Function.invFunOn ρ' L.space (ρ (levelFlow K P y (ε * δ))) := by
    refine Subset.antisymm (fun z hz ↦ ?_) ?_
    · obtain ⟨y, ⟨hy, hyt⟩, e⟩ := hz.2
      refine ⟨⟨levelFlow K P y 0, hy.2.2⟩, ?_⟩
      show Function.invFunOn ρ' L.space (ρ (levelFlow K P (levelFlow K P y 0) _)) = _
      rw [levelFlow_levelFlow hP hy.1 hy.2.1 (by rwa [abs_zero]), ← hyt, levelFlow_self, e]
      exact hρi.leftInvOn_invFunOn hz.1
    · rintro _ ⟨y, rfl⟩
      exact ⟨Function.invFunOn_mem (hφL y), _, ⟨(hlevel y hεδ).1, (hlevel y hεδ).2.1⟩,
        (Function.invFunOn_eq (hφL y)).symm⟩
  have hBc : IsCompact B₀ := hrange ▸ isCompact_range hφ
  have hBn : _root_.IsConnected B₀ := hrange ▸ isConnected_range hφ
  -- the disc
  have hR : plBoundary 3 L.space ∩ U = B₀ := (inter_comm _ _).trans hUB.symm
  obtain ⟨j, hj, hess⟩ := exists_isPLDiscIn_isEssential hL hLm hU
    (Y := ↥(plBoundary 3 L.space ∩ U)) (ContinuousMap.id _) hg hgL hgrim'
    fun a ha hnull ↦ hγ <| by
      let a₀ : C(plSphere 1, ↥(plBoundary 3 L.space ∩ U)) :=
        ⟨fun w ↦ ⟨f₁ w, hR.superset (hf₁B w.2)⟩,
          ((hf₁.mono (plSphere_subset_plBall 1)).comp_continuous
          continuous_subtype_val fun w ↦ w.2).subtype_mk _⟩
      have hseg : a₀.Homotopic a := ⟨(homotopicRel_of_segment_subset a₀ a
        (fun w ↦ by rw [ha w]; exact hgrim w w.2) (A := ∅) (fun _ h ↦ h.elim)).some.toHomotopy⟩
      obtain ⟨c, hc⟩ := hnull
      have hn : ((proj.comp ⟨Set.inclusion hR.subset, continuous_inclusion _⟩).comp a₀
          ).Nullhomotopic := ContinuousMap.Nullhomotopic.comp_right ⟨c, hseg.trans hc⟩ _
      rwa [show (proj.comp ⟨Set.inclusion hR.subset, continuous_inclusion _⟩).comp a₀ = γ from
        ContinuousMap.ext hprojγ] at hn
  rw [hR] at hj
  replace hess : IsEssential B₀ (ContinuousMap.id B₀) (j '' plSphere 1) := by
    obtain ⟨hsub, hess⟩ := hess
    refine ⟨hR ▸ hsub, fun hn ↦ hess ?_⟩
    exact hn.comp_right (⟨Set.inclusion hR.superset, continuous_inclusion _⟩ :
      C(B₀, ↥(plBoundary 3 L.space ∩ U)))
  -- cut and take a parallel level
  obtain ⟨K₁, Q, j', H, hK₁, hK₁m, hQ, hK₁Q, hj', hjQ, hQb, hK₁i, hH, hHQ, hcomp⟩ :=
    exists_cut_along_disc hL hLm hB₀b hBc ⟨U, hU, hUB⟩ hBn hχ hj hess
  set B := K₁.space ∩ (B₀ ∪ Q) with hBdef
  have hBb : B ⊆ plBoundary 3 K₁.space := fun z hz ↦ by
    by_contra hn
    obtain ⟨-, h'⟩ := hK₁i.subset ⟨hz.1, hn⟩
    exact h' (hz.2.imp (fun h ↦ hB₀b h) id)
  have hBcpt : IsCompact B := (hK₁.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).inter (hBc.union hQ)
  have hold : IsClosed (plBoundary 3 L.space) := by
    rw [← biUnion_faces_plBoundary hL hLm]
    exact (hL.subset fun t ht ↦ ht.1).isClosed_biUnion fun t _ ↦
      t.finite_toSet.isClosed_convexHull ℝ
  have hBo : ∃ V, IsOpen V ∧ B = V ∩ plBoundary 3 K₁.space := by
    refine ⟨(plBoundary 3 L.space \ U)ᶜ, (hold.sdiff hU).isOpen_compl,
      Subset.antisymm (fun z hz ↦ ⟨fun hz' ↦ ?_, hBb hz⟩) fun z ⟨hzV, hzb⟩ ↦ ?_⟩
    · rcases hz.2 with h₀ | hzQ
      · exact hz'.2 (hUB.subset h₀).1
      · exact hz'.2 (hUB.subset (hQb ⟨hzQ, hz'.1⟩)).1
    · refine ⟨hzb.1, ?_⟩
      by_contra hn
      rw [mem_union, not_or] at hn
      refine hn.1 (hUB.superset ?_)
      have hzL : z ∈ plBoundary 3 L.space := by
        by_contra hzL
        exact (hK₁i.superset ⟨hK₁Q.subset (.inl hzb.1), fun h ↦ h.elim hzL hn.2⟩).2 hzb
      exact ⟨not_not.1 fun hzU ↦ hzV ⟨hzL, hzU⟩, hzL⟩
  obtain ⟨K', hK', P', π, hsub, hP', hB', hN, ⟨hπ, hπB, hπid, hπseg⟩, hlevels⟩ :=
    exists_collar_level hK₁ hK₁m hBb hBcpt hBo
  rw [← hsub.space_eq] at hN hK₁Q hK₁i hK₁m
  have hBK' : B = K'.space ∩ (B₀ ∪ Q) := by rw [hBdef, hsub.space_eq]
  rw [hBK'] at hN hB' hπB hπid hlevels
  have hcomp' : ∀ b ∈ K'.space ∩ (B₀ ∪ Q),
      let B' := connectedComponentIn (K'.space ∩ (B₀ ∪ Q)) b
      (∃ V, IsOpen V ∧ B' = V ∩ (K'.space ∩ (B₀ ∪ Q))) ∧
        _root_.IsConnected {y | y ∈ K'.space ∧ vertexMap K' P' y = 0 ∧ π y ∈ B'} ∧
        crossingSum hS.finite S <
          crossingSum hK' {y | y ∈ K'.space ∧ vertexMap K' P' y = 0 ∧ π y ∈ B'} := by
    intro b hb B'
    obtain ⟨hopen, χ, hχ', hlt⟩ := hcomp b (by rwa [← hBK'] at hb)
    have hopen' : ∃ V, IsOpen V ∧ B' = V ∩ (K'.space ∩ (B₀ ∪ Q)) := by
      rw [← hBK']; simpa [B', ← hBK'] using hopen
    obtain ⟨hconn, hsum⟩ := hlevels B' (connectedComponentIn_subset _ _)
      (isConnected_connectedComponentIn_iff.2 hb)
      (isClosed_of_closure_subset
        (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hb)) (closure_minimal
          (connectedComponentIn_subset _ _) (hBK' ▸ hBcpt).isClosed))) hopen'
    refine ⟨hopen', hconn, ?_⟩
    rw [hsum χ (by simpa [B', ← hBK'] using hχ')]
    exact hlt
  obtain ⟨S', h', hS', hlt⟩ := hS.exists_of_exterior_cut hp hP hε hδ hδη hL hρ' hρi hLo hLi hLd
    ((subset_union_right).trans hLc) (fun t ht ↦ (hlev t ht).1) hB₀ hj' hQ hjQ hQb hH hHQ hK'
    hK₁m hK₁Q hK₁i hP' hB' hN hπ hπB hπid hπseg hcomp'
  exact ⟨κ, hκ, K', hK', ρ', P', S', h', hS', hlt⟩

/-- With a separating surface there is one which is injective on fundamental groups. -/
theorem IsSeparatingSurface.exists_injective [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hS : IsSeparatingSurface p K ρ P S h) (hp : IsCoveringMap p) :
    ∃ (E' : Type) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E') (_ : FiniteDimensional ℝ E')
      (K' : SimplicialComplex ℝ E') (ρ' : E' → M) (P' : E' → ℝ) (S' : Set E') (h' : X → ℝ),
      IsSeparatingSurface p K' ρ' P' S' h' ∧ ∀ (ι : C(S', M)), (∀ y : S', ι y = ρ' y) →
        ∀ x : S', Function.Injective (FundamentalGroup.map ι x) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 ≤ crossingSum hS.finite S + n :=
    ⟨(2 - crossingSum hS.finite S).toNat, by omega⟩
  induction n generalizing E h with
  | zero =>
    refine ⟨E, inferInstance, inferInstance, inferInstance, K, ρ, P, S, h, hS, fun ι hι x ↦ ?_⟩
    by_contra hx
    obtain ⟨κ, _, K', hK', ρ', P', S', h', hS', hlt⟩ := hS.exists_larger hp hι hx
    have := hS'.crossingSum_le_two
    simp only [Nat.cast_zero, add_zero] at hn
    omega
  | succ n ih =>
    by_cases hall : ∀ (ι : C(S, M)), (∀ y : S, ι y = ρ y) →
        ∀ x : S, Function.Injective (FundamentalGroup.map ι x)
    · exact ⟨E, inferInstance, inferInstance, inferInstance, K, ρ, P, S, h, hS, hall⟩
    · push Not at hall
      obtain ⟨ι, hι, x, hx⟩ := hall
      obtain ⟨κ, _, K', hK', ρ', P', S', h', hS', hlt⟩ := hS.exists_larger hp hι hx
      refine ih hS' ?_
      push_cast at hn
      omega

end Canon.SphereTheorem
