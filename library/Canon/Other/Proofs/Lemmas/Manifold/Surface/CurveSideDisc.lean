import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSideHomology
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.BoundsDisc
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Manifold.Surface.PseudoAnosov

/-!
# A side without homology is a disc

A side of a separating curve which holds a curve that does not separate it holds a loop which
crosses that curve once, and this loop is not trivial in the first homology of the surface. So a
side all whose loops are trivial there is a plane, and with the curve it is an embedded closed disc.

## Main results

* `Canon.SimpleClosedCurve.AreSides.exists_closedDisc`: such a side with the curve is a disc.
* `Canon.SimpleClosedCurve.AreSides.not_subsingleton_inter`: for an essential curve such a side
  holds at least two marked points.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.SimpleClosedCurve.AreSides

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {γ : SimpleClosedCurve (𝓡 2) M} {e : ℝ × ℝ → M} {U V : Set M}

/-- A side whose loops have trivial classes in the surface makes, with the curve, an embedded
closed disc bounded by the curve. -/
theorem exists_closedDisc (o : ManifoldOrientation (𝓡 2) M) (h : γ.AreSides e U V)
    (hU : ∀ (x : U) (g : FundamentalGroup U x),
      abelianizedClass (FundamentalGroup.map (subtypeInclusion U) x g) = 0) :
    ∃ f : closedBall (0 : ℂ) 1 → M, IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = γ.range ∧
      Set.range f = U ∪ γ.range := by
  classical
  obtain ⟨z, hz⟩ := h.isConnected_left.nonempty
  have hUQ := h.eq_connectedComponentIn hz
  have hzγ : z ∉ γ.range := h.left_subset hz
  have hclV : IsPreconnected (V ∪ γ.range) :=
    h.symm.closure_eq ▸ h.isConnected_right.isPreconnected.closure
  have hnot : ¬ connectedComponent z ⊆ connectedComponentIn γ.rangeᶜ z ∪ γ.range := fun hsub => by
    obtain ⟨v, hv⟩ := h.isConnected_right.nonempty
    have hclU : IsPreconnected (U ∪ γ.range) :=
      h.closure_eq ▸ h.isConnected_left.isPreconnected.closure
    have hv' : v ∈ connectedComponent z :=
      (hclU.union (γ 0) (.inr ⟨0, rfl⟩) (.inr ⟨0, rfl⟩) hclV).subset_connectedComponent
        (.inl (.inl hz)) (.inr (.inl hv))
    rcases hsub hv' with h' | h'
    · exact disjoint_left.1 h.disjoint (hUQ.symm.subset h') hv
    · exact h.symm.left_subset hv h'
  let S : ClosedOrientedManifold 2 := { carrier := M, orientation := o }
  let γ' : SimpleClosedCurve (𝓡 2) S.carrier := γ
  rcases γ'.plane_or_curve_of_not_subset (z := z) hzγ hnot with
    ⟨φ, hφl, hφi, hφr⟩ | ⟨δ, hδU, hδc⟩
  swap
  · -- a curve which does not separate the side gives a loop of the side with nonzero class
    exfalso
    change δ.range ⊆ connectedComponentIn γ.rangeᶜ z at hδU
    change IsPreconnected (connectedComponentIn γ.rangeᶜ z \ δ.range) at hδc
    rw [← hUQ] at hδU hδc
    let δ' : SimpleClosedCurve (𝓡 2) M := δ
    have hγcl : γ.range ⊆ closure (U \ δ'.range) := fun y hy => mem_closure_iff.2 fun O hO hyO => by
      have hyδ : y ∉ δ'.range := fun h' => h.left_subset (hδU h') hy
      obtain ⟨w, ⟨hwO, hwδ⟩, hwU⟩ := mem_closure_iff.1 (h.closure_eq.symm.subset (.inr hy))
        (O ∩ δ'.rangeᶜ) (hO.inter δ'.isCompact_range.isClosed.isOpen_compl) ⟨hyO, hyδ⟩
      exact ⟨w, hwO, hwU, hwδ⟩
    obtain ⟨p, hp⟩ : (U \ δ'.range).Nonempty :=
      (closure_nonempty_iff).1 ⟨_, hγcl ⟨0, rfl⟩⟩
    have hδsep : IsPreconnected δ'.rangeᶜ := by
      have hall : δ'.rangeᶜ = (U \ δ'.range ∪ γ.range) ∪ (V ∪ γ.range) := by
        refine Subset.antisymm (fun y hy => ?_) (union_subset (union_subset (fun y hy => hy.2) ?_)
          (union_subset (fun y hy hyδ => disjoint_left.1 h.disjoint (hδU hyδ) hy) ?_))
        · by_cases hyγ : y ∈ γ.range
          · exact .inl (.inr hyγ)
          · exact (h.union_eq.symm.subset hyγ).imp (fun h' => .inl ⟨h', hy⟩) .inl
        all_goals exact fun y hy hyδ => h.left_subset (hδU hyδ) hy
      rw [hall]
      exact (hδc.subset_closure subset_union_left (union_subset subset_closure hγcl)).union (γ 0)
        (.inr ⟨0, rfl⟩) (.inr ⟨0, rfl⟩) hclV
    obtain ⟨χ, -, ⟨l, hlU, hl⟩, -⟩ := δ'.exists_loop_character o hδsep h.isOpen_left hδU hδc hp
    let l' : Path (⟨p, hp.1⟩ : U) ⟨p, hp.1⟩ :=
      { toFun := fun t => ⟨l t, hlU (mem_range_self t)⟩
        source' := Subtype.ext l.source
        target' := Subtype.ext l.target }
    have h0 : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1 :=
      congrArg Additive.toMul
        (hU ⟨p, hp.1⟩ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l')))
    have h1 : χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1 := by
      rw [← Abelianization.lift_apply_of χ, h0, map_one]
    rw [h1] at hl
    exact one_ne_zero (congrArg Multiplicative.toAdd hl).symm
  -- a plane side and the curve make a disc
  change Set.range φ = connectedComponentIn γ.rangeᶜ z at hφr
  rw [← hUQ] at hφr
  obtain ⟨b, hb, hbe⟩ := h.isAnnularBand.exists_isOpenEmbedding_circle
  have hwall : b '' (univ ×ˢ {0}) = γ.range := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
      obtain rfl : s = 0 := hs
      obtain ⟨t, rfl⟩ := surjective_exp_two_pi u
      exact ⟨t, ((hbe t 0).trans (h.core t)).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(Circle.exp (2 * Real.pi * t), 0), ⟨trivial, rfl⟩, (hbe t 0).trans (h.core t)⟩
  have hpos : ∀ u s, 0 < s → b (u, s) ∈ U := fun u s hs => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi u
    exact h.pos_subset ⟨(t, s), ⟨trivial, hs⟩, (hbe t s).symm⟩
  have hφc : Continuous φ := hφl.contMDiff.continuous
  let plane : EuclideanSpace ℝ (Fin 2) ≃ₜ U :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hφc hφi
      hφl.isOpenMap).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hφr)
  let hW : U ≃ₜ ℂ := plane.symm.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  obtain ⟨f₀, hf₀, hf₀U, hf₀S⟩ := boundsDiscIn_wall_of_plane (W := U) hb
    (fun u hu => h.left_subset hu (hwall.subset ⟨(u, 0), ⟨trivial, rfl⟩, rfl⟩)) hpos hW
    fun K hKU hK => by
    by_contra! hall
    refine h.left_subset (hKU (hK.isClosed.closure_subset ?_))
      (hwall.subset ⟨((1 : Circle), (0 : ℝ)), ⟨trivial, rfl⟩, rfl⟩)
    have hc : Continuous fun s : ℝ => b ((1 : Circle), s) :=
      hb.continuous.comp (continuous_const.prodMk continuous_id)
    refine closure_mono ?_ (mem_closure_image (f := fun s : ℝ => b ((1 : Circle), s))
      hc.continuousAt
      (show (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) by
        rw [closure_Ioo zero_ne_one]
        exact left_mem_Icc.2 zero_le_one))
    rintro _ ⟨s, hs, rfl⟩
    exact hall 1 s hs.1 hs.2
  rw [hwall] at hf₀S hf₀U
  let ψ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
  refine ⟨f₀ ∘ ψ, hf₀.comp ψ.isEmbedding, ?_, ?_⟩
  · rw [← hf₀S, image_comp]
    refine congrArg _ ?_
    ext q
    obtain ⟨w, rfl⟩ := ψ.surjective q
    simp [ψ, ψ.injective.mem_set_image]
  set f : closedBall (0 : ℂ) 1 → M := f₀ ∘ ψ with hf
  have hfc : Continuous f := hf₀.continuous.comp ψ.continuous
  have hfU : Set.range f ⊆ U ∪ γ.range := (range_comp_subset_range _ _).trans hf₀U
  have hrim : γ.range ⊆ Set.range f := by
    rw [← hf₀S, hf, ψ.surjective.range_comp]
    exact image_subset_range _ _
  have hball : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 → f w ∈ U := fun w hw => by
    refine (hfU (mem_range_self w)).resolve_right fun hwγ => ?_
    obtain ⟨q, hq, hqw⟩ := hf₀S.symm.subset hwγ
    obtain rfl := hf₀.injective hqw
    have hn : ‖(w : ℂ)‖ = 1 := by simpa [ψ] using hq
    exact hw.ne hn
  refine Subset.antisymm hfU (union_subset ?_ hrim)
  let g : ℂ → ℂ := fun w => if hw : ‖w‖ < 1 then
    hW ⟨f ⟨w, mem_closedBall_zero_iff.2 hw.le⟩, hball _ hw⟩ else 0
  have hgo : IsOpen (g '' ball 0 1) := by
    refine isOpen_image_of_continuousOn_injOn isOpen_ball ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have hlt : ∀ w : ball (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 := fun w => mem_ball_zero_iff.1 w.2
      exact ((hW.continuous.comp ((hfc.comp (continuous_subtype_val.subtype_mk
        fun w : ball (0 : ℂ) 1 => mem_closedBall_zero_iff.2 (hlt w).le)).subtype_mk
          fun w => hball _ (hlt w)))).congr fun w => by
            show _ = g w
            simp only [g, dif_pos (hlt w)]
            rfl
    · intro w hw w' hw' he
      rw [mem_ball_zero_iff] at hw hw'
      simp only [g, dif_pos hw, dif_pos hw', hW.injective.eq_iff, Subtype.mk.injEq] at he
      exact congrArg Subtype.val ((hf₀.comp ψ.isEmbedding).injective he)
  have hopen : IsOpen (Subtype.val ⁻¹' Set.range f : Set U) := by
    have : (Subtype.val ⁻¹' Set.range f : Set U) = hW ⁻¹' (g '' ball 0 1) := by
      ext y
      constructor
      · rintro ⟨w, hw⟩
        have hlt : ‖(w : ℂ)‖ < 1 := by
          refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.2) fun hn => h.left_subset y.2 ?_
          rw [← hw, ← hf₀S]
          exact ⟨ψ w, by simp [ψ, hn], rfl⟩
        refine ⟨w, mem_ball_zero_iff.2 hlt, ?_⟩
        simp only [g, dif_pos hlt]
        exact congrArg hW (Subtype.ext hw)
      · rintro ⟨w, hw, he⟩
        rw [mem_ball_zero_iff] at hw
        simp only [g, dif_pos hw, hW.injective.eq_iff] at he
        exact ⟨_, congrArg Subtype.val he⟩
    rw [this]
    exact hgo.preimage hW.continuous
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hclosed : IsClosed (Subtype.val ⁻¹' Set.range f : Set U) :=
    (_root_.isCompact_range hfc).isClosed.preimage continuous_subtype_val
  have := isPreconnected_iff_preconnectedSpace.1 h.isConnected_left.isPreconnected
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨⟨f ⟨0, mem_closedBall_self zero_le_one⟩, hball _ (by simp)⟩, mem_range_self _⟩
  exact fun y hy => (huniv.symm.subset (mem_univ (⟨y, hy⟩ : U)) :)

/-- When the curve is essential relative to marked points, a side whose loops have trivial classes
holds at least two of them. -/
theorem not_subsingleton_inter (o : ManifoldOrientation (𝓡 2) M) (h : γ.AreSides e U V)
    (hU : ∀ (x : U) (g : FundamentalGroup U x),
      abelianizedClass (FundamentalGroup.map (subtypeInclusion U) x g) = 0)
    {P : Set M} (hγ : γ.IsEssentialRel P) : ¬ (U ∩ P).Subsingleton := by
  obtain ⟨f, hf, hfS, hfr⟩ := h.exists_closedDisc o hU
  have hne := hγ.2.1 f hf hfS
  rwa [hfr, union_inter_distrib_right, (hγ.1.mono_right subset_union_left).inter_eq, union_empty]
    at hne

end Canon.SimpleClosedCurve.AreSides

end
