import Canon.Other.Proofs.Floer.Heegaard.Moves
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.PlanePants
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.ReplaceCurve
import Canon.Other.Proofs.Lemmas.Manifold.HeegaardSplittingManifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler

/-!
# Handleslides keep the manifold

The pair of pants of a handleslide lies on one side of the circle that is slid, so in the
handlebody of the family the slab over the new circle may take the place of the slab over that
circle. The diagram of the slid circles therefore defines the same manifold.

## Main results

* `Floer.Heegaard.CurveSystem.IsCircleSlide.exists_region`;
* `Floer.Heegaard.BoundsDiscSystem.of_circleSlide`;
* `Floer.Heegaard.PointedHeegaardDiagram.DefinesManifold.of_slide`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard

open Examples (complexToE2 planePants holeCentre)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Three connected sets covering three disjoint closed sets, each of which is non-empty, are
pairwise disjoint. -/
theorem disjoint_of_cover_three {X : Type*} [TopologicalSpace X] {A B C S₀ S₁ S₂ : Set X}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hC : IsPreconnected C)
    (h₀ : IsClosed S₀) (h₁ : IsClosed S₁) (h₂ : IsClosed S₂) (n₀ : S₀.Nonempty)
    (n₁ : S₁.Nonempty) (n₂ : S₂.Nonempty) (d₀₁ : Disjoint S₀ S₁) (d₀₂ : Disjoint S₀ S₂)
    (d₁₂ : Disjoint S₁ S₂) (h : A ∪ B ∪ C = S₀ ∪ S₁ ∪ S₂) : Disjoint B C := by
  have hone : ∀ {D : Set X}, IsPreconnected D → D ⊆ A ∪ B ∪ C → D ⊆ S₀ ∨ D ⊆ S₁ ∨ D ⊆ S₂ := by
    intro D hD hsub
    rw [h] at hsub
    refine (or_assoc.1 ?_ : _)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hD _ _ (h₀.union h₁) h₂ hsub (by
      rw [(disjoint_union_left.2 ⟨d₀₂, d₁₂⟩).inter_eq, inter_empty]) with hD' | hD'
    · exact Or.inl (isPreconnected_iff_subset_of_disjoint_closed.1 hD _ _ h₀ h₁ hD'
        (by rw [d₀₁.inter_eq, inter_empty]))
    · exact Or.inr hD'
  refine disjoint_left.2 fun x hxB hxC => ?_
  obtain ⟨y₀, hy₀⟩ := n₀
  obtain ⟨y₁, hy₁⟩ := n₁
  obtain ⟨y₂, hy₂⟩ := n₂
  have m₀ := h.superset (Or.inl (Or.inl hy₀))
  have m₁ := h.superset (Or.inl (Or.inr hy₁))
  have m₂ := h.superset (Or.inr hy₂)
  have := disjoint_left.1 d₀₁
  have := disjoint_left.1 d₀₂
  have := disjoint_left.1 d₁₂
  rcases hone hA (fun z hz => Or.inl (Or.inl hz)) with a | a | a <;>
    rcases hone hB (fun z hz => Or.inl (Or.inr hz)) with b | b | b <;>
      rcases hone hC (fun z hz => Or.inr hz) with c | c | c <;>
        simp only [mem_union] at m₀ m₁ m₂ <;> grind

namespace CurveSystem

variable {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {m k : ℕ}

/-- An interior point of a subset of a surface is an interior point of it as a manifold. -/
theorem mem_manifoldInterior_of_mem_interior {P : Set S} {x : P} (hx : (x : S) ∈ interior P) :
    x ∈ manifoldInterior 2 P := by
  let U : TopologicalSpace.Opens S := ⟨interior P, isOpen_interior⟩
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let j : U → P := fun z => ⟨z, interior_subset z.2⟩
  have hemb : Topology.IsEmbedding j :=
    Topology.IsEmbedding.subtypeVal.codRestrict P fun z => interior_subset z.2
  have hj : Topology.IsOpenEmbedding j := ⟨hemb, by
    convert (U.isOpen.preimage continuous_subtype_val) using 1
    ext y
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩⟩
  refine (OpenPartialHomeomorph.mem_manifoldInterior_iff
    ((hj.toOpenPartialHomeomorph j).symm.trans (U.openPartialHomeomorphSubtypeCoe this))
    (by simpa [j] using ⟨x.val, hx, rfl⟩)).2 ?_
  rw [manifoldInterior_eq_univ_of_chartedSpace]
  trivial

/-- The pants of a slide: a closed region with frontier in three disjoint circles, on one side of
the circle that is slid. -/
theorem IsCircleSlide.exists_region {w : Fin k → S} {c c' : Fin m → Set S}
    (hclosed : ∀ l, IsClosed (c l)) (h : IsCircleSlide w c c') :
    ∃ j : Fin m, (∀ l, l ≠ j → c' l = c l) ∧ (∀ l, Disjoint (c' j) (c l)) ∧
      ∃ P : Set S, IsCompact P ∧ IsOpen (P \ (c' j ∪ ⋃ l, c l)) ∧ c j ⊆ P ∧
        (c j ∩ closure (P \ c j)).Nonempty ∧ (c j ∩ closure Pᶜ).Nonempty := by
  obtain ⟨i, j, -, hsame, P, ⟨φ⟩, hbd, -, hother, hci, hcj, hc'j⟩ := h
  set e : P ≃ₜ planePants := φ.trans Examples.planePantsHomeomorph.symm
  have hcl : IsClosed (discWithHoles 2) := isClosed_discWithHoles 2
  have hPc : IsCompact P := by
    have hd : IsCompact (discWithHoles 2) :=
      (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset hcl sdiff_subset
    have : CompactSpace (discWithHoles 2) := isCompact_iff_compactSpace.1 hd
    exact isCompact_iff_compactSpace.2 φ.symm.compactSpace
  have hsubP : c i ∪ c j ∪ c' j ⊆ P := hbd ▸ Subtype.coe_image_subset _ _
  set g : P → E2 := fun x => e x
  have hgi : Injective g := Subtype.val_injective.comp e.injective
  have hg : Continuous g := continuous_subtype_val.comp e.continuous
  set L : Set S → Set E2 := fun A => g '' (Subtype.val ⁻¹' A)
  have hLp : ∀ A, A ⊆ P → IsPreconnected A → IsPreconnected (L A) := fun A hA hAp => by
    refine IsPreconnected.image ?_ g hg.continuousOn
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      image_preimage_eq_of_subset (by simpa using hA)]
    exact hAp
  have hL : L (c i) ∪ L (c j) ∪ L (c' j) =
      sphere (holeCentre 0) 1 ∪ sphere (holeCentre 1) 1 ∪ sphere 0 8 := by
    rw [← Examples.image_manifoldBoundary_planePants, ← image_manifoldBoundary e,
      image_image]
    show g '' (Subtype.val ⁻¹' c i) ∪ g '' (Subtype.val ⁻¹' c j) ∪ g '' (Subtype.val ⁻¹' c' j) =
      g '' manifoldBoundary 2 P
    rw [← image_union, ← image_union, ← preimage_union, ← preimage_union, ← hbd,
      preimage_image_eq _ Subtype.val_injective]
  have hdisj₁ : Disjoint (sphere (holeCentre 0) 1) (sphere (holeCentre 1) (1 : ℝ)) :=
    disjoint_left.2 fun p h0 h1 => by
      linarith [Examples.le_dist_holes p, mem_sphere.1 h0, mem_sphere.1 h1]
  have hdisj₂ : ∀ l : Fin 2, Disjoint (sphere (holeCentre l) 1) (sphere (0 : E2) 8) := fun l =>
    disjoint_left.2 fun p h0 h1 => by
      have := (Examples.sub_le_norm p l).2
      rw [mem_sphere.1 h0, mem_sphere_zero_iff_norm.1 h1] at this
      fin_cases l <;> norm_num at this
  have hd : Disjoint (c j) (c' j) := by
    have := disjoint_of_cover_three (hLp _ (fun x hx => hsubP (Or.inl (Or.inl hx)))
      hci.isPreconnected) (hLp _ (fun x hx => hsubP (Or.inl (Or.inr hx))) hcj.isPreconnected)
      (hLp _ (fun x hx => hsubP (Or.inr hx)) hc'j.isPreconnected) isClosed_sphere isClosed_sphere
      isClosed_sphere (NormedSpace.sphere_nonempty.2 zero_le_one)
      (NormedSpace.sphere_nonempty.2 zero_le_one) (NormedSpace.sphere_nonempty.2 (by norm_num))
      hdisj₁ (hdisj₂ 0) (hdisj₂ 1) hL
    exact disjoint_left.2 fun x hx hx' => disjoint_left.1 this
      (mem_image_of_mem g
          (show (⟨x, hsubP (Or.inl (Or.inr hx))⟩ : P) ∈ Subtype.val ⁻¹' c j from hx))
      (mem_image_of_mem g (show (⟨x, hsubP (Or.inl (Or.inr hx))⟩ : P) ∈ Subtype.val ⁻¹' c' j from
        hx'))
  have hd' : Disjoint (c i) (c' j) := by
    have := disjoint_of_cover_three (hLp _ (fun x hx => hsubP (Or.inl (Or.inr hx)))
      hcj.isPreconnected) (hLp _ (fun x hx => hsubP (Or.inl (Or.inl hx))) hci.isPreconnected)
      (hLp _ (fun x hx => hsubP (Or.inr hx)) hc'j.isPreconnected) isClosed_sphere isClosed_sphere
      isClosed_sphere (NormedSpace.sphere_nonempty.2 zero_le_one)
      (NormedSpace.sphere_nonempty.2 zero_le_one) (NormedSpace.sphere_nonempty.2 (by norm_num))
      hdisj₁ (hdisj₂ 0) (hdisj₂ 1) (by rw [union_comm (L (c j))]; exact hL)
    exact disjoint_left.2 fun x hx hx' => disjoint_left.1 this
      (mem_image_of_mem g
          (show (⟨x, hsubP (Or.inl (Or.inl hx))⟩ : P) ∈ Subtype.val ⁻¹' c i from hx))
      (mem_image_of_mem g (show (⟨x, hsubP (Or.inl (Or.inl hx))⟩ : P) ∈ Subtype.val ⁻¹' c' j from
        hx'))
  refine ⟨j, hsame, fun l => ?_, P, hPc, ?_, fun x hx => hsubP (Or.inl (Or.inr hx)), ?_, ?_⟩
  · by_cases hi : l = i
    · exact hi ▸ hd'.symm
    by_cases hj : l = j
    · exact hj ▸ hd.symm
    · exact (hother l hi hj).mono_left fun x hx => hsubP (Or.inr hx)
  · -- the interior of the pants is open in the surface
    have hset : P \ (c' j ∪ ⋃ l, c l) = Subtype.val '' manifoldInterior 2 P := by
      rw [show manifoldInterior 2 P = (manifoldBoundary 2 P)ᶜ by
          rw [manifoldBoundary, compl_compl],
        image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, hbd]
      refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩) (fun x hx => ⟨hx.1, ?_⟩)
      · rintro ((hx' | hx') | hx')
        exacts [hx.2 (Or.inr (mem_iUnion_of_mem i hx')), hx.2 (Or.inr (mem_iUnion_of_mem j hx')),
          hx.2 (Or.inl hx')]
      · rintro (hx' | hx')
        · exact hx.2 (Or.inr hx')
        obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
        by_cases hi : l = i
        · exact hx.2 (Or.inl (Or.inl (hi ▸ hl)))
        by_cases hj : l = j
        · exact hx.2 (Or.inl (Or.inr (hj ▸ hl)))
        · exact disjoint_left.1 (hother l hi hj) hx.1 hl
    rw [hset]
    let I : TopologicalSpace.Opens P := ⟨manifoldInterior 2 P, isOpen_manifoldInterior⟩
    have hint : ∀ x : I, x ∈ manifoldInterior 2 I := fun x => by
      have : Nonempty I := ⟨x⟩
      exact (OpenPartialHomeomorph.mem_manifoldInterior_iff
        (I.openPartialHomeomorphSubtypeCoe this) (by simp)).2 x.2
    have hop := (isOpenMap_of_injective_interior (n := 2) hint
      (fun y : S => (manifoldInterior_eq_univ_of_chartedSpace (n := 2) (M := S)).symm ▸ mem_univ y)
      (g := fun x : I => ((x : P) : S)) (continuous_subtype_val.comp continuous_subtype_val)
      (Subtype.val_injective.comp Subtype.val_injective)).isOpen_range
    have hrange : range (fun x : I => ((x : P) : S)) = Subtype.val '' manifoldInterior 2 P := by
      rw [show (fun x : I => ((x : P) : S)) = Subtype.val ∘ Subtype.val from rfl, range_comp,
        Subtype.range_coe]
      rfl
    rwa [hrange] at hop
  · -- the pants are connected
    have hPp : IsPreconnected P := by
      have : PreconnectedSpace P := by
        have : PreconnectedSpace (discWithHoles 2) :=
          Subtype.preconnectedSpace (isConnected_discWithHoles 2).isPreconnected
        exact φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
      exact isPreconnected_iff_preconnectedSpace.2 this
    by_contra hne
    obtain ⟨x, hxP, hx⟩ := isPreconnected_closed_iff.1 hPp (c j) (closure (P \ c j)) (hclosed j)
      isClosed_closure (fun x hx => (em (x ∈ c j)).imp id fun hn => subset_closure ⟨hx, hn⟩)
      (hcj.nonempty.imp fun x hx => ⟨hsubP (Or.inl (Or.inr hx)), hx⟩)
      (hc'j.nonempty.imp fun x hx => ⟨hsubP (Or.inr hx),
        subset_closure ⟨hsubP (Or.inr hx), fun h' => disjoint_left.1 hd h' hx⟩⟩)
    exact hne ⟨x, hx⟩
  · obtain ⟨x, hx⟩ := hcj.nonempty
    refine ⟨x, hx, ?_⟩
    rw [closure_compl]
    intro hint
    obtain ⟨y, hy, hyx⟩ := hbd.superset (Or.inl (Or.inr hx))
    exact hy (mem_manifoldInterior_of_mem_interior (hyx.symm ▸ hint))

end CurveSystem

/-- A slide of a family which bounds a disc system gives a family which bounds one. -/
theorem BoundsDiscSystem.of_circleSlide {M : Type*} [TopologicalSpace M] [T2Space M] {S : Type*}
    [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : ManifoldOrientation (𝓡 2) S) {m k : ℕ} {V F : Set M} {ι : S → M}
    (hι : Topology.IsEmbedding ι) (hr : range ι = F)
    (hVm : IsTopologicalManifoldWithBoundary 3 V) (hVc : IsCompact V)
    (hVb : Subtype.val '' manifoldBoundary 3 V = F) {w : Fin k → S} {c c' : Fin m → Set S}
    (hV : BoundsDiscSystem V F fun i => ι '' c i)
    (hc : ∀ i, IsClosed (c i))
    (hsm : ∀ i, ∃ f : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = c' i)
    (hs : CurveSystem.IsCircleSlide w c c') :
    BoundsDiscSystem V F fun i => ι '' c' i := by
  classical
  obtain ⟨j, hsame, hdisj, P, hPc, hPo, hjP, hin, hout⟩ := hs.exists_region hc
  obtain ⟨f, hf, hfr⟩ := hsm j
  set γ := SimpleClosedCurve.ofCircle f hf
  obtain ⟨e, he, hcore, heU⟩ := γ.exists_band_subset o
    (isClosed_iUnion_of_finite hc).isOpen_compl (show γ.range ⊆ (⋃ l, c l)ᶜ by
      rw [SimpleClosedCurve.range_ofCircle, hfr]
      exact fun x hx hx' => (mem_iUnion.1 hx').elim fun l hl => disjoint_left.1 (hdisj l) hx hl)
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  let cz : E2 → Circle := fun u => Circle.exp (Complex.arg (complexToE2.symm u))
  have hcz : ∀ u ∈ sphere (0 : E2) 1, (cz u : ℂ) = complexToE2.symm u := fun u hu => by
    have hn : ‖complexToE2.symm u‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 hu]
    rw [Circle.coe_exp]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (complexToE2.symm u), hn]
    simp
  have hczc : ContinuousOn cz (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (sphere (0 : E2) 1).domRestrict cz = fun u : sphere (0 : E2) 1 =>
          (⟨complexToE2.symm u, by rw [← hcz _ u.2]; exact (cz u).2⟩ : Circle) from
        funext fun u => Subtype.ext (hcz _ u.2)]
    exact (complexToE2.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hczi : InjOn cz (sphere 0 1) := fun u hu v hv huv => complexToE2.symm.injective (by
    rw [← hcz u hu, ← hcz v hv, huv])
  let a : E2 × ℝ → M := fun q => ι (b (cz q.1, q.2))
  have hγ : (fun u => a (u, 0)) '' sphere (0 : E2) 1 = ι '' c' j := by
    rw [← hfr, ← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, -, rfl⟩
      obtain ⟨s, hs⟩ := Circle.exp_surjective (cz u)
      refine ⟨Circle.exp (2 * Real.pi * (s / (2 * Real.pi))), ?_⟩
      simp only [a, comp_apply]
      have h2 : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp
      rw [← hs]
      conv_rhs => rw [← h2]
      rw [hbe, hcore, SimpleClosedCurve.ofCircle_apply]
    · rintro _ ⟨z, rfl⟩
      have hu : complexToE2 (z : ℂ) ∈ sphere (0 : E2) 1 := by simp [Circle.norm_coe]
      refine ⟨_, hu, ?_⟩
      have hzu : cz (complexToE2 z) = z := Subtype.ext (by rw [hcz _ hu]; simp)
      obtain ⟨s, hs⟩ := Circle.exp_surjective z
      simp only [a, comp_apply, hzu]
      have h2 : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp
      rw [← hs, ← h2, hbe, hcore, SimpleClosedCurve.ofCircle_apply]
  obtain ⟨sl, he', hd', hball⟩ := hV
  have h : SlabsInBody sl V F :=
    ⟨hVm, hVc, hVb, fun i => (he' i).1, fun i => (he' i).2.1, fun i => (he' i).2.2.1, hd'⟩
  obtain ⟨O, hO, hOeq⟩ := hι.isInducing.isOpen_iff.1 hPo
  have hOP : O ∩ F = ι '' P \ ((fun u => a (u, 0)) '' sphere 0 1 ∪ ⋃ i, ι '' c i) := by
    rw [hγ, ← image_iUnion, ← image_union, ← image_sdiff hι.injective, ← hOeq,
      image_preimage_eq_inter_range, hr]
  have hin' : (ι '' c j ∩ closure (ι '' P \ ι '' c j)).Nonempty := by
    obtain ⟨x, hx, hxc⟩ := hin
    refine ⟨ι x, mem_image_of_mem ι hx, ?_⟩
    rw [← image_sdiff hι.injective]
    exact image_closure_subset_closure_image hι.continuous (mem_image_of_mem ι hxc)
  have hout' : (ι '' c j ∩ closure (F \ ι '' P)).Nonempty := by
    obtain ⟨x, hx, hxc⟩ := hout
    refine ⟨ι x, mem_image_of_mem ι hx, closure_mono ?_
      (image_closure_subset_closure_image hι.continuous (mem_image_of_mem ι hxc))⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hr ▸ mem_range_self y, fun ⟨y', hy', e'⟩ => hy (hι.injective e' ▸ hy')⟩
  obtain ⟨sl', h', hball', hrim⟩ := h.exists_replace hball (fun i => (he' i).2.2.2) (a := a)
    ((hι.continuous.comp hb.continuous).comp_continuousOn
      ((hczc.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd))
    (fun q hq q' hq' hqq => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hb.injective (hι.injective hqq))
      exact Prod.ext (hczi hq.1 hq'.1 h1) h2)
    (fun q _ => hr ▸ mem_range_self _)
    (fun l => disjoint_left.2 <| by
      rintro _ ⟨q, -, rfl⟩ ⟨x, hx, hxq⟩
      obtain rfl := hι.injective hxq
      obtain ⟨s, hs⟩ := Circle.exp_surjective (cz q.1)
      have h2 : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp
      rw [← hs, ← h2, hbe] at hx
      exact heU (mem_range_self _) (mem_iUnion_of_mem l hx))
    (P := ι '' P) (O := O) (hPc.image hι.continuous).isClosed hO hOP (j := j)
    (image_mono hjP) hin' hout'
  refine ⟨sl', fun i => ⟨h'.isEmbedding i, h'.range_subset i, h'.mem_iff i, ?_⟩, h'.disjoint,
    hball'⟩
  rw [hrim, hγ]
  rcases eq_or_ne i j with rfl | hij
  · rw [update_self]
  · rw [update_of_ne hij]
    show ι '' c i = ι '' c' i
    rw [hsame i hij]

namespace PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A handleslide keeps the manifold. -/
theorem DefinesManifold.of_slide {H H' : PointedHeegaardDiagram} (hM : H.DefinesManifold M)
    {d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    (hs : H.curves.IsHandleslide d) (hc : H.IsCurveChange d H') : H'.DefinesManifold M := by
  obtain ⟨ι, U, V, hι, hsp, hr, hU, hV⟩ := hM
  obtain ⟨hdα, hdβ, _, _, _, _, _, _, rfl⟩ := hc
  have hcpt : ∀ {g : ℕ} {W : Set M}, IsHandlebody g W → IsCompact W := fun hW =>
    isCompact_iff_compactSpace.2 hW.compactSpace
  rcases hs.2 with ⟨hs, hkeep⟩ | ⟨hs, hkeep⟩
  · refine ⟨ι, U, V, hι, hsp, hr, ?_, by show BoundsDiscSystem V _ _; rw [hkeep]; exact hV⟩
    exact hU.of_circleSlide H.orientation hι hr
      hsp.isHandlebody_left.isTopologicalManifoldWithBoundary (hcpt hsp.isHandlebody_left)
      hsp.inter_eq_boundary_left (fun i => (H.isCompact_alpha i).isClosed) hdα hs
  · refine ⟨ι, U, V, hι, hsp, hr, by show BoundsDiscSystem U _ _; rw [hkeep]; exact hU, ?_⟩
    exact hV.of_circleSlide H.orientation hι hr
      hsp.isHandlebody_right.isTopologicalManifoldWithBoundary (hcpt hsp.isHandlebody_right)
      hsp.inter_eq_boundary_right (fun i => (H.isCompact_beta i).isClosed) hdβ hs

end PointedHeegaardDiagram

end Canon.Floer.Heegaard
