/-
The classical limit of the trace of a knot whose curve lies in a face.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.KnotValue
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide

/-!
# The value of a knot over a curve in a face

A knot over a loop which meets no edge lifts to the disjoint triangles.  Two sides of its triangle
are glued; the knot then is over a null-homotopic loop whose component in the interior meets an
interior edge, and cutting along it again gives the value of the knot itself.

## Main statement

* `Skein.eval_mk_verticalKnot_of_forall_notMem_edgeSet`: the value.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace Skein

open SnakePaths FockGoncharovTorus RiseArcs

/-- **The value of a knot whose curve lies in a face.**  Given splitting homomorphisms, and on
disjoint triangles the exchange of ends and the value of a returning arc, a quantum trace at
`q = 1` takes on a vertically framed knot over a generic loop off the edges, with `c`
self-crossings, the value `(-1) ^ ((n - 1) (c + 1)) n`. -/
theorem eval_mk_verticalKnot_of_forall_notMem_edgeSet {n : ℕ} (hn : 0 < n)
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), IsPuncturedBordered o → IsEdgeGluing o₀ o a b pr →
      ∃! θ : StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] StatedSLnSkein n o₀ ℂ ((1 : ℂˣ) ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ)
    {F : Type v} [Fintype F]
    (hlocal : ∀ (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
      [IsManifold (𝓡∂ 2) ∞ D] (oD : Manifold.Orientation (𝓡∂ 2) D) (E₀ : Type t)
      (τ : IdealTriangulation D F E₀), τ.IsSmooth (𝓡∂ 2) oD →
      Injective (fun p : F × Fin 3 => τ.side p.1 p.2) →
        HasEndExchange n oD ℂ ((1 : ℂˣ) ^ n) (IsTransverseArc (D := D)) ∧
          ∀ y : τ.smallVertices n → ℂˣ, HasTurnValue n oD ℂ τ y)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] FockGoncharovTorus ℂ (1 : ℂˣ) lam n))
    (hTr : IsSLnQuantumTrace n 1 Tr)
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {E : Type t}
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
    {α : C(AddCircle (1 : ℝ), S)} (hα : IsGenericLoop (𝓡∂ 2) α)
    {W : FramedWeb (𝓡∂ 2) S n} (hW : W.IsVerticalKnot α)
    (hoff : ∀ (s : ℝ) e, α (s : AddCircle (1 : ℝ)) ∉ lam.edgeSet e)
    (x : lam.smallVertices n → ℂˣ) :
    eval x (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
      signPow n (({p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p}.ncard : ℕ) + 1 : ZMod 2) * n := by
  classical
  have := lam.t2Space
  obtain ⟨hsmα, hregα, hintα, η, hη, hηp, hηsep, hfr, hv, hst⟩ := hW.exists_heights
  -- the lifted knot on the disjoint triangles
  obtain ⟨D, _, _, _, oD, E₀, τ, hτ, pr, hpr, hsep, hsm, hpres, hsum⟩ :=
    exists_triangles_stateSum hn hsplit Tr hTr S o E lam h
  have := τ.t2Space
  have hj : IsCutMap pr lam.interiorWall := isCutMap_of_faceMap hsep hsm hpres hpr
  have hcirc : ∀ s : AddCircle (1 : ℝ), ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = s :=
    QuotientAddGroup.mk_surjective
  obtain ⟨α', hprα, hintα', hsmα'⟩ := hj.exists_lift_loop hsmα
    (fun s => by obtain ⟨r, rfl⟩ := hcirc s; exact hintα r) fun s hs => by
      obtain ⟨r, rfl⟩ := hcirc s
      obtain ⟨e, -, he⟩ := mem_interiorWall.1 hs
      exact hoff r e he
  set γ : ℝ → D := fun s => α' (s : AddCircle (1 : ℝ)) with hγ
  have hγα : pr ∘ γ = fun s : ℝ => α (s : AddCircle (1 : ℝ)) := funext fun s => hprα _
  have hregγ : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s ≠ 0 := fun s h0 => hregα s (by
    rw [← hγα, mfderiv_comp s (hj.contMDiff.mdifferentiableAt (by simp))
      (hsmα'.mdifferentiableAt (by simp)), h0, ContinuousLinearMap.comp_zero]
    rfl)
  have hpU : IsWebParam n (fun _ : Fin 1 => verticalCurve (𝓡∂ 2) γ η)
      (Fin.elim0 : Fin 0 → _) :=
    isWebParam_verticalCurve hsmα' hη (fun s => by simp [hγ]) hηp hregγ (fun s => hintα' _)
      fun s s' e e' => hηsep s s' (by rw [← hprα, ← hprα]; exact congrArg pr e) e'
  obtain ⟨U, hUf, hUv, hUs⟩ := exists_framedWeb_verticalCurve hpU
  obtain ⟨hWT, hlifts⟩ := hj.lifts_verticalKnot hsmα' (fun s => hintα' _) hη
    (W := W) (hγα ▸ isWebParam_verticalCurve hsmα hη (fun s => by simp) hηp hregα hintα hηsep)
    (hγα ▸ hfr) hv hst hUf hUv hUs
  obtain ⟨yD, hpush⟩ := exists_pushValues_eq hpr x
  rw [← hpush, hsum yD W hWT, hlifts, finsum_mem_singleton]
  have hinjα' : InjOn pr (range α') := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    refine hj.eq_of_notMem_wall e fun hw => ?_
    have hb := ((hj.mem_wall_iff _).1 hw).1
    rw [← (𝓡∂ 2).compl_interior] at hb
    exact hb (hintα' a)
  let prC : C(D, S) := ⟨pr, hj.continuous⟩
  have hcomp : prC.comp α' = α := ContinuousMap.ext hprα
  have hgen' : IsGenericLoop (𝓡∂ 2) α' :=
    (isGenericLoop_comp_iff (φ := prC) hj.contMDiff hj.injective_mfderiv hsmα' hinjα').1
      (hcomp.symm ▸ hα)
  rw [← hcomp, ncard_doublePoints_comp (φ := prC) hinjα']
  -- two sides of the triangle of the knot glued
  obtain ⟨f, p₀, hp₀⟩ := τ.exists_faceMap_eq (α' 0)
  have hbd : ∀ e, τ.IsBoundaryEdge e := isBoundaryEdge_of_injective hsep
  have hoffτ : ∀ s e, α' s ∉ τ.edgeSet e := fun s e he => by
    have := edgeSet_subset_boundary (hbd e) he
    rw [← (𝓡∂ 2).compl_interior] at this
    exact this (hintα' s)
  have hne : τ.side f 0 ≠ τ.side f 1 := fun e =>
    (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.snd (hsep (a₁ := (f, 0)) (a₂ := (f, 1)) e))
  have : Nonempty F := ⟨f⟩
  have : Fact (SideLeTwo (τ.shrinkGluedSide hne)) :=
    ⟨τ.sideLeTwo_shrinkGluedSide hne (hbd _) (hbd _)⟩
  set lam' := τ.shrinkGlued hne (hbd _) (hbd _) with hlam'
  have h' : lam'.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
    isSmooth_shrinkGlued hne (hbd _) (hbd _)
  set G := τ.shrinkGluedSelfGluing hne (hbd _) (hbd _) with hG
  have hGs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map := hτ.contMDiff_shrinkGluedMap hne hsep
  have hGo : oD.Preserves IdealRealization.orientation G.map :=
    hτ.preserves_shrinkGluedMap hne hsep
  have := lam'.t2Space
  have hmap : ∀ g z, G.map (τ.faceMap g z) = lam'.faceMap g z := G.map_faceMap
  obtain ⟨θ, hθ, -⟩ := hsplit _ D IdealRealization.orientation oD _ _ G.map h'.isPuncturedBordered
    (G.isEdgeGluing hGs hGo hτ.isPuncturedBordered)
  have hj' := G.isCutMap hGs fun z => by
    obtain ⟨A, hA, -⟩ := hGo z
    exact fun v w hvw => A.injective (by rw [hA, hA, hvw])
  -- the loop on the glued surface meets no edge
  have hoff' : ∀ s e, G.map (α' s) ∉ lam'.edgeSet e := fun s e he => by
    obtain ⟨g, z, hz⟩ := τ.exists_faceMap_eq (α' s)
    rw [← hz, hmap] at he
    obtain ⟨k, -, hk⟩ := (faceMap_mem_edgeSet_iff _).1 he
    exact hoffτ s _ (hz ▸ τ.faceMap_mem_edgeSet hk)
  have hintG : ∀ s, G.map (α' s) ∈ (𝓡∂ 2).interior _ := fun s => by
    have := hintα' s
    rw [← (𝓡∂ 2).compl_boundary] at this ⊢
    exact fun hb => this (hj'.mem_boundary _ hb)
  let GC : C(D, IdealRealization (τ.shrinkGluedSide hne)) := ⟨G.map, hj'.continuous⟩
  have hinjG : InjOn GC (range α') := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    refine hj'.eq_of_notMem_wall e fun hw => ?_
    have hb := ((hj'.mem_wall_iff _).1 hw).1
    rw [← (𝓡∂ 2).compl_interior] at hb
    exact hb (hintα' a)
  have hgen'' : IsGenericLoop (𝓡∂ 2) (GC.comp α') :=
    (isGenericLoop_comp_iff (φ := GC) hj'.contMDiff hj'.injective_mfderiv hsmα' hinjG).2 hgen'
  have hp' : IsWebParam n (fun _ : Fin 1 => verticalCurve (𝓡∂ 2) (G.map ∘ γ) η)
      (Fin.elim0 : Fin 0 → _) := by
    refine isWebParam_verticalCurve (hGs.comp hsmα') hη (fun s => by simp [hγ]) hηp
      (fun s h0 => hregγ s ?_) (fun s => hintG _)
      fun s s' e e' => hηsep s s' ?_ e'
    · refine ContinuousLinearMap.ext_ring (hj'.injective_mfderiv (γ s) ?_)
      have h2 := mfderiv_comp s (hGs.mdifferentiableAt (by simp))
        (hsmα'.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s)
      rw [h0] at h2
      exact (congr($h2 (1 : ℝ))).symm.trans (map_zero _).symm
    · rw [← hprα, ← hprα]
      exact congrArg pr (hinjG (mem_range_self _) (mem_range_self _) e)
  obtain ⟨W', hW'f, hW'v, hW's⟩ := exists_framedWeb_verticalCurve hp'
  obtain ⟨-, hlifts'⟩ := hj'.lifts_verticalKnot hsmα' (fun s => hintα' _) hη hp' hW'f hW'v hW's
    hUf hUv hUs
  have hknot : W'.IsVerticalKnot (GC.comp α') :=
    FramedWeb.isVerticalKnot_of_verticalCurve (fun s => rfl) hp' hW'f hW'v hW's
  have hcut := congrArg (FockGoncharovTorus.eval yD) (DFunLike.congr_fun
    (hTr.1 _ D IdealRealization.orientation oD F _ E₀ lam' τ h' hτ _ _ G.map hmap θ hθ)
    (StatedSLnSkein.mk IdealRealization.orientation ℂ _ W'))
  simp only [AlgHom.comp_apply, eval_cutting] at hcut
  rw [hθ.2 W' (hlifts' ▸ singleton_nonempty U), hlifts', finsum_mem_singleton] at hcut
  rw [hcut]
  -- its component meets the glued edge
  have hw' : ∃ e, ¬ lam'.IsBoundaryEdge e ∧ (lam'.edgeSet e ∩ connectedComponentIn
      ((𝓡∂ 2).interior _) (GC.comp α' ((0 : ℝ) : AddCircle (1 : ℝ)))).Nonempty := by
    have hp₀pos : ∀ i, 0 < (p₀ : Fin 3 → ℝ) i := fun i => by
      refine lt_of_le_of_ne (p₀.2.1.1 i) fun hi => ?_
      have h2 : (p₀ : Fin 3 → ℝ) (i + 1 + 2) = 0 := by
        rw [(by decide : ∀ i : Fin 3, i + 1 + 2 = i) i, ← hi]
      exact hoffτ 0 _ (hp₀ ▸ τ.faceMap_mem_edgeSet h2)
    set q : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0] with hq
    set P : ℝ → Fin 3 → ℝ := fun r i => (1 - r) * (p₀ : Fin 3 → ℝ) i + r * q i with hP
    have hqnn : ∀ i, 0 ≤ q i ∧ q i ≤ 1 / 2 := by
      intro i
      fin_cases i <;> norm_num [hq]
    have hPm : ∀ r ∈ Icc (0 : ℝ) 1, P r ∈ idealTriangle := by
      intro r hr
      have hsum : ∑ i, (p₀ : Fin 3 → ℝ) i = 1 := p₀.2.1.2
      refine ⟨⟨fun i => add_nonneg (mul_nonneg (by linarith [hr.2]) (hp₀pos i).le)
        (mul_nonneg hr.1 (hqnn i).1), ?_⟩, fun i hi => ?_⟩
      · rw [Fin.sum_univ_three] at hsum ⊢
        simp only [hP, hq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (1 - r) * hsum
      · have h1 : (p₀ : Fin 3 → ℝ) i < 1 := by
          rw [Fin.sum_univ_three] at hsum
          have := hp₀pos 0
          have := hp₀pos 1
          have := hp₀pos 2
          fin_cases i <;> simp <;> linarith
        have h2 : q i < 1 := by linarith [(hqnn i).2]
        have : 0 ≤ (1 - r) * (1 - (p₀ : Fin 3 → ℝ) i) :=
          mul_nonneg (by linarith [hr.2]) (by linarith)
        rcases hr.2.lt_or_eq with hlt | rfl
        · have : 0 < (1 - r) * (1 - (p₀ : Fin 3 → ℝ) i) := mul_pos (by linarith) (by linarith)
          have : 0 ≤ r * (1 - q i) := mul_nonneg hr.1 (by linarith)
          simp only [hP] at hi
          linarith
        · simp only [hP] at hi
          linarith
    set T : Set (IdealRealization (τ.shrinkGluedSide hne)) :=
      range fun r : Icc (0 : ℝ) 1 => lam'.faceMap f ⟨P r, hPm r r.2⟩ with hT
    have hTc : IsPreconnected T := by
      have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
      refine isPreconnected_range ((lam'.continuous_faceMap f).comp (Continuous.subtype_mk ?_ _))
      simp only [hP]
      fun_prop
    have hedge : ¬ lam'.IsBoundaryEdge (lam'.side f 0) := fun hb => by
      refine ((G.isBoundaryEdge_edgeMap_iff (τ.side f 0)).1 ?_).2.1 rfl
      rwa [← G.side_faceMap]
    have hTi : T ⊆ (𝓡∂ 2).interior _ := by
      rintro _ ⟨⟨r, hr⟩, rfl⟩
      by_contra hb
      rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, not_not] at hb
      obtain ⟨e, he, hze⟩ := mem_boundary_iff.1 hb
      obtain ⟨k, hk, hk0⟩ := (faceMap_mem_edgeSet_iff _).1 hze
      have hk' : P r (k + 2) = 0 := hk0
      rcases hr.2.lt_or_eq with hlt | rfl
      · have : 0 < P r (k + 2) := add_pos_of_pos_of_nonneg
          (mul_pos (by linarith) (hp₀pos _)) (mul_nonneg hr.1 (hqnn _).1)
        linarith
      · obtain rfl : k = 0 := by
          simp only [hP, sub_self, zero_mul, one_mul, zero_add] at hk'
          fin_cases k <;> first | rfl | (simp [hq] at hk')
        exact hedge (hk ▸ he)
    refine ⟨_, hedge, lam'.faceMap f ⟨P 1, hPm 1 (right_mem_Icc.2 zero_le_one)⟩,
      lam'.faceMap_mem_edgeSet (show P 1 ((0 : Fin 3) + 2) = 0 by simp [hP, hq]), ?_⟩
    refine hTc.subset_connectedComponentIn ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, ?_⟩ hTi
      ⟨⟨1, right_mem_Icc.2 zero_le_one⟩, rfl⟩
    show lam'.faceMap f _ = G.map (α' ((0 : ℝ) : AddCircle (1 : ℝ)))
    rw [QuotientAddGroup.mk_zero, ← hp₀, hmap]
    exact congrArg _ (Subtype.ext (by simp [hP]))
  -- the word of the cut loop is trivial
  obtain ⟨yF, -, γ', m, t, f', a, b, y, L, hl, hhom, hLmap, hchain, hnd, hval⟩ :=
    exists_eval_mk_verticalKnot_eq_routeValue hn hsplit hlocal Tr hTr IdealRealization.orientation
      lam' h' hgen'' hknot hw' (pushValues hmap yD)
  rw [hval]
  obtain ⟨lab, hlab, hwords⟩ := lam'.exists_isSideLabel_crossingWord
  have hword : FreeGroup.mk (entryWord lab L) = 1 := by
    rw [show entryWord lab L = (steps m f' a b).map fun s => lab (entry s) from by
      rw [← hLmap, List.map_map]; rfl]
    exact (hwords hl).2.2 _ ((GC.comp α').continuous.comp (AddCircle.continuous_mk' 1))
      (fun s e => hoff' _ e) hhom
  have hM : IsPairing lam'.IsMate := ⟨IsMate.symm, fun hh => hh.1, IsMate.unique⟩
  rw [routeValue_eq_of_word_eq_one yF hM hlab ?_ hchain hnd hword,
    ncard_doublePoints_comp (φ := GC) hinjG, ← mul_assoc, ← signPow_add]
  intro hL
  rw [hL, List.map_nil, steps] at hLmap
  have := congrArg List.length hLmap
  simp only [List.length_nil, List.length_map, List.length_range] at this
  exact hl.pos.ne this

end Skein
