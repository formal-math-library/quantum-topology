import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves

/-!
# Parts of a level cut out by independent functions

A subset of a three-manifold that near each of its points is the part of the zeros of one function
where further functions are not negative, all differentials being independent, is a surface with
boundary; its boundary consists of the points at which one of the further functions vanishes.

## Main results

* `Canon.isTopologicalManifoldWithBoundary_corneredLevel`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {ι : Type} [Fintype ι] {t : N → ℝ} {σ : ι → N → ℝ} {A : Set N}

/-- About a point of the part there is a chart to a closed convex set of the plane with interior,
on the frontier of which the point lies just when one of the functions vanishes at it. -/
private theorem exists_convex_chart (ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t)
    (hσ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ i))
    (hA : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ A ↔ (t y = 0 ∧ ∀ i, σ i x = 0 → 0 ≤ σ i y))
    (hind : ∀ x ∈ A, ∀ (c : ℝ) (v : ι → ℝ), ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) t x w = c ∧
      ∀ i, σ i x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ i) x w = v i) (x : A) :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ C ∧ IsClosed C ∧ (interior C).Nonempty ∧
      ∃ c : OpenPartialHomeomorph A C, x ∈ c.source ∧
        ((c x : EuclideanSpace ℝ (Fin 2)) ∈ frontier C ↔ ∃ i, σ i x = 0) := by
  classical
  let J := {i // σ i (x : N) = 0}
  let G : N → ℝ × (J → ℝ) := fun y => (t y, fun j => σ j.1 y)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × (J → ℝ)) ∞ G :=
    ht.prodMk_space (contMDiff_pi_space.2 fun j => hσ j.1)
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × (J → ℝ)) G x) := by
    intro a
    obtain ⟨w, hw, hw'⟩ := hind x x.2 a.1 fun i => if h : σ i (x : N) = 0 then a.2 ⟨i, h⟩ else 0
    refine ⟨w, ?_⟩
    have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × (J → ℝ)) G x := (hG x).mdifferentiableAt (by simp)
    refine Prod.ext ?_ (funext fun j => ?_)
    · have h := (ContinuousLinearMap.fst ℝ ℝ (J → ℝ)).hasFDerivAt.hasMFDerivAt.comp (x : N)
        hm.hasMFDerivAt
      exact (DFunLike.congr_fun (h.mfderiv (f := t)) w).symm.trans hw
    · have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).comp
        (ContinuousLinearMap.snd ℝ ℝ (J → ℝ))).hasFDerivAt.hasMFDerivAt.comp (x : N)
        hm.hasMFDerivAt
      refine ((DFunLike.congr_fun (h.mfderiv (f := σ j.1)) w).symm.trans (hw' j.1 j.2)).trans ?_
      exact dif_pos j.2
  have hle : 1 + Fintype.card J ≤ 3 := by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × (J → ℝ) :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × (J → ℝ)) G x
    have h := D.toLinearMap.finrank_range_le
    rw [LinearMap.range_eq_top.2 (show Surjective D.toLinearMap from hsurj), finrank_top,
      Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace_fin] at h
    exact h
  obtain ⟨e₀, hxe₀, he₀⟩ := exists_submersionChart hG hsurj (k := 2 - Fintype.card J) (by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card]; omega)
  obtain ⟨W, hWA, hW, hxW⟩ := eventually_nhds_iff.1 (hA x x.2)
  let e := e₀.restrOpen W hW
  have hxe : (x : N) ∈ e.source := ⟨hxe₀, hxW⟩
  have he : ∀ y ∈ e.source, (e y).1 = G y := fun y hy => he₀ y hy.1
  obtain ⟨κ⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (𝕜 := ℝ) (E := (J → ℝ) × EuclideanSpace ℝ (Fin (2 - Fintype.card J)))
    (F := EuclideanSpace ℝ (Fin 2)) (by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]
      omega)
  let C₀ : Set ((J → ℝ) × EuclideanSpace ℝ (Fin (2 - Fintype.card J))) := {v | ∀ j, 0 ≤ v.1 j}
  let C : Set (EuclideanSpace ℝ (Fin 2)) := κ.symm ⁻¹' C₀
  have hC₀ : C₀ = Set.pi univ (fun _ : J => Ici (0 : ℝ)) ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin (2 - Fintype.card J)))) := by
    ext v
    simp [C₀, Pi.le_def]
  have hint : ∀ v, κ v ∈ interior C ↔ ∀ j, 0 < v.1 j := fun v => by
    have h : interior C = κ.symm ⁻¹' interior C₀ :=
      (κ.symm.toHomeomorph.preimage_interior C₀).symm
    rw [h, mem_preimage, κ.symm_apply_apply, hC₀, interior_prod_eq,
      interior_pi_set finite_univ]
    simp
  have hclosed : IsClosed C := by
    refine IsClosed.preimage κ.symm.continuous ?_
    rw [hC₀]
    exact (isClosed_set_pi fun j _ => isClosed_Ici).prod isClosed_univ
  have hconv : Convex ℝ C := by
    refine Convex.linear_preimage (𝕜 := ℝ) ?_ κ.symm.toLinearEquiv.toLinearMap
    rw [hC₀]
    exact (convex_pi fun j _ => convex_Ici (0 : ℝ)).prod convex_univ
  refine ⟨C, hconv, hclosed, ⟨κ (fun _ => 1, 0), (hint _).2 fun _ => one_pos⟩, ?_⟩
  -- the chart
  let g : (J → ℝ) × EuclideanSpace ℝ (Fin (2 - Fintype.card J)) → N := fun v =>
    e.symm ((0, v.1), v.2)
  let f : A → C := fun y => ⟨κ (fun j => max (σ j.1 y) 0, (e y).2), fun j => by
    rw [κ.symm_apply_apply]
    exact le_max_right _ _⟩
  let T : Set C := {v | ((0, (κ.symm v).1), (κ.symm v).2) ∈ e.target}
  have hmem : ∀ v : C, v ∈ T → g (κ.symm v) ∈ A ∧ e (g (κ.symm v)) =
      ((0, (κ.symm v).1), (κ.symm v).2) := fun v hv => by
    have hy := e.map_target hv
    have hr : e (g (κ.symm v)) = ((0, (κ.symm v).1), (κ.symm v).2) := e.right_inv hv
    refine ⟨(hWA _ hy.2).2 ?_, hr⟩
    have h₁ : G (g (κ.symm v)) = (0, (κ.symm v).1) := by rw [← he _ hy, hr]
    exact ⟨congrArg Prod.fst h₁, fun i hi =>
      (v.2 ⟨i, hi⟩).trans_eq (congrFun (congrArg Prod.snd h₁) ⟨i, hi⟩).symm⟩
  have hf : ∀ y : A, (y : N) ∈ e.source →
      ((0, (κ.symm (f y)).1), (κ.symm (f y)).2) = e y := fun y hy => by
    have hy' := (hWA _ hy.2).1 y.2
    simp only [f, κ.symm_apply_apply]
    refine Prod.ext ((he _ hy).trans (Prod.ext hy'.1 (funext fun j => ?_))).symm rfl
    exact (max_eq_left (hy'.2 j.1 j.2)).symm
  let c : OpenPartialHomeomorph A C :=
    { toFun := f
      invFun := fun v => if h : g (κ.symm v) ∈ A then ⟨_, h⟩ else x
      source := {y | (y : N) ∈ e.source}
      target := T
      map_source' := fun y hy => by
        show ((0, (κ.symm (f y)).1), (κ.symm (f y)).2) ∈ e.target
        rw [hf y hy]
        exact e.map_source hy
      map_target' := fun v hv => by
        simp only [(hmem v hv).1, dite_true, mem_ofPred_eq]
        exact e.map_target hv
      left_inv' := fun y hy => by
        have h : g (κ.symm (f y)) = y := by
          simp only [g, hf y hy, e.left_inv hy]
        rw [dif_pos (h.symm ▸ y.2)]
        exact Subtype.ext h
      right_inv' := fun v hv => by
        obtain ⟨hA', hr⟩ := hmem v hv
        have h₁ : G (g (κ.symm v)) = (0, (κ.symm v).1) := by rw [← he _ (e.map_target hv), hr]
        simp only [hA', dite_true]
        refine Subtype.ext ((congrArg κ (Prod.ext (funext fun j => ?_) ?_)).trans
          (κ.apply_symm_apply _))
        swap
        · exact ((congrArg Prod.snd hr :) : (e (g (κ.symm v))).2 = _)
        exact (congrArg (max · 0) (congrFun (congrArg Prod.snd h₁) j)).trans (max_eq_left (v.2 j))
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage (by fun_prop)
      continuousOn_toFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        refine κ.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
        · exact (continuous_pi fun j : J => ((hσ j.1).continuous.comp continuous_subtype_val).max
            continuous_const).continuousOn
        · exact continuous_snd.comp_continuousOn
            (e.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy)
      continuousOn_invFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        refine (e.continuousOn_symm.comp (f := fun v : C => ((0, (κ.symm v).1), (κ.symm v).2))
          (Continuous.continuousOn (by fun_prop)) fun v hv => hv).congr fun v hv => ?_
        show ((if h : g (κ.symm v) ∈ A then ⟨_, h⟩ else x : A) : N) = _
        rw [dif_pos (hmem v hv).1]
        rfl }
  refine ⟨c, hxe, ?_⟩
  have hx0 : ∀ j : J, max (σ j.1 x) 0 = 0 := fun j => by rw [j.2, max_self]
  rw [hclosed.frontier_eq]
  show ((f x : EuclideanSpace ℝ (Fin 2)) ∈ C \ interior C) ↔ _
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => ⟨(f x).2, fun h => ?_⟩⟩
  · by_contra! hne
    exact h.2 ((hint _).2 fun j => absurd j.2 (hne j.1))
  · exact ((hint _).1 h ⟨i, hi⟩).ne' (hx0 ⟨i, hi⟩)

/-- A part cut out of a level by independent functions is a surface whose boundary is the set of
points at which one of them vanishes. -/
theorem isTopologicalManifoldWithBoundary_corneredLevel [T2Space N] [SecondCountableTopology N]
    (ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t) (hσ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ i))
    (hA : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ A ↔ (t y = 0 ∧ ∀ i, σ i x = 0 → 0 ≤ σ i y))
    (hind : ∀ x ∈ A, ∀ (c : ℝ) (v : ι → ℝ), ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) t x w = c ∧
      ∀ i, σ i x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ i) x w = v i) :
    IsTopologicalManifoldWithBoundary 2 A ∧
      manifoldBoundary 2 A = {x : A | ∃ i, σ i x = 0} := by
  refine ⟨⟨inferInstance, inferInstance, fun x => ?_⟩, ext fun x => ?_⟩
  · obtain ⟨C, hC, hC', hne, c, hc, -⟩ := exists_convex_chart ht hσ hA hind x
    obtain ⟨d, hd⟩ := exists_chart_of_convex hC hC' hne (c x)
    exact ⟨c.trans d, hc, hd⟩
  · obtain ⟨C, hC, hC', hne, c, hc, hfr⟩ := exists_convex_chart ht hσ hA hind x
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff c hc,
      mem_manifoldBoundary_convex_iff hC hC' hne]
    exact hfr

end Canon

end
