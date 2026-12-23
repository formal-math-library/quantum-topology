/-
The arcs in which a sheet crosses the annuli of a sutured manifold.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.Knot.AlexanderOne.Chain.LocalInjective
import Canon.Lemmas.Links5.Proofs.SuturedCut.SheetFlow
import Canon.Sutured.DecomposingSurface

/-!
# The crossing arcs of a sheet

In a copy of a piece with narrow annuli a sheet meets the annuli in the orbits of a flow along its
rim.  So the components of this intersection are arcs that run from one edge of an annulus to the
other one and meet the suture once.

## Main results

* `Links5.SuturedCut.isCrossingArc_connectedComponentIn`
-/

open scoped Manifold ContDiff
open Set Function Sutured Canon Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The rim of a sheet meets the sutures in isolated points. -/
theorem isDiscrete_rim_inter_sutures (hφ : P.IsSheet φ) : IsDiscrete (P.rim φ ∩ P.sutures) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun y => (P.height y, P.sign y, (φ y).im) :=
    P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hφ.contMDiff_im)
  have hs := hφ.transverse_sutures x hx.1.1 hx.2.2 hx.1.2
  have hi : Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, (φ y).im)) x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ from
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, (φ y).im)) x).toLinearMap)
      (by simp)).2 hs
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 <|
    ((continuous_id.prodMk continuous_const).tendsto x).eventually <|
      Knot.AlexanderOne.Chain.eventually_eq_of_injective_mfderiv ((hG x).of_le (by simp)) hi
  refine ⟨U, hUo, Subset.antisymm (fun y hy => hU y hy.1 ?_) (singleton_subset_iff.2 ⟨hxU, hx⟩)⟩
  have key : ∀ z ∈ P.rim φ ∩ P.sutures, (P.height z, P.sign z, (φ z).im) = (0 : ℝ × ℝ × ℝ) :=
    fun z hz => Prod.ext hz.1.1 (Prod.ext hz.2.2 (by simp [hz.1.2]))
  exact (key y hy.2).trans (key x hx).symm

variable [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **The crossing arcs.**  With annuli of the width `δ`, up to which the flow keeps the rim and
raises the suture function at unit speed, the sheet crosses the annuli in arcs. -/
theorem isCrossingArc_connectedComponentIn (hφ : P.IsSheet φ) {Ψ : ℝ → N → N}
    {Y : N → EuclideanSpace ℝ (Fin 3)} (hΨ : IsFlowOf Ψ Y) {δ : ℝ} (hδ : 0 < δ)
    (hrim : ∀ x ∈ P.rim φ, |P.sign x| ≤ δ → ∀ τ, |τ| ≤ 2 * δ →
      Ψ τ x ∈ P.rim φ ∧ P.sign (Ψ τ x) = P.sign x + τ)
    {e : M → N} (he : γ.IsSideCopy oN P.height P.sign e)
    (hA : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, P.sign (e (γ.collar i (z, t))) = δ * t)
    (hann : ∀ x ∈ (𝓡∂ 3).boundary M, |P.sign (e x)| ≤ δ → x ∈ γ.annuli) {F : Set M}
    (hF : ∀ x, x ∈ F ↔ φ (e x) = 1) (i : Fin γ.numAnnuli) {y : M}
    (hy : y ∈ F ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    IsCrossingArc γ i
      (connectedComponentIn (F ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y) := by
  set A : Fin γ.numAnnuli → Set M := fun j => γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hAb : ∀ j, A j ⊆ (𝓡∂ 3).boundary M := fun j =>
    (image_subset_range _ _).trans (γ.collar_subset j)
  have hb0 : ∀ x, x ∈ (𝓡∂ 3).boundary M ↔ P.height (e x) = 0 := fun x =>
    ⟨fun hx => he.image_boundary.subset (mem_image_of_mem e hx), fun hx => by
      obtain ⟨x', hx', h⟩ := he.image_boundary.superset hx
      exact he.isEmbedding.injective h ▸ hx'⟩
  have hAs : ∀ j, ∀ x ∈ A j, |P.sign (e x)| ≤ δ := by
    rintro j _ ⟨⟨z, t⟩, ht, rfl⟩
    rw [hA j z t ht, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_le.2 ht)
  have hFr : ∀ x ∈ F ∩ A i, e x ∈ P.rim φ := fun x hx => ⟨(hb0 x).1 (hAb i hx.2), (hF x).1 hx.1⟩
  -- the orbit through the point
  set s : ℝ := P.sign (e y)
  have hs : |s| ≤ δ := hAs i y hy.2
  set a : ℝ → N := fun t => Ψ (δ * t - s) (e y)
  have ha : ∀ t ∈ Icc (-1 : ℝ) 1, a t ∈ P.rim φ ∧ P.sign (a t) = δ * t := fun t ht => by
    have h1 := hrim (e y) (hFr y hy) hs (δ * t - s) (by
      have h1 := abs_le.1 hs
      exact abs_le.2 ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
    exact ⟨h1.1, h1.2.trans (by ring)⟩
  have hlift : ∀ t : Icc (-1 : ℝ) 1, ∃ x, e x = a t := fun t =>
    he.range_eq.superset (ha t t.2).1.1.ge
  choose b hb using hlift
  have hbc : Continuous b := he.isEmbedding.continuous_iff.2 <| by
    rw [show e ∘ b = fun t : Icc (-1 : ℝ) 1 => Ψ (δ * t - s) (e y) from funext hb]
    exact hΨ.contMDiff.continuous.comp (f := fun t : Icc (-1 : ℝ) 1 => ((δ * t - s : ℝ), e y))
      (by fun_prop)
  have hbs : ∀ t : Icc (-1 : ℝ) 1, P.sign (e (b t)) = δ * t := fun t => by
    rw [hb]
    exact (ha t t.2).2
  have hbF : ∀ t, b t ∈ F := fun t => (hF _).2 (by rw [hb]; exact (ha t t.2).1.2)
  have hbU : ∀ t, b t ∈ ⋃ j, A j := fun t =>
    hann _ ((hb0 _).2 (by rw [hb]; exact (ha t t.2).1.1)) <| by
      rw [hbs, abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (abs_le.2 t.2)
  have hdiv : ∀ {r : ℝ}, |r| ≤ δ → r / δ ∈ Icc (-1 : ℝ) 1 := fun {r} hr => abs_le.1 <| by
    rw [abs_div, abs_of_pos hδ]
    exact div_le_one_of_le₀ hr hδ.le
  have hby : b ⟨s / δ, hdiv hs⟩ = y := he.isEmbedding.injective <| by
    rw [hb]
    simp only [a]
    rw [mul_div_cancel₀ s hδ.ne', sub_self, hΨ.map_zero]
  -- it stays in the annulus
  have hAc : ∀ j, IsCompact (A j) := fun j => by
    have : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 := by ext; simp
    exact (this ▸ isCompact_univ.prod isCompact_Icc).image (γ.collar j).contMDiff.continuous
  have hAd : ∀ j ≠ i, Disjoint (A i) (A j) := fun j hj =>
    (γ.collar_disjoint hj.symm).mono (image_subset_range _ _) (image_subset_range _ _)
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hbi : ∀ t, b t ∈ A i := by
    have h := (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hbc)) (A i)
      (⋃ j : {j // j ≠ i}, A j) (hAc i).isClosed
      (isClosed_iUnion_of_finite fun j => (hAc j).isClosed) ?_ ?_
    · rcases h with h | h
      · exact fun t => h (mem_range_self t)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (h ⟨_, hby⟩)
        exact ((hAd j j.2).ne_of_mem hy.2 hj rfl).elim
    · rintro _ ⟨t, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hbU t)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
    · refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx.2.2
      exact (hAd j j.2).ne_of_mem hx.2.1 hj rfl
  -- it fills the component
  set C := connectedComponentIn (F ∩ A i) y
  have hC : C = range b := by
    refine Subset.antisymm (fun x hx => ?_) ((isPreconnected_range hbc).subset_connectedComponentIn
      ⟨_, hby⟩ (range_subset_iff.2 fun t => ⟨hbF t, hbi t⟩))
    set p : M → N := fun x => Ψ (-P.sign (e x)) (e x)
    have hp : Continuous p := hΨ.contMDiff.continuous.comp (f := fun x => (-P.sign (e x), e x))
      ((P.contMDiff_sign.continuous.comp he.contMDiff.continuous).neg.prodMk
        he.contMDiff.continuous)
    have hpC : p '' C ⊆ P.rim φ ∩ P.sutures := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' := connectedComponentIn_subset _ _ hx
      have h := hrim (e x) (hFr x hx') (hAs i x hx'.2) (-P.sign (e x))
        (by rw [abs_neg]; linarith [hAs i x hx'.2])
      exact ⟨h.1, h.1.1, h.2.trans (add_neg_cancel _)⟩
    have hsub : (p '' C).Subsingleton := (IsPreconnected.isDiscrete_iff_subsingleton
      (isPreconnected_connectedComponentIn.image p hp.continuousOn)).1
        ((isDiscrete_rim_inter_sutures hφ).mono hpC)
    have hx' := connectedComponentIn_subset _ _ hx
    have hpx : p x = p y := hsub (mem_image_of_mem p hx)
      (mem_image_of_mem p (mem_connectedComponentIn hy))
    refine ⟨⟨P.sign (e x) / δ, hdiv (hAs i x hx'.2)⟩, he.isEmbedding.injective ?_⟩
    rw [hb]
    simp only [a]
    rw [mul_div_cancel₀ _ hδ.ne', sub_eq_add_neg, hΨ.map_add]
    refine (congrArg (Ψ (P.sign (e x))) hpx.symm).trans ?_
    rw [← hΨ.map_add, add_neg_cancel, hΨ.map_zero]
  have hbinj : Injective b := fun t t' h => Subtype.ext <| mul_left_cancel₀ hδ.ne' <| by
    rw [← hbs, ← hbs, h]
  have hcoord : ∀ t : Icc (-1 : ℝ) 1, ∃ z, b t = γ.collar i (z, (t : ℝ)) := fun t => by
    obtain ⟨⟨z, t'⟩, ht', h⟩ := hbi t
    have h1 := hA i z t' ht'
    rw [h, hbs] at h1
    exact ⟨z, by rw [← h, mul_left_cancel₀ hδ.ne' h1]⟩
  let h : unitInterval ≃ₜ C := ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm.trans
    (hbc.isClosedEmbedding hbinj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hC.symm)
  have hh : ∀ t, (h t : M) = b ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm t) := fun _ => rfl
  obtain ⟨z, hz⟩ := hcoord ⟨-1, by norm_num⟩
  obtain ⟨z', hz'⟩ := hcoord ⟨1, by norm_num⟩
  obtain ⟨w, hw⟩ := hcoord ⟨0, by norm_num⟩
  refine ⟨⟨h, z, z', ?_, ?_⟩, w, ?_, fun w' hw' => ?_⟩
  · rw [hh, ← hz]
    congr 1
    ext
    simp
  · rw [hh, ← hz']
    congr 1
    ext
    simp
  · exact hC ▸ ⟨_, hw⟩
  · obtain ⟨t, ht⟩ : γ.suture i w' ∈ range b := hC ▸ hw'
    have h1 : P.sign (e (γ.suture i w')) = δ * (0 : ℝ) := hA i w' 0 (by norm_num)
    rw [← ht, hbs] at h1
    have h2 : t = ⟨0, by norm_num⟩ := Subtype.ext (mul_left_cancel₀ hδ.ne' h1)
    have h3 : γ.collar i (w', 0) = γ.collar i (w, 0) := ht.symm.trans (h2 ▸ hw)
    exact congrArg Prod.fst ((γ.collar_isEmbedding i).injective h3)

end Links5.SuturedCut

end
