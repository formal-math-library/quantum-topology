/-
Decomposing surfaces shifted along the fibres of their product neighbourhoods.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.SupportedConj
import Canon.Lemmas.Sutured.Decomposition.Move

/-!
# Shifts along the fibres

A family of diffeomorphisms of the line, one for each point of the surface, that are the identity
outside `(-1, 1)`, moves the points of the product neighbourhood along its fibres.  It is an
isotopy that keeps the parts of the boundary, so the shifted surface has the same decomposition
and the same outer structures.

## Main definitions

* `Sutured.IsFibreMotion φ`: such a family, with a parameter.

## Main results

* `Sutured.DecomposingSurface.isDecomposingTube_comp`: the image of a surface under a preserving
  isotopy that fixes its points on the sutures is a decomposing surface.
* `Sutured.DecomposingSurface.isDecomposingTube_comp_of_crossing`: the same, when only the
  crossing arcs keep their points on the sutures.
* `Sutured.DecomposingSurface.exists_fibreIsotopy`: the isotopy of a family.
* `Sutured.DecomposingSurface.exists_shift`: the shifted surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology Manifold

noncomputable section

namespace Sutured

/-- The function `φ u (x, ·)` is for all `u` and `x` an increasing diffeomorphism of the line, the
identity outside `(-1, 1)` and for `u = 0`. -/
structure IsFibreMotion {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (φ : ℝ → S × ℝ → ℝ) : Prop where
  /-- The family is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
    fun a : ℝ × S × ℝ => φ a.1 a.2
  /-- It starts at the identity. -/
  zero : ∀ p, φ 0 p = p.2
  /-- Each member increases along each fibre. -/
  deriv_pos : ∀ u x t, 0 < deriv (fun s => φ u (x, s)) t
  /-- Each member is the identity outside `(-1, 1)`. -/
  eq_self : ∀ u (x : S) (t : ℝ), 1 ≤ |t| → φ u (x, t) = t

namespace IsFibreMotion

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {φ : ℝ → S × ℝ → ℝ}

/-- Each member increases along each fibre. -/
theorem strictMono (h : IsFibreMotion φ) (u : ℝ) (x : S) : StrictMono fun t => φ u (x, t) :=
  strictMono_of_deriv_pos fun t => h.deriv_pos u x t

/-- The fibre map is smooth. -/
theorem contDiff_fibre (h : IsFibreMotion φ) (u : ℝ) (x : S) :
    ContDiff ℝ ∞ fun t => φ u (x, t) :=
  (h.contMDiff.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))).contDiff

/-- The open interval is kept. -/
theorem abs_lt_one_iff (h : IsFibreMotion φ) (u : ℝ) (x : S) (t : ℝ) :
    |φ u (x, t)| < 1 ↔ |t| < 1 := by
  refine ⟨fun ht => not_le.1 fun h1 => ?_, fun ht => ?_⟩
  · rw [h.eq_self u x t h1] at ht
    exact not_lt.2 h1 ht
  · obtain ⟨h1, h2⟩ := abs_lt.1 ht
    have h3 := h.strictMono u x h1
    have h4 := h.strictMono u x h2
    simp only [h.eq_self u x (-1) (by simp), h.eq_self u x 1 (by simp)] at h3 h4
    exact abs_lt.2 ⟨h3, h4⟩

/-- The family has a smooth inverse. -/
theorem exists_inverse [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
    (h : IsFibreMotion φ) :
    ∃ ψ : ℝ → S × ℝ → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun a : ℝ × S × ℝ => ψ a.1 a.2) ∧
      (∀ u x t, φ u (x, ψ u (x, t)) = t) ∧ ∀ u x t, ψ u (x, φ u (x, t)) = t := by
  let Φ : ℝ × S × ℝ → ℝ × S × ℝ := fun a => (a.1, a.2.1, φ a.1 a.2)
  let J := 𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
  have hΦ : ContMDiff J J ∞ Φ :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk h.contMDiff)
  have hbij : Bijective Φ := by
    refine ⟨fun ⟨u, x, t⟩ ⟨u', x', t'⟩ e => ?_, fun ⟨u, x, t⟩ => ?_⟩
    · simp only [Φ, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, e⟩ := e
      rw [(h.strictMono u x).injective e]
    · by_cases ht : 1 ≤ |t|
      · exact ⟨(u, x, t), by simp [Φ, h.eq_self u x t ht]⟩
      · obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 ht)
        obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
          (h.contDiff_fibre u x).continuous.continuousOn
          (show t ∈ Icc _ _ from ⟨by simp only [h.eq_self u x (-1) (by simp)]; linarith,
            by simp only [h.eq_self u x 1 (by simp)]; linarith⟩)
        exact ⟨(u, x, s), by simp [Φ, hs]⟩
  have hproper : IsProperMap Φ := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hΦ.continuous, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := (hK.image (continuous_snd.comp continuous_snd)).isBounded.subset_closedBall 0
    refine (((hK.image continuous_fst).prod
      (isCompact_univ.prod (isCompact_Icc (a := -max R 1) (b := max R 1))))).of_isClosed_subset
      (hK.isClosed.preimage hΦ.continuous) fun ⟨u, x, t⟩ ha => ⟨⟨_, ha, rfl⟩, mem_univ _, ?_⟩
    refine abs_le.1 ?_
    by_cases ht : |t| ≤ 1
    · exact ht.trans (le_max_right _ _)
    · have h2 := hR ⟨_, ha, rfl⟩
      simp only [comp_apply, Φ, h.eq_self u x t (not_le.1 ht).le, Metric.mem_closedBall,
        dist_zero_right, Real.norm_eq_abs] at h2
      exact h2.trans (le_max_left _ _)
  have hd : ∀ a, Bijective (mfderiv J J Φ a) := by
    rintro ⟨u, x, t⟩
    set F := fun a : ℝ × S × ℝ => φ a.1 a.2
    let D : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
      mfderiv J 𝓘(ℝ, ℝ) F (u, x, t)
    have hF : HasMFDerivAt J 𝓘(ℝ, ℝ) F (u, x, t) D :=
      ((h.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : HasMFDerivAt J 𝓘(ℝ, ℝ) (Prod.fst : ℝ × S × ℝ → ℝ) (u, x, t)
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) := hasMFDerivAt_fst _
    have h2 : HasMFDerivAt J (𝓡∂ 2) (fun a : ℝ × S × ℝ => a.2.1) (u, x, t)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) :=
      (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (x, t)).comp (u, x, t)
        (hasMFDerivAt_snd (u, x, t))
    rw [show mfderiv J J Φ (u, x, t) = _ from (h1.prodMk (h2.prodMk hF)).mfderiv]
    have hD : D (0, 0, 1) = deriv (fun s => φ u (x, s)) t := by
      have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s : ℝ => ((u, x, s) : ℝ × S × ℝ)) t
          ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod
            (ContinuousLinearMap.id ℝ ℝ))) :=
        (hasMFDerivAt_const u t).prodMk ((hasMFDerivAt_const x t).prodMk (hasMFDerivAt_id t))
      have h5 : HasFDerivAt (fun s => φ u (x, s)) (D.comp ((0 : ℝ →L[ℝ] ℝ).prod
          ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)))) t :=
        hasMFDerivAt_iff_hasFDerivAt.1
          (HasMFDerivAt.comp (g := F) (f := fun s : ℝ => ((u, x, s) : ℝ × S × ℝ)) t hF h4)
      exact h5.hasDerivAt.deriv.symm
    have hpos : D (0, 0, 1) ≠ 0 := hD.symm ▸ (h.deriv_pos u x t).ne'
    have hsplit : ∀ a b c, D (a, b, c) = D (a, b, 0) + c * D (0, 0, 1) := fun a b c => by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      simp
    show Bijective fun a : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ => (a.1, a.2.1, D a)
    constructor
    · rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨h₁, h₂, e⟩ := e
      subst h₁ h₂
      rw [hsplit a₁ a₂ a₃, hsplit a₁ a₂ b₃] at e
      rw [mul_right_cancel₀ hpos (add_left_cancel e)]
    · rintro ⟨a, b, c⟩
      refine ⟨(a, b, (c - D (a, b, 0)) / D (0, 0, 1)), ?_⟩
      simp only [Prod.mk.injEq, true_and]
      refine (hsplit _ _ _).trans ?_
      rw [div_mul_cancel₀ _ hpos]
      ring
  obtain ⟨e, he⟩ := exists_diffeomorph_eq_of_isClosedMap hΦ hbij hproper.isClosedMap hd
  have key : ∀ u x t, e.symm (u, x, t) = (u, x, (e.symm (u, x, t)).2.2) := fun u x t => by
    have h1 := e.apply_symm_apply (u, x, t)
    simp only [he, Φ, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (Prod.ext h1.2.1 rfl)
  refine ⟨fun u p => (e.symm (u, p)).2.2,
    contMDiff_snd.comp (contMDiff_snd.comp e.symm.contMDiff), fun u x t => ?_, fun u x t => ?_⟩
  · have h1 := e.apply_symm_apply (u, x, t)
    rw [key u x t] at h1
    simp only [he, Φ, Prod.mk.injEq, true_and] at h1
    exact h1
  · show (e.symm (u, x, φ u (x, t))).2.2 = t
    rw [show (u, x, φ u (x, t)) = e (u, x, t) by rw [he], e.symm_apply_apply]

end IsFibreMotion

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A preserving isotopy maps each annulus to itself. -/
theorem SuturedManifold.IsPreservingIsotopy.image_annulus {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}
    (hG : γ.IsPreservingIsotopy G) (i : Fin γ.numAnnuli) (u : ℝ) :
    G u '' (γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) =
      γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  set A : Fin γ.numAnnuli → Set M := fun j => γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hA : γ.annuli = ⋃ j, A j := rfl
  have hAc : ∀ j, IsClosed (A j) := fun j => by
    refine ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (isClosed_Icc.preimage continuous_snd) fun p hp => ⟨mem_univ _, hp⟩).image
      (γ.collar j).contMDiff.continuous |>.isClosed
  have key : ∀ {H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}, γ.IsPreservingIsotopy H → ∀ q ∈ A i, H u q ∈ A i := by
    intro H hH q hq
    by_contra hu
    have hc : Continuous fun r : ℝ => H r q :=
      hH.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
    have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, A j) := (toFinite _).isClosed_biUnion fun j _ => hAc j
    have hcov : ∀ r, H r q ∈ A i ∪ ⋃ j ∈ {j | j ≠ i}, A j := fun r => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hA ▸ (hH.mem_annuli_iff r q).2 (hA ▸ mem_iUnion.2 ⟨i, hq⟩))
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_biUnion hji hj)
    obtain ⟨r, -, hr⟩ := isPreconnected_closed_iff.1 isPreconnected_univ
      ((fun r => H r q) ⁻¹' A i) ((fun r => H r q) ⁻¹' ⋃ j ∈ {j | j ≠ i}, A j)
      ((hAc i).preimage hc) (hcl.preimage hc) (fun r _ => hcov r)
      ⟨0, mem_univ _, by simpa [hH.zero] using hq⟩ ⟨u, mem_univ _, (hcov u).resolve_left hu⟩
    obtain ⟨j, hji, ⟨p, hp, hpe⟩⟩ := mem_iUnion₂.1 hr.2
    obtain ⟨p', -, hpe'⟩ := hr.1
    exact hji (γ.eq_of_collarToBoundary_eq (Subtype.ext (hpe.trans hpe'.symm) :
      γ.collarToBoundary j p = γ.collarToBoundary i p')).1
  show G u '' A i = A i
  refine Subset.antisymm (image_subset_iff.2 fun q hq => key hG q hq) fun q hq => ?_
  exact ⟨(G u).symm q, key hG.symm q hq, (G u).apply_symm_apply q⟩

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

open SuturedManifold in
/-- The image of a surface under a preserving isotopy that fixes the points of its crossing arcs on
the sutures is a decomposing surface. -/
theorem isDecomposingTube_comp_of_crossing {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}
    (hG : γ.IsPreservingIsotopy G) (hT : γ.tori = ∅)
    (hsut : ∀ i, ∀ p ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}, ∀ z,
      IsCrossingArc γ i (connectedComponentIn
        (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) p) →
      (p = γ.suture i z ∨ G 1 p = γ.suture i z) → G 1 p = p) :
    IsDecomposingTube γ fun p => G 1 (S.tube p) := by
  obtain ⟨hs, he, hd, hb, -, hf, ha⟩ := S.isDecomposingTube
  let g : M ≃ₜ M := (G 1).toHomeomorph
  refine ⟨(G 1).contMDiff.comp hs, g.isOpenEmbedding.comp he, fun p => ?_,
    fun p => Iff.trans (Set.ext_iff.1 ((G 1).preimage_boundary (n := ∞) (by simp)) _) (hb p),
    fun y hy => absurd hy.2 (by simp [hT]), fun x hx t ht => ?_, fun i y hy => ?_⟩
  · rw [show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (fun p => G 1 (S.tube p)) p = _ from
      mfderiv_comp p ((G 1).mdifferentiable (by simp) _) ((hs p).mdifferentiableAt (by simp))]
    exact (((G 1).isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (hd p)
  · obtain ⟨h1, h2, h3⟩ := hf x hx t ht
    exact ⟨by rw [hG.mem_rPlus_iff, hG.mem_rPlus_iff]; exact h1,
      by rw [hG.mem_rMinus_iff, hG.mem_rMinus_iff]; exact h2,
      by rw [hG.mem_annuli_iff, hG.mem_annuli_iff]; exact h3⟩
  set A := γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hgA : g '' A = A := hG.image_annulus i 1
  have hF : (fun p => G 1 (S.tube p)) '' {p : S.Surface × ℝ | p.2 = 0} ∩ A =
      g '' (S.tube '' {p | p.2 = 0} ∩ A) := by
    rw [image_inter g.injective, hgA, image_image]
    rfl
  rw [hF] at hy ⊢
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  rw [← g.image_connectedComponentIn hy₀]
  set C := connectedComponentIn (S.tube '' {p | p.2 = 0} ∩ A) y₀
  have hCS : C ⊆ S.carrier := fun q hq => (connectedComponentIn_subset _ _ hq).1
  have hedge : ∀ (h : M ≃ₜ M), h '' A = A → (∀ q, h q ∈ γ.rPlus ↔ q ∈ γ.rPlus) →
      (∀ q, h q ∈ γ.rMinus ↔ q ∈ γ.rMinus) → ∀ z,
      (∃ z', h (γ.collar i (z, 1)) = γ.collar i (z', 1)) ∧
        ∃ z', h (γ.collar i (z, -1)) = γ.collar i (z', -1) := fun h hh hp hm z => by
    constructor
    · obtain ⟨⟨z', t⟩, ht, hq⟩ := hh.subset
        (mem_image_of_mem h (mem_image_of_mem (γ.collar i) (show ((z, 1) : Circle × ℝ) ∈
          {p | p.2 ∈ Icc (-1 : ℝ) 1} by simp)))
      have : t = 1 := le_antisymm ht.2 ((γ.mem_rPlus_iff i (z', t)).1
        (hq.symm ▸ (hp _).2 ((γ.mem_rPlus_iff i (z, 1)).2 le_rfl)))
      exact ⟨z', by rw [← hq, this]⟩
    · obtain ⟨⟨z', t⟩, ht, hq⟩ := hh.subset
        (mem_image_of_mem h (mem_image_of_mem (γ.collar i) (show ((z, -1) : Circle × ℝ) ∈
          {p | p.2 ∈ Icc (-1 : ℝ) 1} by simp)))
      have : t = -1 := le_antisymm ((γ.mem_rMinus_iff i (z', t)).1
        (hq.symm ▸ (hm _).2 ((γ.mem_rMinus_iff i (z, -1)).2 le_rfl))) ht.1
      exact ⟨z', by rw [← hq, this]⟩
  have hge := hedge g hgA (hG.mem_rPlus_iff 1) (hG.mem_rMinus_iff 1)
  have hfix : ∀ q ∈ C, ∀ z, IsCrossingArc γ i C →
      (q = γ.suture i z ∨ G 1 q = γ.suture i z) → G 1 q = q := fun q hq z hc =>
    hsut i q ⟨hCS hq, (connectedComponentIn_subset _ _ hq).2⟩ z
      ((connectedComponentIn_eq hq).symm ▸ hc)
  rcases ha i y₀ hy₀ with hcross | ⟨⟨hC⟩, hsep, hside⟩
  · obtain ⟨⟨h, z, z', h0, h1⟩, z₀, hz₀, huniq⟩ := id hcross
    refine Or.inl ⟨?_, z₀, ?_, fun w hw => ?_⟩
    · obtain ⟨w, hw⟩ := (hge z).2
      obtain ⟨w', hw'⟩ := (hge z').1
      refine ⟨h.trans (g.image C), w, w', ?_, ?_⟩
      · show g (h 0 : M) = _
        rw [h0, hw]
      · show g (h 1 : M) = _
        rw [h1, hw']
    · exact ⟨_, hz₀, hfix _ hz₀ z₀ hcross (Or.inl rfl)⟩
    · obtain ⟨q, hq, hqw⟩ := hw
      refine huniq w ?_
      show γ.suture i w ∈ C
      rw [← hqw, show g q = q from hfix q hq w hcross (Or.inr hqw)]
      exact hq
  · refine Or.inr ⟨⟨(g.image C).symm.trans hC⟩, fun z z' hzz => ?_, fun x z hx => ?_⟩
    · have hgs : g.symm '' A = A := by
        conv_lhs => rw [← hgA]
        rw [← image_comp, g.symm_comp_self, image_id]
      have hgse := hedge g.symm hgs
        (fun q => (hG.symm).mem_rPlus_iff 1 q)
        (fun q => (hG.symm).mem_rMinus_iff 1 q)
      obtain ⟨w, hw⟩ := (hgse z).1
      obtain ⟨w', hw'⟩ := (hgse z').2
      have hne : γ.collar i (z, 1) ∈ A \ g '' C :=
        (connectedComponentIn_nonempty_iff.1 ⟨_, hzz⟩)
      have h2 := mem_image_of_mem g.symm hzz
      rw [g.symm.image_connectedComponentIn hne, image_sdiff g.symm.injective, hgs,
        show g.symm '' (g '' C) = C by rw [← image_comp, g.symm_comp_self, image_id],
        hw, hw'] at h2
      exact hsep w w' h2
    · obtain ⟨q, hq, hqx⟩ := hx
      have hx' : S.tube (x, 0) ∈ C := g.injective hqx ▸ hq
      obtain ⟨w, hw⟩ := (hedge g.symm (by
        conv_lhs => rw [← hgA]
        rw [← image_comp, g.symm_comp_self, image_id])
        (fun q => (hG.symm).mem_rPlus_iff 1 q)
        (fun q => (hG.symm).mem_rMinus_iff 1 q) z).1
      obtain ⟨ε, hε, hεm⟩ := hside x w hx'
      refine ⟨ε, hε, fun t ht => ?_⟩
      have h3 := hεm t ht
      have hne : γ.collar i (w, 1) ∈ A \ C := connectedComponentIn_nonempty_iff.1 ⟨_, h3⟩
      have h4 := mem_image_of_mem g h3
      rw [g.image_connectedComponentIn hne, image_sdiff g.injective, hgA,
        show g (γ.collar i (w, 1)) = γ.collar i (z, 1) by rw [← hw, g.apply_symm_apply]] at h4
      exact h4

/-- The image of a surface under a preserving isotopy that fixes its points on the sutures is a
decomposing surface. -/
theorem isDecomposingTube_comp {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M} (hG : γ.IsPreservingIsotopy G)
    (hT : γ.tori = ∅) (hsut : ∀ p ∈ S.carrier, ∀ i z,
      (p = γ.suture i z ∨ G 1 p = γ.suture i z) → G 1 p = p) :
    IsDecomposingTube γ fun p => G 1 (S.tube p) :=
  S.isDecomposingTube_comp_of_crossing hG hT fun i p hp z _ => hsut p hp.1 i z

/-- A map along the fibres, the identity outside `(-1, 1)`, keeps a part of the boundary that is
a union of the edge fibres. -/
theorem mem_iff_of_fibrewise {g : M → M} {η : S.Surface × ℝ → ℝ}
    (hg : ∀ p, g (S.tube p) = S.tube (p.1, η p)) (hgr : ∀ q ∉ range S.tube, g q = q)
    (hη1 : ∀ x t, 1 ≤ |t| → η (x, t) = t) (hη : ∀ x t, |t| < 1 → |η (x, t)| < 1) (P : Set M)
    (hP : P ⊆ (𝓡∂ 3).boundary M) (hPf : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, ∀ t ∈ Icc (-1 : ℝ) 1,
      (S.tube (x, t) ∈ P ↔ S.tube (x, 0) ∈ P)) (q : M) : g q ∈ P ↔ q ∈ P := by
  obtain ⟨-, -, -, hb, -, -, -⟩ := S.isDecomposingTube
  by_cases hq : q ∈ range S.tube
  · obtain ⟨⟨x, t⟩, rfl⟩ := hq
    rw [hg]
    by_cases hx : x ∈ (𝓡∂ 2).boundary S.Surface
    · by_cases ht : 1 ≤ |t|
      · rw [hη1 x t ht]
      · exact (hPf x hx _ (abs_le.1 (hη x t (not_le.1 ht)).le)).trans
          (hPf x hx t (abs_le.1 (not_le.1 ht).le)).symm
    · exact iff_of_false (fun h => hx ((hb (x, η (x, t))).1 (hP h)))
        fun h => hx ((hb (x, t)).1 (hP h))
  · rw [hgr q hq]

/-- A family of maps along the fibres, the identity outside `(-1, 1)`, moves the manifold
smoothly. -/
theorem contMDiff_fibreMap {η : ℝ → S.Surface × ℝ → ℝ}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun a : ℝ × S.Surface × ℝ => η a.1 a.2)
    (hη1 : ∀ u x t, 1 ≤ |t| → η u (x, t) = t) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      fun a : ℝ × M => collarConj S.tube (fun p => (p.1, η a.1 p)) a.2 := by
  obtain ⟨hs, he, hd, -, -, -, -⟩ := S.isDecomposingTube
  let c : ℝ × S.Surface × ℝ → ℝ × M := Prod.map id S.tube
  have hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) ∞ c :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      (isLocalDiffeomorph_of_isOpenEmbedding hs he hd)
  have hcinj : Injective c := injective_id.prodMap he.injective
  have hK : IsClosed (c '' {a | |a.2.2| ≤ 1}) := by
    have e : c '' {a | |a.2.2| ≤ 1} = univ ×ˢ (S.tube '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
      ext ⟨u, q⟩
      constructor
      · rintro ⟨⟨u', x, t⟩, ht, h⟩
        simp only [c, Prod.map_apply, id, Prod.mk.injEq] at h
        exact ⟨mem_univ _, (x, t), ⟨mem_univ _, abs_le.1 ht⟩, h.2⟩
      · rintro ⟨-, ⟨x, t⟩, ⟨-, ht⟩, rfl⟩
        exact ⟨(u, x, t), abs_le.2 ht, rfl⟩
    rw [e]
    exact isClosed_univ.prod ((isCompact_univ.prod isCompact_Icc).image hs.continuous).isClosed
  have h := contMDiff_collarConj_of_isClosed (Θ := fun a => (a.1, a.2.1, η a.1 a.2)) hc hcinj
    (contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk hη)) hK
    fun ⟨u, x, t⟩ hq => by
      simp only [mem_ofPred_eq, not_le] at hq
      simp [hη1 u x t hq.le]
  refine (contMDiff_snd.comp h).congr fun ⟨u, q⟩ => ?_
  by_cases hq : q ∈ range S.tube
  · obtain ⟨p, rfl⟩ := hq
    rw [collarConj_apply he.injective, comp_apply,
      show ((u, S.tube p) : ℝ × M) = c (u, p) from rfl, collarConj_apply hcinj]
    rfl
  · have hq' : ((u, q) : ℝ × M) ∉ range c := fun ⟨a, ha⟩ => hq ⟨a.2, congrArg Prod.snd ha⟩
    rw [collarConj_of_notMem_range hq, comp_apply, collarConj_of_notMem_range hq']

/-- A fibre motion is an isotopy of the manifold that moves the points of the neighbourhood along
its fibres. -/
theorem exists_fibreIsotopy {φ : ℝ → S.Surface × ℝ → ℝ} (hφ : IsFibreMotion φ) :
    ∃ G, γ.IsPreservingIsotopy G ∧ ∀ u p, G u (S.tube p) = S.tube (p.1, φ u p) := by
  obtain ⟨hs, he, hd, hb, -, hf, -⟩ := S.isDecomposingTube
  have : T2Space S.Surface :=
    T2Space.of_injective_continuous (f := fun x : S.Surface => S.tube (x, 0))
      (fun a b e => congrArg Prod.fst (he.injective e))
      (hs.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ψ, hψ, hφψ, hψφ⟩ := hφ.exists_inverse
  let J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)
  let Θ : (ℝ → S.Surface × ℝ → ℝ) → ℝ → S.Surface × ℝ → S.Surface × ℝ :=
    fun η u p => (p.1, η u p)
  have hψ1 : ∀ u x t, 1 ≤ |t| → ψ u (x, t) = t := fun u x t ht => by
    conv_lhs => rw [← hφ.eq_self u x t ht]
    exact hψφ u x t
  have hG1 := S.contMDiff_fibreMap hφ.contMDiff hφ.eq_self
  have hG2 := S.contMDiff_fibreMap hψ hψ1
  have hcomp : ∀ {η η' : ℝ → S.Surface × ℝ → ℝ}, (∀ u x t, η u (x, η' u (x, t)) = t) → ∀ u w,
      collarConj S.tube (Θ η u) (collarConj S.tube (Θ η' u) w) = w := fun {η η'} h u w => by
    rw [collarConj_collarConj he.injective]
    exact collarConj_of_forall_eq he.injective (fun p => by simp [Θ, h]) w
  let G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M := fun u =>
    { toFun := collarConj S.tube (Θ φ u)
      invFun := collarConj S.tube (Θ ψ u)
      left_inv := hcomp hψφ u
      right_inv := hcomp hφψ u
      contMDiff_toFun := hG1.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hG2.comp (contMDiff_const.prodMk contMDiff_id) }
  have hGt : ∀ u p, G u (S.tube p) = S.tube (p.1, φ u p) := fun u p =>
    collarConj_apply he.injective _ p
  have hGr : ∀ u q, q ∉ range S.tube → G u q = q := fun u q hq =>
    collarConj_of_notMem_range hq _
  have key := fun u => mem_iff_of_fibrewise S (g := G u) (η := φ u) (hGt u) (hGr u)
    (fun x t ht => hφ.eq_self u x t ht) fun x t ht => (hφ.abs_lt_one_iff u x t).2 ht
  refine ⟨G, ⟨hG1, hG2, fun x => ?_, fun u => key u γ.rPlus ?_ ?_, fun u => key u γ.rMinus ?_ ?_,
    fun u => key u γ.annuli ?_ ?_⟩, hGt⟩
  · exact collarConj_of_forall_eq he.injective (fun p => by simp [Θ, hφ.zero]) x
  · exact fun q h => γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl h)))
  · exact fun x hx t ht => (hf x hx t ht).1
  · exact fun q h => γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr h)))
  · exact fun x hx t ht => (hf x hx t ht).2.1
  · exact fun q h => by
      obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
      exact γ.collar_subset i (mem_range_self p)
  · exact fun x hx t ht => (hf x hx t ht).2.2

/-- The surface shifted along the fibres, without moving its points on the sutures, is a
decomposing surface with the same decomposition and the same outer structures. -/
theorem exists_shift (hT : γ.tori = ∅) {φ : ℝ → S.Surface × ℝ → ℝ} (hφ : IsFibreMotion φ)
    (hsut : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, ∀ i z,
      (S.tube (x, 0) = γ.suture i z ∨ S.tube (x, φ 1 (x, 0)) = γ.suture i z) → φ 1 (x, 0) = 0) :
    ∃ h : IsDecomposingTube γ fun p => S.tube (p.1, φ 1 p),
      (∀ s, (S.withTube _ h).IsOuter s ↔ S.IsOuter s) ∧
      ∀ {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
        [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
        {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'},
        (S.withTube _ h).IsDecomposition γ' ↔ S.IsDecomposition γ' := by
  obtain ⟨G, hG, hGt⟩ := S.exists_fibreIsotopy hφ
  obtain ⟨-, -, -, hb, -, -, -⟩ := id S.isDecomposingTube
  have hT' : (fun p => S.tube (p.1, φ 1 p)) = fun p => G 1 (S.tube p) :=
    funext fun p => (hGt 1 p).symm
  have h : IsDecomposingTube γ fun p => S.tube (p.1, φ 1 p) := by
    rw [hT']
    refine S.isDecomposingTube_comp hG hT ?_
    rintro _ ⟨⟨x, t⟩, rfl, rfl⟩ i z hz
    rw [hGt] at hz ⊢
    by_cases hx : x ∈ (𝓡∂ 2).boundary S.Surface
    · rw [hsut x hx i z hz]
    · have hz' : ∀ q, q = γ.suture i z → q ∈ (𝓡∂ 3).boundary M := fun q hq =>
        hq ▸ γ.collar_subset i (mem_range_self _)
      rcases hz with hz | hz
      · exact absurd ((hb (x, 0)).1 (hz' _ hz)) hx
      · exact absurd ((hb (x, φ 1 (x, 0))).1 (hz' _ hz)) hx
  refine ⟨h, fun s => S.isOuter_withTube_iff hG hT h fun p => (hGt 1 p).symm, ?_⟩
  intro M' _ _ _ _ _ o' γ'
  have : T2Space S.Surface :=
    T2Space.of_injective_continuous (f := fun x : S.Surface => S.tube (x, 0))
      (fun a b e => congrArg Prod.fst (S.isDecomposingTube.2.1.injective e))
      (S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ψ, -, hφψ, -⟩ := hφ.exists_inverse
  have himg : ∀ P : Set ℝ, (∀ x t, φ 1 (x, t) ∈ P ↔ t ∈ P) →
      (fun p => S.tube (p.1, φ 1 p)) '' {p | p.2 ∈ P} = S.tube '' {p | p.2 ∈ P} := fun P hP => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, t⟩, ht, rfl⟩
      exact ⟨(x, φ 1 (x, t)), (hP x t).2 ht, rfl⟩
    · rintro _ ⟨⟨x, t⟩, ht, rfl⟩
      exact ⟨(x, ψ 1 (x, t)), (hP x _).1 (by rw [hφψ]; exact ht),
        congrArg (fun r => S.tube (x, r)) (hφψ 1 x t)⟩
  refine S.isDecomposition_congr ?_ fun σ => ?_
  · show (_ '' {p : S.Surface × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ =
      (_ '' {p : S.Surface × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
    refine congrArg compl (himg _ fun x t => ?_)
    simpa [abs_lt] using hφ.abs_lt_one_iff 1 x t
  · refine himg {-((σ : ℤ) : ℝ)} fun x t => ?_
    have h1 : |(-((σ : ℤ) : ℝ))| = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    simp only [mem_singleton_iff]
    constructor <;> intro ht
    · exact (hφ.strictMono 1 x).injective (ht.trans (hφ.eq_self 1 x _ h1.ge).symm)
    · rw [ht, hφ.eq_self 1 x _ h1.ge]

end DecomposingSurface

end Sutured
