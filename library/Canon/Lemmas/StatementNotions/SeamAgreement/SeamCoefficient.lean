/-
The leading form of image charges along a seam.
-/
import Canon.Lemmas.StatementNotions.SeamAgreement.ProductShape
import Canon.Lemmas.StatementNotions.SeamAgreement.Reflection
import Canon.Lemmas.StatementNotions.SeamAgreement.SeamLimit
import Canon.Lemmas.StatementNotions.SeamAgreement.SeamTangent

/-!
# The leading form of image charges along a seam

Two points of a seam approach each other.  On vectors one of which is off the seam and the others
are along it, the image charge of an embedding of product shape counts as much as the charge.

## Main results

* `StatementNotions.HasProductShape.reflection`: the reflection at a seam.
* `StatementNotions.HasProductShape.tendsto_image`: the leading form.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open AngularForm BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

section Volume

variable {m : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The kernel of a functional that vanishes on the image of a hyperplane. -/
theorem exists_eq_of_apply_eq_zero (h : finrank ℝ E = finrank ℝ F + 1) {D : F →L[ℝ] E}
    (hD : Injective D) {l : E →L[ℝ] ℝ} (hl : l ≠ 0) (hlD : ∀ u, l (D u) = 0) {X : E}
    (hX : l X = 0) : ∃ u, D u = X := by
  have hr : LinearMap.range D.toLinearMap = LinearMap.ker l.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact hlD u
    · have h1 := l.toLinearMap.finrank_range_add_finrank_ker
      have h2 : finrank ℝ (LinearMap.range l.toLinearMap) = 1 := by
        rw [LinearMap.range_eq_top.2 (LinearMap.surjective fun h0 => hl
          (ContinuousLinearMap.coe_injective h0)), finrank_top, finrank_self]
      rw [LinearMap.finrank_range_of_inj hD]
      omega
  have h3 : X ∈ LinearMap.range D.toLinearMap := hr ▸ hX
  exact h3

/-- A reflection at a hyperplane changes the sign of a volume in which one vector is off it. -/
theorem volume_reflection [FiniteDimensional ℝ F] (h : finrank ℝ F = m + 1)
    (h' : finrank ℝ E = m + 2) {D : F →L[ℝ] E} (hD : Injective D) {l : E →L[ℝ] ℝ} (hl : l ≠ 0)
    (hlD : ∀ u, l (D u) = 0) {R : E →L[ℝ] E} (hlR : ∀ v, l (R v) = -l v)
    (vol : E [⋀^Fin (m + 2)]→L[ℝ] ℝ) (w : F) (u : Fin m → F) (X : E) :
    vol (Fin.cons (D w) (Fin.cons (R X) fun i => D (u i))) =
      -vol (Fin.cons (D w) (Fin.cons X fun i => D (u i))) := by
  obtain ⟨z, hz⟩ := exists_eq_of_apply_eq_zero (by omega) hD hl hlD (X := R X + X)
    (by rw [map_add, hlR, neg_add_cancel])
  have h0 : vol (Fin.cons (D w) (Fin.cons (D z) fun i => D (u i))) = 0 := by
    have h1 := DFunLike.congr_fun (FieldTheoryResults.BVBFV.form_eq_zero_of_finrank_lt (by omega)
      (vol.compContinuousLinearMap D)) (Fin.cons w (Fin.cons z u))
    refine Eq.trans (congrArg vol (funext fun i => ?_)) h1
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.cases rfl (fun i => rfl) i
  rw [hz] at h0
  have h2 : vol (Fin.cons (D w) (Fin.cons (R X + X) fun i => D (u i))) =
      vol (Fin.cons (D w) (Fin.cons (R X) fun i => D (u i))) +
        vol (Fin.cons (D w) (Fin.cons X fun i => D (u i))) := by
    have h3 := (vol.curryLeft (D w)).curryLeft.map_add (R X) X
    exact DFunLike.congr_fun h3 fun i => D (u i)
  exact eq_neg_of_add_eq_zero_left (h2.symm.trans h0)

end Volume

section Reflection

variable {m N : ℕ} {P₁ P₂ P : PolarisedManifold (m + 1)} {G : BoundaryGluing P₁ P₂ P}
  {e : P.M → EuclideanSpace ℝ (Fin N)} {r : P.M → P.M}

/-- **The reflection at a seam** is smooth, fixes the seam, and changes the sign of the leading form
on one vector off the seam. -/
theorem HasProductShape.reflection (h : HasProductShape G e r) (s : G.S) :
    r (G.seam s) = G.seam s ∧ ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ r (G.seam s) ∧
      ∃ R : EuclideanSpace ℝ (Fin (m + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1)),
        mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) r (G.seam s) = R ∧
        (∀ w, R (seamTangent G s w) = seamTangent G s w) ∧
        ∀ w X (u : Fin m → EuclideanSpace ℝ (Fin (m + 1))),
          angleForm e (G.seam s) (seamTangent G s w)
              (Fin.cons (R X) fun i => seamTangent G s (u i)) =
            -angleForm e (G.seam s) (seamTangent G s w)
              (Fin.cons X fun i => seamTangent G s (u i)) := by
  have : Nonempty G.S := ⟨s⟩
  obtain ⟨he, hinj, hde, ν, hν, hν0, hnear, hside⟩ := h
  obtain ⟨A, es, t, W, p, rfl, hS⟩ :=
    exists_isSeamGeometry_of_embedding he hinj hde hν hν0 hnear hside
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  obtain ⟨hrs, hr, hR⟩ := contMDiffAt_of_embedding he hinj hde (hν0 s)
    ((hnear.filter_mono (nhds_le_nhdsSet (mem_range_self s))).mono fun x hx => hx.2)
  set R : EuclideanSpace ℝ (Fin (m + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
    mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) r (G.seam s)
  set B := differentialAt A.e (G.seam s)
  have hB : ∀ v, B (R v) = B v - (2 * ⟪ν, B v⟫) • ν := hR
  have hl0 := inner_seamTangent (s := s) he hν0
  obtain ⟨u₀, hu₀⟩ := hS.frame.mem_range _ (hS.range_subset (mem_range_self s))
  refine ⟨hrs, hr, R, rfl, fun w => hde (G.seam s) ?_, fun w X u => ?_⟩
  · rw [hB, hl0, mul_zero, zero_smul, sub_zero]
  · have hl : innerSL ℝ ν ∘L B ≠ 0 := fun h0 => by
      have h1 : ⟪ν, B u₀⟫ = 0 := DFunLike.congr_fun h0 u₀
      rw [show B u₀ = ν from hu₀, hνν] at h1
      exact one_ne_zero h1
    rw [angleForm, angleForm, ← mul_neg, ← mul_neg]
    refine congrArg _ (congrArg _ (volume_reflection finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin (G.isCutAlong.2.1.2.2.1 s) hl hl0 (fun v => ?_) _ w u X))
    show ⟪ν, B (R v)⟫ = -⟪ν, B v⟫
    rw [hB, inner_sub_right, inner_smul_right, hνν]
    ring

variable {Q : PolarisedManifold (m + 1)} {f g k : Q.M → P.M} {b : Q.M} {s : G.S}
  {D L M : EuclideanSpace ℝ (Fin (m + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1))}

/-- **The leading form of image charges** on two points of the seam and vectors one of which is off
the seam and reflected in the image: twice that of the embedding. -/
theorem HasProductShape.tendsto_image (h : HasProductShape G e r)
    (hf : ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) 1 f b)
    (hg : ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) 1 g b)
    (hk : ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) 1 k b)
    (hfb : f b = G.seam s) (hgb : g b = G.seam s) (hkb : k b = G.seam s)
    (hD : mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) f b = D)
    (hL : mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) g b = L)
    (hM : mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) k b = M) {η : Q.PairForm (m + 1)}
    (hη : HaveSameSingularityAt b η (pairPullback f f (symmetricAngularForm e) -
      pairPullback g k (symmetricAngularForm e)))
    {x y : EuclideanSpace ℝ (Fin (m + 1 + 1))} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0)
    {w : EuclideanSpace ℝ (Fin (m + 1))} (hw : w ≠ 0) (hxy : D x - D y = seamTangent G s w)
    (hxy' : L x - M y = seamTangent G s w)
    {v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1)) × EuclideanSpace ℝ (Fin (m + 1 + 1))}
    {R : EuclideanSpace ℝ (Fin (m + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1))}
    (hR : mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) r (G.seam s) = R)
    {Z : EuclideanSpace ℝ (Fin (m + 1 + 1))} {u : Fin m → EuclideanSpace ℝ (Fin (m + 1))}
    (hv : (fun i => D (v i).1 - D (v i).2) = Fin.cons Z fun i => seamTangent G s (u i))
    (hv' : (fun i => L (v i).1 - M (v i).2) = Fin.cons (R Z) fun i => seamTangent G s (u i)) :
    Tendsto (fun ρ : ℝ => ρ ^ (m + 1) * Manifold.formInChartB
        ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (b, b) η (extChartAt (𝓡∂ (m + 1 + 1)) b b + ρ • x,
          extChartAt (𝓡∂ (m + 1 + 1)) b b + ρ • y) v)
      (𝓝[>] 0) (𝓝 (2 * angleForm e (G.seam s) (seamTangent G s w)
        (Fin.cons Z fun i => seamTangent G s (u i)))) := by
  have : Nonempty G.S := ⟨s⟩
  obtain ⟨-, -, R', hR', -, hsign⟩ := h.reflection s
  obtain rfl : R' = R := hR'.symm.trans hR
  obtain ⟨γ, hγ, hη⟩ := hη
  have hne : seamTangent G s w ≠ 0 := (map_ne_zero_iff _ (G.isCutAlong.2.1.2.2.1 s)).2 hw
  have hlim := tendsto_scaled_singularity m.succ_pos h.1 h.2.2.1 hf hg hk
    hfb hgb hkb (G.isCutAlong.2.1.2.2.2 ⟨s, rfl⟩) hD hL hM hγ (κ := -1)
    (by simpa only [neg_one_smul, ← sub_eq_add_neg] using hη) hx hy
    (sub_ne_zero.1 (hxy ▸ hne)) (sub_ne_zero.1 (hxy' ▸ hne)) v
  rw [hxy, hxy', hv, hv', hsign] at hlim
  refine hlim.trans_eq (congrArg 𝓝 ?_)
  ring

end Reflection

end StatementNotions
