import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.BoundarySlices
import Canon.Bridge.Proofs.Sutured.NotTaut.RaisedLevel
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSideBalanced
import Canon.Lemmas.Links2.Proofs.Sutured.SheetSurface
import Canon.Lemmas.Manifold.HalfSpaceBoundaryPaths
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.EmbeddedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Lines
import Canon.Sutured.DecomposingSurface

/-!
# Sheets and decomposing surfaces

Proofs on sutured hierarchies cut a piece along a sheet, `Canon.Sutured.Piece.IsSheet`: the fibre
over one of a smooth map of the piece to the circle, transversal to the edge and to the sutures.
The notion of the theorems is `Sutured.DecomposingSurface`: a surface with a product neighbourhood
that meets the annuli in crossing arcs and in circles homologous to the sutures.

A decomposing surface to which no suture is tangent is a sheet.  The map turns once about the circle
across the product neighbourhood and is `-1` outside it, so its imaginary part is positive on the
positive side of the surface.  Conversely, every sheet is such a decomposing surface in a copy of
the piece with narrow annuli.

## Main definitions

* `Published3.Links.Sheet.CrossesSutures`: no suture is tangent to the surface.

## Main results

* `Published3.Links.Sheet.exists_isSheet`: the surface is a sheet, with its coorientation.
* `Published3.Links.Sheet.exists_isSheet_iff`: the sheets are exactly these surfaces.
-/

noncomputable section

open Set Filter Function Topology Real
open Canon.Sutured (Piece)
open Sutured (SuturedManifold DecomposingSurface)
open scoped Manifold ContDiff

namespace Published3.Links.Sheet

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o₀ : Manifold.Orientation (𝓡 3) N} {P : Piece N} {e : M → N}

/-- The surface crosses the sutures: no suture is tangent to it. -/
def CrossesSutures (S : DecomposingSurface γ) : Prop :=
  ∀ (i : Fin γ.numAnnuli) (z : Circle) (x : S.Surface), γ.suture i z = S.tube (x, 0) →
    ∀ w : TangentSpace (𝓡∂ 2) x,
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun y => S.tube (y, 0)) x w) ≠
        (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.suture i (z * Circle.exp s)) 0 (1 : ℝ))

/-- The angle about the surface: a smooth map to the plane, given by its two coordinates, that turns
once about the circle across the product neighbourhood and is `-1` outside it. -/
theorem exists_angle (S : DecomposingSurface γ) :
    ∃ u v : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ v ∧
      (∀ p, u (S.tube p) = cos (π * Sutured.Profile.rise p.2)) ∧
      (∀ p, v (S.tube p) = sin (π * Sutured.Profile.rise p.2)) ∧
      ∀ x ∉ range S.tube, u x = -1 ∧ v x = 0 := by
  have hinj := S.isDecomposingTube.2.1.injective
  have hr : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : S.Surface × ℝ => π * Sutured.Profile.rise p.2 :=
    (contDiff_const.mul Sutured.Profile.contDiff_rise).contMDiff.comp contMDiff_snd
  have hK : IsCompact ((univ : Set S.Surface) ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  have hfar : ∀ p ∉ (univ : Set S.Surface) ×ˢ Icc (-1 : ℝ) 1,
      Sutured.Profile.rise p.2 = 1 ∨ Sutured.Profile.rise p.2 = -1 := fun p hp => by
    rcases le_total 1 p.2 with h | h
    · exact .inl (Sutured.Profile.rise_of_ge h)
    · refine .inr (Sutured.Profile.rise_of_le (le_of_not_ge fun h' => hp ⟨mem_univ _, h', h⟩))
  refine ⟨fun x => extend S.tube (fun p => cos (π * Sutured.Profile.rise p.2) + 1) 0 x - 1,
    extend S.tube (fun p => sin (π * Sutured.Profile.rise p.2)) 0,
    (Manifold.contMDiff_extend_zero S.isLocalDiffeomorph_tube hinj
      ((Real.contDiff_cos.contMDiff.comp hr).add contMDiff_const) hK fun p hp => ?_).sub
        contMDiff_const,
    Manifold.contMDiff_extend_zero S.isLocalDiffeomorph_tube hinj
      (Real.contDiff_sin.contMDiff.comp hr) hK fun p hp => ?_, fun p => ?_, fun p => ?_,
    fun x hx => ?_⟩
  · show cos (π * Sutured.Profile.rise p.2) + 1 = 0
    rcases hfar p hp with h | h <;> simp [h]
  · show sin (π * Sutured.Profile.rise p.2) = 0
    rcases hfar p hp with h | h <;> simp [h]
  · simp [hinj.extend_apply]
  · rw [hinj.extend_apply]
  · simp [extend_apply' _ _ _ hx]

/-- **Decomposing surfaces are sheets.**  Let a sutured manifold be a copy of the side of a piece.
A decomposing surface that crosses the sutures, and misses those that are to be filled, is the sheet
of a map to the plane whose imaginary part is positive on the positive side of the surface. -/
theorem exists_isSheet [T2Space N] [SigmaCompactSpace N]
    (hc : γ.IsSideCopy o₀ P.height P.sign e) (S : DecomposingSurface γ) (hS : CrossesSutures S)
    (hf : Disjoint P.filled (e '' S.carrier)) :
    ∃ φ : N → ℂ, P.IsSheet φ ∧ P.sheet φ = e '' S.carrier ∧
      ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (φ (e (S.tube (x, t)))).im := by
  obtain ⟨u, v, hu, hv, hut, hvt, hoff⟩ := exists_angle S
  obtain ⟨U, hU, hUe⟩ := FurtherProofs.PropertyP.exists_contMDiff_apply_eq
    (E := EuclideanSpace ℝ (Fin 3)) (by simp)
    hc.contMDiff hc.isEmbedding.injective hc.injective_mfderiv hu
  obtain ⟨V, hV, hVe⟩ := FurtherProofs.PropertyP.exists_contMDiff_apply_eq
    (E := EuclideanSpace ℝ (Fin 3)) (by simp)
    hc.contMDiff hc.isEmbedding.injective hc.injective_mfderiv hv
  have hside : ∀ {y}, 0 ≤ P.height y → ∃ x, e x = y := fun {y} hy => hc.range_eq.ge hy
  let φ : N → ℂ := fun y => ⟨U y, V y⟩
  have hrise : ∀ {t : ℝ}, Sutured.Profile.rise t = 0 ↔ t = 0 := fun {t} => by
    refine ⟨fun h => ?_, fun h => h ▸ Sutured.Profile.rise_zero⟩
    exact ((Sutured.NotTaut.rise_nonneg_iff.1 h.ge).antisymm
      (not_lt.1 fun h' => (Sutured.NotTaut.rise_pos h').ne' h)).symm
  have habs : ∀ t, π * Sutured.Profile.rise t ∈ Icc (-π) π := fun t => by
    have h := abs_le.1 (Sutured.Profile.abs_rise_le t)
    exact ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩
  have hφe : ∀ x, φ (e x) = 1 ↔ x ∈ S.carrier := fun x => by
    rw [Complex.ext_iff, show (φ (e x)).re = u x from hUe x, show (φ (e x)).im = v x from hVe x]
    by_cases hx : x ∈ range S.tube
    · obtain ⟨⟨y, t⟩, rfl⟩ := hx
      rw [hut, hvt]
      have hmem : S.tube (y, t) ∈ S.carrier ↔ t = 0 :=
        ⟨fun ⟨q, hq, h⟩ => (congrArg Prod.snd (S.isDecomposingTube.2.1.injective h)).symm.trans hq,
          fun h => ⟨(y, t), h, rfl⟩⟩
      rw [hmem, ← hrise]
      constructor
      · intro h
        have h1 := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos, (habs t).1])
          (by linarith [pi_pos, (habs t).2])).1 h.1
        exact (mul_eq_zero.1 h1).resolve_left pi_ne_zero
      · intro h
        simp [h]
    · refine iff_of_false (fun h => ?_) fun ⟨q, _, h⟩ => hx ⟨q, h⟩
      have := (hoff x hx).1
      rw [h.1] at this
      norm_num at this
  have hed : ∀ x, MDifferentiableAt (𝓡∂ 3) (𝓡 3) e x := fun x =>
    (hc.contMDiff x).mdifferentiableAt (by simp)
  have hVd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) V y := fun y => (hV y).mdifferentiableAt (by simp)
  have hder : ∀ (y : S.Surface) (a : EuclideanSpace ℝ (Fin 2) × ℝ),
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) V (e (S.tube (y, 0))) (mfderiv (𝓡∂ 3) (𝓡 3) e _
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (y, 0) a))) =
      π * deriv Sutured.Profile.rise 0 * a.2 := fun y a => by
    have htd := (S.isDecomposingTube.1 (y, 0)).mdifferentiableAt (by simp)
    have h := mfderiv_comp (y, (0 : ℝ)) ((hVd _).comp _ (hed (S.tube (y, 0)))) htd
    have hg : HasDerivAt (fun t => sin (π * Sutured.Profile.rise t))
        (cos (π * Sutured.Profile.rise 0) * (π * deriv Sutured.Profile.rise 0)) 0 :=
      (((Sutured.Profile.contDiff_rise.differentiable (by simp) 0).hasDerivAt.const_mul π)).sin
    have h' := HasMFDerivAt.comp (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (y, (0 : ℝ))
      (g := fun t : ℝ => sin (π * Sutured.Profile.rise t)) (f := (Prod.snd : S.Surface × ℝ → ℝ))
      (hasMFDerivAt_iff_hasFDerivAt.2 hg.hasFDerivAt) (hasMFDerivAt_snd (y, (0 : ℝ)))
    rw [mfderiv_comp _ (hVd _) (hed _), show (V ∘ e) ∘ S.tube =
      (fun t : ℝ => sin (π * Sutured.Profile.rise t)) ∘ Prod.snd from
        funext fun p => (hVe _).trans (hvt p), h'.mfderiv] at h
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ => L a) h
    refine h2.symm.trans ?_
    show a.2 • (cos (π * Sutured.Profile.rise 0) * (π * deriv Sutured.Profile.rise 0)) = _
    rw [Sutured.Profile.rise_zero, mul_zero, cos_zero, one_mul, smul_eq_mul, mul_comm]
  -- on the edge the height has no derivative along the boundary
  have hhd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height y := fun y =>
    (P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)
  have hheight : ∀ x ∈ (𝓡∂ 3).boundary M, ∀ w : EuclideanSpace ℝ (Fin 3), w 0 = 0 →
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (e x) (mfderiv (𝓡∂ 3) (𝓡 3) e x w)) = 0 :=
    fun x hx w hw => by
      have h0 : ∀ x' ∈ (𝓡∂ 3).boundary M, P.height (e x') = 0 := fun x' hx' =>
        hc.image_boundary.le ⟨x', hx', rfl⟩
      have h := Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary hx
        ((hhd _).comp x (hed x))
        (Eventually.of_forall fun x' hx' => (h0 x' hx').trans (h0 x hx).symm) hw
      rwa [mfderiv_comp x (hhd _) (hed x)] at h
  have hκ : 0 < π * deriv Sutured.Profile.rise 0 :=
    mul_pos pi_pos (Sutured.Profile.deriv_rise_pos (by norm_num) one_pos)
  refine ⟨φ, ⟨?_, fun y hy => ?_, fun y hy h1 => ?_, fun y hy h1 => ?_, fun y hy hy' h1 => ?_,
    fun y hy h1 => ?_⟩, ?_, fun x t ht => ?_⟩
  · exact Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp (hU.prodMk_space hV)
  · obtain ⟨x, rfl⟩ := hside hy
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    rw [show (φ (e x)).re = u x from hUe x, show (φ (e x)).im = v x from hVe x]
    by_cases hx : x ∈ range S.tube
    · obtain ⟨q, rfl⟩ := hx
      rw [hut, hvt]
      nlinarith [sin_sq_add_cos_sq (π * Sutured.Profile.rise q.2)]
    · rw [(hoff x hx).1, (hoff x hx).2]
      norm_num
  · obtain ⟨x, rfl⟩ := hside hy
    obtain ⟨⟨y, t⟩, ht, rfl⟩ := (hφe x).1 h1
    obtain rfl : t = 0 := ht
    intro h
    have h2 := hder y (0, 1)
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) V (e (S.tube (y, 0))) = 0 from h] at h2
    exact (mul_pos hκ one_pos).ne h2
  · obtain ⟨x, hx, rfl⟩ := hc.image_boundary.ge hy
    obtain ⟨⟨q, t⟩, ht, rfl⟩ := (hφe x).1 h1
    obtain rfl : t = 0 := ht
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (e (S.tube (q, 0)))
    have hL : Surjective L.toLinearMap := LinearMap.surjective fun h =>
      P.isCompactSide.regular _ hy (ContinuousLinearMap.ext fun w => LinearMap.congr_fun h w)
    refine Canon.Sutured.surjective_prodMk_of_apply_eq_zero (hhd _) (hVd _) hL
      (v := mfderiv (𝓡∂ 3) (𝓡 3) e _ (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (q, 0)
        ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ))) (hheight _ hx _ ?_) fun h => ?_
    · have hF : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (q, t)) 0
          ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
        (hasMFDerivAt_const q 0).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) 0)
      have hd := ((S.isDecomposingTube.1 (q, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
        (0 : ℝ) hF
      have h0 := Manifold.mfderiv_apply_zero_eq_zero (x := (0 : ℝ)) hd.mdifferentiableAt
        BoundarylessManifold.isInteriorPoint hx (1 : ℝ)
      rw [hd.mfderiv] at h0
      exact h0
    · have h2 := hder q (0, 1)
      exact (mul_pos hκ one_pos).ne (h.symm.trans h2)
  · obtain ⟨x, hx, rfl⟩ := hc.image_boundary.ge hy
    -- the point lies on a suture
    obtain ⟨δ, hδ, hA, -⟩ := hc.exists_width
    obtain ⟨i, z, hz⟩ : ∃ i z, γ.suture i z = x := by
      obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 (hc.mem_annuli_of_sign_eq_zero hx hy')
      rw [hA i z t ht] at hy'
      obtain rfl : t = 0 := (mul_eq_zero.1 hy').resolve_left hδ.1.ne'
      exact ⟨i, z, rfl⟩
    obtain ⟨⟨q, t⟩, ht, rfl⟩ := (hφe x).1 h1
    obtain rfl : t = 0 := ht
    -- the velocity of the suture
    let c : ℝ → M := fun s => γ.suture i (z * Circle.exp s)
    have hc0 : c 0 = S.tube (q, 0) := by
      show γ.suture i (z * Circle.exp 0) = _
      rw [Circle.exp_zero, mul_one, hz]
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 :=
      (((γ.collar i).contMDiff.comp ((contMDiff_mul_left.comp contMDiff_circleExp).prodMk
        contMDiff_const)) 0).mdifferentiableAt (by simp)
    let w : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)
    have hw0 : w 0 = 0 := Manifold.mfderiv_apply_zero_eq_zero (x := (0 : ℝ)) hcd
      BoundarylessManifold.isInteriorPoint (hc0 ▸ hx) (1 : ℝ)
    have hsd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.sign y := fun y =>
      (P.contMDiff_sign _).mdifferentiableAt (by simp)
    let De (x : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡∂ 3) (𝓡 3) e x
    let Ds (y : N) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y
    have hsw : Ds (e (S.tube (q, 0))) (De (S.tube (q, 0)) w) = 0 := by
      rw [← hc0]
      have h := mfderiv_comp (0 : ℝ) ((hsd _).comp _ (hed (c 0))) hcd
      rw [mfderiv_comp _ (hsd _) (hed _), show (P.sign ∘ e) ∘ c = fun _ => 0 from funext fun s =>
        (hA i _ 0 (by norm_num)).trans (mul_zero δ), mfderiv_const] at h
      exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h).symm
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (q, 0)
    obtain ⟨a, ha⟩ : ∃ a, D a = w := (S.isDecomposingTube.2.2.1 (q, 0)).2 w
    have ha2 : a.2 ≠ 0 := fun h => by
      refine hS i z q hz a.1 (Eq.trans ?_ ha)
      have hF : HasMFDerivAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y : S.Surface => (y, (0 : ℝ))) q
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0) :=
        (hasMFDerivAt_id (I := 𝓡∂ 2) q).prodMk (hasMFDerivAt_const (0 : ℝ) q)
      have hd := ((S.isDecomposingTube.1 (q, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q hF
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L a.1)
        hd.mfderiv).trans ?_
      exact congrArg D (Prod.ext rfl h.symm)
    have hVw : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) V (e (S.tube (q, 0)))
        (De (S.tube (q, 0)) w)) ≠ 0 := by
      rw [← ha]
      exact fun h => mul_ne_zero hκ.ne' ha2 ((hder q a).symm.trans h)
    have hd (y : N) : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) y
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod (Ds y)) :=
      ⟨(hhd y).hasMFDerivAt.1.prodMk (hsd y).hasMFDerivAt.1,
        (hhd y).hasMFDerivAt.2.prodMk (hsd y).hasMFDerivAt.2⟩
    have h3 := Canon.Sutured.surjective_prodMk_of_apply_eq_zero (hd _).mdifferentiableAt (hVd _)
      (P.transverse _ hy (by rw [hy', abs_zero]; exact zero_le_one))
      (v := De (S.tube (q, 0)) w) (by
        rw [(hd _).mfderiv]
        exact Prod.ext (hheight _ hx w hw0) hsw) hVw
    have h4 := (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).hasMFDerivAt.comp (e (S.tube (q, 0)))
      ((hd _).mdifferentiableAt.prodMk_space (hVd _)).hasMFDerivAt
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ => Surjective L)
      h4.mfderiv).mpr ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).surjective.comp h3)
  · obtain ⟨x, rfl⟩ := hside (P.filled_subset hy).1.ge
    exact disjoint_left.1 hf hy ⟨x, (hφe x).1 h1, rfl⟩
  · ext y
    constructor
    · rintro ⟨hy, h1⟩
      obtain ⟨x, rfl⟩ := hside hy
      exact ⟨x, (hφe x).1 h1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hc.range_eq.le (mem_range_self x), (hφe x).2 hx⟩
  · show 0 < V _
    rw [hVe, hvt]
    have h := Sutured.NotTaut.rise_pos ht.1
    have h1 : Sutured.Profile.rise t < 1 := by
      have := smoothTransition.lt_one_of_lt_one (show (t + 1) / 2 < 1 by linarith [ht.2])
      rw [Sutured.Profile.rise]
      linarith
    exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])

/-- A suture has no vanishing velocity. -/
theorem velocity_suture_ne_zero (i : Fin γ.numAnnuli) (z : Circle) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.suture i (z * Circle.exp s)) 0 (1 : ℝ)) ≠ 0 := by
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (I := 𝓡∂ 3)
    (show (𝓡∂ 3).IsBoundaryPoint (γ.collar i (z, 0)) from γ.collar_subset i (mem_range_self _))
  obtain ⟨b, hb, -⟩ := γ.positive i z 0 ν hν
  have h := hb (Fin.cast finrank_euclideanSpace_fin.symm 1)
  intro h0
  exact b.ne_zero _ (h.trans h0)

private theorem apply_mfderiv_eq_zero {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {x : X}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (A : F →L[ℝ] ℝ) (h : ∀ x', A (f x') = 0) (v : E) :
    A (show F from mfderiv I 𝓘(ℝ, F) f x v) = 0 := by
  have h1 := (A.hasMFDerivAt (x := f x)).comp x hf.hasMFDerivAt
  rw [show A ∘ f = fun _ => 0 from funext h] at h1
  exact (DFunLike.congr_fun (h1.mfderiv.symm.trans (hasMFDerivAt_const (0 : ℝ) x).mfderiv) v)

/-- The surface of a sheet crosses the sutures. -/
theorem crossesSutures_of_isSheet {φ : N → ℂ} (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hφ : P.IsSheet φ) {S : DecomposingSurface γ} (hS : S.carrier = e ⁻¹' P.sheet φ) :
    CrossesSutures S := by
  intro i z x hx w hw
  obtain ⟨δ, -, hA, -⟩ := hc.exists_width
  have h1 : ∀ x', φ (e (S.tube (x', 0))) = 1 := fun x' => (hS.le ⟨(x', 0), rfl, rfl⟩).2
  let F : N → ℝ × ℝ × ℝ := fun y => (P.height y, P.sign y, (φ y).im)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F :=
    P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hφ.contMDiff_im)
  let c : ℝ → M := fun s => γ.suture i (z * Circle.exp s)
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c :=
    (γ.collar i).contMDiff.comp ((contMDiff_mul_left.comp contMDiff_circleExp).prodMk
      contMDiff_const)
  have hc0 : c 0 = S.tube (x, 0) := by
    show γ.suture i (z * Circle.exp 0) = _
    rw [Circle.exp_zero, mul_one, hx]
  have hch : ∀ s, P.height (e (c s)) = 0 ∧ P.sign (e (c s)) = 0 := fun s =>
    ⟨hc.image_boundary.le ⟨_, γ.collar_subset i (mem_range_self _), rfl⟩,
      (hA i _ 0 (by norm_num)).trans (mul_zero δ)⟩
  let b : S.Surface → M := fun y => S.tube (y, 0)
  have hb : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ b :=
    S.isDecomposingTube.1.comp (contMDiff_id.prodMk contMDiff_const)
  let DE (p : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡 3) e p
  let DF (y : N) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) F y
  let T : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)
  have hd : ∀ p, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (F ∘ e) p := fun p =>
    ((hF.comp hc.contMDiff) p).mdifferentiableAt (by simp)
  have hdFe : ∀ p, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (F ∘ e) p = (DF (e p)).comp (DE p) := fun p =>
    mfderiv_comp p ((hF _).mdifferentiableAt (by simp))
      ((hc.contMDiff p).mdifferentiableAt (by simp))
  -- the derivatives of the three functions along the common vector
  have e1 : (show ℝ × ℝ × ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ((F ∘ e) ∘ c) 0 (1 : ℝ)) =
      DF (e (c 0)) (DE (c 0) T) := by
    rw [mfderiv_comp (0 : ℝ) (hd _) ((hcs 0).mdifferentiableAt (by simp)), hdFe]
    rfl
  have e2 : (show ℝ × ℝ × ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ((F ∘ e) ∘ b) x w) =
      DF (e (c 0)) (DE (c 0) T) := by
    rw [mfderiv_comp x (hd _) ((hb x).mdifferentiableAt (by simp)), hdFe, hc0]
    exact congrArg (fun v => DF (e (S.tube (x, 0))) (DE (S.tube (x, 0)) v)) hw
  have hzero : DF (e (c 0)) (DE (c 0) T) = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [← e1]
      exact apply_mfderiv_eq_zero (((hF.comp hc.contMDiff).comp hcs 0).mdifferentiableAt (by simp))
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (fun s => (hch s).1) (1 : ℝ)
    · rw [← e1]
      exact apply_mfderiv_eq_zero (((hF.comp hc.contMDiff).comp hcs 0).mdifferentiableAt (by simp))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          (fun s => (hch s).2) (1 : ℝ)
    · rw [← e2]
      exact apply_mfderiv_eq_zero (((hF.comp hc.contMDiff).comp hb x).mdifferentiableAt (by simp))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          (fun y => by
            show (φ (e (S.tube (y, 0)))).im = 0
            rw [h1, Complex.one_im]) w
  have hinj : Injective (DF (e (c 0))) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (DF (e (c 0))).toLinearMap) (by simp)).2 ?_
    exact hφ.transverse_sutures _ (hch 0).1 (hch 0).2 (hc0 ▸ h1 x)
  exact velocity_suture_ne_zero i z (hc.injective_mfderiv (c 0)
    ((hinj (hzero.trans (map_zero _).symm)).trans (map_zero _).symm))

/-- **The sheets are the decomposing surfaces that cross the sutures.**  A subset of a piece is a
sheet exactly if in some official copy of the piece it is a decomposing surface that crosses the
sutures and misses those that are to be filled. -/
theorem exists_isSheet_iff [T2Space N] [SigmaCompactSpace N] (o₀ : Manifold.Orientation (𝓡 3) N)
    {A : Set N} :
    (∃ φ, P.IsSheet φ ∧ P.sheet φ = A) ↔
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
        (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
        (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (e : M → N)
        (S : DecomposingSurface γ), γ.IsSideCopy o₀ P.height P.sign e ∧ e '' S.carrier = A ∧
          CrossesSutures S ∧ Disjoint P.filled A := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨M, _, _, _, _, _, o, γ, e, S, hc, hS, -⟩ :=
      Published2.Links.Sutured.exists_sideCopy_decomposingSurface hφ o₀
    refine ⟨M, _, _, _, _, _, o, γ, e, S, hc, ?_, crossesSutures_of_isSheet hc hφ hS,
      disjoint_left.2 fun y hy h => hφ.ne_one_of_filled y hy h.2⟩
    rw [hS, image_preimage_eq_inter_range, hc.range_eq]
    exact inter_eq_left.2 fun y hy => hy.1
  · rintro ⟨M, _, _, _, _, _, o, γ, e, S, hc, rfl, hS, hf⟩
    obtain ⟨φ, hφ, h, -⟩ := exists_isSheet hc S hS hf
    exact ⟨φ, hφ, h⟩

end Published3.Links.Sheet
