/-
The charge of a glued field as the doubled class of its exterior part.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.ChargeDegree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger

/-!
# Charges from data on the exterior piece

Let a manifold with torus ends be identified with the exterior piece of a surgery, its ends in
linear coordinates being the punctured new solid tori.  Then every field of a structure of a
datum agrees below any large height with a field of the result of the surgery whose charge is
read in the meridians from the class with twice the degrees of the field as coordinates.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_isTubeEnds`: the ends are tube ends.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_hasCharge_doubledDegree`: the charge.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Module AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Canon (differential toSphereThree unitPoint)
open Cylinder

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {E : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ E.H}

namespace PreData

variable (d : E.PreData b) {Φ : E.carrier → M} (hp : IsExteriorPiece L o σ d.frame Φ)
  (g : L.IsSurgeryGluing o τ ψ σ) (ε : Fin E.numEnds ≃ Fin L.numComponents)
  {r : Fin E.numEnds → ℝ} (hr : ∀ i, 0 < r i)
  (A : Fin E.numEnds → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
  (hend : ∀ i (v : Fin 3 → ℝ), 0 < v 2 → Φ (E.endCollar i v) = σ (ε i)
    ((A i (v 0, v 1)).1, (r i * Real.exp (-v 2)) • unitPoint (A i (v 0, v 1)).2))

include hp g hr hend

/-- **The ends are tube ends** for the exhaustion and the field on the ends. -/
theorem exists_isTubeEnds : ∃ r', IsTubeEnds σ d.isFrame Φ d.exhaustion
    (direction d.isFrame d.endField) r' := by
  -- a point of a thin torus is in the coordinates of its end
  have hpre : ∀ x (i : Fin E.numEnds) (p : ℝ × ℂ), Φ x = σ (ε i) p → ‖p.2‖ < r i →
      ∃ v : Fin 3 → ℝ, 0 < v 2 ∧ E.endCollar i v = x ∧ v 2 = Real.log (r i) - Real.log ‖p.2‖ ∧
        ((A i (v 0, v 1)).1, (r i * Real.exp (-v 2)) • unitPoint (A i (v 0, v 1)).2) = p := by
    intro x i p hxp hpr
    have hz : (0 : ℝ) < ‖p.2‖ := norm_pos_iff.2 ((hp.snd_ne_zero_iff g (ε i) p).1 ⟨x, hxp⟩)
    set a := (A i).symm (p.1, p.2.arg / (2 * Real.pi))
    refine ⟨![a.1, a.2, Real.log (r i) - Real.log ‖p.2‖], ?_, ?_, rfl, ?_⟩
    · show 0 < Real.log (r i) - Real.log ‖p.2‖
      linarith [Real.log_lt_log hz hpr]
    · refine hp.isOpenEmbedding.injective ((hend i _ ?_).trans ?_)
      · show 0 < Real.log (r i) - Real.log ‖p.2‖
        linarith [Real.log_lt_log hz hpr]
      · rw [hxp]
        refine congrArg _ ?_
        show ((A i (a.1, a.2)).1, (r i * Real.exp (-(Real.log (r i) - Real.log ‖p.2‖))) •
          unitPoint (A i (a.1, a.2)).2) = p
        rw [Prod.mk.eta, (A i).apply_symm_apply, neg_sub, Real.exp_sub, Real.exp_log hz,
          Real.exp_log (hr i), mul_div_cancel₀ _ (hr i).ne', Complex.real_smul,
          Canon.norm_mul_unitPoint_arg]
    · show ((A i (a.1, a.2)).1, (r i * Real.exp (-(Real.log (r i) - Real.log ‖p.2‖))) •
        unitPoint (A i (a.1, a.2)).2) = p
      rw [Prod.mk.eta, (A i).apply_symm_apply, neg_sub, Real.exp_sub, Real.exp_log hz,
        Real.exp_log (hr i), mul_div_cancel₀ _ (hr i).ne', Complex.real_smul,
        Canon.norm_mul_unitPoint_arg]
  refine ⟨r ∘ ε.symm, ⟨d.contMDiff_exhaustion, d.isCompact_le, fun i => hr _,
    fun x i p hxp hpr => ?_, fun x hx => ?_, fun x hx a => ?_, fun i => ?_⟩⟩
  · obtain ⟨v, hv, hvx, hv2, -⟩ := hpre x (ε.symm i) p (by rwa [ε.apply_symm_apply]) hpr
    rw [← hvx, comp_apply, ← hv2]
    exact d.exhaustion_torusEnd _ _ hv
  · obtain ⟨i, p, hp2, rfl⟩ := (d.exhaustion_pos_iff x).1 hx
    obtain ⟨v, rfl⟩ := surjective_torusCover p
    refine ⟨ε i, _, ?_, hend i v hp2⟩
    rw [comp_apply, ε.symm_apply_apply, norm_smul, Canon.norm_unitPoint, mul_one,
      Real.norm_of_nonneg (mul_pos (hr i) (Real.exp_pos _)).le]
    exact mul_lt_of_lt_one_right (hr i) (Real.exp_lt_one_iff.2 (neg_neg_of_pos hp2))
  · have h := (frameCoords d.isFrame x).symm_apply_apply a
    rw [frameCoords_symm_apply] at h
    conv_rhs => rw [← h]
    have hk : ∀ k, mfderiv (𝓡 3) 𝓘(ℝ) d.exhaustion x
        (frameCoords d.isFrame x a k • d.frame k x) =
        frameCoords d.isFrame x a k * (Pi.single 2 1 : Fin 3 → ℝ) k := fun k => by
      rw [map_smul, ← d.frameDeriv_exhaustion hx k]
      rfl
    have hs : ∑ k, frameCoords d.isFrame x a k * (Pi.single 2 1 : Fin 3 → ℝ) k =
        frameCoords d.isFrame x a 2 := by simp [Fin.sum_univ_three]
    exact hs.symm.trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => hk k)).symm
  · -- the direction
    obtain ⟨j, rfl⟩ := ε.surjective i
    simp only [comp_apply, ε.symm_apply_apply]
    set q : Fin 3 → ℝ := d.endCoord j (Pi.single 0 1)
    set η : ℝ × ℝ := A j (q 0, q 1)
    have hq2 : q 2 = 0 := (d.endCoord_two j _).trans (by simp)
    refine ⟨⟨η.1, 2 * Real.pi * η.2⟩, fun h => ?_, fun x p hxp hpr a ha => ?_⟩
    · have h1 : η = 0 := Prod.ext (congrArg Complex.re h) <| by
        simpa [Real.pi_ne_zero] using congrArg Complex.im h
      obtain ⟨h00, h01⟩ := Prod.ext_iff.1 ((A j).map_eq_zero_iff.1 h1)
      have h3 : q = 0 := by
        funext k
        fin_cases k <;> simp_all
      have h4 := congrFun ((d.endCoord j).map_eq_zero_iff.1 h3) 0
      simp at h4
    · obtain ⟨v, hv, rfl, -, hvp⟩ := hpre x j p hxp hpr
      set y := (d.endCoord j).symm v
      have hvy : d.endCoord j y = v := (d.endCoord j).apply_symm_apply v
      have hy : 0 < y 2 := by
        rw [← d.endCoord_two j y, hvy]
        exact hv
      have hxe : E.endMap j (d.endCoord j) y = E.endCollar j v := congrArg (E.endCollar j) hvy
      have hflat := d.mfderiv_endMap j y hy 0
      have hEd : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (E.endMap j (d.endCoord j)) y :=
        (((E.isLocalDiffeomorph_torusEnd j).contMDiff.comp contMDiff_torusCover).comp
          (d.endCoord j).toContinuousLinearMap.contMDiff).mdifferentiableAt (by simp)
      -- the curve along the first coordinate
      set e0 : Fin 3 → ℝ := Pi.single 0 1
      set α : ℝ × ℝ := A j (v 0, v 1)
      let c : ℝ → ℝ × ℂ := fun s =>
        (α.1 + s * η.1, (r j * Real.exp (-v 2)) • unitPoint (α.2 + s * η.2))
      have hc0 : c 0 = p := by simpa [c, α] using hvp
      have hc : HasDerivAt c (tubeVector ⟨η.1, 2 * Real.pi * η.2⟩ p.2) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => α.1 + s * η.1) η.1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const η.1).const_add α.1
        have h2 : HasDerivAt (fun s : ℝ => α.2 + s * η.2) η.2 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const η.2).const_add α.2
        have h3 := ((Canon.hasDerivAt_unitPoint (α.2 + 0 * η.2)).scomp 0 h2).const_smul
          (r j * Real.exp (-v 2))
        refine (h1.prodMk h3).congr_deriv (Prod.ext rfl ?_)
        simp only [tubeVector, ← congrArg Prod.snd hvp, zero_mul, add_zero, Complex.real_smul]
        push_cast
        ring
      have hev : Φ ∘ E.endMap j (d.endCoord j) ∘ (fun s : ℝ => y + s • e0) =ᶠ[𝓝 0]
          σ (ε j) ∘ c := Eventually.of_forall fun s => by
        have h2 : d.endCoord j (y + s • e0) = v + s • q := by rw [map_add, map_smul, hvy]
        simp only [comp_apply, endMap, h2]
        rw [hend j _ (by simpa [hq2] using hv)]
        refine congrArg _ ?_
        have h3 : ((v + s • q) 0, (v + s • q) 1) = (v 0, v 1) + s • (q 0, q 1) := rfl
        rw [h3, map_add, map_smul, show (v + s • q) 2 = v 2 by simp [hq2]]
        rfl
      have hline : HasDerivAt (fun s : ℝ => y + s • e0) e0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add y
      have hσd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ (ε j)) p :=
        (g.solid_localDiffeomorph _ p).contMDiffAt.mdifferentiableAt (by simp)
      have hΦd : MDifferentiableAt (𝓡 3) (𝓡 3) Φ (E.endMap j (d.endCoord j) y) :=
        (hp.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp)
      have hy0 : y + (0 : ℝ) • e0 = y := by simp
      have hL : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (Φ ∘ E.endMap j (d.endCoord j) ∘ fun s : ℝ => y + s • e0) 0
          (((mfderiv (𝓡 3) (𝓡 3) Φ (E.endMap j (d.endCoord j) y)).comp
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (E.endMap j (d.endCoord j)) y)).comp
              (ContinuousLinearMap.toSpanSingleton ℝ e0)) :=
        HasMFDerivAt.comp (I' := 𝓘(ℝ, Fin 3 → ℝ)) (f := fun s : ℝ => y + s • e0)
          (g := Φ ∘ E.endMap j (d.endCoord j)) 0
          (by rw [hy0]; exact hΦd.hasMFDerivAt.comp y hEd.hasMFDerivAt)
          hline.hasFDerivAt.hasMFDerivAt
      have hR := HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × ℂ)) (f := c) (g := σ (ε j)) (0 : ℝ)
        (by rw [hc0]; exact hσd.hasMFDerivAt) hc.hasFDerivAt.hasMFDerivAt
      have hLR := hL.mfderiv.symm.trans (hev.mfderiv_eq.trans hR.mfderiv)
      have h5 : differential (𝓡 3) (𝓡 3) Φ (E.endMap j (d.endCoord j) y)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (E.endMap j (d.endCoord j)) y e0) =
          differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ (ε j)) p
            (tubeVector ⟨η.1, 2 * Real.pi * η.2⟩ p.2) := by
        have h6 := DFunLike.congr_fun hLR (1 : ℝ)
        exact (congrArg (fun w => differential (𝓡 3) (𝓡 3) Φ (E.endMap j (d.endCoord j) y)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (E.endMap j (d.endCoord j)) y w)) (one_smul ℝ e0).symm
          ).trans (h6.trans (congrArg (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ (ε j)) p)
            (one_smul ℝ _)))
      rw [hflat] at h5
      revert a ha
      rw [← hxe]
      intro a ha
      refine ⟨1, one_pos, ?_⟩
      have hae : a = flatField d.isFrame d.endField 0 (E.endMap j (d.endCoord j) y) :=
        (hp.bijective_differential _).1 (ha.trans h5.symm)
      set x := E.endMap j (d.endCoord j) y
      have hx : 0 < d.exhaustion x := by
        rw [d.exhaustion_endMap j hy]
        exact hy
      have hn : flatField d.isFrame d.endField 0 x =
          (frameCoords d.isFrame x).symm (direction d.isFrame d.endField x) := by
        rw [frameCoords_symm_apply]
        simp [flatField, axisTurn, Fin.sum_univ_three, d.direction_two x hx]
      rw [hae, hn, LinearEquiv.apply_symm_apply, one_smul]

variable [ConnectedSpace M] [Nonempty E.carrier]

/-- **The charge of the doubled class.**  For `π` which reads the class of a loop off the link by
its linking numbers, and a field of a structure, there is below every large height a field of
the result of the surgery equal to it whose charge is `π` of the class with twice the degrees as
coordinates. -/
theorem exists_hasCharge_doubledDegree (π : E.H →+ Fin L.numComponents → ℤ)
    (hπ : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3))
      (h : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
      (γ : C(stdSimplex ℝ (Fin 2), E.carrier)),
      (∀ s, Φ (γ s) = ψ (toSphereThree (δ (s.1 1)))) → ∀ i,
        π (E.classMap (cycleClass ℤ (singularChainComplexB ℤ E.carrier) 1
          (singularChainComplexB.ofSimplex ℤ 1 γ))) i = Canon.linkingNumber (h i))
    {u : E.Field} (hu : IsEndField d.isFrame d.endField u) :
    ∃ R₀, ∀ R, R₀ ≤ R → ∃ (G : Canon.NonsingularVectorField 3 M) (c : E.H),
      (∀ x, d.exhaustion x ≤ R →
        (G (Φ x) : E3) = differential (𝓡 3) (𝓡 3) Φ x (u x)) ∧
      L.HasCharge o τ ψ σ G (π c) ∧
      ∀ j, (b.coord j c : ℝ) =
        2 * IsTuraevClass.degree E.orientation d.isFrame (d.circleMap j) u := by
  obtain ⟨r', hE⟩ := d.exists_isTubeEnds hp g ε hr A hend
  obtain ⟨K, hK, hKu⟩ := hu.exists_compact
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn d.contMDiff_exhaustion.continuous.continuousOn
  refine ⟨max 0 B, fun R hR => ?_⟩
  obtain ⟨G, C, hC, hG, hch, γ, hγ, hdeg⟩ := hE.exists_hasCharge_degree hp g E.orientation
    d.orientation_eq hu.contMDiff hu.ne_zero ((le_max_left _ _).trans hR) fun x hx =>
      hKu x fun hxK => not_le.2 hx (((le_abs_self _).trans (hB x hxK)).trans
        ((le_max_right 0 B).trans hR))
  refine ⟨G, ∑ j, E.classMap (cycleClass ℤ (singularChainComplexB ℤ E.carrier) 1
    (singularChainComplexB.ofSimplex ℤ 1 (γ j))), hG, ?_, fun k => ?_⟩
  · convert hch using 1
    funext i
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ =>
      hπ (C.curve j) (fun i => hC i j) (γ j) (hγ j) i
  · rw [hdeg (d.circleMap k) (d.contMDiff_circleMap k) _ (d.isWindingHom_circleMap k), map_sum]
    push_cast
    rfl

end PreData

end SeibergWitten.TorsionSide.TorusManifold
