import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Sweep
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint
import Canon.Other.Proofs.Skein.Stated.Tangle

/-!
# Germs of bands along framed tangles

A smooth family of framed loops and arcs of a thickened surface, the arcs with vertical framing at
their ends, is followed by a smooth family of germs of bands which have the loops and arcs as cores
and the framing vectors as velocities across them.  The bands are traced out by following the
framing vectors; so they depend on the framed points only, whatever the parameters.

## Main definitions and results

* `Published3.Links.Tangles.IsFramedTangle X loop arc`: framed loops and arcs with ends over `X`.
* `Published3.Links.Tangles.IsGermAlong`: germs of bands along framed loops and arcs.
* `Published3.Links.Tangles.follow`: the point reached by following a framing vector.
* `Published3.Links.Tangles.IsFlowOut.isTangleGermFamily`: the family of germs.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Published3.Links.Tangles

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of an arc of the surface across the boundary, at a boundary point. -/
theorem derivWithin_extChartAt_apply {x : ℝ → F} {t : ℝ}
    (hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    derivWithin (fun t' => extChartAt (𝓡∂ 2) (x t) (x t') i) (Icc 0 1) t =
      shadowVelocity x t i := by
  have h := hx.hasMFDerivWithinAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, preimage_id, inter_univ,
    Function.comp_id, id_eq] at h
  have h1 := ((EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt t h).hasDerivWithinAt
  exact h1.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- The part along the surface of a framed point of the thickened surface. -/
def surfacePart (p : FramedPoint F) : TangentBundle (𝓡∂ 2) F := ⟨p.proj.1, p.vector.1⟩

/-- The part along the surface depends smoothly on the framed point. -/
theorem contMDiff_surfacePart :
    ContMDiff thickeningModel.tangent (𝓡∂ 2).tangent ∞ (surfacePart (F := F)) := by
  have h := (contMDiff_fst (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)) (M := F) (N := ℝ)
    (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)
  refine h.congr fun p => ?_
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show (FramedPoint.vector p).1 = mfderiv thickeningModel (𝓡∂ 2) Prod.fst p.proj p.2
  rw [mfderiv_fst]
  rfl

/-- The height of the vector of a framed point depends smoothly on the framed point. -/
theorem contMDiff_vector_snd :
    ContMDiff thickeningModel.tangent 𝓘(ℝ) ∞ fun p : FramedPoint F => p.vector.2 := by
  have h := (contMDiff_snd (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)) (M := F) (N := ℝ)
    (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)
  refine ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp h).congr fun p => ?_
  show (FramedPoint.vector p).2 = mfderiv thickeningModel 𝓘(ℝ) Prod.snd p.proj p.2
  rw [mfderiv_snd]
  rfl


/-- The conditions on the loops and arcs of a framed tangle over `F` with ends over `X`. -/
structure IsFramedTangle (X : Set F) {n m : ℕ} (loop : Fin n → ℝ → FramedPoint F)
    (arc : Fin m → ℝ → FramedPoint F) : Prop where
  loops : IsFramedLinkBand loop
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc i) (Icc 0 1)
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (arc i s).proj = (arc j t).proj → i = j ∧ s = t
  disjoint : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (loop i s).proj ≠ (arc j t).proj
  loop_interior : ∀ i t, (𝓡∂ 2).IsInteriorPoint (loop i t).proj.1
  arc_interior : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (arc i t).proj.1
  end_boundary : ∀ i b, (𝓡∂ 2).IsBoundaryPoint (arc i (endTime b)).proj.1
  end_mem : ∀ i b, (arc i (endTime b)).proj.1 ∈ X
  transverse : ∀ i b, (arcVelocity (fun u => (arc i u).proj) (endTime b)).1 0 ≠ 0
  independent : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![arcVelocity (fun u => (arc i u).proj) t, (arc i t).vector]
  vertical : ∀ i b, ∃ c > (0 : ℝ), (arc i (endTime b)).vector = (0, c)
  end_height : ∀ p q : Fin m × Bool,
    connectedComponentIn X (arc p.1 (endTime p.2)).proj.1 =
      connectedComponentIn X (arc q.1 (endTime q.2)).proj.1 →
    (arc p.1 (endTime p.2)).height = (arc q.1 (endTime q.2)).height → p = q

/-- The maps `c i` and `a j` are germs of bands along framed loops and arcs: across the core their
velocities are the framing vectors. -/
structure IsGermAlong {n m : ℕ} (loop : Fin n → ℝ → FramedPoint F)
    (arc : Fin m → ℝ → FramedPoint F) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) :
    Prop where
  loop : ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ =
    loop i t
  arc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, tangentMapWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j)
    (Icc 0 1 ×ˢ univ) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = arc j t

/-- The shadows of a smooth family of framed arcs. -/
theorem isShadowFamily_surfacePart {X : Set F} {n m : ℕ} {Φ : Fin n → ℝ × ℝ → FramedPoint F}
    {Ψ : Fin m → ℝ × ℝ → FramedPoint F} (j : Fin m)
    (hΨ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsFramedTangle X (fun i t => Φ i (u, t)) fun j t => Ψ j (u, t)) :
    IsShadowFamily fun z => surfacePart (Ψ j z) := by
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ b, endTime b = t := by
    rintro t (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  refine ⟨contMDiff_surfacePart.comp_contMDiffOn hΨ, fun u hu t ht => (h u hu).arc_interior j t ht,
    fun u hu t ht => ?_, fun u hu t ht => ?_, fun u hu t ht => ?_⟩
  · obtain ⟨b, rfl⟩ := hend t ht
    exact (h u hu).end_boundary j b
  · obtain ⟨b, rfl⟩ := hend t ht
    obtain ⟨c, -, hc⟩ := (h u hu).vertical j b
    exact congrArg Prod.fst hc
  · obtain ⟨b, rfl⟩ := hend t ht
    have htI : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
    have hs := (h u hu).smooth j
    have hp : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => (Ψ j (u, t)).proj) (Icc 0 1) :=
      (Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn hs
    have h1 : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun t => (Ψ j (u, t)).proj.1) (Icc 0 1)
        (endTime b) := ((contMDiff_fst.comp_contMDiffOn hp) _ htI).mdifferentiableWithinAt (by simp)
    have h2 : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun t => (Ψ j (u, t)).proj.2) (Icc 0 1)
        (endTime b) := ((contMDiff_snd.comp_contMDiffOn hp) _ htI).mdifferentiableWithinAt (by simp)
    have h3 := (h u hu).transverse j b
    rw [show (fun t => (Ψ j (u, t)).proj) = fun t => ((Ψ j (u, t)).proj.1, (Ψ j (u, t)).proj.2)
      from rfl, arcVelocity_prodMk_fst htI h1 h2] at h3
    rw [← derivWithin_extChartAt_apply h1 htI] at h3
    exact h3


omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a band of an arc at its core, from the velocities along and across it. -/
theorem mfderivWithin_strip_apply {G : ℝ × ℝ → F × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hG : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel G (Icc 0 1 ×ˢ univ) (t, 0))
    (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G (Icc 0 1 ×ˢ univ) (t, 0) v :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      v.1 • arcVelocity (fun t' => G (t', 0)) t +
        v.2 • differential 𝓘(ℝ) thickeningModel (fun s => G (t, s)) 0 1 := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G (Icc 0 1 ×ˢ univ) (t, 0)
  have h1 : arcVelocity (fun t' => G (t', 0)) t = L (1, 0) := by
    have hl : HasFDerivWithinAt (fun t' : ℝ => (t', (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ)
        (Icc 0 1) t := (hasFDerivAt_prodMk_left t 0).hasFDerivWithinAt
    have h := (HasMFDerivWithinAt.comp (g := G) (f := fun t' : ℝ => (t', (0 : ℝ))) t
      hG.hasMFDerivWithinAt hl.hasMFDerivWithinAt fun t' ht' => ⟨ht', mem_univ _⟩).mfderivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    exact congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => A 1) h
  have h2 : differential 𝓘(ℝ) thickeningModel (fun s => G (t, s)) 0 1 = L (0, 1) := by
    have hl : HasFDerivWithinAt (fun s : ℝ => (t, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ)
        univ 0 := (hasFDerivAt_prodMk_right t 0).hasFDerivWithinAt
    have h := (hasMFDerivWithinAt_univ.1 (HasMFDerivWithinAt.comp (g := G)
      (f := fun s : ℝ => (t, s)) 0 hG.hasMFDerivWithinAt hl.hasMFDerivWithinAt
      fun s _ => ⟨ht, mem_univ _⟩)).mfderiv
    exact congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => A 1) h
  rw [h1, h2, ← map_smul, ← map_smul, ← map_add]
  refine congrArg L ?_
  simp


/-- The point reached from a framed point by following its vector: along the surface with `E`, and
vertically. -/
def follow (E : TangentBundle (𝓡∂ 2) F → F) (p : FramedPoint F) : F × ℝ :=
  (E (surfacePart p), p.height + p.vector.2)

/-- Following a vector is smooth at interior points. -/
theorem IsFlowOut.contMDiffAt_follow {w : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F}
    (hE : IsFlowOut w E) {p : FramedPoint F} (hp : (𝓡∂ 2).IsInteriorPoint p.proj.1) :
    ContMDiffAt thickeningModel.tangent thickeningModel ∞ (follow E) p := by
  have hπ : ContMDiff thickeningModel.tangent thickeningModel ∞ fun p : FramedPoint F => p.proj :=
    Bundle.contMDiff_proj (TangentSpace thickeningModel : F × ℝ → Type _)
  refine ContMDiffAt.prodMk ?_ ?_
  · exact ContMDiffAt.comp (g := E) p (hE.contMDiffAt (surfacePart p) hp)
      contMDiff_surfacePart.contMDiffAt
  · exact ((contMDiff_snd.comp hπ).add contMDiff_vector_snd).contMDiffAt

/-- The velocity with which a vector is followed. -/
theorem IsFlowOut.differential_follow {w : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F}
    (hE : IsFlowOut w E) {p : FramedPoint F} (hp : w p.proj.1 = 1)
    (hb : (𝓡∂ 2).IsInteriorPoint p.proj.1 ∨ p.vector.1 = 0) :
    differential 𝓘(ℝ) thickeningModel (fun s => follow E (scale s p)) 0 1 = p.vector := by
  have h1 : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun s : ℝ => E (scale s (surfacePart p))) 0 ∧
      differential 𝓘(ℝ) (𝓡∂ 2) (fun s : ℝ => E (scale s (surfacePart p))) 0 1 = p.vector.1 := by
    by_cases hv : p.vector.1 = 0
    · have h0 : (fun s : ℝ => E (scale s (surfacePart p))) = fun _ => p.proj.1 := funext fun s =>
        hE.zero _ ((congrArg (s • ·) hv).trans (smul_zero s))
      rw [h0, hv]
      have h2 : differential 𝓘(ℝ) (𝓡∂ 2) (fun _ : ℝ => p.proj.1) 0 = 0 := mfderiv_const
      exact ⟨mdifferentiableAt_const,
        congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h2⟩
    · have hi := hb.resolve_right hv
      refine ⟨?_, (hE.velocity (surfacePart p) hi).trans ?_⟩
      · have h3 : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2).tangent ∞ (fun s : ℝ => scale s (surfacePart p)) 0 :=
          (contMDiffWithinAt_univ.1 (contMDiffWithinAt_scale (s := univ)
            (V := fun _ : ℝ => surfacePart p) contMDiffWithinAt_id contMDiffWithinAt_const))
        exact (ContMDiffAt.comp (g := E) (f := fun s : ℝ => scale s (surfacePart p)) 0
          (hE.contMDiffAt (scale 0 (surfacePart p)) hi) h3).mdifferentiableAt (by simp)
      · show w p.proj.1 • p.vector.1 = _
        rw [hp, one_smul]
  have h2 : HasDerivAt (fun s : ℝ => p.height + s * p.vector.2) p.vector.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p.vector.2).const_add p.height
  have h3 := (h1.1.hasMFDerivAt.prodMk h2.hasFDerivAt.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L 1) h3).trans ?_
  refine Prod.ext h1.2 ?_
  show (ContinuousLinearMap.toSpanSingleton ℝ p.vector.2 : ℝ →L[ℝ] ℝ) 1 = _
  simp

/-- The vector zero leads nowhere. -/
theorem IsFlowOut.follow_scale_zero {w : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F}
    (hE : IsFlowOut w E) (p : FramedPoint F) : follow E (scale 0 p) = p.proj := by
  refine Prod.ext ?_ ?_
  · exact hE.zero _ (congrArg Prod.fst (zero_smul ℝ p.vector))
  · show p.height + ((0 : ℝ) • p.vector).2 = p.proj.2
    rw [zero_smul]
    exact add_zero _

/-- **Germs of bands along a family of framed tangles.**  The vectors of a smooth family of framed
tangles are followed; this gives a smooth family of germs of bands. -/
theorem IsFlowOut.isTangleGermFamily {w : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F}
    (hE : IsFlowOut w E) {X : Set F} {n m : ℕ} {Φ : Fin n → ℝ × ℝ → FramedPoint F}
    {Ψ : Fin m → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsFramedTangle X (fun i t => Φ i (u, t)) fun j t => Ψ j (u, t))
    (hwΦ : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, w (Φ i (u, t)).proj.1 = 1)
    (hwΨ : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, w (Ψ j (u, t)).proj.1 = 1) :
    Skein.KRel.IsTangleGermFamily (𝓡∂ 2) X
        (fun u i p => follow E (scale p.2 (Φ i (Real.smoothTransition u, p.1))))
        (fun u j p => follow E (scale p.2 (Ψ j (Real.smoothTransition u, p.1)))) ∧
      ∀ u, IsGermAlong (fun i t => Φ i (Real.smoothTransition u, t))
          (fun j t => Ψ j (Real.smoothTransition u, t))
        (fun i p => follow E (scale p.2 (Φ i (Real.smoothTransition u, p.1))))
        (fun j p => follow E (scale p.2 (Ψ j (Real.smoothTransition u, p.1)))) := by
  set τ := Real.smoothTransition with hτ
  have hτI : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hτs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (τ q.1, q.2.1) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
  set C : ℝ → Fin n → ℝ × ℝ → F × ℝ := fun u i p => follow E (scale p.2 (Φ i (τ u, p.1))) with hC
  set A : ℝ → Fin m → ℝ × ℝ → F × ℝ := fun u j p => follow E (scale p.2 (Ψ j (τ u, p.1))) with hA
  -- the loops
  have hCs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2 := by
    intro i q
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel.tangent ∞
        (fun q : ℝ × ℝ × ℝ => scale q.2.2 (Φ i (τ q.1, q.2.1))) q :=
      contMDiffWithinAt_univ.1 (contMDiffWithinAt_scale
        (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt
        ((hΦ i).comp hτs.contMDiff).contMDiffAt)
    exact ContMDiffAt.comp (g := follow E) q
      (hE.contMDiffAt_follow ((h (τ q.1) (hτI _)).loop_interior i q.2.1)) h1
  have hCcore : ∀ u i t, C u i (t, 0) = (Φ i (τ u, t)).proj := fun u i t =>
    hE.follow_scale_zero _
  have hCu : ∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (C u i) := fun u i =>
    (hCs i).comp (contDiff_prodMk_right u).contMDiff
  have hCacross : ∀ u i t, Skein.OtherBridge.coreWidth (I := thickeningModel) (C u) i t =
      (Φ i (τ u, t)).vector := by
    intro u i t
    refine Eq.trans ?_ (hE.differential_follow (hwΦ i _ (hτI u) t)
      (.inl ((h _ (hτI u)).loop_interior i t)))
    have hl : HasFDerivAt (fun s : ℝ => (t, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      hasFDerivAt_prodMk_right t 0
    have h1 := (HasMFDerivAt.comp (g := C u i) (f := fun s : ℝ => (t, s)) 0
      ((hCu u i).mdifferentiableAt (by simp)).hasMFDerivAt hl.hasMFDerivAt).mfderiv
    exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L 1) h1).symm
  -- the arcs
  have hAs : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
    intro j
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel.tangent ∞
        (fun q : ℝ × ℝ × ℝ => Ψ j (τ q.1, q.2.1)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      (hΨ j).comp hτs.contMDiff.contMDiffOn fun q hq => ⟨hτI _, hq.2.1⟩
    have h3 := (Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn h2
    refine ContMDiffOn.prodMk ?_ ?_
    · exact (hE.contMDiffOn _ (isShadowFamily_surfacePart j (hΨ j) h)).comp
        (hτs.prodMk (contDiff_snd.comp contDiff_snd)).contMDiff.contMDiffOn
        fun q hq => ⟨⟨hτI _, hq.2.1⟩, mem_univ _⟩
    · have h4 := contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn h3)
      have h5 := contMDiffOn_iff_contDiffOn.1 (contMDiff_vector_snd.comp_contMDiffOn h2)
      exact (h4.add ((contDiff_snd.comp contDiff_snd).contDiffOn.mul h5)).contMDiffOn
  have hcore : ∀ u j t, A u j (t, 0) = (Ψ j (τ u, t)).proj := fun u j t =>
    hE.follow_scale_zero _
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ b, endTime b = t := by
    rintro t (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> simp
  have hcases : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, (t ∈ ({0, 1} : Set ℝ) ∧
      (𝓡∂ 2).IsBoundaryPoint (Ψ j (τ u, t)).proj.1 ∧ (Ψ j (τ u, t)).vector.1 = 0) ∨
      (t ∉ ({0, 1} : Set ℝ) ∧ (𝓡∂ 2).IsInteriorPoint (Ψ j (τ u, t)).proj.1) := by
    intro u j t ht
    by_cases hte : t ∈ ({0, 1} : Set ℝ)
    · obtain ⟨b, rfl⟩ := hend t hte
      obtain ⟨c, -, hc⟩ := (h _ (hτI u)).vertical j b
      exact .inl ⟨hte, (h _ (hτI u)).end_boundary j b, congrArg Prod.fst hc⟩
    · refine .inr ⟨hte, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hte
      exact (h _ (hτI u)).arc_interior j t
        ⟨lt_of_le_of_ne ht.1 (Ne.symm hte.1), lt_of_le_of_ne ht.2 hte.2⟩
  have hacross : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1,
      differential 𝓘(ℝ) thickeningModel (fun s => A u j (t, s)) 0 1 = (Ψ j (τ u, t)).vector := by
    intro u j t ht
    refine hE.differential_follow (hwΨ j _ (hτI u) t ht) ?_
    exact (hcases u j t ht).elim (fun h => .inr h.2.2) fun h => .inl h.2
  have hAu : ∀ u j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (A u j) (Icc 0 1 ×ˢ univ) :=
    fun u j => (hAs j).comp (contDiff_prodMk_right u).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hq⟩
  have hdiff : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ,
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (A u j) (Icc 0 1 ×ˢ univ) (t, 0) v :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
        v.1 • arcVelocity (fun t' => (Ψ j (τ u, t')).proj) t + v.2 • (Ψ j (τ u, t)).vector := by
    intro u j t ht v
    rw [mfderivWithin_strip_apply ht ((hAu u j _ ⟨ht, mem_univ _⟩).mdifferentiableWithinAt
      (by simp)), hacross u j t ht]
    rw [show (fun t' => A u j (t', 0)) = fun t' => (Ψ j (τ u, t')).proj from
      funext fun t' => hcore u j t']
  refine ⟨⟨hCs, hAs, fun u _ => ?_⟩, fun u => ⟨fun i t => ?_, fun j t ht => ?_⟩⟩
  · have hu := h (τ u) (hτI u)
    refine ⟨Skein.OtherBridge.isBandGerm_of_linearIndependent (hCu u) (fun i s t => ?_)
      (fun i t => ?_) (fun i i' s s' e => ?_) (fun i t => ?_), hAu u, fun j t ht => ?_,
      fun j j' t ht t' ht' e => ?_, fun i s j t ht => ?_, fun j t ht s => ?_, fun j t ht s => ?_,
      fun j t ht => ?_, fun j j' t ht t' ht' e e' => ?_⟩
    · exact congrArg (fun p => follow E (scale t p)) (hu.loops.periodic i s)
    · rw [Skein.OtherBridge.coreVel_eq_curveVelocity i (hCu u i), hCacross,
        show (fun r => C u i (r, 0)) = fun r => (Φ i (τ u, r)).proj from
          funext fun r => hCcore u i r]
      exact hu.loops.independent i t
    · rw [hCcore, hCcore] at e
      exact hu.loops.injective i i' s s' e
    · rw [hCcore]
      exact Skein.Height.mem_interior_prod_real_iff.2 (hu.loop_interior i t)
    · intro v v' hv
      have e := (hdiff u j t ht v).symm.trans (Eq.trans hv (hdiff u j t ht v'))
      have hli := hu.independent j t ht
      rw [LinearIndependent.pair_iff] at hli
      obtain ⟨h1, h2⟩ := hli (v.1 - v'.1) (v.2 - v'.2) (by
        rw [sub_smul, sub_smul, sub_add_sub_comm, e, sub_self])
      exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
    · rw [hcore, hcore] at e
      exact hu.injective j j' t ht t' ht' e
    · rw [hCcore, hcore]
      exact hu.disjoint i j s t ht
    · rw [Skein.Height.mem_boundary_prod_real_iff]
      rcases hcases u j t ht with ⟨hte, hb, hv⟩ | ⟨hte, hi⟩
      · refine iff_of_true ?_ (by simpa using hte)
        have e : (A u j (t, s)).1 = (Ψ j (τ u, t)).proj.1 :=
          hE.zero _ ((congrArg (s • ·) hv).trans (smul_zero s))
        rw [e]
        exact hb
      · refine iff_of_false (fun hb => ?_) (by simpa using hte)
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hE.isInteriorPoint (scale s (surfacePart (Ψ j (τ u, t)))) hi) hb
    · obtain ⟨b, rfl⟩ := hend t ht
      obtain ⟨c, -, hc⟩ := hu.vertical j b
      have e : ∀ s, (A u j (endTime b, s)).1 = (Ψ j (τ u, endTime b)).proj.1 := fun s =>
        hE.zero _ ((congrArg (fun v : EuclideanSpace ℝ (Fin 2) × ℝ => s • v.1) hc).trans
          (smul_zero s))
      rw [e, e]
      exact ⟨rfl, hu.end_mem j b⟩
    · obtain ⟨b, rfl⟩ := hend t ht
      obtain ⟨c, hc, hv⟩ := hu.vertical j b
      have h2 : HasDerivAt (fun s : ℝ => (A u j (endTime b, s)).2) c 0 := by
        exact (((hasDerivAt_id (0 : ℝ)).mul_const (Ψ j (τ u, endTime b)).vector.2).const_add
          (Ψ j (τ u, endTime b)).proj.2).congr_deriv
          ((one_mul _).trans (congrArg Prod.snd hv))
      rw [h2.deriv]
      exact hc
    · rw [hcore, hcore] at e e'
      obtain ⟨b, rfl⟩ := hend t ht
      obtain ⟨b', rfl⟩ := hend t' ht'
      have := hu.end_height (j, b) (j', b') e e'
      exact ⟨congrArg Prod.fst this, congrArg (fun p => endTime p.2) this⟩
  · exact (Skein.OtherBridge.tangentMap_core_eq_iff _ i t _).2 ⟨hCcore u i t, hCacross u i t⟩
  · refine Bundle.TotalSpace.ext (hcore u j t) (heq_of_eq ?_)
    exact (hdiff u j t ht (0, 1)).trans (by simp; rfl)

/-- The traces of a smooth family of framed tangles lie in a compact part of the surface. -/
theorem exists_isCompact_trace {X : Set F} {n m : ℕ} {Φ : Fin n → ℝ × ℝ → FramedPoint F}
    {Ψ : Fin m → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsFramedTangle X (fun i t => Φ i (u, t)) fun j t => Ψ j (u, t)) :
    ∃ C : Set F, IsCompact C ∧ (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, (Φ i (u, t)).proj.1 ∈ C) ∧
      ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (Ψ j (u, t)).proj.1 ∈ C := by
  have hπ : Continuous fun p : FramedPoint F => p.proj.1 :=
    continuous_fst.comp (Bundle.contMDiff_proj (n := ∞) (IB := thickeningModel)
      (TangentSpace thickeningModel : F × ℝ → Type _)).continuous
  have hD : IsCompact (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  refine ⟨(⋃ i, (fun z => (Φ i z).proj.1) '' Icc 0 1 ×ˢ Icc 0 1) ∪
    ⋃ j, (fun z => (Ψ j z).proj.1) '' Icc 0 1 ×ˢ Icc 0 1,
    (isCompact_iUnion fun i => hD.image (hπ.comp (hΦ i).continuous)).union
      (isCompact_iUnion fun j => hD.image_of_continuousOn
        (hπ.comp_continuousOn (hΨ j).continuousOn)), fun i u hu t => .inl (mem_iUnion.2 ⟨i, ?_⟩),
    fun j u hu t ht => .inr (mem_iUnion.2 ⟨j, (u, t), ⟨hu, ht⟩, rfl⟩)⟩
  refine ⟨(u, Int.fract t), ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  have e := ((h u hu).loops.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
  simp only [mul_one, Int.self_sub_floor] at e
  exact congrArg (fun p : FramedPoint F => p.proj.1) e

/-- **Germs of bands along a family of framed tangles** exist. -/
theorem exists_isTangleGermFamily [T2Space F] {X : Set F} {n m : ℕ}
    {Φ : Fin n → ℝ × ℝ → FramedPoint F} {Ψ : Fin m → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsFramedTangle X (fun i t => Φ i (u, t)) fun j t => Ψ j (u, t)) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → F × ℝ) (A : ℝ → Fin m → ℝ × ℝ → F × ℝ),
      Skein.KRel.IsTangleGermFamily (𝓡∂ 2) X C A ∧
        ∀ u, IsGermAlong (fun i t => Φ i (Real.smoothTransition u, t))
          (fun j t => Ψ j (Real.smoothTransition u, t)) (C u) (A u) := by
  obtain ⟨C, hC, hCΦ, hCΨ⟩ := exists_isCompact_trace hΦ hΨ h
  obtain ⟨w, E, hE, hw⟩ := exists_isFlowOut hC
  exact ⟨_, _, hE.isTangleGermFamily hΦ hΨ h (fun i u hu t => hw _ (hCΦ i u hu t))
    fun j u hu t ht => hw _ (hCΨ j u hu t ht)⟩

end Published3.Links.Tangles
