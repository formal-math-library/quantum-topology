/-
The sign with which a track in a Lagrangian passes the curve γ.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Geometry.SkeinCount.Brane.LinkingForm
import Canon.Lemmas.Manifold.FrameSign
import Canon.Lemmas.SkeinCount.BraneFamily
import Canon.Lemmas.SkeinCount.LagrangianSign

/-!
# Passages of γ

Let a surface in a Lagrangian of a family of branes be bounded by the curve `γ` in which the
four-chain comes back.  The track of a moving closed curve meets the chain at a point of `γ` with a
sign.  It is opposite to that of the frame of the two velocities of the track, in the direction of
time and along the curve, and of the direction of the boundary.

## Main result

* `SkeinsOnBranes.BraneFamily.IsBoundedAt.exists_sign`: the sign.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {s : P}

/-- A basis with its indices renamed and back. -/
theorem reindex_finCongr_symm {V : Type*} [AddCommGroup V] [Module ℝ V] {m n : ℕ}
    (e : Basis (Fin m) ℝ V) (h : m = n) :
    (e.reindex (finCongr h)).reindex (finCongr h.symm) = e := by
  subst h
  rw [finCongr_refl, Basis.reindex_refl, Basis.reindex_refl]

open Classical in
/-- **The sign of a passage of `γ`.** -/
theorem BraneFamily.IsBoundedAt.exists_sign {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {f : S → M} {b : S} {w : B.Chain}
    (hb : B.IsBoundedAt s o f b w) {H : ℂ → M} (hH : ContMDiff 𝓘(ℝ, ℂ) IM ∞ H) {z : ℂ}
    (hz : H z = f b) (hw : B.map s (H z) = B.chainMap s w)
    (ht : Function.Surjective (Manifold.sumDeriv 𝓘(ℝ, ℂ) (𝓡∂ 4) 𝓘(ℝ, E)
      (fun z => B.map s (H z)) (B.chainMap s) z w)) :
    ∃ v : Basis (Fin 3) ℝ F,
      (v.reindex (finCongr B.finrank_eq_three.symm)).orientation = B.orientation.toFun (H z) ∧
      -Manifold.intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
        (fun z => B.map s (H z)) (B.chainMap s) z w ≠ 0 ∧
      -Manifold.intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
        (fun z => B.map s (H z)) (B.chainMap s) z w =
        SignType.sign (v.det ![(show F from mfderiv 𝓘(ℝ, ℂ) IM H z (1 : ℂ)),
          (show F from mfderiv 𝓘(ℝ, ℂ) IM H z Complex.I),
          (if o.toFun b = halfPlaneFrame.orientation then (1 : ℝ) else -1) •
            (show F from mfderiv (𝓡∂ 2) IM f b (EuclideanSpace.single 1 1))]) := by
  have hE : finrank ℝ E = 2 + 4 := by
    rw [(B.isLagrangian s).2.1, B.finrank_eq_three]
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  let ι : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) (H z)
  let C : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w
  let Ω : E [⋀^Fin 2]→L[ℝ] ℝ := (σ s).toFun (B.map s (H z))
  let d : F := (if o.toFun b = halfPlaneFrame.orientation then (1 : ℝ) else -1) •
    (show F from mfderiv (𝓡∂ 2) IM f b (EuclideanSpace.single 1 1))
  -- the frames of the boundary condition
  obtain ⟨e, c, he, hc, hc0, hΩ⟩ : ∃ (e : Basis (Fin 3) ℝ F)
      (c : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))),
      (e.reindex (finCongr B.finrank_eq_three.symm)).orientation =
        (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from B.orientation.toFun (H z)) ∧
      (c.reindex (finCongr h4.symm)).orientation = B.chainOrientation.toFun w ∧ C (c 0) = ι d ∧
      ∀ i j, Ω ![ι (e i), C (c j.succ)] = if i = j then 1 else 0 := by
    have key : ∀ m, f b = m → ∃ (e : Basis (Fin 3) ℝ F)
        (c : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))),
        (e.reindex (finCongr B.finrank_eq_three.symm)).orientation =
          (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from B.orientation.toFun m) ∧
        (c.reindex (finCongr h4.symm)).orientation = B.chainOrientation.toFun w ∧
        C (c 0) = (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) (B.map s) m) d ∧
        ∀ i j, (show E [⋀^Fin 2]→L[ℝ] ℝ from (σ s).toFun (B.map s m))
          ![(show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) (B.map s) m) (e i), C (c j.succ)] =
            if i = j then 1 else 0 := by
      rintro _ rfl
      obtain ⟨h, e, c, he, hc, hc0, hΩ⟩ := hb
      let e' : Basis (Fin (finrank ℝ F)) ℝ F := e
      let c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) := c
      refine ⟨e'.reindex (finCongr B.finrank_eq_three), c'.reindex (finCongr h4), ?_, ?_, ?_,
        fun i j => ?_⟩
      · exact Eq.trans (congrArg Basis.orientation (reindex_finCongr_symm e' _)) he
      · exact Eq.trans (congrArg Basis.orientation (reindex_finCongr_symm c' _)) hc
      · rw [Basis.reindex_apply]
        refine Eq.trans ?_ (hc0.trans ?_)
        · rfl
        · exact (map_smul (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) (B.map s) (f b)) _ _).symm
      · have := hΩ ((finCongr B.finrank_eq_three).symm i) ((finCongr B.finrank_eq_three).symm j)
        rw [Basis.reindex_apply, Basis.reindex_apply]
        exact this.trans (if_congr (EmbeddingLike.apply_eq_iff_eq _) rfl rfl)
    exact key _ hz.symm
  -- a positive basis of the ambient space
  obtain ⟨b₀, hb₀, hb₀o⟩ := B.isPositive_ambientOrientation s (B.map s (H z))
  let v : Basis (Fin (2 + 4)) ℝ E :=
    (show Basis (Fin (finrank ℝ E)) ℝ E from b₀).reindex (finCongr hE)
  have hv : (v.reindex (finCongr hE.symm)).orientation =
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from
        B.ambientOrientation.toFun (B.map s (H z))) := by
    exact Eq.trans (congrArg Basis.orientation (reindex_finCongr_symm _ _)) hb₀o
  have hvΩ (i j : Fin 6) (hij : (i : ℕ) < (j : ℕ)) :
      Ω ![v i, v j] = if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0 := by
    rw [show v i = _ from Basis.reindex_apply _ _ _, show v j = _ from Basis.reindex_apply _ _ _]
    exact hb₀ ((finCongr hE).symm i) ((finCongr hE).symm j) hij
  -- the differential of the track
  have hι : MDifferentiable IM 𝓘(ℝ, E) (B.map s) :=
    (B.isLagrangian s).1.contMDiff.mdifferentiable (by simp)
  have hd (u : ℂ) : (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => B.map s (H z)) z u) =
      ι (show F from mfderiv 𝓘(ℝ, ℂ) IM H z u) :=
    DFunLike.congr_fun (mfderiv_comp z (hι _) (hH.mdifferentiableAt (by simp))) u
  let α : Fin 3 → F := ![(show F from mfderiv 𝓘(ℝ, ℂ) IM H z (1 : ℂ)),
    (show F from mfderiv 𝓘(ℝ, ℂ) IM H z Complex.I), d]
  have hsign : Manifold.intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
      (fun z => B.map s (H z)) (B.chainMap s) z w = SignType.sign (-e.det α) := by
    rw [Manifold.intersectionSign_eq_sign_append (f := fun z => B.map s (H z)) (a := z)
      (u := Complex.basisOneI) (w := c) (v := v)
      Complex.finrank_real_complex h4 hE hw rfl hc hv]
    refine congrArg (fun r : ℝ => ((SignType.sign r : SignType) : ℤ)) ?_
    have e1 : Fin.append (fun i => (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => B.map s (H z)) z
        (Complex.basisOneI i))) (fun j => (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w
        (c j))) = ![ι (α 0), ι (α 1), ι (α 2), C (c 1), C (c 2), C (c 3)] := by
      funext i
      fin_cases i
      · exact (hd _).trans (by simp [α])
      · exact (hd _).trans (by simp [α])
      · exact hc0
      · rfl
      · rfl
      · rfl
    rw [e1]
    refine (det_eq_neg_det_pairing (v := v) hvΩ (fun i => ι (α i)) (fun j => C (c j.succ))
      fun i j => (B.isLagrangian s).2.2 _ _ _).trans (congrArg Neg.neg ?_)
    have hlin (x : F) (j : Fin 3) : Ω ![ι x, C (c j.succ)] = e.repr x j := by
      have : (Ω.toBilin.flip (C (c j.succ))).comp ι.toLinearMap = e.coord j := e.ext fun i => by
        simpa [Finsupp.single_apply, eq_comm] using hΩ i j
      exact DFunLike.congr_fun this x
    rw [Basis.det_apply, ← Matrix.det_transpose]
    refine congrArg Matrix.det ?_
    ext i j
    exact hlin _ _
  have hne : Manifold.intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
      (fun z => B.map s (H z)) (B.chainMap s) z w ≠ 0 := by
    refine Manifold.intersectionSign_ne_zero_iff.2 ⟨hw, ?_, ht⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 ht
    rw [finrank_prod, Complex.finrank_real_complex, h4, hE]
  refine ⟨e, he, neg_ne_zero.2 hne, ?_⟩
  rw [hsign, Left.sign_neg, SignType.coe_neg]
  exact neg_neg _

end SkeinsOnBranes
