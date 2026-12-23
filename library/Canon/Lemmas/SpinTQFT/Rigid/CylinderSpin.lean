/-
The product spin structure on the cylinder over a closed oriented surface.
-/
import Canon.Bordism.SpinBordism
import Canon.Lemmas.Covering.TransportTube
import Canon.Lemmas.SpinTQFT.Rigid.Coordinates
import Canon.Lemmas.SpinTQFT.Rigid.Descent
import Canon.Lemmas.SpinTQFT.Rigid.MatrixSign
import Canon.Lemmas.SpinTQFT.Rigid.ProductFrame
import Canon.Lemmas.SpinTQFT.Rigid.SeamFrames
import Canon.Lemmas.SpinTQFT.Rigid.Transport

/-!
# Product spin structures

A spin structure on a closed oriented surface has a product on the cylinder.  On the pairs of a
frame `b` of the cylinder and a frame `p` of the surface under it there is the transport of `p`
times the sign of the matrix of `b` in the adapted frame of `p`; it is trivial on the loops of a
fibre over `b`, so it descends to the frames of the cylinder, and on the adapted pairs, where the
matrix is the unit, it is the transport of the surface.

## Main results

* `BordismB.exists_isProductSpin`
-/

open scoped Manifold ContDiff
open Module Set Function

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- A turned frame turned back is the frame. -/
theorem frameOfMatrix_rotationLoop_inv (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) (z : Circle) :
    frameOfMatrix (rotationLoop p i j h z) (Matrix.rotationLoop i j h z⁻¹) = p := by
  rw [← frameOfMatrix_rotationLoop, ← frameOfMatrix_mul]
  refine (congrArg (frameOfMatrix p) ?_).trans (frameOfMatrix_one p)
  apply Subtype.ext
  show Matrix.planeRotation i j (z : ℂ) * Matrix.planeRotation i j ((z⁻¹ : Circle) : ℂ) = 1
  rw [Matrix.planeRotation_mul h, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
    Matrix.planeRotation_one]

end Manifold.OrientedFrameBundle

namespace BordismB

open Manifold.OrientedFrameBundle

variable {m : ℕ} {M : ClosedOrientedManifold m}

/-- The index of a vector of the surface among those of the cylinder. -/
def sliceIndex (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) :=
  Fin.cast finrank_prod_eq (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin m)) (Sum.inr i))

theorem sliceIndex_ne {i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))} (h : i ≠ j) :
    sliceIndex i ≠ sliceIndex j := fun e =>
  h (Sum.inr_injective ((_root_.Orientation.finSumFinrankEquiv ℝ _ _).injective
    (Fin.cast_injective _ e)))

/-- A turn of a frame of the surface turns the cylinder frame made of it. -/
theorem cylinderFrame_rotationLoop (t : Icc (0 : ℝ) 1)
    (p : Manifold.OrientedFrameBundle M.orientation)
    {i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))} (h : i ≠ j) (z : Circle) :
    cylinderFrame M (t, rotationLoop p i j h z) =
      rotationLoop (cylinderFrame M (t, p)) (sliceIndex i) (sliceIndex j) (sliceIndex_ne h) z := by
  let ι := _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin m))
  have hne : ι (Sum.inr i) ≠ ι (Sum.inr j) := fun e => h (Sum.inr_injective (ι.injective e))
  have hkey : prodMap _ M.orientation (Manifold.unitFrame t, rotationLoop p i j h z) =
      rotationLoop (prodMap _ M.orientation (Manifold.unitFrame t, p)) (ι (Sum.inr i))
        (ι (Sum.inr j)) hne z := by
    refine eq_of_forall_vec_eq _ _ rfl fun k => ?_
    obtain ⟨l, rfl⟩ := ι.surjective k
    have hv : ∀ (q : Manifold.OrientedFrameBundle M.orientation) l,
        (vec (prodMap _ M.orientation (Manifold.unitFrame t, q)) (ι l) :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) =
          Sum.elim (fun k => ((vec (Manifold.unitFrame t) k : EuclideanSpace ℝ (Fin 1)),
              (0 : EuclideanSpace ℝ (Fin m))))
            (fun k => ((0 : EuclideanSpace ℝ (Fin 1)), (vec q k : EuclideanSpace ℝ (Fin m)))) l := by
      intro q l
      show ((equivTangentBundleProd (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡 m) M.carrier).symm _).2 = _
      rw [Equiv.symm_apply_apply]
      cases l <;> rfl
    show _ = rotatedVec (prodMap _ M.orientation (Manifold.unitFrame t, p)) (ι (Sum.inr i))
      (ι (Sum.inr j)) z (ι l)
    refine (hv _ l).trans ?_
    unfold rotatedVec
    simp only [ι.injective.eq_iff]
    cases l with
    | inl k =>
      simp only [reduceCtorEq, if_false]
      exact (hv p (Sum.inl k)).symm
    | inr k =>
      simp only [Sum.inr.injEq, Sum.elim_inr]
      have e : (vec (rotationLoop p i j h z) k : EuclideanSpace ℝ (Fin m)) = rotatedVec p i j z k :=
        rfl
      rw [e]
      unfold rotatedVec
      split_ifs
      · refine Eq.trans ?_ (congrArg₂ (fun u v => (Complex.re z) • u + (Complex.im z) • v)
          (hv p (Sum.inr i)) (hv p (Sum.inr j))).symm
        exact Prod.ext (show (0 : EuclideanSpace ℝ (Fin 1)) = Complex.re z • 0 + Complex.im z • 0 by
          simp only [smul_zero, add_zero]) rfl
      · refine Eq.trans ?_ (congrArg₂ (fun u v => (-(Complex.im z)) • u + (Complex.re z) • v)
          (hv p (Sum.inr i)) (hv p (Sum.inr j))).symm
        exact Prod.ext (show (0 : EuclideanSpace ℝ (Fin 1)) =
          (-Complex.im z) • 0 + Complex.re z • 0 by simp only [smul_zero, add_zero]) rfl
      · exact (hv p (Sum.inr k)).symm
  have hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) 1 (cylinderDiffeomorph M).symm :=
    (cylinderDiffeomorph M).symm.contMDiff.of_le (by simp)
  refine (congrArg (pushMap (preserves_cylinderDiffeomorph_symm M) hc finrank_prod_eq) hkey).trans ?_
  exact DFunLike.congr_fun (pushMap_comp_rotationLoop (hf := preserves_cylinderDiffeomorph_symm M)
    (hc := hc) (h := finrank_prod_eq) _ hne) z

variable (M) in
/-- The pairs of a frame of the cylinder and a frame of the surface under it. -/
abbrev FramePairs : Type :=
  {z : Manifold.OrientedFrameBundle (cylinder M).orientation ×
      Manifold.OrientedFrameBundle M.orientation //
    (cylinderDiffeomorph M (proj z.1)).2 = proj z.2}

/-- The frame of the cylinder of a pair and the adapted frame of the frame of the surface. -/
def adaptedPair : C(FramePairs M,
    {z : Manifold.OrientedFrameBundle (cylinder M).orientation ×
      Manifold.OrientedFrameBundle (cylinder M).orientation // proj z.1 = proj z.2}) where
  toFun z := ⟨(cylinderFrame M ((cylinderDiffeomorph M (proj z.1.1)).1, z.1.2), z.1.1),
    (cylinderDiffeomorph M).injective ((proj_cylinderFrame _).trans (Prod.ext rfl z.2.symm))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ((cylinderFrame M).continuous.comp ?_)
      (continuous_fst.comp continuous_subtype_val)) _
    exact (continuous_fst.comp ((cylinderDiffeomorph M).continuous.comp
      (proj.continuous.comp (continuous_fst.comp continuous_subtype_val)))).prodMk
        (continuous_snd.comp continuous_subtype_val)

/-- The matrix of the frame of the cylinder in the adapted frame. -/
def pairMatrix : C(FramePairs M,
    ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))))) :=
  (⟨coordinates, continuous_coordinates⟩ : C(_, _)).comp adaptedPair

/-- The frame of the cylinder of a pair. -/
def pairFrame : C(FramePairs M, Manifold.OrientedFrameBundle (cylinder M).orientation) :=
  ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The frame of the surface of a pair. -/
def pairBase : C(FramePairs M, Manifold.OrientedFrameBundle M.orientation) :=
  ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩

variable (M) in
/-- The point of the surface under a frame of the cylinder. -/
def cylinderFoot : C(Manifold.OrientedFrameBundle (cylinder M).orientation, M.carrier) :=
  ⟨fun b => (cylinderDiffeomorph M (proj b)).2,
    continuous_snd.comp ((cylinderDiffeomorph M).continuous.comp proj.continuous)⟩

/-- The pairs have local transports over the frames of the cylinder. -/
theorem exists_isOpen_pairTransport (b : Manifold.OrientedFrameBundle (cylinder M).orientation) :
    ∃ U : Set (Manifold.OrientedFrameBundle (cylinder M).orientation), IsOpen U ∧ b ∈ U ∧
      ∃ L : FramePairs M → Manifold.OrientedFrameBundle (cylinder M).orientation → FramePairs M,
      ContinuousOn (fun w : FramePairs M × Manifold.OrientedFrameBundle (cylinder M).orientation => L w.1 w.2)
        {w | pairFrame w.1 ∈ U ∧ w.2 ∈ U} ∧
      (∀ z b', pairFrame z ∈ U → b' ∈ U → pairFrame (L z b') = b') ∧
      ∀ z, pairFrame z ∈ U → L z (pairFrame z) = z := by
  obtain ⟨U, hUo, hbU, L, hLc, hL, hL'⟩ := exists_isOpen_transport M.orientation ((cylinderFoot M) b)
  classical
  let L₀ : FramePairs M → Manifold.OrientedFrameBundle (cylinder M).orientation → FramePairs M :=
    fun z b' => if h : (cylinderFoot M) b' = proj (L z.1.2 ((cylinderFoot M) b')) then ⟨(b', L z.1.2 ((cylinderFoot M) b')), h⟩ else z
  have hU : ∀ z : FramePairs M, pairFrame z ∈ (cylinderFoot M) ⁻¹' U → proj z.1.2 ∈ U := fun z hz =>
    z.2 ▸ (hz : (cylinderFoot M) z.1.1 ∈ U)
  have hx : ∀ z b', pairFrame z ∈ (cylinderFoot M) ⁻¹' U → b' ∈ (cylinderFoot M) ⁻¹' U → (cylinderFoot M) b' = proj (L z.1.2 ((cylinderFoot M) b')) :=
    fun z b' hz hb' => (hL _ _ (hU z hz) hb').symm
  refine ⟨(cylinderFoot M) ⁻¹' U, hUo.preimage (cylinderFoot M).continuous, hbU, L₀, ?_, fun z b' hz hb' => ?_, fun z hz => ?_⟩
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have hc : ContinuousOn (fun w : FramePairs M ×
        Manifold.OrientedFrameBundle (cylinder M).orientation => (w.2, L w.1.1.2 ((cylinderFoot M) w.2)))
        {w | pairFrame w.1 ∈ (cylinderFoot M) ⁻¹' U ∧ w.2 ∈ (cylinderFoot M) ⁻¹' U} :=
      continuous_snd.continuousOn.prodMk (hLc.comp
        ((pairBase.continuous.comp continuous_fst).prodMk ((cylinderFoot M).continuous.comp continuous_snd)).continuousOn
        fun w hw => ⟨hU _ hw.1, hw.2⟩)
    refine hc.congr fun w hw => ?_
    show (L₀ w.1 w.2).1 = _
    simp only [L₀]
    rw [dif_pos (hx _ _ hw.1 hw.2)]
  · simp only [L₀, dif_pos (hx z b' hz hb')]
    rfl
  · have e : L z.1.2 ((cylinderFoot M) (pairFrame z)) = z.1.2 := by
      rw [show (cylinderFoot M) (pairFrame z) = proj z.1.2 from z.2]
      exact hL' _ (hU z hz)
    simp only [L₀, dif_pos (hx z (pairFrame z) hz hz)]
    exact Subtype.ext (Prod.ext rfl e)

/-- Every frame of the cylinder is that of a pair, in positive dimension. -/
theorem exists_pairFrame_eq (hm : 0 < m) (b : Manifold.OrientedFrameBundle (cylinder M).orientation) :
    ∃ z : FramePairs M, pairFrame z = b := by
  obtain ⟨p, hp⟩ := exists_proj_eq M.orientation (by simpa using hm) (cylinderFoot M b)
  exact ⟨⟨(b, p), hp.symm⟩, rfl⟩

/-- The pairs over one frame are joined by pairs over it. -/
theorem exists_path_pairFrame_eq (z z' : FramePairs M) (h : pairFrame z = pairFrame z') :
    ∃ Γ : Path z z', ∀ t, pairFrame (Γ t) = pairFrame z := by
  have hp : proj z.1.2 = proj z'.1.2 := z.2.symm.trans ((congrArg (cylinderFoot M) h).trans z'.2)
  obtain ⟨γ, hγ⟩ := exists_path_forall_proj_eq z.1.2 z'.1.2 hp
  exact ⟨{ toFun := fun t => ⟨(z.1.1, γ t), z.2.trans (hγ t).symm⟩
           continuous_toFun := (continuous_const.prodMk γ.continuous).subtype_mk _
           source' := Subtype.ext (Prod.ext rfl γ.source)
           target' := Subtype.ext (Prod.ext h γ.target) }, fun _ => rfl⟩

/-- The matrix of a pair whose frame of the surface is turned. -/
theorem pairMatrix_turnBase (z : FramePairs M)
    {i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))} (hij : i ≠ j) (w : Circle) :
    pairMatrix ⟨(z.1.1, frameOfMatrix z.1.2 (Matrix.rotationLoop i j hij w)), z.2⟩ =
      Matrix.rotationLoop (sliceIndex i) (sliceIndex j) (sliceIndex_ne hij) w⁻¹ * pairMatrix z := by
  refine coordinates_eq_of_frameOfMatrix_eq ?_
  show frameOfMatrix (cylinderFrame M ((cylinderDiffeomorph M (proj z.1.1)).1,
      frameOfMatrix z.1.2 (Matrix.rotationLoop i j hij w))) _ = z.1.1
  rw [frameOfMatrix_rotationLoop, cylinderFrame_rotationLoop, frameOfMatrix_mul,
    frameOfMatrix_rotationLoop_inv]
  exact frameOfMatrix_coordinates (adaptedPair z)

/-- The transport of a pair is trivial on the loops over one frame of the cylinder. -/
theorem pairTransport_eq_one (σ : Manifold.RigidSpinStructure M.orientation)
    (τ : PathTransport ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))))) ℤˣ)
    (hτ : ∀ A i j (h : i ≠ j), τ.toFun (FundamentalGroup.circleLoop
      (Matrix.rotationLoop i j h * ContinuousMap.const Circle A)) = -1)
    (z : FramePairs M) (ℓ : Path z z) (hℓ : ∀ t, pairFrame (ℓ t) = pairFrame z) :
    ((σ.transport.comap pairBase).mul (τ.comap pairMatrix)).toFun ℓ = 1 := by
  have hfoot : ∀ t, proj (ℓ t).1.2 = proj z.1.2 := fun t =>
    (ℓ t).2.symm.trans ((congrArg (cylinderFoot M) (hℓ t)).trans z.2)
  obtain ⟨μ, hμ⟩ := exists_path_frameOfMatrix_eq z.1.2 (ℓ.map pairBase.continuous) hfoot
  let Ψ : C(↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))))), FramePairs M) :=
    ⟨fun A => ⟨(z.1.1, frameOfMatrix z.1.2 A), z.2⟩,
      (continuous_const.prodMk (frameOfMatrix z.1.2).continuous).subtype_mk _⟩
  have key : (((σ.transport.comap pairBase).mul (τ.comap pairMatrix)).commLoopHom (Ψ 1)).comp (FundamentalGroup.map Ψ 1) = 1 := by
    refine MonoidHom.eq_of_eqOn_top ?_
    rw [← Matrix.DetPos.closure_rotationClass]
    refine MonoidHom.eqOn_closure ?_
    rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    show ((σ.transport.comap pairBase).mul (τ.comap pairMatrix)).toFun (((FundamentalGroup.circleLoop (Matrix.rotationLoop i j hij)).cast
        (Matrix.rotationLoop_one i j hij).symm (Matrix.rotationLoop_one i j hij).symm).map
          Ψ.continuous) = 1
    show σ.toFun _ * τ.toFun _ = 1
    let R : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))))) :=
      Matrix.rotationLoop (sliceIndex i) (sliceIndex j) (sliceIndex_ne hij)
    let C₀ : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))))) :=
      ContinuousMap.const Circle (pairMatrix z)
    have h1 := σ.map_rotationLoop z.1.2 i j hij
    have h2 := hτ (pairMatrix z) (sliceIndex i) (sliceIndex j) (sliceIndex_ne hij)
    rw [← σ.transport_toFun] at h1
    refine (congrArg₂ (· * ·) ((σ.transport.toFun_congr _ _ fun t => ?_).trans h1)
      ((τ.toFun_congr _ (FundamentalGroup.circleLoop (R * C₀)).symm fun t => ?_).trans ?_)).trans
        (by decide : (-1 : ℤˣ) * -1 = 1)
    · exact frameOfMatrix_rotationLoop z.1.2 i j hij _
    · refine (pairMatrix_turnBase z hij _).trans ?_
      show _ = (R * C₀) (Circle.exp (2 * Real.pi * ((unitInterval.symm t : unitInterval) : ℝ)))
      rw [ContinuousMap.mul_apply, unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub,
        Circle.exp_two_pi, one_div]
      rfl
    · rw [PathTransport.toFun_symm]
      exact (congrArg (·⁻¹) h2).trans (Int.units_inv_eq_self _)
  have hl : ∀ t, ℓ t = (μ.map Ψ.continuous) t := fun t =>
    Subtype.ext (Prod.ext (hℓ t) (hμ t).symm)
  rw [PathTransport.toFun_congr _ _ _ hl]
  exact DFunLike.congr_fun key (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))

/-- **The product spin structure exists.** -/
theorem exists_isProductSpin {M : ClosedOrientedManifold 2}
    (σ : Manifold.RigidSpinStructure M.orientation) :
    ∃ q : Manifold.RigidSpinStructure (cylinder M).orientation, IsProductSpin σ q := by
  obtain ⟨τ, hτr, hτl⟩ := Matrix.exists_transport_detPos
    (n := finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1)))) finrank_euclideanSpace_fin
  -- the adapted pairs
  let A : Set (FramePairs M) := {z | IsAdapted z.1.1 z.1.2}
  have hA : A.InjOn pairFrame := by
    intro z hz z' hz' h
    have h' : z.1.1 = z'.1.1 := h
    refine Subtype.ext (Prod.ext h' (Subtype.ext (Prod.ext
      (z.2.symm.trans ((congrArg (cylinderFoot M) h).trans z'.2)) (funext fun k => ?_))))
    obtain ⟨k, rfl⟩ : ∃ l : Fin 2, k = Fin.cast finrank_euclideanSpace_fin.symm l :=
      ⟨Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) k, by simp⟩
    rw [← (hz.2.2.2 k).2, ← (hz'.2.2.2 k).2, h']
  obtain ⟨ρ, u, hu, hT⟩ := PathTransport.exists_descend pairFrame exists_isOpen_pairTransport
    (exists_pairFrame_eq two_pos) exists_path_pairFrame_eq _ (pairTransport_eq_one σ τ hτl) hA
  have hρ : ∀ {z z' : FramePairs M} (Γ : Path z z'),
      ((σ.transport.comap pairBase).mul (τ.comap pairMatrix)).toFun Γ =
        (u z)⁻¹ * ρ.toFun (Γ.map pairFrame.continuous) * u z' := fun Γ => by
    rw [hT, PathTransport.gauge_toFun]
    rfl
  refine ⟨Manifold.RigidSpinStructure.ofTransport ρ fun b i j hij => ?_, ?_⟩
  · obtain ⟨⟨⟨b', p⟩, hp⟩, rfl⟩ := exists_pairFrame_eq two_pos b
    let γ : C(Circle, FramePairs M) :=
      ⟨fun w => ⟨(rotationLoop b' i j hij w, p), hp⟩,
        ((rotationLoop b' i j hij).continuous.prodMk continuous_const).subtype_mk _⟩
    have h := hρ (FundamentalGroup.circleLoop γ)
    rw [mul_comm ((u (γ 1))⁻¹), inv_mul_cancel_right] at h
    refine Eq.trans ?_ (h.symm.trans ?_)
    · exact ρ.toFun_congr _ _ fun _ => rfl
    show σ.toFun _ * τ.toFun _ = -1
    have hC : ∀ w, pairMatrix (γ w) =
        pairMatrix ⟨(b', p), hp⟩ * Matrix.rotationLoop i j hij w := fun w => by
      refine coordinates_eq_of_frameOfMatrix_eq ?_
      show frameOfMatrix (cylinderFrame M (_, p)) _ = rotationLoop b' i j hij w
      rw [frameOfMatrix_mul]
      refine (congrArg (fun a => frameOfMatrix a _) ?_).trans
        (frameOfMatrix_rotationLoop b' i j hij w)
      exact frameOfMatrix_coordinates (adaptedPair (M := M) ⟨(b', p), hp⟩)
    refine (congrArg₂ (· * ·) ((σ.transport.toFun_congr _ (Path.refl p) fun _ => rfl).trans
      (σ.transport.map_refl p)) ((τ.toFun_congr _ _ fun t => hC _).trans
        (hτr _ i j hij))).trans (one_mul _)
  · intro p₁' p₂' γ' p₁ p₂ γ h
    let Γ : Path (⟨(p₁', p₁), by simpa using (h 0).1⟩ : FramePairs M)
        ⟨(p₂', p₂), by simpa using (h 1).1⟩ :=
      { toFun := fun t => ⟨(γ' t, γ t), (h t).1⟩
        continuous_toFun := (γ'.continuous.prodMk γ.continuous).subtype_mk _
        source' := Subtype.ext (Prod.ext γ'.source γ.source)
        target' := Subtype.ext (Prod.ext γ'.target γ.target) }
    have hAd : ∀ t, IsAdapted (γ' t) (γ t) := h
    have e0 : u _ = 1 := hu ⟨(p₁', p₁), by simpa using (h 0).1⟩ (show IsAdapted p₁' p₁ by simpa using hAd 0)
    have e1 : u _ = 1 := hu ⟨(p₂', p₂), by simpa using (h 1).1⟩ (show IsAdapted p₂' p₂ by simpa using hAd 1)
    have hval := hρ Γ
    rw [e0, e1, inv_one, one_mul, mul_one] at hval
    refine Eq.trans (ρ.toFun_congr _ _ fun _ => rfl) (hval.symm.trans ?_)
    show σ.toFun _ * τ.toFun _ = σ.toFun γ
    have hone : ∀ t, pairMatrix (Γ t) = 1 := fun t =>
      coordinates_eq_of_frameOfMatrix_eq
        ((frameOfMatrix_one _).trans (eq_cylinderFrame (hAd t)).symm)
    refine (congrArg₂ (· * ·) (σ.transport.toFun_congr _ γ fun _ => rfl)
      ((τ.toFun_congr _ (Path.refl 1) hone).trans (τ.map_refl 1))).trans (mul_one _)

end BordismB

end
