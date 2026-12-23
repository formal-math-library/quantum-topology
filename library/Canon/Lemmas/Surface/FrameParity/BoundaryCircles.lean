/-
The signs of the boundary circles of a formally immersed surface.
-/
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Skein.SpinMonodromyMoves
import Canon.Lemmas.Surface.FrameParity.BoundaryWords
import Canon.Lemmas.Surface.FrameParity.Capping
import Canon.Lemmas.Surface.SpinDoubleCover

/-!
# The signs of the boundary circles of a surface

A formal immersion of a compact surface in `ℝ³` gives every boundary circle, run through with
nonzero velocity, a loop of frames.  The opposites of the signs of these loops have product one: the
number of the boundary circles that do not bound for the induced spin structure is even.

The surface is the complement of open discs in a closed surface of `ℝ³`.  For the embedding all
signs are `-1`, and any other formal immersion changes the signs by a homomorphism from the
fundamental group of the surface, whose values on the boundary circles have product one.

## Main results

* `Surface.FormalImmersion.loopSign_unitCircle`: the unit circle of the plane has sign `-1`.
* `Surface.exists_circle_eq_edge`: the same for the edge of a removed disc.
* `Surface.exists_boundaryCircles`: the boundary circles and the values of spin structures on them.
* `Surface.FormalImmersion.exists_boundaryCircles`: the signs of the boundary circles.
-/

open Set Function Metric Topology Manifold FundamentalGroup Skein.FrameSign
open scoped ContDiff

noncomputable section

namespace Surface

/-- The velocity of the unit circle is not zero. -/
theorem velocity_unitCircle_ne_zero (t : ℝ) :
    (!₂[-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
  have h1 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have := Real.sin_sq_add_cos_sq t
  simp_all

/-- The frames of the velocity of the unit circle have sign `-1` for every formal immersion of the
plane. -/
theorem FormalImmersion.loopSign_unitCircle
    (T : FormalImmersion (𝓡 2) (EuclideanSpace ℝ (Fin 2))) {κ : C(Circle, Frame)}
    (hκ : ∀ t : ℝ, κ (Circle.exp t) =
      T.frame ⟨circlePlane (Circle.exp t), !₂[-Real.sin t, Real.cos t]⟩) : loopSign κ = -1 := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Frame := fun x v =>
    flagFrame (T.map x v) (T.normal x)
  have hc : Continuous fun p : ℝ × ℝ =>
      f (p.2 • circlePlane (Circle.exp p.1)) !₂[-Real.sin p.1, Real.cos p.1] :=
    T.frameMap.continuous.comp (Continuous.subtype_mk
      ((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp (f := fun p : ℝ × ℝ =>
        (p.2 • circlePlane (Circle.exp p.1), !₂[-Real.sin p.1, Real.cos p.1]))
        ((continuous_snd.smul (continuous_circlePlane.comp (by fun_prop))).prodMk
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
            fin_cases i <;> simp <;> fun_prop)))) fun p => velocity_unitCircle_ne_zero p.1)
  have h1 := segValue_eq_of_homotopy_loop (φ := Skein.FrameSign.spin) (η := spider) (a := 0)
    (b := 2 * Real.pi) (c := 0) (d := 1) hc.continuousOn fun u _ => by
      simp only [Circle.exp_zero, Circle.exp_two_pi, Real.sin_zero, Real.sin_two_pi, Real.cos_zero,
        Real.cos_two_pi]
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 3 → ℝ) := T.map 0
  have h2 := seg_flagFrame_turn (linearIndependent_apply_triple (A := L) (T.injective 0)
    (T.notMem_range 0) (w := !₂[0, 1]) (e := !₂[-1, 0])
    (LinearIndependent.pair_iff.2 fun a b h => by
      have h1 : a * 0 + b * -1 = 0 := congrFun (congrArg WithLp.ofLp h) 0
      have h2 : a * 1 + b * 0 = 0 := congrFun (congrArg WithLp.ofLp h) 1
      constructor <;> linarith)) 0
  have h3 : loopSign κ = segValue Skein.FrameSign.spin spider (fun t =>
      f ((1 : ℝ) • circlePlane (Circle.exp t)) !₂[-Real.sin t, Real.cos t]) 0 (2 * Real.pi) :=
    segValue_congr fun t _ => by rw [hκ, one_smul]; rfl
  rw [h3, ← h1, ← h2, zero_add]
  refine segValue_congr fun t _ => ?_
  show f ((0 : ℝ) • circlePlane (Circle.exp t)) !₂[-Real.sin t, Real.cos t] = _
  rw [zero_smul, ← map_smul, ← map_smul, ← map_add]
  show flagFrame (L _) _ = _
  congr 2
  ext i
  fin_cases i <;> simp

variable {F : Type} [TopologicalSpace F] [CompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- Let `e` be a smooth embedding of a surface in a standard closed surface.  The edge of a smooth
disc, when it lies in the image, is a smooth circle of the surface; the frames of its velocity have
sign `-1` for the formal immersions that are pulled back along `e`. -/
theorem exists_circle_eq_edge {g : ℕ} {e : F → standard g} (he : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ e)
    (hei : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) e x)) (hemb : IsEmbedding e)
    {D : EuclideanSpace ℝ (Fin 2) → standard g} (hD : ContMDiff (𝓡 2) (𝓡 2) ∞ D)
    (hDi : ∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) D z)) (hr : ∀ z, D (circlePlane z) ∈ range e) :
    ∃ (γ : C(Circle, F)) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ (Circle.exp t))
      (hreg : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
      (∀ z, e (γ z) = D (circlePlane z)) ∧ ∀ T : FormalImmersion (𝓡 2) (standard g),
        loopSign ((T.comap he hei).frameMap.comp
          (PuncturedTangentBundle.tangentLift γ hγ hreg)) = -1 := by
  choose γ₀ hγ₀ using hr
  let γ : C(Circle, F) := ⟨γ₀, hemb.continuous_iff.2
    ((hD.continuous.comp continuous_circlePlane).congr fun z => (hγ₀ z).symm)⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => circlePlane (Circle.exp t)
  have hu : ContDiff ℝ ∞ u := contDiff_euclidean.2 fun i => by
    fin_cases i
    · simpa [u, circlePlane, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using Real.contDiff_cos
    · simpa [u, circlePlane, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using Real.contDiff_sin
  have hu' : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) u t (1 : ℝ) = !₂[-Real.sin t, Real.cos t] := fun t => by
    have h : HasDerivAt u !₂[-Real.sin t, Real.cos t] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pi.2 fun i => by
          fin_cases i
          · simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using Real.hasDerivAt_cos t
          · simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using Real.hasDerivAt_sin t)
    rw [mfderiv_eq_fderiv]
    exact (congrArg (fun f => f 1) h.hasFDerivAt.fderiv).trans (one_smul ℝ _)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ (Circle.exp t) :=
    contMDiff_of_comp_eq_of_injective_mfderiv ((contMDiff_standard_val g).comp he)
      (Subtype.val_injective.comp hemb.injective) (fun x => by
        rw [mfderiv_comp x ((contMDiff_standard_val g).mdifferentiableAt (by simp))
          (he.mdifferentiableAt (by simp))]
        exact (injective_mfderiv_standard_val g _).comp (hei x))
      ((contMDiff_standard_val g).comp (hD.comp hu.contMDiff)) fun t =>
        congrArg Subtype.val (hγ₀ _)
  have hfr : ∀ t, tangentMap (𝓡∂ 2) (𝓡 2) e
      (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) ⟨t, (1 : ℝ)⟩) =
        tangentMap (𝓡 2) (𝓡 2) D ⟨u t, !₂[-Real.sin t, Real.cos t]⟩ := fun t => by
    rw [← tangentMap_comp_at _ (he.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)),
      show (e ∘ fun t : ℝ => γ (Circle.exp t)) = D ∘ u from funext fun t => hγ₀ _,
      tangentMap_comp_at _ (hD.mdifferentiableAt (by simp))
        (hu.contMDiff.mdifferentiableAt (by simp)), ← hu']
    rfl
  refine ⟨γ, hγ, fun t h => ?_, hγ₀, fun T => ?_⟩
  · have h1 : (mfderiv (𝓡∂ 2) (𝓡 2) e (γ (Circle.exp t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (fun t : ℝ => γ (Circle.exp t)) t (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) =
          mfderiv (𝓡 2) (𝓡 2) D (u t) !₂[-Real.sin t, Real.cos t] :=
      congrArg (fun v : TangentBundle (𝓡 2) (standard g) => (v.2 : EuclideanSpace ℝ (Fin 2)))
        (hfr t)
    rw [h] at h1
    exact velocity_unitCircle_ne_zero t
      (hDi (u t) (h1.symm.trans ((map_zero _).trans (map_zero _).symm)))
  · refine (T.comap hD hDi).loopSign_unitCircle fun t => ?_
    exact congrArg T.frame ((congrArg (tangentMap (𝓡∂ 2) (𝓡 2) e)
      (circleVelocity_exp_eq_tangentMap γ (hγ.of_le (by simp)) t)).trans (hfr t))

/-- The boundary of a compact connected orientable surface consists of disjoint smooth circles, and
for every spin structure the opposites of its values on their velocities have product one. -/
theorem exists_boundaryCircles [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] [T2Space F]
    [ConnectedSpace F] (hF : IsOrientableB (𝓡∂ 2) F) :
    ∃ (m : ℕ) (γ : Fin m → C(Circle, F))
      (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ k (Circle.exp t))
      (hreg : ∀ k t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ k (Circle.exp t)) t ≠ 0),
      (∀ k, Injective (γ k)) ∧ Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      ⋃ k, range (γ k) = (𝓡∂ 2).boundary F ∧
      ∀ (v₀ : PuncturedTangentBundle (𝓡∂ 2) F) (ξ : SpinStructureB (𝓡∂ 2) F v₀)
        (G : Fin m → FundamentalGroup (PuncturedTangentBundle (𝓡∂ 2) F) v₀),
        (∀ k, RepresentsLoop (G k)
          (PuncturedTangentBundle.tangentLift (γ k) (hγ k) (hreg k))) →
        ∏ k, -ξ.toMonoidHom (G k) = 1 := by
  obtain ⟨g, m, D, e, ⟨hD, hd⟩, he, hei, hemb, her, heb⟩ := exists_capping hF
  have hinj := fun k => ((D k).isOpenEmbedding (hD k).1).injective
  have hdis : ∀ {i j z w}, D i z = D j w → i = j := fun {i j z w} h => by
    by_contra hij
    exact disjoint_left.1 (hd hij) ⟨z, rfl⟩ ⟨w, h.symm⟩
  have hcir : ∀ k z, D k (circlePlane z) ∈ range e := fun k z => by
    rw [her]
    intro h
    obtain ⟨j, q, hq, hj⟩ := mem_iUnion.1 h
    obtain rfl := hdis hj
    rw [hinj _ hj, mem_ball_zero_iff, norm_circlePlane] at hq
    exact lt_irrefl _ hq
  choose γ hγ hreg hγe hS using fun k => exists_circle_eq_edge he hei hemb (hD k).2.1 (fun z =>
    (IsLocalDiffeomorphAt.bijective_mfderiv (n := ∞) ⟨
      { toPartialEquiv := (D k).toPartialEquiv
        open_source := (D k).open_source
        open_target := (D k).open_target
        contMDiffOn_toFun := (hD k).2.1.contMDiffOn
        contMDiffOn_invFun := (hD k).2.2 }, by simp [(hD k).1], fun _ _ => rfl⟩ (by simp)).1)
    (hcir k)
  refine ⟨m, γ, hγ, hreg, ?_, ?_, ?_, fun v₀ ξ G hG => ?_⟩
  · exact fun k z w h => injective_circlePlane (hinj k (by rw [← hγe, ← hγe, h]))
  · refine fun i j hij => disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hij (hdis (by rw [← hγe, ← hγe, hw]))
  · ext x
    show _ ↔ (𝓡∂ 2).IsBoundaryPoint x
    rw [heb, mem_iUnion, mem_iUnion]
    refine exists_congr fun k => ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨circlePlane z, by simp [norm_circlePlane], (hγe k z).symm⟩
    · rintro ⟨q, hq, hx⟩
      obtain ⟨z, rfl⟩ := range_circlePlane.symm ▸ hq
      exact ⟨z, hemb.injective ((hγe k z).trans hx)⟩
  let S := (standardImmersion g).comap he hei
  obtain ⟨α, rfl⟩ := SpinStructureB.exists_twist_eq (S.spin v₀) ξ
  have key : ∀ k, -((S.spin v₀).twist α).toMonoidHom (G k) =
      α (FundamentalGroup.map PuncturedTangentBundle.proj v₀ (G k)) := fun k => by
    show -((S.spin v₀).toMonoidHom (G k) * α _) = _
    rw [S.spin_apply (hG k), hS, neg_mul, one_mul, neg_neg]
  refine (Finset.prod_congr rfl fun k _ => key k).trans ?_
  exact prod_eq_one_of_representsLoop hemb (fun k => (D k).isOpenEmbedding (hD k).1)
    (fun i j hij => (hd hij).mono (image_subset_range _ _) (image_subset_range _ _)) her α
    hγe fun k => (hG k).map PuncturedTangentBundle.proj

/-- The boundary of a compact connected surface with a formal immersion consists of disjoint smooth
circles, and the opposite signs of the frames of their velocities have product one. -/
theorem FormalImmersion.exists_boundaryCircles [T2Space F] [ConnectedSpace F]
    (T : FormalImmersion (𝓡∂ 2) F) :
    ∃ (m : ℕ) (γ : Fin m → C(Circle, F))
      (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ k (Circle.exp t))
      (hreg : ∀ k t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ k (Circle.exp t)) t ≠ 0),
      (∀ k, Injective (γ k)) ∧ Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      ⋃ k, range (γ k) = (𝓡∂ 2).boundary F ∧
      ∏ k, -loopSign (T.frameMap.comp
        (PuncturedTangentBundle.tangentLift (γ k) (hγ k) (hreg k))) = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  obtain ⟨m, γ, hγ, hreg, hγi, hγd, hγb, h⟩ := Surface.exists_boundaryCircles T.isOrientable
  refine ⟨m, γ, hγ, hreg, hγi, hγd, hγb, ?_⟩
  obtain h0 | ⟨⟨k₀⟩⟩ := isEmpty_or_nonempty (Fin m)
  · exact Finset.prod_of_isEmpty _
  let c := fun k => PuncturedTangentBundle.tangentLift (γ k) (hγ k) (hreg k)
  have : Nonempty (PuncturedTangentBundle (𝓡∂ 2) F) := ⟨c k₀ 1⟩
  have := PuncturedTangentBundle.pathConnectedSpace_of_one_lt_rank (EuclideanSpace ℝ (Fin 2))
    (𝓡∂ 2) F one_lt_rank_of_finrank_eq_two
  choose G hG using fun k =>
    exists_representsLoop_of_joined (PathConnectedSpace.joined (c k₀ 1) (c k 1))
  rw [← h _ (T.spin (c k₀ 1)) G hG]
  exact Finset.prod_congr rfl fun k _ => by rw [T.spin_apply (hG k)]

end Surface
