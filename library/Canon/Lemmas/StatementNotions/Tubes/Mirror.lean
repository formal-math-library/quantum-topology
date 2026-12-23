/-
Tubes round the mirror image of a framed tangle.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Placement
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.StatementNotions.RelativeCobordism.MirrorSurgery
import Canon.Lemmas.Tangle.FramedFlip

/-!
# Tubes of mirror images

The reflection that exchanges the front and the back carries tubes round the arcs of a framed tangle
to tubes round the arcs of its mirror image, once their discs are turned so that the framing points
to the front again.  A framed tangle without closed components presents the tangle of its tubes in
the cube.

## Main definitions and results

* `StatementNotions.mirrorTube`: the mirror image of a tube; `StatementNotions.areTubesOf_mirror`.
* `StatementNotions.exists_cubeTangle`: the tangle of the tubes in the cube.
-/

open FiniteTypeFoundations Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace StatementNotions

/-- The reflection that exchanges the front and the back is invertible. -/
def depthMirrorEquiv : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofInvolutive depthMirror depthMirror_depthMirror).toContinuousLinearEquiv

theorem depthMirrorEquiv_apply (q : Space) : depthMirrorEquiv q = !₂[q 0, -q 1, q 2] :=
  rfl

/-- The mirror image of a tube, with its discs turned. -/
def mirrorTube (K : ℝ × ℂ → Space) (p : ℝ × ℂ) : Space :=
  depthMirrorEquiv (K (p.1, -conj p.2))

theorem isTubeAlong_mirrorTube {γ v : ℝ → Space} {s : Set ℝ} {K : ℝ × ℂ → Space}
    (h : IsTubeAlong γ v s K) :
    IsTubeAlong (fun t => depthMirrorEquiv (γ t)) (fun t => -depthMirrorEquiv (v t)) s
      (mirrorTube K) := by
  let n : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (-(Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  refine ⟨depthMirrorEquiv.contDiff.comp (h.1.comp n.contDiff), fun t ht => ?_⟩
  obtain ⟨h0, c, d, hc, hd⟩ := h.2 t ht
  refine ⟨?_, c, -d, hc, ?_⟩
  · show depthMirrorEquiv (K (t, -conj 0)) = depthMirrorEquiv (γ t)
    rw [map_zero, neg_zero, h0]
  · have hK : HasFDerivAt K (fderiv ℝ K (t, 0)) (n (t, 0)) := by
      rw [show n (t, 0) = (t, 0) by simp [n]]
      exact (h.1.differentiable (by norm_num) _).hasFDerivAt
    have hm : HasFDerivAt (mirrorTube K) ((depthMirrorEquiv : Space →L[ℝ] Space).comp
        ((fderiv ℝ K (t, 0)).comp n)) (t, 0) :=
      depthMirrorEquiv.hasFDerivAt.comp _ (hK.comp _ n.hasFDerivAt)
    have hγ : deriv (fun t => depthMirrorEquiv (γ t)) t = depthMirrorEquiv (deriv γ t) := by
      rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
      exact DFunLike.congr_fun (depthMirrorEquiv.comp_fderiv (f := γ) (x := t)) 1
    rw [hm.fderiv, hγ]
    show depthMirrorEquiv (fderiv ℝ K (t, 0) (0, -conj (1 : ℂ))) = _
    rw [map_one, show ((0 : ℝ), (-1 : ℂ)) = -(0, 1) from Prod.ext neg_zero.symm rfl, map_neg, hd]
    simp only [map_neg, map_add, map_smul]
    module

/-- The end discs are mirrored with their tubes. -/
theorem depthMirrorEquiv_endPoint {g f : ℕ} (a : ArcIndex g f) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    depthMirrorEquiv (endPoint a b (-conj w)) = endPoint a b w := by
  have hw' : ‖-conj w‖ ≤ 2 := by simpa using hw
  have h {n : ℕ} (top l : Bool) (j : Fin n) :
      depthMirrorEquiv (footFacePoint top j l (-conj w)) = footFacePoint top j l w := by
    rw [coe_footFacePoint top j l hw, coe_footFacePoint top j l hw']
    simp [depthMirrorEquiv_apply, handlePoint, neg_div]
  rcases a with j | j
  · rw [endPoint_inl, endPoint_inl, h]
  · rw [endPoint_inr, endPoint_inr, h]

variable {g f k : ℕ} {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- **The tubes of a mirror image** are the mirror images of the tubes. -/
theorem areTubesOf_mirror (h : AreTubesOf S K J) :
    AreTubesOf S.mirror (fun a => mirrorTube (K a)) fun j => mirrorTube (J j) := by
  have hp (q : ℝ × ℝ × ℝ) : boxToCube S.mirror.toTangleB (TangleB.mirrorPoint q) =
      depthMirrorEquiv (boxToCube S.toTangleB q) :=
    PiLp.ext fun k => by
      fin_cases k <;> simp [boxToCube, depthMirrorEquiv_apply, TangleB.mirrorPoint,
        FramedTangleB.mirror, TangleB.mirror]
  have hv (q : ℝ × ℝ × ℝ) : boxToCubeLinear S.mirror.toTangleB (FramedTangleB.mirrorVec q) =
      -depthMirrorEquiv (boxToCubeLinear S.toTangleB q) :=
    PiLp.ext fun k => by
      fin_cases k <;> simp [boxToCubeLinear, depthMirrorEquiv_apply, FramedTangleB.mirrorVec,
        FramedTangleB.mirror, TangleB.mirror, neg_div]
  have hn {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖-conj w‖ ≤ 2 := by simpa using hw
  have hi {X : Type} : Function.Injective fun p : X × ℝ × ℂ => (p.1, p.2.1, -conj p.2.2) :=
    Function.Involutive.injective fun p => by simp
  have ho {q : Space} (hq : q ∈ openCube) : depthMirrorEquiv q ∈ openCube :=
    ⟨hq.1, (abs_neg _).trans_lt hq.2.1, hq.2.2⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a => ?_, fun j => ?_, fun a w hw => ⟨?_, ?_⟩,
    fun a t ht w hw => ho (h4 a t ht _ (hn hw)),
    fun j t w hw => ⟨ho (h5 j t _ (hn hw)).1, congrArg depthMirrorEquiv (h5 j t _ (hn hw)).2⟩,
    fun p hp q hq e => hi (h6 (x₁ := (p.1, p.2.1, -conj p.2.2)) (x₂ := (q.1, q.2.1, -conj q.2.2))
      ⟨hp.1, hn hp.2⟩ ⟨hq.1, hn hq.2⟩ (depthMirrorEquiv.injective e)),
    fun p hp q hq e => hi (h7 (x₁ := (p.1, p.2.1, -conj p.2.2)) (x₂ := (q.1, q.2.1, -conj q.2.2))
      ⟨hp.1, hn hp.2⟩ ⟨hq.1, hn hq.2⟩ (depthMirrorEquiv.injective e)),
    fun a j t w t' w' ht hw hw' e =>
      h8 a j t _ t' _ ht (hn hw) (hn hw') (depthMirrorEquiv.injective e)⟩
  · have := isTubeAlong_mirrorTube (h1 a)
    simp only [← hp, ← hv] at this
    exact this
  · have := isTubeAlong_mirrorTube (h2 j)
    simp only [← hp, ← hv] at this
    exact this
  · exact (congrArg depthMirrorEquiv (h3 a _ (hn hw)).1).trans (depthMirrorEquiv_endPoint a _ hw)
  · exact (congrArg depthMirrorEquiv (h3 a _ (hn hw)).2).trans (depthMirrorEquiv_endPoint a _ hw)

/-- **Tubes in the cube**: a framed tangle without closed components presents the tangle of its
tubes. -/
theorem exists_cubeTangle {S : FramedTangleB (g + f) 0} {J : Fin 0 → ℝ × ℂ → Space}
    (h : AreTubesOf S K J) : ∃ (B : BottomTopTangle g f) (e : B.carrier ≃ₜ ↥standardCube),
      IsSurgeryOn S B ∧ (∀ q, (e (B.param q) : Space) = q) ∧
        ∀ a p, (e (B.tube a p) : Space) = K a (p.1, p.2) := by
  have hc (a : ArcIndex g f) (p : TubeDomain) : K a (p.1, p.2) ∈ standardCube := by
    have hw := mem_closedBall_zero_iff.1 p.2.2
    rcases eq_or_ne (p.1 : ℝ) 0 with h0 | h0
    · rw [h0, (h.2.2.1 a _ hw).1]
      exact (mem_modelSurface_zero.1 (endPoint a false p.2).2).1
    rcases eq_or_ne (p.1 : ℝ) 1 with h1 | h1
    · rw [h1, (h.2.2.1 a _ hw).2]
      exact (mem_modelSurface_zero.1 (endPoint a true p.2).2).1
    · exact openCube_subset_standardCube
        (h.2.2.2.1 a _ ⟨p.1.2.1.lt_of_ne h0.symm, p.1.2.2.lt_of_ne h1⟩ _ hw)
  let τ (a : ArcIndex g f) : C(TubeDomain, ↥standardCube) :=
    ⟨fun p => ⟨_, hc a p⟩, ((h.1 a).1.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hτ : IsEmbedding fun p : ArcIndex g f × TubeDomain => τ p.1 p.2 := by
    refine (Continuous.isClosedEmbedding (continuous_prod_of_discrete_left.2 fun a =>
      (τ a).continuous) ?_).isEmbedding
    rintro ⟨a, t, w⟩ ⟨b, s, v⟩ e
    have e := h.2.2.2.2.2.1 (x₁ := (a, (t : ℝ), (w : ℂ))) (x₂ := (b, (s : ℝ), (v : ℂ)))
      ⟨t.2, mem_closedBall_zero_iff.1 w.2⟩ ⟨s.2, mem_closedBall_zero_iff.1 v.2⟩
      (congrArg Subtype.val e)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, ht, hw⟩ := e
    exact Prod.ext rfl (Prod.ext (Subtype.ext ht) (Subtype.ext hw))
  refine ⟨{ toCobordism := cubeCobordism
            tube := τ
            isEmbedding_tube := hτ
            tube_zero := fun a w => Subtype.ext (h.2.2.1 a w (mem_closedBall_zero_iff.1 w.2)).1
            tube_one := fun a w => Subtype.ext (h.2.2.1 a w (mem_closedBall_zero_iff.1 w.2)).2
            tube_notMem := fun a t w h0 h1 hb => (mem_boundary_standardCube _).1 hb
              (h.2.2.2.1 a _ ⟨t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm),
                t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)⟩ _ (mem_closedBall_zero_iff.1 w.2)) },
    Homeomorph.refl _, ⟨K, J, h, ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩,
      fun j => j.elim0,
      fun q q' e => Subtype.ext (congrArg (fun x : ↥standardCube => (x : Space)) e),
      fun p => p.1.elim0,
      eq_univ_of_forall fun (x : ↥standardCube) => .inl ⟨⟨(x : Space), x.2, by simp⟩, rfl⟩,
      fun q j => j.elim0, fun q q' e => Subtype.ext e, fun q a p e => Subtype.ext e,
      fun q j => j.elim0⟩, fun _ => rfl, fun _ _ => rfl⟩

end StatementNotions

end
