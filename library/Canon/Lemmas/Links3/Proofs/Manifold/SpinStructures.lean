import Canon.Bridge.Proofs.Spin.Frames

/-!
# Spin structures

A spin structure on an oriented manifold is a class modulo two on the space of its positive frames
with a prescribed value on the turns of planes.  `Canon.ManifoldSpinStructure` takes a homomorphism
from the first homology of the space of frames to `ℤ/2` and prescribes its value on the turns of the
first two vectors of a frame; the official `Manifold.SpinStructureB` takes a homomorphism from the
fundamental group to `{1, -1}` and prescribes its value on the turns of any two vectors.  On
connected manifolds of every positive dimension the two are in bijection, and the bijection keeps
the value on every closed curve of frames.

## Main results

* `Published3.Links.SpinStructures.equiv`: the bijection.
* `Published3.Links.SpinStructures.monodromy_equiv`: the values on closed curves.
-/

noncomputable section

open Module Manifold Manifold.SpinStructureB
open scoped Manifold

namespace Published3.Links.SpinStructures

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {n : ℕ} [NeZero n]

/-- In dimension one no closed curve of frames is a turn of a plane. -/
theorem not_isPlaneTurn_of_eq_one (hn : n = 1) (γ : C(Circle, Canon.PositiveFrames o.toOther n)) :
    ¬ Canon.IsPlaneTurn γ := by
  subst hn
  rintro ⟨e, he⟩
  obtain ⟨x, h, -, f, hf, -, hpos⟩ := (γ (Circle.exp (3 * Real.pi / 4))).2
  have hE : 0 < finrank ℝ E := h ▸ one_pos
  have hv : (((γ (Circle.exp (3 * Real.pi / 4))).1 0).2 : E) = 0 := by
    have h1 := (he (3 * Real.pi / 4) 0).2
    have hc : Real.cos (3 * Real.pi / 4) + Real.sin (3 * Real.pi / 4) = 0 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_four, Real.sin_pi_div_four, neg_add_cancel]
    have hw : ∀ w : E, Real.cos (3 * Real.pi / 4) • w + Real.sin (3 * Real.pi / 4) • w = 0 :=
      fun w => by rw [← add_smul, hc, zero_smul]
    exact h1.trans ((if_pos rfl).trans (hw _))
  refine hpos.ne' (f.map_coord_zero ⟨0, hE⟩ ?_)
  exact hv

/-- In dimension at least two a turn of a plane is the turn of the first two vectors of a frame. -/
theorem isPlaneTurn_iff_of_two_le (h : finrank ℝ E = n) (hn : 2 ≤ n)
    (γ : C(Circle, Canon.PositiveFrames o.toOther n)) :
    Canon.IsPlaneTurn γ ↔ ∃ q : OrientedFrameBundle o, γ =
      ContinuousMap.comp (OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _))
        (OrientedFrameBundle.rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩
          (by simp [Fin.ext_iff])) := by
  have hv : ∀ (q : OrientedFrameBundle o) (t : ℝ) (i : Fin n),
      ((OrientedFrameBundle.rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩
        (by simp [Fin.ext_iff]) (Circle.exp t)).1.2 (Fin.cast h.symm i)).proj = q.1.1 ∧
      let v : Fin n → E := fun j => (q.1.2 (Fin.cast h.symm j)).2
      (((OrientedFrameBundle.rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩
        (by simp [Fin.ext_iff]) (Circle.exp t)).1.2 (Fin.cast h.symm i)).2 : E) =
        if i = 0 then Real.cos t • v 0 + Real.sin t • v 1
        else if i = 1 then -Real.sin t • v 0 + Real.cos t • v 1
        else v i := by
    intro q t i
    refine ⟨rfl, ?_⟩
    have v1 : ((1 : Fin n) : ℕ) = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have h1 : ((Fin.cast h.symm i = (⟨0, by omega⟩ : Fin (finrank ℝ E))) ↔ i = 0) := by
      simp only [Fin.ext_iff, Fin.val_cast, Fin.val_zero]
    have h2 : ((Fin.cast h.symm i = (⟨1, by omega⟩ : Fin (finrank ℝ E))) ↔ i = 1) := by
      simp only [Fin.ext_iff, Fin.val_cast, v1]
    have e0 : Fin.cast h.symm (0 : Fin n) = (⟨0, by omega⟩ : Fin (finrank ℝ E)) :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_zero])
    have e1 : Fin.cast h.symm (1 : Fin n) = (⟨1, by omega⟩ : Fin (finrank ℝ E)) :=
      Fin.ext (by simp only [Fin.val_cast, v1])
    intro v
    show (OrientedFrameBundle.rotatedVec q _ _ _ _ : E) = _
    simp only [v, OrientedFrameBundle.rotatedVec, h1, h2, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [e0, e1]
    by_cases hi0 : i = 0
    · simp only [if_pos hi0]
      rfl
    · by_cases hi1 : i = 1
      · simp only [if_neg hi0, if_pos hi1]
        exact (if_pos hi1).symm
      · simp only [if_neg hi0, if_neg hi1]
        exact (if_neg hi1).symm
  constructor
  · rintro ⟨e, he⟩
    set q := (OrientedFrameBundle.otherHomeomorph h).symm e with hq
    have heq : ∀ i, e.1 i = q.1.2 (Fin.cast h.symm i) := fun i => by
      rw [← OrientedFrameBundle.otherHomeomorph_apply h q i, hq, Homeomorph.apply_symm_apply]
    refine ⟨q, ContinuousMap.ext fun z => Subtype.ext (funext fun i => ?_)⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨hp, hw⟩ := he t i
    obtain ⟨hp', hw'⟩ := hv q t i
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · rw [hp, heq]
      obtain ⟨b, -, hb⟩ := q.2
      exact (congrArg Bundle.TotalSpace.proj (hb _)).trans hp'.symm
    · exact hw.trans hw'.symm
  · rintro ⟨q, rfl⟩
    refine ⟨OrientedFrameBundle.otherHomeomorph h q, fun t i => ⟨?_, (hv q t i).2⟩⟩
    obtain ⟨b, -, hb⟩ := q.2
    exact (hv q t i).1.trans (congrArg Bundle.TotalSpace.proj (hb _)).symm

omit [FiniteDimensional ℝ E] in
/-- Turning the plane of two vectors in the order `j`, `i` is turning it backwards. -/
theorem rotationLoop_inv (p : OrientedFrameBundle o) {i j : Fin (finrank ℝ E)} (h : i ≠ j)
    (z : Circle) : OrientedFrameBundle.rotationLoop p i j h z =
      OrientedFrameBundle.rotationLoop p j i h.symm z⁻¹ := by
  refine OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun k => ?_
  show (OrientedFrameBundle.rotatedVec p i j z k : E) = OrientedFrameBundle.rotatedVec p j i z⁻¹ k
  have hre : ((z⁻¹ : Circle) : ℂ).re = (z : ℂ).re := by simp
  have him : ((z⁻¹ : Circle) : ℂ).im = -(z : ℂ).im := by simp
  unfold OrientedFrameBundle.rotatedVec
  rw [hre, him, neg_neg]
  by_cases hi : k = i
  · subst hi
    rw [if_pos rfl, if_neg h, if_pos rfl, add_comm]
  · by_cases hj : k = j
    · subst hj
      rw [if_neg hi, if_pos rfl, if_pos rfl, add_comm]
    · rw [if_neg hi, if_neg hj, if_neg hj, if_neg hi]

variable {p₀ : OrientedFrameBundle o}

/-- **Spin classes**: a homomorphism from the fundamental group of the frame bundle to `{1, -1}` is
`-1` on the turns of any two vectors exactly when the class modulo two that it defines on the
homology of the space of frames is `1` on the turns of the first two. -/
theorem isSpinClass_iff [ConnectedSpace M] (h : finrank ℝ E = n)
    (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ) :
    IsSpinClass ξ ↔ ∀ γ : C(Circle, Canon.PositiveFrames o.toOther n), Canon.IsPlaneTurn γ →
      monodromy p₀ h ξ (Canon.closedCurveClass γ) = 1 := by
  have := pathConnectedSpace_frames p₀
  have key : ∀ (γ : C(Circle, OrientedFrameBundle o)) (g : FundamentalGroup _ p₀),
      FundamentalGroup.RepresentsLoop g γ → (ξ g = -1 ↔ monodromy p₀ h ξ (Canon.closedCurveClass
        (ContinuousMap.comp (OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _)) γ)) = 1) :=
    fun γ g hg => by
      rw [monodromy_closedCurveClass h ξ hg, ← Canon.signEquiv_neg_one,
        Canon.signEquiv.injective.eq_iff]
      rfl
  constructor
  · intro hξ γ hγ
    have hn : 2 ≤ n := by
      by_contra hn
      exact not_isPlaneTurn_of_eq_one (by have := NeZero.ne n; omega) γ hγ
    obtain ⟨q, rfl⟩ := (isPlaneTurn_iff_of_two_le h hn γ).1 hγ
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀
      (OrientedFrameBundle.rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]))
    exact (key _ g hg).1 (hξ q _ _ _ g hg)
  · intro hξ p i j hij g hg
    have hij' := Fin.val_ne_of_ne hij
    have hn : 2 ≤ n := by omega
    have turn : ∀ (q : OrientedFrameBundle o) (g : FundamentalGroup _ p₀),
        FundamentalGroup.RepresentsLoop g (OrientedFrameBundle.rotationLoop q ⟨0, by omega⟩
          ⟨1, by omega⟩ (by simp [Fin.ext_iff])) → ξ g = -1 := fun q g hg =>
      (key _ g hg).2 (hξ _ ((isPlaneTurn_iff_of_two_le h hn _).2 ⟨q, rfl⟩))
    rcases hn.lt_or_eq with hn | rfl
    · obtain ⟨q, hq⟩ := OrientedFrameBundle.rotationLoop_homotopic (by omega) p hij
      exact turn q g (hg.of_homotopic hq)
    · have h1 : 1 < finrank ℝ E := by omega
      have h01 : i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val = 0 := by omega
      rcases h01 with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · obtain rfl : i = ⟨0, zero_lt_one.trans h1⟩ := Fin.ext hi
        obtain rfl : j = ⟨1, h1⟩ := Fin.ext hj
        exact turn p g hg
      · obtain rfl : i = ⟨1, h1⟩ := Fin.ext hi
        obtain rfl : j = ⟨0, zero_lt_one.trans h1⟩ := Fin.ext hj
        have := turn p g⁻¹ (hg.inv fun z => rotationLoop_inv p _ z)
        rw [map_inv, inv_eq_iff_eq_inv] at this
        exact this

variable [ConnectedSpace M]

/-- The class modulo two of a homomorphism that comes from such a class is that class. -/
theorem monodromy_signHom (h : finrank ℝ E = n)
    (φ : Canon.singularHomology 1 (Canon.PositiveFrames o.toOther n) →+ ZMod 2) :
    monodromy p₀ h (Canon.signHom p₀ (φ.comp (Canon.singularHomologyMap 1
      (OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _))))) = φ := by
  have := pathConnectedSpace_frames p₀
  refine AddMonoidHom.ext fun c => ?_
  refine (DFunLike.congr_fun ((Canon.signHomEquiv p₀).apply_symm_apply _) _).trans ?_
  rw [AddMonoidHom.comp_apply, ← Canon.singularHomologyMap_comp,
    Homeomorph.toContinuousMap_comp_symm, Canon.singularHomologyMap_id]

variable (p₀) in
/-- **Spin structures**: on a connected oriented manifold of positive dimension `n` the official
spin structures, at any base frame, and the spin structures `Canon.ManifoldSpinStructure` are in
bijection. -/
def equiv (h : finrank ℝ E = n) :
    SpinStructureB o p₀ ≃ Canon.ManifoldSpinStructure o.toOther n where
  toFun σ := ⟨h, monodromy p₀ h σ.1, (isSpinClass_iff h σ.1).1 σ.2⟩
  invFun τ := ⟨Canon.signHom p₀ (τ.monodromy.comp (Canon.singularHomologyMap 1
    (OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _)))), (isSpinClass_iff h _).2 <| by
      rw [monodromy_signHom]
      exact τ.monodromy_planeTurn⟩
  left_inv σ := Subtype.ext (by
    have := pathConnectedSpace_frames p₀
    refine Eq.trans (congrArg (Canon.signHom p₀) ?_)
      ((Canon.signHomEquiv p₀).symm_apply_apply σ.1)
    refine AddMonoidHom.ext fun c => congrArg (Canon.parityHom p₀ σ.1) ?_
    rw [← Canon.singularHomologyMap_comp, Homeomorph.symm_comp_toContinuousMap,
      Canon.singularHomologyMap_id])
  right_inv τ := by
    refine Canon.ManifoldSpinStructure.ext ?_
    exact monodromy_signHom (p₀ := p₀) h τ.monodromy

/-- The bijection keeps the value on every closed curve of frames, `-1` being `1` modulo two. -/
theorem monodromy_equiv (h : finrank ℝ E = n) (σ : SpinStructureB o p₀)
    {γ : C(Circle, OrientedFrameBundle o)} {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) :
    (equiv p₀ h σ).monodromy (Canon.closedCurveClass
      (ContinuousMap.comp (OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _)) γ)) = 1 ↔
      σ.1 g = -1 := by
  refine Iff.trans (Eq.congr_left (monodromy_closedCurveClass h σ.1 hg)) ?_
  rw [← Canon.signEquiv_neg_one, Canon.signEquiv.injective.eq_iff]
  rfl

end Published3.Links.SpinStructures

end
