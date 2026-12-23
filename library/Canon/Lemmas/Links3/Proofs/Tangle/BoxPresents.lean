/-
The two boxes of a tangle in the slab have the same plane diagram.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlabChart
import Canon.Lemmas.Tangle.BendFamily
import Canon.Lemmas.Tangle.DepthDiagram
import Canon.Lemmas.Tangle.PlaneMove
import Canon.Lemmas.Tangle.PresentsStable

/-!
# The plane diagrams of the two boxes of a tangle

A tangle in the slab becomes a tangle in a box by a translation and a change of scale
(`Published3.Links.Slab.toBox`), or by a compression of the plane that keeps the end points
(`Published3.Links.Slab.toOriented`). The plane diagrams of the two tangles have the same codes.

## Main results

* `Published3.Links.Slab.presents_toOriented_iff`
-/

noncomputable section

open Set TangleB
open scoped ContDiff

namespace Published3.Links.Slab

variable {n m : ℕ} {R : ℝ}

/-- The compression of the `x`-axis on the plane of the diagram of the tangle in the box of width
`2 R`. -/
def flatChart (n m : ℕ) (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (chartX n m (p.1 - R), p.2)

/-- The derivative of the compression. -/
theorem hasFDerivAt_flatChart (p : ℝ × ℝ) : HasFDerivAt (flatChart n m R)
    ((deriv (chartX n m) (p.1 - R) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h := ((chartX_spec n m).1.differentiable (by simp) (p.1 - R)).hasDerivAt
  exact (h.comp_hasFDerivAt p ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const R)).prodMk
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

variable {T : Canon.Tangle n m}

/-- The Jacobian determinant of the compression is positive. -/
theorem det2_flatChart_pos (p : ℝ × ℝ) :
    0 < det2 (((deriv (chartX n m) (p.1 - R) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0))
      (((deriv (chartX n m) (p.1 - R) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1)) := by
  simpa [det2] using (chartX_spec n m).2.1 (p.1 - R)

/-- The compression is injective. -/
theorem flatChart_injective : Function.Injective (flatChart n m R) := fun p q e => by
  have h := MonotoneInterpolation.injective_of_deriv_pos (chartX_spec n m).2.1
    (congrArg Prod.fst e : chartX n m (p.1 - R) = chartX n m (q.1 - R))
  exact Prod.ext (sub_left_injective h) (Prod.ext_iff.1 e).2

/-- The compressed `x`-axis is the interval from zero to the width of the official box. -/
theorem chartX_mem_Ioo (x : ℝ) : chartX n m x ∈ Ioo 0 (max (n : ℝ) m + 1) :=
  (chartX_spec n m).2.2.2 ▸ mem_range_self x

/-- The tangle in the box of width `2 R` with its `x`-axis compressed. -/
def flatBox (h : IsBound T R) : TangleB T.numArcs T.numCircles :=
  planarImage (toBox h) (flatChart n m R) (max (n : ℝ) m + 1) 1 (by positivity) one_pos
    (((chartX_spec n m).1.comp (contDiff_fst.sub contDiff_const)).prodMk contDiff_snd)
    flatChart_injective.injOn
    (fun p _ => by
      rw [(hasFDerivAt_flatChart p).fderiv]
      exact (det2_flatChart_pos p).ne')
    (fun _ hp => ⟨chartX_mem_Ioo _, hp.2⟩) fun _ _ _ hz => ⟨chartX_mem_Ioo _, hz⟩

/-- Two tangles in one box whose components have the same projections, parameter by parameter, and
the same order of depths are joined by an isotopy of plane diagrams. -/
theorem genericJoined_of_depth {k l : ℕ} {S S' : TangleB k l} (hS : S.HasGenericProjection)
    (hw : S.width = S'.width) (hh : S.height = S'.height)
    (hp : ∀ x t, proj (S'.curve x t) = proj (S.curve x t))
    (ho : ∀ x t x' t', (S.curve x t).2.1 < (S.curve x' t').2.1 ↔
      (S'.curve x t).2.1 < (S'.curve x' t').2.1) : S.GenericJoined S' := by
  obtain ⟨F, hF, hfix, hu, a0, c0, a1, c1⟩ := exists_family_of_proj_eq hw hh
    (fun i t _ => hp (Sum.inl i) t) (fun j t => hp (Sum.inr j) t)
    (fun i t ht => hS.1 _ (Or.inl ⟨i, t, ht, rfl⟩)) (fun j t => hS.1 _ (Or.inr ⟨j, t, rfl⟩))
    (fun i i' t _ t' _ _ => ho (Sum.inl i) t (Sum.inl i') t')
    (fun j j' t t' _ => ho (Sum.inr j) t (Sum.inr j') t')
    fun i j t _ t' _ => ho (Sum.inl i) t (Sum.inr j) t'
  have h0 : S = F 0 := ext_of (hu 0).1.symm (hu 0).2.1.symm (fun i t => (a0 i t).symm)
    fun j t => (c0 j t).symm
  have h1 : F 1 = S' := ext_of ((hu 1).1.trans hw) ((hu 1).2.1.trans hh) a1 c1
  exact ⟨F, hF, hfix, fun u _ => hS.of_proj_eq (hu u).2.2.1 (hu u).2.2.2, h0 ▸ .refl _,
    h1 ▸ .refl _⟩

/-- The components of the compressed tangle. -/
theorem flatBox_curve (h : IsBound T R) (x : T.Component) (t : ℝ) :
    (flatBox h).curve x t = (chartX n m (T.curve x t 0), T.curve x t 1 / R, T.curve x t 2) := by
  have key (p : EuclideanSpace ℝ (Fin 3)) : planarMap (flatChart n m R) (boxMap R p) =
      (chartX n m (p 0), p 1 / R, p 2) := by
    simp [planarMap, flatChart, boxMap, proj]
  rcases x with i | j
  exacts [key (T.arc i t), key (T.circle j t)]

/-- The components of the official tangle. -/
theorem toOriented_curve (T : Canon.Tangle n m) (x : T.Component) (t : ℝ) :
    (toOriented T).tangle.curve x t = chart n m (T.curve x t) := by
  rcases x with i | j <;> rfl

/-- The two tangles have the same plane diagram. -/
theorem depth_iff (h : IsBound T R) (x : T.Component) (t : ℝ) (x' : T.Component) (t' : ℝ) :
    ((flatBox h).curve x t).2.1 < ((flatBox h).curve x' t').2.1 ↔
      ((toOriented T).tangle.curve x t).2.1 < ((toOriented T).tangle.curve x' t').2.1 := by
  rw [flatBox_curve, flatBox_curve, toOriented_curve, toOriented_curve]
  exact (div_lt_div_iff_of_pos_right h.1).trans
    (strictMono_of_deriv_pos chartY_spec.2.1).lt_iff_lt.symm

/-- A code of the plane diagram of a tangle is a code of the diagram of every tangle that arises by
an increasing change of the abscissas. -/
theorem presents_of_abscissa {k l a b : ℕ} {S S' : TangleB k l} {P : RawPD a b} {o : P.Orientation}
    {f : ℝ → ℝ} (hP : P.Presents o S) (hh : S'.height = S.height)
    (hc : ∀ x t, S'.curve x t = (f (S.curve x t).1, (S.curve x t).2.1, (S.curve x t).2.2))
    (hd : ∀ x t, ∃ d > 0, HasDerivAt f d (S.curve x t).1)
    (hf : ∀ x t x' t', (S.curve x t).1 < (S.curve x' t').1 →
      f (S.curve x t).1 < f (S.curve x' t').1) : P.Presents o S' := by
  have hm (p : ℝ × ℝ) (hp : p ∈ proj '' S.carrier) : ∃ x t, (S.curve x t).1 = p.1 := by
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨x, t, -, rfl⟩ := S.mem_carrier_iff_comp.1 hq
    exact ⟨x, t, rfl⟩
  have hmove : S.IsPlaneMove S' fun p => (f p.1, p.2) := by
    refine ⟨fun i t _ => hc (Sum.inl i) t, fun j t => hc (Sum.inr j) t, fun p hp q hq e => ?_,
      fun p hp => ?_⟩
    · obtain ⟨x, t, hx⟩ := hm p hp
      obtain ⟨y, s, hy⟩ := hm q hq
      refine Prod.ext (le_antisymm ?_ ?_) (Prod.ext_iff.1 e).2 <;> refine not_lt.1 fun hlt => ?_
      · have := hf y s x t (by rwa [hx, hy])
        rw [hx, hy] at this
        exact this.ne' (Prod.ext_iff.1 e).1
      · have := hf x t y s (by rwa [hx, hy])
        rw [hx, hy] at this
        exact this.ne (Prod.ext_iff.1 e).1
    · obtain ⟨x, t, hx⟩ := hm p hp
      obtain ⟨d, hd0, hd⟩ := hd x t
      rw [hx] at hd
      exact ⟨_, (hd.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt, by simpa [det2] using hd0⟩
  refine hP.planeMove_refl hmove fun comp par hM => ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_,
    fun i j hij => ?_⟩
  · obtain ⟨e, he, hp, -, hz⟩ := hM.2.2.2.2.2.2.1 i
    rw [hc, he, hp]
    exact hz
  · simp only [hc]
    exact hf _ _ _ _ (hM.2.2.2.2.2.2.2.1 hij)
  · obtain ⟨e, he, hp, -, hz⟩ := hM.2.2.2.2.2.2.2.2.2.1 i
    rw [hc, he, hp]
    exact hz.trans hh.symm
  · simp only [hc]
    exact hf _ _ _ _ (hM.2.2.2.2.2.2.2.2.2.2.1 hij)

/-- **One plane diagram.** The codes of the plane diagram of a tangle in the slab are the same for
both ways of placing the tangle in a box. -/
theorem presents_toOriented_iff {a b : ℕ} {P : RawPD a b} {o : P.Orientation} (h : IsBound T R) :
    P.Presents o (toOriented T).tangle ↔ P.Presents o (toBox h) := by
  have hproj (x : T.Component) (t : ℝ) :
      proj ((toOriented T).tangle.curve x t) = proj ((flatBox h).curve x t) := by
    rw [flatBox_curve, toOriented_curve]
    rfl
  have hd := (chartX_spec n m).2.1
  constructor
  · intro hP
    refine presents_of_abscissa (S := flatBox h) (f := fun x => Function.invFun (chartX n m) x + R)
      (hP.of_genericJoined (genericJoined_of_depth hP.1 rfl rfl (fun x t => (hproj x t).symm)
        fun x t x' t' => (depth_iff h x t x' t').symm)) rfl (fun x t => ?_) (fun x t => ?_)
        fun x t x' t' hlt => ?_
    · rw [flatBox_curve, toBox_curve, MonotoneInterpolation.invFun_apply hd]
      rfl
    · rw [flatBox_curve]
      exact ⟨_, inv_pos.2 (hd _),
        (MonotoneInterpolation.hasDerivAt_invFun (chartX_spec n m).1 hd _).add_const R⟩
    · rw [flatBox_curve, flatBox_curve] at hlt ⊢
      rw [MonotoneInterpolation.invFun_apply hd, MonotoneInterpolation.invFun_apply hd]
      exact add_lt_add_left ((strictMono_of_deriv_pos hd).lt_iff_lt.1 hlt) R
  · intro hP
    have hP' : P.Presents o (flatBox h) := by
      have hc (x : ℝ) := ((chartX_spec n m).1.differentiable (by simp) (x - R)).hasDerivAt
      refine presents_of_abscissa (f := fun x => chartX n m (x - R)) hP rfl (fun x t => ?_)
        (fun x t => ⟨_, hd _, (hc _).comp_sub_const _ R⟩)
        fun x t x' t' hlt => strictMono_of_deriv_pos hd (sub_lt_sub_right hlt R)
      rw [flatBox_curve, toBox_curve]
      simp [boxMap]
    exact hP'.of_genericJoined (genericJoined_of_depth hP'.1 rfl rfl hproj (depth_iff h))

end Published3.Links.Slab
