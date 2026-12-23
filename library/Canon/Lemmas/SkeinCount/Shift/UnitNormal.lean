/-
The unit normals of planes in the Lagrangian of a brane.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.SkeinCount.BraneFamily

/-!
# Unit normals

A plane in a tangent space of the Lagrangian of a brane, with an ordered basis, has a positive unit
normal.

## Main results

* `SkeinsOnBranes.BraneFamily.exists_isUnitNormal`: unit normals exist.
* `SkeinsOnBranes.BraneFamily.IsUnitNormal.eq`: they are unique.
* `SkeinsOnBranes.BraneFamily.IsUnitNormal.eventually_pos`: nearby vectors are on the same
  side of the plane.
* `SkeinsOnBranes.BraneFamily.IsUnitNormal.sq_inner_mul_gram`: distances from the plane.
-/

open Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  (B : BraneFamily σ IM M) (s : P)

/-- **Planes in the tangent spaces of the Lagrangian have positive unit normals.** -/
theorem exists_isUnitNormal {m : M} {a b : TangentSpace IM m} (h : LinearIndependent ℝ ![a, b]) :
    ∃ ν, B.IsUnitNormal s m a b ν := by
  have h3 := B.finrank_eq_three
  have : FiniteDimensional ℝ (TangentSpace IM m) := ‹FiniteDimensional ℝ F›
  let g : TangentSpace IM m →L[ℝ] TangentSpace IM m →L[ℝ] ℝ := (B.metric s).inner m
  -- a vector orthogonal to the plane
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := ((g a).toLinearMap.prod (g b).toLinearMap)) (by
      rw [finrank_prod, finrank_self]
      exact (by norm_num : 1 + 1 < 3).trans_eq h3.symm))
  have hpos : 0 < g v v := (B.metric s).pos m v hv0
  obtain ⟨hav, hbv⟩ : g a v = 0 ∧ g b v = 0 := Prod.ext_iff.1 hv
  set n := (√(g v v))⁻¹ • v with hn
  have han : g a n = 0 := by rw [hn, map_smul, hav, smul_zero]
  have hbn : g b n = 0 := by rw [hn, map_smul, hbv, smul_zero]
  have hnn : g n n = 1 := by
    rw [hn, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hli : LinearIndependent ℝ ![a, b, n] := by
    refine Fintype.linearIndependent_iff.2 fun x hx => ?_
    rw [Fin.sum_univ_three] at hx
    have h2 : x 2 = 0 := by
      have h2 := congrArg (fun w => g w n) hx
      simpa [han, hbn, hnn] using h2
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 h (x 0) (x 1) (by simpa [h2] using hx)
    intro i
    fin_cases i
    exacts [h0, h1, h2]
  let e := (basisOfLinearIndependentOfCardEqFinrank hli (by
    rw [Fintype.card_fin]; exact h3.symm)).reindex (finCongr h3.symm)
  have he (k : Fin 3) : e (Fin.cast h3.symm k) = ![a, b, n] k := by simp [e, Basis.reindex_apply]
  rcases e.orientation_eq_or_eq_neg (B.orientation.toFun m) with ho | ho
  · exact ⟨n, han, hbn, hnn, h3.symm, e, ho.symm, he⟩
  · refine ⟨-n, by rw [map_neg, han, neg_zero], by rw [map_neg, hbn, neg_zero], ?_, h3.symm,
      e.unitsSMul (Function.update 1 (Fin.cast h3.symm 2) (-1)), ?_, fun k => ?_⟩
    · show g (-n) (-n) = 1
      rw [map_neg, map_neg, neg_apply, neg_neg, hnn]
    · rw [e.orientation_neg_single]
      exact ho.symm
    · rw [e.unitsSMul_apply, he]
      fin_cases k <;> simp

variable {B s}

/-- A plane and its unit normal have a positive basis. -/
theorem IsUnitNormal.exists_basis {m : M} {a b ν : TangentSpace IM m}
    (h : B.IsUnitNormal s m a b ν) : ∃ e : Basis (Fin 3) ℝ (TangentSpace IM m),
      (e.reindex (finCongr B.finrank_eq_three.symm)).orientation = B.orientation.toFun m ∧
        e 0 = a ∧ e 1 = b ∧ e 2 = ν := by
  obtain ⟨-, -, -, h3, e, ho, he⟩ := h
  refine ⟨e.reindex (finCongr h3.symm), ?_, ?_, ?_, ?_⟩
  · rw [← ho]
    congr 1
    ext k
    simp [Basis.reindex_apply]
  · exact (Basis.reindex_apply _ _ _).trans (he 0)
  · exact (Basis.reindex_apply _ _ _).trans (he 1)
  · exact (Basis.reindex_apply _ _ _).trans (he 2)

/-- The product with a unit normal is the coordinate off the plane. -/
theorem IsUnitNormal.inner_eq_repr {m : M} {e : Basis (Fin 3) ℝ (TangentSpace IM m)}
    (h : B.IsUnitNormal s m (e 0) (e 1) (e 2)) (v : TangentSpace IM m) :
    (B.metric s).inner m v (e 2) = e.repr v 2 := by
  have h1 := congrArg (fun w => (B.metric s).inner m w (e 2)) (e.sum_repr v)
  rw [Fin.sum_univ_three] at h1
  simp only [map_add, map_smul, add_apply, smul_apply] at h1
  rw [h.1, h.2.1, h.2.2.1] at h1
  simpa using h1.symm

/-- Vectors near a unit normal are on the same side of the plane. -/
theorem IsUnitNormal.eventually_pos {N : Type*} [TopologicalSpace N] {c : N → M}
    {a b v : ∀ y, TangentSpace IM (c y)} {y₀ : N}
    (ha : ContinuousAt (fun y => (⟨c y, a y⟩ : TangentBundle IM M)) y₀)
    (hb : ContinuousAt (fun y => (⟨c y, b y⟩ : TangentBundle IM M)) y₀)
    (hv : ContinuousAt (fun y => (⟨c y, v y⟩ : TangentBundle IM M)) y₀)
    (h : B.IsUnitNormal s (c y₀) (a y₀) (b y₀) (v y₀)) :
    ∀ᶠ y in 𝓝 y₀, ∀ ν, B.IsUnitNormal s (c y) (a y) (b y) ν →
      0 < (B.metric s).inner (c y) (v y) ν := by
  obtain ⟨e₀, ho₀, ha₀, hb₀, hv₀⟩ := h.exists_basis
  let φ (w : ∀ y, TangentSpace IM (c y)) (y : N) : F :=
    tangentCoordChange IM (c y) (c y₀) (c y) (w y)
  have hφ {w : ∀ y, TangentSpace IM (c y)}
      (hw : ContinuousAt (fun y => (⟨c y, w y⟩ : TangentBundle IM M)) y₀) :
      ContinuousAt c y₀ ∧ ContinuousAt (φ w) y₀ :=
    (FiberBundle.continuousAt_totalSpace (F := F) _).1 hw
  have hdet : ContinuousAt (fun y => e₀.det ![φ a y, φ b y, φ v y]) y₀ := by
    refine (Manifold.continuous_basis_det (E := F) e₀).continuousAt.comp
      (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [(hφ ha).2, (hφ hb).2, (hφ hv).2]
  have h1 : e₀.det ![φ a y₀, φ b y₀, φ v y₀] = 1 := by
    refine (congrArg e₀.det ?_).trans e₀.det_self
    ext i
    have h0 (w : F) : tangentCoordChange IM (c y₀) (c y₀) (c y₀) w = w :=
      tangentCoordChange_self (mem_extChartAt_source _)
    fin_cases i
    exacts [(h0 _).trans ha₀.symm, (h0 _).trans hb₀.symm, (h0 _).trans hv₀.symm]
  filter_upwards [hdet.eventually (lt_mem_nhds (h1 ▸ one_pos)),
    (hφ ha).1.eventually (B.orientation.locally_const (c y₀))] with y hy ⟨A, hA, hAo⟩ ν hν
  obtain ⟨e, ho, hea, heb, rfl⟩ := hν.exists_basis
  have h2 : 0 < e₀.det fun i => A (e i) := by
    refine (Manifold.reindex_map_orientation_eq_iff B.finrank_eq_three B.finrank_eq_three rfl e e₀
      A).1 ?_
    rw [ho, ho₀]
    simpa using hAo
  have h3 : e₀.det ![φ a y, φ b y, φ v y] = (e₀.det fun i => A (e i)) * e.repr (v y) 2 := by
    have h4 := DFunLike.congr_fun ((e₀.det.compLinearMap A.toLinearMap).eq_smul_basis_det e)
      ![e 0, e 1, v y]
    have h5 : e.det ![e 0, e 1, v y] = e.repr (v y) 2 := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply]
    rw [AlternatingMap.smul_apply, h5] at h4
    refine Eq.trans (congrArg e₀.det (funext fun i => ?_)) h4
    fin_cases i
    exacts [(hA _).symm.trans (congrArg A hea.symm), (hA _).symm.trans (congrArg A heb.symm),
      (hA _).symm]
  rw [← hea, ← heb] at hν
  rw [hν.inner_eq_repr]
  exact pos_of_mul_pos_right (h3 ▸ hy) h2.le

/-- A plane with an ordered basis has only one positive unit normal. -/
theorem IsUnitNormal.eq {m : M} {a b ν ν' : TangentSpace IM m} (h : B.IsUnitNormal s m a b ν)
    (h' : B.IsUnitNormal s m a b ν') : ν' = ν := by
  let g : TangentSpace IM m →L[ℝ] TangentSpace IM m →L[ℝ] ℝ := (B.metric s).inner m
  have hs (v w : TangentSpace IM m) : g v w = g w v := (B.metric s).symm m v w
  have hpos : 0 < g ν' ν := (IsUnitNormal.eventually_pos (N := Unit) (c := fun _ => m)
    (a := fun _ => a) (b := fun _ => b) (v := fun _ => ν') (y₀ := ()) continuousAt_const
    continuousAt_const continuousAt_const h').self_of_nhds ν h
  have haν : g a ν = 0 := h.1
  have hbν : g b ν = 0 := h.2.1
  have hνν : g ν ν = 1 := h.2.2.1
  have haν' : g a ν' = 0 := h'.1
  have hbν' : g b ν' = 0 := h'.2.1
  obtain ⟨e, -, ha, hb, he⟩ := h.exists_basis
  obtain ⟨c, hc⟩ : ∃ c, g ν' ν = c := ⟨_, rfl⟩
  have h1 : (g (ν' - c • ν)).toLinearMap = 0 := e.ext fun k => by
    have h1 (w : TangentSpace IM m) : g (ν' - c • ν) w = g w ν' - c * g w ν := by
      rw [hs, map_sub, map_smul, smul_eq_mul]
    refine (h1 _).trans ?_
    fin_cases k
    · simp [ha, haν, haν']
    · simp [hb, hbν, hbν']
    · simp [he, hνν, hs ν ν', hc]
  have h2 : ν' = c • ν := sub_eq_zero.1 (by_contra fun h0 =>
    ((B.metric s).pos m _ h0).ne' (LinearMap.congr_fun h1 _))
  have h3 : c * c = 1 := by
    have h3 : g ν' ν' = 1 := h'.2.2.1
    rw [h2, map_smul, map_smul, smul_apply, hνν] at h3
    simpa using h3
  rw [h2, (mul_self_eq_one_iff.1 h3).resolve_right fun h4 => by linarith, one_smul]

/-- The Gram determinant of a pair of independent vectors is positive. -/
theorem gram_pos {m : M} {a b : TangentSpace IM m} (h : LinearIndependent ℝ ![a, b]) :
    0 < (B.metric s).inner m a a * (B.metric s).inner m b b - (B.metric s).inner m a b ^ 2 := by
  set g : TangentSpace IM m →L[ℝ] TangentSpace IM m →L[ℝ] ℝ := (B.metric s).inner m
  have hs : g b a = g a b := (B.metric s).symm m b a
  have hb : 0 < g b b := (B.metric s).pos m b (h.ne_zero 1)
  have h1 : 0 < g (g b b • a - g a b • b) (g b b • a - g a b • b) :=
    (B.metric s).pos m _ fun h0 => hb.ne' (LinearIndependent.pair_iff.1 h _ (-g a b)
      (by rwa [neg_smul, ← sub_eq_add_neg])).1
  refine pos_of_mul_pos_right (h1.trans_eq ?_) hb.le
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hs]
  ring

/-- The distance of a vector from a plane, by Gram determinants. -/
theorem IsUnitNormal.sq_inner_mul_gram {m : M} {a b ν : TangentSpace IM m}
    (h : B.IsUnitNormal s m a b ν) (v : TangentSpace IM m) :
    let g := (B.metric s).inner m
    g v ν ^ 2 * (g a a * g b b - g a b ^ 2) =
      g v v * (g a a * g b b - g a b ^ 2) - g a v ^ 2 * g b b - g b v ^ 2 * g a a +
        2 * g a b * g a v * g b v := by
  intro g
  obtain ⟨e, -, ha, hb, hν⟩ := h.exists_basis
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z : ℝ, v = x • a + y • b + z • ν :=
    ⟨_, _, _, by rw [← ha, ← hb, ← hν, ← Fin.sum_univ_three fun i => e.repr v i • e i, e.sum_repr]⟩
  have hs (v w : TangentSpace IM m) : g v w = g w v := (B.metric s).symm m v w
  have h1 : g a ν = 0 := h.1
  have h2 : g b ν = 0 := h.2.1
  have h3 : g ν ν = 1 := h.2.2.1
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs ν a, hs ν b, hs b a, h1, h2,
    h3]
  ring

end SkeinsOnBranes.BraneFamily
