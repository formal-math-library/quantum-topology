/-
The calculus of parametrisations of local degree one.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveAt
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Manifold.OrientedHomeomorphic

/-!
# The calculus of positive parametrisations

Facts on `Manifold3.IsPositiveAt o ψ a`, for maps `ψ : ℂ × S¹ → M` into oriented 3-manifolds.

* `Manifold3.IsPositiveAt.congr`: only the germ at the point matters.
* `Manifold3.isPositiveAt_iff_read`: any positive basis may be used.
* `Manifold3.isPositiveAt_neg_iff_conj`, `Manifold3.isPositiveAt_neg_iff_inv`: positive for the
  opposite orientation means positive after `(z, w) ↦ (conj z, w)` or `(z, w) ↦ (z, w⁻¹)`.
* `Manifold3.isPositiveAt_neg_iff_not`, `Manifold3.eventually_isPositiveAt`,
  `Manifold3.isPositiveAt_iff_of_isPreconnected`: for continuous maps injective on an open set,
  exactly one of the two orientations fits, openly, and constantly on preconnected sets;
  `Manifold3.IsPositiveAt.or_conj`, `Manifold3.IsPositiveAt.forall_of_isOpenEmbedding`: the
  forms for open embeddings of the solid torus.
* `Manifold3.IsPositiveAt.comp_cover`, `Manifold3.IsPositiveAt.of_comp_cover`: composition with a
  map of the solid torus read in the coordinates `Manifold3.coverMap`.
* `Manifold3.IsPositiveAt.comp_homeomorph`, `Manifold3.homeomorphPreserves_of_isPositiveAt`,
  `Manifold3.homeomorphPreserves_neg_iff`: orientation-preserving homeomorphisms.
-/

open scoped Manifold Topology ComplexConjugate
open Module Filter Set

namespace Manifold3

attribute [-simp] Basis.equivFun_apply Basis.equivFun_symm_apply

/-- The model space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Three real coordinates. -/
private abbrev R3 := Fin 3 → ℝ

/-- The coordinates `(Re z, Im z, t)` of `ℂ × ℝ`. -/
noncomputable def coverCoord : R3 ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I, y 2)
      invFun := fun v => ![v.1.re, v.1.im, v.2]
      map_add' := fun y y' => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      map_smul' := fun c y => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      left_inv := fun y => by ext i; fin_cases i <;> simp
      right_inv := fun v => Prod.ext (Complex.ext (by simp) (by simp)) (by simp) }

/-- The value of the coordinates. -/
theorem coverCoord_apply (y : R3) : coverCoord y = ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I, y 2) := rfl

/-- Moving the centre of the coordinates. -/
theorem coverMap_add (a : ℂ × Circle) (u v : ℂ × ℝ) :
    coverMap (coverMap a u) v = coverMap a (u + v) := by
  simp [coverMap, add_assoc, mul_assoc, Circle.exp_add]

/-- The coordinates in three real numbers tend to their centre. -/
theorem tendsto_coverMap_coord (a : ℂ × Circle) :
    Tendsto (fun y : R3 => coverMap a (coverCoord y)) (𝓝 0) (𝓝 a) :=
  ((continuous_coverMap a).comp coverCoord.continuous).tendsto' 0 a (by simp [coverMap_zero])

/-- The inverse of the coordinates around a point. -/
noncomputable def coverInv (a b : ℂ × Circle) : ℂ × ℝ :=
  (b.1 - a.1, Complex.arg ((b.2 * a.2⁻¹ : Circle) : ℂ))

/-- The inverse is an inverse. -/
theorem coverMap_coverInv (a b : ℂ × Circle) : coverMap a (coverInv a b) = b := by
  simp only [coverMap, coverInv, Circle.exp_arg, add_sub_cancel, mul_comm b.2,
    mul_inv_cancel_left]

/-- The inverse is continuous at the centre. -/
theorem tendsto_coverInv (a : ℂ × Circle) : Tendsto (coverInv a) (𝓝 a) (𝓝 0) := by
  have h0 : coverInv a a = 0 := by simp [coverInv]
  rw [← h0]
  refine ContinuousAt.prodMk (by fun_prop) ?_
  exact ContinuousAt.comp (g := Complex.arg)
    (Complex.continuousAt_arg (by simp [Complex.slitPlane]))
    (continuous_subtype_val.comp (continuous_snd.mul continuous_const)).continuousAt

/-- The coordinates around a point are injective near their centre. -/
theorem injOn_coverMap_coord (a : ℂ × Circle) :
    InjOn (fun y : R3 => coverMap a (coverCoord y)) (Metric.ball 0 1) := by
  intro y hy y' hy' h
  simp only [coverMap, coverCoord_apply, Prod.mk.injEq, add_right_inj, mul_right_inj] at h
  have hlt : ∀ z : R3, z ∈ Metric.ball (0 : R3) 1 → z 2 ∈ Ioc (-Real.pi) Real.pi := by
    intro z hz
    have h1 : |z 2| < 1 := by
      have := norm_le_pi_norm z 2
      rw [Real.norm_eq_abs] at this
      linarith [mem_ball_zero_iff.1 hz]
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    constructor <;> linarith [Real.pi_gt_three]
  have h2 : y 2 = y' 2 := by
    have := congrArg (fun w : Circle => Complex.arg (w : ℂ)) h.2
    simp only [Circle.coe_exp, Complex.arg_exp_mul_I] at this
    rwa [toIocMod_eq_self Real.two_pi_pos |>.2 (by simpa [two_mul] using hlt y hy),
      toIocMod_eq_self Real.two_pi_pos |>.2 (by simpa [two_mul] using hlt y' hy')] at this
  have h01 := Complex.ext_iff.1 h.1
  funext i
  fin_cases i
  · simpa using h01.1
  · simpa using h01.2
  · exact h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}

/-- The map `ψ` read around `a` in the coordinates of the solid torus and in the chart at `x₀`
with the basis `e`. -/
noncomputable def coverRead (e : Basis (Fin 3) ℝ E3) (x₀ : M) (ψ : ℂ × Circle → M) (a : ℂ × Circle)
    (y : R3) : R3 :=
  e.equivFun (extChartAt (𝓡 3) x₀ (ψ (coverMap a (coverCoord y))))

/-- The orientation of the image of a basis. -/
theorem orientation_map_reindex {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {n m k : ℕ} (b : Basis (Fin n) ℝ V) (A : V ≃ₗ[ℝ] V') (h₁ : n = m) (h₂ : n = k)
    (h₃ : k = m) :
    ((b.map A).reindex (finCongr h₁)).orientation =
      _root_.Orientation.reindex ℝ V' (finCongr h₃)
        (_root_.Orientation.map (Fin k) A (b.reindex (finCongr h₂)).orientation) := by
  rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  congr 1
  ext i
  simp

/-- A basis of the model space is positive at `x` for `o`. -/
def IsPosBasis (o : Manifold.Orientation (𝓡 3) M) (x : M) (e : Basis (Fin 3) ℝ E3) : Prop :=
  ((e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x

/-- Positivity in terms of `Manifold3.coverRead`. -/
theorem isPositiveAt_iff_exists {ψ : ℂ × Circle → M} {a : ℂ × Circle} :
    IsPositiveAt o ψ a ↔
      ∃ e, IsPosBasis o (ψ a) e ∧ IsOrientationPreservingAt (coverRead e (ψ a) ψ a) 0 :=
  Iff.rfl

/-- Two positive bases differ by a linear equivalence of positive determinant. -/
theorem IsPosBasis.det_pos {x : M} {e e' : Basis (Fin 3) ℝ E3} (h : IsPosBasis o x e)
    (h' : IsPosBasis o x e') :
    0 < LinearMap.det ((e.equivFunL.symm.trans e'.equivFunL).toLinearEquiv : R3 →ₗ[ℝ] R3) := by
  have h1 : (e'.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation := h'.trans h.symm
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex] at h1
  have h2 : 0 < e'.det e := h1.trans_eq (congrArg _ (funext fun i => by simp))
  convert h2 using 1
  rw [Basis.det_apply, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
  congr 1
  ext i j
  have hj : e.equivFunL.symm (Pi.single j (1 : ℝ)) = e j :=
    e.equivFun.symm_apply_eq.2 (funext fun k => by simp [Pi.single_apply, eq_comm])
  simp [Basis.toMatrix_apply, hj]

/-- Every point has a positive basis. -/
theorem exists_isPosBasis (o : Manifold.Orientation (𝓡 3) M) (x : M) :
    ∃ e, IsPosBasis o x e := by
  have : Nonempty (Fin (finrank ℝ E3)) := ⟨⟨0, by simp⟩⟩
  let f : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) x) :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)).adjustToOrientation (o.toFun x)
  refine ⟨f.reindex (finCongr finrank_euclideanSpace_fin), ?_⟩
  have he : ((f.reindex (finCongr finrank_euclideanSpace_fin)).reindex
      (finCongr finrank_euclideanSpace_fin.symm) :
        Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) x)) = f := by
    ext i
    simp
  exact (congrArg Basis.orientation he).trans (Basis.orientation_adjustToOrientation _ _)

/-- Any positive basis may be used. -/
theorem isPositiveAt_iff_read {ψ : ℂ × Circle → M} {a : ℂ × Circle} {e : Basis (Fin 3) ℝ E3}
    (he : IsPosBasis o (ψ a) e) :
    IsPositiveAt o ψ a ↔ IsOrientationPreservingAt (coverRead e (ψ a) ψ a) 0 := by
  rw [isPositiveAt_iff_exists]
  refine ⟨?_, fun h => ⟨e, he, h⟩⟩
  rintro ⟨e', he', h⟩
  exact ((isOrientationPreservingAt_linear_comp_iff _ (he'.det_pos he)).2 h).congr
    (Eventually.of_forall fun _ => congrArg e.equivFun (e'.equivFun.symm_apply_apply _))

/-- Only the germ of the map at the point matters. -/
theorem IsPositiveAt.congr {ψ ψ' : ℂ × Circle → M} {a : ℂ × Circle} (h : IsPositiveAt o ψ a)
    (hψ : ψ =ᶠ[𝓝 a] ψ') : IsPositiveAt o ψ' a := by
  obtain ⟨e, he, hr⟩ := isPositiveAt_iff_exists.1 h
  have ha : ψ' a = ψ a := hψ.eq_of_nhds.symm
  refine isPositiveAt_iff_exists.2 ⟨e, ha.symm ▸ he, ?_⟩
  rw [ha]
  refine hr.congr ?_
  have ht := tendsto_coverMap_coord a
  exact (ht.eventually hψ).mono fun y hy =>
    congrArg (fun x => e.equivFun (extChartAt (𝓡 3) (ψ a) x)) hy

/-- The change from the chart at `p` to the chart at `q` in matching bases has local degree
one. -/
theorem isOrientationPreservingAt_transition {p q x : M} (hp : x ∈ (extChartAt (𝓡 3) p).source)
    (hq : x ∈ (extChartAt (𝓡 3) q).source) {ep eq : Basis (Fin 3) ℝ E3}
    (hee : ∀ v, eq.equivFun (tangentCoordChange (𝓡 3) p q x v) = ep.equivFun v) :
    IsOrientationPreservingAt
      (fun y : R3 =>
        eq.equivFun (extChartAt (𝓡 3) q ((extChartAt (𝓡 3) p).symm (ep.equivFun.symm y))))
      (ep.equivFun (extChartAt (𝓡 3) p x)) := by
  set z := extChartAt (𝓡 3) p x
  set T : E3 → E3 := fun v => extChartAt (𝓡 3) q ((extChartAt (𝓡 3) p).symm v)
  have hT : HasFDerivAt T (tangentCoordChange (𝓡 3) p q x) z := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 3) (show x ∈
      (extChartAt (𝓡 3) p).source ∩ (extChartAt (𝓡 3) q).source from ⟨hp, hq⟩)
    exact h.hasFDerivAt (by simp)
  have hd : HasFDerivAt (fun y : R3 => eq.equivFunL (T (ep.equivFunL.symm y)))
      (ContinuousLinearMap.id ℝ R3) (ep.equivFun z) := by
    have h0 : HasFDerivAt T (tangentCoordChange (𝓡 3) p q x)
        (ep.equivFunL.symm (ep.equivFun z)) := by
      convert hT using 1
      exact ep.equivFun.symm_apply_apply z
    have h1 := (eq.equivFunL : E3 →L[ℝ] R3).hasFDerivAt.comp _
      (h0.comp _ (ep.equivFunL.symm : R3 →L[ℝ] E3).hasFDerivAt)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    show eq.equivFun (tangentCoordChange (𝓡 3) p q x (ep.equivFun.symm v)) = v
    rw [hee, LinearEquiv.apply_symm_apply]
  refine isOrientationPreservingAt_of_hasFDerivAt_id hd ?_
  have hO : IsOpen ((extChartAt (𝓡 3) p).target ∩
      (extChartAt (𝓡 3) p).symm ⁻¹' (extChartAt (𝓡 3) q).source) :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p)
      (isOpen_extChartAt_source q)
  have hTc : ∀ v ∈ (extChartAt (𝓡 3) p).target ∩
      (extChartAt (𝓡 3) p).symm ⁻¹' (extChartAt (𝓡 3) q).source, ContinuousAt T v := fun v hv =>
    (((continuousOn_extChartAt q).comp
      ((continuousOn_extChartAt_symm p).mono inter_subset_left) fun w hw => hw.2).continuousAt
        (hO.mem_nhds hv))
  have hz : z ∈ (extChartAt (𝓡 3) p).target ∩
      (extChartAt (𝓡 3) p).symm ⁻¹' (extChartAt (𝓡 3) q).source :=
    ⟨(extChartAt (𝓡 3) p).map_source hp,
      by rw [mem_preimage, (extChartAt (𝓡 3) p).left_inv hp]; exact hq⟩
  have hev : ∀ᶠ y in 𝓝 (ep.equivFun z), ep.equivFunL.symm y ∈ (extChartAt (𝓡 3) p).target ∩
      (extChartAt (𝓡 3) p).symm ⁻¹' (extChartAt (𝓡 3) q).source :=
    ep.equivFunL.symm.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds (by
      convert hz using 1; exact ep.equivFun.symm_apply_apply z))
  exact hev.mono fun y hy => eq.equivFunL.continuous.continuousAt.comp
    ((hTc _ hy).comp ep.equivFunL.symm.continuous.continuousAt)

/-- Near every point positivity can be read in the chart at that point. -/
theorem eventually_isPositiveAt_iff_read {x₀ : M} {e : Basis (Fin 3) ℝ E3}
    (he : IsPosBasis o x₀ e) :
    ∀ᶠ x in 𝓝 x₀, ∀ (ψ : ℂ × Circle → M) (b : ℂ × Circle), ψ b = x → ContinuousAt ψ b →
      (IsPositiveAt o ψ b ↔ IsOrientationPreservingAt (coverRead e x₀ ψ b) 0) := by
  filter_upwards [o.locally_const x₀, extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with
    x hA hx ψ b hb hψ
  obtain ⟨A, hA, hAo⟩ := hA
  have hxx : x ∈ (extChartAt (𝓡 3) x).source := mem_extChartAt_source x
  let e₁ : Basis (Fin 3) ℝ E3 := (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x₀)).map A.symm
  have he₁v : ∀ v : E3, e₁.equivFun v = e.equivFun (tangentCoordChange (𝓡 3) x x₀ x v) := by
    intro v
    exact congrArg e.equivFun (hA v)
  have he₁ : IsPosBasis o x e₁ := by
    refine ((orientation_map_reindex (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x₀)) A.symm _
      finrank_euclideanSpace_fin.symm rfl).trans
        (congrArg (fun u => _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) x) (finCongr rfl)
          (_root_.Orientation.map (Fin (finrank ℝ E3)) A.symm u)) (he.trans hAo.symm))).trans ?_
    simp [← _root_.Orientation.map_symm]
  have ht := tendsto_coverMap_coord b
  have hev : ∀ (p : M), ψ b ∈ (extChartAt (𝓡 3) p).source → ∀ᶠ y in 𝓝 (0 : R3),
      ψ (coverMap b (coverCoord y)) ∈ (extChartAt (𝓡 3) p).source := fun p hp =>
    (hψ.tendsto.comp ht).eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  have h0 : ∀ (e' : Basis (Fin 3) ℝ E3) (p : M),
      coverRead e' p ψ b 0 = e'.equivFun (extChartAt (𝓡 3) p x) := fun e' p => by
    simp [coverRead, coverMap_zero, hb]
  rw [isPositiveAt_iff_read (e := e₁) (by rw [hb]; exact he₁), hb]
  constructor
  · intro h
    have hT := isOrientationPreservingAt_transition (ep := e₁) (eq := e) hxx hx
      fun v => (he₁v v).symm
    rw [← h0] at hT
    exact (hT.comp h).congr ((hev x (by rw [hb]; exact hxx)).mono fun y hy => by
      simp only [coverRead, Function.comp_apply, LinearEquiv.symm_apply_apply,
        (extChartAt (𝓡 3) x).left_inv hy])
  · intro h
    have hT := isOrientationPreservingAt_transition (ep := e) (eq := e₁) hx hxx fun v => by
      rw [he₁v, tangentCoordChange_comp (I := 𝓡 3) ⟨⟨hx, hxx⟩, hx⟩,
        tangentCoordChange_self (I := 𝓡 3) hx]
    rw [← h0] at hT
    exact (hT.comp h).congr ((hev x₀ (by rw [hb]; exact hx)).mono fun y hy => by
      simp only [coverRead, Function.comp_apply, LinearEquiv.symm_apply_apply,
        (extChartAt (𝓡 3) x₀).left_inv hy])

/-! ### The opposite orientation -/

/-- The change of sign of one coordinate. -/
noncomputable def flipCoord (i : Fin 3) : R3 ≃L[ℝ] R3 :=
  (LinearEquiv.piCongrRight fun j =>
    if j = i then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).toContinuousLinearEquiv

/-- The value of the change of sign. -/
theorem flipCoord_apply (i : Fin 3) (y : R3) (j : Fin 3) :
    flipCoord i y j = if j = i then -y j else y j := by
  by_cases h : j = i <;> simp [flipCoord, h]

/-- The change of sign of a coordinate has determinant `-1`. -/
theorem det_flipCoord (i : Fin 3) :
    LinearMap.det ((flipCoord i).toLinearEquiv : R3 →ₗ[ℝ] R3) = -1 := by
  rw [← LinearMap.det_toMatrix']
  have : LinearMap.toMatrix' ((flipCoord i).toLinearEquiv : R3 →ₗ[ℝ] R3) =
      Matrix.diagonal fun j => if j = i then (-1 : ℝ) else 1 := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      by_cases hj : j = i <;> simp [LinearMap.toMatrix'_apply, flipCoord_apply, hj]
    · simp [LinearMap.toMatrix'_apply, flipCoord_apply, hjk]
  rw [this, Matrix.det_diagonal]
  simp [Finset.prod_ite_eq', Finset.mem_univ]

/-- The orientation of a basis rescaled by units of product `-1`. -/
theorem orientation_unitsSMul_reindex {V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (b : Basis (Fin n) ℝ V) (w : Fin n → ℝˣ) (h : n = m) (hw : ∏ i, w i = -1) :
    ((b.unitsSMul w).reindex (finCongr h)).orientation =
      -(b.reindex (finCongr h)).orientation := by
  subst h
  simp [Basis.orientation_unitsSMul, hw]

/-- A positive basis with the sign of a vector changed is positive for the opposite
orientation. -/
theorem exists_isPosBasis_neg {x : M} {e : Basis (Fin 3) ℝ E3} (he : IsPosBasis o x e)
    (i : Fin 3) : ∃ e', IsPosBasis (-o) x e' ∧ ∀ v, e'.equivFun v = flipCoord i (e.equivFun v) := by
  let w : Fin 3 → ℝˣ := fun j => if j = i then -1 else 1
  refine ⟨e.unitsSMul w, ?_, fun v => funext fun j => ?_⟩
  · have hw : ∏ j, w j = -1 := by simp [w, Finset.prod_ite_eq']
    exact (orientation_unitsSMul_reindex (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) w _ hw).trans
      (congrArg Neg.neg he)
  · rw [flipCoord_apply]
    by_cases h : j = i <;> simp [w, h, Basis.equivFun_apply, Units.smul_def]

/-- Conjugation on the disc factor of the solid torus. -/
noncomputable def conjTorus (a : ℂ × Circle) : ℂ × Circle := (conj a.1, a.2)

/-- Inversion on the circle factor of the solid torus. -/
noncomputable def invTorus (a : ℂ × Circle) : ℂ × Circle := (a.1, a.2⁻¹)

/-- Positive for the opposite orientation is positive after a reflection of the solid torus which
is a change of sign of a coordinate. -/
theorem isPositiveAt_neg_iff_of_flip {ψ : ℂ × Circle → M} {a : ℂ × Circle}
    {σ : ℂ × Circle → ℂ × Circle} (i : Fin 3) (hσσ : ∀ b, σ (σ b) = b)
    (hσ : ∀ y, σ (coverMap (σ a) (coverCoord y)) = coverMap a (coverCoord (flipCoord i y))) :
    IsPositiveAt (-o) ψ a ↔ IsPositiveAt o (ψ ∘ σ) (σ a) := by
  obtain ⟨e, he⟩ := exists_isPosBasis o (ψ a)
  obtain ⟨e', he', hv⟩ := exists_isPosBasis_neg he i
  have hx : (ψ ∘ σ) (σ a) = ψ a := congrArg ψ (hσσ a)
  rw [isPositiveAt_iff_read he', isPositiveAt_iff_read (e := e) (by rw [hx]; exact he), hx]
  have h1 : coverRead e' (ψ a) ψ a = flipCoord i ∘ coverRead e (ψ a) ψ a := funext fun y => hv _
  have h2 : coverRead e (ψ a) (ψ ∘ σ) (σ a) = coverRead e (ψ a) ψ a ∘ flipCoord i :=
      funext fun y => by
    simp [coverRead, hσ]
  rw [h1, h2, isOrientationPreservingAt_comp_linear_iff, map_zero]

/-- Positive for the opposite orientation is positive after conjugation of the disc. -/
theorem isPositiveAt_neg_iff_conj {ψ : ℂ × Circle → M} {a : ℂ × Circle} :
    IsPositiveAt (-o) ψ a ↔ IsPositiveAt o (ψ ∘ conjTorus) (conjTorus a) :=
  isPositiveAt_neg_iff_of_flip 1 (fun b => by simp [conjTorus]) fun y => by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      simp [conjTorus, coverMap, coverCoord_apply, flipCoord_apply]

/-- Positive for the opposite orientation is positive after inversion of the circle. -/
theorem isPositiveAt_neg_iff_inv {ψ : ℂ × Circle → M} {a : ℂ × Circle} :
    IsPositiveAt (-o) ψ a ↔ IsPositiveAt o (ψ ∘ invTorus) (invTorus a) :=
  isPositiveAt_neg_iff_of_flip 2 (fun b => by simp [invTorus]) fun y => by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      simp [invTorus, coverMap, coverCoord_apply, flipCoord_apply, Circle.exp_neg, mul_comm]

/-- Reversing the orientation twice gives it back. -/
theorem isPositiveAt_neg_neg {ψ : ℂ × Circle → M} {a : ℂ × Circle} :
    IsPositiveAt (-(-o)) ψ a ↔ IsPositiveAt o ψ a := by
  simp only [isPositiveAt_iff_exists, IsPosBasis]
  refine exists_congr fun e => and_congr_left fun _ => ?_
  exact iff_of_eq (congrArg (_ = ·) (neg_neg (o.toFun (ψ a))))

/-! ### Continuous injective maps -/

variable {ψ : ℂ × Circle → M} {W : Set (ℂ × Circle)}

omit [IsManifold (𝓡 3) 1 M] in
/-- A continuous map injective on an open set, read in a chart, is continuous and injective near
the origin. -/
theorem exists_read_injOn (hW : IsOpen W) (hc : ContinuousOn ψ W) (hi : InjOn ψ W)
    {a : ℂ × Circle} (ha : a ∈ W) {x₀ : M} (hx₀ : ψ a ∈ (extChartAt (𝓡 3) x₀).source)
    (e : Basis (Fin 3) ℝ E3) :
    ∃ U : Set R3, IsOpen U ∧ (0 : R3) ∈ U ∧ ContinuousOn (coverRead e x₀ ψ a) U ∧
      InjOn (coverRead e x₀ ψ a) U ∧ ∀ y ∈ U, coverMap a (coverCoord y) ∈ W := by
  set c : R3 → ℂ × Circle := fun y => coverMap a (coverCoord y) with hcdef
  have hcc : Continuous c := (continuous_coverMap a).comp coverCoord.continuous
  have hc0 : c 0 = a := by simp [c, coverMap_zero]
  have hV : IsOpen (W ∩ ψ ⁻¹' (extChartAt (𝓡 3) x₀).source) :=
    hc.isOpen_inter_preimage hW (isOpen_extChartAt_source x₀)
  refine ⟨Metric.ball 0 1 ∩ c ⁻¹' (W ∩ ψ ⁻¹' (extChartAt (𝓡 3) x₀).source),
    Metric.isOpen_ball.inter (hV.preimage hcc),
    ⟨Metric.mem_ball_self one_pos, by rw [mem_preimage, hc0]; exact ⟨ha, hx₀⟩⟩, ?_, ?_,
    fun y hy => hy.2.1⟩
  · exact e.equivFunL.continuous.comp_continuousOn ((continuousOn_extChartAt x₀).comp
      (hc.comp hcc.continuousOn fun y hy => hy.2.1) fun y hy => hy.2.2)
  · intro y hy y' hy' h
    exact injOn_coverMap_coord a hy.1 hy'.1 (hi hy.2.1 hy'.2.1
      ((extChartAt (𝓡 3) x₀).injOn hy.2.2 hy'.2.2 (e.equivFun.injective h)))

/-- Positivity is an open condition. -/
theorem eventually_isPositiveAt (hW : IsOpen W) (hc : ContinuousOn ψ W) (hi : InjOn ψ W)
    {a : ℂ × Circle} (ha : a ∈ W) (h : IsPositiveAt o ψ a) :
    ∀ᶠ b in 𝓝 a, IsPositiveAt o ψ b := by
  obtain ⟨e, he⟩ := exists_isPosBasis o (ψ a)
  obtain ⟨U, hU, h0, hcU, hiU, -⟩ :=
    exists_read_injOn hW hc hi ha (mem_extChartAt_source (ψ a)) e
  have hop := (LocalDegree.eventually_isOrientationPreservingAt' hU hcU hiU h0
    ((isPositiveAt_iff_read he).1 h))
  have hval : Tendsto (fun b => coverCoord.symm (coverInv a b)) (𝓝 a) (𝓝 0) :=
    (coverCoord.symm.continuous.tendsto' 0 0 (map_zero _)).comp (tendsto_coverInv a)
  have hψc : ContinuousAt ψ a := hc.continuousAt (hW.mem_nhds ha)
  filter_upwards [hval.eventually hop, hW.mem_nhds ha,
    hψc.tendsto.eventually (eventually_isPositiveAt_iff_read he)] with b hb hbW hread
  refine (hread ψ b rfl (hc.continuousAt (hW.mem_nhds hbW))).2 ?_
  set v := coverCoord.symm (coverInv a b) with hv
  have e1 : coverRead e (ψ a) ψ b = fun y => coverRead e (ψ a) ψ a (v + y) := funext fun y => by
    simp only [coverRead, map_add, ← coverMap_add, hv, ContinuousLinearEquiv.apply_symm_apply,
      coverMap_coverInv]
  rw [e1]
  exact isOrientationPreservingAt_comp_add_iff.2 hb

/-- Exactly one orientation makes an injective continuous map positive. -/
theorem isPositiveAt_neg_iff_not (hW : IsOpen W) (hc : ContinuousOn ψ W) (hi : InjOn ψ W)
    {a : ℂ × Circle} (ha : a ∈ W) : IsPositiveAt (-o) ψ a ↔ ¬ IsPositiveAt o ψ a := by
  obtain ⟨e, he⟩ := exists_isPosBasis o (ψ a)
  obtain ⟨e', he', hv⟩ := exists_isPosBasis_neg he 0
  obtain ⟨U, hU, h0, hcU, hiU, -⟩ :=
    exists_read_injOn hW hc hi ha (mem_extChartAt_source (ψ a)) e
  have h1 : coverRead e' (ψ a) ψ a = flipCoord 0 ∘ coverRead e (ψ a) ψ a := funext fun y => hv _
  have hdet : LinearMap.det ((flipCoord 0).toLinearEquiv : R3 →ₗ[ℝ] R3) < 0 := by
    rw [det_flipCoord]; norm_num
  rw [isPositiveAt_iff_read he', isPositiveAt_iff_read he, h1]
  refine ⟨fun h h' => LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hU hcU hiU h0 _
    hdet h' h, fun h => ?_⟩
  exact (LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg (by simp) hU hcU hiU h0 _
    hdet).resolve_left h

/-- Positivity is constant on preconnected sets. -/
theorem isPositiveAt_iff_of_isPreconnected (hW : IsOpen W) (hc : ContinuousOn ψ W)
    (hi : InjOn ψ W) {S : Set (ℂ × Circle)} (hS : IsPreconnected S) (hSW : S ⊆ W)
    {a b : ℂ × Circle} (ha : a ∈ S) (hb : b ∈ S) :
    IsPositiveAt o ψ a ↔ IsPositiveAt o ψ b := by
  have hopen : ∀ o' : Manifold.Orientation (𝓡 3) M,
      IsOpen {p | p ∈ W ∧ IsPositiveAt o' ψ p} := fun o' =>
    isOpen_iff_mem_nhds.2 fun p hp => (eventually_mem_set.2 (hW.mem_nhds hp.1)).and
      (eventually_isPositiveAt hW hc hi hp.1 hp.2)
  have key : ∀ c d, c ∈ S → d ∈ S → IsPositiveAt o ψ c → IsPositiveAt o ψ d := by
    intro c d hc' hd h
    refine (hS.subset_left_of_subset_union (hopen o) (hopen (-o)) ?_ ?_ ⟨c, hc', hSW hc', h⟩ hd).2
    · exact Set.disjoint_left.2 fun p hp hp' =>
        (isPositiveAt_neg_iff_not hW hc hi hp.1).1 hp'.2 hp.2
    · exact fun p hp => (em (IsPositiveAt o ψ p)).imp (fun h' => ⟨hSW hp, h'⟩)
        fun h' => ⟨hSW hp, (isPositiveAt_neg_iff_not hW hc hi (hSW hp)).2 h'⟩
  exact ⟨key a b ha hb, key b a hb ha⟩

/-- An open embedding of the solid torus, or its composite with conjugation of the disc, is
positive at each point. -/
theorem IsPositiveAt.or_conj (h : Topology.IsOpenEmbedding ψ) (a : ℂ × Circle) :
    IsPositiveAt o ψ a ∨ IsPositiveAt o (fun p => ψ (conj p.1, p.2)) (conj a.1, a.2) :=
  (em (IsPositiveAt o ψ a)).imp_right fun hn => isPositiveAt_neg_iff_conj.1
    ((isPositiveAt_neg_iff_not isOpen_univ h.continuous.continuousOn h.injective.injOn
      (mem_univ a)).2 hn)

/-- An open embedding of the solid torus positive at one point is positive at every point. -/
theorem IsPositiveAt.forall_of_isOpenEmbedding (h : Topology.IsOpenEmbedding ψ) {a : ℂ × Circle}
    (ha : IsPositiveAt o ψ a) (b : ℂ × Circle) : IsPositiveAt o ψ b :=
  (isPositiveAt_iff_of_isPreconnected isOpen_univ h.continuous.continuousOn h.injective.injOn
    isPreconnected_univ Subset.rfl (mem_univ a) (mem_univ b)).1 ha

/-! ### Composition with maps of the solid torus -/

variable {Z : ℂ × Circle → ℂ × Circle} {f : ℂ × ℝ → ℂ × ℝ} {a : ℂ × Circle}

omit [IsManifold (𝓡 3) 1 M] in
/-- The reading of a composite with a map of the solid torus. -/
theorem read_comp_eventuallyEq (e : Basis (Fin 3) ℝ E3) (x₀ : M)
    (hf : ∀ᶠ v in 𝓝 0, Z (coverMap a v) = coverMap (Z a) (f v)) :
    coverRead e x₀ ψ (Z a) ∘ (coverCoord.symm ∘ f ∘ coverCoord) =ᶠ[𝓝 0]
      coverRead e x₀ (ψ ∘ Z) a := by
  have : Tendsto coverCoord (𝓝 (0 : R3)) (𝓝 0) := by simpa using coverCoord.continuous.tendsto 0
  exact (this.eventually hf).mono fun y hy => by simp [coverRead, hy]

/-- A map of local degree one read in the coordinates of `ℂ × ℝ` or of three real numbers. -/
theorem isOrientationPreservingAt_coord_iff :
    IsOrientationPreservingAt (coverCoord.symm ∘ f ∘ coverCoord) 0 ↔
      IsOrientationPreservingAt f 0 := by
  rw [← isOrientationPreservingAt_conj_iff coverCoord, map_zero]
  have : (coverCoord ∘ (coverCoord.symm ∘ f ∘ coverCoord) ∘ coverCoord.symm : ℂ × ℝ → ℂ × ℝ) = f :=
    funext fun v => by simp
  rw [this]

/-- Positive after a map of local degree one. -/
theorem IsPositiveAt.comp_cover (h : IsPositiveAt o ψ (Z a)) (hf0 : f 0 = 0)
    (hf : ∀ᶠ v in 𝓝 0, Z (coverMap a v) = coverMap (Z a) (f v))
    (hfo : IsOrientationPreservingAt f 0) : IsPositiveAt o (ψ ∘ Z) a := by
  obtain ⟨e, he⟩ := exists_isPosBasis o (ψ (Z a))
  rw [isPositiveAt_iff_read (ψ := ψ ∘ Z) (a := a) (e := e) he]
  have h1 : IsOrientationPreservingAt (coverRead e (ψ (Z a)) ψ (Z a))
      ((coverCoord.symm ∘ f ∘ coverCoord) 0) := by simpa [hf0] using (isPositiveAt_iff_read he).1 h
  exact (h1.comp (isOrientationPreservingAt_coord_iff.2 hfo)).congr
    (read_comp_eventuallyEq e _ hf)

/-- If both are positive, the map of the solid torus has local degree one. -/
theorem IsPositiveAt.of_comp_cover (h : IsPositiveAt o ψ (Z a))
    (h' : IsPositiveAt o (ψ ∘ Z) a) (hW : IsOpen W) (hc : ContinuousOn ψ W) (hi : InjOn ψ W)
    (ha : Z a ∈ W) (hf0 : f 0 = 0) (hfc : ContinuousAt f 0)
    (hf : ∀ᶠ v in 𝓝 0, Z (coverMap a v) = coverMap (Z a) (f v)) :
    IsOrientationPreservingAt f 0 := by
  obtain ⟨e, he⟩ := exists_isPosBasis o (ψ (Z a))
  obtain ⟨U, hU, h0, hcU, hiU, -⟩ :=
    exists_read_injOn hW hc hi ha (mem_extChartAt_source (ψ (Z a))) e
  refine isOrientationPreservingAt_coord_iff.1 ?_
  have e0 : (coverCoord.symm ∘ f ∘ coverCoord) 0 = 0 := by simp [hf0]
  have hcont : ContinuousAt (coverCoord.symm ∘ f ∘ coverCoord) 0 :=
    coverCoord.symm.continuous.continuousAt.comp
      (ContinuousAt.comp (by simpa using hfc) coverCoord.continuous.continuousAt)
  refine (((isPositiveAt_iff_read (ψ := ψ ∘ Z) (a := a) (e := e) he).1 h').congr
    (read_comp_eventuallyEq e _ hf).symm).of_comp_left ?_ hU hcU hiU (by rw [e0]; exact h0) hcont
  rw [e0]
  exact (isPositiveAt_iff_read he).1 h

/-! ### Homeomorphisms -/

/-- Changing both signs keeps the equation between an orientation and the image of another. -/
theorem reindex_map_neg_iff {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {k m : ℕ} (A : V ≃ₗ[ℝ] V') (τ : Fin k ≃ Fin m)
    (u : _root_.Orientation ℝ V (Fin k)) (v : _root_.Orientation ℝ V' (Fin m)) :
    _root_.Orientation.reindex ℝ V' τ (_root_.Orientation.map (Fin k) A (-u)) = -v ↔
      _root_.Orientation.reindex ℝ V' τ (_root_.Orientation.map (Fin k) A u) = v := by
  rw [_root_.Orientation.map_neg, _root_.Orientation.reindex_neg]
  exact @neg_inj (_root_.Orientation ℝ V' (Fin m)) _ _ _

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] {o' : Manifold.Orientation (𝓡 3) M'} {h : M ≃ₜ M'}

/-- A homeomorphism read in charts and bases. -/
noncomputable def homeoRead (e e' : Basis (Fin 3) ℝ E3) (h : M ≃ₜ M') (x : M) (y : R3) : R3 :=
  e'.equivFun (extChartAt (𝓡 3) (h x) (h ((extChartAt (𝓡 3) x).symm (e.equivFun.symm y))))

/-- A linear equivalence carrying orientations carries positive bases to positive bases. -/
theorem IsPosBasis.map {x : M} {x' : M'} {e : Basis (Fin 3) ℝ E3} (he : IsPosBasis o x e)
    (A : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) x')
    (hA : _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) x') (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E3)) A (o.toFun x)) = o'.toFun x') :
    IsPosBasis o' x' ((e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)).map A) := by
  exact ((orientation_map_reindex (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) A _ _ _).trans
    (congrArg (fun u => _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) x')
      (finCongr A.finrank_eq) (_root_.Orientation.map (Fin (finrank ℝ E3)) A u)) he)).trans hA

/-- An orientation-preserving homeomorphism has local degree one in charts. -/
theorem isOrientationPreservingAt_homeoRead (hh : o.HomeomorphPreserves o' h) (x : M)
    {e e' : Basis (Fin 3) ℝ E3} (he : IsPosBasis o x e) (he' : IsPosBasis o' (h x) e') :
    IsOrientationPreservingAt (homeoRead e e' h x) (e.equivFun (extChartAt (𝓡 3) x x)) := by
  obtain ⟨A, U, G, hA, hU, hG, hv⟩ :=
    Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.1 hh x
      BoundarylessManifold.isInteriorPoint
  let e₁ : Basis (Fin 3) ℝ E3 := (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)).map A
  have he₁A : ∀ v : E3, e₁.equivFun (A v) = e.equivFun v := fun v =>
    congrArg e.equivFun (A.symm_apply_apply v)
  set p := extChartAt (𝓡 3) x x
  set q := extChartAt (𝓡 3) (h x) (h x)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (e.equivFunL.symm.continuous.continuousAt.preimage_mem_nhds
      (x := e.equivFun p) (by
        rw [show e.equivFunL.symm (e.equivFun p) = p from e.equivFun.symm_apply_apply p]
        exact hU))
  have hH : ContinuousOn (fun z : ℝ × R3 => e₁.equivFun (G (e.equivFun.symm z.2, z.1) - q))
      (Icc (0 : ℝ) 1 ×ˢ Metric.ball (e.equivFun p) δ) :=
    e₁.equivFunL.continuous.comp_continuousOn ((hG.comp (Continuous.continuousOn
      ((e.equivFunL.symm.continuous.comp continuous_snd).prodMk continuous_fst))
      fun z hz => ⟨hball hz.2, hz.1⟩).sub continuousOn_const)
  have hG0 : ∀ y ∈ Metric.ball (e.equivFun p) δ,
      homeoRead e e₁ h x y = e₁.equivFun (G (e.equivFun.symm y, 0)) := fun y hy => by
    rw [show G (e.equivFun.symm y, 0) = _ from (hv _ (hball hy)).1]; rfl
  have hread : homeoRead e e₁ h x (e.equivFun p) = e₁.equivFun q := by
    simp [homeoRead, p, q]
  have hc : ContinuousAt (homeoRead e e₁ h x) (e.equivFun p) := by
    have h1 : ContinuousOn (fun y : R3 => e₁.equivFun (G (e.equivFun.symm y, 0) - q) +
        e₁.equivFun q) (Metric.ball (e.equivFun p) δ) :=
      (hH.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        fun y hy => ⟨left_mem_Icc.2 zero_le_one, hy⟩).add continuousOn_const
    refine (h1.continuousAt (Metric.ball_mem_nhds _ hδ)).congr ?_
    filter_upwards [Metric.ball_mem_nhds _ hδ] with y hy
    rw [hG0 y hy, ← map_add, sub_add_cancel]
  have hop : IsOrientationPreservingAt (homeoRead e e₁ h x) (e.equivFun p) := by
    refine isOrientationPreservingAt_of_homotopy hc hδ
      (fun t y => e₁.equivFun (G (e.equivFun.symm y, t) - q))
      (hH.mono (prod_mono Subset.rfl sdiff_subset)) (fun y hy => ?_) (fun y hy => ?_)
      (fun t ht y hy h0 => hy.2 ?_)
    · rw [hG0 y hy.1, hread, map_sub]
    · have : G (e.equivFun.symm y, 1) - q = A (e.equivFun.symm y - p) :=
        (hv _ (hball hy.1)).2.1
      rw [this]
      refine (he₁A _).trans ?_
      rw [map_sub, LinearEquiv.apply_symm_apply]
    · have h1 := ((hv _ (hball hy.1)).2.2 t ht).1
        (sub_eq_zero.1 (e₁.equivFun.map_eq_zero_iff.1 h0))
      exact mem_singleton_iff.2
        ((e.equivFun.apply_symm_apply y).symm.trans (congrArg e.equivFun h1))
  exact ((isOrientationPreservingAt_linear_comp_iff _ ((he.map A hA).det_pos he')).2 hop).congr
    (Eventually.of_forall fun _ => congrArg e'.equivFun (e₁.equivFun.symm_apply_apply _))

/-- An orientation-preserving homeomorphism carries positive to positive. -/
theorem IsPositiveAt.comp_homeomorph (hp : IsPositiveAt o ψ a)
    (hh : o.HomeomorphPreserves o' h) (hψ : ContinuousAt ψ a) :
    IsPositiveAt o' (h ∘ ψ) a := by
  obtain ⟨e, he⟩ := exists_isPosBasis o (ψ a)
  obtain ⟨e', he'⟩ := exists_isPosBasis o' (h (ψ a))
  rw [isPositiveAt_iff_read (e := e') he']
  have h1 : IsOrientationPreservingAt (homeoRead e e' h (ψ a)) (coverRead e (ψ a) ψ a 0) := by
    simpa [coverRead, coverMap_zero] using isOrientationPreservingAt_homeoRead hh (ψ a) he he'
  refine (h1.comp ((isPositiveAt_iff_read he).1 hp)).congr ?_
  have ht := tendsto_coverMap_coord a
  exact ((hψ.tendsto.comp ht).eventually ((isOpen_extChartAt_source (I := 𝓡 3) (ψ a)).mem_nhds
    (mem_extChartAt_source _))).mono fun y
      (hy : ψ (coverMap a (coverCoord y)) ∈ (extChartAt (𝓡 3) (ψ a)).source) => by
      simp only [coverRead, homeoRead, Function.comp_apply, LinearEquiv.symm_apply_apply,
        (extChartAt (𝓡 3) (ψ a)).left_inv hy]

/-- A homeomorphism preserves orientation if around every point some positive injective
parametrisation goes to a positive one. -/
theorem homeomorphPreserves_of_isPositiveAt
    (H : ∀ x : M, ∃ (ψ : ℂ × Circle → M) (W : Set (ℂ × Circle)) (a : ℂ × Circle), IsOpen W ∧
      a ∈ W ∧ ContinuousOn ψ W ∧ InjOn ψ W ∧ ψ a = x ∧ IsPositiveAt o ψ a ∧
        IsPositiveAt o' (h ∘ ψ) a) :
    o.HomeomorphPreserves o' h := by
  refine Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.2 fun x _ => ?_
  obtain ⟨ψ, W, a, hW, ha, hc, hi, rfl, hp, hp'⟩ := H x
  obtain ⟨e, he⟩ := exists_isPosBasis o (ψ a)
  obtain ⟨e', he'⟩ := exists_isPosBasis o' (h (ψ a))
  obtain ⟨U, hU, h0, hcU, hiU, -⟩ :=
    exists_read_injOn hW hc hi ha (mem_extChartAt_source (ψ a)) e
  set p := extChartAt (𝓡 3) (ψ a) (ψ a) with hpdef
  set q := extChartAt (𝓡 3) (h (ψ a)) (h (ψ a)) with hqdef
  have ht := tendsto_coverMap_coord a
  have hcomp : (homeoRead e e' h (ψ a) ∘ coverRead e (ψ a) ψ a) =ᶠ[𝓝 0]
      coverRead e' (h (ψ a)) (h ∘ ψ) a :=
    (((hc.continuousAt (hW.mem_nhds ha)).tendsto.comp ht).eventually
      ((isOpen_extChartAt_source (I := 𝓡 3) (ψ a)).mem_nhds (mem_extChartAt_source _))).mono fun y
        (hy : ψ (coverMap a (coverCoord y)) ∈ (extChartAt (𝓡 3) (ψ a)).source) => by
        simp only [coverRead, homeoRead, Function.comp_apply, LinearEquiv.symm_apply_apply,
        (extChartAt (𝓡 3) (ψ a)).left_inv hy]
  have hK : IsOrientationPreservingAt (homeoRead e e' h (ψ a)) (e.equivFun p) := by
    have := (((isPositiveAt_iff_read (e := e') he').1 hp').congr hcomp.symm).of_comp_right
      ((isPositiveAt_iff_read he).1 hp) hU hcU hiU h0
    simpa [coverRead, coverMap_zero, p] using this
  set K := homeoRead e e' h (ψ a) with hKdef
  have hKp : K (e.equivFun p) = e'.equivFun q := by simp [K, homeoRead, p, q]
  -- the deformation of the chart reading, extended over the point itself
  obtain ⟨hKc, ε, hε, φ, χ, hφ, hχ, hhom⟩ := hK
  obtain ⟨F, hFc, hF0, hF1, hFne, -⟩ :=
    NonvanishingHomotopy.exists_continuousOn_of_homotopic hhom
  have hKev : ∀ y ∈ Metric.ball (e.equivFun p) ε, ContinuousAt K y := by
    intro y hy
    by_cases hyp : y = e.equivFun p
    · exact hyp ▸ hKc
    have hS : IsOpen (Metric.ball (e.equivFun p) ε \ {e.equivFun p}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have h1 : ContinuousOn (fun z => K z - K (e.equivFun p))
        (Metric.ball (e.equivFun p) ε \ {e.equivFun p}) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp φ.continuous).congr fun z => hφ z
    exact ((h1.continuousAt (hS.mem_nhds ⟨hy, hyp⟩)).add
      (continuousAt_const (y := K (e.equivFun p)))).congr
        (Eventually.of_forall fun z => by simp)
  let r : ℝ × R3 → ℝ := fun z =>
    (1 - z.1) * ‖K z.2 - K (e.equivFun p)‖ + z.1 * ‖z.2 - e.equivFun p‖
  let D : ℝ × R3 → R3 := fun z =>
    if z.2 = e.equivFun p then 0 else (r z / ‖F z‖) • F z
  have hball : ∀ y ∈ Metric.ball (e.equivFun p) ε \ {e.equivFun p},
      ‖K y - K (e.equivFun p)‖ ≠ 0 := fun y hy => by
    rw [norm_ne_zero_iff, ← hφ ⟨y, hy⟩]; exact (φ ⟨y, hy⟩).2
  have hrc : ContinuousOn r (Icc (0 : ℝ) 1 ×ˢ Metric.ball (e.equivFun p) ε) := by
    have hK2 : ContinuousOn (fun z : ℝ × R3 => K z.2)
        (Icc (0 : ℝ) 1 ×ˢ Metric.ball (e.equivFun p) ε) := fun z hz =>
      ((hKev z.2 hz.2).comp continuousAt_snd).continuousWithinAt
    exact ((continuousOn_const.sub continuousOn_fst).mul (hK2.sub continuousOn_const).norm).add
      (continuousOn_fst.mul (continuousOn_snd.sub continuousOn_const).norm)
  have hDn : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Metric.ball (e.equivFun p) ε, ‖D z‖ ≤ r z := by
    intro z hz
    have hr : 0 ≤ r z := add_nonneg (mul_nonneg (sub_nonneg.2 hz.1.2) (norm_nonneg _))
      (mul_nonneg hz.1.1 (norm_nonneg _))
    by_cases hzp : z.2 = e.equivFun p
    · simpa [D, hzp] using hr
    · have hne : ‖F z‖ ≠ 0 := norm_ne_zero_iff.2 (hFne z.1 z.2 ⟨hz.2, hzp⟩)
      simp [D, hzp, norm_smul, abs_of_nonneg hr, hne]
  have hDc : ContinuousOn D (Icc (0 : ℝ) 1 ×ˢ Metric.ball (e.equivFun p) ε) := by
    intro z hz
    by_cases hzp : z.2 = e.equivFun p
    · have hD0 : D z = 0 := by simp [D, hzp]
      rw [ContinuousWithinAt, hD0]
      have hr0 : r z = 0 := by simp [r, hzp]
      exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall hDn)
        (by simpa [hr0] using (hrc z hz).tendsto)
    · have hS : Icc (0 : ℝ) 1 ×ˢ (Metric.ball (e.equivFun p) ε \ {e.equivFun p}) ∈
          𝓝[Icc (0 : ℝ) 1 ×ˢ Metric.ball (e.equivFun p) ε] z :=
        mem_nhdsWithin.2 ⟨univ ×ˢ {e.equivFun p}ᶜ,
          isOpen_univ.prod isClosed_singleton.isOpen_compl, ⟨mem_univ _, hzp⟩,
          fun w hw => ⟨hw.2.1, hw.2.2, hw.1.2⟩⟩
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hS
      have h1 : ContinuousOn (fun w => (r w / ‖F w‖) • F w)
          (Icc (0 : ℝ) 1 ×ˢ (Metric.ball (e.equivFun p) ε \ {e.equivFun p})) := by
        have hF' := hFc.mono (prod_mono (subset_univ (Icc (0 : ℝ) 1))
          (Subset.rfl (s := Metric.ball (e.equivFun p) ε \ {e.equivFun p})))
        exact ((hrc.mono (prod_mono Subset.rfl sdiff_subset)).div hF'.norm fun w hw =>
          norm_ne_zero_iff.2 (hFne w.1 w.2 hw.2)).smul hF'
      refine (h1 z ⟨hz.1, hz.2, hzp⟩).congr (fun w hw => ?_) ?_
      · have : w.2 ≠ e.equivFun p := hw.2.2
        simp [D, this]
      · simp [D, hzp]
  let A₀ : E3 ≃ₗ[ℝ] E3 := e.equiv e' (Equiv.refl _)
  let A : TangentSpace (𝓡 3) (ψ a) ≃ₗ[ℝ] TangentSpace (𝓡 3) (h (ψ a)) := A₀
  have hA₀ : ∀ v, A₀ v = e'.equivFun.symm (e.equivFun v) := fun v => by
    refine LinearMap.congr_fun (f := (A₀ : E3 →ₗ[ℝ] E3))
      (g := ((e.equivFun.trans e'.equivFun.symm : E3 ≃ₗ[ℝ] E3) : E3 →ₗ[ℝ] E3))
      (e.ext fun i => ?_) v
    simp [A₀, Basis.equivFun_symm_apply, Basis.equivFun_self]
  refine ⟨A, (fun v => e.equivFun v) ⁻¹' Metric.ball (e.equivFun p) ε,
    fun z => q + e'.equivFun.symm (D (z.2, e.equivFun z.1)), ?_, ?_, ?_, fun v hv => ?_⟩
  · have hmap : (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (ψ a))).map A =
        (e' : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (h (ψ a)))) :=
      Basis.eq_of_apply_eq fun i => e.equiv_apply i e' (Equiv.refl _)
    refine Eq.trans ?_ he'
    rw [← hmap]
    refine Eq.trans ?_ (orientation_map_reindex
      (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (ψ a))) A _
        finrank_euclideanSpace_fin.symm A.finrank_eq).symm
    exact congrArg (fun u => _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) (h (ψ a)))
      (finCongr A.finrank_eq) (_root_.Orientation.map (Fin (finrank ℝ E3)) A u)) he.symm
  · exact e.equivFunL.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  · exact continuousOn_const.add (e'.equivFunL.symm.continuous.comp_continuousOn
      (hDc.comp (Continuous.continuousOn
        (continuous_snd.prodMk (e.equivFunL.continuous.comp continuous_fst)))
        fun z hz => ⟨hz.2, hz.1⟩))
  · have hinj : e.equivFun v = e.equivFun p ↔ v = p := e.equivFun.injective.eq_iff
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · by_cases hvp : v = p
      · simp [D, hvp, q, p]
      · have hy : e.equivFun v ∈ Metric.ball (e.equivFun p) ε \ {e.equivFun p} :=
          ⟨hv, fun hh => hvp (hinj.1 hh)⟩
        have hF : F (0, e.equivFun v) = K (e.equivFun v) - K (e.equivFun p) :=
          (hF0 ⟨_, hy⟩).trans (hφ _)
        simp only [D, r, hinj, hvp, if_false, hF, sub_zero, one_mul, zero_mul, add_zero,
          div_self (hball _ hy), one_smul]
        rw [hKp]
        simp [K, homeoRead]
    · show q + _ - q = A₀ (v - p)
      rw [hA₀, add_sub_cancel_left]
      congr 1
      by_cases hvp : v = p
      · simp [D, hvp]
      · have hy : e.equivFun v ∈ Metric.ball (e.equivFun p) ε \ {e.equivFun p} :=
          ⟨hv, fun hh => hvp (hinj.1 hh)⟩
        have hF : F (1, e.equivFun v) = e.equivFun v - e.equivFun p :=
          (hF1 ⟨_, hy⟩).trans (hχ _)
        have hne : ‖e.equivFun v - e.equivFun p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy.2)
        simp only [D, r, hinj, hvp, if_false, hF, sub_self, zero_mul, one_mul, zero_add,
          div_self hne, one_smul, map_sub]
    · show q + _ = q ↔ v = p
      rw [add_eq_left, LinearEquiv.map_eq_zero_iff]
      by_cases hvp : v = p
      · simp [D, hvp]
      · have hy : e.equivFun v ∈ Metric.ball (e.equivFun p) ε \ {e.equivFun p} :=
          ⟨hv, fun hh => hvp (hinj.1 hh)⟩
        have hr : 0 < r (t, e.equivFun v) := by
          have h1 : 0 < ‖K (e.equivFun v) - K (e.equivFun p)‖ :=
            lt_of_le_of_ne (norm_nonneg _) (hball _ hy).symm
          have h2 : 0 < ‖e.equivFun v - e.equivFun p‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.2)
          rcases eq_or_lt_of_le ht.1 with h3 | h3
          · simpa [r, ← h3] using norm_ne_zero_iff.1 h1.ne'
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) h1.le)
              (mul_pos h3 h2)
        have hne : F (t, e.equivFun v) ≠ 0 := hFne t _ hy
        simp [D, hinj, hvp, hr.ne', hne]

/-- Reversing both orientations does not change whether a homeomorphism preserves orientation. -/
theorem homeomorphPreserves_neg_iff :
    (-o).HomeomorphPreserves (-o') h ↔ o.HomeomorphPreserves o' h := by
  refine forall₂_congr fun x _ => exists₃_congr fun A U G => and_congr_left fun _ => ?_
  exact reindex_map_neg_iff A _ (o.toFun x) (o'.toFun (h x))

end Manifold3
