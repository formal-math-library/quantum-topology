/-
The topology of the family of a hyperbolic crossing.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.SkeinCount.CurveFamily
import Canon.Lemmas.SkeinCount.Hyperbolic.Family
import Canon.Lemmas.SkeinCount.SmoothFamily

/-!
# The topology of the family of a hyperbolic crossing

Near the pair of discs with a node the single discs are close to it off the node: turned over, the
disc `z ↦ (z, fold r z, 0)` is close to the second disc of the pair.

## Main result

* `SkeinsOnBranes.Hyperbolic.hasCurveTopology_curve`: the statement.
-/

noncomputable section

open Set Filter Topology
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

namespace SkeinsOnBranes

section TangentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The derivatives of the maps `x ↦ Φ (t, f x)` of a surface depend continuously on `t`. -/
theorem continuousOn_tangentMap_comp {O : Set (ℝ × ℂ)} (hO : IsOpen O) {Φ : ℝ × ℂ → E}
    (hΦ : ContDiffOn ℝ ∞ Φ O) {f : S → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) :
    ContinuousOn (fun p : ℝ × TangentBundle (𝓡∂ 2) S =>
      tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (fun x => Φ (p.1, f x)) p.2) {p | (p.1, f p.2.proj) ∈ O} := by
  have h0 := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous.comp
    (hf.continuous_tangentMap (by simp))).comp
      (continuous_snd (X := ℝ) (Y := TangentBundle (𝓡∂ 2) S))
  have h1 := (continuous_fst (X := ℝ) (Y := TangentBundle (𝓡∂ 2) S)).prodMk
    (continuous_fst.comp h0)
  refine (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).isInducing.continuousOn_iff.2
    (((hΦ.continuousOn.comp h1.continuousOn fun p hp => hp).prodMk
      (((hΦ.continuousOn_fderiv_of_isOpen hO (by simp)).comp h1.continuousOn
        fun p hp => hp).clm_apply
          ((continuous_const (y := (0 : ℝ))).prodMk (continuous_snd.comp h0)).continuousOn)).congr
            fun q hq => Prod.ext rfl ?_)
  have h2 := ((hΦ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp
    (f q.2.proj) (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 (f q.2.proj))
  have h3 := h2.hasMFDerivAt.comp q.2.proj ((hf.mdifferentiable (by simp)) q.2.proj).hasMFDerivAt
  exact DFunLike.congr_fun h3.mfderiv q.2.2

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem tangentMap_congr {f g : S → E} {v : TangentBundle (𝓡∂ 2) S} (h : f =ᶠ[𝓝 v.proj] g) :
    tangentMap (𝓡∂ 2) 𝓘(ℝ, E) f v = tangentMap (𝓡∂ 2) 𝓘(ℝ, E) g v :=
  congrArg₂ (fun a b : E => (⟨a, b⟩ : TangentBundle 𝓘(ℝ, E) E)) h.self_of_nhds
    (DFunLike.congr_fun h.mfderiv_eq v.2)

end TangentMap

section Limit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The curve `v` is close to `u` off the set `U`: after a reparametrisation its derivatives at the
vectors in `K i` are in `O i`, and the rest of it is in `U`. -/
def NodalMap.IsClose (u v : NodalMap E X) (U : Set X) {k : ℕ}
    (K : Fin k → Set (TangentBundle (𝓡∂ 2) u.carrier))
    (O : Fin k → Set (TangentBundle 𝓘(ℝ, E) X)) : Prop :=
  ∃ (V : Set u.carrier) (ψ : u.carrier → v.carrier),
    IsOpen V ∧ u.toFun ⁻¹' Uᶜ ⊆ V ∧ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ V ∧ InjOn ψ V ∧
    (∀ p ∈ V, u.orientation.PreservesAt v.orientation ψ p ∧
      (p ∈ (𝓡∂ 2).boundary u.carrier ↔ ψ p ∈ (𝓡∂ 2).boundary v.carrier)) ∧
    (∀ i, ∀ w ∈ K i, w.proj ∈ V → tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (v.toFun ∘ ψ) w ∈ O i) ∧
    v.toFun '' (ψ '' V)ᶜ ⊆ U

/-- Along the filter `l` the curves are close to `u` off its nodes. -/
def IsLimitCurve {Ω : Type*} (l : Filter Ω) (curve : Ω → NodalMap E X) (u : NodalMap E X) : Prop :=
  ∀ U : Set X, IsOpen U → (∀ p q, s(p, q) ∈ u.nodes → u.toFun p ∈ U) →
    ∀ (k : ℕ) (K : Fin k → Set (TangentBundle (𝓡∂ 2) u.carrier))
      (O : Fin k → Set (TangentBundle 𝓘(ℝ, E) X)),
      (∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧ tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u.toFun '' K i ⊆ O i) →
      ∀ᶠ c in l, u.IsClose (curve c) U K O

theorem hasCurveTopology_iff {Ω : Type*} [TopologicalSpace Ω] {curve : Ω → NodalMap E X} :
    HasCurveTopology curve ↔ IsLocallyConstant (fun c => (curve c).smoothedEuler) ∧
      ∀ c, IsLimitCurve (𝓝 c) curve (curve c) :=
  Iff.rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A curve is close to itself. -/
theorem NodalMap.isClose_self (u : NodalMap E X) (U : Set X) {k : ℕ}
    {K : Fin k → Set (TangentBundle (𝓡∂ 2) u.carrier)} {O : Fin k → Set (TangentBundle 𝓘(ℝ, E) X)}
    (hK : ∀ i, tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u.toFun '' K i ⊆ O i) : u.IsClose u U K O :=
  ⟨univ, id, isOpen_univ, subset_univ _, contMDiffOn_id, injOn_id _,
    fun p _ => ⟨preservesAt_id u.orientation p, .rfl⟩, fun i w hw _ => hK i ⟨w, hw, rfl⟩, by simp⟩

/-- The maps of two families of curves have the curve topology if those of each have it. -/
theorem HasCurveTopology.sumElim {Q₁ Q₂ : Type*} [TopologicalSpace Q₁] [TopologicalSpace Q₂]
    {c₁ : Q₁ → NodalMap E X} {c₂ : Q₂ → NodalMap E X} (h₁ : HasCurveTopology c₁)
    (h₂ : HasCurveTopology c₂) : HasCurveTopology (Sum.elim c₁ c₂) := by
  refine hasCurveTopology_iff.2 ⟨(IsLocallyConstant.iff_eventually_eq _).2 ?_, ?_⟩
  · rintro (q | q)
    · rw [nhds_inl]
      exact eventually_map.2 ((IsLocallyConstant.iff_eventually_eq _).1 h₁.1 q)
    · rw [nhds_inr]
      exact eventually_map.2 ((IsLocallyConstant.iff_eventually_eq _).1 h₂.1 q)
  · rintro (q | q)
    · rw [nhds_inl]
      exact h₁.2 q
    · rw [nhds_inr]
      exact h₂.2 q

/-- A family on `[0, ∞)` has the curve topology if it has it without the first curve, and if the
first curve is the limit of the others. -/
theorem HasCurveTopology.of_Ioi {c : Ici (0 : ℝ) → NodalMap E X} {n : ℤ}
    (hn : ∀ g, (c g).smoothedEuler = n)
    (h₀ : IsLimitCurve (𝓝 ⟨0, self_mem_Ici⟩) c (c ⟨0, self_mem_Ici⟩))
    (h₁ : HasCurveTopology fun g : Ioi (0 : ℝ) => c (inclusion Ioi_subset_Ici_self g)) :
    HasCurveTopology c := by
  refine hasCurveTopology_iff.2 ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    .of_forall fun g' => (hn g').trans (hn g).symm, fun g => ?_⟩
  rcases (mem_Ici.1 g.2).eq_or_lt with hg | hg
  · obtain rfl : g = ⟨0, self_mem_Ici⟩ := Subtype.ext hg.symm
    exact h₀
  · let j : Ioi (0 : ℝ) → Ici (0 : ℝ) := inclusion Ioi_subset_Ici_self
    have hj : IsOpenEmbedding j := by
      refine ⟨IsEmbedding.inclusion _, ?_⟩
      rw [range_inclusion]
      exact isOpen_Ioi.preimage continuous_subtype_val
    have h := (hasCurveTopology_iff.1 h₁).2 ⟨g, hg⟩
    rw [← show j ⟨g, hg⟩ = g from rfl, ← hj.map_nhds_eq]
    exact h

end Limit

namespace Hyperbolic

open Torus

/-- The parameters and numbers for which the second coordinate of the smoothing is defined. -/
def foldDomain : Set (ℝ × ℂ) :=
  {p | ((4 - p.1 ^ 2) * p.2 + Complex.I * (4 + p.1 ^ 2) : ℂ) ≠ 0}

theorem isOpen_foldDomain : IsOpen foldDomain :=
  isOpen_ne_fun (by fun_prop) continuous_const

theorem contDiffOn_fold : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => fold p.1 p.2) foldDomain := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((p.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 := contDiff_snd
  intro p hp
  simp only [fold, div_eq_mul_inv]
  exact ((((contDiff_const.mul (contDiff_const.add (h1.pow 2))).mul h2).sub
    (contDiff_const.sub (h1.pow 2))).contDiffAt.mul (((((contDiff_const.sub (h1.pow 2)).mul h2).add
      (contDiff_const.mul (contDiff_const.add (h1.pow 2)))).contDiffAt).inv hp)).contDiffWithinAt

/-- The disc turned over, so that the node goes to the far point. -/
def turn (r : ℝ) (z : ℂ) : ℂ :=
  -fold r z

theorem fold_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    fold r z * ((4 - r ^ 2) * z + Complex.I * (4 + r ^ 2)) =
      Complex.I * (4 + r ^ 2) * z - (4 - r ^ 2) :=
  div_mul_cancel₀ _ (denom_ne_zero hr hz)

theorem norm_turn_le {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖turn r z‖ ≤ 1 :=
  (norm_neg _).trans_le (norm_fold hr hz).2

theorem fold_turn {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ 1) : fold r (turn r z) = -z := by
  have h := fold_mul hr hz
  rw [fold, div_eq_iff (denom_ne_zero hr (norm_turn_le hr hz)), turn]
  linear_combination -h

theorem turn_turn {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ 1) : turn r (turn r z) = z :=
  (congrArg Neg.neg (fold_turn hr hz)).trans (neg_neg z)

/-- Off the node the disc is turned to a small neighbourhood of the far point. -/
theorem norm_turn_add_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖turn r z + Complex.I‖ * ‖z + Complex.I‖ ≤ r ^ 2 := by
  have h := fold_mul hr hz
  have key : 4 * ((turn r z + Complex.I) * (z + Complex.I)) =
      r ^ 2 * ((turn r z - Complex.I) * (z - Complex.I)) := by
    rw [turn]
    linear_combination -h + (4 - r ^ 2) * Complex.I_sq
  have hn := congrArg norm key
  rw [norm_mul, norm_mul, norm_mul, norm_mul, ← Complex.ofReal_pow, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg r)] at hn
  have h1 : ‖turn r z - Complex.I‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [Complex.norm_I]
    linarith [norm_turn_le hr hz])
  have h2 : ‖z - Complex.I‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [Complex.norm_I]
    linarith)
  have h3 : ‖turn r z - Complex.I‖ * ‖z - Complex.I‖ ≤ 2 * 2 :=
    mul_le_mul h1 h2 (norm_nonneg _) two_pos.le
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4] at hn
  nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_left h3 (sq_nonneg r)]

/-- A holomorphic map of the disc preserves its orientation. -/
theorem _root_.SkeinsOnBranes.Disc.preservesAt_of_val {φ : Surface → Surface} {p : Surface}
    (hφ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p) {G : ℂ → ℂ} {c : ℂ} (hG : HasDerivAt G c (val p))
    (hc : c ≠ 0) (h : ∀ q, val (φ q) = G (val q)) :
    Disc.orientation.PreservesAt Disc.orientation φ p := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) φ p
  have hv (q : Surface) := ((Disc.contMDiff_val.mdifferentiable (by simp)) q).hasMFDerivAt
  have h1 (v : EuclideanSpace ℝ (Fin 2)) : Disc.scale (Disc.index (φ p)) (val (φ p)) *
      Disc.planeEquiv (D v) = Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v * c := by
    have e := ((hv (φ p)).comp p hφ.hasMFDerivAt).mfderiv
    rw [show val ∘ φ = G ∘ val from funext h,
      ((hG.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p (hv p)).mfderiv] at e
    rw [← Disc.mfderiv_val, ← Disc.mfderiv_val]
    exact (DFunLike.congr_fun e v).symm
  have hs := Disc.scale_ne_zero
  let k : ℂ := c * Disc.scale (Disc.index p) (val p) / Disc.scale (Disc.index (φ p)) (val (φ p))
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero hc (hs p)) (hs (φ p))
  have h2 (v : EuclideanSpace ℝ (Fin 2)) : Disc.planeEquiv (D v) = k * Disc.planeEquiv v := by
    refine mul_left_cancel₀ (hs (φ p)) ((h1 v).trans ?_)
    simp only [k]
    field_simp [hs (φ p)]
  have hdet : 0 < LinearMap.det D.toLinearMap := by
    rw [← LinearMap.det_conj D.toLinearMap Disc.planeEquiv.toLinearEquiv]
    have h3 : (Disc.planeEquiv.toLinearEquiv.toLinearMap ∘ₗ D.toLinearMap ∘ₗ
        Disc.planeEquiv.toLinearEquiv.symm.toLinearMap : ℂ →ₗ[ℝ] ℂ) =
          ((k • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :=
      LinearMap.ext fun z => (h2 _).trans (congrArg (k * ·) (Disc.planeEquiv.apply_symm_apply z))
    rw [h3, Disc.det_mul_complex]
    exact Complex.normSq_pos.2 (by simpa using hk)
  let A := LinearMap.equivOfDetNeZero D.toLinearMap hdet.ne'
  refine ⟨A, fun _ => rfl, ?_⟩
  exact (Manifold.Orientation.reindex_finCongr_self A.finrank_eq _).trans
    ((_root_.Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).2 hdet)

theorem contDiffAt_turn {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (turn r) (16 * r ^ 2 / ((4 - r ^ 2) * z + Complex.I * (4 + r ^ 2)) ^ 2) z := by
  have h := denom_ne_zero hr hz
  refine ((((((hasDerivAt_id z).const_mul (Complex.I * (4 + r ^ 2))).sub_const _).div
    (((hasDerivAt_id z).const_mul _).add_const _) h)).neg).congr_deriv ?_
  rw [← neg_div]
  congr 1
  simp only [id]
  linear_combination -(4 + (r : ℂ) ^ 2) ^ 2 * Complex.I_sq

/-- The turned disc as a map of the surface. -/
def turnMap (r : ℝ) (p : Surface) : Surface :=
  point (turn r (quarter p))

variable {r : ℝ} (hr : 0 < r)

include hr

theorem quarter_turnMap (p : Surface) : quarter (turnMap r p) = turn r (quarter p) :=
  quarter_point (norm_turn_le hr (norm_quarter_le p))

theorem turnMap_turnMap (p : Surface) : turnMap r (turnMap r p) = p :=
  quarter_injective (by
    rw [quarter_turnMap hr, quarter_turnMap hr, turn_turn hr (norm_quarter_le p)])

theorem turnMap_mem_boundary_iff (p : Surface) :
    turnMap r p ∈ (𝓡∂ 2).boundary Surface ↔ p ∈ (𝓡∂ 2).boundary Surface := by
  have key : ∀ p : Surface, p ∈ (𝓡∂ 2).boundary Surface → turnMap r p ∈ (𝓡∂ 2).boundary Surface :=
    fun p hp => by
      rw [mem_boundary_iff, ← norm_quarter, quarter_turnMap hr, turn, norm_neg]
      exact (norm_fold hr (norm_quarter_le p)).1 (norm_eq_one hp)
  exact ⟨fun h => turnMap_turnMap hr p ▸ key _ h, key p⟩

theorem contMDiff_turnMap : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (turnMap r) := by
  intro p
  have h : ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun z => point (turn r z)) {z | ‖z‖ ≤ 1}
      (quarter p) := by
    have hn {z : ℂ} (hz : ‖z‖ ≤ 1) := val_point (norm_turn_le hr hz)
    refine Disc.contMDiffWithinAt_of_val (G := fun z => -Complex.I * turn r z) ?_
      (eventually_nhdsWithin_of_forall fun z hz => hn hz) (hn (norm_quarter_le p))
    have h1 : ContDiffAt ℝ ∞ (fold r) (quarter p) :=
      (contDiffOn_fold.contDiffAt (x := (r, quarter p)) (isOpen_foldDomain.mem_nhds
        (denom_ne_zero hr (norm_quarter_le p)))).comp (f := fun z => (r, z)) (quarter p)
          (contDiff_prodMk_right r).contDiffAt
    exact contDiffAt_const.mul h1.neg
  exact h.comp p (contMDiff_quarter p).contMDiffWithinAt fun q _ => norm_quarter_le q

theorem preservesAt_turnMap (p : Surface) :
    Disc.orientation.PreservesAt Disc.orientation (turnMap r) p := by
  have h := contDiffAt_turn hr (norm_quarter_le p)
  refine Disc.preservesAt_of_val ((contMDiff_turnMap hr).mdifferentiable (by simp) p)
    (G := fun z => -Complex.I * turn r (Complex.I * z))
    ((h.comp (val p) ((hasDerivAt_id (val p)).const_mul Complex.I)).const_mul (-Complex.I)) ?_
      fun q => val_point (norm_turn_le hr (norm_quarter_le q))
  have h16 : (16 * r ^ 2 : ℂ) ≠ 0 := by simpa using hr.ne'
  simp [div_ne_zero h16, denom_ne_zero hr (norm_quarter_le p)]

omit hr

/-- The coordinates of the two surfaces. -/
def quarters : Surface ⊕ Surface → ℂ :=
  Sum.elim quarter quarter

theorem contMDiff_quarters : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ quarters :=
  contMDiff_quarter.sumElim contMDiff_quarter

/-- The smoothing in the coordinates of the two surfaces. -/
def model : Bool → ℝ × ℂ → Fin 3 → ℂ
  | false, p => ![p.2, fold p.1 p.2, ((0 : ℝ) : ℂ)]
  | true, p => ![turn p.1 p.2, -p.2, ((0 : ℝ) : ℂ)]

theorem contDiffOn_model (b : Bool) : ContDiffOn ℝ ∞ (model b) foldDomain := by
  refine contDiffOn_pi.2 fun k => ?_
  cases b <;> fin_cases k
  exacts [contDiff_snd.contDiffOn, contDiffOn_fold, contDiffOn_const, contDiffOn_fold.neg,
    contDiff_snd.neg.contDiffOn, contDiffOn_const]

theorem fold_zero {z : ℂ} (hz : z ≠ -Complex.I) : fold 0 z = Complex.I := by
  have h : z + Complex.I ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
  rw [fold, div_eq_iff]
  · push_cast
    linear_combination -4 * Complex.I_sq
  · push_cast
    intro h'
    exact h (by linear_combination h' / 4)

theorem branches_eq_model (b : Bool) {p : Surface} (hp : quarter p ≠ -Complex.I) :
    (branches 0).toFun (bif b then Sum.inr p else Sum.inl p) = model b (0, quarter p) := by
  cases b
  · show ![quarter p, Complex.I, ((0 : ℝ) : ℂ)] = ![quarter p, fold 0 (quarter p), ((0 : ℝ) : ℂ)]
    rw [fold_zero hp]
  · show ![-Complex.I, -quarter p, ((-0 : ℝ) : ℂ)] =
      ![turn 0 (quarter p), -quarter p, ((0 : ℝ) : ℂ)]
    rw [turn, fold_zero hp, neg_zero]

theorem exists_side (x : Surface ⊕ Surface) : ∃ (b : Bool) (W : Set (Surface ⊕ Surface)),
    IsOpen W ∧ x ∈ W ∧ ∀ x ∈ W, ∃ p, x = bif b then Sum.inr p else Sum.inl p := by
  rcases x with p | p
  · exact ⟨false, range Sum.inl, isOpen_range_inl, ⟨p, rfl⟩, fun x ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩
  · exact ⟨true, range Sum.inr, isOpen_range_inr, ⟨p, rfl⟩, fun x ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩

/-- Off the node the smoothings are close to the pair of discs, with their derivatives. -/
theorem eventually_model {K : Set (TangentBundle (𝓡∂ 2) (Surface ⊕ Surface))}
    {O : Set (TangentBundle 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ))} (hK : IsCompact K) (hO : IsOpen O)
    (h : tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (branches 0).toFun '' K ⊆ O) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ v ∈ K, δ ≤ ‖quarters v.proj + Complex.I‖ →
      ∀ F : Surface ⊕ Surface → Fin 3 → ℂ,
        (∀ b p, F (bif b then Sum.inr p else Sum.inl p) = model b (r, quarter p)) →
          tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) F v ∈ O := by
  have hq : Continuous fun v : TangentBundle (𝓡∂ 2) (Surface ⊕ Surface) => quarters v.proj :=
    contMDiff_quarters.continuous.comp (FiberBundle.continuous_proj _ _)
  have hK' : IsCompact (K ∩ {v | δ ≤ ‖quarters v.proj + Complex.I‖}) :=
    hK.inter_right (isClosed_le continuous_const (hq.add continuous_const).norm)
  refine (hK'.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun r v =>
    ∀ F : Surface ⊕ Surface → Fin 3 → ℂ,
      (∀ b p, F (bif b then Sum.inr p else Sum.inl p) = model b (r, quarter p)) →
        tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) F v ∈ O) ?_).mono fun r hr v hv hv' => hr v ⟨hv, hv'⟩
  rintro v ⟨hv, hv'⟩
  have hne : quarters v.proj ≠ -Complex.I := fun h0 => by
    rw [mem_ofPred_eq, h0, neg_add_cancel, norm_zero] at hv'
    exact hδ.not_ge hv'
  obtain ⟨b, W, hW, hvW, hWb⟩ := exists_side v.proj
  have hqb (p : Surface) : quarters (bif b then Sum.inr p else Sum.inl p) = quarter p := by
    cases b <;> rfl
  have hmem : ((0 : ℝ), quarters v.proj) ∈ foldDomain := fun h0 => by
    refine hne (eq_neg_of_add_eq_zero_left ?_)
    push_cast at h0
    linear_combination h0 / 4
  have hc := (continuousOn_tangentMap_comp isOpen_foldDomain (contDiffOn_model b)
    contMDiff_quarters).continuousAt (x := ((0 : ℝ), v)) ((isOpen_foldDomain.preimage
      (continuous_fst.prodMk (hq.comp continuous_snd))).mem_nhds hmem)
  have h0 : tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun x => model b (0, quarters x)) v ∈ O := by
    rw [← tangentMap_congr (f := (branches 0).toFun)]
    · exact h ⟨v, hv, rfl⟩
    · filter_upwards [hW.mem_nhds hvW, (isOpen_ne.preimage
        contMDiff_quarters.continuous).mem_nhds hne] with x hx hx'
      obtain ⟨p, rfl⟩ := hWb x hx
      rw [hqb]
      exact branches_eq_model b (by rwa [mem_preimage, hqb] at hx')
  filter_upwards [hc.preimage_mem_nhds (hO.mem_nhds h0), (hW.preimage
    ((FiberBundle.continuous_proj _ _).comp continuous_snd)).mem_nhds hvW] with z hz hzW F hF
  rw [tangentMap_congr (g := fun x => model b (z.1, quarters x))]
  · exact hz
  · filter_upwards [hW.mem_nhds hzW] with x hx
    obtain ⟨p, rfl⟩ := hWb x hx
    rw [hF, hqb]

/-- The pair of surfaces over the single disc. -/
def cover (r : ℝ) : Surface ⊕ Surface → Surface :=
  Sum.elim id (turnMap r)

/-- **The single discs are close to the pair of discs with a node** off the node. -/
theorem eventually_smoothing {U : Set (Fin 3 → ℂ)} (hU : IsOpen U) (hnode : origin ∈ U) {k : ℕ}
    {K : Fin k → Set (TangentBundle (𝓡∂ 2) (Surface ⊕ Surface))}
    {O : Fin k → Set (TangentBundle 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ))}
    (hK : ∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧
      tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) nodal.toFun '' K i ⊆ O i) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ hr : 0 < r, nodal.IsClose (smoothing hr) U K O := by
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ a b : ℂ, ‖a + Complex.I‖ ≤ ε → ‖b - Complex.I‖ ≤ ε →
      ![a, b, ((0 : ℝ) : ℂ)] ∈ U := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hU _ hnode
    refine ⟨ε / 2, half_pos hε, fun a b ha hb => h ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    fin_cases j
    · exact (dist_eq_norm _ _).trans_lt ((congrArg norm (sub_neg_eq_add _ _)).trans_lt
        (ha.trans_lt (half_lt_self hε)))
    · exact (dist_eq_norm _ _).trans_lt (hb.trans_lt (half_lt_self hε))
    · simpa [origin] using hε
  filter_upwards [eventually_all.2 fun i => eventually_model (hK i).1 (hK i).2.1 (hK i).2.2 hε,
    eventually_le_nhds hε] with r hr1 hr2 hr
  have hF (b : Bool) (p : Surface) : ((smoothing hr).toFun ∘ cover r)
      (bif b then Sum.inr p else Sum.inl p) = model b (r, quarter p) := by
    cases b
    · rfl
    · show ![quarter (turnMap r p), fold r (quarter (turnMap r p)), ((0 : ℝ) : ℂ)] = _
      rw [quarter_turnMap hr, fold_turn hr (norm_quarter_le p)]
      rfl
  have hsmall (p : Surface) (hp : ε < ‖quarter p + Complex.I‖) :
      ‖quarter (turnMap r p) + Complex.I‖ < ε := by
    have h1 := norm_turn_add_mul hr (norm_quarter_le p)
    rw [quarter_turnMap hr]
    by_contra! h2
    nlinarith
  refine ⟨{x | ε < ‖quarters x + Complex.I‖}, cover r,
    isOpen_lt continuous_const (contMDiff_quarters.continuous.add continuous_const).norm,
    fun x hx => ?_, (contMDiff_id.sumElim (contMDiff_turnMap hr)).contMDiffOn, ?_,
    fun x _ => ⟨?_, ?_⟩, fun i v hv hvV => hr1 i v hv (le_of_lt hvV) _ hF, ?_⟩
  · by_contra! hx'
    refine hx ?_
    have hx'' : ‖quarters x + Complex.I‖ ≤ ε := not_lt.1 hx'
    rcases x with p | p
    · exact hεU _ _ hx'' (by simpa using hε.le)
    · have h := hεU (-Complex.I) (-quarter p) (by simpa using hε.le) (by
        rw [← neg_add', norm_neg]
        exact hx'')
      show ![-Complex.I, -quarter p, ((-0 : ℝ) : ℂ)] ∈ U
      rwa [neg_zero]
  · rintro (p | p) hp (q | q) hq h
    · exact congrArg Sum.inl h
    · refine absurd (hsmall q hq) (not_lt.2 (le_of_lt ?_))
      rw [← show p = turnMap r q from h]
      exact hp
    · refine absurd (hsmall p hp) (not_lt.2 (le_of_lt ?_))
      rw [show turnMap r p = q from h]
      exact hq
    · refine congrArg Sum.inr ?_
      rw [← turnMap_turnMap hr p, ← turnMap_turnMap hr q]
      exact congrArg (turnMap r) h
  · rcases x with p | p
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff Disc.orientation Disc.orientation
        Disc.orientation (cover r) p).1 (preservesAt_id Disc.orientation p)
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff Disc.orientation Disc.orientation
        Disc.orientation (cover r) p).1 (preservesAt_turnMap hr p)
  · show x ∈ (𝓡∂ 2).boundary (Surface ⊕ Surface) ↔ _
    rw [ModelWithCorners.boundary_disjointUnion]
    rcases x with p | p
    · simp [cover]
    · simpa [cover] using (turnMap_mem_boundary_iff hr p).symm
  · rintro _ ⟨p, hp, rfl⟩
    have h1 : ‖quarter p + Complex.I‖ ≤ ε := not_lt.1 fun h => hp ⟨Sum.inl p, h, rfl⟩
    have h2 : ‖quarter (turnMap r p) + Complex.I‖ ≤ ε :=
      not_lt.1 fun h => hp ⟨Sum.inr (turnMap r p), h, turnMap_turnMap hr p⟩
    refine hεU _ _ h1 ?_
    rw [quarter_turnMap hr, turn, ← norm_neg] at h2
    simpa [sub_eq_add_neg, add_comm] using h2

/-! ### The family -/

theorem isHomologyFinite_surface : AlgebraicTopology.IsHomologyFinite Surface 1 ∧
    AlgebraicTopology.eulerCharacteristic Surface = 1 := by
  have : ContractibleSpace Surface :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact ⟨AlgebraicTopology.isHomologyFinite_of_contractibleSpace,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace Surface⟩

theorem smoothedEuler_smoothing (hr : 0 < r) : (smoothing hr).smoothedEuler = 1 := by
  show AlgebraicTopology.eulerCharacteristic Surface - _ = (1 : ℤ)
  rw [isHomologyFinite_surface.2]
  rfl

theorem eulerCharacteristic_pair :
    AlgebraicTopology.eulerCharacteristic (Surface ⊕ Surface) = 2 := by
  obtain ⟨h1, h2⟩ := isHomologyFinite_surface
  rw [(h1.sum h1).2, h2]
  rfl

theorem smoothedEuler_branches (t : ℝ) : (branches t).smoothedEuler = 2 := by
  show AlgebraicTopology.eulerCharacteristic (Surface ⊕ Surface) - _ = (2 : ℤ)
  rw [eulerCharacteristic_pair]
  rfl

theorem smoothedEuler_nodal : nodal.smoothedEuler = 1 := by
  show AlgebraicTopology.eulerCharacteristic (Surface ⊕ Surface) - ∑ q ∈ {node}, _ = (1 : ℤ)
  rw [eulerCharacteristic_pair, Finset.sum_singleton, if_neg]
  · rfl
  · rintro ⟨-, h⟩
    exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (h _ (Sym2.mem_mk_left _ _))
      (mem_boundary_of_mem_node (Sym2.mem_mk_left _ _))

theorem hasCurveTopology_branches : HasCurveTopology branches := by
  refine hasCurveTopology_withMap (branches 0) (fun t => (branches t).contMDiff_toFun) ?_
  let Φ : Bool → ℝ × ℂ → Fin 3 → ℂ := fun b p =>
    bif b then ![-Complex.I, -p.2, ((-p.1 : ℝ) : ℂ)] else ![p.2, Complex.I, ((0 : ℝ) : ℂ)]
  have hΦ (b : Bool) : ContDiff ℝ ∞ (Φ b) := by
    refine contDiff_pi.2 fun k => ?_
    cases b <;> fin_cases k
    exacts [contDiff_snd, contDiff_const, contDiff_const, contDiff_const, contDiff_snd.neg,
      Complex.ofRealCLM.contDiff.comp contDiff_fst.neg]
  refine continuous_iff_continuousAt.2 fun ⟨t, v⟩ => ?_
  obtain ⟨b, W, hW, hvW, hWb⟩ := exists_side v.proj
  refine (continuous_tangentMap_comp (hΦ b) contMDiff_quarters).continuousAt.congr ?_
  filter_upwards [(hW.preimage ((FiberBundle.continuous_proj _ _).comp
    continuous_snd)).mem_nhds hvW] with z hz
  refine tangentMap_congr ?_
  filter_upwards [hW.mem_nhds hz] with x hx
  obtain ⟨p, rfl⟩ := hWb x hx
  cases b <;> rfl

/-- The single discs, without the pair, have the curve topology. -/
theorem hasCurveTopology_smoothing {Q : Type*} [TopologicalSpace Q] {r : Q → ℝ} (hr : Continuous r)
    (h0 : ∀ q, 0 < r q) : HasCurveTopology fun q => smoothing (h0 q) := by
  refine hasCurveTopology_withMap (smoothing one_pos)
    (fun q => (smoothing (h0 q)).contMDiff_toFun) ?_
  have h1 :=
    continuousOn_tangentMap_comp isOpen_foldDomain (contDiffOn_model false) contMDiff_quarter
  have h : Continuous fun p : Q × TangentBundle (𝓡∂ 2) Surface => (r p.1, p.2) :=
    (hr.comp continuous_fst).prodMk continuous_snd
  have h2 (p : Q × TangentBundle (𝓡∂ 2) Surface) : (r p.1, p.2) ∈
      {p : ℝ × TangentBundle (𝓡∂ 2) Surface | (p.1, quarter p.2.proj) ∈ foldDomain} :=
    denom_ne_zero (h0 p.1) (norm_quarter_le p.2.proj)
  exact h1.comp_continuous h h2

theorem smoothed_of_pos {g : Ici (0 : ℝ)} (hg : 0 < (g : ℝ)) :
    smoothed g = smoothing (Real.exp_pos (-1 / (g : ℝ))) :=
  if_neg hg.ne'

theorem smoothed_of_eq {g : Ici (0 : ℝ)} (hg : (g : ℝ) = 0) : smoothed g = nodal :=
  if_pos hg

theorem smoothedEuler_smoothed (g : Ici (0 : ℝ)) : (smoothed g).smoothedEuler = 1 := by
  unfold smoothed
  split_ifs
  exacts [smoothedEuler_nodal, smoothedEuler_smoothing _]

theorem isLimitCurve_nodal : IsLimitCurve (𝓝 ⟨0, self_mem_Ici⟩) smoothed nodal := by
  intro U hU hn k K O hK
  have h0 : origin ∈ U :=
    branches_node (Sym2.mem_mk_left _ _) ▸ hn _ _ (Finset.mem_singleton_self node)
  have h : Tendsto (fun g : Ici (0 : ℝ) => expNegInvGlue g) (𝓝 ⟨0, self_mem_Ici⟩) (𝓝 0) :=
    ((expNegInvGlue.contDiff (n := 0)).continuous.comp continuous_subtype_val).tendsto' _ _
      (expNegInvGlue.zero_of_nonpos le_rfl)
  filter_upwards [h.eventually (eventually_smoothing hU h0 hK)] with g hg
  rcases (mem_Ici.1 g.2).eq_or_lt with hg0 | hg0
  · rw [smoothed_of_eq hg0.symm]
    exact nodal.isClose_self U fun i => (hK i).2.2
  · have h1 := hg (expNegInvGlue.pos_of_pos hg0)
    have h2 : expNegInvGlue g = Real.exp (-1 / (g : ℝ)) := by
      rw [expNegInvGlue, if_neg hg0.not_ge, neg_div, one_div]
    rw [smoothed_of_pos hg0]
    simpa only [h2] using h1

theorem hasCurveTopology_smoothed : HasCurveTopology smoothed := by
  refine .of_Ioi smoothedEuler_smoothed ?_ ?_
  · rw [smoothed_of_eq (g := ⟨0, self_mem_Ici⟩) rfl]
    exact isLimitCurve_nodal
  · simp only [fun g : Ioi (0 : ℝ) => smoothed_of_pos (g := inclusion Ioi_subset_Ici_self g) g.2]
    exact hasCurveTopology_smoothing (Real.continuous_exp.comp (continuous_const.div
      continuous_subtype_val fun g : Ioi (0 : ℝ) => (mem_Ioi.1 g.2).ne')) fun g => Real.exp_pos _

/-- **The family has the curve topology.** -/
theorem hasCurveTopology_curve : HasCurveTopology curve :=
  hasCurveTopology_branches.sumElim hasCurveTopology_smoothed

end Hyperbolic

end SkeinsOnBranes
