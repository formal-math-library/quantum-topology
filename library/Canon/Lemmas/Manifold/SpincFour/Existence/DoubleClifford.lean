/-
Clifford multiplication on the two sheets and the band of a square-root double.
-/
import Canon.Lemmas.Manifold.SpincFour.Existence.CliffordReflection
import Canon.Lemmas.Manifold.SpincFour.Existence.DoubleBand

/-!
# Clifford multiplication on a square-root double

Over `-δ < t` Clifford multiplication is that of the base composed with the band map, over
`t < -δ / 2` it is the adjoint of that of the base.  Both are isometric and positive for the
orientation of the double, and on the overlap they differ by the multiplication with the unit
gradient on the two sides.

## Main results

* `Manifold.SpincStructureFour.Existence.FoldData.bandClifford_orientation`,
  `Manifold.SpincStructureFour.Existence.FoldData.mirrorClifford_orientation`: positivity.
* `Manifold.SpincStructureFour.Existence.FoldData.bandClifford_eq`: the comparison.
-/

open Bundle Matrix Module Set Function
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour.Existence.FoldData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡
    4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M => TangentSpace (𝓡 4)
      x)}
  {o : Orientation (𝓡 4) M} {f : M → ℝ} {c : ℝ} (D : FoldData g f c) (h : RegularZero 4 f)
  {ι : Type} (L : FrameLifts g o ι)

/-- Clifford multiplication of the band. -/
def bandClifford (i : ι) (y : h.Double) :
    TangentSpace (𝓡 4) y →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  L.clifford i (h.proj y) ∘ₗ D.bandMap h y

/-- The mirrored Clifford multiplication. -/
def mirrorClifford (i : ι) (y : h.Double) :
    TangentSpace (𝓡 4) y →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := (L.clifford i (h.proj y) (mfderiv (𝓡 4) (𝓡 4) h.proj y v))ᴴ
  map_add' v w := by rw [map_add, map_add, conjTranspose_add]
  map_smul' r v := by
    rw [map_smul, map_smul, conjTranspose_smul, star_trivial, RingHom.id_apply]

/-- Multiplication with the unit gradient. -/
def foldUnit (i : ι) (y : h.Double) : Matrix (Fin 2) (Fin 2) ℂ :=
  L.clifford i (h.proj y) ((√(D.gradSq h y))⁻¹ • D.grad (h.proj y))

/-- The points of the band and the upper sheet over a member of the cover. -/
def bandSet (i : ι) : Set h.Double := h.proj ⁻¹' L.baseSet i ∩ {y | -D.width < h.height y}

/-- The set `bandSet` is open. -/
theorem isOpen_bandSet (i : ι) : IsOpen (D.bandSet h L i) :=
  ((L.isOpen_baseSet i).preimage h.contMDiff_proj.continuous).inter
    (isOpen_lt continuous_const h.contMDiff_height.continuous)

/-- The volume product of continuous matrix functions is continuous. -/
theorem continuousOn_volume {X : Type*} [TopologicalSpace X] {S : Set X}
    {F : Fin 4 → X → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : ∀ k a b, ContinuousOn (fun x => F k x a b) S) :
    ContinuousOn (fun x => (F 0 x)ᴴ * F 1 x * (F 2 x)ᴴ * F 3 x) S := by
  have h : Continuous fun G : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ =>
      (G 0)ᴴ * G 1 * (G 2)ᴴ * G 3 :=
    (((continuous_apply 0).matrix_conjTranspose.matrix_mul (continuous_apply 1)).matrix_mul
      (continuous_apply 2).matrix_conjTranspose).matrix_mul (continuous_apply 3)
  exact h.comp_continuousOn (f := fun x k => F k x)
    (continuousOn_pi.2 fun k => continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => hF k a b)

/-- The unit gradient has length one on the band. -/
theorem inner_unitGrad {y : h.Double} (hy : |h.height y| < D.width) :
    g.inner (h.proj y) ((√(D.gradSq h y))⁻¹ • D.grad (h.proj y))
      ((√(D.gradSq h y))⁻¹ • D.grad (h.proj y)) = 1 := by
  have hG := D.gradSq_pos h hy
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  rw [show g.inner (h.proj y) (D.grad (h.proj y)) (D.grad (h.proj y)) = D.gradSq h y from rfl,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hG.le, inv_mul_cancel₀ hG.ne']

/-- The multiplication with the unit gradient is unitary of determinant one. -/
theorem foldUnit_mem {i : ι} {y : h.Double} (hi : h.proj y ∈ L.baseSet i)
    (hy : |h.height y| < D.width) :
    D.foldUnit h L i y ∈ unitaryGroup (Fin 2) ℂ ∧ (D.foldUnit h L i y).det = 1 := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, foldUnit,
      L.conjTranspose_clifford_mul i _ hi, D.inner_unitGrad h hy, Complex.ofReal_one, one_smul]
  · rw [foldUnit, L.det_clifford i _ hi, D.inner_unitGrad h hy, Complex.ofReal_one]

/-- The intertwining of the units. -/
theorem foldUnit_change {i j : ι} {y : h.Double}
    (hij : h.proj y ∈ L.baseSet i ∩ L.baseSet j) :
    D.foldUnit h L i y * L.plus i j (h.proj y) = L.minus i j (h.proj y) * D.foldUnit h L j y :=
  L.clifford_change i j _ hij _

/-- The band is isometric. -/
theorem conjTranspose_bandClifford_mul {i : ι} {y : h.Double} (hi : h.proj y ∈ L.baseSet i)
    (v : TangentSpace (𝓡 4) y) :
    (D.bandClifford h L i y v)ᴴ * D.bandClifford h L i y v = (D.foldForm h y v v : ℂ) • 1 := by
  rw [← D.inner_bandMap h]
  exact L.conjTranspose_clifford_mul i _ hi _

/-- Below half of the band the metric is the pulled back one. -/
theorem foldForm_of_le {y : h.Double} (hy : h.height y ≤ -(D.width / 2))
    (v w : TangentSpace (𝓡 4) y) :
    D.foldForm h y v w = g.inner (h.proj y) (mfderiv (𝓡 4) (𝓡 4) h.proj y v)
      (mfderiv (𝓡 4) (𝓡 4) h.proj y w) := by
  rw [foldForm, foldWeight, D.bump_eq_zero _ (le_trans (by linarith) (neg_le_abs _)), mul_zero,
    zero_div, zero_mul, add_zero]

/-- The mirror is isometric. -/
theorem conjTranspose_mirrorClifford_mul {i : ι} {y : h.Double} (hi : h.proj y ∈ L.baseSet i)
    (hy : h.height y ≤ -(D.width / 2)) (v : TangentSpace (𝓡 4) y) :
    (mirrorClifford h L i y v)ᴴ * mirrorClifford h L i y v = (D.foldForm h y v v : ℂ) • 1 := by
  rw [D.foldForm_of_le h hy]
  show (L.clifford i _ _)ᴴᴴ * (L.clifford i _ _)ᴴ = _
  rw [conjTranspose_conjTranspose]
  exact clifford_mul_conjTranspose (L.conjTranspose_clifford_mul i _ hi) _

/-- **On the overlap the band is the mirror between the units.** -/
theorem bandClifford_eq {i : ι} {y : h.Double} (hi : h.proj y ∈ L.baseSet i)
    (hy : h.height y ≤ -(D.width / 2)) (hy' : -D.width < h.height y)
    (v : TangentSpace (𝓡 4) y) :
    D.bandClifford h L i y v =
      -(D.foldUnit h L i y * mirrorClifford h L i y v * D.foldUnit h L i y) := by
  have hb : |h.height y| < D.width := abs_lt.2 ⟨hy', by linarith [D.width_pos]⟩
  have hG := D.gradSq_pos h hb
  have h1 := clifford_reflection (L.conjTranspose_clifford_mul i _ hi) (D.inner_unitGrad h hb)
    (mfderiv (𝓡 4) (𝓡 4) h.proj y v)
  refine Eq.trans ?_ h1
  rw [bandClifford, LinearMap.comp_apply, D.bandMap_of_le h hy]
  congr 2
  rw [map_smul, _root_.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  have hs : √(D.gradSq h y) * √(D.gradSq h y) = D.gradSq h y := Real.mul_self_sqrt hG.le
  field_simp
  rw [Real.sq_sqrt hG.le]

/-- The entries of the multiplication of the base along the projection are smooth. -/
theorem contMDiffOn_clifford_proj (i : ι) (a b : Fin 2) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle (𝓡 4) h.Double =>
        L.clifford i (h.proj p.proj) (mfderiv (𝓡 4) (𝓡 4) h.proj p.proj p.2) a b)
      (TotalSpace.proj ⁻¹' (h.proj ⁻¹' L.baseSet i)) :=
  (L.contMDiffOn_clifford i a b).comp (h.contMDiff_proj.contMDiff_tangentMap le_rfl).contMDiffOn
    fun _ hp => hp

/-- The mirror is smooth. -/
theorem contMDiffOn_mirrorClifford (i : ι) (a b : Fin 2) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle (𝓡 4) h.Double => mirrorClifford h L i p.proj p.2 a b)
      (TotalSpace.proj ⁻¹' (h.proj ⁻¹' L.baseSet i)) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp_contMDiffOn (contMDiffOn_clifford_proj h L i b a)

/-- The multiplication with the gradient is smooth. -/
theorem contMDiffOn_clifford_grad (i : ι) (a b : Fin 2) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y : h.Double => L.clifford i (h.proj y) (D.grad (h.proj y)) a b)
      (h.proj ⁻¹' L.baseSet i) := by
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x : M => L.clifford i x (D.grad x) a b)
      (L.baseSet i) :=
    (L.contMDiffOn_clifford i a b).comp D.contMDiff_grad.contMDiffOn fun _ hx => hx
  exact hs.comp h.contMDiff_proj.contMDiffOn fun _ hx => hx

/-- The band is smooth. -/
theorem contMDiffOn_bandClifford (i : ι) (a b : Fin 2) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle (𝓡 4) h.Double => D.bandClifford h L i p.proj p.2 a b)
      (TotalSpace.proj ⁻¹' D.bandSet h L i) := by
  have hτ : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun p : TangentBundle (𝓡 4) h.Double => mvfderiv (𝓡 4) h.height p.proj p.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
      (h.contMDiff_height.contMDiff_tangentMap le_rfl)
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (D.stretch h) (D.bandSet h L i) := fun y hy =>
    (D.contMDiffAt_stretch h hy.2).contMDiffWithinAt
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (TotalSpace.proj : TangentBundle (𝓡 4) h.Double → h.Double) := Bundle.contMDiff_proj _
  refine (((contMDiffOn_clifford_proj h L i a b).mono (preimage_mono inter_subset_left)).add
    (((hs.comp hp.contMDiffOn fun _ hx => hx).mul hτ.contMDiffOn).smul
      (((D.contMDiffOn_clifford_grad h L i a b).mono inter_subset_left).comp hp.contMDiffOn
        fun _ hx => hx))).congr fun p _ => ?_
  show L.clifford i _ (D.bandMap h p.proj p.2) a b = _
  rw [bandMap_apply, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply]
  rfl

/-- The units are smooth on the band. -/
theorem contMDiffOn_foldUnit (i : ι) (a b : Fin 2) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => D.foldUnit h L i y a b)
      (h.proj ⁻¹' L.baseSet i ∩ {y | |h.height y| < D.width}) := by
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun y => (√(D.gradSq h y))⁻¹)
      (h.proj ⁻¹' L.baseSet i ∩ {y | |h.height y| < D.width}) := fun y hy =>
    (((Real.contDiffAt_sqrt (D.gradSq_pos h hy.2).ne').inv
      (Real.sqrt_pos.2 (D.gradSq_pos h hy.2)).ne').comp_contMDiffAt
        (D.contMDiff_gradSq h y)).contMDiffWithinAt
  refine (hs.smul ((D.contMDiffOn_clifford_grad h L i a b).mono inter_subset_left)).congr
    fun y _ => ?_
  rw [foldUnit, map_smul, Matrix.smul_apply]
  rfl

/-- The band map as a linear equivalence. -/
theorem exists_bandEquiv (y : h.Double) :
    ∃ A : TangentSpace (𝓡 4) y ≃ₗ[ℝ] TangentSpace (𝓡 4) (h.proj y),
      ∀ v, A v = D.bandMap h y v :=
  ⟨(show (EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 4)) from LinearEquiv.ofBijective
      (show (EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 4)) from D.bandMap h y)
    ⟨D.injective_bandMap h y, LinearMap.injective_iff_surjective.1 (D.injective_bandMap h y)⟩),
    fun _ => rfl⟩

section Orientation

variable {D h L} {g' : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun y : h.Double => TangentSpace (𝓡 4) y)}
  (hg' : ∀ y v w, g'.inner y v w = D.foldForm h y v w)
  {R : Orientation (𝓡 4) h.Double}
  (hup : ∀ y, 0 < h.height y → R.PreservesAt o h.proj y)
  (hdown : ∀ y, h.height y < 0 → R.PreservesAt (-o) h.proj y)
include hg' hup hdown

/-- Where `t ≠ 0` the band multiplication is positive. -/
theorem bandClifford_orientation_of_ne {i : ι} {y : h.Double} (hy : y ∈ D.bandSet h L i)
    (hy0 : h.height y ≠ 0) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) y))
    (hb : ∀ k l, g'.inner y (b k) (b l) = if k = l then 1 else 0) (hp : IsPositiveBasis R b) :
    (D.bandClifford h L i y (b 0))ᴴ * D.bandClifford h L i y (b 1) *
      (D.bandClifford h L i y (b 2))ᴴ * D.bandClifford h L i y (b 3) = -1 := by
  obtain ⟨A, hA⟩ := D.exists_bandEquiv h y
  have hA' : ∀ k, b.map A k = D.bandMap h y (b k) := fun k => by rw [Basis.map_apply, hA]
  have hc := L.clifford_orientation i _ hy.1 (b.map A)
    (fun k l => by rw [hA', hA', inner_bandMap, ← hg', hb])
    (D.isPositiveBasis_bandMap h hup hdown hy0 hy.2 hp hA')
  simp only [hA'] at hc
  exact hc

/-- **The band multiplication is positive.** -/
theorem bandClifford_orientation {i : ι} {y : h.Double} (hy : y ∈ D.bandSet h L i)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) y))
    (hb : ∀ k l, g'.inner y (b k) (b l) = if k = l then 1 else 0) (hp : IsPositiveBasis R b) :
    (D.bandClifford h L i y (b 0))ᴴ * D.bandClifford h L i y (b 1) *
      (D.bandClifford h L i y (b 2))ᴴ * D.bandClifford h L i y (b 3) = -1 := by
  obtain ⟨U, e, hU, hyU, he⟩ := exists_isPositiveFrame g' R y
  set Φ : h.Double → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    (D.bandClifford h L i z (e 0 z))ᴴ * D.bandClifford h L i z (e 1 z) *
      (D.bandClifford h L i z (e 2 z))ᴴ * D.bandClifford h L i z (e 3 z) with hΦ
  -- the product in a frame is continuous and `-1` off `t = 0`
  have hcont : ContinuousOn Φ (U ∩ D.bandSet h L i) :=
    continuousOn_volume (F := fun k z => D.bandClifford h L i z (e k z)) fun k a b => by
      have h1 := (D.contMDiffOn_bandClifford h L i a b).comp
        ((he.smooth k).mono inter_subset_left) (fun z (hz : z ∈ U ∩ D.bandSet h L i) => hz.2)
      exact h1.continuousOn
  have hne : ∀ z ∈ U ∩ D.bandSet h L i, h.height z ≠ 0 → Φ z = -1 := fun z hz hz0 => by
    obtain ⟨e₀, he₀, hpos⟩ := he.positive z hz.1
    have hv := bandClifford_orientation_of_ne hg' hup hdown hz.2 hz0 e₀
      (fun k l => by rw [he₀, he₀]; exact he.ortho z hz.1 k l) hpos
    simpa only [he₀, hΦ] using hv
  have hval : Φ y = -1 := by
    by_contra hbad
    obtain ⟨z, ⟨hz, hzne⟩, hz0⟩ := h.dense_height_ne_zero.inter_open_nonempty _
      ((hcont.isOpen_inter_preimage (hU.inter (D.isOpen_bandSet h L i))
        (isOpen_compl_singleton (x := (-1 : Matrix (Fin 2) (Fin 2) ℂ))))) ⟨y, ⟨hyU, hy⟩, hbad⟩
    exact hzne (hne z hz hz0)
  -- so the band map preserves orientation
  obtain ⟨A, hA⟩ := D.exists_bandEquiv h y
  obtain ⟨e₀, he₀, hpos⟩ := he.positive y hyU
  have horth : ∀ (d : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) y)),
      (∀ k l, g'.inner y (d k) (d l) = if k = l then 1 else 0) →
      ∀ k l, g.inner (h.proj y) (d.map A k) (d.map A l) = if k = l then 1 else 0 :=
    fun d hd k l => by
    rw [Basis.map_apply, Basis.map_apply, hA, hA, inner_bandMap, ← hg', hd]
  have he₀o : ∀ k l, g'.inner y (e₀ k) (e₀ l) = if k = l then 1 else 0 := fun k l => by
    rw [he₀, he₀]; exact he.ortho y hyU k l
  have hAe : IsPositiveBasis o (e₀.map A) := by
    let v : Fin 4 → TangentSpace (𝓡 4) (h.proj y) := fun k =>
      if k = 0 then -(e₀.map A k) else e₀.map A k
    have hv : ∀ k l, g.inner (h.proj y) (v k) (v l) = if k = l then 1 else 0 := by
      intro k l
      by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
        simp [v, hk, hl, horth e₀ he₀o, eq_comm, -Basis.map_apply]
    refine (isPositiveBasis_or (e₀.map A) (orthoBasis hv) (by simp [orthoBasis_apply, v])
      (fun k hk => by simp [orthoBasis_apply, v, hk])).resolve_right fun hflip => ?_
    have h1 := L.clifford_orientation i _ hy.1 (orthoBasis hv)
      (fun k l => by rw [orthoBasis_apply, orthoBasis_apply, hv]) hflip
    simp only [orthoBasis_apply, v, Basis.map_apply, hA, he₀, reduceIte,
      show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 0 by decide, if_false, map_neg, conjTranspose_neg, Matrix.neg_mul,
      neg_inj] at h1
    rw [hΦ] at hval
    exact absurd (h1.symm.trans hval) (by
      intro h2
      have := congrFun (congrFun h2 0) 0
      norm_num at this)
  have hAb : IsPositiveBasis o (b.map A) := by
    refine (isPositiveBasis_iff hAe).2 ?_
    rw [Basis.orientation_map, Basis.orientation_map, (isPositiveBasis_iff hpos).1 hp]
  have hc := L.clifford_orientation i _ hy.1 (b.map A) (horth b hb) hAb
  simp only [Basis.map_apply, hA] at hc
  exact hc

omit hup in
/-- **The mirrored multiplication is positive.** -/
theorem mirrorClifford_orientation {i : ι} {y : h.Double} (hi : h.proj y ∈ L.baseSet i)
    (hy : h.height y ≤ -(D.width / 2)) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) y))
    (hb : ∀ k l, g'.inner y (b k) (b l) = if k = l then 1 else 0) (hp : IsPositiveBasis R b) :
    (mirrorClifford h L i y (b 0))ᴴ * mirrorClifford h L i y (b 1) *
      (mirrorClifford h L i y (b 2))ᴴ * mirrorClifford h L i y (b 3) = -1 := by
  have hneg : h.height y < 0 := lt_of_le_of_lt hy (by linarith [D.width_pos])
  obtain ⟨B, hB, hBo⟩ := hdown y hneg
  set w : Fin 4 → TangentSpace (𝓡 4) (h.proj y) := fun k => b.map B k with hw
  have hwo : ∀ k l, g.inner (h.proj y) (w k) (w l) = if k = l then 1 else 0 := fun k l => by
    simp only [hw, Basis.map_apply, hB]
    rw [← D.foldForm_of_le h hy, ← hg', hb]
  let v : Fin 4 → TangentSpace (𝓡 4) (h.proj y) := fun k => if k = 0 then -w k else w k
  have hv : ∀ k l, g.inner (h.proj y) (v k) (v l) = if k = l then 1 else 0 := by
    intro k l
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [v, hk, hl, hwo, eq_comm]
  have hnot : ¬IsPositiveBasis o (b.map B) := by
    intro hpo
    have hm : IsPositiveBasis (-o) (b.map B) := by
      unfold IsPositiveBasis at hp ⊢
      rw [← hBo, ← hp]
      simp only [← Basis.orientation_map]
      rfl
    unfold IsPositiveBasis at hpo hm
    exact Module.Ray.ne_neg_self (o.toFun (h.proj y)) (hpo.symm.trans hm)
  have hflip : IsPositiveBasis o (orthoBasis hv) :=
    (isPositiveBasis_or (b.map B) (orthoBasis hv) (by simp [orthoBasis_apply, v, hw])
      (fun k hk => by simp [orthoBasis_apply, v, hw, hk])).resolve_left hnot
  have h1 := volume_adjoint (o := o) (L.conjTranspose_clifford_mul i _ hi)
    (L.clifford_orientation i _ hi) (c := w)
    (fun k l => by rw [orthoBasis_apply, orthoBasis_apply, hv]) hflip
    (by simp [orthoBasis_apply, v]) (fun k hk => by simp [orthoBasis_apply, v, hk])
  simp only [hw, Basis.map_apply, hB] at h1
  show (L.clifford i _ _)ᴴᴴ * (L.clifford i _ _)ᴴ * (L.clifford i _ _)ᴴᴴ * (L.clifford i _ _)ᴴ = -1
  simpa only [conjTranspose_conjTranspose] using h1

end Orientation

end Manifold.SpincStructureFour.Existence.FoldData
