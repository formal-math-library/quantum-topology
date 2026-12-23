/-
Tests for spin-c structures in dimension four and their smooth spinors.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorus
import Canon.Lemmas.Manifold.SpincFour.FlatTorusFrames
import Canon.Manifold.SpincFour.Structure

/-!
# Tests for spin-c structures in dimension four

* the Clifford relations on both spinor bundles, injectivity of Clifford multiplication, and the
  sign `+1` of the volume product on `S⁻`;
* coordinates change by the transition matrices and keep the Hermitian product, sections are
  continuous near each point in the frame there, smooth functions multiply them, and a smooth
  vector field carries positive to negative sections;
* twisting by the transition functions of a Hermitian line bundle gives a structure;
* on the flat torus: the quaternion structure, which does not fit the opposite orientation, its
  constant spinors, and a discontinuous family that is no section;
* the torus read in a second frame which winds once: the coordinates of a constant spinor wind.
-/

namespace Manifold.SpincFourTests

open Bundle Matrix Module Set
open Manifold.SpincStructureFour
open scoped Manifold ContDiff Matrix

section General

/-- A product of smooth complex functions is smooth. -/
theorem contMDiffOn_mul {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
    {f h : N → ℂ} {s : Set N} (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ f s)
    (hh : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ h s) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => f x * h x) s :=
  (contDiff_mul : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2).contMDiff.comp_contMDiffOn
    (hf.prodMk_space hh)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The polarised Clifford relation `γ(u)ᴴ γ(v) + γ(v)ᴴ γ(u) = 2 g(u, v)`. -/
theorem clifford_polarisation {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    (u v : TangentSpace (𝓡 4) x) :
    (S.clifford i x u)ᴴ * S.clifford i x v + (S.clifford i x v)ᴴ * S.clifford i x u =
      ((2 * g.inner x u v : ℝ) : ℂ) • 1 := by
  have h := S.conjTranspose_clifford_mul i x hx (u + v)
  simp only [map_add, conjTranspose_add, _root_.add_apply, add_mul, mul_add,
    S.conjTranspose_clifford_mul i x hx u, S.conjTranspose_clifford_mul i x hx v,
    g.symm x v u, Complex.ofReal_add, add_smul] at h
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, two_mul, add_smul]
  linear_combination (norm := abel) h

/-- On `S⁻` too the square of Clifford multiplication is the metric: `γ(v) γ(v)ᴴ = g(v, v)`. -/
theorem clifford_mul_conjTranspose {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    (v : TangentSpace (𝓡 4) x) :
    S.clifford i x v * (S.clifford i x v)ᴴ = (g.inner x v v : ℂ) • 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hc : (g.inner x v v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (g.pos x v hv).ne'
  have h : ((g.inner x v v : ℂ)⁻¹ • (S.clifford i x v)ᴴ) * S.clifford i x v = 1 := by
    rw [smul_mul_assoc, S.conjTranspose_clifford_mul i x hx v, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  have h' := mul_eq_one_comm.1 h
  rw [mul_smul_comm] at h'
  rw [← h', smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Clifford multiplication is injective. -/
theorem clifford_injective {i : S.Index} {x : M} (hx : x ∈ S.baseSet i) :
    Function.Injective (S.clifford i x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra h
  have h1 := S.conjTranspose_clifford_mul i x hx v
  rw [hv, mul_zero] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2
  exact (g.pos x v h).ne' (by exact_mod_cast h2.symm)

/-- On `S⁻` the volume product is `γ(b 0) γ(b 1)ᴴ γ(b 2) γ(b 3)ᴴ = 1`. -/
theorem clifford_product_minus {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x))
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0)
    (ho : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    S.clifford i x (b 0) * (S.clifford i x (b 1))ᴴ * S.clifford i x (b 2) *
      (S.clifford i x (b 3))ᴴ = 1 := by
  have hP := S.clifford_orientation i x hx b hb ho
  set c := fun k => S.clifford i x (b k)
  have hu : ∀ k, c k * (c k)ᴴ = 1 := fun k => by
    simp [c, clifford_mul_conjTranspose S hx, hb]
  have hl : ∀ k l, k ≠ l → c k * (c l)ᴴ = -(c l * (c k)ᴴ) := fun k l hkl => by
    refine eq_neg_of_add_eq_zero_left ?_
    have h := clifford_mul_conjTranspose S hx (b k + b l)
    have hs := hb l k
    simp only [map_add, conjTranspose_add, _root_.add_apply, add_mul, mul_add,
      clifford_mul_conjTranspose S hx, hb, hkl, hkl.symm, if_false, if_true, Complex.ofReal_add,
      Complex.ofReal_one, add_zero, zero_add, add_smul, one_smul] at h
    linear_combination (norm := abel) h
  have hr : ∀ k l, k ≠ l → (c k)ᴴ * c l = -((c l)ᴴ * c k) := fun k l hkl => by
    refine eq_neg_of_add_eq_zero_left ?_
    simp [c, clifford_polarisation S hx, hb, hkl]
  have h0 : c 1 * (c 2)ᴴ * c 3 = -c 0 := by
    calc c 1 * (c 2)ᴴ * c 3 = c 0 * (c 0)ᴴ * (c 1 * (c 2)ᴴ * c 3) := by rw [hu, one_mul]
      _ = c 0 * ((c 0)ᴴ * c 1 * (c 2)ᴴ * c 3) := by simp only [mul_assoc]
      _ = -c 0 := by rw [show (c 0)ᴴ * c 1 * (c 2)ᴴ * c 3 = -1 from hP, mul_neg, mul_one]
  calc c 0 * (c 1)ᴴ * c 2 * (c 3)ᴴ
      = -(c 1 * ((c 0)ᴴ * c 2) * (c 3)ᴴ) := by
        rw [hl 0 1 (by decide)]; simp only [neg_mul, mul_assoc]
    _ = c 1 * (c 2)ᴴ * (c 0 * (c 3)ᴴ) := by
        rw [hr 0 2 (by decide)]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = -(c 1 * (c 2)ᴴ * c 3 * (c 0)ᴴ) := by
        rw [hl 0 3 (by decide)]; simp only [mul_neg, mul_assoc]
    _ = 1 := by rw [h0, neg_mul, neg_neg, hu]

/-- The coordinates of a positive spinor in two frames differ by the transition matrix. -/
theorem plusCoord_change {i j : S.Index} {x : M} (hi : x ∈ S.baseSet i) (hj : x ∈ S.baseSet j)
    (ψ : M → Fin 2 → ℂ) : S.plusCoord i ψ x = S.coordPlus i j x *ᵥ S.plusCoord j ψ x := by
  rw [plusCoord, plusCoord, mulVec_mulVec,
    S.coordPlus_mul i j _ x ⟨⟨hi, hj⟩, S.mem_baseSet_at x⟩]

/-- Smooth functions multiply smooth positive spinors. -/
theorem smul_mem_plusSections {f : M → ℂ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    {ψ : M → Fin 2 → ℂ} (hψ : ψ ∈ S.plusSections) : (fun x => f x • ψ x) ∈ S.plusSections :=
  fun i => contMDiffOn_pi_space.2 fun a =>
    (contMDiffOn_mul hf.contMDiffOn (contMDiffOn_pi_space.1 (hψ i) a)).congr fun x _ => by
      simp [plusCoord, mulVec_smul]

/-- In the frame chosen at a point a smooth spinor is continuous near that point. -/
theorem continuousAt_plusCoord {ψ : M → Fin 2 → ℂ} (hψ : ψ ∈ S.plusSections) (x : M) :
    ContinuousAt (S.plusCoord (S.indexAt x) ψ) x :=
  (hψ _).continuousOn.continuousAt ((S.isOpen_baseSet _).mem_nhds (S.mem_baseSet_at x))

/-- The Hermitian product of two positive spinors is the same in every frame. -/
theorem dotProduct_plusCoord {i : S.Index} {x : M} (hi : x ∈ S.baseSet i)
    (ψ φ : M → Fin 2 → ℂ) :
    star (S.plusCoord i ψ x) ⬝ᵥ S.plusCoord i φ x = star (ψ x) ⬝ᵥ φ x := by
  have h := mem_unitaryGroup_iff'.1
    (S.coordPlus_mem_unitaryGroup i (S.indexAt x) x ⟨hi, S.mem_baseSet_at x⟩)
  rw [star_eq_conjTranspose] at h
  rw [plusCoord, plusCoord, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

/-- The coordinates of a negative spinor in two frames differ by the transition matrix. -/
theorem minusCoord_change {i j : S.Index} {x : M} (hi : x ∈ S.baseSet i) (hj : x ∈ S.baseSet j)
    (ψ : M → Fin 2 → ℂ) : S.minusCoord i ψ x = S.coordMinus i j x *ᵥ S.minusCoord j ψ x := by
  rw [minusCoord, minusCoord, mulVec_mulVec,
    S.coordMinus_mul i j _ x ⟨⟨hi, hj⟩, S.mem_baseSet_at x⟩]

/-- Smooth functions multiply smooth negative spinors. -/
theorem smul_mem_minusSections {f : M → ℂ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    {ψ : M → Fin 2 → ℂ} (hψ : ψ ∈ S.minusSections) : (fun x => f x • ψ x) ∈ S.minusSections :=
  fun i => contMDiffOn_pi_space.2 fun a =>
    (contMDiffOn_mul hf.contMDiffOn (contMDiffOn_pi_space.1 (hψ i) a)).congr fun x _ => by
      simp [minusCoord, mulVec_smul]

/-- In the frame chosen at a point a smooth negative spinor is continuous near that point. -/
theorem continuousAt_minusCoord {ψ : M → Fin 2 → ℂ} (hψ : ψ ∈ S.minusSections) (x : M) :
    ContinuousAt (S.minusCoord (S.indexAt x) ψ) x :=
  (hψ _).continuousOn.continuousAt ((S.isOpen_baseSet _).mem_nhds (S.mem_baseSet_at x))

/-- The Hermitian product of two negative spinors is the same in every frame. -/
theorem dotProduct_minusCoord {i : S.Index} {x : M} (hi : x ∈ S.baseSet i)
    (ψ φ : M → Fin 2 → ℂ) :
    star (S.minusCoord i ψ x) ⬝ᵥ S.minusCoord i φ x = star (ψ x) ⬝ᵥ φ x := by
  have h := mem_unitaryGroup_iff'.1
    (S.coordMinus_mem_unitaryGroup i (S.indexAt x) x ⟨hi, S.mem_baseSet_at x⟩)
  rw [star_eq_conjTranspose] at h
  rw [minusCoord, minusCoord, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

/-- A negative spinor that is smooth near each point in one frame there is a smooth section. -/
theorem mem_minusSections_of_forall {ψ : M → Fin 2 → ℂ} (k : M → S.Index)
    (hk : ∀ x, x ∈ S.baseSet (k x))
    (h : ∀ x, ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (S.minusCoord (k x) ψ) x) :
    ψ ∈ S.minusSections := fun i x hx => by
  have hU : S.baseSet i ∩ S.baseSet (k x) ∈ nhds x :=
    ((S.isOpen_baseSet i).inter (S.isOpen_baseSet (k x))).mem_nhds ⟨hx, hk x⟩
  have hp := contMDiffAt_pi_space.1 (h x)
  refine (ContMDiffAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem hU fun y hy =>
    minusCoord_change S hy.1 hy.2 ψ)).contMDiffWithinAt
  refine contMDiffAt_pi_space.2 fun a => ?_
  have hm : ∀ b, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => S.coordMinus i (k x) y a b * S.minusCoord (k x) ψ y b) x := fun b =>
    (contDiff_mul : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2).contMDiff.contMDiffAt.comp x
      (((S.contMDiffOn_coordMinus i (k x) a b).contMDiffAt hU).prodMk_space (hp b))
  exact ((hm 0).add (hm 1)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
    simp [mulVec, dotProduct, Fin.sum_univ_two])

/-- A positive spinor that is smooth near each point in one frame there is a smooth section. -/
theorem mem_plusSections_of_forall {ψ : M → Fin 2 → ℂ} (k : M → S.Index)
    (hk : ∀ x, x ∈ S.baseSet (k x))
    (h : ∀ x, ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (S.plusCoord (k x) ψ) x) :
    ψ ∈ S.plusSections := fun i x hx => by
  have hU : S.baseSet i ∩ S.baseSet (k x) ∈ nhds x :=
    ((S.isOpen_baseSet i).inter (S.isOpen_baseSet (k x))).mem_nhds ⟨hx, hk x⟩
  have hp := contMDiffAt_pi_space.1 (h x)
  refine (ContMDiffAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem hU fun y hy =>
    plusCoord_change S hy.1 hy.2 ψ)).contMDiffWithinAt
  refine contMDiffAt_pi_space.2 fun a => ?_
  have hm : ∀ b, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => S.coordPlus i (k x) y a b * S.plusCoord (k x) ψ y b) x := fun b =>
    (contDiff_mul : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2).contMDiff.contMDiffAt.comp x
      (((S.contMDiffOn_coordPlus i (k x) a b).contMDiffAt hU).prodMk_space (hp b))
  exact ((hm 0).add (hm 1)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
    simp [mulVec, dotProduct, Fin.sum_univ_two])

/-- Clifford multiplication by a smooth vector field carries smooth positive spinors to smooth
negative spinors. -/
theorem clifford_mem_minusSections {V : (x : M) → TangentSpace (𝓡 4) x}
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) M))
    {ψ : M → Fin 2 → ℂ} (hψ : ψ ∈ S.plusSections) :
    (fun x => S.clifford (S.indexAt x) x (V x) *ᵥ ψ x) ∈ S.minusSections := fun i => by
  have h : ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun x => S.clifford i x (V x) *ᵥ S.plusCoord i ψ x) (S.baseSet i) := by
    refine contMDiffOn_pi_space.2 fun a => ?_
    have hc : ∀ b : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => S.clifford i x (V x) a b)
        (S.baseSet i) := fun b =>
      (S.contMDiffOn_clifford i a b).comp hV.contMDiffOn fun x hx => hx
    have hp : ∀ b : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => S.plusCoord i ψ x b)
        (S.baseSet i) := fun b => contMDiffOn_pi_space.1 (hψ i) b
    exact ((contMDiffOn_mul (hc 0) (hp 0)).add (contMDiffOn_mul (hc 1) (hp 1))).congr fun x _ => by
      simp [mulVec, dotProduct, Fin.sum_univ_two]
  refine h.congr fun x hx => ?_
  rw [minusCoord, plusCoord, mulVec_mulVec, mulVec_mulVec,
    S.clifford_coordChange i _ x ⟨hx, S.mem_baseSet_at x⟩ (V x)]

/-- Twisting a structure by the transition functions of a Hermitian line bundle gives a
structure, with the transition matrices of both spinor bundles multiplied by them. -/
theorem exists_twist (c : S.Index → S.Index → M → ℂ)
    (hc : ∀ i j, ∀ x ∈ S.baseSet i ∩ S.baseSet j, (starRingEnd ℂ) (c i j x) * c i j x = 1)
    (hm : ∀ i j k, ∀ x ∈ S.baseSet i ∩ S.baseSet j ∩ S.baseSet k,
      c i j x * c j k x = c i k x)
    (hs : ∀ i j, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (c i j) (S.baseSet i ∩ S.baseSet j)) :
    ∃ (T : SpincStructureFour g o) (e : T.Index ≃ S.Index),
      (∀ i, T.baseSet i = S.baseSet (e i)) ∧
        ∀ i j x, T.coordPlus i j x = c (e i) (e j) x • S.coordPlus (e i) (e j) x ∧
          T.coordMinus i j x = c (e i) (e j) x • S.coordMinus (e i) (e j) x := by
  have hu : ∀ (z : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ), (starRingEnd ℂ) z * z = 1 →
      A ∈ unitaryGroup (Fin 2) ℂ → z • A ∈ unitaryGroup (Fin 2) ℂ := fun z A hz hA => by
    rw [mem_unitaryGroup_iff'] at hA ⊢
    rw [star_smul, smul_mul_smul_comm, hA]
    simp [hz]
  exact ⟨{
    Index := S.Index
    baseSet := S.baseSet
    isOpen_baseSet := S.isOpen_baseSet
    indexAt := S.indexAt
    mem_baseSet_at := S.mem_baseSet_at
    coordPlus := fun i j x => c i j x • S.coordPlus i j x
    coordMinus := fun i j x => c i j x • S.coordMinus i j x
    coordPlus_mem_unitaryGroup := fun i j x hx =>
      hu _ _ (hc i j x hx) (S.coordPlus_mem_unitaryGroup i j x hx)
    coordMinus_mem_unitaryGroup := fun i j x hx =>
      hu _ _ (hc i j x hx) (S.coordMinus_mem_unitaryGroup i j x hx)
    coordPlus_mul := fun i j k x hx => by
      rw [smul_mul_smul_comm, hm i j k x hx, S.coordPlus_mul i j k x hx]
    coordMinus_mul := fun i j k x hx => by
      rw [smul_mul_smul_comm, hm i j k x hx, S.coordMinus_mul i j k x hx]
    contMDiffOn_coordPlus := fun i j a b =>
      contMDiffOn_mul (hs i j) (S.contMDiffOn_coordPlus i j a b)
    contMDiffOn_coordMinus := fun i j a b =>
      contMDiffOn_mul (hs i j) (S.contMDiffOn_coordMinus i j a b)
    clifford := S.clifford
    contMDiffOn_clifford := S.contMDiffOn_clifford
    clifford_coordChange := fun i j x hx v => by
      rw [mul_smul_comm, smul_mul_assoc, S.clifford_coordChange i j x hx v]
    conjTranspose_clifford_mul := S.conjTranspose_clifford_mul
    clifford_orientation := S.clifford_orientation }, Equiv.refl _, fun _ => rfl,
    fun _ _ _ => ⟨rfl, rfl⟩⟩

end General

section Torus

/-- In the frame winding once round the first circle the constant spinor `(1, 0)` has the
conjugate winding as coordinate, on `S⁺` alone. -/
theorem twoFrameTorus_coord (x : FlatTorus 4) :
    twoFrameTorus.plusCoord true (fun _ => ![(1 : ℂ), 0]) x =
        ![(starRingEnd ℂ) (FlatTorus.winding 0 x), 0] ∧
      twoFrameTorus.minusCoord true (fun _ => ![(1 : ℂ), 0]) x = ![1, 0] := by
  constructor <;> ext a <;> fin_cases a <;>
    simp [plusCoord, minusCoord, twoFrameTorus, frameTwist, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply]

/-- Constant spinors are smooth sections of the torus read in two frames. -/
theorem const_mem_twoFrameTorus (c : Fin 2 → ℂ) :
    (fun _ => c) ∈ twoFrameTorus.plusSections ∧ (fun _ => c) ∈ twoFrameTorus.minusSections := by
  constructor
  · refine mem_plusSections_of_forall _ (fun _ => false) (fun x => mem_univ x) fun x =>
      (contMDiffAt_const (c := c)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    ext a
    fin_cases a <;> simp [plusCoord, twoFrameTorus, frameTwist, mulVec, dotProduct,
      Fin.sum_univ_two]
  · refine mem_minusSections_of_forall _ (fun _ => false) (fun x => mem_univ x) fun x =>
      (contMDiffAt_const (c := c)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    exact one_mulVec c

/-- The flat torus has a spin-c structure. -/
theorem nonempty_spincStructureFour :
    Nonempty (SpincStructureFour (FlatTorus.metric 4) (FlatTorus.orientation 4)) :=
  ⟨flatTorus⟩

/-- In the product structure the first basis vector acts by `1` and the second by `diag(i, -i)`. -/
theorem flatTorus_clifford_single (x : FlatTorus 4) :
    flatTorus.clifford () x (EuclideanSpace.single 0 1) = 1 ∧
      flatTorus.clifford () x (EuclideanSpace.single 1 1) = !![Complex.I, 0; 0, -Complex.I] := by
  show flatMatrix (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) = 1 ∧
    flatMatrix (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) = _
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [flatMatrix_apply]

/-- The quaternion matrices do not fit the opposite orientation. -/
theorem clifford_ne_flatMatrix_of_reversed
    (S : SpincStructureFour (FlatTorus.metric 4) (-FlatTorus.orientation 4)) (i : S.Index)
    (x : FlatTorus 4) (hx : x ∈ S.baseSet i) : S.clifford i x ≠ flatMatrix := by
  intro h
  have key : ∀ b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)),
      (∀ k l, inner ℝ (b k) (b l) = if k = l then (1 : ℝ) else 0) →
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (-FlatTorus.orientation 4).toFun x →
      (flatMatrix (b 0))ᴴ * flatMatrix (b 1) * (flatMatrix (b 2))ᴴ * flatMatrix (b 3) = -1 :=
    fun b hb ho => by
      have h' := S.clifford_orientation i x hx b hb ho
      rwa [h] at h'
  set e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    e.unitsSMul fun k => if k = 0 then -1 else 1
  have hbk : ∀ k, b k = (if k = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single k (1 : ℝ) :=
    fun k => by
      show (e.unitsSMul _) k = _
      rw [Basis.unitsSMul_apply]
      fin_cases k <;> simp [e, Units.smul_def]
  have hb : ∀ k l, inner ℝ (b k) (b l) = if k = l then (1 : ℝ) else 0 := fun k l => by
    rw [hbk, hbk, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
    fin_cases k <;> fin_cases l <;> simp
  have hor : (FlatTorus.orientation 4).toFun x = _root_.Orientation.reindex ℝ _
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm) e.orientation := rfl
  have hneg : b.orientation = -e.orientation := by
    have hb0 : b = e.unitsSMul (Function.update 1 0 (-1)) := by
      refine congrArg e.unitsSMul (funext fun k => ?_)
      by_cases hk : k = 0 <;> simp [hk]
    rw [hb0]
    exact Basis.orientation_neg_single e 0
  have h1 := key b hb (((Basis.orientation_reindex b _).trans
    ((congrArg (_root_.Orientation.reindex ℝ _ _) hneg).trans
      (_root_.Orientation.reindex_neg _ _))).trans
    (congrArg (fun t => -t) hor.symm))
  rw [flatMatrix_prod b] at h1
  have hd : (Matrix.of fun i k => b k i).det = -1 := by
    simp [hbk, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  rw [hd] at h1
  simp [hb] at h1
  have h2 := congrFun (congrFun h1 0) 0
  norm_num [Matrix.neg_apply] at h2

/-- A spinor family that is `(1, 0)` at one point and zero elsewhere is no smooth section. -/
theorem indicator_not_mem_sections :
    (Set.indicator {(0 : FlatTorus 4)} fun _ => ![(1 : ℂ), 0]) ∉ flatTorus.plusSections ∧
      (Set.indicator {(0 : FlatTorus 4)} fun _ => ![(1 : ℂ), 0]) ∉ flatTorus.minusSections := by
  have hne : ¬ IsOpen ({0} : Set (FlatTorus 4)) := by
    intro h
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (h.preimage FlatTorus.continuous_proj) 0
      FlatTorus.proj_zero
    have ht : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hmem : EuclideanSpace.single (0 : Fin 4) (min (ε / 2) (1 / 2)) ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos ht]
      exact (min_le_left _ _).trans_lt (by linarith)
    have h0 : ((min (ε / 2) (1 / 2) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have h5 : FlatTorus.proj (EuclideanSpace.single (0 : Fin 4) (min (ε / 2) (1 / 2))) =
          (0 : FlatTorus 4) := hball hmem
      have h6 := congrFun h5 0
      show ((min (ε / 2) (1 / 2) : ℝ) : AddCircle (1 : ℝ)) = (0 : UnitAddTorus (Fin 4)) 0
      rw [← show (EuclideanSpace.single (0 : Fin 4) (min (ε / 2) (1 / 2))) 0 = min (ε / 2) (1 / 2)
        from by simp]
      exact h6
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h0
    rw [zsmul_one] at hn
    have h1 : (0 : ℝ) < n := hn ▸ ht
    have h2 : (n : ℝ) < 1 := hn ▸ (min_le_right _ _).trans_lt (by norm_num)
    have h3 : 0 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    omega
  have key : ∀ ψ : FlatTorus 4 → Fin 2 → ℂ, Continuous ψ →
      ψ ≠ Set.indicator {(0 : FlatTorus 4)} fun _ => ![(1 : ℂ), 0] := by
    intro ψ hψ he
    refine hne ?_
    convert isOpen_ne.preimage ((continuous_apply (0 : Fin 2)).comp hψ) (t := {c | c ≠ 0})
    ext y
    by_cases hy : y = 0 <;> simp [he, hy]
  constructor <;> intro h <;>
    exact key _ (continuousOn_univ.1 ((h ()).continuousOn.congr fun x _ =>
      (one_mulVec _).symm)) rfl

/-- Constant spinors are smooth sections of the product structure. -/
theorem const_mem_sections (c : Fin 2 → ℂ) :
    (fun _ => c) ∈ flatTorus.plusSections ∧ (fun _ => c) ∈ flatTorus.minusSections :=
  ⟨const_mem_plusSections c, fun _ => contMDiffOn_const.congr fun _ _ => one_mulVec c⟩

end Torus

end Manifold.SpincFourTests
