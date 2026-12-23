/-
Parameters of the simplices of spaces of conically smooth open embeddings.
-/
import Canon.Topology.Stratified.Conical.Basics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Parameters of extended simplices

A simplex of a space of conically smooth open embeddings has its parameters in `ℝ^n`, read by
barycentric coordinates as the hyperplane of `ℝ^{n+1}` where these sum to one.  The standard
simplex is compact and convex, and affine maps between the parameters are given by the images of
the vertices.  A smooth map takes all parameters into the standard simplex and keeps each
hyperplane of a face, and, for a horn, a smooth map fixes the hyperplanes of the horn and pushes
the standard simplex into any neighbourhood of the horn in it.

## Main definitions

* `Topology.paramSimplex n`: the standard simplex among the parameters.
* `Topology.affineParam w`: the affine map with the given images of the vertices.

## Main results

* `Topology.exists_collapse_param`: smooth collapse onto the standard simplex.
* `Topology.exists_push_param`: smooth push of the standard simplex towards a horn.
-/

open Set
open scoped Topology

noncomputable section

namespace Topology

variable {l m n : ℕ}

/-- The standard simplex among the parameters of an extended simplex. -/
def paramSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {t | ∀ a, 0 ≤ barycentric t a}

/-- The coordinates after the first are the parameters. -/
theorem barycentric_succ (t : Fin n → ℝ) (i : Fin n) : barycentric t i.succ = t i :=
  rfl

/-- Parameters are determined by their barycentric coordinates. -/
theorem barycentric_injective : Function.Injective (barycentric (p := n)) := fun t t' h =>
  funext fun i => congrFun h i.succ

/-- The barycentric coordinates depend smoothly on the parameters. -/
theorem contDiff_barycentric (a : Fin (n + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) fun t : Fin n → ℝ => barycentric t a := by
  induction a using Fin.cases with
  | zero => exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
  | succ i => exact contDiff_apply ℝ ℝ i

/-- A point with prescribed barycentric coordinates. -/
theorem barycentric_tail {b : Fin (n + 1) → ℝ} (hb : ∑ a, b a = 1) :
    barycentric (fun i => b i.succ) = b := by
  funext a
  induction a using Fin.cases with
  | succ i => rfl
  | zero =>
    rw [Fin.sum_univ_succ] at hb
    change 1 - ∑ i : Fin n, b i.succ = b 0
    linarith

/-- The standard simplex among the parameters is compact. -/
theorem isCompact_paramSimplex (n : ℕ) : IsCompact (paramSimplex n) := by
  have hc : Continuous fun b : Fin (n + 1) → ℝ => fun i : Fin n => b i.succ :=
    continuous_pi fun i => continuous_apply _
  refine (congrArg IsCompact ?_).mpr ((isCompact_stdSimplex ℝ (Fin (n + 1))).image hc)
  ext t
  refine ⟨fun ht => ⟨barycentric t, ⟨ht, sum_barycentric t⟩, rfl⟩, ?_⟩
  rintro ⟨b, ⟨h₀, h₁⟩, rfl⟩ a
  rw [barycentric_tail h₁]
  exact h₀ a

/-- The standard simplex among the parameters is convex. -/
theorem convex_paramSimplex (n : ℕ) : Convex ℝ (paramSimplex n) := by
  intro s hs t ht a b ha hb hab c
  have e : barycentric (a • s + b • t) c = a * barycentric s c + b * barycentric t c := by
    induction c using Fin.cases with
    | succ i => simp [barycentric_succ]
    | zero =>
      change 1 - ∑ i, (a • s + b • t) i = a * (1 - ∑ i, s i) + b * (1 - ∑ i, t i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      linear_combination -hab
  rw [e]
  exact add_nonneg (mul_nonneg ha (hs c)) (mul_nonneg hb (ht c))

/-- A convex combination of parameters on the hyperplane of a face lies on it. -/
theorem barycentric_segment {s t : Fin n → ℝ} {c : Fin (n + 1)} (hs : barycentric s c = 0)
    (ht : barycentric t c = 0) (r : ℝ) : barycentric (s + r • (t - s)) c = 0 := by
  induction c using Fin.cases with
  | succ i =>
    rw [barycentric_succ] at hs ht ⊢
    simp [hs, ht]
  | zero =>
    change 1 - ∑ i, (s + r • (t - s)) i = 0
    change 1 - ∑ i, s i = 0 at hs
    change 1 - ∑ i, t i = 0 at ht
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    linear_combination (1 - r) * hs + r * ht

/-- The affine map of parameters with the given images of the vertices, in barycentric
coordinates. -/
def affineParam (w : Fin (m + 1) → Fin (n + 1) → ℝ) (t : Fin m → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, barycentric t j * w j i.succ

/-- The barycentric coordinates of an affine combination. -/
theorem barycentric_affineParam {w : Fin (m + 1) → Fin (n + 1) → ℝ}
    (hw : ∀ j, ∑ a, w j a = 1) (t : Fin m → ℝ) (a : Fin (n + 1)) :
    barycentric (affineParam w t) a = ∑ j, barycentric t j * w j a := by
  refine congrFun (barycentric_tail (b := fun a => ∑ j, barycentric t j * w j a) ?_) a
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hw, sum_barycentric]

/-- Affine maps of parameters are smooth. -/
theorem contDiff_affineParam (w : Fin (m + 1) → Fin (n + 1) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (affineParam w) :=
  contDiff_pi.2 fun _ => ContDiff.sum fun j _ => (contDiff_barycentric j).mul contDiff_const

/-- An affine map with vertices in the standard simplex keeps the standard simplices. -/
theorem affineParam_mem {w : Fin (m + 1) → Fin (n + 1) → ℝ}
    (hw : ∀ j, w j ∈ stdSimplex ℝ (Fin (n + 1))) {t : Fin m → ℝ} (ht : t ∈ paramSimplex m) :
    affineParam w t ∈ paramSimplex n := fun a => by
  rw [barycentric_affineParam fun j => (hw j).2]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (ht j) ((hw j).1 a)

/-- Affine maps of parameters compose. -/
theorem affineParam_affineParam {w : Fin (m + 1) → Fin (n + 1) → ℝ}
    {v : Fin (l + 1) → Fin (m + 1) → ℝ} (hv : ∀ j, ∑ a, v j a = 1) (t : Fin l → ℝ) :
    affineParam w (affineParam v t) = affineParam (fun j a => ∑ k, v j k * w k a) t := by
  funext i
  simp only [affineParam, barycentric_affineParam hv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc ..

/-- The maps of extended simplices are affine maps with vertices sent to vertices. -/
theorem simplexMap_eq_affineParam (θ : Fin (m + 1) → Fin (n + 1)) :
    simplexMap θ = affineParam fun j => Pi.single (θ j) 1 := by
  funext t i
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : θ j = i.succ
  · simp [h]
  · simp [h, Ne.symm h]

/-- The maps of extended simplices keep the standard simplices. -/
theorem simplexMap_mem (θ : Fin (m + 1) → Fin (n + 1)) {t : Fin m → ℝ}
    (ht : t ∈ paramSimplex m) : simplexMap θ t ∈ paramSimplex n := by
  rw [simplexMap_eq_affineParam]
  exact affineParam_mem (fun j => single_mem_stdSimplex ℝ _) ht

/-- A coordinate outside the image of a map of vertices vanishes. -/
theorem barycentric_simplexMap_eq_zero {θ : Fin (m + 1) → Fin (n + 1)} {a : Fin (n + 1)}
    (ha : ∀ j, θ j ≠ a) (t : Fin m → ℝ) : barycentric (simplexMap θ t) a = 0 := by
  rw [barycentric_simplexMap]
  exact Finset.sum_eq_zero fun j _ => if_neg (ha j)

/-- A point of the hyperplane of a facet comes from the parameters of that facet. -/
theorem exists_simplexMap_succAbove {a : Fin (n + 2)} {t : Fin (n + 1) → ℝ}
    (ht : barycentric t a = 0) : ∃ s, simplexMap a.succAbove s = t := by
  have hsum : ∑ j, barycentric t (a.succAbove j) = 1 := by
    have := sum_barycentric t
    rwa [Fin.sum_univ_succAbove _ a, ht, zero_add] at this
  refine ⟨fun i => barycentric t (a.succAbove i.succ), barycentric_injective (funext fun c => ?_)⟩
  rw [barycentric_simplexMap]
  simp only [barycentric_tail (b := fun j => barycentric t (a.succAbove j)) hsum]
  rcases eq_or_ne c a with rfl | hc
  · simp [ht]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc
    simp

/-- The point of parameters with only the first coordinate is the constant map of vertices. -/
theorem simplexMap_const (a : Fin (n + 1)) (t : Fin m → ℝ) :
    barycentric (simplexMap (fun _ => a) t) = Pi.single a 1 := by
  funext c
  rw [barycentric_simplexMap]
  rcases eq_or_ne a c with rfl | hc
  · simp [sum_barycentric]
  · simp [hc, Ne.symm hc]

/-- A smooth map takes all parameters into the standard simplex and keeps the hyperplane of each
face. -/
theorem exists_collapse_param (n : ℕ) :
    ∃ ρ : (Fin n → ℝ) → Fin n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ t, ρ t ∈ paramSimplex n) ∧
      ∀ t a, barycentric t a = 0 → barycentric (ρ t) a = 0 := by
  let g : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun t a => expNegInvGlue (barycentric t a)
  have hpos : ∀ t, 0 < ∑ a, g t a := fun t => by
    obtain ⟨a, ha⟩ : ∃ a, 0 < barycentric t a := by
      by_contra h
      simp only [not_exists, not_lt] at h
      linarith [sum_barycentric t, Finset.sum_nonpos fun a (_ : a ∈ Finset.univ) => h a]
    exact Finset.sum_pos' (fun b _ => expNegInvGlue.nonneg _)
      ⟨a, Finset.mem_univ a, expNegInvGlue.pos_of_pos ha⟩
  have hg : ∀ a, ContDiff ℝ (⊤ : ℕ∞) fun t => g t a := fun a =>
    expNegInvGlue.contDiff.comp (contDiff_barycentric a)
  have hbary : ∀ t a, barycentric (fun i : Fin n => g t i.succ / ∑ a, g t a) a =
      g t a / ∑ a, g t a := fun t a =>
    congrFun (barycentric_tail (b := fun a => g t a / ∑ a, g t a)
      (by rw [← Finset.sum_div, div_self (hpos t).ne'])) a
  refine ⟨fun t i => g t i.succ / ∑ a, g t a, contDiff_pi.2 fun i =>
    (hg i.succ).div (ContDiff.sum fun a _ => hg a) fun t => (hpos t).ne', fun t a => ?_,
    fun t a ha => ?_⟩
  · rw [hbary]
    exact div_nonneg (expNegInvGlue.nonneg _) (hpos t).le
  · rw [hbary]
    simp [g, ha, expNegInvGlue.zero_of_nonpos le_rfl]

/-- A smooth map fixes the hyperplanes of a horn and pushes the standard simplex into a
neighbourhood of the horn in it. -/
theorem exists_push_param {k : Fin (n + 2)} {O : Set (Fin (n + 1) → ℝ)} (hO : IsOpen O)
    (hhorn : ∀ t ∈ paramSimplex (n + 1), ∀ a ≠ k, barycentric t a = 0 → t ∈ O) :
    ∃ ρ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧
      (∀ t a, a ≠ k → barycentric t a = 0 → ρ t = t) ∧
      MapsTo ρ (paramSimplex (n + 1)) O := by
  classical
  let v : Fin (n + 1) → ℝ := simplexMap (fun _ : Fin 1 => k) 0
  let P : (Fin (n + 1) → ℝ) → ℝ := fun t => ∏ a ∈ Finset.univ.erase k, barycentric t a
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := contDiff_prod fun a _ => contDiff_barycentric a
  have hvbar : barycentric v = Pi.single k 1 := simplexMap_const k _
  have hv : v ∈ paramSimplex (n + 1) := fun a => by
    rw [hvbar]
    exact (single_mem_stdSimplex ℝ k).1 a
  have hvO : v ∈ O := by
    obtain ⟨a, ha⟩ := exists_ne k
    exact hhorn v hv a ha (by rw [hvbar, Pi.single_eq_of_ne ha])
  -- combinations with the vertex that come close to the horn lie in the neighbourhood
  let L : (Fin (n + 1) → ℝ) × ℝ → Fin (n + 1) → ℝ := fun p => v + p.2 • (p.1 - v)
  have hL : Continuous L :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  let B : Set ((Fin (n + 1) → ℝ) × ℝ) := (paramSimplex (n + 1) ×ˢ Icc 0 1) \ L ⁻¹' O
  have hB : IsCompact B :=
    ((isCompact_paramSimplex _).prod isCompact_Icc).diff (hO.preimage hL)
  have hBpos : ∀ p ∈ B, 0 < P p.1 := fun p hp => by
    refine Finset.prod_pos fun a ha => (hp.1.1 a).lt_of_ne' fun h0 => hp.2 ?_
    have hak := Finset.ne_of_mem_erase ha
    exact hhorn _ ((convex_paramSimplex _).add_smul_sub_mem hv hp.1.1 hp.1.2) a hak
      (barycentric_segment (by rw [hvbar, Pi.single_eq_of_ne hak]) h0 _)
  obtain ⟨η, hη, hηB⟩ : ∃ η > 0, ∀ p ∈ B, η ≤ P p.1 := by
    obtain ⟨η, hη, h⟩ := hB.exists_forall_le'
      (hP.continuous.comp continuous_fst).continuousOn hBpos
    exact ⟨η, hη, h⟩
  let lam : (Fin (n + 1) → ℝ) → ℝ := fun t => 1 - Real.smoothTransition (P t / η)
  have hquot : ContDiff ℝ (⊤ : ℕ∞) fun t => P t / η := hP.div_const η
  have hlam : ContDiff ℝ (⊤ : ℕ∞) lam :=
    ContDiff.sub (f := fun _ => (1 : ℝ)) contDiff_const
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hquot)
  have hdiff : ContDiff ℝ (⊤ : ℕ∞) fun t : Fin (n + 1) → ℝ => t - v :=
    ContDiff.sub (f := fun t => t) contDiff_id contDiff_const
  have hρ : ContDiff ℝ (⊤ : ℕ∞) fun t => v + lam t • (t - v) :=
    ContDiff.add (f := fun _ => v) contDiff_const (hlam.smul hdiff)
  refine ⟨fun t => v + lam t • (t - v), hρ, fun t a ha h0 => ?_, fun t ht => ?_⟩
  · have hPt : P t = 0 := Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩) h0
    simp [lam, hPt, Real.smoothTransition.zero]
  · by_cases hp : (t, lam t) ∈ B
    · have hle : η ≤ P t := hηB (t, lam t) hp
      have hq : 1 ≤ P t / η := (one_le_div₀ hη).2 hle
      have h1 : lam t = 0 := sub_eq_zero.2 (Real.smoothTransition.one_of_one_le hq).symm
      change v + lam t • (t - v) ∈ O
      rw [h1, zero_smul, add_zero]
      exact hvO
    · by_contra h
      exact hp ⟨⟨ht, sub_nonneg.2 (Real.smoothTransition.le_one _),
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩, h⟩

end Topology
