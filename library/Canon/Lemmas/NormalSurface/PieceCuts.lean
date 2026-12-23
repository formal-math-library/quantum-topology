/-
Normal discs cut the tetrahedron into balls.
-/
import Canon.Lemmas.Topology.ConvexCuts
import Canon.NormalSurface.Gluing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Normal discs as cuts

The tetrahedron, in the coordinates of its first three vertices, is a convex body, and a normal
disc is the image of a hyperplane section under a homeomorphism which keeps the boundary.  So it
is a squeezable cut in the sense of `BallCut.IsGoodCut`.

## Main results

* `NormalSurface.isBallPair_tetrahedron`: the tetrahedron is a ball.
* `NormalSurface.IsNormalDisc.isGoodCut`: a normal disc is a squeezable cut.
-/

open Set Metric Topology

namespace NormalSurface

/-- The boundary of the tetrahedron. -/
def simplexBoundary : Set (stdSimplex ℝ (Fin 4)) := {x | ∃ a, (x : Fin 4 → ℝ) a = 0}

/-- The tetrahedron in the coordinates of its first three vertices. -/
def coordBody : Set (Fin 3 → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

/-- The coordinate body is convex and compact, and its interior is cut out strictly. -/
theorem coordBody_properties : Convex ℝ coordBody ∧ IsCompact coordBody ∧
    interior coordBody = {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} := by
  have hsum : Continuous fun u : Fin 3 → ℝ => ∑ i, u i := by fun_prop
  have heq : coordBody = (⋂ i, (fun u : Fin 3 → ℝ => u i) ⁻¹' Ici 0) ∩
      (fun u => ∑ i, u i) ⁻¹' Iic 1 := by
    ext u
    simp [coordBody]
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith
  · refine (isCompact_univ_pi fun _ : Fin 3 =>
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      (heq ▸ (isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)).inter
        (isClosed_Iic.preimage hsum)) fun u hu i _ =>
      ⟨hu.1 i, (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2⟩
  · let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
    have hL : ⇑L = fun u => ∑ i, u i := by ext u; simp [L]
    have hLs : Function.Surjective L := fun y => ⟨Pi.single 0 y, by simp [hL]⟩
    have h1 := (L.isOpenMap hLs).preimage_interior_eq_interior_preimage L.continuous (Iic (1 : ℝ))
    rw [interior_Iic, hL] at h1
    rw [heq, interior_inter, interior_iInter_of_finite, ← h1]
    simp only [← (isOpenMap_eval _).preimage_interior_eq_interior_preimage (continuous_apply _),
      interior_Ici]
    ext u
    simp

/-- The coordinates of the tetrahedron. -/
theorem exists_coordBody_homeomorph : ∃ e : coordBody ≃ₜ stdSimplex ℝ (Fin 4),
    (∀ u : coordBody, (u : Fin 3 → ℝ) ∈ frontier coordBody ↔ e u ∈ simplexBoundary) ∧
      ∀ (c : Fin 4 → ℝ) (u : coordBody),
        affineValue c (e u) = c 3 + ∑ i : Fin 3, (c i.castSucc - c 3) * (u : Fin 3 → ℝ) i := by
  obtain ⟨hconv, hcomp, hint⟩ := coordBody_properties
  let v : (Fin 3 → ℝ) → Fin 4 → ℝ := fun u => Fin.snoc u (1 - ∑ i, u i)
  have hv : ∀ u ∈ coordBody, v u ∈ stdSimplex ℝ (Fin 4) := fun u hu => by
    refine ⟨fun a => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) a
      · simp only [v, Fin.snoc_last]
        linarith [hu.2]
      · simp only [v, Fin.snoc_castSucc]
        exact hu.1 i
    · show ∑ a, v u a = 1
      rw [Fin.sum_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      ring
  let e : coordBody ≃ₜ stdSimplex ℝ (Fin 4) :=
    { toFun := fun u => ⟨v u, hv u u.2⟩
      invFun := fun x => ⟨fun i => x.1 i.castSucc, fun i => x.2.1 _, by
        have h : ∑ a, x.1 a = 1 := x.2.2
        rw [Fin.sum_univ_castSucc] at h
        linarith [x.2.1 (Fin.last 3)]⟩
      left_inv := fun u => Subtype.ext <| funext fun i => by
        show v u i.castSucc = _
        simp [v]
      right_inv := fun x => Subtype.ext <| funext fun a => by
        show v (fun i => x.1 i.castSucc) a = x.1 a
        have h : ∑ a, x.1 a = 1 := x.2.2
        rw [Fin.sum_univ_castSucc] at h
        refine Fin.lastCases ?_ (fun i => ?_) a
        · simp only [v, Fin.snoc_last]
          linarith
        · simp [v]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact Continuous.finSnoc (by fun_prop) (by fun_prop)
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_subtype_val) _ }
  refine ⟨e, fun u => ?_, fun c u => ?_⟩
  · rw [hcomp.isClosed.frontier_eq, hint, mem_sdiff, mem_ofPred_eq]
    show _ ↔ ∃ a, v u a = 0
    rw [Fin.exists_fin_succ' (P := fun a => v u a = 0)]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
    constructor
    · rintro ⟨-, h⟩
      by_contra hne
      push Not at hne
      exact h ⟨fun i => (u.2.1 i).lt_of_ne (Ne.symm (hne.1 i)),
        u.2.2.lt_of_ne fun h1 => hne.2 (by linarith)⟩
    · rintro (⟨i, hi⟩ | hi)
      exacts [⟨u.2, fun h => (h.1 i).ne' hi⟩, ⟨u.2, fun h => by linarith [h.2]⟩]
  · show ∑ a, c a * v u a = _
    rw [Fin.sum_univ_castSucc]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_three]
    rw [show Fin.last 3 = (3 : Fin 4) from rfl]
    ring

/-- The tetrahedron is a ball. -/
theorem isBallPair_tetrahedron :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (univ : Set (stdSimplex ℝ (Fin 4)))
      simplexBoundary := by
  obtain ⟨hconv, hcomp, hint⟩ := coordBody_properties
  obtain ⟨e, he, -⟩ := exists_coordBody_homeomorph
  have h := (BallCut.isBallPair_convex (E := EuclideanSpace ℝ (Fin 3)) (by simp) hconv hcomp
    (hint ▸ ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num [Fin.sum_univ_three]⟩) subset_rfl
    (T := frontier coordBody) fun x _ => Iff.rfl).image e
  rwa [show e '' (Subtype.val ⁻¹' coordBody) = univ by simp [Subtype.coe_preimage_self],
    show e '' (Subtype.val ⁻¹' frontier coordBody) = simplexBoundary by
      rw [show (Subtype.val ⁻¹' frontier coordBody : Set coordBody) = e ⁻¹' simplexBoundary from
        Set.ext he, image_preimage_eq _ e.surjective]] at h

/-- A face-preserving homeomorphism keeps the boundary. -/
theorem IsFacePreserving.image_simplexBoundary {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (hφ : IsFacePreserving φ) : φ '' simplexBoundary = simplexBoundary := by
  have h : φ ⁻¹' simplexBoundary = simplexBoundary :=
    Set.ext fun x => exists_congr fun a => hφ x a
  conv_lhs => rw [← h]
  exact image_preimage_eq _ φ.surjective

/-- A normal disc is a squeezable cut. -/
theorem IsNormalDisc.isGoodCut {D : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalDisc D) :
    BallCut.IsGoodCut (EuclideanSpace ℝ (Fin 3)) ℂ simplexBoundary D := by
  obtain ⟨φ, c, hφ, -, ⟨a, ha⟩, ⟨b, hb⟩, rfl⟩ := h
  obtain ⟨hconv, hcomp, hint⟩ := coordBody_properties
  obtain ⟨e, he, hec⟩ := exists_coordBody_homeomorph
  let f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (c 3) +
    (∑ i : Fin 3, (c i.castSucc - c 3) • LinearMap.proj i).toAffineMap
  have hf : ∀ u : coordBody, f u = affineValue c (e u) := fun u => by
    rw [hec]
    simp [f]
  have hcorner : ∀ k, ∃ u ∈ coordBody, f u = c k := fun k => by
    refine ⟨_, (e.symm ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩).2, ?_⟩
    rw [hf, e.apply_symm_apply]
    simp [affineValue, Pi.single_apply]
  obtain ⟨ua, hua, hfa⟩ := hcorner a
  obtain ⟨ub, hub, hfb⟩ := hcorner b
  have hgood := BallCut.isGoodCut_hyperplane (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ)
    (f := f) (K := coordBody) (by simp) (by simp [Complex.finrank_real_complex]) hconv hcomp
    (hint ▸ ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num [Fin.sum_univ_three]⟩)
    ⟨ua, hua, hfa ▸ ha⟩ ⟨ub, hub, hfb ▸ hb⟩
  have h1 := hgood.image e (S' := simplexBoundary) (by
    rw [show (Subtype.val ⁻¹' frontier coordBody : Set coordBody) = e ⁻¹' simplexBoundary from
      Set.ext he, image_preimage_eq _ e.surjective])
  rw [show {x : coordBody | f x = 0} = e ⁻¹' {y | affineValue c y = 0} from
    Set.ext fun u => by simp [hf], image_preimage_eq _ e.surjective] at h1
  exact h1.image φ hφ.image_simplexBoundary

end NormalSurface
