/-
A zero-free function on the boundary with a given integral cocycle of roots.
-/
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.RootCocycle
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Roots of an integral cocycle

An integral cocycle on the edges of the boundary triangles is the winding of a zero-free function
on the boundary: the exponential of `2 π i` times the values from one vertex of the carrier,
weighted by the barycentric coordinates. Its reduction mod 2 is then a root cocycle.

## Main results

* `NormalSurfaces.Haken.exists_isRootCocycle_of_intCocycle`.
-/

open Set Canon Complex

namespace NormalSurfaces.Haken

variable {m : ℕ} (n : Fin m → Fin m → ℤ)

/-- The phase of a point seen from a label. -/
noncomputable def phase (a : Fin m) (x : Fin m → ℝ) : ℂ := ∑ v, (x v : ℂ) * (n a v : ℂ)

open Classical in
/-- The function of an integral cocycle. -/
noncomputable def windingFun (x : Fin m → ℝ) : ℂ :=
  if h : ∃ a, x a ≠ 0 then exp (2 * Real.pi * I * phase n h.choose x) else 1

/-- The function has no zero. -/
theorem windingFun_ne_zero (x : Fin m → ℝ) : windingFun n x ≠ 0 := by
  unfold windingFun
  split_ifs
  exacts [exp_ne_zero _, one_ne_zero]

variable {n}

/-- On a triangle of the cocycle the function is seen from any of its labels. -/
theorem windingFun_eq {F : Finset (Fin m)}
    (hn : ∀ a ∈ F, ∀ b ∈ F, ∀ d ∈ F, n a b + n b d = n a d) {a : Fin m} (ha : a ∈ F)
    {x : Fin m → ℝ} (hx : x ∈ closedSimplex F) :
    windingFun n x = exp (2 * Real.pi * I * phase n a x) := by
  have hex : ∃ b, x b ≠ 0 := by
    by_contra! h
    exact zero_ne_one ((Finset.sum_eq_zero fun b _ => h b).symm.trans hx.1.2)
  rw [windingFun, dif_pos hex]
  set b := hex.choose
  have hb : b ∈ F := by
    by_contra h
    exact hex.choose_spec (hx.2 b h)
  have hphase : phase n a x = (n a b : ℂ) + phase n b x := by
    have h1 : ∑ v, (x v : ℂ) = 1 := by exact_mod_cast hx.1.2
    rw [← one_mul (n a b : ℂ), ← h1, phase, phase, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ F
    · rw [← mul_add, ← Int.cast_add, hn a ha b hb v hv]
    · simp [hx.2 v hv]
  rw [hphase, mul_add, exp_add, show 2 * Real.pi * I * (n a b : ℂ) = (n a b : ℂ) *
    (2 * Real.pi * I) by ring, exp_int_mul_two_pi_mul_I, one_mul]

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}

/-- **An integral cocycle on the boundary has roots**: some zero-free function on the boundary has
its reduction mod 2 as root cocycle. -/
theorem exists_isRootCocycle_of_intCocycle (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (n : Fin T.numVertices → Fin T.numVertices → ℤ)
    (hn : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ∀ d ∈ F,
      n a b + n b d = n a d) :
    ∃ θ : (Fin T.numVertices → ℝ) → ℂ,
      ContinuousOn θ (plBoundary 3 T.geometricComplex.space) ∧
        (∀ x ∈ plBoundary 3 T.geometricComplex.space, θ x ≠ 0) ∧
          T.IsRootCocycle θ fun a b => (n a b : ZMod 2) := by
  classical
  have hcont : ∀ a, Continuous (phase n a) := fun a => by unfold phase; fun_prop
  have hne : ∀ F, T.tetraComplex.IsBoundaryTriangle F → F.Nonempty := fun F hF =>
    Finset.card_pos.1 (by rw [TetraComplex.card_of_mem_triangles hF.1]; omega)
  have hon : ∀ F, T.tetraComplex.IsBoundaryTriangle F →
      ContinuousOn (windingFun n) (closedSimplex F) := fun F hF => by
    obtain ⟨a, ha⟩ := hne F hF
    exact ((continuous_exp.comp (continuous_const.mul (hcont a))).continuousOn).congr fun x hx =>
      windingFun_eq (hn F hF) ha hx
  refine ⟨windingFun n, ?_, fun x _ => windingFun_ne_zero n x, fun _ => 1, fun F hF => ?_⟩
  · refine ContinuousOn.mono ((locallyFinite_of_finite fun F : {F : Finset (Fin T.numVertices) //
      T.tetraComplex.IsBoundaryTriangle F} => closedSimplex F.1).continuousOn_iUnion
      (fun F => by
        rw [← convexHull_map_unitVertex]
        exact (F.1.map unitVertex).finite_toSet.isClosed_convexHull ℝ)
      fun F => hon F.1 F.2) fun x hx => ?_
    obtain ⟨_, ⟨s, hs, rfl⟩, hxs⟩ := exists_face_mem_openFace T.geometricComplex hx.1
    obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset T.finite_faces_geometricComplex hX
      ⟨s, hs, rfl⟩ hxs hx
    obtain ⟨q, hq, huq⟩ := Finset.card_pos.1 (show 0 < ((topFaces T.finite_faces_geometricComplex
      3).filter (u ⊆ ·)).card by
        rw [← TriangleSurface.degree, (TriangleSurface.mem_boundaryTriangles.1 hu).2]
        exact one_pos) |>.imp fun q hq => Finset.mem_filter.1 hq
    obtain ⟨⟨w, -, rfl⟩, -⟩ := (mem_topFaces _).1 hq
    obtain ⟨F, -, rfl⟩ := Finset.subset_map_iff.1 huq
    refine mem_iUnion.2 ⟨⟨F, T.isBoundaryTriangle_iff.2 hu⟩, ?_⟩
    rw [← convexHull_map_unitVertex]
    exact convexHull_mono (Finset.coe_subset.2 hsu) (openFace_subset_convexHull _ hxs)
  obtain ⟨a, ha⟩ := hne F hF
  refine ⟨fun x => exp (Real.pi * I * phase n a x), fun b => (n a b : ZMod 2),
    (continuous_exp.comp (continuous_const.mul (hcont a))).continuousOn, fun x hx => ?_,
    fun b hb => ?_, fun b hb d hd => ?_⟩
  · rw [windingFun_eq (hn F hF) ha hx, ← exp_add]
    congr 1
    ring
  · have : phase n a (unitVertex b) = (n a b : ℂ) := by
      simp [phase, unitVertex_apply, apply_ite (Complex.ofReal), ite_mul]
    simp only []
    rw [this, mul_one, show Real.pi * I * (n a b : ℂ) = (n a b : ℂ) * (Real.pi * I) by ring,
      exp_int_mul, exp_pi_mul_I]
    rcases Int.even_or_odd (n a b) with he | ho
    · rw [he.neg_one_zpow, rootSign, if_pos ((ZMod.intCast_eq_zero_iff_even (n := n a b)).2 he)]
    · rw [ho.neg_one_zpow, rootSign, if_neg fun h =>
        Int.not_even_iff_odd.2 ho ((ZMod.intCast_eq_zero_iff_even (n := n a b)).1 h)]
  · have h := congrArg (fun z : ℤ => (z : ZMod 2)) (hn F hF a ha b hb d hd)
    simp only [Int.cast_add] at h ⊢
    rw [← h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end NormalSurfaces.Haken
