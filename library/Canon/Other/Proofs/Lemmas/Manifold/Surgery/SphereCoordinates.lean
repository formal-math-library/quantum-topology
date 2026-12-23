import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Complex.Norm

/-!
# The three-sphere in two complex coordinates

Maps of pairs of complex numbers that keep the total squared length give maps of the sphere, and
smooth ones give smooth maps.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Complex

namespace Canon

/-- A map into the sphere is smooth on an open set when it is smooth there into `ℝ⁴`. -/
theorem contMDiffOn_toSphere {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : M → SphereThree} {U : Set M} (hU : IsOpen U)
    (h : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (fun x => (g x).1) U) :
    ContMDiffOn I (𝓡 3) ∞ g U := fun x hx => by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  let U' : TopologicalSpace.Opens M := ⟨U, hU⟩
  have h1 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (fun y : U' => (g y).1) := fun y =>
    contMDiffAt_subtype_iff.2 ((h y.1 y.2).contMDiffAt (hU.mem_nhds y.2))
  have h2 : ContMDiff I (𝓡 3) ∞ (fun y : U' => g y) :=
    h1.codRestrict_sphere (fun y : U' => (g y).2)
  exact (contMDiffAt_subtype_iff.1 (h2 ⟨x, hx⟩)).contMDiffWithinAt

namespace SphereThree

/-- The first complex coordinate. -/
def zCoord (q : SphereThree) : ℂ := ⟨q.1 0, q.1 1⟩

/-- The second complex coordinate. -/
def wCoord (q : SphereThree) : ℂ := ⟨q.1 2, q.1 3⟩

/-- A pair of complex numbers as a vector of `ℝ⁴`. -/
def ofPair (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[p.1.re, p.1.im, p.2.re, p.2.im]

lemma ofPair_coords (q : SphereThree) : ofPair (q.zCoord, q.wCoord) = q.1 := by
  ext i; fin_cases i <;> rfl

lemma normSq_coords (q : SphereThree) : normSq q.zCoord + normSq q.wCoord = 1 := by
  simp only [normSq_apply, zCoord, wCoord]
  linarith [sq_sum_eq_one q]

lemma continuous_wCoord : Continuous wCoord := by
  have e : wCoord = fun q : SphereThree => ((q.1 2 : ℝ) : ℂ) + ((q.1 3 : ℝ) : ℂ) * I := by
    funext q; simp [wCoord, Complex.ext_iff]
  rw [e]; fun_prop

lemma isOpen_setOf_wCoord_ne_zero : IsOpen {q : SphereThree | q.wCoord ≠ 0} :=
  isOpen_ne_fun continuous_wCoord continuous_const

open Classical in
/-- The map `(z, w) ↦ (a, b)` of the sphere when the two values have squared lengths summing to
one, extended by the north pole elsewhere. -/
def ofCoordMap (F : ℂ × ℂ → ℂ × ℂ) (q : SphereThree) : SphereThree :=
  if h : normSq (F (q.zCoord, q.wCoord)).1 + normSq (F (q.zCoord, q.wCoord)).2 = 1 then
    mk' (ofPair (F (q.zCoord, q.wCoord))) (by
      simp only [normSq_apply] at h
      simp [ofPair]
      linarith)
  else northPole

lemma coords_ofCoordMap {F : ℂ × ℂ → ℂ × ℂ} {q : SphereThree}
    (h : normSq (F (q.zCoord, q.wCoord)).1 + normSq (F (q.zCoord, q.wCoord)).2 = 1) :
    ((ofCoordMap F q).zCoord, (ofCoordMap F q).wCoord) = F (q.zCoord, q.wCoord) := by
  simp only [ofCoordMap, dif_pos h]
  simp [zCoord, wCoord, mk', ofPair]

lemma contMDiffOn_ofCoordMap {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U)
    (hn : ∀ p ∈ U, normSq p.1 + normSq p.2 = 1 → normSq (F p).1 + normSq (F p).2 = 1) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (ofCoordMap F) {q | (q.zCoord, q.wCoord) ∈ U} := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  let c : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ := fun v => (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
  have hc : ContDiff ℝ ∞ c := by
    have e : c = fun v => ((ofRealCLM (v 0) + ofRealCLM (v 1) * I),
        (ofRealCLM (v 2) + ofRealCLM (v 3) * I)) := by
      funext v; simp [c, Complex.ext_iff]
    rw [e]
    have := ofRealCLM.contDiff (n := ∞)
    fun_prop
  have ho : ContDiff ℝ ∞ ofPair := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [ofPair]
    exacts [reCLM.contDiff.comp contDiff_fst, imCLM.contDiff.comp contDiff_fst,
      reCLM.contDiff.comp contDiff_snd, imCLM.contDiff.comp contDiff_snd]
  have hopen : IsOpen {q : SphereThree | (q.zCoord, q.wCoord) ∈ U} :=
    hU.preimage (hc.continuous.comp continuous_subtype_val)
  have hd : ContDiffOn ℝ ∞ (ofPair ∘ F ∘ c) (c ⁻¹' U) :=
    (ho.comp_contDiffOn hF).comp hc.contDiffOn fun v hv => hv
  refine contMDiffOn_toSphere hopen ((hd.contMDiffOn.comp
    (s := {q : SphereThree | (q.zCoord, q.wCoord) ∈ U})
    contMDiff_coe_sphere.contMDiffOn fun q hq => hq).congr fun q hq => ?_)
  simp only [Function.comp_apply]
  have h1 := hn _ hq q.normSq_coords
  show _ = ofPair (F (q.zCoord, q.wCoord))
  rw [← coords_ofCoordMap (F := F) h1]
  exact (ofPair_coords _).symm

lemma contMDiff_coords :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ fun q : SphereThree => (q.zCoord, q.wCoord) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have e : (fun q : SphereThree => (q.zCoord, q.wCoord)) =
      (fun v : EuclideanSpace ℝ (Fin 4) =>
        ((v 0 : ℂ) + (v 1 : ℂ) * I, (v 2 : ℂ) + (v 3 : ℂ) * I)) ∘ Subtype.val := by
    funext q; simp [zCoord, wCoord, Complex.ext_iff]
  rw [e]
  refine (ContDiff.contMDiff ?_).comp contMDiff_coe_sphere
  have h := fun i : Fin 4 => ofRealCLM.contDiff (n := ∞) |>.comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((h 0).add ((h 1).mul contDiff_const)).prodMk ((h 2).add ((h 3).mul contDiff_const))

end SphereThree

end Canon
