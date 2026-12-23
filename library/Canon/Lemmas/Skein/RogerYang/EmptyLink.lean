/-
The empty link of the once punctured plane has no torsion.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Skein.RogerYang.MonogonLinks
import Canon.Lemmas.Skein.RogerYang.Quantum.EvenProjection
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Step
import Canon.Lemmas.Skein.RogerYang.Quantum.Main
import Canon.Lemmas.Skein.RogerYang.Transfer.Embedding
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Manifold.Orientation.Sphere
import Mathlib.Data.ZMod.Basic

/-!
# The empty link of the once punctured plane

The plane around a puncture of a thrice punctured sphere carries the skein module of the once
punctured plane to that of the sphere, where the even part of the empty link is known to have no
torsion and to be nonzero.

## Main results

* `Skein.RogerYang.exists_planeEmbedding_puncture`: the plane around a puncture.
* `Skein.RogerYang.mk_ne_zero_of_ringHom`: links are nonzero over rings that map to `ℤ/13` with
  `q ^ (1/2) = 2` and `v = 9`.
* `Skein.RogerYang.eq_zero_of_smul_mk_empty`: over such a domain the empty link of the once
  punctured plane has no torsion.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- Every puncture of a finite set of punctures has a neighbourhood which is an embedded plane
without a further puncture, and one of the two orientations of the surface is that of the plane
there. -/
theorem exists_planeEmbedding_puncture (o : Manifold.Orientation (𝓡 2) Sbar) {V : Set Sbar}
    (hV : V.Finite) {v : Sbar} (hv : v ∈ V) :
    ∃ e : EuclideanSpace ℝ (Fin 2) → Sbar, ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧ Injective e ∧
      (∀ x, e x ∈ V ↔ x = 0) ∧ ((Manifold.Orientation.euclidean 2).Preserves o e ∨
        (Manifold.Orientation.euclidean 2).Preserves (-o) e) := by
  let W : TopologicalSpace.Opens Sbar :=
    ⟨(V \ {v})ᶜ, (hV.subset sdiff_subset).isClosed.isOpen_compl⟩
  obtain ⟨i, hi, hinj, hi0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2))
    (⟨v, fun h => h.2 rfl⟩ : W)
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val ∘ i) := fun x =>
    IsLocalDiffeomorphAt.comp (hf := hi x) (hg := Manifold.isLocalDiffeomorph_subtype_val W (i x))
  have hbij : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡 2) (Subtype.val ∘ i) x) := fun x =>
    (hloc x).bijective_mfderiv (by simp)
  refine ⟨Subtype.val ∘ i, hloc.contMDiff, Subtype.val_injective.comp hinj, fun x => ?_, ?_⟩
  · constructor
    · intro h
      refine hinj (hi0 ▸ Subtype.ext ?_)
      by_contra hne
      exact (i x).2 ⟨h, hne⟩
    · rintro rfl
      rw [comp_apply, hi0]
      exact hv
  · have h1 := (hloc.contMDiff.of_le (m := 1) (by simp)).contMDiffOn (s := univ)
    exact (Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 2) o
      (hbij 0)).imp
      (fun h0 x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ h1 (fun q _ => hbij q) (mem_univ 0) h0 (mem_univ x))
      fun h0 x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ h1 (fun q _ => hbij q) (mem_univ 0) h0 (mem_univ x)

/-- The class of a link is nonzero over a ring that maps to `ℤ/13` with `q ^ (1/2) = 2` and `v = 9`:
there the four relations allow the functional that is `1` at every link. -/
theorem mk_ne_zero_of_ringHom {V : Set Sbar} (o : Manifold.Orientation (𝓡 2) Sbar) {R : Type*}
    [CommRing R] (f : R →+* ZMod 13) {s : Rˣ} {u : V → Rˣ} (hs : f s = 2) (hu : ∀ v, f (u v) = 9)
    (L : Link V) : SkeinModule.mk o R s u L ≠ 0 := by
  let _ : Module R (ZMod 13) := Module.compHom (ZMod 13) f
  have hsm : ∀ (r : R) (x : ZMod 13), r • x = f r * x := fun _ _ => rfl
  have hs' : f (s⁻¹ : Rˣ) = 7 := by
    have h : f (s : R) * f (s⁻¹ : Rˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [hs] at h
    revert h
    generalize f (s⁻¹ : Rˣ) = x
    revert x
    decide
  let F : (LinkClass V →₀ R) →ₗ[R] ZMod 13 := Finsupp.linearCombination R fun _ => 1
  have hF : ∀ q : LinkClass V, F (Finsupp.single q 1) = 1 := fun q => by
    simp [F, Finsupp.linearCombination_single]
  have hker : Submodule.span R (relators o R s u) ≤ LinearMap.ker F := by
    refine Submodule.span_le.2 ?_
    rintro x (((⟨Lp, LA, LB, -, rfl⟩ | ⟨v, Lp, Ll, Lr, -, rfl⟩) | ⟨L, L', -, rfl⟩) |
      ⟨v, L, L', -, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub, map_smul, hF, hsm,
        Units.val_pow_eq_pow_val, map_pow, hs, hs', hu] <;> decide
  intro h
  have h0 : F (Finsupp.single (LinkClass.mk L) 1) = 0 :=
    LinearMap.mem_ker.1 (hker ((Submodule.Quotient.mk_eq_zero _).1 h))
  rw [hF] at h0
  exact absurd h0 (by decide)

/-- The class of the empty link of the once punctured plane is killed by no nonzero scalar of a
domain that maps to `ℤ/13` with `q ^ (1/2) = 2` and `v = 9`. -/
theorem eq_zero_of_smul_mk_empty {R : Type*} [CommRing R] [IsDomain R] (f : R →+* ZMod 13) {s : Rˣ}
    {u : ({Plane.point 0 0} : Set (EuclideanSpace ℝ (Fin 2))) → Rˣ} (hs : f s = 2)
    (hu : ∀ v, f (u v) = 9) {c : R}
    (h : c • SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u (Link.empty _) = 0) :
    c = 0 := by
  classical
  let P : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun i =>
    ⟨EuclideanSpace.single i 1, by simp⟩
  have hP : Injective P := fun i j e => by
    have := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) i) e
    by_contra hne
    simp [P, hne] at this
  let U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨(range P)ᶜ, (finite_range P).isClosed.isOpen_compl⟩
  have hr : (range (Subtype.val : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ =
      range P := by
    rw [Subtype.range_coe]
    exact compl_compl _
  have hS : Surface.IsPuncturedSurface
      (Subtype.val : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 3 := by
    refine ⟨Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm), U.isOpenEmbedding', ?_, ?_⟩
    · rw [hr]
      exact finite_range P
    · rw [hr, ncard_range_of_injective hP, Nat.card_fin]
  obtain ⟨e, he, hi, heV, ho⟩ := exists_planeEmbedding_puncture (Manifold.sphereOrientation 2)
    hS.2.2.1 (hr ▸ mem_range_self 0 : P 0 ∈ _)
  obtain ⟨o, ho⟩ : ∃ o, (Manifold.Orientation.euclidean 2).Preserves o e :=
    ho.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have h00 : Plane.point 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [Plane.point]
  obtain ⟨g, hg⟩ := exists_linearMap_embedding he hi ho
    (V' := {Plane.point 0 0}) (fun x => (heV x).trans (by rw [h00]; rfl)) R s
    (u := fun _ => u ⟨_, rfl⟩) (u' := u) fun v _ => congrArg u (Subtype.ext v.2.symm)
  have h1 := congrArg g h
  rw [map_smul, map_zero, hg (Link.empty _) (Link.empty _) (image_empty _).symm] at h1
  obtain ⟨E, hE⟩ := Quantum.exists_evenProjection hS.2.2.1 o R s fun _ => u ⟨_, rfl⟩
  have hE0 := hE (Link.empty _)
  rw [if_pos (Quantum.parity_eq_zero_of_arcCount_eq_zero
    (Quantum.arcCount_eq_zero_iff.2 fun p (h : p ∈ (∅ : Set _)) => h.elim))] at hE0
  by_contra hc
  refine mk_ne_zero_of_ringHom o f hs (fun _ => hu _) (Link.empty _) (hE0.symm.trans ?_)
  exact Quantum.eq_zero_of_smul_evenProjection hS (by norm_num) (fun r hr N x hx =>
    hr.reduceAt_mem_span hS.2.2.1 hx) E hE (fun a b hab => mul_left_cancel₀ hc hab)
      (by rw [hE0, h1])

end Skein.RogerYang
