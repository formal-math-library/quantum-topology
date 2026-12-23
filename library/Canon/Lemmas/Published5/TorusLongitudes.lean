/-
Longitudes on the boundary of the solid torus.
-/
import Canon.Lemmas.Knot.CircleWinding
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.MarkedSurface.TorusAxes
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Topology.CircleMissesPoint

/-!
# Longitudes on the boundary of the solid torus

The boundary of the solid torus `D² × S¹` is the torus `S¹ × S¹`.  Its longitudes are the circles
`{a} × S¹`, and every one crosses the meridian `S¹ × {w}` once.

## Main results

* `Published5.transverse_longitudes`: longitudes cross the meridians.
* `Published5.boundsDisk_of_forall_ne`: a curve that misses a longitude and bounds a disc in the
  solid torus bounds one in the torus.
-/

open Metric Set Topology MarkedSurface

namespace Published5

/-- The torus as the boundary of the solid torus. -/
noncomputable def torusBoundary :
    Circle × Circle ≃ₜ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) :=
  Manifold3.isEmbedding_torusToSolidTorus.toHomeomorph.trans (Homeomorph.setCongr
    (Manifold3.range_torusToSolidTorus.trans TopManifold.boundary_solidTorus.symm))

/-- The longitudes over `A` on the boundary of the solid torus. -/
theorem image_torusBoundary_longitudes (A : Finset Circle) :
    torusBoundary '' {p | p.1 ∈ A} = {p : TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) |
      ∃ a ∈ A, (p.1.1 : ℂ) = a} := by
  ext p
  obtain ⟨q, rfl⟩ := torusBoundary.surjective p
  rw [torusBoundary.injective.mem_set_image]
  refine ⟨fun h => ⟨q.1, h, rfl⟩, fun ⟨a, ha, h⟩ => ?_⟩
  rwa [← (Circle.ext h : q.1 = a)] at ha

/-- A meridian crosses every longitude once. -/
theorem encard_longitudes_inter_le (A : Finset Circle) (w : Circle) :
    ({p : Circle × Circle | p.1 ∈ A} ∩ {p | p.2 = w}).encard ≤ A.card := by
  rw [← encard_coe_eq_coe_finsetCard]
  refine (encard_le_encard ?_).trans (encard_image_le (fun a => (a, w)) _)
  rintro ⟨a, _⟩ ⟨ha, rfl⟩
  exact ⟨a, ha, rfl⟩

/-- In a planar chart the longitudes over a finite set are the real axis, and a meridian is the
imaginary axis. -/
theorem exists_chart_longitudes (A : Finset Circle) {a : Circle} (ha : a ∈ A) (w : Circle) :
    ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ, (a, w) ∈ e.source ∧ e (a, w) = 0 ∧
      e '' ({p | p.1 ∈ A} ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' ({p | p.2 = w} ∩ e.source) = {z | z.re = 0} ∩ e.target := by
  obtain ⟨e, he, he0, h2, h1⟩ := exists_chart_torusAxes
  rw [image_inter_source_eq_iff] at h1 h2
  let g : Circle × Circle ≃ₜ Circle × Circle := (Homeomorph.prodComm Circle Circle).trans
    ((Homeomorph.divRight w).prodCongr (Homeomorph.divRight a))
  have hg : ∀ p, g p = (p.2 / w, p.1 / a) := fun p => rfl
  have hga : g (a, w) = (1, 1) := by rw [hg, div_self', div_self']
  let U : Set (Circle × Circle) := {p | p.1 ∉ (A : Set Circle) \ {a}}
  have hU : IsOpen U :=
    (A.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.preimage continuous_fst
  refine ⟨(g.transOpenPartialHomeomorph e).restrOpen U hU, ⟨?_, fun h => h.2 rfl⟩, ?_, ?_, ?_⟩
  · change g (a, w) ∈ e.source
    rwa [hga]
  · change e (g (a, w)) = 0
    rwa [hga]
  · rw [image_inter_source_eq_iff]
    rintro p ⟨hp, hpU⟩
    refine Iff.trans ?_ (h2 (g p) hp)
    change p.1 ∈ A ↔ p.1 / a = 1
    rw [div_eq_one]
    exact ⟨fun h => by_contra fun hne => hpU ⟨h, hne⟩, fun h => h ▸ ha⟩
  · rw [image_inter_source_eq_iff]
    rintro p ⟨hp, hpU⟩
    exact div_eq_one.symm.trans (h1 (g p) hp)

theorem planarAt_longitudes (A : Finset Circle) {p : Circle × Circle} (hp : p.1 ∈ A) :
    PlanarAt {q | q.1 ∈ A} p {z | z.im = 0} := by
  obtain ⟨e, he, he0, h, -⟩ := exists_chart_longitudes A hp p.2
  exact ⟨e, he, he0, h⟩

theorem transverse_longitudes (A : Finset Circle) (w : Circle) :
    Transverse ∅ {p : Circle × Circle | p.1 ∈ A} {p | p.2 = w} := by
  refine ⟨fun p hp _ => ?_, fun _ _ h => absurd h (notMem_empty _)⟩
  obtain ⟨hpA, rfl⟩ := hp
  exact exists_chart_longitudes A hpA p.2

/-- No longitude lies in a disc of the torus. -/
theorem not_isJordanCurve_of_subset_longitudes {A : Finset Circle} {B C J : Set (Circle × Circle)}
    (hB : IsDisk B C) (hJ : J ⊆ {p | p.1 ∈ A} ∩ B) : ¬ Jordan.IsJordanCurve J := by
  rintro ⟨γ, hγ, hγi, rfl⟩
  obtain ⟨f, hf, rfl, -⟩ := hB
  -- the curve is one of the longitudes
  have hc : ∀ u v, (γ u).1 = (γ v).1 := by
    have := Circle.connectedSpace
    have h := (isPreconnected_univ (α := Circle)).image (fun u => (γ u).1) (by fun_prop)
    have hs : ((fun u => (γ u).1) '' univ).Subsingleton := by
      by_contra hne
      refine h.infinite_of_nontrivial (not_subsingleton_iff.1 hne) (A.finite_toSet.subset ?_)
      rintro _ ⟨u, -, rfl⟩
      exact (hJ (mem_range_self u)).1
    exact fun u v => hs ⟨u, mem_univ u, rfl⟩ ⟨v, mem_univ v, rfl⟩
  -- in the disc its second coordinate has a logarithm
  choose g hg using fun u => (hJ (mem_range_self u)).2
  have hgc : Continuous g := hf.isInducing.continuous_iff.2 ((funext hg : f ∘ g = γ) ▸ hγ)
  obtain ⟨ν, hν, hν'⟩ := Circle.exists_lift_closedBall (N := fun z => (f z).2)
    (continuous_snd.comp hf.continuous)
  refine Circle.not_injective_of_continuous (hν.comp hgc) fun u v huv => hγi ?_
  refine Prod.ext (hc u v) ?_
  rw [← hg u, ← hg v, ← hν' (g u), ← hν' (g v)]
  exact congrArg Circle.exp huv

/-- On the torus a curve that misses a longitude bounds a disc if it bounds one in the solid
torus. -/
theorem boundsDisk_of_forall_ne {d : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 × Circle}
    (hd : IsEmbedding d) (hb : d ⁻¹' TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) =
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) {a : Circle}
    (ha : ∀ p, (torusBoundary p : closedBall (0 : ℂ) 1 × Circle) ∈ range d → p.1 ≠ a) :
    Surface.BoundsDisk {p | (torusBoundary p : closedBall (0 : ℂ) 1 × Circle) ∈ range d} := by
  let β := Manifold3.boundaryLoop d hd.continuous hb
  let γ : C(Circle, Circle × Circle) := ⟨fun u => torusBoundary.symm (β u), by fun_prop⟩
  have hβ : ∀ u, (torusBoundary (γ u) : closedBall (0 : ℂ) 1 × Circle) =
      d (Circle.toClosedBall u) := fun u => congrArg Subtype.val (torusBoundary.apply_symm_apply (β u))
  -- both coordinates of the curve have a logarithm
  obtain ⟨θ, hθ⟩ := Circle.exists_continuous_lift_of_forall_ne (ContinuousMap.fst.comp γ) a
    fun u => ha (γ u) (hβ u ▸ mem_range_self _)
  obtain ⟨ν, hν, hν'⟩ := Circle.exists_lift_closedBall (N := fun z => (d z).2)
    (continuous_snd.comp hd.continuous)
  refine Surface.boundsDisk_torus_iff.2 ⟨γ,
    torusBoundary.symm.isEmbedding.comp (Manifold3.isEmbedding_boundaryLoop hd hb), ?_, ?_⟩
  · refine (range_comp torusBoundary.symm β).trans ?_
    rw [Manifold3.range_boundaryLoop]
    exact torusBoundary.symm.image_eq_preimage_symm _
  · let E : C(ℝ × ℝ, Circle × Circle) :=
      ⟨fun t => (a * Circle.exp t.1, Circle.exp t.2), by fun_prop⟩
    let G : C(Circle, ℝ × ℝ) := ⟨fun u => (θ u, ν (Circle.toClosedBall u)), by fun_prop⟩
    have h := ((id_nullhomotopic (ℝ × ℝ)).comp_left G).comp_right E
    convert h using 1
    ext1 u
    exact Prod.ext (hθ u) ((congrArg Prod.snd (hβ u)).trans (hν' _).symm)

end Published5
