/-
Diffeomorphisms of a closed surface acting trivially at a fixed point.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.PointPush.Unique
import Canon.Surface.ClosedOriented

/-!
# Trivial action at a fixed point

A diffeomorphism of a closed surface of genus at least two which fixes a point and acts trivially
on the fundamental group there is smoothly isotopic to the identity through diffeomorphisms
fixing the point.

Route: it is isotopic to the identity by the theorem of Dehn, Nielsen and Baer; the track of the
point is central, so null-homotopic; point pushing along null-homotopic tracks is trivial.

## Main results

* `StableMappingClass.smoothIsotopicThrough_singleton_of_mapOfEq_eq`.
-/

open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → pathClass
open FundamentalGroup (fromPath)

noncomputable section

namespace StableMappingClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- A diffeomorphism of a closed surface of genus at least two which fixes `p` and acts trivially
on the fundamental group at `p` is smoothly isotopic to the identity fixing `p`. -/
theorem smoothIsotopicThrough_singleton_of_mapOfEq_eq {g : ℕ} (Sg : Surface.ClosedOriented X g)
    (hg : 2 ≤ g) (F : Surface.diffeoGroup Sg.orientation (∅ : Set X)) {p : X}
    (hp : (F : X ≃ₜ X) p = p)
    (h : ∀ a, FundamentalGroup.mapOfEq ((F : X ≃ₜ X) : C(X, X)) hp a = a) :
    Surface.SmoothIsotopicThrough (𝓡 2) (Surface.diffeoGroup Sg.orientation ({p} : Set X))
      (F : X ≃ₜ X) 1 := by
  have := Sg.isOfType.t2Space
  have hinner : ∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath
      ((Path.refl p).cast hp rfl) (FundamentalGroup.map ((F : X ≃ₜ X) : C(X, X)) p a) =
        MulAut.conj (1 : FundamentalGroup X p) a := fun a => by
    rw [map_one, MulAut.one_apply]
    refine Eq.trans ?_ (h a)
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    have key : ∀ (z : X) (e : z = p) (r : Path z z),
        (pathClass ((Path.refl p).cast e rfl).symm).trans
          ((pathClass r).trans (pathClass ((Path.refl p).cast e rfl))) =
        (pathClass r).cast e.symm e.symm := by
      rintro _ rfl r
      simp
    rw [show FundamentalGroup.map ((F : X ≃ₜ X) : C(X, X)) p (pathClass r) =
        fromPath (pathClass (r.map ((F : X ≃ₜ X) : C(X, X)).continuous)) from rfl,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_mk, FundamentalGroup.mapOfEq_apply,
      ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans]
    exact key _ hp _
  -- a smooth isotopy
  have hiso : Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.diffeoGroup Sg.orientation (∅ : Set X)) 1 (F : X ≃ₜ X) := by
    have h1 : Surface.toHomeoMod Sg.orientation (QuotientGroup.mk F) = 1 :=
      (Surface.toHomeoMod_mk _ F).trans ((QuotientGroup.eq_one_iff _).2
        (Homeomorph.mem_isotopicToOne.2 (Surface.isotopicThrough_homeoGroup_of_top
          (Sg.isOfType.isotopicThrough_one_of_conj (by omega) _ _ 1 hinner))))
    rw [← map_one (Surface.toHomeoMod Sg.orientation)] at h1
    exact Surface.SmoothIsotopicThrough.symm ((QuotientGroup.eq_one_iff F).1
      ((Sg.bijective_toHomeoMod (by omega)).1 h1))
  obtain ⟨K, hK, hKs, hK0, hK1⟩ := hiso
  let H : ContinuousMap.Homotopy (ContinuousMap.id X) ((F : X ≃ₜ X) : C(X, X)) :=
    ⟨⟨fun z => K z.1 z.2, hKs.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
      fun y => by simp [hK0], fun y => by simp [hK1]⟩
  let q : Path p p := (H.evalAt p).cast rfl hp.symm
  -- the track of `p` is central, hence trivial
  have hcomm : fromPath (pathClass q) ∈ Subgroup.center (FundamentalGroup X p) := by
    refine Subgroup.mem_center_iff.2 fun a => ?_
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    have hr : pathClass ((r.map ((F : X ≃ₜ X) : C(X, X)).continuous).cast hp.symm hp.symm) =
        pathClass r := by
      rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]
      exact (FundamentalGroup.mapOfEq_apply ((F : X ≃ₜ X) : C(X, X)) hp _).symm.trans
        (h (pathClass r))
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
    change (pathClass q).trans (pathClass r) = (pathClass r).trans (pathClass q)
    conv_lhs => rw [← hr]
    simp only [← Path.Homotopic.Quotient.mk_trans]
    obtain ⟨L⟩ := Path.Homotopic.map_trans_evalAt H r
    refine Path.Homotopic.Quotient.eq.2 ⟨((L.pathCast rfl hp.symm).cast ?_ ?_).symm⟩ <;>
      (ext t; simp [q]; try rfl)
  rw [Sg.isOfType.center_fundamentalGroup_eq_bot (by omega) p, Subgroup.mem_bot] at hcomm
  have h2 := Surface.smoothIsotopicThrough_of_homotopic_tracks Sg.orientation p
    BoundarylessManifold.isInteriorPoint hK hKs hK0 (F' := fun _ => 1) (fun _ => one_mem _)
    contMDiff_snd rfl (p := q) (p' := Path.refl p) (fun t => rfl) (fun t => rfl)
    (Path.Homotopic.Quotient.eq.1 (hcomm : pathClass q = pathClass (Path.refl p)))
  rwa [hK1] at h2

end StableMappingClass
