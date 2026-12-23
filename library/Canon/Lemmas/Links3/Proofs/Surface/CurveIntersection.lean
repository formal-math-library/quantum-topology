import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Surface.ConjugacyProblem.Proofs.Model.Curves

/-!
# Crossing numbers of the curves of a marked surface

The curves of a marked surface of genus at least two are the classes of elements of its group which
smooth simple closed curves carry, and the crossing number of two of them is the least number of
common points of curves that carry them. Curves carry the same class exactly when they are isotopic,
and the crossing number is the official geometric intersection number of the isotopy classes.

## Main results

* `Published3.Links.CurveIntersection.curveClass_eq_iff`: the curves are isotopy classes.
* `Published3.Links.CurveIntersection.intersection_curveClass`: the crossing numbers agree.
-/

open Set Surface Canon Knot NormalSurfaces.Conjugacy
open scoped Manifold unitInterval

namespace Published3.Links.CurveIntersection

variable {G : ℕ} {M : MarkedSurface G} {γ δ : SimpleClosedCurve (𝓡 2) M.carrier}

/-- **The curves of a marked surface are isotopy classes**: curves that carry classes carry the same
one exactly when they are isotopic. -/
theorem curveClass_eq_iff {p q : ElementClass G} (hp : M.Carries γ p) (hq : M.Carries δ q) :
    γ.curveClass = δ.curveClass ↔ p = q := by
  constructor
  · exact fun h => hp.unique (hq.of_isHomotopicTo
      (SimpleClosedCurve.exists_loopHomotopic_of_curveClass_eq h))
  · rintro rfl
    obtain ⟨o⟩ := M.nonempty_orientation
    have h := SimpleClosedCurve.ambientIsotopic_iUnion_of_isHomotopicTo o
      (x := fun _ : Fin 1 => γ) (y := fun _ => δ)
      (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (fun _ => hp.not_null)
      (fun k l hkl => absurd (Subsingleton.elim k l) hkl) fun _ => hp.isHomotopicTo hq
    simp only [iUnion_const] at h
    exact CurveClass.mk_eq_mk_iff.2 (.of_ambientIsotopic h)

/-- Curves in minimal position have their least number of common points up to isotopy. -/
theorem ncard_le_geometricIntersection (h : γ.IsMinimalWith δ) :
    ((γ.range ∩ δ.range).ncard : ℕ∞) ≤ geometricIntersection γ.range δ.range := by
  refine le_geometricIntersection_of_ambientIsotopic ?_
  rintro _ _ ⟨f, hf, f0, rfl⟩ ⟨g, hg, g0, rfl⟩
  let k (t : I) : M.carrier ≃ₜ M.carrier := (g t).trans ((f (σ t)).trans (f 1).symm)
  have hk : Continuous fun p : I × M.carrier => k p.1 p.2 := (f 1).symm.continuous.comp
    (hf.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk hg))
  refine (h _ (LoopHomotopic.of_family hk (by ext; simp [k, g0])
    δ.contMDiff_toFun.continuous δ.periodic)).trans ?_
  have hinj : InjOn (fun t => g 1 (δ.toFun t)) (Ico 0 1) :=
    (g 1).injective.comp_injOn (by simpa using δ.injOn_Ico 0)
  rw [← (hinj.mono inter_subset_left).encard_image]
  refine encard_le_encard ?_
  rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
  exact ⟨⟨_, ht, by simp [k, f0]⟩, mem_image_of_mem _ (mem_range_self t)⟩

/-- **Crossing numbers are intersection numbers**: the crossing number of two curves of a marked
surface is the geometric intersection number of the isotopy classes of curves that carry them. -/
theorem intersection_curveClass {c d : M.Curve} (hc : M.Carries γ c.1) (hd : M.Carries δ d.1) :
    γ.curveClass.intersection δ.curveClass = M.inter c d := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨γ', δ', hc', hd', ht, hmin, -⟩ := M.exists_minimal_pair c d
  rw [(curveClass_eq_iff hc hc').2 rfl, (curveClass_eq_iff hd hd').2 rfl,
    MarkedSurface.inter_eq_ncard hc' hd' ht hmin]
  exact le_antisymm ((geometricIntersection_le_encard_inter_self _ _).trans_eq
    (finite_inter_range o ht).cast_ncard_eq.symm) (ncard_le_geometricIntersection hmin)

end Published3.Links.CurveIntersection
