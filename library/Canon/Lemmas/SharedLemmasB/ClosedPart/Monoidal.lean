/-
Disjoint unions of closed one-manifolds in the open-closed cobordism category.
-/
import Canon.Bordism.OpenClosed.Symmetric
import Canon.Lemmas.SharedLemmasB.ClosedPart.Functor
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Disjoint unions of closed curves

The inclusion of the bordism category of closed curves into the open-closed cobordism category takes
disjoint unions to disjoint unions: it is a symmetric monoidal functor.

## Main definitions

* `SharedLemmasB.ClosedPart.core`: the comparisons with disjoint unions; the instance which follows is
  the symmetric monoidal functor.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory Function Manifold MonoidalCategory Set

noncomputable section

namespace SharedLemmasB.ClosedPart

section Sum

variable {E E' H H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' H'} {A A' B B' : Type} [TopologicalSpace A] [ChartedSpace H A]
  [TopologicalSpace A'] [ChartedSpace H A'] [TopologicalSpace B] [ChartedSpace H' B]
  [TopologicalSpace B'] [ChartedSpace H' B']

/-- The disjoint union of two diffeomorphisms which change the model. -/
def sumDiffeo (f : A ≃ₘ^∞⟮I, J⟯ B) (g : A' ≃ₘ^∞⟮I, J⟯ B') : (A ⊕ A') ≃ₘ^∞⟮I, J⟯ (B ⊕ B') where
  toEquiv := Equiv.sumCongr f.toEquiv g.toEquiv
  contMDiff_toFun := (f.isLocalDiffeomorph.sum_map g.isLocalDiffeomorph).contMDiff
  contMDiff_invFun := (f.symm.isLocalDiffeomorph.sum_map g.symm.isLocalDiffeomorph).contMDiff

end Sum

variable {M M' M'' N N' : ClosedOrientedManifold 1}

/-- The disjoint union of two closed one-manifolds, charted over the half line before and after. -/
def sumCurve (M N : ClosedOrientedManifold 1) :
    ((curve M).sum (curve N)).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (curve (M.sum N)).carrier :=
  (sumDiffeo (toCurve M).symm (toCurve N).symm).trans (toCurve (M.sum N))

/-- The comparison of disjoint unions preserves orientation. -/
theorem preserves_sumCurve (M N : ClosedOrientedManifold 1) :
    ((curve M).sum (curve N)).orientation.Preserves (curve (M.sum N)).orientation (sumCurve M N) :=
  Orientation.Preserves.diffeomorph_trans (f := sumDiffeo (toCurve M).symm (toCurve N).symm)
    (Orientation.Preserves.sumMap (preserves_toCurve_symm M)
      (preserves_toCurve_symm N)) (preserves_toCurve_symm (M.sum N)).diffeomorph_symm

/-- The class of a bordism, as the class of an open-closed cobordism. -/
abbrev classMap (f : Hom M N) : OpenClosedBordism.Hom (curve M) (curve N) :=
  inclusion.map f

/-- A diffeomorphism of closed one-manifolds, charted over the half line. -/
def curveMap (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) :
    (curve M).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (curve N).carrier :=
  ((toCurve M).symm.trans f).trans (toCurve N)

/-- Diffeomorphisms keep preserving orientation. -/
theorem preserves_curveMap {f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier}
    (hf : M.orientation.Preserves N.orientation f) :
    (curve M).orientation.Preserves (curve N).orientation (curveMap f) :=
  ((preserves_toCurve_symm M).diffeomorph_trans hf).diffeomorph_trans
    (preserves_toCurve_symm N).diffeomorph_symm

/-- The class of a diffeomorphism is the class of the same diffeomorphism. -/
theorem classMap_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    classMap (Hom.ofDiffeo f hf) =
      OpenClosedBordism.Hom.ofDiffeo (curveMap f) (preserves_curveMap hf) := by
  refine OpenClosedBordism.Hom.mk_eq_mk_iff.2 ?_
  obtain ⟨ψ, h1, h2, h3⟩ := equiv_cobordism_cylinder M
  exact ⟨ψ, h1, h2, fun y => h3 ((curveMap f).symm y)⟩

/-- The disjoint union of two bordisms is that of the cobordisms. -/
theorem equiv_cobordism_sum (W : BordismB M N) (W' : BordismB M' N') :
    (((cobordism W).sum (cobordism W')).relabelOut (sumCurve N N') (preserves_sumCurve N N')).Equiv
      ((cobordism (W.sum W')).relabelIn (sumCurve M M') (preserves_sumCurve M M')) := by
  refine ⟨(sumDiffeo (toQuarter W.carrier).symm (toQuarter W'.carrier).symm).trans
      (toQuarter (W.sum W').carrier),
    Orientation.Preserves.diffeomorph_trans
      (f := sumDiffeo (toQuarter W.carrier).symm (toQuarter W'.carrier).symm)
      (Orientation.Preserves.sumMap (preserves_toQuarter W.orientation).diffeomorph_symm
        (preserves_toQuarter W'.orientation).diffeomorph_symm)
      (preserves_toQuarter (W.sum W').orientation), ?_, ?_⟩
  · rintro (x | x) <;> rfl
  · rintro (y | y) <;> rfl

/-- The comparison of disjoint unions is natural. -/
theorem classMap_tensor (f : Hom M N) (g : Hom M' N') :
    ((classMap f).tensor (classMap g)).comp
        (OpenClosedBordism.Hom.ofDiffeo (sumCurve N N') (preserves_sumCurve N N')) =
      (OpenClosedBordism.Hom.ofDiffeo (sumCurve M M') (preserves_sumCurve M M')).comp
        (classMap (f.tensor g)) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨W', rfl⟩ := Hom.exists_rep g
  exact OpenClosedBordism.Hom.mk_comp_ofDiffeo_eq (equiv_cobordism_sum W W')

/-- The empty closed one-manifold is the empty curve. -/
def emptyCurve : CompactOrientedCurve.empty.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯
    (curve (ClosedOrientedManifold.empty 1)).carrier where
  toFun x := x.elim
  invFun x := x.elim
  left_inv x := x.elim
  right_inv x := x.elim
  contMDiff_toFun x := x.elim
  contMDiff_invFun x := x.elim

/-- The comparison of the empty one-manifolds preserves orientation. -/
theorem preserves_emptyCurve : CompactOrientedCurve.empty.orientation.Preserves
    (curve (ClosedOrientedManifold.empty 1)).orientation emptyCurve :=
  fun x => isEmptyElim x

section Core

open OpenClosedBordism.Hom

/-- The comparisons of disjoint unions are associative. -/
theorem sumCurve_assoc (M N P : ClosedOrientedManifold 1) :
    ((ofDiffeo (sumCurve M N) (preserves_sumCurve M N)).tensor
        (OpenClosedBordism.Hom.id (curve P))).comp
        ((ofDiffeo (sumCurve (M.sum N) P) (preserves_sumCurve (M.sum N) P)).comp
          (classMap (Hom.ofDiffeo (ClosedOrientedManifold.sumAssoc M N P)
            (ClosedOrientedManifold.preserves_sumAssoc M N P)))) =
      (ofDiffeo (CompactOrientedCurve.sumAssoc (curve M) (curve N) (curve P))
        (CompactOrientedCurve.preserves_sumAssoc _ _ _)).comp
          (((OpenClosedBordism.Hom.id (curve M)).tensor
            (ofDiffeo (sumCurve N P) (preserves_sumCurve N P))).comp
              (ofDiffeo (sumCurve M (N.sum P)) (preserves_sumCurve M (N.sum P)))) := by
  rw [classMap_ofDiffeo, ← OpenClosedBordism.Hom.ofDiffeo_refl,
    ← OpenClosedBordism.Hom.ofDiffeo_refl, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo,
    ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro ((x | y) | z) <;> rfl

/-- The comparison of the empty one-manifolds is a left unit. -/
theorem emptyCurve_left (M : ClosedOrientedManifold 1) :
    ofDiffeo (CompactOrientedCurve.emptySum (curve M)) (CompactOrientedCurve.preserves_emptySum _) =
      ((ofDiffeo emptyCurve preserves_emptyCurve).tensor (OpenClosedBordism.Hom.id (curve M))).comp
        ((ofDiffeo (sumCurve (ClosedOrientedManifold.empty 1) M) (preserves_sumCurve _ M)).comp
          (classMap (Hom.ofDiffeo (ClosedOrientedManifold.emptySum M)
            (ClosedOrientedManifold.preserves_emptySum M)))) := by
  rw [classMap_ofDiffeo, ← OpenClosedBordism.Hom.ofDiffeo_refl, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro (x | x)
  · exact x.elim
  · rfl

/-- The comparison of the empty one-manifolds is a right unit. -/
theorem emptyCurve_right (M : ClosedOrientedManifold 1) :
    ofDiffeo (CompactOrientedCurve.sumEmpty (curve M)) (CompactOrientedCurve.preserves_sumEmpty _) =
      ((OpenClosedBordism.Hom.id (curve M)).tensor (ofDiffeo emptyCurve preserves_emptyCurve)).comp
        ((ofDiffeo (sumCurve M (ClosedOrientedManifold.empty 1)) (preserves_sumCurve M _)).comp
          (classMap (Hom.ofDiffeo (ClosedOrientedManifold.sumEmpty M)
            (ClosedOrientedManifold.preserves_sumEmpty M)))) := by
  rw [classMap_ofDiffeo, ← OpenClosedBordism.Hom.ofDiffeo_refl, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro (x | x)
  · rfl
  · exact x.elim

/-- The comparisons of disjoint unions respect exchanges. -/
theorem sumCurve_comm (M N : ClosedOrientedManifold 1) :
    (ofDiffeo (sumCurve M N) (preserves_sumCurve M N)).comp
        (classMap (Hom.ofDiffeo (ClosedOrientedManifold.sumComm M N)
          (ClosedOrientedManifold.preserves_sumComm M N))) =
      (ofDiffeo (CompactOrientedCurve.sumComm (curve M) (curve N))
        (CompactOrientedCurve.preserves_sumComm _ _)).comp
          (ofDiffeo (sumCurve N M) (preserves_sumCurve N M)) := by
  rw [classMap_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro (x | y) <;> rfl

/-- The comparisons of the inclusion with disjoint unions. -/
def core : inclusion.CoreMonoidal where
  εIso := CompactOrientedCurve.isoOfDiffeo emptyCurve preserves_emptyCurve
  μIso M N := CompactOrientedCurve.isoOfDiffeo (sumCurve M N) (preserves_sumCurve M N)
  μIso_hom_natural_left {M N} f M' := by
    refine Eq.trans ?_ (classMap_tensor f (𝟙 M'))
    exact congrArg (fun h => ((classMap f).tensor h).comp _) (inclusion.map_id M').symm
  μIso_hom_natural_right {M N} M' f := by
    refine Eq.trans ?_ (classMap_tensor (𝟙 M') f)
    exact congrArg (fun h => (tensor h (classMap f)).comp _) (inclusion.map_id M').symm
  associativity := sumCurve_assoc
  left_unitality := emptyCurve_left
  right_unitality := emptyCurve_right

/-- **The inclusion takes disjoint unions to disjoint unions and exchanges to exchanges.** -/
instance : inclusion.Braided where
  __ := core.toMonoidal
  braided := sumCurve_comm

end Core

end SharedLemmasB.ClosedPart
