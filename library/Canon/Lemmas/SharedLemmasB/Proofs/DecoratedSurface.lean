/-
Decorated surfaces with a set, and with a list, of marked points.
-/
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Lemmas.CGP.PositiveLoop
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# The two notions of a decorated surface agree

The marked points of a `CGP.DecoratedSurface` are a set, those of a `Canon.DecoratedSurface` are
numbered. A surface of the first kind is the same as one of the second kind up to the numbering, by
the reading `CGP.DecoratedSurface.toOther`. This reading changes the signs of the points, of the
vectors at negative points and of the cohomology class. The first kind records the degree of every
colour; in the second kind it is the value of the class on a meridian, and the two agree.

## Main definitions

* `SharedLemmasB.DecoratedSurface.renumber`: the marked points of a surface in another order.
* `SharedLemmasB.DecoratedSurface.otherEquiv`: the two kinds of surfaces correspond bijectively, when
  those of the second kind are taken up to the order of the marked points.

## Main results

* `SharedLemmasB.DecoratedSurface.otherEquiv_apply`: the bijection is the reading `toOther`.
-/

open Set CGP BordismB AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.DecoratedSurface

section Meridian

variable {S : Canon.ClosedOrientedManifold 2} {P : Set S.carrier} {x : S.carrier}

/-- Every point of a finite set on an oriented surface has an anticlockwise meridian. -/
theorem exists_isPointMeridian (hP : P.Finite) (hx : x ∈ P) :
    ∃ γ : C(Circle, ↥Pᶜ), Canon.IsPointMeridian S P x γ := by
  obtain ⟨e, he, hes, heo, he0, heQ⟩ := exists_orientation_preserving_disc
    (ClosedOrientedManifold.ofOther S) (hP.subset (sdiff_subset (t := {x}))).isClosed
    (fun h => h.2 rfl)
  have hmem : ∀ v, e v ∈ P ↔ v = 0 := fun v =>
    ⟨fun h => he.injective ((of_not_not fun hne => heQ v ⟨h, hne⟩).trans he0.symm),
      fun h => by rw [h, he0]; exact hx⟩
  have hne : ∀ w : Circle, e !₂[(w : ℂ).re, (w : ℂ).im] ∈ Pᶜ := fun w h => by
    have h0 := (hmem _).1 h
    have hre : (w : ℂ).re = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    have him : (w : ℂ).im = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    exact Circle.coe_ne_zero w (Complex.ext hre him)
  refine ⟨⟨fun w => ⟨_, hne w⟩, ?_⟩, e, heo.isLocalDiffeomorph hes, he.injective, ?_, hmem, he0,
    fun w => rfl⟩
  · exact (he.continuous.comp (by fun_prop)).subtype_mk _
  · rw [← Manifold.Orientation.toOther_euclidean]
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 heo

/-- A class takes the same value on all meridians of a point. -/
theorem toHomologyHom_eq_of_meridians {A : Type} [AddCommGroup A] {B : Set ↥Pᶜ} (hx : x ∈ P)
    {γ γ' : C(Circle, ↥Pᶜ)} (h : Canon.IsPointMeridian S P x γ)
    (h' : Canon.IsPointMeridian S P x γ') (u : Canon.RelativeCohomologyOne ↥Pᶜ A B) :
    Canon.RelativeCohomologyOne.toHomologyHom u (Canon.loopHomologyClass γ) =
      Canon.RelativeCohomologyOne.toHomologyHom u (Canon.loopHomologyClass γ') := by
  obtain ⟨c, rfl⟩ := (relativeCohomology.equivOther B).surjective u
  rw [relativeCohomology.toHomologyHom_equivOther_loopHomologyClass,
    relativeCohomology.toHomologyHom_equivOther_loopHomologyClass]
  exact evalLoop_eq_of_positive_loops
    (isPositiveLoopAround_circleLoop (S := ClosedOrientedManifold.ofOther S) hx h)
    (isPositiveLoopAround_circleLoop (S := ClosedOrientedManifold.ofOther S) hx h') _ _

end Meridian

section Surface

variable {r : ℕ} [r.AtLeastTwo] (T : Canon.DecoratedSurface r)

/-- The degree of a marked point: up to the sign, the value of the class on a meridian. -/
def pointDegree (i : Fin T.numPoints) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  (if T.sign i then (-1 : ℤ) else 1) • Canon.RelativeCohomologyOne.toHomologyHom T.omega
    (Canon.loopHomologyClass
      (exists_isPointMeridian (finite_range fun i => (T.point i).proj) (mem_range_self i)).choose)

/-- The degree can be read off from every meridian. -/
theorem pointDegree_eq (i : Fin T.numPoints) {γ : C(Circle, T.Punctured)}
    (hγ : Canon.IsPointMeridian T.surface T.points (T.point i).proj γ) :
    pointDegree T i = (if T.sign i then (-1 : ℤ) else 1) •
      Canon.RelativeCohomologyOne.toHomologyHom T.omega (Canon.loopHomologyClass γ) :=
  congrArg _ (toHomologyHom_eq_of_meridians (mem_range_self i)
    (exists_isPointMeridian (finite_range fun i => (T.point i).proj)
      (mem_range_self i)).choose_spec hγ _)

/-- A numbered marked point as a marked point with a degree. -/
def markOf (i : Fin T.numPoints) : MarkedPoint r (ClosedOrientedManifold.ofOther T.surface) where
  pt := (T.point i).proj
  positive := !T.sign i
  vec := if T.sign i then -(T.point i).2 else (T.point i).2
  vec_ne_zero := by
    have h := T.vector_ne_zero i
    split_ifs
    · exact neg_ne_zero.2 h
    · exact h
  colour := Bridge.ofOtherObj (T.colour i)
  degree := pointDegree T i
  hasDegree := by
    rw [← Bridge.weightDegree_toOtherObj, Bridge.toOtherObj_ofOtherObj]
    exact T.omega_meridian i _ (exists_isPointMeridian (finite_range fun i => (T.point i).proj)
      (mem_range_self i)).choose_spec

/-- The marked points with degrees lie at the numbered points. -/
theorem pt_image_range_markOf : MarkedPoint.pt '' range (markOf T) = T.points := by
  rw [← range_comp]
  rfl

/-- The complement of the marked points with degrees is that of the numbered points. -/
def complOf : C(↥(MarkedPoint.pt '' range (markOf T))ᶜ, T.Punctured) :=
  ⟨fun v => ⟨v.1, fun h => v.2 ((pt_image_range_markOf T).ge h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The map of complements respects the base points. -/
theorem mapsTo_complOf :
    MapsTo (complOf T) (Subtype.val ⁻¹' range T.basePoint) (Subtype.val ⁻¹' range T.basePoint) :=
  fun _ h => h

/-- The class, turned around, on the complement of the marked points with degrees. -/
def classOf : Canon.RelativeCohomologyOne ↥(MarkedPoint.pt '' range (markOf T))ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range T.basePoint) :=
  -Canon.RelativeCohomologyOne.map (complOf T) (mapsTo_complOf T) T.omega

/-- The value of the transported class on a closed curve. -/
theorem toHomologyHom_classOf (γ : C(Circle, ↥(MarkedPoint.pt '' range (markOf T))ᶜ)) :
    Canon.RelativeCohomologyOne.toHomologyHom (classOf T) (Canon.loopHomologyClass γ) =
      -Canon.RelativeCohomologyOne.toHomologyHom T.omega
        (Canon.loopHomologyClass ((complOf T).comp γ)) := by
  rw [classOf, map_neg, AddMonoidHom.neg_apply, Canon.RelativeCohomologyOne.toHomologyHom_map,
    Canon.singularHomologyMap_loopHomologyClass]

/-- **A surface with numbered marked points read as one with a set of them.** -/
def ofOther : DecoratedSurface r where
  toExtendedSurface := ExtendedSurface.ofOther T.toExtendedSurface
  numComponentsB := T.numComponents
  base := T.basePoint
  existsUnique_base x := by
    obtain ⟨i, hi⟩ := T.bijective_component.2 (ConnectedComponents.mk x)
    exact ⟨i, ConnectedComponents.coe_eq_coe'.1 hi, fun j hj =>
      T.bijective_component.1 ((ConnectedComponents.coe_eq_coe'.2 hj).trans hi.symm)⟩
  marks := range (markOf T)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact congrArg (markOf T) (T.injective_point h)
  base_notMem j := by
    rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact T.point_ne_basePoint i j h
  cohomologyClass := (relativeCohomology.equivOther _).symm (classOf T)
  exists_loop := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨γ, hγ⟩ := exists_isPointMeridian (S := T.surface)
      (P := MarkedPoint.pt '' range (markOf T)) (x := (T.point i).proj)
      ((finite_range _).image _) ⟨_, mem_range_self i, rfl⟩
    have hγ' : Canon.IsPointMeridian T.surface T.points (T.point i).proj ((complOf T).comp γ) := by
      obtain ⟨φ, hl, hi, ho, hP, h0, hw⟩ := hγ
      exact ⟨φ, hl, hi, ho, fun x => by rw [← hP x, pt_image_range_markOf], h0, hw⟩
    refine ⟨_, FundamentalGroup.circleLoop γ, isPositiveLoopAround_circleLoop
      ⟨_, mem_range_self i, rfl⟩ hγ, ?_⟩
    have h := relativeCohomology.toHomologyHom_equivOther_loopHomologyClass γ
      ((relativeCohomology.equivOther _).symm (classOf T))
    rw [AddEquiv.apply_symm_apply, toHomologyHom_classOf] at h
    refine h.symm.trans ?_
    show _ = if (!T.sign i) then -pointDegree T i else pointDegree T i
    rw [pointDegree_eq T i hγ']
    cases T.sign i <;> simp

omit [r.AtLeastTwo] in
/-- Marked points with equal data are equal. -/
theorem markedPoint_eq {M : ClosedOrientedManifold 2} {x : M.carrier} {b b' : Bool} (hb : b = b')
    {v v' : TangentSpace (𝓡 2) x} (hv : v = v') {n n'}
    {c c' : QuantumGroup.UnrolledSl2.WeightModuleB r} (hc : c = c')
    {d d' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hd : d = d') {k k'} :
    (⟨x, b, v, n, c, d, k⟩ : MarkedPoint r M) = ⟨x, b', v', n', c', d', k'⟩ := by
  subst hb hv hc hd
  rfl

omit [r.AtLeastTwo] in
/-- Decorated surfaces with equal data are equal. -/
theorem decoratedSurface_eq {M : ClosedOrientedManifold 2} {L L'} {hL hL'} (eL : L = L') {n : ℕ}
    {b : Fin n → M.carrier} {hb hb'} {m m' : Set (MarkedPoint r M)} (em : m = m')
    {hm hm' hi hi' hn hn'} {u u'} (ι : C(↥(MarkedPoint.pt '' m)ᶜ, ↥(MarkedPoint.pt '' m')ᶜ))
    (hι : ∀ x, (ι x : M.carrier) = x)
    (hιb : MapsTo ι (Subtype.val ⁻¹' range b) (Subtype.val ⁻¹' range b))
    (eu : relativeCohomology.equivOther _ u =
      Canon.RelativeCohomologyOne.map ι hιb (relativeCohomology.equivOther _ u')) {hu hu'} :
    (⟨⟨M, L, hL⟩, n, b, hb, m, hm, hi, hn, u, hu⟩ : DecoratedSurface r) =
      ⟨⟨M, L', hL'⟩, n, b, hb', m', hm', hi', hn', u', hu'⟩ := by
  subst eL em
  obtain rfl : ι = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (hι x)
  obtain rfl : u = u' := (relativeCohomology.equivOther _).injective
    (eu.trans (Canon.RelativeCohomologyOne.map_id _))
  rfl

/-- The degree of a marked point is read off from the class. -/
theorem pointDegree_toOther (S : DecoratedSurface r) (i : Fin S.toOther.numPoints) :
    pointDegree S.toOther i = (S.mark i).degree := by
  obtain ⟨γ, hγ⟩ := exists_isPointMeridian (S := S.toOther.surface)
    (finite_range fun i => (S.toOther.point i).proj) (mem_range_self i)
  rw [pointDegree_eq _ i hγ]
  show (if (!(S.mark i).positive) = true then (-1 : ℤ) else 1) •
    Canon.RelativeCohomologyOne.toHomologyHom (-Canon.RelativeCohomologyOne.map S.markCompl
      S.mapsTo_markCompl (relativeCohomology.equivOther _ S.cohomologyClass))
      (Canon.loopHomologyClass γ) = _
  rw [map_neg, AddMonoidHom.neg_apply, Canon.RelativeCohomologyOne.toHomologyHom_map,
    Canon.singularHomologyMap_loopHomologyClass,
    relativeCohomology.toHomologyHom_equivOther_loopHomologyClass, S.evalLoop_meridian i hγ]
  cases (S.mark i).positive <;> simp

/-- A marked point is read back from its numbered form. -/
theorem markOf_toOther (S : DecoratedSurface r) (i : Fin S.toOther.numPoints) :
    markOf S.toOther i = S.mark i := by
  refine markedPoint_eq (Bool.not_not _) ?_ (Bridge.ofOtherObj_toOtherObj _)
    (pointDegree_toOther S i)
  show (if (!(S.mark i).positive) = true then
    -(if (S.mark i).positive then (S.mark i).vec else -(S.mark i).vec)
    else if (S.mark i).positive then (S.mark i).vec else -(S.mark i).vec) = (S.mark i).vec
  cases (S.mark i).positive <;> simp

/-- The marked points are read back from the numbered ones. -/
theorem range_markOf_toOther (S : DecoratedSurface r) : range (markOf S.toOther) = S.marks := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    rw [markOf_toOther]
    exact S.mark_mem i
  · intro hp
    obtain ⟨i, rfl⟩ := S.exists_mark_eq hp
    exact ⟨i, markOf_toOther S i⟩

/-- Turning a class around twice along two maps. -/
theorem neg_map_neg_map {X Y Z A : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [AddCommGroup A] {a : Set X} {b : Set Y} {c : Set Z} (f : C(X, Y))
    (hf : MapsTo f a b) (g : C(Y, Z)) (hg : MapsTo g b c) (u : Canon.RelativeCohomologyOne Z A c) :
    -Canon.RelativeCohomologyOne.map f hf (-Canon.RelativeCohomologyOne.map g hg u) =
      Canon.RelativeCohomologyOne.map (g.comp f) (hg.comp hf) u := by
  rw [map_neg, neg_neg, Canon.RelativeCohomologyOne.map_map]

/-- Turning a class around before or after a change of the space. -/
theorem neg_map_map_eq {X Y Y' Z A : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace Z] [AddCommGroup A] {a : Set X} {b : Set Y}
    {b' : Set Y'} {c : Set Z} {f : C(X, Y)} {hf : MapsTo f a b} {g : C(Y, Z)} {hg : MapsTo g b c}
    {f' : C(X, Y')} {hf' : MapsTo f' a b'} {g' : C(Y', Z)} {hg' : MapsTo g' b' c}
    (h : g.comp f = g'.comp f') (u : Canon.RelativeCohomologyOne Z A c) :
    -Canon.RelativeCohomologyOne.map f hf (Canon.RelativeCohomologyOne.map g hg u) =
      Canon.RelativeCohomologyOne.map f' hf' (-Canon.RelativeCohomologyOne.map g' hg' u) := by
  rw [map_neg, Canon.RelativeCohomologyOne.map_map, Canon.RelativeCohomologyOne.map_map]
  simp only [h]

/-- Numbering the marked points and forgetting the numbers gives the surface back. -/
theorem ofOther_toOther (S : DecoratedSurface r) : ofOther S.toOther = S :=
  decoratedSurface_eq (Submodule.comap_map_eq_of_injective
    (otherRealCohomologyEquiv S.surface.carrier).injective S.lagrangian) (range_markOf_toOther S)
    (S.markCompl.comp (complOf S.toOther)) (fun _ => rfl) (fun _ h => h)
    ((AddEquiv.apply_symm_apply _ _).trans (neg_map_neg_map _ (mapsTo_complOf S.toOther) _
      S.mapsTo_markCompl (relativeCohomology.equivOther _ S.cohomologyClass)))

section Renumber

variable {k : ℕ} (σ : Fin k ≃ Fin T.numPoints)

/-- The complement of the points in another order is the same. -/
def renumberCompl : C(↥(range fun i => (T.point (σ i)).proj)ᶜ, T.Punctured) :=
  ⟨fun v => ⟨v.1, fun ⟨i, hi⟩ => v.2 ⟨σ.symm i, by
    rw [← hi]
    exact congrArg (fun j => (T.point j).proj) (σ.apply_symm_apply i)⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The map of complements respects the base points. -/
theorem mapsTo_renumberCompl : MapsTo (renumberCompl T σ) (Subtype.val ⁻¹' range T.basePoint)
    (Subtype.val ⁻¹' range T.basePoint) :=
  fun _ h => h

/-- A meridian of the points in another order is a meridian. -/
theorem isPointMeridian_renumberCompl {x : T.surface.carrier}
    {γ : C(Circle, ↥(range fun i => (T.point (σ i)).proj)ᶜ)}
    (hγ : Canon.IsPointMeridian T.surface (range fun i => (T.point (σ i)).proj) x γ) :
    Canon.IsPointMeridian T.surface T.points x ((renumberCompl T σ).comp γ) := by
  obtain ⟨φ, hl, hi, ho, hP, h0, hw⟩ := hγ
  refine ⟨φ, hl, hi, ho, fun x => ?_, h0, hw⟩
  rw [← hP x]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by
    rw [← hi]
    exact congrArg (fun j => (T.point j).proj) (σ.apply_symm_apply i)⟩, fun ⟨i, hi⟩ => ⟨σ i, hi⟩⟩

/-- The value of the class on a closed curve, for the points in another order. -/
theorem toHomologyHom_map_renumberCompl
    (γ : C(Circle, ↥(range fun i => (T.point (σ i)).proj)ᶜ)) :
    Canon.RelativeCohomologyOne.toHomologyHom (Canon.RelativeCohomologyOne.map (renumberCompl T σ)
        (mapsTo_renumberCompl T σ) T.omega) (Canon.loopHomologyClass γ) =
      Canon.RelativeCohomologyOne.toHomologyHom T.omega
        (Canon.loopHomologyClass ((renumberCompl T σ).comp γ)) := by
  rw [Canon.RelativeCohomologyOne.toHomologyHom_map, Canon.singularHomologyMap_loopHomologyClass]

/-- The same surface with its marked points in another order. -/
def renumber : Canon.DecoratedSurface r where
  toExtendedSurface := T.toExtendedSurface
  numComponents := T.numComponents
  basePoint := T.basePoint
  bijective_component := T.bijective_component
  numPoints := k
  point i := T.point (σ i)
  vector_ne_zero i := T.vector_ne_zero (σ i)
  injective_point := T.injective_point.comp σ.injective
  point_ne_basePoint i := T.point_ne_basePoint (σ i)
  sign i := T.sign (σ i)
  colour i := T.colour (σ i)
  omega := Canon.RelativeCohomologyOne.map (renumberCompl T σ) (mapsTo_renumberCompl T σ) T.omega
  omega_meridian i γ hγ := by
    rw [toHomologyHom_map_renumberCompl]
    exact T.omega_meridian (σ i) _ (isPointMeridian_renumberCompl T σ hγ)

/-- The degrees of the points in another order. -/
theorem pointDegree_renumber (i : Fin k) :
    pointDegree (renumber T σ) i = pointDegree T (σ i) := by
  obtain ⟨γ, hγ⟩ := exists_isPointMeridian (S := T.surface)
    (finite_range fun i => (T.point (σ i)).proj) (mem_range_self i)
  rw [pointDegree_eq T (σ i) (isPointMeridian_renumberCompl T σ hγ),
    ← toHomologyHom_map_renumberCompl]
  exact pointDegree_eq (renumber T σ) i hγ

/-- The marked points do not depend on their order. -/
theorem range_markOf_renumber : range (markOf (renumber T σ)) = range (markOf T) := by
  have h : markOf (renumber T σ) = markOf T ∘ σ :=
    funext fun i => markedPoint_eq rfl rfl rfl (pointDegree_renumber T σ i)
  rw [h]
  exact σ.surjective.range_comp _

/-- The complement of the marked points does not depend on their order. -/
def markRenumberCompl : C(↥(MarkedPoint.pt '' range (markOf (renumber T σ)))ᶜ,
    ↥(MarkedPoint.pt '' range (markOf T))ᶜ) :=
  ⟨fun v => ⟨v.1, fun h => v.2 (image_mono (range_markOf_renumber T σ).ge h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The map of complements respects the base points. -/
theorem mapsTo_markRenumberCompl : MapsTo (markRenumberCompl T σ)
    (Subtype.val ⁻¹' range T.basePoint) (Subtype.val ⁻¹' range T.basePoint) :=
  fun _ h => h

/-- The class, turned around, does not depend on the order of the marked points. -/
theorem classOf_renumber : classOf (renumber T σ) = Canon.RelativeCohomologyOne.map
    (markRenumberCompl T σ) (mapsTo_markRenumberCompl T σ) (classOf T) :=
  neg_map_map_eq (hf := mapsTo_complOf (renumber T σ)) (hg := mapsTo_renumberCompl T σ)
    (hf' := mapsTo_markRenumberCompl T σ) (hg' := mapsTo_complOf T) rfl T.omega

/-- The reading with a set of marked points does not depend on the order. -/
theorem ofOther_renumber : ofOther (renumber T σ) = ofOther T :=
  decoratedSurface_eq rfl (range_markOf_renumber T σ) (markRenumberCompl T σ) (fun _ => rfl)
    (mapsTo_markRenumberCompl T σ) ((AddEquiv.apply_symm_apply _ _).trans
      ((classOf_renumber T σ).trans (congrArg _ (AddEquiv.apply_symm_apply _ _)).symm))

end Renumber

/-- Decorated surfaces with numbered points and equal data are equal. -/
theorem otherSurface_eq {M : Canon.ClosedOrientedManifold 2} {L L'} {hL hL'} (eL : L = L') {n : ℕ}
    {b : Fin n → M.carrier} {hb hb'} {k : ℕ} {p p' : Fin k → TangentBundle (𝓡 2) M.carrier}
    (ep : p = p') {hv hv' hi hi' hn hn'} {s s' : Fin k → Bool} (es : s = s') {c c'} (ec : c = c')
    {u u'} (ι : C(↥(range fun i => (p i).proj)ᶜ, ↥(range fun i => (p' i).proj)ᶜ))
    (hι : ∀ x, (ι x : M.carrier) = x)
    (hιb : MapsTo ι (Subtype.val ⁻¹' range b) (Subtype.val ⁻¹' range b))
    (eu : u = Canon.RelativeCohomologyOne.map ι hιb u') {hu hu'} :
    (⟨⟨M, L, hL⟩, n, b, hb, k, p, hv, hi, hn, s, c, u, hu⟩ : Canon.DecoratedSurface r) =
      ⟨⟨M, L', hL'⟩, n, b, hb', k, p', hv', hi', hn', s', c', u', hu'⟩ := by
  subst eL ep es ec
  obtain rfl : ι = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (hι x)
  obtain rfl : u = u' := eu.trans (Canon.RelativeCohomologyOne.map_id _)
  rfl

/-- Different numbers give different marked points. -/
theorem injective_markOf : Function.Injective (markOf T) :=
  fun _ _ h => T.injective_point (congrArg MarkedPoint.pt h)

/-- The order in which the marked points are numbered after the numbers are forgotten. -/
def order : Fin (Nat.card (ofOther T).marks) ≃ Fin T.numPoints :=
  (ofOther T).markEquiv.trans (Equiv.ofInjective (markOf T) (injective_markOf T)).symm

/-- The marked points in this order. -/
theorem mark_ofOther (i : Fin (Nat.card (ofOther T).marks)) :
    (ofOther T).mark i = markOf T (order T i) :=
  (Equiv.apply_ofInjective_symm (injective_markOf T) ((ofOther T).markEquiv i)).symm

/-- The points and vectors in this order. -/
theorem point_toOther_ofOther (i : Fin (Nat.card (ofOther T).marks)) :
    (ofOther T).toOther.point i = T.point (order T i) := by
  have h : ∀ m : MarkedPoint r (ClosedOrientedManifold.ofOther T.surface),
      m = markOf T (order T i) → (⟨m.pt, if m.positive then m.vec else -m.vec⟩ :
        TangentBundle (𝓡 2) T.surface.carrier) = T.point (order T i) := by
    rintro _ rfl
    show (⟨(T.point (order T i)).proj, if (!T.sign (order T i)) = true then
      (if T.sign (order T i) then -(T.point (order T i)).2 else (T.point (order T i)).2) else
      -(if T.sign (order T i) then -(T.point (order T i)).2 else (T.point (order T i)).2)⟩ :
        TangentBundle (𝓡 2) T.surface.carrier) = _
    cases T.sign (order T i) <;> simp
  exact h _ (mark_ofOther T i)

/-- The complement of the points is the same in both orders. -/
def orderCompl : C(↥(range fun i => ((ofOther T).toOther.point i).proj)ᶜ,
    ↥(range fun i => (T.point (order T i)).proj)ᶜ) :=
  ⟨fun v => ⟨v.1, fun ⟨i, hi⟩ => v.2
    ⟨i, (congrArg Bundle.TotalSpace.proj (point_toOther_ofOther T i)).trans hi⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The map of complements respects the base points. -/
theorem mapsTo_orderCompl : MapsTo (orderCompl T) (Subtype.val ⁻¹' range T.basePoint)
    (Subtype.val ⁻¹' range T.basePoint) :=
  fun _ h => h

/-- **Forgetting the numbers of the marked points and numbering them again** gives the same surface
with its points in another order. -/
theorem toOther_ofOther : (ofOther T).toOther = renumber T (order T) := by
  refine otherSurface_eq (Submodule.map_comap_eq_of_surjective
    (otherRealCohomologyEquiv T.surface.carrier).surjective T.lagrangian)
    (funext (point_toOther_ofOther T)) (funext fun i => ?_) (funext fun i => ?_) (orderCompl T)
    (fun _ => rfl) (mapsTo_orderCompl T) ?_
  · rw [mark_ofOther]
    exact Bool.not_not _
  · rw [mark_ofOther]
    exact Bridge.toOtherObj_ofOtherObj _
  · refine (congrArg (fun u => -Canon.RelativeCohomologyOne.map (ofOther T).markCompl
      (ofOther T).mapsTo_markCompl u) (AddEquiv.apply_symm_apply _ (classOf T))).trans ?_
    exact (neg_map_neg_map _ (ofOther T).mapsTo_markCompl _ (mapsTo_complOf T) T.omega).trans
      (Canon.RelativeCohomologyOne.map_map _ (mapsTo_orderCompl T) _
        (mapsTo_renumberCompl T (order T)) T.omega).symm

variable (r) in
/-- **The two notions of a decorated surface agree.** The surfaces with a set of marked points
correspond bijectively to those with numbered marked points, up to the order of the points. -/
def otherEquiv : DecoratedSurface r ≃ Quot fun T T' : Canon.DecoratedSurface r =>
    ∃ (k : ℕ) (σ : Fin k ≃ Fin T.numPoints), T' = renumber T σ where
  toFun S := Quot.mk _ S.toOther
  invFun := Quot.lift ofOther (by
    rintro T _ ⟨k, σ, rfl⟩
    exact (ofOther_renumber T σ).symm)
  left_inv := ofOther_toOther
  right_inv := by
    rintro ⟨T⟩
    exact (Quot.sound ⟨_, order T, toOther_ofOther T⟩).symm

/-- The correspondence is the reading of decorated surfaces with their points numbered. -/
theorem otherEquiv_apply (S : DecoratedSurface r) :
    otherEquiv r S = Quot.mk _ S.toOther :=
  rfl

end Surface

end SharedLemmasB.DecoratedSurface

end
