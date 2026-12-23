import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Submanifold
import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.StructuredValues
import Canon.CobordismProgram.Submanifolds.Proofs.Space
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Family
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Singular
import Canon.Published5.ManifoldContinuity

/-!
# Closed manifolds with a tangential structure as members with values

A member is a closed submanifold with a value at each of its points. The value that belongs to a
`θ`-structure at a point `e` is the point of the base under `e` together with the linear map of its
plane onto the tangent space, the inverse of the structure, given by its columns. In this way the
continuous maps to the space of closed manifolds with a `θ`-structure are the families of members.

## Main definitions

* `Links5.SubmanifoldSpace.ThetaSpace`: the space of closed manifolds with a `θ`-structure.
* `Links5.SubmanifoldSpace.toMember`: the member of such a manifold.

## Main results

* `Links5.SubmanifoldSpace.classifies_toMember`
-/

open Set Filter Bundle HigherBord Canon.Bordism Published5
open CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Theta
open scoped ContDiff Topology

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d N : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

variable (N θ) in
/-- The space of closed manifolds in `ℝ^N` with a `θ`-structure. -/
abbrev ThetaSpace : Type :=
  ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (EuclideanSpace ℝ (Fin N))

variable (N θ) in
/-- The points of the closed manifolds with a `θ`-structure. -/
def thetaPoints : Set (EuclideanSpace ℝ (Fin N) × ThetaSpace N θ) :=
  {z | z.1 ∈ z.2.manifold.1}

/-- The points of the closed manifolds with a `θ`-structure form a fibrewise submanifold of
`ℝ^N × ThetaSpace N θ`. -/
theorem isFibrewiseSubmanifold_thetaPoints : IsFibrewiseSubmanifold d (thetaPoints N θ) :=
  isFibrewiseSubmanifold_universal.preimage ManifoldSpace.continuous_forget

/-- The points of the closed manifolds with a `θ`-structure form a closed subset of
`ℝ^N × ThetaSpace N θ`. -/
theorem isClosed_thetaPoints : IsClosed (thetaPoints N θ) :=
  isClosed_universal.preimage (continuous_fst.prodMk
    (ManifoldSpace.continuous_forget.comp continuous_snd))

/-- The tangent space of a submanifold is the span of its tangent cone. -/
theorem tangentSpan_eq_tangentSpace {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Set V} (hM : HigherBord.IsSubmanifold d M) {x : V} (hx : x ∈ M) :
    tangentSpan M x = HigherBord.tangentSpace M x := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨c, F, -, hF⟩ := hM x hx
  rw [tangentSpan, ← coe_tangentSpace_eq_tangentConeAt hF hx, Submodule.span_eq]

/-- The tangent space at a point of a closed manifold with a `θ`-structure. -/
theorem tangentSpan_thetaPoints (z : thetaPoints N θ) :
    tangentSpan {e | (e, z.1.2) ∈ thetaPoints N θ} z.1.1 =
      HigherBord.tangentSpace z.1.2.manifold.1 z.1.1 :=
  tangentSpan_eq_tangentSpace z.1.2.manifold.2.2.2 z.2

/-- A vector projected onto the tangent space at a point, as a tangent vector. -/
def tangentVector (z : thetaPoints N θ) (u : EuclideanSpace ℝ (Fin N)) :
    tangentVectors z.1.2.manifold.1 :=
  ⟨(z.1.1, (Smoothing.tangentPlane isFibrewiseSubmanifold_thetaPoints z).1 u), z.2, by
    rw [← tangentSpan_thetaPoints]
    exact Submodule.starProjection_apply_mem _ u⟩

/-- The value of the structure at a projected vector. -/
def structureAt (z : thetaPoints N θ) (u : EuclideanSpace ℝ (Fin N)) :
    TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) :=
  z.1.2.toFun (tangentVector z u)

/-- The value of the structure at a projected vector depends continuously on the point and the
manifold. -/
theorem continuous_structureAt (u : EuclideanSpace ℝ (Fin N)) :
    Continuous fun z : thetaPoints N θ => structureAt z u := by
  have h := (ManifoldSpace.continuous_iff (f := (id : ThetaSpace N θ → ThetaSpace N θ))).1
    continuous_id
  let g : thetaPoints N θ → {q : ThetaSpace N θ × (EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin N)) // q.2 ∈ tangentVectors q.1.manifold.1} := fun z =>
    ⟨(z.1.2, (tangentVector z u).1), (tangentVector z u).2⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_snd.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (Smoothing.continuous_tangentPlane
          isFibrewiseSubmanifold_thetaPoints)).clm_apply continuous_const))
  exact h.2.comp hg

/-- The structure at a point is a linear map that factors through the projection onto the tangent
space and is injective there. -/
theorem exists_structureAt (z : thetaPoints N θ) :
    ∃ (b : X) (g : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] TangentialFibre θ b),
      (∀ u, structureAt z u = TotalSpace.mk' _ b (g u)) ∧
      (∀ u, g ((Smoothing.tangentPlane isFibrewiseSubmanifold_thetaPoints z).1 u) = g u) ∧
      ∀ u, g u = 0 → (Smoothing.tangentPlane isFibrewiseSubmanifold_thetaPoints z).1 u = 0 := by
  obtain ⟨b, L, hL⟩ := z.1.2.exists_linearEquiv ⟨z.1.1, z.2⟩
  let P := (Smoothing.tangentPlane isFibrewiseSubmanifold_thetaPoints z).1
  let pr : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] HigherBord.tangentSpace z.1.2.manifold.1 z.1.1 :=
    P.toLinearMap.codRestrict _ fun u => (tangentVector z u).2.2
  refine ⟨b, L.toLinearMap.comp pr, fun u => hL (pr u), fun u => ?_, fun u hu => ?_⟩
  · exact congrArg L (Subtype.ext (projection_idem _ u))
  · exact congrArg Subtype.val (L.map_eq_zero_iff.1 hu)

/-- A linear map into a fibre is the combination of its values on the basis vectors. -/
theorem combine_vec {b : X} (g : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] TangentialFibre θ b)
    (u : EuclideanSpace ℝ (Fin N)) :
    combine (fun i => ⇑(TangentialFibre.vec (g (EuclideanSpace.single i 1)))) u =
      ⇑(TangentialFibre.vec (g u)) := by
  funext n
  rw [combine_apply]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr u, map_sum]
  show _ = (TangentialFibre.coords b (∑ i, _) : ℕ → ℝ) n
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul]
  simp [TangentialFibre.coords]

/-- The columns of the linear map of the structure at a point. -/
theorem vec_structureAt {z : thetaPoints N θ} {b : X}
    {g : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] TangentialFibre θ b}
    (hg : ∀ u, structureAt z u = TotalSpace.mk' _ b (g u)) (u : EuclideanSpace ℝ (Fin N)) :
    ⇑(TangentialFibre.vec (structureAt z u).snd) = ⇑(TangentialFibre.vec (g u)) :=
  congrArg (fun q : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) =>
    ⇑(TangentialFibre.vec q.snd)) (hg u)

/-- The tangent space at a point with its structure. -/
def planeAt (z : thetaPoints N θ) : LinearPlane θ N :=
  ⟨(Smoothing.tangentPlane isFibrewiseSubmanifold_thetaPoints z, (structureAt z 0).proj,
    fun i => ⇑(TangentialFibre.vec (structureAt z (EuclideanSpace.single i 1)).snd)), by
    obtain ⟨b, g, hg, hP, h0⟩ := exists_structureAt z
    simp only [vec_structureAt hg, show (structureAt z 0).proj = b from congrArg _ (hg 0)]
    refine ⟨fun u => ?_, fun u => ⟨_, TangentialFibre.vec_mem (g u), (combine_vec g u).symm⟩,
      fun u hu => h0 u ?_⟩
    · rw [combine_vec, combine_vec, hP]
    · rw [combine_vec] at hu
      exact Smoothing.vec_inj (hu.trans Finsupp.coe_zero.symm)⟩

/-- The columns of the structure at a point combine to its values. -/
theorem combine_planeAt (z : thetaPoints N θ) (u : EuclideanSpace ℝ (Fin N)) :
    combine (planeAt z).1.2.2 u = ⇑(TangentialFibre.vec (structureAt z u).snd) := by
  obtain ⟨b, g, hg, -, -⟩ := exists_structureAt z
  rw [vec_structureAt hg, ← combine_vec]
  exact congrArg (combine · u) (funext fun i => vec_structureAt hg _)

/-- The tangent plane with its structure depends continuously on the point and the manifold. -/
theorem continuous_planeAt : Continuous (planeAt : thetaPoints N θ → LinearPlane θ N) := by
  have h : ∀ u, Continuous fun z : thetaPoints N θ => TangentialFibre.incl (structureAt z u) :=
    fun u => continuous_induced_dom.comp (continuous_structureAt u)
  exact ((Smoothing.continuous_tangentPlane isFibrewiseSubmanifold_thetaPoints).prodMk
    ((continuous_fst.comp (h 0)).prodMk (continuous_pi fun i =>
      continuous_snd.comp (h (EuclideanSpace.single i 1))))).subtype_mk _

open Classical in
/-- A closed manifold with a `θ`-structure as a member with values. -/
def toMember (M : ThetaSpace N θ) : Member (thetaKind θ (EuclideanSpace ℝ (Fin N))) := fun e =>
  if h : e ∈ M.manifold.1 then
    some ((planeAt ⟨(e, M), h⟩).1.2.1, valueColumns (planeAt ⟨(e, M), h⟩)) else none

/-- The member of a manifold has the points of the manifold. -/
theorem carrier_toMember (M : ThetaSpace N θ) : carrier (toMember M) = M.manifold.1 := by
  ext e
  show (toMember M e).isSome = true ↔ _
  by_cases h : e ∈ M.manifold.1
  · exact iff_of_true (by rw [show toMember M e = _ from dif_pos h]; rfl) h
  · exact iff_of_false (by rw [show toMember M e = _ from dif_neg h]; simp) h

/-- The closed manifolds with a `θ`-structure form a family of members. -/
theorem isFamily_toMember : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ
    (toMember : ThetaSpace N θ → _) := by
  have hgraph : familyGraph (toMember : ThetaSpace N θ → _) = thetaPoints N θ :=
    Set.ext fun p => Set.ext_iff.1 (carrier_toMember p.2) p.1
  have hmem : ∀ p : familyGraph (toMember : ThetaSpace N θ → _), p.1 ∈ thetaPoints N θ :=
    fun p => hgraph.le p.2
  have hval : ∀ p : familyGraph (toMember : ThetaSpace N θ → _), fieldValue toMember p =
      ((planeAt ⟨p.1, hmem p⟩).1.2.1, valueColumns (planeAt ⟨p.1, hmem p⟩)) := fun p =>
    Option.some_injective _ ((some_fieldValue _ p).trans (dif_pos (hmem p)))
  refine ⟨fun _ => subset_univ _, hgraph ▸ isFibrewiseSubmanifold_thetaPoints, fun p hp _ => ?_,
    ?_, fun p => ?_⟩
  · rw [hgraph] at hp ⊢
    exact isClosed_thetaPoints.closure_subset hp
  · have hc : Continuous fun p : familyGraph (toMember : ThetaSpace N θ → _) =>
        planeAt ⟨p.1, hmem p⟩ := continuous_planeAt.comp (continuous_subtype_val.subtype_mk _)
    exact ((continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp hc))).prodMk
      (continuous_pi fun m => (continuous_valueColumns m).comp hc)).congr fun p => (hval p).symm
  · rw [hval]
    have h := isThetaValue_valueColumns (planeAt ⟨p.1, hmem p⟩)
    rw [show (planeAt ⟨p.1, hmem p⟩).1.1 = Smoothing.tangentPlane
      isFibrewiseSubmanifold_thetaPoints ⟨p.1, hmem p⟩ from rfl,
      Smoothing.toSubmodule_tangentPlane] at h
    rw [carrier_toMember]
    exact h

/-- The value of a closed manifold at a tangent vector is the vector that the value of the member
carries back to it. -/
theorem columnsMap_toMember {M : ThetaSpace N θ}
    {y : (thetaKind θ (EuclideanSpace ℝ (Fin N))).Value} {q : tangentVectors M.manifold.1}
    (hy : toMember M q.1.1 = some y) :
    (M.toFun q).proj = y.1 ∧ columnsMap y.2 (TangentialFibre.vec (M.toFun q).snd) = q.1.2 := by
  let z : thetaPoints N θ := ⟨(q.1.1, M), q.2.1⟩
  obtain rfl : ((planeAt z).1.2.1, valueColumns (planeAt z)) = y :=
    Option.some_injective _ ((dif_pos q.2.1 : toMember M q.1.1 = _).symm.trans hy)
  have hfix : (planeAt z).1.1.1 q.1.2 = q.1.2 := Submodule.starProjection_eq_self_iff.2 (by
    rw [tangentSpan_thetaPoints]
    exact q.2.2)
  have hq : M.toFun q = structureAt z q.1.2 :=
    congrArg M.toFun (Subtype.ext (Prod.ext rfl hfix.symm))
  obtain ⟨b, g, hg, -, -⟩ := exists_structureAt z
  have hb : (M.toFun q).proj = (planeAt z).1.2.1 := by
    rw [hq, hg]
    exact (congrArg TotalSpace.proj (hg 0)).symm
  have hmem : TangentialFibre.vec (M.toFun q).snd ∈ (θ (planeAt z).1.2.1).1 :=
    hb ▸ TangentialFibre.vec_mem _
  obtain ⟨h1, h2⟩ := columnsMap_valueColumns (planeAt z) hmem
  refine ⟨hb, structure_injective (planeAt z).2 h1 hfix (h2.trans ?_)⟩
  rw [combine_planeAt, hq]

/-- A closed manifold with a `θ`-structure is determined by its member. -/
theorem toMember_injective : Function.Injective (toMember : ThetaSpace N θ → _) := by
  intro M M' h
  refine ManifoldSpace.ext ((carrier_toMember M).symm.trans ((congrArg carrier h).trans
    (carrier_toMember M'))) fun q hq hq' => ?_
  obtain ⟨y, hy⟩ : ∃ y, toMember M q.1 = some y := ⟨_, dif_pos hq.1⟩
  obtain ⟨h1, h2⟩ := columnsMap_toMember (q := ⟨q, hq⟩) hy
  obtain ⟨h1', h2'⟩ := columnsMap_toMember (M := M') (q := ⟨q, hq'⟩) (h ▸ hy)
  have hmem : (q.1, M) ∈ familyGraph (toMember : ThetaSpace N θ → _) :=
    (carrier_toMember M).ge hq.1
  have ha := isFamily_toMember.isAdmissible ⟨_, hmem⟩
  rw [show fieldValue toMember ⟨_, hmem⟩ = y from
    Option.some_injective _ ((some_fieldValue _ _).trans hy)] at ha
  generalize M.toFun ⟨q, hq⟩ = a at h1 h2
  generalize M'.toFun ⟨q, hq'⟩ = a' at h1' h2'
  obtain ⟨x, a⟩ := a
  obtain ⟨x', a'⟩ := a'
  obtain rfl : x = y.1 := h1
  obtain rfl : x' = y.1 := h1'
  refine congrArg (TotalSpace.mk' _ _) (TangentialFibre.vec_injective (sub_eq_zero.1
    (ha.2.2 _ (Submodule.sub_mem _ (TangentialFibre.vec_mem a) (TangentialFibre.vec_mem a')) ?_)))
  rw [map_sub, sub_eq_zero]
  exact h2.trans h2'.symm

section Converse

variable {P : Type} [TopologicalSpace P]
  {v : P → Member (thetaKind θ (EuclideanSpace ℝ (Fin N)))}

/-- The members of a family are submanifolds. -/
theorem isSubmanifold_carrier (hv : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ v)
    (s : P) : HigherBord.IsSubmanifold d (carrier (v s)) := by
  have h := (hv.comp (ContinuousMap.const PUnit.{1} s)).isSubmanifold
  have h' : IsFibrewiseSubmanifold d (carrier (v s) ×ˢ (univ : Set PUnit.{1})) := by
    convert h using 1
    ext p
    exact and_iff_left trivial
  simpa using isSubmanifold_image_of_isFibrewiseSubmanifold h' (.id ℝ _) Function.injective_id

/-- The underlying closed submanifold of a member of a family. -/
def familyManifold (hv : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ v) (s : P) :
    ClosedSubmanifold (univ : Set (EuclideanSpace ℝ (Fin N))) d :=
  ⟨carrier (v s), subset_univ _, fun e he => hv.isClosed (e, s)
    (map_mem_closure (f := fun e => (e, s)) (by fun_prop) he.1 fun _ h => h) trivial,
    isSubmanifold_carrier hv s⟩

/-- The tangent space at a point of a family with its value. -/
def valuePlaneAt (hv : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ v)
    (p : familyGraph v) : ValuePlane θ N :=
  ⟨(Smoothing.tangentPlane hv.isSubmanifold p, fieldValue v p), by
    rw [Smoothing.toSubmodule_tangentPlane]
    exact hv.isAdmissible p⟩

/-- The tangent space with the value depends continuously on the point of a family. -/
theorem continuous_valuePlaneAt
    (hv : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ v) :
    Continuous (valuePlaneAt hv) :=
  ((Smoothing.continuous_tangentPlane hv.isSubmanifold).prodMk hv.continuous_value).subtype_mk _

/-- A tangent vector of a member comes from one vector of the plane of the value. -/
theorem exists_vec_eq (hv : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ v)
    (p : familyGraph v) {w : EuclideanSpace ℝ (Fin N)}
    (hw : w ∈ HigherBord.tangentSpace (carrier (v p.1.2)) p.1.1) :
    ∃ u : TangentialFibre θ (fieldValue v p).1,
      columnsMap (fieldValue v p).2 (TangentialFibre.vec u) = w ∧ ⇑(TangentialFibre.vec u) =
        combine (fun i => ⇑(structureColumn (valuePlaneAt hv p) i)) w := by
  obtain ⟨u, hu, huw, hcol⟩ := combine_structureColumn (valuePlaneAt hv p) w
  refine ⟨⟨u, hu⟩, hcol.trans (Submodule.starProjection_eq_self_iff.2 ?_), huw⟩
  rwa [← tangentSpan_eq_tangentSpace (isSubmanifold_carrier hv p.1.2) p.2] at hw

/-- The bundle map of a member of a family. -/
def familyMap (hv : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ v) (s : P)
    (q : tangentVectors (carrier (v s))) :
    TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) :=
  ⟨(fieldValue v ⟨(q.1.1, s), q.2.1⟩).1, (exists_vec_eq hv ⟨(q.1.1, s), q.2.1⟩ q.2.2).choose⟩

/-- The bundle maps of the members of a family vary continuously. -/
theorem continuous_familyMap
    (hv : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ v) :
    Continuous fun q : {q : P × (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) //
      q.2 ∈ tangentVectors (carrier (v q.1))} => familyMap hv q.1.1 ⟨q.1.2, q.2⟩ := by
  let pt : {q : P × (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) //
      q.2 ∈ tangentVectors (carrier (v q.1))} → familyGraph v := fun q =>
    ⟨(q.1.2.1, q.1.1), q.2.1⟩
  have hpt : Continuous pt := Continuous.subtype_mk (by fun_prop) _
  refine continuous_induced_rng.2 ((continuous_fst.comp (hv.continuous_value.comp hpt)).prodMk
    (continuous_pi fun n => ?_))
  refine (continuous_finsetSum Finset.univ fun i _ => ((PiLp.continuous_apply 2 _ i).comp
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).mul
      ((continuous_apply n).comp ((continuous_structureColumn i).comp
        ((continuous_valuePlaneAt hv).comp hpt)))).congr fun q => ?_
  exact ((congrFun (exists_vec_eq hv (pt q) q.2.2).choose_spec.2 n).trans
    (combine_apply _ _ _)).symm

/-- A member of a family as a closed manifold with a `θ`-structure. -/
def familyPoint (hv : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ v) (s : P) :
    ThetaSpace N θ where
  manifold := familyManifold hv s
  toFun := familyMap hv s
  continuous_toFun := by
    let g : tangentVectors (carrier (v s)) → {q : P × (EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin N)) // q.2 ∈ tangentVectors (carrier (v q.1))} := fun q =>
      ⟨(s, q.1), q.2⟩
    have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
    exact (continuous_familyMap hv).comp hg
  exists_linearEquiv x := by
    let p : familyGraph v := ⟨(x.1, s), x.2⟩
    have hval : IsThetaValue θ (HigherBord.tangentSpace (carrier (v s)) x.1) (fieldValue v p) := by
      rw [← tangentSpan_eq_tangentSpace (isSubmanifold_carrier hv s) x.2]
      exact hv.isAdmissible p
    let T : TangentialFibre θ (fieldValue v p).1 →ₗ[ℝ]
        HigherBord.tangentSpace (carrier (v s)) x.1 :=
      { toFun := fun w => ⟨columnsMap (fieldValue v p).2 (TangentialFibre.vec w),
          hval.2.1 ▸ Submodule.mem_map_of_mem (TangentialFibre.vec_mem w)⟩
        map_add' := fun w w' => Subtype.ext (by
          simp only [TangentialFibre.vec_add, map_add]
          rfl)
        map_smul' := fun c w => Subtype.ext (by
          simp only [TangentialFibre.vec_smul, map_smul]
          rfl) }
    have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun w hw =>
      TangentialFibre.vec_injective (hval.2.2 _ (TangentialFibre.vec_mem w)
        (congrArg Subtype.val hw))
    have hspec : ∀ u : HigherBord.tangentSpace (carrier (v s)) x.1,
        T (exists_vec_eq hv p u.2).choose = u := fun u =>
      Subtype.ext (exists_vec_eq hv p u.2).choose_spec.1
    refine ⟨(fieldValue v p).1, (LinearEquiv.ofBijective T ⟨hinj, fun u => ⟨_, hspec u⟩⟩).symm,
      fun u => congrArg (TotalSpace.mk' _ _) (hinj ((hspec u).trans ?_))⟩
    exact ((LinearEquiv.ofBijective T _).apply_symm_apply u).symm

/-- The member of the closed manifold of a member of a family is that member. -/
theorem toMember_familyPoint
    (hv : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ v) (s : P) :
    toMember (familyPoint hv s) = v s := by
  funext e
  by_cases he : e ∈ carrier (v s)
  · let z : thetaPoints N θ := ⟨(e, familyPoint hv s), he⟩
    let p : familyGraph v := ⟨(e, s), he⟩
    have hz : toMember (familyPoint hv s) e =
        some ((planeAt z).1.2.1, valueColumns (planeAt z)) := dif_pos he
    have hval : ((planeAt z).1.2.1, valueColumns (planeAt z)) = fieldValue v p := by
      refine Prod.ext rfl (funext fun m => ?_)
      have hfix : (planeAt z).1.1.1 ((fieldValue v p).2 m) = (fieldValue v p).2 m :=
        Submodule.starProjection_eq_self_iff.2 ((hv.isAdmissible p).mem m)
      refine structure_injective (planeAt z).2 (valueColumns_spec _ m).1 hfix
        ((valueColumns_spec _ m).2.trans ?_)
      rw [combine_planeAt]
      have hu := exists_vec_eq hv p (tangentVector z ((fieldValue v p).2 m)).2.2
      exact congrArg _ (value_injective (valuePlaneAt hv p) (projColumn_spec _ m).1
        (TangentialFibre.vec_mem hu.choose)
        (((hv.isAdmissible p).1 m).trans (hfix.symm.trans hu.choose_spec.1.symm)))
    exact hz.trans ((congrArg some hval).trans (some_fieldValue v p))
  · exact (dif_neg he).trans (eq_none_of_notMem he).symm

/-- The members of a family vary continuously in the space of closed manifolds with a
`θ`-structure. -/
theorem continuous_familyPoint
    (hv : IsFamily (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ v) :
    Continuous (familyPoint hv) :=
  ManifoldSpace.continuous_iff.2 ⟨continuous_of_isFibrewiseSubmanifold
    (f := fun p => (familyPoint hv p).forget) hv.isSubmanifold
    (isClosed_of_closure_subset fun p hp => hv.isClosed p hp trivial), continuous_familyMap hv⟩

end Converse

/-- The space of closed manifolds with a `θ`-structure classifies the families of members. -/
theorem classifies_toMember : Classifies
    (familyClass (thetaKind θ (EuclideanSpace ℝ (Fin N))) d univ)
    (toMember : ThetaSpace N θ → _) where
  injective := toMember_injective
  isMember f := isFamily_toMember.comp f
  exists_eq _ hv := ⟨⟨familyPoint hv, continuous_familyPoint hv⟩,
    funext fun s => toMember_familyPoint hv s⟩

end Links5.SubmanifoldSpace
