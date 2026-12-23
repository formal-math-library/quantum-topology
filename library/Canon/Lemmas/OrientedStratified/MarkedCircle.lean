/-
The circle, plain or with a signed point, as a bordism from nothing to nothing.
-/
import Canon.Lemmas.OrientedStratified.Circle
import Canon.Lemmas.OrientedStratified.ClosedBord

/-!
# The circle with a signed point

* `OrientedStratified.MarkedCircle.strat`: the circle with a point of sign `ε` as its stratum of
  dimension zero, its arc oriented by the circle.
* `OrientedStratified.MarkedCircle.plainBord`, `OrientedStratified.MarkedCircle.bord`: the plain
  and the marked circle as stratified bordisms from nothing to nothing.
* `OrientedStratified.MarkedCircle.sign_eq`: all charts of the marked point have its sign.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

namespace OrientedStratified.MarkedCircle

/-- The plain circle satisfies the frontier and finiteness conditions. -/
theorem plain_isFrontierFinite : Circle.strat.IsFrontierFinite univ := by
  have hcomp : ∀ A ∈ Circle.strat.strataIn univ, A = univ := by
    rintro A ⟨j, x, ⟨hx, -⟩, rfl⟩
    match j, hx with
    | 0, hx => exact absurd hx.1 id
    | 1, hx =>
      refine eq_univ_of_forall fun y => ?_
      have hconn : IsPreconnected (univ : Set (UnitSphere 1)) := by
        have : IsPreconnected (range Circle.point) :=
          isPreconnected_range Circle.continuous_point
        rwa [range_eq_univ.2 fun p => ⟨_, Circle.eq_point 0 p⟩] at this
      have hsub : (univ : Set (UnitSphere 1)) ⊆ Circle.strat.stratum 1 ∩ univ := fun z _ =>
        ⟨Circle.stratumOf_plainSkeleton_one.ge trivial, trivial⟩
      exact hconn.subset_connectedComponentIn trivial hsub trivial
    | j + 2, hx => exact absurd trivial (hx.2 1 (by omega))
  refine ⟨fun A hA B hB _ => ?_, (finite_singleton univ).subset fun A hA => hcomp A hA⟩
  rw [hcomp A hA, hcomp B hB, closure_univ]

/-- The filtration of the circle by one point. -/
def skeleton : ℕ → Set (UnitSphere 1)
  | 0 => {Circle.point 0}
  | _ + 1 => univ

/-- The stratum of dimension one is the complement of the point. -/
theorem stratumOf_one : stratumOf skeleton 1 = {Circle.point 0}ᶜ :=
  Set.ext fun _ => ⟨fun h h0 => h.2 0 one_pos h0,
    fun h => ⟨trivial, fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact h⟩⟩

/-- The stratum of dimension one is open. -/
theorem isOpen_stratumOf_one : IsOpen (stratumOf skeleton 1) := by
  rw [stratumOf_one]
  exact isOpen_compl_singleton

/-- The stratum of dimension zero has one point. -/
theorem subsingleton_stratumOf_zero : Subsingleton (stratumOf skeleton 0) :=
  ⟨fun x y => Subtype.ext ((mem_singleton_iff.1 x.2.1).trans (mem_singleton_iff.1 y.2.1).symm)⟩

/-- The circle with a point of sign `ε`, its arc oriented by the circle. -/
def strat (ε : ℤˣ) : Stratification fullSpace 1 (UnitSphere 1) where
  skeleton := skeleton
  monotone := monotone_nat_of_le_succ fun _ => subset_univ _
  skeleton_top := rfl
  orientation := Circle.orientation
  strataAtlas
    | 0 =>
      have := subsingleton_stratumOf_zero
      signAtlas ε _
    | 1 => Circle.atlas.comap Subtype.val
        isOpen_stratumOf_one.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    | j + 2 => MaximalAtlas.generate ∅ (fun x => absurd trivial (x.2.2 1 (by omega)))
        fun _ h => absurd h id
  isModel := Or.inl rfl

/-- The punctured circle is the image of the angles between `0` and `2π`. -/
theorem image_point_Ioo : Circle.point '' Ioo 0 (2 * Real.pi) = {Circle.point 0}ᶜ := by
  ext p
  constructor
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩ (h : Circle.point θ = Circle.point 0)
    have := congrArg (fun u : UnitSphere 1 => (u : Euc 2).ofLp 0) h
    simp [Circle.point] at this
    exact h1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h2).1 this)
  · intro (hp : p ≠ Circle.point 0)
    set w := (Circle.rot Real.pi (p : Euc 2).ofLp).arg
    have hw : Circle.point (Real.pi - w) = p := Circle.eq_point Real.pi p
    have h1 : -Real.pi < w := Complex.neg_pi_lt_arg _
    have h2 : w ≤ Real.pi := Complex.arg_le_pi _
    refine ⟨Real.pi - w, ⟨?_, by linarith⟩, hw⟩
    refine lt_of_le_of_ne (by linarith) fun h => hp ?_
    rw [← hw, ← h]

/-- The marked circle satisfies the frontier and finiteness conditions. -/
theorem isFrontierFinite (ε : ℤˣ) : (strat ε).IsFrontierFinite univ := by
  have hcases : ∀ A ∈ (strat ε).strataIn univ,
      A = {Circle.point 0} ∨ A = {Circle.point 0}ᶜ := by
    rintro A ⟨j, x, ⟨hx, -⟩, rfl⟩
    match j, hx with
    | 0, hx =>
      exact Or.inl (Subset.antisymm
        (fun y hy => (connectedComponentIn_subset _ _ hy).1.1)
        (singleton_subset_iff.2 ((mem_singleton_iff.1 hx.1) ▸
          mem_connectedComponentIn (F := (strat ε).stratum 0 ∩ univ) ⟨hx, trivial⟩)))
    | 1, hx =>
      refine Or.inr (Subset.antisymm (fun y hy =>
        stratumOf_one.le (connectedComponentIn_subset _ _ hy).1) ?_)
      rw [← image_point_Ioo]
      refine (isPreconnected_Ioo.image _ Circle.continuous_point.continuousOn
        ).subset_connectedComponentIn ?_ fun y hy => ⟨?_, trivial⟩
      · rw [image_point_Ioo]
        exact stratumOf_one.le hx
      · exact stratumOf_one.ge (image_point_Ioo.le hy)
    | j + 2, hx => exact absurd trivial (hx.2 1 (by omega))
  have hclosure : Circle.point 0 ∈ closure ({Circle.point 0}ᶜ : Set (UnitSphere 1)) := by
    rw [← image_point_Ioo]
    refine image_closure_subset_closure_image Circle.continuous_point ⟨0, ?_, rfl⟩
    rw [closure_Ioo Real.two_pi_pos.ne]
    exact ⟨le_rfl, Real.two_pi_pos.le⟩
  refine ⟨fun A hA B hB hAB => ?_,
    ((finite_singleton ({Circle.point 0}ᶜ : Set (UnitSphere 1))).insert {Circle.point 0}).subset
      fun A hA => hcases A hA⟩
  rcases hcases A hA with rfl | rfl <;> rcases hcases B hB with rfl | rfl
  · exact subset_closure
  · exact singleton_subset_iff.2 hclosure
  · obtain ⟨z, hz, hz'⟩ := hAB
    rw [closure_singleton] at hz'
    exact absurd hz' hz
  · exact subset_closure

/-- The plain circle as a bordism from nothing to nothing. -/
def plainBord : Bord (Closed.empty.{0} 0) (Closed.empty.{0} 0) :=
  Circle.strat.toBord plain_isFrontierFinite

/-- The circle with a point of sign `ε` as a bordism from nothing to nothing. -/
def bord (ε : ℤˣ) : Bord (Closed.empty.{0} 0) (Closed.empty.{0} 0) :=
  (strat ε).toBord (isFrontierFinite ε)

/-- All charts of a maximal smooth atlas of a point agree in sign. -/
theorem sign_eq_of_mem {X : Type} [TopologicalSpace X] {C : Set (Fin 0 → ℝ)}
    (a : MaximalAtlas (smoothGroupoid C) X)
    {e e' : OpenPartialHomeomorph X (SignedModel C)} (he : e ∈ a.charts)
    (he' : e' ∈ a.charts) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    (e x).1 = (e' x).1 := by
  have hmem : e x ∈ (e.symm.trans e').source := ⟨e.map_source hx, by
    show e.symm (e x) ∈ e'.source
    rwa [e.left_inv hx]⟩
  obtain ⟨-, g, -, -, hd⟩ := (a.compatible e he e' he').1 (e x) hmem
  have h1 : (e.symm.trans e') (e x) = e' x := by
    show e' (e.symm (e x)) = e' x
    rw [e.left_inv hx]
  rw [h1, one_mul, ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton, mul_one] at hd
  rcases Int.units_eq_one_or (e x).1 with ha | ha <;>
    rcases Int.units_eq_one_or (e' x).1 with hb | hb <;> simp_all [sign] <;> linarith

/-- Charts of `signAtlas` have its sign. -/
theorem sign_of_mem_signAtlas (ε : ℤˣ) {X : Type} [TopologicalSpace X] [Subsingleton X]
    {e : OpenPartialHomeomorph X (SignedModel (fullSpace 0))}
    (he : e ∈ (signAtlas ε (smoothGroupoid (fullSpace 0)) (X := X)).charts) {x : X}
    (hx : x ∈ e.source) : (e x).1 = ε := by
  have h : Nonempty X := ⟨x⟩
  unfold signAtlas at he
  rw [dif_pos h] at he
  unfold singleChartAtlas at he
  exact sign_eq_of_mem _ he (MaximalAtlas.subset_generate _ _ rfl) hx (mem_univ x)

/-- All charts of the marked point have its sign. -/
theorem sign_eq (ε : ℤˣ) {e : OpenPartialHomeomorph ((bord ε).strat.stratum 0) _}
    (he : e ∈ ((bord ε).strat.strataAtlas 0).charts) {x : (bord ε).strat.stratum 0}
    (hx : x ∈ e.source) : (e x).1 = ε := by
  obtain ⟨d, hd, hxd⟩ := ((strat ε).strataAtlas 0).exists_mem_source x
  exact (sign_eq_of_mem _ he (MaximalAtlas.trans_mem_push _ _ (interiorChange_source 0)
    (Stratification.toHalf_mem_smoothGroupoid 0) hd) hx ⟨hxd, trivial⟩).trans
      (@sign_of_mem_signAtlas ε (stratumOf skeleton 0) _ subsingleton_stratumOf_zero d hd x hxd)

end OrientedStratified.MarkedCircle

end
