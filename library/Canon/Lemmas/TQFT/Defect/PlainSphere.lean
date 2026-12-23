/-
The sphere as one stratum, and decorations of its cylinder.
-/
import Canon.Lemmas.TQFT.Defect.DefectSphere
import Canon.Lemmas.Topology.LocalDegreeNormed

/-!
# The sphere as one stratum

* `PlainSphere.sphere τ`: the Riemann sphere with one stratum, oriented with the sign `τ` against
  the complex orientation of the surface.
* `PlainSphere.isAdmissible_cylinder`, `PlainSphere.not_isAdmissible_cylinder`: its cylinder, one
  bulk stratum, is admissible exactly for the sign `+`.
* `PlainSphere.flip`: the reversal of the interval.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped Manifold OnePoint

noncomputable section

namespace OrientedStratified.PlainSphere

open PlanePiece DefectSphere Stratification

/-- The filtration with nothing below dimension two. -/
def skeleton {X : Type} : ℕ → Set X := fun j => if j < 2 then ∅ else univ

theorem stratum_two {X : Type} : stratumOf (skeleton : ℕ → Set X) 2 = univ :=
  eq_univ_of_forall fun x => ⟨trivial, fun i hi => by simp [skeleton, hi]⟩

theorem notMem_stratum {X : Type} {j : ℕ} (hj : j ≠ 2) {x : X} :
    x ∉ stratumOf (skeleton : ℕ → Set X) j := fun h => by
  rcases lt_or_gt_of_ne hj with h' | h'
  · simpa [skeleton, h'] using h.1
  · exact h.2 2 h' trivial

/-- The whole plane as a stratum. -/
def wholePlane : stratumOf (skeleton : ℕ → Set ℂ) 2 ≃ₜ ℂ :=
  (Homeomorph.setCongr stratum_two).trans (Homeomorph.Set.univ ℂ)

/-- The chart of that stratum, with the sign `τ`. -/
def wholeChart (τ : ℤˣ) : OpenPartialHomeomorph (stratumOf (skeleton : ℕ → Set ℂ) 2)
    (SignedModel (fullSpace 2)) :=
  wholePlane.toOpenPartialHomeomorph ≫ₕ (planeChart ≫ₕ (mulSign τ).toOpenPartialHomeomorph)

theorem mem_wholeChart_source (τ : ℤˣ) (x : stratumOf (skeleton : ℕ → Set ℂ) 2) :
    x ∈ (wholeChart τ).source :=
  ⟨trivial, trivial, trivial⟩

/-- The plane as one stratum, oriented with the sign `τ` against the standard orientation. -/
def plane (τ : ℤˣ) : Stratification fullSpace 2 ℂ where
  skeleton := skeleton
  monotone i j hij := by
    simp only [skeleton]
    split_ifs <;> first | exact empty_subset _ | exact Subset.rfl | omega
  skeleton_top := rfl
  orientation := singleChartAtlas planeChart fun _ => trivial
  strataAtlas
    | 2 => singleChartAtlas (wholeChart τ) (mem_wholeChart_source τ)
    | 0 => MaximalAtlas.generate ∅ (fun x => absurd x.2 (notMem_stratum (by omega)))
        fun _ h => absurd h id
    | 1 => MaximalAtlas.generate ∅ (fun x => absurd x.2 (notMem_stratum (by omega)))
        fun _ h => absurd h id
    | j + 3 => MaximalAtlas.generate ∅ (fun x => absurd x.2 (notMem_stratum (by omega)))
        fun _ h => absurd h id
  isModel := Or.inl rfl

variable (τ : ℤˣ)

theorem isOrientedIsoAt_inv {z : ℂ} (hz : z ≠ 0) :
    (plane τ).IsOrientedIsoAt (plane τ) (fun w => w⁻¹) z := by
  refine ⟨MaximalAtlas.isIsoAt_of_chart (mem_singleChartAtlas planeChart fun _ => trivial)
    (mem_singleChartAtlas planeChart fun _ => trivial) invPartial trivial hz trivial
    (smoothGroupoid_le_degreeGroupoid plane_mem_smoothGroupoid), Eventually.of_forall fun w j => ?_,
    fun j hj => ?_⟩
  · show w⁻¹ ∈ skeleton j ↔ w ∈ skeleton j
    simp only [skeleton]
    split_ifs <;> simp
  · obtain rfl : j = 2 := by_contra fun h => notMem_stratum h hj
    let ι := wholePlane.toOpenPartialHomeomorph ≫ₕ
      (invPartial ≫ₕ wholePlane.symm.toOpenPartialHomeomorph)
    refine ⟨ι, Eventually.of_forall fun _ => rfl, MaximalAtlas.isIsoAt_of_chart
      (mem_singleChartAtlas (wholeChart τ) (mem_wholeChart_source τ))
      (mem_singleChartAtlas (wholeChart τ) (mem_wholeChart_source τ)) ι (mem_wholeChart_source τ _)
      ⟨trivial, hz, trivial⟩ (mem_wholeChart_source τ _)
      ((smoothGroupoid _).mem_of_eqOnSource (conj_mem_smoothGroupoid (σ := τ)
        (l := (mulSign τ).toOpenPartialHomeomorph) (fun p _ => isSmoothChangeAt_mulSign τ p)
        (fun p _ => isSmoothChangeAt_mulSign τ p) plane_mem_smoothGroupoid) ⟨?_, fun q _ => ?_⟩)⟩
    · ext q
      simp [wholeChart, ι]
    · simp [wholeChart, ι]

theorem compatible_incl (i k : Bool) (z : ℂ) (h : incl i z ∈ range (incl k)) :
    ∃ φ, (plane τ).IsOrientedIsoAt (plane τ) φ z ∧ incl k ∘ φ =ᶠ[𝓝 z] incl i := by
  by_cases hik : i = k
  · subst hik
    exact ⟨id, Stratification.isOrientedIsoAt_id _ z, EventuallyEq.rfl⟩
  have hz : z ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := h
    cases i <;> cases k <;> first | exact hik rfl | skip
    · change flipFun w = ((0 : ℂ) : OnePoint ℂ) at hw
      have := congrArg flipFun hw
      rw [flipFun_flipFun, flipFun_zero] at this
      exact OnePoint.coe_ne_infty w this
    · change (w : OnePoint ℂ) = flipFun ((0 : ℂ) : OnePoint ℂ) at hw
      rw [flipFun_zero] at hw
      exact OnePoint.coe_ne_infty w hw
  refine ⟨_, isOrientedIsoAt_inv τ hz, ?_⟩
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  cases i <;> cases k <;> first | exact absurd rfl hik | skip
  · show flipFun ((w⁻¹ : ℂ) : OnePoint ℂ) = w
    rw [flipFun_coe (inv_ne_zero hw), inv_inv]
  · show ((w⁻¹ : ℂ) : OnePoint ℂ) = flipFun w
    rw [flipFun_coe hw]

/-- The sphere as one stratum, oriented with the sign `τ` against the complex orientation. -/
def strat : Stratification fullSpace 2 (OnePoint ℂ) :=
  Stratification.glue (fun _ => plane τ) incl isOpenEmbedding_incl exists_mem_range_incl
    (compatible_incl τ) (Or.inl rfl)

theorem skeleton_strat (j : ℕ) : (strat τ).skeleton j = skeleton j := by
  show (⋃ i, incl i '' skeleton j) = skeleton j
  simp only [skeleton]
  split_ifs
  · simp
  · refine eq_univ_of_forall fun w => ?_
    obtain ⟨k, z, hz⟩ := exists_mem_range_incl w
    exact mem_iUnion.2 ⟨k, z, trivial, hz⟩

theorem stratum_strat (j : ℕ) : (strat τ).stratum j = stratumOf skeleton j := by
  rw [Stratification.stratum, funext (skeleton_strat τ)]

/-- The closed surface. -/
def sphere : Closed.{0} 2 where
  carrier := OnePoint ℂ
  strat := strat τ
  isFrontierFinite := by
    have key : ∀ A ∈ (strat τ).strataIn univ, A = univ := by
      rintro A ⟨j, x, hx, rfl⟩
      rw [stratum_strat] at hx ⊢
      obtain rfl : j = 2 := by_contra fun h => notMem_stratum h hx.1
      rw [stratum_two, inter_univ]
      exact Subset.antisymm (subset_univ _)
        (isPreconnected_univ.subset_connectedComponentIn trivial Subset.rfl)
    refine ⟨fun A _ B hB _ => by rw [key B hB, closure_univ]; exact subset_univ _,
      (finite_singleton univ).subset key⟩

theorem hasStarDiscs : (sphere τ).HasStarDiscs := fun x hx => absurd
  ((Set.ext_iff.1 (stratum_strat τ 0) x).1 hx) (notMem_stratum (by omega))

/-- The cylinder has nothing below dimension three. -/
theorem notMem_cylinder {j : ℕ} (hj : j ≠ 3) (x : (Bord.cylinder (sphere τ)).carrier) :
    x ∉ (Bord.cylinder (sphere τ)).strat.stratum j := fun h => by
  obtain ⟨i, rfl, hi⟩ := (Cylinder.mem_stratum_iff (sphere τ).toMfd _ _).1 h
  have hi' : x.1 ∈ stratumOf skeleton i := (Set.ext_iff.1 (stratum_strat τ i) x.1).1 hi
  exact notMem_stratum (by omega) hi'

theorem mem_cylinder_three (x : (Bord.cylinder (sphere τ)).carrier) :
    x ∈ (Bord.cylinder (sphere τ)).strat.stratum 3 := by
  obtain ⟨j, hj⟩ := exists_mem_stratum (Bord.cylinder (sphere τ)).strat x
  obtain rfl : j = 3 := by_contra fun h => notMem_cylinder τ h x hj
  exact hj

theorem hasCoordinates_plane (z : ℂ) : (plane τ).HasCoordinates 2 τ (fun w => toFin w) z :=
  ⟨(Set.ext_iff.1 stratum_two z).2 trivial, wholeChart τ,
    mem_singleChartAtlas (wholeChart τ) (mem_wholeChart_source τ), mem_wholeChart_source τ _,
    Eventually.of_forall fun _ => ⟨mul_one τ, rfl⟩⟩

theorem hasCoordinates_slab (p : ℂ × (Ici 0 : Set ℝ)) :
    (plane τ).prodHalf.HasCoordinates 3 τ (coords slabChart) p :=
  (prodHalf_hasCoordinates (hasCoordinates_plane τ p.1) p.2).congr
    (Eventually.of_forall fun _ _ => rfl)

theorem slabChart_mem : slabChart ∈ (plane τ).prodHalf.orientation.charts :=
  prodHalf_chart_mem (show planeChart ∈ (plane τ).orientation.charts from
    mem_singleChartAtlas planeChart fun _ => trivial)

/-- A slab of the cylinder. -/
def slab : Bool → Stratification halfSpace 3 (ℂ × (Ici 0 : Set ℝ))
  | false => (plane τ).prodHalf
  | true => (plane τ).prodHalf.rev

/-- Its inclusion. -/
def slabMap (i k : Bool) : ℂ × (Ici 0 : Set ℝ) → OnePoint ℂ × unitInterval :=
  Cylinder.incl (sphere τ).toMfd i ∘ Prod.map (incl k) id

theorem isOpenEmbedding_slabMap (i k : Bool) : IsOpenEmbedding (slabMap τ i k) :=
  (Cylinder.isOpenEmbedding_incl (sphere τ).toMfd i).comp
    ((isOpenEmbedding_incl k).prodMap IsOpenEmbedding.id)

theorem isOrientedIsoAt_slabMap (i k : Bool) (q : ℂ × (Ici 0 : Set ℝ)) :
    (slab τ i).IsOrientedIsoAt (Bord.cylinder (sphere τ)).strat (slabMap τ i k) q := by
  have h := (Stratification.isOrientedIsoAt_glue (fun _ => plane τ) incl isOpenEmbedding_incl
    exists_mem_range_incl (compatible_incl τ) (Or.inl rfl) k q.1).prodHalf q.2
  cases i
  · exact h.comp (Cylinder.isOrientedIsoAt_incl (sphere τ).toMfd false (incl k q.1, q.2))
  · exact h.rev.comp (Cylinder.isOrientedIsoAt_incl (sphere τ).toMfd true (incl k q.1, q.2))

theorem exists_bulk_chart (i : Bool) (p : ℂ × (Ici 0 : Set ℝ)) :
    ∃ e, (slab 1 i).IsPositiveChart p e ∧ (slab 1 i).HasCoordinates 3 1 (coords e) p := by
  cases i
  · exact ⟨slabChart, ⟨slabChart_mem 1, ⟨⟨trivial, trivial⟩, trivial⟩, fun _ _ => rfl⟩,
      hasCoordinates_slab 1 p⟩
  · have hdet : 0 < SignedModel.sign (-1) * (mirror : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det := by
      simp [det_mirror, SignedModel.sign]
    refine ⟨slabChartRev, ⟨(plane 1).prodHalf.rev.orientation.trans_mem
      (MaximalAtlas.trans_mem_push (plane 1).prodHalf.orientation _ rfl rev_mem_degreeGroupoid
        (slabChart_mem 1))
      (linearModel_mem_degreeGroupoid hdet), ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩,
      fun _ _ => rfl⟩, ?_⟩
    have := (rev_hasCoordinates (hasCoordinates_slab 1 p)).linear mirror mirror_last (τ := -1) hdet
    rw [neg_mul_neg, one_mul] at this
    exact this

/-- The cylinder over the sphere with one stratum is admissible. -/
theorem isAdmissible_cylinder : (Bord.cylinder (sphere 1)).strat.IsAdmissible where
  stratum_zero := eq_empty_of_forall_notMem (notMem_cylinder 1 (by omega))
  exists_wallChart x hx := absurd hx (notMem_cylinder 1 (by omega) x)
  exists_starChart x hx := absurd hx (notMem_cylinder 1 (by omega) x)
  bulk_oriented y _ := by
    obtain ⟨i, ⟨w, t⟩, rfl⟩ := Cylinder.exists_mem_range_incl (sphere 1).toMfd y
    obtain ⟨k, z, rfl⟩ := exists_mem_range_incl w
    obtain ⟨e, he, he3⟩ := exists_bulk_chart i (z, t)
    have : Nonempty (ℂ × (Ici 0 : Set ℝ)) := ⟨(z, t)⟩
    have hf := isOpenEmbedding_slabMap 1 i k
    have hiso := isOrientedIsoAt_slabMap 1 i k
    refine ⟨moveChart hf e, ⟨transfer_chart hf hiso he.1,
      (mem_moveChart_source hf).2 ⟨(z, t), he.2.1, rfl⟩, fun q hq => ?_⟩, he3.transfer hf hiso⟩
    obtain ⟨r, hr, rfl⟩ := (mem_moveChart_source hf).1 hq
    exact (congrArg Prod.fst (moveChart_apply hf e r)).trans (he.2.2 r hr)

/-- An interior point of the cylinder, in the first slab. -/
def middle : OnePoint ℂ × unitInterval := slabMap τ false false (0, ⟨1, mem_Ici.2 zero_le_one⟩)

instance : Nonempty (ℂ × (Ici 0 : Set ℝ)) := ⟨slabBase⟩

/-- The standard positive chart at that point. -/
def middleChart : OpenPartialHomeomorph (OnePoint ℂ × unitInterval) (SignedModel (halfSpace 3)) :=
  moveChart (isOpenEmbedding_slabMap τ false false) slabChart

theorem coords_middleChart (p : ℂ × (Ici 0 : Set ℝ)) :
    coords (middleChart τ) (slabMap τ false false p) = coords slabChart p :=
  congrArg (fun q : SignedModel (halfSpace 3) => (q.2 : Fin 3 → ℝ))
    (moveChart_apply (isOpenEmbedding_slabMap τ false false) slabChart p)

theorem isPositiveChart_middle :
    (Bord.cylinder (sphere τ)).strat.IsPositiveChart (middle τ) (middleChart τ) := by
  have hf := isOpenEmbedding_slabMap τ false false
  refine ⟨transfer_chart hf (isOrientedIsoAt_slabMap τ false false) (slabChart_mem τ),
    (mem_moveChart_source hf).2 ⟨_, ⟨⟨trivial, trivial⟩, trivial⟩, rfl⟩, fun q hq => ?_⟩
  obtain ⟨r, -, rfl⟩ := (mem_moveChart_source hf).1 hq
  exact congrArg Prod.fst (moveChart_apply hf slabChart r)

theorem coords_middle_pos : 0 < coords (middleChart τ) (middle τ) 2 := by
  rw [middle, coords_middleChart, coords_slabChart]
  simp

/-- The chart shows the orientation of the bulk, which is against the manifold for `τ = -1`. -/
theorem not_isAdmissible_cylinder : ¬ (Bord.cylinder (sphere (-1))).strat.IsAdmissible := fun hS => by
  obtain ⟨e, he, he3⟩ := hS.bulk_oriented (middle (-1)) (mem_cylinder_three _ _)
  have h' : (Bord.cylinder (sphere (-1))).strat.HasCoordinates 3 (-1) (coords (middleChart (-1)))
      (middle (-1)) :=
    ((hasCoordinates_slab (-1) _).transfer (isOpenEmbedding_slabMap (-1) false false)
      (isOrientedIsoAt_slabMap (-1) false false)).congr (Eventually.of_forall fun _ _ => rfl)
  have hpos := coords_middle_pos (-1)
  obtain ⟨-, g, hg, hge⟩ := exists_transition (isPositiveChart_middle (-1)) he hpos
  obtain ⟨g', A, hA, hdet, hge'⟩ := HasCoordinates.exists_transition h' he3
  have heq : g =ᶠ[𝓝 (coords (middleChart (-1)) (middle (-1)))] g' := by
    show ∀ᶠ v in 𝓝 _, g v = g' v
    erw [← map_coords_of_pos (isPositiveChart_middle (-1)).2.1 hpos, eventually_map]
    filter_upwards [hge, hge'] with z hz hz'
    exact hz.trans (hz' (mem_cylinder_three _ _)).symm
  refine not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hA ?_ (hg.congr heq)
  simp [SignedModel.sign] at hdet
  linarith

/-- The flip `t ↦ 1 - t` of the cylinder. -/
def flip (x : OnePoint ℂ × unitInterval) : OnePoint ℂ × unitInterval :=
  (x.1, unitInterval.symm x.2)

/-- The flip on the bulk stratum. -/
def flipStratum (y : (Bord.cylinder (sphere 1)).strat.stratum 3) :
    (Bord.cylinder (sphere 1)).strat.stratum 3 :=
  ⟨flip y.1, mem_cylinder_three 1 _⟩

theorem continuous_flipStratum : Continuous flipStratum :=
  ((by unfold flip; fun_prop : Continuous flip).comp continuous_subtype_val).subtype_mk _

end OrientedStratified.PlainSphere

end
