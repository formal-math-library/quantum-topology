/-
The annulus cut along a radial arc is a square.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Skein.AnnulusArc
import Canon.Lemmas.Skein.PlaneMarkedCurves
import Canon.Lemmas.Surface.IntervalCircle
import Canon.Skein.SimpleMulticurveClass

/-!
# The annulus cut along a radial arc

The closed annulus `[0, 1] × Circle`, with a marked point on each of its two boundary circles,
has the radial arc `t ↦ (t, 1)` between the two marked points. The arc is simple, and it is not a
boundary arc, because its two ends lie on different boundary circles. The map
`(t, s) ↦ (t, exp (2 π i s))` from the square `[0, 1] × [0, 1]` wraps the square once around the
annulus: it glues the sides `s = 0` and `s = 1` of the square along the arc.

## Main definitions and statements

* `Skein.AnnulusArcCutting.radialArc`: the radial arc as a curve of the marked annulus.
* `Skein.AnnulusArcCutting.isSimpleMulticurve_radialArc`,
  `Skein.AnnulusArcCutting.not_range_subset_boundary_of_homotopic`: it is simple and is not a
  boundary arc.
* `Skein.AnnulusArcCutting.wrap`: the map of the square to the annulus; it is smooth and
  preserves orientation (`contMDiff_wrap`, `preserves_wrap`), it is a bijection away from the arc
  (`bijOn_wrap`), and over a point of the arc there are two opposite points of the sides of the
  square (`preimage_wrap_radialArc`).
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.AnnulusArcCutting

open HomotopicMulticurves

/-- The model vector space of the annulus and of the square has dimension two. -/
theorem finrankFact :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

attribute [local instance] finrankFact

/-- The orientation of the annulus `[0, 1] × Circle`: the product of the orientation of the
interval from `0` to `1` and the counterclockwise orientation of the circle. -/
abbrev annulusOrientation :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (Icc (0 : ℝ) 1 × Circle) :=
  (Manifold.Orientation.icc 0 1).prod Surface.circleOrientation

/-- The orientation of the square `[0, 1] × [0, 1]`: the product of the orientations of the two
intervals from `0` to `1`. -/
abbrev squareOrientation :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
  (Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1)

/-! ### The radial arc -/

/-- The set `M` of marked points of the annulus `[0, 1] × Circle` contains the two ends of the
radial path `t ↦ (t, 1)` and no other point of it. -/
def IsRadialMarking (M : Set (Icc (0 : ℝ) 1 × Circle)) : Prop :=
  AnnulusArc.radialPath 0 ∈ M ∧ AnnulusArc.radialPath 1 ∈ M ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, AnnulusArc.radialPath t ∉ M

/-- The two marked points of the annulus `[0, 1] × Circle`: the point `1` of each of its two
boundary circles. -/
def marked : Set (Icc (0 : ℝ) 1 × Circle) := {AnnulusArc.radialPath 0, AnnulusArc.radialPath 1}

/-- The two ends of the radial path, and no other point of it, are marked. -/
theorem isRadialMarking_marked : IsRadialMarking marked := by
  refine ⟨Or.inl rfl, Or.inr rfl, fun t ht h => ?_⟩
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases h with h | h
  · exact ht.1.ne' (AnnulusArc.injOn_radialPath (Ioo_subset_Icc_self ht) z0 h)
  · exact ht.2.ne (AnnulusArc.injOn_radialPath (Ioo_subset_Icc_self ht) z1 h)

/-- All the points of the annulus away from the radial arc, together with the two ends of the
arc: an infinite set of marked points for which the radial arc is still an arc. -/
def offArc : Set (Icc (0 : ℝ) 1 × Circle) := {p | p.2 ≠ 1} ∪ marked

/-- The two ends of the radial path, and no other point of it, lie in `offArc`. -/
theorem isRadialMarking_offArc : IsRadialMarking offArc :=
  ⟨Or.inr isRadialMarking_marked.1, Or.inr isRadialMarking_marked.2.1, fun t ht h =>
    h.elim (fun h => h rfl) (isRadialMarking_marked.2.2 t ht)⟩

/-- The set `offArc` is infinite. -/
theorem infinite_offArc : offArc.Infinite := by
  have : Infinite (Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
  refine infinite_of_injective_forall_mem
    (f := fun t : Icc (0 : ℝ) 1 => (t, Circle.exp Real.pi)) (fun a b h => congrArg Prod.fst h)
    fun t => Or.inl fun h => ?_
  have h' : Circle.exp Real.pi = 1 := h
  rw [Circle.exp_eq_one] at h'
  obtain ⟨n, hn⟩ := h'
  have h1 : (2 * n : ℝ) = 1 := by
    have h2 : Real.pi * (2 * n - 1) = 0 := by linear_combination -hn
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h Real.pi_pos.ne'
    · linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h1
  omega

variable {M : Set (Icc (0 : ℝ) 1 × Circle)}

/-- The radial arc `t ↦ (t, 1)` of the annulus, from one boundary circle to the other, as a
curve of the annulus with the marked points `M`. -/
def radialArc (hM : IsRadialMarking M) :
    MarkedCurve ((𝓡∂ 1).prod (𝓡 1)) (Icc (0 : ℝ) 1 × Circle) M :=
  ⟨(false, AnnulusArc.radialPath), fun h => Bool.noConfusion h,
    fun _ t => by simp [AnnulusArc.radialPath],
    by simpa [MarkedCurve.domain] using AnnulusArc.contMDiffOn_radialPath,
    fun t ht => by
      simp only [MarkedCurve.domain, Bool.false_eq_true, if_false] at ht ⊢
      exact AnnulusArc.mfderivWithin_radialPath_ne_zero ht,
    fun _ => ⟨hM.1, hM.2.1⟩,
    fun t ht => hM.2.2 t (ht.resolve_left fun h => Bool.noConfusion h)⟩

/-- The radial arc is an arc, not a loop. -/
theorem radialArc_loop (hM : IsRadialMarking M) : (radialArc hM).loop = false := rfl

/-- The map of the radial arc is the radial path `t ↦ (t, 1)`. -/
theorem radialArc_toFun (hM : IsRadialMarking M) :
    (radialArc hM).toFun = AnnulusArc.radialPath := rfl

/-- The points of the radial arc are the points of the annulus whose second coordinate is `1`. -/
theorem range_radialArc (hM : IsRadialMarking M) : range (radialArc hM).toFun = {p | p.2 = 1} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro hp
    refine ⟨(p.1 : ℝ), Prod.ext ?_ hp.symm⟩
    simp [radialArc_toFun, AnnulusArc.radialPath]

open Classical in
/-- The radial arc is simple: it does not meet itself, and its two ends are different. -/
theorem isSimpleMulticurve_radialArc (hM : IsRadialMarking M) :
    IsSimpleMulticurve ({radialArc hM} : Multiset (MarkedCurve ((𝓡∂ 1).prod (𝓡 1))
      (Icc (0 : ℝ) 1 × Circle) M)) := by
  have key := PlaneMarkedCurve.strands_of_nodup (Multiset.nodup_singleton (radialArc hM))
    (fun c => MarkedCurve.params c.loop) (fun c => c.toFun) (fun c => c.outward) M
    (fun c hc d hd t ht u hu heq hne => by
      rw [Multiset.mem_singleton] at hc hd
      subst hc hd
      exact absurd (AnnulusArc.injOn_radialPath ht hu heq)
        (hne.resolve_left fun h' => h' rfl))
  refine ⟨fun p => ⟨(key p).1, (key p).2.1⟩, fun p => (key p).2.2, fun c hc => ?_⟩
  rw [Multiset.mem_singleton] at hc
  subst hc
  refine ⟨fun hu => Bool.noConfusion hu.1, fun hu => ?_⟩
  exact zero_ne_one (AnnulusArc.injOn_radialPath (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) hu.2.2.1)

/-- The radial arc is not a boundary arc: an arc homotopic to it joins the two boundary circles
of the annulus, so it is not contained in the boundary. -/
theorem not_range_subset_boundary_of_homotopic (hM : IsRadialMarking M)
    (y : MarkedCurve ((𝓡∂ 1).prod (𝓡 1)) (Icc (0 : ℝ) 1 × Circle) M)
    (h : (radialArc hM).Homotopic y) :
    ¬range y.toFun ⊆ ((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle) := by
  intro hsub
  obtain ⟨F, hF, h0, h1⟩ := h
  have hl0 : (F 0).loop = false := by rw [h0]; rfl
  have hl : (F 1).loop = false := (hF.1 1).trans hl0
  have hends := hF.2.2 hl0 1
  rw [h0, radialArc_toFun] at hends
  have hc : ContinuousOn (F 1).toFun (Icc 0 1) := by
    have := (F 1).2.2.2.1.continuousOn
    change ContinuousOn (F 1).toFun (MarkedCurve.domain (F 1).loop) at this
    rwa [hl, PlaneMarkedCurve.domain_false] at this
  have hpre : IsPreconnected ((F 1).toFun '' Icc 0 1) := isPreconnected_Icc.image _ hc
  have hsub' : (F 1).toFun '' Icc 0 1 ⊆
      ((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle) := by
    rintro _ ⟨t, -, rfl⟩
    rcases h1 with h1 | h1
    · exact hsub ⟨t, by rw [h1]⟩
    · exact hsub ⟨1 - t, by rw [h1]⟩
  have m0 : (F 1).toFun 0 ∈ (F 1).toFun '' Icc 0 1 :=
    mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
  have m1 : (F 1).toFun 1 ∈ (F 1).toFun '' Icc 0 1 :=
    mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)
  have hcomp := connectedComponentIn_eq (hpre.subset_connectedComponentIn m0 hsub' m1)
  rw [hends.1, hends.2] at hcomp
  exact AnnulusArc.connectedComponentIn_boundary_ne hcomp

/-! ### The square wrapped around the annulus -/

/-- The map `(t, s) ↦ (t, exp (2 π i s))` of the square `[0, 1] × [0, 1]` onto the annulus
`[0, 1] × Circle`, which wraps the second side of the square once around the circle. -/
def wrap : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 × Circle :=
  Prod.map id Surface.intervalCircle

/-- The map `wrap` sends the point `(t, s)` of the square to `(t, Surface.intervalCircle s)`. -/
theorem wrap_apply (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    wrap p = (p.1, Surface.intervalCircle p.2) := rfl

/-- The map `wrap` of the square to the annulus is continuous. -/
theorem continuous_wrap : Continuous wrap :=
  continuous_id.prodMap Surface.continuous_intervalCircle

/-- The map `wrap` of the square to the annulus is smooth. -/
theorem contMDiff_wrap : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ wrap :=
  contMDiff_id.prodMap Surface.contMDiff_intervalCircle

/-- The map of the square onto the annulus preserves the product orientations. -/
theorem preserves_wrap : squareOrientation.Preserves annulusOrientation wrap := fun p =>
  Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
    (Surface.preserves_intervalCircle p.2) mdifferentiableAt_id
    (Surface.contMDiff_intervalCircle.mdifferentiable (by simp) p.2)

/-- The map of the square to the annulus is surjective. -/
theorem surjective_wrap : Function.Surjective wrap := by
  rintro ⟨t, w⟩
  obtain ⟨s, hs⟩ := Surface.surjective_intervalCircle w
  exact ⟨(t, s), Prod.ext rfl hs⟩

/-- Two points of the square have the same image in the annulus exactly when they are equal or
lie opposite to one another on the sides `s = 0` and `s = 1`. -/
theorem wrap_eq_wrap_iff (p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    wrap p = wrap q ↔ p.1 = q.1 ∧ (p.2 = q.2 ∨ (p.2 = ⊥ ∧ q.2 = ⊤) ∨ (p.2 = ⊤ ∧ q.2 = ⊥)) := by
  rw [wrap_apply, wrap_apply, Prod.mk.injEq, Surface.intervalCircle_eq_iff]

/-- The wrapping map of the interval takes the value `1` at the two ends only. -/
theorem intervalCircle_eq_one_iff (s : Icc (0 : ℝ) 1) :
    Surface.intervalCircle s = 1 ↔ s = ⊥ ∨ s = ⊤ := by
  have h1 : Surface.intervalCircle (⊥ : Icc (0 : ℝ) 1) = 1 := by
    rw [Surface.intervalCircle_apply, Icc.coe_bot, mul_zero, Circle.exp_zero]
  rw [← h1, Surface.intervalCircle_eq_iff]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

/-- The points of the square over the radial arc are the points of the two sides `s = 0` and
`s = 1`. -/
theorem wrap_mem_range_radialArc_iff (hM : IsRadialMarking M)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    wrap p ∈ range (radialArc hM).toFun ↔ p.2 = ⊥ ∨ p.2 = ⊤ := by
  rw [range_radialArc]
  exact intervalCircle_eq_one_iff p.2

/-- The points of the square over the radial arc are boundary points of the square. -/
theorem preimage_range_radialArc_subset_boundary (hM : IsRadialMarking M) :
    wrap ⁻¹' range (radialArc hM).toFun ⊆
      ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := by
  intro p hp
  rw [mem_preimage, wrap_mem_range_radialArc_iff] at hp
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  exact Or.inl ⟨mem_univ _, hp⟩

/-- Away from the radial arc the map of the square to the annulus is a bijection. -/
theorem bijOn_wrap (hM : IsRadialMarking M) :
    BijOn wrap (wrap ⁻¹' range (radialArc hM).toFun)ᶜ (range (radialArc hM).toFun)ᶜ := by
  refine ⟨fun p hp => hp, fun p hp q hq h => ?_, fun a ha => ?_⟩
  · rw [mem_compl_iff, mem_preimage, wrap_mem_range_radialArc_iff] at hp hq
    obtain ⟨h1, h2 | ⟨h2, -⟩ | ⟨h2, -⟩⟩ := (wrap_eq_wrap_iff p q).1 h
    · exact Prod.ext h1 h2
    · exact absurd (Or.inl h2) hp
    · exact absurd (Or.inr h2) hp
  · obtain ⟨p, rfl⟩ := surjective_wrap a
    exact ⟨p, ha, rfl⟩

/-- Over a point of the radial arc there are the two opposite points of the sides `s = 0` and
`s = 1` of the square. -/
theorem preimage_wrap_radialArc (hM : IsRadialMarking M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    wrap ⁻¹' {(radialArc hM).toFun t} =
      {((⟨t, ht⟩ : Icc (0 : ℝ) 1), (⊥ : Icc (0 : ℝ) 1)), ((⟨t, ht⟩ : Icc (0 : ℝ) 1), ⊤)} := by
  have hrt : (radialArc hM).toFun t = wrap ((⟨t, ht⟩ : Icc (0 : ℝ) 1), (⊥ : Icc (0 : ℝ) 1)) := by
    rw [wrap_apply, radialArc_toFun]
    refine Prod.ext ?_ ((intervalCircle_eq_one_iff ⊥).2 (Or.inl rfl)).symm
    simp [AnnulusArc.radialPath, projIcc_of_mem zero_le_one ht]
  ext p
  rw [mem_preimage, mem_singleton_iff, hrt, wrap_eq_wrap_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2 | ⟨h2, -⟩ | ⟨h2, -⟩⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (rfl | rfl)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- The two ends of the interval are different. -/
theorem bot_ne_top : (⊥ : Icc (0 : ℝ) 1) ≠ ⊤ := fun h => by
  have h' := congrArg Subtype.val h
  rw [Icc.coe_bot, Icc.coe_top] at h'
  exact zero_ne_one h'

/-- A point of the radial arc has exactly two preimages in the square. -/
theorem ncard_preimage_wrap_radialArc (hM : IsRadialMarking M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (wrap ⁻¹' {(radialArc hM).toFun t}).ncard = 2 := by
  rw [preimage_wrap_radialArc hM ht]
  exact ncard_pair fun h => bot_ne_top (congrArg Prod.snd h)

/-- The four corners of the square. -/
def corners : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
  ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ×ˢ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1))

/-- The points of the square over the two marked points of the annulus are its four corners. -/
theorem preimage_wrap_marked : wrap ⁻¹' marked = corners := by
  ext p
  have h0 : wrap p = AnnulusArc.radialPath 0 ↔ p.1 = ⊥ ∧ Surface.intervalCircle p.2 = 1 := by
    rw [wrap_apply, AnnulusArc.radialPath, Prod.mk.injEq]
    refine and_congr ⟨fun h => Subtype.ext (by rw [h]; simp), fun h => Subtype.ext ?_⟩ Iff.rfl
    rw [h]; simp
  have h1 : wrap p = AnnulusArc.radialPath 1 ↔ p.1 = ⊤ ∧ Surface.intervalCircle p.2 = 1 := by
    rw [wrap_apply, AnnulusArc.radialPath, Prod.mk.injEq]
    refine and_congr ⟨fun h => Subtype.ext (by rw [h]; simp), fun h => Subtype.ext ?_⟩ Iff.rfl
    rw [h]; simp
  rw [mem_preimage, marked, mem_insert_iff, mem_singleton_iff, h0, h1, intervalCircle_eq_one_iff,
    corners, mem_prod, mem_insert_iff, mem_singleton_iff, mem_insert_iff, mem_singleton_iff]
  tauto

/-- The square has four corners. -/
theorem ncard_corners : corners.ncard = 4 := by
  have h2 : ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)).ncard = 2 := ncard_pair bot_ne_top
  rw [corners, ncard_prod, h2]

/-- The set of the corners of the square is finite. -/
theorem finite_corners : corners.Finite :=
  (toFinite _).prod (toFinite _)

end Skein.AnnulusArcCutting
