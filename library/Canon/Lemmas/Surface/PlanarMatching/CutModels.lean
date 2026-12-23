/-
Planar models of cut surfaces as planar models of bands.
-/
import Canon.Lemmas.Surface.PlanarMatching.EmbeddedBands
import Canon.Lemmas.Surface.PlanarMatching.Matched
import Canon.Surface.CutPlanarModel

/-!
# Planar models of cut surfaces as planar models of bands

A planar model of a surface cut along embedded annuli is a planar model for their bands, and
conversely; a move of the plane acts alike on the two descriptions of the punctured plane.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

namespace PlanarMatching

open AxisPunctures

variable {n : ℕ}

/-- The two descriptions of the punctured plane agree. -/
theorem puncturedPlane_eq_complement (n : ℕ) : Surface.puncturedPlane n = complement n := by
  ext z
  simp [Surface.puncturedPlane, complement, eq_comm]

/-- The two descriptions of the points near the ends agree. -/
theorem endPoint_circleExp (l : Option (Fin n)) (r t : ℝ) :
    Surface.endPoint l r (Circle.exp (2 * Real.pi * t)) = endPoint l r t := by
  cases l <;> simp [Surface.endPoint, endPoint, Circle.coe_exp]

/-- A turn traversed in either sense. -/
theorem circleExp_zpow_units (t : ℝ) (s : ℤˣ) :
    Circle.exp (2 * Real.pi * t) ^ (s : ℤ) = Circle.exp (2 * Real.pi * ((s : ℤ) * t)) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Circle.exp_neg]

/-- The inclusion of one description of the punctured plane in the other. -/
def toComplement (n : ℕ) : C(Surface.puncturedPlane n, complement n) :=
  ⟨fun z => ⟨z.1, puncturedPlane_eq_complement n ▸ z.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The inverse inclusion. -/
def ofComplement (n : ℕ) : C(complement n, Surface.puncturedPlane n) :=
  ⟨fun z => ⟨z.1, (puncturedPlane_eq_complement n).symm ▸ z.2⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Loops in one description of the punctured plane as loops in the other. -/
def toComplementHom (n : ℕ) :
    FundamentalGroup (Surface.puncturedPlane n) (Surface.puncturedPlaneBase n) →*
      FundamentalGroup (complement n) (base n) :=
  FundamentalGroup.map (toComplement n) (Surface.puncturedPlaneBase n)

/-- The inverse map of loops. -/
def ofComplementHom (n : ℕ) :
    FundamentalGroup (complement n) (base n) →*
      FundamentalGroup (Surface.puncturedPlane n) (Surface.puncturedPlaneBase n) :=
  FundamentalGroup.map (ofComplement n) (base n)

/-- Changing the description twice changes nothing. -/
theorem toComplementHom_ofComplementHom (d : FundamentalGroup (complement n) (base n)) :
    toComplementHom n (ofComplementHom n d) = d := by
  induction d using Path.Homotopic.Quotient.ind with | mk p => ?_
  rfl

/-- A sign as a rotation, `1` or the half turn. -/
def unitRotation (s : ℤˣ) : Circle :=
  ⟨((s : ℤ) : ℂ), by rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Submonoid.unitSphere]⟩

/-- The rotation of the sign `1` is trivial. -/
theorem unitRotation_one : unitRotation 1 = 1 :=
  Circle.ext (by simp [unitRotation])

/-- The move given by a move of the other description, turning by its signs at the punctures. -/
def PlaneMove.toSurface (h : AxisPunctures.PlaneMove n) : Surface.PlaneMove n :=
  ⟨h.toDiffeo, h.perm, fun k => unitRotation (h.sign k), h.eventually_eq_self, h.map_base,
    h.eventually_eq⟩

/-- The move acts alike on both descriptions. -/
theorem toComplementHom_hom (h : AxisPunctures.PlaneMove n)
    (c : FundamentalGroup (Surface.puncturedPlane n) (Surface.puncturedPlaneBase n)) :
    toComplementHom n ((PlaneMove.toSurface h).hom c) = h.hom (toComplementHom n c) := by
  rw [Surface.PlaneMove.hom, AxisPunctures.PlaneMove.hom, pushHom,
    FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  induction c using Path.Homotopic.Quotient.ind with | mk p => ?_
  rfl

/-- Ties by paths with the same values, of loops with the same values, are equal. -/
theorem tie_mk_congr {X : Type*} [TopologicalSpace X] {x a a' : X} {r : Path x a}
    {r' : Path x a'} {p : Path a a} {p' : Path a' a'} (hr : ∀ t, r t = r' t)
    (hp : ∀ t, p t = p' t) :
    tie (Path.Homotopic.Quotient.mk r) (Path.Homotopic.Quotient.mk p) =
      tie (Path.Homotopic.Quotient.mk r') (Path.Homotopic.Quotient.mk p') := by
  obtain rfl : a = a' := by simpa using hr 1
  rw [Path.ext (funext hr), Path.ext (funext hp)]

/-- Moving the base point along a path is tying along the reversed path. -/
theorem fundamentalGroupMulEquivOfPath_eq {X : Type*} [TopologicalSpace X] {x a : X}
    (p : Path x a) (c : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath p c = tieHom (Path.Homotopic.Quotient.mk p.symm) c := by
  change (Path.Homotopic.Quotient.mk p).symm.trans (Path.Homotopic.Quotient.trans c
    (Path.Homotopic.Quotient.mk p)) = ((Path.Homotopic.Quotient.mk p.symm).trans c).trans
    (Path.Homotopic.Quotient.mk p.symm).symm
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
    Path.Homotopic.Quotient.trans_assoc]

/-- A tie undone after a conjugation is a move of the base point along the composed path. -/
theorem eq_of_tieHom_eq_conj {X : Type*} [TopologicalSpace X] {y b : X} (u : Path b y)
    (q : Path b b) (Y : FundamentalGroup X y) (Z : FundamentalGroup X b)
    (h : tieHom (Path.Homotopic.Quotient.mk u) Y =
      fromPath (Path.Homotopic.Quotient.mk q) * Z * (fromPath (Path.Homotopic.Quotient.mk q))⁻¹) :
    Y = fundamentalGroupMulEquivOfPath (q.trans u) Z := by
  have h1 : fundamentalGroupMulEquivOfPath u (tieHom (Path.Homotopic.Quotient.mk u) Y) = Y := by
    rw [fundamentalGroupMulEquivOfPath_eq]
    change tieHom _ (tie _ _) = _
    rw [tie_tie, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans, tie,
      Path.Homotopic.Quotient.refl_trans]
    change Y.trans (Path.Homotopic.Quotient.refl y).symm = Y
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  have h2 : fundamentalGroupMulEquivOfPath u
      (fromPath (Path.Homotopic.Quotient.mk q) * Z *
        (fromPath (Path.Homotopic.Quotient.mk q))⁻¹) =
      fundamentalGroupMulEquivOfPath (q.trans u) Z := by
    rw [fundamentalGroupMulEquivOfPath_eq, fundamentalGroupMulEquivOfPath_eq]
    rw [show fromPath (Path.Homotopic.Quotient.mk q) * Z *
      (fromPath (Path.Homotopic.Quotient.mk q))⁻¹ =
        tie (Path.Homotopic.Quotient.mk q.symm) Z from ?_, tie_tie]
    · rw [Path.trans_symm, Path.Homotopic.Quotient.mk_trans]; rfl
    · rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def, tie,
        ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
        Path.Homotopic.Quotient.trans_assoc]
  rw [← h2, ← h, h1]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g : ℕ}
  {e : Fin g → Circle × ℝ → S}

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- The complements of the cores agree. -/
theorem coreCompl_bandOf_eq (e : Fin g → Circle × ℝ → S) :
    coreCompl (fun i => bandOf (e i)) = Surface.coreComplement e :=
  coreCompl_bandOf e

/-- Below some radius a planar model of a cut surface is in polar coordinates at all ends. -/
theorem exists_radius (M : Surface.PlanarModel (𝓡 2) e n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ * (n + 4) ≤ 1 ∧ ∀ k r t, 0 < r → r < ρ →
      M.chart (endPoint (M.endEquiv k) r ((M.sign k : ℤ) * t)) =
        bandOf (e k.1) (t, coreSide k.2 * r) := by
  obtain ⟨ρ, hρ, hM⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 M.eventually_chart_endPoint)
  refine ⟨min ρ (1 / (n + 4)), lt_min hρ (by positivity), ?_, fun k r t hr hrρ => ?_⟩
  · calc min ρ (1 / ((n : ℝ) + 4)) * (n + 4) ≤ 1 / ((n : ℝ) + 4) * (n + 4) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 := by field_simp
  · have h := hM ⟨hr, hrρ.trans_le (min_le_left _ _)⟩ k (Circle.exp (2 * Real.pi * t))
    rw [circleExp_zpow_units, endPoint_circleExp] at h
    refine h.trans ?_
    rcases k with ⟨i, _ | _⟩ <;> simp [bandOf, annulusCover, coreSide]

/-- The planar model for the bands given by one of a cut surface. -/
def PlanarModel.ofSurface (M : Surface.PlanarModel (𝓡 2) e n) :
    PlanarModel (fun i => bandOf (e i)) n where
  endEquiv := M.endEquiv
  toFun := M.chart
  invFun := M.chart.symm
  sign := M.sign
  radius := (exists_radius M).choose
  radius_pos := (exists_radius M).choose_spec.1
  radius_le := (exists_radius M).choose_spec.2.1
  contMDiffOn_toFun := by
    rw [← puncturedPlane_eq_complement, ← M.source_chart]; exact M.contMDiffOn_chart
  contMDiffOn_invFun := by
    rw [coreCompl_bandOf_eq, ← M.target_chart]; exact M.contMDiffOn_chart_symm
  mapsTo_toFun := by
    rw [← puncturedPlane_eq_complement, coreCompl_bandOf_eq, ← M.source_chart, ← M.target_chart]
    exact M.chart.mapsTo
  mapsTo_invFun := by
    rw [← puncturedPlane_eq_complement, coreCompl_bandOf_eq, ← M.source_chart, ← M.target_chart]
    exact M.chart.mapsTo_symm
  leftInvOn := by rw [← puncturedPlane_eq_complement, ← M.source_chart]; exact M.chart.leftInvOn
  rightInvOn := by rw [coreCompl_bandOf_eq, ← M.target_chart]; exact M.chart.rightInvOn
  toFun_endPoint := (exists_radius M).choose_spec.2.2

/-- The planar model of a surface cut along disjoint embedded annuli given by one for the bands. -/
def PlanarModel.toSurface (N : PlanarModel (fun i => bandOf (e i)) n)
    (he : ∀ i, Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (e i) := by assumption)
    (hd : Pairwise (Disjoint on fun i => range (e i)) := by assumption) :
    Surface.PlanarModel (𝓡 2) e n where
  isSmoothEmbedding := he
  pairwise_disjoint := hd
  endEquiv := N.endEquiv
  chart :=
    { toFun := N.toFun
      invFun := N.invFun
      source := complement n
      target := coreCompl fun i => bandOf (e i)
      map_source' := N.mapsTo_toFun
      map_target' := N.mapsTo_invFun
      left_inv' := N.leftInvOn
      right_inv' := N.rightInvOn }
  sign := N.sign
  source_chart := (puncturedPlane_eq_complement n).symm
  target_chart := coreCompl_bandOf_eq e
  contMDiffOn_chart := N.contMDiffOn_toFun
  contMDiffOn_chart_symm := N.contMDiffOn_invFun
  eventually_chart_endPoint k := by
    filter_upwards [Ioo_mem_nhdsGT N.radius_pos] with r hr w
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨t, rfl⟩ : ∃ t, θ = 2 * Real.pi * t :=
      ⟨θ / (2 * Real.pi), by field_simp⟩
    rw [circleExp_zpow_units, endPoint_circleExp]
    refine (N.toFun_endPoint k r t hr.1 hr.2).trans ?_
    rcases k with ⟨i, _ | _⟩ <;> simp [bandOf, annulusCover, coreSide]

/-- The comparison homomorphism is the action of the chart of the model for the bands. -/
theorem comparisonHom_eq (M : Surface.PlanarModel (𝓡 2) e n)
    (c : FundamentalGroup (Surface.puncturedPlane n) (Surface.puncturedPlaneBase n)) :
    M.comparisonHom c = (PlanarModel.ofSurface M).hom (toComplementHom n c) := by
  induction c using Path.Homotopic.Quotient.ind with | mk p => ?_
  rfl

/-- The comparison homomorphism of the model of a cut surface given by one for the bands. -/
theorem comparisonHom_toSurface (N : PlanarModel (fun i => bandOf (e i)) n)
    (c : FundamentalGroup (Surface.puncturedPlane n) (Surface.puncturedPlaneBase n))
    (he : ∀ i, Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (e i) := by assumption)
    (hd : Pairwise (Disjoint on fun i => range (e i)) := by assumption) :
    (N.toSurface he hd).comparisonHom c = N.hom (toComplementHom n c) := by
  induction c using Path.Homotopic.Quotient.ind with | mk p => ?_
  rfl

end PlanarMatching

end
