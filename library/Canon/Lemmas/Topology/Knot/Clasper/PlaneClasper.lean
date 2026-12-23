import Canon.Lemmas.Topology.Knot.Clasper.PlaneBand
import Canon.Topology.Knot.Clasper.Basic
import Canon.Skein.OrientedBalls
import Canon.Topology.ManifoldGraph.SingleChartOrientation

/-!
# The I-shaped claspers in `ℂ × ℝ`

Two unit discs, or two annuli, in the plane `ℂ × {0}` with centres `BasicClasper.center`, joined
by one band along the real axis: a clasper for the empty link of `ℂ × ℝ` with two constituents of
one kind, leaves (`PlaneClasper.leafClasper`, a basic clasper) or disk-leaves
(`PlaneClasper.diskClasper`). The band, the empty link and the laws of the two pieces come from
`Canon.Lemmas.Topology.Knot.Clasper.PlaneBand`. The file also holds the standard orientation of
`ℂ × ℝ` and circles in vertical planes, which give links for these claspers.

These claspers serve as the standard examples.
-/

noncomputable section

namespace PlaneClasper

open Set unitInterval Clasper
open scoped Manifold ContDiff

/-- The real dimension of `ℂ × ℝ` is `3`. -/
theorem finrank_eq_three : Module.finrank ℝ (ℂ × ℝ) = 3 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]

/-- `ℂ × ℝ` has real dimension `3`, as an instance inside this namespace. -/
local instance fact_finrank : Fact (Module.finrank ℝ (ℂ × ℝ) = 3) := ⟨finrank_eq_three⟩

/-- The orientation of `ℂ × ℝ` pulled back from the standard orientation of `ℝ³`. -/
def orientation : ManifoldOrientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) :=
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℂ × ℝ :=
    ((Complex.equivRealProdLm.prodCongr (LinearEquiv.refl ℝ ℝ)).trans
      (LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)).symm
  ManifoldOrientation.ofSingleChart (fun _ _ => by simp only [extChartAt_model_space_eq_id])
    (Orientation.reindex ℝ (ℂ × ℝ)
      (finCongr ((Fact.out : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3).symm.trans L.finrank_eq))
      (Orientation.map (Fin 3) L Canon.Skein.StandardBall.orientation))

/-- The constituent `c` of kind `κ`: `z ↦ (cᵢ + z, 0)` on the model of `κ`. -/
def piece (κ : ConstituentKind) (c : Fin 2) : C(κ.model, ℂ × ℝ) :=
  ⟨fun z => (BasicClasper.center c + (z : ℂ), 0), by fun_prop⟩

/-- A point of the model of a leaf or of a disk-leaf has norm at most `1`. -/
theorem norm_le_one_of_mem {κ : ConstituentKind} (hκ : κ = .leaf ∨ κ = .diskLeaf)
    (z : κ.model) : ‖(z : ℂ)‖ ≤ 1 := by
  rcases hκ with rfl | rfl
  · exact z.2.2
  · exact mem_closedBall_zero_iff.1 z.2

/-- A point of the unit circle lies in the model of a leaf and of a disk-leaf. -/
theorem mem_model_of_norm_eq_one {κ : ConstituentKind} (hκ : κ = .leaf ∨ κ = .diskLeaf)
    {z : ℂ} (hz : ‖z‖ = 1) : z ∈ κ.model := by
  rcases hκ with rfl | rfl
  · show 1 / 2 ≤ _ ∧ _ ≤ 1
    rw [hz]; norm_num
  · exact mem_closedBall_zero_iff.2 hz.le

/-- The model of a leaf and of a disk-leaf lies in the closed unit disc. -/
theorem model_subset_closedBall {κ : ConstituentKind} (hκ : κ = .leaf ∨ κ = .diskLeaf) :
    κ.model ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz =>
  mem_closedBall_zero_iff.2 (norm_le_one_of_mem hκ ⟨z, hz⟩)

/-- The model of a leaf and of a disk-leaf contains the unit circle. -/
theorem sphere_subset_model {κ : ConstituentKind} (hκ : κ = .leaf ∨ κ = .diskLeaf) :
    Metric.sphere (0 : ℂ) 1 ⊆ κ.model := fun _ hz =>
  mem_model_of_norm_eq_one hκ (mem_sphere_zero_iff_norm.1 hz)

/-- The I-shaped clasper in `ℂ × ℝ` whose two constituents both have the kind `κ`, a leaf or a
disk-leaf, joined by one band. -/
def iClasper (κ : ConstituentKind) (hκ : κ = .leaf ∨ κ = .diskLeaf) : Clasper link where
  Constituent := Fin 2
  kind _ := κ
  Edge := Unit
  target := target
  piece := piece κ
  piece_tame c := exists_thickening _ _
  band _ := band
  piece_injective := piece_injective_of (S := fun _ => κ.model) fun _ => model_subset_closedBall hκ
  band_injective := band_injective_unit
  end_mem _ b t := exists_end (S := fun _ => κ.model) (fun _ => sphere_subset_model hκ) b t
  band_meets _ p c z h :=
    band_meets_of (S := fun _ => κ.model) (fun _ => model_subset_closedBall hκ) p c z h
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := ⟨fun _ _ x _ => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  diskLeaf_meets _ _ :=
    ⟨Set.finite_empty.subset fun _ ⟨x, _⟩ => isEmptyElim x, fun _ x _ => isEmptyElim x⟩
  card_ends c := by
    rw [Nat.card_eq_fintype_card]
    rcases hκ with rfl | rfl <;> fin_cases c <;> rfl
  output c := absurd c.2 (by rcases hκ with rfl | rfl <;> simp)
  target_output c := absurd c.2 (by rcases hκ with rfl | rfl <;> simp)

/-- Habiro's basic clasper in `ℂ × ℝ`: two leaves joined by one band. -/
def leafClasper : Clasper link := iClasper .leaf (.inl rfl)

/-- The I-shaped clasper in `ℂ × ℝ` with two disk-leaves joined by one band. -/
def diskClasper : Clasper link := iClasper .diskLeaf (.inr rfl)

/-- The pattern on `ℂ × ℝ` with one circle and no arcs. -/
def circPattern : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  circles := Unit
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

/-- The projection of the source of `circPattern` onto its one circle. -/
def proj : C(circPattern.Source, Circle) :=
  ⟨Sum.elim (fun x => x.2) (fun x => x.1.elim),
    continuous_sum_dom.2 ⟨continuous_sigma fun _ => continuous_id, continuous_sigma (·.elim)⟩⟩

/-- The projection onto the circle is injective. -/
theorem proj_injective : Function.Injective proj := by
  rintro (⟨⟨⟩, ζ⟩ | ⟨a, _⟩) (⟨⟨⟩, ζ'⟩ | ⟨a', _⟩) h
  · cases h; rfl
  · exact a'.elim
  · exact a.elim
  · exact a.elim

/-- The translation `(w, z) ↦ (w, z + h)` of `ℂ × ℝ` along the height. -/
def shift (h : ℝ) : C(ℂ × ℝ, ℂ × ℝ) := ⟨fun p => (p.1, p.2 + h), by fun_prop⟩

/-- The translation along the height is a homeomorphism. -/
def shiftHomeomorph (h : ℝ) : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  (Homeomorph.refl ℂ).prodCongr (Homeomorph.addRight h)

/-- The thickened circle `(ζ, s, u) ↦ (-5 + r Re ζ + i (s - ½)/5, r Im ζ + h)`,
`r = 3 + (u - ½)/5`, at height `h`. -/
def thick (h : ℝ) (x : Circle × I × I) : ℂ × ℝ :=
  (((-5 + (3 + ((x.2.2 : ℝ) - 1 / 2) / 5) * (x.1 : ℂ).re : ℝ) : ℂ) +
      ((((x.2.1 : ℝ) - 1 / 2) / 5 : ℝ) : ℂ) * Complex.I,
    (3 + ((x.2.2 : ℝ) - 1 / 2) / 5) * (x.1 : ℂ).im + h)

/-- The thickened circle is continuous. -/
theorem continuous_thick (h : ℝ) : Continuous (thick h) := by unfold thick; fun_prop

/-- A point of the unit circle has `(Re ζ)² + (Im ζ)² = 1`. -/
theorem circle_re_sq_add_im_sq (ζ : Circle) : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
  have := norm_sq_eq_re_sq_add_im_sq (ζ : ℂ)
  rw [Circle.norm_coe] at this
  linarith

/-- The thickened circle is injective. -/
theorem thick_injective (h : ℝ) : Function.Injective (thick h) := by
  rintro ⟨ζ, s, u⟩ ⟨ζ', s', u'⟩ hq
  simp only [thick, Prod.mk.injEq, add_left_inj] at hq
  obtain ⟨hw, hz⟩ := hq
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, add_zero, zero_add] at hre him
  have hu1 := u.2.1; have hu2 := u.2.2; have hu1' := u'.2.1; have hu2' := u'.2.2
  set r : ℝ := 3 + ((u : ℝ) - 1 / 2) / 5 with hrd
  set r' : ℝ := 3 + ((u' : ℝ) - 1 / 2) / 5 with hrd'
  have hre' : r * (ζ : ℂ).re = r' * (ζ' : ℂ).re := by linarith
  have e : (r - r') * (r + r') = 0 := by
    linear_combination (r * (ζ : ℂ).re + r' * (ζ' : ℂ).re) * hre' +
      (r * (ζ : ℂ).im + r' * (ζ' : ℂ).im) * hz - r ^ 2 * circle_re_sq_add_im_sq ζ +
      r' ^ 2 * circle_re_sq_add_im_sq ζ'
  have hrr : r = r' := by
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · linarith
  have hr0 : r ≠ 0 := by linarith
  rw [← hrr] at hre' hz
  refine Prod.ext (Circle.coe_inj.1 (Complex.ext (mul_left_cancel₀ hr0 hre')
    (mul_left_cancel₀ hr0 hz))) (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext ?_))
  linarith

/-- The circle `ζ ↦ (-5 + 3 Re ζ, 3 Im ζ + h)` about `(-5, h)` of radius `3`. -/
def circFun (h : ℝ) (ζ : Circle) : ℂ × ℝ := (((-5 + 3 * (ζ : ℂ).re : ℝ) : ℂ), 3 * (ζ : ℂ).im + h)

/-- The core of the thickened circle is the circle. -/
theorem thick_half (h : ℝ) (ζ : Circle) :
    thick h (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
      circFun h ζ := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [thick, circFun]

/-- The round circle of radius `3` about `(-5, h)` in the vertical plane `Im w = 0`, a link of
`circPattern`. -/
def circLink (h : ℝ) : circPattern.Link where
  toFun := ⟨fun x => circFun h (proj x), by unfold circFun; fun_prop⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior _ _ := by rw [ModelWithCorners.interior_eq_univ]; trivial
  tame := ⟨⟨fun q => thick h (proj q.1, q.2), (continuous_thick h).comp (by fun_prop)⟩,
    fun q q' hq => by
      have h' := thick_injective h hq
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext (proj_injective h'.1) h'.2,
    fun x => thick_half h (proj x), fun e => e.1.elim⟩

/-- The circle at height `0` is carried to the circle at height `1` by the ambient isotopy
`t ↦ shift t` (the boundary of `ℂ × ℝ` is empty). -/
theorem circLink_ambientIsotopic : (circLink 0).AmbientIsotopic (circLink 1) := by
  refine ⟨shift 1, ⟨{ toFun := fun q => (q.2.1, q.2.2 + (q.1 : ℝ))
                      continuous_toFun := by fun_prop
                      map_zero_left := fun p => by simp
                      map_one_left := fun p => by simp [shift]
                      prop' := fun t => ⟨⟨shiftHomeomorph t, rfl⟩, fun x hx => ?_⟩ }⟩, ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · ext x
    · simp [shift, circLink, circFun]
    · simp [shift, circLink, circFun]

/-- The circles at heights `0` and `1` are different links. -/
theorem circLink_zero_ne_one : circLink 0 ≠ circLink 1 := by
  intro h
  have := congrArg (fun γ : circPattern.Link => (γ.toFun (Sum.inl ⟨(), 1⟩)).2) h
  simp [circLink, circFun, proj] at this

end PlaneClasper
