/-
Example pairs for the annulus decomposition: cylinders, the thickened annulus, the solid torus.
-/
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.SeifertBall
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.EuclideanEmbedding
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Orientation
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.DoubleOrientation

/-!
# Pairs of a 3-manifold and a surface in its boundary

The cylinder `D² × [0, 1]` and the thickened annulus, each with its two ends, two cylinders with
the ends of one of them, and the solid torus with its whole boundary.  The facts shown are the
separate conditions of an incompressible pair: a compact orientable irreducible 3-manifold, and a
closed π₁-injective surface in its boundary, this last failing for the solid torus.

## Main results

* `Manifold3.CharacteristicPairExamples.isPi1Injective_ends`: the ends of a product are
  π₁-injective.
* `Manifold3.CharacteristicPairExamples.isIrreducible_twoCylinders`,
  `Manifold3.CharacteristicPairExamples.isPi1Injective_lowerEnds`: the pair of two cylinders.
* `Manifold3.CharacteristicPairExamples.isEmpty_seifertFibration_cylinder`: a cylinder has no
  Seifert fibration.
-/

open Set Topology Metric TopManifold

namespace Manifold3.CharacteristicPairExamples

/-- The two ends of `F × [0, 1]`. -/
def ends (F : Type*) : Set (F × unitInterval) := {p | p.2 = 0 ∨ p.2 = 1}

/-- The cylinder over the closed disc, a ball. -/
abbrev Cylinder : Type := closedBall (0 : ℂ) 1 × unitInterval

/-- The thickened annulus, a solid torus. -/
abbrev ThickAnnulus : Type := (Circle × unitInterval) × unitInterval

/-- Two cylinders. -/
abbrev TwoCylinders : Type := Cylinder × Bool

/-- The first of the two cylinders. -/
def lowerPiece : Set TwoCylinders := {p | p.2 = false}

/-- The ends of the first cylinder. -/
def lowerEnds : Set TwoCylinders := {p | p.1 ∈ ends _ ∧ p.2 = false}

/-- The ends are closed. -/
theorem isClosed_ends (F : Type*) [TopologicalSpace F] : IsClosed (ends F) :=
  (isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const)

/-- A map from a connected space into the ends stays at one of them. -/
theorem exists_end_eq {Z F : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] [Nonempty Z]
    [TopologicalSpace F] {f : Z → F × unitInterval} (hf : Continuous f)
    (h : ∀ z, f z ∈ ends F) : ∃ e : unitInterval, (e = 0 ∨ e = 1) ∧ ∀ z, (f z).2 = e := by
  have h0 : IsClosed {z | (f z).2 = 0} := isClosed_eq (by fun_prop) continuous_const
  have h1 : IsClosed {z | (f z).2 = 1} := isClosed_eq (by fun_prop) continuous_const
  have hc : {z | (f z).2 = 1}ᶜ = {z | (f z).2 = 0} := by
    ext z
    refine ⟨fun hz => (h z).resolve_right hz, fun hz hz' => ?_⟩
    exact zero_ne_one ((show (f z).2 = 0 from hz).symm.trans hz')
  have hclopen : IsClopen {z | (f z).2 = 1} := ⟨h1, isClosed_compl_iff.1 (hc ▸ h0)⟩
  rcases isClopen_iff.1 hclopen with he | he
  · exact ⟨0, Or.inl rfl, fun z => (h z).resolve_right fun hz =>
      (eq_empty_iff_forall_notMem.1 he) z hz⟩
  · exact ⟨1, Or.inr rfl, fun z => eq_univ_iff_forall.1 he z⟩

/-- The two ends of a product are π₁-injective: each is a retract of it. -/
theorem isPi1Injective_ends (F : Type*) [TopologicalSpace F] : IsPi1Injective (ends F) := by
  refine isPi1Injective_of_forall_exists_extension fun d hd hb => ?_
  obtain ⟨e, he, hde⟩ := exists_end_eq (f := fun u : Circle => d (Circle.toClosedBall u))
    (hd.comp Circle.toClosedBall.continuous) fun u => hb _ (Circle.norm_coe u)
  refine ⟨fun z => ((d z).1, e), by fun_prop, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact he
  · have : z = Circle.toClosedBall (Circle.ofNormOne z hz) := (Circle.toClosedBall_ofNormOne ..).symm
    rw [this]
    exact Prod.ext rfl (hde _).symm

/-- The slices of a product with two points are open. -/
theorem isOpenEmbedding_slice {X : Type*} [TopologicalSpace X] (b : Bool) :
    IsOpenEmbedding fun x : X => (x, b) :=
  ⟨isEmbedding_prodMkLeft b, by
    have : range (fun x : X => (x, b)) = Prod.snd ⁻¹' {b} := by
      ext p
      exact ⟨fun ⟨x, hx⟩ => hx ▸ rfl, fun hp => ⟨p.1, Prod.ext rfl (show b = p.2 from hp.symm)⟩⟩
    rw [this]
    exact (isOpen_discrete _).preimage continuous_snd⟩

/-- Two copies of a manifold form a manifold. -/
theorem isTopologicalManifold_prod_bool {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n]
    (h : IsTopologicalManifold n X) : IsTopologicalManifold n (X × Bool) := by
  have := h.secondCountableTopology
  have := h.t2Space
  refine isTopologicalManifold_of_forall_exists_chart fun p => ?_
  obtain ⟨Φ, hΦ⟩ := h.exists_halfSpace_chart p.1
  have : Nonempty X := ⟨p.1⟩
  have hι := isOpenEmbedding_slice (X := X) p.2
  refine ⟨(hι.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by simp, ?_⟩
  have := hι.toOpenPartialHomeomorph_left_inv (f := fun x : X => (x, p.2)) (x := p.1)
  simp only [Prod.mk.eta] at this
  rw [mem_preimage, this]
  exact hΦ

/-- Two copies of a space have two copies of its boundary. -/
theorem boundary_prod_bool {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n] :
    TopManifold.boundary n (X × Bool) = Prod.fst ⁻¹' TopManifold.boundary n X := by
  ext p
  exact mem_boundary_iff_of_isOpenEmbedding (isOpenEmbedding_slice p.2) p.1

/-- The two ends of a compact product are two copies of the base. -/
theorem nonempty_homeomorph_prod_bool_ends (F : Type*) [TopologicalSpace F] [T2Space F]
    [CompactSpace F] : Nonempty (F × Bool ≃ₜ ↥(ends F)) := by
  let f : F × Bool → ↥(ends F) := fun p =>
    ⟨(p.1, bif p.2 then 1 else 0), by cases p.2 <;> simp [ends]⟩
  have hf : Continuous f :=
    Continuous.subtype_mk (continuous_fst.prodMk
      ((continuous_of_discreteTopology (f := fun b : Bool =>
        (bif b then 1 else 0 : unitInterval))).comp continuous_snd)) _
  have hbij : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun x => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val hpq)
      refine Prod.ext h1 ?_
      rcases p with ⟨a, _ | _⟩ <;> rcases q with ⟨a', _ | _⟩ <;> simp_all [f]
    · rcases x with ⟨⟨a, t⟩, ht | ht⟩
      · exact ⟨(a, false), Subtype.ext (Prod.ext rfl ht.symm)⟩
      · exact ⟨(a, true), Subtype.ext (Prod.ext rfl ht.symm)⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)⟩

/-- The two ends of a compact surface times the interval form a surface. -/
theorem isTopologicalManifold_ends {F : Type*} [TopologicalSpace F] [CompactSpace F]
    (h : IsTopologicalManifold 2 F) : IsTopologicalManifold 2 ↥(ends F) := by
  have := h.t2Space
  obtain ⟨e⟩ := nonempty_homeomorph_prod_bool_ends F
  exact (isTopologicalManifold_prod_bool h).of_homeomorph e

/-- The annulus is a surface. -/
theorem isTopologicalManifold_circle_prod_unitInterval :
    IsTopologicalManifold 2 (Circle × unitInterval) :=
  isTopologicalManifold_circle.prod_one isTopologicalManifold_unitInterval

/-- The cylinder is a 3-manifold. -/
theorem isTopologicalManifold_cylinder : IsTopologicalManifold 3 Cylinder :=
  isTopologicalManifold_complexClosedBall.prod_one isTopologicalManifold_unitInterval

/-- The thickened annulus is a 3-manifold. -/
theorem isTopologicalManifold_thickAnnulus : IsTopologicalManifold 3 ThickAnnulus :=
  isTopologicalManifold_circle_prod_unitInterval.prod_one isTopologicalManifold_unitInterval

/-- The ends of the cylinder lie in its boundary. -/
theorem ends_subset_boundary_cylinder :
    ends (closedBall (0 : ℂ) 1) ⊆ TopManifold.boundary 3 Cylinder := by
  rw [boundary_closedBall_prod_unitInterval]
  exact fun p hp => Or.inr hp

/-- The ends of the thickened annulus lie in its boundary. -/
theorem ends_subset_boundary_thickAnnulus :
    ends (Circle × unitInterval) ⊆ TopManifold.boundary 3 ThickAnnulus := by
  rw [boundary_annulus_prod_unitInterval]
  exact fun p hp => Or.inr (Or.inr hp)

/-- A compact space mapped injectively into `ℂ × ℝ`, the points off its boundary onto an open set,
is orientable. -/
theorem nonempty_orientation_of_injective {X : Type} [TopologicalSpace X] [CompactSpace X]
    {i : X → ℂ × ℝ} (hi : Continuous i) (hinj : Function.Injective i)
    (hopen : IsOpen (i '' (TopManifold.boundary 3 X)ᶜ)) :
    Nonempty (TopManifold.Orientation 3 X) := by
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hint : manifoldInterior 3 X = (TopManifold.boundary 3 X)ᶜ :=
    ext fun x => ⟨fun h => h, fun h _ => h⟩
  have hg : IsOpenEmbedding fun x : ↥(manifoldInterior 3 X) => L (i x.1) := by
    refine L.toHomeomorph.isOpenEmbedding.comp
      ⟨(hi.isClosedEmbedding hinj).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    show IsOpen (range (i ∘ Subtype.val : ↥(manifoldInterior 3 X) → ℂ × ℝ))
    rw [range_comp, Subtype.range_coe, hint]
    exact hopen
  obtain ⟨ν⟩ := ROrientation.nonempty_euclideanSpace ℤ 3
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq _ hg ν
  have : T2Space ↥(manifoldInterior 3 X) := hg.isEmbedding.t2Space
  refine ⟨⟨fun x => ρ.toFun x, fun x => ?_⟩⟩
  have : Nonempty ↥(manifoldInterior 3 X) := ⟨x⟩
  obtain ⟨e, hx, het⟩ := AlgebraicTopology.exists_chart_target_eq_univ
    (hg.toOpenPartialHomeomorph _) (x := x) (mem_univ x)
  obtain ⟨r, hr, μB, hB, hμB⟩ := AlgebraicTopology.homologyAlong.exists_ball_of_isLocallyConsistent
    ℤ ρ.isLocallyConsistent (fun y => (ρ.toFun y).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- The thickened annulus as the thickened round annulus of radii `1 / 4` and `2`. -/
noncomputable def annulusInSpace (p : ThickAnnulus) : ℂ × ℝ :=
  ((((1 / 4 + 7 / 4 * (p.1.2 : ℝ)) : ℝ) : ℂ) * (p.1.1 : ℂ), (p.2 : ℝ))

/-- The radius of a point of the round annulus. -/
theorem norm_annulusInSpace (p : ThickAnnulus) :
    ‖(annulusInSpace p).1‖ = 1 / 4 + 7 / 4 * (p.1.2 : ℝ) := by
  rw [annulusInSpace, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by linarith [p.1.2.2.1])]

/-- The map onto the round annulus is continuous. -/
theorem continuous_annulusInSpace : Continuous annulusInSpace := by
  unfold annulusInSpace
  fun_prop

/-- The map onto the round annulus is injective. -/
theorem injective_annulusInSpace : Function.Injective annulusInSpace := by
  intro p q h
  have hs : (p.1.2 : ℝ) = q.1.2 := by
    have := norm_annulusInSpace p
    rw [h, norm_annulusInSpace] at this
    linarith
  have h1 : (((1 / 4 + 7 / 4 * (p.1.2 : ℝ)) : ℝ) : ℂ) * (p.1.1 : ℂ) =
      (((1 / 4 + 7 / 4 * (q.1.2 : ℝ)) : ℝ) : ℂ) * (q.1.1 : ℂ) := congrArg Prod.fst h
  rw [← hs] at h1
  have hne : (((1 / 4 + 7 / 4 * (p.1.2 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith [p.1.2.2.1])
  refine Prod.ext (Prod.ext (Subtype.ext (mul_left_cancel₀ hne h1)) (Subtype.ext hs))
    (Subtype.ext ?_)
  exact congrArg Prod.snd h

/-- Every point of the round annulus comes from the thickened annulus. -/
theorem exists_annulusInSpace_eq {w : ℂ × ℝ} (h1 : 1 / 4 ≤ ‖w.1‖) (h2 : ‖w.1‖ ≤ 2)
    (h3 : w.2 ∈ Icc (0 : ℝ) 1) : ∃ p, annulusInSpace p = w := by
  have hne : ‖w.1‖ ≠ 0 := by linarith
  let u : Circle := Circle.ofNormOne (w.1 / (‖w.1‖ : ℂ))
    (by rw [norm_div, Complex.norm_real, norm_norm, div_self hne])
  refine ⟨((u, ⟨(‖w.1‖ - 1 / 4) * (4 / 7), by constructor <;> linarith⟩), ⟨w.2, h3⟩),
    Prod.ext ?_ rfl⟩
  show (((1 / 4 + 7 / 4 * ((‖w.1‖ - 1 / 4) * (4 / 7))) : ℝ) : ℂ) * (w.1 / (‖w.1‖ : ℂ)) = w.1
  rw [show (1 / 4 + 7 / 4 * ((‖w.1‖ - 1 / 4) * (4 / 7)) : ℝ) = ‖w.1‖ by ring,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hne)]

/-- The thickened annulus is orientable. -/
theorem nonempty_orientation_thickAnnulus : Nonempty (TopManifold.Orientation 3 ThickAnnulus) := by
  refine nonempty_orientation_of_injective continuous_annulusInSpace injective_annulusInSpace ?_
  have hS : annulusInSpace '' (TopManifold.boundary 3 ThickAnnulus)ᶜ =
      {w | 1 / 4 < ‖w.1‖ ∧ ‖w.1‖ < 2 ∧ 0 < w.2 ∧ w.2 < 1} := by
    rw [boundary_annulus_prod_unitInterval]
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp only [mem_compl_iff, mem_ofPred_eq, not_or] at hp
      obtain ⟨a, b, c, d⟩ := hp
      have a' := unitInterval.pos_iff_ne_zero.2 a
      have b' := unitInterval.lt_one_iff_ne_one.2 b
      have c' := unitInterval.pos_iff_ne_zero.2 c
      have d' := unitInterval.lt_one_iff_ne_one.2 d
      refine ⟨?_, ?_, c', d'⟩ <;> rw [norm_annulusInSpace] <;>
        linarith [show (0 : ℝ) < p.1.2 from a', show (p.1.2 : ℝ) < 1 from b']
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨p, rfl⟩ := exists_annulusInSpace_eq h1.le h2.le ⟨h3.le, h4.le⟩
      rw [norm_annulusInSpace] at h1 h2
      refine ⟨p, ?_, rfl⟩
      simp only [mem_compl_iff, mem_ofPred_eq, not_or]
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
      · simp [e] at h1
      · norm_num [e] at h2
      · simp [annulusInSpace, e] at h3
      · simp [annulusInSpace, e] at h4
  rw [hS]
  have hn : Continuous fun w : ℂ × ℝ => ‖w.1‖ := continuous_norm.comp continuous_fst
  have ht : Continuous fun w : ℂ × ℝ => w.2 := continuous_snd
  exact (isOpen_lt continuous_const hn).inter ((isOpen_lt hn continuous_const).inter
    ((isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const)))

/-- The thickened annulus is the handlebody of genus one. -/
theorem nonempty_homeomorph_thickAnnulus_handlebody :
    Nonempty (ThickAnnulus ≃ₜ handlebody 1) := by
  have hr : range annulusInSpace = handlebody 1 := by
    rw [handlebody_one]
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟨?_, ?_⟩, p.2.2⟩ <;> rw [norm_annulusInSpace] <;>
        linarith [p.1.2.2.1, p.1.2.2.2]
    · rintro ⟨⟨h2, h1⟩, h3⟩
      exact exists_annulusInSpace_eq h1 h2 h3
  exact ⟨(continuous_annulusInSpace.isClosedEmbedding
    injective_annulusInSpace).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- The thickened annulus is irreducible. -/
theorem isIrreducible_thickAnnulus : IsIrreducible ThickAnnulus := fun c hc => by
  obtain ⟨e⟩ := nonempty_homeomorph_thickAnnulus_handlebody
  exact forall_bicollar_exists_ball_of_homeomorph e.symm
    (fun _ hc' => exists_ball_of_bicollar_handlebody finrank_euclideanSpace_fin 1 hc') c hc

/-- The cylinder is the handlebody of genus zero. -/
theorem nonempty_homeomorph_cylinder_handlebody : Nonempty (Cylinder ≃ₜ handlebody 0) :=
  ⟨((Homeomorph.setCongr handlebody_zero).trans (Homeomorph.Set.prod _ _)).symm⟩

/-- The cylinder is orientable: its interior is an open set of space. -/
theorem nonempty_orientation_cylinder : Nonempty (TopManifold.Orientation 3 Cylinder) := by
  refine nonempty_orientation_of_injective (i := fun p : Cylinder => ((p.1 : ℂ), (p.2 : ℝ)))
    (by fun_prop) (fun p q h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h))) ?_
  have hS : (fun p : Cylinder => ((p.1 : ℂ), (p.2 : ℝ))) '' (TopManifold.boundary 3 Cylinder)ᶜ =
      ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [boundary_closedBall_prod_unitInterval]
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨y, u⟩, hp, he⟩
      simp only [mem_compl_iff, mem_ofPred_eq, not_or] at hp
      obtain ⟨a, c, d⟩ := hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ he
      exact ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) a),
        unitInterval.pos_iff_ne_zero.2 c, unitInterval.lt_one_iff_ne_one.2 d⟩
    · rintro ⟨hz, h0, h1⟩
      refine ⟨(⟨z, ball_subset_closedBall hz⟩, ⟨t, h0.le, h1.le⟩), ?_, rfl⟩
      simp only [mem_compl_iff, mem_ofPred_eq, not_or]
      exact ⟨(mem_ball_zero_iff.1 hz).ne, fun e => h0.ne' (congrArg Subtype.val e),
        fun e => h1.ne (congrArg Subtype.val e)⟩
  rw [hS]
  exact isOpen_ball.prod isOpen_Ioo

/-- The cylinder has no Seifert fibration: it is a ball. -/
theorem isEmpty_seifertFibration_cylinder : IsEmpty (SeifertFibration Cylinder) := by
  obtain ⟨e⟩ := nonempty_homeomorph_cylinder_handlebody
  obtain ⟨e', -⟩ := exists_homeomorph_handlebody_zero
  exact ⟨fun S => isEmpty_seifertFibration_closedBall.false (S.map (e.trans e'))⟩

/-- The pair of two cylinders is irreducible: a sphere lies in one of them. -/
theorem isIrreducible_twoCylinders : IsIrreducible TwoCylinders := by
  intro c hc
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) _ _)
  have hne : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨s⟩ := hne
  have hb : ∀ q, (c q).2 = (c (s, 0)).2 := fun q =>
    PreconnectedSpace.constant inferInstance (continuous_snd.comp hc.continuous)
  have hcf : c = (fun x : Cylinder => (x, (c (s, 0)).2)) ∘ fun q => (c q).1 :=
    funext fun q => Prod.ext rfl (hb q)
  have hι := isOpenEmbedding_slice (X := Cylinder) (c (s, 0)).2
  have hc' : IsOpenEmbedding fun q => (c q).1 :=
    IsOpenEmbedding.of_comp _ hι (hcf ▸ hc)
  obtain ⟨e⟩ := nonempty_homeomorph_cylinder_handlebody
  obtain ⟨f, hf, ho, hS⟩ := forall_bicollar_exists_ball_of_homeomorph e.symm
    (fun _ h => exists_ball_of_bicollar_handlebody finrank_euclideanSpace_fin 0 h) _ hc'
  refine ⟨(fun x : Cylinder => (x, (c (s, 0)).2)) ∘ f, hι.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact hι.isOpenMap _ ho
  · rw [image_comp, hS, ← range_comp]
    exact congrArg range (funext fun q => Prod.ext rfl (hb (q, 0)).symm)

/-- Two cylinders form a 3-manifold. -/
theorem isTopologicalManifold_twoCylinders : IsTopologicalManifold 3 TwoCylinders :=
  isTopologicalManifold_prod_bool isTopologicalManifold_cylinder

/-- Two cylinders, put side by side in space, are orientable. -/
theorem nonempty_orientation_twoCylinders :
    Nonempty (TopManifold.Orientation 3 TwoCylinders) := by
  let i : TwoCylinders → ℂ × ℝ := fun p =>
    ((p.1.1 : ℂ) + bif p.2 then 4 else 0, (p.1.2 : ℝ))
  have hi : Continuous i :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).add
      ((continuous_of_discreteTopology (f := fun b : Bool => (bif b then 4 else 0 : ℂ))).comp
        continuous_snd)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hn : ∀ p : TwoCylinders, ‖(p.1.1 : ℂ)‖ ≤ 1 := fun p => mem_closedBall_zero_iff.1 p.1.1.2
  have hinj : Function.Injective i := by
    intro p q h
    have h1 : (p.1.1 : ℂ) + (bif p.2 then 4 else 0) = (q.1.1 : ℂ) + bif q.2 then 4 else 0 :=
      congrArg Prod.fst h
    have h2 : (p.1.2 : ℝ) = q.1.2 := congrArg Prod.snd h
    rcases p with ⟨⟨z, t⟩, _ | _⟩ <;> rcases q with ⟨⟨z', t'⟩, _ | _⟩ <;>
      simp only [cond_true, cond_false] at h1
    · exact Prod.ext (Prod.ext (Subtype.ext (by simpa using h1)) (Subtype.ext h2)) rfl
    · exfalso
      have hz : ‖(z : ℂ) - z'‖ = 4 := by
        rw [show (z : ℂ) - z' = 4 by linear_combination h1]; simp
      linarith [norm_sub_le (z : ℂ) z', hn ((z, t), false), hn ((z', t'), false)]
    · exfalso
      have hz : ‖(z' : ℂ) - z‖ = 4 := by
        rw [show (z' : ℂ) - z = 4 by linear_combination -h1]; simp
      linarith [norm_sub_le (z' : ℂ) z, hn ((z, t), false), hn ((z', t'), false)]
    · exact Prod.ext (Prod.ext (Subtype.ext (by simpa using h1)) (Subtype.ext h2)) rfl
  refine nonempty_orientation_of_injective hi hinj ?_
  have hS : i '' (TopManifold.boundary 3 TwoCylinders)ᶜ =
      (ball (0 : ℂ) 1 ∪ ball 4 1) ×ˢ Ioo (0 : ℝ) 1 := by
    rw [boundary_prod_bool, boundary_closedBall_prod_unitInterval]
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨⟨y, u⟩, b⟩, hp, he⟩
      simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, not_or] at hp
      obtain ⟨a, c, d⟩ := hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ he
      refine ⟨?_, unitInterval.pos_iff_ne_zero.2 c, unitInterval.lt_one_iff_ne_one.2 d⟩
      have := lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) a
      cases b
      · exact Or.inl (by simpa using this)
      · exact Or.inr (by simpa [mem_ball_iff_norm] using this)
    · rintro ⟨hz, h0, h1⟩
      have key : ∀ (b : Bool) (y : ℂ), ‖y‖ < 1 → y + (bif b then 4 else 0) = z →
          (z, t) ∈ i '' (Prod.fst ⁻¹' {p : Cylinder | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1})ᶜ := by
        intro b y hy he
        refine ⟨((⟨y, mem_closedBall_zero_iff.2 hy.le⟩, ⟨t, h0.le, h1.le⟩), b), ?_,
          Prod.ext he rfl⟩
        simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, not_or]
        exact ⟨hy.ne, fun e => h0.ne' (congrArg Subtype.val e),
          fun e => h1.ne (congrArg Subtype.val e)⟩
      rcases hz with hz | hz
      · exact key false z (mem_ball_zero_iff.1 hz) (by simp)
      · exact key true (z - 4) (mem_ball_iff_norm.1 hz) (by simp)
  rw [hS]
  exact (isOpen_ball.union isOpen_ball).prod isOpen_Ioo

/-- The ends of the first cylinder are closed. -/
theorem isClosed_lowerEnds : IsClosed lowerEnds :=
  ((isClosed_ends _).preimage continuous_fst).inter (isClosed_eq continuous_snd continuous_const)

/-- The ends of the first cylinder lie in the boundary. -/
theorem lowerEnds_subset_boundary : lowerEnds ⊆ TopManifold.boundary 3 TwoCylinders := by
  rw [boundary_prod_bool]
  exact fun p hp => ends_subset_boundary_cylinder hp.1

/-- The ends of the first cylinder are two discs. -/
theorem isTopologicalManifold_lowerEnds : IsTopologicalManifold 2 ↥lowerEnds := by
  have h : (fun x : Cylinder => (x, false)) '' ends _ = lowerEnds := by
    ext p
    exact ⟨fun ⟨x, hx, he⟩ => he ▸ ⟨hx, rfl⟩,
      fun hp => ⟨p.1, hp.1, Prod.ext rfl hp.2.symm⟩⟩
  exact (isTopologicalManifold_ends isTopologicalManifold_complexClosedBall).of_homeomorph
    (((isOpenEmbedding_slice false).isEmbedding.homeomorphImage (ends _)).trans
      (Homeomorph.setCongr h))

/-- The ends of the first cylinder are π₁-injective. -/
theorem isPi1Injective_lowerEnds : IsPi1Injective lowerEnds := by
  refine isPi1Injective_of_forall_exists_extension fun d hd hb => ?_
  obtain ⟨e, he, hde⟩ := exists_end_eq (f := fun u : Circle => (d (Circle.toClosedBall u)).1)
    (continuous_fst.comp (hd.comp Circle.toClosedBall.continuous))
    fun u => (hb _ (Circle.norm_coe u)).1
  refine ⟨fun z => (((d z).1.1, e), false), by fun_prop, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨he, rfl⟩
  · have : z = Circle.toClosedBall (Circle.ofNormOne z hz) := (Circle.toClosedBall_ofNormOne ..).symm
    rw [this]
    exact Prod.ext (Prod.ext rfl (hde _).symm) (hb _ (Circle.norm_coe _)).2.symm

/-- The solid torus is orientable. -/
theorem nonempty_orientation_solidTorus :
    Nonempty (TopManifold.Orientation 3 (closedBall (0 : ℂ) 1 × Circle)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_thickAnnulus_handlebody
  obtain ⟨e', -⟩ := exists_homeomorph_handlebody_one
  obtain ⟨o⟩ := nonempty_orientation_thickAnnulus
  exact NormalSurfaces.nonempty_orientation_of_homeomorph (e.trans e') o

/-- The solid torus is irreducible. -/
theorem isIrreducible_solidTorus : IsIrreducible (closedBall (0 : ℂ) 1 × Circle) :=
  fun _ hc => exists_ball_of_bicollar_solidTorus finrank_euclideanSpace_fin hc

/-- The boundary of the solid torus is a surface. -/
theorem isTopologicalManifold_solidTorus_boundary :
    IsTopologicalManifold 2 ↥SolidTorus.boundary := by
  let f : Circle × Circle → ↥SolidTorus.boundary := fun p =>
    ⟨(Circle.toClosedBall p.1, p.2), Circle.norm_coe p.1⟩
  have hf : Continuous f := by fun_prop
  have hbij : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun x => ⟨(Circle.ofNormOne _ x.2, x.1.2), ?_⟩⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h1)) h2
    · exact Subtype.ext (Prod.ext (Circle.toClosedBall_ofNormOne (x.1.1) x.2) rfl)
  exact isTopologicalManifold_torus.of_homeomorph
    (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij))

end Manifold3.CharacteristicPairExamples
