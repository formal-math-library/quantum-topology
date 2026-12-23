/-
Tests for Dehn surgery along a solid torus.
-/
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Lemmas.Manifold3.SolidTorusSurgery
import Canon.Lemmas.Manifold3.TubeSolidTorus
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Manifold3.SolidTorusSurgeryHomeomorph
import Canon.Lemmas.Manifold3.SolidTorusSurgeryManifold
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.StickySolidTorus
import Canon.Lemmas.Knot.SolidTorusOpen
import Canon.Lemmas.Surgery.UnknotTubeSurgery
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Manifold3.LensSpace
import Canon.Knot.Ambient
import Canon.Knot.Peripheral
import Canon.Knot.SphereUnknot

/-!
# Tests for `Manifold3.IsDehnSurgeryAlong`

* The slope curve: `(1, 0)` is the meridian, `(0, 1)` the longitude, they meet in one point,
  `(-p, -q)` is `(p, q)` run backwards, and the curve is simple exactly for coprime `p`, `q`.
* General properties: the solid torus is embedded and is a neighbourhood of its core; it is tame
  from outside, that is, the complement of the open solid torus is a 3-manifold with the boundary
  torus as a component of its boundary, so that the solid torus is never the whole space;
  coprimality of the coordinates of the slope follows from the filling; the result is unique up
  to homeomorphism and only defined up to homeomorphism; and `(p, q)` and `(-p, -q)` give the
  same surgery.
* Existence: in a Hausdorff space the surgery exists exactly along the embedded solid tori that
  are neighbourhoods of their cores and tame from outside, with coprime `p` and `q`; in a
  3-manifold the solid torus of half the thickness of every embedded solid torus is one of them.
* The result is again a 3-manifold.  A Hausdorff space in which a surgery is defined is itself a
  3-manifold, and the result is then Hausdorff, compact if the space is compact and without
  boundary if the space is without boundary: surgery in a closed 3-manifold gives a closed
  3-manifold.
* The trivial surgery, with slope the meridian, gives the space back; in a 3-manifold this holds
  for the solid torus of half the thickness of every embedded solid torus.
* The surgery does not change under a homeomorphism of the ambient space.  Twisting the solid
  torus changes the longitude by multiples of the meridian, and the slope `(p, q)` to
  `(p + k q, q)`; reversing the core changes `(p, q)` to `(p, -q)`; rotating the solid torus,
  which moves the curve of the slope to a parallel curve, and halving the thickness of a solid
  torus that is tame from outside change nothing.
* For the solid torus of a smooth tube the relation is the Dehn surgery `Manifold3.IsDehnSurgery`
  of smooth knots.
* The unknot of the 3-sphere, with the radial tube `(z, w) ↦ (z, w) / √(1 + |w|²)`: the surgery
  with slope `(p, q)` gives the lens space `L(p, q)`, with fundamental group and first homology
  cyclic of order `|p|`; it gives the 3-sphere exactly for `p = ± 1`, and `S¹ × S²` for the
  longitude; it is a filling of the solid torus, and only depends on `q` modulo `p`.
* The converse of the surgery theorem of Gordon and Luecke: a knot that is carried onto the
  unknot by a homeomorphism of the 3-sphere has a tube whose surgeries with slope `μ + q λ` all
  give the 3-sphere.
-/

namespace Manifold3

universe u

open scoped Manifold
open Set Metric Topology

section General

variable {M : Type*} [TopologicalSpace M] {ν : Circle × closedBall (0 : ℂ) 1 → M} {p q : ℤ}
  {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W']

/-- Value. The slope `(1, 0)` is the meridian `u ↦ (1, u)` of the solid torus. -/
theorem IsDehnSurgeryAlong.slope_one_zero (u : Circle) :
    IsDehnSurgeryAlong.slope 1 0 u =
      (1, ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩) := by
  simp [IsDehnSurgeryAlong.slope]

/-- Value. The slope `(0, 1)` is the longitude `u ↦ (u, 1)` of the solid torus. -/
theorem IsDehnSurgeryAlong.slope_zero_one (u : Circle) :
    IsDehnSurgeryAlong.slope 0 1 u = (u, ⟨1, mem_closedBall_zero_iff.2 (by simp)⟩) := by
  simp [IsDehnSurgeryAlong.slope]

/-- Value. The meridian and the longitude of the solid torus meet in exactly one point: the
points `u = 1` of the meridian and `v = 1` of the longitude. -/
theorem IsDehnSurgeryAlong.slope_one_zero_eq_slope_zero_one_iff (u v : Circle) :
    IsDehnSurgeryAlong.slope 1 0 u = IsDehnSurgeryAlong.slope 0 1 v ↔ u = 1 ∧ v = 1 := by
  rw [IsDehnSurgeryAlong.slope_one_zero, IsDehnSurgeryAlong.slope_zero_one]
  constructor
  · intro h
    have h1 : (1 : Circle) = v := congrArg Prod.fst h
    have h2 : (u : ℂ) = 1 := congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) h
    exact ⟨Circle.ext (by simpa using h2), h1.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact Prod.ext rfl (Subtype.ext (by simp))

/-- Value. The slope `(1, 1)` at `-1` is the point `(-1, -1)` of the boundary torus. -/
theorem IsDehnSurgeryAlong.slope_one_one_neg_one :
    IsDehnSurgeryAlong.slope 1 1 (-1) = (-1, ⟨-1, mem_closedBall_zero_iff.2 (by simp)⟩) := by
  simp [IsDehnSurgeryAlong.slope]

/-- Value. The slope `(1, 0)` at `-1` is the point `(1, -1)` of the meridian. -/
theorem IsDehnSurgeryAlong.slope_one_zero_neg_one :
    IsDehnSurgeryAlong.slope 1 0 (-1) = (1, ⟨-1, mem_closedBall_zero_iff.2 (by simp)⟩) := by
  simp [IsDehnSurgeryAlong.slope]

/-- Value. The slope `(0, 1)` at `-1` is the point `(-1, 1)` of the longitude. -/
theorem IsDehnSurgeryAlong.slope_zero_one_neg_one :
    IsDehnSurgeryAlong.slope 0 1 (-1) = (-1, ⟨1, mem_closedBall_zero_iff.2 (by simp)⟩) := by
  simp [IsDehnSurgeryAlong.slope]

/-- Value. At the point `e^{iθ}` the circle coordinate of the slope `(p, q)` is `e^{iqθ}`. -/
theorem IsDehnSurgeryAlong.slope_exp_fst (p q : ℤ) (θ : ℝ) :
    (IsDehnSurgeryAlong.slope p q (Circle.exp θ)).1 = Circle.exp (q * θ) := by
  simp [IsDehnSurgeryAlong.slope]

/-- Value. At the point `e^{iθ}` the disc coordinate of the slope `(p, q)` is `e^{ipθ}`. -/
theorem IsDehnSurgeryAlong.slope_exp_snd (p q : ℤ) (θ : ℝ) :
    ((IsDehnSurgeryAlong.slope p q (Circle.exp θ)).2 : ℂ) = Complex.exp (p * θ * Complex.I) := by
  simp only [IsDehnSurgeryAlong.slope, Circle.coe_zpow, Circle.coe_exp]
  rw [← Complex.exp_int_mul]
  congr 1
  ring

/-- Changing the signs of both coordinates of a slope reverses the direction of the curve. -/
theorem IsDehnSurgeryAlong.slope_neg (p q : ℤ) (u : Circle) :
    IsDehnSurgeryAlong.slope (-p) (-q) u = IsDehnSurgeryAlong.slope p q u⁻¹ := by
  simp [IsDehnSurgeryAlong.slope]

/-- The slope curve lies on the boundary torus of the solid torus. -/
theorem IsDehnSurgeryAlong.norm_slope_snd (p q : ℤ) (u : Circle) :
    ‖((IsDehnSurgeryAlong.slope p q u).2 : ℂ)‖ = 1 :=
  Circle.norm_coe (u ^ p)

/-- The slope curve `u ↦ (u ^ q, u ^ p)` is a simple closed curve exactly if `p` and `q` are
coprime. -/
theorem IsDehnSurgeryAlong.injective_slope_iff :
    Function.Injective (IsDehnSurgeryAlong.slope p q) ↔ IsCoprime p q := by
  rw [← injective_zpow_zpow_iff]
  constructor
  · intro h u v huv
    have h1 : u ^ q = v ^ q := congrArg Prod.fst huv
    have h2 : u ^ p = v ^ p := congrArg Prod.snd huv
    exact h (Prod.ext h1 (Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) h2)))
  · intro h u v huv
    have h1 : u ^ q = v ^ q := congrArg Prod.fst huv
    have h2 : ((u ^ p : Circle) : ℂ) = ((v ^ p : Circle) : ℂ) :=
      congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) huv
    exact h (Prod.ext h1 (Circle.ext h2))

/-- Dehn surgery is done along embedded solid tori only: the map of the solid torus is
injective. -/
theorem IsDehnSurgeryAlong.injective (h : IsDehnSurgeryAlong ν p q W) : Function.Injective ν :=
  h.1.injective

/-- Non-example. There is no Dehn surgery along a constant map of the solid torus. -/
theorem not_isDehnSurgeryAlong_const (x : M) :
    ¬ IsDehnSurgeryAlong (fun _ : Circle × closedBall (0 : ℂ) 1 => x) p q W := by
  intro h
  have h1 : ((1 : Circle), (0 : closedBall (0 : ℂ) 1)) = ((-1 : Circle), 0) := h.injective rfl
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg (fun p => (p.1 : ℂ)) h1
  norm_num at h2

/-- Non-example. The map `(v, w) ↦ (v², w / 2)` of the solid torus into itself winds twice around
the core and is no embedding: there is no Dehn surgery along it, although it maps the open solid
torus onto an open set whose complement, the shell `1/2 ≤ |w| ≤ 1`, is a 3-manifold which the
solid torus of half the thickness fills back to the solid torus. -/
theorem not_isDehnSurgeryAlong_doubleCover :
    ¬ IsDehnSurgeryAlong
      (fun x : Circle × closedBall (0 : ℂ) 1 => solidTorusShrink (x.1 ^ 2, x.2)) 1 0
      (Circle × closedBall (0 : ℂ) 1) := by
  intro h
  have h1 : ((1 : Circle), (0 : closedBall (0 : ℂ) 1)) = ((-1 : Circle), 0) :=
    h.injective (by simp)
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg (fun p => (p.1 : ℂ)) h1
  norm_num at h2

/-- Dehn surgery is done along solid tori which are neighbourhoods of their cores: the image of
the open solid torus is open, and the image of the solid torus is a neighbourhood of the image
of the core circle. -/
theorem IsDehnSurgeryAlong.range_mem_nhdsSet (h : IsDehnSurgeryAlong ν p q W) :
    IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}) ∧ range ν ∈ 𝓝ˢ (ν '' {x | (x.2 : ℂ) = 0}) := by
  refine ⟨h.2.1, Filter.mem_of_superset (h.2.1.mem_nhdsSet.2 (image_mono fun x hx => ?_))
    (image_subset_range _ _)⟩
  have hx' : (x.2 : ℂ) = 0 := hx
  simp [hx']

/-- Non-example. The solid torus `S¹ × D² × {0}` in the space `S¹ × D² × ℝ` is embedded, but it
is not a neighbourhood of its core circle: there is no Dehn surgery along it. -/
theorem not_isDehnSurgeryAlong_prodMk_zero :
    ¬ IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 => (x, (0 : ℝ))) p q W := by
  intro h
  have hmem : (((1 : Circle), (0 : closedBall (0 : ℂ) 1)), (0 : ℝ)) ∈
      (fun x : Circle × closedBall (0 : ℂ) 1 => (x, (0 : ℝ))) '' {x | ‖(x.2 : ℂ)‖ < 1} :=
    ⟨(1, 0), by simp, rfl⟩
  obtain ⟨U, V, -, hV, hU1, h0, hUV⟩ := isOpen_prod_iff.1 h.2.1 _ _ hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 h0
  have hε2 : ε / 2 ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  obtain ⟨x, -, hx⟩ := hUV (mk_mem_prod hU1 hε2)
  have h2 : (0 : ℝ) = ε / 2 := congrArg Prod.snd hx
  linarith

/-- Non-example. In the sticky solid torus, which is the solid torus `S¹ × D²` with the topology
in which every neighbourhood of the core point `(1, 0)` contains the boundary point `(1, 1)`, the
solid torus of half the thickness is embedded, but it is not a neighbourhood of its core circle:
there is no Dehn surgery along it. -/
theorem not_isDehnSurgeryAlong_stickyTube :
    ¬ IsDehnSurgeryAlong StickySolidTorus.tube p q W := fun h =>
  StickySolidTorus.not_isOpen_image_tube h.2.1

/-- The solid torus of half the thickness in the sticky solid torus meets every condition of a
Dehn surgery with slope the meridian but the one that it be a neighbourhood of its core: it is
embedded, and the complement of the image of the open solid torus, the shell `1/2 ≤ |w| ≤ 1`
with its usual topology, has a Dehn filling along the image of the boundary torus and the image
of the meridian.  So that condition does not follow from the others. -/
theorem isEmbedding_stickyTube_and_exists_isDehnFilling :
    IsEmbedding StickySolidTorus.tube ∧
      ∃ (W : Type) (_ : TopologicalSpace W)
        (c : Circle → ↥(StickySolidTorus.tube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ),
        (∀ u, (c u : StickySolidTorus) =
          StickySolidTorus.tube (IsDehnSurgeryAlong.slope 1 0 u)) ∧
        IsDehnFilling ↥(StickySolidTorus.tube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (StickySolidTorus.tube '' {x | ‖(x.2 : ℂ)‖ = 1}))
          (fun _ => c) W := by
  obtain ⟨W, tW, c, hc, hW⟩ := StickySolidTorus.exists_isDehnFilling_compl_image_tube
  exact ⟨StickySolidTorus.isClosedEmbedding_tube.isEmbedding, W, tW, c,
    fun u => by rw [hc, IsDehnSurgeryAlong.slope_one_zero], hW⟩

/-- Dehn surgery is done along solid tori which are tame from outside: the complement of the
image of the open solid torus is a 3-manifold with boundary. -/
theorem IsDehnSurgeryAlong.isTopologicalManifold_compl (h : IsDehnSurgeryAlong ν p q W) :
    TopManifold.IsTopologicalManifold 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
  obtain ⟨-, -, -, c, -, hfill⟩ := h
  exact hfill.isTopologicalManifold

/-- Dehn surgery is done along solid tori which are tame from outside: the image of the boundary
torus is a component of the boundary of the complement of the image of the open solid torus. -/
theorem IsDehnSurgeryAlong.exists_eq_component (h : IsDehnSurgeryAlong ν p q W) :
    ∃ x ∈ TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) =
        connectedComponentIn (TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) x := by
  obtain ⟨-, -, -, c, -, hfill⟩ := h
  exact hfill.exists_eq_component 0

/-- The image of the boundary torus consists of boundary points of the complement of the image
of the open solid torus. -/
theorem IsDehnSurgeryAlong.preimage_image_subset_boundary (h : IsDehnSurgeryAlong ν p q W) :
    Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
  obtain ⟨-, -, -, c, -, hfill⟩ := h
  exact hfill.subset_boundary 0

/-- The solid torus of a Dehn surgery is not the whole space: the complement of the open solid
torus is a 3-manifold which contains the boundary torus in its boundary, and a nonempty manifold
has points off its boundary. -/
theorem IsDehnSurgeryAlong.exists_notMem_range (h : IsDehnSurgeryAlong ν p q W) :
    ∃ y, y ∉ range ν := by
  have hne : Nonempty ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
    ⟨⟨ν (1, ⟨1, mem_closedBall_zero_iff.2 (by simp)⟩),
      apply_mem_compl_image_of_norm_eq_one h.injective (by simp)⟩⟩
  obtain ⟨y, hy⟩ := h.isTopologicalManifold_compl.exists_notMem_boundary
  refine ⟨y, ?_⟩
  rintro ⟨x, hx⟩
  refine hy (h.preimage_image_subset_boundary ⟨x, le_antisymm (mem_closedBall_zero_iff.1 x.2.2)
    (not_lt.1 fun hlt => y.2 ⟨x, hlt, hx⟩), hx⟩)

/-- Non-example. The solid torus is not a tube in itself: there is no Dehn surgery along the
identity map of the solid torus, although it is an embedding which maps the open solid torus
onto an open set.  The complement is the boundary torus, a surface and not a 3-manifold. -/
theorem not_isDehnSurgeryAlong_id :
    ¬ IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 => x) p q W := fun h => by
  obtain ⟨y, hy⟩ := h.exists_notMem_range
  exact hy ⟨y, rfl⟩

/-- The coordinates of the slope of a Dehn surgery along a solid torus are coprime. -/
theorem IsDehnSurgeryAlong.isCoprime (h : IsDehnSurgeryAlong ν p q W) : IsCoprime p q :=
  h.2.2.1

/-- Coprimality of the coordinates of the slope follows from the other conditions: if `ν` is an
embedding of the solid torus which maps the open solid torus onto an open set, then a space is
obtained by Dehn surgery along `ν` with slope `(p, q)` exactly if it is a Dehn filling of the
complement of the image of the open solid torus along the curve `u ↦ ν (u ^ q, u ^ p)`; such a
filling only exists for a simple closed curve. -/
theorem isDehnSurgeryAlong_iff_exists_isDehnFilling (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) :
    IsDehnSurgeryAlong ν p q W ↔
      ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
        (∀ u, (c u : M) = ν (IsDehnSurgeryAlong.slope p q u)) ∧
          IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
            (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W :=
  ⟨fun h => h.2.2.2,
    fun h => ⟨hν, hopen, isCoprime_of_exists_isDehnFilling_compl_image h, h⟩⟩

/-- Non-example. No space is obtained by a surgery with slope `(0, 0)`. -/
theorem not_isDehnSurgeryAlong_zero_zero : ¬ IsDehnSurgeryAlong ν 0 0 W := fun h => by
  have h1 := Int.isCoprime_iff_gcd_eq_one.1 h.isCoprime
  norm_num at h1

/-- Non-example. No space is obtained by a surgery with slope `(2, 4)`. -/
theorem not_isDehnSurgeryAlong_two_four : ¬ IsDehnSurgeryAlong ν 2 4 W := fun h => by
  have h1 := Int.isCoprime_iff_gcd_eq_one.1 h.isCoprime
  norm_num at h1

/-- The result of a Dehn surgery along a solid torus is unique up to homeomorphism. -/
theorem IsDehnSurgeryAlong.nonempty_homeomorph (h : IsDehnSurgeryAlong ν p q W)
    (h' : IsDehnSurgeryAlong ν p q W') : Nonempty (W ≃ₜ W') := by
  obtain ⟨-, -, -, c, hc, hfill⟩ := h
  obtain ⟨-, -, -, c', hc', hfill'⟩ := h'
  have hcc : c' = c := funext fun u => Subtype.ext (by rw [hc, hc'])
  subst hcc
  exact IsDehnFilling.nonempty_homeomorph hfill hfill'

/-- A space homeomorphic to the result of a Dehn surgery along a solid torus is a result of the
same surgery. -/
theorem IsDehnSurgeryAlong.of_homeomorph (e : W ≃ₜ W') (h : IsDehnSurgeryAlong ν p q W) :
    IsDehnSurgeryAlong ν p q W' := by
  obtain ⟨hν, hopen, hpq, c, hc, hfill⟩ := h
  exact ⟨hν, hopen, hpq, c, hc, IsDehnFilling.of_homeomorph_right e hfill⟩

/-- The slopes `(p, q)` and `(-p, -q)` give the same Dehn surgery. -/
theorem IsDehnSurgeryAlong.neg (h : IsDehnSurgeryAlong ν p q W) :
    IsDehnSurgeryAlong ν (-p) (-q) W := by
  obtain ⟨hν, hopen, hpq, c, hc, hfill⟩ := h
  refine ⟨hν, hopen, hpq.neg_neg, fun u => c u⁻¹,
    fun u => by rw [hc, IsDehnSurgeryAlong.slope_neg], ?_⟩
  exact IsDehnFilling.of_inv_curve hfill fun _ => Or.inr rfl

/-- The slopes `(p, q)` and `(-p, -q)` give the same Dehn surgery. -/
theorem isDehnSurgeryAlong_neg_iff :
    IsDehnSurgeryAlong ν (-p) (-q) W ↔ IsDehnSurgeryAlong ν p q W :=
  ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

/-- Existence. In a Hausdorff space, the Dehn surgery along `ν` with slope `(p, q)` exists
exactly if `ν` is an embedding which maps the open solid torus onto an open set, `p` and `q`
are coprime, and the solid torus is tame from outside: the complement of the image of the open
solid torus is a 3-manifold whose boundary contains the image of the boundary torus. -/
theorem exists_isDehnSurgeryAlong_iff {M : Type u} [TopologicalSpace M] [T2Space M]
    {ν : Circle × closedBall (0 : ℂ) 1 → M} {p q : ℤ} :
    (∃ (W : Type u) (_ : TopologicalSpace W), IsDehnSurgeryAlong ν p q W) ↔
      IsEmbedding ν ∧ IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}) ∧ IsCoprime p q ∧
        TopManifold.IsTopologicalManifold 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ ∧
          Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
            TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
  constructor
  · rintro ⟨W, _, h⟩
    exact ⟨h.1, h.2.1, h.2.2.1, h.isTopologicalManifold_compl, h.preimage_image_subset_boundary⟩
  · rintro ⟨hν, hopen, hpq, hN, hbd⟩
    obtain ⟨W, tW, h⟩ := exists_isDehnFilling_compl_image_slope hν hpq hN hbd
    exact ⟨W, tW, hν, hopen, hpq, h⟩

/-- Half of a point of the closed unit disc lies in the closed unit disc. -/
theorem div_two_mem_closedBall (w : closedBall (0 : ℂ) 1) :
    (w : ℂ) / 2 ∈ closedBall (0 : ℂ) 1 := by
  have h := mem_closedBall_zero_iff.1 w.2
  rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
  linarith

/-- Existence in a 3-manifold.  Let `ν` embed the solid torus in a 3-manifold, the image of the
open solid torus being open.  Along the solid torus of half the thickness,
`(z, w) ↦ ν (z, w / 2)`, the Dehn surgery exists for every slope `(p, q)` with coprime `p` and
`q`: this solid torus is tame from outside, whatever the boundary torus of `ν` itself looks
like. -/
theorem exists_isDehnSurgeryAlong_half {M : Type u} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {ν : Circle × closedBall (0 : ℂ) 1 → M}
    (hν : IsEmbedding ν) (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) {p q : ℤ}
    (hpq : IsCoprime p q) :
    ∃ (W : Type u) (_ : TopologicalSpace W),
      IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 =>
        ν (x.1, ⟨(x.2 : ℂ) / 2, div_two_mem_closedBall x.2⟩)) p q W := by
  have := hM.t2Space
  exact exists_isDehnSurgeryAlong_iff.2 ⟨hν.comp isEmbedding_solidTorusShrink,
    isOpen_image_comp_solidTorusShrink hν hopen, hpq,
    isTopologicalManifold_compl_image_comp_solidTorusShrink hM hν hopen,
    preimage_image_comp_solidTorusShrink_subset_boundary hν hopen⟩

/-- Property. **Dehn surgery in a 3-manifold gives a 3-manifold.**  If `M` is a Hausdorff space
with charts in `ℝ³`, every space obtained from `M` by Dehn surgery along a solid torus has
charts in `ℝ³`: inside the new solid torus it looks like the old one, and outside the new solid
torus of half the thickness it looks like the complement of the old solid torus of half the
thickness. -/
theorem IsDehnSurgeryAlong.nonempty_chartedSpace [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (h : IsDehnSurgeryAlong ν p q W) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) W) := by
  obtain ⟨hν, hopen, -, c, hc, hfill⟩ := h
  exact nonempty_chartedSpace_of_isDehnFilling_compl_image hν hopen
    (IsDehnSurgeryAlong.norm_slope_snd p q) hc hfill

/-- Property. A space obtained by Dehn surgery along a solid torus in a Hausdorff space is a
Hausdorff space. -/
theorem IsDehnSurgeryAlong.t2Space [T2Space M] (h : IsDehnSurgeryAlong ν p q W) : T2Space W := by
  obtain ⟨-, -, -, c, -, hfill⟩ := h
  exact hfill.t2Space_of_fin_one

/-- Property. A space obtained by Dehn surgery along a solid torus in a compact space is
compact: together with the two properties before, surgery in a closed 3-manifold gives a closed
3-manifold. -/
theorem IsDehnSurgeryAlong.compactSpace [CompactSpace M] (h : IsDehnSurgeryAlong ν p q W) :
    CompactSpace W := by
  obtain ⟨-, hopen, -, c, -, hfill⟩ := h
  have : CompactSpace ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
    isCompact_iff_compactSpace.1 hopen.isClosed_compl.isCompact
  exact hfill.compactSpace_of_fin_one

/-- **The trivial surgery.**  Let `ν` embed the solid torus in a Hausdorff space `M`, the image
of the open solid torus being open and its complement a 3-manifold whose boundary contains the
image of the boundary torus.  The surgery along `ν` with slope the meridian gives `M` back. -/
theorem isDehnSurgeryAlong_one_zero [T2Space M] (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}))
    (hN : TopManifold.IsTopologicalManifold 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (hbd : Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) : IsDehnSurgeryAlong ν 1 0 M := by
  obtain ⟨c, hc, hfill⟩ := exists_isDehnFilling_compl_image_meridian hν hopen hN hbd
  exact ⟨hν, hopen, isCoprime_one_left, c,
    fun u => by rw [hc, IsDehnSurgeryAlong.slope_one_zero], hfill⟩

/-- Along a solid torus in a Hausdorff space `M` along which some Dehn surgery is defined, the
surgery with slope the meridian gives `M` back. -/
theorem IsDehnSurgeryAlong.one_zero [T2Space M] (h : IsDehnSurgeryAlong ν p q W) :
    IsDehnSurgeryAlong ν 1 0 M :=
  isDehnSurgeryAlong_one_zero h.1 h.2.1 h.isTopologicalManifold_compl
    h.preimage_image_subset_boundary

/-- Property. The space obtained by a Dehn surgery is again a topological 3-manifold, whatever
the ambient space: it consists of the exterior, which is a 3-manifold, and of a solid torus glued
to it along a component of its boundary. -/
theorem IsDehnSurgeryAlong.isTopologicalManifold (h : IsDehnSurgeryAlong ν p q W) :
    TopManifold.IsTopologicalManifold 3 W := by
  obtain ⟨-, -, -, c, -, hfill⟩ := h
  exact hfill.isTopologicalManifold_filling

/-- Dehn surgery is only done in 3-manifolds: a Hausdorff space in which a Dehn surgery along
some solid torus is defined is a topological 3-manifold, since it is the result of the trivial
surgery. -/
theorem IsDehnSurgeryAlong.isTopologicalManifold_ambient [T2Space M]
    (h : IsDehnSurgeryAlong ν p q W) : TopManifold.IsTopologicalManifold 3 M :=
  h.one_zero.isTopologicalManifold

/-- Property. Dehn surgery in a 3-manifold without boundary gives a 3-manifold without boundary:
the boundary torus of the exterior, which is all of its boundary, is filled. -/
theorem IsDehnSurgeryAlong.boundary_eq_empty [T2Space M] (h : IsDehnSurgeryAlong ν p q W)
    (hM : TopManifold.boundary 3 M = ∅) : TopManifold.boundary 3 W = ∅ := by
  have hsub := h.preimage_image_subset_boundary
  obtain ⟨hν, hopen, -, c, -, hfill⟩ := h
  refine hfill.boundary_eq_empty ?_
  rw [iUnion_const]
  refine hsub.antisymm fun y hy => ?_
  by_contra hyT
  -- off the boundary torus the exterior is an open subset of `M`
  have hclosed : IsClosed (range ν) := (isCompact_range hν.continuous).isClosed
  have hyν : (y : M) ∉ range ν := by
    rintro ⟨x, hx⟩
    exact hyT ⟨x, le_antisymm (mem_closedBall_zero_iff.1 x.2.2)
      (not_lt.1 fun hlt => y.2 ⟨x, hlt, hx⟩), hx⟩
  have hV : IsOpen {z : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ | (z : M) ∉ range ν} :=
    hclosed.isOpen_compl.preimage continuous_subtype_val
  have hf : IsOpenEmbedding
      (fun z : {z : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ | (z : M) ∉ range ν} => ((z : _) : M)) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert hclosed.isOpen_compl using 1
    ext m
    constructor
    · rintro ⟨z, rfl⟩
      exact z.2
    · intro hm
      exact ⟨⟨⟨m, fun ⟨x, _, hx⟩ => hm ⟨x, hx⟩⟩, hm⟩, rfl⟩
  have h1 : (⟨y, hyν⟩ : {z : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ | (z : M) ∉ range ν}) ∈
      TopManifold.boundary 3 {z : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ | (z : M) ∉ range ν} := by
    rw [TopManifold.boundary_subtype_of_isOpen hV]
    exact hy
  have h2 := (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf ⟨y, hyν⟩).2 h1
  rw [hM] at h2
  exact h2

/-- The spaces obtained by the trivial surgery are the spaces homeomorphic to `M`. -/
theorem isDehnSurgeryAlong_one_zero_iff [T2Space M] (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}))
    (hN : TopManifold.IsTopologicalManifold 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (hbd : Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) :
    IsDehnSurgeryAlong ν 1 0 W ↔ Nonempty (M ≃ₜ W) :=
  ⟨fun h => (isDehnSurgeryAlong_one_zero hν hopen hN hbd).nonempty_homeomorph h,
    fun ⟨e⟩ => (isDehnSurgeryAlong_one_zero hν hopen hN hbd).of_homeomorph e⟩

/-- **The trivial surgery in a 3-manifold.**  Let `ν` embed the solid torus in a 3-manifold `M`,
the image of the open solid torus being open.  The spaces obtained by the surgery with slope the
meridian along the solid torus of half the thickness, `(z, w) ↦ ν (z, w / 2)`, are the spaces
homeomorphic to `M`. -/
theorem isDehnSurgeryAlong_half_one_zero_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hν : IsEmbedding ν) (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) :
    IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 =>
        ν (x.1, ⟨(x.2 : ℂ) / 2, div_two_mem_closedBall x.2⟩)) 1 0 W ↔ Nonempty (M ≃ₜ W) := by
  have := hM.t2Space
  exact isDehnSurgeryAlong_one_zero_iff (hν.comp isEmbedding_solidTorusShrink)
    (isOpen_image_comp_solidTorusShrink hν hopen)
    (isTopologicalManifold_compl_image_comp_solidTorusShrink hM hν hopen)
    (preimage_image_comp_solidTorusShrink_subset_boundary hν hopen)

/-- **The trivial surgery in a 3-manifold without boundary.**  In a second countable Hausdorff
space charted on Euclidean 3-space, every embedded solid torus maps the open solid torus onto an
open set, and the spaces obtained by the surgery with slope the meridian along the solid torus
of half its thickness are the spaces homeomorphic to the ambient space. -/
theorem isDehnSurgeryAlong_half_one_zero_iff_of_chartedSpace
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [SecondCountableTopology M]
    (hν : IsEmbedding ν) :
    IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 =>
        ν (x.1, ⟨(x.2 : ℂ) / 2, div_two_mem_closedBall x.2⟩)) 1 0 W ↔ Nonempty (M ≃ₜ W) :=
  isDehnSurgeryAlong_half_one_zero_iff TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace
    hν (Knot.isOpen_image_openSolidTorus_of_chartedSpace hν.continuous hν.injective)

/-- Surgery along a solid torus is invariant under homeomorphisms of the ambient space: the
spaces obtained along `h ∘ ν` are those obtained along `ν`. -/
theorem isDehnSurgeryAlong_comp_homeomorph_iff {M' : Type*} [TopologicalSpace M'] (h : M ≃ₜ M') :
    IsDehnSurgeryAlong (h ∘ ν) p q W ↔ IsDehnSurgeryAlong ν p q W :=
  and_congr (IsEmbedding.of_comp_iff h.isEmbedding)
    (and_congr (by rw [image_comp]; exact h.isOpen_image) (and_congr Iff.rfl
      (exists_isDehnFilling_compl_image_comp_homeomorph_iff h ν
        (IsDehnSurgeryAlong.slope p q) W)))

/-- **Change of the longitude.**  The twisted solid torus `(z, w) ↦ ν (z, z ^ k * w)` has the
same image and the same meridian as `ν`, and its longitude is the longitude of `ν` plus `k`
meridians.  The surgery along it with slope `(p, q)` is the surgery along `ν` with slope
`(p + k q, q)`: the second coordinate of a slope does not depend on the longitude. -/
theorem isDehnSurgeryAlong_twist_iff (k : ℤ) :
    IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 =>
        ν (x.1, ⟨((x.1 ^ k : Circle) : ℂ) * (x.2 : ℂ), by
          rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
          exact mem_closedBall_zero_iff.1 x.2.2⟩)) p q W ↔
      IsDehnSurgeryAlong ν (p + k * q) q W :=
  and_congr (isEmbedding_comp_solidTorusTwist_iff k ν)
    (and_congr (by
        show IsOpen ((ν ∘ Knot.solidTorusTwist k) '' {x | ‖(x.2 : ℂ)‖ < 1}) ↔ _
        rw [image_comp, image_solidTorusTwist_norm k (· < 1)])
      (and_congr IsCoprime.add_mul_right_left_iff.symm
        (exists_isDehnFilling_compl_image_twist_iff k p q ν W)))

/-- **Reversing the core.**  The solid torus `(z, w) ↦ ν (z⁻¹, w)` has the same image and the
same meridian as `ν`, and its longitude is the longitude of `ν` run backwards.  The surgery
along it with slope `(p, q)` is the surgery along `ν` with slope `(p, -q)`: the sign of a slope
depends on the parametrisation. -/
theorem isDehnSurgeryAlong_inv_iff :
    IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 => ν (x.1⁻¹, x.2)) p q W ↔
      IsDehnSurgeryAlong ν p (-q) W := by
  have hτ : ∀ P : ℝ → Prop,
      (fun x : Circle × closedBall (0 : ℂ) 1 => (x.1⁻¹, x.2)) '' {x | P ‖(x.2 : ℂ)‖} =
        {x | P ‖(x.2 : ℂ)‖} := by
    intro P
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨(y.1⁻¹, y.2), hy, Prod.ext (inv_inv y.1) rfl⟩
  have hemb : IsEmbedding (fun x : Circle × closedBall (0 : ℂ) 1 => ν (x.1⁻¹, x.2)) ↔
      IsEmbedding ν := by
    have he : IsEmbedding (fun x : Circle × closedBall (0 : ℂ) 1 => (x.1⁻¹, x.2)) :=
      ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl _)).isEmbedding
    refine ⟨fun h => ?_, fun h => h.comp he⟩
    have h1 : ν = (fun x : Circle × closedBall (0 : ℂ) 1 => ν (x.1⁻¹, x.2)) ∘
        fun x : Circle × closedBall (0 : ℂ) 1 => (x.1⁻¹, x.2) := by
      funext y
      show ν y = ν ((y.1⁻¹)⁻¹, y.2)
      rw [inv_inv]
    rw [h1]
    exact h.comp he
  have h := exists_isDehnFilling_compl_image_comp_iff
    (fun x : Circle × closedBall (0 : ℂ) 1 => (x.1⁻¹, x.2)) (hτ (· < 1)) (hτ (· = 1)) ν
    (IsDehnSurgeryAlong.slope p q) W
  have hκ : ∀ u : Circle, ((IsDehnSurgeryAlong.slope p q u).1⁻¹, (IsDehnSurgeryAlong.slope p q u).2)
      = IsDehnSurgeryAlong.slope p (-q) u := by
    intro u
    simp [IsDehnSurgeryAlong.slope]
  simp only [hκ] at h
  have hopen : IsOpen ((fun x : Circle × closedBall (0 : ℂ) 1 => ν (x.1⁻¹, x.2)) ''
      {x | ‖(x.2 : ℂ)‖ < 1}) ↔ IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}) := by
    show IsOpen ((ν ∘ fun x : Circle × closedBall (0 : ℂ) 1 => (x.1⁻¹, x.2)) ''
      {x | ‖(x.2 : ℂ)‖ < 1}) ↔ _
    rw [image_comp, hτ (· < 1)]
  exact and_congr hemb (and_congr hopen (and_congr (IsCoprime.neg_right_iff p q).symm h))

/-- The inclusion of the torus `S¹ × S¹` into the solid torus `S¹ × D²`, as its boundary torus,
is an embedding. -/
theorem isEmbedding_torusInclusion : IsEmbedding Knot.torusInclusion := by
  refine (Knot.torusInclusion.continuous.isClosedEmbedding fun x y h => ?_).isEmbedding
  have h1 : (Knot.torusInclusion x).1 = (Knot.torusInclusion y).1 := congrArg Prod.fst h
  have h2 : ((Knot.torusInclusion x).2 : ℂ) = ((Knot.torusInclusion y).2 : ℂ) :=
    congrArg (fun z : Circle × closedBall (0 : ℂ) 1 => (z.2 : ℂ)) h
  exact Prod.ext h1 (Circle.ext h2)

/-- Parallel curves on the boundary torus give the same fillings of the complement of the open
solid torus: a filling along the curve `u ↦ ν (κ u)` is a filling along its translate
`u ↦ ν (a z, b w)`, `(z, w) = κ u`, for points `a`, `b` of the circle. -/
theorem exists_isDehnFilling_compl_image_translate (hν : IsEmbedding ν)
    (κ : Circle → Circle × Circle) (a b : Circle)
    (h : ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = ν (Knot.torusInclusion (κ u))) ∧
        IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W) :
    ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = ν (Knot.torusInclusion (a * (κ u).1, b * (κ u).2))) ∧
        IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W := by
  have hinj := hν.injective
  obtain ⟨c, hc, hfill⟩ := h
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a
  obtain ⟨β, rfl⟩ := Circle.exp_surjective b
  -- the isotopy of the torus from the identity to the translation
  have hH : Continuous fun x : unitInterval × (Circle × Circle) =>
      (Circle.exp ((x.1 : ℝ) * α) * x.2.1, Circle.exp ((x.1 : ℝ) * β) * x.2.2) := by fun_prop
  have hbij : ∀ t : unitInterval, Function.Bijective fun x : Circle × Circle =>
      (Circle.exp ((t : ℝ) * α) * x.1, Circle.exp ((t : ℝ) * β) * x.2) := fun t =>
    ((Homeomorph.mulLeft (Circle.exp ((t : ℝ) * α))).prodCongr
      (Homeomorph.mulLeft (Circle.exp ((t : ℝ) * β)))).bijective
  have hmem : ∀ x : Circle × Circle,
      ν (Knot.torusInclusion x) ∈ (ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := fun x =>
    apply_mem_compl_image_of_norm_eq_one hinj (Circle.norm_coe x.2)
  -- the torus `S¹ × S¹` as the boundary torus, a subspace of the complement
  have hrange : range (ν ∘ Knot.torusInclusion) =
      Subtype.val '' (Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) :
        Set ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) := by
    rw [Subtype.image_preimage_coe]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨hmem x, Knot.torusInclusion x, Circle.norm_coe x.2, rfl⟩
    · rintro ⟨-, x, hx, rfl⟩
      exact ⟨(x.1, SolidTorusExtension.toCircle (x.2 : ℂ) hx), rfl⟩
  obtain ⟨e, he⟩ := exists_homeomorph_of_range_eq_image (hν.comp isEmbedding_torusInclusion)
    IsEmbedding.subtypeVal hrange
  refine ⟨fun u => ⟨ν (Knot.torusInclusion
    (Circle.exp α * (κ u).1, Circle.exp β * (κ u).2)), hmem _⟩, fun u => rfl, ?_⟩
  refine hfill.of_isotopy (fun _ x => e (Circle.exp ((x.1 : ℝ) * α) * (e.symm x.2).1,
      Circle.exp ((x.1 : ℝ) * β) * (e.symm x.2).2)) (fun _ => ?_) (fun _ t => ?_)
    (fun _ x => ?_) fun _ u => ⟨e (κ u), ?_, ?_⟩
  · exact e.continuous.comp
      (hH.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · exact e.bijective.comp ((hbij t).comp e.symm.bijective)
  · simp
  · exact Subtype.ext ((he (κ u)).trans (hc u).symm)
  · apply Subtype.ext
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [Homeomorph.symm_apply_apply, h1, one_mul]
    exact he _

/-- Fixture: the rotation `(z, w) ↦ (a z, b w)` of the solid torus `S¹ × D²`, for points `a`, `b`
of the circle. -/
noncomputable def solidTorusRotate (a b : Circle) (x : Circle × closedBall (0 : ℂ) 1) :
    Circle × closedBall (0 : ℂ) 1 :=
  (a * x.1, ⟨(b : ℂ) * (x.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 x.2.2⟩)

/-- **The base point of the slope curve does not matter.**  Rotating the solid torus,
`(z, w) ↦ ν (a z, b w)` for points `a`, `b` of the circle, keeps its image and its core and moves
the curve `u ↦ ν (u ^ q, u ^ p)` to the parallel curve `u ↦ ν (a u ^ q, b u ^ p)`.  The surgery
along the rotated solid torus with slope `(p, q)` gives the same spaces: the relation depends on
the class of the slope, not on the curve through the point `ν (1, 1)` which represents it. -/
theorem isDehnSurgeryAlong_comp_solidTorusRotate_iff (a b : Circle) :
    IsDehnSurgeryAlong (ν ∘ solidTorusRotate a b) p q W ↔ IsDehnSurgeryAlong ν p q W := by
  have hcont : ∀ a b : Circle, Continuous (solidTorusRotate a b) := fun a b => by
    unfold solidTorusRotate
    fun_prop
  have hinv : ∀ (a b : Circle) (x : Circle × closedBall (0 : ℂ) 1),
      solidTorusRotate a⁻¹ b⁻¹ (solidTorusRotate a b x) = x := fun a b x =>
    Prod.ext (inv_mul_cancel_left a x.1) (Subtype.ext (by
      show ((b⁻¹ : Circle) : ℂ) * ((b : ℂ) * (x.2 : ℂ)) = (x.2 : ℂ)
      rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]))
  have hinv' : ∀ (a b : Circle) (x : Circle × closedBall (0 : ℂ) 1),
      solidTorusRotate a b (solidTorusRotate a⁻¹ b⁻¹ x) = x := fun a b x => by
    simpa using hinv a⁻¹ b⁻¹ x
  have hemb : ∀ a b : Circle, IsEmbedding (solidTorusRotate a b) := fun a b =>
    IsEmbedding.of_leftInverse (hinv a b) (hcont a⁻¹ b⁻¹) (hcont a b)
  have hτ : ∀ P : ℝ → Prop,
      solidTorusRotate a b '' {x | P ‖(x.2 : ℂ)‖} = {x | P ‖(x.2 : ℂ)‖} := by
    have hnorm : ∀ (a b : Circle) (x : Circle × closedBall (0 : ℂ) 1),
        ‖((solidTorusRotate a b x).2 : ℂ)‖ = ‖(x.2 : ℂ)‖ := fun a b x => by
      show ‖(b : ℂ) * (x.2 : ℂ)‖ = _
      rw [norm_mul, Circle.norm_coe, one_mul]
    intro P
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show P ‖((solidTorusRotate a b x).2 : ℂ)‖
      rw [hnorm]
      exact hx
    · intro hy
      refine ⟨solidTorusRotate a⁻¹ b⁻¹ y, ?_, hinv' a b y⟩
      show P ‖((solidTorusRotate a⁻¹ b⁻¹ y).2 : ℂ)‖
      rw [hnorm]
      exact hy
  have hembν : IsEmbedding (ν ∘ solidTorusRotate a b) ↔ IsEmbedding ν := by
    refine ⟨fun h => ?_, fun h => h.comp (hemb a b)⟩
    have h1 : ν = (ν ∘ solidTorusRotate a b) ∘ solidTorusRotate a⁻¹ b⁻¹ :=
      funext fun y => congrArg ν (hinv' a b y).symm
    rw [h1]
    exact h.comp (hemb a⁻¹ b⁻¹)
  have hopen : IsOpen ((ν ∘ solidTorusRotate a b) '' {x | ‖(x.2 : ℂ)‖ < 1}) ↔
      IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}) := by
    rw [image_comp, hτ (· < 1)]
  have hslope : ∀ u : Circle, solidTorusRotate a b (IsDehnSurgeryAlong.slope p q u) =
      Knot.torusInclusion (a * u ^ q, b * u ^ p) := fun u =>
    Prod.ext rfl (Subtype.ext (Circle.coe_mul b (u ^ p)).symm)
  have hcomp := exists_isDehnFilling_compl_image_comp_iff (solidTorusRotate a b) (hτ (· < 1))
    (hτ (· = 1)) ν (IsDehnSurgeryAlong.slope p q) W
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hν := hembν.1 h1
    obtain ⟨c, hc, hfill⟩ := hcomp.1 h4
    obtain ⟨c', hc', hfill'⟩ := exists_isDehnFilling_compl_image_translate hν
      (fun u => (a * u ^ q, b * u ^ p)) a⁻¹ b⁻¹
      ⟨c, fun u => (hc u).trans (congrArg ν (hslope u)), hfill⟩
    refine ⟨hν, hopen.1 h2, h3, c', fun u => ?_, hfill'⟩
    have h5 := hc' u
    simp only [inv_mul_cancel_left] at h5
    exact h5
  · rintro ⟨hν, h2, h3, c, hc, hfill⟩
    obtain ⟨c', hc', hfill'⟩ := exists_isDehnFilling_compl_image_translate hν
      (fun u => (u ^ q, u ^ p)) a b ⟨c, hc, hfill⟩
    exact ⟨hembν.2 hν, hopen.2 h2, h3,
      hcomp.2 ⟨c', fun u => (hc' u).trans (congrArg ν (hslope u).symm), hfill'⟩⟩

/-- **The surgery does not depend on the thickness of the solid torus.**  Let `ν` embed the
solid torus in a 3-manifold, the image of the open solid torus being open and its complement a
3-manifold whose boundary contains the image of the boundary torus.  The surgeries along the
solid torus of half the thickness, `(z, w) ↦ ν (z, w / 2)`, are the surgeries along `ν`, with
the same coordinates of the slope. -/
theorem isDehnSurgeryAlong_half_iff {M : Type u} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M)
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}))
    (hN : TopManifold.IsTopologicalManifold 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (hbd : Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (p q : ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 =>
        ν (x.1, ⟨(x.2 : ℂ) / 2, div_two_mem_closedBall x.2⟩)) p q W ↔
      IsDehnSurgeryAlong ν p q W :=
  (isDehnSurgeryAlong_iff_exists_isDehnFilling (hν.comp isEmbedding_solidTorusShrink)
    (isOpen_image_comp_solidTorusShrink hν hopen)).trans
    ((exists_isDehnFilling_compl_image_shrink_iff hM hν hopen hN hbd p q W).trans
      (isDehnSurgeryAlong_iff_exists_isDehnFilling hν hopen).symm)

/-- A Dehn surgery along a solid torus in a 3-manifold is also a Dehn surgery along the solid
torus of half the thickness, with the same coordinates of the slope. -/
theorem IsDehnSurgeryAlong.half {M : Type u} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {ν : Circle × closedBall (0 : ℂ) 1 → M}
    {p q : ℤ} {W : Type*} [TopologicalSpace W] (h : IsDehnSurgeryAlong ν p q W) :
    IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 =>
      ν (x.1, ⟨(x.2 : ℂ) / 2, div_two_mem_closedBall x.2⟩)) p q W :=
  (isDehnSurgeryAlong_half_iff hM h.1 h.2.1 h.isTopologicalManifold_compl
    h.preimage_image_subset_boundary p q W).2 h

/-- **The surgery depends on the knot and the longitude, not on the tube.**  In a second
countable Hausdorff space charted on Euclidean 3-space, the solid torus of half the thickness of
a tube of a knot `K` is again a tube of `K`, and if the tube is tame from outside, the surgeries
along the thinner tube are the surgeries along the tube, with the same coordinates of the
slope. -/
theorem isTube_half_and_isDehnSurgeryAlong_half_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [SecondCountableTopology M]
    {K : Set M} {ν : Circle × closedBall (0 : ℂ) 1 → M} (hν : Knot.IsTube K ν)
    (hN : TopManifold.IsTopologicalManifold 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (hbd : Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (p q : ℤ) (W : Type*) [TopologicalSpace W] :
    Knot.IsTube K (fun x : Circle × closedBall (0 : ℂ) 1 =>
        ν (x.1, ⟨(x.2 : ℂ) / 2, div_two_mem_closedBall x.2⟩)) ∧
      (IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 =>
          ν (x.1, ⟨(x.2 : ℂ) / 2, div_two_mem_closedBall x.2⟩)) p q W ↔
        IsDehnSurgeryAlong ν p q W) :=
  ⟨isTube_comp_solidTorusShrink hν, isDehnSurgeryAlong_half_iff
    TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace hν.1
    (Knot.isOpen_image_openSolidTorus_of_chartedSpace hν.1.continuous hν.1.injective) hN hbd
    p q W⟩

end General

section Smooth

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {L : Knot.Link (𝓡 3) M 1}

/-- **Surgery along the solid torus of a smooth tube is the surgery of smooth knots.**  A tube
`T` of a smooth knot in a Hausdorff 3-manifold gives the map `(v, w) ↦ T 0 (arg v, w)` of the
solid torus, a tube of the image of the knot.  A space is obtained by Dehn surgery along it with
slope `(p, q)` exactly if it is obtained by Dehn surgery along `T` with coefficient `p / q`. -/
theorem isDehnSurgeryAlong_tube_iff (T : Knot.Tube L) (p q : ℤ) (W : Type*)
    [TopologicalSpace W] :
    Knot.IsTube L.carrier (fun x : Circle × closedBall (0 : ℂ) 1 =>
        T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ))) ∧
      (IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 =>
          T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ))) p q W ↔
        IsDehnSurgery T (fun _ => p) (fun _ => q) W) :=
  ⟨isTube_tubeSolidTorus T, (isDehnSurgeryAlong_iff_exists_isDehnFilling
    (isTube_tubeSolidTorus T).1 ((tubeSolidTorus_image_lt T).symm ▸ T.isOpen_openTube)).trans
      (exists_isDehnFilling_tubeSolidTorus_iff T p q W)⟩

end Smooth

section Unknot

/-- The 3-sphere, the unit sphere of `ℝ⁴`. -/
abbrev threeSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Fixture: the 2-sphere, the unit sphere of `ℝ³`. -/
abbrev twoSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Fixture: the radial tube around the unknot of the 3-sphere, as a map of the solid torus
`S¹ × D²`.  The point `(z, w)` goes to the point `(z, w) / √(1 + |w|²)` of the unit sphere of
`ℝ⁴ = ℂ²`. -/
noncomputable def unknotSolidTorus (x : Circle × closedBall (0 : ℂ) 1) : threeSphere :=
  ⟨!₂[(x.1 : ℂ).re / √(1 + ((x.2 : ℂ).re ^ 2 + (x.2 : ℂ).im ^ 2)),
      (x.1 : ℂ).im / √(1 + ((x.2 : ℂ).re ^ 2 + (x.2 : ℂ).im ^ 2)),
      (x.2 : ℂ).re / √(1 + ((x.2 : ℂ).re ^ 2 + (x.2 : ℂ).im ^ 2)),
      (x.2 : ℂ).im / √(1 + ((x.2 : ℂ).re ^ 2 + (x.2 : ℂ).im ^ 2))],
    (Surgery.Unknot.tubeFun x.1 (x.2 : ℂ)).2⟩

/-- The radial tube maps the open solid torus onto an open subset of the 3-sphere. -/
theorem isOpen_image_unknotSolidTorus :
    IsOpen (unknotSolidTorus '' {x | ‖(x.2 : ℂ)‖ < 1}) :=
  Knot.isOpen_image_openSolidTorus_of_chartedSpace
    Surgery.Unknot.isEmbedding_radialTube.continuous
    Surgery.Unknot.isEmbedding_radialTube.injective

/-- **Surgeries along the unknot which give back the 3-sphere.**  The radial tube is a tube of
the unknot `Knot.sphereUnknot`, and for every integer `q` the surgery along it with slope
`μ + q λ` gives the 3-sphere. -/
theorem isDehnSurgeryAlong_unknotSolidTorus_one_int (q : ℤ) :
    Knot.IsTube Knot.sphereUnknot unknotSolidTorus ∧
      IsDehnSurgeryAlong unknotSolidTorus 1 q threeSphere :=
  ⟨Surgery.Unknot.isTube_radialTube, Surgery.Unknot.isEmbedding_radialTube,
    isOpen_image_unknotSolidTorus, isCoprime_one_left,
    (Surgery.Unknot.exists_isDehnFilling_radialTube_one_int_iff q _).2 ⟨Homeomorph.refl _⟩⟩

/-- Value. The spaces obtained by the surgery along the unknot with slope `μ + q λ` are the
spaces homeomorphic to the 3-sphere. -/
theorem isDehnSurgeryAlong_unknotSolidTorus_one_int_iff (q : ℤ) (W : Type*)
    [TopologicalSpace W] :
    IsDehnSurgeryAlong unknotSolidTorus 1 q W ↔ Nonempty (threeSphere ≃ₜ W) :=
  (isDehnSurgeryAlong_iff_exists_isDehnFilling Surgery.Unknot.isEmbedding_radialTube
    isOpen_image_unknotSolidTorus).trans
    (Surgery.Unknot.exists_isDehnFilling_radialTube_one_int_iff q W)

/-- Value. The spaces obtained by the surgery along the unknot with slope the longitude `λ` are
the spaces homeomorphic to `S¹ × S²`. -/
theorem isDehnSurgeryAlong_unknotSolidTorus_zero_one_iff (W : Type*) [TopologicalSpace W] :
    IsDehnSurgeryAlong unknotSolidTorus 0 1 W ↔ Nonempty (Circle × twoSphere ≃ₜ W) :=
  (isDehnSurgeryAlong_iff_exists_isDehnFilling Surgery.Unknot.isEmbedding_radialTube
    isOpen_image_unknotSolidTorus).trans
    (Surgery.Unknot.exists_isDehnFilling_radialTube_zero_one_iff W)

/-- Non-example. The surgery along the unknot with slope the longitude does not give the
3-sphere. -/
theorem not_isDehnSurgeryAlong_unknotSolidTorus_zero_one_sphere :
    ¬ IsDehnSurgeryAlong unknotSolidTorus 0 1 threeSphere := by
  intro h
  obtain ⟨e⟩ := (isDehnSurgeryAlong_unknotSolidTorus_zero_one_iff _).1 h
  exact Surgery.Unknot.isEmpty_homeomorph_sphere_circle_prod_sphere.false e.symm

/-- Non-example. The surgery along the unknot with slope `μ + q λ` does not give `S¹ × S²`. -/
theorem not_isDehnSurgeryAlong_unknotSolidTorus_one_int_circle_prod (q : ℤ) :
    ¬ IsDehnSurgeryAlong unknotSolidTorus 1 q (Circle × twoSphere) := by
  intro h
  obtain ⟨e⟩ := (isDehnSurgeryAlong_unknotSolidTorus_one_int_iff q _).1 h
  exact Surgery.Unknot.isEmpty_homeomorph_sphere_circle_prod_sphere.false e

/-- **The surgeries along the unknot which give the 3-sphere.**  The surgery along the radial
tube of the unknot with slope `p μ + q λ` gives the 3-sphere exactly when `p = ± 1`. -/
theorem isDehnSurgeryAlong_unknotSolidTorus_sphere_iff (p q : ℤ) :
    IsDehnSurgeryAlong unknotSolidTorus p q threeSphere ↔ p = 1 ∨ p = -1 :=
  (isDehnSurgeryAlong_iff_exists_isDehnFilling Surgery.Unknot.isEmbedding_radialTube
    isOpen_image_unknotSolidTorus).trans
    (Surgery.Unknot.exists_isDehnFilling_radialTube_sphere_iff p q)

/-- Value. For `p ≥ 1` and `q` coprime to `p`, the spaces obtained by the surgery along the
unknot with slope `p μ + q λ` are the spaces homeomorphic to the lens space `L(p, q)`. -/
theorem isDehnSurgeryAlong_unknotSolidTorus_lensSpace_iff (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgeryAlong unknotSolidTorus (p : ℤ) q W ↔ Nonempty (LensSpace p q ≃ₜ W) :=
  (isDehnSurgeryAlong_iff_exists_isDehnFilling Surgery.Unknot.isEmbedding_radialTube
    isOpen_image_unknotSolidTorus).trans
    (Surgery.Unknot.exists_isDehnFilling_radialTube_lensSpace_iff p hp q hpq W)

/-- Value. The fundamental group of a space obtained by the surgery along the unknot with slope
`p μ + q λ` is cyclic of order `|p|`, infinite cyclic for `p = 0`. -/
theorem IsDehnSurgeryAlong.nonempty_fundamentalGroup_mulEquiv_unknotSolidTorus {p q : ℤ}
    {W : Type*} [TopologicalSpace W] (h : IsDehnSurgeryAlong unknotSolidTorus p q W) (x : W) :
    Nonempty (FundamentalGroup W x ≃* Multiplicative (ZMod p.natAbs)) :=
  (Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling_radialTube h.2.2.2).2 x

/-- Value. The first integral homology group of a space obtained by the surgery along the unknot
with slope `p μ + q λ` is cyclic of order `|p|`, infinite cyclic for `p = 0`. -/
theorem IsDehnSurgeryAlong.nonempty_homologyOne_linearEquiv_unknotSolidTorus {p q : ℤ}
    {W : Type u} [TopologicalSpace W] (h : IsDehnSurgeryAlong unknotSolidTorus p q W)
    {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B₀).obj
      (TopCat.of W)) ≃ₗ[ℤ] ZMod p.natAbs) :=
  Surgery.Unknot.nonempty_homologyOne_linearEquiv_of_isDehnFilling_radialTube h.2.2.2 ψ

/-- The exterior of the unknot is a solid torus whose meridian is the longitude of the tube: the
surgery along the unknot with slope `(p, q)` is the Dehn filling of the solid torus `D² × S¹`
along the curve `u ↦ (u ^ q, u ^ p)` of its boundary torus. -/
theorem isDehnSurgeryAlong_unknotSolidTorus_iff_isDehnFilling_solidTorus (p q : ℤ) (W : Type*)
    [TopologicalSpace W] :
    IsDehnSurgeryAlong unknotSolidTorus p q W ↔
      IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ q : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩, u ^ p)) W :=
  (isDehnSurgeryAlong_iff_exists_isDehnFilling Surgery.Unknot.isEmbedding_radialTube
    isOpen_image_unknotSolidTorus).trans
    (Surgery.Unknot.exists_isDehnFilling_radialTube_solidTorus_iff p q W)

/-- The twist along the unknot: the surgery along the unknot with slope `(p, q)` only depends
on `q` modulo `p`. -/
theorem isDehnSurgeryAlong_unknotSolidTorus_twist_iff (k p q : ℤ) (W : Type*)
    [TopologicalSpace W] :
    IsDehnSurgeryAlong unknotSolidTorus p (q + k * p) W ↔
      IsDehnSurgeryAlong unknotSolidTorus p q W :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr IsCoprime.add_mul_right_right_iff
    (Surgery.Unknot.exists_isDehnFilling_radialTube_twist_iff k p q W)))

/-- **The trivial surgery along a knot of the 3-sphere.**  For every tube of every knot of the
3-sphere, the solid torus of half the thickness is again a tube of the knot, and the surgery
along it with slope the meridian gives the 3-sphere. -/
theorem isDehnSurgeryAlong_half_one_zero_sphere {K : Set threeSphere}
    {ν : Circle × closedBall (0 : ℂ) 1 → threeSphere} (hν : Knot.IsTube K ν) :
    Knot.IsTube K (fun x : Circle × closedBall (0 : ℂ) 1 =>
        ν (x.1, ⟨(x.2 : ℂ) / 2, div_two_mem_closedBall x.2⟩)) ∧
      IsDehnSurgeryAlong (fun x : Circle × closedBall (0 : ℂ) 1 =>
        ν (x.1, ⟨(x.2 : ℂ) / 2, div_two_mem_closedBall x.2⟩)) 1 0 threeSphere :=
  ⟨isTube_comp_solidTorusShrink hν,
    (isDehnSurgeryAlong_half_one_zero_iff_of_chartedSpace hν.1).2 ⟨Homeomorph.refl _⟩⟩

/-- **The converse of the surgery theorem.**  A knot that is carried onto the unknot by a
homeomorphism of the 3-sphere has a tube along which all the surgeries with slope `μ + q λ` give
the 3-sphere. -/
theorem exists_isTube_isDehnSurgeryAlong_of_coarseEquivalent_sphereUnknot {K : Set threeSphere}
    (hK : Knot.CoarseEquivalent K Knot.sphereUnknot) :
    ∃ ν, Knot.IsTube K ν ∧ ∀ q : ℤ, IsDehnSurgeryAlong ν 1 q threeSphere := by
  obtain ⟨f, hf⟩ := hK
  have hU := fun q : ℤ => isDehnSurgeryAlong_unknotSolidTorus_one_int q
  refine ⟨f.symm ∘ unknotSolidTorus,
    Knot.IsTube.of_isEmbedding (f.symm.isEmbedding.comp (hU 0).1.1) ?_, fun q => ?_⟩
  · rw [image_comp, (hU 0).1.2.1, ← hf, ← image_comp]
    simp
  · exact (isDehnSurgeryAlong_comp_homeomorph_iff f.symm).2 (hU q).2

end Unknot

end Manifold3
