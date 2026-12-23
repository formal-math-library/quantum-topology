/-
Charts and trivialisations over the space of fibres of a bordered Seifert fibred space.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Manifold3.SeifertVolume.Tubes
import Canon.Lemmas.NormalSurfaces.TorusFamily.HalfTube
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The space of fibres of a bordered Seifert fibred space

Every point of the space of fibres has a neighbourhood that is a closed disc under a fibred solid
torus. Off the centres of these discs, in particular over the boundary, the projection is a
circle bundle: in a torus of type `(p, q)` with `a q + b p = 1` the map `(z, w) ↦ w ^ a (z / |z|) ^ b`
turns once along every fibre off the core.  So in a compact space only finitely many fibres are
exceptional, all of them in the interior, the interior of the base has charts to the plane, and
at the boundary there are half plane charts with trivial bundles.

## Main definitions

* `NormalSurfaces.SeifertBase.exceptional`: the points without a trivialisation round them.
* `NormalSurfaces.SeifertBase.baseInterior`: the points under interior points.

## Main results

* `NormalSurfaces.SeifertBase.finite_exceptional`, `exceptional_subset_baseInterior`.
* `NormalSurfaces.SeifertBase.exists_trivializations`: the bundle over the other points.
* `NormalSurfaces.SeifertBase.exists_plane_chart`, `exists_halfPlane_chart`.
-/

open Set Topology Metric Bundle Manifold3
open Jordan (dir)

noncomputable section

namespace NormalSurfaces.SeifertBase

variable {M : Type*} [TopologicalSpace M]

/-- The projection of the closed solid torus of type `(p, q)` onto its disc of orbits. -/
def toDisc (p : ℤ) (q : ℕ) (a : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 :=
  ⟨tubeProj p q ((a.1 : ℂ), a.2), by
    rw [mem_closedBall_zero_iff, norm_tubeProj]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 a.1.2)⟩

/-- The projection onto the disc of orbits is continuous. -/
theorem continuous_toDisc (p : ℤ) (q : ℕ) : Continuous (toDisc p q) :=
  Continuous.subtype_mk (continuous_tubeProj.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) _

/-- Every point of the disc is under a point of the solid torus. -/
theorem toDisc_surjective (p : ℤ) {q : ℕ} (hq : q ≠ 0) : Function.Surjective (toDisc p q) := by
  intro v
  obtain ⟨a, ha⟩ := tubeProj_surjective (p := p) hq (v : ℂ)
  have h : ‖a.1‖ ^ q ≤ 1 := by
    rw [← norm_tubeProj (p := p), ha]
    exact mem_closedBall_zero_iff.1 v.2
  exact ⟨(⟨a.1, mem_closedBall_zero_iff.2 ((pow_le_one_iff_of_nonneg (norm_nonneg _) hq).1 h)⟩,
    a.2), Subtype.ext ha⟩

variable (S : SeifertFibration M)

/-- A fibred solid torus over a closed disc of the space of fibres. -/
structure DiscChart where
  /-- The first invariant. -/
  p : ℤ
  /-- The second invariant. -/
  q : ℕ
  /-- The parametrisation of the solid torus. -/
  torus : closedBall (0 : ℂ) 1 × Circle → M
  /-- The parametrisation of the disc. -/
  disc : closedBall (0 : ℂ) 1 → Quotient S.fibres
  /-- The second invariant is not zero. -/
  q_ne_zero : q ≠ 0
  /-- The invariants are coprime. -/
  isCoprime : IsCoprime p q
  /-- The solid torus is embedded. -/
  isClosedEmbedding_torus : IsClosedEmbedding torus
  /-- The disc is embedded. -/
  isClosedEmbedding_disc : IsClosedEmbedding disc
  /-- The solid torus lies over the disc. -/
  fibreMk_torus : ∀ a, S.fibreMk (torus a) = disc (toDisc p q a)
  /-- It is all that lies over the disc. -/
  preimage_range : S.fibreMk ⁻¹' range disc = range torus

/-- Every point of the space of fibres is inside a disc chart. -/
theorem exists_discChart (b : Quotient S.fibres) :
    ∃ D : DiscChart S, b ∈ interior (range D.disc) := by
  have : T2Space M := S.isOrientableManifold.t2Space
  have := S.t2Space_fibreSpace
  obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds_nat x
  set φ : closedBall (0 : ℂ) 1 × Circle → M := fun a => (e.symm a : M) with hφdef
  have hφ : IsClosedEmbedding φ :=
    (continuous_subtype_val.comp e.symm.continuous).isClosedEmbedding
      (Subtype.val_injective.comp e.symm.injective)
  have key : ∀ a a', S.fibreMk (φ a) = S.fibreMk (φ a') ↔ toDisc p q a = toDisc p q a' := by
    intro a a'
    rw [← modelProj_eq_iff hpq hq he]
    simp [modelProj, toDisc, Subtype.ext_iff, Homeomorph.apply_symm_apply]
  choose s hs using toDisc_surjective p hq
  let j : closedBall (0 : ℂ) 1 → Quotient S.fibres := fun v => S.fibreMk (φ (s v))
  have hjφ : ∀ a, S.fibreMk (φ a) = j (toDisc p q a) := fun a => (key _ _).2 (hs _).symm
  have hjc : Continuous j := ((continuous_toDisc p q).isClosedMap.isQuotientMap
    (continuous_toDisc p q) (toDisc_surjective p hq)).continuous_iff.2
      ((S.continuous_fibreMk.comp hφ.continuous).congr hjφ)
  have hrange : range φ = N := by
    ext y
    exact ⟨fun ⟨a, ha⟩ => ha ▸ (e.symm a).2, fun hy => ⟨e ⟨y, hy⟩, by simp [hφdef]⟩⟩
  refine ⟨⟨p, q, φ, j, hq, hpq, hφ, hjc.isClosedEmbedding fun v w h => ?_, hjφ, ?_⟩, ?_⟩
  · have := (key _ _).1 h
    rwa [hs, hs] at this
  · refine Subset.antisymm ?_ (range_subset_iff.2 fun a => ⟨_, (hjφ a).symm⟩)
    rintro y ⟨v, hv⟩
    rw [hrange]
    exact hsat _ (e.symm (s v)).2 y (S.fibreMk_eq_iff.1 hv)
  · obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
    refine interior_maximal ?_ (S.isOpenMap_fibreMk U hU)
      (mem_image_of_mem _ (hcU (S.fibres.refl x)))
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, (hjφ (e ⟨y, hUN hy⟩)).symm.trans (by simp [hφdef])⟩

variable {S}

/-- An angle round the solid torus of type `(p, q)` for `a q + b p = 1`. -/
def angle (a b : ℤ) (y : closedBall (0 : ℂ) 1 × Circle) : Circle := y.2 ^ a * dir (y.1 : ℂ) ^ b

/-- The point over `v` with the angle `θ`. -/
def pointAt (p : ℤ) (q : ℕ) (a b : ℤ) (x : closedBall (0 : ℂ) 1 × Circle) :
    closedBall (0 : ℂ) 1 × Circle :=
  (⟨((‖(x.1 : ℂ)‖ ^ (q : ℝ)⁻¹ : ℝ) : ℂ) * (dir (x.1 : ℂ) ^ a * x.2 ^ p : Circle), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_one (norm_nonneg _) (mem_closedBall_zero_iff.1 x.1.2)
      (inv_nonneg.2 (Nat.cast_nonneg _))⟩, dir (x.1 : ℂ) ^ (-b) * x.2 ^ q)

/-- The point lies over `v`. -/
theorem toDisc_pointAt {p a b : ℤ} {q : ℕ} (hq : q ≠ 0) (hab : a * q + b * p = 1)
    {x : closedBall (0 : ℂ) 1 × Circle} (hx : (x.1 : ℂ) ≠ 0) :
    toDisc p q (pointAt p q a b x) = x.1 := by
  have hc : (dir (x.1 : ℂ) ^ a * x.2 ^ p) ^ (q : ℤ) *
      (dir (x.1 : ℂ) ^ (-b) * x.2 ^ q) ^ (-p) = dir (x.1 : ℂ) := by
    rw [← zpow_natCast x.2 q, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      mul_mul_mul_comm, ← zpow_add, ← zpow_add,
      show p * (q : ℤ) + (q : ℤ) * -p = 0 by ring, zpow_zero, mul_one,
      show a * (q : ℤ) + -b * -p = 1 by linarith, zpow_one]
  refine Subtype.ext ?_
  simp only [toDisc, pointAt, tubeProj]
  rw [mul_pow, ← Circle.coe_pow, mul_assoc, ← Circle.coe_mul, ← zpow_natCast
    (dir (x.1 : ℂ) ^ a * x.2 ^ p) q, hc, ← Complex.ofReal_pow,
    Real.rpow_inv_natCast_pow (norm_nonneg _) hq]
  exact Jordan.norm_mul_dir hx

/-- The point has the angle `θ`. -/
theorem angle_pointAt {p a b : ℤ} {q : ℕ} (hab : a * q + b * p = 1)
    {x : closedBall (0 : ℂ) 1 × Circle} (hx : (x.1 : ℂ) ≠ 0) :
    angle a b (pointAt p q a b x) = x.2 := by
  have hpos : 0 < ‖(x.1 : ℂ)‖ ^ (q : ℝ)⁻¹ := Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _
  simp only [angle, pointAt, Jordan.dir_ofReal_mul hpos]
  rw [← zpow_natCast x.2 q, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    mul_mul_mul_comm, ← zpow_add, ← zpow_add, show -b * a + a * b = 0 by ring, zpow_zero,
    one_mul, show (q : ℤ) * a + p * b = 1 by linarith, zpow_one]

/-- Off the core a point is fixed by the projection and the angle. -/
theorem eq_of_toDisc_of_angle {p a b : ℤ} {q : ℕ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    (hab : a * q + b * p = 1) {y y' : closedBall (0 : ℂ) 1 × Circle} (hy : (y.1 : ℂ) ≠ 0)
    (h : toDisc p q y = toDisc p q y') (h' : angle a b y = angle a b y') : y = y' := by
  obtain ⟨θ, hθ⟩ := (tubeProj_eq_iff hpq hq).1 (congrArg Subtype.val h)
  simp only [tubeAct, Prod.ext_iff] at hθ
  have hd : dir (y'.1 : ℂ) = θ ^ p * dir (y.1 : ℂ) := by
    rw [hθ.1, ← Jordan.norm_mul_dir hy, mul_left_comm, ← Circle.coe_mul,
      Jordan.dir_ofReal_mul (norm_pos_iff.2 hy), Jordan.norm_mul_dir hy]
  have hone : angle a b y' = θ * angle a b y := by
    simp only [angle, hd, hθ.2, mul_zpow]
    rw [← zpow_natCast θ q, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm, ← zpow_add,
      show (q : ℤ) * a + p * b = 1 by linarith, zpow_one]
  rw [← h'] at hone
  have : θ = 1 := mul_eq_right.1 hone.symm
  subst this
  exact Prod.ext (Subtype.ext (by simpa using hθ.1.symm)) (by simpa using hθ.2.symm)

/-- Under a disc chart the projection is a circle bundle off the centre. -/
theorem DiscChart.exists_trivialization (D : DiscChart S) [T2Space (Quotient S.fibres)]
    {v : closedBall (0 : ℂ) 1} (hv : (v : ℂ) ≠ 0) (hi : D.disc v ∈ interior (range D.disc)) :
    ∃ e : Trivialization Circle S.fibreMk, D.disc v ∈ e.baseSet := by
  classical
  obtain ⟨b, a, hab⟩ := D.isCoprime
  replace hab : a * (D.q : ℤ) + b * D.p = 1 := by linarith
  set centre : Quotient S.fibres := D.disc ⟨0, by simp⟩
  set U := interior (range D.disc) \ {centre} with hUdef
  have hU : IsOpen U := isOpen_interior.sdiff isClosed_singleton
  let z₀ : closedBall (0 : ℂ) 1 × Circle := (⟨0, by simp⟩, 1)
  let coord : M → closedBall (0 : ℂ) 1 × Circle := Function.invFun D.torus
  let back : Quotient S.fibres → closedBall (0 : ℂ) 1 := Function.invFun D.disc
  have hcoord : ∀ y, S.fibreMk y ∈ range D.disc → D.torus (coord y) = y := fun y hy =>
    Function.invFun_eq (f := D.torus) (D.preimage_range.subset hy)
  have hback : ∀ w, back (D.disc w) = w := fun w =>
    Function.leftInverse_invFun D.isClosedEmbedding_disc.injective w
  have hmem : ∀ {c}, c ∈ U → c ∈ range D.disc ∧ ((back c : closedBall (0 : ℂ) 1) : ℂ) ≠ 0 := by
    rintro c ⟨hc, hne⟩
    obtain ⟨w, rfl⟩ := interior_subset hc
    refine ⟨⟨w, rfl⟩, fun h0 => hne ?_⟩
    rw [hback] at h0
    exact congrArg D.disc (Subtype.ext h0)
  have hsrc : ∀ y, S.fibreMk y ∈ U → toDisc D.p D.q (coord y) = back (S.fibreMk y) := fun y hy => by
    conv_rhs => rw [← hcoord y (hmem hy).1, D.fibreMk_torus, hback]
  have hne : ∀ y, S.fibreMk y ∈ U → ((coord y).1 : ℂ) ≠ 0 := fun y hy h0 => (hmem hy).2 (by
    rw [← hsrc y hy]
    exact (tubeProj_eq_zero_iff D.q_ne_zero).2 h0)
  have hproj : ∀ x : Quotient S.fibres × Circle, x.1 ∈ U →
      S.fibreMk (D.torus (pointAt D.p D.q a b (back x.1, x.2))) = x.1 := fun x hx => by
    obtain ⟨⟨w, hw⟩, hw0⟩ := hmem hx
    rw [D.fibreMk_torus, toDisc_pointAt D.q_ne_zero hab hw0, ← hw, hback]
  have hcT : ContinuousOn back (range D.disc) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact D.isClosedEmbedding_disc.isEmbedding.toHomeomorph.symm.continuous.congr fun c => by
      obtain ⟨_, w, rfl⟩ := c
      exact (D.isClosedEmbedding_disc.isEmbedding.toHomeomorph.symm_apply_apply w).trans
        (hback w).symm
  have hcc : ContinuousOn coord (range D.torus) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact D.isClosedEmbedding_torus.isEmbedding.toHomeomorph.symm.continuous.congr fun c => by
      obtain ⟨_, w, rfl⟩ := c
      exact (D.isClosedEmbedding_torus.isEmbedding.toHomeomorph.symm_apply_apply w).trans
        (Function.leftInverse_invFun D.isClosedEmbedding_torus.injective w).symm
  have hang : ContinuousOn (angle a b) {y | (y.1 : ℂ) ≠ 0} :=
    ((continuous_snd.zpow a).continuousOn).mul
      ((Jordan.continuousOn_dir.comp (continuous_subtype_val.comp continuous_fst).continuousOn
        fun y hy => hy).zpow b)
  have hpt : ContinuousOn (pointAt D.p D.q a b) {x | (x.1 : ℂ) ≠ 0} := by
    have hd : ContinuousOn (fun x : closedBall (0 : ℂ) 1 × Circle => dir (x.1 : ℂ))
        {x | (x.1 : ℂ) ≠ 0} := Jordan.continuousOn_dir.comp
      (continuous_subtype_val.comp continuous_fst).continuousOn fun y hy => hy
    refine (ContinuousOn.prodMk ?_ ((hd.zpow _).mul (continuous_snd.pow _).continuousOn))
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact ((Complex.continuous_ofReal.comp ((Real.continuous_rpow_const
      (inv_nonneg.2 (Nat.cast_nonneg _))).comp
        (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)))).continuousOn).mul
      (continuous_subtype_val.comp_continuousOn
        ((hd.zpow _).mul (continuous_snd.zpow _).continuousOn))
  refine ⟨
    { toFun := fun y => (S.fibreMk y, angle a b (coord y))
      invFun := fun x => D.torus (pointAt D.p D.q a b (back x.1, x.2))
      source := S.fibreMk ⁻¹' U
      target := U ×ˢ univ
      map_source' := fun y hy => ⟨hy, mem_univ _⟩
      map_target' := fun x hx => mem_preimage.2 ((hproj x hx.1).symm ▸ hx.1)
      left_inv' := fun y hy => ?_
      right_inv' := fun x hx => ?_
      open_source := hU.preimage S.continuous_fibreMk
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := S.continuous_fibreMk.continuousOn.prodMk
        (hang.comp (hcc.mono fun y hy => D.preimage_range.subset (hmem hy).1) fun y hy => hne y hy)
      continuousOn_invFun := D.isClosedEmbedding_torus.continuous.comp_continuousOn
        (hpt.comp ((hcT.comp continuousOn_fst fun x hx => (hmem hx.1).1).prodMk continuousOn_snd)
          fun x hx => (hmem hx.1).2)
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun y _ => rfl }, hi, fun h => hv ?_⟩
  · have hw0 := (hmem hy).2
    conv_rhs => rw [← hcoord y (hmem hy).1]
    refine congrArg D.torus (eq_of_toDisc_of_angle D.isCoprime D.q_ne_zero hab (hne y hy) ?_ ?_).symm
    · rw [toDisc_pointAt D.q_ne_zero hab hw0, hsrc y hy]
    · rw [angle_pointAt hab hw0]
  · refine Prod.ext (hproj x hx.1) ?_
    simp only [coord, Function.leftInverse_invFun D.isClosedEmbedding_torus.injective _]
    exact angle_pointAt hab (hmem hx.1).2
  · exact congrArg Subtype.val (D.isClosedEmbedding_disc.injective h)

variable (S)

/-- The points of the space of fibres without a trivialisation round them. -/
def exceptional : Set (Quotient S.fibres) :=
  {b | ∀ e : Trivialization Circle S.fibreMk, b ∉ e.baseSet}

/-- The points of the space of fibres under interior points. -/
def baseInterior : Set (Quotient S.fibres) := (S.fibreMk '' TopManifold.boundary 3 M)ᶜ

/-- The other points are covered by trivialisations. -/
theorem exists_trivializations : ∀ b : ↥(exceptional S)ᶜ,
    ∃ e : Trivialization Circle S.fibreMk, (b : Quotient S.fibres) ∈ e.baseSet := fun b => by
  have := b.2
  simp only [exceptional, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at this
  exact this

variable {S}

/-- Inside a disc chart the boundary is over the circle. -/
theorem DiscChart.mem_baseInterior_iff (D : DiscChart S) {v : closedBall (0 : ℂ) 1}
    (hi : D.disc v ∈ interior (range D.disc)) :
    D.disc v ∈ baseInterior S ↔ ‖(v : ℂ)‖ < 1 := by
  let e : range D.torus ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    D.isClosedEmbedding_torus.isEmbedding.toHomeomorph.symm
  set U : Set M := S.fibreMk ⁻¹' interior (range D.disc)
  have hUN : U ⊆ range D.torus := (preimage_mono interior_subset).trans D.preimage_range.subset
  have hiff : ∀ a, S.fibreMk (D.torus a) = D.disc v →
      (D.torus a ∈ TopManifold.boundary 3 M ↔ ‖(v : ℂ)‖ = 1) := fun a ha => by
    have haU : D.torus a ∈ U := mem_preimage.2 (ha ▸ hi)
    have := mem_boundary_iff_norm_fst (e := e) (isOpen_interior.preimage S.continuous_fibreMk)
      hUN (y := ⟨D.torus a, mem_range_self a⟩) haU
    rw [this, show e ⟨D.torus a, mem_range_self a⟩ = a from
      D.isClosedEmbedding_torus.isEmbedding.toHomeomorph.symm_apply_apply a,
      ← D.isClosedEmbedding_disc.injective ((D.fibreMk_torus a).symm.trans ha)]
    simp only [toDisc, norm_tubeProj]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) D.q_ne_zero).symm
  have hle : ‖(v : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
  constructor
  · intro h
    obtain ⟨a, ha⟩ := toDisc_surjective D.p D.q_ne_zero v
    refine hle.lt_of_ne fun h1 => h ⟨D.torus a, (hiff a ?_).2 h1, ?_⟩ <;>
      rw [D.fibreMk_torus, ha]
  · rintro h ⟨y, hy, hyv⟩
    obtain ⟨a, rfl⟩ := D.preimage_range.subset (show y ∈ S.fibreMk ⁻¹' range D.disc from ⟨v, hyv.symm⟩)
    exact h.ne ((hiff a hyv).1 hy)

variable (S)

/-- The exceptional points lie in the interior. -/
theorem exceptional_subset_baseInterior : exceptional S ⊆ baseInterior S := by
  have := S.t2Space_fibreSpace
  intro b hb
  obtain ⟨D, hD⟩ := exists_discChart S b
  obtain ⟨v, rfl⟩ := interior_subset hD
  refine (D.mem_baseInterior_iff hD).2 ?_
  by_contra h
  have hv : (v : ℂ) ≠ 0 := fun h0 => h (by simp [h0])
  obtain ⟨e, he⟩ := D.exists_trivialization hv hD
  exact hb e he

/-- A compact space has only finitely many exceptional fibres. -/
theorem finite_exceptional [CompactSpace M] : (exceptional S).Finite := by
  have := S.t2Space_fibreSpace
  have : CompactSpace (Quotient S.fibres) :=
    ⟨S.fibreMk_surjective.range_eq ▸ isCompact_range S.continuous_fibreMk⟩
  choose D hD using exists_discChart S
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b => interior (range (D b).disc))
    (fun b => isOpen_interior) fun b _ => mem_iUnion.2 ⟨b, hD b⟩
  refine (t.finite_toSet.image fun b => (D b).disc ⟨0, by simp⟩).subset fun c hc => ?_
  obtain ⟨b, hb, hcb⟩ := mem_iUnion₂.1 (ht (mem_univ c))
  obtain ⟨v, rfl⟩ := interior_subset hcb
  refine ⟨b, hb, congrArg (D b).disc (Subtype.ext ?_)⟩
  by_contra hv
  obtain ⟨e, he⟩ := (D b).exists_trivialization (v := v) (Ne.symm hv) hcb
  exact hc e he

/-- The points under interior points form an open set. -/
theorem isOpen_baseInterior : IsOpen (baseInterior S) := by
  rw [isOpen_iff_mem_nhds]
  intro b hb
  have := S.t2Space_fibreSpace
  obtain ⟨D, hD⟩ := exists_discChart S b
  obtain ⟨v, rfl⟩ := interior_subset hD
  have hv := (D.mem_baseInterior_iff hD).1 hb
  have hK : IsClosed (D.disc '' {w | ‖(w : ℂ)‖ = 1}) :=
    D.isClosedEmbedding_disc.isClosedMap _
      (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const)
  refine Filter.mem_of_superset ((isOpen_interior.sdiff hK).mem_nhds ⟨hD, ?_⟩) ?_
  · rintro ⟨w, hw, hwv⟩
    exact hv.ne (D.isClosedEmbedding_disc.injective hwv ▸ hw)
  · rintro c ⟨hc, hcK⟩
    obtain ⟨w, rfl⟩ := interior_subset hc
    exact (D.mem_baseInterior_iff hc).2
      ((mem_closedBall_zero_iff.1 w.2).lt_of_ne fun h => hcK ⟨w, h, rfl⟩)

/-- The interior of the space of fibres has charts to the plane. -/
theorem exists_plane_chart (b : baseInterior S) :
    ∃ e : OpenPartialHomeomorph (baseInterior S) ℂ, b ∈ e.source := by
  have := S.t2Space_fibreSpace
  obtain ⟨D, hD⟩ := exists_discChart S b.1
  obtain ⟨v, hv⟩ := interior_subset hD
  have hv1 : ‖(v : ℂ)‖ < 1 := (D.mem_baseInterior_iff (v := v) (hv ▸ hD)).1 (hv ▸ b.2)
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ z : closedBall (0 : ℂ) 1, dist (z : ℂ) v < δ →
      D.disc z ∈ interior (range D.disc) := by
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1
      (isOpen_interior.preimage D.isClosedEmbedding_disc.continuous) v
      (show D.disc v ∈ interior (range D.disc) from hv ▸ hD)
    exact ⟨δ, hδ, fun z hz => h hz⟩
  obtain ⟨r, hr, hrδ, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ r ≤ 1 - ‖(v : ℂ)‖ :=
    ⟨min δ (1 - ‖(v : ℂ)‖), lt_min hδ (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hin : ∀ z, ‖discMap (v : ℂ) r z‖ < 1 ∧ dist (discMap (v : ℂ) r z) (v : ℂ) < r := fun z => by
    have h := discMap_mem_ball (v : ℂ) hr z
    rw [mem_ball] at h
    refine ⟨?_, h⟩
    rw [dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' (discMap (v : ℂ) r z) (v : ℂ)]
  let h : ℂ → closedBall (0 : ℂ) 1 := fun z =>
    ⟨discMap (v : ℂ) r z, mem_closedBall_zero_iff.2 (hin z).1.le⟩
  have hh : IsOpenEmbedding h :=
    isOpenEmbedding_closedBall_of_lt (h := h) (isOpenEmbedding_discMap _ hr)
  have hint : ∀ z, D.disc (h z) ∈ interior (range D.disc) := fun z =>
    hball _ ((hin z).2.trans_le hrδ)
  let χ : ℂ → baseInterior S := fun z =>
    ⟨D.disc (h z), (D.mem_baseInterior_iff (hint z)).2 (hin z).1⟩
  have hχ : IsOpenEmbedding χ := by
    refine .of_continuous_injective_isOpenMap
      ((D.isClosedEmbedding_disc.continuous.comp hh.continuous).subtype_mk _)
      (fun z w e => hh.injective (D.isClosedEmbedding_disc.injective (congrArg Subtype.val e)))
      fun O hO => ?_
    have : χ '' O = Subtype.val ⁻¹' (D.disc '' (h '' O)) := by
      ext c
      exact ⟨fun ⟨z, hz, e⟩ => ⟨_, ⟨z, hz, rfl⟩, congrArg Subtype.val e⟩,
        fun ⟨_, ⟨z, hz, rfl⟩, e⟩ => ⟨z, hz, Subtype.ext e⟩⟩
    rw [this]
    refine IsOpen.preimage continuous_subtype_val ?_
    obtain ⟨G, hG, hGeq⟩ := D.isClosedEmbedding_disc.isInducing.isOpen_iff.1 (hh.isOpenMap O hO)
    rw [show D.disc '' (h '' O) = interior (range D.disc) ∩ G from ?_]
    · exact isOpen_interior.inter hG
    ext c
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by obtain ⟨z, -, rfl⟩ := hw; exact hint z,
        show w ∈ D.disc ⁻¹' G from hGeq ▸ hw⟩
    · rintro ⟨hc, hcG⟩
      obtain ⟨w, rfl⟩ := interior_subset hc
      exact ⟨w, hGeq ▸ (show w ∈ D.disc ⁻¹' G from hcG), rfl⟩
  refine ⟨(hχ.toOpenPartialHomeomorph χ).symm, ?_⟩
  have h0 : h 0 = v := Subtype.ext (discMap_zero _ _)
  simp only [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨0, Subtype.ext (by simpa [χ, h0] using hv)⟩

/-- At a boundary point there is a half plane chart of the space of fibres that carries its edge
onto boundary points and has no exceptional point. -/
theorem exists_halfPlane_chart {x : M} (hx : x ∈ TopManifold.boundary 3 M) :
    ∃ j : {z : ℂ // 0 ≤ z.im} → Quotient S.fibres, IsOpenEmbedding j ∧
      j ⟨0, le_rfl⟩ = S.fibreMk x ∧ Disjoint (range j) (exceptional S) ∧
      ∀ z, j z ∈ baseInterior S ↔ 0 < z.1.im := by
  classical
  obtain ⟨ψ, hψ, ⟨θ₀, hθ₀⟩, hrel, hsat, hbd⟩ := TorusFamily.exists_halfTube S hx
  let j : {z : ℂ // 0 ≤ z.im} → Quotient S.fibres := fun z => S.fibreMk (ψ (z, 1))
  have hjψ : ∀ a, S.fibreMk (ψ a) = j a.1 := fun a => S.fibreMk_eq_iff.2 ((hrel a (a.1, 1)).2 rfl)
  have hj : IsOpenEmbedding j := by
    refine .of_continuous_injective_isOpenMap
      (S.continuous_fibreMk.comp (hψ.continuous.comp (Continuous.prodMk_left 1)))
      (fun z w h => (hrel (z, 1) (w, 1)).1 (S.fibreMk_eq_iff.1 h)) fun O hO => ?_
    rw [show j '' O = S.fibreMk '' (ψ '' (O ×ˢ univ)) from ?_]
    · exact S.isOpenMap_fibreMk _ (hψ.isOpenMap _ (hO.prod isOpen_univ))
    ext c
    exact ⟨fun ⟨z, hz, e⟩ => ⟨_, ⟨(z, 1), ⟨hz, mem_univ _⟩, rfl⟩, e⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, e⟩ => ⟨a.1, ha.1, (hjψ a).symm.trans e⟩⟩
  have hpre : S.fibreMk ⁻¹' range j = range ψ := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun a => ⟨_, (hjψ a).symm⟩)
    rintro y ⟨z, hz⟩
    exact hsat (z, 1) y (S.fibreMk_eq_iff.1 hz)
  refine ⟨j, hj, (hjψ (⟨0, le_rfl⟩, θ₀)).symm.trans (congrArg S.fibreMk hθ₀), ?_, fun z => ?_⟩
  · rw [disjoint_left]
    intro c hc hce
    have : Nonempty {z : ℂ // 0 ≤ z.im} := ⟨⟨0, le_rfl⟩⟩
    let ej := hj.toOpenPartialHomeomorph j
    let eψ := hψ.toOpenPartialHomeomorph ψ
    have hback : ∀ z, ej.symm (j z) = z := fun z =>
      hj.toOpenPartialHomeomorph_left_inv
    have hcoord : ∀ a, eψ.symm (ψ a) = a := fun a =>
      hψ.toOpenPartialHomeomorph_left_inv
    have hmk : ∀ y ∈ S.fibreMk ⁻¹' range j, ψ (eψ.symm y) = y := fun y hy => by
      obtain ⟨a, rfl⟩ := hpre.subset hy
      rw [hcoord]
    have hψc : ContinuousOn eψ.symm (range ψ) :=
      eψ.continuousOn_symm.mono fun y hy => by simpa [eψ] using hy
    have hjc : ContinuousOn ej.symm (range j) :=
      ej.continuousOn_symm.mono fun y hy => by simpa [ej] using hy
    let e : Trivialization Circle S.fibreMk :=
      { toFun := fun y => (S.fibreMk y, (eψ.symm y).2)
        invFun := fun w => ψ (ej.symm w.1, w.2)
        source := S.fibreMk ⁻¹' range j
        target := range j ×ˢ univ
        map_source' := fun y hy => ⟨hy, mem_univ _⟩
        map_target' := fun w _ => hpre.superset ⟨_, rfl⟩
        left_inv' := fun y hy => by
          conv_rhs => rw [← hmk y hy]
          refine congrArg ψ (Prod.ext ?_ rfl)
          conv_lhs => rw [← hmk y hy, hjψ, hback]
        right_inv' := fun w hw => by
          obtain ⟨z, hz⟩ := hw.1
          refine Prod.ext ?_ ?_
          · rw [hjψ]
            exact (congrArg j (by rw [← hz, hback])).trans hz
          · simp only [hcoord]
        open_source := hj.isOpen_range.preimage S.continuous_fibreMk
        open_target := hj.isOpen_range.prod isOpen_univ
        continuousOn_toFun := S.continuous_fibreMk.continuousOn.prodMk
          (continuous_snd.comp_continuousOn (hψc.mono hpre.subset))
        continuousOn_invFun := hψ.continuous.comp_continuousOn
          ((hjc.comp continuousOn_fst fun (w : Quotient S.fibres × Circle)
            (hw : w ∈ range j ×ˢ univ) => hw.1).prodMk continuousOn_snd)
        baseSet := range j
        open_baseSet := hj.isOpen_range
        source_eq := rfl
        target_eq := rfl
        proj_toFun := fun y _ => rfl }
    exact hce e hc
  · constructor
    · intro h
      exact z.2.lt_of_ne fun h0 => h ⟨ψ (z, 1), (hbd _).2 h0.symm, rfl⟩
    · rintro hz ⟨y, hy, hyz⟩
      obtain ⟨a, rfl⟩ := hpre.subset (show y ∈ S.fibreMk ⁻¹' range j from ⟨z, hyz.symm⟩)
      have : a.1 = z := hj.injective ((hjψ a).symm.trans hyz)
      exact hz.ne' (this ▸ (hbd a).1 hy)

end NormalSurfaces.SeifertBase
