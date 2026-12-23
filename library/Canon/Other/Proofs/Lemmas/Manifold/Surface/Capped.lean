import Canon.Other.Proofs.Lemmas.Manifold.Surface.LiftableMaps
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Capping the boundary circles of a compact surface

A compact surface whose boundary consists of finitely many circles is capped with a cone on each
circle, inside a normed space. The capped surface is a closed surface, and when the surface is
simply connected all maps of the capped surface to the circle and to the projective plane lift.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped BoundedContinuousFunction

namespace Canon

/-- A parametrisation of the boundary of a surface by finitely many circles, and an embedding of
the surface in a normed space, from which the capped surface is built. -/
structure CircleBoundary (S : Type*) [TopologicalSpace S] (κ : Type*) where
  /-- The boundary circles. -/
  circle : κ → C(Circle, S)
  circle_injective : ∀ i, Injective (circle i)
  disjoint_circle : Pairwise fun i j => Disjoint (range (circle i)) (range (circle j))
  iUnion_circle : ⋃ i, range (circle i) = manifoldBoundary 2 S
  /-- The embedding of the surface. -/
  embed : S → ℕ →ᵇ ℝ
  isEmbedding_embed : IsEmbedding embed

variable {S : Type*} [TopologicalSpace S]

/-- Every compact surface has such a parametrisation. -/
theorem IsTopologicalManifoldWithBoundary.nonempty_circleBoundary [CompactSpace S]
    (h : IsTopologicalManifoldWithBoundary 2 S) :
    ∃ (κ : Type) (_ : Fintype κ), Nonempty (CircleBoundary S κ) := by
  have := h.t2Space
  have := h.secondCountable
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty S
  obtain ⟨hfin, hc⟩ := h.boundary_circles
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents (manifoldBoundary 2 S))
  have : ∀ i : Fin n, ∃ x, ConnectedComponents.mk x = e.symm i :=
    fun i => ConnectedComponents.surjective_coe _
  choose x hx using this
  let g : ∀ i, Circle ≃ₜ connectedComponent (x i) := fun i => (hc (x i)).2.some.symm
  refine ⟨Fin n, inferInstance, ⟨⟨fun i => ⟨fun z => (g i z).1.1,
    continuous_subtype_val.comp (continuous_subtype_val.comp (g i).continuous)⟩,
    fun i a b hab => (g i).injective (Subtype.ext (Subtype.ext hab)),
    fun i j hij => disjoint_left.2 ?_, ?_, f, hf⟩⟩⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hab : (g j b).1 = (g i a).1 := Subtype.ext hb
    refine hij (e.symm.injective ?_)
    rw [← hx i, ← hx j, ConnectedComponents.coe_eq_coe, connectedComponent_eq (g i a).2,
      connectedComponent_eq (g j b).2, hab]
  · ext y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hy
      exact (g i a).1.2
    · set c : ConnectedComponents (manifoldBoundary 2 S) :=
        ConnectedComponents.mk ⟨y, hy⟩ with hc'
      have hmem : (⟨y, hy⟩ : manifoldBoundary 2 S) ∈ connectedComponent (x (e c)) :=
        ConnectedComponents.coe_eq_coe'.1 (by rw [hx, e.symm_apply_apply])
      exact mem_iUnion.2 ⟨e c, (g _).symm ⟨_, hmem⟩,
        congrArg (fun q => q.1.1) ((g _).apply_symm_apply ⟨_, hmem⟩)⟩

/-- The direction of a complex number, `1` for zero. -/
def circleDir (d : ℂ) : Circle :=
  if h : d = 0 then 1 else
    ⟨(‖d‖ : ℂ)⁻¹ * d, by simp [Submonoid.unitSphere, h]⟩

/-- The direction of a non-zero number. -/
lemma circleDir_coe {d : ℂ} (h : d ≠ 0) : (circleDir d : ℂ) = (‖d‖ : ℂ)⁻¹ * d := by
  simp [circleDir, h]

/-- A number is its norm times its direction. -/
lemma norm_mul_circleDir (d : ℂ) : (‖d‖ : ℂ) * circleDir d = d := by
  rcases eq_or_ne d 0 with rfl | h
  · simp
  · rw [circleDir_coe h, mul_inv_cancel_left₀ (by simpa using h)]

/-- A positive multiple of a unit number has that direction. -/
lemma circleDir_mul {r : ℝ} (hr : 0 < r) (z : Circle) : circleDir ((r : ℂ) * z) = z := by
  refine Subtype.ext ?_
  rw [circleDir_coe (by simp [hr.ne'])]
  simp [abs_of_pos hr, Circle.norm_coe, hr.ne']

/-- The direction is continuous away from zero. -/
lemma continuousAt_circleDir {d : ℂ} (h : d ≠ 0) : ContinuousAt circleDir d := by
  refine continuousAt_subtype_val_comp_iff.1 ?_
  have hc : ContinuousAt (fun e : ℂ => (‖e‖ : ℂ)⁻¹ * e) d :=
    ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.inv₀ (by simpa using h)).mul
      continuousAt_id
  exact hc.congr (eventuallyEq_of_mem (isOpen_ne.mem_nhds h) fun e he => (circleDir_coe he).symm)
where
  continuousAt_subtype_val_comp_iff {f : ℂ → Circle} {d : ℂ} :
      ContinuousAt (fun e => (f e : ℂ)) d ↔ ContinuousAt f d :=
    (IsEmbedding.subtypeVal (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).continuousAt_iff.symm

namespace CircleBoundary

variable {κ : Type*} (B : CircleBoundary S κ)

/-- A point of the surface in the ambient space. -/
def surfacePoint (x : S) : (ℕ →ᵇ ℝ) × (κ → ℝ) := (B.embed x, 0)

open Classical in
/-- The cap on the `i`-th circle, parametrised by the disc. -/
def capPoint (i : κ) (d : ℂ) : (ℕ →ᵇ ℝ) × (κ → ℝ) :=
  (‖d‖ • B.embed (B.circle i (circleDir d)), Pi.single i (1 - ‖d‖))

/-- Distinct points of the surface stay distinct. -/
lemma injective_surfacePoint : Injective B.surfacePoint :=
  fun _ _ h => B.isEmbedding_embed.injective (congrArg Prod.fst h)

/-- The surface sits continuously in the ambient space. -/
lemma continuous_surfacePoint : Continuous B.surfacePoint :=
  B.isEmbedding_embed.continuous.prodMk continuous_const

/-- The rim of a cap is the boundary circle. -/
lemma capPoint_of_norm_eq_one {i : κ} {d : ℂ} (h : ‖d‖ = 1) :
    B.capPoint i d = B.surfacePoint (B.circle i (circleDir d)) := by
  simp [capPoint, surfacePoint, h]

/-- A cap meets the surface only along its rim. -/
lemma capPoint_eq_surfacePoint {i : κ} {d : ℂ} {x : S} (h : B.capPoint i d = B.surfacePoint x) :
    ‖d‖ = 1 ∧ x = B.circle i (circleDir d) := by
  classical
  have h1 : ‖d‖ = 1 := by
    have := congrFun (congrArg Prod.snd h) i
    simp [capPoint, surfacePoint] at this
    linarith
  exact ⟨h1, (B.injective_surfacePoint ((B.capPoint_of_norm_eq_one h1).symm.trans h)).symm⟩

/-- An inner point of a cap lies on that cap alone, once. -/
lemma capPoint_inj {i j : κ} {d e : ℂ} (hd : ‖d‖ < 1) (h : B.capPoint i d = B.capPoint j e) :
    i = j ∧ d = e := by
  classical
  have h2 := congrFun (congrArg Prod.snd h) i
  obtain rfl : i = j := by
    by_contra hij
    simp [capPoint, Pi.single_eq_of_ne hij] at h2
    linarith
  simp [capPoint] at h2
  refine ⟨rfl, ?_⟩
  rcases eq_or_ne d 0 with rfl | h0
  · exact (norm_eq_zero.1 (h2.symm.trans norm_zero)).symm
  · have h1 := congrArg Prod.fst h
    simp only [capPoint, h2] at h1
    have := B.circle_injective i (B.isEmbedding_embed.injective
      ((smul_right_injective _ (by rw [← h2]; simpa using h0)) h1))
    rw [← norm_mul_circleDir d, ← norm_mul_circleDir e, this, h2]

/-- Each cap is an embedded closed disc. -/
lemma injOn_capPoint (i : κ) : InjOn (B.capPoint i) (closedBall 0 1) := by
  intro d hd e he h
  simp at hd he
  rcases hd.lt_or_eq with hd | hd
  · exact (B.capPoint_inj hd h).2
  rcases he.lt_or_eq with he | he
  · exact ((B.capPoint_inj he h.symm).2).symm
  obtain ⟨-, h1⟩ := B.capPoint_eq_surfacePoint (h.trans (B.capPoint_of_norm_eq_one he))
  rw [← norm_mul_circleDir d, ← norm_mul_circleDir e, B.circle_injective i h1, hd, he]

variable [Fintype κ] [CompactSpace S]

omit [Fintype κ] in
/-- The caps are continuous, also at their tips. -/
lemma continuous_capPoint (i : κ) : Continuous (B.capPoint i) := by
  classical
  refine Continuous.prodMk (continuous_iff_continuousAt.2 fun d => ?_)
    ((continuous_single i).comp (by fun_prop))
  rcases eq_or_ne d 0 with rfl | h
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (isCompact_range B.isEmbedding_embed.continuous).isBounded
    have hb : ∀ d : ℂ, ‖‖d‖ • B.embed (B.circle i (circleDir d))‖ ≤ ‖d‖ * C := fun d => by
      rw [norm_smul, norm_norm]
      exact mul_le_mul_of_nonneg_left (hC _ (mem_range_self _)) (norm_nonneg _)
    simp only [ContinuousAt, norm_zero, zero_smul]
    refine squeeze_zero_norm hb ?_
    simpa using (continuous_norm.tendsto (0 : ℂ)).mul_const C
  · exact continuous_norm.continuousAt.smul
      ((B.isEmbedding_embed.continuous.comp (B.circle i).continuous).continuousAt.comp
        (continuousAt_circleDir h))

/-- The capped surface. -/
def cappedSet : Set ((ℕ →ᵇ ℝ) × (κ → ℝ)) :=
  range B.surfacePoint ∪ ⋃ i, B.capPoint i '' closedBall 0 1

/-- The capped surface is compact. -/
lemma isCompact_cappedSet : IsCompact B.cappedSet :=
  (isCompact_range B.continuous_surfacePoint).union (isCompact_iUnion fun i =>
    (isCompact_closedBall 0 1).image (B.continuous_capPoint i))

/-- The inclusion of the surface in the capped surface. -/
def inclusion : C(S, B.cappedSet) :=
  ⟨fun x => ⟨B.surfacePoint x, Or.inl ⟨x, rfl⟩⟩, B.continuous_surfacePoint.subtype_mk _⟩

/-- The cap on the `i`-th circle in the capped surface. -/
def cap (i : κ) : C(closedBall (0 : ℂ) 1, B.cappedSet) :=
  ⟨fun d => ⟨B.capPoint i d, Or.inr (mem_iUnion.2 ⟨i, d, d.2, rfl⟩)⟩,
    ((B.continuous_capPoint i).comp continuous_subtype_val).subtype_mk _⟩

omit [Fintype κ] in
/-- The surface is embedded in the capped surface. -/
lemma isEmbedding_inclusion : IsEmbedding B.inclusion :=
  (B.inclusion.continuous.isClosedEmbedding fun _ _ h =>
    B.injective_surfacePoint (congrArg Subtype.val h)).isEmbedding

omit [Fintype κ] in
/-- Each cap is embedded in the capped surface. -/
lemma isEmbedding_cap (i : κ) : IsEmbedding (B.cap i) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1
    (isCompact_closedBall 0 1)
  exact ((B.cap i).continuous.isClosedEmbedding fun d e h =>
    Subtype.ext (B.injOn_capPoint i d.2 e.2 (congrArg Subtype.val h))).isEmbedding

omit [Fintype κ] in
/-- In the capped surface the rim of a cap is the boundary circle. -/
lemma cap_of_norm_eq_one {i : κ} {d : closedBall (0 : ℂ) 1} (h : ‖(d : ℂ)‖ = 1) :
    B.cap i d = B.inclusion (B.circle i (circleDir d)) :=
  Subtype.ext (B.capPoint_of_norm_eq_one h)

omit [Fintype κ] in
/-- Every point is on the surface or on a cap. -/
lemma exists_inclusion_or_cap (p : B.cappedSet) :
    (∃ x, B.inclusion x = p) ∨ ∃ i d, B.cap i d = p := by
  rcases p.2 with ⟨x, hx⟩ | hp
  · exact Or.inl ⟨x, Subtype.ext hx⟩
  · obtain ⟨i, d, hd, hp⟩ := mem_iUnion.1 hp
    exact Or.inr ⟨i, ⟨d, hd⟩, Subtype.ext hp⟩

/-- Removing closed pieces of the surface and of the caps leaves an open set. -/
lemma isOpen_compl_pieces {A : Set S} (hA : IsClosed A) {D : κ → Set (closedBall (0 : ℂ) 1)}
    (hD : ∀ i, IsClosed (D i)) :
    IsOpen (B.inclusion '' A ∪ ⋃ i, B.cap i '' D i)ᶜ := by
  have : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1
    (isCompact_closedBall 0 1)
  exact ((hA.isCompact.image B.inclusion.continuous).union (isCompact_iUnion fun i =>
    (hD i).isCompact.image (B.cap i).continuous)).isClosed.isOpen_compl

omit B in
/-- An open piece of the plane embedded openly lies in the interior. -/
lemma mem_interior_of_plane {P : Type*} [TopologicalSpace P]
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) {g : U → P} (hg : IsEmbedding g)
    (hopen : IsOpen (range g)) (w : U) : g w ∈ manifoldInterior 2 P := by
  have : Nonempty U := ⟨w⟩
  let e := (IsOpenEmbedding.mk hg hopen).toOpenPartialHomeomorph g
  exact ⟨e.symm.trans (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val),
    by simp [e]⟩

variable (h : IsTopologicalManifoldWithBoundary 2 S)

omit [Fintype κ] in
/-- The inner points of a cap are the domain of a chart onto a connected set. -/
theorem exists_cap_chart (i : κ) :
    ∃ e : OpenPartialHomeomorph B.cappedSet (EuclideanSpace ℝ (Fin 2)),
      e.source = {p | 0 < p.1.2 i} ∧ IsPreconnected e.target := by
  classical
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  let g : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → B.cappedSet := fun w =>
    B.cap i ⟨e.symm w, by simpa using (mem_ball_zero_iff.1 w.2).le⟩
  have hg : IsEmbedding g := (B.isEmbedding_cap i).comp
    ((e.symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _)
  have hr : range g = {p | 0 < p.1.2 i} := by
    ext p
    constructor
    · rintro ⟨w, rfl⟩
      have := mem_ball_zero_iff.1 w.2
      simp [g, cap, capPoint]
      linarith
    · intro hp
      rcases B.exists_inclusion_or_cap p with ⟨x, rfl⟩ | ⟨j, q, rfl⟩
      · simp [inclusion, surfacePoint] at hp
      · have hp' : 0 < (B.capPoint j q).2 i := hp
        obtain rfl : i = j := by
          by_contra hij
          simp [capPoint, Pi.single_eq_of_ne hij] at hp'
        simp [capPoint] at hp'
        exact ⟨⟨e q, by simpa using hp'⟩, congrArg (B.cap i) (Subtype.ext (by simp))⟩
  have : Nonempty (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  refine ⟨((IsOpenEmbedding.mk hg (hr ▸ isOpen_lt continuous_const ((continuous_apply i).comp
    (continuous_snd.comp continuous_subtype_val)))).toOpenPartialHomeomorph g).symm.trans
      (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val), ?_, ?_⟩
  · simp [hr]
  · convert (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
    ext x
    simp

omit [Fintype κ] in
/-- Inner points of caps are interior. -/
lemma cap_mem_interior (i : κ) {d : closedBall (0 : ℂ) 1} (hd : ‖(d : ℂ)‖ < 1) :
    B.cap i d ∈ manifoldInterior 2 B.cappedSet := by
  classical
  obtain ⟨e, he, -⟩ := B.exists_cap_chart i
  exact ⟨e, he ▸ (by simpa [cap, capPoint] using hd : 0 < (B.cap i d).1.2 i)⟩

/-- Interior points of the surface stay interior. -/
lemma inclusion_mem_interior {x : S} (hx : x ∈ manifoldInterior 2 S) :
    B.inclusion x ∈ manifoldInterior 2 B.cappedSet := by
  obtain ⟨c, hc⟩ := hx
  have hg : IsEmbedding fun y : c.source => B.inclusion y :=
    B.isEmbedding_inclusion.comp IsEmbedding.subtypeVal
  have hr : range (fun y : c.source => B.inclusion y) =
      (B.inclusion '' c.sourceᶜ ∪ ⋃ i, B.cap i '' univ)ᶜ := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩ (⟨z, hz, hzy⟩ | hp)
      · exact hz (B.isEmbedding_inclusion.injective hzy ▸ y.2)
      · obtain ⟨i, d, -, hd⟩ := mem_iUnion.1 hp
        obtain ⟨-, hy⟩ := B.capPoint_eq_surfacePoint (congrArg Subtype.val hd)
        have hb : (y : S) ∈ manifoldBoundary 2 S :=
          B.iUnion_circle.subset (mem_iUnion_of_mem i ⟨_, hy.symm⟩)
        exact hb ⟨c, y.2⟩
    · intro hp
      simp only [mem_compl_iff, mem_union, not_or] at hp
      rcases B.exists_inclusion_or_cap p with ⟨z, rfl⟩ | ⟨i, d, rfl⟩
      · exact ⟨⟨z, by_contra fun hz => hp.1 ⟨z, hz, rfl⟩⟩, rfl⟩
      · exact (hp.2 (mem_iUnion.2 ⟨i, d, mem_univ _, rfl⟩)).elim
  let o : IsOpenEmbedding fun y : c.source => B.inclusion y :=
    ⟨hg, hr ▸ B.isOpen_compl_pieces c.open_source.isClosed_compl fun _ => isClosed_univ⟩
  have : Nonempty c.source := ⟨⟨x, hc⟩⟩
  exact ⟨(o.toOpenPartialHomeomorph _).symm.trans
    ((c.open_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans c),
    by simpa [o] using ⟨x, hc, rfl⟩⟩

include h in
/-- A seam has charts with the surface on the right of the axis and the cap on the left. -/
theorem exists_seam_chart (i : κ) (z₀ : Circle) :
    ∃ e : OpenPartialHomeomorph B.cappedSet (EuclideanSpace ℝ (Fin 2)),
      B.inclusion (B.circle i z₀) ∈ e.source ∧ e (B.inclusion (B.circle i z₀)) 0 = 0 ∧
      ∀ p ∈ e.source, (p ∈ B.inclusion '' manifoldInterior 2 S ↔ 0 < e p 0) ∧
        (0 < p.1.2 i ↔ e p 0 < 0) ∧ ∀ j ≠ i, p.1.2 j = 0 := by
  classical
  have := h.t2Space
  set x := B.circle i z₀ with hx
  obtain ⟨e, hxe, hx0⟩ :=
    h.mem_manifoldBoundary_iff.1
    (B.iUnion_circle.subset (mem_iUnion_of_mem i ⟨z₀, rfl⟩) : x ∈ manifoldBoundary 2 S)
  set t₀ := (e x).val 1
  -- the half-plane point and the boundary point over `v`
  let q : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2 := fun v =>
    ⟨!₂[max (v 0) 0, v 1], by simp⟩
  have hq : Continuous q := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun j => by
      fin_cases j <;> simp <;> fun_prop)) _
  let q₀ : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2 := fun v => boundaryLine (v 1)
  have hq₀ : Continuous q₀ := boundaryLine.continuous.comp (PiLp.continuous_apply 2 _ 1)
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, t₀]
  have hext : ∀ {a b : EuclideanHalfSpace 2}, a.val 0 = b.val 0 → a.val 1 = b.val 1 → a = b :=
    fun h0 h1 => Subtype.ext (PiLp.ext fun j => by fin_cases j; exacts [h0, h1])
  have hqv : q v₀ = e x := hext (by simp [q, v₀, hx0]) (by simp [q, v₀, t₀])
  have hq₀v : q₀ v₀ = e x :=
    hext (by simp [q₀, v₀, boundaryLine, hx0]) (by simp [q₀, v₀, boundaryLine, t₀])
  have hO : {y : S | y ∉ ⋃ j ∈ {j | j ≠ i}, range (B.circle j)} ∈ 𝓝 x := by
    refine (isOpen_compl_iff.2 ((Set.toFinite {j | j ≠ i}).isClosed_biUnion fun j _ =>
      (isCompact_range (B.circle j).continuous).isClosed)).mem_nhds ?_
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun j hj hxj => disjoint_left.1 (B.disjoint_circle hj) hxj ⟨z₀, rfl⟩
  have hev : ∀ᶠ v in 𝓝 v₀, q v ∈ e.target ∧ q₀ v ∈ e.target ∧
      e.symm (q₀ v) ∉ ⋃ j ∈ {j | j ≠ i}, range (B.circle j) := by
    have h1 : ∀ᶠ v in 𝓝 v₀, q v ∈ e.target :=
      hq.continuousAt.preimage_mem_nhds (hqv ▸ e.open_target.mem_nhds (e.map_source hxe))
    have h2 : ∀ᶠ v in 𝓝 v₀, q₀ v ∈ e.target :=
      hq₀.continuousAt.preimage_mem_nhds (hq₀v ▸ e.open_target.mem_nhds (e.map_source hxe))
    have h3 : ∀ᶠ v in 𝓝 v₀, e.symm (q₀ v) ∈ {y : S | y ∉ ⋃ j ∈ {j | j ≠ i},
      range (B.circle j)} := by
      refine (ContinuousAt.comp (g := e.symm) ?_ hq₀.continuousAt).preimage_mem_nhds
        (by simpa [hq₀v, e.left_inv hxe] using hO)
      rw [hq₀v]
      exact e.continuousAt_symm (e.map_source hxe)
    filter_upwards [h1, h2, h3] with v a b c using ⟨a, b, c⟩
  obtain ⟨δ, hδ, hδev⟩ := Metric.mem_nhds_iff.1 hev
  let r := min (δ / 2) (1 / 2)
  have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
  have hr : r < δ := (min_le_left _ _).trans_lt (by linarith)
  let K := closedBall v₀ r
  have hK : K ⊆ {v | q v ∈ e.target ∧ q₀ v ∈ e.target ∧
      e.symm (q₀ v) ∉ ⋃ j ∈ {j | j ≠ i}, range (B.circle j)} :=
    (closedBall_subset_ball hr).trans hδev
  have hv0 : ∀ v ∈ K, -(1 / 2) ≤ v 0 := fun v hv => by
    have h1 : |(v - v₀) 0| ≤ ‖v - v₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 0
    have h2 : ‖v - v₀‖ ≤ r := by simpa [K, dist_eq_norm] using hv
    have := abs_le.1 (h1.trans (h2.trans (min_le_right _ _)))
    simpa [v₀] using this.1
  let c := ((B.circle i).continuous.isClosedEmbedding
    (B.circle_injective i)).isEmbedding.toHomeomorph
  have hbd : ∀ v : K, e.symm (q₀ v) ∈ range (B.circle i) := fun v => by
    have hb : e.symm (q₀ v) ∈ manifoldBoundary 2 S := by
      rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e (e.map_target (hK v.2).2.1),
        e.right_inv (hK v.2).2.1, mem_manifoldBoundary_halfSpace_iff]
      simp [q₀, boundaryLine]
    rw [← B.iUnion_circle] at hb
    obtain ⟨j, hj⟩ := mem_iUnion.1 hb
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd (mem_biUnion (show j ∈ {j | j ≠ i} from hji) hj) (hK v.2).2.2
  let z : K → Circle := fun v => c.symm ⟨_, hbd v⟩
  have hz : ∀ v : K, B.circle i (z v) = e.symm (q₀ v) := fun v =>
    congrArg Subtype.val (c.apply_symm_apply ⟨_, hbd v⟩)
  have hzc : Continuous z := c.symm.continuous.comp
    ((e.continuousOn_symm.comp_continuous (hq₀.comp continuous_subtype_val)
      fun v => (hK v.2).2.1).subtype_mk _)
  let d : K → closedBall (0 : ℂ) 1 := fun v =>
    ⟨((1 + min ((v : EuclideanSpace ℝ (Fin 2)) 0) 0 : ℝ) : ℂ) * z v,
    by
      have h1 := hv0 v.1 v.2
      have h2 : -(1 / 2) ≤ min ((v : EuclideanSpace ℝ (Fin 2)) 0) 0 := le_min h1 (by norm_num)
      have h3 := min_le_right ((v : EuclideanSpace ℝ (Fin 2)) 0) 0
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith⟩
  have hd : Continuous d :=
    Continuous.subtype_mk ((Complex.continuous_ofReal.comp (by fun_prop)).mul
    (continuous_subtype_val.comp hzc)) _
  let F : K → B.cappedSet := fun v =>
    if 0 ≤ (v : EuclideanSpace ℝ (Fin 2)) 0 then B.inclusion (e.symm (q v)) else B.cap i (d v)
  have hdn : ∀ v : K, ‖(d v : ℂ)‖ = 1 + min ((v : EuclideanSpace ℝ (Fin 2)) 0) 0 := fun v => by
    have h2 : -(1 / 2) ≤ min ((v : EuclideanSpace ℝ (Fin 2)) 0) 0 :=
      le_min (hv0 v.1 v.2) (by norm_num)
    show ‖((1 + min ((v : EuclideanSpace ℝ (Fin 2)) 0) 0 : ℝ) : ℂ) * z v‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have hdd : ∀ v : K, circleDir (d v) = z v := fun v => circleDir_mul (by
    have := hv0 v.1 v.2
    have h2 : -(1 / 2) ≤ min ((v : EuclideanSpace ℝ (Fin 2)) 0) 0 := le_min this (by norm_num)
    linarith) (z v)
  have hq_eq : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 = 0 → q v = q₀ v := fun v hv =>
    hext (by simp [q, q₀, boundaryLine, hv]) (by simp [q, q₀, boundaryLine])
  have hF : Continuous F := Continuous.if_le
    (B.inclusion.continuous.comp (e.continuousOn_symm.comp_continuous
      (hq.comp continuous_subtype_val) fun v => (hK v.2).1))
    ((B.cap i).continuous.comp hd) continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) fun v hv => by
      have hv' : (v : EuclideanSpace ℝ (Fin 2)) 0 = 0 := hv.symm
      show B.inclusion (e.symm (q v)) = B.cap i (d v)
      rw [B.cap_of_norm_eq_one (by rw [hdn, hv']; simp),
        hdd, hz, hq_eq _ hv']
  have hqinj : ∀ v w : K, 0 ≤ (v : EuclideanSpace ℝ (Fin 2)) 0 →
      0 ≤ (w : EuclideanSpace ℝ (Fin 2)) 0 → q v = q w → v = w := fun v w hv hw hvw => by
    refine Subtype.ext (PiLp.ext fun j => ?_)
    fin_cases j
    · simpa [q, max_eq_left hv, max_eq_left hw] using congrArg (fun a => a.val 0) hvw
    · simpa [q] using congrArg (fun a => a.val 1) hvw
  have hlt : ∀ v : K, ¬ 0 ≤ (v : EuclideanSpace ℝ (Fin 2)) 0 → ‖(d v : ℂ)‖ < 1 := fun v hv => by
    rw [hdn, min_eq_left (le_of_not_ge hv)]
    linarith
  have hinj : Injective F := by
    intro v w hvw
    simp only [F] at hvw
    split_ifs at hvw with hv hw hw
    · exact hqinj v w hv hw (e.symm.injOn (hK v.2).1 (hK w.2).1
        (B.isEmbedding_inclusion.injective hvw))
    · exact absurd (B.capPoint_eq_surfacePoint (congrArg Subtype.val hvw).symm).1 (hlt w hw).ne
    · exact absurd (B.capPoint_eq_surfacePoint (congrArg Subtype.val hvw)).1 (hlt v hv).ne
    · obtain ⟨-, hde⟩ := B.capPoint_inj (hlt v hv) (congrArg Subtype.val hvw)
      have hzz : z v = z w := by rw [← hdd, ← hdd, hde]
      have h1 : (v : EuclideanSpace ℝ (Fin 2)) 0 = (w : EuclideanSpace ℝ (Fin 2)) 0 := by
        have := congrArg (fun a : ℂ => ‖a‖) hde
        simp only [hdn, min_eq_left (le_of_not_ge hv), min_eq_left (le_of_not_ge hw)] at this
        linarith
      have h2 : q₀ v = q₀ w := e.symm.injOn (hK v.2).2.1 (hK w.2).2.1 (by rw [← hz, ← hz, hzz])
      refine Subtype.ext (PiLp.ext fun j => ?_)
      fin_cases j
      · exact h1
      · simpa [q₀, boundaryLine] using congrArg (fun a => a.val 1) h2
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hFemb : IsEmbedding F := (hF.isClosedEmbedding hinj).isEmbedding
  -- the image of the middle of the square is a neighbourhood
  let W := ball v₀ r
  let T : Set S := e.source ∩ e ⁻¹' (Subtype.val ⁻¹' W)
  have hT : IsOpen T := e.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)
  let m : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2) := fun a =>
    !₂[‖(a : ℂ)‖ - 1, (e (B.circle i (circleDir a))).val 1]
  let D : Set (closedBall (0 : ℂ) 1) :=
    {a | (a : ℂ) ≠ 0 ∧ B.circle i (circleDir a) ∈ e.source ∧ m a ∈ W}
  have hD : IsOpen D := by
    have hne : IsOpen {a : closedBall (0 : ℂ) 1 | (a : ℂ) ≠ 0} :=
      isOpen_ne.preimage continuous_subtype_val
    have hdir : ContinuousOn (fun a : closedBall (0 : ℂ) 1 => B.circle i (circleDir a))
        {a | (a : ℂ) ≠ 0} := fun a ha =>
      ((B.circle i).continuous.continuousAt.comp ((continuousAt_circleDir ha).comp
        continuous_subtype_val.continuousAt)).continuousWithinAt
    have h12 := hdir.isOpen_inter_preimage hne e.open_source
    have hm : ContinuousOn m ({a : closedBall (0 : ℂ) 1 | (a : ℂ) ≠ 0} ∩
        (fun a : closedBall (0 : ℂ) 1 => B.circle i (circleDir a)) ⁻¹' e.source) := by
      refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp_continuousOn (continuousOn_pi.2 ?_)
      intro j
      fin_cases j
      · exact (by fun_prop : Continuous fun a : closedBall (0 : ℂ) 1 =>
          ‖(a : ℂ)‖ - 1).continuousOn
      · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).comp_continuousOn
          (e.continuousOn.comp (hdir.mono inter_subset_left) fun a ha => ha.2)
    convert hm.isOpen_inter_preimage h12 (isOpen_ball (x := v₀) (ε := r)) using 1
    ext a
    simp [D, W, and_assoc]
  let A : Set B.cappedSet :=
    (B.inclusion '' Tᶜ ∪ ⋃ j, B.cap j '' (if j = i then Dᶜ else univ))ᶜ
  have hA : IsOpen A := B.isOpen_compl_pieces hT.isClosed_compl fun j => by
    split_ifs
    exacts [hD.isClosed_compl, isClosed_univ]
  have hAsub : A ⊆ F '' (Subtype.val ⁻¹' W) := by
    intro p hp
    simp only [A, mem_compl_iff, mem_union, not_or] at hp
    rcases B.exists_inclusion_or_cap p with ⟨y, rfl⟩ | ⟨j, a, rfl⟩
    · have hy : y ∈ T := by_contra fun hy => hp.1 ⟨y, hy, rfl⟩
      refine ⟨⟨(e y).val, ball_subset_closedBall hy.2⟩, hy.2, ?_⟩
      have : q (e y).val = e y := hext (by simp [q, max_eq_left (e y).2]) (by simp [q])
      simp only [F, if_pos (e y).2]
      rw [this, e.left_inv hy.1]
    · obtain rfl : j = i := by_contra fun hj => hp.2 (mem_iUnion.2 ⟨j, a, by simp [hj], rfl⟩)
      have ha : a ∈ D := by_contra fun ha => hp.2 (mem_iUnion.2 ⟨j, a, by simp [ha], rfl⟩)
      obtain ⟨ha0, has, haW⟩ := ha
      let v : K := ⟨m a, ball_subset_closedBall haW⟩
      have hva : (v : EuclideanSpace ℝ (Fin 2)) 0 = ‖(a : ℂ)‖ - 1 := by simp [v, m]
      have ha1 : ‖(a : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 a.2
      have hzv : z v = circleDir a := B.circle_injective j (by
        rw [hz]
        have : q₀ v = e (B.circle j (circleDir a)) := by
          refine hext ?_ (by simp [q₀, boundaryLine, v, m])
          rw [show (q₀ v).val 0 = 0 by simp [q₀, boundaryLine]]
          exact (mem_manifoldBoundary_halfSpace_iff.1
            ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e has).1
              (B.iUnion_circle.subset (mem_iUnion_of_mem j ⟨_, rfl⟩)))).symm
        rw [this, e.left_inv has])
      have hdv : d v = a := Subtype.ext (by
        show ((1 + min ((v : EuclideanSpace ℝ (Fin 2)) 0) 0 : ℝ) : ℂ) * z v = a
        rw [hzv, hva, min_eq_left (by linarith), add_sub_cancel, norm_mul_circleDir])
      refine ⟨v, haW, ?_⟩
      rcases ha1.lt_or_eq with h1 | h1
      · simp only [F, if_neg (show ¬ 0 ≤ (v : EuclideanSpace ℝ (Fin 2)) 0 by linarith), hdv]
      · simp only [F, if_pos (show 0 ≤ (v : EuclideanSpace ℝ (Fin 2)) 0 by linarith)]
        rw [B.cap_of_norm_eq_one h1, hq_eq _ (by linarith), ← hz, hzv]
  have hxA : B.inclusion x ∈ A := by
    simp only [A, mem_compl_iff, mem_union, not_or]
    refine ⟨fun ⟨y, hy, hyx⟩ => hy ?_, fun hp => ?_⟩
    · rw [B.isEmbedding_inclusion.injective hyx]
      refine ⟨hxe, ?_⟩
      have : (e x).val = v₀ := PiLp.ext fun j => by fin_cases j <;> simp [v₀, t₀, hx0]
      simpa [this, W] using hr0
    · obtain ⟨j, a, ha, hax⟩ := mem_iUnion.1 hp
      obtain ⟨ha1, hax⟩ := B.capPoint_eq_surfacePoint (congrArg Subtype.val hax)
      obtain rfl : j = i := by_contra fun hj =>
        disjoint_left.1 (B.disjoint_circle hj) ⟨circleDir a, hax.symm⟩ ⟨z₀, rfl⟩
      rw [if_pos rfl] at ha
      refine ha ⟨fun h0 => by simp [h0] at ha1, hax ▸ hxe, ?_⟩
      have : m a = v₀ := PiLp.ext fun k => by
        fin_cases k <;> simp [m, v₀, t₀, ha1, ← hax]
      simpa [this, W] using hr0
  obtain ⟨w₀, -, hw⟩ := hAsub hxA
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    Subtype.val '' ((Subtype.val ⁻¹' W : Set K) ∩ F ⁻¹' A)
  have hU : IsOpen U := by
    obtain ⟨O, hOo, hOe⟩ := isOpen_induced_iff.1 (hA.preimage hF)
    have : U = W ∩ O := by
      ext v
      constructor
      · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
        exact ⟨hw1, (hOe ▸ hw2 : w ∈ Subtype.val ⁻¹' O)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨v, ball_subset_closedBall h1⟩, ⟨h1, hOe ▸ h2⟩, rfl⟩
    exact this ▸ isOpen_ball.inter hOo
  have hUK : U ⊆ K := by rintro _ ⟨w, -, rfl⟩; exact w.2
  let g : U → B.cappedSet := fun v => F ⟨v, hUK v.2⟩
  have hg : IsEmbedding g :=
    hFemb.comp (IsEmbedding.subtypeVal.codRestrict K fun v : U => hUK v.2)
  have hgr : range g = A := by
    ext p
    constructor
    · rintro ⟨⟨_, w, ⟨-, hw⟩, rfl⟩, rfl⟩
      exact hw
    · intro hp
      obtain ⟨w, hwW, hwp⟩ := hAsub hp
      refine ⟨⟨w.1, w, ⟨hwW, ?_⟩, rfl⟩, hwp⟩
      simpa [hwp] using hp
  obtain ⟨w₁, hw₁⟩ := hgr.symm.subset hxA
  have : Nonempty U := ⟨w₁⟩
  let G := (IsOpenEmbedding.mk hg (hgr ▸ hA)).toOpenPartialHomeomorph g
  let c' := G.symm.trans (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)
  have hc : ∀ w : U, c' (g w) = (w : EuclideanSpace ℝ (Fin 2)) := fun w => by
    simp [c', G, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hint : ∀ y ∈ e.source, y ∈ manifoldInterior 2 S ↔ 0 < (e y).val 0 := fun y hy => by
    refine (OpenPartialHomeomorph.mem_manifoldInterior_iff e hy).trans ⟨fun hi => ?_,
      mem_manifoldInterior_of_pos⟩
    exact lt_of_le_of_ne (e y).2 fun h0 => (mem_manifoldBoundary_halfSpace_iff.2 h0.symm) hi
  have key : ∀ w : U, (g w ∈ B.inclusion '' manifoldInterior 2 S ↔
      0 < (w : EuclideanSpace ℝ (Fin 2)) 0) ∧
      (0 < (g w).1.2 i ↔ (w : EuclideanSpace ℝ (Fin 2)) 0 < 0) ∧ ∀ j ≠ i, (g w).1.2 j = 0 := by
    intro w
    let v : K := ⟨w, hUK w.2⟩
    have hgv : g w = F v := rfl
    rcases le_or_gt 0 ((w : EuclideanSpace ℝ (Fin 2)) 0) with h0 | h0
    · have hFv : F v = B.inclusion (e.symm (q v)) := if_pos h0
      have hqv : (q (v : EuclideanSpace ℝ (Fin 2))).val 0 = (w : EuclideanSpace ℝ (Fin 2)) 0 := by
        simp [q, v, max_eq_left h0]
      rw [hgv, hFv, B.isEmbedding_inclusion.injective.mem_set_image,
        hint _ (e.map_target (hK v.2).1), e.right_inv (hK v.2).1, hqv]
      simp [inclusion, surfacePoint, h0]
    · have hn : ¬ 0 ≤ (v : EuclideanSpace ℝ (Fin 2)) 0 := h0.not_ge
      have hFv : F v = B.cap i (d v) := if_neg hn
      rw [hgv, hFv]
      refine ⟨⟨fun ⟨y, _, hy⟩ => absurd (B.capPoint_eq_surfacePoint
        (congrArg Subtype.val hy).symm).1 (hlt v hn).ne, fun hp => absurd hp h0.not_gt⟩, ?_, ?_⟩
      · simpa [cap, capPoint, h0] using hlt v hn
      · intro j hj
        simp [cap, capPoint, Pi.single_eq_of_ne hj]
  refine ⟨c', ?_, ?_, fun p hp => ?_⟩
  · simp [c', G, hgr, hxA]
  · rw [← hw₁, hc]
    obtain ⟨k1, k2, -⟩ := key w₁
    rw [hw₁] at k1 k2
    refine le_antisymm (not_lt.1 fun h0 => ?_) (not_lt.1 fun h0 => ?_)
    · obtain ⟨y, hy, hyx⟩ := k1.2 h0
      exact (B.iUnion_circle.subset (mem_iUnion_of_mem i ⟨z₀, rfl⟩) : x ∈ manifoldBoundary 2 S)
        (B.isEmbedding_inclusion.injective hyx ▸ hy)
    · simpa [inclusion, surfacePoint] using k2.2 h0
  · have hpr : p ∈ range g := by simpa [c', G] using hp
    obtain ⟨w, rfl⟩ := hpr
    rw [hc]
    exact key w

include h in
/-- The seams are interior: half a disc on each side. -/
lemma circle_mem_interior (i : κ) (z₀ : Circle) :
    B.inclusion (B.circle i z₀) ∈ manifoldInterior 2 B.cappedSet := by
  obtain ⟨e, he, -⟩ := B.exists_seam_chart h i z₀
  exact ⟨e, he⟩

include h in
/-- The capped surface is a surface without boundary. -/
theorem manifoldInterior_cappedSet : manifoldInterior 2 B.cappedSet = univ := by
  refine eq_univ_of_forall fun p => ?_
  have key : ∀ x, B.inclusion x ∈ manifoldInterior 2 B.cappedSet := fun x => by
    by_cases hx : x ∈ manifoldInterior 2 S
    · exact B.inclusion_mem_interior hx
    · have hx' : x ∈ ⋃ i, range (B.circle i) := B.iUnion_circle ▸ hx
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx'
      exact B.circle_mem_interior h i z
  rcases B.exists_inclusion_or_cap p with ⟨x, rfl⟩ | ⟨i, d, rfl⟩
  · exact key x
  · have hd : ‖(d : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2
    rcases hd.lt_or_eq with hd | hd
    · exact B.cap_mem_interior i hd
    · exact B.cap_of_norm_eq_one hd ▸ key _

omit [Fintype κ] in
/-- The capped surface of a connected surface is connected. -/
theorem connectedSpace_cappedSet [ConnectedSpace S] : ConnectedSpace B.cappedSet := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  have key : ∀ p, p ∈ connectedComponent (B.inclusion x₀) := by
    have hS : range B.inclusion ⊆ connectedComponent (B.inclusion x₀) :=
      (isPreconnected_range B.inclusion.continuous).subset_connectedComponent ⟨x₀, rfl⟩
    intro p
    rcases B.exists_inclusion_or_cap p with ⟨x, rfl⟩ | ⟨i, d, rfl⟩
    · exact hS ⟨x, rfl⟩
    · let one : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
      have h1 : B.cap i one ∈ connectedComponent (B.inclusion x₀) := by
        rw [B.cap_of_norm_eq_one (by simp [one])]
        exact hS ⟨_, rfl⟩
      rw [connectedComponent_eq h1]
      exact (isPreconnected_range (B.cap i).continuous).subset_connectedComponent ⟨one, rfl⟩
        ⟨d, rfl⟩
  exact connectedSpace_iff_connectedComponent.2 ⟨B.inclusion x₀, eq_univ_of_forall key⟩

include h in
/-- A map of the capped surface of a simply connected surface lifts through any covering. -/
theorem exists_lift_cappedSet [SimplyConnectedSpace S] {E C : Type*} [TopologicalSpace E]
    [TopologicalSpace C] {p : E → C} (hp : IsCoveringMap p) (hsurj : Surjective p)
    (g : C(B.cappedSet, C)) : ∃ G : C(B.cappedSet, E), ∀ y, p (G y) = g y := by
  have := h.t2Space
  have : LocallyPathConnectedSpace S := by
    choose e he using h.exists_chart
    let : ChartedSpace (EuclideanHalfSpace 2) S :=
      { atlas := range e
        chartAt := e
        mem_chart_source := he
        chart_mem_atlas := fun x => mem_range_self x }
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨e₀, he₀⟩ := hsurj (g (B.inclusion x₀))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := hp.existsUnique_continuousMap_lifts (g.comp B.inclusion) x₀ e₀ he₀
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let rim : Circle → closedBall (0 : ℂ) 1 := fun z => ⟨z, by simp [Circle.norm_coe]⟩
  have hrim : Continuous rim := continuous_subtype_val.subtype_mk _
  have hrd : ∀ i z, B.cap i (rim z) = B.inclusion (B.circle i z) := fun i z => by
    rw [B.cap_of_norm_eq_one (by simp [rim, Circle.norm_coe])]
    congr 2
    conv_lhs => rw [show ((rim z : ℂ)) = ((1 : ℝ) : ℂ) * z by simp [rim]]
    exact circleDir_mul one_pos z
  have hc : ∀ i, ∃ M : C(closedBall (0 : ℂ) 1, E), (∀ d, p (M d) = g (B.cap i d)) ∧
      ∀ z, M (rim z) = L (B.circle i z) := fun i => by
    obtain ⟨M, ⟨hM1, hM⟩, -⟩ := hp.existsUnique_continuousMap_lifts (g.comp (B.cap i)) (rim 1)
      (L (B.circle i 1)) ((congrFun hL _).trans (congrArg g (hrd i 1).symm))
    refine ⟨M, congrFun hM, congrFun (hp.eq_of_comp_eq (M.continuous.comp hrim)
      (L.continuous.comp (B.circle i).continuous) (funext fun z => ?_) 1 hM1)⟩
    exact (congrFun hM _).trans ((congrArg g (hrd i z)).trans (congrFun hL _).symm)
  choose M hMl hMr using hc
  let Ψ : C(S ⊕ (Σ _ : κ, closedBall (0 : ℂ) 1), B.cappedSet) :=
    ⟨Sum.elim B.inclusion fun a => B.cap a.1 a.2,
      B.inclusion.continuous.sumElim (continuous_sigma fun i => (B.cap i).continuous)⟩
  let Λ : C(S ⊕ (Σ _ : κ, closedBall (0 : ℂ) 1), E) :=
    ⟨Sum.elim L fun a => M a.1 a.2,
      L.continuous.sumElim (continuous_sigma fun i => (M i).continuous)⟩
  have hΨ : Surjective Ψ := fun y => by
    rcases B.exists_inclusion_or_cap y with ⟨x, hx⟩ | ⟨i, d, hd⟩
    exacts [⟨Sum.inl x, hx⟩, ⟨Sum.inr ⟨i, d⟩, hd⟩]
  have hcap : ∀ i d x, B.cap i d = B.inclusion x → M i d = L x := fun i d x hdx => by
    obtain ⟨h1, rfl⟩ := B.capPoint_eq_surfacePoint (congrArg Subtype.val hdx)
    conv_lhs => rw [show d = rim (circleDir d) from Subtype.ext (by
      simpa [rim, h1] using (norm_mul_circleDir d.1).symm)]
    exact hMr i _
  have hΛ : FactorsThrough Λ Ψ := by
    rintro (x | ⟨i, d⟩) (y | ⟨j, e⟩) hxy
    · exact congrArg L (B.isEmbedding_inclusion.injective hxy)
    · exact (hcap j e x hxy.symm).symm
    · exact hcap i d y hxy
    · have hd : ‖(d : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2
      rcases hd.lt_or_eq with hd | hd
      · obtain ⟨rfl, hde⟩ := B.capPoint_inj hd (congrArg Subtype.val hxy)
        rw [Subtype.ext hde]
      · have h1 := B.cap_of_norm_eq_one (i := i) hd
        exact (hcap i d _ h1).trans (hcap j e _ (hxy.symm.trans h1)).symm
  have hq : IsQuotientMap Ψ := Ψ.continuous.isClosedMap.isQuotientMap Ψ.continuous hΨ
  refine ⟨hq.lift Λ hΛ, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := hΨ y
  rw [show (hq.lift Λ hΛ) (Ψ a) = Λ a from DFunLike.congr_fun (hq.lift_comp Λ hΛ) a]
  rcases a with x | ⟨i, d⟩
  exacts [congrFun hL x, hMl i d]

include h in
/-- The capped surface of a simply connected surface has liftable maps. -/
theorem hasLiftableMaps_cappedSet [SimplyConnectedSpace S] : HasLiftableMaps B.cappedSet :=
  ⟨fun g _ => B.exists_lift_cappedSet h Circle.isCoveringMap_exp Circle.exp_surjective g,
    fun g _ => B.exists_lift_cappedSet h RealProjectivePlane.isCoveringMap_mk
      RealProjectivePlane.surjective_mk g⟩

end CircleBoundary

end Canon
