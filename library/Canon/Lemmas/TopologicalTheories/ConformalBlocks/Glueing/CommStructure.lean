/-
The complex structure of a doubly plumbed curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates

/-!
# The complex structure of a doubly plumbed curve

Let two orders of glueing at disjoint pairs of points lead to one surface, and let curves be
plumbed from one curve at each pair, with lifted coordinates at the other.  Away from the discs of
the second pair the structure of the first curve, and away from those of the first pair the
structure of the second, make one complex structure on the twice glued surface.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.PairsSeparated`: coordinates of two pairs apart.
* `FarTopology.ConformalBlocks.PointedCurve.outsideDiscs`: off the seam and the discs.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_doubleStructure`: the structure.
-/

noncomputable section

open BordismB CFT Set Filter Metric
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
  {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
  {m : ℕ}

/-- The coordinate domains at `a` and `b` are apart from those at `p` and `q`. -/
structure PairsSeparated (k : PointedCurve S m) (a b p q : S.points) : Prop where
  /-- At `a` and `p`. -/
  a_p : Disjoint (k.coordDomain (Sum.inl a)) (k.coordDomain (Sum.inl p))
  /-- At `a` and `q`. -/
  a_q : Disjoint (k.coordDomain (Sum.inl a)) (k.coordDomain (Sum.inl q))
  /-- At `b` and `p`. -/
  b_p : Disjoint (k.coordDomain (Sum.inl b)) (k.coordDomain (Sum.inl p))
  /-- At `b` and `q`. -/
  b_q : Disjoint (k.coordDomain (Sum.inl b)) (k.coordDomain (Sum.inl q))

/-- Separation is symmetric. -/
theorem PairsSeparated.symm {k : PointedCurve S m} (h : PairsSeparated k a b p q) :
    PairsSeparated k p q a b :=
  ⟨h.a_p.symm, h.b_p.symm, h.a_q.symm, h.b_q.symm⟩

/-- The preimages of a set of values under the coordinates at a pair of points. -/
def pairPreimage (k : PointedCurve S m) (p q : S.points) (B : Set ℂ) : Set S.surface.carrier :=
  k.coordPreimage (Sum.inl p) B ∪ k.coordPreimage (Sum.inl q) B

/-- The preimage of a compact set of values of a coordinate is closed. -/
theorem isClosed_coordPreimage (k : PointedCurve S m) (i : PointIndex S m) {B : Set ℂ}
    (hB : IsCompact B) (hsub : B ⊆ (k.insertion.coord i).target) :
    IsClosed (k.coordPreimage i B) := by
  have h : k.coordPreimage i B = (k.insertion.coord i).symm '' B :=
    ((k.insertion.coord i).symm_image_eq_source_inter_preimage hsub).symm
  rw [h]
  exact (hB.image_of_continuousOn
    ((k.insertion.coord i).continuousOn_symm.mono hsub)).isClosed

/-- A point in the preimages at one pair is outside those at the other. -/
theorem PairsSeparated.notMem {k : PointedCurve S m} (h : PairsSeparated k a b p q)
    {z : S.surface.carrier} {B B' : Set ℂ} (hz : z ∈ pairPreimage k a b B) :
    z ∉ pairPreimage k p q B' := by
  rintro (h' | h') <;> rcases hz with h'' | h''
  · exact h.a_p.notMem_of_mem_left h''.1 h'.1
  · exact h.b_p.notMem_of_mem_left h''.1 h'.1
  · exact h.a_q.notMem_of_mem_left h''.1 h'.1
  · exact h.b_q.notMem_of_mem_left h''.1 h'.1

/-- A lifted coordinate takes values in `B` exactly over the coordinate that takes them. -/
theorem IsLiftAt.mem_coordPreimage_iff {G : S.Glueing p q c S₁} {k : PointedCurve S m}
    {k₁ : PointedCurve S₁ m} {y : S₁.points} {x : S.points} (h : IsLiftAt G k k₁ y x)
    (hp : (p : S.surface.carrier) ∉ k.coordDomain (Sum.inl x)) {z : S₁.surface.carrier}
    {B : Set ℂ} :
    z ∈ k₁.coordPreimage (Sum.inl y) B ↔ G.collapse z ∈ k.coordPreimage (Sum.inl x) B := by
  constructor
  · rintro ⟨hz, hB⟩
    refine ⟨(h.1 ▸ hz).2, ?_⟩
    rw [mem_preimage, h.2.1 hz] at hB
    exact hB
  · rintro ⟨hz, hB⟩
    have hzd : z ∈ k₁.coordDomain (Sum.inl y) :=
      h.1 ▸ ⟨fun hs => hp ((G.mem_range_seam_iff z).1 hs ▸ hz), hz⟩
    exact ⟨hzd, by rw [mem_preimage, h.2.1 hzd]; exact hB⟩

/-- The same for the pair. -/
theorem mem_pairPreimage_iff {G : S.Glueing p q c S₁} {k : PointedCurve S m}
    {k₁ : PointedCurve S₁ m} (hl : IsLiftAt G k k₁ a₁ a) (hl' : IsLiftAt G k k₁ b₁ b)
    (hsep : PairsSeparated k a b p q) {z : S₁.surface.carrier} {B : Set ℂ} :
    z ∈ pairPreimage k₁ a₁ b₁ B ↔ G.collapse z ∈ pairPreimage k a b B :=
  or_congr (hl.mem_coordPreimage_iff (hsep.a_p.notMem_of_mem_right (k.mem_coordDomain_self p)))
    (hl'.mem_coordPreimage_iff (hsep.b_p.notMem_of_mem_right (k.mem_coordDomain_self p)))

/-- The points off the seam and off the discs of radius `δ` at the points of the glueing. -/
def outsideDiscs (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂) (k₁ : PointedCurve S₁ m) (δ : ℝ) :
    Set S₁₂.surface.carrier :=
  (range G₁₂.seam)ᶜ ∩ G₁₂.collapse ⁻¹' (pairPreimage k₁ a₁ b₁ (closedBall 0 δ))ᶜ

/-- The points outside the discs form an open set. -/
theorem isOpen_outsideDiscs (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂) (k₁ : PointedCurve S₁ m) {δ : ℝ}
    (ha : closedBall 0 δ ⊆ (k₁.insertion.coord (Sum.inl a₁)).target)
    (hb : closedBall 0 δ ⊆ (k₁.insertion.coord (Sum.inl b₁)).target) :
    IsOpen (outsideDiscs G₁₂ k₁ δ) :=
  G₁₂.contMDiffOn_collapse.continuousOn.isOpen_inter_preimage
    G₁₂.isClosed_range_seam.isOpen_compl
    ((k₁.isClosed_coordPreimage _ (isCompact_closedBall _ _) ha).union
      (k₁.isClosed_coordPreimage _ (isCompact_closedBall _ _) hb)).isOpen_compl

/-- The differential of a function read through the collapse. -/
theorem coordinateDifferential_comp (G : S.Glueing p q c S₁) {y : S₁.surface.carrier}
    (hy : y ∉ range G.seam) {F : S.surface.carrier → ℂ}
    (hF : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) F (G.collapse y)) (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential (F ∘ G.collapse) y v =
      coordinateDifferential F (G.collapse y) (mfderiv (𝓡 2) (𝓡 2) G.collapse y v) :=
  mfderiv_comp_apply y hF ((G.contMDiffAt_collapse hy).mdifferentiableAt (by simp)) v

/-- A chart of the curve is differentiable for the structure of the surface. -/
theorem mdifferentiableAt_chartAt (C : ComplexStructure S.surface) (x : S.surface.carrier)
    {y : S.surface.carrier} (hy : y ∈ (chartAt ℂ (M := C.Curve) x).source) :
    MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (M := C.Curve) x) y :=
  (ContMDiffOn.contMDiffAt (M := S.surface.carrier)
    (C.contMDiffOn_chart _ (chart_mem_atlas ℂ (M := C.Curve) x))
    ((chartAt ℂ (M := C.Curve) x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)

/-- Where the collapse is holomorphic, a chart read through it and a chart of the plumbed curve
have differentials which differ by a non-zero complex factor. -/
theorem exists_mul_eq_of_holomorphic (G : S.Glueing p q c S₁) {C₁ : ComplexStructure S₁.surface}
    {C : ComplexStructure S.surface} {z : S₁.surface.carrier} (hz : z ∉ range G.seam)
    (hhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve) (M' := C.Curve) G.collapse z)
    {x₁ : S₁.surface.carrier} (hx₁ : z ∈ (chartAt ℂ (M := C₁.Curve) x₁).source) :
    ∃ α : ℂ, α ≠ 0 ∧ ∀ v, coordinateDifferential
      ((chartAt ℂ (M := C.Curve) (G.collapse z) : S.surface.carrier → ℂ) ∘ G.collapse) z v =
        α * coordinateDifferential (X := S₁.surface.carrier)
          (chartAt ℂ (M := C₁.Curve) x₁) z v := by
  have hs : G.collapse z ∈ (chartAt ℂ (M := C.Curve) (G.collapse z)).source :=
    mem_chart_source ℂ (M := C.Curve) _
  have hd := mdifferentiableAt_chartAt C (G.collapse z) hs
  have hp : S₁.surface.orientation.PreservesAt planeOrientation
      ((chartAt ℂ (M := C.Curve) (G.collapse z) : S.surface.carrier → ℂ) ∘ G.collapse) z :=
    (C.preservesAt_chart _ (chart_mem_atlas ℂ (M := C.Curve) _) _ hs).comp
      (G.preservesAt_collapse z hz) hd ((G.contMDiffAt_collapse hz).mdifferentiableAt (by simp))
  obtain ⟨α, hα⟩ := C₁.exists_eq_mul_of_mdifferentiableAt
    (IsManifold.chart_mem_maximalAtlas (M := C₁.Curve) x₁) hx₁
    (mdifferentiableAt_chartAt C₁ x₁ hx₁)
    (f := (chartAt ℂ (M := C.Curve) (G.collapse z) : S.surface.carrier → ℂ) ∘ G.collapse)
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ (M := C.Curve) _) hs).comp
      (M := C₁.Curve) (I' := 𝓘(ℂ)) (M' := C.Curve) z hhol)
  refine ⟨α, fun h0 => ?_, hα⟩
  obtain ⟨v, hv⟩ := (bijective_coordinateDifferential_of_preservesAt hp).2 1
  exact one_ne_zero (hv.symm.trans ((hα v).trans (by rw [h0, zero_mul])))

/-- A collapse is holomorphic where the charts read through it are. -/
theorem mdifferentiableAt_collapse_of_chart (G : S.Glueing p q c S₁)
    {C₁ : ComplexStructure S₁.surface} {C : ComplexStructure S.surface} {y : S₁.surface.carrier}
    (hy : y ∉ range G.seam) {x : S.surface.carrier}
    (hx : G.collapse y ∈ (chartAt ℂ (M := C.Curve) x).source)
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve)
      ((chartAt ℂ (M := C.Curve) x : S.surface.carrier → ℂ) ∘ G.collapse) y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve) (M' := C.Curve) G.collapse y := by
  let χ := chartAt ℂ (M := C.Curve) x
  refine ((((contMDiffOn_symm_of_mem_maximalAtlas (n := ω)
    (IsManifold.chart_mem_maximalAtlas (M := C.Curve) x)).contMDiffAt
      (χ.open_target.mem_nhds (χ.map_source hx))).mdifferentiableAt (by simp)).comp
        (M := C₁.Curve) (I' := 𝓘(ℂ)) y h).congr_of_eventuallyEq ?_
  filter_upwards [(G.contMDiffAt_collapse hy).continuousAt.preimage_mem_nhds
    (χ.open_source.mem_nhds hx)] with z hz
  exact (χ.left_inv hz).symm

variable {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
  {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂} {k : PointedCurve S m} {k₁ : PointedCurve S₁ m}
  {k₂ : PointedCurve S₂ m} {δ δ' : ℝ}

/-- A point outside both pairs of discs has one image on the surface that is glued, away from
both. -/
theorem outsideDiscs_overlap (h : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    (hl : IsLiftAt G₁ k k₁ a₁ a) (hl' : IsLiftAt G₁ k k₁ b₁ b) (hm : IsLiftAt G₂ k k₂ p₂ p)
    (hm' : IsLiftAt G₂ k k₂ q₂ q) (hsep : PairsSeparated k a b p q) {y : S₁₂.surface.carrier}
    (hy : y ∈ outsideDiscs G₁₂ k₁ δ') (hy' : y ∈ outsideDiscs G₂₁ k₂ δ) :
    G₁₂.collapse y ∉ range G₁.seam ∧ G₂₁.collapse y ∉ range G₂.seam ∧
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y) ∧
      G₁.collapse (G₁₂.collapse y) ∉ pairPreimage k a b (closedBall 0 δ') ∧
      G₁.collapse (G₁₂.collapse y) ∉ pairPreimage k p q (closedBall 0 δ) := by
  have h1 : G₁₂.collapse y ∉ range G₁.seam := fun e =>
    hy'.1 ((h.collapse_mem_seam_iff hy.1).1 e)
  have h2 : G₂₁.collapse y ∉ range G₂.seam := fun e =>
    hy.1 ((h.symm.collapse_mem_seam_iff hy'.1).1 e)
  have he := h.collapse_comp y hy.1 h1
  refine ⟨h1, h2, he, fun e => hy.2 ((mem_pairPreimage_iff hl hl' hsep).2 e), fun e => ?_⟩
  rw [he] at e
  exact hy'.2 ((mem_pairPreimage_iff hm hm' hsep.symm).2 e)

/-- Every point is outside one pair of discs. -/
theorem mem_outsideDiscs_or (h : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    (hl : IsLiftAt G₁ k k₁ a₁ a) (hl' : IsLiftAt G₁ k k₁ b₁ b) (hm : IsLiftAt G₂ k k₂ p₂ p)
    (hm' : IsLiftAt G₂ k k₂ q₂ q) (hsep : PairsSeparated k a b p q) (hδ' : 0 ≤ δ')
    (y : S₁₂.surface.carrier) :
    y ∈ outsideDiscs G₁₂ k₁ δ' ∨ y ∈ outsideDiscs G₂₁ k₂ δ := by
  by_cases hy : y ∈ outsideDiscs G₁₂ k₁ δ'
  · exact Or.inl hy
  refine Or.inr ⟨fun h21 => hy ?_, fun e => ?_⟩
  · have h12 : y ∉ range G₁₂.seam := fun h12 => h.notMem_range_seam h12 h21
    refine ⟨h12, fun e => ?_⟩
    have hs := (h.collapse_mem_seam_iff h12).2 h21
    have e' := (mem_pairPreimage_iff hl hl' hsep).1 e
    rw [(G₁.mem_range_seam_iff _).1 hs] at e'
    rcases e' with e' | e'
    · exact hsep.a_p.notMem_of_mem_right (k.mem_coordDomain_self p) e'.1
    · exact hsep.b_p.notMem_of_mem_right (k.mem_coordDomain_self p) e'.1
  · have e' := (mem_pairPreimage_iff hm hm' hsep.symm).1 e
    by_cases h12 : y ∈ range G₁₂.seam
    · rw [(G₂.mem_range_seam_iff _).1 (h.collapse_mem_seam h12)] at e'
      have hzero : (a : S.surface.carrier) ∈ pairPreimage k a b (closedBall 0 δ') :=
        Or.inl ⟨k.mem_coordDomain_self a, by
          have h0 : k.coord (Sum.inl a) a = 0 := by
            rw [← k.point_inl a]; exact (k.insertion.2 (Sum.inl a)).2.2
          simp [h0, hδ']⟩
      exact hsep.notMem hzero e'
    have h1 : G₁₂.collapse y ∈ pairPreimage k₁ a₁ b₁ (closedBall 0 δ') := by
      by_contra hn
      exact hy ⟨h12, hn⟩
    have hs : G₁₂.collapse y ∉ range G₁.seam := fun hs => by
      have e1 := (mem_pairPreimage_iff hl hl' hsep).1 h1
      rw [(G₁.mem_range_seam_iff _).1 hs] at e1
      rcases e1 with e1 | e1
      · exact hsep.a_p.notMem_of_mem_right (k.mem_coordDomain_self p) e1.1
      · exact hsep.b_p.notMem_of_mem_right (k.mem_coordDomain_self p) e1.1
    have e1 := (mem_pairPreimage_iff hl hl' hsep).1 h1
    rw [h.collapse_comp y h12 hs] at e1
    exact hsep.notMem e1 e'

/-- **The complex structure of the doubly plumbed curve**: off the discs of either pair its
collapse is holomorphic. -/
theorem exists_doubleStructure (h : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    (hl : IsLiftAt G₁ k k₁ a₁ a) (hl' : IsLiftAt G₁ k k₁ b₁ b) (hm : IsLiftAt G₂ k k₂ p₂ p)
    (hm' : IsLiftAt G₂ k k₂ q₂ q) (hsep : PairsSeparated k a b p q) (hδ' : 0 ≤ δ')
    (hta : closedBall 0 δ' ⊆ (k₁.insertion.coord (Sum.inl a₁)).target)
    (htb : closedBall 0 δ' ⊆ (k₁.insertion.coord (Sum.inl b₁)).target)
    (htp : closedBall 0 δ ⊆ (k₂.insertion.coord (Sum.inl p₂)).target)
    (htq : closedBall 0 δ ⊆ (k₂.insertion.coord (Sum.inl q₂)).target)
    (hol₁ : ∀ z, G₁.collapse z ∉ pairPreimage k p q (closedBall 0 δ) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := k₁.complexStructure.Curve)
        (M' := k.complexStructure.Curve) G₁.collapse z)
    (hol₂ : ∀ z, G₂.collapse z ∉ pairPreimage k a b (closedBall 0 δ') →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := k₂.complexStructure.Curve)
        (M' := k.complexStructure.Curve) G₂.collapse z) :
    ∃ C : ComplexStructure S₁₂.surface,
      (∀ y ∈ outsideDiscs G₁₂ k₁ δ', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve)
        (M' := k₁.complexStructure.Curve) G₁₂.collapse y) ∧
      ∀ y ∈ outsideDiscs G₂₁ k₂ δ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve)
        (M' := k₂.complexStructure.Curve) G₂₁.collapse y := by
  let χ₁ := fun x => chartAt ℂ (M := k₁.complexStructure.Curve) x
  let χ₂ := fun x => chartAt ℂ (M := k₂.complexStructure.Curve) x
  let U : S₁.surface.carrier ⊕ S₂.surface.carrier → Set S₁₂.surface.carrier := Sum.elim
    (fun x => outsideDiscs G₁₂ k₁ δ' ∩ G₁₂.collapse ⁻¹' (χ₁ x).source)
    fun x => outsideDiscs G₂₁ k₂ δ ∩ G₂₁.collapse ⁻¹' (χ₂ x).source
  let f : S₁.surface.carrier ⊕ S₂.surface.carrier → S₁₂.surface.carrier → ℂ := Sum.elim
    (fun x => (χ₁ x : S₁.surface.carrier → ℂ) ∘ G₁₂.collapse)
    fun x => (χ₂ x : S₂.surface.carrier → ℂ) ∘ G₂₁.collapse
  have hcross : ∀ x₁ x₂ y, y ∈ U (Sum.inl x₁) → y ∈ U (Sum.inr x₂) →
      ∃ a : ℂ, a ≠ 0 ∧ ∀ v, coordinateDifferential (f (Sum.inr x₂)) y v =
        a * coordinateDifferential (f (Sum.inl x₁)) y v := by
    intro x₁ x₂ y ⟨hy, hs₁⟩ ⟨hy', hs₂⟩
    obtain ⟨h1, h2, he, hna, hnp⟩ := outsideDiscs_overlap h hl hl' hm hm' hsep hy hy'
    obtain ⟨α, hα0, hα⟩ := exists_mul_eq_of_holomorphic G₁ h1 (hol₁ _ hnp) hs₁
    obtain ⟨β, hβ0, hβ⟩ := exists_mul_eq_of_holomorphic G₂ h2 (hol₂ _ (he ▸ hna)) hs₂
    refine ⟨β⁻¹ * α, mul_ne_zero (inv_ne_zero hβ0) hα0, fun v => ?_⟩
    let χ := chartAt ℂ (M := k.complexStructure.Curve) (G₁.collapse (G₁₂.collapse y))
    have hd : ∀ {T : MarkedSurface} {r r' : S.points}
        {e : Module.RaySpace (TangentSpace (𝓡 2) (r : S.surface.carrier)) →
          Module.RaySpace (TangentSpace (𝓡 2) (r' : S.surface.carrier))}
        (G : S.Glueing r r' e T) {z : T.surface.carrier}, z ∉ range G.seam →
        G.collapse z = G₁.collapse (G₁₂.collapse y) →
          MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ((χ : S.surface.carrier → ℂ) ∘ G.collapse) z := by
      intro T r r' e G z hz hz'
      have hs : G.collapse z ∈ χ.source :=
        hz'.symm ▸ mem_chart_source ℂ (M := k.complexStructure.Curve) _
      exact (mdifferentiableAt_chartAt k.complexStructure _ hs).comp z
        ((G.contMDiffAt_collapse hz).mdifferentiableAt (by simp))
    have hev : ((χ : S.surface.carrier → ℂ) ∘ G₁.collapse) ∘ G₁₂.collapse =ᶠ[𝓝 y]
        ((χ : S.surface.carrier → ℂ) ∘ G₂.collapse) ∘ G₂₁.collapse := by
      filter_upwards [G₁₂.isClosed_range_seam.isOpen_compl.mem_nhds hy.1,
        (G₁₂.contMDiffAt_collapse hy.1).continuousAt.preimage_mem_nhds
          (G₁.isClosed_range_seam.isOpen_compl.mem_nhds h1)] with z hz hz'
      exact congrArg χ (h.collapse_comp z hz hz')
    have key : α * coordinateDifferential (f (Sum.inl x₁)) y v =
        β * coordinateDifferential (f (Sum.inr x₂)) y v := by
      rw [show coordinateDifferential (f (Sum.inl x₁)) y v = _ from coordinateDifferential_comp
          G₁₂ hy.1 (mdifferentiableAt_chartAt _ x₁ hs₁) v,
        show coordinateDifferential (f (Sum.inr x₂)) y v = _ from coordinateDifferential_comp
          G₂₁ hy'.1 (mdifferentiableAt_chartAt _ x₂ hs₂) v, ← hα, ← hβ, ← he,
        ← coordinateDifferential_comp G₁₂ hy.1 (hd G₁ h1 rfl),
        ← coordinateDifferential_comp G₂₁ hy'.1 (hd G₂ h2 he.symm)]
      simp only [coordinateDifferential, hev.mfderiv_eq]
    rw [mul_assoc, key, inv_mul_cancel_left₀ hβ0]
  obtain ⟨C, hC⟩ := ComplexStructure.exists_of_coordinates U f
    (fun i => by
      rcases i with x | x
      · exact (G₁₂.contMDiffOn_collapse.continuousOn.mono fun z hz => hz.1).isOpen_inter_preimage
          (isOpen_outsideDiscs G₁₂ k₁ hta htb) (χ₁ x).open_source
      · exact (G₂₁.contMDiffOn_collapse.continuousOn.mono fun z hz => hz.1).isOpen_inter_preimage
          (isOpen_outsideDiscs G₂₁ k₂ htp htq) (χ₂ x).open_source)
    (fun y => (mem_outsideDiscs_or h hl hl' hm hm' hsep hδ' y).elim
      (fun hy => ⟨Sum.inl (G₁₂.collapse y), hy,
        mem_chart_source ℂ (M := k₁.complexStructure.Curve) _⟩)
      fun hy => ⟨Sum.inr (G₂₁.collapse y), hy,
        mem_chart_source ℂ (M := k₂.complexStructure.Curve) _⟩)
    (fun i => by
      rcases i with x | x
      · exact (k₁.complexStructure.contMDiffOn_chart _ (chart_mem_atlas ℂ
          (M := k₁.complexStructure.Curve) x)).comp
            (G₁₂.contMDiffOn_collapse.mono fun z hz => hz.1.1) fun z hz => hz.2
      · exact (k₂.complexStructure.contMDiffOn_chart _ (chart_mem_atlas ℂ
          (M := k₂.complexStructure.Curve) x)).comp
            (G₂₁.contMDiffOn_collapse.mono fun z hz => hz.1.1) fun z hz => hz.2)
    (fun i y hy => by
      rcases i with x | x
      · exact (k₁.complexStructure.preservesAt_chart _ (chart_mem_atlas ℂ
          (M := k₁.complexStructure.Curve) x) _ hy.2).comp (G₁₂.preservesAt_collapse y hy.1.1)
            (mdifferentiableAt_chartAt _ x hy.2)
            ((G₁₂.contMDiffAt_collapse hy.1.1).mdifferentiableAt (by simp))
      · exact (k₂.complexStructure.preservesAt_chart _ (chart_mem_atlas ℂ
          (M := k₂.complexStructure.Curve) x) _ hy.2).comp (G₂₁.preservesAt_collapse y hy.1.1)
            (mdifferentiableAt_chartAt _ x hy.2)
            ((G₂₁.contMDiffAt_collapse hy.1.1).mdifferentiableAt (by simp)))
    (fun i j y hi hj => by
      rcases i with x | x <;> rcases j with x' | x'
      · obtain ⟨a, ha⟩ := k₁.complexStructure.exists_eq_mul_of_mdifferentiableAt
          (IsManifold.chart_mem_maximalAtlas (M := k₁.complexStructure.Curve) x) hi.2
          (mdifferentiableAt_chartAt _ x hi.2)
          (mdifferentiableAt_atlas (chart_mem_atlas ℂ (M := k₁.complexStructure.Curve) x') hj.2)
        exact ⟨a, fun v => (coordinateDifferential_comp G₁₂ hi.1.1
          (mdifferentiableAt_chartAt _ x' hj.2) v).trans ((ha _).trans (congrArg (a * ·)
            (coordinateDifferential_comp G₁₂ hi.1.1 (mdifferentiableAt_chartAt _ x hi.2) v).symm))⟩
      · obtain ⟨a, -, ha⟩ := hcross x x' y hi hj
        exact ⟨a, ha⟩
      · obtain ⟨a, ha0, ha⟩ := hcross x' x y hj hi
        exact ⟨a⁻¹, fun v => by rw [ha, inv_mul_cancel_left₀ ha0]⟩
      · obtain ⟨a, ha⟩ := k₂.complexStructure.exists_eq_mul_of_mdifferentiableAt
          (IsManifold.chart_mem_maximalAtlas (M := k₂.complexStructure.Curve) x) hi.2
          (mdifferentiableAt_chartAt _ x hi.2)
          (mdifferentiableAt_atlas (chart_mem_atlas ℂ (M := k₂.complexStructure.Curve) x') hj.2)
        exact ⟨a, fun v => (coordinateDifferential_comp G₂₁ hi.1.1
          (mdifferentiableAt_chartAt _ x' hj.2) v).trans ((ha _).trans (congrArg (a * ·)
            (coordinateDifferential_comp G₂₁ hi.1.1 (mdifferentiableAt_chartAt _ x hi.2) v).symm))⟩)
  exact ⟨C, fun y hy => mdifferentiableAt_collapse_of_chart G₁₂ hy.1
      (mem_chart_source ℂ (M := k₁.complexStructure.Curve) _)
      (hC (Sum.inl (G₁₂.collapse y)) y ⟨hy, mem_chart_source ℂ
        (M := k₁.complexStructure.Curve) _⟩),
    fun y hy => mdifferentiableAt_collapse_of_chart G₂₁ hy.1
      (mem_chart_source ℂ (M := k₂.complexStructure.Curve) _)
      (hC (Sum.inr (G₂₁.collapse y)) y ⟨hy, mem_chart_source ℂ
        (M := k₂.complexStructure.Curve) _⟩)⟩

end FarTopology.ConformalBlocks.PointedCurve

end
