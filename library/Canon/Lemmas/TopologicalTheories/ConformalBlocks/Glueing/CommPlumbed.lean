/-
A curve which is plumbed in both orders from curves plumbed at one pair each.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommAdapted
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommStructure

/-!
# The doubly plumbed curve

Let two orders of glueing at disjoint pairs lead to one surface, and let `k₁` and `k₂` be plumbed
from one curve at the two pairs with parameters `s` and `t`, with lifted coordinates at the other
pair.  There is one curve on the twice glued surface which is plumbed from `k₁` with `t` and from
`k₂` with `s`.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_doublyPlumbed`: the curve.
-/

noncomputable section

open BordismB CFT Set Filter Metric
open scoped Manifold ContDiff Topology ComplexConjugate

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
  {m : ℕ} {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
  {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂} {k : PointedCurve S m} {k₁ : PointedCurve S₁ m}
  {k₂ : PointedCurve S₂ m} {δ δ' : ℝ}

/-- A plumbing radius at a pair is one at the lifted pair. -/
theorem IsPlumbingRadius.lift (hrad : k.IsPlumbingRadius a b δ')
    (hl : IsLiftAt G₁ k k₁ a₁ a) (hl' : IsLiftAt G₁ k k₁ b₁ b) (hsep : PairsSeparated k a b p q)
    (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b)
    (hfur : ∀ j, k₁.point (Sum.inr j) ∉ range G₁.seam ∧
      G₁.collapse (k₁.point (Sum.inr j)) = k.point (Sum.inr j)) :
    k₁.IsPlumbingRadius a₁ b₁ δ' := by
  obtain ⟨hδ, hta, htb, hdisj, hoth⟩ := hrad
  have hpa := hsep.a_p.notMem_of_mem_right (k.mem_coordDomain_self p)
  have hpb := hsep.b_p.notMem_of_mem_right (k.mem_coordDomain_self p)
  refine ⟨hδ, hta.trans hl.2.2.ge, htb.trans hl'.2.2.ge, ?_, fun i hia hib => ?_⟩
  · exact Set.disjoint_left.2 fun z hz hz' => hdisj.notMem_of_mem_left
      ((hl.mem_coordPreimage_iff hpa).1 hz) ((hl'.mem_coordPreimage_iff hpb).1 hz')
  intro hmem
  have hmem' := (mem_pairPreimage_iff hl hl' hsep).1 hmem
  rcases i with y | j
  · rw [show k₁.point (Sum.inl y) = y from k₁.point_inl y] at hmem'
    let x : S.points := ⟨G₁.collapse y, ((G₁.mem_points_iff _).1 y.2).2⟩
    have hinj : ∀ z : S₁.points, G₁.collapse z = x → z = y := fun z hz => Subtype.ext
      (G₁.bijOn_collapse.injOn ((G₁.mem_points_iff _).1 z.2).1 ((G₁.mem_points_iff _).1 y.2).1 hz)
    refine hoth (Sum.inl x) (fun e => hia ?_) (fun e => hib ?_) ?_
    · exact congrArg Sum.inl
        (hinj a₁ (ha.trans (congrArg Subtype.val (Sum.inl_injective e).symm))).symm
    · exact congrArg Sum.inl
        (hinj b₁ (hb.trans (congrArg Subtype.val (Sum.inl_injective e).symm))).symm
    · rwa [show k.point (Sum.inl x) = x from k.point_inl x]
  · rw [(hfur j).2] at hmem'
    exact hoth (Sum.inr j) Sum.inr_ne_inl Sum.inr_ne_inl hmem'

/-- **Plumbed in one order**: a curve with the complex structure of the double plumbing and the
pulled-back coordinates is plumbed from the lifted curve, with the band of the other one. -/
theorem isPlumbed_of_doubleStructure (h : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    (hl : IsLiftAt G₁ k k₁ a₁ a) (hl' : IsLiftAt G₁ k k₁ b₁ b) (hm : IsLiftAt G₂ k k₂ p₂ p)
    (hm' : IsLiftAt G₂ k k₂ q₂ q) (hsep : PairsSeparated k a b p q)
    (hfur : ∀ j, k₁.point (Sum.inr j) ∉ range G₁.seam ∧
      G₁.collapse (k₁.point (Sum.inr j)) = k.point (Sum.inr j))
    {t ρ ρ' : ℝ} (ht : 0 < t) {w : S₂.surface.carrier → ℂ} (hρ' : ρ' ∈ Ioo 0 δ')
    (hrad : k.IsPlumbingRadius a b δ')
    (hband : BijOn w (G₂.collapse ⁻¹' (k.coordPreimage (Sum.inl a) (ball 0 δ') ∪
        k.coordPreimage (Sum.inl b) (ball 0 δ'))) {z | t / δ' < ‖z‖ ∧ ‖z‖ < δ'} ∧
      k₂.complexStructure.IsHolomorphicOn w (G₂.collapse ⁻¹'
        (k.coordPreimage (Sum.inl a) (ball 0 δ') ∪ k.coordPreimage (Sum.inl b) (ball 0 δ'))))
    (hP : ∀ y, G₂.collapse y ∈ k.coordPreimage (Sum.inl a) (ball 0 δ' \ closedBall 0 ρ') →
      w y = k.coord (Sum.inl a) (G₂.collapse y))
    (hQ : ∀ y, G₂.collapse y ∈ k.coordPreimage (Sum.inl b) (ball 0 δ' \ closedBall 0 ρ') →
      w y = t / k.coord (Sum.inl b) (G₂.collapse y))
    (hslit : ∀ y ∉ range G₂.seam,
      (G₂.collapse y ∈ k.coordPreimage (Sum.inl a) (ball 0 δ') →
        w y * conj (k.coord (Sum.inl a) (G₂.collapse y)) ∈ Complex.slitPlane) ∧
      (G₂.collapse y ∈ k.coordPreimage (Sum.inl b) (ball 0 δ') →
        w y * k.coord (Sum.inl b) (G₂.collapse y) ∈ Complex.slitPlane))
    (hseam : ∀ (v : TangentSpace (𝓡 2) (a : S.surface.carrier)) (hv : v ≠ 0),
      w (G₂.seam (rayOfNeZero ℝ v hv)) * conj (coordinateDifferential (k.coord (Sum.inl a)) a v) ∈
        Complex.slitPlane)
    {c' : PointedCurve S₁₂ m}
    (hC₁ : ∀ y ∈ outsideDiscs G₁₂ k₁ ρ', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (M := c'.complexStructure.Curve) (M' := k₁.complexStructure.Curve) G₁₂.collapse y)
    (hC₂ : ∀ y ∈ outsideDiscs G₂₁ k₂ ρ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (M := c'.complexStructure.Curve) (M' := k₂.complexStructure.Curve) G₂₁.collapse y)
    (hpts : ∀ (y : S₁₂.points) (x : S₁.points), G₁₂.collapse y = x →
      c'.coord (Sum.inl y) =ᶠ[𝓝 (y : S₁₂.surface.carrier)]
        k₁.coord (Sum.inl x) ∘ G₁₂.collapse)
    (hext : ∀ j, c'.point (Sum.inr j) ∉ range G₁₂.seam ∧
      G₁₂.collapse (c'.point (Sum.inr j)) = k₁.point (Sum.inr j) ∧
      c'.coord (Sum.inr j) =ᶠ[𝓝 (c'.point (Sum.inr j))]
        k₁.coord (Sum.inr j) ∘ G₁₂.collapse) :
    IsPlumbed G₁₂ k₁ t c' := by
  have hpa := hsep.a_p.notMem_of_mem_right (k.mem_coordDomain_self p)
  have hpb := hsep.b_p.notMem_of_mem_right (k.mem_coordDomain_self p)
  -- the band of the one order lies over the band of the other
  have hiff : ∀ y, G₁₂.collapse y ∈ k₁.coordPreimage (Sum.inl a₁) (ball 0 δ') ∪
      k₁.coordPreimage (Sum.inl b₁) (ball 0 δ') ↔ y ∉ range G₂₁.seam ∧
        G₂.collapse (G₂₁.collapse y) ∈ pairPreimage k a b (ball 0 δ') := by
    intro y
    rw [show k₁.coordPreimage (Sum.inl a₁) (ball 0 δ') ∪ k₁.coordPreimage (Sum.inl b₁) (ball 0 δ')
      = pairPreimage k₁ a₁ b₁ (ball 0 δ') from rfl, mem_pairPreimage_iff hl hl' hsep]
    have hzero : (a : S.surface.carrier) ∈ pairPreimage k a b (ball 0 δ') :=
      Or.inl ⟨k.mem_coordDomain_self a, by
        have h0 : k.coord (Sum.inl a) a = 0 := by
          rw [← k.point_inl a]; exact (k.insertion.2 (Sum.inl a)).2.2
        simp [h0, hrad.1]⟩
    have hnp : (p : S.surface.carrier) ∉ pairPreimage k a b (ball 0 δ') := by
      rintro (h' | h')
      · exact hpa h'.1
      · exact hpb h'.1
    by_cases h12 : y ∈ range G₁₂.seam
    · rw [(G₁₂.mem_range_seam_iff _).1 h12, h.collapse_a,
        (G₂.mem_range_seam_iff _).1 (h.collapse_mem_seam h12)]
      exact ⟨fun e => ⟨h.notMem_range_seam h12, e⟩, And.right⟩
    by_cases h1 : G₁₂.collapse y ∈ range G₁.seam
    · rw [(G₁.mem_range_seam_iff _).1 h1]
      exact ⟨fun e => absurd e hnp, fun e => absurd ((h.collapse_mem_seam_iff h12).1 h1) e.1⟩
    rw [h.collapse_comp y h12 h1]
    exact ⟨fun e => ⟨fun h21 => h1 ((h.collapse_mem_seam_iff h12).2 h21), e⟩, And.right⟩
  have h0 : k₁.coord (Sum.inl a₁) a₁ = 0 := by
    rw [← k₁.point_inl a₁]; exact (k₁.insertion.2 (Sum.inl a₁)).2.2
  have hr := hrad.lift hl hl' hsep h.collapse_a h.collapse_b hfur
  have hgood : ∀ y ∉ range G₁₂.seam, G₁₂.collapse y ∈ pairPreimage k₁ a₁ b₁ (ball 0 δ') →
      G₂₁.collapse y ∉ range G₂.seam ∧
        G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y) := by
    intro y h12 hy
    refine ⟨fun h2 => h12 ((h.symm.collapse_mem_seam_iff ((hiff y).1 hy).1).1 h2),
      h.collapse_comp y h12 ?_⟩
    rcases hy with ⟨hy, -⟩ | ⟨hy, -⟩
    · rw [hl.1] at hy; exact hy.1
    · rw [hl'.1] at hy; exact hy.1
  have hcollar : ∀ y, G₁₂.collapse y ∈ pairPreimage k₁ a₁ b₁ (ball 0 δ' \ closedBall 0 ρ') →
      y ∉ range G₁₂.seam ∧ G₂₁.collapse y ∉ range G₂.seam ∧
        G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y) := by
    intro y hy
    have h12 : y ∉ range G₁₂.seam := fun h12 => by
      rw [(G₁₂.mem_range_seam_iff _).1 h12] at hy
      rcases hy with ⟨-, hy⟩ | hy
      · rw [mem_preimage, h0] at hy
        exact hy.2 (mem_closedBall_self hρ'.1.le)
      · exact hr.2.2.2.1.notMem_of_mem_left
          ⟨k₁.mem_coordDomain_self a₁, by simp [h0, hrad.1.le]⟩
          ⟨hy.1, ball_subset_closedBall hy.2.1⟩
    exact ⟨h12, hgood y h12 (hy.imp (fun e => ⟨e.1, e.2.1⟩) fun e => ⟨e.1, e.2.1⟩)⟩
  refine ⟨ht, δ', ρ', w ∘ G₂₁.collapse, hρ', hr,
    fun y hy => hC₁ y ⟨fun h12 => hy (Or.inl ?_), hy⟩, ⟨?_, fun y hy => ?_⟩, fun y hy => ?_,
    fun y hy => ?_, fun y hy => ⟨fun hy' => ?_, fun hy' => ?_⟩, fun v hv => ?_, hpts, hext⟩
  · rw [(G₁₂.mem_range_seam_iff _).1 h12]
    exact ⟨k₁.mem_coordDomain_self a₁, by simp [h0, hρ'.1.le]⟩
  · refine hband.1.comp ⟨fun y hy => ((hiff y).1 hy).2, ?_, ?_⟩
    · intro y hy y' hy' e
      exact G₂₁.bijOn_collapse.injOn ((hiff y).1 hy).1 ((hiff y').1 hy').1 e
    · intro z hz
      have hz' : z ∈ ({(p₂ : S₂.surface.carrier), (q₂ : S₂.surface.carrier)}ᶜ : Set _) := by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        constructor <;> rintro rfl
        · rw [mem_preimage, h.collapse_p] at hz
          rcases hz with hz | hz
          · exact hpa hz.1
          · exact hpb hz.1
        · rw [mem_preimage, h.collapse_q] at hz
          rcases hz with hz | hz
          · exact hsep.a_q.notMem_of_mem_right (k.mem_coordDomain_self q) hz.1
          · exact hsep.b_q.notMem_of_mem_right (k.mem_coordDomain_self q) hz.1
      obtain ⟨y, hy, rfl⟩ := G₂₁.bijOn_collapse.surjOn hz'
      exact ⟨y, (hiff y).2 ⟨hy, hz⟩, rfl⟩
  · obtain ⟨h21, hy'⟩ := (hiff y).1 hy
    refine MDifferentiableAt.comp (M := c'.complexStructure.Curve) (I' := 𝓘(ℂ))
      (M' := k₂.complexStructure.Curve) y (hband.2 _ hy') (hC₂ y ⟨h21, fun e => ?_⟩)
    exact hsep.notMem hy' ((mem_pairPreimage_iff hm hm' hsep.symm).1 e)
  · obtain ⟨h12, h1, he⟩ := hcollar y (Or.inl hy)
    have hy' := (hl.mem_coordPreimage_iff hpa).1 hy
    rw [he] at hy'
    rw [Function.comp_apply, hP _ hy', hl.2.1 hy.1, Function.comp_apply, he]
  · obtain ⟨h12, h1, he⟩ := hcollar y (Or.inr hy)
    have hy' := (hl'.mem_coordPreimage_iff hpb).1 hy
    rw [he] at hy'
    rw [Function.comp_apply, hQ _ hy', hl'.2.1 hy.1, Function.comp_apply, he]
  · obtain ⟨h2, he⟩ := hgood y hy (Or.inl hy')
    have hz := (hl.mem_coordPreimage_iff hpa).1 hy'
    rw [he] at hz
    rw [Function.comp_apply, hl.2.1 hy'.1, Function.comp_apply, he]
    exact (hslit _ h2).1 hz
  · obtain ⟨h2, he⟩ := hgood y hy (Or.inr hy')
    have hz := (hl'.mem_coordPreimage_iff hpb).1 hy'
    rw [he] at hz
    rw [Function.comp_apply, hl'.2.1 hy'.1, Function.comp_apply, he]
    exact (hslit _ h2).2 hz
  obtain ⟨D, D', hD, -, hd⟩ := h.exists_glueingMap_eq
  have hs := (hd (rayOfNeZero ℝ v hv)).2
  rw [Module.Ray.map_apply] at hs
  have hgerm : k₁.coord (Sum.inl a₁) =ᶠ[𝓝 (a₁ : S₁.surface.carrier)]
      k.coord (Sum.inl a) ∘ G₁.collapse :=
    eventually_of_mem ((k₁.insertion.coord _).open_source.mem_nhds (k₁.mem_coordDomain_self a₁))
      hl.2.1
  rw [Function.comp_apply, hs, coordinateDifferential_collapse h.collapse_a hgerm hD]
  exact hseam (D v) _

/-- The germs of the coordinates in one order give those in the other. -/
theorem eventuallyEq_other_order (h : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    {y : S₁₂.surface.carrier} (h12 : y ∉ range G₁₂.seam) (h1 : G₁₂.collapse y ∉ range G₁.seam)
    {f : S₁₂.surface.carrier → ℂ} {f₁ : S₁.surface.carrier → ℂ} {f₂ : S₂.surface.carrier → ℂ}
    {f₀ : S.surface.carrier → ℂ} (hf : f =ᶠ[𝓝 y] f₁ ∘ G₁₂.collapse)
    (hf₁ : f₁ =ᶠ[𝓝 (G₁₂.collapse y)] f₀ ∘ G₁.collapse)
    (hf₂ : f₂ =ᶠ[𝓝 (G₂₁.collapse y)] f₀ ∘ G₂.collapse) :
    f =ᶠ[𝓝 y] f₂ ∘ G₂₁.collapse := by
  have h21 : y ∉ range G₂₁.seam := fun e => h1 ((h.collapse_mem_seam_iff h12).2 e)
  filter_upwards [hf, (G₁₂.contMDiffAt_collapse h12).continuousAt.eventually hf₁,
    (G₂₁.contMDiffAt_collapse h21).continuousAt.eventually hf₂,
    G₁₂.isClosed_range_seam.isOpen_compl.mem_nhds h12,
    (G₁₂.contMDiffAt_collapse h12).continuousAt.preimage_mem_nhds
      (G₁.isClosed_range_seam.isOpen_compl.mem_nhds h1)] with z e e1 e2 hz hz1
  simp only [Function.comp_apply] at e e1 e2 ⊢
  rw [e, e1, e2, h.collapse_comp z hz hz1]

/-- **The doubly plumbed curve**. -/
theorem exists_doublyPlumbed (h : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    (hsep : PairsSeparated k a b p q) {s t : ℝ} (h₁ : IsPlumbed G₁ k s k₁)
    (h₂ : IsPlumbed G₂ k t k₂) (hl : IsLiftAt G₁ k k₁ a₁ a) (hl' : IsLiftAt G₁ k k₁ b₁ b)
    (hm : IsLiftAt G₂ k k₂ p₂ p) (hm' : IsLiftAt G₂ k k₂ q₂ q) {t₀ : ℝ}
    {c₀ : PointedCurve S₁₂ m} (h₀ : IsPlumbed G₁₂ k₁ t₀ c₀) :
    ∃ c' : PointedCurve S₁₂ m, IsPlumbed G₁₂ k₁ t c' ∧ IsPlumbed G₂₁ k₂ s c' := by
  obtain ⟨hs, δ, ρ, w₁, hρ, hrad₁, hol₁, hb₁, hP₁, hQ₁, hsl₁, hse₁, hpts₁, hfur₁⟩ := h₁
  obtain ⟨ht, δ', ρ', w₂, hρ', hrad₂, hol₂, hb₂, hP₂, hQ₂, hsl₂, hse₂, hpts₂, hfur₂⟩ := h₂
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpts₀, hfur₀⟩ := h₀
  have hr₁ := hrad₂.lift hl hl' hsep h.collapse_a h.collapse_b
    fun j => ⟨(hfur₁ j).1, (hfur₁ j).2.1⟩
  have hr₂ := hrad₁.lift hm hm' hsep.symm h.collapse_p h.collapse_q
    fun j => ⟨(hfur₂ j).1, (hfur₂ j).2.1⟩
  have hinner : closedBall (0 : ℂ) ρ ⊆ closedBall 0 δ := closedBall_subset_closedBall hρ.2.le
  have hinner' : closedBall (0 : ℂ) ρ' ⊆ closedBall 0 δ' := closedBall_subset_closedBall hρ'.2.le
  obtain ⟨C, hC₁, hC₂⟩ := exists_doubleStructure h hl hl' hm hm' hsep hρ'.1.le
    (hinner'.trans hr₁.2.1) (hinner'.trans hr₁.2.2.1) (hinner.trans hr₂.2.1)
    (hinner.trans hr₂.2.2.1) hol₁ hol₂
  -- each point with the index of the point under it
  let idx : PointIndex S₁₂ m → PointIndex S₁ m :=
    Sum.map (fun y => ⟨G₁₂.collapse y, ((G₁₂.mem_points_iff _).1 y.2).2⟩) id
  have hoff : ∀ i, c₀.point i ∉ range G₁₂.seam ∧ G₁₂.collapse (c₀.point i) = k₁.point (idx i) ∧
      c₀.coord i =ᶠ[𝓝 (c₀.point i)] k₁.coord (idx i) ∘ G₁₂.collapse := by
    rintro (y | j)
    · rw [show c₀.point (Sum.inl y) = y from c₀.point_inl y]
      exact ⟨((G₁₂.mem_points_iff _).1 y.2).1,
        (k₁.point_inl ⟨G₁₂.collapse y, ((G₁₂.mem_points_iff _).1 y.2).2⟩).symm, hpts₀ y _ rfl⟩
    · exact hfur₀ j
  let V : PointIndex S₁₂ m → Set S₁₂.surface.carrier := fun i =>
    interior {z | c₀.coord i z = k₁.coord (idx i) (G₁₂.collapse z)} ∩
      (outsideDiscs G₁₂ k₁ ρ' ∩ G₁₂.collapse ⁻¹' k₁.coordDomain (idx i))
  have hopen : ∀ i, IsOpen (V i) := fun i => isOpen_interior.inter
    ((G₁₂.contMDiffOn_collapse.continuousOn.mono fun z hz => hz.1).isOpen_inter_preimage
      (isOpen_outsideDiscs G₁₂ k₁ (hinner'.trans hr₁.2.1) (hinner'.trans hr₁.2.2.1))
      (k₁.insertion.coord (idx i)).open_source)
  have hmem : ∀ i, c₀.point i ∈ V i := fun i => by
    obtain ⟨hs12, hpt, hev⟩ := hoff i
    refine ⟨mem_interior_iff_mem_nhds.2 hev, ⟨hs12, fun e => ?_⟩, ?_⟩
    · have hne : ∀ z : S₁.points, (z = a₁ ∨ z = b₁) → idx i ≠ Sum.inl z := by
        intro z hz e'
        rcases i with y | j
        · have hy : G₁₂.collapse y = z := congrArg Subtype.val (Sum.inl_injective e')
          obtain ⟨h1, h2⟩ := G₁₂.ne_left_and_ne_right hy
          exact hz.elim h1 h2
        · exact Sum.inr_ne_inl e'
      rw [hpt] at e
      exact hr₁.2.2.2.2 (idx i) (hne a₁ (Or.inl rfl)) (hne b₁ (Or.inr rfl))
        (e.imp (fun e => ⟨e.1, hinner' e.2⟩) fun e => ⟨e.1, hinner' e.2⟩)
    · rw [mem_preimage, hpt]
      exact (k₁.insertion.2 (idx i)).2.1
  obtain ⟨c', hcC, hpoint, hcoord, -, -⟩ := c₀.exists_recoordinate C
    (fun i => (c₀.insertion.coord i : OpenPartialHomeomorph S₁₂.surface.carrier ℂ).restrOpen (V i)
      (hopen i))
    (fun i => ⟨(c₀.insertion.2 i).2.1, hmem i⟩) (fun i => EventuallyEq.rfl)
    (fun i z hz => by
      obtain ⟨-, hzi, hzo, hzd⟩ := hz
      exact ((((contMDiffOn_of_mem_maximalAtlas (k₁.insertion.2 (idx i)).1).contMDiffAt
        ((k₁.insertion.coord (idx i)).open_source.mem_nhds hzd)).mdifferentiableAt (by simp)).comp
          (M := C.Curve) (I' := 𝓘(ℂ)) (M' := k₁.complexStructure.Curve) z
          (hC₁ z hzo)).congr_of_eventuallyEq (mem_interior_iff_mem_nhds.1 hzi))
  have hev : ∀ i, c'.coord i =ᶠ[𝓝 (c'.point i)] k₁.coord (idx i) ∘ G₁₂.collapse := fun i => by
    rw [hpoint, hcoord]
    exact (hoff i).2.2
  have hpts : ∀ (y : S₁₂.points) (x : S₁.points), G₁₂.collapse y = x →
      c'.coord (Sum.inl y) =ᶠ[𝓝 (y : S₁₂.surface.carrier)]
        k₁.coord (Sum.inl x) ∘ G₁₂.collapse := fun y x hx => by
    obtain rfl : (⟨G₁₂.collapse y, ((G₁₂.mem_points_iff _).1 y.2).2⟩ : S₁.points) = x :=
      Subtype.ext hx
    have h' := hev (Sum.inl y)
    rwa [show c'.point (Sum.inl y) = y from c'.point_inl y] at h'
  have hext : ∀ j, c'.point (Sum.inr j) ∉ range G₁₂.seam ∧
      G₁₂.collapse (c'.point (Sum.inr j)) = k₁.point (Sum.inr j) ∧
      c'.coord (Sum.inr j) =ᶠ[𝓝 (c'.point (Sum.inr j))]
        k₁.coord (Sum.inr j) ∘ G₁₂.collapse := fun j =>
    ⟨by rw [hpoint]; exact (hfur₀ j).1, by rw [hpoint]; exact (hfur₀ j).2.1, hev (Sum.inr j)⟩
  refine ⟨c', isPlumbed_of_doubleStructure h hl hl' hm hm' hsep
      (fun j => ⟨(hfur₁ j).1, (hfur₁ j).2.1⟩) ht hρ' hrad₂ hb₂ hP₂ hQ₂ hsl₂ hse₂
      (hcC ▸ hC₁) (hcC ▸ hC₂) hpts hext,
    isPlumbed_of_doubleStructure h.symm hm hm' hl hl' hsep.symm
      (fun j => ⟨(hfur₂ j).1, (hfur₂ j).2.1⟩) hs hρ hrad₁ hb₁ hP₁ hQ₁ hsl₁ hse₁
      (hcC ▸ hC₂) (hcC ▸ hC₁) (fun y x hx => ?_) fun j => ?_⟩
  · have h12 := ((G₁₂.mem_points_iff _).1 y.2).1
    let x₁ : S₁.points := ⟨G₁₂.collapse y, ((G₁₂.mem_points_iff _).1 y.2).2⟩
    have h1 : G₁₂.collapse y ∉ range G₁.seam := ((G₁.mem_points_iff _).1 x₁.2).1
    let x₀ : S.points := ⟨G₂.collapse x, ((G₂.mem_points_iff _).1 x.2).2⟩
    have he := h.collapse_comp y h12 h1
    exact eventuallyEq_other_order h h12 h1 (f₀ := k.coord (Sum.inl x₀)) (hpts y x₁ rfl)
      (hpts₁ x₁ x₀ (by rw [show (x₁ : S₁.surface.carrier) = G₁₂.collapse y from rfl, he, hx]))
      (hx ▸ hpts₂ x x₀ rfl)
  · obtain ⟨h12, hpt, hev'⟩ := hext j
    have h1 : G₁₂.collapse (c'.point (Sum.inr j)) ∉ range G₁.seam := hpt ▸ (hfur₁ j).1
    have h21 : c'.point (Sum.inr j) ∉ range G₂₁.seam := fun e =>
      h1 ((h.collapse_mem_seam_iff h12).2 e)
    have h2 : G₂₁.collapse (c'.point (Sum.inr j)) ∉ range G₂.seam := fun e =>
      h12 ((h.symm.collapse_mem_seam_iff h21).1 e)
    have he := h.collapse_comp _ h12 h1
    rw [hpt, (hfur₁ j).2.1] at he
    have hk : G₂₁.collapse (c'.point (Sum.inr j)) = k₂.point (Sum.inr j) :=
      G₂.bijOn_collapse.injOn h2 (hfur₂ j).1 (he.symm.trans (hfur₂ j).2.1.symm)
    exact ⟨h21, hk, eventuallyEq_other_order h h12 h1 (f₀ := k.coord (Sum.inr j)) hev'
      (hpt ▸ (hfur₁ j).2.2) (hk ▸ (hfur₂ j).2.2)⟩

end FarTopology.ConformalBlocks.PointedCurve

end
