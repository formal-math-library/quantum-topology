/-
Sewing near a curve from sewing near an extension.
-/
import Canon.TopologicalTheories.ConformalBlocks.Sewing
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ForgetPoints
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommRecoordinate
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Extension

/-!
# Sewing near a curve with fewer points

An extension of a curve has, with smaller domains of its coordinates, only plumbed curves which
with fewer further points are plumbed from the curve.  As sections are compatible with propagation
of vacua, sections sewn near the extension are sewn near the curve.

## Main results

* `FarTopology.ConformalBlocks.IsExtension.exists_restriction`: the smaller domains.
* `FarTopology.ConformalBlocks.IsSewnNear.of_isExtension`: sewing near the curve.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT Filter Function Set Metric

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m m' : ℕ} {j : Fin m ↪ Fin m'} {c : PointedCurve S m} {d : PointedCurve S m'}

/-- The identity from an extension to the curve is holomorphic. -/
theorem IsExtension.mdifferentiable_symm (h : IsExtension j c d) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := d.complexStructure.Curve) (M' := c.complexStructure.Curve)
      (id : S.surface.carrier → S.surface.carrier) := fun y => by
  let e : OpenPartialHomeomorph S.surface.carrier ℂ :=
    chartAt ℂ (M := c.complexStructure.Curve) y
  have hye : y ∈ e.source := mem_chart_source ℂ (M := c.complexStructure.Curve) y
  let e₀ : OpenPartialHomeomorph c.complexStructure.Curve ℂ := e
  let e₁ : OpenPartialHomeomorph d.complexStructure.Curve ℂ := e
  have he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω c.complexStructure.Curve :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (M := c.complexStructure.Curve) y
  have he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω d.complexStructure.Curve :=
    (h.mem_maximalAtlas_iff e).1 he₀
  have h₀ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₀.symm (e₁ y) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
      (e₀.open_target.mem_nhds (e₀.map_source hye))).mdifferentiableAt (by simp)
  have h₁ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₁ y :=
    ((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
      (e₁.open_source.mem_nhds hye)).mdifferentiableAt (by simp)
  refine (h₀.comp (M := d.complexStructure.Curve) y h₁).congr_of_eventuallyEq ?_
  filter_upwards [e₁.open_source.mem_nhds hye] with z hz
  exact (e.left_inv hz).symm

/-- Coordinates which agree on a set holding a disc of one of them have the same disc. -/
theorem coordPreimage_eq_of_eqOn {i : PointIndex S m} {i' : PointIndex S m'}
    {U : Set S.surface.carrier} (hU : U ⊆ c.coordDomain i) (hU' : U ⊆ d.coordDomain i')
    (heq : EqOn (c.coord i) (d.coord i') U) {X : Set ℂ} (hX : X ⊆ d.coord i' '' U) :
    c.coordPreimage i X = U ∩ d.coord i' ⁻¹' X ∧
      d.coordPreimage i' X = U ∩ d.coord i' ⁻¹' X := by
  refine ⟨Subset.antisymm (fun x hx => ?_) fun x hx => ⟨hU hx.1, ?_⟩,
    Subset.antisymm (fun x hx => ?_) fun x hx => ⟨hU' hx.1, hx.2⟩⟩
  · obtain ⟨y, hy, he⟩ := hX hx.2
    obtain rfl : y = x := (c.insertion.coord i).injOn (hU hy) hx.1 ((heq hy).trans he)
    exact ⟨hy, show d.coord i' y ∈ X by rw [he]; exact hx.2⟩
  · show c.coord i x ∈ X
    rw [heq hx.1]
    exact hx.2
  · obtain ⟨y, hy, he⟩ := hX hx.2
    obtain rfl : y = x := (d.insertion.coord i').injOn (hU' hy) hx.1 he
    exact ⟨hy, hx.2⟩

/-- If the coordinates at `p` and `q` of an extension are those of the curve on their domains,
a curve plumbed from the extension is, with the points of the curve alone, plumbed from it. -/
theorem IsExtension.isPlumbed {G : S.Glueing p q g S'} (hext : IsExtension j c d)
    (hdom : ∀ x : S.points, ∀ y ∈ d.coordDomain (Sum.inl x),
      y ∈ c.coordDomain (Sum.inl x) ∧ c.coord (Sum.inl x) y = d.coord (Sum.inl x) y)
    {t : ℝ} {d' : PointedCurve S' m'} (h : PointedCurve.IsPlumbed G d t d')
    {c' : PointedCurve S' m}
    (hid : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
      (M' := d'.complexStructure.Curve) (id : S'.surface.carrier → S'.surface.carrier))
    (hc' : ∀ i, c'.point i = d'.point (i.map id j) ∧
      c'.coord i =ᶠ[𝓝 (c'.point i)] d'.coord (i.map id j)) :
    PointedCurve.IsPlumbed G c t c' := by
  obtain ⟨ht, δ, ρ, w, hρ, ⟨hδ, hTp, hTq, hdisj, hoff⟩, hol, ⟨hb, hw⟩, hP, hQ, hsl, hse, hpts,
    hfur⟩ := h
  have key : ∀ x : S.points, closedBall 0 δ ⊆ (d.insertion.coord (Sum.inl x)).target →
      closedBall 0 δ ⊆ (c.insertion.coord (Sum.inl x)).target ∧
      ∀ X ⊆ closedBall (0 : ℂ) δ,
        c.coordPreimage (Sum.inl x) X = d.coordPreimage (Sum.inl x) X := fun x hx => by
    have himg : closedBall (0 : ℂ) δ ⊆ d.coord (Sum.inl x) '' d.coordDomain (Sum.inl x) :=
      fun z hz => ⟨_, (d.insertion.coord (Sum.inl x)).map_target (hx hz),
        (d.insertion.coord (Sum.inl x)).right_inv (hx hz)⟩
    refine ⟨fun z hz => ?_, fun X hX => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := himg hz
      rw [← (hdom x y hy).2]
      exact (c.insertion.coord (Sum.inl x)).map_source (hdom x y hy).1
    · obtain ⟨h1, h2⟩ := coordPreimage_eq_of_eqOn (c := c) (d := d) (i := Sum.inl x)
        (i' := Sum.inl x) (fun y hy => (hdom x y hy).1) Subset.rfl (fun y hy => (hdom x y hy).2)
        (hX.trans himg)
      exact h1.trans h2.symm
  obtain ⟨hcp, hp'⟩ := key p hTp
  obtain ⟨hcq, hq'⟩ := key q hTq
  have hb0 : ball (0 : ℂ) δ ⊆ closedBall 0 δ := ball_subset_closedBall
  have hh : closedBall (0 : ℂ) ρ ⊆ closedBall 0 δ := closedBall_subset_closedBall hρ.2.le
  have hann : ball (0 : ℂ) δ \ closedBall 0 ρ ⊆ closedBall 0 δ := sdiff_subset.trans hb0
  have hco : ∀ (x : S.points) (y : S.surface.carrier) (X : Set ℂ),
      y ∈ d.coordPreimage (Sum.inl x) X → c.coord (Sum.inl x) y = d.coord (Sum.inl x) y :=
    fun x y X hy => (hdom x y hy.1).2
  have hdiff : ∀ x : S.points, coordinateDifferential (c.coord (Sum.inl x)) x =
      coordinateDifferential (d.coord (Sum.inl x)) x := fun x => by
    have h := (hext.2 (Sum.inl x)).2
    rw [show c.point (Sum.inl x) = x from c.point_inl x] at h
    unfold coordinateDifferential
    rw [← h.mfderiv_eq]
    rfl
  refine ⟨ht, δ, ρ, w, hρ, ⟨hδ, hcp, hcq, ?_, fun i hi hi' => ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rwa [hp' _ Subset.rfl, hq' _ Subset.rfl]
  · rw [hp' _ Subset.rfl, hq' _ Subset.rfl, ← (hext.2 i).1]
    refine hoff _ ?_ ?_
    · rcases i with x | k <;> simp_all
    · rcases i with x | k <;> simp_all
  · rw [hp' _ hh, hq' _ hh]
    intro y hy
    exact (hext.mdifferentiable_symm (G.collapse y)).comp
      (M := c'.complexStructure.Curve) (I' := 𝓘(ℂ)) (M' := d.complexStructure.Curve) y
      ((hol y hy).comp (M := c'.complexStructure.Curve) (I' := 𝓘(ℂ))
        (M' := d'.complexStructure.Curve) y (hid y))
  · rw [hp' _ hb0, hq' _ hb0]
    exact hb
  · rw [hp' _ hb0, hq' _ hb0]
    intro y hy
    exact (hw y hy).comp (M := c'.complexStructure.Curve) (I' := 𝓘(ℂ))
      (M' := d'.complexStructure.Curve) y (hid y)
  · rw [hp' _ hann]
    intro y hy
    rw [hco p _ _ hy]
    exact hP y hy
  · rw [hq' _ hann]
    intro y hy
    rw [hco q _ _ hy]
    exact hQ y hy
  · intro y hy
    rw [hp' _ hb0, hq' _ hb0]
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [hco p _ _ h']
      exact (hsl y hy).1 h'
    · rw [hco q _ _ h']
      exact (hsl y hy).2 h'
  · intro v hv
    rw [hdiff]
    exact hse v hv
  · intro y x hx
    have h1 := (hc' (Sum.inl y)).2
    rw [show c'.point (Sum.inl y) = y from c'.point_inl y] at h1
    refine h1.trans ((hpts y x hx).trans ?_)
    have h2 := (hext.2 (Sum.inl x)).2
    rw [show c.point (Sum.inl x) = x from c.point_inl x, ← hx] at h2
    exact h2.comp_tendsto
      (G.contMDiffAt_collapse ((G.mem_points_iff _).1 y.2).1).continuousAt
  · intro k
    obtain ⟨h1, h2, h3⟩ := hfur (j k)
    obtain ⟨he, hev⟩ := hc' (Sum.inr k)
    obtain ⟨he', hev'⟩ := hext.2 (Sum.inr k)
    rw [he] at hev ⊢
    refine ⟨h1, h2.trans he', hev.trans (h3.trans ?_)⟩
    rw [← he', show d.point (Sum.map id j (Sum.inr k)) = d.point (Sum.inr (j k)) from rfl,
      ← h2] at hev'
    exact hev'.comp_tendsto (G.contMDiffAt_collapse h1).continuousAt

/-- **An extension with smaller domains**: what is plumbed from it is plumbed from the extension
and, with the further points of the curve alone, from the curve. -/
theorem IsExtension.exists_restriction (hext : IsExtension j c d) (G : S.Glueing p q g S')
    (hd : d.IsAdapted g) :
    ∃ d₀ : PointedCurve S m', d₀.IsAdapted g ∧ d₀.point = d.point ∧
      ∀ (t : ℝ) (d' : PointedCurve S' m'), PointedCurve.IsPlumbed G d₀ t d' →
        PointedCurve.IsPlumbed G d t d' ∧
          ∀ h, PointedCurve.IsPlumbed G c t (d'.keepPoints j h) := by
  have hev : ∀ x : S.points, ∀ᶠ y in 𝓝 (x : S.surface.carrier),
      y ∈ c.coordDomain (Sum.inl x) ∧ c.coord (Sum.inl x) y = d.coord (Sum.inl x) y := fun x => by
    have h := (hext.2 (Sum.inl x)).2
    rw [show c.point (Sum.inl x) = x from c.point_inl x] at h
    have hm : c.point (Sum.inl x) ∈ c.coordDomain (Sum.inl x) := (c.insertion.2 (Sum.inl x)).2.1
    rw [show c.point (Sum.inl x) = x from c.point_inl x] at hm
    exact Filter.Eventually.and ((c.insertion.coord (Sum.inl x)).open_source.mem_nhds hm) h.symm
  choose V hV hVo hVx using fun x => eventually_nhds_iff.1 (hev x)
  let U : PointIndex S m' → Set S.surface.carrier := Sum.elim V fun _ => univ
  have hUo : ∀ i, IsOpen (U i) := by rintro (x | k); exacts [hVo x, isOpen_univ]
  have hUm : ∀ i, d.point i ∈ U i := by
    rintro (x | k)
    exacts [(show d.point (Sum.inl x) = x from d.point_inl x) ▸ hVx x, trivial]
  obtain ⟨d₀, hC, hpt, hco, hdom, -⟩ := d.exists_recoordinate d.complexStructure
    (fun i => (d.insertion.coord i : OpenPartialHomeomorph S.surface.carrier ℂ).restrOpen (U i)
      (hUo i))
    (fun i => ⟨(d.insertion.2 i).2.1, hUm i⟩) (fun i => EventuallyEq.rfl)
    (fun i y hy => ((contMDiffOn_of_mem_maximalAtlas (d.insertion.2 i).1).contMDiffAt
      ((d.insertion.coord i).open_source.mem_nhds hy.1)).mdifferentiableAt (by simp))
  have hco' : ∀ i, d₀.coord i = d.coord i := hco
  have hdom' : ∀ (x : S.points), ∀ y ∈ d₀.coordDomain (Sum.inl x),
      y ∈ d.coordDomain (Sum.inl x) ∧ y ∈ V x := fun x y hy => by
    rwa [hdom] at hy
  have hid : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := d₀.complexStructure.Curve)
      (M' := d.complexStructure.Curve) (id : S.surface.carrier → S.surface.carrier) :=
    hC ▸ mdifferentiable_id
  have hid' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := d.complexStructure.Curve)
      (M' := d₀.complexStructure.Curve) (id : S.surface.carrier → S.surface.carrier) :=
    hC ▸ mdifferentiable_id
  have h₁ : IsExtension (Embedding.refl _) d d₀ :=
    ⟨hid', by rintro (x | k) <;> exact ⟨hpt _, by rw [hco']; rfl⟩⟩
  have h₂ : IsExtension j c d₀ :=
    ⟨hid'.comp (I' := 𝓘(ℂ)) hext.1, fun i => ⟨(hpt _).trans (hext.2 i).1, by
      rw [hco']; exact (hext.2 i).2⟩⟩
  refine ⟨d₀, fun v hv v' hv' hg => ?_, funext hpt, fun t d' hd' => ⟨?_, fun h => ?_⟩⟩
  · rw [hco', hco']
    exact hd v hv v' hv' hg
  · exact h₁.isPlumbed (fun x y hy => ⟨(hdom' x y hy).1, by rw [hco']⟩) hd' mdifferentiable_id
      (by rintro (y | k) <;> exact ⟨rfl, EventuallyEq.rfl⟩)
  · exact h₂.isPlumbed (fun x y hy => ⟨(hV x y (hdom' x y hy).2).1, by
      rw [hco']; exact (hV x y (hdom' x y hy).2).2⟩) hd' mdifferentiable_id
      fun i => ⟨rfl, EventuallyEq.rfl⟩

/-- Propagation of vacua respects tensors put in at two marked points. -/
theorem IsPropagation.apply_insertPair [DecidableEq (PointIndex S m)]
    [DecidableEq (PointIndex S m')] {l : S.points → Weight N K}
    {Φ : Module.Dual ℂ (StateSpace hN l m)} {Φ' : Module.Dual ℂ (StateSpace hN l m')}
    (h : IsPropagation hN j l Φ Φ') {x y : S.points}
    (hxy : (Sum.inl x : PointIndex S m) ≠ Sum.inl y)
    (hxy' : (Sum.inl x : PointIndex S m') ≠ Sum.inl y)
    {u : ∀ i : PointIndex S m, slModule hN (pointWeight hN l i)}
    {u' : ∀ i : PointIndex S m', slModule hN (pointWeight hN l i)}
    (hl : ∀ z, u' (Sum.inl z) = u (Sum.inl z)) (hj : ∀ k, u' (Sum.inr (j k)) = u (Sum.inr k))
    (hnew : ∀ k ∉ range j, u' (Sum.inr k) = slHighestVector hN (zeroWeight hN))
    (T : slModule hN (pointWeight (m := m) hN l (Sum.inl x)) ⊗[ℂ]
      slModule hN (pointWeight (m := m) hN l (Sum.inl y))) :
    Φ' (insertPair hxy' u' T) = Φ (insertPair hxy u T) := by
  induction T using TensorProduct.induction_on with
  | zero =>
    exact (congrArg Φ' (map_zero (insertPair hxy' u'))).trans ((map_zero Φ').trans
      ((congrArg Φ (map_zero (insertPair hxy u))).trans (map_zero Φ)).symm)
  | tmul a b =>
    refine h _ _ (fun z => ?_) (fun k => ?_) fun k hk => ?_
    · by_cases hy : z = y
      · subst hy
        rw [Function.update_self, Function.update_self]
      · have hy1 : (Sum.inl z : PointIndex S m) ≠ Sum.inl y := fun e => hy (Sum.inl_injective e)
        have hy2 : (Sum.inl z : PointIndex S m') ≠ Sum.inl y := fun e => hy (Sum.inl_injective e)
        rw [Function.update_of_ne hy2, Function.update_of_ne hy1]
        by_cases hx : z = x
        · subst hx
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun e => hx (Sum.inl_injective e)),
            Function.update_of_ne (fun e => hx (Sum.inl_injective e))]
          exact hl z
    · rw [Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl,
        Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl]
      exact hj k
    · rw [Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl]
      exact hnew k hk
  | add a b ha hb =>
    exact (congrArg Φ' (map_add (insertPair hxy' u') a b)).trans ((map_add Φ' _ _).trans
      ((congrArg₂ (· + ·) ha hb).trans ((map_add Φ _ _).symm.trans
        (congrArg Φ (map_add (insertPair hxy u) a b)).symm)))

variable {G : S.Glueing p q g S'} {γ : SewingFamily hN K}

/-- Propagation of vacua respects sewing tensors. -/
theorem IsPropagation.apply_sewingTensor {l : S'.points → LevelLabel hN K} {μ : LevelLabel hN K}
    {Φ : Module.Dual ℂ (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m)}
    {Φ' : Module.Dual ℂ (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m')}
    (h : IsPropagation hN j (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) Φ Φ')
    {u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)}
    {u' : ∀ i, slModule hN
      (pointWeight (m := m') hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)}
    (hl : ∀ z, u' (Sum.inl z) = u (Sum.inl z)) (hj : ∀ k, u' (Sum.inr (j k)) = u (Sum.inr k))
    (hnew : ∀ k ∉ range j, u' (Sum.inr k) = slHighestVector hN (zeroWeight hN)) (d : ℤ) :
    Φ' (sewingTensor G γ l μ d u') = Φ (sewingTensor G γ l μ d u) := by
  exact @IsPropagation.apply_insertPair _ _ _ S m m' j (Classical.decEq _) (Classical.decEq _) _
    _ _ h _ _ _ _ u u' hl hj hnew _

/-- **Sections sewn near an extension are sewn near the curve.** -/
theorem IsSewnNear.of_isExtension (hext : IsExtension j c d) (hd : d.IsAdapted g)
    (hp : ∀ x, ∃ k, d.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (hpl : ∀ e : PointedCurve S m', e.IsAdapted g →
      (∀ x, ∃ k, e.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ e', PointedCurve.IsPlumbed G e t e')
    (hsame : ∀ (t : ℝ) (c₁ c₂ : PointedCurve S' m), PointedCurve.IsPlumbed G c t c₁ →
      PointedCurve.IsPlumbed G c t c₂ → ∀ (l : S'.points → LevelLabel hN K)
        (Φ : sectionSpace (MarkedSurface.Labeled.mk S' l)), Φ.1 m c₁ = Φ.1 m c₂)
    {ι : Type*} {l : ι → S'.points → LevelLabel hN K}
    {Φ : ∀ i, sectionSpace (MarkedSurface.Labeled.mk S' (l i))}
    {Ψ : ∀ i μ, sectionSpace (MarkedSurface.Labeled.mk S (G.label (l i) μ))}
    (h : IsSewnNear G γ d l (fun i => (Φ i).1) fun i μ => (Ψ i μ).1) :
    IsSewnNear G γ c l (fun i => (Φ i).1) fun i μ => (Ψ i μ).1 := by
  classical
  obtain ⟨f, hf, hev⟩ := h
  obtain ⟨d₀, hd₀, hpt, hres⟩ := hext.exists_restriction G hd
  refine ⟨f, hf, ?_⟩
  filter_upwards [hev, hpl d₀ hd₀ (fun x => by simpa [hpt] using hp x)] with t ht ⟨d', hd'⟩
  obtain ⟨hdd, hkeep⟩ := hres t d' hd'
  intro i c' hc' u' u hu hk
  have hmeet : ∀ x, ∃ a : PointIndex S' m, d'.point (a.map id j) ∈
      connectedComponent (α := S'.surface.carrier) x := fun x => by
    obtain ⟨a, ha⟩ := c'.exists_point_mem x
    refine ⟨a, ?_⟩
    rcases a with y | k
    · rw [show d'.point (Sum.map id j (Sum.inl y)) = c'.point (Sum.inl y) from
        (d'.point_inl y).trans (c'.point_inl y).symm]
      exact ha
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfur⟩ := hc'
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfur'⟩ := hdd
      rw [show d'.point (Sum.map id j (Sum.inr k)) = c'.point (Sum.inr k) from
        G.bijOn_collapse.injOn (hfur' (j k)).1 (hfur k).1 ((hfur' (j k)).2.1.trans
          ((hext.2 (Sum.inr k)).1.trans (hfur k).2.1.symm))]
      exact ha
  -- the tensors for more points
  let e' : ∀ a, slModule hN
      (pointWeight (m := m') hN (labelWeight (MarkedSurface.Labeled.mk S' (l i))) a) :=
    fun a => match a with
      | Sum.inl y => u' (Sum.inl y)
      | Sum.inr k => Function.extend j (fun k => u' (Sum.inr k))
          (fun _ => slHighestVector hN (zeroWeight hN)) k
  let e : ∀ μ a, slModule hN
      (pointWeight (m := m') hN (labelWeight (MarkedSurface.Labeled.mk S (G.label (l i) μ))) a) :=
    fun μ a => match a with
      | Sum.inl x => u μ (Sum.inl x)
      | Sum.inr k => Function.extend j (fun k => u μ (Sum.inr k))
          (fun _ => slHighestVector hN (zeroWeight hN)) k
  have hk' : ∀ μ k, e μ (Sum.inr k) = e' (Sum.inr k) := fun μ k => by
    show Function.extend _ _ _ k = Function.extend _ _ _ k
    simp_rw [hk]
  have hs := ht i d' hdd e' e (fun μ y x hx => hu μ y x hx) hk'
  rw [hsame t c' _ hc' (hkeep hmeet) (l i) (Φ i)]
  have hΦ : (Φ i).1 m' d' (PiTensorProduct.tprod ℂ e') =
      (Φ i).1 m (d'.keepPoints j hmeet) (PiTensorProduct.tprod ℂ u') :=
    (Φ i).2.2.1 m m' j _ _ (d'.isExtension_keepPoints j hmeet) u' e' (fun _ => rfl)
      (fun k => j.injective.extend_apply _ _ k) fun k hk => Function.extend_apply' _ _ _ hk
  rw [← hΦ]
  refine hs.congr_fun fun a => ?_
  have hp' := IsPropagation.apply_sewingTensor (γ := γ) ((Ψ i a.1).2.2.1 m m' j c d hext)
    (u := u a.1) (u' := e a.1) (fun _ => rfl) (fun k => j.injective.extend_apply _ _ k)
    (fun k hk => Function.extend_apply' _ _ _ hk) a.2
  exact congrArg (sewingCoefficient f a.1.weight t a.2 * ·) hp'.symm

end FarTopology.ConformalBlocks

end
