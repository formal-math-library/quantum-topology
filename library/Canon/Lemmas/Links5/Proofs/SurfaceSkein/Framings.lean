/-
Ribbon diagrams over a surface whose figures belong to one picture.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Field
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Figure
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Normals
import Canon.Lemmas.FurtherNotions.CouponTurn.SurfaceTurn
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch

/-!
# Ribbon diagrams over a surface whose figures belong to one picture

A picture shows vectors in the bands of a ribbon graph over a surface, a figure shows normals of the
bands. The picture determines the normals up to turns about the ribbons by less than a half turn. So
two diagrams given by normals whose figures belong to one picture are isotopic: the first one is
isotopic to a diagram with its cores and coupons and with the normals of the second one.

## Main results

* `Links5.SurfaceSkein.exists_vectorField_near`: vectors along an immersion extend to a vector
  field.
* `Links5.SurfaceSkein.exists_normals`: the normals of one diagram along the ribbons of another one.
* `Links5.SurfaceSkein.ribbonIsotopic_of_isFigureOf`: diagrams whose figures belong to one picture
  are isotopic.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace Filter Function
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

section Extension

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]

/-- Smooth vectors along an immersion are, near a point, the values of a smooth vector field. -/
theorem exists_vectorField_near {f : P → N} {v : P → E} (hf : ContMDiff 𝓘(ℝ, P) I ∞ f)
    (hv : ContMDiff 𝓘(ℝ, P) I.tangent ∞ fun p => (⟨f p, v p⟩ : TangentBundle I N)) {p : P}
    (hd : Injective (mfderiv 𝓘(ℝ, P) I f p)) : ∃ W : N → E,
      (∀ᶠ y in 𝓝 (f p), ContMDiffAt I I.tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle I N)) y) ∧
        ∀ᶠ q in 𝓝 p, W (f q) = v q := by
  obtain ⟨g, V, hV, hg, hgf⟩ := FurtherNotions.CouponTurn.exists_leftInverse_near hf hd
  set e := trivializationAt E (TangentSpace I : N → Type _) (f p) with he
  have hb : e.baseSet ∈ 𝓝 (f p) :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (f p))
  have hgp : g (f p) = p := hgf.self_of_nhds
  have hgc : ContinuousAt (fun y => f (g y)) (f p) := by
    refine hf.continuous.continuousAt.comp (hg.continuousOn.continuousAt hV)
  have hb' : ∀ᶠ y in 𝓝 (f p), f (g y) ∈ e.baseSet := hgc.eventually_mem (by
    show e.baseSet ∈ 𝓝 (f (g (f p)))
    rwa [hgp])
  refine ⟨fun y => e.symm y (e ⟨f (g y), v (g y)⟩).2, ?_, ?_⟩
  · filter_upwards [eventually_eventually_nhds.2 hb', eventually_mem_nhds_iff.2 hV,
      e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (f p))] with y h1 h2 h3
    have h4 : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y => (e ⟨f (g y), v (g y)⟩).2) y := by
      have h5 := (hv (g y)).comp y (hg.contMDiffAt h2)
      exact ((e.contMDiffAt_iff (e.mem_source.2 h1.self_of_nhds)).1 h5).2
    have h6 := (e.contMDiffOn_symm (IB := I) (n := ∞)).contMDiffAt
      (x := (y, (e ⟨f (g y), v (g y)⟩).2)) (e.open_target.mem_nhds (e.mem_target.2 h3))
    refine (h6.comp y (contMDiffAt_id.prodMk h4)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds h3] with z hz
    exact e.mk_symm hz _
  · filter_upwards [hgf, hf.continuous.continuousAt.eventually hb] with q h1 h2
    show e.symm (f q) (e ((fun t => (⟨f t, v t⟩ : TangentBundle I N)) (g (f q)))).2 = v q
    rw [h1]
    exact e.symm_apply_apply_mk h2 (v q)

end Extension

open Canon (CouponColour)
open Canon.Skein (RibbonPicture)
open FurtherNotions.CouponTurn
open Published5 (RibbonIsotopic)
open RibbonGraphB (SurfaceBoundary SurfaceDiagram IsOrientedAtlas IsSameCoupon unitSquare
  spaceDeriv det3 outward level)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Two parameters at one point of the ribbons of a diagram differ by a period. -/
theorem exists_period (S : SurfaceDiagram U A B) {r r' : Fin S.graph.ribbons} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : S.strand r s = S.strand r' s') :
    r = r' ∧ ∃ k, s' = s + k ∧ Periodic (S.strand r) k ∧ Periodic (S.framing r) k := by
  obtain ⟨rfl, rfl | ⟨ha, h1⟩⟩ := S.strand_injective r r' s s' hs hs' h
  · exact ⟨rfl, 0, (add_zero s).symm, fun x => by rw [add_zero], fun x => by rw [add_zero]⟩
  · obtain ⟨hp, hq⟩ := S.annular_periodic r ha
    rcases eq_or_eq_neg_of_abs_eq h1 with h2 | h2
    · exact ⟨rfl, -1, by linarith, hp.neg, hq.neg⟩
    · exact ⟨rfl, 1, by linarith, hp, hq⟩

/-- What holds near all parameters at a point of the ribbons holds at all parameters at the points
near it. -/
theorem eventually_forall_strand [T2Space M] (S : SurfaceDiagram U A B) {y₀ : M × ℝ}
    {Q : Fin S.graph.ribbons → ℝ → Prop} (h : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s = y₀ →
      ∀ᶠ t in 𝓝[Icc 0 1] s, Q r t) :
    ∀ᶠ y in 𝓝 y₀, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s = y → Q r s := by
  refine eventually_all.2 fun r => (isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun y s => s ∈ Icc (0 : ℝ) 1 → S.strand r s = y → Q r s) fun s hs => ?_).mono
      fun y hy s hs => hy s hs hs
  by_cases e : S.strand r s = y₀
  · filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_nhdsWithin_iff.1 (h r s hs e))] with z hz h1 _ using hz h1
  · have h1 : ContinuousAt (fun z : (M × ℝ) × ℝ => S.strand r z.2) (y₀, s) :=
      ((S.contMDiff_strand r).continuous.comp continuous_snd).continuousAt
    filter_upwards [(h1.prodMk continuous_fst.continuousAt).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds (x := (S.strand r s, y₀)) e)] with z hz _ h2
    exact absurd h2 hz

/-- The vector `n` is a normal of a ribbon of `S'` at the point with the parameter `s` of the ribbon
`r` of `S`, and the two ribbons have the same direction there and the same colour. -/
def HasNormal (S' S : SurfaceDiagram U A B) (r : Fin S.graph.ribbons) (s : ℝ) (n : ℝ × ℝ × ℝ) :
    Prop :=
  (S.strand r s, outward (S.graph.dir r) • spaceDeriv (S.strand r) s 1, n, S.colouring.ribbon r) ∈
    S'.figure.1

section Rays

variable {S : SurfaceDiagram U A B} {p : M × ℝ} {τ τ' n n' : ℝ × ℝ × ℝ} {X X' : C}

/-- With a normal the figure of a diagram contains all vectors on the same side of the band. -/
theorem mem_figure_of_mem (h : (p, τ, n, X) ∈ S.figure.1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) : (p, a • τ, b • n + c • τ, X) ∈ S.figure.1 := by
  obtain ⟨r, s, hs, a₀, ha₀, b₀, hb₀, c₀, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  refine ⟨r, s, hs, a * a₀, mul_pos ha ha₀, b * b₀, mul_pos hb hb₀,
    b * c₀ + c * (a₀ * outward (S.graph.dir r)), ?_⟩
  simp only [smul_add, smul_smul, add_smul, mul_assoc, add_assoc]

/-- Two normals in the figure of a diagram at one point lie on the same side of the band. -/
theorem exists_of_mem_figure (h : (p, τ, n, X) ∈ S.figure.1) (h' : (p, τ', n', X') ∈ S.figure.1) :
    ∃ b > (0 : ℝ), ∃ c : ℝ, n' = b • n + c • τ := by
  obtain ⟨r, s, hs, a₀, ha₀, b₀, hb₀, c₀, h⟩ := h
  obtain ⟨r', s', hs', a₁, ha₁, b₁, hb₁, c₁, h'⟩ := h'
  simp only [Prod.mk.injEq] at h h'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨hp, -, rfl, -⟩ := h'
  obtain ⟨rfl, k, rfl, hk, hk'⟩ := exists_period S hs hs' hp
  have hv := RibbonGraphB.spaceDeriv_periodic
    ((S.contMDiff_strand r).mdifferentiable (by simp)) hk s 1
  have ho : outward (S.graph.dir r) * outward (S.graph.dir r) = 1 := by
    cases S.graph.dir r <;> simp [outward]
  refine ⟨b₁ / b₀, div_pos hb₁ hb₀,
    (c₁ - b₁ / b₀ * c₀) * (a₀⁻¹ * outward (S.graph.dir r)), ?_⟩
  rw [hv, hk' s, smul_add, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hb₀.ne', add_assoc,
    ← add_smul]
  congr 2
  field_simp
  rw [sq, ho]
  ring

end Rays

section Normals

variable {S S' : SurfaceDiagram U A B} {r : Fin S.graph.ribbons} {s : ℝ}

/-- Where there is a normal, there is the framing of a ribbon. -/
theorem HasNormal.exists_framing {n : ℝ × ℝ × ℝ} (h : HasNormal S' S r s n) :
    ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, S'.strand r' s' = S.strand r s ∧
      HasNormal S' S r s (S'.framing r' s') := by
  obtain ⟨r', s', hs', a, ha, b, hb, c, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨e1, e2, -, e4⟩ := he
  refine ⟨r', s', hs', e1.symm, r', s', hs', a, ha, 1, one_pos, 0, ?_⟩
  rw [e2, e4, e1, one_smul, zero_smul, add_zero]

/-- The normals at a point form a convex set. -/
theorem convex_hasNormal : Convex ℝ {n | HasNormal S' S r s n} := by
  intro n hn n' hn' a b ha hb hab
  obtain ⟨b', hb', c, rfl⟩ := exists_of_mem_figure hn hn'
  have h : 0 < a + b * b' := by
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hb'
    · positivity
  have h1 := mem_figure_of_mem hn one_pos h (b * c)
  have e : ∀ τ : ℝ × ℝ × ℝ, a • n + b • (b' • n + c • τ) = (a + b * b') • n + (b * c) • τ :=
    fun τ => by module
  rw [one_smul, ← e] at h1
  exact h1

/-- The normals of a ribbon are smooth vectors of the surface times the line. -/
theorem contMDiff_normal (S : SurfaceDiagram U A B) (r : Fin S.graph.ribbons) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun t =>
      (⟨S.strand r t, triple.symm (S.framing r t)⟩ :
        TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) := by
  have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun t => (⟨(S.strand r t).2, (S.framing r t).2.2⟩ : TangentBundle 𝓘(ℝ) ℝ)) := fun t => by
    rw [contMDiffAt_totalSpace]
    refine ⟨(S.strand_contMDiff r).2.contMDiff.contMDiffAt, ?_⟩
    simp only [TangentBundle.trivializationAt_apply, mfld_simps]
    simpa [chartAt_self_eq] using (S.framing_contMDiff r).2.contMDiff.contMDiffAt
  exact contMDiff_equivTangentBundleProd_symm.comp ((S.framing_contMDiff r).1.prodMk h)

/-- The core of a ribbon is an immersion. -/
theorem injective_mfderiv_strand (S : SurfaceDiagram U A B) (r : Fin S.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (S.strand r) s) := fun x y h => by
  have h1 := RibbonGraphB.spaceDeriv_eq_mfderiv
    ((S.contMDiff_strand r).mdifferentiableAt (x := s) (by simp))
  have h2 := (h1 x).trans ((congrArg _ h).trans (h1 y).symm)
  have h3 : ∀ x : ℝ, spaceDeriv (S.strand r) s x = x • spaceDeriv (S.strand r) s 1 := fun x => by
    rw [← RibbonGraphB.spaceDeriv_smul, smul_eq_mul, mul_one]
  rw [h3 x, h3 y] at h2
  exact smul_left_injective ℝ (by simpa using (S.framing_independent r s hs).ne_zero 0) h2

/-- The vector fields along a ribbon that extend the normals of another diagram near a point. -/
theorem exists_normal_near [T2Space M] (h : ∃ n, HasNormal S' S r s n) :
    ∃ v : ℝ → (ℝ × ℝ) × ℝ,
      (∀ᶠ t in 𝓝 s, (∃ n, HasNormal S' S r t n) → HasNormal S' S r t (triple (v t))) ∧
        ∀ᶠ t in 𝓝 s, ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun t =>
          (⟨S.strand r t, v t⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) t := by
  obtain ⟨n, h⟩ := h
  obtain ⟨r', s', hs', hp, -⟩ := h.exists_framing
  obtain ⟨W, hW, hW'⟩ := exists_vectorField_near (S'.contMDiff_strand r') (contMDiff_normal S' r')
    (injective_mfderiv_strand S' r' hs')
  rw [hp] at hW
  have hc : Tendsto (S.strand r) (𝓝 s) (𝓝 (S.strand r s)) :=
    (S.contMDiff_strand r).continuous.continuousAt
  refine ⟨fun t => W (S.strand r t), ?_, (hc.eventually hW).mono fun t ht =>
    ht.comp t (S.contMDiff_strand r).contMDiffAt⟩
  have h1 := hc.eventually (eventually_forall_strand S' (y₀ := S.strand r s)
    (Q := fun r' t => triple (W (S'.strand r' t)) = S'.framing r' t) fun r'' s'' hs'' h => by
      obtain ⟨rfl, k, rfl, hk, hk'⟩ := exists_period S' hs' hs'' (hp.trans h.symm)
      have h2 : Tendsto (fun t => t - k) (𝓝 (s' + k)) (𝓝 s') :=
        (continuous_id.sub continuous_const).tendsto' _ _ (add_sub_cancel_right s' k)
      refine eventually_nhdsWithin_of_eventually_nhds ((h2.eventually hW').mono fun t ht => ?_)
      rw [hk.sub_eq, hk'.sub_eq] at ht
      rw [ht, triple.apply_symm_apply])
  filter_upwards [h1] with t ht
  rintro ⟨n, h⟩
  obtain ⟨r', s', hs', e, h'⟩ := h.exists_framing
  exact e ▸ (ht r' s' hs' e).symm ▸ h'

/-- Near its free ends the normals of a ribbon are those of another diagram with the same cores. -/
theorem eventually_hasNormal_framing [T2Space M] {b : Fin S.graph.ribbons × Bool}
    (hb : S.graph.IsFree b) (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ n, HasNormal S' S b.1 s n) :
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), HasNormal S' S b.1 s (S.framing b.1 s) := by
  obtain ⟨top, a, ha, -, -, h1, h2, h3⟩ := S.free_end b hb
  obtain ⟨b', hb', h4⟩ := S'.boundary_covered top a ha
  obtain ⟨top', a', ha', -, -, h5, h6, h7⟩ := S'.free_end b' hb'
  obtain rfl : top' = top :=
    RibbonGraphB.level_injective (congrArg Prod.snd (h5.symm.trans h4))
  obtain rfl : a' = a := (if top' then B else A).position_injective a' ha' a ha
    (congrArg Prod.fst (h5.symm.trans h4))
  have h8 := eventually_forall_strand S' (y₀ := S.strand b.1 (level b.2))
    (Q := fun r t => S'.framing r t = S.framing b.1 (level b.2)) fun r s hs h => by
      obtain ⟨rfl, rfl | ⟨h0, -⟩⟩ := S'.strand_injective _ _ _ _
        (RibbonGraphB.level_mem_Icc b'.2) hs (h5.trans (h1.symm.trans h.symm))
      · exact h7.mono fun t ht => ht.2.trans (h6.trans h2.symm)
      · exact absurd (h0.symm.trans hb'.1) (by simp)
  filter_upwards [h3, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((S.contMDiff_strand b.1).continuous.continuousAt.eventually h8)] with s hs hs' h9
  obtain ⟨n, hn⟩ := h s hs'
  obtain ⟨r', s', hs', e, h'⟩ := hn.exists_framing
  rw [hs.2, ← h9 r' s' hs' e]
  exact h'

/-- At a coupon that two diagrams share, the normals of the second diagram along a ribbon of the
first one are on the front side. -/
theorem det3_pos_of_hasNormal {c : Fin S.graph.coupons} {c' : Fin S'.graph.coupons}
    (hs : IsSameCoupon (unitSquare.domRestrict (S.plaque c))
      (unitSquare.domRestrict (S'.plaque c')))
    {top : Bool} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (h : S.strand r s = S.plaque c (x, level top))
    {n : ℝ × ℝ × ℝ} (hn : HasNormal S' S r s n) :
    0 < det3 (spaceDeriv (S.plaque c) (x, level top) (1, 0))
      (spaceDeriv (S.plaque c) (x, level top) (0, 1)) n := by
  have hd : ∀ (E : SurfaceDiagram U A B) c, ∀ q ∈ unitSquare,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (E.plaque c) q) :=
    fun E c q hq v w hvw => by
      have h1 := RibbonGraphB.spaceDeriv_eq_mfderiv
        ((E.contMDiff_plaque c).mdifferentiableAt (x := q) (by simp))
      exact E.plaque_immersion c q hq ((h1 v).trans ((congrArg _ hvw).trans (h1 w).symm))
  obtain ⟨ρ, H, hρ⟩ := exists_isSquareMap (S.contMDiff_plaque c) (hd S c)
    (S'.contMDiff_plaque c') (hd S' c') hs
  -- the point of the second coupon
  obtain ⟨⟨x', y'⟩, hq', e'⟩ := H.bijOn.surjOn (RibbonGraphB.Diagram.mem_unitSquare_level hx top)
  have hl : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
  obtain rfl : y' = level top := by
    have h1 := H.snd_iff _ hq'
    rw [e'] at h1
    rcases hl with e | e
    exacts [(h1.1.1 e).trans e.symm, (h1.2.1 e).trans e.symm]
  obtain ⟨r', s', hs', a, ha, b, hb, c₀, he⟩ := hn
  simp only [Prod.mk.injEq] at he
  obtain ⟨e1, -, rfl, -⟩ := he
  obtain ⟨e, top', hleg, rfl, ht⟩ := S'.strand_plaque r' c' s' _ hs' hq'
    (by rw [← e1, h, hρ _ hq', e'])
  obtain rfl : top' = top := RibbonGraphB.level_injective ht.symm
  obtain ⟨x'', hx'', h1, ⟨a', b', hb', h2⟩, h3⟩ := S'.exists_isSurfaceLegAt hleg
  obtain rfl : x'' = x' := congrArg Prod.fst (S'.plaque_injective c' c' _ _
    (RibbonGraphB.Diagram.mem_unitSquare_level hx'' top') hq'
    (h1.symm.trans (e1.symm.trans (by rw [h, hρ _ hq', e'])))).2
  -- the differentials of the two coupons
  have hD : ∀ v, spaceDeriv (S'.plaque c') (x'', level top') v =
      spaceDeriv (S.plaque c) (x, level top') (fderiv ℝ ρ (x'', level top') v) := fun v => by
    have h4 := FurtherNotions.SurfaceDeformation.spaceDeriv_plaque S c H.smooth (x'', level top') v
    rw [e'] at h4
    refine (RibbonGraphB.spaceDeriv_eq_spaceMapDeriv_of_eqOn (G := fun y => y)
      (κ := fun p => S.plaque c (ρ p)) hq' hρ
      (((S.plaque_contMDiff c).1.comp H.smooth.contMDiff).mdifferentiableAt (by simp))
      (((S.plaque_contMDiff c).2.comp H.smooth).differentiable (by simp) _)
      ((S'.plaque_contMDiff c').1.mdifferentiableAt (by simp))
      ((S'.plaque_contMDiff c').2.differentiable (by simp) _)
      mdifferentiableAt_fst mdifferentiableAt_snd v).trans ?_
    rw [RibbonGraphB.spaceMapDeriv_id, h4]
  obtain ⟨k1, k2, k3⟩ := H.base hq' hl
  rw [hD, hD, RibbonGraphB.spaceDeriv_apply_eq_add, k1, zero_smul, add_zero,
    RibbonGraphB.spaceDeriv_apply_eq_add _ _ (fderiv ℝ ρ (x'', level top') (0, 1))] at h2 h3
  have ho : ∀ w : ℝ × ℝ × ℝ, w = -outward e • -outward e • w := fun w => by
    cases e <;> simp [outward]
  rw [ho (spaceDeriv (S'.strand r') (level e) 1), h2]
  have k4 : ∀ u v f : ℝ × ℝ × ℝ, ∀ μ κ η p q : ℝ, μ * η * det3 u v (b • f + c₀ • -outward e •
      (p • μ • u + q • (κ • u + η • v))) = b * det3 (μ • u) (κ • u + η • v) f := by
    intro u v f μ κ η p q
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  exact (pos_iff_pos_of_mul_pos ((mul_pos hb h3).trans_eq (k4 ..).symm)).1 (mul_pos k2 k3)

/-- Along a ribbon of a diagram there are smooth normals of a second diagram with the same cores,
which near the free ends are the normals of the first one. -/
theorem exists_normals [T2Space M] (r : Fin S.graph.ribbons)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ n, HasNormal S' S r s n) : ∃ v : ℝ → (ℝ × ℝ) × ℝ,
      ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun s =>
        (⟨S.strand r s, v s⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasNormal S' S r s (triple (v s))) ∧
      (S.graph.annular r = true → Periodic v 1) ∧
      ∀ e, S.graph.IsFree (r, e) → ∀ᶠ s in 𝓝[Icc 0 1] (level e),
        triple (v s) = S.framing r s := by
  have hconv : ∀ s, Convex ℝ {v : (ℝ × ℝ) × ℝ | HasNormal S' S r s (triple v)} := fun s =>
    (convex_hasNormal (S' := S') (r := r) (s := s)).linear_preimage triple.toLinearMap
  by_cases hr : S.graph.annular r = true
  · have hp := S.annular_periodic r hr
    have hper : ∀ s n, HasNormal S' S r (s + 1) n ↔ HasNormal S' S r s n := fun s n => by
      rw [HasNormal, hp.1 s, RibbonGraphB.spaceDeriv_periodic
        ((S.contMDiff_strand r).mdifferentiable (by simp)) hp.1 s 1]
      rfl
    have hall : ∀ s, ∃ n, HasNormal S' S r s n := fun s => by
      obtain ⟨y, hy, e⟩ := Periodic.exists_mem_Ico₀ (f := fun s => ∃ n, HasNormal S' S r s n)
        (fun s => propext (exists_congr (hper s))) one_pos s
      exact e.mpr (h y ⟨hy.1, hy.2.le⟩)
    obtain ⟨v, h1, h2, h3⟩ := exists_field_periodic (I := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (γ := S.strand r)
      (Q := fun s => {v | HasNormal S' S r s (triple v)}) (e := 1)
      (l := ContinuousLinearMap.id ℝ ℝ) rfl hp.1 (fun s => Set.ext fun v => hper s _) hconv
      fun s => by
        obtain ⟨v, h1, h2⟩ := exists_normal_near (hall s)
        exact ⟨v, h1.mono fun t ht => ht (hall t), h2⟩
    exact ⟨v, h3, fun s _ => h1 s, fun _ => h2, fun e he => absurd (he.1.symm.trans hr) (by simp)⟩
  · -- where the normals of the first diagram are normals of the second one
    set T : Set ℝ := {s | ∀ᶠ t in 𝓝 s, t ∈ Icc (0 : ℝ) 1 → HasNormal S' S r t (S.framing r t)}
    set Z : Set ℝ := level '' {e | S.graph.IsFree (r, e)}
    have hZT : Z ⊆ T := by
      rintro _ ⟨e, he, rfl⟩
      exact eventually_nhdsWithin_iff.1 (eventually_hasNormal_framing (b := (r, e)) he h)
    obtain ⟨V, hV, hZV, hVT⟩ := normal_exists_closure_subset (toFinite Z).isClosed
      isOpen_setOfPred_eventually_nhds hZT
    let Q : ℝ → Set ((ℝ × ℝ) × ℝ) := fun s => {v | s ∈ Icc (0 : ℝ) 1 →
      HasNormal S' S r s (triple v) ∧ (s ∈ V → triple v = S.framing r s)}
    have hQ : ∀ s, Convex ℝ (Q s) := fun s v hv w hw a b ha hb hab hs =>
      ⟨hconv s (hv hs).1 (hw hs).1 ha hb hab, fun hs' => by
        rw [map_add, map_smul, map_smul, (hv hs).2 hs', (hw hs).2 hs', ← add_smul, hab, one_smul]⟩
    obtain ⟨v, h1, h2⟩ := exists_field (I := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (γ := S.strand r) hQ
      fun s => by
        by_cases hsV : s ∈ closure V
        · refine ⟨fun t => triple.symm (S.framing r t), ?_, .of_forall (contMDiff_normal S r)⟩
          filter_upwards [hVT hsV] with t ht ht'
          simpa using ht ht'
        by_cases hs : s ∈ Icc (0 : ℝ) 1
        · obtain ⟨v, h1, h2⟩ := exists_normal_near (h s hs)
          refine ⟨v, ?_, h2⟩
          filter_upwards [h1, isClosed_closure.isOpen_compl.mem_nhds hsV] with t ht ht' hI
          exact ⟨ht (h t hI), fun hV => absurd (subset_closure hV) ht'⟩
        · refine ⟨fun t => triple.symm (S.framing r t), ?_, .of_forall (contMDiff_normal S r)⟩
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with t ht hI using absurd hI ht
    refine ⟨v, h2, fun s hs => (h1 s hs).1, fun h => absurd h hr, fun e he => ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hV.mem_nhds (hZV ⟨e, he, rfl⟩))] with s hs hs' using (h1 s hs).2 hs'

end Normals

omit [IsOrientedAtlas M] in
/-- Smooth vectors of the surface times the line along a curve are smooth in both parts. -/
theorem contMDiff_of_section {γ : ℝ → M × ℝ} {v : ℝ → (ℝ × ℝ) × ℝ}
    (h : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun s =>
      (⟨γ s, v s⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)))) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨(γ s).1, (v s).1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧ ContDiff ℝ ∞ fun s => (v s).2 := by
  let w : ℝ → TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ) := fun s => ⟨γ s, v s⟩
  refine ⟨((contMDiff_fst.contMDiff_tangentMap (n := ∞) le_rfl).comp h).congr fun s =>
    (tangentMap_prodFst (p := w s)).symm, ?_⟩
  refine contMDiff_iff_contDiff.1 (((contMDiff_snd_tangentBundle_modelSpace (I := 𝓘(ℝ, ℝ))).comp
    ((contMDiff_snd.contMDiff_tangentMap (n := ∞) le_rfl).comp h)).congr fun s => ?_)
  exact (congrArg (fun w : TangentBundle 𝓘(ℝ) ℝ => (w.2 : ℝ)) (tangentMap_prodSnd (p := w s))).symm

/-- Vectors are independent when they are part of a frame. -/
theorem linearIndependent_of_det3_pos {o : ℝ} {w b m : ℝ × ℝ × ℝ} (h : 0 < det3 (o • w) b m) :
    LinearIndependent ℝ ![w, m] := by
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h1 : y * det3 (o • w) b m = det3 (o • w) b (x • w + y • m) := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h2 : x * det3 (o • w) b m = o * det3 (x • w + y • m) b m := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hxy] at h1 h2
  exact ⟨(mul_eq_zero.1 (h2.trans (by simp [det3]))).resolve_right h.ne',
    (mul_eq_zero.1 (h1.trans (by simp [det3]))).resolve_right h.ne'⟩

/-- **Diagrams given by normals whose figures belong to one picture are isotopic.** -/
theorem ribbonIsotopic_of_isFigureOf [T2Space M]
    {P : RibbonPicture C (CouponColour C) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)}
    {S S' : SurfaceDiagram U A B} (hS : IsFigureOf P S.figure)
    (hS' : IsFigureOf P S'.figure) : RibbonIsotopic S S' := by
  have hoo : ∀ e : Bool, outward e * outward e = 1 := fun e => by cases e <;> simp [outward]
  have hfig : (forgetParameters S.figure).2 = (forgetParameters S'.figure).2 :=
    (congrArg Prod.snd hS.coupons_eq).symm.trans
      ((rfl : _ = (forgetParameters (S'.figure.1, couponsOf P)).2).trans
        (congrArg Prod.snd hS'.coupons_eq))
  have hcoupon : ∀ c, ∃ c', IsSameCoupon (unitSquare.domRestrict (S.plaque c))
      (unitSquare.domRestrict (S'.plaque c')) := fun c => by
    obtain ⟨_, ⟨c', rfl⟩, -, h⟩ := (forgetParameters_eq_iff_isSameCoupon
      (T := ((∅ : Set Unit), S.figure.2)) (T' := (∅, S'.figure.2))).1
        (Prod.ext rfl hfig) |>.2.1 _ ⟨c, rfl⟩
    exact ⟨c', h⟩
  -- normals of the second diagram along the ribbons of the first one
  have key : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ n b : ℝ × ℝ × ℝ, HasNormal S' S r s n ∧
      0 < det3 (outward (S.graph.dir r) • spaceDeriv (S.strand r) s 1) b n ∧
      0 < det3 (outward (S.graph.dir r) • spaceDeriv (S.strand r) s 1) b (S.framing r s) := by
    intro r s hs
    obtain ⟨d, hd, h1, h2, h3, h4⟩ := hS.exists_ribbon
      (S.strand r s, outward (S.graph.dir r) • spaceDeriv (S.strand r) s 1, S.framing r s,
        S.colouring.ribbon r) ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, by simp⟩
    obtain ⟨⟨p, τ, n, X⟩, hz, h1', h2', h3', h4'⟩ := hS'.exists_normal d hd
    obtain rfl : p = S.strand r s := h1'.symm.trans h1
    obtain rfl : τ = outward (S.graph.dir r) • spaceDeriv (S.strand r) s 1 := h2'.symm.trans h2
    obtain rfl : X = S.colouring.ribbon r := h3'.symm.trans h3
    exact ⟨n, triple d.framed.2, hz, h4', h4⟩
  choose v hv hn hper hfree using fun r =>
    exists_normals (S' := S') r fun s hs => let ⟨n, _, h, _⟩ := key r s hs; ⟨n, h⟩
  -- they and the vectors between them and the old normals may replace the old normals
  have hν : ∀ l ∈ Icc (0 : ℝ) 1,
      IsNormalField S fun r s => (1 - l) • S.framing r s + l • triple (v r s) := by
    intro l hl
    have hpos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - l) * x + l * y := fun x y hx hy =>
      convex_Ioi (0 : ℝ) hx hy (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel 1 l)
    have hdet : ∀ a b x y : ℝ × ℝ × ℝ, det3 a b ((1 - l) • x + l • y) =
        (1 - l) * det3 a b x + l * det3 a b y := fun a b x y => by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨fun r => ?_, fun r s hs => ?_, fun r hr s => ?_, fun c b top x hx h => ?_,
      fun b hb => ?_⟩
    · exact contMDiff_of_section (Canon.contMDiff_smul_add_smul (contMDiff_normal S r) (hv r)
        contMDiff_const contMDiff_const)
    · obtain ⟨n, b, h1, h2, h3⟩ := key r s hs
      obtain ⟨β, hβ, c, h4⟩ := exists_of_mem_figure h1 (hn r s hs)
      refine linearIndependent_of_det3_pos (o := outward (S.graph.dir r)) (b := b) ?_
      rw [hdet, h4]
      refine hpos _ _ h3 ((mul_pos hβ h2).trans_eq ?_)
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · simp only [(S.annular_periodic r hr).2 s, hper r hr s]
    · obtain ⟨c', hc'⟩ := hcoupon c
      rw [hdet]
      exact hpos _ _ h.2.2 (det3_pos_of_hasNormal hc' hx h.1
        (hn b.1 _ (RibbonGraphB.level_mem_Icc b.2)))
    · filter_upwards [hfree b.1 b.2 hb] with s hs
      rw [hs, ← add_smul, sub_add_cancel, one_smul]
  have hν' : IsNormalField S fun r s => triple (v r s) := by
    simpa using hν 1 (right_mem_Icc.2 zero_le_one)
  refine .trans _ _ _ (.rel _ _ (.inr (hν'.ribbonIsotopyStep_diagram hν)))
    (.rel _ _ (.inl (Prod.ext (Subset.antisymm ?_ ?_) hfig)))
  · rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    have h1 := mem_figure_of_mem (hn r s hs) ha hb (c * outward (S.graph.dir r))
    rw [smul_smul, smul_smul, mul_assoc, hoo, mul_one] at h1
    exact h1
  · rintro ⟨p, τ, n, X⟩ hz
    obtain ⟨d, hd, h1, h2, h3, -⟩ := hS'.exists_ribbon _ hz
    obtain ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, h1', h2', h3', -⟩ := hS.exists_normal d hd
    obtain rfl : p = S.strand r s := h1.symm.trans h1'
    obtain rfl : τ = (a * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1 :=
      h2.symm.trans h2'
    obtain rfl : X = S.colouring.ribbon r := h3.symm.trans h3'
    obtain ⟨β, hβ, c', rfl⟩ := exists_of_mem_figure (hn r s hs) hz
    exact ⟨r, s, hs, a, ha, β, hβ, c' * outward (S.graph.dir r), by rw [smul_smul]; rfl⟩

end Links5.SurfaceSkein

end
