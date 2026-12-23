/-
Tests for the Thurston norm of a class in `Hom(π₁(N), ℤ)`.
-/
import Canon.Manifold3.ThurstonNormOfHom
import Canon.Manifold3.ThurstonNorm
import Canon.Surface.ChiMinus.Sanity
import Canon.TopManifold.Witnesses.ClosedSurface
import Canon.Lemmas.SingularHomology.SphereClass
import Canon.Topology.FibersOverCircle.Sanity
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Topology.CircleFibre
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CirclePower
import Canon.Lemmas.Topology.CirclePower.Core
import Canon.Manifold3.ThurstonNormOfHom.Witnesses.ProductFibre
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.Agreement

/-!
# Tests for `Manifold3.thurstonNormOfHom`

The first part tests the helper `Manifold3.IsDualSurface`: the empty surface is dual to the
trivial class and to no other class; a dual surface is closed, has empty interior and is
two-sided (`exists_sides_of_isDualSurface`: it cuts a neighbourhood of itself into two sides
and lies in the closure of both), so the end point of a half-line is not a dual surface; the
fibres of a locally trivial map to the circle are dual to its class, in particular the slices
`{p} × F` of a product `S¹ × F`; a surface dual to `φ` is dual to `-φ`.

The second part tests `Manifold3.thurstonNormOfHom`: every dual surface bounds the norm from
above and the infimum is attained, by a compact subset with empty interior that is two-sided
(`exists_sides_of_thurstonNormOfHom_ne_top`); the norm of the trivial class is `0`; the class
of the projection of `S¹ × D²`, of `S¹ × S²` and of the 3-torus has norm `0`, and on `S¹ × Σ` it is
at most `χ₋(Σ)`; on `S¹ × Σ_g` the class of the projection has norm exactly `2 g - 2`, because
every surface dual to it has a closed component of genus at least `g`
(`thurstonNormOfHom_circle_prod_standard`); a fibred class has norm at most the complexity of
the fibre; `‖-φ‖ = ‖φ‖`; the norm is linear along rays, `‖n φ‖ = n ‖φ‖`
(`thurstonNormOfHom_pow`: `n` parallel copies of a dual surface are dual to `n φ`, and a
surface dual to `n φ` splits into `n` surfaces dual to `φ`), so the `n`-th multiple of the
projection class of `S¹ × Σ_g` has norm `n (2 g - 2)`; on the circle, which contains no
surface, every nontrivial class has norm `⊤`.

The last part links the notion with the rest of the library: a dual surface without boundary
is a proper submanifold (`TopManifold.IsProperSubmanifold`), so when it carries a class of `H₂`
it also bounds `Manifold3.thurstonNorm`, the norm on second homology; on `S¹ × S²` one sphere
carries a class of `H₂` and is dual to the class of the projection, and the two norms agree.  In a
compact oriented smooth 3-manifold the dual surfaces are those whose fundamental class is the
Poincaré–Lefschetz dual of `φ` (`isDualSurface_iff_isProperSubmanifold_and_dual`), and the norm is
the least complexity of these (`thurstonNormOfHom_le_iff_dual`).
-/

namespace Manifold3.ThurstonNormOfHomSanity

open Surface Bundle

universe u

variable {N : Type u} [TopologicalSpace N] {x₀ : N}

/-! ### Dual surfaces -/

/-- Example.  The empty surface is dual to the trivial class of any space: it is the fibre
over `-1` of the constant map with value `1`. -/
theorem isDualSurface_empty_one (N : Type u) [TopologicalSpace N] (x₀ : N) :
    IsDualSurface (1 : FundamentalGroup N x₀ →* Multiplicative ℤ) ∅ := by
  have h1 : IsEmpty ↥(⇑(ContinuousMap.const N (1 : Circle)) ⁻¹' {z : Circle | z ≠ 1}) :=
    ⟨fun x => x.2 rfl⟩
  have h2 : IsEmpty (↥{z : Circle | z ≠ 1} × ↥(∅ : Set N)) := ⟨fun x => x.2.2⟩
  have hne : (-1 : Circle) ≠ 1 := by
    intro h
    have h' := congrArg (fun w : Circle => (w : ℂ)) h
    norm_num at h'
  refine ⟨ContinuousMap.const N 1, -1, {z | z ≠ 1}, Homeomorph.empty, isOpen_ne, hne, ?_,
    fun x => (h1.false x).elim, fun γ => ?_⟩
  · ext x
    simp only [Set.mem_preimage, ContinuousMap.const_apply, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    exact fun h => hne h.symm
  · rw [Circle.map_eq_one_of_forall_eq _ 1 (fun _ => rfl), map_one]
    rfl

/-- Property.  Only the trivial class has the empty surface as a dual surface: a map to the
circle with an empty fibre lifts to the line. -/
theorem eq_one_of_isDualSurface_empty {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : IsDualSurface φ ∅) : φ = 1 := by
  obtain ⟨f, p, U, -, -, -, hS, -, hφ⟩ := h
  have hp : ∀ a, f a ≠ p := fun a ha =>
    (Set.eq_empty_iff_forall_notMem.1 hS a) ha
  ext γ
  rw [← hφ γ, Circle.map_eq_one_of_forall_ne f p hp, map_one]
  rfl

/-- Non-example.  On the circle the empty set is not dual to the winding number class. -/
theorem not_isDualSurface_empty_windingNumber :
    ¬ IsDualSurface (Circle.windingNumber (Circle.exp 0)) ∅ :=
  fun h => Circle.windingNumber_ne_one (eq_one_of_isDualSurface_empty h)

/-- Property.  A dual surface is a closed subset. -/
theorem isClosed_of_isDualSurface {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {S : Set N}
    (h : IsDualSurface φ S) : IsClosed S := by
  obtain ⟨f, p, U, -, -, -, rfl, -, -⟩ := h
  exact isClosed_singleton.preimage f.continuous

/-- Property.  A dual surface has empty interior: near each of its points the space is a
product of the surface with an arc of the circle, and the surface is one slice of it. -/
theorem interior_eq_empty_of_isDualSurface {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    {S : Set N} (h : IsDualSurface φ S) : interior S = ∅ := by
  obtain ⟨f, p, U, h, hU, hpU, rfl, hf, -⟩ := h
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hxS : x ∈ f ⁻¹' {p} := interior_subset hx
  have hxU : x ∈ f ⁻¹' U := by
    show f x ∈ U
    rw [show f x = p from hxS]
    exact hpU
  -- the open set `W` of points of `f⁻¹(U)` that lie in the interior of the fibre
  have hW : IsOpen {y : ↥(f ⁻¹' U) | (y : N) ∈ interior (f ⁻¹' {p})} :=
    isOpen_interior.preimage continuous_subtype_val
  have hW' : IsOpen (h '' {y : ↥(f ⁻¹' U) | (y : N) ∈ interior (f ⁻¹' {p})}) :=
    h.isOpenMap _ hW
  have hmem : h ⟨x, hxU⟩ ∈ h '' {y : ↥(f ⁻¹' U) | (y : N) ∈ interior (f ⁻¹' {p})} :=
    ⟨⟨x, hxU⟩, hx, rfl⟩
  obtain ⟨V, V', hV, hV', hxV, hxV', hsub⟩ := isOpen_prod_iff.1 hW' _ _ hmem
  -- every point of `V` is `p`
  have hVp : ∀ u ∈ V, (u : Circle) = p := by
    intro u hu
    obtain ⟨y, hy, hyu⟩ := hsub (Set.mk_mem_prod hu hxV')
    have h1 : ((h y).1 : Circle) = f y := hf y
    rw [hyu] at h1
    rw [h1]
    have hy' : (y : N) ∈ f ⁻¹' {p} := interior_subset hy
    exact hy'
  have hsingle : (Subtype.val '' V : Set Circle) = {p} := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hVp u hu
    · rintro rfl
      refine ⟨(h ⟨x, hxU⟩).1, hxV, ?_⟩
      rw [hf ⟨x, hxU⟩]
      exact hxS
  have hopen : IsOpen (Subtype.val '' V : Set Circle) := hU.isOpenMap_subtype_val _ hV
  rw [hsingle] at hopen
  exact Circle.not_isOpen_singleton p hopen

/-- The part of an open set `U` of the circle on one side of its point `p`: the points `z` of
`U` for which `z / p` has positive real part and imaginary part of the sign of `ε`. -/
def circleSide (p : Circle) (U : Set Circle) (ε : ℝ) : Set Circle :=
  {z | z ∈ U ∧ 0 < ((z * p⁻¹ : Circle) : ℂ).re ∧ 0 < ε * ((z * p⁻¹ : Circle) : ℂ).im}

/-- Each side of a point of the circle in an open set is open. -/
theorem isOpen_circleSide (p : Circle) {U : Set Circle} (hU : IsOpen U) (ε : ℝ) :
    IsOpen (circleSide p U ε) := by
  have hc : Continuous fun z : Circle => ((z * p⁻¹ : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_id.mul continuous_const)
  exact hU.inter ((isOpen_lt continuous_const (Complex.continuous_re.comp hc)).inter
    (isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_im.comp hc))))

/-- A point of the circle lies in the closure of each of its two sides in an open set. -/
theorem mem_closure_circleSide (p : Circle) {U : Set Circle} (hU : IsOpen U) (hp : p ∈ U)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : p ∈ closure (circleSide p U ε) := by
  have hT : Filter.Tendsto (fun t : ℝ => p * Circle.exp (ε * t)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds p) := by
    have h1 : Continuous fun t : ℝ => p * Circle.exp (ε * t) :=
      continuous_const.mul (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
    have h2 := h1.tendsto 0
    simp only [mul_zero, Circle.exp_zero, mul_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hT ?_
  filter_upwards [hT.eventually (hU.mem_nhds hp), Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t htU ht
  have hq : (p * Circle.exp (ε * t)) * p⁻¹ = Circle.exp (ε * t) := by
    rw [mul_comm, inv_mul_cancel_left]
  have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  refine ⟨htU, ?_, ?_⟩
  · rw [hq, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rcases hε with rfl | rfl
    · simpa using hcos
    · simpa using hcos
  · rw [hq, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rcases hε with rfl | rfl
    · simpa using hsin
    · simpa using hsin

/-- A point of the circle whose quotient by `p` has positive real part and vanishing imaginary
part is `p`. -/
theorem eq_of_re_pos_of_im_eq_zero {p z : Circle} (hre : 0 < ((z * p⁻¹ : Circle) : ℂ).re)
    (him : ((z * p⁻¹ : Circle) : ℂ).im = 0) : z = p := by
  have h1 := Circle.normSq_coe (z * p⁻¹)
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at h1
  have h2 : ((z * p⁻¹ : Circle) : ℂ).re = 1 := by nlinarith
  have h3 : z * p⁻¹ = 1 := Circle.ext (Complex.ext (by simpa using h2) (by simpa using him))
  exact mul_inv_eq_one.1 h3

/-- Property.  A dual surface is two-sided: it has an open neighbourhood `W` whose part off the
surface is the union of two disjoint open sets `A` and `B`, the two sides, and every point of
the surface lies in the closure of each side. -/
theorem exists_sides_of_isDualSurface {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {S : Set N}
    (h : IsDualSurface φ S) :
    ∃ W A B : Set N, IsOpen W ∧ IsOpen A ∧ IsOpen B ∧ S ⊆ W ∧ Disjoint A B ∧ A ∪ B = W \ S ∧
      S ⊆ closure A ∧ S ⊆ closure B := by
  obtain ⟨f, p, U, h, hU, hpU, rfl, hf, -⟩ := h
  have hV : IsOpen {z : Circle | z ∈ U ∧ 0 < ((z * p⁻¹ : Circle) : ℂ).re} := by
    have hc : Continuous fun z : Circle => ((z * p⁻¹ : Circle) : ℂ) :=
      continuous_subtype_val.comp (continuous_id.mul continuous_const)
    exact hU.inter (isOpen_lt continuous_const (Complex.continuous_re.comp hc))
  have hside : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      f ⁻¹' {p} ⊆ closure (f ⁻¹' circleSide p U ε) := by
    intro ε hε x hx
    have hxU : x ∈ f ⁻¹' U := by
      show f x ∈ U
      rw [show f x = p from hx]
      exact hpU
    -- the curve through `x` across the surface, in the product structure
    have hG : Continuous fun u : ↥U => ((h.symm (u, (h ⟨x, hxU⟩).2) : ↥(f ⁻¹' U)) : N) :=
      continuous_subtype_val.comp
        (h.symm.continuous.comp (continuous_id.prodMk continuous_const))
    have hGx : ((h.symm ((h ⟨x, hxU⟩).1, (h ⟨x, hxU⟩).2) : ↥(f ⁻¹' U)) : N) = x := by
      rw [Prod.mk.eta, h.symm_apply_apply]
    have hu₀ : (((h ⟨x, hxU⟩).1 : ↥U) : Circle) = p := (hf ⟨x, hxU⟩).trans hx
    have hcl : (h ⟨x, hxU⟩).1 ∈ closure ((Subtype.val : ↥U → Circle) ⁻¹' circleSide p U ε) := by
      rw [closure_subtype, Subtype.image_preimage_coe, hu₀]
      have hsub : circleSide p U ε ⊆ U := fun z hz => hz.1
      rw [Set.inter_eq_right.2 hsub]
      exact mem_closure_circleSide p hU hpU hε
    have h3 := map_mem_closure hG hcl (t := f ⁻¹' circleSide p U ε) (fun u hu => by
      show f ((h.symm (u, (h ⟨x, hxU⟩).2) : ↥(f ⁻¹' U)) : N) ∈ circleSide p U ε
      rw [← hf, h.apply_symm_apply]
      exact hu)
    rwa [hGx] at h3
  refine ⟨f ⁻¹' {z : Circle | z ∈ U ∧ 0 < ((z * p⁻¹ : Circle) : ℂ).re},
    f ⁻¹' circleSide p U 1, f ⁻¹' circleSide p U (-1), hV.preimage f.continuous,
    (isOpen_circleSide p hU 1).preimage f.continuous,
    (isOpen_circleSide p hU (-1)).preimage f.continuous, ?_, ?_, ?_,
    hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl)⟩
  · intro x hx
    show f x ∈ U ∧ 0 < ((f x * p⁻¹ : Circle) : ℂ).re
    rw [show f x = p from hx, mul_inv_cancel]
    exact ⟨hpU, by simp⟩
  · rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : 0 < (1 : ℝ) * ((f x * p⁻¹ : Circle) : ℂ).im := hx.2.2
    have h2 : 0 < (-1 : ℝ) * ((f x * p⁻¹ : Circle) : ℂ).im := hx'.2.2
    linarith
  · ext x
    constructor
    · rintro (hx | hx)
      · refine ⟨⟨hx.1, hx.2.1⟩, fun hxp => ?_⟩
        have h1 : 0 < (1 : ℝ) * ((f x * p⁻¹ : Circle) : ℂ).im := hx.2.2
        rw [show f x = p from hxp, mul_inv_cancel] at h1
        simp at h1
      · refine ⟨⟨hx.1, hx.2.1⟩, fun hxp => ?_⟩
        have h1 : 0 < (-1 : ℝ) * ((f x * p⁻¹ : Circle) : ℂ).im := hx.2.2
        rw [show f x = p from hxp, mul_inv_cancel] at h1
        simp at h1
    · rintro ⟨⟨hxU, hre⟩, hxp⟩
      rcases lt_trichotomy ((f x * p⁻¹ : Circle) : ℂ).im 0 with him | him | him
      · exact Or.inr ⟨hxU, hre, by linarith⟩
      · exact (hxp (eq_of_re_pos_of_im_eq_zero hre him)).elim
      · exact Or.inl ⟨hxU, hre, by linarith⟩

/-- Non-example.  The end point of the half-line `[0, ∞)` is dual to no class: the half-line
lies on one side of it. -/
theorem not_isDualSurface_zero_nnreal (x₀ : NNReal)
    (φ : FundamentalGroup NNReal x₀ →* Multiplicative ℤ) : ¬ IsDualSurface φ {0} := by
  intro h
  obtain ⟨W, A, B, hW, hA, hB, hSW, hAB, hU, hcA, hcB⟩ := exists_sides_of_isDualSurface h
  obtain ⟨u, hu, hsub⟩ :=
    exists_Ico_subset_of_mem_nhds (hW.mem_nhds (hSW rfl)) ⟨1, zero_lt_one⟩
  have hIoo : Set.Ioo 0 u ⊆ A ∪ B := by
    intro y hy
    rw [hU]
    exact ⟨hsub ⟨hy.1.le, hy.2⟩, fun h0 => hy.1.ne' h0⟩
  -- a side that contains the points near `0` keeps `0` out of the closure of the other side
  have key : ∀ A B : Set NNReal, Disjoint A B → A ∪ B = W \ {0} → Set.Ioo 0 u ⊆ A →
      (0 : NNReal) ∉ closure B := by
    intro A B hAB hU hA h0
    obtain ⟨y, hyu, hyB⟩ := mem_closure_iff_nhds.1 h0 (Set.Iio u) (Iio_mem_nhds hu)
    have hy0 : y ≠ 0 := ((hU ▸ Set.mem_union_right A hyB : y ∈ W \ {0})).2
    exact Set.disjoint_left.1 hAB (hA ⟨pos_iff_ne_zero.2 hy0, hyu⟩) hyB
  rcases isPreconnected_Ioo.subset_or_subset hA hB hAB hIoo with h1 | h1
  · exact key A B hAB hU h1 (hcB rfl)
  · exact key B A hAB.symm ((Set.union_comm B A).trans hU) h1 (hcA rfl)

/-- Property.  A fibre of a map to the circle over a point where the map is locally trivial is
dual to the class of the map. -/
theorem isDualSurface_of_trivialization {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (f : C(N, Circle)) (p : Circle) (e : Trivialization (f ⁻¹' {p}) f) (hp : p ∈ e.baseSet)
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) :
    IsDualSurface φ (f ⁻¹' {p}) := by
  obtain ⟨h, hh⟩ := e.exists_homeomorph_preimage_baseSet
  exact ⟨f, p, e.baseSet, h, e.open_baseSet, hp, rfl, hh, hφ⟩

/-- Link with `Topology.FibersOverCircle`.  If `(N, φ)` fibres over the circle, then every
fibre of a fibration that induces `φ` is a surface dual to `φ`. -/
theorem exists_isDualSurface_of_fibersOverCircle
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : Topology.FibersOverCircle φ) :
    ∃ f : C(N, Circle), (∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) ∧
      ∀ p : Circle, IsDualSurface φ (f ⁻¹' {p}) := by
  obtain ⟨f, hf, hφ⟩ := h
  refine ⟨f, hf, fun p => ?_⟩
  obtain ⟨e, he⟩ := hf p
  exact isDualSurface_of_trivialization f p e he hφ

/-- Example.  In a product `S¹ × F` every slice `{p} × F` is dual to the class of the
projection to the circle. -/
theorem isDualSurface_slice (F : Type u) [TopologicalSpace F] (x₀ : Circle × F) (p : Circle) :
    IsDualSurface ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
      {q : Circle × F | q.1 = p} := by
  obtain ⟨e, he⟩ := Trivialization.exists_fst (F := F) p
  exact isDualSurface_of_trivialization ContinuousMap.fst p e he (fun _ => rfl)

/-- Property.  A surface dual to `φ` is dual to `-φ` as well: compose the map to the circle
with complex conjugation, which reverses the transverse orientation. -/
theorem isDualSurface_inv {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {S : Set N}
    (h : IsDualSurface φ S) : IsDualSurface φ⁻¹ S := by
  obtain ⟨f, p, U, h, hU, hpU, hS, hf, hφ⟩ := h
  have hpre : (⇑(f⁻¹) ⁻¹' {z : Circle | z⁻¹ ∈ U}) = f ⁻¹' U := by
    ext x
    simp
  have hk : ∀ z : Circle, z ∈ U ↔ (Homeomorph.inv Circle z)⁻¹ ∈ U := fun z => by simp
  refine ⟨f⁻¹, p⁻¹, {z | z⁻¹ ∈ U}, (Homeomorph.setCongr hpre).trans
    (h.trans (((Homeomorph.inv Circle).subtype hk).prodCongr (Homeomorph.refl _))),
    hU.preimage continuous_inv, by simpa using hpU, ?_, fun x => ?_, fun γ => ?_⟩
  · rw [← hS]
    ext x
    simp
  · show ((h ⟨x, hpre ▸ x.2⟩).1 : Circle)⁻¹ = (f x)⁻¹
    rw [hf]
  · rw [Circle.windingNumber_eq_fundamentalGroupEquiv, Circle.fundamentalGroupEquiv_map_inv',
      ← Circle.windingNumber_eq_fundamentalGroupEquiv, hφ γ]
    rfl

/-- Property.  The surfaces dual to `φ` and to `-φ` are the same. -/
theorem isDualSurface_inv_iff (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (S : Set N) :
    IsDualSurface φ⁻¹ S ↔ IsDualSurface φ S :=
  ⟨fun h => inv_inv φ ▸ isDualSurface_inv h, isDualSurface_inv⟩

/-! ### The Thurston norm -/

/-- Property.  The complexity of every dual surface is an upper bound for the norm. -/
theorem thurstonNormOfHom_le {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {S : Set N}
    {c : ℕ} (h : IsDualSurface φ S) (hc : HasChiMinus S c) : thurstonNormOfHom φ ≤ c :=
  iInf_le_of_le S (iInf_le_of_le c (iInf_le_of_le h (iInf_le _ hc)))

/-- Property.  The norm is `⊤` exactly when no dual surface has a complexity. -/
theorem thurstonNormOfHom_eq_top_iff (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    thurstonNormOfHom φ = ⊤ ↔
      ∀ (S : Set N) (c : ℕ), IsDualSurface φ S → ¬ HasChiMinus S c := by
  simp only [thurstonNormOfHom, iInf_eq_top]
  constructor
  · intro h S c hS hc
    exact absurd (h S c hS hc) (ENat.natCast_ne_top c)
  · intro h S c hS hc
    exact absurd hc (h S c hS)

/-- Property.  The norm is a minimum: when it is finite, some dual surface has exactly that
complexity. -/
theorem exists_eq_thurstonNormOfHom {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : thurstonNormOfHom φ ≠ ⊤) :
    ∃ (S : Set N) (c : ℕ), IsDualSurface φ S ∧ HasChiMinus S c ∧ thurstonNormOfHom φ = c := by
  classical
  have hex : ∃ c : ℕ, ∃ S : Set N, IsDualSurface φ S ∧ HasChiMinus S c := by
    by_contra hno
    apply h
    rw [thurstonNormOfHom_eq_top_iff]
    intro S c hS hc
    exact hno ⟨c, S, hS, hc⟩
  obtain ⟨S, hS, hc⟩ := Nat.find_spec hex
  refine ⟨S, Nat.find hex, hS, hc, le_antisymm (thurstonNormOfHom_le hS hc) ?_⟩
  refine le_iInf fun S' => le_iInf fun c' => le_iInf fun hS' => le_iInf fun hc' => ?_
  exact_mod_cast Nat.find_min' hex ⟨S', hS', hc'⟩

/-- Property.  A finite norm is attained by a two-sided surface: some dual surface of exactly
that complexity has an open neighbourhood `W` whose part off the surface is the union of two
disjoint open sets `A` and `B`, and every point of the surface lies in the closure of each. -/
theorem exists_sides_of_thurstonNormOfHom_ne_top
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : thurstonNormOfHom φ ≠ ⊤) :
    ∃ (S : Set N) (c : ℕ), IsDualSurface φ S ∧ HasChiMinus S c ∧ thurstonNormOfHom φ = c ∧
      ∃ W A B : Set N, IsOpen W ∧ IsOpen A ∧ IsOpen B ∧ S ⊆ W ∧ Disjoint A B ∧
        A ∪ B = W \ S ∧ S ⊆ closure A ∧ S ⊆ closure B := by
  obtain ⟨S, c, hS, hc, heq⟩ := exists_eq_thurstonNormOfHom h
  exact ⟨S, c, hS, hc, heq, exists_sides_of_isDualSurface hS⟩

/-- Property.  The norm is at most `m` exactly when some dual surface has complexity at most
`m`. -/
theorem thurstonNormOfHom_le_iff (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (m : ℕ) :
    thurstonNormOfHom φ ≤ m ↔
      ∃ (S : Set N) (c : ℕ), IsDualSurface φ S ∧ HasChiMinus S c ∧ c ≤ m := by
  constructor
  · intro h
    have hne : thurstonNormOfHom φ ≠ ⊤ := fun h' => by
      rw [h'] at h
      exact ENat.natCast_ne_top m (top_le_iff.1 h)
    obtain ⟨S, c, hS, hc, heq⟩ := exists_eq_thurstonNormOfHom hne
    rw [heq] at h
    exact ⟨S, c, hS, hc, by exact_mod_cast h⟩
  · rintro ⟨S, c, hS, hc, hcm⟩
    exact (thurstonNormOfHom_le hS hc).trans (by exact_mod_cast hcm)

/-- Property.  A surface that realises the norm is a compact subset of the space with empty
interior, one slice of its product neighbourhood, and no dual surface has smaller complexity. -/
theorem interior_eq_empty_of_thurstonNormOfHom_eq
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {S : Set N} {c : ℕ}
    (h : IsDualSurface φ S) (hc : HasChiMinus S c) (heq : thurstonNormOfHom φ = c) :
    IsCompact S ∧ interior S = ∅ ∧
      ∀ (S' : Set N) (c' : ℕ), IsDualSurface φ S' → HasChiMinus S' c' → c ≤ c' := by
  refine ⟨?_, interior_eq_empty_of_isDualSurface h, fun S' c' hS' hc' => ?_⟩
  · have := ChiMinusSanity.compactSpace_of_hasChiMinus hc
    exact isCompact_iff_compactSpace.2 this
  · have hle := thurstonNormOfHom_le hS' hc'
    rw [heq] at hle
    exact_mod_cast hle

/-- Value.  The trivial class of any space has norm `0`: the empty surface is dual to it. -/
theorem thurstonNormOfHom_one (N : Type u) [TopologicalSpace N] (x₀ : N) :
    thurstonNormOfHom (1 : FundamentalGroup N x₀ →* Multiplicative ℤ) = 0 := by
  have h := thurstonNormOfHom_le (isDualSurface_empty_one N x₀)
    (ChiMinusSanity.hasChiMinus_empty_set N)
  exact le_antisymm (by exact_mod_cast h) bot_le

/-- The slice `{p} × F` of a product is a copy of `F`. -/
def sliceHomeomorph (F : Type u) [TopologicalSpace F] (p : Circle) :
    F ≃ₜ ↥{q : Circle × F | q.1 = p} where
  toFun y := ⟨(p, y), rfl⟩
  invFun q := q.1.2
  left_inv _ := rfl
  right_inv q := Subtype.ext (Prod.ext q.2.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

/-- Property.  On a product `S¹ × F` whose factor `F` is a compact surface of complexity `c`,
the class of the projection to the circle has norm at most `c`. -/
theorem thurstonNormOfHom_fst_le (F : Type u) [TopologicalSpace F] (x₀ : Circle × F) {c : ℕ}
    (hc : HasChiMinus F c) :
    thurstonNormOfHom
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ≤ c :=
  thurstonNormOfHom_le (isDualSurface_slice F x₀ 1)
    (ChiMinusSanity.hasChiMinus_of_homeomorph (sliceHomeomorph F 1) hc)

/-- Value.  On the solid torus `S¹ × D²` the class of the projection has norm `0`: it is dual
to a meridian disc. -/
theorem thurstonNormOfHom_solidTorus (x₀ : Circle × ↥{z : ℂ | ‖z‖ ≤ 1}) :
    thurstonNormOfHom
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 0 :=
  le_antisymm (by exact_mod_cast
    thurstonNormOfHom_fst_le _ x₀ ChiMinusSanity.hasChiMinus_closedDisc) bot_le

/-- Value.  On `S¹ × S²` the class of the projection has norm `0`: it is dual to a sphere. -/
theorem thurstonNormOfHom_circle_prod_sphere
    (x₀ : Circle × ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1}) :
    thurstonNormOfHom
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 0 :=
  le_antisymm (by exact_mod_cast
    thurstonNormOfHom_fst_le _ x₀ ChiMinusSanity.hasChiMinus_sphere) bot_le

/-- Value.  On the 3-torus the class of the projection to the first circle has norm `0`: it
is dual to a torus. -/
theorem thurstonNormOfHom_torus (x₀ : Circle × (Circle × Circle)) :
    thurstonNormOfHom
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 0 :=
  le_antisymm (by exact_mod_cast
    thurstonNormOfHom_fst_le _ x₀ ChiMinusSanity.hasChiMinus_torus) bot_le

/-- Value.  On `S¹ × Σ_g` the class of the projection has norm at most `2 g - 2`. -/
theorem thurstonNormOfHom_circle_prod_standard_le (g : ℕ) (x₀ : Circle × standard g) :
    thurstonNormOfHom
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ≤
        ((2 * g - 2 : ℕ) : ℕ∞) :=
  thurstonNormOfHom_fst_le _ x₀ (ChiMinusSanity.hasChiMinus_standard g)

/-- Property.  In `S¹ × Σ_g` a compact surface dual to the class of the projection to the
circle has a component that is a closed surface of genus at least `g`; so its complexity is at
least `2 g - 2`. -/
theorem le_of_isDualSurface_circle_prod_standard (g : ℕ) (x₀ : Circle × standard g)
    {S : Set (Circle × standard g)} {c : ℕ}
    (hS : IsDualSurface
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) S)
    (hc : HasChiMinus S c) : 2 * g - 2 ≤ c := by
  obtain ⟨f, p, U, h, hU, hp, rfl, hh, hwind⟩ := hS
  obtain ⟨k, C, gs, ns, hopen, hdisj, hcover, htype, rfl⟩ := hc
  obtain ⟨j, hn, hg⟩ := Surface.exists_le_genus_of_fibre g f x₀
    (fun γ => by
      rw [hwind γ]
      rfl) hU hp h hh C gs ns hopen hdisj hcover htype
  have h1 : chiMinusOfType (gs j) (ns j) ≤ ∑ i, chiMinusOfType (gs i) (ns i) :=
    Finset.single_le_sum (f := fun i => chiMinusOfType (gs i) (ns i)) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have h2 : 2 * g - 2 ≤ chiMinusOfType (gs j) (ns j) := by
    unfold chiMinusOfType
    omega
  exact h2.trans h1

/-- Value.  On `S¹ × Σ_g` the class of the projection to the circle has norm `2 g - 2` for
`g ≥ 1` (and `0` for `g = 0`): the fibre `Σ_g` is dual to it, and no dual surface is simpler. -/
theorem thurstonNormOfHom_circle_prod_standard (g : ℕ) (x₀ : Circle × standard g) :
    thurstonNormOfHom
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) =
        ((2 * g - 2 : ℕ) : ℕ∞) := by
  refine le_antisymm (thurstonNormOfHom_circle_prod_standard_le g x₀) ?_
  refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
  exact_mod_cast le_of_isDualSurface_circle_prod_standard g x₀ hS hc

/-- Value.  On `S¹ × Σ_2` the class of the projection has norm `2`. -/
theorem thurstonNormOfHom_circle_prod_standard_two (x₀ : Circle × standard 2) :
    thurstonNormOfHom
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 2 :=
  thurstonNormOfHom_circle_prod_standard 2 x₀

/-- Value.  On `S¹ × Σ_3` the class of the projection has norm `4`. -/
theorem thurstonNormOfHom_circle_prod_standard_three (x₀ : Circle × standard 3) :
    thurstonNormOfHom
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 4 :=
  thurstonNormOfHom_circle_prod_standard 3 x₀

/-- Property.  On `S¹ × Σ_g` the projection class has norm zero exactly for the sphere and the
torus. -/
theorem thurstonNormOfHom_circle_prod_standard_eq_zero_iff (g : ℕ) (x₀ : Circle × standard g) :
    thurstonNormOfHom
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 0 ↔
        g ≤ 1 := by
  rw [thurstonNormOfHom_circle_prod_standard]
  have h : ((2 * g - 2 : ℕ) : ℕ∞) = 0 ↔ 2 * g - 2 = 0 := by exact_mod_cast Iff.rfl
  rw [h]
  omega

/-- Link with `Topology.FibersOverCircle`.  A class that fibres has norm at most the complexity
of the fibre: if `f` is a fibration inducing `φ` and its fibre over `p` is a compact surface of
complexity `c`, then `‖φ‖ ≤ c`. -/
theorem thurstonNormOfHom_le_of_fibration {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (f : C(N, Circle)) (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (p : Circle) {c : ℕ} (hc : HasChiMinus (f ⁻¹' {p}) c) : thurstonNormOfHom φ ≤ c := by
  obtain ⟨e, he⟩ := hf p
  exact thurstonNormOfHom_le (isDualSurface_of_trivialization f p e he hφ) hc

/-- Property.  The norm is symmetric: `‖-φ‖ = ‖φ‖`. -/
theorem thurstonNormOfHom_inv (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    thurstonNormOfHom φ⁻¹ = thurstonNormOfHom φ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
    exact thurstonNormOfHom_le (isDualSurface_inv hS) hc
  · refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
    exact thurstonNormOfHom_le ((isDualSurface_inv_iff φ S).1 hS) hc

/-- Property.  The norm of a multiple: `‖n φ‖ ≤ n ‖φ‖`.  If `S` is dual to `φ`, then `n`
parallel copies of `S` inside a product neighbourhood of `S` are dual to `n φ`. -/
theorem thurstonNormOfHom_pow_le (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (n : ℕ) :
    thurstonNormOfHom (φ ^ n) ≤ n * thurstonNormOfHom φ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, thurstonNormOfHom_one]
    exact bot_le
  by_cases htop : thurstonNormOfHom φ = ⊤
  · rw [htop, ENat.mul_top (by exact_mod_cast hn.ne')]
    exact le_top
  obtain ⟨S, c, hS, hc, heq⟩ := exists_eq_thurstonNormOfHom htop
  rw [heq]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [eq_one_of_isDualSurface_empty hS, one_pow, thurstonNormOfHom_one]
    exact bot_le
  obtain ⟨f, p, U, h, hU, hpU, rfl, hf, hφ⟩ := hS
  obtain ⟨f', q, e, hq, hcls⟩ := Circle.exists_trivialization_zpow_comp f hU hpU h hf hne hn x₀
  obtain ⟨e', he'⟩ := e.exists_preimage_singleton hq
  have hdual : IsDualSurface (φ ^ n) (f' ⁻¹' {q}) :=
    isDualSurface_of_trivialization f' q e' (he' ▸ hq) fun γ => by
      rw [Circle.windingNumber_eq_fundamentalGroupEquiv, hcls γ,
        ← Circle.windingNumber_eq_fundamentalGroupEquiv, hφ γ]
      rfl
  have hfin := Circle.finite_zpow_preimage hn q
  have hchi : HasChiMinus (f' ⁻¹' {q}) (n * c) := by
    have h1 := ChiMinusSanity.hasChiMinus_prod_of_finite
      (D := ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {q})) hc
    rw [Circle.card_zpow_preimage hn q] at h1
    exact ChiMinusSanity.hasChiMinus_of_homeomorph (e.preimageSingletonHomeomorph hq).symm h1
  exact_mod_cast thurstonNormOfHom_le hdual hchi

/-- Property.  The norm of a multiple: `n ‖φ‖ ≤ ‖n φ‖` on a path-connected and locally
path-connected space.  A map to the circle in the class `n φ` is the `n`-th power of a map in
the class `φ`, so a surface dual to `n φ` is the union of `n` surfaces dual to `φ`, one over
each `n`-th root. -/
theorem le_thurstonNormOfHom_pow [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (n : ℕ) :
    n * thurstonNormOfHom φ ≤ thurstonNormOfHom (φ ^ n) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, zero_mul]
    exact bot_le
  refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
  obtain ⟨f, p, U, h, hU, hpU, rfl, hf, hφ⟩ := hS
  obtain ⟨f₁, hpow, hcls, hloc⟩ := Circle.exists_zpow_eq_and_homeomorph f x₀ hn φ
    (fun γ => by
      rw [← Circle.windingNumber_eq_fundamentalGroupEquiv, hφ γ]
      rfl) hU h hf
  -- the fibre over each root is dual to `φ`
  have hdual : ∀ ζ : Circle, ζ ^ n = p → IsDualSurface φ (f₁ ⁻¹' {ζ}) := by
    intro ζ hζ
    obtain ⟨V, h', hV, hζV, hh'⟩ := hloc ζ (hζ ▸ hpU)
    exact ⟨f₁, ζ, V, h', hV, hζV, rfl, hh', fun γ => by
      rw [Circle.windingNumber_eq_fundamentalGroupEquiv, hcls γ]⟩
  -- the fibre of `f` is cut into the fibres of `f₁` over the roots
  have hfin := Circle.finite_zpow_preimage hn p
  have := Fintype.ofFinite ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {p})
  have hmem : ∀ s : ↥(f ⁻¹' {p}), f₁ s ∈ (fun z : Circle => z ^ (n : ℤ)) ⁻¹' {p} := fun s => by
    show f₁ s ^ (n : ℤ) = p
    rw [zpow_natCast, hpow]
    exact s.2
  obtain ⟨cs, hcs, hsum⟩ := ChiMinusSanity.exists_hasChiMinus_preimage hc
    (fun s : ↥(f ⁻¹' {p}) => (⟨f₁ s, hmem s⟩ : ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {p})))
    (Continuous.subtype_mk (f₁.continuous.comp continuous_subtype_val) _)
  have hle : ∀ i : ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {p}),
      thurstonNormOfHom φ ≤ (cs i : ℕ∞) := by
    intro i
    have hi : (i : Circle) ^ n = p := by
      have := i.2
      rwa [Set.mem_preimage, Set.mem_singleton_iff, zpow_natCast] at this
    have hy : ∀ y : ↥(f₁ ⁻¹' {(i : Circle)}), (y : N) ∈ f ⁻¹' {p} := fun y => by
      show f y = p
      rw [← hpow, show f₁ y = i from y.2, hi]
    refine thurstonNormOfHom_le (hdual i hi) (ChiMinusSanity.hasChiMinus_of_homeomorph ?_ (hcs i))
    exact
      { toFun := fun x => ⟨((x : ↥(f ⁻¹' {p})) : N), congrArg Subtype.val x.2⟩
        invFun := fun y => ⟨⟨(y : N), hy y⟩, Subtype.ext y.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val hy) _ }
  calc (n : ℕ∞) * thurstonNormOfHom φ
      = ∑ _i : ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {p}), thurstonNormOfHom φ := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          Circle.card_zpow_preimage hn p, nsmul_eq_mul]
    _ ≤ ∑ i : ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {p}), (cs i : ℕ∞) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = (c : ℕ∞) := by
        rw [← hsum]
        push_cast
        rfl

/-- Property.  The Thurston norm is linear along rays: `‖n φ‖ = n ‖φ‖` on a path-connected and
locally path-connected space. -/
theorem thurstonNormOfHom_pow [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (n : ℕ) :
    thurstonNormOfHom (φ ^ n) = n * thurstonNormOfHom φ :=
  le_antisymm (thurstonNormOfHom_pow_le φ n) (le_thurstonNormOfHom_pow φ n)

/-- Value.  On `S¹ × Σ_g` the `n`-th multiple of the class of the projection to the circle has
norm `n (2 g - 2)`: it is dual to `n` parallel copies of the fibre `Σ_g` and to nothing
simpler. -/
theorem thurstonNormOfHom_circle_prod_standard_pow (g n : ℕ) (x₀ : Circle × standard g) :
    thurstonNormOfHom
      (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ n) =
        ((n * (2 * g - 2) : ℕ) : ℕ∞) := by
  have hpcS : PathConnectedSpace (standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier g)
  have hlpcS : LocallyPathConnectedSpace (standard g) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (standard g)
  have hpcC : PathConnectedSpace Circle := by
    rw [pathConnectedSpace_iff_univ,
      ← Set.range_eq_univ.2 Circle.isAddQuotientCoveringMap_exp.surjective]
    exact isPathConnected_range Circle.exp.continuous
  have hlpcC : LocallyPathConnectedSpace Circle := Circle.locallyPathConnectedSpace
  rw [thurstonNormOfHom_pow, thurstonNormOfHom_circle_prod_standard]
  push_cast
  rfl

/-- Value.  On `S¹ × Σ_2` twice the class of the projection has norm `4`: two parallel copies
of the surface of genus two. -/
theorem thurstonNormOfHom_circle_prod_standard_two_sq (x₀ : Circle × standard 2) :
    thurstonNormOfHom
      (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ 2) = 4 :=
  thurstonNormOfHom_circle_prod_standard_pow 2 2 x₀

/-- Value.  On the circle every nontrivial class has norm `⊤`: a subset of the circle that is
a nonempty compact surface would contain an embedded circle, so it would be the whole circle,
the fibre of a constant map only; and the empty set is dual to the trivial class only. -/
theorem thurstonNormOfHom_circle_eq_top (z : Circle)
    (φ : FundamentalGroup Circle z →* Multiplicative ℤ) (hφ : φ ≠ 1) :
    thurstonNormOfHom φ = ⊤ := by
  rw [thurstonNormOfHom_eq_top_iff]
  rintro S c ⟨f, p, U, -, -, -, hfS, -, hwind⟩ ⟨k, C, g, n, -, -, hcover, htype, -⟩
  apply hφ
  have key : ∀ γ : FundamentalGroup Circle z, FundamentalGroup.map f z γ = 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hS : ∀ a : Circle, a ∉ S := by
        intro a ha
        have hmem : (⟨a, ha⟩ : S) ∈ ⋃ j, C j := hcover ▸ Set.mem_univ _
        obtain ⟨j, -⟩ := Set.mem_iUnion.1 hmem
        exact j.elim0
      exact Circle.map_eq_one_of_forall_ne f p (fun a ha => hS a (hfS ▸ ha)) z
    · have hS : S = Set.univ := (htype ⟨0, hk⟩).eq_univ_of_subset_circle
      refine Circle.map_eq_one_of_forall_eq f p (fun a => ?_) z
      have ha : a ∈ f ⁻¹' {p} := by
        rw [hfS, hS]
        exact Set.mem_univ a
      exact ha
  ext γ
  rw [← hwind γ, key γ, map_one]
  rfl

/-- Value.  The winding number class of the circle has norm `⊤`. -/
theorem thurstonNormOfHom_windingNumber :
    thurstonNormOfHom (Circle.windingNumber (Circle.exp 0)) = ⊤ :=
  thurstonNormOfHom_circle_eq_top _ _ Circle.windingNumber_ne_one

/-! ### Embedded surfaces and the norm on second homology -/

/-- Link with `TopManifold.IsProperSubmanifold`.  A dual surface without boundary is a properly
embedded surface: if every point of `S` has a neighbourhood in `S` homeomorphic to an open
subset of the plane, then `S` is closed in `N` and, around each of its points, flat in a chart
of `N` into `ℝ³`.  The chart comes from the product neighbourhood of the surface. -/
theorem isProperSubmanifold_of_isDualSurface {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    {S : Set N} (h : IsDualSurface φ S)
    (hS : ∀ y : S, ∃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source) :
    TopManifold.IsProperSubmanifold 3 2 S := by
  refine ⟨by norm_num, isClosed_of_isDualSurface h, fun x hx => Or.inl ?_⟩
  obtain ⟨f, p, U, e, hU, hpU, hfS, hf, -⟩ := h
  have hfx : f x = p := by
    rw [← hfS] at hx
    exact hx
  have hxU : x ∈ f ⁻¹' U := by
    show f x ∈ U
    rw [hfx]
    exact hpU
  let c : ↥S × ↥U → N := fun q => (e.symm (q.2, q.1) : N)
  have hc : Topology.IsOpenEmbedding c :=
    ((hU.preimage f.continuous).isOpenEmbedding_subtypeVal).comp
      (e.symm.isOpenEmbedding.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  have hfc : ∀ q : ↥S × ↥U, f (c q) = q.2 := by
    intro q
    have h1 := hf (e.symm (q.2, q.1))
    rw [e.apply_symm_apply] at h1
    exact h1.symm
  have hpre : c ⁻¹' S = Set.univ ×ˢ {(⟨p, hpU⟩ : ↥U)} := by
    ext q
    have hmem : c q ∈ S ↔ f (c q) = p := by
      rw [← hfS]
      rfl
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ, true_and]
    rw [hmem, hfc]
    exact ⟨fun h1 => Subtype.ext h1, fun h1 => congrArg Subtype.val h1⟩
  have hx' : c ((e ⟨x, hxU⟩).2, ⟨p, hpU⟩) = x := by
    have h1 : e ⟨x, hxU⟩ = (⟨p, hpU⟩, (e ⟨x, hxU⟩).2) :=
      Prod.ext (Subtype.ext (by rw [hf]; exact hfx)) rfl
    show ((e.symm (⟨p, hpU⟩, (e ⟨x, hxU⟩).2) : ↥(f ⁻¹' U)) : N) = x
    rw [← h1, e.symm_apply_apply]
  obtain ⟨ψ, hy⟩ := hS (e ⟨x, hxU⟩).2
  obtain ⟨χ, hp', h0⟩ := TopManifold.exists_chart_eq_zero
    ((chartAt (EuclideanSpace ℝ (Fin 1)) p).subtypeRestr
      (s := (⟨U, hU⟩ : TopologicalSpace.Opens Circle)) ⟨⟨p, hpU⟩⟩)
    (p := (⟨p, hpU⟩ : ↥U)) (by simp [OpenPartialHomeomorph.subtypeRestr_source])
  rw [← hx']
  apply TopManifold.HasFlatChartAt.of_isOpenEmbedding hc
  rw [hpre]
  exact TopManifold.hasFlatChartAt_prod_singleton ψ χ hy hp' h0

/-- Link with `Manifold3.thurstonNorm`, the Thurston norm on the second homology group.  A dual
surface without boundary that carries a class `α` of `H₂` is one of the surfaces over which the
norm of `α` is minimised, so its complexity bounds both norms. -/
theorem thurstonNorm_le_of_isDualSurface {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    {S : Set N} {c : ℕ}
    {α : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)}
    (h : IsDualSurface φ S)
    (hS : ∀ y : S, ∃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source)
    (hα : AlgebraicTopology.IsSurfaceClass S α) (hc : HasChiMinus S c) :
    thurstonNorm α ≤ c ∧ thurstonNormOfHom φ ≤ c :=
  ⟨iInf_le_of_le S (iInf_le_of_le c (iInf_le_of_le (isProperSubmanifold_of_isDualSurface h hS)
    (iInf_le_of_le hα (iInf_le _ hc)))), thurstonNormOfHom_le h hc⟩

/-- Link with `Manifold3.thurstonNorm`, the Thurston norm on the second homology group.  In
`S¹ × S²` the sphere `{1} × S²` carries a class `α` of `H₂` and is dual to the class of the
projection to the circle, and the norms of the two classes agree: both are `0`. -/
theorem exists_thurstonNorm_eq_thurstonNormOfHom
    (x₀ : Circle × ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1}) :
    ∃ α, AlgebraicTopology.IsSurfaceClass
        {y : Circle × ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} | y.1 = 1} α ∧
      IsDualSurface
        ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
        {y : Circle × ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} | y.1 = 1} ∧
      thurstonNorm α = thurstonNormOfHom
        ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) := by
  have key : ∀ (A : Set (EuclideanSpace ℝ (Fin 3))),
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = A → ∀ x₀ : Circle × ↥A,
      thurstonNormOfHom
        ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 0 →
      ∃ α, AlgebraicTopology.IsSurfaceClass {y : Circle × ↥A | y.1 = 1} α ∧
        IsDualSurface
          ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
          {y : Circle × ↥A | y.1 = 1} ∧
        thurstonNorm α = thurstonNormOfHom
          ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) := by
    rintro A rfl x₀ h0
    obtain ⟨α, hα⟩ := AlgebraicTopology.exists_isSurfaceClass_singleton_prod_sphere (1 : Circle)
    have hset : ({1} : Set Circle) ×ˢ
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
        {q : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | q.1 = 1} := by
      ext q
      simp
    have hc : HasChiMinus ↥(({1} : Set Circle) ×ˢ
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) 0 :=
      ChiMinusSanity.hasChiMinus_of_isOfType (TopManifold.isOfType_singleton_prod_sphere 1)
    have hnorm : thurstonNorm α = 0 := by
      refine le_antisymm ?_ bot_le
      unfold thurstonNorm
      exact iInf_le_of_le _ (iInf_le_of_le 0 (iInf_le_of_le
        (TopManifold.isProperSubmanifold_singleton_prod_sphere 1)
        (iInf_le_of_le hα (iInf_le_of_le hc le_rfl))))
    rw [hset] at hα
    exact ⟨α, hα, isDualSurface_slice _ x₀ 1, by rw [hnorm, h0]⟩
  exact key _ ChiMinusSanity.sphere_eq x₀ (thurstonNormOfHom_circle_prod_sphere x₀)

/-! ### Poincaré–Lefschetz duality -/

section Homology

open AlgebraicTopology TopManifold Checks.HomologicalDual
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {y₀ : M}

/-- Agreement with duality in homology.  Let `M` be a compact connected oriented smooth 3-manifold,
with or without boundary.  A compact orientable surface `S` is dual to `φ` exactly when it is
properly embedded and, for one of its orientations `ν`, its fundamental class `ζ` goes to
`φ ∩ [M, ∂M]` in `H₂(M, ∂M; ℤ)`.  Here `μ` is a fundamental cycle of `M` and `α` is a cocycle with
the values of `φ` on the loops at the base point. -/
theorem isDualSurface_iff_isProperSubmanifold_and_dual (o : Manifold.Orientation (𝓡∂ 3) M)
    {φ : FundamentalGroup M y₀ →* Multiplicative ℤ} {S : Set M} {c : ℕ} (hS : HasChiMinus S c) :
    IsDualSurface φ S ↔ IsProperSubmanifold 3 2 S ∧
      ∃ (h : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (manifoldBoundary 2 ↥S)
          ((𝓡∂ 3).boundary M))
        (ν : ROrientation ℤ 2 ↥(manifoldBoundary 2 ↥S)ᶜ)
        (ζ : relativeHomology ℤ (Set.univ : Set ↥S) (manifoldBoundary 2 ↥S) (Set.subset_univ _) 2),
        IsRelativeFundamentalClass ν ζ ∧
        ∃ (μ : singularChain M 3) (α : singularCochain M ℤ 1),
          Manifold.IsFundamentalCycle o μ ∧ singularCoboundary ℤ M ℤ 1 α = 0 ∧
          (∀ γ : Path y₀ y₀, α (SingularSimplex.ofPath γ) =
            (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd) ∧
          relChainClass ((𝓡∂ 3).boundary M) 2 (frontCapChain 1 2 3 α μ) =
            (relativeHomology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M))
              (Set.subset_univ _) (Set.subset_univ ((𝓡∂ 3).boundary M)) (Set.mapsTo_univ _ _) h
              2).hom ζ :=
  isDualSurface_iff_isHomologicalDual o hS

/-- Property.  In a compact connected oriented smooth 3-manifold the Thurston norm of `φ` is at most
`m` exactly when some properly embedded surface of complexity at most `m` has the
Poincaré–Lefschetz dual of `φ` as its class in `H₂(M, ∂M; ℤ)`. -/
theorem thurstonNormOfHom_le_iff_dual (o : Manifold.Orientation (𝓡∂ 3) M)
    (φ : FundamentalGroup M y₀ →* Multiplicative ℤ) (m : ℕ) :
    thurstonNormOfHom φ ≤ m ↔
      ∃ (S : Set M) (c : ℕ), IsHomologicalDual o φ S ∧ HasChiMinus S c ∧ c ≤ m := by
  rw [thurstonNormOfHom_le_iff]
  refine exists_congr fun S => exists_congr fun c => and_congr_left fun h => ?_
  exact isDualSurface_iff_isHomologicalDual o h.1

end Homology

end Manifold3.ThurstonNormOfHomSanity
