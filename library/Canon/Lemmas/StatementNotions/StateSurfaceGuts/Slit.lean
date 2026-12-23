/-
Manifolds slit along a surface with boundary, from manifolds cut along the surface in an exterior.
-/
import Canon.Lemmas.StatementNotions.StateSurfaceGuts.FiniteFibreLift
import Canon.Lemmas.StatementNotions.StateSurfaceGuts.HalfTubeAbsorb
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Slit manifolds

A space `S` slit along a subset `F`, such as a surface with boundary, is a manifold with a map to
`S` that has finite fibres, is one-to-one off `F`, and has the boundary for the preimage of `F`.
It is unique.  If an exterior of the boundary curves `T (c, 0)` of `F`, for tubes `T` that meet `F`
in one sheet, is cut along `F`, then the cut manifold also is `S` slit along `F`: the half tubes are
absorbed.

## Main definitions

* `StatementNotions.StateSurfaceGuts.IsSlit`
* `StatementNotions.StateSurfaceGuts.IsTubeCut`

## Main results

* `StatementNotions.StateSurfaceGuts.IsSlit.exists_homeomorph`
* `StatementNotions.StateSurfaceGuts.IsTubeCut.exists_isSlit`
-/

open Set Filter Topology TopManifold

noncomputable section

namespace StatementNotions.StateSurfaceGuts

variable {S X X' C : Type*} [TopologicalSpace S] [T2Space S] [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace X'] [CompactSpace X'] [TopologicalSpace C] [CompactSpace C] {n : ℕ} [NeZero n]
  {F : Set S}

/-- The map `Ψ` exhibits the manifold `X` as the space `S` slit along the subset `F`. -/
structure IsSlit (n : ℕ) [NeZero n] (F : Set S) (Ψ : X → S) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous Ψ
  /-- The map is onto. -/
  surjective : Function.Surjective Ψ
  /-- The fibres are finite. -/
  finite_fibre : ∀ y, (Ψ ⁻¹' {y}).Finite
  /-- The map is one-to-one off the slit. -/
  injOn : InjOn Ψ (Ψ ⁻¹' F)ᶜ
  /-- The boundary lies over the slit. -/
  preimage_eq : Ψ ⁻¹' F = boundary n X

/-- **Slit manifolds are unique.** -/
theorem IsSlit.exists_homeomorph (hX : IsTopologicalManifold n X) (hX' : IsTopologicalManifold n X')
    {Ψ : X → S} {Ψ' : X' → S} (h : IsSlit n F Ψ) (h' : IsSlit n F Ψ')
    (hcon : ∀ x : X, ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsPreconnected (V \ boundary n X))
    (hcon' : ∀ x : X', ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsPreconnected (V \ boundary n X')) :
    ∃ g : X ≃ₜ X', ∀ x, Ψ' (g x) = Ψ x := by
  have := hX.t2Space
  have := hX'.t2Space
  have hd := dense_compl_boundary_of_forall_exists_chart hX.exists_halfSpace_chart
  have hd' := dense_compl_boundary_of_forall_exists_chart hX'.exists_halfSpace_chart
  obtain ⟨g, hg⟩ := exists_lift_of_finite_fibres h'.continuous h'.finite_fibre h'.injOn h.continuous
    hd (fun x hx hF => hx (h.preimage_eq.subset hF)) (fun x _ => h'.surjective _) hcon
  obtain ⟨g', hg'⟩ := exists_lift_of_finite_fibres h.continuous h.finite_fibre h.injOn h'.continuous
    hd' (fun x hx hF => hx (h'.preimage_eq.subset hF)) (fun x _ => h.surjective _) hcon'
  have h1 : ∀ x, g' (g x) = x := by
    refine fun x => congrFun (Continuous.ext_on hd (g'.continuous.comp g.continuous) continuous_id
      fun x hx => ?_) x
    have hx' : Ψ x ∉ F := fun hF => hx (h.preimage_eq.subset hF)
    have e : Ψ (g' (g x)) = Ψ x := (hg' _).trans (hg x)
    exact h.injOn (fun hF => hx' (e ▸ hF)) hx' e
  have h2 : ∀ x, g (g' x) = x := by
    refine fun x => congrFun (Continuous.ext_on hd' (g.continuous.comp g'.continuous) continuous_id
      fun x hx => ?_) x
    have hx' : Ψ' x ∉ F := fun hF => hx (h'.preimage_eq.subset hF)
    have e : Ψ' (g (g' x)) = Ψ' x := (hg _).trans (hg' x)
    exact h'.injOn (fun hF => hx' (e ▸ hF)) hx' e
  exact ⟨⟨⟨g, g', h1, h2⟩, g.continuous, g'.continuous⟩, hg⟩

/-- The map `p` exhibits `X` as the exterior of the tubes `T` cut along `F`, and `A` gives the
coordinates of the annuli to which the boundaries of the tubes open up: `A (c, x)` lies over the
point of the circle over `c` that is the square of the point of the upper half circle over `x`. -/
structure IsTubeCut (n : ℕ) [NeZero n] (F : Set S) (T : C × ℂ → S) (p : X → S)
    (A : C × Icc (-1 : ℝ) 1 → X) : Prop where
  /-- The tubes are continuous. -/
  continuous_tube : Continuous T
  /-- The tubes are injective. -/
  injective_tube : Function.Injective T
  /-- The closed tubes meet the surface in one sheet. -/
  mem_iff : ∀ a, ‖a.2‖ ≤ 1 → (T a ∈ F ↔ a.2 = (‖a.2‖ : ℂ))
  /-- The projection is continuous. -/
  continuous : Continuous p
  /-- The image is the exterior of the tubes. -/
  range_eq : range p = (T '' {a | ‖a.2‖ < 1})ᶜ
  /-- The fibres are finite. -/
  finite_fibre : ∀ y, (p ⁻¹' {y}).Finite
  /-- The projection is one-to-one off the surface. -/
  injOn : InjOn p (p ⁻¹' F)ᶜ
  /-- The part over the surface is closed. -/
  isClosed : IsClosed (p ⁻¹' F)
  /-- The coordinates of the annuli are continuous. -/
  continuous_annulus : Continuous A
  /-- The coordinates of the annuli are injective. -/
  injective_annulus : Function.Injective A
  /-- The annuli lie over the boundaries of the tubes. -/
  apply_annulus : ∀ a, p (A a) = T (a.1, ⟨a.2, √(1 - (a.2 : ℝ) ^ 2)⟩ ^ 2)
  /-- The boundary consists of the part over the surface and the annuli. -/
  boundary_eq : boundary n X = p ⁻¹' F ∪ range A

namespace IsTubeCut

variable {T : C × ℂ → S} {p : X → S} {A : C × Icc (-1 : ℝ) 1 → X}

omit [T2Space S] [CompactSpace X] [CompactSpace C] in
/-- The point of a tube over the square of a point of the half disc lies on the surface exactly if
the latter is real. -/
theorem sq_mem_iff (h : IsTubeCut n F T p A) (c : C) (u : HalfDisc) :
    T (c, u.1 ^ 2) ∈ F ↔ u.1.im = 0 := by
  have h1 : ‖u.1 ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) u.2.2
  rw [h.mem_iff _ h1]
  constructor
  · intro h2
    have him := congrArg Complex.im h2
    have hre := congrArg Complex.re h2
    simp only [Complex.ofReal_im, Complex.ofReal_re] at him hre
    have h3 : u.1.re * u.1.im = 0 := by
      have : (u.1 ^ 2).im = 2 * (u.1.re * u.1.im) := by simp [sq]; ring
      linarith
    rcases mul_eq_zero.1 h3 with h3 | h3
    · have : (u.1 ^ 2).re = -(u.1.im * u.1.im) := by simp [sq, h3]
      nlinarith [norm_nonneg (u.1 ^ 2)]
    · exact h3
  · intro h2
    have h3 : u.1 = (u.1.re : ℂ) := Complex.ext rfl h2
    rw [h3, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

omit [T2Space S] [CompactSpace X] [CompactSpace C] in
/-- The annuli meet the part over the surface in their edges. -/
theorem annulus_mem_iff (h : IsTubeCut n F T p A) (a : C × Icc (-1 : ℝ) 1) :
    A a ∈ p ⁻¹' F ↔ |(a.2 : ℝ)| = 1 := by
  have h0 : (0 : ℝ) ≤ 1 - (a.2 : ℝ) ^ 2 := by nlinarith [a.2.2.1, a.2.2.2]
  let u : HalfDisc := ⟨⟨a.2, √(1 - (a.2 : ℝ) ^ 2)⟩, Real.sqrt_nonneg _, by
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp only
    nlinarith [Real.sq_sqrt h0]⟩
  rw [mem_preimage, h.apply_annulus, h.sq_mem_iff a.1 u, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one,
    sq_abs, one_pow]
  show √(1 - (a.2 : ℝ) ^ 2) = 0 ↔ _
  rw [Real.sqrt_eq_zero h0, sub_eq_zero, eq_comm]

omit [T2Space S] in
/-- The cut exterior is the space slit along the surface, by a map that agrees with the projection
over the surface in the exterior, and over the cores of the tubes has their middle lines. -/
theorem exists_isSlit (hX : IsTopologicalManifold n X) (h : IsTubeCut n F T p A) :
    ∃ Ψ : X → S, IsSlit n F Ψ ∧ Ψ ⁻¹' (T '' {a | a.2 = 0}) = A '' {a | (a.2 : ℝ) = 0} := by
  have := hX.t2Space
  have hAP : ∀ a, A a ∈ p ⁻¹' F → (a.2 : ℝ) ^ 2 = 1 := fun a ha => by
    rw [← sq_abs, (h.annulus_mem_iff a).1 ha, one_pow]
  obtain ⟨q, hq, hqP, hqA, hll, hrr, hlr⟩ := exists_absorb hX h.continuous_annulus
    h.injective_annulus h.isClosed h.boundary_eq hAP
  -- the maps of the two pieces
  let g : C(X ⊕ C × HalfDisc, S) := ⟨Sum.elim p fun a => T (a.1, a.2.1 ^ 2),
    h.continuous.sumElim (h.continuous_tube.comp (by fun_prop))⟩
  have hmix : ∀ x a, q (Sum.inl x) = q (Sum.inr a) → g (Sum.inl x) = g (Sum.inr a) := by
    intro x a hxa
    obtain ⟨h1, rfl⟩ := (hlr x a).1 hxa
    refine (h.apply_annulus _).trans (congrArg (fun w => T (a.1, w ^ 2)) ?_)
    exact Complex.ext rfl (a.2.im_eq_iff.2 h1).symm
  have hfac : Function.FactorsThrough g q := by
    rintro (x | a) (x' | a') he
    · rw [hll x x' he]
    · exact hmix x a' he
    · exact (hmix x' a he.symm).symm
    · rw [hrr a a' he]
  have hquot : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hq
  let Ψ : C(X, S) := hquot.lift g hfac
  have hΨ : ∀ b, Ψ (q b) = g b := fun b => DFunLike.congr_fun (hquot.lift_comp g hfac) b
  have hnorm : ∀ x (a : C × HalfDisc), p x = T (a.1, a.2.1 ^ 2) → ‖a.2.1‖ = 1 := by
    intro x a e
    refine le_antisymm a.2.2.2 (not_lt.1 fun hlt => ?_)
    refine (h.range_eq.subset (mem_range_self x)) ⟨_, ?_, e.symm⟩
    show ‖a.2.1 ^ 2‖ < 1
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
  refine ⟨Ψ, ⟨Ψ.continuous, fun y => ?_, fun y => ?_, ?_, ?_⟩, ?_⟩
  · by_cases hy : y ∈ T '' {a | ‖a.2‖ < 1}
    · obtain ⟨⟨c, w⟩, hw, rfl⟩ := hy
      obtain ⟨u, hu⟩ : ∃ u : HalfDisc, u.1 ^ 2 = w := by
        have hz : (w ^ ((2 : ℕ) : ℂ)⁻¹) ^ 2 = w := Complex.cpow_nat_inv_pow w two_ne_zero
        set z := w ^ ((2 : ℕ) : ℂ)⁻¹
        have hz1 : ‖z‖ ≤ 1 := by
          rw [← sq_le_one_iff₀ (norm_nonneg _), ← norm_pow, hz]
          exact le_of_lt hw
        rcases le_total 0 z.im with h0 | h0
        · exact ⟨⟨z, h0, hz1⟩, hz⟩
        · exact ⟨⟨-z, by simpa using h0, by rwa [norm_neg]⟩, (neg_sq z).trans hz⟩
      exact ⟨q (Sum.inr (c, u)), (hΨ _).trans (congrArg (fun w => T (c, w)) hu)⟩
    · obtain ⟨x, rfl⟩ := h.range_eq.superset hy
      exact ⟨q (Sum.inl x), hΨ _⟩
  · have hR : {a : C × HalfDisc | T (a.1, a.2.1 ^ 2) = y}.Finite := by
      rcases eq_empty_or_nonempty {a : C × HalfDisc | T (a.1, a.2.1 ^ 2) = y} with h0 | ⟨b, hb⟩
      · rw [h0]
        exact finite_empty
      · refine ((finite_singleton b.1).prod ((toFinite {b.2.1, -b.2.1}).preimage
          Subtype.val_injective.injOn)).subset fun a ha => ?_
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injective_tube (ha.trans hb.symm))
        exact ⟨h1, sq_eq_sq_iff_eq_or_eq_neg.1 h2⟩
    refine ((((h.finite_fibre y).image Sum.inl).union (hR.image Sum.inr)).image q).subset
      fun x hx => ?_
    obtain ⟨b, rfl⟩ := hq x
    refine mem_image_of_mem q ?_
    have hb : g b = y := (hΨ b).symm.trans hx
    rcases b with x | a
    · exact Or.inl ⟨x, hb, rfl⟩
    · exact Or.inr ⟨a, hb, rfl⟩
  · intro x hx x' hx' e
    obtain ⟨b, rfl⟩ := hq x
    obtain ⟨b', rfl⟩ := hq x'
    rw [hΨ, hΨ] at e
    have hb : g b ∉ F := fun hF => hx (show Ψ (q b) ∈ F by rwa [hΨ])
    have hmix' : ∀ x a, g (Sum.inl x) = g (Sum.inr a) → g (Sum.inl x) ∉ F →
        q (Sum.inl x) = q (Sum.inr a) := by
      intro x a e hF
      have h1 := hnorm x a e
      have h2 : p (A (a.1, a.2.re)) = p x := by
        refine ((h.apply_annulus _).trans (congrArg (fun w => T (a.1, w ^ 2)) ?_)).trans e.symm
        exact Complex.ext rfl (a.2.im_eq_iff.2 h1).symm
      have hF' : p x ∉ F := hF
      exact (hlr x a).2 ⟨h1, h.injOn hF' (fun h' => hF' (h2 ▸ h')) h2.symm⟩
    rcases b with x | a <;> rcases b' with x' | a'
    · exact congrArg (fun x => q (Sum.inl x)) (h.injOn hb (fun hF => hb (e ▸ hF)) e)
    · exact hmix' x a' e hb
    · exact (hmix' x' a e.symm (e ▸ hb)).symm
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injective_tube e)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · rw [show a = a' from Prod.ext h1 (Subtype.ext h3)]
      · refine absurd ((h.sq_mem_iff a.1 a.2).2 ?_) hb
        have := congrArg Complex.im h3
        rw [Complex.neg_im] at this
        linarith [a.2.2.1, a'.2.2.1]
  · refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨b, rfl⟩ := hq x
      have hb : g b ∈ F := hΨ b ▸ hx
      rcases b with x | a
      · rw [hqP x hb]
        exact h.boundary_eq.superset (Or.inl hb)
      · have h1 : a.2 = HalfDisc.ofReal a.2.re :=
          Subtype.ext (Complex.ext rfl ((h.sq_mem_iff a.1 a.2).1 hb))
        rw [show a = (a.1, HalfDisc.ofReal a.2.re) from Prod.ext rfl h1, hqA (a.1, a.2.re)]
        exact h.boundary_eq.superset (Or.inr (mem_range_self _))
    · show Ψ x ∈ F
      rcases h.boundary_eq.subset hx with hx | ⟨a, rfl⟩
      · rw [← hqP x hx, hΨ]
        exact hx
      · rw [← hqA, hΨ]
        exact (h.sq_mem_iff _ _).2 (Complex.ofReal_im _)
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨⟨c, w⟩, hw, hx⟩
      obtain rfl : w = 0 := hw
      obtain ⟨b, rfl⟩ := hq x
      rw [hΨ] at hx
      rcases b with x | a
      · exact absurd ⟨(c, 0), by simp, hx⟩ (h.range_eq.subset (mem_range_self x))
      · obtain ⟨rfl, h1⟩ := Prod.ext_iff.1 (h.injective_tube hx)
        have h2 : a.2.1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1.symm
        refine ⟨(a.1, ⟨0, by norm_num⟩), rfl, ?_⟩
        rw [← hqA]
        exact congrArg (fun u => q (Sum.inr (a.1, u))) (Subtype.ext (h2 ▸ Complex.ofReal_zero))
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨(a.1, 0), rfl, ?_⟩
      rw [← hqA, hΨ]
      show _ = T (a.1, ((a.2 : ℝ) : ℂ) ^ 2)
      rw [show (a.2 : ℝ) = 0 from ha, Complex.ofReal_zero, zero_pow two_ne_zero]

end IsTubeCut

end StatementNotions.StateSurfaceGuts
