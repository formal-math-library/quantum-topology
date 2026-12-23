/-
Compactly supported families of maps of the pants times the circle extend to isotopies.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CableCore
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.RoundPush

/-!
# Supported families on the pants

A family of bijections of the lifted pants times the circle, periodic in the angle and the
identity over the points off a compact set of the pants, gives an isotopy of the manifold.

## Main results

* `Manifold3.SeifertBlocks.exists_isotopic_of_family`
-/

open Set Function Topology unitInterval
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- **Supported families on the pants.** A family `F` of bijections of the lifted pants times the
circle that starts at the identity, commutes with the periods and fixes the points off a compact
set `K` of the pants gives an isotopy of the manifold that is `F 1` on the pants. -/
theorem exists_isotopic_of_family {F : I → ℝ × ℂ → ℝ × ℂ}
    (hF : ContinuousOn (fun q : I × (ℝ × ℂ) => F q.1 q.2) (univ ×ˢ (univ ×ˢ domain)))
    (hb : ∀ t, BijOn (F t) (univ ×ˢ domain) (univ ×ˢ domain))
    (hper : ∀ t φ, ∀ z ∈ domain, ∀ k : ℤ,
      F t (φ + k * (2 * π), z) = ((F t (φ, z)).1 + k * (2 * π), (F t (φ, z)).2))
    (h0 : ∀ φ, ∀ z ∈ domain, F 0 (φ, z) = (φ, z)) {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ domain) (hid : ∀ t φ, ∀ z ∈ domain, z ∉ K → F t (φ, z) = (φ, z)) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      (∀ φ, ∀ z ∈ domain, k (B.pants (φ, z)) = B.pants (F 1 (φ, z))) ∧
      ∀ y ∉ B.pants '' (univ ×ˢ K), k y = y := by
  have hm : ∀ (t : I) (φ : ℝ) (z : domain), (φ, (z : ℂ)) ∈ (univ : Set ℝ) ×ˢ domain :=
    fun _ _ z => ⟨mem_univ _, z.2⟩
  let step : I × (Circle × domain) → Circle × domain := fun q =>
    (Circle.exp (F q.1 (Complex.arg (q.2.1 : ℂ), (q.2.2 : ℂ))).1,
      ⟨(F q.1 (Complex.arg (q.2.1 : ℂ), (q.2.2 : ℂ))).2, ((hb q.1).mapsTo (hm q.1 _ q.2.2)).2⟩)
  have hshift : ∀ t (φ φ' : ℝ) (z : ℂ), z ∈ domain → Circle.exp φ = Circle.exp φ' →
      (Circle.exp (F t (φ, z)).1, (F t (φ, z)).2) = (Circle.exp (F t (φ', z)).1, (F t (φ', z)).2) :=
    fun t φ φ' z hz h => by
      obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 h
      rw [hper t φ' z hz k, Circle.exp_add]
      simp
  have hstep : ∀ t φ (z : domain), ((step (t, (Circle.exp φ, z))).1,
      ((step (t, (Circle.exp φ, z))).2 : ℂ)) = (Circle.exp (F t (φ, z)).1, (F t (φ, z)).2) :=
    fun t φ z => hshift t _ φ z z.2 (Circle.exp_arg _)
  have hc : Continuous step := by
    have hl : Continuous fun p : ℝ × (I × domain) =>
        ((Circle.exp (F p.2.1 (p.1, (p.2.2 : ℂ))).1, (F p.2.1 (p.1, (p.2.2 : ℂ))).2) :
          Circle × ℂ) := by
      have h : Continuous fun p : ℝ × (I × domain) => F p.2.1 (p.1, (p.2.2 : ℂ)) :=
        hF.comp_continuous (f := fun p : ℝ × (I × domain) => (p.2.1, (p.1, (p.2.2 : ℂ))))
          (by fun_prop) fun p => ⟨mem_univ _, mem_univ _, p.2.2.2⟩
      exact (Circle.exp.continuous.comp h.fst).prodMk h.snd
    have h := continuous_periodic_comp_arg hl fun φ φ' z h => hshift z.1 φ φ' _ z.2.2 h
    have h' : Continuous fun q : I × (Circle × domain) =>
        ((Circle.exp (F q.1 (Complex.arg (q.2.1 : ℂ), (q.2.2 : ℂ))).1,
          (F q.1 (Complex.arg (q.2.1 : ℂ), (q.2.2 : ℂ))).2) : Circle × ℂ) :=
      h.comp (f := fun q : I × (Circle × domain) => (q.2.1, (q.1, q.2.2))) (by fun_prop)
    exact h'.fst.prodMk (h'.snd.subtype_mk _)
  have hbij : ∀ t, Bijective fun x => step (t, x) := by
    intro t
    constructor
    · rintro ⟨c, z⟩ ⟨c', z'⟩ h
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective c
      obtain ⟨φ', rfl⟩ := Circle.exp_surjective c'
      dsimp only at h
      have h' := congrArg (fun x : Circle × domain => (x.1, (x.2 : ℂ))) h
      simp only [hstep, Prod.mk.injEq] at h'
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h'.1
      have he : F t (φ, z) = F t (φ' + k * (2 * π), z') := by
        rw [hper t φ' z' z'.2 k]
        exact Prod.ext hk h'.2
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hb t).injOn (hm t _ z) (hm t _ z') he)
      dsimp only at h1 h2
      refine Prod.ext ?_ (Subtype.ext h2)
      rw [h1, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    · rintro ⟨c, z⟩
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective c
      obtain ⟨⟨φ', z'⟩, ⟨-, hz'⟩, h⟩ := (hb t).surjOn (hm t φ z)
      refine ⟨(Circle.exp φ', ⟨z', hz'⟩), ?_⟩
      have h' := hstep t φ' ⟨z', hz'⟩
      rw [h, Prod.mk.injEq] at h'
      exact Prod.ext h'.1 (Subtype.ext h'.2)
  have hfix : ∀ t φ (z : domain), F t (φ, z) = (φ, (z : ℂ)) →
      step (t, (Circle.exp φ, z)) = (Circle.exp φ, z) := fun t φ z h => by
    have h' := hstep t φ z
    rw [h, Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (Subtype.ext h'.2)
  have h0' : ∀ x, step (0, x) = x := fun ⟨c, z⟩ => by
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective c
    exact hfix 0 φ z (h0 φ z z.2)
  have hK' : IsCompact ((univ : Set Circle) ×ˢ ((↑) ⁻¹' K : Set domain)) :=
    isCompact_univ.prod (IsInducing.subtypeVal.isCompact_preimage' hK
      (by simpa [Subtype.range_coe] using hKd))
  have hid' : ∀ t, ∀ x ∉ (univ : Set Circle) ×ˢ ((↑) ⁻¹' K : Set domain), step (t, x) = x :=
    fun t ⟨c, z⟩ hx => by
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective c
      exact hfix t φ z (hid t φ z z.2 fun h => hx ⟨mem_univ _, h⟩)
  obtain ⟨k, hk, hke, hko⟩ := SeifertIsotopy.exists_isotopicThrough_of_supported
    B.isOpenEmbedding_pants hc hbij h0' hK' hid'
  refine ⟨k, hk, fun φ z hz => ?_, fun y hy => hko y ?_⟩
  · have h := hke (Circle.exp φ, ⟨z, hz⟩)
    dsimp only at h
    rw [B.pants_arg_exp φ hz] at h
    rw [h]
    have h' := hstep 1 φ ⟨z, hz⟩
    rw [Prod.mk.injEq] at h'
    rw [h'.1, h'.2, B.pants_arg_exp _ ((hb 1).mapsTo (hm 1 φ ⟨z, hz⟩)).2]
  · rintro ⟨⟨c, z⟩, ⟨-, hz⟩, rfl⟩
    exact hy ⟨(Complex.arg (c : ℂ), (z : ℂ)), ⟨mem_univ _, hz⟩, rfl⟩

end Manifold3.SeifertBlocks

end
