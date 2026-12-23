/-
Smooth vectors in the bands of the ribbons of a moving ribbon diagram over a surface.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.BandField
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.FreeEndFamily
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Slab

/-!
# Vectors in the bands of a moving ribbon diagram

A ribbon of a smooth family of ribbon diagrams over a surface has smooth vectors in its band: they
form positive frames with the direction and the normal, run along the bases of the coupons at which
the ribbon is attached, and are the framing vectors of the objects near the free ends.

## Main results

* `Links5.SurfaceSkein.exists_endBand`: the vectors near an end.
* `Links5.SurfaceSkein.exists_ribbonBand`: the vectors along the whole ribbon.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Function Filter
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject)
open FurtherNotions FurtherNotions.SurfaceDeformation FurtherNotions.RibbonGraphB.SurfaceDiagram
open RibbonGraphB (SurfaceDiagram IsOrientedAtlas spaceDeriv level outward det3 legSign)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}
  {Γ : RibbonGraphB} {x : Γ.Colouring C} {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ}
  {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

variable (γ ν κ X Y) in
/-- The vectors `β` at the time `t` are good at the end `b` of a ribbon: they form a positive frame
with the direction and the normal there, run along the base of the coupon if the ribbon is attached
to one, and are the framing vectors of the point of the object if the end is free. -/
structure IsEndBand (b : Fin Γ.ribbons × Bool) (β : ℝ → (ℝ × ℝ) × ℝ) (t : ℝ) : Prop where
  det3_pos : 0 < det3 (outward (Γ.dir b.1) • spaceDeriv (fun s => γ b.1 (t, s)) (level b.2) 1)
    (triple (β (level b.2))) (ν b.1 (t, level b.2))
  leg (ℓ : Γ.Leg) (hℓ : Γ.legEnd ℓ = b) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1)
    (h : γ b.1 (t, level b.2) = κ ℓ.coupon (t, y, level ℓ.top)) : triple (β (level b.2)) =
      spaceDeriv (fun q => κ ℓ.coupon (t, q)) (y, level ℓ.top) (-legSign Γ ℓ, 0)
  bottom (hb : Γ.IsFree b) (i : Fin X.size) (hi : γ b.1 (t, level b.2) = ((X.point i).proj, 0)) :
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), β s = ((X.point i).2, 0)
  top (hb : Γ.IsFree b) (i : Fin Y.size) (hi : γ b.1 (t, level b.2) = ((Y.point i).proj, 1)) :
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), β s = ((Y.point i).2, 0)

/-- **Smooth vectors in the band near an end** of a ribbon of a moving diagram. -/
theorem exists_endBand (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y),
      S.data = dataAt x γ ν κ t) {b : Fin Γ.ribbons × Bool} (hb : Γ.annular b.1 = false) :
    ∃ (O : Set (ℝ × ℝ)) (β : ℝ × ℝ → (ℝ × ℝ) × ℝ), IsOpen O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun p =>
        (⟨γ b.1 p, β p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) O ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (t, level b.2) ∈ O ∧ IsEndBand X Y γ ν κ b (fun s => β (t, s)) t := by
  by_cases hfree : Γ.IsFree b
  · obtain ⟨O, β, hO, hβ, h⟩ := exists_freeEnd hs hS hfree
    exact ⟨O, β, hO, hβ, fun t _ => ⟨(h t).1, (h t).2.1, fun ℓ hℓ =>
      absurd (hℓ ▸ Γ.legEnd_mem ℓ) (hfree.2 _ _), fun _ => (h t).2.2.1, fun _ => (h t).2.2.2⟩⟩
  · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, Γ.legEnd ℓ = b := by
      by_contra! h
      exact hfree ⟨hb, fun c top hbc => (Γ.exists_legEnd_eq hbc).elim fun i => h ⟨c, top, i⟩⟩
    obtain ⟨O, β, X', k, hO, hβ, h⟩ := exists_leg hs hS ℓ
    have hplace : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
        γ (Γ.legEnd ℓ).1 (t, level (Γ.legEnd ℓ).2) = κ ℓ.coupon (t, y, level ℓ.top) → y = X' t :=
      fun t ht y hy hyγ => by
        obtain ⟨-, -, -, h1, h2, -⟩ := h t ht
        exact injOn_base (ofData _ (hS t)) ℓ.coupon ℓ.top hy h1 (hyγ.symm.trans h2)
    refine ⟨O, β, hO, hβ, fun t ht => ⟨(h t ht).1, ?_, fun ℓ' hℓ y hy hyγ => ?_, fun h => absurd h
      hfree, fun h => absurd h hfree⟩⟩
    · obtain ⟨y, hy, h1, -, h2⟩ := (ofData _ (hS t)).exists_isSurfaceLegAt (Γ.legEnd_mem ℓ)
      obtain rfl := hplace t ht y hy h1
      obtain ⟨-, -, -, -, -, h3, a, ha, h4⟩ := h t ht
      have h5 : legSign Γ ℓ * legSign Γ ℓ = 1 := RibbonGraphB.legSign_mul_self Γ ℓ
      have key : ∀ (u v n : ℝ × ℝ × ℝ) (l k : ℝ), l * l = 1 →
          det3 ((l * a) • (k • u + (1 : ℝ) • v)) (-l • u + (0 : ℝ) • v) n = a * det3 u v n := by
        intro u v n l k hl
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination (a * (u.1 * (v.2.1 * n.2.2 - v.2.2 * n.2.1) -
          u.2.1 * (v.1 * n.2.2 - v.2.2 * n.1) + u.2.2 * (v.1 * n.2.1 - v.2.1 * n.1))) * hl
      rw [h3, h4, RibbonGraphB.spaceDeriv_apply_eq_add _ _ (k t, 1),
        RibbonGraphB.spaceDeriv_apply_eq_add _ _ (-legSign Γ ℓ, 0), key _ _ _ _ _ h5]
      exact mul_pos ha h2
    · obtain rfl := Γ.legEnd_injective hℓ
      obtain rfl := hplace t ht y hy hyγ
      exact (h t ht).2.2.2.2.2.1

/-- **Smooth vectors in the band of a ribbon of a moving diagram.** -/
theorem exists_ribbonBand (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y),
      S.data = dataAt x γ ν κ t) (r : Fin Γ.ribbons) :
    ∃ v : ℝ × ℝ → (ℝ × ℝ) × ℝ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun p =>
        (⟨γ r p, v p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) ∧
      (Γ.annular r = true → ∀ p, v (p + (0, 1)) = v p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) 1,
          0 < det3 (outward (Γ.dir r) • spaceDeriv (fun s => γ r (t, s)) s 1) (triple (v (t, s)))
            (ν r (t, s))) ∧
        (Γ.annular r = false → ∀ e, IsEndBand X Y γ ν κ (r, e) (fun s => v (t, s)) t) := by
  obtain ⟨T, hT, hT'⟩ := exists_direction hs r
  have hN := (contMDiff_normal_of_family hs r).continuous
  have hγ := contMDiff_strand hs r
  have hi : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![triple (T (t, s)), triple (triple.symm (ν r (t, s)))] := fun t s h => by
    have h1 := (LinearIndependent.pair_smul_smul_iff (u := outward (Γ.dir r)) (v := 1)
      (IsUnit.mk0 _ (by cases Γ.dir r <;> simp [outward])) isUnit_one).2
      ((ofData _ (hS t)).framing_independent r s h)
    rw [hT', triple.apply_symm_apply]
    rwa [one_smul] at h1
  cases hr : Γ.annular r
  · choose O β hO hβ h using fun e => exists_endBand hs hS (b := (r, e)) hr
    obtain ⟨v, hv, hv', δ, hδ, hvβ⟩ := exists_band hγ hT hN (fun p hp => hi p.1 p.2 hp.2) hO
      (fun e t ht => (h e t ht).1) hβ fun e t ht => by
        rw [hT', triple.apply_symm_apply]
        exact (h e t ht).2.det3_pos
    refine ⟨v, hv, by simp, fun t ht => ⟨fun s hs => ?_, fun _ e => ?_⟩⟩
    · have := hv' (t, s) ⟨ht, hs⟩
      rwa [hT', triple.apply_symm_apply] at this
    · have h1 := (h e t ht).2
      have h2 : v (t, level e) = β e (t, level e) := hvβ e t ht _ (by simpa using hδ.le)
      have h3 : ∀ᶠ s in 𝓝[Icc 0 1] (level e), v (t, s) = β e (t, s) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (level e) hδ)] with s hs
        exact hvβ e t ht s (le_of_lt (by simpa [Real.dist_eq] using hs))
      exact
        { det3_pos := by
            simp only [h2]
            exact h1.det3_pos
          leg := fun ℓ hℓ y hy hyγ => by
            simp only [h2]
            exact h1.leg ℓ hℓ y hy hyγ
          bottom := fun hb i hi => h3.mp ((h1.bottom hb i hi).mono fun s hs hs' => hs'.trans hs)
          top := fun hb i hi => h3.mp ((h1.top hb i hi).mono fun s hs hs' => hs'.trans hs) }
  · have hper : ∀ t s, ∀ n : ℤ, γ r (t, s + n) = γ r (t, s) ∧ ν r (t, s + n) = ν r (t, s) ∧
        T (t, s + n) = T (t, s) := fun t s n => by
      obtain ⟨h1, h2, -⟩ := (ofData _ (hS t)).annular_add_int (r := r) hr s n
      refine ⟨h1, h2, triple.injective ?_⟩
      rw [hT', hT']
      exact congrArg _ ((ofData _ (hS t)).spaceDeriv_add_int (r := r) hr s n)
    have hper' : ∀ p : ℝ × ℝ, p + (0, 1) = (p.1, p.2 + ((1 : ℤ) : ℝ)) := fun p =>
      Prod.ext (add_zero _) (by simp)
    have hi' : ∀ p, LinearIndependent ℝ ![triple (T p), triple (triple.symm (ν r p))] := fun p => by
      have h1 := hi p.1 (Int.fract p.2) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      obtain ⟨-, h2, h3⟩ := hper p.1 (Int.fract p.2) ⌊p.2⌋
      rw [Int.fract_add_floor] at h2 h3
      rwa [← h2, ← h3] at h1
    obtain ⟨v, hv, hv', hvp⟩ := exists_band_periodic hγ hT hN hi'
      (fun p => by rw [hper', (hper p.1 p.2 1).1]) (fun p => by rw [hper', (hper p.1 p.2 1).2.2])
      fun p => by rw [hper', (hper p.1 p.2 1).2.1]
    refine ⟨v, hv, fun _ => hvp, fun t ht => ⟨fun s hs => ?_, by simp⟩⟩
    have := hv' (t, s)
    rwa [hT', triple.apply_symm_apply] at this

end Links5.SurfaceSkein

end
