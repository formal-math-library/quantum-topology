/-
Crossings of a closed curve with a fibre of a circle-valued map, and the geometric intersection
number.
-/
import Canon.Lemmas.Surface.TorusEvenDegree
import Canon.Lemmas.Surface.TouchingPoint

/-!
# Crossings of a fibre and the geometric intersection number

Let `α` be a subset of a Hausdorff space which is locally a line of the plane and which is the
fibre over `1` of a map `f` to the circle whose imaginary part takes both signs near each point
of `α`: the collapse of a collar of a smooth multicurve.  A closed curve *crosses* `α` at a
common point if the imaginary part of `f` takes both signs along the curve near the point.

The number of crossings of a closed curve has the parity of the degree of `f` along the curve
(`Surface.TorusEven.even_ncard_add_degree`), and this degree does not change under an isotopy.
In minimal position every common point is a crossing
(`Surface.sign_changes_of_encard_inter_eq_geometricIntersection`).  So every count of crossings
has the parity of the geometric intersection number.

## Main results

* `Surface.degree_comp_eq_of_isotopy`: the degree of a circle-valued map along a closed curve
  does not change when the curve is moved by an isotopy of the space.
* `Surface.even_ncard_inter_add_of_geometricIntersection`: the number of points in which an
  injective closed curve crosses `α` has the parity of the geometric intersection number of
  `α` and the curve.
-/

open Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The degree of a circle-valued map along a closed curve does not change when the curve is
moved by an isotopy of the space. -/
theorem degree_comp_eq_of_isotopy (f : C(X, Circle)) (γ : C(Circle, X))
    (h : unitInterval → X ≃ₜ X) (hc : Continuous fun p : unitInterval × X => h p.1 p.2)
    (h0 : h 0 = Homeomorph.refl X) :
    Circle.degree (f.comp γ) =
      Circle.degree (f.comp (((h 1 : X ≃ₜ X) : C(X, X)).comp γ)) := by
  refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => f (h q.1 (γ q.2)), ?_⟩, ?_, ?_⟩⟩
  · exact f.continuous.comp
      (hc.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))
  · intro ζ
    simp [h0]
  · intro ζ
    simp

/-- **Crossings and the geometric intersection number.**  Let `α` be locally a line and the
fibre over `1` of a map `f` to the circle whose imaginary part takes both signs near every point
of `α`.  If an injective closed curve `γ` meets `α` in finitely many points and crosses it at
each of them, then the number of these points has the parity of the geometric intersection
number of `α` and the curve. -/
theorem even_ncard_inter_add_of_geometricIntersection [T2Space X] {α : Set X}
    (hflat : ∀ p ∈ α, MarkedSurface.PlanarAt α p {z | z.im = 0})
    {f : C(X, Circle)} (hone : α = f ⁻¹' {1})
    (hsign : ∀ p ∈ α, ∀ U ∈ 𝓝 p,
      (∃ x ∈ U, 0 < ((f x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((f x : Circle) : ℂ).im < 0)
    {γ : C(Circle, X)} (hγ : Function.Injective γ) (hfin : (α ∩ range γ).Finite)
    (hcross : ∀ ζ, γ ζ ∈ α → ∀ U ∈ 𝓝 ζ,
      (∃ x ∈ U, 0 < ((f (γ x) : Circle) : ℂ).im) ∧
        ∃ x ∈ U, ((f (γ x) : Circle) : ℂ).im < 0)
    {n : ℕ} (hn : geometricIntersection α (range γ) = n) :
    Even ((α ∩ range γ).ncard + n) := by
  -- the count along a curve is the count of the parameters sent to `1`
  have hcount : ∀ δ : C(Circle, X), Function.Injective δ →
      α ∩ range δ = δ '' {ζ | (f.comp δ) ζ = 1} := by
    intro δ _
    ext x
    constructor
    · rintro ⟨hx, ζ, rfl⟩
      rw [hone] at hx
      exact ⟨ζ, hx, rfl⟩
    · rintro ⟨ζ, hζ, rfl⟩
      exact ⟨by rw [hone]; exact hζ, mem_range_self ζ⟩
  have hpar : ∀ δ : C(Circle, X), Function.Injective δ → (α ∩ range δ).Finite →
      (∀ ζ, δ ζ ∈ α → ∀ U ∈ 𝓝 ζ,
        (∃ x ∈ U, 0 < ((f (δ x) : Circle) : ℂ).im) ∧
          ∃ x ∈ U, ((f (δ x) : Circle) : ℂ).im < 0) →
      Even (((α ∩ range δ).ncard : ℤ) + Circle.degree (f.comp δ)) := by
    intro δ hδ hfinδ hcrossδ
    have hZ : {ζ | (f.comp δ) ζ = 1}.Finite :=
      Finite.of_finite_image (hcount δ hδ ▸ hfinδ) hδ.injOn
    have := TorusEven.even_ncard_add_degree (g := f.comp δ) hZ fun ζ hζ U hU =>
      hcrossδ ζ (by rw [hone]; exact hζ) U hU
    rwa [hcount δ hδ, ncard_image_of_injective _ hδ]
  -- a copy of the curve in minimal position
  obtain ⟨β', hβ', hcard⟩ := exists_isotopic_encard_inter_eq α (range γ)
  obtain ⟨h, hc, h0, -, h1⟩ := id hβ'
  set γ' : C(Circle, X) := ((h 1 : X ≃ₜ X) : C(X, X)).comp γ with hγ'
  have hrange : range γ' = β' := by
    rw [← h1, ← range_comp]
    rfl
  have hγ'inj : Function.Injective γ' := (h 1).injective.comp hγ
  rw [← hrange, hn] at hcard
  have hfin' : (α ∩ range γ').Finite := finite_of_encard_eq_coe hcard
  have hmin : (α ∩ range γ').encard = geometricIntersection α (range γ') := by
    rw [hcard, hrange, ← geometricIntersection_congr_right α hβ', hn]
  have hncard : (α ∩ range γ').ncard = n := by
    rw [ncard, hcard]
    rfl
  -- in minimal position every common point is a crossing
  have hopen : IsOpen {x | 0 < ((f x : Circle) : ℂ).re} :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp f.continuous))
  have hzero : ∀ x ∈ {x | 0 < ((f x : Circle) : ℂ).re},
      x ∈ α ↔ ((f x : Circle) : ℂ).im = 0 := by
    intro x hre
    rw [hone]
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      rw [hx]
      simp
    · intro him
      have hnorm := Circle.normSq_coe (f x)
      rw [Complex.normSq_apply, him] at hnorm
      have hre' : 0 < ((f x : Circle) : ℂ).re := hre
      have hre1 : ((f x : Circle) : ℂ).re = 1 := by nlinarith
      exact Circle.ext (Complex.ext (by simpa using hre1) (by simpa using him))
  have hcross' : ∀ ζ, γ' ζ ∈ α → ∀ U ∈ 𝓝 ζ,
      (∃ x ∈ U, 0 < ((f (γ' x) : Circle) : ℂ).im) ∧
        ∃ x ∈ U, ((f (γ' x) : Circle) : ℂ).im < 0 :=
    fun ζ hζ => sign_changes_of_encard_inter_eq_geometricIntersection hγ'inj hfin' hmin
      (hflat _ hζ) (σ := fun x => ((f x : Circle) : ℂ).im)
      (hopen.mem_nhds (by
        have h1 : f (γ' ζ) = 1 := by rw [hone] at hζ; exact hζ
        change 0 < ((f (γ' ζ) : Circle) : ℂ).re
        rw [h1]
        simp))
      (Complex.continuous_im.comp (continuous_subtype_val.comp f.continuous)).continuousOn
      hzero (hsign _ hζ)
  have e1 := hpar γ hγ hfin hcross
  have e2 := hpar γ' hγ'inj hfin' hcross'
  rw [hncard, ← degree_comp_eq_of_isotopy f γ h hc h0] at e2
  have e3 : Even (((α ∩ range γ).ncard : ℤ) + (n : ℤ)) := by
    have := e1.add e2
    rcases this with ⟨k, hk⟩
    exact ⟨k - Circle.degree (f.comp γ), by linarith⟩
  exact_mod_cast e3

end Surface
