/-
The linking of the cores of two bands, read off a continuous loop on one of them.
-/
import Canon.Lemmas.Knot.LoopLinking
import Canon.Lemmas.Skein.EdgeLinking

/-!
# The linking of two bands and a loop on one of them

Two bands of a family of bands in Euclidean 3-space have a linking number, the Gauss linking
integral of their cores divided by `4π`.  It can be read off maps that are only continuous: let
the one band be swept out by a second family of one band `u`, and the other by an embedded
annulus `β`, a continuous injective map of `Circle × [-1, 1]`.  Then the linking number of the
two bands is, up to sign, the linking number of the edge of `u` with the boundary circle of `β`,
a continuous loop (`Knot.loopLinking`).

* `Skein.IsBandFamily.exists_gaussLinking_core_eq_loopLinking`: the statement.
-/

open Set

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective)

open GaussLinking

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The edge `x ↦ u 0 (x / 2π, 1)` of a band, with period `2π`. -/
theorem IsBandFamily.contDiff_edge_two_pi {u : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u) :
    ContDiff ℝ 1 fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1) :=
  ((hu.contDiff 0).comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)).of_le
    (by exact_mod_cast le_top)

/-- The edge `x ↦ u 0 (x / 2π, 1)` of a band has period `2π`. -/
theorem IsBandFamily.periodic_edge_two_pi {u : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u) :
    Function.Periodic (fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1)) (2 * Real.pi) := by
  intro x
  have e : (2 * Real.pi)⁻¹ * (x + 2 * Real.pi) = (2 * Real.pi)⁻¹ * x + 1 := by
    have : (2 * Real.pi) ≠ 0 := by positivity
    field_simp
  show u 0 ((2 * Real.pi)⁻¹ * (x + 2 * Real.pi), 1) = u 0 ((2 * Real.pi)⁻¹ * x, 1)
  rw [e, hu.2.1 0]

/-- **The linking of two bands from a loop.**  Let `k₀ ≠ j₀` be two bands of a family of bands
`b` in Euclidean 3-space.  Let the band `j₀` be swept out by a family `u` of one band, with edge
`K : x ↦ u 0 (x / 2π, 1)`, and let the band `k₀` be the image of a continuous injective map `β`
of the annulus `Circle × [-1, 1]`.  Let `ℓ` be the boundary circle `ζ ↦ β (ζ, 1)`, a continuous
loop in the complement of `K`.  Then the Gauss linking integral of the cores of the two bands is
`4π` times the linking number of `K` with `ℓ`, up to sign. -/
theorem IsBandFamily.exists_gaussLinking_core_eq_loopLinking
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) {k₀ j₀ : Fin n} (hkj : k₀ ≠ j₀)
    {u : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u) (hZ : band u 0 = band b j₀)
    (β : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) (hβ : Function.Injective β)
    (hr : range β = band b k₀)
    (ℓ : C(Circle, ↥(range fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ))
    (hℓ : ∀ ζ : Circle, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) =
      β (ζ, ⟨1, by constructor <;> norm_num⟩)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      gaussLinking 1 (edgeCurve b k₀ 0) (edgeCurve b j₀ 0) =
        4 * Real.pi * ε * Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi ℓ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  -- the edge of `u` is an edge of the band `j₀`, reparametrised
  obtain ⟨τ₂, d₂, θ₂, -, hτ₂, hd₂, hθ₂c, -, hs₂, -, hp₂, -⟩ :=
    hb.exists_edge_reparam j₀ (hu.annulus 0) (hu.annulus_injective 0)
      (by rw [hu.range_annulus, hZ])
  have hτ₂abs : |τ₂| ≤ 1 := by rcases hτ₂ with hx | hx <;> rw [hx] <;> norm_num
  have hE₂ : ∀ s, edgeCurve u 0 1 s = edgeCurve b j₀ τ₂ (θ₂ s) := fun s => by
    have := hp₂ s
    rw [AnnulusCore.point_of_mem s h1mem, hu.annulus_exp] at this
    show coords3 (u 0 (s, 1)) = coords3 (b j₀ (θ₂ s, τ₂))
    rw [← this]
  have hθ₂ : ContDiff ℝ 2 θ₂ :=
    contDiff_of_comp_eq (by norm_num) (hb.contDiff_edgeCurve_apply j₀ τ₂ ENat.LEInfty.out)
      (fun x => hb.deriv_edgeCurve_ne_zero j₀ hτ₂abs x)
      (hu.contDiff_edgeCurve_apply 0 1 ENat.LEInfty.out) hθ₂c hE₂
  -- the boundary circle of `β` is an edge of the band `k₀`, run by a continuous function
  obtain ⟨τ₁, d₁, θ₁, -, hτ₁, hd₁, hθ₁c, -, hs₁, -, hp₁, -⟩ := hb.exists_edge_reparam k₀ β hβ hr
  have hτ₁abs : |τ₁| ≤ 1 := by rcases hτ₁ with hx | hx <;> rw [hx] <;> norm_num
  have hτ₁mem : τ₁ ∈ Icc (-1 : ℝ) 1 := abs_le.1 hτ₁abs
  have hKband : ∀ x : ℝ, u 0 ((2 * Real.pi)⁻¹ * x, 1) ∈ band b j₀ := fun x => by
    rw [← hZ]
    exact ⟨((2 * Real.pi)⁻¹ * x, 1), ⟨mem_univ _, h1mem⟩, rfl⟩
  have hdisj : Disjoint (band b k₀) (band b j₀) := hb.pairwise_disjoint_band hkj
  -- the edge of the band `k₀` as a loop in the complement of `K`
  have hEmem : ∀ ζ : Circle, hb.annulus k₀ (ζ, ⟨τ₁, hτ₁mem⟩) ∈
      (range fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ := by
    rintro ζ ⟨x, hx⟩
    refine disjoint_left.1 hdisj ?_ (hKband x)
    have hx' : u 0 ((2 * Real.pi)⁻¹ * x, 1) = hb.annulus k₀ (ζ, ⟨τ₁, hτ₁mem⟩) := hx
    rw [hx', ← hb.range_annulus]
    exact mem_range_self _
  let E : C(Circle, ↥(range fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ) :=
    ⟨fun ζ => ⟨hb.annulus k₀ (ζ, ⟨τ₁, hτ₁mem⟩), hEmem ζ⟩,
      ((hb.annulus k₀).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk hEmem⟩
  have hEexp : ∀ s : ℝ, (E (Circle.exp (2 * Real.pi * s)) : EuclideanSpace ℝ (Fin 3)) =
      b k₀ (s, τ₁) := fun s => hb.annulus_exp k₀ s ⟨τ₁, hτ₁mem⟩
  have hℓE : ∀ s : ℝ, ℓ (Circle.exp (2 * Real.pi * s)) = E (Circle.exp (2 * Real.pi * θ₁ s)) := by
    intro s
    apply Subtype.ext
    rw [hℓ, hEexp]
    have := hp₁ s
    rwa [AnnulusCore.point_of_mem s h1mem] at this
  have hlink : Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi ℓ =
      d₁ * Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi E :=
    Knot.loopLinking_eq_mul_of_lift hu.contDiff_edge_two_pi hu.periodic_edge_two_pi ℓ E hθ₁c hs₁ hℓE
  -- the linking number of the edge loop is a Gauss linking integral
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => b k₀ ((2 * Real.pi)⁻¹ * x, τ₁) with hγdef
  have hγ : ContDiff ℝ 1 γ :=
    ((hb.contDiff k₀).comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)).of_le
      (by exact_mod_cast le_top)
  have hne : ∀ x t, u 0 ((2 * Real.pi)⁻¹ * x, 1) ≠ γ t := fun x t h => by
    have h1 := hKband x
    rw [h] at h1
    exact disjoint_left.1 hdisj ⟨((2 * Real.pi)⁻¹ * t, τ₁), ⟨mem_univ _, hτ₁mem⟩, rfl⟩ h1
  have hint := Knot.loopLinking_mul_eq_linkingIntegral hu.contDiff_edge_two_pi
    hu.periodic_edge_two_pi hγ hne E (fun s => by
      rw [hEexp]
      show b k₀ ((s : ℝ), τ₁) = b k₀ ((2 * Real.pi)⁻¹ * (2 * Real.pi * s), τ₁)
      rw [inv_mul_cancel_left₀ hpi])
  -- back to curves of period `1`
  have hresc : Knot.linkingIntegral (fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1)) γ =
      gaussLinking 1 (edgeCurve u 0 1) (edgeCurve b k₀ τ₁) := by
    have h3 := gaussLinking_comp_mul_left (inv_ne_zero hpi) 1 (edgeCurve u 0 1) (edgeCurve b k₀ τ₁)
    rw [one_div, inv_inv] at h3
    exact h3
  -- the edge of `u` against the edge of the band `j₀`
  have hne' : ∀ s t, edgeCurve b j₀ τ₂ s ≠ edgeCurve b k₀ τ₁ t := fun s t =>
    hb.edgeCurve_ne hτ₂abs hτ₁abs (Or.inl hkj.symm) s t
  have hrep : gaussLinking 1 (edgeCurve u 0 1) (edgeCurve b k₀ τ₁) =
      d₂ * gaussLinking 1 (edgeCurve b j₀ τ₂) (edgeCurve b k₀ τ₁) := by
    have e1 : edgeCurve u 0 1 = fun s => edgeCurve b j₀ τ₂ (θ₂ s) := funext hE₂
    have h := gaussLinking_comp_reparam_of_degree
      (hb.contDiff_edgeCurve_apply j₀ τ₂ ENat.LEInfty.out)
      (hb.contDiff_edgeCurve_apply k₀ τ₁ ENat.LEInfty.out)
      (fun s => hb.edgeCurve_add_one _ _ s) (fun s => hb.edgeCurve_add_one _ _ s) hne'
      hθ₂ (contDiff_id : ContDiff ℝ 2 fun t : ℝ => t) hd₂ (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
      hs₂ (fun t => by push_cast; rfl)
    rw [e1]
    refine h.trans ?_
    push_cast
    ring
  have hcore : gaussLinking 1 (edgeCurve b j₀ τ₂) (edgeCurve b k₀ τ₁) =
      gaussLinking 1 (edgeCurve b k₀ 0) (edgeCurve b j₀ 0) := by
    rw [hb.gaussLinking_edgeCurve_eq hkj.symm hτ₂abs hτ₁abs]
    exact gaussLinking_symm zero_le_one (hb.contDiff_edgeCurve_apply j₀ 0 ENat.LEInfty.out)
      (hb.contDiff_edgeCurve_apply k₀ 0 ENat.LEInfty.out)
      (fun s t => hb.edgeCurve_ne (by simp) (by simp) (Or.inl hkj.symm) s t)
  have hd₁sq : ((d₁ : ℝ)) * d₁ = 1 := by rcases hd₁ with hx | hx <;> rw [hx] <;> norm_num
  have hd₂sq : ((d₂ : ℝ)) * d₂ = 1 := by rcases hd₂ with hx | hx <;> rw [hx] <;> norm_num
  refine ⟨d₂ * d₁, ?_, ?_⟩
  · rcases hd₁ with hx | hx <;> rcases hd₂ with hy | hy <;> simp [hx, hy]
  · rw [hlink, ← hcore]
    have h5 : (Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi E : ℝ) *
        (4 * Real.pi) = d₂ * gaussLinking 1 (edgeCurve b j₀ τ₂) (edgeCurve b k₀ τ₁) := by
      rw [hint, hresc, hrep]
    push_cast
    have h6 : gaussLinking 1 (edgeCurve b j₀ τ₂) (edgeCurve b k₀ τ₁) =
        d₂ * ((Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi E : ℝ) *
          (4 * Real.pi)) := by
      rw [h5, ← mul_assoc, hd₂sq, one_mul]
    rw [h6]
    calc (d₂ : ℝ) * ((Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi E : ℝ) *
          (4 * Real.pi))
        = 4 * Real.pi * d₂ * ((d₁ : ℝ) * d₁) *
            (Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi E : ℝ) := by
          rw [hd₁sq]; ring
      _ = _ := by ring

end Skein
