/-
The geometric curve of a knot is the smooth model of a component of the A-polynomial.
-/
import Canon.Knot.GeometricCurve
import Canon.Lemmas.PlaneModel.Component
import Canon.Lemmas.PlaneModel.Model
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension

/-!
# The geometric component of the A-polynomial

Borot and Eynard call the component of the A-polynomial through the complete hyperbolic structure
the geometric one, and its smooth model, with the functions `x = m ^ 2` and `l`, the spectral curve.

## Main result

* `Knot.isGeometricCurve_iff`: the surfaces of `Knot.IsGeometricCurve` are these smooth models.
-/

noncomputable section

open Filter MvPolynomial
open scoped Manifold MatrixGroups Topology

namespace Knot

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x l : X → ℂ} {c : X}

/-- The function `x` of the geometric curve is not constant. -/
theorem IsGeometricCurve.order_sub_ne_top [RiemannSurface X] (h : IsGeometricCurve K x l c) (w : ℂ)
    (p : X) : RiemannSurface.order (fun q => x q - w) p ≠ ⊤ := fun hp => by
  have := h.connected
  have hxm : RiemannSurface.MeromorphicOn (fun q => x q - w) Set.univ := fun q _ =>
    (h.meromorphic q).1.meromorphicAt.sub (MeromorphicAt.const w _)
  have h1 := StableMappingClass.Moduli.order_eq_top_of_mem_connectedComponent hxm hp (y := c)
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  obtain ⟨y, μ, ℓ, ρ, -, -, -, hμ, -, hev⟩ := h.deforms_faithful
  have hc : x c = 1 := by
    rw [← hev.self_of_nhds.2.2.2, hμ]
    norm_num
  have h2 : RiemannSurface.order x c = 0 := by
    refine (h.meromorphic c).1.meromorphicOrderAt_eq_zero_iff.2 ?_
    rw [Function.comp_apply, (chartAt ℂ c).left_inv (mem_chart_source ℂ c), hc]
    exact one_ne_zero
  have h3 : x c = w := (PlaneModel.order_sub_pos_iff (h.meromorphic c).1 h2.ge).1 (by
    rw [h1]
    exact WithTop.top_pos)
  obtain ⟨z, hq, hq'⟩ := ((meromorphicOrderAt_eq_top_iff.1 h1).and
    ((StableMappingClass.Moduli.tendsto_chartAt_symm_punctured c).eventually h.nonconstant)).exists
  exact hq' ((sub_eq_zero.1 hq).trans (h3.symm.trans hc))

/-- **The geometric component.**  The surfaces of `Knot.IsGeometricCurve` are the smooth models of
components of the A-polynomial of the knot: up to finitely many points on both sides, `(l, x)` maps
`X` one to one onto the zeros of an irreducible polynomial `E`, and the A-polynomial vanishes at
`(l, m)` if `E` does at `(l, m ^ 2)`.  The component is the one on which, near the point `c`, the
eigenvalues of the deformations of a discrete faithful representation lie. -/
theorem isGeometricCurve_iff : IsGeometricCurve K x l c ↔
    RiemannSurface X ∧ CompactSpace X ∧ ConnectedSpace X ∧
      (∀ p, MeromorphicNFAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ∧
        MeromorphicNFAt (l ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) ∧
      (∃ (A : MvPolynomial (Fin 2) ℤ) (E : MvPolynomial (Fin 2) ℂ), IsAPolynomial K A ∧
        Irreducible E ∧ (∀ a m : ℂ, eval ![a, m ^ 2] E = 0 → aeval ![a, m] A = 0) ∧
        ∃ (s : Set X) (t : Set (Fin 2 → ℂ)), s.Finite ∧ t.Finite ∧
          Set.BijOn (fun p => ![l p, x p]) sᶜ ({z | eval z E = 0} \ t)) ∧
      (∀ᶠ p in 𝓝[≠] c, x p ≠ 1) ∧
      ∃ (y : K.complement) (μ ℓ : FundamentalGroup K.complement y)
        (ρ : X → (FundamentalGroup K.complement y →* SL(2, ℂ))), IsPeripheralPair K μ ℓ ∧
          (∀ γ, ∀ᶠ p in 𝓝 c, ContinuousAt (fun q => ρ q γ) p) ∧
          FockGoncharov.IsDiscreteFaithful
            ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ c)) ∧
          (ρ c μ) 0 0 = -1 ∧ (ρ c ℓ) 0 0 = -1 ∧
          ∀ᶠ p in 𝓝 c, (ρ p ℓ) 1 0 = 0 ∧ (ρ p μ) 1 0 = 0 ∧
            (ρ p ℓ) 0 0 = l p ∧ (ρ p μ) 0 0 ^ 2 = x p := by
  constructor
  · intro h
    have := h.surface
    have := h.compact
    have := h.connected
    refine ⟨h.surface, h.compact, h.connected, h.meromorphic, ?_, h.nonconstant, h.deforms_faithful⟩
    obtain ⟨A, hA, hA0⟩ := h.aPolynomial
    obtain ⟨E, hE, hE0, s, t, hs, ht, hst⟩ := PlaneModel.exists_bijOn (fun p => (h.meromorphic p).2)
      (fun p => (h.meromorphic p).1) h.order_sub_ne_top h.injOn
    refine ⟨A, E, hA, hE, fun a m ham => ?_, s, t, hs, ht, hst⟩
    set F : MvPolynomial (Fin 2) ℂ := aeval ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2] E with hF
    have hFe : ∀ z : Fin 2 → ℂ, eval z F = eval ![z 0, z 1 ^ 2] E := fun z => by
      have h1 : (aeval z).comp (aeval ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2]) =
          (aeval ![z 0, z 1 ^ 2] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) := by
        refine algHom_ext fun i => ?_
        fin_cases i <;> simp
      exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ => φ E) h1
    have hFs : ∀ w, PlaneModel.slice w F ≠ 0 := fun w hw => hE0 (w ^ 2) (by
      have h1 : (PlaneModel.slice w).comp (aeval ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2]) =
          PlaneModel.slice (w ^ 2) := by
        refine algHom_ext fun i => ?_
        fin_cases i <;> simp [PlaneModel.slice]
      rw [← hw, ← h1]
      rfl)
    have hfin := (ht.union ((eventually_cofinite.1 hA0).image fun p => ![l p, x p])).preimage'
      (f := fun z : Fin 2 → ℂ => ![z 0, z 1 ^ 2]) fun w _ =>
        ((Polynomial.nthRoots 2 (w 1)).toFinset.finite_toSet.image fun m => ![w 0, m]).subset
          fun z hz => ⟨z 1, by
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots two_pos]
            exact congrFun hz 1, funext fun i => by
            fin_cases i
            exacts [(congrFun hz 0).symm, rfl]⟩
    have hAe : ∀ z : Fin 2 → ℂ, eval z (map (Int.castRingHom ℂ) A) = aeval z A := fun z => by
      rw [eval_map, aeval_def]
      rfl
    rw [← hAe]
    refine PlaneModel.eval_eq_zero_of_finite hFs hfin (fun z hz hzt => ?_) (by
      rw [hFe]
      exact ham)
    rw [hFe] at hz
    obtain ⟨p, -, hp⟩ := hst.surjOn ⟨hz, fun h => hzt (.inl h)⟩
    have h1 := not_not.1 fun h => hzt (.inr ⟨p, h, hp⟩)
    have h2 := h1 (z 1) (congrFun hp 1).symm
    have h3 : z = ![l p, z 1] := funext fun i => by
      fin_cases i
      exacts [(congrFun hp 0).symm, rfl]
    rw [hAe, h3]
    exact h2
  · rintro ⟨h1, h2, h3, h4, ⟨A, E, hA, hE, hEA, s, t, hs, ht, hst⟩, h5, h6⟩
    refine ⟨h1, h2, h3, h4, ⟨s, hs, fun p hp q hq h => hst.injOn hp hq ?_⟩, ⟨A, hA, ?_⟩, h5, h6⟩
    · exact congrArg (fun z : ℂ × ℂ => ![z.1, z.2]) h
    · filter_upwards [hs.compl_mem_cofinite] with p hp m hm
      refine hEA _ _ ?_
      rw [hm]
      exact (hst.mapsTo hp).1

end Knot
