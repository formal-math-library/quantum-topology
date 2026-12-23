/-
Push-forward followed by pull-back lives near the fibre product.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas

/-!
# The functional of a fibre product

For `f : X → Y` and `g : P → Y` the values `∫_P g^*(f_* a) γ` are those of one functional on the
cohomology of `X × P`, which kills the classes vanishing near the fibre product: it is the product
with the pull-back along `f × id` of the class of the graph of `g`.

## Main results

* `StableMappingClass.Recon.integral_pullback_mul_eq_crossIntegral`: the class of the graph.
* `StableMappingClass.Recon.exists_fibreProductFunctional`.
-/

open AlgebraicTopology Set Topology DirectSum ModuliIntersectionData
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X Y P : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] [T2Space P] [CompactSpace P]
  {dX dY dP : ℕ} {wX : X → ℕ} {cX : X → OrbifoldChart dX X} {wY : Y → ℕ}
  {cY : Y → OrbifoldChart dY Y} {wP : P → ℕ} {cP : P → OrbifoldChart dP P}

/-- The pull-back along a composite. -/
private theorem pullback_comp_apply {U V W : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] (e : C(U, V)) (e' : C(V, W)) (x : ComplexCohomology W) :
    ComplexCohomology.pullback e (ComplexCohomology.pullback e' x) =
      ComplexCohomology.pullback (e'.comp e) x :=
  singularCohomologyRingMap_map ℂ e' e x

omit [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] in
/-- Pull-back along a product of two maps of a cross product. -/
theorem pullback_prodMap_cross {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X', X)) (g : C(Y', Y)) (a : ComplexCohomology X) (b : ComplexCohomology Y) :
    ComplexCohomology.pullback (f.prodMap g) (pullFst (Y := Y) a * pullSnd (X := X) b) =
      pullFst (Y := Y') (ComplexCohomology.pullback f a) *
        pullSnd (X := X') (ComplexCohomology.pullback g b) := by
  rw [map_mul]
  exact congrArg₂ (· * ·)
    ((singularCohomologyRingMap_map ℂ _ _ a).trans
      (singularCohomologyRingMap_map ℂ f (⟨Prod.fst, continuous_fst⟩ : C(X' × Y', X')) a).symm)
    ((singularCohomologyRingMap_map ℂ _ _ b).trans
      (singularCohomologyRingMap_map ℂ g (⟨Prod.snd, continuous_snd⟩ : C(X' × Y', Y')) b).symm)

/-- The graph of a map. -/
def graphMap (g : C(P, Y)) : C(P, Y × P) :=
  ⟨fun z => (g z, z), by fun_prop⟩

/-- **The values of the class of a graph.**  The values `∫_P g^*(f_* a) γ` are those of the
pull-back along `f × id` of the push-forward of one along the graph of `g`, scaled by the
factor `κ` of the integral of the product. -/
theorem integral_pullback_mul_eq_crossIntegral (hX : IsOrbifoldAtlas wX cX)
    (hY : IsOrbifoldAtlas wY cY) (hP : IsOrbifoldAtlas wP cP) (hdY : dY ≠ 0) {κ : ℂ}
    (hκ : ∀ (a : ComplexCohomology Y) (b : ComplexCohomology P),
      (hY.prod hP).integral (pullFst (Y := P) a * pullSnd (X := Y) b) =
        κ * (hY.integral a * hP.integral b))
    (f : C(X, Y)) (g : C(P, Y)) {c₀ : singularCohomologyB ℂ (Y × P) ℂ (2 * dY)}
    (hΓ : IsPushforward (graphMap g) hP.integral (hY.prod hP).integral 1
      (ComplexCohomology.of (2 * dY) c₀))
    {a : ComplexCohomology X} {β : ComplexCohomology Y}
    (hβ : IsPushforward f hX.integral hY.integral a β) (γ : ComplexCohomology P) :
    hP.integral (ComplexCohomology.pullback g β * γ) = κ * hX.crossIntegral hP
      (ComplexCohomology.pullback (f.prodMap (ContinuousMap.id P)) (ComplexCohomology.of _ c₀) *
        (pullFst (Y := P) a * pullSnd (X := X) γ)) := by
  classical
  set Γ := ComplexCohomology.of (2 * dY) c₀ with hΓdef
  let F : C(X × P, Y × P) := f.prodMap (ContinuousMap.id P)
  let s : C(P, Y × P) := graphMap g
  -- both sides are linear in the class `Γ * γ`
  have hlin : ∀ G : ComplexCohomology (Y × P),
      (hY.prod hP).integral (pullFst (Y := P) β * G) = κ * hX.crossIntegral hP
        (pullFst (Y := P) a * ComplexCohomology.pullback F G) := by
    intro G
    induction G using DirectSum.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add G G' hG hG' => rw [mul_add, map_add, hG, hG', map_add, mul_add, map_add, mul_add]
    | of n b =>
      have := fun p : Fin (n + 1) => hY.finiteDimensional_cohomology hdY p
      obtain ⟨v, hv⟩ := exists_coordinates
        (fun p : Fin (n + 1) => Module.finBasis ℂ (singularCohomologyB ℂ Y ℂ p)) b
      rw [← DirectSum.lof_eq_of ℂ]
      change (hY.prod hP).integral (pullFst (Y := P) β * ComplexCohomology.of n b) = κ *
        hX.crossIntegral hP (pullFst (Y := P) a *
          ComplexCohomology.pullback F (ComplexCohomology.of n b))
      simp only [hv, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc (pullFst (Y := P) β), ← map_mul, hκ, pullback_prodMap_cross,
        ← mul_assoc (pullFst (Y := P) a), ← map_mul,
        hX.crossIntegral_cross, hβ]
      exact congrArg (fun t => κ * (_ * hP.integral t))
        (AlgHom.congr_fun (singularCohomologyRingMap_id (X := P) ℂ) _).symm
  have hcomm : ∀ {W : Type u} [TopologicalSpace W] (e : C(W, Y × P)) (x : ComplexCohomology W),
      Commute (ComplexCohomology.pullback e Γ) x := fun e x =>
    (singularCohomologyRingMap_of ℂ e _ c₀).symm ▸ commute_of_even ℂ (even_two_mul dY) _ x
  have hΓc : ∀ x : ComplexCohomology (Y × P), Commute Γ x := fun x =>
    commute_of_even ℂ (even_two_mul dY) c₀ x
  have hgraph := hΓ (pullFst (Y := P) β * pullSnd (X := Y) γ)
  rw [one_mul, map_mul (ComplexCohomology.pullback s), ← mul_assoc, (hΓc _).eq, mul_assoc, hlin]
    at hgraph
  have e1 : ComplexCohomology.pullback s (pullFst (Y := P) β) =
      ComplexCohomology.pullback g β := singularCohomologyRingMap_map ℂ _ s β
  have e2 : ComplexCohomology.pullback s (pullSnd (X := Y) γ) = γ :=
    (singularCohomologyRingMap_map ℂ _ s γ).trans
      (AlgHom.congr_fun (singularCohomologyRingMap_id (X := P) ℂ) γ)
  have e3 : ComplexCohomology.pullback F (pullSnd (X := Y) γ) = pullSnd (X := X) γ :=
    singularCohomologyRingMap_map ℂ _ F γ
  rw [e1, e2, map_mul (ComplexCohomology.pullback F), e3, ← mul_assoc, ← (hcomm F _).eq,
    mul_assoc] at hgraph
  exact hgraph.symm

/-- **The functional of the fibre product.** -/
theorem exists_fibreProductFunctional [ConnectedSpace Y] [ConnectedSpace P]
    (hX : IsOrbifoldAtlas wX cX) (hY : IsOrbifoldAtlas wY cY) (hP : IsOrbifoldAtlas wP cP)
    (hdY : dY ≠ 0) (hP0 : hP.integral ≠ 0) (f : C(X, Y)) (g : C(P, Y)) :
    ∃ D : ComplexCohomology (X × P) →ₗ[ℂ] ℂ,
      (∀ a β, IsPushforward f hX.integral hY.integral a β → ∀ γ,
        D (pullFst (Y := P) a * pullSnd (X := X) γ) =
          hP.integral (ComplexCohomology.pullback g β * γ)) ∧
      (∀ N : Set (X × P), IsOpen N → {z | f z.1 = g z.2} ⊆ N → ∀ c,
        ComplexCohomology.pullback ((ContinuousMap.id (X × P)).restrict N) c = 0 → D c = 0) ∧
      ∀ n, n + 2 * dY ≠ 2 * (dX + dP) → ∀ c : singularCohomologyB ℂ (X × P) ℂ n,
        D (ComplexCohomology.of n c) = 0 := by
  classical
  obtain ⟨κ, hκ, hcross⟩ := hY.exists_integral_prod_cross hP (by omega)
    (hY.integral_ne_zero hdY) hP0
  have hd : dY + dP ≠ 0 := by omega
  -- the class of the graph
  let s : C(P, Y × P) := graphMap g
  obtain ⟨c₀, hΓ⟩ := hP.exists_isPushforward (hY.prod hP) s (k := 2 * dY) (by omega) hd
  set Γ := ComplexCohomology.of (2 * dY) c₀ with hΓdef
  have hoff : ComplexCohomology.pullback ((ContinuousMap.id (Y × P)).restrict (range s)ᶜ) Γ = 0 :=
    (hY.prod hP).pullback_restrict_isPushforward_of_disjoint hd
      (isCompact_range s.continuous).isClosed.isOpen_compl (fun z hz => hz ⟨z, rfl⟩) hΓ
  let F : C(X × P, Y × P) := f.prodMap (ContinuousMap.id P)
  refine ⟨κ • (hX.crossIntegral hP).comp (LinearMap.mulLeft ℂ (ComplexCohomology.pullback F Γ)),
    fun a β hβ γ => ?_, fun N hN hSN c hc => ?_, fun n hn c => ?_⟩
  · exact (integral_pullback_mul_eq_crossIntegral hX hY hP hdY hcross f g hΓ hβ γ).symm
  · suffices hzero : ComplexCohomology.pullback F Γ * c = 0 by
      rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hzero, map_zero,
        smul_zero]
    refine ComplexCohomology.mul_eq_zero_of_cover
      ((isCompact_range s.continuous).isClosed.isOpen_compl.preimage F.continuous) hN
      (eq_univ_of_forall fun z => ?_) ?_ hc
    · by_cases hz : f z.1 = g z.2
      · exact Or.inr (hSN hz)
      · refine Or.inl fun ⟨w, hw⟩ => hz ?_
        obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 hw
        exact h1.symm
    · let i : C(F ⁻¹' (range s)ᶜ, ↥(range s)ᶜ) := F.restrictPreimage _
      have h := congrArg (ComplexCohomology.pullback i) hoff
      rw [map_zero, pullback_comp_apply] at h
      rw [pullback_comp_apply]
      exact h
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hΓdef,
      ComplexCohomology.pullback, ComplexCohomology.of, DirectSum.lof_eq_of,
      singularCohomologyRingMap_of]
    refine (congrArg (κ • hX.crossIntegral hP ·) (of_mul_of_eq _ c)).trans ?_
    rw [IsOrbifoldAtlas.crossIntegral, LinearMap.smul_apply, evalCycle_of_ne _ _ (by omega),
      smul_zero, smul_zero]

end StableMappingClass.Recon
