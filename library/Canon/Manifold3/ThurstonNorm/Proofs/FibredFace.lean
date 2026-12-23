/-
Fibred classes lie over top-dimensional faces of the Thurston norm ball.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.FibredClasses
import Canon.Manifold3.ThurstonNorm.Proofs.Finiteness
import Canon.Manifold3.ThurstonNorm.Proofs.Forward
import Canon.Manifold3.ThurstonNorm.Proofs.ForwardSum
import Canon.Manifold3.ThurstonNorm.Proofs.SeminormAssembly
import Canon.Lemmas.Convexity.TopFace

/-!
# Fibred classes lie over top-dimensional faces

If `φ` has a map forward along a field, then for every class `ψ` and all large `m` so have
`mφ + ψ` and `mφ - ψ`, along the same field, and the fibre of their sum has the sum of the two
Euler characteristics.  Unless some fibre has positive Euler characteristic, in which case the
seminorm vanishes, the seminorm is therefore linear along `φ` in every lattice direction, so `φ`
lies over a top-dimensional face.

## Main results

* `Manifold3.eq_zero_or_exists_add_eq_two_mul_of_forward`
* `Manifold3.fibred_mem_openCone_of_subadditive`
* `Manifold3.fibredFaces_of_subadditive`
-/

open scoped Manifold ContDiff Topology
open Filter

namespace Manifold3

variable {N : Type} [TopologicalSpace N] {x₀ : N}

/-- The Thurston seminorm vanishes when some class of norm zero is injective: every other class
is a rational multiple of that one. -/
theorem IsThurstonSeminorm.eq_zero_of_injective {p : Seminorm ℝ (RealFirstCohomology N x₀)}
    (hp : IsThurstonSeminorm p) {d : ℕ} (b : Module.Basis (Fin d) ℝ (RealFirstCohomology N x₀))
    (hb : Set.range (realClass (X := N) (x₀ := x₀)) = Submodule.span ℤ (Set.range b))
    {χ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hinj : Function.Injective χ)
    (h0 : thurstonNormOfHom χ = 0) : p = 0 := by
  refine Seminorm.eq_of_eqOn_span_int b fun z hz => ?_
  obtain ⟨θ, rfl⟩ := hb.symm.subset hz
  obtain ⟨m, hm, hpm⟩ := hp χ
  have hpχ : p (realClass χ) = 0 := by
    rw [hpm, Nat.cast_eq_zero, ← Nat.cast_eq_zero (R := ℕ∞), ← hm, h0]
  rw [zero_apply]
  by_cases htriv : ∀ γ, χ γ = 1
  · have : realClass θ = 0 := AddMonoidHom.ext fun γ => by
      have h1 : Additive.toMul γ = 1 := hinj (by rw [htriv, map_one])
      rw [← ofMul_toMul γ, h1, ofMul_one, map_zero, AddMonoidHom.zero_apply]
    rw [this, map_zero]
  push Not at htriv
  obtain ⟨γ₀, hγ₀⟩ := htriv
  have hk : ((Multiplicative.toAdd (χ γ₀) : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.2 fun h => hγ₀ (Multiplicative.toAdd.injective h)
  have hθ : ((Multiplicative.toAdd (χ γ₀) : ℤ) : ℝ) • realClass θ =
      ((Multiplicative.toAdd (θ γ₀) : ℤ) : ℝ) • realClass χ := AddMonoidHom.ext fun γ => by
    have hpow : γ.toMul ^ Multiplicative.toAdd (χ γ₀) = γ₀ ^ Multiplicative.toAdd (χ γ.toMul) :=
      hinj (Multiplicative.toAdd.injective (by simp [map_zpow, mul_comm]))
    have h := congrArg (fun x => Multiplicative.toAdd (θ x)) hpow
    simp only [map_zpow, toAdd_zpow, smul_eq_mul] at h
    show ((Multiplicative.toAdd (χ γ₀) : ℤ) : ℝ) * (Multiplicative.toAdd (θ γ.toMul) : ℤ) =
      ((Multiplicative.toAdd (θ γ₀) : ℤ) : ℝ) * (Multiplicative.toAdd (χ γ.toMul) : ℤ)
    exact_mod_cast h.trans (mul_comm _ _)
  have h := congrArg p hθ
  rw [map_smul_eq_mul, map_smul_eq_mul, hpχ, mul_zero, mul_eq_zero] at h
  exact h.resolve_left (norm_ne_zero_iff.2 hk)

variable [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **Linearity along a forward class.**  The Thurston seminorm vanishes, or in every lattice
direction it is linear along a class that has a forward map. -/
theorem eq_zero_or_exists_add_eq_two_mul_of_forward (o : Manifold.Orientation (𝓡∂ 3) N)
    {p : Seminorm ℝ (RealFirstCohomology N x₀)} (hp : IsThurstonSeminorm p) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (RealFirstCohomology N x₀))
    (hb : Set.range (realClass (X := N) (x₀ := x₀)) = Submodule.span ℤ (Set.range b))
    {g : C(N, Circle)} (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) g x (v x))
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) :
    p = 0 ∨ ∀ z ∈ Submodule.span ℤ (Set.range b), ∃ m : ℝ, 0 ≤ m ∧
      p (m • realClass φ + z) + p (m • realClass φ - z) = 2 * m * p (realClass φ) := by
  refine or_iff_not_imp_left.2 fun hne z hz => ?_
  obtain ⟨ψ, rfl⟩ := hb.symm.subset hz
  obtain ⟨h, -, hh, -, hψ⟩ := exists_smooth_regular_inducing ψ
  have hψ' : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber ((h ^ (-1 : ℤ)) x₀) (FundamentalGroup.map (h ^ (-1 : ℤ)) x₀ γ) =
        ψ⁻¹ γ := fun γ => by
    rw [Circle.windingNumber_zpow_apply, hψ, zpow_neg_one]
    rfl
  have hh' : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => ((h ^ (-1 : ℤ)) y : ℂ) := by
    simpa using Circle.contMDiff_inv hh
  obtain ⟨m, ⟨A, hA, hvA, hφA⟩, B, hB, hvB, hφB⟩ :=
    ((eventually_exists_forward_pow_mul hg hh hv hpos hφ hψ).and
      (eventually_exists_forward_pow_mul hg hh' hv hpos hφ hψ')).exists
  obtain ⟨χ, η, hχ, hη, hsum, iχ, iη, -⟩ :=
    exists_eulerChar_add_of_forward o hA hB hv htan hvA hvB hφA hφB
  have hnonpos : ∀ (ξ : ℤ) (θ : FundamentalGroup N x₀ →* Multiplicative ℤ),
      thurstonNormOfHom θ = ((-ξ).toNat : ℕ∞) → (0 < ξ → Function.Injective θ) → ξ ≤ 0 :=
    fun ξ θ hθ hi => not_lt.1 fun hξ => hne <| hp.eq_zero_of_injective b hb (hi hξ)
      (by rw [hθ, Int.toNat_eq_zero.2 (neg_nonpos.2 hξ.le), Nat.cast_zero])
  have hval : ∀ (ξ : ℤ) (θ : FundamentalGroup N x₀ →* Multiplicative ℤ),
      thurstonNormOfHom θ = ((-ξ).toNat : ℕ∞) → ξ ≤ 0 → p (realClass θ) = -(ξ : ℝ) := by
    intro ξ θ hθ hξ
    obtain ⟨n, hn, hpn⟩ := hp θ
    have h1 : n = (-ξ).toNat := by rw [hθ] at hn; exact_mod_cast hn.symm
    rw [hpn, h1]
    exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.2 hξ)
  have hχ0 := hnonpos χ _ hχ iχ
  have hη0 := hnonpos η _ hη iη
  have e₁ : realClass (φ ^ m * ψ) = (m : ℝ) • realClass φ + realClass ψ :=
    AddMonoidHom.ext fun γ => by simp [realClass]
  have e₂ : realClass (φ ^ m * ψ⁻¹) = (m : ℝ) • realClass φ - realClass ψ :=
    AddMonoidHom.ext fun γ => by simp [realClass, sub_eq_add_neg]
  have e₃ : realClass (φ ^ m * ψ * (φ ^ m * ψ⁻¹)) = (2 * (m : ℝ)) • realClass φ :=
    AddMonoidHom.ext fun γ => by simp [realClass]; ring
  refine ⟨m, Nat.cast_nonneg m, ?_⟩
  have h3 := hval (χ + η) _ hsum (by omega)
  rw [e₃, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at h3
  rw [← e₁, ← e₂, hval χ _ hχ hχ0, hval η _ hη hη0, h3, Int.cast_add]
  ring

/-- **Fibred classes lie over top-dimensional faces**, for a manifold on which the norm is
subadditive. -/
theorem fibred_mem_openCone_of_subadditive (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N)
    (hadd : ∀ φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ,
      thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ) :
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      Convex ℝ (p.closedBall 0 1) ∧
      @IsClosed _ (moduleTopology ℝ (RealFirstCohomology N x₀)) (p.closedBall 0 1) ∧
      ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, IsSmoothlyFibred φ →
        p = 0 ∨ ∃ F : Set (RealFirstCohomology N x₀),
          p.IsTopDimensionalFace F ∧ realClass φ ∈ Seminorm.openConeOver F := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨S, hS, -, -, p, hpS, hp, huniq, hball, hconv, -⟩ :=
    exists_rational_ball_of_subadditive o x₀ hadd
  refine ⟨p, hp, huniq, hconv, ?_, fun φ hφ => ?_⟩
  · let _ : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
    have : IsModuleTopology ℝ (RealFirstCohomology N x₀) := ⟨rfl⟩
    rw [hball]
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun β _ => isClosed_le
      (continuous_abs.comp (Seminorm.continuous_linearMap (kroneckerPairing.flip β)))
      continuous_const
  · obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
    obtain ⟨g, hg, v, hv, htan, hpos, hclass⟩ := exists_forward_of_isSmoothlyFibred hφ
    rcases eq_zero_or_exists_add_eq_two_mul_of_forward o hp b hb hg hv htan hpos hclass with
      h0 | hlin
    · exact Or.inl h0
    · exact Seminorm.eq_zero_or_exists_mem_openConeOver b kroneckerPairing hS hpS hlin

/-- **Fibred faces**, for a manifold on which the norm is subadditive and on which every class in
the open cone over a fibred face is fibred. -/
theorem fibredFaces_of_subadditive (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N)
    (hadd : ∀ φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ,
      thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ)
    (hcone : ∀ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p →
      ∀ F : Set (RealFirstCohomology N x₀), IsFibredFace p F →
        ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
          realClass φ ∈ Seminorm.openConeOver F → IsSmoothlyFibred φ) :
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      (∀ F : Set (RealFirstCohomology N x₀), IsFibredFace p F →
        ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
          realClass φ ∈ Seminorm.openConeOver F → IsSmoothlyFibred φ) ∧
      (p ≠ 0 → ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
        IsSmoothlyFibred φ ↔ ∃ F : Set (RealFirstCohomology N x₀),
          IsFibredFace p F ∧ realClass φ ∈ Seminorm.openConeOver F) := by
  obtain ⟨p, hp, huniq, -, -, hface⟩ := fibred_mem_openCone_of_subadditive o x₀ hadd
  refine ⟨p, hp, huniq, hcone p hp, fun hne φ => ⟨fun hφ => ?_, fun ⟨F, hF, hmem⟩ =>
    hcone p hp F hF φ hmem⟩⟩
  obtain ⟨F, hF, hmem⟩ := (hface φ hφ).resolve_left hne
  exact ⟨F, ⟨hp, ⟨o⟩, hF, φ, hφ, hmem⟩, hmem⟩

end Manifold3
