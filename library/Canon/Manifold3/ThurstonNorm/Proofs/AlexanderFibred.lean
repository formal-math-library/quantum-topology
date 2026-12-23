/-
The Alexander polynomial realises the Thurston norm over a fibred face.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Lemmas.Alexander.McMullen.FibredSpread
import Canon.Lemmas.CircleFibration.Components
import Canon.Lemmas.CircleFibration.FibreType
import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.CircleFibration.SmoothFibred
import Canon.Lemmas.CircleFibration.SurfaceFibre
import Canon.Lemmas.CircleFibration.Unwrapping
import Canon.Lemmas.Convexity.TopFace
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Manifold3.ThurstonNorm.Proofs.AlexanderInequality
import Canon.Manifold3.ThurstonSeminorm.Proofs.FibredFaces

/-!
# Equality of the Alexander and Thurston norms over a fibred face

Let `pr` map the group of a compact connected oriented 3-manifold onto a free abelian group `H` of
rank at least two through which every integral class factors, and let `Δ` be a greatest common
divisor of the first elementary ideal of a universal target of crossed homomorphisms over `pr`.
The kernel of a primitive fibred class is the group of its fibre, free or a surface group, so
`Δ` has two exponents whose values differ by the complexity of the fibre.  Every integral class in
the open cone over a fibred face is fibred and these classes are dense up to scaling, so on the
closed cone the Thurston seminorm is at most the spread of `Δ`.

## Main results

* `Manifold3.exists_thurstonNormOfHom_le_sub`
* `Manifold3.exists_thurstonSeminorm_le_sub`
-/

open scoped Manifold ContDiff Topology
open Bundle Filter

namespace Manifold3

/-- A class that is not zero is a positive multiple of a surjective one. -/
theorem exists_pos_nsmul_surjective {K : Type*} [AddCommGroup K] {φ : K →+ ℤ} (hφ : φ ≠ 0) :
    ∃ (j : ℕ) (φ₀ : K →+ ℤ), 0 < j ∧ Function.Surjective φ₀ ∧ φ = j • φ₀ := by
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic φ.range
  rw [← AddSubgroup.zmultiples_eq_closure] at ha
  have hdvd : ∀ h, (a.natAbs : ℤ) ∣ φ h := fun h => Int.natAbs_dvd.2
    (Int.mem_zmultiples_iff.1 (ha.le ⟨h, rfl⟩))
  have ha0 : a.natAbs ≠ 0 := fun h0 => hφ (AddMonoidHom.ext fun h =>
    zero_dvd_iff.1 (by simpa [h0] using hdvd h))
  let φ₀ : K →+ ℤ := AddMonoidHom.mk' (fun h => φ h / (a.natAbs : ℤ)) fun u v => by
    rw [map_add, Int.add_ediv_of_dvd_left (hdvd u)]
  obtain ⟨h₀, hh₀⟩ := ha.ge (Int.mem_zmultiples_iff.2 (Int.dvd_natAbs.2 dvd_rfl))
  refine ⟨a.natAbs, φ₀, Nat.pos_of_ne_zero ha0, fun k => ⟨k • h₀, ?_⟩,
    AddMonoidHom.ext fun h => ?_⟩
  · rw [map_zsmul, smul_eq_mul]
    change k * (φ h₀ / (a.natAbs : ℤ)) = k
    rw [hh₀, Int.ediv_self (Int.natCast_ne_zero.2 ha0), mul_one]
  · rw [AddMonoidHom.smul_apply, nsmul_eq_mul]
    exact (Int.mul_ediv_cancel' (hdvd h)).symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M}
  {H : Type} [AddCommGroup H] [Module.Free ℤ H]
  {pr : FundamentalGroup M x₀ →* Multiplicative H} {A : Type*} [AddCommGroup A]
  [_root_.Module (AddMonoidAlgebra ℤ H) A] {c : FundamentalGroup M x₀ → A}

omit [SecondCountableTopology M] in
/-- **A primitive fibred class.**  The complexity of the fibre is at most the difference of the
values of the class at two exponents of the greatest common divisor. -/
theorem exists_thurstonNormOfHom_le_sub (o : Manifold.Orientation (𝓡∂ 3) M)
    (hH : 2 ≤ Module.finrank ℤ H) (hpr : Function.Surjective pr)
    (hc : ∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤)
    (huniv : ∀ (N : Type) [AddCommGroup N] [_root_.Module (AddMonoidAlgebra ℤ H) N]
      (f : FundamentalGroup M x₀ → N),
      (∀ g h, f (g * h) = f g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] N, ∀ g, L (c g) = f g)
    {s ι : Type*} [Fintype s] (B : Matrix ι s (AddMonoidAlgebra ℤ H))
    (P : (s → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A) (hP : Function.Surjective P)
    (hker : LinearMap.ker P = Submodule.span (AddMonoidAlgebra ℤ H) (Set.range B))
    {Δ : AddMonoidAlgebra ℤ H} (hΔ : B.elementaryIdeal 1 ≤ Ideal.span {Δ})
    (hgcd : ∀ d, B.elementaryIdeal 1 ≤ Ideal.span {d} → d ∣ Δ)
    {φ : H →+ ℤ} (hφ : Function.Surjective φ)
    (hfib : IsSmoothlyFibred (Alexander.McMullen.composite φ pr)) :
    ∃ h ∈ Δ.coeff.support, ∃ h' ∈ Δ.coeff.support, ∃ m : ℕ,
      thurstonNormOfHom (Alexander.McMullen.composite φ pr) ≤ (m : ℕ∞) ∧ (m : ℤ) ≤ φ h - φ h' := by
  classical
  set ψ := Alexander.McMullen.composite φ pr
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨f₀, hf₀, hf₀ψ⟩ := hfib
  obtain ⟨f, hf, hsurf, hfψ⟩ :=
    fibersOverCircle_iff_forall_hasChiMinus.1 (fibersOverCircle_of_smooth o f₀ hf₀ hf₀ψ)
  have hψ := Alexander.McMullen.composite_surjective hφ hpr
  obtain ⟨γ₁, hγ₁⟩ := hψ (Multiplicative.ofAdd 1)
  have hψ1 : ψ ≠ 1 := fun h => by
    have h1 := congrArg Multiplicative.toAdd ((DFunLike.congr_fun h γ₁).symm.trans hγ₁)
    simp at h1
  have hdiv : ψ.divisibility = 1 := by
    have hset : {j : ℕ | ∃ ψ' : FundamentalGroup M x₀ →* Multiplicative ℤ, ψ = ψ' ^ j} = {1} := by
      refine Set.ext fun j => ⟨fun ⟨ψ', h'⟩ => ?_, ?_⟩
      · have h2 := congrArg Multiplicative.toAdd ((DFunLike.congr_fun h' γ₁).symm.trans hγ₁)
        simp only [MonoidHom.pow_apply, toAdd_pow, nsmul_eq_mul, toAdd_ofAdd] at h2
        exact Nat.cast_inj.1 ((Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg j) h2).trans
          Nat.cast_one.symm)
      · rintro rfl
        exact ⟨ψ, (pow_one ψ).symm⟩
    rw [MonoidHom.divisibility, if_neg hψ1, hset, csSup_singleton]
  obtain ⟨Φ, h, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hf x₀
  obtain ⟨hcard, -, htrans⟩ := Topology.CircleBundle.card_connectedComponents_fibre f hΦ hfψ hψ1
  obtain ⟨g, n, hC, hchi⟩ := Topology.CircleBundle.exists_isOfType_component_and_hasChiMinus f
    hcard (fun y z => let ⟨j, hj⟩ := htrans y z; ⟨h ^ j, hj⟩) (hsurf _)
  have hnorm : thurstonNormOfHom ψ ≤ (Surface.chiMinusOfType g n : ℕ∞) := by
    have h1 := Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre f hf hfψ hchi
    rwa [hdiv, one_mul] at h1
  obtain ⟨hinj, hrange⟩ := Topology.CircleBundle.injective_map_component_and_range_eq_ker f hΦ hfψ
  set ι₀ := FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀), M))
    ⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩
  suffices hex : ∃ h₁ ∈ Δ.coeff.support, ∃ h₂ ∈ Δ.coeff.support,
      (2 * g + n : ℤ) ≤ φ h₁ - φ h₂ + 2 by
    obtain ⟨h₁, hh₁, h₂, hh₂, hle⟩ := hex
    rcases Nat.eq_zero_or_pos (Surface.chiMinusOfType g n) with h0 | hpos
    · exact ⟨h₁, hh₁, h₁, hh₁, 0, h0 ▸ hnorm, by simp⟩
    · refine ⟨h₁, hh₁, h₂, hh₂, _, hnorm, ?_⟩
      rw [Surface.chiMinusOfType] at hpos ⊢
      omega
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    obtain ⟨e⟩ := hC.nonempty_mulEquiv_surfaceGroup
      ⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩
    have hR : Canon.SurfaceWord.orientableWord g ∈ commutator (FreeGroup (Fin g × Fin 2)) := by
      refine Subgroup.list_prod_mem _ fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    obtain ⟨h₁, hh₁, h₂, hh₂, hle, -⟩ := Alexander.McMullen.exists_card_le_sub hH hpr hc hspan
      huniv B P hP hker hΔ hgcd hφ (α := Fin g × Fin 2)
      (ι₀.comp (e.symm.toMonoidHom.comp (PresentedGroup.mk _)))
      (by
        rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2
          (e.symm.surjective.comp (PresentedGroup.mk_surjective _)), ← MonoidHom.range_eq_map,
          hrange])
      (R := Canon.SurfaceWord.orientableWord g)
      (by
        rw [← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 hinj, MonoidHom.comap_bot,
          ← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 e.symm.injective,
          MonoidHom.comap_bot]
        exact QuotientGroup.ker_mk' _)
      hR
    refine ⟨h₁, hh₁, h₂, hh₂, ?_⟩
    simpa [mul_comm] using hle
  · obtain ⟨e⟩ := hC.nonempty_mulEquiv_freeGroup hn
      ⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, -, hle⟩ := Alexander.McMullen.exists_card_le_sub hH hpr hc hspan
      huniv B P hP hker hΔ hgcd hφ (α := Fin (2 * g + n - 1)) (ι₀.comp e.symm.toMonoidHom)
      (by
        rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.symm.surjective,
          ← MonoidHom.range_eq_map, hrange])
      (R := 1)
      (by
        rw [← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 hinj, MonoidHom.comap_bot,
          (MonoidHom.ker_eq_bot_iff _).2 e.symm.injective]
        exact (Subgroup.normalClosure_eq_bot_iff.2 (by simp)).symm)
      (Subgroup.one_mem _)
    refine ⟨h₁, hh₁, h₂, hh₂, ?_⟩
    have h1 := hle rfl
    rw [Fintype.card_fin] at h1
    omega

/-- **Equality over a fibred face.**  At every point of the closed cone over a fibred face the
Thurston seminorm is at most the difference of the values at two exponents of the greatest common
divisor. -/
theorem exists_thurstonSeminorm_le_sub (o : Manifold.Orientation (𝓡∂ 3) M)
    (hH : 2 ≤ Module.finrank ℤ H) (hpr : Function.Surjective pr)
    (hlift : ∀ χ : FundamentalGroup M x₀ →* Multiplicative ℤ,
      ∃ φ : H →+ ℤ, Alexander.McMullen.composite φ pr = χ)
    (hc : ∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤)
    (huniv : ∀ (N : Type) [AddCommGroup N] [_root_.Module (AddMonoidAlgebra ℤ H) N]
      (f : FundamentalGroup M x₀ → N),
      (∀ g h, f (g * h) = f g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] N, ∀ g, L (c g) = f g)
    {s ι : Type*} [Fintype s] (B : Matrix ι s (AddMonoidAlgebra ℤ H))
    (P : (s → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A) (hP : Function.Surjective P)
    (hker : LinearMap.ker P = Submodule.span (AddMonoidAlgebra ℤ H) (Set.range B))
    {Δ : AddMonoidAlgebra ℤ H} (hΔ : B.elementaryIdeal 1 ≤ Ideal.span {Δ})
    (hgcd : ∀ d, B.elementaryIdeal 1 ≤ Ideal.span {d} → d ∣ Δ)
    {p : Seminorm ℝ (RealFirstCohomology M x₀)} (hp : IsThurstonSeminorm p)
    {F : Set (RealFirstCohomology M x₀)} (hF : IsFibredFace p F) {t : ℝ} (ht : 0 ≤ t)
    {x : RealFirstCohomology M x₀} (hx : x ∈ F) (v : H →+ ℝ) (hv : pullClass pr v = t • x) :
    ∃ h ∈ Δ.coeff.support, ∃ h' ∈ Δ.coeff.support, p (t • x) ≤ v h - v h' := by
  classical
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨p', hp', huniq, hfibred, -⟩ := fibredFaces_thurstonNormBall_proved o x₀
  obtain rfl := huniq p hp
  obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := M) (x₀ := x₀)
  have := b.finiteDimensional_of_finite
  let V := RealFirstCohomology M x₀
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have : IsModuleTopology ℝ V := ⟨rfl⟩
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  obtain ⟨-, ℓ, hball, hFeq⟩ := hF.2.2.1.1
  have hℓ := Seminorm.le_of_forall_mem_closedBall_le_one hball
  set U := Seminorm.openConeOver F with hU
  have hmem : ∀ w : V, w ∈ U ↔ 0 < ℓ w ∧ ∀ᶠ y in 𝓝 w, p y = ℓ y := fun w =>
    hF.2.2.1.mem_intrinsicInterior_iff hFeq hℓ
  have hscale : ∀ w ∈ U, ∀ a : ℝ, 0 < a → a • w ∈ U := fun w ⟨r, hr, u, hu, e⟩ a ha =>
    ⟨a * r, mul_pos ha hr, u, hu, by rw [e, smul_smul]⟩
  -- the classes on `H`
  have hinjP : Function.Injective (pullClass pr) := fun u u' huu => AddMonoidHom.ext fun k => by
    obtain ⟨γ, hγ⟩ := hpr (Multiplicative.ofAdd k)
    have h1 := DFunLike.congr_fun huu (Additive.ofMul γ)
    change u (pr γ).toAdd = u' (pr γ).toAdd at h1
    rwa [hγ] at h1
  have hreal : ∀ φ : H →+ ℤ, pullClass pr ((Int.castAddHom ℝ).comp φ) =
      realClass (Alexander.McMullen.composite φ pr) := fun _ => rfl
  have hsurjP : Function.Surjective (pullClass pr) := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 (b.span_eq.ge.trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨i, rfl⟩
    obtain ⟨χ, hχ⟩ := hb.ge (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨φ, hφ⟩ := hlift χ
    exact ⟨_, by rw [hreal, hφ, hχ]⟩
  let e := LinearEquiv.ofBijective (pullClass pr) ⟨hinjP, hsurjP⟩
  have he : ∀ u, e.symm (pullClass pr u) = u := fun u => e.symm_apply_apply u
  let ev : H → V →ₗ[ℝ] ℝ := fun k =>
    { toFun := fun w => e.symm w k
      map_add' := fun w w' => by rw [map_add]; rfl
      map_smul' := fun r w => by rw [map_smul]; rfl }
  have hevφ : ∀ (φ : H →+ ℤ) k, ev k (realClass (Alexander.McMullen.composite φ pr)) = φ k :=
    fun φ k => DFunLike.congr_fun (he ((Int.castAddHom ℝ).comp φ)) k
  -- a primitive fibred class
  have hone : ∀ φ : H →+ ℤ, realClass (Alexander.McMullen.composite φ pr) ∈ U →
      ∃ h ∈ Δ.coeff.support, ∃ h' ∈ Δ.coeff.support,
        ℓ (realClass (Alexander.McMullen.composite φ pr)) ≤ (φ h : ℝ) - φ h' := by
    intro φ hφU
    have hφ0 : φ ≠ 0 := by
      rintro rfl
      have h1 := ((hmem _).1 hφU).1
      rw [← hreal, AddMonoidHom.comp_zero, map_zero, map_zero] at h1
      exact lt_irrefl _ h1
    obtain ⟨j, φ₀, hj, hφ₀, rfl⟩ := exists_pos_nsmul_surjective hφ0
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hsm : realClass (Alexander.McMullen.composite (j • φ₀) pr) =
        (j : ℝ) • realClass (Alexander.McMullen.composite φ₀ pr) := by
      rw [← hreal, ← hreal, ← map_smul]
      congr 1
      ext k
      simp
    rw [hsm] at hφU ⊢
    have hU₀ : realClass (Alexander.McMullen.composite φ₀ pr) ∈ U := by
      simpa [inv_smul_smul₀ hj'.ne'] using hscale _ hφU _ (inv_pos.2 hj')
    obtain ⟨h, hh, h', hh', m, hm, hsub⟩ := exists_thurstonNormOfHom_le_sub o hH hpr hc hspan
      huniv B P hP hker hΔ hgcd hφ₀ (hfibred F hF _ hU₀)
    refine ⟨h, hh, h', hh', ?_⟩
    obtain ⟨m₀, hm₀, hpm₀⟩ := hp (Alexander.McMullen.composite φ₀ pr)
    rw [((hmem _).1 hU₀).2.self_of_nhds] at hpm₀
    rw [hm₀, Nat.cast_le] at hm
    rw [map_smul, hpm₀, smul_eq_mul, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hj'.le
    have h1 : (m₀ : ℤ) ≤ φ₀ h - φ₀ h' := by omega
    exact_mod_cast h1
  -- the spread is nonempty
  obtain ⟨-, -, -, φ₁, -, hφ₁⟩ := hF
  obtain ⟨φ₁', rfl⟩ := hlift φ₁
  obtain ⟨h₁, hh₁, -⟩ := hone φ₁' hφ₁
  have hne : (Δ.coeff.support ×ˢ Δ.coeff.support).Nonempty :=
    ⟨(h₁, h₁), Finset.mem_product.2 ⟨hh₁, hh₁⟩⟩
  let S : V → ℝ := fun w =>
    (Δ.coeff.support ×ˢ Δ.coeff.support).sup' hne fun y => ev y.1 w - ev y.2 w
  have hScont : Continuous S := Continuous.finset_sup'_apply hne fun y _ =>
    (Seminorm.continuous_linearMap _).sub (Seminorm.continuous_linearMap _)
  -- lattice points are dense in the cone up to scaling
  have hcone : ∀ w ∈ U, ℓ w ≤ S w := by
    intro w hw
    let z : ℕ → V := fun k => ∑ i, (⌊(k : ℝ) * b.repr w i⌋ : ℝ) • b i
    have hlim : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • z k) atTop (𝓝 w) := by
      conv => rhs; rw [← b.sum_repr w]
      simp only [z, Finset.smul_sum, smul_smul]
      refine tendsto_finsetSum _ fun i _ => Tendsto.smul_const ?_ _
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
        norm_nonneg _) ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 := Int.floor_le ((k : ℝ) * b.repr w i)
      have h2 := Int.lt_floor_add_one ((k : ℝ) * b.repr w i)
      simp only [Function.comp_apply, Real.norm_eq_abs]
      rw [show (k : ℝ)⁻¹ * (⌊(k : ℝ) * b.repr w i⌋ : ℝ) - b.repr w i =
          ((⌊(k : ℝ) * b.repr w i⌋ : ℝ) - k * b.repr w i) * (k : ℝ)⁻¹ by field_simp, abs_mul,
        abs_of_pos (inv_pos.2 hk')]
      exact mul_le_of_le_one_left (inv_pos.2 hk').le (abs_le.2 ⟨by linarith, by linarith⟩)
    have hopen : U ∈ 𝓝 w := by
      have hpos : ∀ᶠ y in 𝓝 w, 0 < ℓ y :=
        (Seminorm.continuous_linearMap ℓ).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds ((hmem w).1 hw).1)
      filter_upwards [hpos, ((hmem w).1 hw).2.eventually_nhds] with y hy hy'
      exact (hmem y).2 ⟨hy, hy'⟩
    refine le_of_tendsto_of_tendsto ((Seminorm.continuous_linearMap ℓ).continuousAt.tendsto.comp
      hlim) (hScont.continuousAt.tendsto.comp hlim) ?_
    filter_upwards [hlim.eventually hopen, eventually_gt_atTop 0] with k hk hk0
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hzmem : z k ∈ Submodule.span ℤ (Set.range b) := by
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨χ, hχ⟩ := hb.ge hzmem
    obtain ⟨φ, rfl⟩ := hlift χ
    obtain ⟨h, hh, h', hh', hle⟩ := hone φ (by
      rw [hχ, ← smul_inv_smul₀ hk'.ne' (z k)]
      exact hscale _ hk _ hk')
    change ℓ _ ≤ S _
    rw [map_smul, ← hχ, smul_eq_mul]
    refine le_trans ?_ (Finset.le_sup' (fun y : H × H => ev y.1 _ - ev y.2 _)
      (Finset.mem_product.2 ⟨hh, hh'⟩ : (h, h') ∈ _))
    simp only [map_smul, smul_eq_mul]
    rw [← mul_sub, ← hχ, hevφ, hevφ]
    exact mul_le_mul_of_nonneg_left hle (inv_pos.2 hk').le
  -- passage to the closed cone
  rw [hFeq] at hx
  have hpx : p x = ℓ x := le_antisymm
    ((p.mem_closedBall_zero.1 hx.1).trans (le_of_eq hx.2.symm)) (hℓ x)
  obtain ⟨hw0, hw1⟩ := (hmem _).1 hφ₁
  set w₀ := realClass (Alexander.McMullen.composite φ₁' pr)
  have hseg : ∀ r : ℝ, 0 < r → x + r • w₀ ∈ U := by
    intro r hr
    refine (hmem _).2 ⟨?_, ?_⟩
    · rw [map_add, map_smul, smul_eq_mul, show ℓ x = 1 from hx.2]
      positivity
    · have hcont : ContinuousAt (fun y : V => r⁻¹ • (y + (-1 : ℝ) • x)) (x + r • w₀) :=
        ((continuous_id.add continuous_const).const_smul r⁻¹).continuousAt
      have hval : r⁻¹ • (x + r • w₀ + (-1 : ℝ) • x) = w₀ := by simp [inv_smul_smul₀ hr.ne']
      filter_upwards [hcont.preimage_mem_nhds (hval.symm ▸ hw1)] with y hy
      have hy' : p (r⁻¹ • (y + (-1 : ℝ) • x)) = ℓ (r⁻¹ • (y + (-1 : ℝ) • x)) := hy
      refine le_antisymm ?_ (hℓ y)
      calc p y = p (r • (r⁻¹ • (y + (-1 : ℝ) • x)) + x) := by simp [smul_inv_smul₀ hr.ne']
        _ ≤ p (r • (r⁻¹ • (y + (-1 : ℝ) • x))) + p x := map_add_le_add p _ _
        _ = ℓ y := by
          rw [map_smul_eq_mul p r, hy', hpx, Real.norm_of_nonneg hr.le]
          simp only [map_smul, map_add, smul_eq_mul]
          field_simp
          ring
  have hxS : ℓ x ≤ S x := by
    have hlim : Tendsto (fun r : ℝ => x + r • w₀) (𝓝[>] 0) (𝓝 x) := by
      have h1 : Continuous fun r : ℝ => x + r • w₀ := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto ((Seminorm.continuous_linearMap ℓ).continuousAt.tendsto.comp
      hlim) (hScont.continuousAt.tendsto.comp hlim) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hcone _ (hseg r hr)
  obtain ⟨⟨h, h'⟩, hy, hSy⟩ := Finset.exists_mem_eq_sup' hne fun y => ev y.1 x - ev y.2 x
  obtain ⟨hh, hh'⟩ := Finset.mem_product.1 hy
  refine ⟨h, hh, h', hh', ?_⟩
  have hev : ∀ k, v k = t * ev k x := fun k => by
    have h1 : e.symm (pullClass pr v) = v := he v
    rw [hv, map_smul] at h1
    exact (DFunLike.congr_fun h1 k).symm
  rw [map_smul_eq_mul, Real.norm_of_nonneg ht, hpx, hev, hev, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hxS.trans hSy.le) ht

end Manifold3
