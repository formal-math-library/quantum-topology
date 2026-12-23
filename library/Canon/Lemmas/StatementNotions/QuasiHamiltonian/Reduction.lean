/-
The reduction argument for moment maps with values in a group.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Constructions
import Canon.Geometry.Manifold.QuotientManifold
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Geometry.Manifold.RegularValueOn
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ClassPreimage
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugationOrbit
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LocallyFree
import Canon.Lemmas.Geometry.Manifold.Slice.OrbitQuotient
import Canon.Lemmas.Geometry.Manifold.Slice.RegularFibre
import Canon.Lemmas.Manifold.SubmersionDescent

/-!
# Symplectic reduction at a value in a group

The reduction argument for an invariant two-form `σ` and a map `Φ : M → G`, equivariant for
conjugation, that uses only the following: `dσ` is pulled back from `G`, the contraction of `σ` with
the generating field of `ξ` is a fixed non-zero multiple of `Φ^*(θ + θ̄, ξ)`, and the kernel of `σ`
lies in the fields of the `ξ` with `Ad (Φ x) ξ = -ξ`.  So it does not depend on the sign of the
generating fields.
-/

open Set Function Module
open scoped Manifold ContDiff Topology

universe u v w

noncomputable section

namespace StatementNotions.QuasiHamiltonian

open LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] in
/-- At a regular point of the moment map the infinitesimal action is injective, for a moment map
condition up to a factor. -/
theorem injective_infinitesimalAt {m : OrthogonalStructure I G} (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace M]
    [ChartedSpace K M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {s : ℝ} (hs : s ≠ 0)
    (hΦ : ContMDiff J I ∞ Φ) (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hmom : ∀ (x : M) (ξ : E) (w : TangentSpace J x),
      (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) w = s *
        (2⁻¹ * m.bilin ξ (momentDeriv I J Φ x w + adjointEquiv I (Φ x) (momentDeriv I J Φ x w))))
    {x : M} (hsur : Surjective (mfderiv J I Φ x)) :
    Injective (infinitesimalAt (G := G) I J x) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have hsurj : Surjective (momentDeriv I J Φ x) := (bijective_mfderiv_inv_mul (Φ x)).2.comp hsur
  have hfix : (adjointEquiv I (Φ x)).symm ξ - ξ = 0 := by
    rw [← momentDeriv_infinitesimalAt ((hΦ x).mdifferentiableAt (by simp))
      (fun g => heq g x), hξ, map_zero]
  rw [sub_eq_zero] at hfix
  refine m.bilin_eq_zero hm ξ ?_
  obtain ⟨w, hw⟩ := hsurj ξ
  have h1 := hmom x ξ w
  have hA : adjointEquiv I (Φ x) ξ = ξ := by
    conv_lhs => rw [← hfix]
    exact (adjointEquiv I (Φ x)).apply_symm_apply ξ
  rw [hξ, hw, hA, map_add, map_zero, LinearMap.zero_apply] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_left hs
  linarith

variable [I.Boundaryless] [T2Space G] [CompactSpace G]

/-- **Reduction at a value in a group.** Let `σ` be an invariant two-form with `dσ = Φ^*χ` for some
three-form `χ` on `G`, whose contraction with the generating field of `ξ` is `s / 2` times
`Φ^*(θ + θ̄, ξ)` and whose kernel lies in the fields of the `ξ` with `Ad (Φ x) ξ = -ξ`. At a regular
value `μ` of `Φ` on whose level set the centraliser acts freely, the level set is a closed
submanifold, its quotient is a manifold, and one form on the quotient pulls back to the restriction
of `σ`; it is symplectic, also on the quotient of the preimage of the conjugacy class. -/
theorem exists_reduced_symplecticForm
    (m : OrthogonalStructure I G) (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
    [ContMDiffSMul I J ∞ G M]
    {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {s : ℝ} (hs : s ≠ 0)
    {χ : (g : G) → TangentSpace I g [⋀^Fin 3]→L[ℝ] ℝ}
    (hσ : Manifold.IsSmoothForm J σ) (hΦ : ContMDiff J I ∞ Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) σ = σ)
    (hd : Manifold.extDeriv J σ = Manifold.pullback J I Φ χ)
    (hmom : ∀ (x : M) (ξ : E) (w : TangentSpace J x),
      (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) w = s *
        (2⁻¹ * m.bilin ξ (momentDeriv I J Φ x w + adjointEquiv I (Φ x) (momentDeriv I J Φ x w))))
    (hker : ∀ (x : M) (u : TangentSpace J x), (∀ w, (σ x).toBilin u w = 0) →
      ∃ ξ, adjointEquiv I (Φ x) ξ = -ξ ∧ infinitesimalAt (G := G) I J x ξ = u) (μ : G)
    (hreg : Manifold.IsRegularValueOn J I Φ μ Set.univ)
    (hfree : ∀ (g : G) (x : M), g * μ = μ * g → Φ x = μ → g • x = x → g = 1) :
    IsClosed {x : M | Φ x = μ} ∧ T2Space (reducedSpace Φ μ) ∧
    SecondCountableTopology (reducedSpace Φ μ) ∧
    (∃ (k n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) {x : M // Φ x = μ})
      (_ : IsManifold (𝓡 k) ∞ {x : M // Φ x = μ})
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (reducedSpace Φ μ))
      (_ : IsManifold (𝓡 n) ∞ (reducedSpace Φ μ)),
      let π : {x : M // Φ x = μ} → reducedSpace Φ μ := Quotient.mk _
      Manifold.IsEmbeddedSubmanifold (𝓡 k) J (Subtype.val : {x : M // Φ x = μ} → M) ∧
      Manifold.IsQuotientManifold (𝓡 k) (𝓡 n) π ∧
      ∃ τ : SymplecticForm (𝓡 n) (reducedSpace Φ μ),
        Manifold.pullbackTwoForm (𝓡 k) (𝓡 n) π τ.toFun =
          Manifold.pullbackTwoForm (𝓡 k) J Subtype.val σ ∧
        (∀ τ' : (q : reducedSpace Φ μ) → TangentSpace (𝓡 n) q [⋀^Fin 2]→L[ℝ] ℝ,
          Manifold.pullbackTwoForm (𝓡 k) (𝓡 n) π τ' =
            Manifold.pullbackTwoForm (𝓡 k) J Subtype.val σ →
          τ' = τ.toFun) ∧
        ∃ (e : reducedSpace Φ μ ≃ₜ classReducedSpace Φ μ)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (classReducedSpace Φ μ))
          (_ : IsManifold (𝓡 n) ∞ (classReducedSpace Φ μ)),
          (∀ z : {x : M // Φ x = μ}, e (π z) =
            Quotient.mk _ ⟨z.1, z.2.symm ▸ IsConj.refl μ⟩) ∧
          ContMDiff (𝓡 n) (𝓡 n) ∞ e ∧ ContMDiff (𝓡 n) (𝓡 n) ∞ e.symm ∧
          ∃ τC : SymplecticForm (𝓡 n) (classReducedSpace Φ μ),
            Manifold.pullbackTwoForm (𝓡 n) (𝓡 n) e τC.toFun = τ.toFun) ∧
    (μ = 1 → Subgroup.centralizer ({μ} : Set G) = ⊤ ∧ ∀ x, IsConj μ (Φ x) ↔ Φ x = 1) := by
  have : ContinuousSMul G M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := J) (n := ∞)).continuous⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hΦc : Continuous Φ := hΦ.continuous
  let Z : Set M := Φ ⁻¹' {μ}
  let Γ : Subgroup G := Subgroup.centralizer ({μ} : Set G)
  have hΓmem : ∀ g, g ∈ Γ ↔ g * μ = μ * g := fun g => Subgroup.mem_centralizer_singleton_iff
  have hΓc : IsCompact (Γ : Set G) := by
    have he : (Γ : Set G) = {g | g * μ = μ * g} := Set.ext hΓmem
    rw [he]
    exact (isClosed_eq (continuous_id.mul continuous_const)
      (continuous_const.mul continuous_id)).isCompact
  -- the centraliser
  obtain ⟨j, c, hc⟩ : ∃ (j : ℕ) (c : Manifold.SliceAt I (EuclideanSpace ℝ (Fin j)) (Γ : Set G) 1),
      ∀ ξ : E, (∃ u : EuclideanSpace ℝ (Fin j),
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I c.param (c.proj 1) u : E) = ξ) ↔
        adjointRep I μ ξ = ξ := by
    obtain ⟨c⟩ := nonempty_sliceAt_centralizer (I := I) μ rfl (one_mem Γ)
    refine ⟨_, c, fun ξ => ?_⟩
    exact (SetLike.ext_iff.1 (range_mfderiv_param_centralizer μ
      (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm c) ξ).trans sub_eq_zero
  set a₀ := c.proj 1 with ha₀
  obtain ⟨ha₀V, ha₀1⟩ := c.param_proj 1 ⟨one_mem Γ, c.mem_U⟩
  have hcd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I c.param a₀ :=
    (c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds ha₀V)).mdifferentiableAt (by simp)
  -- the orbit maps
  have horb : ∀ (x : M) (u : EuclideanSpace ℝ (Fin j)),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) J (fun a => c.param a • x) a₀ u : F) =
        infinitesimalAt (G := G) I J x
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I c.param a₀ u) := fun x u =>
    mfderiv_comp_apply_of_eq (g := fun g : G => g • x) (f := c.param) a₀
      (mdifferentiableAt_orbitMap x 1) hcd ha₀1 u
  have hsur : ∀ z : Z, Surjective (mfderiv J I Φ (z : M)) := fun z =>
    (hreg z.1 trivial z.2).2
  have hinj : ∀ z : Z, Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) J (fun a => c.param a • (z : M)) a₀) := by
    intro z u u' huu
    have h1 : infinitesimalAt (G := G) I J (z : M)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I c.param a₀ u) = infinitesimalAt (G := G) I J
        (z : M) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I c.param a₀ u') :=
      (horb z u).symm.trans (Eq.trans huu (horb z u'))
    have h2 := injective_infinitesimalAt hm hs hΦ heq hmom (hsur z) h1
    have hpd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) c.proj (1 : G) :=
      (c.contMDiffOn_proj.contMDiffAt (c.isOpen_U.mem_nhds c.mem_U)).mdifferentiableAt (by simp)
    have hid : c.proj ∘ c.param =ᶠ[𝓝 a₀] id :=
      Filter.eventually_of_mem (c.isOpen_V.mem_nhds ha₀V) fun a ha => (c.proj_param a ha).2
    have h3 : ∀ w, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) c.proj 1
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I c.param a₀ w) = w := fun w => by
      have h4 := mfderiv_comp_apply_of_eq a₀ hpd hcd ha₀1 w
      rw [hid.mfderiv_eq, mfderiv_id] at h4
      exact h4.symm
    rw [← h3 u, h2, h3 u']
  -- the level set
  set k := finrank ℝ F - finrank ℝ E with hk
  have hkz : ∀ z : Z, finrank ℝ F = k + finrank ℝ E := fun z => by
    let L : F →ₗ[ℝ] E := (mfderiv J I Φ (z : M) : F →L[ℝ] E).toLinearMap
    have h1 : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 (hsur z)
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    rw [h1, finrank_top] at h2
    omega
  let d : ∀ z : Z, Manifold.SliceAt J (EuclideanSpace ℝ (Fin k)) Z z := fun z =>
    Classical.choice
      (Manifold.nonempty_sliceAt_fibre (hkz z) z.2 hΦ (hsur z))
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) Z := Manifold.sliceChartedSpace d
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) {x : M // Φ x = μ} :=
    Manifold.sliceChartedSpace d
  have hZ : IsManifold (𝓡 k) ∞ Z := Manifold.isManifold_slice d
  have : IsManifold (𝓡 k) ∞ {x : M // Φ x = μ} := hZ
  have hval : ContMDiff (𝓡 k) J ∞ (Subtype.val : Z → M) := Manifold.contMDiff_slice_val d
  have hrange : ∀ (z : Z) (w : F), (∃ u, (mfderiv (𝓡 k) J Subtype.val z u : F) = w) ↔
      momentDeriv I J Φ (z : M) w = 0 := by
    intro z w
    have h1 := Set.ext_iff.1
      (Manifold.range_mfderiv_slice_val_fibre (hkz z) hΦ d z (hsur z)) w
    refine h1.trans ?_
    exact ((map_eq_zero_iff _ (bijective_mfderiv_inv_mul (Φ (z : M))).1)).symm
  -- the orbit map
  let π : Z → reducedSpace Φ μ := Quotient.mk _
  have hq : Manifold.IsOrbitMap J Γ Z π := by
    refine ⟨fun g hg x hx => ?_, fun g _ => ContMDiffSMul.contMDiff_const_smul (I := I) g,
      isQuotientMap_quot_mk, fun z w => ?_⟩
    · show Φ (g • x) = μ
      rw [heq, show Φ x = μ from hx, (hΓmem g).1 hg, mul_inv_cancel_right]
    · refine ⟨fun he => ?_, fun ⟨g, hg, hgw⟩ => (Quotient.sound
        (s := (MulAction.orbitRel Γ M).comap (Subtype.val : Z → M)) (a := w) (b := z)
        ⟨⟨g, hg⟩, hgw⟩).symm⟩
      obtain ⟨g, hg⟩ := Quotient.exact he.symm
      exact ⟨g.1, g.2, hg⟩
  set n := k - j with hn
  have hmz : ∀ z : Z, finrank ℝ (EuclideanSpace ℝ (Fin k)) =
      finrank ℝ (EuclideanSpace ℝ (Fin j)) + n := by
    intro z
    let L : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] F :=
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) J (fun a => c.param a • (z : M)) a₀ :
        EuclideanSpace ℝ (Fin j) →L[ℝ] F).toLinearMap
    let W : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] F :=
      (mfderiv (𝓡 k) J (Subtype.val : Z → M) z : EuclideanSpace ℝ (Fin k) →L[ℝ] F).toLinearMap
    have hle : LinearMap.range L ≤ LinearMap.range W := by
      rintro _ ⟨u, rfl⟩
      refine (hrange z _).2 ?_
      show momentDeriv I J Φ (z : M) (L u) = 0
      refine (congrArg _ (horb z u)).trans ((momentDeriv_infinitesimalAt
        ((hΦ _).mdifferentiableAt (by simp))
        (fun g => heq g z.1) _).trans ?_)
      rw [show Φ (z : M) = μ from z.2]
      exact (sub_eq_zero (G := E)).2
        ((LinearEquiv.symm_apply_eq _).2 ((hc _).1 ⟨u, rfl⟩).symm)
    have := Submodule.finrank_mono hle
    rw [LinearMap.finrank_range_of_inj (f := L) (hinj z),
      LinearMap.finrank_range_of_inj (f := W) (Manifold.injective_mfderiv_slice_val d z)] at this
    simp only [finrank_euclideanSpace_fin] at this ⊢
    omega
  let D : ∀ z : Z, Manifold.OrbitSliceAt J (EuclideanSpace ℝ (Fin n)) Γ Z (z : M) := fun z =>
    Classical.choice (Manifold.nonempty_orbitSliceAt hΓc hq.smul_mem c (d z) z.2 (hmz z)
      (fun g hg hgz => hfree g z ((hΓmem g).1 hg) z.2 hgz) (hinj z))
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (reducedSpace Φ μ) := hq.chartedSpace D
  have hQ : IsManifold (𝓡 n) ∞ (reducedSpace Φ μ) := hq.isManifold D
  have hπ : ContMDiff (𝓡 k) (𝓡 n) ∞ π := hq.contMDiff D d
  have hπd : ∀ z, Surjective (mfderiv (𝓡 k) (𝓡 n) π z) := hq.surjective_mfderiv D d
  have hvert : ∀ (z : Z) (v : EuclideanSpace ℝ (Fin k)), mfderiv (𝓡 k) (𝓡 n) π z v = 0 ↔
      ∃ ξ : E, adjointEquiv I (Φ (z : M)) ξ = ξ ∧
        infinitesimalAt (G := G) I J (z : M) ξ = mfderiv (𝓡 k) J Subtype.val z v := by
    intro z v
    refine (hq.mfderiv_eq_zero_iff D d c (by rw [hmz z, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]) z
      (hinj z) v).trans ⟨fun ⟨u, hu⟩ => ⟨_, ?_, (horb z u).symm.trans hu⟩, ?_⟩
    · rw [show Φ (z : M) = μ from z.2]
      exact (hc _).1 ⟨u, rfl⟩
    · rintro ⟨ξ, hξ, hξv⟩
      rw [adjointEquiv_apply, show Φ (z : M) = μ from z.2] at hξ
      obtain ⟨u, rfl⟩ := (hc ξ).2 hξ
      exact ⟨u, (horb z u).trans hξv⟩
  -- the restricted form
  set α := Manifold.pullback (𝓡 k) J (Subtype.val : Z → M) σ with hαdef
  have hα : ∀ (z : Z) (u v : EuclideanSpace ℝ (Fin k)), α z ![u, v] =
      σ z.1 ![mfderiv (𝓡 k) J Subtype.val z u, mfderiv (𝓡 k) J Subtype.val z v] := by
    intro z u v
    rw [hαdef, Manifold.pullback_apply]
    exact congrArg (σ z.1) (funext fun i => by fin_cases i <;> rfl)
  have hαs : Manifold.IsSmoothForm (𝓡 k) α := hσ.pullback hval
  have hαd : Manifold.extDeriv (𝓡 k) α = 0 := by
    rw [hαdef, Manifold.extDeriv_pullback hσ hval, hd]
    funext z
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply]
    show (Manifold.pullback J I Φ χ (z : M) fun i => mfderiv (𝓡 k) J Subtype.val z (v i)) = 0
    rw [Manifold.pullback_apply]
    refine ContinuousAlternatingMap.map_coord_zero _ 0 ?_
    exact (Set.ext_iff.1 (Manifold.range_mfderiv_slice_val_fibre (hkz z) hΦ d z
      (hsur z)) _).1 ⟨v 0, rfl⟩
  have hfirst : ∀ (z : Z) (u v : EuclideanSpace ℝ (Fin k)),
      mfderiv (𝓡 k) (𝓡 n) π z u = 0 → α z ![u, v] = 0 := by
    intro z u v hu
    obtain ⟨ξ, -, hξu⟩ := (hvert z u).1 hu
    rw [hα, ← hξu]
    have h1 := hmom (z : M) ξ (mfderiv (𝓡 k) J Subtype.val z v)
    rw [(hrange z _).1 ⟨v, rfl⟩, map_zero, add_zero, map_zero, mul_zero, mul_zero] at h1
    exact h1
  obtain ⟨η, hη⟩ : ∃ η, Manifold.pullback (𝓡 k) (𝓡 n) π η = α := by
    refine Manifold.exists_pullback_eq_of_basic (α := α)
        (fun z => (hπ z).mdifferentiableAt (by simp))
      hq.isQuotientMap.surjective hπd ?_ ?_
    · intro z v ⟨i, hi⟩
      have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
      fin_cases i
      · rw [hv]; exact hfirst z _ _ hi
      · rw [hv]
        show (α z).toBilin (v 0) (v 1) = 0
        rw [← (α z).isAlt_toBilin.neg (v 1) (v 0)]
        exact neg_eq_zero.2 (hfirst z _ _ hi)
    · intro a b hab
      obtain ⟨g, hg, hgab⟩ := (hq.apply_eq_iff a b).1 hab
      let gs : Z → Z := fun z => ⟨g • (z : M), hq.smul_mem g hg _ z.2⟩
      have hgs : ContMDiff (𝓡 k) (𝓡 k) ∞ gs :=
        Manifold.contMDiff_slice_of_comp_val d
          ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).comp hval)
      refine ⟨gs, (hgs a).mdifferentiableAt (by simp), Subtype.ext hgab,
        Filter.Eventually.of_forall fun z => ((hq.apply_eq_iff z (gs z)).2 ⟨g, hg, rfl⟩).symm, ?_⟩
      have hd : ∀ u : EuclideanSpace ℝ (Fin k),
          (mfderiv (𝓡 k) J Subtype.val (gs a) (mfderiv (𝓡 k) (𝓡 k) gs a u) : F) =
            mfderiv J J (fun y : M => g • y) a (mfderiv (𝓡 k) J Subtype.val a u) := fun u =>
        (mfderiv_comp_apply a ((hval _).mdifferentiableAt (by simp))
          ((hgs a).mdifferentiableAt (by simp)) u).symm.trans
        (mfderiv_comp_apply a (mdifferentiableAt_const_smul I g _)
          ((hval a).mdifferentiableAt (by simp)) u)
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [Manifold.pullback_apply, hαdef, Manifold.pullback_apply, Manifold.pullback_apply]
      conv_rhs => rw [← hinv g, Manifold.pullback_apply]
      exact congrArg (σ (g • (a : M))) (funext fun i => hd (v i))
  have hτ : ∀ (z : Z) (u v : EuclideanSpace ℝ (Fin k)),
      η (π z) ![mfderiv (𝓡 k) (𝓡 n) π z u, mfderiv (𝓡 k) (𝓡 n) π z v] = α z ![u, v] := by
    intro z u v
    rw [← hη, Manifold.pullback_apply]
    exact congrArg (η (π z)) (funext fun i => by fin_cases i <;> rfl)
  obtain ⟨τ, hτη⟩ := Manifold.exists_symplecticForm
    (Manifold.isSmoothForm_of_pullback_submersion hπ hq.isQuotientMap.surjective hπd (by rwa [hη]))
    (Manifold.extDeriv_eq_zero_of_pullback hπ hq.isQuotientMap.surjective hπd (by rwa [hη])
      (by rwa [hη]))
    (by
      intro q v hv
      obtain ⟨z, rfl⟩ := hq.isQuotientMap.surjective q
      obtain ⟨u, rfl⟩ := hπd z v
      have halt : (s⁻¹ • (σ z.1).toBilin).IsAlt := fun a =>
        (congrArg (s⁻¹ * ·) ((σ z.1).isAlt_toBilin a)).trans (mul_zero _)
      refine (hvert z u).2 ((_root_.QuasiHamiltonian.levelKer_iff (m.bilin_eq_zero hm)
        (m.bilin_adjointEquiv (Φ (z : M))) halt
        (fun ξ w => (congrArg (s⁻¹ * ·) (hmom z ξ w)).trans (inv_mul_cancel_left₀ hs _))
        (momentDeriv_infinitesimalAt ((hΦ _).mdifferentiableAt (by simp)) fun g => heq g z.1)
        (fun u hu => hker z u fun w =>
          (mul_eq_zero.1 (hu w)).resolve_left (inv_ne_zero hs)) _).1
        ⟨(hrange z _).1 ⟨u, rfl⟩, fun w hw => ?_⟩)
      obtain ⟨w, rfl⟩ := (hrange z w).2 hw
      exact (congrArg (s⁻¹ * ·) ((hα z u w).symm.trans ((hτ z u w).symm.trans (hv _)))).trans
        (mul_zero _))
  refine ⟨isClosed_eq hΦc continuous_const, hq.t2Space hΓc,
    hq.secondCountableTopology, ⟨k, n, Manifold.sliceChartedSpace d, hZ, hq.chartedSpace D, hQ,
      ⟨Topology.IsEmbedding.subtypeVal, hval, Manifold.injective_mfderiv_slice_val d⟩,
      ⟨hq.isQuotientMap.surjective, hπ, hπd⟩,
      τ, ?_, fun τ' hτ' => ?_, ?_⟩, fun hμ => ?_⟩
  · rw [hτη]
    exact hη
  · refine funext fun q => ?_
    obtain ⟨z, hz⟩ := hq.isQuotientMap.surjective q
    subst hz
    refine ContinuousAlternatingMap.ext fun v => ?_
    choose u hu using fun i => hπd z (v i)
    have hv : v = fun i => mfderiv (𝓡 k) (𝓡 n) π z (u i) := funext fun i => (hu i).symm
    rw [hv, hτη]
    exact (congrArg (fun φ => φ z u) hτ').trans (congrArg (fun φ => φ z u) hη).symm
  · obtain ⟨e, he⟩ := exists_homeomorph_classPreimage hΦc heq μ
    obtain ⟨hcs, hmf, he1, he2, τC, hτC⟩ := τ.exists_of_homeomorph e
    refine ⟨e, hcs, hmf, he, he1, he2, τC, ?_⟩
    refine funext fun q => ContinuousAlternatingMap.ext fun v => ?_
    refine Eq.trans (congrArg (τC.toFun (e q)) (funext fun i => ?_)) ((hτC q (v 0) (v 1)).trans
      (congrArg (τ.toFun q) (funext fun i => ?_)))
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  · subst hμ
    refine ⟨eq_top_iff.2 fun g _ => (hΓmem g).2 (by rw [mul_one, one_mul]), fun x => ?_⟩
    exact isConj_one_right

end StatementNotions.QuasiHamiltonian
