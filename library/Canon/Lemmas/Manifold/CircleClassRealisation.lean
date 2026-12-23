/-
Every class of `H¹(M; ℤ)` comes from a smooth map to the circle.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Topology.CircleClass
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Realising classes by smooth maps to the circle

For a homomorphism `φ : π₁(M, x₀) → ℤ` of a compact manifold take the covering with deck
transformations `ℤ` whose holonomy is `φ`.  Averaging the sheet numbers of finitely many local
sections by a smooth partition of unity gives a real function that increases by `1` under the
generator, and its exponential is a smooth map to the circle inducing `φ`.

## Main results

* `Manifold.exists_equivariant_sheetSum`
* `Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq`
-/

open scoped Topology Manifold ContDiff
open Set Filter Real

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [ChartedSpace H M] in
/-- A covering with deck transformations `ℤ` has an open section near each point of the base. -/
theorem exists_openSection {X : Type*} [TopologicalSpace X] [MulAction (Multiplicative ℤ) X]
    {p : X → M}
    (hp : IsQuotientCoveringMap p (Multiplicative ℤ)) (x : M) :
    ∃ (V : Set M) (s : M → X), IsOpen V ∧ x ∈ V ∧ ContinuousOn s V ∧
      (∀ y ∈ V, p (s y) = y) ∧ IsOpen (s '' V) := by
  obtain ⟨a, rfl⟩ := hp.surjective x
  obtain ⟨φ, ha, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph a
  refine ⟨φ.target, φ.symm, φ.open_target, hφ ▸ φ.map_source ha, φ.continuousOn_symm,
    fun y hy => hφ.symm ▸ φ.right_inv hy, ?_⟩
  rw [φ.symm_image_target_eq_source]
  exact φ.open_source

/-- A covering of a compact manifold with deck transformations `ℤ` carries a function that is
equivariant for translation and smooth through local sections: its exponential descends to a
smooth map to the circle. -/
theorem exists_equivariant_sheetSum {X : Type*} [TopologicalSpace X]
    [MulAction (Multiplicative ℤ) X] {p : X → M} (hp : IsQuotientCoveringMap p (Multiplicative ℤ)) :
    ∃ (u : X → ℝ) (f : C(M, Circle)), Continuous u ∧
      (∀ (g : Multiplicative ℤ) a, u (g • a) = (g.toAdd : ℤ) + u a) ∧
      (∀ a, f (p a) = Circle.exp (2 * π * u a)) ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (f x : ℂ) := by
  classical
  have := hp.toContinuousConstSMul
  have hfree := hp.isCancelSMul
  choose V s hV hxV hs hps hsV using exists_openSection hp
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : t => V i) (fun i => hV i) fun x hx => by
      simpa [mem_iUnion] using ht hx
  -- the sheet numbers
  have hdiv : ∀ (i : M) (a : X), p a ∈ V i → ∃ g : Multiplicative ℤ, g • s i (p a) = a :=
    fun i a ha => hp.apply_eq_iff_mem_orbit.1 (hps i _ ha).symm
  let n : M → X → ℤ := fun i a =>
    if ha : p a ∈ V i then (hdiv i a ha).choose.toAdd else 0
  have hn : ∀ i a, p a ∈ V i → ∀ g : Multiplicative ℤ, g • s i (p a) = a → n i a = g.toAdd := by
    intro i a ha g hg
    have h : (hdiv i a ha).choose = g :=
      hfree.right_cancel _ _ (s i (p a)) ((hdiv i a ha).choose_spec.trans hg.symm)
    simp [n, ha, h]
  have hnsmul : ∀ (i : M) a (g : Multiplicative ℤ), p a ∈ V i →
      n i (g • a) = g.toAdd + n i a := by
    intro i a g ha
    obtain ⟨g', hg'⟩ := hdiv i a ha
    have hpg : p (g • a) = p a := hp.map_smul g
    rw [hn i _ (hpg ▸ ha) (g * g') (by rw [hpg, mul_smul, hg']), hn i a ha g' hg', toAdd_mul]
  have hloc : ∀ i a, p a ∈ V i → ∀ᶠ b in 𝓝 a, n i b = n i a := fun i a ha => by
    obtain ⟨g, hg⟩ := hdiv i a ha
    have ho : IsOpen ((fun b => g • b) '' (s i '' V i)) :=
      (Homeomorph.smul g).isOpenMap _ (hsV i)
    filter_upwards [ho.mem_nhds ⟨_, mem_image_of_mem _ ha, hg⟩] with b hb
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hb
    have hpb : p (g • s i y) = y := (hp.map_smul g).trans (hps i y hy)
    rw [hn i _ (hpb.symm ▸ hy) g (by rw [hpb]), hn i a ha g hg]
  let u : X → ℝ := fun a => ∑ i, ρ i (p a) * (n i a : ℝ)
  have hzero : ∀ (i : t) x, x ∉ V i → ρ i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hρ i h)
  have hsum : ∀ x, ∑ i, ρ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have hequiv : ∀ (g : Multiplicative ℤ) a, u (g • a) = (g.toAdd : ℤ) + u a := fun g a => by
    simp only [u, hp.map_smul g]
    rw [← one_mul ((g.toAdd : ℤ) : ℝ), ← hsum (p a), Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : p a ∈ V i
    · rw [hnsmul i a g hi]
      push_cast
      ring
    · simp [hzero i _ hi]
  have hterm : ∀ (i : t) a, ∀ᶠ b in 𝓝 a, ρ i (p b) * (n i b : ℝ) = ρ i (p b) * (n i a : ℝ) := by
    intro i a
    by_cases hi : p a ∈ V i
    · filter_upwards [hloc i a hi] with b hb
      rw [hb]
    · have : p a ∉ tsupport (ρ i) := fun h => hi (hρ i h)
      filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds this)] with b hb
      simp [image_eq_zero_of_notMem_tsupport (hb : p b ∉ tsupport (ρ i))]
  have hueq : ∀ a, ∀ᶠ b in 𝓝 a, u b = ∑ i, ρ i (p b) * (n i a : ℝ) := fun a => by
    filter_upwards [eventually_all.2 fun i => hterm i a] with b hb
    exact Finset.sum_congr rfl fun i _ => hb i
  have hu : Continuous u := continuous_iff_continuousAt.2 fun a =>
    (continuous_finsetSum _ fun i _ =>
      ((ρ i).contMDiff.continuous.comp hp.continuous).mul continuous_const).continuousAt.congr
      (EventuallyEq.symm (hueq a))
  have hF : ∀ a b, p a = p b → Circle.exp (2 * π * u a) = Circle.exp (2 * π * u b) := by
    intro a b h
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 h
    rw [hequiv, mul_add, Circle.exp_add, mul_comm (2 * π) ((g.toAdd : ℤ) : ℝ),
      Circle.exp_int_mul_two_pi, one_mul]
  let F : M → Circle := fun x => Circle.exp (2 * π * u (hp.surjective x).choose)
  have hFp : ∀ a, F (p a) = Circle.exp (2 * π * u a) := fun a =>
    hF _ a (hp.surjective (p a)).choose_spec
  have hFc : Continuous F := hp.toIsQuotientMap.continuous_iff.2 ((Circle.exp.continuous.comp
    (continuous_const.mul hu)).congr fun a => (hFp a).symm)
  refine ⟨u, ⟨F, hFc⟩, hu, hequiv, hFp, fun x => ?_⟩
  have hsm : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y =>
      (Circle.exp (2 * π * ∑ i, ρ i y * (n i (s x x) : ℝ)) : ℂ) := by
    have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => 2 * π * ∑ i, ρ i y * (n i (s x x) : ℝ) :=
      contMDiff_const.mul (contMDiff_finsetSum fun i _ => (ρ i).contMDiff.mul contMDiff_const)
    have h2 : ContDiff ℝ ∞ fun r : ℝ => (Circle.exp r : ℂ) := by
      simp only [Circle.coe_exp]
      exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    exact h2.contMDiff.comp h1
  refine (hsm x).congr_of_eventuallyEq ?_
  have hsx : Tendsto (s x) (𝓝 x) (𝓝 (s x x)) :=
    ((hs x).continuousAt ((hV x).mem_nhds (hxV x))).tendsto
  filter_upwards [(hV x).mem_nhds (hxV x), hsx.eventually (hueq (s x x))] with y hy hy'
  show ((F y : Circle) : ℂ) = _
  conv_lhs => rw [← hps x y hy, hFp, hy', hps x y hy]

/-- **Every class comes from a smooth map to the circle.**  A homomorphism `π₁(M, x₀) → ℤ` of a
compact path connected manifold is induced by a smooth map to the circle. -/
theorem exists_contMDiff_circle_fundamentalGroupEquiv_eq [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (hM : SemilocallySimplyConnected M) {x₀ : M}
    (φ : FundamentalGroup M x₀ →* Multiplicative ℤ) :
    ∃ f : C(M, Circle), ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) ∧
      ∀ γ, Circle.fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ := by
  obtain ⟨X, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Multiplicative ℤ)
      ((MulOpposite.opMulEquiv (M := Multiplicative ℤ)).toMonoidHom.comp φ) hM
  obtain ⟨u, f, hu, hequiv, hf, hfs⟩ := exists_equivariant_sheetSum (I := I) hp
  refine ⟨f, hfs, fun γ => ?_⟩
  obtain ⟨γ', rfl⟩ : ∃ γ' : Path x₀ x₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') = γ :=
    Path.Homotopic.Quotient.mk_surjective γ
  have hmon : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) • e.1 =
      hp.isCoveringMap.monodromy (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) e := by
    have h := hp.unop_fundamentalGroupToMulOpposite_smul (e := e)
      (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'))
    rw [he] at h
    exact h
  set L := hp.isCoveringMap.liftPath γ' e.1 (γ'.source.trans e.2.symm) with hL
  let Γ : C(unitInterval, ℝ) :=
    ⟨fun τ => 2 * π * u (L τ), continuous_const.mul (hu.comp L.continuous)⟩
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ'.map f.continuous) Γ (fun τ => ?_)
    (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'))).toAdd).2 ?_
  · show Circle.exp (2 * π * u (L τ)) = f (γ' τ)
    rw [← hf]
    exact congrArg f (congrFun (hp.isCoveringMap.liftPath_lifts ..) τ)
  · show 2 * π * u (L 1) = 2 * π * u (L 0) + _
    have h1 : L 1 = φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) • e.1 := hmon.symm
    rw [h1, hequiv, hp.isCoveringMap.liftPath_zero]
    ring

end Manifold
