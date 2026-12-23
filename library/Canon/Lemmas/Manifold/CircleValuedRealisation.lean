/-
Every homomorphism from the first homology of a manifold to the integers is the class of a
smooth map to the circle.
-/
import Canon.Lemmas.CWComplex.CircleRing
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Manifold.Period
import Mathlib.Algebra.Module.PID
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Realisation of first cohomology classes by smooth maps to the circle

A homomorphism `α : H₁(X) → ℤ` gives a path transport with values in `ℤ`: join the ends of a
path to the base points of their path components by chosen paths, and apply `α` to the class of
the resulting loop.  On a manifold the transports along short paths out of the points of a
cover are averaged with a smooth partition of unity; the exponential of this average is smooth,
because the transports differ by locally constant integers, and it winds by `α`.  When the
manifold is compact its first homology is finitely generated, so these maps separate the classes
of infinite order.

## Main results

* `AlgebraicTopology.exists_pathTransport_eq`: a homomorphism `α : H₁(X) → ℤ` extends to a path
  transport, which is `α` on loops.
* `Manifold.exists_contMDiff_isWindingHom`: every such `α` is the class of a smooth map to the
  unit circle.
* `AddCommGroup.mem_torsion_of_forall_eq_zero`: in a finitely generated abelian group an element
  killed by every homomorphism to `ℤ` has finite order.
* `Manifold.mk_eq_mk_of_forall_isWindingHom`: on a compact manifold two first homology classes
  on which every smooth map to the circle takes the same value are equal modulo torsion.
-/

open CategoryTheory Set
open scoped Manifold ContDiff Topology

/-- In a finitely generated abelian group an element killed by every homomorphism to the
integers has finite order. -/
theorem AddCommGroup.mem_torsion_of_forall_eq_zero {A : Type*} [AddCommGroup A]
    [Module.Finite ℤ A] {g : A} (h : ∀ α : A →+ ℤ, α g = 0) : g ∈ AddCommGroup.torsion A := by
  let N := Submodule.torsion ℤ A
  have : Module.Finite ℤ (A ⧸ N) := Module.Finite.quotient ℤ N
  have : Module.Free ℤ (A ⧸ N) := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ (A ⧸ N)
  have h0 : N.mkQ g = 0 := b.repr.injective <| by
    ext i
    rw [map_zero, Finsupp.zero_apply]
    exact h ((b.coord i).comp N.mkQ).toAddMonoidHom
  obtain ⟨⟨a, ha⟩, hag⟩ :=
    (Submodule.mem_torsion_iff g).1 ((Submodule.Quotient.mk_eq_zero N).1 h0)
  refine (AddCommGroup.mem_torsion g).2 (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨a, ?_, hag⟩)
  exact mem_nonZeroDivisors_iff_ne_zero.1 ha

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- A homomorphism `α : H₁(X) → ℤ` extends to a path transport with values in `ℤ`, written
multiplicatively, whose value on every loop is `α` of the homology class of the loop. -/
theorem exists_pathTransport_eq
    (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ) :
    ∃ τ : PathTransport X (Multiplicative ℤ), ∀ (x : X) (γ : Path x x),
      τ.toFun γ = Multiplicative.ofAdd (α (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) := by
  classical
  let b : X → X := fun y => Quotient.out (Quotient.mk (pathSetoid X) y)
  let p : ∀ y, Path (b y) y := fun y => (Quotient.mk_out (s := pathSetoid X) y).somePath
  have hb : ∀ {x y : X}, Path x y → b x = b y := fun γ =>
    congrArg Quotient.out (Quotient.sound ⟨γ⟩)
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  let one : A := (coeffEquiv.{0} ℤ).symm 1
  -- the class modulo boundaries of a path
  let P : ∀ {x y : X}, Path x y → ↑((Hurewicz.chains X A).opcycles 1) := fun γ =>
    (Hurewicz.pathClass A γ).hom one
  have hPtrans : ∀ {x y z : X} (γ : Path x y) (δ : Path y z), P (γ.trans δ) = P γ + P δ :=
    fun γ δ => by
      simp only [P, Hurewicz.pathClass_trans, ModuleCat.hom_add, LinearMap.add_apply]
  have hPsymm : ∀ {x y : X} (γ : Path x y), P γ.symm = -P γ := fun γ => by
    simp only [P, Hurewicz.pathClass_symm, ModuleCat.hom_neg, LinearMap.neg_apply]
  have hPcast : ∀ {x y x' y' : X} (γ : Path x y) (hx : x' = x) (hy : y' = y),
      P (γ.cast hx hy) = P γ := fun γ hx hy => by subst hx hy; rfl
  let ι : ↑(((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj A).obj (TopCat.of X)) →+
      ↑((Hurewicz.chains X A).opcycles 1) :=
    ((Hurewicz.chains X A).homologyι 1).hom.toAddMonoidHom
  have hι : Function.Injective ι :=
    (ModuleCat.mono_iff_injective ((Hurewicz.chains X A).homologyι 1)).1 inferInstance
  -- the class of the loop obtained by joining the ends of a path to the base point
  let z : ∀ {x y : X}, Path x y →
      ↑(((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj A).obj (TopCat.of X)) :=
    fun {x y} γ => Hurewicz.loopClass (coeffEquiv.{0} ℤ) (b x) (Additive.ofMul
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((p x).trans (γ.trans ((p y).symm.cast rfl (hb γ)))))))
  have hz : ∀ {x y : X} (γ : Path x y), ι (z γ) = P (p x) + P γ - P (p y) := fun {x y} γ => by
    refine (Hurewicz.homologyι_loopClass_mk (coeffEquiv.{0} ℤ) _).trans ?_
    show P ((p x).trans (γ.trans ((p y).symm.cast rfl (hb γ)))) = _
    rw [hPtrans, hPtrans, hPcast, hPsymm]
    abel
  refine ⟨⟨fun {x y} γ => Multiplicative.ofAdd (α (z γ)), fun {x y w} γ δ => ?_,
    fun {x y γ γ'} h => ?_⟩, fun x γ => ?_⟩
  · rw [← ofAdd_add, ← map_add]
    congr 2
    apply hι
    rw [map_add, hz, hz, hz, hPtrans]
    abel
  · congr 2
    apply hι
    rw [hz, hz]
    simp only [P, Hurewicz.pathClass_eq_of_homotopic A h]
  · show Multiplicative.ofAdd (α (z γ)) = _
    congr 2
    apply hι
    rw [hz]
    refine Eq.trans ?_ (Hurewicz.homologyι_loopClass_mk (coeffEquiv.{0} ℤ) γ).symm
    show P (p x) + P γ - P (p x) = P γ
    abel

end AlgebraicTopology

namespace Manifold

open AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyPathConnectedSpace M]

/-- **Every class of `H¹(M; ℤ) = Hom(H₁(M), ℤ)` is that of a smooth map to the unit circle.** -/
theorem exists_contMDiff_isWindingHom
    (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ) :
    ∃ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ IsWindingHom F α := by
  classical
  obtain ⟨τ, hτ⟩ := exists_pathTransport_eq α
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M
  choose V hVo hxV _ hVp hVs using fun c : M =>
    hX.exists_isOpen_isPathConnected (x := c) (N := univ) Filter.univ_mem
  -- the transport inside `V c` from `c`
  let ν : M → M → ℤ := fun c y => if h : y ∈ V c then
    Multiplicative.toAdd (τ.toFun ((hVp c).joinedIn c (hxV c) y h).somePath) else 0
  have hν : ∀ {c y z : M} (γ : Path y z), (∀ t, γ t ∈ V c) →
      ν c z = ν c y + Multiplicative.toAdd (τ.toFun γ) := fun {c y z} γ hγ => by
    have hy : y ∈ V c := γ.source ▸ hγ 0
    have hz : z ∈ V c := γ.target ▸ hγ 1
    simp only [ν, dif_pos hy, dif_pos hz]
    rw [← toAdd_mul, ← τ.map_trans]
    congr 1
    refine τ.map_homotopic (hVs c _ _ ((hVp c).joinedIn c (hxV c) z hz).somePath_mem fun t => ?_)
    rw [Path.trans_apply]
    split_ifs
    · exact ((hVp c).joinedIn c (hxV c) y hy).somePath_mem _
    · exact hγ _
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (M := M) isClosed_univ V hVo
    fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  let G : M → ℝ := fun y => ∑ᶠ c, f c y • (-(ν c y : ℝ))
  -- two transports differ by locally constant integers
  have hdiff : ∀ {c k y₀ : M}, y₀ ∈ V c → y₀ ∈ V k →
      ∀ᶠ y in 𝓝 y₀, ν c y - ν k y = ν c y₀ - ν k y₀ := fun {c k y₀} hc hk => by
    have hW : IsOpen (V c ∩ V k) := (hVo c).inter (hVo k)
    have h0 : y₀ ∈ V c ∩ V k := ⟨hc, hk⟩
    filter_upwards [(hW.pathComponentIn y₀).mem_nhds (mem_pathComponentIn_self h0)] with y hy
    have hj : JoinedIn (V c ∩ V k) y₀ y := hy
    rw [hν hj.somePath fun t => (hj.somePath_mem t).1,
      hν hj.somePath fun t => (hj.somePath_mem t).2]
    ring
  have hG : ∀ {k y₀ : M}, y₀ ∈ V k →
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y => G y + (ν k y : ℝ)) y₀ := fun {k y₀} hk => by
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ∑ᶠ c, f c y • -((ν c y - ν k y : ℤ) : ℝ)) y₀ :=
      f.contMDiffAt_finsum fun c hc => (contMDiffAt_const
        (c := -((ν c y₀ - ν k y₀ : ℤ) : ℝ))).congr_of_eventuallyEq <| by
          filter_upwards [hdiff (hf c hc) hk] with y hy
          rw [hy]
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    show G y + (ν k y : ℝ) = _
    have hfin : (Function.support fun c => f c y).Finite := f.locallyFinite.point_finite y
    have hsum : ∀ g : M → ℝ, (Function.support fun c => f c y • g c).Finite := fun g =>
      hfin.subset fun c hc h0 => hc <| by
        show f c y • g c = 0
        rw [show f c y = 0 from h0, zero_smul]
    have hk' : (ν k y : ℝ) = ∑ᶠ c, f c y • (ν k y : ℝ) := by
      rw [← finsum_smul, f.sum_eq_one (mem_univ y), one_smul]
    rw [hk', ← finsum_add_distrib (hsum _) (hsum _)]
    refine finsum_congr fun c => ?_
    rw [← smul_add]
    push_cast
    ring_nf
  let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * t * Complex.I)
  have he : ContDiff ℝ ∞ e :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  have heZ : ∀ (t : ℝ) (n : ℤ), e (t + n) = e t := fun t n => by
    simp only [e]
    rw [show (2 : ℂ) * Real.pi * ((t + n : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (t : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => e (G y)) := fun y₀ => by
    refine (he.contDiffAt.comp_contMDiffAt (hG (hxV y₀))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    exact (heZ _ _).symm
  refine ⟨fun y => e (G y), hF, hF.continuous, fun y => ?_, fun σ θ hσ hθ => ?_⟩
  · simp only [e]
    rw [show (2 : ℂ) * Real.pi * (G y : ℂ) * Complex.I =
      ((2 * Real.pi * G y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · let γ := simplexLoop σ hσ.symm
    -- the continuous lift along the loop
    let T : unitInterval → ℤ := fun t => Multiplicative.toAdd (τ.toFun (γ.subpath 0 t))
    let L : unitInterval → ℝ := fun t => G (γ t) + (T t : ℝ)
    have hL : Continuous L := continuous_iff_continuousAt.2 fun t₀ => by
      obtain ⟨k, hk, hkV⟩ : ∃ k, k = γ t₀ ∧ γ t₀ ∈ V k := ⟨_, rfl, hxV _⟩
      obtain ⟨a, b, hab, hsub⟩ : ∃ a b : ℝ, (t₀ : ℝ) ∈ Ioo a b ∧
          ∀ t : unitInterval, (t : ℝ) ∈ Ioo a b → γ t ∈ V k := by
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
          (γ.continuous.continuousAt.preimage_mem_nhds ((hVo k).mem_nhds hkV))
        refine ⟨(t₀ : ℝ) - ε, (t₀ : ℝ) + ε, ⟨by linarith, by linarith⟩, fun t ht => hball ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have heq : ∀ᶠ t in 𝓝 t₀, L t =
          (G (γ t) + (ν k (γ t) : ℝ)) + ((T t₀ - ν k (γ t₀) : ℤ) : ℝ) := by
        filter_upwards [(isOpen_Ioo.preimage continuous_subtype_val).mem_nhds hab] with t ht
        have hmem : ∀ s, γ.subpath t₀ t s ∈ V k := fun s => by
          have hr : γ.subpath t₀ t s ∈ range (γ.subpath t₀ t) := ⟨s, rfl⟩
          rw [Path.range_subpath] at hr
          obtain ⟨r, hr, hrs⟩ := hr
          rw [← hrs]
          exact hsub r ((convex_Ioo a b).ordConnected.out
            (show ((min t₀ t : unitInterval) : ℝ) ∈ Ioo a b by
              rcases min_choice t₀ t with h | h <;> rw [h] <;> assumption)
            (show ((max t₀ t : unitInterval) : ℝ) ∈ Ioo a b by
              rcases max_choice t₀ t with h | h <;> rw [h] <;> assumption)
            ⟨Subtype.coe_le_coe.2 hr.1, Subtype.coe_le_coe.2 hr.2⟩)
        have h2 : T t = T t₀ + Multiplicative.toAdd (τ.toFun (γ.subpath t₀ t)) := by
          simp only [T]
          rw [← toAdd_mul, τ.map_subpath_mul]
        show G (γ t) + (T t : ℝ) = _
        rw [h2, hν _ hmem]
        push_cast
        ring
      refine ContinuousAt.congr ?_ (heq.mono fun t ht => ht.symm)
      exact (ContinuousAt.comp (g := fun y => G y + (ν k y : ℝ))
        (hG hkV).continuousAt
        (γ.continuous.continuousAt (x := t₀))).add continuousAt_const
    let θ' : unitInterval → ℝ := fun t => θ (stdSimplexHomeomorphUnitInterval.symm t)
    have hint : ∀ t, ∃ n : ℤ, θ' t - L t = n := fun t => by
      have h1 : e (θ' t) = e (L t) := by
        rw [heZ]
        exact (hθ _).symm
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      refine ⟨n, ?_⟩
      have h2 : ((θ' t - L t - n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
        push_cast
        linear_combination hn
      have h3 : ((θ' t - L t - n : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.1 h2).resolve_right Complex.two_pi_I_ne_zero
      linarith [Complex.ofReal_eq_zero.1 h3]
    choose n hn using hint
    have hn' : Continuous n := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 <| by
      rw [show (Int.cast : ℤ → ℝ) ∘ n = fun t => θ' t - L t from funext fun t => (hn t).symm]
      exact (θ.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous).sub hL
    have hconst := PreconnectedSpace.constant (x := 0) (y := 1) inferInstance hn'
    have h0 := hn 0
    have h1 := hn 1
    rw [hconst] at h0
    have hθ0 : θ' 0 = θ (stdSimplex.vertex 0) := by simp only [θ', Hurewicz.homeo_symm_zero]
    have hθ1 : θ' 1 = θ (stdSimplex.vertex 1) := by simp only [θ', Hurewicz.homeo_symm_one]
    have hT0 : T 0 = 0 := by simp [T]
    have hT1 : T 1 = α (cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ)) := by
      simp only [T, Path.subpath_zero_one, PathTransport.map_cast]
      rw [hτ, toAdd_ofAdd, cycleClass_ofSimplex_one ℤ σ hσ.symm]
    have hGe : G (γ 0) = G (γ 1) := by rw [γ.source, γ.target]
    rw [← hT1, ← hθ0, ← hθ1]
    simp only [L, hT0, hGe, Int.cast_zero, add_zero] at h0 h1
    linarith

/-- On a compact manifold two classes of `H₁(M)` on which every smooth map to the circle takes
the same value are equal modulo torsion. -/
theorem mk_eq_mk_of_forall_isWindingHom [CompactSpace M]
    {c c' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (h : ∀ (F : M → ℂ)
      (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ F → IsWindingHom F α → α c = α c') :
    (QuotientAddGroup.mk c : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) = QuotientAddGroup.mk c' := by
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace I M
  have hfg : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) := by
    rw [← Module.Finite.iff_addGroup_fg]
    convert hn.1 1
    exact Subsingleton.elim _ _
  have := Module.Finite.iff_addGroup_fg.2 hfg
  refine QuotientAddGroup.eq.2 (AddCommGroup.mem_torsion_of_forall_eq_zero fun α => ?_)
  obtain ⟨F, hF, hα⟩ := exists_contMDiff_isWindingHom I α
  rw [map_add, map_neg, h F α hF hα, neg_add_cancel]

end Manifold
