/-
The equivariant signature of the complex projective plane over the trivial group.
-/
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Lemmas.TopManifold.Boundary
import Canon.TopManifold.RhoInvariant

/-!
# The equivariant signature of the projective plane

With the constant edge cochain over a group the equivariant intersection number of two cocycles of
the complex projective plane is `κ adj(v) w`, where `v` and `w` are their values on the line and
`κ` is the square of a class of value one there.  Over the trivial group this makes the matrix of a
family of cocycles a positive matrix of rank one, of `L²`-signature `1`.

## Main results

* `GroupRing.isL2Signature_conj_mul`: the signature of a positive matrix of rank one.
* `TopManifold.IsRhoInvariant.isRelativeFundamentalCycle_of_isFundamentalCycle`: on a boundaryless
  4-manifold fundamental cycles are relative fundamental cycles.
* `Kirby.ProjectivePlane.equivariantPairing_one`: the intersection numbers.
* `Kirby.ProjectivePlane.exists_isEquivariantL2Signature_one`: the projective plane has
  equivariant signature `1` on a fundamental cycle.
-/

open scoped Manifold ContDiff ComplexConjugate
open CategoryTheory Simplicial Opposite Set Module AlgebraicTopology MeasureTheory

noncomputable section

namespace GroupRing

variable {Γ : Type*} [Group Γ] {k : ℕ}

/-- The matrix `κ v̄ᵢ vⱼ` of scalars, for `κ > 0` and `v ≠ 0`, has `L²`-signature `1`: its
spectral measure is the point mass at `κ ∑ |vᵢ|²` plus `k - 1` times that at `0`. -/
theorem isL2Signature_conj_mul {κ : ℝ} (hκ : 0 < κ) (v : Fin k → ℂ) {i₀ : Fin k} (h₀ : v i₀ ≠ 0) :
    IsL2Signature
      (fun i j => MonoidAlgebra.single (1 : Γ) ((κ : ℂ) * (conj (v i) * v j)) :
        Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) 1 := by
  set w : ℝ := κ * ∑ i, Complex.normSq (v i) with hw
  have hw0 : 0 < w := mul_pos hκ (Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨i₀, Finset.mem_univ _, Complex.normSq_pos.2 h₀⟩)
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos i₀)
  set A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) :=
    fun i j => MonoidAlgebra.single (1 : Γ) ((κ : ℂ) * (conj (v i) * v j))
  have hsum : ∑ l, v l * conj (v l) = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun l _ => Complex.mul_conj _
  let S : ℂ →+ MonoidAlgebra ℂ Γ :=
    { toFun := fun c => MonoidAlgebra.single 1 c
      map_zero' := by simp
      map_add' := fun c d => by simp }
  have hS : ∀ f : Fin k → ℂ, ∑ l, MonoidAlgebra.single (1 : Γ) (f l) =
      MonoidAlgebra.single 1 (∑ l, f l) := fun f => (map_sum S f Finset.univ).symm
  have hpow : ∀ n : ℕ, ∀ i j, (A ^ (n + 1)) i j =
      MonoidAlgebra.single (1 : Γ) ((w : ℂ) ^ n * ((κ : ℂ) * (conj (v i) * v j))) := by
    intro n
    induction n with
    | zero => intro i j; rw [zero_add, pow_one]; simp [A]
    | succ n ih =>
      intro i j
      rw [pow_succ A (n + 1), Matrix.mul_apply]
      simp only [ih, A, MonoidAlgebra.single_mul_single, one_mul]
      rw [hS]
      congr 1
      calc ∑ l, (w : ℂ) ^ n * ((κ : ℂ) * (conj (v i) * v l)) * ((κ : ℂ) * (conj (v l) * v j))
          = (w : ℂ) ^ n * ((κ : ℂ) * (conj (v i) * v j)) * ((κ : ℂ) * ∑ l, v l * conj (v l)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by ring
        _ = (w : ℂ) ^ (n + 1) * ((κ : ℂ) * (conj (v i) * v j)) := by
            rw [hsum, hw]; push_cast; ring
  refine ⟨fun i j => ?_, Measure.dirac w + ENNReal.ofReal ((k : ℝ) - 1) • Measure.dirac 0,
    ?_, ⟨w, ?_⟩, fun n => ?_, ?_⟩
  · simp only [A, adjointElement, MonoidAlgebra.coeff_single]
    rw [Finsupp.sum_single_index (by simp)]
    simp [mul_comm (conj (v i))]
  · have : IsFiniteMeasure (ENNReal.ofReal ((k : ℝ) - 1) • Measure.dirac (0 : ℝ)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    infer_instance
  · simp [hw0.le]
  · have hint : ∀ a : ℝ, Integrable (fun x : ℝ => x ^ n) (Measure.dirac a) := fun a =>
      integrable_dirac (by simp)
    rw [integral_add_measure (hint w) ((hint 0).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.2 (by exact_mod_cast hk))]
    cases n with
    | zero => simp [powerTrace, MonoidAlgebra.one_def]
    | succ m =>
      simp only [powerTrace, hpow, hS, zero_pow (Nat.succ_ne_zero m), smul_zero, add_zero]
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        show ∑ i, conj (v i) * v i = ∑ l, v l * conj (v l) from
          Finset.sum_congr rfl fun l _ => mul_comm _ _, hsum, hw]
      push_cast
      ring
  · simp [hw0, hw0.le, Measure.dirac_apply' _ measurableSet_Ioi,
      Measure.dirac_apply' _ measurableSet_Iio]

end GroupRing

namespace TopManifold.IsRhoInvariant

/-- On a boundaryless smooth 4-manifold a fundamental cycle is a fundamental cycle relative to the
empty boundary. -/
theorem isRelativeFundamentalCycle_of_isFundamentalCycle {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) 1 M]
    {o : Manifold.Orientation (𝓡 4) M} {z : singularChain M 4}
    (hz : Manifold.IsFundamentalCycle o z) : IsRelativeFundamentalCycle z := by
  refine ⟨?_, fun x _ c hc => ?_⟩
  · have h := hz.2.1
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    rwa [boundary_eq_empty_of_chartedSpace]
  · have hx : (𝓡 4).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
    obtain ⟨m, w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.exists_homologousRel_zsmul
      finrank_euclideanSpace_fin hx (hz.2.2 x hx) hc
    exact ⟨m, w, u, hu, hw⟩

end TopManifold.IsRhoInvariant

namespace Kirby.ProjectivePlane

open TopManifold TopManifold.IsEquivariantL2Signature

/-- The two-sphere. -/
private abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

variable {o : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
  {z : singularChain ProjectivePlane 4}

/-- On a cycle the cup product of two real cocycles is the product of their values on the line
times the square of a class of value one there. -/
theorem linearCombination_cochainCup_eq_line (hμ : Manifold.IsFundamentalCycle o μ)
    (hz : singularChainBoundary ProjectivePlane 4 z = 0)
    {a f h : singularCochain ProjectivePlane ℝ 2}
    (ha : singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0)
    (haμ : Finsupp.linearCombination ℤ a (singularChainPush 2 (line isLinePair_infinity) μ) = 1)
    (hf : singularCoboundary ℝ ProjectivePlane ℝ 2 f = 0)
    (hh : singularCoboundary ℝ ProjectivePlane ℝ 2 h = 0) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 f h) z =
      Finsupp.linearCombination ℤ f (singularChainPush 2 (line isLinePair_infinity) μ) *
        Finsupp.linearCombination ℤ h (singularChainPush 2 (line isLinePair_infinity) μ) *
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z := by
  set g := singularChainPush 2 (line isLinePair_infinity) μ
  have key : ∀ f : singularCochain ProjectivePlane ℝ 2,
      singularCoboundary ℝ ProjectivePlane ℝ 2 f = 0 →
      ∃ η, f = Finsupp.linearCombination ℤ f g • a + singularCoboundary ℝ ProjectivePlane ℝ 1 η :=
    fun f hf => by
    set c := Finsupp.linearCombination ℤ f g
    obtain ⟨η, hη⟩ := exists_coboundary_eq_sub hμ (a := f) (b := c • a) hf
      (by rw [map_smul, ha, smul_zero]) (by
        change c = Finsupp.linearCombination ℤ (c • a) g
        rw [linearCombination_smul_cochain, haμ, smul_eq_mul, mul_one])
    exact ⟨η, by rw [hη, add_sub_cancel]⟩
  obtain ⟨η, hη⟩ := key f hf
  obtain ⟨θ, hθ⟩ := key h hh
  have hr : ∀ φ χ, singularCoboundary ℝ ProjectivePlane ℝ 2 φ = 0 →
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ
        (singularCoboundary ℝ ProjectivePlane ℝ 1 χ)) z = 0 := fun φ χ hφ =>
    linearCombination_cochainCupAux_coboundary_right_of_cycle (by omega) hz χ hφ
  have hl : ∀ φ χ, singularCoboundary ℝ ProjectivePlane ℝ 2 φ = 0 →
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCoboundary ℝ ProjectivePlane ℝ 1 χ) φ) z = 0 := fun φ χ hφ =>
    linearCombination_cochainCupAux_coboundary_left_of_cycle (by omega) hz χ hφ
  set c := Finsupp.linearCombination ℤ f g
  set d := Finsupp.linearCombination ℤ h g
  conv_lhs => rw [hη]
  rw [map_add, LinearMap.add_apply, linearCombination_add_cochain, hl h η hh, add_zero,
    map_smul, LinearMap.smul_apply]
  conv_lhs => rw [hθ]
  rw [map_add, map_smul, linearCombination_smul_cochain, linearCombination_add_cochain,
    linearCombination_smul_cochain, hr a θ ha, add_zero, mul_assoc, smul_eq_mul, smul_eq_mul]

/-- The same for cocycles with values in a real vector space and a real bilinear product of
their values. -/
theorem linearCombination_cochainCup_bilinear_eq_line (hμ : Manifold.IsFundamentalCycle o μ)
    (hz : singularChainBoundary ProjectivePlane 4 z = 0) {a : singularCochain ProjectivePlane ℝ 2}
    (ha : singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0)
    (haμ : Finsupp.linearCombination ℤ a (singularChainPush 2 (line isLinePair_infinity) μ) = 1)
    {A C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup C] [Module ℝ C]
    (B : A →ₗ[ℝ] A →ₗ[ℝ] C) {f h : singularCochain ProjectivePlane A 2}
    (hf : singularCoboundary ℝ ProjectivePlane A 2 f = 0)
    (hh : singularCoboundary ℝ ProjectivePlane A 2 h = 0) :
    Finsupp.linearCombination ℤ (cochainCup B 2 2 f h) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z •
        B (Finsupp.linearCombination ℤ f (singularChainPush 2 (line isLinePair_infinity) μ))
          (Finsupp.linearCombination ℤ h (singularChainPush 2 (line isLinePair_infinity) μ)) := by
  classical
  set g := singularChainPush 2 (line isLinePair_infinity) μ
  set S := TopCat.toSSet.obj (TopCat.of ProjectivePlane)
  let b := Module.Free.chooseBasis ℝ A
  let T : Finset (S _⦋2⦌) := g.support ∪ z.support.image (fun σ => S.map (frontFace 2 4).op σ) ∪
    z.support.image (fun σ => S.map (backFace 2 4).op σ)
  let s := T.biUnion fun τ => (b.repr (f τ)).support ∪ (b.repr (h τ)).support
  have key : ∀ F : singularCochain ProjectivePlane A 2, (F = f ∨ F = h) → ∀ τ ∈ T,
      F τ = ∑ i ∈ s, b.coord i (F τ) • b i := by
    intro F hF τ hτ
    conv_lhs => rw [← b.linearCombination_repr (F τ), Finsupp.linearCombination_apply]
    refine Finsupp.sum_of_support_subset _ (fun i hi => Finset.mem_biUnion.2 ⟨τ, hτ, ?_⟩) _
      fun i _ => zero_smul ℝ _
    rcases hF with rfl | rfl
    exacts [Finset.mem_union_left _ hi, Finset.mem_union_right _ hi]
  have hg : ∀ F : singularCochain ProjectivePlane A 2, (F = f ∨ F = h) →
      Finsupp.linearCombination ℤ F g =
        ∑ i ∈ s, Finsupp.linearCombination ℤ (fun τ => b.coord i (F τ)) g • b i := by
    intro F hF
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, smul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [← Finset.smul_sum, ← key F hF τ (Finset.mem_union_left _ (Finset.mem_union_left _ hτ))]
  have hcoord : ∀ F : singularCochain ProjectivePlane A 2,
      singularCoboundary ℝ ProjectivePlane A 2 F = 0 → ∀ i,
        singularCoboundary ℝ ProjectivePlane ℝ 2 (fun τ => b.coord i (F τ)) = 0 := by
    intro F hF i
    refine (singularCoboundary_comp_addMonoidHom ℝ (b.coord i).toAddMonoidHom 2 F).trans ?_
    rw [hF]
    exact funext fun _ => map_zero _
  have hl : ∀ i j, Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
      (fun τ => b.coord i (f τ)) (fun τ => b.coord j (h τ))) z =
      Finsupp.linearCombination ℤ (fun τ => b.coord i (f τ)) g *
        Finsupp.linearCombination ℤ (fun τ => b.coord j (h τ)) g *
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z := fun i j =>
    linearCombination_cochainCup_eq_line hμ hz ha haμ (hcoord f hf i) (hcoord h hh j)
  calc Finsupp.linearCombination ℤ (cochainCup B 2 2 f h) z
      = ∑ i ∈ s, ∑ j ∈ s, Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
          (fun τ => b.coord i (f τ)) (fun τ => b.coord j (h τ))) z • B (b i) (b j) := by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, smul_assoc]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm (s := s) (t := z.support),
          Finset.sum_comm (s := s) (t := z.support)]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        simp only [← Finset.smul_sum]
        congr 1
        show B (f (S.map (frontFace 2 4).op σ)) (h (S.map (backFace 2 4).op σ)) = _
        rw [key f (Or.inl rfl) _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hσ))),
          key h (Or.inr rfl) _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσ))]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_comm]
        rfl
    _ = _ := by
        rw [hg f (Or.inl rfl), hg h (Or.inr rfl)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hl, smul_smul, smul_smul]
        congr 1
        ring

/-- With the constant edge cochain the intersection number of two cocycles over the group `Γ` is
the conjugate of the value of the first on the line times the value of the second there, times the
square of a class of value one there. -/
theorem equivariantPairing_one (hμ : Manifold.IsFundamentalCycle o μ)
    (hz : singularChainBoundary ProjectivePlane 4 z = 0) {a : singularCochain ProjectivePlane ℝ 2}
    (ha : singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0)
    (haμ : Finsupp.linearCombination ℤ a (singularChainPush 2 (line isLinePair_infinity) μ) = 1)
    {Γ : Type} [Group Γ] {φ ψ : singularCochain ProjectivePlane (MonoidAlgebra ℂ Γ) 2}
    (hφ : equivariantCoboundary (fun _ => (1 : Γ)) φ = 0)
    (hψ : equivariantCoboundary (fun _ => (1 : Γ)) ψ = 0) :
    equivariantPairing (fun _ => (1 : Γ)) z φ ψ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z •
        (GroupRing.adjointElement
            (Finsupp.linearCombination ℤ φ (singularChainPush 2 (line isLinePair_infinity) μ)) *
          Finsupp.linearCombination ℤ ψ (singularChainPush 2 (line isLinePair_infinity) μ)) := by
  let adj : MonoidAlgebra ℂ Γ →ₗ[ℝ] MonoidAlgebra ℂ Γ :=
    { toFun := GroupRing.adjointElement
      map_add' := fun r r' => Finsupp.sum_add_index' (by simp) (by simp)
      map_smul' := fun c r => by
        simp only [GroupRing.adjointElement, RingHom.id_apply, MonoidAlgebra.coeff_smul,
          Finsupp.smul_sum, MonoidAlgebra.smul_single]
        rw [Finsupp.sum_smul_index' (by simp)]
        exact Finsupp.sum_congr fun g _ => by simp [Complex.real_smul] }
  have hd : ∀ φ : singularCochain ProjectivePlane (MonoidAlgebra ℂ Γ) 2,
      equivariantCoboundary (fun _ => (1 : Γ)) φ = 0 →
        singularCoboundary ℝ ProjectivePlane (MonoidAlgebra ℂ Γ) 2 φ = 0 := by
    intro φ hφ
    funext σ
    have h := congrFun hφ σ
    simp only [equivariantCoboundary, edgeValue, ← MonoidAlgebra.one_def, one_mul] at h
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
    exact h
  refine Eq.trans ?_ (linearCombination_cochainCup_bilinear_eq_line hμ hz ha haμ
    ((LinearMap.mul ℝ (MonoidAlgebra ℂ Γ)).comp adj) (hd φ hφ) (hd ψ hψ))
  refine congrArg (fun F => Finsupp.linearCombination ℤ F z) (funext fun σ => ?_)
  simp [edgeValue, ← MonoidAlgebra.one_def, cochainCup, adj]
  rfl

/-- The trivial group is poly-torsion-free abelian. -/
theorem isPolyTorsionFreeAbelian_trivial : Group.IsPolyTorsionFreeAbelian Unit :=
  ⟨0, fun _ => ⊤, rfl, Subsingleton.elim _ _, by simp⟩

/-- A real cocycle is a twisted cocycle over the trivial group. -/
theorem equivariantCoboundary_single_eq_zero {a : singularCochain ProjectivePlane ℝ 2}
    (ha : singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0) :
    equivariantCoboundary (fun _ => (1 : Unit))
      (fun σ => MonoidAlgebra.single (1 : Unit) (a σ : ℂ)) = 0 := by
  let S : ℝ →+ MonoidAlgebra ℂ Unit :=
    { toFun := fun r => MonoidAlgebra.single 1 (r : ℂ)
      map_zero' := by simp
      map_add' := fun r s => by simp }
  funext σ
  have h := congrArg S (congrFun ha σ)
  simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_sum,
    map_zsmul, map_zero] at h
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul] at h
  simp only [equivariantCoboundary, edgeValue, ← MonoidAlgebra.one_def, one_mul, Pi.zero_apply]
  exact h

/-- The projective plane has a fundamental cycle on which the square of a real class of value one
on the line is positive. -/
theorem exists_isFundamentalCycle_square_pos :
    ∃ (o : Manifold.Orientation (𝓡 2) S2) (μ : singularChain S2 2)
      (z : singularChain ProjectivePlane 4) (a : singularCochain ProjectivePlane ℝ 2),
      Manifold.IsFundamentalCycle o μ ∧
        Manifold.IsFundamentalCycle orientation (n := 4) z ∧
        singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0 ∧
        Finsupp.linearCombination ℤ a (singularChainPush 2 (line isLinePair_infinity) μ) = 1 ∧
        0 < Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z := by
  obtain ⟨o, -⟩ := exists_preservesAt_planeParam
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o (n := 2)
    finrank_euclideanSpace_fin
  obtain ⟨a, ha, -, haμ⟩ := exists_cocycle_isVanishingOn_affine hμ 0
  obtain ⟨z, Q, hz, hQ, hsig⟩ :=
    Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 isSignature_orientation
  have hz4 : Manifold.IsFundamentalCycle orientation (n := 4) z := hz
  have hzc : singularChainBoundary ProjectivePlane 4 z = 0 := hz4.boundary_eq_zero
  set κ := Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z with hκdef
  have hκ : 0 < κ := by
    by_contra hle
    have hQle : ∀ x, Q x ≤ 0 := by
      intro x
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [hQ φ]
      have hd : singularCoboundary ℝ ProjectivePlane ℝ 2 φ.1 = 0 :=
        mem_singularCocycles_iff.1 (Submodule.mem_inf.1 φ.2).2
      refine (linearCombination_cochainCup_eq_line hμ hzc ha haμ hd hd).trans_le ?_
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (not_lt.1 hle)
    have hp : sigPos Q = 0 := by
      by_cases hfin : Module.Finite ℝ (relativeCohomology ℝ ProjectivePlane ℝ
          ((𝓡 4).boundary ProjectivePlane) (2 * 1))
      · obtain ⟨V, hV, hpd⟩ := exists_finrank_eq_sigPos_and_posDef Q
        by_contra hne
        obtain ⟨x, hx⟩ : ∃ x : V, x ≠ 0 := by
          have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
          exact exists_ne 0
        exact absurd (hQle x) (not_le.2 (hpd x hx))
      · exact Nat.le_zero.1 ((sigPos_le_finrank Q).trans
          (Module.finrank_of_not_finite hfin).le)
    omega
  exact ⟨o, μ, z, a, hμ, hz4, ha, haμ, hκ⟩

/-- Where the square of a class of value one on the line is positive, the equivariant signature
over the trivial group is `1`. -/
theorem isEquivariantL2Signature_unit_one (hμ : Manifold.IsFundamentalCycle o μ)
    (hzc : singularChainBoundary ProjectivePlane 4 z = 0) {a : singularCochain ProjectivePlane ℝ 2}
    (ha : singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0)
    (haμ : Finsupp.linearCombination ℤ a (singularChainPush 2 (line isLinePair_infinity) μ) = 1)
    (hκ : 0 < Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z) :
    IsEquivariantL2Signature (fun _ => (1 : Unit)) z 1 := by
  set g := singularChainPush 2 (line isLinePair_infinity) μ
  set κ := Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z
  let φ₀ : Fin 1 → singularCochain ProjectivePlane (MonoidAlgebra ℂ Unit) 2 :=
    fun _ σ => MonoidAlgebra.single 1 (a σ : ℂ)
  have hS : boundary 4 ProjectivePlane = ∅ := boundary_eq_empty_of_chartedSpace
  have hφ₀ : ∀ i, φ₀ i ∈ equivariantCocycles (fun _ => (1 : Unit))
      (boundary 4 ProjectivePlane) := by
    refine fun i => ⟨?_, ?_⟩
    · show φ₀ i ∈ relativeCochains ℤ _ _ _ 2
      rw [hS]
      exact mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
    · exact equivariantCoboundary_single_eq_zero ha
  refine ⟨isPolyTorsionFreeAbelian_trivial, 1, φ₀, hφ₀, fun l ψ hψ => ?_⟩
  let v : Fin (1 + l) → ℂ :=
    fun i => (Finsupp.linearCombination ℤ (Fin.append φ₀ ψ i) g).coeff 1
  have hco : ∀ i, equivariantCoboundary (fun _ => (1 : Unit)) (Fin.append φ₀ ψ i) = 0 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa using (hφ₀ i).2
    | right i => simpa using (hψ i).2
  have he : ∀ t : MonoidAlgebra ℂ Unit, t = MonoidAlgebra.single 1 (t.coeff 1) := fun t => by
    ext; rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hA : (fun i j => equivariantPairing (fun _ => (1 : Unit)) z
      (Fin.append φ₀ ψ i) (Fin.append φ₀ ψ j)) =
      fun i j => MonoidAlgebra.single 1 ((κ : ℂ) * (conj (v i) * v j)) := by
    funext i j
    rw [equivariantPairing_one hμ hzc ha haμ (hco i) (hco j),
      he (Finsupp.linearCombination ℤ (Fin.append φ₀ ψ i) g),
      he (Finsupp.linearCombination ℤ (Fin.append φ₀ ψ j) g)]
    simp [GroupRing.adjointElement, Finsupp.sum_single_index, v, κ, Complex.real_smul]
  rw [hA]
  refine GroupRing.isL2Signature_conj_mul hκ v (i₀ := Fin.castAdd l 0) ?_
  have e : v (Fin.castAdd l 0) =
      ((Finsupp.linearCombination ℤ a g : ℝ) : ℂ) := by
    simp only [v, Fin.append_left, φ₀, Finsupp.linearCombination_apply, Finsupp.sum,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun σ _ => by simp
  rw [e, haμ]
  norm_num

/-- **The equivariant signature of the projective plane is `1`.**  On some fundamental cycle of
the complex orientation, over the trivial group, it is the ordinary signature, which is not
zero. -/
theorem exists_isEquivariantL2Signature_one :
    ∃ z : singularChain ProjectivePlane 4, Manifold.IsFundamentalCycle orientation (n := 4) z ∧
      IsRhoInvariant.IsRelativeFundamentalCycle z ∧
      IsEquivariantL2Signature (fun _ => (1 : Unit)) z 1 := by
  obtain ⟨o, μ, z, a, hμ, hz4, ha, haμ, hκ⟩ := exists_isFundamentalCycle_square_pos
  exact ⟨z, hz4, IsRhoInvariant.isRelativeFundamentalCycle_of_isFundamentalCycle hz4,
    isEquivariantL2Signature_unit_one hμ hz4.boundary_eq_zero ha haμ hκ⟩

end Kirby.ProjectivePlane
