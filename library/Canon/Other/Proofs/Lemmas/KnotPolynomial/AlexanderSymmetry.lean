import Canon.Other.Proofs.Lemmas.Knot.Concordance.SliceDuality
import Canon.Other.Proofs.Lemmas.Knot.Concordance.SlicePair
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SliceBridge
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SymmetricOrder
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.PuncturedConnected
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPoint
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CircleComplement
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CyclesBound
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FundamentalChain
import Canon.Other.Proofs.Manifold.Casson.AlexanderPolynomial
import Canon.Other.Proofs.Manifold.HomologySphere

/-!
# The symmetry of the Alexander polynomial of a knot in a homology sphere

The complement of a circle with flat boxes in a closed three-manifold without first homology has
a cocycle of value one on a generator of its first homology. Over `ℚ[X]/G`, for a palindromic `G`
killing the twisted homology of degrees one and two, the small loops around the circle act by
units minus one, so capping with a fundamental chain is Milnor duality: the characteristic
polynomial `c₂ c₁` of degree two is that of degree one, `c₁`, with the variable inverted. Hence
`c₂` is a unit and `c₁` is symmetric, and by Gauss's lemma so is the order of the Alexander module,
whose value at `1` is `±1`.

## Main results

* `Canon.EdgeTwist.associated_invert_actCharpoly`
* `Canon.exists_isNormalizedAlexanderPolynomialIn_of_hasFlatBoxes`
-/

noncomputable section

open Set Topology Finsupp LaurentPolynomial
open scoped LaurentPolynomial Polynomial

namespace Canon

variable {X : Type} [TopologicalSpace X]

namespace EdgeTwist

attribute [local instance 10000] addCommGroupPairHomology modulePairHomology

/-- Milnor duality in a closed three-manifold: when the homology of degree two over `ℚ[X]/G`
modulo nothing is dual to that of degree one, the polynomial of degree one is symmetric. -/
theorem associated_invert_actCharpoly {φ : SingularSimplex X 1 → ℤ}
    (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0) {G : ℚ[X]} (hG : G.Monic)
    (h0 : G.coeff 0 ≠ 0) (hG1 : G.eval 1 ≠ 0) (hX : IsPathConnected (univ : Set X)) {x₀ : X}
    {γ : SingularSimplex X 1} (hγ : range γ ⊆ univ) (hs : γ (simplexVertex 0) = x₀)
    (ht : γ (simplexVertex 1) = x₀) (hφγ : φ γ = 1) {B : Set X} (hB : B = ∅)
    [Module.Finite ℚ ((laurentTwist hφ).PairHomology univ ∅ 1)]
    [Module.Finite ℚ ((laurentTwist hφ).PairHomology univ ∅ 2)]
    (k₁ : ∀ z : (laurentTwist hφ).PairHomology univ ∅ 1, Polynomial.toLaurent G • z = 0)
    (k₂ : ∀ z : (laurentTwist hφ).PairHomology univ ∅ 2, Polynomial.toLaurent G • z = 0)
    (hdual : ∀ [Module.Finite ℚ (((laurentTwist hφ).mapRing
          (LaurentQuotient.ofLaurent h0)).PairHomology univ B 2)]
        [Module.Finite ℚ (((laurentTwist hφ).mapRing
          (LaurentQuotient.ofLaurent h0)).Homology (univ : Set X) 1)],
      Associated
        (actCharpoly (AdjoinRoot G)
          (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).PairHomology univ B 2)
          (LaurentQuotient.ofLaurent h0 (T 1)))
        (invert (actCharpoly (AdjoinRoot G)
          (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).Homology (univ : Set X) 1)
          (LaurentQuotient.ofLaurent h0 (T 1))))) :
    Associated (actCharpoly ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology univ ∅ 1) (T 1))
      (invert (actCharpoly ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology univ ∅ 1) (T 1))) := by
  subst hB
  have : Subsingleton (Submodule.torsionBy ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology univ ∅ 0)
      (Polynomial.toLaurent G)) := by
    refine subsingleton_of_forall_eq 0 fun ⟨z, hz⟩ => Subtype.ext ?_
    obtain ⟨z, rfl⟩ := ((laurentTwist hφ).homologyEquivEmpty univ 0).surjective z
    rw [Submodule.mem_torsionBy_iff, ← map_smul, LinearEquiv.map_eq_zero_iff,
      smul_eq_evalOne_smul hφ hX hγ hs ht hφγ, evalOne_toLaurent] at hz
    show (laurentTwist hφ).homologyEquivEmpty univ 0 z = 0
    rw [LinearEquiv.map_eq_zero_iff, ← one_smul ℚ[T;T⁻¹] z, ← map_one C,
      ← inv_mul_cancel₀ hG1, map_mul, mul_smul, hz, smul_zero]
  have : Module.Finite ℚ (Submodule.torsionBy ℚ[T;T⁻¹]
      ((laurentTwist hφ).PairHomology univ ∅ 0) (Polynomial.toLaurent G)) := Module.Finite.of_finite
  have := Module.Finite.equiv ((torsionByEquiv k₁).restrictScalars ℚ).symm
  obtain ⟨_, h₂⟩ := exists_actCharpoly_mapRing hφ hG h0 (k := 1) (empty_subset univ) k₂
  obtain ⟨_, h₁⟩ := exists_actCharpoly_mapRing hφ hG h0 (k := 0) (empty_subset univ) k₁
  rw [actCharpoly_congr (torsionByEquiv k₁)] at h₂
  rw [actCharpoly_subsingleton (M := Submodule.torsionBy ℚ[T;T⁻¹]
    ((laurentTwist hφ).PairHomology univ ∅ 0) (Polynomial.toLaurent G)), mul_one] at h₁
  let E := ((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).homologyEquivEmpty univ 1
  have := Module.Finite.equiv (E.restrictScalars ℚ).symm
  have d := @hdual _ _
  rw [actCharpoly_congr E, h₁, h₂] at d
  exact associated_invert_of_mul (actCharpoly_ne_zero _) d

end EdgeTwist

/-- A circle with flat boxes in a closed three-manifold without first homology, whose complement
has abelianised group generated by one class, has a normalised Alexander polynomial: an Alexander
polynomial that is symmetric and has value `1` at `1` (Milnor duality). -/
theorem exists_isNormalizedAlexanderPolynomialIn_of_hasFlatBoxes
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (hX : IsIntegralHomologySphere X) {K : Set X}
    (e : K ≃ₜ Circle) (hflat : HasFlatBoxes K) (hK : IsClosed K) {x₀ : ↥Kᶜ}
    {t : FundamentalGroup ↥Kᶜ x₀} (ht : Subgroup.zpowers (Abelianization.of t) = ⊤) :
    ∃ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomialIn X K Δ := by
  have := hX.isClosedManifold.compactSpace
  have := hX.isClosedManifold.t2Space
  have := hX.connectedSpace
  have hXm := hX.isClosedManifold.isTopologicalManifoldWithBoundary
  have hbd : manifoldBoundary 3 X = ∅ :=
    manifoldBoundary_eq_empty_iff.2 hX.isClosedManifold.interior_eq_univ
  have hconv := hXm.hasConvexNhds
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := hX.subsingleton_firstHomology x₀.1
  have hH : ∀ z : TwistedChains X ℤ 1, (EdgeTwist.trivial X ℤ).boundary 0 z = 0 →
      ∃ w, (EdgeTwist.trivial X ℤ).boundary 1 w = z := fun z =>
    exists_boundary_eq_of_subsingleton_abelianized (x := x₀.1)
  have hW : IsOpen Kᶜ := hK.isOpen_compl
  -- fundamental chains
  have hchain : ∀ (R : Type) [CommRing R], ∃ (μ : TwistedChains X R 3)
      (hμ : (EdgeTwist.trivial X R).boundary 2 μ ∈ twistedWithin R (∅ : Set X) 2),
      ∀ θ : EdgeTwist ↥Kᶜ R,
        (θ.capTheory (n := 2) (B := ∅) μ hW hμ).IsAcyclicOn univ := fun R _ => by
    obtain ⟨μ, hμ, hgen⟩ := hXm.exists_fundamentalChain_coeff (m := 1) (fun φ hφ =>
      exists_coboundary_eq_of_boundary_surjective (fun z => exists_boundary_eq_of_int hH) hφ) R
    have key : ∀ (B : Set X) (h : (EdgeTwist.trivial X R).boundary 2 μ ∈ twistedWithin R B 2),
        manifoldBoundary 3 X = B → (∀ y, IsLocalGenerator B y μ) → ∀ θ : EdgeTwist ↥Kᶜ R,
          (θ.capTheory (n := 2) (B := B) μ hW h).IsAcyclicOn univ := by
      rintro _ h rfl hg θ
      exact θ.capTheory_isAcyclicOn_univ_of_isLocalGenerator (m := 1) hXm hW h fun y _ => hg y
    have hμ' : (EdgeTwist.trivial X R).boundary 2 μ ∈ twistedWithin R (manifoldBoundary 3 X) 2 :=
      hμ
    rw [hbd] at hμ'
    exact ⟨μ, hμ', key ∅ hμ' hbd (hbd ▸ hgen)⟩
  choose μ hμ hac using hchain
  -- the cocycle
  have : PathConnectedSpace ↥Kᶜ := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_of_hasFlatBoxes hconv hK hflat ⟨x₀, x₀.2⟩)
  obtain ⟨z₀, hz₀, hord⟩ :=
    exists_cycle_infinite_order_compl_circle e hW (hμ ℤ) (hac ℤ _) hH
  obtain ⟨p, -, hpgen⟩ := exists_loop_generator ht
  have hpz : (EdgeTwist.trivial ↥Kᶜ ℤ).boundary 0 (single (Hurewicz.pathSimplex p) 1) = 0 := by
    rw [trivial_boundary_pathSimplex, sub_self]
  obtain ⟨φ, hφ, hφp, hker⟩ := EdgeTwist.exists_cocycle_of_generator hpz
    (fun z hz => (hpgen z hz).imp fun n ⟨w, hw⟩ => ⟨w, hw.symm⟩) fun n w hw => by
      obtain ⟨m, v, hm⟩ := hpgen z₀ hz₀
      refine hord n (m • w + n • v) ?_
      rw [map_add, map_zsmul, map_zsmul, hw, hm]
      module
  rw [linearCombination_single, one_smul] at hφp
  have hn : ∀ (V : Set X) (U : Fin 4 → Set ↥Kᶜ) (δ : Fin 4 → SingularSimplex ↥Kᶜ 1),
      IsFlatBox K V → (V ∩ K).Nonempty → IsCyclicCover U → ⋃ i, U i = Subtype.val ⁻¹' V →
        IsCyclicLoop U δ → IsUnit (∑ i, φ (δ i)) := fun V U δ hV hne hU hUV hδ => by
    obtain ⟨c, hc⟩ := hH (pushTwisted ℤ (subtypeInclusion Kᶜ) 1
      (single (Hurewicz.pathSimplex p) 1)) (by
        rw [← EdgeTwist.boundary_pushTwisted,
          show (EdgeTwist.trivial X ℤ).comap (subtypeInclusion Kᶜ) = EdgeTwist.trivial ↥Kᶜ ℤ
            from rfl, hpz, map_zero])
    exact isUnit_sum_loop hφ hK (isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)) hflat
      (z := single (Hurewicz.pathSimplex p) 1) (by simp [hφp]) hc hV hne hU hUV hδ
  -- an order of the Alexander module
  have : IsNoetherianRing ℤ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : ℤ[X])) _ inferInstance
  have := NormPolynomial.uniqueFactorizationMonoid
  obtain ⟨Δ, hΔ⟩ := exists_isModuleOrder_of_factorial ℤ[T;T⁻¹] (AlexanderModule t)
  let θZ := EdgeTwist.ofCocycle (laurentTUnit ℤ) φ hφ
  let θ := EdgeTwist.laurentTwist hφ
  have hθ : θZ.mapRing laurentIntToRat = θ := EdgeTwist.eq_of_val_eq fun σ => Units.ext <| by
    show laurentIntToRat ((laurentTUnit ℤ ^ φ σ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((laurentTUnit ℚ ^ φ σ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹])
    rw [val_laurentTUnit_zpow, val_laurentTUnit_zpow, laurentIntToRat_T]
  let ex : θZ.Exponent := ⟨φ, fun σ => val_laurentTUnit_zpow ℤ _⟩
  have := finite_homology_compl hconv hK hflat θZ 1
  have : Module.Finite ℤ[T;T⁻¹] (θZ.PairHomology univ ∅ 1) :=
    Module.Finite.equiv (θZ.homologyEquivEmpty univ 1)
  have key := ex.finite_and_associated_charpoly_rat ht
    (g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) hφp hΔ
  rw [hθ] at key
  obtain ⟨hfin₁, Δ', hΔ', hΔ'1, hchar⟩ := key
  -- a palindromic polynomial killing degrees one and two
  have : IsNoetherianRing ℚ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : ℚ[X])) _ inferInstance
  have hfinQ : ∀ i, Module.Finite ℚ[T;T⁻¹] (θ.PairHomology univ ∅ i) := fun i =>
    have := finite_homology_compl hconv hK hflat θ i
    Module.Finite.equiv (θ.homologyEquivEmpty univ i)
  have hsurj : ∀ i, (Function.Surjective fun z : θ.Homology univ i => (T 1 - 1 : ℚ[T;T⁻¹]) • z) →
      Function.Surjective fun z : θ.PairHomology univ ∅ i => (T 1 - 1 : ℚ[T;T⁻¹]) • z :=
    fun i h y => by
      obtain ⟨z, hz⟩ := h ((θ.homologyEquivEmpty univ i).symm y)
      exact ⟨θ.homologyEquivEmpty univ i z,
        (θ.homologyEquivEmpty univ i).symm.injective (by simpa using hz)⟩
  have hs₁ : Function.Surjective fun z : θ.Homology univ 1 => (T 1 - 1 : ℚ[T;T⁻¹]) • z :=
    EdgeTwist.surjective_T_sub_one_smul_one hφ fun _ hz => EdgeTwist.exists_boundary_of_int
      (fun z _ hd hv => (hker z hd hv).imp fun w hw =>
        ⟨(twistedWithin_univ (R := ℤ)).ge trivial, hw⟩) hz
  have hs₂ : Function.Surjective fun z : θ.Homology univ 2 => (T 1 - 1 : ℚ[T;T⁻¹]) • z :=
    EdgeTwist.surjective_T_sub_one_smul_of_subsingleton hφ (EdgeTwist.subsingleton_rat_homology
      (subsingleton_homology_compl_circle e hW (hμ ℤ) (hac ℤ _) hH
        (hasAcyclicPairs_of_hasFlatBoxes hflat) le_rfl (by norm_num)))
  have := hfinQ 1; have := hfinQ 2
  obtain ⟨G, hG, hrev, h0, hG1, hkill⟩ := LaurentTorsion.exists_palindromic_smul_eq_zero
    ((hsurj 1 hs₁).prodMap (hsurj 2 hs₂))
  have k₁ : ∀ z : θ.PairHomology univ ∅ 1, Polynomial.toLaurent G • z = 0 := fun z => by
    simpa using congrArg Prod.fst (hkill (z, 0))
  have k₂ : ∀ z : θ.PairHomology univ ∅ 2, Polynomial.toLaurent G • z = 0 := fun z => by
    simpa using congrArg Prod.snd (hkill (0, z))
  have := LaurentTorsion.finite_rat hG h0 k₂
  have hdual := EdgeTwist.associated_invert_actCharpoly hφ hG h0 hG1
    (pathConnectedSpace_iff_univ.1 ‹_›) (γ := Hurewicz.pathSimplex p) (x₀ := x₀)
    (subset_univ _) (by simp [Hurewicz.pathSimplex, simplexVertex])
    (by simp [Hurewicz.pathSimplex, simplexVertex]) hφp preimage_empty k₁ k₂ fun {_ _} =>
    laurentTwist_associated_charpoly hφ hW hflat hn h0 hG hrev hG1
      (hμ (AdjoinRoot G)) (hac _ _) (i := 1) (j := 2) rfl
  have hsym : Associated Δ' (invert Δ') := associated_invert_of_rat hΔ'1 <|
    hchar.trans <| hdual.trans
      (hchar.symm.map (invert (R := ℚ)))
  have hΔΔ' : Associated Δ Δ' := by
    rcases hΔ' with rfl | rfl
    · rfl
    · simpa [involutive_invert Δ] using hsym.symm
  obtain ⟨Δ'', hass, hinv, heval⟩ := exists_normalized_of_associated_invert hΔ'1 hsym
  refine ⟨Δ'', ⟨x₀, t, ht, ?_⟩, hinv, heval⟩
  show IsModuleOrder _ _ _
  unfold IsModuleOrder at hΔ ⊢
  rwa [← Ideal.span_singleton_eq_span_singleton.2 (hΔΔ'.trans hass)]

end Canon

end
