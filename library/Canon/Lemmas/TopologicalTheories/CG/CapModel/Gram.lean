/-
A nonsingular Gram matrix of translates in the infinite cyclic covering of an open four-manifold.
-/
import Canon.Lemmas.Duality.Oriented.EndPages
import Canon.Lemmas.TopologicalTheories.CG.CapPiece.Piece

/-!
# A nonsingular Gram matrix of translates

Let `E` be an infinite cyclic covering with shift finitely generated homology of an oriented open
four-manifold `P` whose classes of degree two all have compact support, and let degree one of `E`
project to torsion.  A multiple of every cycle of `P` lifts, so by duality in `E` the transfers of
cocycles with compact support detect `H²(P)`, and some of them have a nonsingular intersection
matrix, which is the value at `1` of their Gram matrix of translates.

## Main results

* `FarTopology.CG.exists_capGram`: the cocycles, as many as the rank of the second homology.
-/

open Function Set CategoryTheory AlgebraicTopology Polynomial CassonGordon CyclicCovering Module
open Knot.CassonGordon (evalUnit)
open scoped Polynomial LaurentPolynomial

noncomputable section

namespace FarTopology.CG

open Anchor (deckGram deckPairing)

variable {P : Type} [TopologicalSpace P]

/-- A cocycle has value zero on a boundary. -/
theorem linearCombination_finiteChain_chainD {k : ℕ} {ψ : singularCochain P ℚ k}
    (hψ : ψ ∈ singularCocyclesB ℚ P ℚ k) (w : (singularChainComplexB ℤ P).X (k + 1)) :
    Finsupp.linearCombination ℤ ψ (finiteChain P k (chainD P k w)) = 0 := by
  rw [← singularChainBoundary_finiteChain, ← linearCombination_singularCoboundary_eq (R := ℚ),
    LinearMap.mem_ker.1 hψ]
  simp

/-- Every cycle of degree two is one of the chain complex. -/
theorem exists_finiteChain_eq_of_cycle {z : singularChain P 2}
    (hz : singularChainBoundary P 2 z = 0) :
    ∃ c : (chainD P 1).ker, finiteChain P 2 c.1 = z := by
  obtain ⟨c, rfl⟩ : ∃ c, finiteChain P 2 c = z :=
    (singularChainLinearEquivFinsupp ℤ P 2).surjective z
  refine ⟨⟨c, (singularChainLinearEquivFinsupp ℤ P 1).map_eq_zero_iff.1 ?_⟩, rfl⟩
  exact (singularChainBoundary_finiteChain 1 c).symm.trans hz

/-- A class is zero exactly when all cocycles have value zero on a cycle of it, up to torsion. -/
theorem exists_zsmul_classHom_eq_zero {c : (chainD P 1).ker}
    (h : ∀ ψ ∈ singularCocyclesB ℚ P ℚ 2,
      Finsupp.linearCombination ℤ ψ (finiteChain P 2 c.1) = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • classHom P 1 c = 0 := by
  obtain ⟨m, hm, A, -, hA⟩ := exists_zsmul_eq_boundary_of_forall_cocyclesOn (W := univ)
    fun ψ hψ => h ψ (by rwa [cocyclesOn_univ] at hψ)
  obtain ⟨w, rfl⟩ : ∃ w, finiteChain P 3 w = A :=
    (singularChainLinearEquivFinsupp ℤ P 3).surjective A
  rw [singularChainBoundary_finiteChain, ← map_zsmul] at hA
  refine ⟨m, hm, (map_zsmul _ _ _).symm.trans (classHom_eq_zero_of_chainD_eq (w := w) ?_)⟩
  exact (singularChainLinearEquivFinsupp ℤ P 2).injective hA

/-- The cohomology in degree two is read on as many cycles as the rank of the homology. -/
theorem exists_injective_cycleValues {b : ℕ} (h₂ : ∀ y : Fin (b + 1) →
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of P),
      ∃ c : Fin (b + 1) → ℤ, c ≠ 0 ∧ ∑ i, c i • y i = 0) :
    ∃ k ≤ b, ∃ L : singularCohomologyB ℚ P ℚ 2 →ₗ[ℚ] (Fin k → ℚ), Function.Injective L := by
  classical
  obtain ⟨k, hk, g, hg⟩ := exists_rationalSpan h₂
  choose ζ hζ using fun i => classHom_surjective 1 (g i)
  have hζb : ∀ i, singularChainBoundary P 2 (finiteChain P 2 (ζ i).1) = 0 := fun i => by
    rw [singularChainBoundary_finiteChain, AddMonoidHom.mem_ker.1 (ζ i).2, map_zero]
  let L : singularCohomologyB ℚ P ℚ 2 →ₗ[ℚ] (Fin k → ℚ) :=
    LinearMap.pi fun i => cycleValue _ (hζb i)
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun x hx => by
    obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq x
    rw [cocycleClass_eq_zero_iff, ← coboundariesOn_univ]
    refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z _ hz => ?_
    obtain ⟨c, rfl⟩ := exists_finiteChain_eq_of_cycle hz
    obtain ⟨m, hm, a, ha⟩ := hg (classHom P 1 c)
    obtain ⟨w, hw⟩ := exists_chainD_eq_of_classHom_eq_zero (c := m • c - ∑ i, a i • ζ i) (by
      simp only [map_sub, map_sum, map_zsmul, hζ]
      rw [ha, sub_self])
    have h0 := linearCombination_finiteChain_chainD hψ w
    rw [hw] at h0
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, AddSubgroup.val_finsetSum, map_sub,
      map_sum, map_zsmul] at h0
    have hv : ∀ i, Finsupp.linearCombination ℤ ψ (finiteChain P 2 (ζ i).1) = 0 := fun i => by
      rw [← cycleValue_cocycleClass (hζb i) hψ]
      exact congrFun hx i
    simp only [hv, smul_zero, Finset.sum_const_zero, sub_zero] at h0
    exact (smul_eq_zero.1 h0).resolve_left hm
  exact ⟨k, hk, L, hL⟩

variable [T2Space P] {OP : singularChain P 4 → P → Prop}

/-- The cup pairing with a cocycle with compact support on the classes. -/
def pairingWith (hOP : IsOrientation OP) {Φ : singularCochain P ℚ 2}
    (hΦ : Φ ∈ compactSupportCocycles (univ : Set P) 2) :
    Module.Dual ℚ (singularCohomologyB ℚ P ℚ 2) :=
  Submodule.liftQ _
    { toFun := fun ψ => Oriented.cupPairing OP univ ψ.1 Φ
      map_add' := fun ψ ψ' => Oriented.cupPairing_add_left hOP isOpen_univ rfl
        (by rw [cocyclesOn_univ]; exact ψ.2) (by rw [cocyclesOn_univ]; exact ψ'.2) hΦ
      map_smul' := fun r ψ => Oriented.cupPairing_smul_left hOP isOpen_univ rfl r
        (by rw [cocyclesOn_univ]; exact ψ.2) hΦ }
    fun ψ hψ => by
      rw [LinearMap.mem_ker]
      exact Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hOP isOpen_univ rfl
        (by rw [coboundariesOn_univ]; exact hψ) hΦ

/-- The value on the class of a cocycle. -/
theorem pairingWith_cocycleClass (hOP : IsOrientation OP) {Φ ψ : singularCochain P ℚ 2}
    (hΦ : Φ ∈ compactSupportCocycles (univ : Set P) 2) (hψ : ψ ∈ singularCocyclesB ℚ P ℚ 2) :
    pairingWith hOP hΦ (cocycleClass hψ) = Oriented.cupPairing OP univ ψ Φ :=
  rfl

variable {E : Type} [TopologicalSpace E] [AddAction ℤ E] {p : E → P}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- **The cocycles.**  If all classes of degree two of `P` have compact support, there are
cocycles with compact support on the covering, as many as the rank of `H₂(P)`, whose Gram matrix
of translates is nonsingular at `1`. -/
theorem exists_capGram (hOP : IsOrientation OP) (hsurj : classesIn (univ : Set P) 2 = ⊤)
    (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hp 1) k))
    (h₁ : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E), ∃ m : ℤ, m ≠ 0 ∧ m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hp))).hom x = 0)
    {b : ℕ} (h₂ : ∀ y : Fin (b + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of P),
      ∃ c : Fin (b + 1) → ℤ, c ≠ 0 ∧ ∑ i, c i • y i = 0) :
    ∃ d ≤ b, (∀ y : Fin (d + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of P),
        ∃ c : Fin (d + 1) → ℤ, c ≠ 0 ∧ ∑ i, c i • y i = 0) ∧
      ∃ φ : Fin d → singularCochain E ℚ 2,
        (∀ i, φ i ∈ compactSupportCocycles (univ : Set E) 2) ∧
        ((deckGram hp (pullbackOrientation ⟨p, hp.continuous⟩ OP) φ).map (evalUnit 1)).det ≠ 0 := by
  classical
  have : T2Space E := IsCoveringMap.t2Space (p := p) hp.isCoveringMap
  -- the cohomology is finite dimensional and sees the rational homology
  obtain ⟨k, hk, L, hL⟩ := exists_injective_cycleValues h₂
  have : FiniteDimensional ℚ (singularCohomologyB ℚ P ℚ 2) := FiniteDimensional.of_injective L hL
  refine ⟨finrank ℚ (singularCohomologyB ℚ P ℚ 2), ?_, fun y => ?_, ?_⟩
  · refine le_trans ?_ hk
    simpa using LinearMap.finrank_le_finrank_of_injective hL
  · choose z hz using fun i => classHom_surjective 1 (y i)
    have hzb : ∀ i, singularChainBoundary P 2 (finiteChain P 2 (z i).1) = 0 := fun i => by
      rw [singularChainBoundary_finiteChain, AddMonoidHom.mem_ker.1 (z i).2, map_zero]
    set V : singularCohomologyB ℚ P ℚ 2 →ₗ[ℚ] (Fin _ → ℚ) :=
      LinearMap.pi fun i => cycleValue _ (hzb i)
    -- a rational combination orthogonal to all values
    have hdep : ¬ LinearIndependent ℚ fun i =>
        (LinearMap.proj i : (Fin _ → ℚ) →ₗ[ℚ] ℚ).comp V := fun hli => by
      have h := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, Subspace.dual_finrank_eq] at h
      omega
    rw [LinearIndependent.iff_fractionRing ℤ ℚ |>.symm] at hdep
    obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
    obtain ⟨m, hm, hmc⟩ := exists_zsmul_classHom_eq_zero (c := ∑ i, c i • z i) fun ψ hψ => by
      simp only [AddSubgroup.val_finsetSum, AddSubgroup.coe_zsmul, map_sum, map_zsmul]
      have h := LinearMap.congr_fun hc (cocycleClass hψ)
      simpa [V, cycleValue_cocycleClass] using h
    refine ⟨fun i => m * c i, fun h0 => hi ((mul_eq_zero.1 (congrFun h0 i)).resolve_left hm), ?_⟩
    refine Eq.trans ?_ hmc
    rw [map_sum, ← zsmulAddGroupHom_apply m (∑ i, classHom P 1 (c i • z i)), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hz, zsmulAddGroupHom_apply, mul_smul]
  -- the transfers
  let σ : E → ↥(univ : Set P) := fun e => ⟨p e, mem_univ _⟩
  have hσ : IsAddQuotientCoveringMap σ ℤ := hp.homeomorph_comp (Homeomorph.Set.univ P).symm
  have hOE : IsOrientation (pullbackOrientation (⟨p, hp.continuous⟩ : C(E, P)) OP) :=
    hOP.pullback hp.isCoveringMap.isLocalHomeomorph
  choose T hT hpair hsum using fun φ : compactSupportCocycles (univ : Set E) 2 =>
    exists_transfer hσ hOP isOpen_univ φ.2
  have hco : coverProj hσ = ⟨p, hp.continuous⟩ := rfl
  have hdk : ∀ j : ℤ, deck hσ j = deck hp j := fun j => rfl
  simp only [hco, hdk] at hpair hsum
  obtain ⟨F, hF, hkill'⟩ := exists_kill_of_isTorsion_proj hp hfg h₁
  have hkill : ∀ x, chainD E 0 x = 0 →
      ∃ w, chainD E 1 w = aeval (chainShift (deck hp 1) 1) F x := fun x hx =>
    exists_chainD_eq_of_classHom_eq_zero (c := ⟨_, by
      rw [AddMonoidHom.mem_ker, chainD_aeval, hx, map_zero]⟩)
      ((classHom_aeval (deck hp 1) F 0 ⟨x, hx⟩ _).trans (hkill' _))
  let f := fun φ : compactSupportCocycles (univ : Set E) 2 => pairingWith hOP (hT φ)
  have hspan : Submodule.span ℚ (range f) = ⊤ := by
    refine eq_top_iff.2 fun v _ => mem_span_of_forall_eq_zero fun x hx => ?_
    obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq x
    suffices h0 : cocycleClass hψ = 0 by rw [h0, map_zero]
    rw [cocycleClass_eq_zero_iff, ← coboundariesOn_univ]
    have hψ' : singularCochainMap ℚ ℚ 2 ⟨p, hp.continuous⟩ ψ ∈ singularCocyclesB ℚ E ℚ 2 :=
      (singularCocycleMap ℚ ℚ 2 _ ⟨ψ, hψ⟩).2
    have hb := (Oriented.isPoincareDualityOn_univ hOE (by norm_num)).mem_coboundariesOn
      (by rw [cocyclesOn_univ]; exact hψ') fun q hq φ hφ => by
        obtain rfl : q = 2 := by omega
        rw [hpair ⟨φ, hφ⟩ 2 rfl ψ hψ, ← pairingWith_cocycleClass hOP (hT ⟨φ, hφ⟩) hψ]
        exact hx _ ⟨⟨φ, hφ⟩, rfl⟩
    refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z _ hz => ?_
    obtain ⟨c, rfl⟩ := exists_finiteChain_eq_of_cycle hz
    obtain ⟨u, hu, hu'⟩ := exists_cycle_lift hp hkill c.1 c.2
    have h0 := linearCombination_eq_zero_of_mem_coboundariesOn hb
      ((mem_singularChainsIn_iff (finiteChain E 2 u)).2 fun _ _ _ => mem_univ _)
      (by rw [singularChainBoundary_finiteChain, hu, map_zero])
    rw [linearCombination_singularCochainMap_eq,
      show (⟨p, hp.continuous⟩ : C(E, P)) = proj hp from rfl, singularChainPush_finiteChain, hu',
      map_zsmul, map_zsmul, smul_eq_zero] at h0
    exact h0.resolve_left hF
  obtain ⟨κ, a, -, ha, hli⟩ := exists_linearIndependent' ℚ f
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex
    (Basis.mk hli (by rw [ha, hspan]))
  let e : κ ≃ Fin (finrank ℚ (singularCohomologyB ℚ P ℚ 2)) := Fintype.equivFinOfCardEq <| by
    rw [← Subspace.dual_finrank_eq (K := ℚ) (V := singularCohomologyB ℚ P ℚ 2),
      finrank_eq_card_basis (Basis.mk hli (by rw [ha, hspan]))]
  let φ : Fin (finrank ℚ (singularCohomologyB ℚ P ℚ 2)) → compactSupportCocycles (univ : Set E) 2 :=
    fun i => a (e.symm i)
  refine ⟨fun i => (φ i).1, fun i => (φ i).2, ?_⟩
  set M : Matrix _ _ ℚ := Matrix.of fun i j => Oriented.cupPairing OP univ (T (φ i)) (T (φ j))
  have hM : (deckGram hp (pullbackOrientation ⟨p, hp.continuous⟩ OP) fun i => (φ i).1).map
      (evalUnit 1) = M.map (Rat.castHom ℂ) := by
    ext i j
    obtain ⟨hfin, hs⟩ := hsum (φ i) 2 rfl _ (φ j).2
    show evalUnit 1 (deckPairing hp _ _ _) = _
    rw [evalUnit_deckPairing hp _ _ _ hfin]
    simp only [one_zpow, Units.val_one, one_mul, Matrix.map_apply, M, Matrix.of_apply]
    rw [← hpair (φ j) 2 rfl (T (φ i)) (hT (φ i)).2, hs, map_finsum _ hfin]
    rfl
  rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ne_eq, map_eq_zero]
  intro h0
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  -- the combination of the classes is orthogonal to all transfers, so to all classes
  set x := ∑ i, v i • cocycleClass (show T (φ i) ∈ singularCocyclesB ℚ P ℚ 2 from (hT (φ i)).2)
  have hx : ∀ j, f (φ j) x = 0 := fun j => by
    have := congrFun hvM j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    simpa [x, f, pairingWith_cocycleClass, M] using this
  have hx0 : x = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff ℚ x).1 fun l => ?_
    have hl : l ∈ Submodule.span ℚ (range (f ∘ φ)) := by
      rw [show range (f ∘ φ) = range (f ∘ a) from
        (range_comp _ _).trans (by rw [show range φ = range a from e.symm.surjective.range_comp a,
          ← range_comp]), ha, hspan]
      trivial
    induction hl using Submodule.span_induction with
    | mem l hl => obtain ⟨j, rfl⟩ := hl; exact hx j
    | zero => rfl
    | add l l' _ _ h h' => rw [LinearMap.add_apply, h, h', add_zero]
    | smul r l _ h => rw [LinearMap.smul_apply, h, smul_zero]
  have hcomb : ∑ i, v i • f (φ i) = 0 := LinearMap.ext fun y => by
    obtain ⟨c, hc, rfl⟩ := exists_mk_eq_of_mem_classesIn (hsurj ▸ Submodule.mem_top : y ∈
      classesIn (univ : Set P) 2)
    have h : pairingWith hOP hc x = 0 := by rw [hx0, map_zero]
    simp only [x, map_sum, map_smul, pairingWith_cocycleClass] at h
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, f,
      pairingWith_cocycleClass, LinearMap.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg _ (Oriented.cupPairing_comm hOP rfl even_two hc (hT (φ i)))
  exact hv (funext (Fintype.linearIndependent_iff.1 (hli.comp _ e.symm.injective) v hcomb))

end FarTopology.CG

end
