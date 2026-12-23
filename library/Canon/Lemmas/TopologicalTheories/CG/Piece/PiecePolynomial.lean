/-
The weighted signature of the piece of a solution in the covers of a tower.
-/
import Canon.Lemmas.Supplements.CassonGordon.TowerPairing
import Canon.Lemmas.Supplements.CassonGordon.TowerSignature
import Canon.Lemmas.Knot.Solvable.H1Bordism

/-!
# The piece of a solution

Let the interior of an `(m/2)`-solution, `m ≥ 3`, lie in a space `W₁` with `H₁ = ℤ` whose second
homology needs no more generators than that of the solution, and let a tower of cyclic coverings of
`W₁` map equivariantly into an invariant open set of a closed oriented four-manifold with a finite
commutative group.  Off the zeros of one polynomial in the value at the shift, independent of the
manifold and of the group, a weight at a character sees on the classes of the open set the
ordinary signature, as soon as the cycles over the tower detect those of the open set there.

## Main results

* `FarTopology.CG.exists_piecePolynomial`: the polynomial.
-/

open CategoryTheory AlgebraicTopology Set Topology TopManifold Polynomial CassonGordon
  CyclicCovering Supplements
open scoped Polynomial
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.CG

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {W₁ : Type} [TopologicalSpace W₁]
  [T2Space W₁] {E : Type} [TopologicalSpace E] [AddAction ℤ E] {r : E → W₁}
  (hr : IsAddQuotientCoveringMap r ℤ) (p : ℕ) [Fact p.Prime] [PathConnectedSpace E]
  (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of W₁)) ≃+ ℤ))
  {n : ℕ} (g : Fin n → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of W₁))
  (hg : ∀ x, ∃ a : Fin n → ℤ, x = ∑ i, a i • g i)
  (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hr 1) k))
  {X Y' : Type} [TopologicalSpace X] [TopologicalSpace Y'] [T2Space Y'] [AddAction ℤ X]
  {r' : X → Y'} (hr' : IsAddQuotientCoveringMap r' ℤ) {π : C(X, E)} (G : X ≃ₜ X) {a q : ℕ}
  (hq : q ≠ 0) (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) (hπG : ∀ x, π (G x) = π x)
  (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (G ^ i) x) (hG : G ^ p ^ a = 1)
  (hfree : ∀ x i, 0 < i → i < p ^ a → (G ^ i) x ≠ x)
  (hπq : ∀ x, π ((1 : ℤ) +ᵥ x) = (q : ℤ) +ᵥ π x)
  (hGq : ∀ x, G ((1 : ℤ) +ᵥ x) = (1 : ℤ) +ᵥ G x)
  (hfg' : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))).IsShiftFG (shiftHom (deck hr' 1) k))

include h₁ hg hfg hq hπ hsurj hπG hfib hG hfree hπq hGq hfg' in
/-- **The piece of a solution.** -/
theorem exists_piecePolynomial [ConnectedSpace M] [CompactSpace M]
    {O₁ : singularChain W₁ 4 → W₁ → Prop} (hO₁ : IsOrientation O₁) {m : ℕ} (hm : 3 ≤ m)
    {i : C(M, W)} (hi : IsSolution m i) (f : C(↥(manifoldInterior 4 W), W₁))
    (hf : IsOpenEmbedding f)
    (hn : n ≤ Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      (O : singularChain Y 4 → Y → Prop) (hO : IsOrientation O) (H : Type) [CommGroup H]
      [Fintype H] [MulAction H Y] [ContinuousConstSMul H Y],
      (∀ g : H, MapsOrientation ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y)) O O) →
      ∀ (U : Set Y), IsOpen U → (∀ g : H, ∀ y ∈ U, g • y ∈ U) →
      ∀ (s t : H), s ^ p ^ a = 1 → (∀ g : H, ∃ (i : ℕ) (j : ℤ), g = s ^ i * t ^ j) →
      ∀ (ψ : C(X, Y)), range ψ ⊆ U → IsOpenMap ψ → (∀ x, ψ (G x) = s • ψ x) →
      (∀ x, ψ ((1 : ℤ) +ᵥ x) = t • ψ x) →
      (∀ x x', ψ x = ψ x' ↔ ∃ j : ℤ, t ^ j = 1 ∧ j +ᵥ x = x') →
      ∀ (χ : H →* Circle), P.eval (χ t : ℂ) ≠ 0 →
      (∀ c : singularCochain Y ℝ 2, IsVanishingOn (singularCoboundary ℝ Y ℝ 2 c) U →
        (∀ z ∈ singularChainsIn Y (range ψ) 2, singularChainBoundary Y 2 z = 0 →
          ∑ g, (χ g : ℂ).re * linearCombination ℤ c (translate g 2 z) = 0) →
        ∀ z ∈ singularChainsIn Y U 2, singularChainBoundary Y 2 z = 0 →
          ∑ g, (χ g : ℂ).re * linearCombination ℤ c (translate g 2 z) = 0) →
      ∀ {q₁ : MonoidAlgebra ℚ H}, q₁.mapDomain (·⁻¹) = q₁ →
      (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (C : LinearMap.BilinForm ℝ V) (σ : Representation ℝ H V), C.IsSymm →
        (∀ g x y, C (σ g x) (σ g y) = C x y) →
          LinearMap.BilinForm.signatureOn (C.compl₂ (σ.asAlgebraHom
              (MonoidAlgebra.mapRingHom H (Rat.castHom ℝ) q₁))) ⊤ =
            C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ σ 1)) →
      let B := Oriented.selfPairing hO (k := 2) rfl
      (B.weighted (cohomologyRep H Y 2) q₁).signatureOn (classesIn U 2) =
        B.signatureOn (classesIn U 2) := by
  classical
  obtain ⟨F₀, hF₀, hlift⟩ := exists_cycle_lift_of_cyclic_tower hr p h₁ g hg hfg hr' G hq hπ hsurj
    hπG hfib hG hfree hπq hGq hfg'
  obtain ⟨F', c, hF', hF₁, hF₂⟩ := exists_span_of_cyclic_tower hr p h₁ g hg hfg hr' G hq hπ hsurj
    hπG hfib hG hfree hπq hGq hfg'
  obtain ⟨k, K, ψX, a', z, F, hk, hψ, hψa, hz, hF, hdet⟩ :=
    exists_towerPairing hr hr' G hπ hsurj hπG hfib hG hfree hπq hGq hi.1 (by omega) (by omega)
      (hasDualClasses_of_isSolution hi) hO₁ hf hF₀ hlift
  obtain ⟨Q, hQ, hQdet⟩ := exists_polynomial_lift_ne_zero (p ^ a) p rfl hdet
  have hF'0 : F'.map (Int.castRingHom ℂ) ≠ 0 := fun h => hF' (by
    rw [(Polynomial.map_eq_zero_iff (RingHom.injective_int _)).1 h, Polynomial.map_zero])
  have hX2 : (Polynomial.X ^ 2 - 1 : ℂ[X]) ≠ 0 := by
    rw [← Polynomial.C_1]
    exact Polynomial.X_pow_sub_C_ne_zero two_pos 1
  refine ⟨Q * (Polynomial.X ^ 2 - 1) * F'.map (Int.castRingHom ℂ),
    mul_ne_zero (mul_ne_zero hQ hX2) hF'0,
    fun Y _ _ _ O hO H _ _ _ _ hmaps U hU hinv s t hs hgen ψ hψU hopen hψs hψt hψf χ hχ hext
      q₁ he₁ hq₁ => ?_⟩
  rw [eval_mul, eval_mul, mul_ne_zero_iff, mul_ne_zero_iff, eval_sub, eval_pow, Polynomial.eval_X,
      eval_one,
    sub_ne_zero, Polynomial.eval_map] at hχ
  obtain ⟨⟨hχQ, hχ2⟩, hχF⟩ := hχ
  have hcX : ContinuousConstVAdd ℤ X := hr'.toContinuousConstVAdd
  have : T2Space E := hr.isCoveringMap.t2Space
  have : T2Space X := hπ.t2Space
  let := towerAction hG hGq
  have hcΓ := continuousConstSMul_towerAction hG hGq
  have hψsi : ∀ (i : ℕ) x, ψ ((G ^ i) x) = s ^ i • ψ x := fun i => by
    induction i with
    | zero => intro x; rw [pow_zero, pow_zero, one_smul]; rfl
    | succ i ih =>
      intro x
      rw [pow_succ, pow_succ, mul_smul, ← hψs]
      exact ih (G x)
  have hψtj : ∀ (j : ℤ) x, ψ (j +ᵥ x) = t ^ j • ψ x := fun j => by
    induction j with
    | zero => intro x; rw [zero_vadd, zpow_zero, one_smul]
    | succ j ih => intro x; rw [add_vadd, ih, hψt, zpow_add, zpow_one, mul_smul]
    | pred j ih =>
      intro x
      have h := hψt ((-1 : ℤ) +ᵥ x)
      rw [← add_vadd, add_neg_cancel, zero_vadd] at h
      rw [sub_eq_add_neg, add_vadd, ih, zpow_add, mul_smul, h, zpow_neg_one, inv_smul_smul]
  let θ : Values (p ^ a) →* H :=
    { toFun := fun h => s ^ h.toAdd.1.val * t ^ h.toAdd.2
      map_one' := by simp
      map_mul' := fun h h' => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add, ← pow_eq_pow_mod _ hs, pow_add,
          zpow_add, mul_mul_mul_comm] }
  have hdetθ : MonoidAlgebra.lift ℤ ℂ (Values (p ^ a)) ((Circle.coeHom.comp χ).comp θ) F.det ≠
      0 := by
    have hξ : (χ s : ℂ) ^ p ^ a = 1 := by rw [← Circle.coe_pow, ← map_pow, hs, map_one]; rfl
    have hhom : (Circle.coeHom.comp χ).comp θ =
        valuesChar (p ^ a) (χ s : ℂ) hξ (Circle.toUnits (χ t)) := MonoidHom.ext fun h => by
      show ((χ (s ^ h.toAdd.1.val * t ^ h.toAdd.2) : Circle) : ℂ) =
        (χ s : ℂ) ^ h.toAdd.1.val * ((Circle.toUnits (χ t) ^ h.toAdd.2 : ℂˣ) : ℂ)
      rw [map_mul, map_pow, map_zpow, ← map_zpow Circle.toUnits, Circle.coe_mul, Circle.coe_pow]
      rfl
    rw [hhom]
    exact hQdet (χ s : ℂ) hξ (Circle.toUnits (χ t)) hχQ
  refine signatureOn_weighted_classesIn_eq_self_of_tower (Γ := Values (p ^ a)) (π := θ)
    (r := ψ) (K := K) (ψ := ψX) (a := a') hO (fun x => hψU (mem_range_self x)) (fun g' => ?_)
    (fun h x => ?_) hopen (fun x x' hx => ?_) (fun x => ?_) hψ hψa hmaps hU hinv (g₀ := t) hχ2
    (fun l => singularChainPush 2 ψ (finiteChain X 2 (c l).1)) (fun l => ?_)
    (fun b hb hvan w hw hwb => hext b hb (fun w' hw' hwb' => ?_) w hw hwb) ?_ z hz F hF hdetθ he₁
    hq₁
  · obtain ⟨i', j', rfl⟩ := hgen g'
    exact ⟨Multiplicative.ofAdd ((i' : ZMod (p ^ a)), j'), by
      show s ^ (i' : ZMod (p ^ a)).val * t ^ j' = _
      rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hs]⟩
  · show ψ ((G ^ h.toAdd.1.val) (h.toAdd.2 +ᵥ x)) = (s ^ h.toAdd.1.val * t ^ h.toAdd.2) • ψ x
    rw [hψsi, hψtj, mul_smul]
  · obtain ⟨j', hj', rfl⟩ := (hψf x x').1 hx
    refine ⟨Multiplicative.ofAdd ((0 : ZMod (p ^ a)), j'), ?_, ?_⟩
    · show s ^ (0 : ZMod (p ^ a)).val * t ^ j' = 1
      rw [ZMod.val_zero, pow_zero, one_mul, hj']
    · show (G ^ (0 : ZMod (p ^ a)).val) (j' +ᵥ x) = j' +ᵥ x
      rw [ZMod.val_zero, pow_zero]
      rfl
  · let := generatorAction G hG
    have hπC := isQuotientCoveringMap_of_generator (N := p ^ a) hG hπ hsurj hπG hfib hfree
    obtain ⟨V, hV, hVd⟩ := hπC.disjoint x
    obtain ⟨V', hV', hVd'⟩ := hr.disjoint (π x)
    refine ⟨V ∩ π ⁻¹' V', Filter.inter_mem hV (π.continuous.continuousAt hV'), fun h => ?_⟩
    rintro ⟨_, ⟨v, ⟨hv, hv'⟩, rfl⟩, hw, hw'⟩
    have h1 : π (h • v) = (q * h.toAdd.2 : ℤ) +ᵥ π v :=
      (hπC.map_smul (.ofAdd h.toAdd.1)).trans (apply_vadd_of_equivariant hπq _ _)
    have h2 : h.toAdd.2 = 0 := (mul_eq_zero.1 (hVd' _ ⟨_, ⟨_, hv', h1.symm⟩, hw'⟩)).resolve_left
      (by exact_mod_cast hq)
    have h3 := hVd (.ofAdd h.toAdd.1) ⟨_, ⟨v, hv, ?_⟩, hw⟩
    · exact Multiplicative.toAdd.injective (Prod.ext (congrArg Multiplicative.toAdd h3) h2)
    · show (G ^ h.toAdd.1.val) v = (G ^ h.toAdd.1.val) (h.toAdd.2 +ᵥ v)
      rw [h2, zero_vadd]
  · rw [singularChainBoundary_singularChainPush]
    show singularChainPush 1 ψ (singularChainBoundary X 2 (finiteChain X 2 (c l).1)) = 0
    rw [singularChainBoundary_finiteChain, AddMonoidHom.mem_ker.1 (c l).2, map_zero, map_zero]
  · refine sum_character_eq_zero_of_tower hr' ψ hopen G hgen hψs hψt hψf c hF₁ hF₂ χ ?_ b
      (fun σ hσ => hb σ fun y => hψU (hσ y)) hvan w' hw' hwb'
    rwa [aeval_def, algebraMap_int_eq]
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← mul_assoc]
    exact Nat.mul_le_mul_right q (hn.trans_eq hk)

end FarTopology.CG
