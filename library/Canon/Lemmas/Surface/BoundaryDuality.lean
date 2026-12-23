/-
The duality between homomorphisms and loops of a surface with one boundary circle.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.Surface.BoundaryCupValue
import Canon.Lemmas.Surface.CircleBoundedChain

/-!
# Duality through the boundary word

Let the fundamental group of a space with vanishing second homology be free, an embedded circle
being the surface relator in a basis, and let a chain bounded on the circle be indivisible relative
to the circle.  The cap products with the chain of the relative cocycles realise all classes of
loops, and their cup products are a sign times the symplectic product of the coordinates.

## Main result

* `Surface.exists_dual_cocycles`
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology

noncomputable section

namespace Surface

variable {g : ℕ}

/-- The vector of the homomorphism dual to the coordinates `v` for the sign `k`. -/
def dualVector (k : ℤ) (v : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun i => -k * v (Sum.inr i)) fun i => k * v (Sum.inl i)

/-- The symplectic product of dual vectors is that of the coordinates. -/
theorem symplecticSum_dualVector {k : ℤ} (hk : k * k = 1) (v w : Fin g ⊕ Fin g → ℤ) :
    symplecticSum (dualVector k v) (dualVector k w) = symplecticSum v w := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dualVector, Sum.elim_inl, Sum.elim_inr]
  linear_combination (v (Sum.inl i) * w (Sum.inr i) - v (Sum.inr i) * w (Sum.inl i)) * hk

/-- Pairing a unit vector with a dual vector gives the coordinate. -/
theorem symplecticSum_single_dualVector {k : ℤ} (hk : k * k = 1) (v : Fin g ⊕ Fin g → ℤ)
    (x : Fin g ⊕ Fin g) : k * symplecticSum (Pi.single x 1) (dualVector k v) = v x := by
  classical
  rw [symplecticSum]
  rcases x with i | i <;>
  · rw [Finset.sum_eq_single i]
    · simp [dualVector, ← mul_assoc, hk]
    · intro j _ hj
      simp [hj]
    · simp

/-- An additive map on a free group is read from the values of the homomorphisms dual to the
basis. -/
theorem addMonoidHom_eq_sum_valueHom {P M : Type*} [Group P] [AddCommGroup M]
    (ε : P ≃* FreeGroup (Fin g ⊕ Fin g)) (L : Additive P →+ M) (y : P) :
    L (Additive.ofMul y) = ∑ x, Multiplicative.toAdd (valueHom ε (Pi.single x 1) y) •
      L (Additive.ofMul (ε.symm (FreeGroup.of x))) := by
  classical
  obtain ⟨u, rfl⟩ := ε.symm.surjective y
  induction u using FreeGroup.induction_on with
  | C1 => simp only [map_one, ofMul_one, map_zero, toAdd_one, zero_smul, Finset.sum_const_zero]
  | of x =>
    simp only [valueHom_symm_of, toAdd_ofAdd]
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
    simp
  | inv_of x ih =>
    simp only [map_inv, ofMul_inv, map_neg, toAdd_inv, neg_smul, Finset.sum_neg_distrib, ← ih]
  | mul u v hu hv =>
    simp only [map_mul, ofMul_mul, map_add, toAdd_mul, add_smul, Finset.sum_add_distrib, ← hu,
      ← hv]

/-- The class of a loop is read from the values of the homomorphisms dual to a free basis. -/
theorem loopClass_eq_sum_valueHom {X : Type} [TopologicalSpace X] {x₀ : X}
    (ε : FundamentalGroup X x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (y : FundamentalGroup X x₀) :
    Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) (ULift.moduleEquiv (R := ℤ) (M := ℤ))
        x₀ (Additive.ofMul y) =
      ∑ x, Multiplicative.toAdd (valueHom ε (Pi.single x 1) y) •
        Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
          (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
          (Additive.ofMul (ε.symm (FreeGroup.of x))) := by
  refine (addMonoidHom_eq_sum_valueHom ε _ y).trans (Finset.sum_congr rfl fun x _ => ?_)
  rfl

/-- **The multiplicity of an indivisible chain on the boundary is a sign**, up to the symplectic
product: the loop of the circle bounds, its multiplicity in itself is one, and the chain is a
multiple of such a bounding chain relative to the circle. -/
theorem exists_sign_multiplicity {X : Type} [TopologicalSpace X] {x₀ : X} {S : Set X}
    (ε : FundamentalGroup X x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) {δ : FundamentalGroup X x₀}
    (hδ : ε δ = surfaceRelator g)
    {ℓ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → FundamentalGroup X x₀}
    {r : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → ℤ}
    (hℓ : ∀ τ, ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
      ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))
    (hr : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ S) → ℓ σ = δ ^ r σ)
    {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌} (hsℓ : ℓ s = δ) {w : singularChain X 2}
    (hw : singularChainBoundary X 2 w = Finsupp.single s 1)
    (hwS : singularChainBoundary X 2 w ∈ singularChainsIn X S 1) {μ : singularChain X 2}
    (hμ : singularChainBoundary X 2 μ ∈ singularChainsIn X S 1)
    (hdec : ∃ (k : ℤ) (v : singularChain X 2) (t : singularChain X 3),
      v ∈ singularChainsIn X S 2 ∧ μ = k • w + v + singularChainBoundary X 3 t)
    (hgen : ∀ (k : ℤ) (w : singularChain X 2),
      singularChainBoundary X 2 w ∈ singularChainsIn X S 1 →
      relChainClass S 2 μ = k • relChainClass S 2 w → k * k = 1) :
    ∃ k : ℤ, k * k = 1 ∧ relChainClass S 2 μ = k • relChainClass S 2 w ∧
      ∀ a b : Fin g ⊕ Fin g → ℤ,
      Finsupp.linearCombination ℤ r (singularChainBoundary X 2 μ) * symplecticSum a b =
        k * symplecticSum a b := by
  classical
  obtain ⟨k, v, t, hv, hdecμ⟩ := hdec
  have hclass : relChainClass S 2 μ = k • relChainClass S 2 w := by
    have hrel : HomologousRel S μ (k • w) :=
      ⟨-t, -v, Submodule.neg_mem _ hv, by rw [map_neg, hdecμ]; abel⟩
    have h1 : relChainClass S 2 μ = relChainClass S 2 (k • w) :=
      relChainClass_eq_of_homologousRel hμ hrel
    exact h1.trans (@relChainClass_zsmul X _ S 2 w hwS k)
  have hk : k * k = 1 := hgen k w hwS hclass
  refine ⟨k, hk, hclass, ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · intro a b
    simp [symplecticSum]
  let i : Fin g := ⟨0, hg⟩
  let a₀ : singularCochain X ℤ 1 := fun σ =>
    Multiplicative.toAdd (valueHom ε (Pi.single (Sum.inl i) 1) (ℓ σ))
  let b₀ : singularCochain X ℤ 1 := fun σ =>
    Multiplicative.toAdd (valueHom ε (Pi.single (Sum.inr i) 1) (ℓ σ))
  have hQ : ∀ m : singularChain X 2,
      singularChainBoundary X 2 m ∈ singularChainsIn X S 1 →
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 a₀ b₀) m =
        Finsupp.linearCombination ℤ r (singularChainBoundary X 2 m) := fun m hm => by
    rw [linearCombination_cochainCup_edgeHom ε hℓ hr hδ hm, symplecticSum_single, mul_one]
  have hrel0 := cochainCup_mem_relativeCocycles (LinearMap.mul ℤ ℤ)
    (edgeHom_mem_relativeCocycles ε hℓ hr hδ (Pi.single (Sum.inl i) 1))
    (edgeHom_mem_relativeCocycles ε hℓ hr hδ (Pi.single (Sum.inr i) 1))
  obtain ⟨hrel1, hcoc⟩ := Submodule.mem_inf.1 hrel0
  have hQv := linearCombination_eq_zero_of_mem_relativeCochains (R := ℤ) hrel1 hv
  have hQt : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 a₀ b₀)
      (singularChainBoundary X 3 t) = 0 := by
    refine ((linearCombination_singularCoboundary_eq (R := ℤ) 2 _ t).symm).trans ?_
    rw [LinearMap.mem_ker.1 hcoc]
    simp
  -- the circle has multiplicity one in its own loop
  have hs : Finsupp.linearCombination ℤ r (singularChainBoundary X 2 w) = 1 := by
    rw [hw, Finsupp.linearCombination_single, one_smul]
    obtain ⟨z, -, hpow, hz⟩ := exists_central_surfaceRelator ε (Pi.single (Sum.inl i) 1)
      (Pi.single (Sum.inr i) 1) hδ
    have hσ := hr s fun t => (mem_singularChainsIn_iff _).1 (hw ▸ hwS) _ (by simp) t
    rw [hsℓ] at hσ
    have hzσ := congrArg z hσ
    rw [hpow, hz, symplecticSum_single] at hzσ
    linarith
  have hnk : Finsupp.linearCombination ℤ r (singularChainBoundary X 2 μ) = k := by
    rw [← hQ μ hμ, hdecμ, map_add, map_add, map_zsmul, hQv, hQt, hQ w hwS, hs]
    simp
  exact fun a b => by rw [hnk]

/-- **Duality through the boundary word.**  For an indivisible chain `μ` bounded on the circle
there are a sign `k` and relative cocycles, one for each coordinate vector, whose cap products
with `μ` have the classes with these coordinates and whose cup products take on `μ` the value
`k` times the symplectic product; the sign is the multiple which `μ` is of a chain bounded by
the loop of the circle. -/
theorem exists_dual_cocycles {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X]
    (γ : C(Circle, X)) (hγ : Function.Injective γ) {x₀ : X} (hx : γ 1 = x₀)
    (h2 : Subsingleton ((singularChainComplexB ℤ X).homology 2))
    (ε : FundamentalGroup X x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hε : ε (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g)
    {μ : singularChain X 2}
    (hμ : singularChainBoundary X 2 μ ∈ singularChainsIn X (range γ) 1)
    (hgen : ∀ (k : ℤ) (w : singularChain X 2),
      singularChainBoundary X 2 w ∈ singularChainsIn X (range γ) 1 →
      relChainClass (range γ) 2 μ = k • relChainClass (range γ) 2 w → k * k = 1) :
    ∃ (k : ℤ) (A : (Fin g ⊕ Fin g → ℤ) → singularCochain X ℤ 1), k * k = 1 ∧
      (∃ w : singularChain X 2,
        singularChainBoundary X 2 w =
          Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) 1 ∧
        relChainClass (range γ) 2 μ = k • relChainClass (range γ) 2 w) ∧
      ∀ v, A v ∈ relativeCocycles ℤ X ℤ (range γ) 1 ∧
        cycleClass ℤ (singularChainComplexB ℤ X) 1
            ((singularChainLinearEquivFinsupp ℤ X 1).symm (capChain 1 1 2 (A v) μ)) =
          ∑ x, v x • Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
            (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
            (Additive.ofMul (ε.symm (FreeGroup.of x))) ∧
        ∀ w, Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 (A v) (A w)) μ =
          k * symplecticSum v w := by
  classical
  subst hx
  set δ := FundamentalGroup.circleClass γ with hδdef
  have hδ : ε δ = surfaceRelator g := hε
  obtain ⟨ℓ, hℓ, hloop, hcirc⟩ := FundamentalGroup.exists_edgeLoops γ hγ
  let r : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → ℤ := fun σ =>
    if h : ∀ t : unitInterval, Hurewicz.simplexPath σ t ∈ range γ then
      Classical.choose (hcirc σ h) else 0
  have hr : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ range γ) → ℓ σ = δ ^ r σ := by
    intro σ hσ
    have h : ∀ t : unitInterval, Hurewicz.simplexPath σ t ∈ range γ := fun t => hσ _
    simp only [r, dif_pos h]
    exact Classical.choose_spec (hcirc σ h)
  -- the loop of the circle is null-homologous, its class being a sum of commutators
  have h1 : Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (γ 1) (Additive.ofMul δ) = 0 := by
    rw [loopClass_eq_sum_valueHom ε]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [valueHom_eq_one_of_surfaceRelator ε _ hδ, toAdd_one, zero_smul]
  obtain ⟨w, hw, hwS, hdec⟩ := exists_eq_zsmul_add_of_boundary_mem_circle γ hγ h2 h1
  obtain ⟨k, hk, hkw, hkn⟩ := exists_sign_multiplicity ε hδ hℓ hr (hloop _) hw hwS hμ (hdec μ hμ) hgen
  refine ⟨k, fun v σ => Multiplicative.toAdd (valueHom ε (dualVector k v) (ℓ σ)), hk,
    ⟨w, hw, hkw⟩, fun v =>
    ⟨edgeHom_mem_relativeCocycles ε hℓ hr hδ _, ?_, fun w' => ?_⟩⟩
  · obtain ⟨y, hy, hyv⟩ :=
      exists_loop_cycleClass_capChain ε hℓ hloop hr hδ hμ (dualVector k v)
    rw [hy, loopClass_eq_sum_valueHom ε y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hyv, hkn, symplecticSum_single_dualVector hk]
  · rw [linearCombination_cochainCup_edgeHom ε hℓ hr hδ hμ, hkn, symplecticSum_dualVector hk]

end Surface
