/-
The cup product of two relative one-cocycles of a surface with one boundary circle on a chain.
-/
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.FundamentalGroup.EdgeLoops
import Canon.Lemmas.FundamentalGroup.Heisenberg
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.SurfaceRelator

/-!
# Cup products evaluated through the boundary word

Let the fundamental group of a space be free, a circle being the surface relator in a basis.
The cup product of the cocycles of two integer valued homomorphisms has a primitive read from the
Heisenberg group, so that its value on a chain bounded on the circle is the multiplicity of the
boundary on the circle times the symplectic product of the two homomorphisms.

## Main definitions and results

* `Surface.symplecticSum`: the symplectic product of two vectors indexed by `Fin g ⊕ Fin g`.
* `Surface.valueHom`: the homomorphism with prescribed values on a free basis.
* `Surface.exists_central_surfaceRelator`: the central coordinate and its value on the relator.
* `Surface.linearCombination_cochainCup_edgeHom`: the value of the cup product.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology

namespace Surface

variable {g : ℕ}

/-- The symplectic product of two integer vectors indexed by the generators `aᵢ`, `bᵢ`. -/
def symplecticSum (v w : Fin g ⊕ Fin g → ℤ) : ℤ :=
  ∑ i, (v (Sum.inl i) * w (Sum.inr i) - v (Sum.inr i) * w (Sum.inl i))

/-- A first and a second generator of the first handle pair to one. -/
theorem symplecticSum_single (i : Fin g) :
    symplecticSum (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr i) 1) = 1 := by
  classical
  rw [symplecticSum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

variable {P : Type*} [Group P] (e : P ≃* FreeGroup (Fin g ⊕ Fin g))

/-- The homomorphism to the integers with prescribed values on the free basis. -/
def valueHom (v : Fin g ⊕ Fin g → ℤ) : P →* Multiplicative ℤ :=
  (FreeGroup.lift fun x => Multiplicative.ofAdd (v x)).comp e.toMonoidHom

/-- The value on a basis element. -/
theorem valueHom_symm_of (v : Fin g ⊕ Fin g → ℤ) (x : Fin g ⊕ Fin g) :
    valueHom e v (e.symm (FreeGroup.of x)) = Multiplicative.ofAdd (v x) := by
  simp [valueHom]

/-- The image of the relator is trivial in an abelian group. -/
theorem valueHom_eq_one_of_surfaceRelator (v : Fin g ⊕ Fin g → ℤ) {δ : P}
    (hδ : e δ = surfaceRelator g) : valueHom e v δ = 1 := by
  show FreeGroup.lift _ (e δ) = 1
  rw [hδ, surfaceRelator, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  simp only [Function.comp_apply, map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [mul_comm (Multiplicative.ofAdd (v (Sum.inl i))) (Multiplicative.ofAdd (v (Sum.inr i)))]
  group

/-- The central coordinate of a product of elements of the Heisenberg group with vanishing first
coordinates is the sum of their central coordinates. -/
theorem heisenberg_c_list_prod (L : List HeisenbergInt) (h : ∀ x ∈ L, x.a = 0) :
    L.prod.a = 0 ∧ L.prod.c = (L.map HeisenbergInt.c).sum := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons, List.map_cons, List.sum_cons, HeisenbergInt.mul_a, HeisenbergInt.mul_c,
      h x List.mem_cons_self, h1, h2]
    simp

/-- **The central coordinate.**  For two vectors `v`, `w` there is a function whose defect of
additivity is the product of the two homomorphisms and whose value on the relator is minus the
symplectic product. -/
theorem exists_central_surfaceRelator (v w : Fin g ⊕ Fin g → ℤ) {δ : P}
    (hδ : e δ = surfaceRelator g) :
    ∃ z : P → ℤ, (∀ x y, z (x * y) = z x + z y +
        Multiplicative.toAdd (valueHom e v y) * Multiplicative.toAdd (valueHom e w x)) ∧
      (∀ m : ℤ, z (δ ^ m) = m * z δ) ∧ z δ = -symplecticSum v w := by
  let Θ : P →* HeisenbergInt :=
    (FreeGroup.lift fun x => (⟨w x, v x, 0⟩ : HeisenbergInt)).comp e.toMonoidHom
  let pa : HeisenbergInt →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd x.a) fun x y => rfl
  let pb : HeisenbergInt →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd x.b) fun x y => rfl
  have ha : ∀ x, (Θ x).a = Multiplicative.toAdd (valueHom e w x) := fun x => by
    have h : (pa.comp (FreeGroup.lift fun x => (⟨w x, v x, 0⟩ : HeisenbergInt))) =
        FreeGroup.lift fun x => Multiplicative.ofAdd (w x) := FreeGroup.ext_hom _ _ fun i => by
      simp [pa]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h (e x))
  have hb : ∀ x, (Θ x).b = Multiplicative.toAdd (valueHom e v x) := fun x => by
    have h : (pb.comp (FreeGroup.lift fun x => (⟨w x, v x, 0⟩ : HeisenbergInt))) =
        FreeGroup.lift fun x => Multiplicative.ofAdd (v x) := FreeGroup.ext_hom _ _ fun i => by
      simp [pb]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h (e x))
  have hz : ∀ x y, (Θ (x * y)).c = (Θ x).c + (Θ y).c +
      Multiplicative.toAdd (valueHom e v y) * Multiplicative.toAdd (valueHom e w x) := fun x y => by
    rw [map_mul, HeisenbergInt.mul_c, ha, hb]
    ring
  have hw1 : valueHom e w δ = 1 := valueHom_eq_one_of_surfaceRelator e w hδ
  have hv1 : valueHom e v δ = 1 := valueHom_eq_one_of_surfaceRelator e v hδ
  have h0 : (Θ 1).c = 0 := by rw [map_one]; rfl
  refine ⟨fun x => (Θ x).c, hz, fun m => ?_, ?_⟩
  · show (Θ (δ ^ m)).c = m * (Θ δ).c
    induction m with
    | zero => simp [HeisenbergInt.one_c]
    | succ n ih =>
      rw [zpow_add_one, hz, ih, hv1]
      simp
      ring
    | pred n ih =>
      have h := hz (δ ^ (-(n : ℤ) - 1)) δ
      rw [← zpow_add_one, sub_add_cancel, ih, hv1, toAdd_one, zero_mul, add_zero] at h
      linear_combination -h
  · show (Θ δ).c = _
    have h : Θ δ = (List.ofFn fun i : Fin g =>
        (⟨w (Sum.inl i), v (Sum.inl i), 0⟩ : HeisenbergInt) * ⟨w (Sum.inr i), v (Sum.inr i), 0⟩ *
          (⟨w (Sum.inl i), v (Sum.inl i), 0⟩)⁻¹ * (⟨w (Sum.inr i), v (Sum.inr i), 0⟩)⁻¹).prod := by
      show FreeGroup.lift _ (e δ) = _
      rw [hδ, surfaceRelator, map_list_prod, List.map_ofFn]
      congr 2
      funext i
      simp only [Function.comp_apply, map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [h, (heisenberg_c_list_prod _ ?_).2, List.map_ofFn, List.sum_ofFn, symplecticSum,
      ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, HeisenbergInt.mul_c, HeisenbergInt.mul_a,
        HeisenbergInt.inv_c, HeisenbergInt.inv_b, HeisenbergInt.inv_a]
      ring
    · intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      simp only [HeisenbergInt.mul_a, HeisenbergInt.inv_a]
      ring

section Space

variable {X : Type} [TopologicalSpace X] {x₀ : X} {S : Set X}
  (ε : FundamentalGroup X x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
  {ℓ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → FundamentalGroup X x₀}
  {δ : FundamentalGroup X x₀} {r : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → ℤ}

/-- The cocycle of a homomorphism that kills the circle is a relative cocycle. -/
theorem edgeHom_mem_relativeCocycles
    (hℓ : ∀ τ, ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
      ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))
    (hr : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ S) → ℓ σ = δ ^ r σ)
    (hδ : ε δ = surfaceRelator g) (v : Fin g ⊕ Fin g → ℤ) :
    (fun σ => Multiplicative.toAdd (valueHom ε v (ℓ σ))) ∈ relativeCocycles ℤ X ℤ S 1 := by
  refine Submodule.mem_inf.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
    LinearMap.mem_ker.2 (singularCoboundary_edgeHom_eq_zero hℓ _)⟩
  show Multiplicative.toAdd (valueHom ε v (ℓ σ)) = 0
  rw [hr σ hσ, map_zpow, valueHom_eq_one_of_surfaceRelator ε v hδ, one_zpow, toAdd_one]

/-- **The value of the cup product** of the cocycles of two homomorphisms on a chain bounded on
the circle: the multiplicity of the boundary times the symplectic product. -/
theorem linearCombination_cochainCup_edgeHom
    (hℓ : ∀ τ, ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
      ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))
    (hr : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ S) → ℓ σ = δ ^ r σ)
    (hδ : ε δ = surfaceRelator g) {μ : singularChain X 2}
    (hμ : singularChainBoundary X 2 μ ∈ singularChainsIn X S 1) (v w : Fin g ⊕ Fin g → ℤ) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1
        (fun σ => Multiplicative.toAdd (valueHom ε v (ℓ σ)))
        (fun σ => Multiplicative.toAdd (valueHom ε w (ℓ σ)))) μ =
      Finsupp.linearCombination ℤ r (singularChainBoundary X 2 μ) * symplecticSum v w := by
  obtain ⟨z, hz, hpow, hval⟩ := exists_central_surfaceRelator ε v w hδ
  rw [← singularCoboundary_edgeCentral_eq_cochainCup hℓ _ _ z hz]
  refine (linearCombination_singularCoboundary_eq (R := ℤ) 1 _ μ).trans ?_
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [hr σ ((mem_singularChainsIn_iff _).1 hμ σ hσ), hpow, hval, smul_eq_mul, smul_eq_mul]
  ring

/-- **The class of the cap product** is read from its pairing with all homomorphisms: it is the
class of a loop on which the homomorphism of `w` takes the value of the cup product of the
cocycles of `w` and of `v`. -/
theorem exists_loop_cycleClass_capChain [PathConnectedSpace X]
    (hℓ : ∀ τ, ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
      ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))
    (hloop : ∀ p : Path x₀ x₀,
      ℓ (Hurewicz.pathSimplex p) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (hr : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ S) → ℓ σ = δ ^ r σ)
    (hδ : ε δ = surfaceRelator g) {μ : singularChain X 2}
    (hμ : singularChainBoundary X 2 μ ∈ singularChainsIn X S 1) (v : Fin g ⊕ Fin g → ℤ) :
    ∃ y : FundamentalGroup X x₀,
      cycleClass ℤ (singularChainComplexB ℤ X) 1 ((singularChainLinearEquivFinsupp ℤ X 1).symm
          (capChain 1 1 2 (fun σ => Multiplicative.toAdd (valueHom ε v (ℓ σ))) μ)) =
        Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul y) ∧
      ∀ w, Multiplicative.toAdd (valueHom ε w y) =
        Finsupp.linearCombination ℤ r (singularChainBoundary X 2 μ) * symplecticSum w v := by
  set α : singularCochain X ℤ 1 := fun σ => Multiplicative.toAdd (valueHom ε v (ℓ σ)) with hα
  have hα0 := edgeHom_mem_relativeCocycles ε hℓ hr hδ v
  -- the cap product is a cycle
  have hcap : capChain 0 1 1 α (singularChainBoundary X 2 μ) = 0 := by
    refine eq_zero_of_forall_linearCombination_eq_zero _ fun φ => ?_
    rw [linearCombination_capChain_eq_cochainCupAux]
    exact linearCombination_eq_zero_of_mem_relativeCochains (R := ℤ)
      (cochainCupAux_mem_relativeCochains_right _ (Submodule.mem_inf.1 hα0).1 0 1 φ) hμ
  have hc : singularChainBoundary X 1 (capChain 1 1 2 α μ) = 0 := by
    rw [singularChainBoundary_capChain 0 1 2 rfl α μ,
      singularCoboundary_edgeHom_eq_zero hℓ, capChain_zero_left, smul_zero, add_zero]
    exact hcap
  -- a loop in its class
  obtain ⟨y, hy⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
    (cycleClass ℤ (singularChainComplexB ℤ X) 1
      ((singularChainLinearEquivFinsupp ℤ X 1).symm (capChain 1 1 2 α μ)))
  refine ⟨y.toMul, hy.symm, fun w => ?_⟩
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.toMul)
  have hyp : y.toMul = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
    rw [hp]
  obtain ⟨hpc, hpe⟩ := Hurewicz.cycleClass_single_pathSimplex p
  have hclass : cycleClass ℤ (singularChainComplexB ℤ X) 1
      ((singularChainLinearEquivFinsupp ℤ X 1).symm (capChain 1 1 2 α μ)) =
      cycleClass ℤ (singularChainComplexB ℤ X) 1 ((singularChainLinearEquivFinsupp ℤ X 1).symm
        (Finsupp.single (Hurewicz.pathSimplex p) 1)) := by
    rw [← hy, ← ofMul_toMul y, hyp]
    exact hpe.symm
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff _ _ hc hpc).1 hclass
  have hev := linearCombination_singularCoboundary_eq (R := ℤ) 1
    (fun σ => Multiplicative.toAdd (valueHom ε w (ℓ σ))) a
  rw [singularCoboundary_edgeHom_eq_zero hℓ, ha, map_sub, Finsupp.linearCombination_single,
    one_smul, hloop, ← hyp, linearCombination_capChain_eq_cochainCupAux,
    ← cochainCup_eq_cochainCupAux, linearCombination_cochainCup_edgeHom ε hℓ hr hδ hμ] at hev
  have h0 : Finsupp.linearCombination ℤ (0 : singularCochain X ℤ 2) a = 0 := by
    simp
  rw [h0] at hev
  exact (sub_eq_zero.1 hev.symm).symm

end Space

end Surface
