import Canon.Lemmas.ClassicalLanglands.DeRham.Triangular
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.InjectiveRestriction
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpaceCrystalsPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.Shriek
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ChartActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Logarithm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.HochschildSerre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeAction
import Canon.Lemmas.SatakeTheory.MainEquivalence.InjectiveTorsion.Coordinates

/-!
# Forms with values in the inverse image of the torsion of an injective module

Let `T` be the torsion of an injective module over the operators of an algebra `A`, and let `C` be a
smooth algebra over `A`. Derivations of `C` that preserve `A` act on the inverse image of `T` by the
chain rule. If they have triangular coordinates, each of them maps the joint kernel of the earlier
ones onto itself. So the closed forms on a product of Lie algebras with values there are exact above
the dimension of the first factor, if the second one has such a basis.

## Main results

* `SatakeTheory.MainEquivalence.inducedAction_relativeOperator`: the chain rule.
* `SatakeTheory.MainEquivalence.exists_relativeOperator_smul_eq`: derivations with coordinates.
* `SatakeTheory.MainEquivalence.exists_diff_eq_of_finrank_le`: forms on a product of Lie algebras.
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm DerivedGeometry
open DerivedGeometry.SmoothCrystals SatakeTheory.CoarseFunctor.Fibres SatakeTheory.CoarseFunctor.Spencer
open scoped TensorProduct

attribute [local instance] functionsModule

namespace SatakeTheory.MainEquivalence

variable {k A W C : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing W]
  [Algebra k W] [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [Algebra W C]
  [IsScalarTower k W C]

/-- **The chain rule** for derivations that preserve the functions from the base. -/
theorem inducedAction_relativeOperator (T : ModuleCat.{u} (differentialOperators k A))
    {Δ : Derivation W C C} {δ : Derivation k A A}
    (hδ : ∀ a, Δ (algebraMap A C a) = algebraMap A C (δ a)) (c : C) (m : T) :
    inducedAction T (mulOperator_smul T) (relativeOperator k W C Δ) (c ⊗ₜ[A] m) =
      Δ c ⊗ₜ m + c ⊗ₜ (relativeOperator k k A δ • m) := by
  refine (inducedAction_derivation T (mulOperator_smul T) (relativeOperator k W C Δ)
    (fun s t => ?_) (fun _ : Unit => 1)
    (fun _ => ⟨(δ : A →ₗ[k] A), (mem_operators k A A).2 (relativeOperator k k A δ).2⟩)
    (fun r => ?_) c m).trans ?_
  · refine (Δ.leibniz s t).trans ?_
    rw [smul_eq_mul, smul_eq_mul, mul_comm t, add_comm]
    rfl
  · refine (hδ r).trans ?_
    simp
  · simp
    rfl


section Coordinates

variable [CharZero k] [Algebra.Smooth A C] {L : Type u} [LieRing L] [LieAlgebra k L] {d : ℕ}
  {b : Module.Basis (Fin d) k L}
  (hb : ∀ i j, ⁅b i, b j⁆ ∈ Submodule.span k (b '' {l | l < i ∧ l < j}))
  {κ : L →ₗ[k] Derivation W C C} (hlie : ∀ x y, κ ⁅x, y⁆ = ⁅κ x, κ y⁆)
  {δ : L →ₗ[k] Derivation k A A} (hδlie : ∀ x y, δ ⁅x, y⁆ = ⁅δ x, δ y⁆)
  (hδ : ∀ x a, κ x (algebraMap A C a) = algebraMap A C (δ x a))
  (hC : ∀ c : C, ∃ M : Submodule A C, M.FG ∧ c ∈ M ∧ ∀ x, ∀ y ∈ M, κ x y ∈ M)
  {F : Fin d → C} (hF : ∀ j, κ (b j) (F j) = 1) (hF' : ∀ i j, i < j → κ (b i) (F j) = 0)
  {m : ℕ} (c : CoordinateSystem k A (Fin m)) (J : ModuleCat.{u} (differentialOperators k A))
  [Injective J] {I : Ideal A} (hI : ∀ x, ∀ a ∈ I, δ x a ∈ I)
  {T : ModuleCat.{u} (differentialOperators k A)} {ι : T ⟶ J} [Mono ι]
  (hT : ∀ x : J, x ∈ Set.range ι.hom ↔
    ∃ n, ∀ a ∈ I ^ n, (mulOperator a : differentialOperators k A) • x = 0)

include hb hlie hδlie hδ hC hF hF' c hI hT in
/-- **Derivations with coordinates are coregular** on the inverse image of the torsion of an
injective module over the operators. -/
theorem exists_relativeOperator_smul_eq (j : Fin d) (x : (inverseImage k A C).obj T)
    (hx : ∀ i < j, relativeOperator k W C (κ (b i)) • x = 0) :
    ∃ y : (inverseImage k A C).obj T, (∀ i < j, relativeOperator k W C (κ (b i)) • y = 0) ∧
      relativeOperator k W C (κ (b j)) • y = x := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (differentialOperators k A) := c.isNoetherianRing_differentialOperators.1
  have : Module.Injective (differentialOperators k A) J :=
    (Module.injective_iff_injective_object _ _).2 ‹_›
  have : Module.Injective A J := c.differentialFrame.injective_of_injective fun _ _ => rfl
  let Θ (j : Fin d) : C ⊗[A] T →+ C ⊗[A] T :=
    inducedAction T (mulOperator_smul T) (relativeOperator k W C (κ (b j)))
  refine exists_eq_of_coordinates (J := J) (E := T) (φ := mulOperator) (fun _ _ => rfl)
    (fun _ _ => rfl) (I := I) (ι := ι.hom) ((ModuleCat.mono_iff_injective ι).1 ‹_›) hT
    (ξ := fun j => relativeOperator k k A (δ (b j))) (δ := fun j => δ (b j)) (fun j a => ?_)
    (fun j => hI (b j)) (Ξ := fun j => (κ (b j)).restrictScalars k) (fun j => hδ (b j))
    (fun c => ?_) (fun i j hij => ?_) hF hF' (Θ := Θ)
    (fun j s m => inducedAction_relativeOperator T (hδ (b j)) s m) j x hx
  · exact (relativeAction k k A).field_mul_coeff (δ (b j)) a
  · obtain ⟨M, h1, h2, h3⟩ := hC c
    exact ⟨M, h1, h2, fun j => h3 (b j)⟩
  · have h1 := b.mem_span_image.1 (hb j i)
    have h2 := b.sum_repr ⁅b j, b i⁆
    refine ⟨b.repr ⁅b j, b i⁆, fun l hl => by_contra fun h => ?_, ?_, ?_⟩
    · exact (h1 (Finsupp.mem_support_iff.2 h)).1.not_ge hl
    · refine ((relativeAction k k A).field_lie (δ (b j)) (δ (b i))).symm.trans ?_
      rw [← hδlie]
      conv_lhs => rw [← h2]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul]
      rfl
    · have h3 : ⁅(κ (b j)).restrictScalars k, (κ (b i)).restrictScalars k⁆ =
          (κ ⁅b j, b i⁆).restrictScalars k := by
        rw [hlie]
        rfl
      have h4 {S : Type u} [CommRing S] [Algebra S C] (f : Fin d → Derivation S C C) (s : C) :
          (∑ l, f l) s = ∑ l, f l s :=
        (congrFun (map_sum Derivation.coeFnAddMonoidHom f Finset.univ) s).trans
          (Finset.sum_apply _ _ _)
      refine h3.trans (Derivation.ext fun s => ?_)
      conv_lhs => rw [← h2]
      rw [map_sum, h4]
      refine (h4 _ s).trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [map_smul]
      rfl

end Coordinates

section Forms

variable {G L : Type*} [LieRing G] [LieAlgebra k G] [Module.Finite k G] [LieRing L]
  [LieAlgebra k L] [LieRingModule (G × L) k] [LieRinehartRing k (G × L)]
  (hk : ∀ (x : G × L) (a : k), ⁅x, a⁆ = 0) {N : Type*} [AddCommGroup N] [Module k N]
  [LieRingModule (G × L) N] [IsFlatConnection k (G × L) N] {d : ℕ} (b : Module.Basis (Fin d) k L)
  (hb : ∀ i j, ⁅b i, b j⁆ ∈ Submodule.span k (b '' {l | l < i ∧ l < j}))
  (hN : ∀ (j : Fin d) (x : N), (∀ i < j, ⁅((0, b i) : G × L), x⁆ = 0) →
    ∃ y, (∀ i < j, ⁅((0, b i) : G × L), y⁆ = 0) ∧ ⁅((0, b j) : G × L), y⁆ = x)
  {p : ℕ} (hp : Module.finrank k G ≤ p)

include hk hb hN hp in
/-- **Forms on a product** with a nilpotent Lie algebra with coregular values: above the dimension
of the first factor closed forms are exact. -/
theorem exists_diff_eq_of_finrank_le [CharZero k] (θ : (G × L) [⋀^Fin (p + 1)]→ₗ[k] N)
    (hθ : diff (p + 1) θ = 0) : ∃ η, diff p η = θ := by
  let : LieRingModule L k := trivialLieRingModule L k
  have : LieRinehartRing k L := lieRinehartRing_of_trivial fun _ _ => rfl
  let : LieRingModule L N := restrictRightModule G L N
  have : IsFlatConnection k L N :=
    { smul_lie := fun a y n => by
        have h := IsFlatConnection.smul_lie a ((0, y) : G × L) n
        rwa [Prod.smul_mk, smul_zero] at h
      lie_smul := fun y a n => by
        have h := IsFlatConnection.lie_smul ((0, y) : G × L) a n
        rw [hk] at h
        exact h }
  let M : Submodule k N :=
    { carrier := {n | ∀ y : L, ⁅((0, y) : G × L), n⁆ = 0}
      zero_mem' := fun y => lie_zero _
      add_mem' := fun h h' y => by rw [lie_add, h, h', add_zero]
      smul_mem' := fun a n h y => by rw [IsFlatConnection.lie_smul, hk, zero_smul, zero_add, h,
        smul_zero] }
  obtain ⟨φ, η, h⟩ := exists_eq_fst_add_diff (G := G) (H := L) (j := M.subtype) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun m φ hφ => exists_diff_eq_of_triangular b hb hN φ hφ)
    M.subtype_injective (fun n => by simp [M]) θ fun y => by
      rw [hθ, AlternatingMap.curryLeft_zero, LinearMap.zero_apply]
  refine ⟨η, AlternatingMap.ext fun v => ?_⟩
  have h1 : φ (fun i => (v i).1) = 0 := φ.map_linearDependent _ fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  rw [h, h1, map_zero, zero_add]

end Forms

end SatakeTheory.MainEquivalence
