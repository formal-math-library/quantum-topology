/-
A cyclic root module as a pair of a degree cocycle and a loop.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.TopologicalTheories.Rank.Linking.CrossedCochain

/-!
# The degree cocycle of a cyclic root module

A space whose Alexander module is cyclic on a loop carries a cocycle of a surjective degree for
which that loop and the degree form an Alexander pair, and every homomorphism of the fundamental
group to `ℂ` is a multiple of the degree.

## Main results

* `FarTopology.Rank.Linking.exists_degreeCocycle`.
-/

open CategoryTheory Simplicial AlgebraicTopology SingularSimplex
open Multiplicative MonoidAlgebra LaurentPolynomial
open TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank.Linking

variable {G : Type*} [Group G]

/-- The monomials act through the integral Laurent polynomials. -/
theorem T_smul {A : Type} [AddCommGroup A] [Module LaurentAlgebra A] (n : ℤ) (y : A) :
    letI := laurentModule A
    (T n : ℤ[T;T⁻¹]) • y = monomial (ofAdd n) • y :=
  congrArg (· • y) (laurentMap_T n)

/-- A crossed homomorphism to which `1 - t` is invertible and that is zero on the kernel of a
surjective degree is principal. -/
theorem exists_eq_sub_smul {d : G →* Multiplicative ℤ} (hd : Function.Surjective d) {A : Type}
    [AddCommGroup A] [Module LaurentAlgebra A]
    (hbij : Function.Surjective fun y : A => (1 - monomial (ofAdd 1)) • y) {c : G → A}
    (hc : ∀ g h, c (g * h) = c g + monomial (d g) • c h) (hker : ∀ g, d g = 1 → c g = 0) :
    ∃ m : A, ∀ g, c g = m - monomial (d g) • m := by
  obtain ⟨g₁, hg₁⟩ := hd (ofAdd 1)
  obtain ⟨m, hm⟩ := hbij (c g₁)
  refine ⟨m, fun g => ?_⟩
  let S : Subgroup G :=
    { carrier := {g | c g = m - monomial (d g) • m}
      one_mem' := by
        show c 1 = m - monomial (d 1) • m
        rw [hker 1 (map_one d), map_one, monomial, ← one_def, one_smul, sub_self]
      mul_mem' := fun {g h} (hg : c g = _) (hh : c h = _) => by
        show c (g * h) = m - monomial (d (g * h)) • m
        rw [hc, hg, hh, smul_sub, smul_smul, map_mul, monomial, monomial, monomial,
          single_mul_single, mul_one]
        abel
      inv_mem' := fun {g} (hg : c g = _) => by
        show c g⁻¹ = m - monomial (d g⁻¹) • m
        have h1 := hc g⁻¹ g
        rw [inv_mul_cancel, hker 1 (map_one d), hg, smul_sub, smul_smul, monomial, monomial,
          single_mul_single, mul_one, map_inv, inv_mul_cancel, ← one_def, one_smul] at h1
        rw [map_inv, monomial, eq_neg_of_add_eq_zero_left h1.symm, neg_sub] }
  have hg₁S : g₁ ∈ S := by
    show c g₁ = _
    rw [hg₁, ← hm]
    show (1 - monomial (ofAdd 1)) • m = _
    rw [sub_smul, one_smul]
  have hk : g * (g₁ ^ (d g).toAdd)⁻¹ ∈ S := by
    have h : d (g * (g₁ ^ (d g).toAdd)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_zpow, hg₁, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd,
        mul_inv_cancel]
    show c _ = _
    rw [hker _ h, h, monomial, ← one_def, one_smul, sub_self]
  have := S.mul_mem hk (S.zpow_mem hg₁S (d g).toAdd)
  rwa [inv_mul_cancel_right] at this

/-- The interface of a cyclic root module gives an Alexander pair. -/
theorem isAlexanderPair_of_cyclic {d : G →* Multiplicative ℤ} (hd : Function.Surjective d)
    {η : G} (hη : d η = 1)
    (hall : ∀ (A : Type) [AddCommGroup A] [Module LaurentAlgebra A] (c : G → A),
      (∀ g h, c (g * h) = c g + monomial (d g) • c h) →
        (rootElement * rootElement) • c η = 0 ∧ (c η = 0 → ∀ g, d g = 1 → c g = 0))
    {c₀ : G → Modulo (rootElement * rootElement)}
    (hc₀ : ∀ g h, c₀ (g * h) = c₀ g + monomial (d g) • c₀ h) (hc₀η : c₀ η = 1) :
    IsAlexanderPair d η := by
  refine ⟨hη, fun A _ _ => ?_⟩
  let := laurentModule A
  intro hbij
  have hsurj : Function.Surjective fun y : A => (1 - monomial (ofAdd 1)) • y := fun y => by
    obtain ⟨m, hm⟩ := hbij.2 y
    refine ⟨m, Eq.trans ?_ hm⟩
    show _ = laurentMap (1 - T 1) • m
    rw [RingHom.map_sub, RingHom.map_one, laurentMap_T]
  have hroot : ∀ y : A, (Model.rootPoly ^ 2 : ℤ[T;T⁻¹]) • y = (rootElement * rootElement) • y :=
    fun y => show laurentMap _ • y = _ by rw [map_pow, laurentMap_rootPoly, pow_two]
  have hcr : ∀ (φ : G →* Model.Values A), (∀ g, (φ g).right = d g) →
      ∀ g h, (φ (g * h)).left.toAdd = (φ g).left.toAdd + monomial (d g) • (φ h).left.toAdd :=
    fun φ hφ g h => by
      rw [map_mul, SemidirectProduct.mul_left, toAdd_mul, Alexander.tAut_apply, toAdd_ofAdd, hφ,
        T_smul, ofAdd_toAdd]
  refine ⟨fun φ hφ => (hroot _).trans (hall A (fun g => (φ g).left.toAdd) (hcr φ hφ)).1,
    fun u hu => ?_, fun φ hφ h0 => ?_⟩
  · rw [hroot] at hu
    let L : Modulo (rootElement * rootElement) →ₗ[LaurentAlgebra] A :=
      Submodule.liftQ _ (LinearMap.toSpanSingleton LaurentAlgebra A u)
        (Ideal.span_le.2 (Set.singleton_subset_iff.2 hu))
    have hLc : ∀ g h, L (c₀ (g * h)) = L (c₀ g) + monomial (d g) • L (c₀ h) := fun g h => by
      rw [hc₀, map_add, map_smul]
    refine ⟨MonoidHom.mk' (fun g => ⟨ofAdd (L (c₀ g)), d g⟩) fun g h => ?_, fun g => rfl, ?_⟩
    · refine SemidirectProduct.ext (toAdd.injective ?_) (map_mul d g h)
      simp only [SemidirectProduct.mul_left, toAdd_mul, Alexander.tAut_apply, toAdd_ofAdd, T_smul,
        ofAdd_toAdd, hLc]
    · show L (c₀ η) = u
      rw [hc₀η]
      exact one_smul LaurentAlgebra u
  · obtain ⟨m, hm⟩ := exists_eq_sub_smul hd hsurj (hcr φ hφ)
      ((hall A (fun g => (φ g).left.toAdd) (hcr φ hφ)).2 h0)
    exact ⟨m, fun g => (hm g).trans (by rw [T_smul, ofAdd_toAdd])⟩

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]

/-- **The degree cocycle.** -/
theorem exists_degreeCocycle {α : C(Circle, X)} (h : HasCyclicRootModule X α) :
    ∃ (a : singularCochain X (Multiplicative ℤ) 1) (ha : IsGroupCocycle a),
      Function.Surjective (cocycleHom ha (α 1)) ∧
      IsAlexanderPair (cocycleHom ha (α 1)) (loopClass α) ∧
      ∀ (A : Type) [AddCommGroup A] [Module LaurentAlgebra A] (c : FundamentalGroup X (α 1) → A),
        (∀ g g', c (g * g') = c g + monomial (cocycleHom ha (α 1) g) • c g') →
          (rootElement * rootElement) • c (loopClass α) = 0 ∧
            (c (loopClass α) = 0 → ∀ g, cocycleHom ha (α 1) g = 1 → c g = 0) := by
  obtain ⟨d, hd, hdη, hall, c₀, hc₀, hc₀η⟩ := h
  have h₁ : IsGroupCocycle (fun _ => 1 : singularCochain X Unit 1) :=
    Rho.isGroupCocycle_of_isCocycle fun _ => rfl
  obtain ⟨a, ha, -, haφ⟩ := exists_lift_inducesHom h₁ (1 : Multiplicative ℤ →* Unit) 1
    (fun _ => rfl) (α 1) d (MonoidHom.ext fun _ => rfl)
  have hda : cocycleHom ha (α 1) = d := MonoidHom.ext fun g => by
    induction g using Path.Homotopic.Quotient.ind with | mk γ =>
    have h := haφ γ
    rw [Rho.pathSimplex_eq_ofPath] at h
    exact (cocycleHom_mk ha _ γ).trans ((congrArg Inv.inv h).trans (inv_inv _))
  refine ⟨a, ha, hda ▸ hd, hda ▸ isAlexanderPair_of_cyclic hd hdη (fun A _ _ c hc => hall A c hc)
    hc₀ hc₀η, fun A _ _ c hc => ?_⟩
  subst hda
  exact hall A c hc

end FarTopology.Rank.Linking

end
