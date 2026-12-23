/-
The twist of `Rep_q^fd(G)` for a braiding and a sign character.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Pivotal
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# The twist of `Rep_q^fd(G)`

Let `G` be a connected reductive group with weight lattice `Λ`, `k` a commutative ring and `q` a
unit of `k`.  For a braiding on the monoidal category `Rep_q^fd(G)` and a homomorphism
`φ : Λ → ℤ/2` that vanishes on the simple roots, the pivotal structure
`FreeLusztigRep.pivotalCategory φ hφ` determines the twist `FreeLusztigRep.twist φ hφ`: the
automorphism `θ` of the identity functor with `ψ_X = u_X ∘ θ_X`, where `ψ_X : X ≅ X**` is the
pivotal isomorphism and `u_X` the Drinfeld morphism of the braiding.  It satisfies the balancing
axiom (`FreeLusztigRep.isTwist_twist`).

If the braiding exchanges `v ⊗ w` into `χ x y • w ⊗ v` whenever `v` is a vector of degree `x`
killed by all the divided powers `E_i^(n)`, `n ≠ 0`, and `w` has degree `y`, then the twist
multiplies such a `v` by `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * (χ x (-x))⁻¹`
(`FreeLusztigRep.twist_hom_app_apply_of_forall_E_eq_zero`); for `χ x y = q ^ B(x, y)` this is
`(-1) ^ φ x * q ^ (B(x, x) + B(x, 2ρ))`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace FreeLusztigRep

variable [BraidedCategory (FreeLusztigRep G k q)] (φ : Λ →+ ZMod 2)
  (hφ : ∀ i, φ (G.root i) = 0)

/-- The twist of the category `Rep_q^fd(G)` with a braiding, attached to a homomorphism
`φ : Λ → ℤ/2` that vanishes on the simple roots: the automorphism `θ` of the identity functor
with `ψ_X = u_X ∘ θ_X`, where `ψ_X : X ≅ X**` is the pivotal isomorphism of `φ`, the action of
`K_{2ρ}` multiplied by the sign `(-1) ^ φ`, and `u_X` is the Drinfeld morphism of the
braiding. -/
def twist : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q) :=
  letI := pivotalCategory (k := k) (q := q) φ hφ
  TensorCat.pivotalTwist (FreeLusztigRep G k q)
    PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality

/-- The twist of `Rep_q^fd(G)` satisfies the balancing axiom
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`. -/
theorem isTwist_twist : TensorCat.IsTwist (twist (k := k) (q := q) φ hφ) :=
  letI := pivotalCategory (k := k) (q := q) φ hφ
  TensorCat.isTwist_pivotalTwist _

/-- The twist followed by the Drinfeld morphism is the pivotal isomorphism. -/
theorem twist_hom_app_comp_drinfeldMorphism (X : FreeLusztigRep G k q) :
    (twist φ hφ).hom.app X ≫ TensorCat.drinfeldMorphism X = (pivotalIso φ hφ X).hom :=
  letI := pivotalCategory (k := k) (q := q) φ hφ
  TensorCat.pivotalTwist_hom_app_comp_drinfeldMorphism _ X

/-- The Drinfeld morphism of a braiding on `Rep_q^fd(G)` sends a vector `v` to the linear form
`f ↦ ev (c (v ⊗ f))` on the dual, where `c` is the braiding of the object with its dual and
`ev` is the evaluation. -/
theorem drinfeldMorphism_apply (X : FreeLusztigRep G k q) (v : X.obj.V)
    (f : Module.Dual k X.obj.V) :
    (show Module.Dual k (Module.Dual k X.obj.V) from
        (TensorCat.drinfeldMorphism X).hom.1 v) f =
      (ε_ X (Xᘁ : FreeLusztigRep G k q)).hom.1
        ((β_ X (Xᘁ : FreeLusztigRep G k q)).hom.hom.1 (v ⊗ₜ[k] f)) := by
  have h := PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation
    (BraidedCategory.exactPairing_swap X (Xᘁ : FreeLusztigRep G k q))
  rw [← TensorCat.drinfeldMorphism_eq_isoOfLeftDualPairing_hom] at h
  exact congrArg (fun u : X ⊗ (Xᘁ : FreeLusztigRep G k q) ⟶ 𝟙_ (FreeLusztigRep G k q) =>
    u.hom.1 (v ⊗ₜ[k] f)) h

/-- The value of the twist on a highest weight vector: if the braiding of `Rep_q^fd(G)`
exchanges `v ⊗ w` into `χ x y • w ⊗ v` whenever `v` is a vector of degree `x` killed by all the
divided powers `E_i^(n)`, `n ≠ 0`, and `w` has degree `y`, then the twist multiplies such a
vector `v` by `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * (χ x (-x))⁻¹`. -/
theorem twist_hom_app_apply_of_forall_E_eq_zero (χ : Λ → Λ → kˣ)
    (hβ : ∀ (X Y : FreeLusztigRep G k q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
      v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
      (β_ X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v))
    (X : FreeLusztigRep G k q) {x : Λ} {v : X.obj.V} (hv : v ∈ X.obj.weight x)
    (hE : ∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) :
    ((twist φ hφ).hom.app X).hom.1 v = ((G.pivotUnit q φ x * (χ x (-x))⁻¹ : kˣ) : k) • v := by
  obtain ⟨t, ht⟩ : ∃ t : X.obj ⟶ X.obj, t = ((twist φ hφ).hom.app X).hom := ⟨_, rfl⟩
  rw [← ht]
  have hv' : t.1 v ∈ X.obj.weight x := t.2.2 x v hv
  have hE' : ∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) (t.1 v) = 0 := by
    intro i n hn
    rw [← LinearMap.comp_apply, ← t.2.1, LinearMap.comp_apply, hE i n hn, map_zero]
  have hu : (TensorCat.drinfeldMorphism X).hom.1 (t.1 v) = (pivotalIso φ hφ X).hom.hom.1 v := by
    rw [ht]
    exact congrArg (fun u : X ⟶ ((Xᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q) => u.hom.1 v)
      (twist_hom_app_comp_drinfeldMorphism φ hφ X)
  have key : ∀ (y : Λ) (f : Module.Dual k X.obj.V), f ∈ X.obj.dualWeight y →
      f (((χ x (-x) : kˣ) : k) • t.1 v) = f (((G.pivotUnit q φ x : kˣ) : k) • v) := by
    intro y f hf
    by_cases hy : y = -x
    · have h1 := drinfeldMorphism_apply X (t.1 v) f
      rw [hβ X (Xᘁ : FreeLusztigRep G k q) x y (t.1 v) f hv' hf hE', hu] at h1
      have h2 : f (X.obj.pivot φ v) = ((χ x y : kˣ) : k) * f (t.1 v) :=
        (pivotalIso_hom_apply φ hφ X v f).symm.trans (h1.trans
          ((LinearMap.map_smul (ε_ X (Xᘁ : FreeLusztigRep G k q)).hom.1 _ _).trans rfl))
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hy, ← h2,
        X.obj.pivot_apply_of_mem φ hv, map_smul, smul_eq_mul]
    · have hx : x ≠ -y := fun h => hy (by rw [h, neg_neg])
      rw [map_smul, map_smul, hf x hx _ hv', hf x hx _ hv, smul_zero, smul_zero]
  have hall : Module.Dual.eval k X.obj.V (((χ x (-x) : kˣ) : k) • t.1 v) =
      Module.Dual.eval k X.obj.V (((G.pivotUnit q φ x : kˣ) : k) • v) :=
    LusztigRep.linearMap_ext (V := (Xᘁ : FreeLusztigRep G k q).obj) (M := k)
      fun y f hf => key y f hf
  have h3 : ((χ x (-x) : kˣ) : k) • t.1 v = ((G.pivotUnit q φ x : kˣ) : k) • v :=
    (Module.evalEquiv k X.obj.V).injective hall
  rw [Units.val_mul, mul_comm, mul_smul, ← h3, smul_smul, Units.inv_mul, one_smul]

end FreeLusztigRep

end QuantumGroup

end
