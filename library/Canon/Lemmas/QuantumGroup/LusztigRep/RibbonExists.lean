/-
A braiding and a ribbon twist of `Rep_q^fd(G)` with prescribed values on highest weight vectors
exist over an integral domain in which `q` is not a root of unity.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.RibbonForm

/-!
# Existence of the braiding and of the ribbon twist of `Rep_q^fd(G)`

Let `k` be an integral domain in which `2 ≠ 0` and the unit `q` is not a root of unity, `s` a
`d`-th root of `q`, `B` a symmetric integer-valued form on the weight lattice with
`B x α_i = d * (d_i ⟨x, α_i^∨⟩)` and `φ` a homomorphism from the weight lattice to `ℤ/2` that
vanishes on the simple roots.  The R-matrix braiding of the form `s ^ B` and the twist of `φ`
are packed here into one statement of existence, in which the braiding and the twist are
described by their values alone:

* `FreeLusztigRep.exists_braidedCategory_isRibbon_zpow`: there are a braiding of `Rep_q^fd(G)`
  and a ribbon structure for it such that the braiding sends `v ⊗ w` to `s ^ B x y • w ⊗ v`
  and the twist multiplies `v` by `(-1) ^ φ x * s ^ B x (x + 2ρ)`, for every vector `v` of
  degree `x` that is killed by all `E_i^(n)` with `n ≠ 0` and every vector `w` of degree `y`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace FreeLusztigRep

/-- Over an integral domain in which `2 ≠ 0` and `q` is not a root of unity, the category
`Rep_q^fd(G)` has a braiding and a ribbon structure with the values of the R-matrix braiding of
the form `s ^ B` and of the twist of `φ` on highest weight vectors. -/
theorem exists_braidedCategory_isRibbon_zpow [IsDomain k] (h2 : (2 : k) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {s : kˣ} {d : ℤ} (hs : s ^ d = q) {B : Λ →+ Λ →+ ℤ}
    (hsymm : ∀ x y, B x y = B y x) (hB : ∀ x i, B x (G.root i) = d * G.rootPairing i x)
    (φ : Λ →+ ZMod 2) (hφ : ∀ i, φ (G.root i) = 0) :
    ∃ (C : BraidedCategory (FreeLusztigRep G k q))
      (θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q)),
      (∀ (X Y : FreeLusztigRep G k q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
        v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
        (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
        (C.braiding X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((s ^ B x y : kˣ) : k) • (w ⊗ₜ[k] v)) ∧
      TensorCat.IsRibbon θ ∧
      ∀ (X : FreeLusztigRep G k q) (x : Λ) (v : X.obj.V), v ∈ X.obj.weight x →
        (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
        (θ.hom.app X).hom.1 v =
          (((-1) ^ (φ x).val * s ^ B x (x + ∑ i, G.cartan.twoRho i • G.root i) : kˣ) : k) • v :=
  letI := braidedCategory hq (ReductiveDatum.isBraidingForm_zpow hs hB hsymm)
  ⟨braidedCategory hq (ReductiveDatum.isBraidingForm_zpow hs hB hsymm), twist φ hφ,
    fun X Y _ _ _ _ hv hw hE =>
      braidedCategory_hom_tmul_zpow_of_forall_E_eq_zero hq hs hsymm hB X Y hv
        (fun i => hE i 1 one_ne_zero) hw,
    isRibbon_twist_braidedCategory_zpow hq hs hsymm hB φ hφ h2,
    fun X _ _ hv hE =>
      twist_braidedCategory_hom_app_apply_zpow hq hs hsymm hB φ hφ X hv
        (fun i => hE i 1 one_ne_zero)⟩

end FreeLusztigRep

end QuantumGroup
