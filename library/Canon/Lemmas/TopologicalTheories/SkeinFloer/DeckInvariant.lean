/-
Singular cohomology of a finite quotient whose deck maps are homotopic to the identity.
-/
import Canon.Lemmas.AlgebraicTopology.SimplexLift
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Finite quotient coverings with deck maps homotopic to the identity

Let `p : E → X` be the quotient map of a free action of a finite group `G` whose order is
invertible in the coefficient ring.  Cochains of `X` are then the `G`-invariant cochains of `E`,
and averaging over `G` is a retraction onto them.  So if every translation of `E` is homotopic
to the identity, the pull-back along `p` is bijective on singular cohomology.

## Main results

* `FarTopology.SkeinFloer.singularCochainMap_injective`,
  `FarTopology.SkeinFloer.exists_singularCochainMap_eq`: cochains of the quotient.
* `FarTopology.SkeinFloer.bijective_map_of_homotopic_deck`: cohomology of the quotient.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

universe u v w

noncomputable section

namespace FarTopology.SkeinFloer

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {G : Type*} [Group G]
  [MulAction G E] {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- The image of a singular simplex under a continuous map has the composed underlying map. -/
theorem toMap_map {n : ℕ} (f : C(E, X)) (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    SingularSimplex.toMap ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ) =
      f.comp (SingularSimplex.toMap τ) :=
  rfl

variable {p : C(E, X)} (hp : IsQuotientCoveringMap p G)
include hp

/-- The translation of `E` by an element of the group. -/
def deckMap (g : G) : C(E, E) :=
  haveI := hp.toContinuousConstSMul
  ⟨fun e => g • e, continuous_const_smul g⟩

/-- The translation moves a point by the group action. -/
theorem deckMap_apply (g : G) (e : E) : deckMap hp g e = g • e := rfl

/-- The projection forgets a translation. -/
theorem comp_deckMap (g : G) : p.comp (deckMap hp g) = p :=
  ContinuousMap.ext fun _ => hp.map_smul g

/-- Two translations compose to the translation by the product. -/
theorem deckMap_comp (g h : G) : (deckMap hp g).comp (deckMap hp h) = deckMap hp (g * h) :=
  ContinuousMap.ext fun e => (mul_smul g h e).symm

/-- Every singular simplex of the quotient lifts. -/
theorem exists_simplex_lift {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ∃ τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌,
      (TopCat.toSSet.map (TopCat.ofHom p)).app (op ⦋n⦌) τ = σ := by
  obtain ⟨F, hF⟩ := hp.isCoveringMap.exists_stdSimplex_lift hp.surjective (SingularSimplex.toMap σ)
  refine ⟨SingularSimplex.ofMap F, ?_⟩
  rw [← SingularSimplex.ofMap_toMap σ, ← SingularSimplex.ofMap_toMap
    ((TopCat.toSSet.map (TopCat.ofHom p)).app (op ⦋n⦌) _), toMap_map]
  exact congrArg _ (ContinuousMap.ext fun s => by rw [SingularSimplex.toMap_ofMap]; exact hF s)

/-- Two simplices over one simplex of the quotient differ by a translation. -/
theorem exists_deck_eq {n : ℕ} {τ τ' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
    (h : (TopCat.toSSet.map (TopCat.ofHom p)).app (op ⦋n⦌) τ =
      (TopCat.toSSet.map (TopCat.ofHom p)).app (op ⦋n⦌) τ') :
    ∃ g : G, (TopCat.toSSet.map (TopCat.ofHom (deckMap hp g))).app (op ⦋n⦌) τ = τ' := by
  have h' := congrArg SingularSimplex.toMap h
  rw [toMap_map, toMap_map] at h'
  obtain ⟨g, hg⟩ := hp.exists_smul_eq_of_stdSimplex_lifts (F := SingularSimplex.toMap τ)
    (F' := SingularSimplex.toMap τ') fun s => (DFunLike.congr_fun h' s).symm
  refine ⟨g, ?_⟩
  rw [← SingularSimplex.ofMap_toMap τ', ← SingularSimplex.ofMap_toMap
    ((TopCat.toSSet.map (TopCat.ofHom (deckMap hp g))).app (op ⦋n⦌) τ), toMap_map]
  exact congrArg _ (ContinuousMap.ext fun s => (hg s).symm)

/-- Pulling cochains back along the projection is injective. -/
theorem singularCochainMap_injective (n : ℕ) :
    Function.Injective (singularCochainMap R A n p) := by
  intro φ ψ h
  funext σ
  obtain ⟨τ, rfl⟩ := exists_simplex_lift hp σ
  exact congrFun h τ

/-- An invariant cochain comes from the quotient. -/
theorem exists_singularCochainMap_eq (n : ℕ) {φ : singularCochain E A n}
    (hφ : ∀ g, singularCochainMap R A n (deckMap hp g) φ = φ) :
    ∃ ψ : singularCochain X A n, singularCochainMap R A n p ψ = φ := by
  choose s hs using exists_simplex_lift hp (n := n)
  refine ⟨fun σ => φ (s σ), funext fun τ => ?_⟩
  obtain ⟨g, hg⟩ := exists_deck_eq hp (hs ((TopCat.toSSet.map (TopCat.ofHom p)).app (op ⦋n⦌) τ))
  change φ (s _) = φ τ
  conv_rhs => rw [← hg]
  exact (congrFun (hφ g) _).symm

variable [Fintype G] (u : Rˣ) (hu : (u : R) = Fintype.card G)

/-- The average of a cochain over the group. -/
def average (n : ℕ) : singularCochain E A n →ₗ[R] singularCochain E A n :=
  (↑u⁻¹ : R) • ∑ g : G, singularCochainMap R A n (deckMap hp g)

/-- An average is invariant. -/
theorem deck_average (n : ℕ) (g : G) (φ : singularCochain E A n) :
    singularCochainMap R A n (deckMap hp g) (average hp u n φ) = average hp u n φ := by
  simp only [average, LinearMap.smul_apply, map_smul, LinearMap.coe_sum, Finset.sum_apply,
    map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp, deckMap_comp]
  rfl

/-- Averaging commutes with the coboundary. -/
theorem average_coboundary (n : ℕ) (φ : singularCochain E A n) :
    average hp u (n + 1) (singularCoboundary R E A n φ) =
      singularCoboundary R E A n (average hp u n φ) := by
  simp only [average, LinearMap.smul_apply, map_smul, LinearMap.coe_sum, Finset.sum_apply,
    map_sum, singularCochainMap_singularCoboundary]

include hu in
/-- Averaging fixes the cochains of the quotient. -/
theorem average_pullback (n : ℕ) (φ : singularCochain X A n) :
    average hp u n (singularCochainMap R A n p φ) = singularCochainMap R A n p φ := by
  simp only [average, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl (g := fun _ => singularCochainMap R A n p φ) fun g _ => by
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp, comp_deckMap],
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, ← hu, smul_smul,
    Units.inv_mul, one_smul]

omit [Fintype G] in
/-- **The cohomology of a quotient by translations homotopic to the identity.**  Pull-back along
the quotient map of a free action of a finite group is bijective on singular cohomology when the
order of the group is invertible and every translation is homotopic to the identity. -/
theorem bijective_map_of_homotopic_deck [Finite G] (hcard : IsUnit (Nat.card G : R))
    (hhom : ∀ g : G, (deckMap hp g).Homotopic (ContinuousMap.id E)) (n : ℕ) :
    Function.Bijective (singularCohomologyB.map R A n p) := by
  have := Fintype.ofFinite G
  obtain ⟨u, hu⟩ := hcard
  rw [Nat.card_eq_fintype_card] at hu
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
      coe_singularCocycleMap] at ha
    rw [singularCohomologyB.mk_eq_zero_iff]
    cases n with
    | zero =>
      rw [mem_singularCoboundaries_zero_iff] at ha ⊢
      exact singularCochainMap_injective (R := R) hp 0 (ha.trans (map_zero _).symm)
    | succ m =>
      rw [mem_singularCoboundaries_succ_iff] at ha ⊢
      obtain ⟨ψ, hψ⟩ := ha
      obtain ⟨θ, hθ⟩ := exists_singularCochainMap_eq (R := R) hp m
        (φ := average hp u m ψ) fun g => deck_average hp u m g ψ
      refine ⟨θ, singularCochainMap_injective (R := R) hp (m + 1) ?_⟩
      rw [singularCochainMap_singularCoboundary, hθ, ← average_coboundary, hψ,
        average_pullback hp u hu]
  · intro a
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
    obtain ⟨θ, hθ⟩ := exists_singularCochainMap_eq (R := R) hp n
      (φ := average hp u n φ.1) fun g => deck_average hp u n g φ.1
    have hθ' : θ ∈ singularCocyclesB R X A n := by
      rw [mem_singularCocycles_iff]
      apply singularCochainMap_injective (R := R) hp (n + 1)
      rw [singularCochainMap_singularCoboundary, hθ, ← average_coboundary,
        mem_singularCocycles_iff.1 φ.2, map_zero, map_zero]
    refine ⟨Submodule.Quotient.mk ⟨θ, hθ'⟩, ?_⟩
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_mk_iff, coe_singularCocycleMap,
      hθ]
    have e : average hp u n φ.1 - φ.1 = (↑u⁻¹ : R) • ∑ g : G,
        (singularCochainMap R A n (deckMap hp g) φ.1 - φ.1) := by
      simp only [average, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
        Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul R (Fintype.card G), ← hu, smul_smul, Units.inv_mul, one_smul]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_)
    have := singularCohomologyB.mk_eq_mk_iff.1
      (((singularCohomologyB.map_mk R A n (deckMap hp g) φ).symm.trans
        (LinearMap.congr_fun ((singularCohomologyB.map_eq_of_homotopic R A n (hhom g)).trans
          (singularCohomologyB.map_id R A n)) _)).trans (LinearMap.id_apply _))
    simpa [coe_singularCocycleMap] using this

end FarTopology.SkeinFloer
