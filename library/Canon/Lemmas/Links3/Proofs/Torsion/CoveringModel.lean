/-
Torsions of based models of the singular chains and the official Reidemeister torsion.
-/
import Canon.Lemmas.CWComplex.TorsionModel

/-!
# Torsions of models and Reidemeister torsions

A torsion of a covering space can be computed from the lifted cells of a finite CW complex, which
is the official `Topology.CWComplex.IsReidemeisterTorsion`, or from any based free complex over the
group ring that has the homology of the singular chains, which is
`Topology.RelCWComplex.IsModelTorsion`.  The second notion needs no cells, but it allows every
basis, so it fixes the torsion only up to the image of a unit of `ℤ[G]`, where the cells fix it up
to a sign and an element of `G`.

## Main results

* `Published3.Links.isModelTorsion_iff_exists_unit`: the torsions of models are the Reidemeister
  torsion times the images of the units of `ℤ[G]`.
* `Published3.Links.isModelTorsion_iff_isReidemeisterTorsion`: the two notions are the same when
  `G` has unique products, for instance when it is free abelian.
-/

universe u

open Topology Topology.CWComplex Topology.RelCWComplex

namespace Published3.Links

variable {E X G K : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)] {p : E → X} [CommGroup G]
  [MulAction G E] [ContinuousConstSMul G E] [Field K]

omit [T2Space X] in
/-- A finite CW complex has no cells above some dimension, so numberings of the cells are empty
from there on. -/
private theorem exists_numCells_eq_zero {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) : ∃ m, ∀ i, m < i → k i = 0 := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  refine ⟨m, fun i hi => ?_⟩
  have h1 := hm i hi.le
  have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
  by_contra h3
  exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩

/-- A based free complex with a basis vector in degree `0` has another basis for which the torsion
after `φ` is multiplied by the image of a given unit. -/
private theorem exists_basis_acyclicTorsion_eq_mul (φ : MonoidAlgebra ℤ G →+* K)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ} {k : ℕ → ℕ}
    (b : ∀ n, Module.Basis (Fin (k n)) (MonoidAlgebra ℤ G) (P.X n)) {m : ℕ}
    (hm : ∀ i, m < i → k i = 0) (j₀ : Fin (k 0)) (u : (MonoidAlgebra ℤ G)ˣ) :
    ∃ b' : ∀ n, Module.Basis (Fin (k n)) (MonoidAlgebra ℤ G) (P.X n),
      Torsion.acyclicTorsion (ExtendScalars.complex φ P) (fun n => ExtendScalars.basis φ (b' n)) =
        φ u * Torsion.acyclicTorsion (ExtendScalars.complex φ P)
          fun n => ExtendScalars.basis φ (b n) := by
  classical
  let W : ∀ n, Fin (k n) → (MonoidAlgebra ℤ G)ˣ := fun n j =>
    if (⟨n, j⟩ : Σ n, Fin (k n)) = ⟨0, j₀⟩ then u else 1
  have hb : ∀ n, ExtendScalars.basis φ ((b n).unitsSMul (W n)) =
      (ExtendScalars.basis φ (b n)).unitsSMul fun j => Units.map (φ : _ →* K) (W n j) := by
    intro n
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    rw [ExtendScalars.basis_apply, Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply,
      Units.smul_def, ExtendScalars.mk_smul, ExtendScalars.basis_apply]
    rfl
  have hdet : ∀ n, (ExtendScalars.basis φ ((b n).unitsSMul (W n))).det
      (ExtendScalars.basis φ (b n)) = (φ (∏ j, W n j : (MonoidAlgebra ℤ G)ˣ))⁻¹ := by
    intro n
    rw [hb, Module.Basis.det_unitsSMul, AlternatingMap.smul_apply, Module.Basis.det_self,
      smul_eq_mul, mul_one, ← map_prod, Units.val_inv_eq_inv_val]
    rfl
  refine ⟨fun n => (b n).unitsSMul (W n), (Torsion.acyclicTorsion_chain_basis_change
    (C := ExtendScalars.complex φ P) (fun n => ExtendScalars.basis φ (b n)) (fun n =>
      ExtendScalars.basis φ ((b n).unitsSMul (W n))) m hm).trans (congrArg (· * _) ?_)⟩
  refine (Finset.prod_eq_single 0 (fun i _ hi => ?_) fun h0 =>
    (h0 (Finset.mem_range.2 (Nat.succ_pos m))).elim).trans ?_
  · have h1 : ∏ j, W i j = 1 :=
      Finset.prod_eq_one fun j _ => if_neg fun h => hi (congrArg Sigma.fst h)
    refine (congrArg (· ^ _) ((hdet i).trans ?_)).trans (one_zpow _)
    rw [h1, Units.val_one, map_one, inv_one]
  · have h0 : ∏ j, W 0 j = u := by
      rw [Finset.prod_eq_single j₀ (fun j _ hj => if_neg fun h => hj ?_) (by simp)]
      · exact if_pos rfl
      · simpa using h
    refine (congrArg (· ^ _) ((hdet 0).trans (by rw [h0]))).trans ?_
    simp

/-- **The torsions of based models of the singular chains are the Reidemeister torsions up to
units.**  For a covering of a finite CW complex with a vertex, with commutative group `G`, they are
the products of one Reidemeister torsion with the images of the units of the group ring. -/
theorem isModelTorsion_iff_exists_unit (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* K) (i₀ : cell (Set.univ : Set X) 0) {τ : K}
    (h : IsReidemeisterTorsion hp φ τ) (τ' : K) :
    IsModelTorsion E φ τ' ↔ ∃ u : (MonoidAlgebra ℤ G)ˣ, τ' = φ u * τ := by
  obtain ⟨f, o, k, ord, c, hc, rfl⟩ := h
  obtain ⟨m, hm⟩ := exists_numCells_eq_zero ord
  obtain ⟨b, c₁, hc₁, hb⟩ := f.exists_basis_isTorsion hp φ ord
  obtain ⟨g, hi, hs⟩ := exists_chainMap_equivariantSingularComplex ℤ hp f
  obtain ⟨ε, a, ha⟩ := exists_acyclicTorsion_extendScalars_eq_mul hp φ f f (fun _ _ => 1) o ord ord
    c₁ c hc₁ hc m hm
  let sgn (δ : ℤˣ) : (MonoidAlgebra ℤ G)ˣ :=
    Units.map (Int.castRingHom (MonoidAlgebra ℤ G) : ℤ →* _) δ
  have hsgn : ∀ δ : ℤˣ, φ (sgn δ) = ((δ : ℤ) : K) := fun δ => map_intCast φ (δ : ℤ)
  let ω : (MonoidAlgebra ℤ G)ˣ := sgn ε * (MonoidAlgebra.of ℤ G).toHomUnits a
  have hω : Torsion.acyclicTorsion (twistedCellularChainComplex hp φ) c = φ ω *
      Torsion.acyclicTorsion (ExtendScalars.complex φ (coveringCellularChainComplex hp))
        fun n => ExtendScalars.basis φ (b n) := by
    refine ha.trans (congrArg₂ (· * ·) ?_ hb.symm)
    rw [← hsgn]
    exact (map_mul φ _ _).symm
  rw [hω]
  constructor
  · rintro ⟨P, N, b', g', δ, hi', hs', ⟨m', hm'⟩, rfl⟩
    obtain ⟨v, hv⟩ := exists_unit_acyclicTorsion_eq_of_models hi' hs' hi hs b' b (max m' m)
      (fun i hi => hm' i ((le_max_left _ _).trans_lt hi))
      (fun i hi => hm i ((le_max_right _ _).trans_lt hi)) (RingHom.id _) φ
    refine ⟨sgn δ * v * ω⁻¹, (congrArg (_ * ·) hv).trans ?_⟩
    rw [← hsgn, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul,
      inv_mul_cancel_right]
    rfl
  · rintro ⟨u, rfl⟩
    obtain ⟨b', hb'⟩ := exists_basis_acyclicTorsion_eq_mul φ b hm ((ord 0).symm i₀) (u * ω)
    refine ⟨_, k, b', g, 1, hi, hs, ⟨m, hm⟩, ?_⟩
    have hu : φ (u * ω : (MonoidAlgebra ℤ G)ˣ) = φ u * φ ω := map_mul φ _ _
    rw [hb', hu, Units.val_one, Int.cast_one, one_mul, mul_assoc]

/-- **With trivial units the two notions of torsion are the same.**  When the group `G` has unique
products, as a free abelian group has, the units of `ℤ[G]` are `± g`, and an element is the torsion
of a based model of the singular chains exactly when it is a Reidemeister torsion. -/
theorem isModelTorsion_iff_isReidemeisterTorsion [UniqueProds G] (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* K) (i₀ : cell (Set.univ : Set X) 0) (τ : K) :
    IsModelTorsion E φ τ ↔ IsReidemeisterTorsion hp φ τ := by
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  have hcell : ∀ n, _root_.Finite (cell (Set.univ : Set X) n) := fun n =>
    RelCWComplex.FiniteType.finite_cell n
  let ord := fun n => (_root_.Finite.equivFin (cell (Set.univ : Set X) n)).symm
  refine ⟨fun h => ?_, fun h => (isModelTorsion_iff_exists_unit hp φ i₀ h τ).2 ⟨1, by simp⟩⟩
  obtain ⟨m, hm⟩ := exists_numCells_eq_zero ord
  obtain ⟨-, c, hc, -⟩ := f.exists_basis_isTorsion hp φ ord
  obtain ⟨u, rfl⟩ := (isModelTorsion_iff_exists_unit hp φ i₀ ⟨f, _, _, ord, c, hc, rfl⟩ τ).1 h
  obtain ⟨ε, a, ha⟩ := MonoidAlgebra.exists_map_units_eq φ u
  obtain ⟨f', o', c', hc', ht⟩ := exists_basis_acyclicTorsion_extendScalars_eq_mul hp φ f
    (fun _ _ => 1) ord c hc m hm i₀ ε a
  exact ⟨f', o', _, ord, c', hc', by rw [ha]; exact ht.symm⟩

end Published3.Links
