/-
The torsion of based complexes under a semilinear isomorphism along a homomorphism of fields.
-/
import Canon.Lemmas.Torsion.Contraction

/-!
# The torsion under semilinear maps of based complexes

Let `σ : F → F'` be a homomorphism of fields, `C` a based complex over `F` and `D` one over `F'`,
in any universes, and let `g i : C_i → D_i` be `σ`-semilinear maps that commute with the
differentials and carry the basis of `C_i` to the basis of `D_i`: so `D` is `F' ⊗_σ C`.  Then
`C` and `D` are acyclic together, and the torsion of `D` is the image under `σ` of the torsion
of `C`.

* `Torsion.bracket_semilinear`: the determinants of sequences of vectors.
* `Torsion.acyclicTorsion_semilinear`: the comparison of the torsions.
-/

open CategoryTheory

namespace Torsion

universe a b v w

variable {F : Type a} [Field F] {F' : Type b} [Field F'] {σ : F →+* F'}

/-- A semilinear map that carries one basis to another carries determinants of sequences of
vectors to their images under the homomorphism. -/
theorem bracket_semilinear {V : Type v} [AddCommGroup V] [Module F V] {W : Type w}
    [AddCommGroup W] [Module F' W] (g : V →ₛₗ[σ] W) {n q : ℕ}
    (c : Module.Basis (Fin n) F V) (d : Module.Basis (Fin n) F' W)
    (hg : ∀ j, g (c j) = d j) (x : Fin q → V) :
    bracket d (fun j => g (x j)) = σ (bracket c x) := by
  have hrepr : ∀ y k, d.repr (g y) k = σ (c.repr y k) := fun y k => by
    conv_lhs => rw [← c.sum_repr y]
    rw [map_sum]; simp [map_smulₛₗ, hg, Finsupp.single_apply]
  unfold bracket
  split_ifs with h
  · subst h
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, hrepr]
  · exact (map_zero σ).symm

/-- Sequences whose determinants with the boundaries do not vanish show that a complex is
acyclic, and are auxiliary choices for its torsion. -/
theorem acyclic_and_isSplitting_of_bracket_ne_zero {D : ChainComplex (ModuleCat.{v} F) ℕ}
    {n : ℕ → ℕ} (d : ∀ i, Module.Basis (Fin (n i)) F (D.X i)) {r : ℕ → ℕ}
    (x : ∀ i, Fin (r i) → D.X i) (z : ∀ i, Fin 0 → D.cycles i) (hr : r 0 = 0)
    (hne : ∀ i, bracket (d i) (juxtaposed D x z (i + 1) i) ≠ 0) :
    ∃ hD : D.Acyclic, IsSplitting D (emptyHomologyBasis D hD) x z := by
  have hbasis := fun i => linearIndependent_and_span_of_bracket_ne_zero (d i) _ (hne i)
  have hac : D.Acyclic := acyclic_of_subsingleton_homology D fun i => by
    have hspan := span_homologyπ_of_adapted (b := x) (z := z) hr
      (fun i => (hbasis i).1) (fun i => (hbasis i).2) i
    have hbot : Submodule.span F (Set.range fun j : Fin 0 => (D.homologyπ i).hom (z i j)) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hbot] at hspan
    exact ⟨fun p q => ((Submodule.mem_bot _).1 (hspan Submodule.mem_top)).trans
      ((Submodule.mem_bot _).1 (hspan Submodule.mem_top)).symm⟩
  exact ⟨hac, hr, fun i => linearIndependent_boundary_of_adapted (b := x) (z := z)
      (fun i => (hbasis i).1) i,
    fun i => range_d_le_span_of_adapted (b := x) (z := z) (fun i => (hbasis i).2) i,
    fun i j => j.elim0⟩

variable {C : ChainComplex (ModuleCat.{v} F) ℕ} {D : ChainComplex (ModuleCat.{w} F') ℕ}
  {n : ℕ → ℕ} (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
  (d : ∀ i, Module.Basis (Fin (n i)) F' (D.X i)) (g : ∀ i, C.X i →ₛₗ[σ] D.X i)
  (hg : ∀ i j, g i (c i j) = d i j)
  (hd : ∀ i x, g i ((C.d (i + 1) i).hom x) = (D.d (i + 1) i).hom (g (i + 1) x))

include hg hd in
/-- A based complex is acyclic if its semilinear image is. -/
theorem acyclic_of_semilinear (hD : D.Acyclic) : C.Acyclic := by
  let _ : Algebra F F' := σ.toAlgebra
  obtain ⟨r, hr⟩ := (Algebra.linearMap F F').exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 σ.injective)
  have hr' : ∀ p q, r (σ p * q) = p * r q := fun p q => by
    rw [← RingHom.algebraMap_toAlgebra σ, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hr1 : ∀ p, r (σ p) = p := fun p => LinearMap.congr_fun hr p
  -- the left inverses of the maps of the chain spaces
  let R : ∀ i, D.X i →+ C.X i := fun i =>
    { toFun := fun y => ∑ k, r ((d i).repr y k) • c i k
      map_zero' := by simp
      map_add' := fun y y' => by simp [add_smul, Finset.sum_add_distrib] }
  have hrepr : ∀ i x k, (d i).repr (g i x) k = σ ((c i).repr x k) := fun i x k => by
    conv_lhs => rw [← (c i).sum_repr x]
    rw [map_sum]; simp [map_smulₛₗ, hg, Finsupp.single_apply]
  have hRg : ∀ i x p, R i (p • g i x) = r p • x := fun i x p => by
    show ∑ k, r ((d i).repr (p • g i x) k) • c i k = r p • x
    conv_rhs => rw [← (c i).sum_repr x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hrepr]
    rw [mul_comm p, hr', smul_smul, mul_comm]
  have hRd : ∀ i y, R i ((D.d (i + 1) i).hom y) = (C.d (i + 1) i).hom (R (i + 1) y) := fun i y => by
    conv_lhs => rw [← (d (i + 1)).sum_repr y]
    show _ = (C.d (i + 1) i).hom (∑ k, r ((d (i + 1)).repr y k) • c (i + 1) k)
    simp only [map_sum, map_smul, ← hg, ← hd, hRg]
  have hsub := subsingleton_homology_of_acyclic D hD
  refine acyclic_of_subsingleton_homology C fun i => ⟨fun ξ η => ?_⟩
  have hzero : ∀ ξ : C.homology i, ξ = 0 := by
    intro ξ
    obtain ⟨y, rfl⟩ := homologyπ_surjective C i ξ
    rw [homologyπ_eq_zero_iff]
    have hcycle : ∃ z, (D.iCycles i).hom z = g i ((C.iCycles i).hom y) := by
      cases i with
      | zero => exact exists_cycle_zero D _
      | succ j =>
        refine exists_cycle_of_d_eq_zero D j _ ?_
        rw [← hd, d_iCycles_apply C (j + 1) j y, map_zero]
    obtain ⟨z, hz⟩ := hcycle
    obtain ⟨u, hu⟩ := (homologyπ_eq_zero_iff D i z).1 ((hsub i).elim _ _)
    refine ⟨R (i + 1) u, ?_⟩
    rw [← hRd, hu, hz, ← one_smul F' (g i _), hRg, ← map_one σ, hr1, one_smul]
  exact (hzero ξ).trans (hzero η).symm

include hg hd in
/-- **The torsion commutes with semilinear isomorphisms of based complexes.** -/
theorem acyclicTorsion_semilinear (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    acyclicTorsion D d = σ (acyclicTorsion C c) := by
  by_cases hC : C.Acyclic
  swap
  · rw [acyclicTorsion_of_not_acyclic _ hC, map_zero,
      acyclicTorsion_of_not_acyclic _ fun h => hC (acyclic_of_semilinear c d g hg hd h)]
  have : ∀ i, Module.Finite F (C.X i) := fun i => Module.Finite.of_basis (c i)
  obtain ⟨r, x, z, hs⟩ := exists_isSplitting C (emptyHomologyBasis C hC)
  let x' : ∀ i, Fin (r i) → D.X i := fun i j => g i (x i j)
  let z' : ∀ i, Fin 0 → D.cycles i := fun _ j => j.elim0
  have hjux : ∀ i, juxtaposed D x' z' (i + 1) i =
      fun j => g i (juxtaposed C x z (i + 1) i j) := by
    intro i
    rw [juxtaposed_eq_append, juxtaposed_eq_append]
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left, Fin.append_left]
      exact (hd i (x (i + 1) j)).symm
    · rw [Fin.append_right, Fin.append_right]
  have hbr : ∀ i, bracket (d i) (juxtaposed D x' z' (i + 1) i) =
      σ (bracket (c i) (juxtaposed C x z (i + 1) i)) := fun i => by
    rw [hjux]
    exact bracket_semilinear (g i) (c i) (d i) (hg i) _
  obtain ⟨hD, hs'⟩ := acyclic_and_isSplitting_of_bracket_ne_zero d x' z' hs.1 fun i => by
    rw [hbr]
    exact (map_ne_zero σ).2 (hs.bracket_ne_zero c i)
  rw [acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hD),
    acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hC), torsion_eq_prod hs' _ m hm,
    torsion_eq_prod hs _ m hm, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [hbr, map_zpow₀]

end Torsion
