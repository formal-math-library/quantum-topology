import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.DotSliding

/-!
# The Koszul complex of a set of variables as an algebra of operators

For a set `S` of variables, the cochains are the families of elements of a complex of bimodules
indexed by the subsets of `S`. Operators of the complex act componentwise, the exterior
generators by wedging, and the Koszul differential is `∑ i ∈ S, θ i ∧ e i`.

## Main definitions

* `Soergel.BimoduleComplex.componentwise`: the componentwise action.
* `Soergel.BimoduleComplex.wedge`: the exterior generators.
* `Soergel.BimoduleComplex.koszulOn`: the differential.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n))

/-- The Koszul cochains of the variables in `S`. -/
abbrev KoszulCochains : Type :=
  {I : Finset (Fin n) // I ⊆ S} → M.carrier

/-- An operator of the complex acting on every component of a cochain. -/
def componentwise : Module.End k M.carrier →ₐ[k] Module.End k (M.KoszulCochains S) :=
  AlgHom.ofLinearMap
    { toFun := fun f => LinearMap.compLeft f _
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    rfl (fun _ _ => rfl)

theorem componentwise_apply (f : Module.End k M.carrier) (φ : M.KoszulCochains S)
    (I : {I : Finset (Fin n) // I ⊆ S}) : M.componentwise S f φ I = f (φ I) :=
  rfl

/-- The exterior generator `e i`: the value at `I` is the signed value at `I \ {i}` when `i ∈ I`,
and zero otherwise. -/
def exteriorMul (i : Fin n) : Module.End k (M.KoszulCochains S) :=
  LinearMap.pi fun I =>
    if i ∈ I.1 then
      koszulSign I.1 i • LinearMap.proj ⟨I.1.erase i, (Finset.erase_subset _ _).trans I.2⟩
    else 0

theorem exteriorMul_apply (i : Fin n) (φ : M.KoszulCochains S) (I : {I : Finset (Fin n) // I ⊆ S}) :
    M.exteriorMul S i φ I = if i ∈ I.1 then
      koszulSign I.1 i • φ ⟨I.1.erase i, (Finset.erase_subset _ _).trans I.2⟩ else 0 := by
  rw [exteriorMul, LinearMap.pi_apply]
  split <;> rfl

theorem commute_componentwise_wedge (f : Module.End k M.carrier) (i : Fin n) :
    Commute (M.componentwise S f) (M.exteriorMul S i) := by
  refine LinearMap.ext fun φ => funext fun I => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, componentwise_apply, exteriorMul_apply, exteriorMul_apply]
  split
  · rw [map_zsmul]
    rfl
  · exact map_zero f

theorem wedge_mul_self (i : Fin n) : M.exteriorMul S i * M.exteriorMul S i = 0 :=
  LinearMap.ext fun φ => funext fun I => by
    rw [Module.End.mul_apply, exteriorMul_apply]
    split
    · rw [exteriorMul_apply, if_neg (Finset.notMem_erase i _), smul_zero]
      rfl
    · rfl

theorem wedge_mul_wedge (i j : Fin n) : M.exteriorMul S i * M.exteriorMul S j = -(M.exteriorMul S j * M.exteriorMul S i) :=
  LinearMap.ext fun φ => funext fun I => by
    rcases eq_or_ne i j with rfl | hne
    · rw [M.wedge_mul_self, neg_zero]
    simp only [LinearMap.neg_apply, Pi.neg_apply, Module.End.mul_apply, exteriorMul_apply,
      Finset.mem_erase]
    by_cases hi : i ∈ I.1
    · by_cases hj : j ∈ I.1
      · rw [if_pos hi, if_pos hj, if_pos ⟨hne.symm, hj⟩, if_pos ⟨hne, hi⟩, smul_smul, smul_smul,
          koszulSign_mul_erase hi hj hne, neg_smul]
        congr 3
        exact Subtype.ext (Finset.erase_right_comm)
      · simp [hi, hj]
    · simp [hi]

/-- The Koszul differential of the variables in `S`. -/
def koszulOn : Module.End k (M.KoszulCochains S) :=
  ∑ i ∈ S, M.componentwise S (M.theta i) * M.exteriorMul S i

theorem commute_theta {f : Module.End k M.carrier} (hf : f ∈ M.biCentralizer) (i : Fin n) :
    Commute f (M.theta i) :=
  (mem_leftCentralizer.mp hf.1 i).sub_right (mem_rightCentralizer.mp hf.2 i)

theorem theta_comm (i j : Fin n) : Commute (M.theta i : Module.End k M.carrier) (M.theta j) :=
  LinearMap.ext fun m => M.theta_comm_apply i j m

theorem koszulOn_mul_self : M.koszulOn S * M.koszulOn S = 0 := by
  have key : ∀ T : Finset (Fin n), (∑ i ∈ T, M.componentwise S (M.theta i) * M.exteriorMul S i) *
      (∑ i ∈ T, M.componentwise S (M.theta i) * M.exteriorMul S i) = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, mul_add, add_mul, add_mul, ih, add_zero]
      have hc : ∀ i j, M.componentwise S (M.theta i) * M.exteriorMul S i *
          (M.componentwise S (M.theta j) * M.exteriorMul S j) =
          M.componentwise S (M.theta i * M.theta j) * (M.exteriorMul S i * M.exteriorMul S j) := fun i j => by
        rw [map_mul, Commute.mul_mul_mul_comm]
        exact (M.commute_componentwise_wedge S _ _).symm
      rw [hc, M.wedge_mul_self, mul_zero, zero_add, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hc, hc, (M.theta_comm a j).eq, M.wedge_mul_wedge S j a]
      rw [mul_neg (M.componentwise S (M.theta j * M.theta a)) (M.exteriorMul S a * M.exteriorMul S j),
        neg_add_cancel (M.componentwise S (M.theta j * M.theta a) * (M.exteriorMul S a * M.exteriorMul S j))]
  exact key S

theorem commute_componentwise_koszulOn {f : Module.End k M.carrier} (hf : f ∈ M.biCentralizer) :
    Commute (M.componentwise S f) (M.koszulOn S) :=
  Commute.sum_right _ _ _ fun i _ =>
    ((M.commute_theta hf i).map (M.componentwise S)).mul_right (M.commute_componentwise_wedge S f i)

theorem koszulOn_mul_wedge (i : Fin n) :
    M.koszulOn S * M.exteriorMul S i = -(M.exteriorMul S i * M.koszulOn S) := by
  rw [koszulOn, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, M.wedge_mul_wedge S j i, ← mul_assoc (M.exteriorMul S i),
    ← (M.commute_componentwise_wedge S _ i).eq, mul_assoc,
    mul_neg (M.componentwise S (M.theta j)) (M.exteriorMul S i * M.exteriorMul S j)]

/-- The componentwise action of the operators that commute with both actions, as operators that
commute with the Koszul differential. -/
def componentwiseCentral :
    M.biCentralizer →ₐ[k] Subalgebra.centralizer k {M.koszulOn S} :=
  ((M.componentwise S).comp M.biCentralizer.val).codRestrict _ fun f =>
    (Subalgebra.mem_centralizer_iff k).mpr fun g hg => by
      rw [Set.mem_singleton_iff.mp hg]
      exact (M.commute_componentwise_koszulOn S f.2).eq.symm

theorem wedge_mem_stabilizer (i : Fin n) :
    M.exteriorMul S i ∈ stabilizer (LinearMap.ker (M.koszulOn S)) ⊓
      stabilizer (LinearMap.range (M.koszulOn S)) := by
  refine ⟨mem_stabilizer_ker (g := -M.exteriorMul S i) ?_, mem_stabilizer_range (g := -M.exteriorMul S i) ?_⟩
  · rw [neg_mul (M.exteriorMul S i) (M.koszulOn S), M.koszulOn_mul_wedge]
  · rw [mul_neg (M.koszulOn S) (M.exteriorMul S i), M.koszulOn_mul_wedge,
      neg_neg (M.exteriorMul S i * M.koszulOn S)]

/-- The cochains of internal degree `a`, Hochschild degree `j` and homological degree `b`. -/
def koszulPiece (a j b : ℤ) : Submodule k (M.KoszulCochains S) :=
  (M.hochschildCochain a j b).map
    (LinearMap.funLeft k M.carrier (Subtype.val : {I : Finset (Fin n) // I ⊆ S} → _))

theorem mem_koszulPiece {a j b : ℤ} {φ : M.KoszulCochains S} :
    φ ∈ M.koszulPiece S a j b ↔
      ∀ I : {I : Finset (Fin n) // I ⊆ S},
        φ I ∈ M.piece (a + 2 * j) b ∧ ((I.1.card : ℤ) ≠ j → φ I = 0) := by
  classical
  constructor
  · rintro ⟨ψ, hψ, rfl⟩ I
    exact hψ I.1
  · intro h
    refine ⟨fun I => if hI : I ⊆ S then φ ⟨I, hI⟩ else 0, fun I => ?_, ?_⟩
    · by_cases hI : I ⊆ S
      · simp only [dif_pos hI]
        exact h ⟨I, hI⟩
      · simp only [dif_neg hI]
        exact ⟨zero_mem _, fun _ => trivial⟩
    · funext I
      simp [LinearMap.funLeft_apply, I.2]

end BimoduleComplex

end Soergel
