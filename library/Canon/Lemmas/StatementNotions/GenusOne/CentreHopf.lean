/-
The Hopf structure of the quantum group of a reductive group on its central elements.
-/
import Canon.Lemmas.GarsideBaxter.Loop.TensorDetect
import Canon.Lemmas.StatementNotions.GenusOne.CentreGenerators
import Canon.Lemmas.StatementNotions.GenusOne.LegMatrix
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixAction
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixDouble

/-!
# The `l`-centre in the Hopf algebra

The quantum group of `G` at a root of unity of order `l` has central elements, the `l`-th powers of
its root vectors and of its torus elements.  By the functions of `G` in the quantum group their
subalgebra is a subcoalgebra, and it acts by the counit on the objects of `Rep_q(G)`.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.comul_mem`: the coproduct.
* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.weightAction_eq`: the action.
-/

open ChainFactorization QuantumGroup TensorProduct
open ShortProofs.CharacterVariety.Model
open Algebra.TensorProduct (includeLeft includeRight)
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.GenusOne

section Legs

variable {k E B B' : Type*} [CommRing k] [Ring E] [Algebra k E] [Ring B] [Algebra k B] [Ring B']
  [Algebra k B'] {S : Subalgebra k B} {X : E ⊗[k] B}

/-- A map on the second leg of a matrix with entries in a subalgebra. -/
theorem secondLeg_mem {S' : Subalgebra k B'} {φ : B →ₐ[k] B'} (h : ∀ s ∈ S, φ s ∈ S')
    (hX : X ∈ (secondLeg E S.val).range) : secondLeg E φ X ∈ (secondLeg E S'.val).range := by
  obtain ⟨Y, rfl⟩ := hX
  refine ⟨secondLeg E ((φ.comp S.val).codRestrict S' fun s => h s s.2) Y, ?_⟩
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul e s => rfl
  | add X Y hX hY => simp only [map_add, hX, hY]

/-- The entries of a matrix with second leg in a subalgebra. -/
theorem entriesOf_mem (hX : X ∈ (secondLeg E S.val).range) (ξ : Module.Dual k E) :
    entriesOf X ξ ∈ S := by
  obtain ⟨Y, rfl⟩ := hX
  exact (entriesOf_map S.val Y ξ).symm ▸ (entriesOf Y ξ).2

/-- Pairs of endomorphisms that act trivially. -/
private theorem eq_one_of_endTensorEndAlgHom {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V] [Module.Finite k W]
    {X : Module.End k V ⊗[k] Module.End k W}
    (h : Module.endTensorEndAlgHom (R := k) (S := k) (A := k) X = 1) : X = 1 :=
  GarsideBaxter.endTensorEndAlgHom_injective (h.trans (map_one _).symm)

/-- Elements with the span of some words are in the subalgebra of the letters. -/
private theorem mem_adjoin_of_span_eq {k A ι J : Type*} [CommRing k] [Ring A] [Algebra k A]
    {e : ι → A} {s : Set ι} {x : J → A} {p : List J → Prop} {m : ι}
    (h : Submodule.span k (e '' s) = Submodule.span k {u | ∃ w, p w ∧ (List.map x w).prod = u})
    (hm : m ∈ s) : e m ∈ Algebra.adjoin k (Set.range x) := by
  have h1 : e m ∈ Submodule.span k (e '' s) := Submodule.subset_span ⟨m, hm, rfl⟩
  rw [h] at h1
  have h2 : Submodule.span k {u | ∃ w, p w ∧ (List.map x w).prod = u} ≤
      Subalgebra.toSubmodule (Algebra.adjoin k (Set.range x)) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, -, rfl⟩
    change (List.map x w).prod ∈ Algebra.adjoin k (Set.range x)
    refine list_prod_mem fun y hy => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact h2 h1

end Legs

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The matrix of two legs on a pull-back has its second leg in the `l`-centre if the elements with
an action do. -/
theorem legMatrix_pullFree_mem (hq : G.IsFrobeniusOrder q) (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] {ι : Type} {u : ι → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
    {b : ι → Uq.latticeSpecialization ℂ G.weightDatum q}
    (h : ∀ m, (pullFree hq V).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u m)) ≠ 0 →
      b m ∈ powerPart G q) : legMatrix u b (pullFree hq V) ∈
        (secondLeg (Module.End ℂ (pullFree hq V).obj.V) (powerPart G q).val).range := by
  refine finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun p => ?_
  by_cases h1 : (pullFree hq V).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) = 0
  · rw [h1, zero_mul, zero_tmul]
    exact zero_mem _
  by_cases h2 : (pullFree hq V).obj.proj p.2 = 0
  · rw [h2, mul_zero, zero_tmul]
    exact zero_mem _
  obtain ⟨y, hy⟩ := HalfRMatrix.exists_eq_of_proj_ne_zero V h2
  have hK : Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.2) ∈ powerPart G q :=
    (le_sup_right : _ ≤ powerPart G q)
      (Algebra.subset_adjoin ⟨-y, congrArg _ ((smul_neg _ y).trans (congrArg _ hy))⟩)
  exact ⟨_ ⊗ₜ ⟨_, mul_mem (h _ h1) hK⟩, rfl⟩

namespace HalfRMatrix

variable [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q}
  {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
  {D : RibbonDatum G ℂ q} (hj : P.IsClassicalMap hq.1 j) (hj' : Function.Injective j)
  (hP : P.IsRMatrix)

include hj hj' hP in
/-- A subalgebra that contains the central torus and the entries on the pull-backs contains the
`l`-centre. -/
theorem IsClassicalMap.powerPart_le {S : Subalgebra ℂ (Uq.latticeSpecialization ℂ G.weightDatum q)}
    (hK : ∀ x, Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • x) ∈ S)
    (hS : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] ξ,
      entriesOf (P.matrix (pullFree hq.1 V)) ξ ∈ S) : powerPart G q ≤ S := by
  rw [hj.powerPart_eq_adjoin hj' hP, Algebra.adjoin_le_iff]
  refine Set.union_subset (Set.range_subset_iff.2 fun f => ?_) (Set.range_subset_iff.2 hK)
  obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
  have h1 : (⊤ : Submodule ℂ (ClassicalFunctions G)) ≤
      (Subalgebra.toSubmodule S).comap j.toLinearMap := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨V, hV, v, ψ, hi⟩ := hb i
    change j (b i) ∈ S
    rw [hi, hj V v ψ]
    exact hS V _
  exact h1 Submodule.mem_top

variable (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
  {z : Uq.latticeSpecialization ℂ G.weightDatum q} (hz : z ∈ powerPart G q)
include hj hj' hP hR hz

/-- **The `l`-centre is a subcoalgebra** of the quantum group. -/
theorem IsClassicalMap.comul_mem : Coalgebra.comul (R := ℂ) z ∈ LinearMap.range
    (TensorProduct.map (powerPart G q).val.toLinearMap (powerPart G q).val.toLinearMap) := by
  let T := (Algebra.TensorProduct.map (powerPart G q).val (powerPart G q).val).range
  refine hj.powerPart_le hj' hP (S := T.comap (Bialgebra.comulAlgHom ℂ _)) (fun x => ?_)
    (fun V _ ξ => ?_) hz
  · have hx : Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • x) ∈ powerPart G q :=
      (le_sup_right : _ ≤ powerPart G q) (Algebra.subset_adjoin ⟨x, rfl⟩)
    classical exact ⟨⟨_, hx⟩ ⊗ₜ ⟨_, hx⟩, (Uq.latticeSpecialization.comul_K
      (injective_rootSum_weightDatum G) G.isFiniteType SmallHopf.isGoodValue _).symm⟩
  · have hl (s) (hs : s ∈ powerPart G q) : (includeLeft : _ →ₐ[ℂ] _ ⊗[ℂ] _) s ∈ T :=
      ⟨⟨s, hs⟩ ⊗ₜ 1, rfl⟩
    have hr (s) (hs : s ∈ powerPart G q) : (includeRight : _ →ₐ[ℂ] _ ⊗[ℂ] _) s ∈ T :=
      ⟨1 ⊗ₜ ⟨s, hs⟩, rfl⟩
    have h1 : P.lowerMatrix (pullFree hq.1 V) ∈ (secondLeg _ (powerPart G q).val).range :=
      legMatrix_pullFree_mem hq.1 V fun m hm =>
        (le_sup_left.trans' le_sup_left : _ ≤ powerPart G q) (by
          exact Algebra.mem_inf.2 ⟨mem_adjoin_of_span_eq (P.span_e (P.deg m)) rfl,
            P.e_mem_center m (P.mem_powers_of_lower V hm)⟩)
    have h2 : P.upperMatrix (pullFree hq.1 V) ∈ (secondLeg _ (powerPart G q).val).range :=
      legMatrix_pullFree_mem hq.1 V fun m hm =>
        (le_sup_left.trans' le_sup_right : _ ≤ powerPart G q) (by
          exact Algebra.mem_inf.2 ⟨mem_adjoin_of_span_eq (P.span_f (P.deg m)) rfl,
            P.f_mem_center m (P.mem_powers_of_raise V hm)⟩)
    have h := hR.isRMatrixOn (pullFree hq.1 V)
    change Bialgebra.comulAlgHom ℂ _ (entriesOf _ ξ) ∈ T
    rw [← entriesOf_map]
    refine entriesOf_mem ?_ ξ
    rw [HalfRMatrix.matrix, map_mul]
    refine mul_mem (h.comul_upper.symm ▸ mul_mem (secondLeg_mem hl h2) (secondLeg_mem hr h2))
      (h.comul_lower.symm ▸ mul_mem (secondLeg_mem hr h1) (secondLeg_mem hl h1))

/-- **The `l`-centre acts by the counit** on the objects. -/
theorem IsClassicalMap.weightAction_eq (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (V : FreeLusztigRep G ℂ q) : weightAction D V.obj z = Coalgebra.counit (R := ℂ) z • 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let c := (Algebra.ofId ℂ (Uq.latticeSpecialization ℂ G.weightDatum q)).comp
    (Bialgebra.counitAlgHom ℂ (Uq.latticeSpecialization ℂ G.weightDatum q))
  suffices h : powerPart G q ≤ AlgHom.equalizer (weightAction D V.obj)
      ((weightAction D V.obj).comp c) from
    (h hz).trans ((AlgHom.commutes _ _).trans (Algebra.algebraMap_eq_smul_one _))
  refine hj.powerPart_le hj' hP (fun x => ?_) (fun W _ ξ => ?_)
  · have h1 : c (Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • x)) = 1 :=
      (congrArg (algebraMap ℂ _) ((Uq.latticeSpecialization.exists_counit q
        (injective_rootSum_weightDatum G)).choose_spec.2.2 _)).trans (map_one _)
    refine (weightAction_K D V.obj _).trans (Eq.trans ?_
      (congrArg (weightAction D V.obj) h1.symm))
    simp only [hD, Units.val_one, LusztigRep.scale_one, map_one]
    rfl
  · have hW := IsFrobeniusMap.smallInvariants_pullFree hq.1 W
    have : Module.Finite ℂ (pullFree hq.1 W).obj.V := (pullFree hq.1 W).property.1
    have h := hR.isRMatrixOn (pullFree hq.1 W)
    have h1 : secondLeg _ (weightAction D V.obj) (P.lowerMatrix (pullFree hq.1 W)) = 1 :=
      eq_one_of_endTensorEndAlgHom ((hR.act_lower _ V).trans (rMatrix_eq_one_left hq.1 hD hW V))
    have h2 : secondLeg _ (weightAction D V.obj) (P.upperMatrix (pullFree hq.1 W)) = 1 :=
      eq_one_of_endTensorEndAlgHom ((hR.act_upper _ V).trans (rMatrixOp_eq_one_left hq.1 hD hW V))
    have h3 : secondLeg _ (weightAction D V.obj) (P.matrix (pullFree hq.1 W)) = 1 := by
      rw [HalfRMatrix.matrix, map_mul, h1, h2, one_mul]
    have h4 : secondLeg _ c (P.matrix (pullFree hq.1 W)) = 1 := by
      rw [HalfRMatrix.matrix, map_mul, h.counit_lower, h.counit_upper, one_mul]
    change weightAction D V.obj (entriesOf _ ξ) = weightAction D V.obj (c (entriesOf _ ξ))
    rw [← entriesOf_map, ← entriesOf_map, ← entriesOf_map, h3, h4,
      map_one (secondLeg _ (weightAction D V.obj))]

end HalfRMatrix

end StatementNotions.GenusOne

end
