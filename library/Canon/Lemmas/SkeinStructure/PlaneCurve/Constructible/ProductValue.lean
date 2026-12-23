/-
The closed value of a product of algebraic sets.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Collapse
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.OnePoint
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Product
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Rational
import Canon.Lemmas.Topology.OnePointProdLift

/-!
# The closed value of a product

The one-point compactification of `A × B` is the product of those of `A` and `B` with the two
axes at infinity collapsed, so `χ` of it less one is the product of the two values.

## Main results

* `SkeinStructure.Constructible.closedValue_coordProd`.
-/

open Set Topology AlgebraicTopology RealAlgebraic
open scoped OnePoint

namespace SkeinStructure.Constructible

variable {σ τ : Type} [Fintype σ] [Fintype τ]

/-- Compact models of the one-point compactifications of two algebraic sets give the value of
their product. -/
theorem closedValue_coordProd_of_models {A : Set (σ → ℝ)} {B : Set (τ → ℝ)} (hA : IsAlgebraic A)
    (hB : IsAlgebraic B) {K : Set (Option σ → ℝ)} (hK : IsAlgebraic K) (hKc : IsCompact K)
    (hA' : OnePoint A ≃ₜ K) {L : Set (Option τ → ℝ)} (hL : IsAlgebraic L) (hLc : IsCompact L)
    (hB' : OnePoint B ≃ₜ L) :
    closedValue (coordProd A B) = closedValue A * closedValue B := by
  have : T2Space (OnePoint A) := hA'.symm.t2Space
  have : T2Space (OnePoint B) := hB'.symm.t2Space
  have hC : IsClosed (coordProd A B) :=
    (hA.isClosed.preimage (by fun_prop)).inter (hB.isClosed.preimage (by fun_prop))
  have : LocallyCompactSpace ↥(coordProd A B) := hC.locallyCompactSpace
  let j : A × B ≃ₜ ↥(coordProd A B) :=
    { toFun := fun p => ⟨Sum.elim (p.1 : σ → ℝ) (p.2 : τ → ℝ),
        (congrArg (· ∈ A) (Sum.elim_comp_inl _ _)).mpr p.1.2,
        (congrArg (· ∈ B) (Sum.elim_comp_inr _ _)).mpr p.2.2⟩
      invFun := fun z => (⟨_, z.2.1⟩, ⟨_, z.2.2⟩)
      left_inv := fun p => Prod.ext (Subtype.ext (Sum.elim_comp_inl (p.1 : σ → ℝ) (p.2 : τ → ℝ)))
        (Subtype.ext (Sum.elim_comp_inr (p.1 : σ → ℝ) (p.2 : τ → ℝ)))
      right_inv := fun z => Subtype.ext (Sum.elim_comp_inl_inr _)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => by
        cases i with
        | inl s => exact (continuous_apply s).comp (continuous_subtype_val.comp continuous_fst)
        | inr t => exact (continuous_apply t).comp (continuous_subtype_val.comp continuous_snd)) _
      continuous_invFun :=
        ((continuous_pi fun s => (continuous_apply (Sum.inl s)).comp continuous_subtype_val :
            Continuous fun z : ↥(coordProd A B) => z.1 ∘ Sum.inl).subtype_mk _).prodMk
          ((continuous_pi fun t => (continuous_apply (Sum.inr t)).comp continuous_subtype_val :
            Continuous fun z : ↥(coordProd A B) => z.1 ∘ Sum.inr).subtype_mk _) }
  let a := fun z : ↥(K ×ˢ L) => hA'.symm ⟨z.1.1, z.2.1⟩
  let b := fun z : ↥(K ×ˢ L) => hB'.symm ⟨z.1.2, z.2.2⟩
  let q : C(↥(K ×ˢ L), OnePoint ↥(coordProd A B)) :=
    ⟨fun z => OnePoint.prodLift j (a z, b z),
      (OnePoint.continuous_prodLift j.continuous fun S hS => j.isCompact_preimage.2 hS).comp
        (((hA'.symm.continuous.comp (by fun_prop)).prodMk (hB'.symm.continuous.comp
          (by fun_prop))))⟩
  set N : Option σ → ℝ := (hA' ∞ : Option σ → ℝ) with hN
  set M : Option τ → ℝ := (hB' ∞ : Option τ → ℝ) with hM
  have hNK : N ∈ K := (hA' ∞).2
  have hML : M ∈ L := (hB' ∞).2
  have ha : ∀ z, a z = ∞ ↔ (z : (Option σ → ℝ) × (Option τ → ℝ)).1 = N := fun z => by
    show hA'.symm _ = _ ↔ _
    rw [Homeomorph.symm_apply_eq, Subtype.ext_iff]
  have hb : ∀ z, b z = ∞ ↔ (z : (Option σ → ℝ) × (Option τ → ℝ)).2 = M := fun z => by
    show hB'.symm _ = _ ↔ _
    rw [Homeomorph.symm_apply_eq, Subtype.ext_iff]
  set W : Set ((Option σ → ℝ) × (Option τ → ℝ)) := K ×ˢ {M} ∪ {N} ×ˢ L with hW
  have hz : ∀ z, q z = ∞ ↔ (z : (Option σ → ℝ) × (Option τ → ℝ)) ∈ W := fun z => by
    have hmem : (z : (Option σ → ℝ) × (Option τ → ℝ)) ∈ W ↔ a z = ∞ ∨ b z = ∞ := by
      rw [ha, hb]
      simp only [hW, mem_union, mem_prod, mem_singleton_iff, z.2.1, z.2.2, true_and, and_true]
      exact Or.comm
    rw [hmem]
    show OnePoint.prodLift j (a z, b z) = ∞ ↔ _
    induction a z using OnePoint.rec <;> induction b z using OnePoint.rec <;> simp
  have hinj : InjOn q {z | (z : (Option σ → ℝ) × (Option τ → ℝ)) ∉ W} := by
    intro z hzW z' hz'W h
    have h' : OnePoint.prodLift j (a z, b z) = OnePoint.prodLift j (a z', b z') := h
    have hne : OnePoint.prodLift j (a z, b z) ≠ ∞ := fun h0 => hzW ((hz z).1 h0)
    have hne' : OnePoint.prodLift j (a z', b z') ≠ ∞ := fun h0 => hz'W ((hz z').1 h0)
    have key : a z = a z' ∧ b z = b z' := by
      revert h' hne hne'
      induction a z using OnePoint.rec <;> induction b z using OnePoint.rec <;>
        induction a z' using OnePoint.rec <;> induction b z' using OnePoint.rec <;> simp
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (hA'.symm.injective key.1))
      (congrArg Subtype.val (hB'.symm.injective key.2)))
  have hq : Function.Surjective q := by
    intro y
    induction y using OnePoint.rec with
    | infty => exact ⟨⟨(N, M), hNK, hML⟩, (hz _).2 (Or.inl ⟨hNK, rfl⟩)⟩
    | coe c =>
      refine ⟨⟨((hA' (j.symm c).1 : Option σ → ℝ), (hB' (j.symm c).2 : Option τ → ℝ)),
        (hA' _).2, (hB' _).2⟩, ?_⟩
      show OnePoint.prodLift j (hA'.symm (hA' _), hB'.symm (hB' _)) = _
      simp
  have hNr : IsNbhdRetract ({N} : Set (Option σ → ℝ)) := isNbhdRetract_of_retraction
    (fun _ => N) continuous_const (fun _ => rfl) fun _ hx => (mem_singleton_iff.1 hx).symm
  have hMr : IsNbhdRetract ({M} : Set (Option τ → ℝ)) := isNbhdRetract_of_retraction
    (fun _ => M) continuous_const (fun _ => rfl) fun _ hx => (mem_singleton_iff.1 hx).symm
  have hKM := PlaneCurve.isNbhdRetract_prod hK.isNbhdRetract hMr
  have hNL := PlaneCurve.isNbhdRetract_prod hNr hL.isNbhdRetract
  have hcap : K ×ˢ ({M} : Set (Option τ → ℝ)) ∩ ({N} : Set (Option σ → ℝ)) ×ˢ L =
      {N} ×ˢ {M} := by
    rw [prod_inter_prod, inter_eq_right.2 (singleton_subset_iff.2 hNK),
      inter_eq_left.2 (singleton_subset_iff.2 hML)]
  have hcr : IsNbhdRetract (K ×ˢ ({M} : Set (Option τ → ℝ)) ∩ {N} ×ˢ L) :=
    hcap ▸ PlaneCurve.isNbhdRetract_prod hNr hMr
  have hKMc : IsCompact (K ×ˢ ({M} : Set (Option τ → ℝ))) := hKc.prod isCompact_singleton
  have hNLc : IsCompact (({N} : Set (Option σ → ℝ)) ×ˢ L) := isCompact_singleton.prod hLc
  have : TietzeExtension.{0, 0} ((Option σ → ℝ) × (Option τ → ℝ)) :=
    TietzeExtension.of_tvs ℝ
  have hWr : IsNbhdRetract W := IsNbhdRetract.union hKMc.isClosed hNLc.isClosed hKM hNL hcr
  have hWL : W ⊆ K ×ˢ L := union_subset (prod_mono le_rfl (singleton_subset_iff.2 hML))
    (prod_mono (singleton_subset_iff.2 hNK) le_rfl)
  have h₁ := eulerCharacteristic_collapse (hKc.prod hLc) (hKMc.union hNLc).isClosed hWL
    (PlaneCurve.isNbhdRetract_prod hK.isNbhdRetract hL.isNbhdRetract) hWr q hq hz hinj
  obtain ⟨-, h₂⟩ := PlaneCurve.eulerCharacteristic_union_add_inter hKMc hNLc hKM hNL hcr
  rw [← hW, hcap] at h₂
  have : Unique ({N} : Set (Option σ → ℝ)) := uniqueSingleton N
  have : Unique ({M} : Set (Option τ → ℝ)) := uniqueSingleton M
  have e₁ := eulerCharacteristic_eq_of_homeomorph
    ((Homeomorph.Set.prod K ({M} : Set (Option τ → ℝ))).trans (Homeomorph.prodUnique _ _))
  have e₂ := eulerCharacteristic_eq_of_homeomorph
    ((Homeomorph.Set.prod ({N} : Set (Option σ → ℝ)) L).trans (Homeomorph.uniqueProd _ _))
  have e₃ : eulerCharacteristic ↥(({N} : Set (Option σ → ℝ)) ×ˢ ({M} : Set (Option τ → ℝ))) =
      1 := by
    rw [eulerCharacteristic_eq_of_homeomorph
      ((Homeomorph.Set.prod ({N} : Set (Option σ → ℝ)) _).trans (Homeomorph.uniqueProd _ _))]
    have : ContractibleSpace ({M} : Set (Option τ → ℝ)) :=
      (Homeomorph.homeomorphOfUnique _ Unit).contractibleSpace
    unfold eulerCharacteristic
    rw [finsum_eq_single _ 0 fun n hn => by rw [bettiNumber_of_contractibleSpace hn]; simp,
      bettiNumber_zero_of_pathConnectedSpace]
    simp
  rw [e₁, e₂, e₃] at h₂
  rw [eulerCharacteristic_prod hK hKc hLc hL.isNbhdRetract] at h₁
  simp only [closedValue, eulerCharacteristic_eq_of_homeomorph hA',
    eulerCharacteristic_eq_of_homeomorph hB']
  linear_combination h₁ - h₂

/-- **The closed value of a product** is the product of the closed values. -/
theorem closedValue_coordProd {A : Set (σ → ℝ)} {B : Set (τ → ℝ)} (hA : IsAlgebraic A)
    (hB : IsAlgebraic B) : closedValue (coordProd A B) = closedValue A * closedValue B := by
  obtain ⟨e, N, -, -, he⟩ := exists_sphereModel σ
  obtain ⟨e', N', -, -, he'⟩ := exists_sphereModel τ
  obtain ⟨hK, hKc, ⟨a⟩⟩ := he A hA
  obtain ⟨hL, hLc, ⟨b⟩⟩ := he' B hB
  exact closedValue_coordProd_of_models hA hB hK hKc a hL hLc b

end SkeinStructure.Constructible
