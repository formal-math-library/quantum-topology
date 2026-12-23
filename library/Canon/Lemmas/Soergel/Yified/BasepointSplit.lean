import Canon.Lemmas.Soergel.Yified.BasepointCochains
import Canon.Lemmas.Soergel.Yified.Operator
import Canon.Lemmas.Soergel.Yified.TautologicalHomology
import Canon.Soergel.ReducedHomology

/-!
# The homology at a base point as two copies of the reduced one

For a twisted action the homology at a base point of all the variables is, compatibly with the
tridegrees and with the operators induced by the corrected homotopies, the sum of two copies of
that of the variables other than the base point; the exterior generator of the base point maps
the first copy identically onto the second.

## Main definitions

* `Soergel.BimoduleComplex.basepointTheta`: the exterior generator of the base point on the
  homology at the base point of all the variables.

## Main results

* `Soergel.TwistedAction.exists_basepointHomologyEquiv_prod`.
-/

noncomputable section

namespace Soergel

section Splitting

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (e : V ≃ₗ[R] W × W)

theorem map_linearEquiv_prod_mk_mem {N : Submodule R V} {N₁ N₂ : Submodule R W}
    (h : N.map e.toLinearMap = N₁.prod N₂) (v : V) :
    v ∈ N ↔ (e v).1 ∈ N₁ ∧ (e v).2 ∈ N₂ := by
  rw [← Submodule.mem_prod, ← h]
  exact ((Submodule.mem_map_equiv (p := N)).trans (by rw [e.symm_apply_apply])).symm

/-- A subspace that maps onto a product is that product. -/
def restrictProdEquiv {p : Submodule R V} {p' : Submodule R W}
    (hp : p.map e.toLinearMap = p'.prod p') : ↥p ≃ₗ[R] ↥p' × ↥p' where
  toFun v := (⟨(e v.1).1, ((map_linearEquiv_prod_mk_mem e hp v.1).mp v.2).1⟩,
    ⟨(e v.1).2, ((map_linearEquiv_prod_mk_mem e hp v.1).mp v.2).2⟩)
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp
  invFun w := ⟨e.symm (w.1.1, w.2.1), (map_linearEquiv_prod_mk_mem e hp _).mpr (by simp)⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := by ext <;> simp

theorem map_restrictProdEquiv_submoduleOf {p N : Submodule R V} {p' N₁ N₂ : Submodule R W}
    (hp : p.map e.toLinearMap = p'.prod p') (hN : N.map e.toLinearMap = N₁.prod N₂) :
    (N.submoduleOf p).map (restrictProdEquiv e hp).toLinearMap =
      (N₁.submoduleOf p').prod (N₂.submoduleOf p') := by
  ext w
  rw [← (restrictProdEquiv e hp).apply_symm_apply w]
  refine (Submodule.mem_map_equiv (p := _)).trans ?_
  rw [LinearEquiv.symm_apply_apply]
  exact map_linearEquiv_prod_mk_mem e hN _

/-- The quotient by a subspace that maps onto a product is the product of the quotients. -/
def quotientProdEquiv {q : Submodule R V} {q' : Submodule R W}
    (hq : q.map e.toLinearMap = q'.prod q') : (V ⧸ q) ≃ₗ[R] (W ⧸ q') × (W ⧸ q') :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ q ((q'.mkQ.prodMap q'.mkQ) ∘ₗ e.toLinearMap) fun v hv => by
      have h := (map_linearEquiv_prod_mk_mem e hq v).mp hv
      exact LinearMap.mem_ker.mpr (Prod.ext ((Submodule.Quotient.mk_eq_zero q').mpr h.1)
        ((Submodule.Quotient.mk_eq_zero q').mpr h.2)))
    ((Submodule.liftQ q' (q.mkQ ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inl R W W) fun w hw =>
        LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero q).mpr
          ((map_linearEquiv_prod_mk_mem e hq _).mpr (by simp [hw])))).coprod
      (Submodule.liftQ q' (q.mkQ ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inr R W W) fun w hw =>
        LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero q).mpr
          ((map_linearEquiv_prod_mk_mem e hq _).mpr (by simp [hw])))))
    (by
      refine LinearMap.prod_ext (Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_))
        (Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)) <;> simp)
    (by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        LinearEquiv.coe_coe, LinearMap.prodMap_apply, LinearMap.coprod_apply,
        LinearMap.id_apply, LinearMap.inl_apply, LinearMap.inr_apply]
      rw [← Submodule.Quotient.mk_add, ← map_add]
      simp)

theorem quotientProdEquiv_mk {q : Submodule R V} {q' : Submodule R W}
    (hq : q.map e.toLinearMap = q'.prod q') (v : V) :
    quotientProdEquiv e hq (Submodule.Quotient.mk v) =
      (Submodule.Quotient.mk (e v).1, Submodule.Quotient.mk (e v).2) :=
  rfl

theorem map_quotientProdEquiv_map_mkQ {q N : Submodule R V} {q' N₁ N₂ : Submodule R W}
    (hq : q.map e.toLinearMap = q'.prod q') (hN : N.map e.toLinearMap = N₁.prod N₂) :
    (N.map q.mkQ).map (quotientProdEquiv e hq).toLinearMap =
      (N₁.map q'.mkQ).prod (N₂.map q'.mkQ) := by
  ext ⟨z₁, z₂⟩
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hz⟩
    rw [← hz]
    have h := (map_linearEquiv_prod_mk_mem e hN v).mp hv
    exact ⟨⟨_, h.1, rfl⟩, ⟨_, h.2, rfl⟩⟩
  · rintro ⟨⟨w₁, h₁, rfl⟩, ⟨w₂, h₂, rfl⟩⟩
    refine ⟨q.mkQ (e.symm (w₁, w₂)),
      ⟨_, (map_linearEquiv_prod_mk_mem e hN _).mpr (by simpa using ⟨h₁, h₂⟩), rfl⟩, ?_⟩
    simp [quotientProdEquiv_mk]

theorem map_ker_eq_prod {D : Module.End R V} {D₁ D₂ : Module.End R W}
    (h : ∀ v, e (D v) = (D₁ (e v).1, D₂ (e v).2)) :
    (LinearMap.ker D).map e.toLinearMap = (LinearMap.ker D₁).prod (LinearMap.ker D₂) := by
  ext w
  rw [← e.apply_symm_apply w]
  refine (Submodule.mem_map_equiv (p := _)).trans ?_
  rw [e.symm_apply_apply]
  rw [Submodule.mem_prod, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker,
    ← e.map_eq_zero_iff, h, Prod.mk_eq_zero]

theorem map_range_eq_prod {D : Module.End R V} {D₁ D₂ : Module.End R W}
    (h : ∀ v, e (D v) = (D₁ (e v).1, D₂ (e v).2)) :
    (LinearMap.range D).map e.toLinearMap = (LinearMap.range D₁).prod (LinearMap.range D₂) := by
  ext ⟨w₁, w₂⟩
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, hw⟩
    rw [← hw]
    exact ⟨⟨_, (congrArg Prod.fst (h v)).symm⟩, ⟨_, (congrArg Prod.snd (h v)).symm⟩⟩
  · rintro ⟨⟨v₁, rfl⟩, ⟨v₂, rfl⟩⟩
    exact ⟨D (e.symm (v₁, v₂)), ⟨_, rfl⟩, by simp [h]⟩

end Splitting

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} (r : Fin n)

theorem map_basepointSplit_ker (hθ : ∑ i, M.theta i = 0) :
    (LinearMap.ker (M.koszulOn Finset.univ)).map (M.basepointSplit r).toLinearMap =
      (LinearMap.ker (M.koszulOn (Finset.univ.erase r))).prod
        (LinearMap.ker (M.koszulOn (Finset.univ.erase r))) := by
  rw [map_ker_eq_prod (D₂ := -M.koszulOn (Finset.univ.erase r)) _
    (M.basepointSplit_koszulOn r hθ)]
  refine congrArg _ ?_
  ext w
  simp

theorem map_basepointSplit_range (hθ : ∑ i, M.theta i = 0) :
    (LinearMap.range (M.koszulOn Finset.univ)).map (M.basepointSplit r).toLinearMap =
      (LinearMap.range (M.koszulOn (Finset.univ.erase r))).prod
        (LinearMap.range (M.koszulOn (Finset.univ.erase r))) := by
  rw [map_range_eq_prod (D₂ := -M.koszulOn (Finset.univ.erase r)) _
    (M.basepointSplit_koszulOn r hθ)]
  refine congrArg _ ?_
  ext w
  exact ⟨fun ⟨v, hv⟩ => ⟨-v, by rw [← hv]; simp⟩, fun ⟨v, hv⟩ => ⟨-v, by rw [← hv]; simp⟩⟩

/-- Hochschild cohomology of all the variables as two copies of that of the others. -/
def hochschildSplit (hθ : ∑ i, M.theta i = 0) : M.HochschildTotal Finset.univ ≃ₗ[k]
    M.HochschildTotal (Finset.univ.erase r) × M.HochschildTotal (Finset.univ.erase r) :=
  quotientProdEquiv (restrictProdEquiv _ (map_basepointSplit_ker r hθ))
    (map_restrictProdEquiv_submoduleOf _ (map_basepointSplit_ker r hθ)
      (map_basepointSplit_range r hθ))

theorem hochschildSplit_hochschildEnd (hθ : ∑ i, M.theta i = 0) (f : M.biCentralizer)
    (z : M.HochschildTotal Finset.univ) :
    hochschildSplit r hθ (M.hochschildEnd Finset.univ f z) =
      (M.hochschildEnd (Finset.univ.erase r) f (hochschildSplit r hθ z).1,
        M.hochschildEnd (Finset.univ.erase r) f (hochschildSplit r hθ z).2) := by
  induction z using Submodule.Quotient.induction_on with
  | _ v =>
    exact Prod.ext
      (congrArg Submodule.Quotient.mk (Subtype.ext
        (congrArg Prod.fst (M.basepointSplit_componentwise r f.1 v.1))))
      (congrArg Submodule.Quotient.mk (Subtype.ext
        (congrArg Prod.snd (M.basepointSplit_componentwise r f.1 v.1))))

theorem map_hochschildSplit_hochschildPiece (hθ : ∑ i, M.theta i = 0) (a j b : ℤ) :
    (M.hochschildPiece Finset.univ a j b).map (hochschildSplit r hθ).toLinearMap =
      (M.hochschildPiece (Finset.univ.erase r) a j b).prod
        (M.hochschildPiece (Finset.univ.erase r) (a + 2) (j - 1) b) :=
  map_quotientProdEquiv_map_mkQ _ _ (map_restrictProdEquiv_submoduleOf _
    (map_basepointSplit_ker r hθ) (M.map_basepointSplit_koszulPiece r a j b))

theorem hochschildSplit_hochschildWedge (hθ : ∑ i, M.theta i = 0)
    (z : M.HochschildTotal Finset.univ) :
    hochschildSplit r hθ (M.hochschildWedge Finset.univ r z) = (0, (hochschildSplit r hθ z).1) := by
  induction z using Submodule.Quotient.induction_on with
  | _ v =>
    refine Prod.ext ((congrArg Submodule.Quotient.mk (Subtype.ext
      (M.restrictErase_exteriorMul_self r v.1))).trans (Submodule.Quotient.mk_zero _))
      (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
    show M.contractBase r (M.exteriorMul Finset.univ r v.1) +
      M.contractOthers r (M.restrictErase r (M.exteriorMul Finset.univ r v.1)) = _
    rw [M.restrictErase_exteriorMul_self, map_zero, add_zero, M.contractBase_exteriorMul_self]
    rfl

open TwistedAction in
/-- The exterior generator of the base point on Hochschild cohomology modulo the variable of the
base point. -/
def basepointWedge : Module.End k (M.HochschildTotal Finset.univ ⧸
    LinearMap.range (hochschildX M Finset.univ r)) :=
  centralizerQuotientEnd (hochschildX M Finset.univ r) ⟨M.hochschildWedge Finset.univ r,
    (Subalgebra.mem_centralizer_iff k).mpr fun g hg => by
      rw [Set.mem_singleton_iff.mp hg]
      exact (M.commute_hochschildEnd_hochschildWedge Finset.univ _ r).eq⟩

open TwistedAction in
theorem commute_basepointD_basepointWedge :
    Commute (basepointD M Finset.univ r) (basepointWedge (M := M) r) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (M.commute_hochschildEnd_hochschildWedge Finset.univ
      ⟨M.d, d_mem_biCentralizer M⟩ r).eq v))

/-- The exterior generator of the base point on the homology at the base point of all the
variables. -/
def basepointTheta : Module.End k (M.BasepointHomology Finset.univ r) :=
  OperatorHomology.act _ (commute_basepointD_basepointWedge r)

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  (T : TwistedAction M σ) {r : Fin n}

/-- The homology at the base point of all the variables is two copies of that of the others. -/
theorem exists_basepointHomologyEquiv_prod (hσ : ∀ i, σ.SameCycle r i) :
    ∃ e : M.BasepointHomology Finset.univ r ≃ₗ[k]
        M.BasepointHomology (Finset.univ.erase r) r × M.BasepointHomology (Finset.univ.erase r) r,
      (∀ a j b : ℤ, (M.basepointPiece Finset.univ r a j b).map e.toLinearMap =
        (M.basepointPiece (Finset.univ.erase r) r a j b).prod
          (M.basepointPiece (Finset.univ.erase r) r (a + 2) (j - 1) b)) ∧
      (∀ (l : ℕ) (hl : 2 ≤ l) z,
        e (T.basepointClass r (Finset.erase_subset _ _) hσ l hl z) =
          (T.basepointClass r (Finset.Subset.refl _) hσ l hl (e z).1,
            T.basepointClass r (Finset.Subset.refl _) hσ l hl (e z).2)) ∧
      ∀ z, e (basepointTheta r z) = (0, (e z).1) := by
  have hθ := M.sum_theta_eq_zero T.lact_eq_ract
  let h := hochschildSplit r hθ
  have hX : ∀ v, h (hochschildX M Finset.univ r v) =
      (hochschildX M (Finset.univ.erase r) r (h v).1, hochschildX M (Finset.univ.erase r) r (h v).2) :=
    hochschildSplit_hochschildEnd r hθ _
  let q := quotientProdEquiv h (map_range_eq_prod h hX)
  have hD : ∀ v, q (basepointD M Finset.univ r v) =
      (basepointD M (Finset.univ.erase r) r (q v).1,
        basepointD M (Finset.univ.erase r) r (q v).2) := fun v => by
    induction v using Submodule.Quotient.induction_on with
    | _ v =>
      exact Prod.ext (congrArg Submodule.Quotient.mk (congrArg Prod.fst
          (hochschildSplit_hochschildEnd r hθ ⟨M.d, d_mem_biCentralizer M⟩ v)))
        (congrArg Submodule.Quotient.mk (congrArg Prod.snd
          (hochschildSplit_hochschildEnd r hθ ⟨M.d, d_mem_biCentralizer M⟩ v)))
  refine ⟨quotientProdEquiv (restrictProdEquiv q (map_ker_eq_prod q hD))
    (map_restrictProdEquiv_submoduleOf q (map_ker_eq_prod q hD) (map_range_eq_prod q hD)),
    fun a j b => ?_, fun l hl z => ?_, fun z => ?_⟩
  · exact map_quotientProdEquiv_map_mkQ _ _ (map_restrictProdEquiv_submoduleOf q
      (map_ker_eq_prod q hD) (map_quotientProdEquiv_map_mkQ h _
        (map_hochschildSplit_hochschildPiece r hθ a j b)))
  · induction z using Submodule.Quotient.induction_on with
    | _ v =>
      obtain ⟨v, hv⟩ := v
      induction v using Submodule.Quotient.induction_on with
      | _ w =>
        have hc : h (T.hochschildClass Finset.univ r l w) =
            (T.hochschildClass (Finset.univ.erase r) r l (h w).1,
              T.hochschildClass (Finset.univ.erase r) r l (h w).2) := by
          rw [T.hochschildClass_eq_hochschildEnd, T.hochschildClass_eq_hochschildEnd]
          exact hochschildSplit_hochschildEnd r hθ _ w
        exact Prod.ext
          (congrArg Submodule.Quotient.mk (Subtype.ext
            (congrArg Submodule.Quotient.mk (congrArg Prod.fst hc))))
          (congrArg Submodule.Quotient.mk (Subtype.ext
            (congrArg Submodule.Quotient.mk (congrArg Prod.snd hc))))
  · induction z using Submodule.Quotient.induction_on with
    | _ v =>
      obtain ⟨v, hv⟩ := v
      induction v using Submodule.Quotient.induction_on with
      | _ w =>
        have hc := hochschildSplit_hochschildWedge r hθ w
        exact Prod.ext
          ((congrArg Submodule.Quotient.mk (Subtype.ext
            ((congrArg Submodule.Quotient.mk (congrArg Prod.fst hc)).trans
              (Submodule.Quotient.mk_zero _)))).trans (Submodule.Quotient.mk_zero _))
          (congrArg Submodule.Quotient.mk (Subtype.ext
            (congrArg Submodule.Quotient.mk (congrArg Prod.snd hc))))

end TwistedAction

end Soergel
