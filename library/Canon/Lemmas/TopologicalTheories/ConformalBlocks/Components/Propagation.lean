/-
Propagation of vacua on compact Riemann surfaces which need not be connected.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Restrict
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties

/-!
# Propagation of vacua, componentwise

On a compact Riemann surface a point of weight zero may be forgotten as soon as its component has
another marked point: the coinvariants are the tensor product of those of this component, on
which propagation is known, and of those of the other components.

## Main results

* `FarTopology.ConformalBlocks.exists_mapQ_insertNone_bijective`: on coinvariants.
* `FarTopology.ConformalBlocks.exists_dualAnnihilator_equiv_forgetNone`: on vacua.
-/

open Set Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

open CFT CFT.Propagation LieAlgebra QuantumGroup

section Duality

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {p : Submodule ℂ M} {q : Submodule ℂ N} (f : M →ₗ[ℂ] N)

/-- A vector killed by the annihilator of a subspace lies in it. -/
theorem mem_of_forall_mem_dualAnnihilator {W : Type*} [AddCommGroup W] [Module ℂ W]
    (q : Submodule ℂ W) (t : W) (ht : ∀ φ ∈ q.dualAnnihilator, φ t = 0) : t ∈ q := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := q)]
  exact (Submodule.mem_dualCoannihilator _).2 ht

/-- If composition with `f` identifies the annihilators, `f` identifies the quotients. -/
theorem exists_mapQ_bijective_of_equiv (e : q.dualAnnihilator ≃ₗ[ℂ] p.dualAnnihilator)
    (he : ∀ ψ t, (e ψ).1 t = ψ.1 (f t)) : ∃ h : p ≤ q.comap f, Bijective (p.mapQ q f h) := by
  have hle : p ≤ q.comap f := fun t ht => mem_of_forall_mem_dualAnnihilator q (f t) fun ψ hψ => by
    rw [← he ⟨ψ, hψ⟩ t]
    exact (Submodule.mem_dualAnnihilator _).1 (e ⟨ψ, hψ⟩).2 t ht
  refine ⟨hle, (injective_iff_map_eq_zero _).2 fun t ht => ?_, fun s => ?_⟩
  · induction t using Submodule.Quotient.induction_on with
    | _ t =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at ht
      refine (Submodule.Quotient.mk_eq_zero p).2
          (mem_of_forall_mem_dualAnnihilator p t fun φ hφ => ?_)
      rw [show φ = (e (e.symm ⟨φ, hφ⟩)).1 by rw [e.apply_symm_apply], he]
      exact (Submodule.mem_dualAnnihilator _).1 (e.symm ⟨φ, hφ⟩).2 _ ht
  · induction s using Submodule.Quotient.induction_on with
    | _ s =>
      suffices h : q ⊔ LinearMap.range f = ⊤ by
        obtain ⟨a, ha, _, ⟨t, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.ge (Submodule.mem_top : s ∈ ⊤))
        refine ⟨Submodule.Quotient.mk t, ?_⟩
        rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
        simpa using q.neg_mem ha
      refine top_unique fun x _ => mem_of_forall_mem_dualAnnihilator _ x fun ψ hψ => ?_
      have hψq : ψ ∈ q.dualAnnihilator :=
        Submodule.dualAnnihilator_anti (le_sup_left (b := LinearMap.range f)) hψ
      have h0 : e ⟨ψ, hψq⟩ = 0 := Subtype.ext (LinearMap.ext fun t => by
        rw [he]
        exact (Submodule.mem_dualAnnihilator _).1 hψ _
          (Submodule.mem_sup_right ⟨t, rfl⟩))
      have h1 : ψ = 0 := congrArg Subtype.val (e.map_eq_zero_iff.1 h0)
      rw [h1, LinearMap.zero_apply]

/-- If `f` identifies the quotients, composition with it identifies the annihilators. -/
theorem exists_equiv_of_mapQ_bijective (h : p ≤ q.comap f) (hb : Bijective (p.mapQ q f h)) :
    ∃ e : q.dualAnnihilator ≃ₗ[ℂ] p.dualAnnihilator, ∀ ψ t, (e ψ).1 t = ψ.1 (f t) :=
  ⟨((Submodule.dualQuotEquivDualAnnihilator q).symm.trans
    (LinearEquiv.ofBijective _ hb).dualMap).trans (Submodule.dualQuotEquivDualAnnihilator p),
    fun _ _ => rfl⟩

/-- A map which on two decompositions of quotients is a bijection of the left factors, the right
factors kept, identifies the quotients. -/
theorem exists_mapQ_bijective_of_split {A A' B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B] [Module ℂ B]
    (S₀ : (M ⧸ p) ≃ₗ[ℂ] A ⊗[ℂ] B) (S : (N ⧸ q) ≃ₗ[ℂ] A' ⊗[ℂ] B) (m : A →ₗ[ℂ] A')
    (hm : Bijective m)
    (key : S.toLinearMap ∘ₗ q.mkQ ∘ₗ f = TensorProduct.map m LinearMap.id ∘ₗ S₀.toLinearMap ∘ₗ
        p.mkQ) :
    ∃ h : p ≤ q.comap f, Bijective (p.mapQ q f h) := by
  have hkey : ∀ t, S (q.mkQ (f t)) = TensorProduct.map m LinearMap.id (S₀ (p.mkQ t)) :=
    fun t => LinearMap.congr_fun key t
  have hle : p ≤ q.comap f := fun t ht => by
    rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    apply S.injective
    rw [hkey, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero p).2 ht, map_zero, map_zero,
      map_zero]
  refine ⟨hle, ?_⟩
  have hmap : Bijective (TensorProduct.map m (LinearMap.id (R := ℂ) (M := B))) :=
    (TensorProduct.congr (LinearEquiv.ofBijective m hm) (LinearEquiv.refl ℂ B)).bijective
  have heq : (p.mapQ q f hle : M ⧸ p → N ⧸ q) =
      S.symm ∘ TensorProduct.map m LinearMap.id ∘ S₀ := funext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | _ t => exact (S.eq_symm_apply).2 (hkey t)
  rw [heq]
  exact S.symm.bijective.comp (hmap.comp S₀.bijective)

end Duality

/-- Labels with a new one, split by a property of the old ones. -/
def optionSumCompl {ι : Type*} (p : ι → Prop) [DecidablePred p] :
    Option {i // p i} ⊕ {i // ¬p i} ≃ Option ι where
  toFun
    | .inl none => none
    | .inl (some k) => some k.1
    | .inr k => some k.1
  invFun
    | none => .inl none
    | some i => if h : p i then .inl (some ⟨i, h⟩) else .inr ⟨i, h⟩
  left_inv := by
    rintro ((_ | ⟨i, h⟩) | ⟨i, h⟩)
    all_goals simp [*]
  right_inv := by
    rintro (_ | i)
    · rfl
    · by_cases h : p i <;> simp [h]

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] [CompactSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Propagation of vacua on coinvariants.**  Inserting the highest vector of weight zero at a
point whose component has another marked point identifies the coinvariants. -/
theorem exists_mapQ_insertNone_bijective (P : InsertionData X (Option ι))
    (lab : Option ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (h0 : (lab none).1 = 0) (hsome : ∃ i, P.point (some i) ∈ connectedComponent (P.point none)) :
    ∃ h : conformalRelations P.forgetNone (fun i => slRep hN (lab (some i))) ≤
        (conformalRelations P fun j => slRep hN (lab j)).comap
          (insertNone (H := fun j => slModule hN (lab j)) (slHighestVector hN (lab none))),
      Bijective (Submodule.mapQ _ _ _ h) := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  let U : TopologicalSpace.Opens X :=
    ⟨connectedComponent (P.point none), isOpen_connectedComponent⟩
  let V : TopologicalSpace.Opens X :=
    ⟨(connectedComponent (P.point none))ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hUV : IsCompl (U : Set X) V := isCompl_compl
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let p : ι → Prop := fun i => P.point (some i) ∈ U
  have : Nonempty {i // p i} := hsome.elim fun i hi => ⟨⟨i, hi⟩⟩
  let e₀ : {i // p i} ⊕ {i // ¬p i} ≃ ι := Equiv.sumCompl p
  let e₁ : Option {i // p i} ⊕ {i // ¬p i} ≃ Option ι := optionSumCompl p
  have hU₀ : ∀ k, P.forgetNone.point (e₀ (.inl k)) ∈ U := fun k => k.2
  have hV₀ : ∀ k, P.forgetNone.point (e₀ (.inr k)) ∈ V := fun k => k.2
  have hU₁ : ∀ k, P.point (e₁ (.inl k)) ∈ U := fun k =>
    match k with
    | none => mem_connectedComponent
    | some k => k.2
  have hV₁ : ∀ k, P.point (e₁ (.inr k)) ∈ V := fun k => k.2
  obtain ⟨e, he⟩ := exists_slVacua_equiv_forgetNone hN (leftPart U P e₁ hU₁)
    (fun j => lab (e₁ (.inl j))) h0
  have hb := exists_mapQ_bijective_of_equiv
    (p := conformalRelations (leftPart U P e₁ hU₁).forgetNone fun i =>
      slRep hN (lab (e₁ (.inl (some i)))))
    (q := conformalRelations (leftPart U P e₁ hU₁) fun j => slRep hN (lab (e₁ (.inl j))))
    (insertNone (H := fun j => slModule hN (lab (e₁ (.inl j))))
      (slHighestVector hN (lab (e₁ (.inl none))))) e he
  rw [conformalRelations_eq_tupleRelations, conformalRelations_eq_tupleRelations] at hb
  obtain ⟨hle, hbij⟩ := hb
  refine exists_mapQ_bijective_of_split _
    (coinvariantsSplitEquiv U P.forgetNone V hUV e₀ hU₀ hV₀ fun i => slRep hN (lab (some i)))
    (coinvariantsSplitEquiv U P V hUV e₁ hU₁ hV₁ fun j => slRep hN (lab j))
    (Submodule.mapQ _ _ _ hle) hbij (PiTensorProduct.ext <| MultilinearMap.ext fun v => ?_)
  let v' : ∀ j, slModule hN (lab j) :=
    withNone (H := fun j => slModule hN (lab j)) (slHighestVector hN (lab none)) v
  have mid : insertNone (H := fun j => slModule hN (lab (e₁ (.inl j))))
      (slHighestVector hN (lab (e₁ (.inl none))))
      (PiTensorProduct.tprod ℂ fun k => v (e₀ (.inl k))) =
        PiTensorProduct.tprod ℂ fun k => v' (e₁ (.inl k)) :=
    (insertNone_tprod _ _).trans (congrArg (PiTensorProduct.tprod ℂ)
      (funext fun k => by cases k <;> rfl))
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.mkQ_apply, insertNone_tprod]
  refine (coinvariantsSplitEquiv_mk U P V hUV e₁ hU₁ hV₁ _ v').trans ?_
  rw [coinvariantsSplitEquiv_mk, ← mid]
  rfl

/-- **Propagation of vacua on a compact Riemann surface.**  A point of weight zero in a component
with another marked point may be forgotten: inserting its highest vector identifies the forms
killed by the functions regular off all the points with those at the other points. -/
theorem exists_dualAnnihilator_equiv_forgetNone (P : InsertionData X (Option ι))
    (lab : Option ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (h0 : (lab none).1 = 0) (hsome : ∃ i, P.point (some i) ∈ connectedComponent (P.point none)) :
    ∃ e : (conformalRelations P fun j => slRep hN (lab j)).dualAnnihilator ≃ₗ[ℂ]
        (conformalRelations P.forgetNone fun i => slRep hN (lab (some i))).dualAnnihilator,
      ∀ ψ t, (e ψ).1 t = ψ.1 (insertNone (H := fun j => slModule hN (lab j))
        (slHighestVector hN (lab none)) t) := by
  obtain ⟨h, hb⟩ := exists_mapQ_insertNone_bijective hN P lab h0 hsome
  exact exists_equiv_of_mapQ_bijective _ h hb

end FarTopology.ConformalBlocks

end
