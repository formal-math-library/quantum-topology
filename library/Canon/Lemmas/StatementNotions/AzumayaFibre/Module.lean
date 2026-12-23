/-
The simple module of the moduli algebra over a representation of the closed surface.
-/
import Canon.Lemmas.Hopf.FactorizableFirstLeg
import Canon.Lemmas.StatementNotions.AzumayaFibre.MomentMap
import Canon.Lemmas.StatementNotions.AzumayaFibre.Simple
import Canon.Lemmas.StatementNotions.SmallHopf.FrobeniusCentral
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# The simple module over a representation of the closed surface

Over a representation of the closed surface the moduli algebra becomes the algebra of all
endomorphisms of one space, on which the small quantum group acts by the moment map.  The moment
ideal becomes the left ideal that the augmentation ideal of the small quantum group generates.

## Main results

* `StatementNotions.AzumayaFibre.map_momentIdeal`: the image of the moment ideal.
* `StatementNotions.AzumayaFibre.exists_isFibreRep`: the space.
-/

open TensorProduct QuantumGroup ChainFactorization ClassicalCharacterVariety
open ShortProofs ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.AzumayaFibre

section Hopf

variable {k H V B : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [Ring B] [Algebra k B] {R : H ⊗[k] H}

/-- The counit of a contraction of the first leg of the monodromy is the value at `1`. -/
theorem counit_lid_rTensor (hR : Hopf.IsUniversalRMatrix k R) (f : Module.Dual k H) :
    Coalgebra.counit (R := k) (TensorProduct.lid k H
      (f.rTensor H (TensorProduct.comm k H H R * R))) = f 1 := by
  have h1 : ∀ x : H ⊗[k] H, Coalgebra.counit (R := k) (TensorProduct.lid k H (f.rTensor H x)) =
      f (Hopf.counitRight k H x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [mul_comm]
  have h2 : ∀ x : H ⊗[k] H, Hopf.counitRight k H (TensorProduct.comm k H H x) =
      Hopf.counitLeft k H x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  rw [h1, map_mul, h2, hR.counitLeft_eq_one, hR.counitRight_eq_one, mul_one]

/-- An entry of the matrix of a tensor is the value of its contraction. -/
theorem entriesOf_map_eq (ρ : H →ₐ[k] Module.End k V) (φ : H →ₐ[k] B) (x : H ⊗[k] H)
    (ξ : Module.Dual k (Module.End k V)) : entriesOf (Algebra.TensorProduct.map ρ φ x) ξ =
      φ (TensorProduct.lid k H ((ξ ∘ₗ ρ.toLinearMap).rTensor H x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a b => simp [entriesOf_tmul]

/-- The elements of a factorisable Hopf algebra are contractions of the monodromy with functionals
on a faithful representation, whose values at `1` are the counits. -/
theorem exists_functional_monodromy [Module.Finite k H] {ρ : H →ₐ[k] Module.End k V}
    (hρ : Function.Injective ρ) (hR : Hopf.IsFactorizable k R) (h : H) :
    ∃ ξ : Module.Dual k (Module.End k V), ξ 1 = Coalgebra.counit (R := k) h ∧
      TensorProduct.lid k H ((ξ ∘ₗ ρ.toLinearMap).rTensor H (TensorProduct.comm k H H R * R)) =
        h := by
  obtain ⟨f, rfl⟩ := hR.bijective_lid_rTensor.2 h
  obtain ⟨r, hr⟩ := ρ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hρ)
  refine ⟨f ∘ₗ r, ?_, by rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]⟩
  rw [counit_lid_rTensor hR.toIsUniversalRMatrix, LinearMap.comp_apply]
  exact congrArg f ((congrArg r (map_one ρ)).symm.trans (LinearMap.congr_fun hr 1))

end Hopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- **The moment ideal** goes to the left ideal that the augmentation ideal generates. -/
theorem map_momentIdeal {B : Type*} [Ring B] [Algebra ℂ B] {π : moduliAlgebra D g →ₐ[ℂ] B}
    {φ : SmallHopf G q →ₐ[ℂ] B} {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}
    (hF : Hopf.IsFactorizable ℂ R) (hφ : ∀ V : FreeLusztigRep G ℂ q,
      Algebra.TensorProduct.map (rep V) φ (TensorProduct.comm ℂ _ _ R * R) =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) π (momentMatrix D g V)) :
    (momentIdeal D g).map π = Ideal.span (φ '' {h | Coalgebra.counit (R := ℂ) h = 0}) := by
  have h1 : ∀ V (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)),
      π (entriesOf (momentMatrix D g V - 1) ξ) = φ (TensorProduct.lid ℂ _
        ((ξ ∘ₗ (rep V).toLinearMap).rTensor _ (TensorProduct.comm ℂ _ _ R * R))) -
          algebraMap ℂ B (ξ 1) := fun V ξ => by
    rw [← entriesOf_map_eq, hφ, map_sub, LinearMap.sub_apply, map_sub, entriesOf_map,
      Algebra.TensorProduct.one_def, entriesOf_tmul, map_smul, map_one π,
      Algebra.algebraMap_eq_smul_one]
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)
  · rintro _ ⟨V, ξ, rfl⟩
    refine Ideal.subset_span ⟨TensorProduct.lid ℂ _ ((ξ ∘ₗ (rep V).toLinearMap).rTensor _
      (TensorProduct.comm ℂ _ _ R * R)) - algebraMap ℂ _ (ξ 1), ?_, ?_⟩
    · have h2 : Coalgebra.counit (R := ℂ) _ = ξ (rep V 1) :=
        counit_lid_rTensor hF.toIsUniversalRMatrix (ξ ∘ₗ (rep V).toLinearMap)
      rw [map_one] at h2
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (h2.trans (Bialgebra.counit_algebraMap _).symm))
    · rw [map_sub, AlgHom.commutes]
      exact (h1 V ξ).symm
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨V, hV⟩ := exists_injective_rep hq.1
    obtain ⟨ξ, hξ, hξ'⟩ := exists_functional_monodromy hV hF h
    have h2 := h1 V ξ
    rw [hξ', hξ, hh, map_zero, sub_zero] at h2
    rw [← h2]
    exact Ideal.mem_map_of_mem π (Ideal.subset_span ⟨V, ξ, rfl⟩)

/-- **The simple module** over a representation of the closed surface. -/
theorem exists_isFibreRep (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr)
    (χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ)
    (hχ : ∀ f ∈ relationIdeal (ClassicalFunctions G) g, χ f = 0) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : Module.Finite ℂ W) (_ : Nontrivial W)
      (π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W) (φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W),
      IsFibreRep Fr χ π φ := by
  have hD' := hD.bicharacter_nsmul_left hq.1
  have hZ := range_le_center hD' hFr
  have hcomm (f) (x : moduliAlgebra D g) : Fr f * x = x * Fr f :=
    (Subalgebra.mem_center_iff.1 (hZ ⟨f, rfl⟩) x).symm
  let K : Ideal (moduliAlgebra D g) := Ideal.span (Fr '' {f | χ f = 0})
  have hK : K.IsTwoSided := ⟨fun {a} b ha => by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      rw [hcomm]
      exact K.mul_mem_left b (Ideal.subset_span ⟨f, hf, rfl⟩)
    | zero => rw [zero_mul]; exact zero_mem K
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact K.mul_mem_left c hx⟩
  let B := moduliAlgebra D g ⧸ K
  let r : moduliAlgebra D g →ₐ[ℂ] B := Ideal.Quotient.mkₐ ℂ K
  have hr : ∀ f, r (Fr f) = algebraMap ℂ B (χ f) := fun f => by
    rw [← sub_eq_zero, ← r.commutes, ← Fr.commutes, ← map_sub, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, by simp, rfl⟩)
  obtain ⟨s, hs⟩ := (moduleFinite_frobeniusRange hq.1 hD' hFr).fg_top
  have hfin : Module.Finite ℂ B := by
    classical
    refine ⟨⟨s.image r, Submodule.eq_top_iff'.2 fun b => ?_⟩⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ K b
    rw [Finset.coe_image]
    induction (hs ▸ Submodule.mem_top : a ∈ Submodule.span Fr.range (s : Set _)) using
      Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
    | zero => exact (map_zero r).symm ▸ zero_mem _
    | add a b _ _ ha hb => exact (map_add r a b).symm ▸ add_mem ha hb
    | smul c a _ ha =>
      obtain ⟨_, f, rfl⟩ := c
      have h1 : r (Fr f * a) = χ f • r a := by rw [map_mul, hr, Algebra.smul_def]
      exact h1.symm ▸ Submodule.smul_mem _ _ ha
  have hB : Nontrivial B := by
    refine Ideal.Quotient.nontrivial_iff.2 fun hK' => ?_
    let _ := Fr.toRingHom.toAlgebra' hcomm
    let Z := FramedRing (ClassicalFunctions G) g
    have hfg : (⊤ : Submodule Z (moduliAlgebra D g)).FG := by
      refine ⟨s, Submodule.eq_top_iff'.2 fun a => ?_⟩
      induction (hs ▸ Submodule.mem_top : a ∈ Submodule.span Fr.range (s : Set _)) using
        Submodule.span_induction with
      | mem a ha => exact Submodule.subset_span ha
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul c a _ ha =>
        obtain ⟨_, f, rfl⟩ := c
        exact Submodule.smul_mem _ f ha
    have hle : (⊤ : Submodule Z (moduliAlgebra D g)) ≤ RingHom.ker χ • ⊤ := fun a _ => by
      induction (hK' ▸ Submodule.mem_top : a ∈ K) using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, hf, rfl⟩ := hx
        exact mul_one (Fr f) ▸ Submodule.smul_mem_smul (r := f) (n := 1) hf trivial
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
      | smul c x _ hx =>
        refine Submodule.smul_induction_on (hx trivial) (fun f hf n _ => ?_) fun x y hx hy => ?_
        · rw [smul_comm]
          exact Submodule.smul_mem_smul hf trivial
        · rw [smul_add]
          exact add_mem hx hy
    obtain ⟨f, hf, hf'⟩ :=
      Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _ hfg hle
    have h0 : f = 0 := injective_of_isFrobeniusMap hFr
      ((mul_one (Fr f)).symm.trans ((hf' 1 trivial).trans (map_zero Fr).symm))
    rw [h0, zero_sub, neg_mem_iff] at hf
    exact one_ne_zero ((map_one χ).symm.trans hf)
  obtain ⟨R, hR, hF⟩ := hD.exists_isFactorizable
  obtain ⟨φ, hφ, hφ'⟩ := exists_smallMomentMap r hD hFr
    (fun j hj => by rw [hr, hχ j hj, map_zero]) hF hR
  have hsimple : IsSimpleRing B := isSimpleRing hD hFr (Ideal.Quotient.mkₐ_surjective ℂ K) hr hφ'
  obtain ⟨n, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed ℂ B
  let e' : B ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := e.trans Matrix.toLinAlgEquiv'
  refine ⟨Fin n → ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    e'.toAlgHom.comp r, e'.toAlgHom.comp φ,
    ⟨e'.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ K), fun f => ?_, fun a ha => ?_,
      IsMomentMap.map hφ' e'.toAlgHom, map_momentIdeal hF fun V => ?_⟩⟩
  · exact (congrArg e' (hr f)).trans (e'.commutes _)
  · exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff e' e'.injective).1 ha)
  · rw [← map_map_eq, hφ, map_map_eq]

end StatementNotions.AzumayaFibre

end
