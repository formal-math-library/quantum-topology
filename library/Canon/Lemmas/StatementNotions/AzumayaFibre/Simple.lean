/-
The fibres of the moduli algebra over representations of the closed surface are simple.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair
import Canon.Lemmas.StatementNotions.AzumayaFibre.Factorizable
import Canon.Lemmas.StatementNotions.AzumayaFibre.Translation
import Canon.Lemmas.StatementNotions.TwistedTrace.Quotient
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# The fibres of the moduli algebra are simple

Let two algebras carry the moduli algebra over the same point of `G ^ (2 g)`.  Over this point two
copies of a loop differ by an element of the small quantum group.  So, if the small quantum group
acts on one of the algebras by a moment map, the right translations of its loops give a linear map
to the other one that respects the entries of the loops, one loop after the other.  With a quotient
as the first algebra this shows that the fibre is simple.

## Main results

* `StatementNotions.AzumayaFibre.exists_linearMap_apply`: the linear map.
* `StatementNotions.AzumayaFibre.isSimpleRing`: the fibre is simple.
-/

open TensorProduct QuantumGroup ChainFactorization ClassicalCharacterVariety
open ShortProofs ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.AzumayaFibre

section Tensors

variable {k H K E B B' : Type*} [CommRing k] [Ring H] [Algebra k H] [Ring K] [Algebra k K] [Ring E]
  [Algebra k E] [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

/-- An entry of a matrix times a constant one. -/
theorem entriesOf_mul_tmul (Y : E ⊗[k] B) (f : E) (c : B) (ξ : Module.Dual k E) :
    entriesOf (Y * f ⊗ₜ[k] c) ξ = entriesOf (Y * f ⊗ₜ[k] 1) ξ * c := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]
  | tmul e b => simp [entriesOf_tmul]

/-- The second factor of a tensor can be mapped in two steps. -/
theorem map_map_eq (ρ : H →ₐ[k] E) (φ : K →ₐ[k] B) (r : B →ₐ[k] B') (x : H ⊗[k] K) :
    Algebra.TensorProduct.map (AlgHom.id k E) r (Algebra.TensorProduct.map ρ φ x) =
      Algebra.TensorProduct.map ρ (r.comp φ) x :=
  (AlgHom.congr_fun (Algebra.TensorProduct.map_comp (AlgHom.id k E) ρ r φ) x).symm

end Tensors

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

omit hq in
/-- A moment map can be followed by an algebra map. -/
theorem IsMomentMap.map {B C : Type*} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C]
    {π : moduliAlgebra D g →ₐ[ℂ] B} {φ : SmallHopf G q →ₐ[ℂ] B} (hφ : IsMomentMap π φ)
    (r : B →ₐ[ℂ] C) : IsMomentMap (r.comp π) (r.comp φ) := fun l V h => by
  have h1 := (hφ l V h).map (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) r)
  rwa [map_map_eq, map_map_eq] at h1

/-- **Algebras over the same point**: from one with a moment map there is a linear map to any other
one that respects the moduli algebra. -/
theorem exists_linearMap_apply (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr)
    {C C' : Type*} [Ring C] [Algebra ℂ C] [Ring C'] [Algebra ℂ C'] [Nontrivial C']
    {π : moduliAlgebra D g →ₐ[ℂ] C} {π' : moduliAlgebra D g →ₐ[ℂ] C'}
    {χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ} (hπ : ∀ f, π (Fr f) = algebraMap ℂ C (χ f))
    (hπ' : ∀ f, π' (Fr f) = algebraMap ℂ C' (χ f)) {φ : SmallHopf G q →ₐ[ℂ] C'}
    (hφ : IsMomentMap π' φ) : ∃ s : C' →ₗ[ℂ] C, ∀ a, s (π' a) = π a := by
  have hD' := hD.bicharacter_nsmul_left hq.1
  obtain ⟨R, hR, hF⟩ := hD.exists_isFactorizable
  suffices h : ∀ n ≤ 2 * g, ∃ s : C' →ₗ[ℂ] C, ∀ a ∈ firstLoops D g n, s (π' a) = π a by
    obtain ⟨s, hs⟩ := h _ le_rfl
    exact ⟨s, fun a => hs a (firstLoops_eq_top (D := D) (g := g) ▸ Submodule.mem_top)⟩
  intro n hn
  induction n with
  | zero =>
    obtain ⟨r, hr⟩ := (Algebra.linearMap ℂ C').exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap ℂ C').injective)
    refine ⟨Algebra.linearMap ℂ C ∘ₗ r, fun a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ha
    rw [AlgHom.commutes, AlgHom.commutes]
    exact congrArg (algebraMap ℂ C) (LinearMap.congr_fun hr c)
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih (by omega)
    let p : Fin (2 * g) := ⟨n, hn⟩
    have hX := isPointLinear_loopMatrix hq.1 hD' hFr p
    let i₁ : C' →ₐ[ℂ] C' ⊗[ℂ] C := Algebra.TensorProduct.includeLeft
    let i₂ : C →ₐ[ℂ] C' ⊗[ℂ] C := Algebra.TensorProduct.includeRight
    have he : (i₁.comp π').comp Fr = (i₂.comp π).comp Fr := AlgHom.ext fun f => by
      change i₁ (π' (Fr f)) = i₂ (π (Fr f))
      rw [hπ, hπ', AlgHom.commutes, AlgHom.commutes]
    have h₁ := hX.map (i₁.comp π')
    rw [he] at h₁
    -- the quotient of the copies of the loop in the two algebras
    obtain ⟨m, hm⟩ := h₁.exists_quotient (hX.map (i₂.comp π)) fun V => IsUnit.map _
      ⟨⟨loopMatrix D g (orderedLoop p) V, loopMatrix D g (orderedLoop p).inv V,
        loopMatrix_mul_loopMatrix_inv _ V, loopMatrix_inv_mul_loopMatrix _ V⟩, rfl⟩
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset m
    choose T hT using hφ.exists_translation hR hF p
    let Θ : C' →ₗ[ℂ] C' ⊗[ℂ] C := ∑ i ∈ S, LinearMap.mulRight ℂ i.2 ∘ₗ i₁.toLinearMap ∘ₗ T i.1
    have hΘ : ∀ x ∈ firstLoops D g n, ∀ W ξ, Θ (π' (x * entriesOf
        (loopMatrix D g (orderedLoop p) W) ξ)) =
          π' x ⊗ₜ[ℂ] π (entriesOf (loopMatrix D g (orderedLoop p) W) ξ) := fun x hx W ξ => by
      set X := loopMatrix D g (orderedLoop p) W
      have h₂ : ∀ i ∈ S, i₁ (T i.1 (π' (x * entriesOf X ξ))) * i.2 = i₁ (π' x) *
          entriesOf (Algebra.TensorProduct.map (AlgHom.id ℂ _) (i₁.comp π') X *
            rep W i.1 ⊗ₜ[ℂ] i.2) ξ := fun i _ => by
        rw [map_mul, ← entriesOf_map, hT i.1 x hx, map_mul, ← entriesOf_map, map_mul, mul_assoc,
          entriesOf_mul_tmul _ _ i.2, Algebra.TensorProduct.map_id_comp]
        congr 4
      have h₃ : ∑ i ∈ S, rep W i.1 ⊗ₜ[ℂ] i.2 =
          Algebra.TensorProduct.map (rep W) (AlgHom.id ℂ (C' ⊗[ℂ] C)) m := by
        rw [hS, map_sum]
        rfl
      calc Θ (π' (x * entriesOf X ξ))
          = ∑ i ∈ S, i₁ (T i.1 (π' (x * entriesOf X ξ))) * i.2 := LinearMap.sum_apply ..
        _ = i₁ (π' x) * entriesOf (Algebra.TensorProduct.map (AlgHom.id ℂ _) (i₁.comp π') X *
              ∑ i ∈ S, rep W i.1 ⊗ₜ[ℂ] i.2) ξ := by
            rw [Finset.sum_congr rfl h₂, ← Finset.mul_sum]
            rw [Finset.mul_sum S _ (Algebra.TensorProduct.map _ _ X), map_sum, LinearMap.sum_apply]
        _ = i₁ (π' x) * i₂ (π (entriesOf X ξ)) := by
            rw [h₃, hm, entriesOf_map]
            rfl
        _ = _ := by simp [i₁, i₂]
    refine ⟨LinearMap.mul' ℂ C ∘ₗ s.rTensor C ∘ₗ Θ, fun a ha => ?_⟩
    rw [firstLoops_succ p] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem x hx b hb =>
      induction hb using Submodule.iSup_induction' with
      | mem W b hb =>
        obtain ⟨ξ, rfl⟩ := hb
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hΘ x hx, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, hs x hx, map_mul]
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add, map_add, map_add, map_add, ha, hb]
    | add a _ b _ ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- **The fibres are simple**: the fibre of the moduli algebra over a point where the small quantum
group has a moment map is a simple ring. -/
theorem isSimpleRing (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr)
    {B : Type*} [Ring B] [Algebra ℂ B] [Nontrivial B] {π : moduliAlgebra D g →ₐ[ℂ] B}
    (hπ : Function.Surjective π) {χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ}
    (hχ : ∀ f, π (Fr f) = algebraMap ℂ B (χ f)) {φ : SmallHopf G q →ₐ[ℂ] B}
    (hφ : IsMomentMap π φ) : IsSimpleRing B := by
  refine isSimpleRing_iff_isTwoSided_imp.2 ⟨‹_›, fun J _ => or_iff_not_imp_right.2 fun hJ => ?_⟩
  have : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ
  let r : B →ₐ[ℂ] B ⧸ J := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨s, hs⟩ := exists_linearMap_apply hD hFr hχ (fun f => by
    rw [AlgHom.comp_apply, hχ, AlgHom.commutes]) (hφ.map r)
  refine (Submodule.eq_bot_iff J).2 fun b hb => ?_
  obtain ⟨a, rfl⟩ := hπ b
  rw [← hs, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hb,
    map_zero]

end StatementNotions.AzumayaFibre

end
