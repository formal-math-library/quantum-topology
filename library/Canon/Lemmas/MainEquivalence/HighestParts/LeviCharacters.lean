import Canon.ClassicalLanglands.Representation.HighestWeight
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning
import Canon.Lemmas.SatakeTheory.Unique.CentralCharacters

/-!
# Multiplicative functions of irreducible representations of a Levi subgroup

A function of the irreducible representations of a connected reductive group `G` is multiplicative
if its value at `U` is the product of those at `V` and `W` whenever `U` lies in `V ⊗ W`. Then it
comes from a character of the group of characters of the centre of `G`. The centre lies in the
maximal torus, so it lies in the centre of every subgroup `M` that contains the torus. So the
function gives one of the irreducible representations of `M`, and both have the same value on
representations with the same highest weight.

## Main results

* `MainEquivalence.apply_eq_zero_of_isCentralPoint`: the centre lies in the maximal torus.
* `MainEquivalence.exists_leviCharacters`: the function for the subgroup.
-/

noncomputable section

universe u

open scoped TensorProduct
open CategoryTheory MonoidalCategory HopfAlgebra LanglandsStatement SatakeTheory SatakeTheory.Parabolic
  WithConv

namespace MainEquivalence

variable {k A B D Y : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] [CommRing D] [AddCommGroup Y]

/-- A map of bialgebras that kills the kernel of a surjective one factors through it. -/
theorem exists_bialgHom_comp_eq [Bialgebra k D] {p : A →ₐc[k] B} (hp : Function.Surjective p)
    (f : A →ₐc[k] D) (h : ∀ a, p a = 0 → f a = 0) : ∃ g : B →ₐc[k] D, ∀ a, g (p a) = f a := by
  let g : B →ₐ[k] D := AlgHom.liftOfSurjective (p : A →ₐ[k] B) hp (f : A →ₐ[k] D) h
  have hg : g.comp (p : A →ₐ[k] B) = f := AlgHom.liftOfSurjective_comp _ hp _ h
  have hc {E : Type u} [CommRing E] [Algebra k E] {x y : B →ₐ[k] E}
      (h : x.comp (p : A →ₐ[k] B) = y.comp (p : A →ₐ[k] B)) : x = y := (AlgHom.cancel_right hp).1 h
  refine ⟨.ofAlgHom g (hc ?_) (hc ?_), DFunLike.congr_fun hg⟩
  · rw [AlgHom.comp_assoc, hg, BialgHom.counitAlgHom_comp, BialgHom.counitAlgHom_comp]
  · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hg, ← BialgHom.map_comp_comulAlgHom,
      ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hg, BialgHom.map_comp_comulAlgHom]

variable [IsAlgClosed k] [Module.Free ℤ Y] [Module.Finite ℤ Y]

/-- **The centre of a reductive group lies in its maximal torus.** -/
theorem apply_eq_zero_of_isCentralPoint [CharZero k] [Algebra.FiniteType k A]
    [ConnectedSpace (PrimeSpectrum A)] (hA : IsReductive k A) (P : BorelTorus k A Y) [Algebra k D]
    {z : A →ₐ[k] D} (hz : IsCentralPoint (toConv z)) {a : A} (ha : P.torus a = 0) : z a = 0 := by
  obtain ⟨ι, _, R, _, F, b, -⟩ := exists_leviDecomposition hA P 0
  obtain ⟨m, hm⟩ := exists_regular b
  have := P.isMaximalTorus.1.1.1
  have h : a ∈ fixedIdeal (innerAction P.torus) m := by
    rw [eq_generatedIdeal_idealLie (k := k) (fixedIdeal (innerAction P.torus) m)]
    refine generatedIdeal_anti ?_ (le_generatedIdeal_idealLie (k := k)
      (RingHom.ker (P.torus : A →ₐ[k] AddMonoidAlgebra k Y)) ha)
    rw [toSubmodule_idealLie_fixed F]
    refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨l, rfl⟩ a ha
      rw [torusLieHom_apply, toForm_torusLie, show P.torus a = 0 from ha, map_zero]
    · rintro _ ⟨i, hi, rfl⟩
      exact ((hm i).2 hi).elim
  refine (forall_fixedIdeal_iff (innerAction P.torus) m (Points.ofAlgHom k A z)).2 (fun b => ?_) a h
  have e : orbit (innerAction P.torus) m (Points.ofAlgHom k A z) =
      pointsMap k A (IsScalarTower.toAlgHom k D (LaurentPolynomial D)) (Points.ofAlgHom k A z) :=
    mul_inv_eq_iff_eq_mul.2 (Units.ext (hz _ _ _).symm)
  rw [e]
  rfl

/-- If a subgroup acts by a character, this is the highest weight on its part in the torus. -/
theorem apply_eq_of_isHighestWeight {E : Type u} [CommRing E] [HopfAlgebra k E] [HopfAlgebra k D]
    {P : BorelTorus k A Y} {i : A →ₐc[k] D} {V : FDComod.{u, u} k A} {g : D}
    (hg : ActsByCharacter i V g) {μ : Y} (hμ : P.IsHighestWeight V μ) {r : D →ₐc[k] E}
    {t : AddMonoidAlgebra k Y →ₐc[k] E} (h : ∀ a, r (i a) = t (P.torus a)) :
    r g = t (.single μ 1) := by
  obtain ⟨L, hL, hle⟩ := hμ
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 hL.1
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_eq_one k fun h => hv (Subtype.ext h)
  have e (x : V ⊗[k] A) : (r : D →ₐ[k] E).toLinearMap.lTensor V
      ((i : A →ₐ[k] D).toLinearMap.lTensor V x) = (t : _ →ₐ[k] E).toLinearMap.lTensor V
        (P.torus.toCoalgHom.toLinearMap.lTensor V x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w a => exact congrArg (w ⊗ₜ[k] ·) (h a)
  have e' := e (V.coact v)
  rw [hg, FDComod.mem_weightSpace.1 (hle v.2)] at e'
  simpa [hξ] using congrArg (fun x => TensorProduct.lid k E (ξ.rTensor E x)) e'

variable [CharZero k] [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  (hA : IsReductive k A) (P : BorelTorus k A Y) (P' : BorelTorus k B Y) {j : A →ₐc[k] B}
  (hj : Function.Surjective j) (hP : P'.torus.comp j = P.torus) {C : Type (u + 1)} [CommGroup C]
  (c : FDComod.{u, u} k A → C) (hc : ∀ U V W : FDComod.{u, u} k A, Simple U → Simple V → Simple W →
    ∀ f : U ⟶ V ⊗ W, f ≠ 0 → c U = c V * c W)

include hA hj hP hc in
/-- **Multiplicative functions of the irreducible representations** of a reductive group give such
functions for a subgroup that contains the torus, by the highest weights. -/
theorem exists_leviCharacters : ∃ c' : FDComod.{u, u} k B → C,
    (∀ U V W : FDComod.{u, u} k B, Simple U → Simple V → Simple W → ∀ f : U ⟶ V ⊗ W, f ≠ 0 →
      c' U = c' V * c' W) ∧
    ∀ (V : FDComod.{u, u} k A) (V' : FDComod.{u, u} k B) (μ : Y), Simple V → Simple V' →
      P.IsHighestWeight V μ → P'.IsHighestWeight V' μ → c' V' = c V := by
  have := hA.isSemisimple_comod
  have hcen (H : Type u) [CommRing H] [HopfAlgebra k H] : ∃ (Z : Type u) (_ : CommRing Z)
      (_ : HopfAlgebra k Z) (i : H →ₐc[k] Z), IsCentreInclusion i := by
    obtain ⟨I, hI, hc⟩ := exists_isCenterPair_center k H
    have := hI
    have h : RingHom.ker ((Bialgebra.Quotient.mkBialgHom I : H →ₐc[k] H ⧸ I) : H →ₐ[k] H ⧸ I) = I :=
      Ideal.mk_ker
    exact ⟨H ⧸ I, inferInstance, inferInstance, Bialgebra.Quotient.mkBialgHom I,
      Ideal.Quotient.mk_surjective, h.symm ▸ ⟨hI, hc⟩⟩
  obtain ⟨Z, _, _, i, hi⟩ := hcen A
  obtain ⟨Z', _, _, i', hi'⟩ := hcen B
  -- the centre of the group lies in the torus, so in the centre of the subgroup
  have hz : IsCentralPoint (toConv (i : A →ₐ[k] Z)) := (hi.2.2 Z _).1 fun _ ha => ha
  obtain ⟨t, ht⟩ := exists_bialgHom_comp_eq P.torus_surjective i fun _ ha =>
    apply_eq_zero_of_isCentralPoint hA P hz ha
  let s : B →ₐc[k] Z := t.comp P'.torus
  have hs : (s : B →ₐ[k] Z).comp (j : A →ₐ[k] B) = i := AlgHom.ext fun a =>
    (congrArg t (DFunLike.congr_fun hP a)).trans (ht a)
  have hs' : IsCentralPoint (toConv (s : B →ₐ[k] Z)) := fun S _ _ φ h => by
    have e := hz S φ (toConv (h.ofConv.comp (j : A →ₐ[k] B)))
    rw [← hs, ofConv_toConv, ← AlgHom.comp_assoc] at e
    refine ofConv_injective ((AlgHom.cancel_right (f := (j : A →ₐ[k] B)) hj).1 ?_)
    exact (AlgHom.convMul_comp_bialgHom_distrib _ h j).trans
      ((congrArg ofConv e).trans (AlgHom.convMul_comp_bialgHom_distrib h _ j).symm)
  obtain ⟨r, hr⟩ := exists_bialgHom_comp_eq hi'.1 s ((hi'.2.2 Z _).2 hs')
  have hgl (V : FDComod.{u, u} k B) (_ : Simple V) :
      ∃ g : GroupLike k Z', ActsByCharacter i' V g.val := by
    have := nontrivial_of_simple V
    obtain ⟨g, hg⟩ := exists_actsByCharacter hi' V
    exact ⟨⟨g, hg.isGroupLikeElem⟩, hg⟩
  choose! g hg using hgl
  obtain ⟨m, hm⟩ := exists_hom_of_multiplicative (fun V _ => Group.isUnit (c V)) hc hi
  refine ⟨fun V => m ⟨r (g V).val, (g V).2.map r⟩, fun U V W hU hV hW f hf => ?_,
    fun V V' μ hV hV' hμ hμ' => ?_⟩
  · rw [← map_mul]
    exact congrArg m (GroupLike.val_injective ((congrArg r ((hg U hU).eq_of_hom
      ((hg V hV).tensor (hg W hW)) hf)).trans (map_mul r _ _)))
  · obtain ⟨x, hx⟩ := exists_actsByCharacter hi V
    obtain rfl : x = r (g V').val :=
      (apply_eq_of_isHighestWeight (r := BialgHom.id k Z) hx hμ fun a => (ht a).symm).trans
        (apply_eq_of_isHighestWeight (hg V' hV') hμ' hr).symm
    exact hm V hV _ hx

end MainEquivalence
