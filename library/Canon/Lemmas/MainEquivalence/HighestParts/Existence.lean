import Canon.Lemmas.MainEquivalence.HighestParts.Subfunctors
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeDegrees
import Canon.MainEquivalence.HighestPart
import Canon.MainEquivalence.ParabolicStack

/-!
# Highest parts exist

The weight spaces of a one-parameter group are representations of each subgroup that commutes with
it. If all weights are at most zero, the parts of weight zero are compatible with tensor products.
So the highest parts of graded representations are a braided monoidal functor.

## Main results

* `MainEquivalence.IsLeviDatum.nonempty_highestPart`: the highest parts of the representations of a
  group, as representations of a Levi subgroup.
-/

open CategoryTheory MonoidalCategory HopfAlgebra FDComod SatakeTheory.Parabolic
  PositiveGradedBialgebra WithConv
open scoped TensorProduct

noncomputable section

universe u

namespace MainEquivalence

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]

section Levi

variable {X A : Type u} [AddCommGroup X] [CommRing A] [HopfAlgebra k A]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L}
  {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}

/-- The coefficients of the values of the universal point of a one-parameter group. -/
theorem coeff_lift_cocharacterPoint_mul (f : AddMonoidAlgebra k X) (b : L) (n : ℤ) :
    (AddMonoidAlgebra.lift k (LaurentPolynomial L) X (SatakeTheory.Parabolic.cocharacterPoint l L) f *
      LaurentPolynomial.C b).coeff n = (AddMonoidAlgebra.mapDomainBialgHom k l f).coeff n • b := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, add_smul]
  | single x c =>
    rw [AddMonoidAlgebra.lift_single, smul_mul_assoc, mul_comm]
    change (c • (LaurentPolynomial.C b * LaurentPolynomial.T (l x))).coeff n =
      (AddMonoidAlgebra.mapDomain l (AddMonoidAlgebra.single x c)).coeff n • b
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapDomain_single]
    simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.smul_apply,
      Finsupp.single_apply, smul_ite, smul_zero, ite_smul, zero_smul]

/-- The subgroup of the fixed points of a one-parameter group commutes with it. -/
theorem IsLeviDatum.commute_weightFunctional (hD : IsLeviDatum φ l π ι ρ ζ) (n : ℤ)
    (ξ : L →ₗ[k] k) :
    Commute (toConv (weightFunctional ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) n))
      (toConv (ξ ∘ₗ (ι.comp π).toCoalgHom.toLinearMap)) := by
  let g : Points k H L := Points.ofAlgHom k H ((ι.comp π : H →ₐc[k] L) : H →ₐ[k] L)
  have hg := (forall_fixedIdeal_iff (innerAction φ) l g).1 fun a ha => hD.ker_comp_eq.ge ha
  let t : Points k H (LaurentPolynomial L) := torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X)
    (SatakeTheory.Parabolic.cocharacterPoint l L)
  let g' : Points k H (LaurentPolynomial L) :=
    pointsMap k H (IsScalarTower.toAlgHom k L (LaurentPolynomial L)) g
  have hc : t * g' = g' * t := mul_inv_eq_iff_eq_mul.1 (Units.ext (WithConv.ext (AlgHom.ext hg)))
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  let c : LaurentPolynomial L →ₗ[k] k := ξ ∘ₗ (Finsupp.lapply n ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv L).toLinearMap).restrictScalars k
  have hl (z : H ⊗[k] H) : c (Algebra.TensorProduct.lift (pointHom t) (pointHom g')
      (fun _ _ => Commute.all _ _) z) = LinearMap.mul' k k (TensorProduct.map
        (weightFunctional ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) n)
        (ξ ∘ₗ (ι.comp π).toCoalgHom.toLinearMap) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [Algebra.TensorProduct.lift_tmul]
      exact (congrArg ξ (coeff_lift_cocharacterPoint_mul (φ x) (ι (π y)) n)).trans
        (map_smul ξ _ _)
  have hr (z : H ⊗[k] H) : c (Algebra.TensorProduct.lift (pointHom g') (pointHom t)
      (fun _ _ => Commute.all _ _) z) = LinearMap.mul' k k (TensorProduct.map
        (ξ ∘ₗ (ι.comp π).toCoalgHom.toLinearMap)
        (weightFunctional ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) n) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [Algebra.TensorProduct.lift_tmul, mul_comm]
      exact (congrArg ξ (coeff_lift_cocharacterPoint_mul (φ y) (ι (π x)) n)).trans
        ((map_smul ξ _ _).trans (mul_comm _ _))
  have h := congrArg (fun p => c (pointHom p a)) hc
  simp only [pointHom_mul] at h
  exact (hl _).symm.trans (h.trans (hr _))

end Levi

variable {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {j : H →ₐc[k] L}

/-- The weights of a homogeneous element of degree `m`. -/
theorem weightFunctional_levelCocharacter (h : H) (m n : ℤ) :
    weightFunctional (levelCocharacter ψ) n (h ⊗ₜ AddMonoidAlgebra.single m 1) =
      weightFunctional ψ (n + m) h := by
  let χ : Multiplicative ℤ →* GroupLike k (AddMonoidAlgebra k ℤ) := MonoidHom.mk'
    (fun n => ⟨.single n.toAdd 1, AddMonoidAlgebra.isGroupLikeElem_single_one _⟩)
    fun a b => GroupLike.ext <| by
      rw [GroupLike.val_mul, AddMonoidAlgebra.single_mul_single, mul_one, toAdd_mul]
  have hχ : (χ (.ofAdd 1))⁻¹ ^ m = χ (.ofAdd (-m)) := by
    rw [inv_zpow', ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine (congrArg (fun u => (ψ h * u).coeff n) ((groupLikeHom_single _ m).trans
    (congrArg GroupLike.val hχ))).trans ?_
  exact (AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (n + m) fun i _ =>
    (add_neg_eq_iff_eq_add : i + -m = n ↔ _)).trans (mul_one _)

/-- Products of functionals at a homogeneous element of degree `m`. -/
theorem convMul_tmul_single {m : ℤ} {α β : H ⊗[k] AddMonoidAlgebra k ℤ →ₗ[k] k}
    {α' β' : H →ₗ[k] k} (hα : ∀ a, α (a ⊗ₜ .single m 1) = α' a)
    (hβ : ∀ a, β (a ⊗ₜ .single m 1) = β' a) (a : H) :
    (toConv α * toConv β).ofConv (a ⊗ₜ .single m 1) = (toConv α' * toConv β').ofConv a := by
  have key (D : H ⊗[k] H) : LinearMap.mul' k k (TensorProduct.map α β
      (TensorProduct.tensorTensorTensorComm k H H _ _ (D ⊗ₜ (.single m 1 ⊗ₜ .single m 1)))) =
        LinearMap.mul' k k (TensorProduct.map α' β' D) := by
    induction D using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul x y => exact congrArg₂ (· * ·) (hα x) (hβ y)
  refine Eq.trans ?_ (key (Coalgebra.comul a))
  rw [← (AddMonoidAlgebra.isGroupLikeElem_single_one m).comul_eq_tmul_self]
  rfl

/-- The pairs `(ψ t, t⁻¹)` commute with the pairs `(g, 1)` if `ψ t` commutes with `g`. -/
theorem commute_levelCocharacter (h : ∀ n ξ, Commute (toConv (weightFunctional ψ n))
      (toConv (ξ ∘ₗ j.toCoalgHom.toLinearMap))) (n : ℤ) (ξ : L →ₗ[k] k) :
    Commute (toConv (weightFunctional (levelCocharacter ψ) n))
      (toConv (ξ ∘ₗ (graphHom j 1).toCoalgHom.toLinearMap)) := by
  refine WithConv.ext (TensorProduct.ext (LinearMap.ext fun a => AddMonoidAlgebra.lhom_ext' fun m =>
    LinearMap.ext_ring ?_))
  have h₁ (a : H) : (ξ ∘ₗ (graphHom j 1).toCoalgHom.toLinearMap) (a ⊗ₜ .single m 1) =
      (ξ ∘ₗ j.toCoalgHom.toLinearMap) a :=
    congrArg ξ ((congrArg (j a * ·) (groupLikeHom_single _ m)).trans (by
      rw [inv_one, one_zpow]; exact mul_one _))
  have h₂ (a : H) := weightFunctional_levelCocharacter (ψ := ψ) a m n
  exact (convMul_tmul_single h₂ h₁ a).trans ((congrArg (fun f => f.ofConv a) (h (n + m) ξ).eq).trans
    (convMul_tmul_single h₁ h₂ a).symm)

/-- The weight spaces of a one-parameter group are stable under a subgroup that commutes with it. -/
theorem act_mem_weightSpace (h : ∀ n ξ, Commute (toConv (weightFunctional ψ n))
      (toConv (ξ ∘ₗ j.toCoalgHom.toLinearMap))) {M : FDComod k H} {χ : ℤ} {v : M}
    (hv : v ∈ weightSpace ψ M χ) (ξ : L →ₗ[k] k) :
    act ξ (corestrictObj j.toCoalgHom M) v ∈ weightSpace ψ M χ := by
  classical
  let η : H →ₗ[k] k := ξ ∘ₗ j.toCoalgHom.toLinearMap
  have h₁ : LinearMap.mul' k k ∘ₗ TensorProduct.map (weightFunctional ψ χ) η ∘ₗ Coalgebra.comul =
      LinearMap.mul' k k ∘ₗ TensorProduct.map η (weightFunctional ψ χ) ∘ₗ Coalgebra.comul :=
    congrArg WithConv.ofConv (h χ ξ).eq
  have h₂ : act (weightFunctional ψ χ) M (act η M v) = act η M v := by
    rw [← LinearMap.comp_apply, act_comp_act, h₁, ← act_comp_act, LinearMap.comp_apply,
      act_weightFunctional_eq ψ M hv, if_pos rfl]
  rw [act_corestrictObj, ← h₂]
  exact act_weightFunctional_mem ψ M χ _

/-- The vectors of weight zero in a tensor product of representations with weights at most zero. -/
theorem range_map_eq_weightSpace {M N : FDComod k H} (hM : ∀ n, 0 < n → weightSpace ψ M n = ⊥)
    (hN : ∀ n, 0 < n → weightSpace ψ N n = ⊥) {P Q : Type*} [AddCommGroup P] [Module k P]
    [AddCommGroup Q] [Module k Q] {p : P →ₗ[k] M} {q : Q →ₗ[k] N}
    (hp : LinearMap.range p = weightSpace ψ M 0) (hq : LinearMap.range q = weightSpace ψ N 0) :
    LinearMap.range (TensorProduct.map p q) = weightSpace ψ (M ⊗ N) 0 := by
  classical
  let R := LinearMap.range (TensorProduct.map p q)
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul v w =>
      have h := SatakeCategory.tmul_mem_weightSpace ψ (hp.le ⟨v, rfl⟩) (hq.le ⟨w, rfl⟩)
      rwa [add_zero] at h
  · suffices h : ∀ z : M ⊗[k] N, act (weightFunctional ψ 0) (M ⊗ N) z ∈ R by
      have h₁ := h z
      rwa [act_weightFunctional_eq ψ _ hz, if_pos rfl] at h₁
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem R
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul v w =>
      obtain ⟨f, hf, rfl⟩ := exists_finsupp_weight ψ M v
      obtain ⟨g, hg, rfl⟩ := exists_finsupp_weight ψ N w
      rw [Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul, map_sum]
      refine sum_mem fun a _ => ?_
      rw [TensorProduct.tmul_sum, map_sum]
      refine sum_mem fun b _ => ?_
      rw [act_weightFunctional_eq ψ (M ⊗ N) (SatakeCategory.tmul_mem_weightSpace ψ (hf a) (hg b))]
      split_ifs with hab
      · by_cases ha : f a = 0
        · rw [ha, TensorProduct.zero_tmul]; exact zero_mem R
        by_cases hb : g b = 0
        · rw [hb, TensorProduct.tmul_zero]; exact zero_mem R
        have ha' := not_lt.1 fun h => ha ((Submodule.eq_bot_iff _).1 (hM a h) _ (hf a))
        have hb' := not_lt.1 fun h => hb ((Submodule.eq_bot_iff _).1 (hN b h) _ (hg b))
        obtain rfl : a = 0 := by omega
        obtain rfl : b = 0 := by omega
        obtain ⟨v, hv⟩ := hp.ge (hf 0)
        obtain ⟨w, hw⟩ := hq.ge (hg 0)
        exact ⟨v ⊗ₜ w, congrArg₂ (· ⊗ₜ ·) hv hw⟩
      · exact zero_mem R

/-- The highest parts exist for a subgroup that commutes with the one-parameter group. -/
theorem nonempty_highestPart (h : ∀ n ξ, Commute (toConv (weightFunctional ψ n))
      (toConv (ξ ∘ₗ j.toCoalgHom.toLinearMap))) : Nonempty (HighestPart ψ j) := by
  let T := (levelRepresentations ψ).ι ⋙ corestrict (graphHom j 1).toCoalgHom
  have h' := commute_levelCocharacter h
  obtain ⟨F, i, hi, hr⟩ := exists_subfunctor T (fun V => weightSpace (levelCocharacter ψ) V.obj 0)
    (fun V ξ w hw => act_mem_weightSpace h' hw ξ)
    fun {V V'} g w hw => SatakeCategory.map_mem_weightSpace (levelCocharacter ψ) g.hom hw
  have key : ∃ _ : F.Braided, NatTrans.IsMonoidal i := by
    refine exists_braided_of_range_eq i hi (fun V W => ?_) ?_ fun V W => ?_
    · exact hom_ext (TensorProduct.ext' fun _ _ => rfl)
    · refine (hr _).trans (eq_top_iff.2 fun (c : k) _ => ?_)
      exact SatakeCategory.mem_weightSpace_unitObj_zero (levelCocharacter ψ) c
    · rw [hr]
      refine Eq.trans ?_ (range_map_eq_weightSpace V.property W.property (hr V) (hr W))
      rw [toLinearMap_comp, LinearMap.range_comp]
      exact Submodule.map_id _
  obtain ⟨h₁, h₂⟩ := key
  exact ⟨⟨F, h₁, i, h₂, hi, hr⟩⟩

/-- **The highest parts exist** for the subgroup of the fixed points of a one-parameter group. -/
theorem IsLeviDatum.nonempty_highestPart {X A : Type u} [AddCommGroup X] [CommRing A]
    [HopfAlgebra k A] {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {π : H →ₐc[k] A}
    {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD : IsLeviDatum φ l π ι ρ ζ) :
    Nonempty (HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (ι.comp π)) :=
  MainEquivalence.nonempty_highestPart hD.commute_weightFunctional

end MainEquivalence
