import Canon.Lemmas.LanglandsSatake.Semisimple.SemisimpleQuotient
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.Lemmas.MainEquivalence.LeviWeights.CentralWeights
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellCharacters
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeSections
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Embedding
import Canon.Lemmas.MainEquivalence.ParabolicComodules.HighestPart
import Canon.MainEquivalence.HighestPart

/-!
# Representations of a Levi subgroup as highest parts

Let `M` be the Levi subgroup of a dominant one-parameter group of a reductive group. An irreducible
representation of `M`, twisted by a power of a character of the parabolic subgroup, lies in the
highest part of a representation of the group.

## Main results

* `MainEquivalence.HighestPart.exists_injective_hom`: parts of the highest weight.
* `MainEquivalence.HighestPart.exists_injective_hom_of_isCellFunction`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra FDComod SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

section Degree

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]

variable (k H) in
/-- The functions of one degree, as a map of coalgebras. -/
def ofDegree (w : ℤ) : H →ₗc[k] H ⊗[k] AddMonoidAlgebra k ℤ where
  __ := (TensorProduct.mk k H (AddMonoidAlgebra k ℤ)).flip (AddMonoidAlgebra.single w 1)
  counit_comp := LinearMap.ext fun a => by simp
  map_comp_comul := LinearMap.ext fun a => by
    change _ = Coalgebra.comul (R := k) (a ⊗ₜ[k] AddMonoidAlgebra.single w (1 : k))
    rw [TensorProduct.comul_tmul, AddMonoidAlgebra.comul_single, LinearMap.comp_apply]
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
    | tmul x y => simp

variable {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {V : FDComod k H} {w : ℤ}

theorem levelCocharacter_ofDegree (a : H) :
    levelCocharacter ψ (ofDegree k H w a) = ψ a * AddMonoidAlgebra.single (-w) 1 := by
  let f : Multiplicative ℤ →* GroupLike k (AddMonoidAlgebra k ℤ) :=
    { toFun n := ⟨.single n.toAdd 1, AddMonoidAlgebra.isGroupLikeElem_single_one _⟩
      map_one' := rfl
      map_mul' x y := GroupLike.val_injective (by
        rw [GroupLike.val_mul, AddMonoidAlgebra.single_mul_single, one_mul, toAdd_mul]) }
  have h : (f (.ofAdd 1))⁻¹ ^ w = f (.ofAdd (-w)) := by
    rw [← map_inv, ← map_zpow]
    congr 1
    simp [← ofAdd_zsmul, ← ofAdd_neg]
  exact congrArg (ψ a * ·) ((groupLikeHom_single _ w).trans (congrArg GroupLike.val h))

/-- The levels of a representation in one degree. -/
theorem mem_weightSpace_levelCocharacter {n : ℤ} {v : V} :
    v ∈ weightSpace (levelCocharacter ψ) (corestrictObj (ofDegree k H w) V) n ↔
      v ∈ weightSpace ψ V (n + w) := by
  let m : AddMonoidAlgebra k ℤ →ₗ[k] AddMonoidAlgebra k ℤ :=
    LinearMap.mulRight k (AddMonoidAlgebra.single (-w) 1)
  have hm : Function.Injective m := (IsUnit.of_mul_eq_one (AddMonoidAlgebra.single w (1 : k)) (by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
    rfl)).mul_left_injective
  have h (t : V ⊗[k] H) : (levelCocharacter ψ).toCoalgHom.toLinearMap.lTensor V
      ((ofDegree k H w).toLinearMap.lTensor V t) =
        m.lTensor V (ψ.toCoalgHom.toLinearMap.lTensor V t) := by
    rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    exact congrArg (fun f : H →ₗ[k] _ => f.lTensor V t)
      (LinearMap.ext fun a => levelCocharacter_ofDegree a)
  rw [mem_weightSpace, mem_weightSpace]
  refine Iff.trans ?_ (Module.Flat.lTensor_preserves_injective_linearMap (M := V) _ hm).eq_iff
  have h1 : m (AddMonoidAlgebra.single (n + w) 1) = AddMonoidAlgebra.single n 1 := by
    refine (AddMonoidAlgebra.single_mul_single ..).trans ?_
    rw [add_neg_cancel_right, one_mul]
  rw [← h, LinearMap.lTensor_tmul, h1]
  rfl

variable {j : H →ₐc[k] L} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}

theorem graphHom_one_ofDegree (a : H) : graphHom j 1 (ofDegree k H w a) = j a := by
  refine (congrArg (j a * ·) (groupLikeHom_single _ w)).trans ?_
  rw [inv_one, one_zpow, GroupLike.val_one, mul_one]

/-- A part of a representation of the group that has the highest weight is a highest part. -/
theorem HighestPart.exists_injective_hom (D : HighestPart ψ j) (hζ : ζ.comp j = ψ)
    (hV : HasWeightsLE ψ w V.toComod) {M : FDComod k L} (hM : weightSpace ζ M w = ⊤)
    {f : M →ₗ[k] V} (hf : Function.Injective f) (h : ∀ m,
      j.toCoalgHom.toLinearMap.lTensor V (V.coact (f m)) = f.rTensor L (M.coact m)) :
    ∃ (W : (levelRepresentations ψ).FullSubcategory) (g : M ⟶ D.functor.obj W),
      Function.Injective (Hom.toLinearMap g) := by
  classical
  let W : (levelRepresentations ψ).FullSubcategory := ⟨corestrictObj (ofDegree k H w) V,
    fun n hn => (Submodule.eq_bot_iff _).2 fun (v : V) hv => by
      have h1 := act_weightFunctional_eq ψ V (mem_weightSpace_levelCocharacter.1 hv) (n + w)
      rw [if_pos rfl, act_apply, hV _ (by omega), map_zero] at h1
      exact h1.symm⟩
  let i : D.functor.obj W ⟶ (corestrict (graphHom j 1).toCoalgHom).obj W.obj := D.incl.app W
  have hi : Function.Injective (Hom.toLinearMap i) := D.injective W
  have hfi (m : M) : f m ∈ LinearMap.range (Hom.toLinearMap i) := by
    have hm : m ∈ weightSpace ζ M w := hM ▸ Submodule.mem_top
    have h1 : ψ.toCoalgHom.toLinearMap = ζ.toCoalgHom.toLinearMap ∘ₗ j.toCoalgHom.toLinearMap :=
      hζ ▸ rfl
    rw [D.range_eq W]
    refine mem_weightSpace_levelCocharacter.2 ?_
    rw [zero_add, mem_weightSpace, h1, LinearMap.lTensor_comp_apply, h, ← LinearMap.comp_apply,
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
      mem_weightSpace.1 hm, LinearMap.rTensor_tmul]
  let g : M →ₗ[k] D.functor.obj W :=
    (LinearEquiv.ofInjective _ hi).symm.toLinearMap ∘ₗ f.codRestrict _ hfi
  have hg : Hom.toLinearMap i ∘ₗ g = f := LinearMap.ext fun m =>
    congrArg Subtype.val ((LinearEquiv.ofInjective _ hi).apply_symm_apply ⟨f m, hfi m⟩)
  refine ⟨W, ofHom g (LinearMap.ext fun m => ?_), fun x y hxy => hf ?_⟩
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := L) _ hi ?_
    have h1 (t : V ⊗[k] H) : (graphHom j 1).toCoalgHom.toLinearMap.lTensor V
        ((ofDegree k H w).toLinearMap.lTensor V t) = j.toCoalgHom.toLinearMap.lTensor V t := by
      rw [← LinearMap.lTensor_comp_apply]
      exact congrArg (fun f : H →ₗ[k] _ => f.lTensor V t)
        (LinearMap.ext fun a => graphHom_one_ofDegree a)
    have h2 := Hom.comm_apply i (g m)
    rw [← LinearMap.comp_apply (Hom.toLinearMap i) g, hg] at h2
    exact h2.symm.trans ((h1 _).trans ((h m).trans ((congrArg (fun f : M →ₗ[k] V =>
      f.rTensor L (M.coact m)) hg.symm).trans (LinearMap.rTensor_comp_apply ..))))
  · have h1 := congrArg (Hom.toLinearMap i) hxy
    exact (LinearMap.congr_fun hg x).symm.trans (h1.trans (LinearMap.congr_fun hg y))

end Degree

namespace HighestPart

variable {k H Λ A L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A}
  {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum φ l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (ι.comp π))
  {κ : ParabolicFunctions φ l →ₐc[k] L}
  (hκ : ∀ a, κ (Ideal.Quotient.mk (attractorIdeal (innerAction φ) l) a) = ι (π a))
  {d : H} {g : GroupLike k (ParabolicFunctions φ l)} {m : ℤ}
  (hm : parabolicCocharacter φ l g = AddMonoidAlgebra.single m 1)

include hD hκ

theorem comp_eq_parabolicCocharacter : ζ.comp κ = parabolicCocharacter φ l :=
  BialgHom.ext fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (congrArg ζ (hκ a)).trans (DFunLike.congr_fun hD.comp_comp_eq a)

include hm

/-- A representation of the attractor on which the one-parameter group has one weight is the highest
part of a representation of the group, after a twist, if it has a twisted map to one. -/
theorem exists_injective_hom_tensorObj [IsDomain H] (hd : IsCellFunction φ l d g)
    {N : FDComod k (ParabolicFunctions φ l)} {w : ℤ}
    (hN : weightSpace (parabolicCocharacter φ l) N w = ⊤) {M : Comod.{u, u, u} k H} {b : ℕ}
    {J : N →ₗ[k] M} (hJ : IsTwistedMap (N := N.toComod) g b J) (hJi : Function.Injective J)
    {U : FDComod k L} (i : U ⟶ corestrictObj κ.toCoalgHom N)
    (hi : Function.Injective (Hom.toLinearMap i)) {g' : L} (hg' : IsGroupLikeElem k g')
    (h : κ g ^ b = g') : ∃ (W : _) (f : U ⊗ characterObj g' hg' ⟶ D.functor.obj W),
      Function.Injective (Hom.toLinearMap f) := by
  classical
  subst h
  suffices ∃ (W : _) (f : corestrictObj κ.toCoalgHom N ⊗ characterObj (κ g ^ b) hg' ⟶
      D.functor.obj W), Function.Injective (Hom.toLinearMap f) by
    obtain ⟨W, f, hf⟩ := this
    exact ⟨W, (i ▷ _) ≫ f, hf.comp (Module.Flat.rTensor_preserves_injective_linearMap _ hi)⟩
  have hζ := comp_eq_parabolicCocharacter hD hκ
  obtain ⟨V, j, hj, hjt, hV⟩ := hJ.exists_hasWeightsLE hm hd (w := w) (N := N) (fun n hn v => by
    have h := act_weightFunctional_eq (parabolicCocharacter φ l) N (v := v)
      (hN ▸ Submodule.mem_top) n
    rw [if_neg hn.ne, act_apply] at h
    exact (TensorProduct.rid k N).map_eq_zero_iff.1 h) hJi
  refine D.exists_injective_hom hD.comp_comp_eq hV (f := j ∘ₗ (TensorProduct.rid k N).toLinearMap)
    (eq_top_iff.2 fun t _ => ?_) (hj.comp (TensorProduct.rid k N).injective) fun t => ?_
  · induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul x c =>
      refine SatakeCategory.tmul_mem_weightSpace ζ ?_ (mem_weightSpace.2 ?_)
      · rw [LanglandsSatake.weightSpace_corestrictObj_comp, hζ, hN]
        trivial
      · have h : ζ (κ g ^ b) = AddMonoidAlgebra.single (b * m : ℤ) 1 := by
          rw [map_pow, ← BialgHom.comp_apply, hζ, hm, AddMonoidAlgebra.single_pow, one_pow,
            nsmul_eq_mul]
        exact congrArg (c ⊗ₜ[k] ·) h
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x c =>
      have key (t : N ⊗[k] ParabolicFunctions φ l) : κ.toCoalgHom.toLinearMap.lTensor V (c •
          TensorProduct.map j (LinearMap.mulLeft k (g ^ b : ParabolicFunctions φ l)) t) =
          (j ∘ₗ (TensorProduct.rid k N).toLinearMap).rTensor L (mulTensor k N k L
            (κ.toCoalgHom.toLinearMap.lTensor N t ⊗ₜ[k] (c ⊗ₜ[k] (κ g ^ b)))) := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, smul_add, hx, hy, TensorProduct.add_tmul]
        | tmul y a =>
          have h : κ (g ^ b * a) = κ a * κ g ^ b := by rw [map_mul, map_pow, mul_comm]
          rw [LinearMap.lTensor_tmul, mulTensor_tmul, TensorProduct.map_tmul, map_smul,
            LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
          change c • j y ⊗ₜ[k] κ (g ^ b * a) = j (TensorProduct.rid k N (y ⊗ₜ[k] c)) ⊗ₜ[k] _
          rw [TensorProduct.rid_tmul, map_smul, h]
          rfl
      refine Eq.trans ?_ ((key (N.coact x)).trans
        (congrArg _ (tensorCoact_tmul (corestrictObj κ.toCoalgHom N) _ x c).symm))
      have h1 : (ι.comp π).toCoalgHom.toLinearMap = κ.toCoalgHom.toLinearMap ∘ₗ
        (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap :=
          LinearMap.ext fun a => (hκ a).symm
      have h2 : j (TensorProduct.rid k N (x ⊗ₜ[k] (c : k))) = (c : k) • j x :=
        (congrArg j (TensorProduct.rid_tmul (M := N) _ _)).trans (map_smul ..)
      rw [h1, LinearMap.lTensor_comp_apply, ← hjt x, ← map_smul, ← map_smul]
      exact congrArg (fun v => κ.toCoalgHom.toLinearMap.lTensor V (LinearMap.lTensor V _
        (V.coact v))) h2

end HighestPart

namespace HighestPart

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {A L : Type u} [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L}
  {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X}
  (hH : IsReductive k H) (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))

include hH hl hD

omit hH hl in
/-- **The irreducible representations of a Levi subgroup are highest parts** of representations of
the group, after a twist by a power of the character of a cell function. -/
theorem exists_injective_hom_of_isCellFunction {d : H}
    {g : GroupLike k (ParabolicFunctions T.torus l)} (hd : IsCellFunction T.torus l d g)
    (hg : IsGroupLikeElem k (ι (π d))) :
    (∃ (V : _) (f : characterObj _ hg ⟶ D.functor.obj V), Function.Injective (Hom.toLinearMap f)) ∧
      ∀ U : FDComod k L, Simple U →
        ∃ (n : ℕ) (V : _) (f : U ⊗ characterObj (ι (π d) ^ n) hg.pow ⟶ D.functor.obj V),
          Function.Injective (Hom.toLinearMap f) := by
  have : IsDomain H := isDomain_of_connectedSpace k H
  obtain ⟨m, hm⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1
    (g.isGroupLikeElem_val.map (parabolicCocharacter T.torus l))
  let κ : ParabolicFunctions T.torus l →ₐc[k] L := quotientHom (ι.comp π)
    ((attractorIdeal_le_fixedIdeal _ _).trans hD.ker_comp_eq.ge)
  have hκ (a) : κ (Ideal.Quotient.mk (attractorIdeal (innerAction T.torus) l) a) = ι (π a) := rfl
  have hκg : κ g = ι (π d) := hd.mk_eq ▸ hκ d
  refine ⟨?_, fun U hU => ?_⟩
  · let M : Comod.{u, u, u} k H := {
      carrier := H
      coact := Coalgebra.comul
      coassoc := Coalgebra.coassoc
      counit := Coalgebra.lTensor_counit_comp_comul }
    let N := 𝟙_ (FDComod k (ParabolicFunctions T.torus l))
    let J : N →ₗ[k] M := LinearMap.toSpanSingleton k H d
    have hJ : IsTwistedMap (N := N.toComod) g 1 J := fun (c : k) => by
      have h1 : J c = c • d := rfl
      have h2 : N.coact c = c ⊗ₜ[k] 1 := rfl
      rw [h1, h2, map_smul, map_smul, TensorProduct.map_tmul, LinearMap.mulLeft_apply, mul_one,
        pow_one, h1]
      exact (congrArg (c • ·) hd.lTensor_comul).trans (TensorProduct.smul_tmul' ..)
    obtain ⟨V, f, hf⟩ := D.exists_injective_hom_tensorObj hD hκ hm.symm hd (N := N) (w := 0)
      (eq_top_iff.2 fun c _ => SatakeCategory.mem_weightSpace_unitObj_zero _ c) hJ
      (smul_left_injective k hd.ne_zero) (corestrictεIso κ).hom Function.injective_id
      hg ((pow_one _).trans hκg)
    exact ⟨V, (λ_ _).inv ≫ f, hf.comp ((isIso_iff_bijective_toLinearMap _).1 inferInstance).1⟩
  · obtain ⟨w, hw⟩ := exists_weightSpace_eq_top hD.isCentralCocharacter U
    let e : ParabolicFunctions T.torus l ≃ₐc[k] A :=
      .ofBijective (quotientHom π hD.ker_eq.ge) ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hD.ker_eq.le hx), fun b => by
        obtain ⟨a, rfl⟩ := hD.surjective b
        exact ⟨Ideal.Quotient.mk _ a, rfl⟩⟩
    let r := e.symm.toBialgHom.comp ρ
    have hr : κ.comp r = BialgHom.id k L := BialgHom.ext fun b => by
      have h (x) : κ x = ι (e x) := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      exact (h _).trans
        ((congrArg ι (e.apply_symm_apply _)).trans (DFunLike.congr_fun hD.comp_eq b))
    let N := corestrictObj r.toCoalgHom U
    obtain ⟨M, b, J, hJi, hJ⟩ := hd.exists_isTwistedMap N.toComod
    obtain ⟨V, f, hf⟩ := D.exists_injective_hom_tensorObj hD hκ hm.symm hd (N := N) (w := w)
      (by
        rw [LanglandsSatake.weightSpace_corestrictObj_comp, ← comp_eq_parabolicCocharacter hD hκ,
          BialgHom.comp_assoc, hr]
        exact hw) hJ hJi (ofHom (M := U) (N := corestrictObj κ.toCoalgHom N) LinearMap.id
        (LinearMap.ext fun v => by
          have h : κ.toCoalgHom.toLinearMap ∘ₗ r.toCoalgHom.toLinearMap = .id :=
            LinearMap.ext fun b => DFunLike.congr_fun hr b
          refine (LinearMap.lTensor_comp_apply _ _ _ (U.coact v)).symm.trans ?_
          rw [h, LinearMap.lTensor_id, LinearMap.comp_apply, LinearMap.rTensor_id]))
      Function.injective_id hg.pow (congrArg (· ^ b) hκg)
    exact ⟨b, V, f, hf⟩

/-- **The irreducible representations of a Levi subgroup are highest parts** of representations of
the group, after a twist by a power of a character. -/
theorem exists_character : ∃ (g : L) (hg : IsGroupLikeElem k g),
    (∃ (V : _) (f : characterObj g hg ⟶ D.functor.obj V), Function.Injective (Hom.toLinearMap f)) ∧
      ∀ U : FDComod k L, Simple U →
        ∃ (n : ℕ) (V : _) (f : U ⊗ characterObj (g ^ n) hg.pow ⟶ D.functor.obj V),
          Function.Injective (Hom.toLinearMap f) := by
  obtain ⟨μ, hμ, -, -, hlμ⟩ := exists_isDominantWeight_of_isDominant hH T hl
  obtain ⟨d, g, hd, -⟩ := exists_isCellFunction_of_isDominantWeight hH T hl hμ hlμ
  exact ⟨_, _, exists_injective_hom_of_isCellFunction hD D hd ((hd.isGroupLikeElem hD).map ι)⟩

end HighestPart

end MainEquivalence
