import Canon.Lemmas.MainEquivalence.Centre.Proofs.FiniteCentre
import Canon.Lemmas.MainEquivalence.Groups.DualIsogeny
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.TwistClasses
import Canon.Lemmas.MainEquivalence.LeviWeights.TorusCentraliser
import Canon.Lemmas.MainEquivalence.Torus.DualPinning

/-!
# Central tori of the dual group

A central torus `C` of the dual group of `G` is dual to a homomorphism `κ` from `G` to the dual
torus `T`.  The automorphism `(t, g) ↦ (t κ(g), g)` of `T × G` is dual to `(c, g) ↦ (c, c g)`.

## Main results

* `MainEquivalence.exists_mapDomain_comp_torus`: central tori lie in the maximal tori.
* `MainEquivalence.exists_isIsogeny_shear`: shears of a product with a torus.
* `MainEquivalence.exists_isIsogeny_mulCentral`: products with elements of a central torus.
-/

noncomputable section

universe u

open HopfAlgebra WithConv TensorProduct LanglandsStatement
open SatakeTheory (IsCentralPoint)
open SatakeTheory.MainEquivalence (commute_toConv_comp lie_map_eq_zero mulCentral mulCentral_apply)

namespace MainEquivalence

section Centre

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X M : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **A central torus** of a connected reductive group lies in each maximal torus, and the roots are
trivial on it. -/
theorem exists_mapDomain_comp_torus (hH : IsReductive k H) (P : BorelTorus k H X)
    {i : H →ₐc[k] AddMonoidAlgebra k M}
    (hi : IsCentralPoint (toConv (i : H →ₐ[k] AddMonoidAlgebra k M))) :
    ∃ p : X →+ M, (AddMonoidAlgebra.mapDomainBialgHom k p).comp P.torus = i ∧
      ∀ α ∈ P.roots, p α = 0 := by
  have := finiteType_addMonoidAlgebra k M
  have : IsReduced (AddMonoidAlgebra k M) := isReduced_of_charZero (k := k)
  let t : H →ₐ[k] AddMonoidAlgebra k X := P.torus
  let i' : H →ₐ[k] AddMonoidAlgebra k M := i
  have hk : RingHom.ker t ≤ RingHom.ker i' := fun f hf => by
    refine MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero (k := k) fun s => ?_
    obtain ⟨r, hr⟩ := exists_torusPoint_eq hH P (z := s.comp i') fun r =>
      (hi k s (toConv (P.torusPoint r))).symm
    refine (AlgHom.congr_fun hr f).symm.trans ?_
    exact (congrArg (AddMonoidAlgebra.lift k k X r) hf).trans (map_zero _)
  let j : AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k M :=
    AlgHom.liftOfSurjective t P.torus_surjective i' hk
  have hj : j.comp t = i' := AlgHom.liftOfSurjective_comp t P.torus_surjective i' hk
  have hs : Function.Surjective t := P.torus_surjective
  let j' : AddMonoidAlgebra k X →ₐc[k] AddMonoidAlgebra k M := .ofAlgHom j
    ((AlgHom.cancel_right hs).1 <| AlgHom.ext fun a => by
      refine (congrArg (Coalgebra.counit (R := k)) (AlgHom.congr_fun hj a)).trans ?_
      exact (CoalgHomClass.counit_comp_apply i a).trans
        (CoalgHomClass.counit_comp_apply P.torus a).symm)
    ((AlgHom.cancel_right hs).1 <| AlgHom.ext fun a => by
      refine (congrArg (Algebra.TensorProduct.map j j)
        (CoalgHomClass.map_comp_comul_apply P.torus a).symm).trans ?_
      refine (AlgHom.congr_fun (Algebra.TensorProduct.map_comp j t j t).symm
        (Coalgebra.comul a)).trans ?_
      rw [hj]
      exact (CoalgHomClass.map_comp_comul_apply i a).trans
        (congrArg Coalgebra.comul (AlgHom.congr_fun hj a)).symm)
  let p := AddMonoidAlgebra.mapDomainOfBialgHom j'
  have hp : (AddMonoidAlgebra.mapDomainBialgHom k p).comp P.torus = i := by
    rw [AddMonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom]
    exact BialgHom.ext fun a => AlgHom.congr_fun hj a
  refine ⟨p, hp, fun α hα => ?_⟩
  by_contra h
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) h
  obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).1 hα.2
  refine hl (((smul_eq_zero.1 ?_).resolve_right hξ0).trans (map_zero l).symm)
  rw [← lie_map_eq_zero hi (torusLie (BialgHom.id k _) l) ξ, map_torusLie_eq, BialgHom.id_comp,
    ← hp, torusLie_mapDomainBialgHom_comp]
  exact (P.mem_weightSpace_iff_forall_lie.1 hξ (l.comp p)).symm

end Centre

section Isogeny

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X} {φ ψ : H →ₐc[k] H} {f g : X →+ X}

/-- Isogenies with inverse maps of characters are inverse. -/
theorem IsIsogeny.comp_eq_id (hH : IsReductive k H) (h : IsIsogeny P P φ f) (h' : IsIsogeny P P ψ g)
    (hfg : f.comp g = .id X) : φ.comp ψ = .id k H := by
  have : Algebra.Smooth k H := hH.1
  have ht : P.torus.comp (φ.comp ψ) = P.torus.comp (.id k H) := BialgHom.ext fun a => by
    change P.torus (φ (ψ a)) = P.torus a
    rw [h.torus_apply, h'.torus_apply, AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, hfg,
      AddMonoidAlgebra.mapDomainBialgHom_id]
    rfl
  refine bialgHom_ext_pinning hH (P := P) (fun l => ?_) fun α _ => PointDerivation.ext fun a => ?_
  · rw [map_torusLie_eq, map_torusLie_eq, ht]
  · have e := (h.rootVector_apply (g α) (ψ a)).trans (h'.rootVector_apply α a)
    rwa [← AddMonoidHom.comp_apply, hfg] at e

end Isogeny

section Factors

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂]

/-- An element of a product of two groups is the product of its two parts. -/
theorem map_leftFactor_rightFactor_comul (x : H₁ ⊗[k] H₂) :
    TensorProduct.map (leftFactor k H₁ H₂).toCoalgHom.toLinearMap
      (rightFactor k H₁ H₂).toCoalgHom.toLinearMap (Coalgebra.comul x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    have key (s : H₁ ⊗[k] H₁) (t : H₂ ⊗[k] H₂) :
        TensorProduct.map (leftFactor k H₁ H₂).toCoalgHom.toLinearMap
          (rightFactor k H₁ H₂).toCoalgHom.toLinearMap
          (AlgebraTensorModule.tensorTensorTensorComm k k k k H₁ H₁ H₂ H₂ (s ⊗ₜ t)) =
        TensorProduct.rid k H₁ ((Coalgebra.counit (R := k)).lTensor H₁ s) ⊗ₜ
          TensorProduct.lid k H₂ ((Coalgebra.counit (R := k)).rTensor H₂ t) := by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a₁ a₂ =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | tmul b₁ b₂ =>
          change leftFactor k H₁ H₂ (a₁ ⊗ₜ b₁) ⊗ₜ[k] rightFactor k H₁ H₂ (a₂ ⊗ₜ b₂) = _
          rw [leftFactor_tmul, rightFactor_tmul]
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.rid_tmul,
            TensorProduct.lid_tmul, TensorProduct.smul_tmul_smul, mul_comm]
    exact (key _ _).trans (by simp)

end Factors

section Torus

variable {k H₁ H₂ X₁ X₂ X : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁]
  [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {P : Pinning k (H₁ ⊗[k] H₂) X}
  {j₁ : X₁ →+ X} {j₂ : X₂ →+ X} (h : IsProduct P₁ P₂ P j₁ j₂) (x : H₁ ⊗[k] H₂)

include h

/-- The torus of the first factor of a product. -/
theorem IsProduct.torus_leftFactor {f : X →+ X₁} (hf₁ : f.comp j₁ = .id _) (hf₂ : f.comp j₂ = 0) :
    P₁.torus (leftFactor k H₁ H₂ x) = AddMonoidAlgebra.mapDomainBialgHom k f (P.torus x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [leftFactor_tmul, h.torus_tmul, map_mul, map_smul,
      AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom,
      AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, hf₁, hf₂, mapDomainBialgHom_zero,
      CoalgHomClass.counit_comp_apply, mul_comm, ← Algebra.smul_def]
    simp

/-- The torus of the second factor of a product. -/
theorem IsProduct.torus_rightFactor {f : X →+ X₂} (hf₁ : f.comp j₁ = 0) (hf₂ : f.comp j₂ = .id _) :
    P₂.torus (rightFactor k H₁ H₂ x) = AddMonoidAlgebra.mapDomainBialgHom k f (P.torus x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [rightFactor_tmul, h.torus_tmul, map_mul, map_smul,
      AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom,
      AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, hf₁, hf₂, mapDomainBialgHom_zero,
      CoalgHomClass.counit_comp_apply, ← Algebra.smul_def]
    simp

end Torus

section Shear

variable {L X : Type*} [AddCommGroup L] [AddCommGroup X]

/-- The **shear** of a sum of two groups by a map between them. -/
def shear (κ : L →+ X) : L × X →+ L × X :=
  (AddMonoidHom.fst L X).prod (AddMonoidHom.snd L X + κ.comp (AddMonoidHom.fst L X))

/-- Shears by opposite maps are inverse. -/
theorem shear_comp_shear {κ κ' : L →+ X} (h : κ + κ' = 0) :
    (shear κ).comp (shear κ') = .id _ := by
  refine AddMonoidHom.ext fun x => Prod.ext rfl ?_
  change x.2 + κ' x.1 + κ x.1 = x.2
  rw [add_assoc, add_comm (κ' x.1), ← AddMonoidHom.add_apply, h, AddMonoidHom.zero_apply, add_zero]

/-- Shears are bijective. -/
theorem bijective_shear (κ : L →+ X) : Function.Bijective (shear κ) :=
  Function.bijective_iff_has_inverse.2 ⟨shear (-κ),
    DFunLike.congr_fun (shear_comp_shear (neg_add_cancel κ)),
    DFunLike.congr_fun (shear_comp_shear (add_neg_cancel κ))⟩

end Shear

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H Hd L X : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  {Pd : Pinning k Hd (Module.Dual ℤ X)} {T : Pinning k (AddMonoidAlgebra k L) L}
  {Td : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ L)) (Module.Dual ℤ L)}
  {Q : Pinning k (AddMonoidAlgebra k L ⊗[k] H) (L × X)}
  {Qd : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ L) ⊗[k] Hd) (Module.Dual ℤ (L × X))}

/-- **Shears of a product with a torus** by a character of the other factor. -/
theorem exists_isIsogeny_shear (hH : IsReductive k H) (hT : Function.Injective T.torus)
    (hQ : IsProduct T P Q (.inl _ _) (.inr _ _)) {κ : L →+ X}
    (hκ : ∀ α ∈ P.simpleRoots, ∃ c, P.IsCoroot α c ∧ c.comp κ = 0) :
    ∃ φ, IsIsogeny Q Q φ (shear κ) := by
  have : Algebra.Smooth k H := hH.1
  have := connectedSpace_addMonoidAlgebra k L
  have := finiteType_addMonoidAlgebra k L
  obtain ⟨hr, _⟩ := isReductive_tensorProduct (isReductive_addMonoidAlgebra k L) hH
  have : Algebra.Smooth k (AddMonoidAlgebra k L ⊗[k] H) := hr.1
  have hs : Q.simpleRoots = AddMonoidHom.inr L X '' P.simpleRoots := by
    rw [hQ.simpleRoots_eq, Set.subset_eq_empty ((T.simpleRoots_subset.trans
      T.positiveRoots_subset).trans (BorelTorus.roots_eq_empty_of_injective hT).subset) rfl,
      Set.image_empty, Set.empty_union]
  have hf (x : X) : shear κ (AddMonoidHom.inr L X x) = AddMonoidHom.inr L X x := by
    simp [shear]
  refine exists_isIsogeny hr hr (bijective_shear κ).1 ?_ ?_ ?_
  · rw [AddMonoidHom.range_eq_top.2 (bijective_shear κ).2]
    infer_instance
  · rw [hs, Set.image_image]
    exact Set.image_congr fun x _ => hf x
  · rw [hs]
    rintro _ ⟨α, hα, rfl⟩ c hc
    obtain ⟨c₁, hc₁, h₀⟩ := hκ α hα
    rw [hf] at hc
    have h₁ := hQ.isCoroot_right hc₁ (c' := c₁.comp (AddMonoidHom.snd _ _)) (by ext; simp)
      (by ext; simp)
    obtain rfl := hc.unique Q.toBorelTorus h₁
    convert h₁ using 1
    refine AddMonoidHom.ext fun x => ?_
    have h := DFunLike.congr_fun h₀ x.1
    change c₁ (κ x.1) = 0 at h
    change c₁ (x.2 + κ x.1) = c₁ x.2
    rw [map_add, h, add_zero]

/-- **Central tori of the dual group.**  The product with the elements of a central torus of the
dual group comes from an automorphism of the product of the group with the dual torus. -/
theorem exists_isIsogeny_mulCentral (hH : IsReductive k H) (hHd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (hT : Function.Injective T.torus) (hTd : Td.torus = .id k _)
    (hQ : IsProduct T P Q (.inl _ _) (.inr _ _))
    (hQd : IsProduct Td Pd Qd (LinearMap.fst ℤ L X).dualMap.toAddMonoidHom
      (LinearMap.snd ℤ L X).dualMap.toAddMonoidHom)
    {i : Hd →ₐc[k] AddMonoidAlgebra k (Module.Dual ℤ L)}
    (hc : ∀ (R : CommAlgCat.{u} k) (z : Points k _ R) (g : Points k Hd R),
      Commute (DerivedGeometry.pointsPrecomp i R z) g) :
    ∃ (φ : AddMonoidAlgebra k L ⊗[k] H →ₐc[k] AddMonoidAlgebra k L ⊗[k] H) (f : L × X →+ L × X)
      (φd : AddMonoidAlgebra k (Module.Dual ℤ L) ⊗[k] Hd →ₐc[k]
        AddMonoidAlgebra k (Module.Dual ℤ L) ⊗[k] Hd),
      IsIsogeny Q Q φ f ∧ IsIsogeny Qd Qd φd f.toIntLinearMap.dualMap.toAddMonoidHom ∧
        Function.Bijective φ ∧ Function.Bijective φd ∧
          φd.comp (FDComod.includeRightBialgHom k _ Hd) = mulCentral hc := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.Smooth k Hd := hHd.1
  have := connectedSpace_addMonoidAlgebra k L
  have := finiteType_addMonoidAlgebra k L
  have := connectedSpace_addMonoidAlgebra k (Module.Dual ℤ L)
  have := finiteType_addMonoidAlgebra k (Module.Dual ℤ L)
  have hTr := isReductive_addMonoidAlgebra k L
  have hTdr := isReductive_addMonoidAlgebra k (Module.Dual ℤ L)
  obtain ⟨hr, _⟩ := isReductive_tensorProduct hTr hH
  obtain ⟨hrd, _⟩ := isReductive_tensorProduct hTdr hHd
  have hTd' : Function.Injective Td.torus := hTd ▸ Function.injective_id
  have hQdual := hQ.isDual hTr hH hTdr hHd (isDual_of_injective hT hTd') hdual hQd
  obtain ⟨p, hpi, hp⟩ := exists_mapDomain_comp_torus hHd Pd.toBorelTorus
    (i := i) fun _ _ _ φ h => (commute_toConv_comp hc φ h.ofConv).eq.symm
  let κ : L →+ X := ((Module.evalEquiv ℤ X).symm.toLinearMap ∘ₗ
    p.toIntLinearMap.flip).toAddMonoidHom
  have hκ (l : L) (ξ : Module.Dual ℤ X) : ξ (κ l) = p ξ l :=
    Module.apply_evalEquiv_symm_apply ..
  have hκ₀ : ∀ α ∈ P.simpleRoots, ∃ c, P.IsCoroot α c ∧ c.comp κ = 0 := by
    obtain ⟨ι, _, R, b, hR, hb, hbd⟩ := hdual
    rw [← hb.image_support]
    rintro _ ⟨i, -, rfl⟩
    refine ⟨_, hb.isCoroot i, AddMonoidHom.ext fun l => ?_⟩
    change R.toLinearMap (κ l) (R.coroot i) = 0
    rw [hR, hκ, hp (R.coroot i) (hbd.range_root.subset ⟨i, rfl⟩), LinearMap.zero_apply]
  obtain ⟨φ, hφ⟩ := exists_isIsogeny_shear hH hT hQ hκ₀
  obtain ⟨ψ, hψ⟩ := exists_isIsogeny_shear (κ := -κ) hH hT hQ fun α hα =>
    (hκ₀ α hα).imp fun c hc => ⟨hc.1, by rw [AddMonoidHom.comp_neg, hc.2, neg_zero]⟩
  obtain ⟨φd, hφd⟩ := hφ.exists_dual hr hr hQdual hQdual hrd hrd
  obtain ⟨ψd, hψd⟩ := hψ.exists_dual hr hr hQdual hQdual hrd hrd
  have h₁ := shear_comp_shear (add_neg_cancel κ)
  have h₂ := shear_comp_shear (neg_add_cancel κ)
  have hd₁ := hφd.comp_eq_id hrd hψd <| AddMonoidHom.ext fun ξ => LinearMap.ext fun x =>
    congrArg ξ (DFunLike.congr_fun h₂ x)
  have hd₂ := hψd.comp_eq_id hrd hφd <| AddMonoidHom.ext fun ξ => LinearMap.ext fun x =>
    congrArg ξ (DFunLike.congr_fun h₁ x)
  refine ⟨φ, _, φd, hφ, hφd, Function.bijective_iff_has_inverse.2
    ⟨ψ, DFunLike.congr_fun (hψ.comp_eq_id hr hφ h₂), DFunLike.congr_fun (hφ.comp_eq_id hr hψ h₁)⟩,
      Function.bijective_iff_has_inverse.2
        ⟨ψd, DFunLike.congr_fun hd₂, DFunLike.congr_fun hd₁⟩, BialgHom.ext fun b => ?_⟩
  have ht (b : Hd) : Qd.torus (φd (1 ⊗ₜ b)) = AddMonoidAlgebra.mapDomainBialgHom k
      ((shear κ).toIntLinearMap.dualMap ∘ₗ (LinearMap.snd ℤ L X).dualMap).toAddMonoidHom
        (Pd.torus b) := by
    rw [hφd.torus_apply, hQd.torus_tmul, map_one, map_one, one_mul,
      AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    rfl
  have hA (b : Hd) : leftFactor k _ _ (φd (1 ⊗ₜ b)) = i b := by
    have h := hQd.torus_leftFactor (φd (1 ⊗ₜ b))
      (f := (LinearMap.inl ℤ L X).dualMap.toAddMonoidHom) rfl
      (AddMonoidHom.ext fun ξ => LinearMap.ext fun l => map_zero ξ)
    rw [hTd, ht, AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom] at h
    refine h.trans ((congrArg (fun f => AddMonoidAlgebra.mapDomainBialgHom k f (Pd.torus b))
      (AddMonoidHom.ext fun ξ => LinearMap.ext fun l => ?_)).trans (BialgHom.congr_fun hpi b))
    change ξ (0 + κ l) = p ξ l
    rw [zero_add, hκ]
  let β := φd.comp (FDComod.includeRightBialgHom k (AddMonoidAlgebra k (Module.Dual ℤ L)) Hd)
  have hB : (rightFactor k _ Hd).comp β = .id k Hd := by
    refine bialgHom_ext_pinning hHd (P := Pd) (fun l => ?_) fun α hα =>
      PointDerivation.ext fun b => ?_
    · rw [map_torusLie_eq, map_torusLie_eq]
      congr 1
      refine BialgHom.ext fun b => ?_
      have h := hQd.torus_rightFactor (φd (1 ⊗ₜ b))
        (f := (LinearMap.inr ℤ L X).dualMap.toAddMonoidHom)
        (AddMonoidHom.ext fun ξ => LinearMap.ext fun l => map_zero ξ) rfl
      rw [ht, AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom] at h
      refine h.trans (((congrArg (fun f => AddMonoidAlgebra.mapDomainBialgHom k f (Pd.torus b))
        (AddMonoidHom.ext fun ξ => LinearMap.ext fun x => ?_)).trans
          (BialgHom.congr_fun AddMonoidAlgebra.mapDomainBialgHom_id (Pd.torus b))))
      change ξ (x + κ 0) = ξ x
      rw [map_zero, add_zero]
    · have h := hφd.rootVector_apply ((LinearMap.snd ℤ L X).dualMap α) (1 ⊗ₜ b)
      have hα' : (shear κ).toIntLinearMap.dualMap ((LinearMap.snd ℤ L X).dualMap α) =
          (LinearMap.snd ℤ L X).dualMap α := LinearMap.ext fun x => by
        change α (x.2 + κ x.1) = α x.2
        rw [map_add, hκ, hp α (Pd.positiveRoots_subset (Pd.simpleRoots_subset hα)),
          LinearMap.zero_apply, add_zero]
      refine Eq.trans ?_ ((congrArg (fun α => PointDerivation.toForm k _ (Qd.rootVector α)
        (φd (1 ⊗ₜ b))) hα').symm.trans (h.trans ?_))
      · exact (congrArg (fun ξ => PointDerivation.toForm k _ ξ (φd (1 ⊗ₜ b)))
          (hQd.rootVector_right_eq α)).symm
      · exact (hQd.rootVector_right α 1 b).trans (by rw [Bialgebra.counit_one, one_mul]; rfl)
  have key (t : Hd ⊗[k] Hd) : TensorProduct.map (leftFactor k _ Hd).toCoalgHom.toLinearMap
      (rightFactor k (AddMonoidAlgebra k (Module.Dual ℤ L)) Hd).toCoalgHom.toLinearMap
        (TensorProduct.map β.toCoalgHom.toLinearMap β.toCoalgHom.toLinearMap t) =
      (i : Hd →ₗ[k] _).rTensor Hd t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a c => exact congrArg₂ (· ⊗ₜ ·) (hA a) (BialgHom.congr_fun hB c)
  rw [mulCentral_apply, ← key]
  exact (map_leftFactor_rightFactor_comul (β b)).symm.trans
    (congrArg _ (CoalgHomClass.map_comp_comul_apply β b).symm)

end MainEquivalence

end
