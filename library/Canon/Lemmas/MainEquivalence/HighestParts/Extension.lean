import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeDegrees
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.MainEquivalence.HighestPart
import Canon.MainEquivalence.ParabolicStack

/-!
# Maps between highest parts extend

Let all weights of a representation of a connected group under a one-parameter group be at most `0`.
The vectors of weight `0` are a representation of the centraliser. Each of its subrepresentations is
the part of weight `0` of a representation of the group, since the part of the Lie algebra of
positive weight kills it. Applied to graphs, this extends the maps between highest parts, as the
representations of a reductive group are semisimple.

## Main results

* `MainEquivalence.exists_stable_inf_le`: subrepresentations with a given part of weight `0`.
* `MainEquivalence.IsLeviDatum.exists_act_eq`: the centraliser acts through the Levi subgroup.
* `MainEquivalence.HighestPart.full`: maps between highest parts extend.
-/

noncomputable section

universe u

open CategoryTheory FDComod HopfAlgebra SatakeTheory.Parabolic SatakeCategory TensorProduct

namespace MainEquivalence

attribute [local instance 100] LieRing.ofAssociativeRing

section Weights

variable {k K : Type u} [Field k] [CharZero k] [CommRing K] [HopfAlgebra k K]
  [Algebra.FiniteType k K] {ψ : K →ₐc[k] AddMonoidAlgebra k ℤ} {M : FDComod k K}

/-- The weight spaces of a one-parameter group in the Lie algebra are eigenspaces. -/
theorem mem_weightSpace_adjoint_iff {n : ℤ} {ξ : PointDerivation k K} :
    ξ ∈ weightSpace ψ (adjointComodule k K) n ↔ ∀ m : ℤ →+ k, ⁅torusLie ψ m, ξ⁆ = m n • ξ :=
  ⟨fun h m => lieAction_adjointComodule (torusLie ψ m) ξ ▸
      lieAction_torusLie_of_mem (adjointComodule k K) h m,
    fun h => mem_weightSpace_of_forall_torusLie (adjointComodule k K) fun m =>
      (lieAction_adjointComodule (torusLie ψ m) ξ).trans (h m)⟩

/-- A weight vector of the Lie algebra shifts the weights by its own weight. -/
theorem lieAction_mem_weightSpace {n w : ℤ} {ξ : PointDerivation k K}
    (hξ : ξ ∈ weightSpace ψ (adjointComodule k K) n) {x : M} (hx : x ∈ weightSpace ψ M w) :
    M.lieAction ξ x ∈ weightSpace ψ M (w + n) :=
  M.mem_weightSpace_of_forall_torusLie fun m => by
    rw [TriangularFrame.lieAction_torusLie_apply M m (mem_weightSpace_adjoint_iff.1 hξ m) hx,
      map_add]

/-- If all weights are at most `0`, a subspace of the part of weight `0` that is stable under the
centraliser is the part of weight `0` of a subrepresentation. -/
theorem exists_stable_inf_le [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum K)]
    (hM : ∀ n, 0 < n → weightSpace ψ M n = ⊥) {C : Submodule k M} (hC : C ≤ weightSpace ψ M 0)
    (hst : ∀ ξ ∈ weightSpace ψ (adjointComodule k K) 0, ∀ x ∈ C, M.lieAction ξ x ∈ C) :
    ∃ U : Submodule k M, C ≤ U ∧ (∀ θ : K →ₗ[k] k, ∀ x ∈ U, act θ M x ∈ U) ∧
      U ⊓ weightSpace ψ M 0 ≤ C := by
  classical
  let P : Submodule k M → Prop := fun S => C ≤ S ∧ ∀ n ≤ 0,
    ∀ ξ ∈ weightSpace ψ (adjointComodule k K) n, ∀ x ∈ S, M.lieAction ξ x ∈ S
  obtain ⟨U, hU, hUS⟩ : ∃ U, P U ∧ ∀ S, P S → U ≤ S :=
    ⟨sInf {S | P S}, ⟨le_sInf fun S hS => hS.1, fun n hn ξ hξ x hx => Submodule.mem_sInf.2
      fun S hS => hS.2 n hn ξ hξ x (Submodule.mem_sInf.1 hx S hS)⟩, fun S hS => sInf_le hS⟩
  refine ⟨U, hU.1, fun θ x hx => act_mem_of_forall_lieAction (fun ξ x hx => ?_) θ hx, ?_⟩
  · obtain ⟨f, hf, rfl⟩ : ∃ f : ℤ →₀ PointDerivation k K,
        (∀ n, f n ∈ weightSpace ψ (adjointComodule k K) n) ∧ (f.sum fun _ m => m) = ξ :=
      exists_finsupp_weight ψ (adjointComodule k K) ξ
    rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine sum_mem fun n _ => ?_
    rcases le_or_gt n 0 with hn | hn
    · exact hU.2 n hn _ (hf n) x hx
    let S : Submodule k M := U ⊓ ⨅ (n : ℤ) (_ : 0 < n)
      (ξ : weightSpace ψ (adjointComodule k K) n), U.comap (M.lieAction ξ.1)
    have hS (x) : x ∈ S ↔ x ∈ U ∧ ∀ n, 0 < n → ∀ ξ ∈ weightSpace ψ (adjointComodule k K) n,
        M.lieAction ξ x ∈ U := by
      simp [S]
    refine ((hS x).1 (hUS S ⟨fun c hc => (hS c).2 ⟨hU.1 hc, fun n hn ξ hξ => ?_⟩,
      fun w hw (η : PointDerivation k K) hη x hx => (hS _).2 ⟨hU.2 w hw η hη x ((hS x).1 hx).1,
        fun n hn (ξ : PointDerivation k K) hξ => ?_⟩⟩ hx)).2 n hn _ (hf n)
    · have h := lieAction_mem_weightSpace hξ (hC hc)
      rw [zero_add, hM n hn] at h
      exact (Submodule.mem_bot k).1 h ▸ zero_mem _
    · have h := TriangularFrame.lieAction_lie_apply M ξ η x
      have hξη : ⁅ξ, η⁆ ∈ weightSpace ψ (adjointComodule k K) (w + n) :=
        lieAction_adjointComodule ξ η ▸ lieAction_mem_weightSpace hξ hη
      rw [eq_sub_iff_add_eq] at h
      rw [← h]
      refine add_mem ?_ (hU.2 w hw η hη _ (((hS x).1 hx).2 n hn ξ hξ))
      rcases le_or_gt (w + n) 0 with hnw | hnw
      · exact hU.2 _ hnw _ hξη x ((hS x).1 hx).1
      · exact ((hS x).1 hx).2 _ hnw _ hξη
  · rintro x ⟨hx, hx0⟩
    have hP : P (C.comap (act (weightFunctional ψ 0) M)) := by
      refine ⟨fun c hc => ?_, fun w hw ξ hξ x hx => ?_⟩
      · rwa [Submodule.mem_comap, act_weightFunctional_eq ψ M (hC hc), if_pos rfl]
      obtain ⟨f, hf, rfl⟩ := exists_finsupp_weight ψ M x
      rw [Submodule.mem_comap, Finsupp.sum, map_sum] at hx
      have h : ∀ n ∈ f.support, act (weightFunctional ψ 0) M (M.lieAction ξ (f n)) =
          if w = 0 then M.lieAction ξ (act (weightFunctional ψ 0) M (f n)) else 0 := fun n hn => by
        have hn' : n ≤ 0 := le_of_not_gt fun h => Finsupp.mem_support_iff.1 hn
          ((Submodule.mem_bot k).1 (hM n h ▸ hf n))
        rw [act_weightFunctional_eq ψ M (lieAction_mem_weightSpace hξ (hf n)),
          act_weightFunctional_eq ψ M (hf n)]
        split_ifs <;> first | rfl | omega | simp
      rw [Submodule.mem_comap, Finsupp.sum, map_sum, map_sum, Finset.sum_congr rfl h]
      split_ifs with hw0
      · subst hw0
        rw [← map_sum]
        exact hst ξ hξ _ hx
      · simp
    have h := hUS _ hP hx
    rwa [Submodule.mem_comap, act_weightFunctional_eq ψ M hx0, if_pos rfl] at h

end Weights

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Level

variable (ψ : H →ₐc[k] AddMonoidAlgebra k ℤ)

/-- The one-parameter group `(ψ t, t⁻¹)`, on functions. -/
theorem levelCocharacter_tmul_single (a : H) (n : ℤ) :
    levelCocharacter ψ (a ⊗ₜ .single n 1) = ψ a * .single (-n) 1 := by
  have h (n : ℤ) : (((⟨.single 1 1, AddMonoidAlgebra.isGroupLikeElem_single_one 1⟩ :
      GroupLike k (AddMonoidAlgebra k ℤ)) ^ n : GroupLike k _) : AddMonoidAlgebra k ℤ) =
        .single n 1 := by
    cases n with
    | ofNat n => simp
    | negSucc n =>
      rw [zpow_negSucc, GroupLike.val_inv, GroupLike.val_pow]
      simp [Int.negSucc_eq]
  change ψ a * groupLikeHom _ _ = _
  rw [groupLikeHom_single, inv_zpow', h]

/-- The first component of the tangent vectors of `(ψ t, t⁻¹)`. -/
theorem map_includeLeft_torusLie (m : ℤ →+ k) :
    PointDerivation.map (includeLeftBialgHom k H (AddMonoidAlgebra k ℤ))
      (torusLie (levelCocharacter ψ) m) = torusLie ψ m :=
  PointDerivation.ext fun a => congrArg (characterForm m) <|
    (levelCocharacter_tmul_single ψ a 0).trans (mul_one _)

/-- The second component of the tangent vectors of `(ψ t, t⁻¹)`. -/
theorem map_includeRight_torusLie (m : ℤ →+ k) :
    PointDerivation.map (includeRightBialgHom k H (AddMonoidAlgebra k ℤ))
      (torusLie (levelCocharacter ψ) m) = -torusLie (BialgHom.id k (AddMonoidAlgebra k ℤ)) m := by
  refine PointDerivation.ext fun a => LinearMap.congr_fun
    (AddMonoidAlgebra.lhom_ext' fun n => LinearMap.ext_ring ?_) a
  change characterForm m (levelCocharacter ψ (1 ⊗ₜ .single n 1)) = _
  rw [levelCocharacter_tmul_single, map_one, one_mul, map_neg]
  refine (characterForm_single m (-n) 1).trans (Eq.trans ?_ (congrArg Neg.neg
    (characterForm_single m n 1).symm))
  rw [map_neg, mul_neg]

end Level

variable [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {A L : Type u}
  [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L] {π : H →ₐc[k] A} {ι : A →ₐc[k] L}
  {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}

/-- The subgroup of the pairs `(j p, 1)`, on functions. -/
theorem toLinearMap_graphHom_one (j : H →ₐc[k] L) : (graphHom j 1).toCoalgHom.toLinearMap =
    j.toCoalgHom.toLinearMap ∘ₗ
      (leftFactor k H (AddMonoidAlgebra k ℤ)).toCoalgHom.toLinearMap := by
  refine TensorProduct.ext (LinearMap.ext fun a => AddMonoidAlgebra.lhom_ext' fun n =>
    LinearMap.ext_ring ?_)
  change j a * groupLikeHom _ (.single n 1) =
    j (Coalgebra.counit (R := k) (AddMonoidAlgebra.single n (1 : k)) • a)
  rw [groupLikeHom_single, inv_one, one_zpow, AddMonoidAlgebra.counit_single]
  simp

variable [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X]

/-- The centraliser of a one-parameter group in the Lie algebra is the Lie algebra of the
centraliser. -/
theorem mem_idealLie_fixedIdeal_of_mem_weightSpace {ξ : PointDerivation k H}
    (hξ : ξ ∈ weightSpace ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)
      (adjointComodule k H) 0) : ξ ∈ idealLie k (fixedIdeal (innerAction φ) l) := by
  classical
  refine (mem_idealLie_fixedIdeal _ _).2 fun x hx a ha => ?_
  obtain ⟨f, hf, hs⟩ := exists_finsupp_weight φ (adjointComodule k H) ξ
  have h := (act_weightFunctional_eq _ _ hξ 0).trans (if_pos rfl)
  rw [← hs, Finsupp.sum, map_sum] at h
  rw [← hs]
  refine (congrArg (PointDerivation.toForm k H · a) h.symm).trans ?_
  refine (map_sum ((LinearMap.applyₗ a : (H →ₗ[k] k) →ₗ[k] k) ∘ₗ PointDerivation.toForm k H) _
    _).trans (Finset.sum_eq_zero fun χ _ => ?_)
  rw [act_weightFunctional_eq _ _ (mem_weightSpace_comp (hf χ))]
  split_ifs with hχ
  · exact toForm_eq_zero_of_weight (mem_weightSpace_adjointComodule_iff.1 (hf χ))
      (by rintro rfl; exact hx hχ) ha
  · exact map_zero _

/-- On highest parts the Lie algebra of the centraliser acts through the Levi subgroup. -/
theorem IsLeviDatum.exists_act_eq (hD : IsLeviDatum φ l π ι ρ ζ)
    [Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ)]
    {ξ : PointDerivation k (H ⊗[k] AddMonoidAlgebra k ℤ)}
    (hξ : ξ ∈ weightSpace (levelCocharacter ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ))
      (adjointComodule k _) 0) :
    ∃ θ : L →ₗ[k] k, ∀ M : FDComod k (H ⊗[k] AddMonoidAlgebra k ℤ),
      ∀ x ∈ weightSpace (levelCocharacter ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)) M 0,
        M.lieAction ξ x = act θ ((corestrict (graphHom (ι.comp π) 1).toCoalgHom).obj M) x := by
  set ψ := (AddMonoidAlgebra.mapDomainBialgHom k l).comp φ
  obtain ⟨m, hm⟩ : PointDerivation.map (includeRightBialgHom k H (AddMonoidAlgebra k ℤ)) ξ ∈
      LinearMap.range (torusLieHom (BialgHom.id k (AddMonoidAlgebra k ℤ))) := by
    rw [range_torusLieHom]
    exact ⟨PointDerivation.map (includeRightBialgHom k H (AddMonoidAlgebra k ℤ)) ξ,
      PointDerivation.ext fun _ => rfl⟩
  let η := PointDerivation.map (includeLeftBialgHom k H (AddMonoidAlgebra k ℤ)) ξ + torusLie ψ m
  have hη : ξ + torusLie (levelCocharacter ψ) m = lieLeft η := by
    have h : PointDerivation.map (includeRightBialgHom k H (AddMonoidAlgebra k ℤ))
        (ξ + torusLie (levelCocharacter ψ) m) = 0 := by
      rw [map_add, map_includeRight_torusLie, ← hm, torusLieHom_apply, add_neg_cancel]
    rw [eq_lieLeft_add_lieRight (_ + _), h, map_zero, add_zero, map_add, map_includeLeft_torusLie]
  have hψ (m : ℤ →+ k) : torusLie ψ m = torusLie φ (m.comp l) := PointDerivation.ext fun a => by
    change characterForm m (AddMonoidAlgebra.mapDomainBialgHom k l (φ a)) =
      characterForm (m.comp l) (φ a)
    induction φ a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | single x r =>
      exact (congrArg _ AddMonoidAlgebra.mapDomain_single).trans <|
        (characterForm_single m (l x) r).trans (characterForm_single (m.comp l) x r).symm
  have h₁ : η ∈ idealLie k (fixedIdeal (innerAction φ) l) :=
    mem_idealLie_fixedIdeal_of_mem_weightSpace <| mem_weightSpace_adjoint_iff.2 fun m' => by
      rw [lie_add, hψ m', hψ m, lie_torusLie_torusLie, add_zero, ← hψ, ← map_includeLeft_torusLie,
        ← LieHom.map_lie, mem_weightSpace_adjoint_iff.1 hξ, map_zero, zero_smul, zero_smul,
        map_zero]
  obtain ⟨θ, hθ⟩ : PointDerivation.toForm k H η ∈
      LinearMap.range (LinearMap.dualMap (ι.comp π).toCoalgHom.toLinearMap) := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun a ha => h₁ a (hD.ker_comp_eq.le ha)
  refine ⟨θ, fun M x hx => ?_⟩
  have h₂ := lieAction_torusLie_of_mem M hx m
  rw [map_zero, zero_smul] at h₂
  refine (add_zero _).symm.trans ?_
  rw [← h₂, ← LinearMap.add_apply, ← map_add, hη, lieAction_apply]
  refine Eq.trans ?_ (LinearMap.congr_fun (act_corestrictObj _ _ _).symm x)
  rw [toLinearMap_graphHom_one, ← LinearMap.comp_assoc]
  exact congrArg (fun e => act (e ∘ₗ _) M x) hθ.symm

attribute [local instance] actModule

/-- **Maps between highest parts extend** to the representations of a reductive group. -/
theorem HighestPart.full [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (hD : IsLeviDatum φ l π ι ρ ζ)
    (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (ι.comp π)) :
    D.functor.Full := by
  let ψ := (AddMonoidAlgebra.mapDomainBialgHom k l).comp φ
  obtain ⟨hK, _⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := H) inferInstance inferInstance
  refine ⟨fun {V W} f => ?_⟩
  let E := corestrict (graphHom (ι.comp π) 1).toCoalgHom
  let M := prod V.obj W.obj
  let i := Hom.toLinearMap (D.incl.app V)
  let q : D.functor.obj V ⟶ E.obj M :=
    D.incl.app V ≫ E.map (prodInl V.obj W.obj) + f ≫ D.incl.app W ≫ E.map (prodInr V.obj W.obj)
  have hq (y) : Hom.toLinearMap q y =
      (i y, Hom.toLinearMap (D.incl.app W) (Hom.toLinearMap f y)) :=
    Prod.ext (add_zero _) (zero_add _)
  have hM (n : ℤ) (hn : 0 < n) : weightSpace (levelCocharacter ψ) M n = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => Prod.ext
      ((Submodule.mem_bot k).1 (V.property n hn ▸ map_mem_weightSpace _ (prodFst V.obj W.obj) hx))
      ((Submodule.mem_bot k).1 (W.property n hn ▸ map_mem_weightSpace _ (prodSnd V.obj W.obj) hx))
  have hi (y) : i y ∈ weightSpace (levelCocharacter ψ) V.obj 0 := (D.range_eq V).le ⟨y, rfl⟩
  have hC : LinearMap.range (Hom.toLinearMap q) ≤ weightSpace (levelCocharacter ψ) M 0 := by
    rintro _ ⟨y, rfl⟩
    exact add_mem (map_mem_weightSpace _ (prodInl V.obj W.obj) (hi y))
      (map_mem_weightSpace _ (prodInr V.obj W.obj) ((D.range_eq W).le ⟨_, rfl⟩))
  obtain ⟨U, hCU, hU, hUC⟩ := exists_stable_inf_le hM hC <| by
    rintro ξ hξ _ ⟨y, rfl⟩
    obtain ⟨θ, hθ⟩ := hD.exists_act_eq hξ
    rw [hθ M _ (hC ⟨y, rfl⟩)]
    exact ⟨act θ _ y, LinearMap.congr_fun (act_comm θ q) y⟩
  let S := actSubmodule M U hU
  have := (isSemisimpleModule_iff_isActSemisimple M).2 (hK.isActSemisimple M)
  have := (isSemisimpleModule_iff_isActSemisimple V.obj).2 (hK.isActSemisimple _)
  let p := actLinearMapOfHom (prodFst V.obj W.obj) ∘ₗ S.subtype
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property p.rangeRestrict p.surjective_rangeRestrict
    LinearMap.id
  obtain ⟨F, hF⟩ := IsSemisimpleModule.extension_property (LinearMap.range p).subtype
    Subtype.val_injective (actLinearMapOfHom (prodSnd V.obj W.obj) ∘ₗ S.subtype ∘ₗ s)
  refine ⟨ObjectProperty.homMk (homOfActLinearMap F),
    hom_ext (LinearMap.ext fun y => D.injective W ?_)⟩
  refine (congrArg (fun e => Hom.toLinearMap e y) (D.incl.naturality
    (ObjectProperty.homMk (homOfActLinearMap F) : V ⟶ W))).trans ?_
  let x : LinearMap.range p := ⟨i y, ⟨Hom.toLinearMap q y, hCU ⟨y, rfl⟩⟩, congrArg Prod.fst (hq y)⟩
  let e := FreeAlgebra.ι k (weightFunctional (levelCocharacter ψ) 0)
  have hx : e • x = x := Subtype.ext <| (ι_smul V.obj _ _).trans <|
    (act_weightFunctional_eq _ _ (hi y) 0).trans (if_pos rfl)
  have hsx : act (weightFunctional (levelCocharacter ψ) 0) M (s x) = s x :=
    (ι_smul M _ _).symm.trans (congrArg Subtype.val ((map_smul s e x).symm.trans (congrArg s hx)))
  obtain ⟨y', hy'⟩ := hUC ⟨(s x).2, hsx ▸ act_weightFunctional_mem _ _ _ _⟩
  rw [hq] at hy'
  obtain rfl : y' = y := D.injective V ((congrArg Prod.fst hy').trans
    (congrArg Subtype.val (LinearMap.congr_fun hs x)))
  exact (LinearMap.congr_fun hF x).trans (congrArg Prod.snd hy'.symm)

end MainEquivalence

end
