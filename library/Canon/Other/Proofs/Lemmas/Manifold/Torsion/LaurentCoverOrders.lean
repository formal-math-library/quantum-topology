import Canon.Other.Proofs.Lemmas.KnotPolynomial.LaurentShapiro
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverOrders

/-!
# Orders of the homology of a covering with free deck group

When the first homology of a finite CW complex is a lattice, the cellular complex of the maximal
abelian covering read in Laurent polynomials has the multivariable Alexander polynomials of the
group as the orders of its first homology, and its homology in degree zero is killed by each
variable less one.

## Main results

* `Canon.CellularChainComplex.isModuleOrder_laurentComplex_one_iff`,
  `Canon.CellularChainComplex.isModuleOrder_laurentComplex_zero`
-/

noncomputable section

open AddMonoidAlgebra Topology CategoryTheory AlgebraicTopology

namespace Canon

/-- A Laurent polynomial vanishing at one is in the ideal of the variables less one. -/
theorem mem_span_single_sub_one {ι : Type} [Finite ι] [DecidableEq ι]
    {p : AddMonoidAlgebra ℤ (ι → ℤ)}
    (hp : AddMonoidAlgebra.lift ℤ ℤ (ι → ℤ) 1 p = 0) :
    p ∈ Ideal.span (Set.range fun i : ι => single (Pi.single i (1 : ℤ)) (1 : ℤ) - 1) := by
  set I : Ideal (AddMonoidAlgebra ℤ (ι → ℤ)) :=
    Ideal.span (Set.range fun i : ι => single (Pi.single i (1 : ℤ)) (1 : ℤ) - 1)
  let S : AddSubgroup (ι → ℤ) :=
    { carrier := {v | single v (1 : ℤ) - 1 ∈ I}
      zero_mem' := by simp [← AddMonoidAlgebra.one_def]
      add_mem' := fun {v v'} hv hv' => by
        have e : single (v + v') (1 : ℤ) - 1 =
            single v 1 * (single v' 1 - 1) + (single v 1 - 1) := by
          rw [mul_sub, mul_one, single_mul_single, one_mul]
          abel
        show _ ∈ I
        rw [e]
        exact I.add_mem (I.mul_mem_left _ hv') hv
      neg_mem' := fun {v} hv => by
        have e : single (-v) (1 : ℤ) - 1 = -single (-v) 1 * (single v 1 - 1) := by
          rw [neg_mul, mul_sub, mul_one, single_mul_single, one_mul, neg_add_cancel,
            ← AddMonoidAlgebra.one_def]
          abel
        show _ ∈ I
        rw [e]
        exact I.mul_mem_left _ hv }
  have hS : ∀ v, v ∈ S := fun v => by
    have := Fintype.ofFinite ι
    rw [← Finset.univ_sum_single v]
    refine sum_mem fun i _ => ?_
    rw [show (Pi.single i (v i) : ι → ℤ) = v i • Pi.single i (1 : ℤ) by simp [← Pi.single_smul]]
    exact zsmul_mem (show Pi.single i (1 : ℤ) ∈ S from Ideal.subset_span ⟨i, rfl⟩) _
  have key : ∀ q : AddMonoidAlgebra ℤ (ι → ℤ),
      q - (AddMonoidAlgebra.lift ℤ ℤ (ι → ℤ) 1 q : AddMonoidAlgebra ℤ (ι → ℤ)) ∈ I := by
    intro q
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, Int.cast_add, add_sub_add_comm]
      exact I.add_mem hx hy
    | single v m =>
      have h := I.mul_mem_left (m : AddMonoidAlgebra ℤ (ι → ℤ)) (hS v)
      have hm : (m : AddMonoidAlgebra ℤ (ι → ℤ)) * single v 1 = single v m := by
        rw [← zsmul_eq_mul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [mul_sub, hm, mul_one] at h
      simpa using h
  simpa [hp] using key p

/-- Orders depend only on the Fitting ideal. -/
theorem isModuleOrder_iff_of_fittingIdeal_eq {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (h : fittingIdeal R M = fittingIdeal R N) (d : R) :
    IsModuleOrder R M d ↔ IsModuleOrder R N d := by
  rw [IsModuleOrder, IsModuleOrder, h]

/-- The group ring of a lattice in multiplicative notation, as Laurent polynomials. -/
def groupRingEquivMultiLaurent {H : Type*} [CommGroup H] {ι : Type}
    (a : H ≃* Multiplicative (ι → ℤ)) : MonoidAlgebra ℤ H ≃ₐ[ℤ] AddMonoidAlgebra ℤ (ι → ℤ) :=
  AlgEquiv.ofAlgHom
    (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (ι → ℤ)) H
      ((AddMonoidAlgebra.of ℤ (ι → ℤ)).comp a.toMonoidHom))
    (AddMonoidAlgebra.lift ℤ (MonoidAlgebra ℤ H) (ι → ℤ)
      ((MonoidAlgebra.of ℤ H).comp a.symm.toMonoidHom))
    (AddMonoidAlgebra.algHom_ext (fun v => by
      rw [AlgHom.comp_apply, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply,
        MonoidAlgebra.lift_of]
      show AddMonoidAlgebra.of ℤ (ι → ℤ) (a (a.symm (Multiplicative.ofAdd v))) = _
      rw [MulEquiv.apply_symm_apply]
      rfl) (Subsingleton.elim _ _))
    (MonoidAlgebra.algHom_ext (fun h => by
      rw [AlgHom.comp_apply, MonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply,
        AddMonoidAlgebra.lift_of]
      show MonoidAlgebra.of ℤ H (a.symm (a h)) = _
      rw [MulEquiv.symm_apply_apply]
      rfl) (Subsingleton.elim _ _))

/-- The identification sends a group element to the monomial of its exponent vector. -/
theorem groupRingEquivMultiLaurent_of {H : Type*} [CommGroup H] {ι : Type}
    (a : H ≃* Multiplicative (ι → ℤ)) (h : H) :
    groupRingEquivMultiLaurent a (MonoidAlgebra.of ℤ H h) = single (a h).toAdd 1 := by
  show MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (ι → ℤ)) H _ (MonoidAlgebra.of ℤ H h) = _
  rw [MonoidAlgebra.lift_of]
  rfl

/-- An additive map equivariant for the group elements is semilinear over the group ring. -/
theorem semilinear_of_equivariant {H S M N : Type*} [Monoid H] [CommRing S] [AddCommGroup M]
    [Module (MonoidAlgebra ℤ H) M] [AddCommGroup N] [Module S N] (σ : MonoidAlgebra ℤ H →+* S)
    (g : M →+ N) (hg : ∀ h m, g (MonoidAlgebra.of ℤ H h • m) = σ (MonoidAlgebra.of ℤ H h) • g m)
    (r : MonoidAlgebra ℤ H) : ∀ m : M, g (r • m) = σ r • g m := by
  induction r using MonoidAlgebra.induction_on with
  | of h => exact hg h
  | add x y hx hy => intro m; rw [add_smul, map_add, hx, hy, map_add, add_smul]
  | smul k x hx =>
    intro m
    rw [zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul, hx, map_mul, map_intCast,
      mul_smul, Int.cast_smul_eq_zsmul]

namespace MaximalAbelianCover

variable {X : Type} [TopologicalSpace X] {x : X} (P : MaximalAbelianCover X x)

/-- The abelianised commutator subgroup is the first homology of the maximal abelian covering,
conjugation by `u` being the deck transformation of the class of `u⁻¹`. -/
theorem exists_commutatorAbelianizationEquiv :
    ∃ f : Additive (Abelianization (commutator (FundamentalGroup X x))) ≃+
        singularHomology 1 P.Total,
      ∀ (u : FundamentalGroup X x) (c c' : commutator (FundamentalGroup X x)),
        (c' : FundamentalGroup X x) = u * c * u⁻¹ →
          f (Additive.ofMul (Abelianization.of c')) = singularHomologyMap 1
            ⟨fun e => (Abelianization.of u)⁻¹ • e,
              P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul _⟩
            (f (Additive.ofMul (Abelianization.of c))) := by
  have := P.pathConnected
  obtain ⟨e₀, he⟩ := P.isQuotientCoveringMap.surjective x
  let f : Additive (Abelianization (commutator (FundamentalGroup X x))) ≃+
      singularHomology 1 P.Total :=
    (P.groupEquivCommutator he).symm.abelianizationCongr.toAdditive.trans
      (Hurewicz.hurewiczIso e₀).toLinearEquiv.toAddEquiv
  have hf : ∀ c, f (Additive.ofMul (Abelianization.of c)) =
      (Hurewicz.toHomology e₀).hom (abelianizedClass ((P.groupEquivCommutator he).symm c)) :=
    fun c => rfl
  refine ⟨f, fun u c c' h => ?_⟩
  obtain ⟨γ, rfl⟩ := (P.groupEquivCommutator he).surjective c
  obtain ⟨γ', h', hh⟩ := P.exists_translatedLoop he u γ
  obtain rfl : c' = P.groupEquivCommutator he γ' := Subtype.ext
    (by rw [h, coe_groupEquivCommutator, coe_groupEquivCommutator, h'])
  rw [hf, hf, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hh]

end MaximalAbelianCover

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)] {x : X}

namespace CellularChainComplex

variable {P : MaximalAbelianCover X x} (K : CellularChainComplex P) {n : ℕ}
  (a : Abelianization (FundamentalGroup X x) ≃* Multiplicative (Fin n → ℤ))

/-- The cellular complex of the maximal abelian covering over Laurent polynomials. -/
abbrev laurentComplex : BasedChainComplex (AddMonoidAlgebra ℤ (Fin n → ℤ)) :=
  K.complex.baseChange (groupRingEquivMultiLaurent a).toRingEquiv.toRingHom

omit [RelCWComplex.Finite (Set.univ : Set X)] in
/-- The Fitting ideals over Laurent polynomials are the images of those over the group ring. -/
theorem fittingIdeal_laurentComplex (i : ℕ) :
    fittingIdeal (AddMonoidAlgebra ℤ (Fin n → ℤ)) ((K.laurentComplex a).Homology i) =
      (fittingIdeal (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
        (K.complex.Homology i)).map (groupRingEquivMultiLaurent a).toRingEquiv := by
  let R := MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))
  let Λ := AddMonoidAlgebra ℤ (Fin n → ℤ)
  let e : R ≃+* Λ := (groupRingEquivMultiLaurent a).toRingEquiv
  have : IsDomain Λ := NoZeroDivisors.to_isDomain _
  let : Algebra R Λ := e.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid R) R := IsLocalization.of_le_isUnit bot_le
  have : IsLocalization (⊥ : Submonoid R) Λ :=
    IsLocalization.isLocalization_of_algEquiv (S := R) ⊥
      (AlgEquiv.ofRingEquiv (R := R) (f := e) fun r => rfl)
  have : IsNoetherianRing Λ := Algebra.FiniteType.isNoetherianRing ℤ _
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv Λ e.symm
  exact BasedChainComplex.fittingIdeal_homology_baseChange ⊥ K.complex bot_le i

/-- In degree zero the Fitting ideal is the augmentation ideal. -/
theorem mem_fittingIdeal_laurentComplex_zero (p : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    p ∈ fittingIdeal (AddMonoidAlgebra ℤ (Fin n → ℤ)) ((K.laurentComplex a).Homology 0) ↔
      AddMonoidAlgebra.lift ℤ ℤ (Fin n → ℤ) 1 p = 0 := by
  let H := Abelianization (FundamentalGroup X x)
  let R := MonoidAlgebra ℤ H
  let e := (groupRingEquivMultiLaurent a).toRingEquiv
  have := P.pathConnected
  obtain ⟨f₀, hf₀⟩ := K.exists_homologyEquiv_cover 0
  have : PathConnectedSpace (TopCat.of P.Total) := ‹_›
  let ε := (asIso ((TopCat.of P.Total).singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv
  let G₀ : K.complex.Homology 0 ≃+ ℤ := f₀.trans ε.toAddEquiv
  let aug : AddMonoidAlgebra ℤ (Fin n → ℤ) →ₐ[ℤ] ℤ := AddMonoidAlgebra.lift ℤ ℤ (Fin n → ℤ) 1
  let σ₀ : R →+* ℤ := aug.toRingHom.comp e.toRingHom
  have hG₀ : ∀ (r : R) m, G₀ (r • m) = σ₀ r • G₀ m :=
    semilinear_of_equivariant σ₀ G₀.toAddMonoidHom fun g m => by
      show G₀ (MonoidAlgebra.of ℤ H g • m) =
        aug (groupRingEquivMultiLaurent a (MonoidAlgebra.of ℤ H g)) • G₀ m
      rw [groupRingEquivMultiLaurent_of, AddMonoidAlgebra.lift_single, MonoidHom.one_apply,
        one_smul, one_smul]
      exact congrArg (fun z => ε z) ((hf₀ g m).trans (singularHomologyMap_zero_apply_self _ _))
  have hspan : Submodule.span R {G₀.symm 1} = ⊤ := Submodule.eq_top_iff'.2 fun m =>
    Submodule.mem_span_singleton.2 ⟨((G₀ m : ℤ) : R), G₀.injective (by
      rw [Int.cast_smul_eq_zsmul, map_zsmul, AddEquiv.apply_symm_apply, zsmul_one, Int.cast_id])⟩
  have hker : ∀ r, r ∈ fittingIdeal R (K.complex.Homology 0) ↔ σ₀ r = 0 := fun r => by
    rw [fittingIdeal_of_cyclic _ hspan]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg G₀ (LinearMap.mem_ker.1 h)
      rwa [LinearMap.toSpanSingleton_apply, hG₀, AddEquiv.apply_symm_apply, map_zero,
        smul_eq_mul, mul_one] at this
    · refine LinearMap.mem_ker.2 (G₀.injective ?_)
      rw [LinearMap.toSpanSingleton_apply, hG₀, h, zero_smul, map_zero]
  rw [fittingIdeal_laurentComplex, Ideal.mem_map_iff_of_surjective _ e.surjective]
  refine ⟨fun ⟨r, hr, he⟩ => he ▸ (hker r).1 hr, fun hp =>
    ⟨e.symm p, (hker _).2 ?_, e.apply_symm_apply p⟩⟩
  show aug (e (e.symm p)) = 0
  rwa [e.apply_symm_apply]

/-- Each variable less one kills the homology in degree zero. -/
theorem single_sub_one_smul_laurentComplex_zero (j : Fin n)
    (z : (K.laurentComplex a).Homology 0) :
    (single (Pi.single j 1) (1 : ℤ) - 1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) • z = 0 :=
  smul_eq_zero_of_mem_fittingIdeal
    ((K.mem_fittingIdeal_laurentComplex_zero a _).2 (by simp)) z

/-- The order in degree zero. -/
theorem isModuleOrder_laurentComplex_zero (hn : n ≠ 0) :
    IsModuleOrder (AddMonoidAlgebra ℤ (Fin n → ℤ)) ((K.laurentComplex a).Homology 0)
      (if n = 1 then single (fun _ => 1) 1 - 1 else 1) := by
  have hfit := K.mem_fittingIdeal_laurentComplex_zero a
  have : IsDomain (AddMonoidAlgebra ℤ (Fin n → ℤ)) := NoZeroDivisors.to_isDomain _
  refine ⟨fun p hp => ?_, fun d hd => ?_⟩
  · split_ifs with h1
    · subst h1
      have h := mem_span_single_sub_one ((hfit p).1 hp)
      rwa [Set.range_unique,
        show (Pi.single (default : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = fun _ => 1 from
        funext fun i => by simp [Subsingleton.elim i default]] at h
    · exact Ideal.mem_span_singleton.2 (one_dvd _)
  · rw [Ideal.span_singleton_le_span_singleton]
    split_ifs with h1
    · subst h1
      exact Ideal.mem_span_singleton.1 (hd ((hfit _).2 (by simp)))
    · obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, i ≠ j :=
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1
        (hd ((hfit (single (Pi.single i 1) (1 : ℤ) - 1)).2 (by simp)))
      obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton.1
        (hd ((hfit (single (Pi.single j 1) (1 : ℤ) - 1)).2 (by simp)))
      have hne : (single (Pi.single i 1) (1 : ℤ) - 1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) ≠ 0 :=
        fun h => by
          rw [sub_eq_zero, AddMonoidAlgebra.one_def] at h
          simpa using congrFun (single_left_injective one_ne_zero h) i
      have hdvd : single (Pi.single i 1) (1 : ℤ) - 1 ∣ y := by
        refine single_sub_one_dvd_of_dvd_mul (Pi.evalAddMonoidHom (fun _ => ℤ) i)
          (by simp) (u := Pi.single j 1) (by simp [hij])
          (fun h => by simpa using congrFun h j) ⟨y', ?_⟩
        rw [hy, hy']
        ring
      obtain ⟨b, rfl⟩ := hdvd
      refine IsUnit.dvd (IsUnit.of_mul_eq_one b (mul_left_cancel₀ hne ?_))
      rw [mul_one]
      conv_rhs => rw [hy]
      ring

/-- The orders in degree one are the multivariable Alexander polynomials of the group. -/
theorem isModuleOrder_laurentComplex_one_iff (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    IsModuleOrder (AddMonoidAlgebra ℤ (Fin n → ℤ)) ((K.laurentComplex a).Homology 1) Δ ↔
      IsMultivariableAlexanderPolynomial (a.toMonoidHom.comp Abelianization.of) Δ := by
  let H := Abelianization (FundamentalGroup X x)
  let R := MonoidAlgebra ℤ H
  let e := (groupRingEquivMultiLaurent a).toRingEquiv
  obtain ⟨f₁, hf₁⟩ := K.exists_homologyEquiv_cover 1
  obtain ⟨fc, hfc⟩ := P.exists_commutatorAbelianizationEquiv
  set φ := a.toMonoidHom.comp (Abelianization.of (G := FundamentalGroup X x))
  have hkerφ : φ.ker = commutator (FundamentalGroup X x) := by
    rw [← Abelianization.ker_of]
    ext g
    simp [φ]
  obtain ⟨fs, hfs⟩ := exists_kernelAbelianizationEquiv_H1 φ
    (a.surjective.comp QuotientGroup.mk_surjective)
  let tr := (MulEquiv.subgroupCongr hkerφ.symm).abelianizationCongr.toAdditive
  let G₁ : K.complex.Homology 1 ≃+ groupHomology.H1 (Rep.of (exponentRepresentation φ)) :=
    f₁.trans (fc.symm.trans (tr.trans fs))
  have hG₁ : ∀ (r : R) m, G₁ (r • m) = e r • G₁ m :=
    semilinear_of_equivariant e.toRingHom G₁.toAddMonoidHom fun g m => by
      obtain ⟨u, hu⟩ : ∃ u, Abelianization.of u = g⁻¹ := QuotientGroup.mk_surjective _
      obtain ⟨c, hc⟩ : ∃ c, Additive.ofMul (Abelianization.of c) = fc.symm (f₁ m) :=
        QuotientGroup.mk_surjective _
      let c' : commutator (FundamentalGroup X x) :=
        ⟨u * c * u⁻¹, Subgroup.Normal.conj_mem inferInstance _ c.2 u⟩
      have hc' : fc.symm (f₁ (MonoidAlgebra.of ℤ H g • m)) =
          Additive.ofMul (Abelianization.of c') := by
        refine fc.injective ?_
        rw [AddEquiv.apply_symm_apply, hfc u c c' rfl, hc, AddEquiv.apply_symm_apply, hf₁]
        congr 2
        refine ContinuousMap.ext fun y => ?_
        show g • y = (Abelianization.of u)⁻¹ • y
        rw [hu, inv_inv]
      show fs (tr (fc.symm (f₁ _))) =
        groupRingEquivMultiLaurent a (MonoidAlgebra.of ℤ H g) • fs (tr (fc.symm (f₁ m)))
      rw [hc', ← hc, groupRingEquivMultiLaurent_of,
        show (a g).toAdd = -(φ u).toAdd by simp [φ, hu]]
      exact hfs u _ _ rfl
  exact isModuleOrder_iff_of_fittingIdeal_eq ((K.fittingIdeal_laurentComplex a 1).trans
    (fittingIdeal_eq_map_of_semilinear e G₁ hG₁).symm) Δ

end CellularChainComplex

end Canon

end
