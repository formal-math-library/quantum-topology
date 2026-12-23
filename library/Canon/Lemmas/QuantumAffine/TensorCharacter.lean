import Canon.Lemmas.LinearAlgebra.TriangularSpectrum
import Canon.Lemmas.QuantumAffine.QCharacter
import Canon.Lemmas.QuantumAffine.TensorTriangularNegative

/-!
# The q-character of a tensor product

The modes of the Cartan series of a tensor product differ from those of the product of the two
series by maps that raise the height of the first factor, so they have the same spectrum, and the
q-character of a tensor product is the product of the q-characters.

## Main statements

* `QuantumGroup.QuantumAffine.qCharacter_of_isTensorProduct`.
-/

open Module TensorProduct

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A Cartan index as a series and a degree. -/
def cartanIndexEquiv (I : Type) : CartanIndex I ≃ (I ⊕ I) × ℕ :=
  (Equiv.sumProdDistrib I I ℕ).symm

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]

variable (C q V) in
/-- The modes of the Cartan series, by series and degree. -/
noncomputable def seriesMode (x : (I ⊕ I) × ℕ) : End ℂ V :=
  phiMode C q V (Sum.elim (fun _ => 1) (fun _ => -1) x.1) (Sum.elim id id x.1) x.2

omit [Fintype I] [DecidableEq I] in
/-- The modes commute. -/
theorem commute_seriesMode (hc : ∀ v : V, cHalf C q 1 • v = v) (x y : (I ⊕ I) × ℕ) :
    Commute (seriesMode C q V x) (seriesMode C q V y) :=
  commute_phiMode hc _ _ _ _ _ _

omit [Fintype I] [DecidableEq I] in
/-- The ℓ-weight spaces are the joint generalised eigenspaces of the modes. -/
theorem lSpace_eq_iInf_seriesMode (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (p : CartanIndex I → ℂ) :
    (loopAction C q V hc hq).lSpace p =
      ⨅ x, (seriesMode C q V x).maxGenEigenspace (p ((cartanIndexEquiv I).symm x)) := by
  show (⨅ y, ((loopAction C q V hc hq).cartan y).maxGenEigenspace (p y)) = _
  rw [← (cartanIndexEquiv I).iInf_comp]
  refine iInf_congr fun y => ?_
  rw [Equiv.symm_apply_apply]
  rcases y with y | y <;> rfl

variable {ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)} {l : List I} {j : I}

/-- Every mode of the Cartan series of a tensor product is triangular. -/
theorem IsTensorAction.seriesMode_sub_mem [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (H : IsTensorAction C q ρ l j) (hV : IsTypeOne C q V) (hW : IsTypeOne C q W)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    {c : I → ℚ} (hc : ∀ j, ∑ i, c i * (C.cartan i j : ℚ) = 1) (s : ℤˣ) (i : I) (m : ℕ) :
    ρ (phi C q s i ((s : ℤ) * m)) - ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
        endTensor ℂ V W (phiMode C q V s i ab.1) (phiMode C q W s i ab.2) ∈
      tensorMaps (raisingMaps (heightSpace C q V c) 1) ⊤ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [phiMode, phi_zero, H.kk, tensorDiag]
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  by_cases h0 : ∃ b, tripleHom C q V W ρ (x C q (-1) b 1) = 0 ∨
      tripleHom C q V W ρ (x C q 1 b (-1)) = 0
  · obtain ⟨b, hb⟩ := h0
    set τ := tripleHom C q V W ρ
    have hx := H.currents_eq_zero hV hW hq hind hb
    -- all the modes of positive degree vanish
    have hphi : ∀ n : ℕ, τ (phi C q s i ((s : ℤ) * (n + 1 : ℕ))) = 0 := fun n => by
      have hw : ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ ≠ 0 := inv_ne_zero <| by
        rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
      have h1 := map_x_commutator H.tripleHom_cHalf i ((s : ℤ) * (n + 1 : ℕ)) 0
      rw [hx, hx, zero_mul, sub_self, add_zero, eq_comm, smul_eq_zero, or_iff_right hw,
        sub_eq_zero] at h1
      rcases Int.units_eq_one_or s with rfl | rfl
      · rwa [phi_eq_zero i (s := -1) (by simp; omega), map_zero] at h1
      · rw [phi_eq_zero i (s := 1) (by simp; omega), map_zero] at h1
        exact h1.symm
    have hV0 : ∀ n, phiMode C q V s i (n + 1) = 0 := fun n => congrArg Prod.fst (hphi n)
    have hW0 : ∀ n, phiMode C q W s i (n + 1) = 0 := fun n =>
      congrArg (fun a => a.2.1) (hphi n)
    have hT0 : ρ (phi C q s i ((s : ℤ) * (r + 1 : ℕ))) = 0 :=
      congrArg (fun a => a.2.2) (hphi r)
    rw [hT0, zero_sub, Submodule.neg_mem_iff]
    refine sum_mem fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rcases Nat.eq_zero_or_pos ab.1 with h1 | h1
    · obtain ⟨n, hn⟩ : ∃ n, ab.2 = n + 1 := ⟨ab.2 - 1, by omega⟩
      simp [hn, hW0]
    · obtain ⟨n, hn⟩ : ∃ n, ab.1 = n + 1 := ⟨ab.1 - 1, by omega⟩
      simp [hn, hV0]
  · push Not at h0
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using H.phi_plus_sub_mem hV hW hq hc hC hind (fun b => (h0 b).1) i r
    · simpa using H.phi_minus_sub_mem hV hW hq hc hC hind (fun b => (h0 b).2) i r

variable (C q V W) in
/-- The vectors whose first factor has height `h`. -/
noncomputable def tensorHeightSpace (c : I → ℚ) (h : ℚ) : Submodule ℂ (V ⊗[ℂ] W) :=
  LinearMap.range (TensorProduct.map (heightSpace C q V c h).subtype LinearMap.id)

omit [DecidableEq I] [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- The heights of the first factor are independent on the tensor product. -/
theorem iSupIndep_tensorHeightSpace {c : I → ℚ} (hV : IsTypeOne C q V)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) : iSupIndep (tensorHeightSpace C q V W c) := by
  intro h
  set G := heightSpace C q V c
  have hC : IsCompl (G h) (⨆ h' ∈ {h' | h' ≠ h}, G h') := by
    refine ⟨iSupIndep_heightSpace hq h, codisjoint_iff_le_sup.2 ?_⟩
    rw [← iSup_heightSpace (c := c) hV]
    refine iSup_le fun h' => ?_
    rcases eq_or_ne h' h with rfl | hne
    · exact le_sup_left
    · exact le_trans (le_biSup G (show h' ∈ {h' | h' ≠ h} from hne)) le_sup_right
  set π : End ℂ V := (G h).subtype ∘ₗ (G h).projectionOnto _ hC
  have hπ : ∀ h', ∀ x ∈ tensorHeightSpace C q V W c h', (h' = h → π.rTensor W x = x) ∧
      (h' ≠ h → π.rTensor W x = 0) := by
    rintro h' _ ⟨u, rfl⟩
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      refine ⟨fun he => ?_, fun he => ?_⟩
      · subst he
        have hπa : π a = a := congrArg Subtype.val (Submodule.projectionOnto_apply_left hC a)
        simp [hπa]
      · have : (a : V) ∈ ⨆ h' ∈ {h' | h' ≠ h}, G h' :=
          le_biSup G (show h' ∈ {h' | h' ≠ h} from he) a.2
        have hπa : π a = 0 := by
          rw [LinearMap.comp_apply, (Submodule.projectionOnto_apply_eq_zero_iff hC).2 this,
            map_zero]
        simp [hπa]
    | add a b ha hb =>
      exact ⟨fun he => by rw [map_add, map_add, ha.1 he, hb.1 he],
        fun he => by rw [map_add, map_add, ha.2 he, hb.2 he, add_zero]⟩
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h0 : (⨆ h' ≠ h, tensorHeightSpace C q V W c h') ≤ LinearMap.ker (π.rTensor W) :=
    iSup₂_le fun h' hne y hy => (hπ h' y hy).2 hne
  rw [← (hπ h x hx).1 rfl]
  exact h0 hx'

omit [DecidableEq I] [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- The heights of the first factor span the tensor product. -/
theorem iSup_tensorHeightSpace {c : I → ℚ} (hV : IsTypeOne C q V) :
    ⨆ h, tensorHeightSpace C q V W c h = ⊤ := by
  refine eq_top_iff.2 fun z hz => ?_
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul v w =>
    refine (?_ : ⨆ h, heightSpace C q V c h ≤
      (⨆ h, tensorHeightSpace C q V W c h).comap ((TensorProduct.mk ℂ V W).flip w))
        ((iSup_heightSpace (c := c) hV).symm ▸ Submodule.mem_top)
    exact iSup_le fun h v hv => Submodule.mem_iSup_of_mem h ⟨⟨v, hv⟩ ⊗ₜ w, rfl⟩

omit [DecidableEq I] [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- A tensor product of a height-preserving map preserves the heights. -/
theorem map_mem_tensorHeightSpace {c : I → ℚ} {a : End ℂ V} {h : ℚ}
    (ha : ∀ v ∈ heightSpace C q V c h, a v ∈ heightSpace C q V c h) (b : End ℂ W)
    {x : V ⊗[ℂ] W} (hx : x ∈ tensorHeightSpace C q V W c h) :
    TensorProduct.map a b x ∈ tensorHeightSpace C q V W c h := by
  obtain ⟨u, rfl⟩ := hx
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add p r hp hr => rw [map_add, map_add]; exact add_mem hp hr
  | tmul p r => exact ⟨⟨a p, ha p p.2⟩ ⊗ₜ b r, by simp⟩

omit [DecidableEq I] [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- A map that raises the first factor raises the height. -/
theorem apply_mem_of_mem_tensorMaps {c : I → ℚ} {R : End ℂ (V ⊗[ℂ] W)}
    (hR : R ∈ tensorMaps (raisingMaps (heightSpace C q V c) 1) ⊤) {h : ℚ} {x : V ⊗[ℂ] W}
    (hx : x ∈ tensorHeightSpace C q V W c h) :
    R x ∈ ⨆ h' ∈ Set.Ioi h, tensorHeightSpace C q V W c h' := by
  refine apply_mem_of_tensorMaps (LinearMap.applyₗ x) (fun a ha b _ => ?_) hR
  obtain ⟨u, rfl⟩ := hx
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add p r hp hr => simp only [map_add] at *; exact add_mem hp hr
  | tmul p r =>
    have hle : (⨆ h' ∈ Set.Ici (h + ((1 : ℤ) : ℚ)), heightSpace C q V c h') ≤
        (⨆ h' ∈ Set.Ioi h, tensorHeightSpace C q V W c h').comap
          ((TensorProduct.mk ℂ V W).flip (b r)) :=
      iSup₂_le fun h' hh' v hv => Submodule.mem_iSup_of_mem h' <| Submodule.mem_iSup_of_mem
        (Set.mem_Ioi.2 (lt_of_lt_of_le (by simp) (Set.mem_Ici.1 hh'))) ⟨⟨v, hv⟩ ⊗ₜ b r, rfl⟩
    simpa [endTensor_apply] using hle (ha h p p.2)

omit [Fintype I] [DecidableEq I] in
/-- The Cauchy product of the eigenvalues of two monomials is that of their product. -/
theorem sum_monomialEigen_mul (m m' : I × ℂˣ →₀ ℤ) (x : (I ⊕ I) × ℕ) :
    ∑ st ∈ Finset.HasAntidiagonal.antidiagonal x.2,
        monomialEigen C.d q m ((cartanIndexEquiv I).symm (x.1, st.1)) *
          monomialEigen C.d q m' ((cartanIndexEquiv I).symm (x.1, st.2)) =
      monomialEigen C.d q (m + m') ((cartanIndexEquiv I).symm x) := by
  obtain ⟨i | i, n⟩ := x <;>
    simp [cartanIndexEquiv, monomialEigen, PowerSeries.coeff_mul]

/-- **The q-character of a tensor product.** -/
theorem qCharacter_of_isTensorProduct (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (V W T : TypeOneModule C q) (h : IsTensorProduct C q V W T) :
    qCharacter C q T = qCharacter C q V * qCharacter C q W := by
  classical
  obtain ⟨l, j, hpath, φ, hφ⟩ := h
  have hq' : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h =>
    hq (h.of_pow (C.d_pos i).ne')
  set hq'' := qPow_sub_inv_ne_zero (C := C) hq
  set ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W) :=
    ((φ.symm.conjAlgEquiv ℂ).toAlgHom).comp (Algebra.lsmul ℂ ℂ T) with hρ
  have hρφ : ∀ a z, φ (ρ a z) = a • φ z := fun a z => by simp [ρ, LinearEquiv.conjAlgEquiv]
  have hρ' : ∀ a (f : End ℂ (V ⊗[ℂ] W)), (∀ v w, a • φ (v ⊗ₜ w) = φ (f (v ⊗ₜ w))) → ρ a = f :=
    fun a f hf => TensorProduct.ext' fun v w => φ.injective ((hρφ a _).trans (hf v w))
  have H : IsTensorAction C q ρ l j :=
    { central_left := V.typeOne.1
      central_right := W.typeOne.1
      central := hρ' _ _ fun v w => by rw [T.typeOne.1, Module.End.one_apply]
      path := hpath
      xPlus := fun i => hρ' _ _ fun v w => by
        rw [(hφ v w).1 i]; simp [endTensor_apply]
      xMinus := fun i => hρ' _ _ fun v w => by
        rw [(hφ v w).2.1 i]; simp [endTensor_apply]
      kk := fun s i => hρ' _ _ fun v w => by
        rw [(hφ v w).2.2.1 s i]; simp [tensorDiag, endTensor_apply]
      eZero := hρ' _ _ fun v w => by
        rw [(hφ v w).2.2.2.1]; simp [endTensor_apply]
      fZero := hρ' _ _ fun v w => by
        rw [(hφ v w).2.2.2.2]; simp [endTensor_apply] }
  obtain ⟨c, hc⟩ := exists_height hC
  set e := cartanIndexEquiv I
  -- the spectrum of the tensor product
  set g : (I ⊕ I) × ℕ → End ℂ (V ⊗[ℂ] W) := fun x =>
    ∑ st ∈ Finset.HasAntidiagonal.antidiagonal x.2,
      TensorProduct.map (seriesMode C q V (x.1, st.1)) (seriesMode C q W (x.1, st.2))
  set f : (I ⊕ I) × ℕ → End ℂ (V ⊗[ℂ] W) := fun x =>
    ρ (phi C q (Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1) x.1) (Sum.elim id id x.1)
      (((Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1) x.1 : ℤˣ) : ℤ) * x.2))
  have hfx : ∀ x z, φ (f x z) = seriesMode C q T x (φ z) := fun x z => hρφ _ z
  have hT : ∀ p : CartanIndex I → ℂ, finrank ℂ ((loopAction C q T T.typeOne.1 hq'').lSpace p) =
      finrank ℂ ↥(⨅ x, (f x).maxGenEigenspace (p (e.symm x))) := fun p => by
    rw [lSpace_eq_iInf_seriesMode]
    have hmap : (⨅ x, (f x).maxGenEigenspace (p (e.symm x))).map (φ : V ⊗[ℂ] W →ₗ[ℂ] T) =
        ⨅ x, (seriesMode C q T x).maxGenEigenspace (p (e.symm x)) := by
      refine le_antisymm ?_ fun z hz => ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact End.apply_mem_iInf_maxGenEigenspace (S := ⊤) _ (fun _ _ _ => Submodule.mem_top)
          (fun x v _ => hfx x v) ⟨hz, Submodule.mem_top⟩
      · exact End.apply_mem_iInf_maxGenEigenspace (S := ⊤) (φ.symm : T →ₗ[ℂ] V ⊗[ℂ] W)
          (fun _ _ _ => Submodule.mem_top)
          (fun x v _ => φ.injective (by simp [hfx])) ⟨hz, Submodule.mem_top⟩
    rw [← hmap, LinearEquiv.finrank_map_eq]
  have hcommf : ∀ x y, Commute (f x) (f y) := fun x y => LinearMap.ext fun z => φ.injective <| by
    rw [Module.End.mul_apply, Module.End.mul_apply, hfx, hfx, hfx, hfx, ← Module.End.mul_apply,
      (commute_seriesMode T.typeOne.1 x y).eq, Module.End.mul_apply]
  have htri : ∀ p : (I ⊕ I) × ℕ → ℂ, finrank ℂ ↥(⨅ x, (f x).maxGenEigenspace (p x)) =
      finrank ℂ ↥(⨅ x, (g x).maxGenEigenspace (p x)) :=
    End.finrank_iInf_maxGenEigenspace_of_triangular hcommf
      (End.commute_sum_map (commute_seriesMode V.typeOne.1) (commute_seriesMode W.typeOne.1))
      (iSupIndep_tensorHeightSpace (c := c) V.typeOne hq') (iSup_tensorHeightSpace V.typeOne)
      (fun x hh v hv => by
        simp only [g, LinearMap.sum_apply]
        exact sum_mem fun st _ => map_mem_tensorHeightSpace
          (apply_mem_heightSpace_of_commute
            (fun a => commute_lsmul_k_phiMode V.typeOne.1 _ _ a _) hh) _ hv)
      (fun x hh v hv => apply_mem_of_mem_tensorMaps
        (H.seriesMode_sub_mem V.typeOne W.typeOne hq' hC hind hc _ _ x.2) hv)
  -- the coefficients
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  set pV := fun r : (I ⊕ I) × ℕ → ℂ => finrank ℂ ↥(⨅ x, (seriesMode C q V x).maxGenEigenspace (r x))
  set pW := fun r : (I ⊕ I) × ℕ → ℂ => finrank ℂ ↥(⨅ x, (seriesMode C q W x).maxGenEigenspace (r x))
  set E : (I × ℂˣ →₀ ℤ) → (I ⊕ I) × ℕ → ℂ := fun n x => monomialEigen C.d q n (e.symm x)
  have hE : Function.Injective E := fun a b hab => monomialEigen_injective C.d_pos hq <| funext
    fun y => by simpa [E] using congrFun hab (e y)
  have hcV : ∀ n, (qCharacter C q V).coeff n = (pV (E n) : ℤ) := fun n => by
    rw [coeff_qCharacter V.typeOne hq, lSpace_eq_iInf_seriesMode]
  have hcW : ∀ n, (qCharacter C q W).coeff n = (pW (E n) : ℤ) := fun n => by
    rw [coeff_qCharacter W.typeOne hq, lSpace_eq_iInf_seriesMode]
  rw [coeff_qCharacter T.typeOne hq, hT, htri,
    End.finrank_iInf_maxGenEigenspace_tensor (commute_seriesMode V.typeOne.1)
      (commute_seriesMode W.typeOne.1), AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, hcV, hcW]
  set S := ((qCharacter C q V).coeff.support ×ˢ (qCharacter C q W).coeff.support).filter
    fun ab => ab.1 + ab.2 = m
  rw [← Finset.sum_product', ← Finset.sum_filter,
    finsum_mem_eq_sum_of_inter_support_eq (t := S.image fun ab => (E ab.1, E ab.2))]
  · rw [Finset.sum_image fun a _ b _ hab => Prod.ext (hE (congrArg Prod.fst hab))
      (hE (congrArg Prod.snd hab))]
    push_cast
    rfl
  -- every eigenvalue comes from a monomial
  have hmonV : ∀ r, pV r ≠ 0 → ∃ n, r = E n := fun r hr => by
    obtain ⟨n, hn⟩ := exists_monomial hC hC.shortStrings V.typeOne hq (p := r ∘ e) <| by
      rw [lSpace_eq_iInf_seriesMode]
      intro h0
      refine hr ?_
      simp only [pV]
      rw [Submodule.finrank_eq_zero, ← h0]
      simp [e]
    exact ⟨n, funext fun x => by simpa [E] using congrFun hn (e.symm x)⟩
  have hmonW : ∀ r, pW r ≠ 0 → ∃ n, r = E n := fun r hr => by
    obtain ⟨n, hn⟩ := exists_monomial hC hC.shortStrings W.typeOne hq (p := r ∘ e) <| by
      rw [lSpace_eq_iInf_seriesMode]
      intro h0
      refine hr ?_
      simp only [pW]
      rw [Submodule.finrank_eq_zero, ← h0]
      simp [e]
    exact ⟨n, funext fun x => by simpa [E] using congrFun hn (e.symm x)⟩
  ext ⟨r, r'⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_image,
    Set.mem_image, Finset.mem_coe, mul_ne_zero_iff]
  refine ⟨fun ⟨hconv, hne⟩ => ⟨?_, hne⟩, fun ⟨⟨⟨a, b⟩, hab, he⟩, hne⟩ => ⟨?_, hne⟩⟩
  · obtain ⟨a, rfl⟩ := hmonV r hne.1
    obtain ⟨b, rfl⟩ := hmonW r' hne.2
    refine ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 ?_,
      Finsupp.mem_support_iff.2 ?_⟩, hE ?_⟩, rfl⟩
    · rw [hcV]; exact_mod_cast hne.1
    · rw [hcW]; exact_mod_cast hne.2
    · exact (funext fun x => (sum_monomialEigen_mul a b x).symm).trans hconv
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [Finset.mem_filter] at hab
    rw [← hab.2]
    exact funext fun x => sum_monomialEigen_mul a b x

end QuantumGroup.QuantumAffine
