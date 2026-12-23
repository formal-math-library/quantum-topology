import Canon.Lemmas.Soergel.Yified.BasepointChange
import Canon.Lemmas.Soergel.Yified.BoxEquiv
import Canon.Lemmas.Soergel.Yified.BoxSwap
import Canon.Lemmas.Soergel.Yified.CycleContraction
import Canon.Lemmas.Soergel.Yified.TautologicalEquiv

/-!
# The tautological operators and the exchange of two factors

Two twisted actions act on the Hochschild cohomology of `boxtimes M N` through homotopies for the
`n + n` slots, linked by the permutation that alternates between the two blocks. The operators of
`M.tensor N` differ from the ones of the slots by null homotopic operators, the exchange of the
factors exchanges the slots, and moving the base point by one slot changes nothing up to
homotopy.

## Main results

* `Soergel.TwistedAction.exists_trace_homotopy`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

theorem comp_hThree_eq {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {f : V →ₗ[k] W} {a b c : Module.End k V} {a' b' c' : Module.End k W}
    (ha : f ∘ₗ a = a' ∘ₗ f) (hb : f ∘ₗ b = b' ∘ₗ f) (hc : f ∘ₗ c = c' ∘ₗ f) :
    ∀ l : ℕ, f ∘ₗ hThree l a b c = hThree l a' b' c' ∘ₗ f
  | 0 => by simp [hThree]
  | l + 1 => by
    rw [hThree, hThree, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_add,
      LinearMap.add_comp, comp_hTwo_eq hb hc, ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc,
      comp_hThree_eq ha hb hc l, LinearMap.comp_assoc]

theorem comp_mul_eq {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {f : V →ₗ[k] W} {a b : Module.End k V} {a' b' : Module.End k W}
    (ha : f ∘ₗ a = a' ∘ₗ f) (hb : f ∘ₗ b = b' ∘ₗ f) : f ∘ₗ (a * b) = (a' * b') ∘ₗ f := by
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ha,
    LinearMap.comp_assoc, hb, LinearMap.comp_assoc]

theorem comp_coe_hThree_eq {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {A : Subalgebra k (Module.End k V)} {f : V →ₗ[k] W} {a b c : A}
    {a' b' c' : Module.End k W} (ha : f ∘ₗ (a : Module.End k V) = a' ∘ₗ f)
    (hb : f ∘ₗ (b : Module.End k V) = b' ∘ₗ f) (hc : f ∘ₗ (c : Module.End k V) = c' ∘ₗ f) (l : ℕ) :
    f ∘ₗ ((hThree l a b c : A) : Module.End k V) = hThree l a' b' c' ∘ₗ f :=
  (congrArg (f ∘ₗ ·) (map_hThree A.val l a b c)).trans (comp_hThree_eq ha hb hc l)

/-- Operators that correspond up to homotopy along three maps, the first invertible, correspond up
to homotopy along the composite. -/
theorem exists_conjugate_homotopy {k V V' W W' : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    {F : V →ₗ[k] W} {G : W →ₗ[k] V} {S : V →ₗ[k] V'} {F' : V' →ₗ[k] W'}
    {a b D Z H : Module.End k V} {a' D' Z' : Module.End k V'} {A E : Module.End k W}
    {A' E' : Module.End k W'} (hG : ∀ w, F (G w) = w) (hG' : ∀ v, G (F v) = v)
    (hF : F ∘ₗ (a + (D * Z + Z * D)) = A ∘ₗ F) (hF' : F' ∘ₗ (a' + (D' * Z' + Z' * D')) = A' ∘ₗ F')
    (hb : S ∘ₗ b = a' ∘ₗ S) (hH : a - b = D * H + H * D) (hS : D' ∘ₗ S = S ∘ₗ D)
    (hD : F ∘ₗ D = E ∘ₗ F) (hD' : F' ∘ₗ D' = E' ∘ₗ F') :
    ∃ K : W →ₗ[k] W', A' ∘ₗ (F' ∘ₗ S ∘ₗ G) - (F' ∘ₗ S ∘ₗ G) ∘ₗ A = E' ∘ₗ K + K ∘ₗ E := by
  refine ⟨F' ∘ₗ (Z' ∘ₗ S - S ∘ₗ Z - S ∘ₗ H) ∘ₗ G, LinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, F v = w := ⟨G w, hG w⟩
  have hs : ∀ x, S (D x) = D' (S x) := fun x => (LinearMap.congr_fun hS x).symm
  have hd : ∀ x, E' (F' x) = F' (D' x) := fun x => (LinearMap.congr_fun hD' x).symm
  have h₁ := LinearMap.congr_fun hF v
  have h₂ := LinearMap.congr_fun hF' (S v)
  have h₃ := LinearMap.congr_fun hb v
  have h₄ := congrArg (fun x => F' (S x)) (LinearMap.congr_fun hH v)
  have h₅ := LinearMap.congr_fun hD v
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub,
    Module.End.mul_apply, hs] at h₁ h₂ h₃ h₄ h₅ ⊢
  rw [← h₁, ← h₅]
  simp only [map_add, hG', hs, hd, ← h₂, ← h₃] at h₄ ⊢
  linear_combination (norm := abel) -h₄

section

variable {k : Type} [CommRing k] {ι κ κ' : Type} [Fintype κ] [Fintype κ'] {V : Type}
  [AddCommGroup V] [Module k V]

/-- When all variables are identified, the differential depends only on the sum of the `ξ`. -/
theorem extensionDifferential_eq_of_sum_eq {lab : κ → ι} {lab' : κ' → ι} {c : ι}
    (hlab : ∀ i, lab i = c) (hlab' : ∀ i, lab' i = c) {d : Module.End k V}
    {ξ : κ → Module.End k V} {ξ' : κ' → Module.End k V} (h : ∑ i, ξ i = ∑ i, ξ' i) :
    extensionDifferential lab d ξ = extensionDifferential lab' d ξ' := by
  simp only [extensionDifferential, hlab, hlab', ← Finset.mul_sum, ← map_sum, h]

/-- A map of coefficients intertwines the operators `l a ^ (l - 1) ∂/∂y + u`. -/
theorem lTensor_comp_class {W : Type} [AddCommGroup W] [Module k W] {f : V →ₗ[k] W} (c : ι)
    {a u : Module.End k V} {a' u' : Module.End k W} (ha : f ∘ₗ a = a' ∘ₗ f)
    (hu : f ∘ₗ u = u' ∘ₗ f) (l : ℕ) :
    LinearMap.lTensor (MvPolynomial ι k) f ∘ₗ
        (coeffDeriv V c * scalarEnd ι ((l : Module.End k V) * a ^ (l - 1)) + scalarEnd ι u) =
      (coeffDeriv W c * scalarEnd ι ((l : Module.End k W) * a' ^ (l - 1)) + scalarEnd ι u') ∘ₗ
        LinearMap.lTensor (MvPolynomial ι k) f :=
  TensorProduct.ext' fun p v => by
    have h₁ := LinearMap.congr_fun (comp_pow_eq ha (l - 1)) v
    have h₂ := LinearMap.congr_fun hu v
    simp only [LinearMap.comp_apply] at h₁ h₂
    simp [coeffDeriv, coeffEnd_tmul, scalarEnd_tmul, - map_pow, h₁, h₂,
      TensorProduct.smul_tmul']

end

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n))

theorem commute_hochschildX_hochschildEnd (i : Fin n) (f : M.biCentralizer) :
    Commute (TwistedAction.hochschildX M S i) (M.hochschildEnd S f) :=
  (show Commute (⟨M.xl i, TwistedAction.xl_mem_biCentralizer M i⟩ : M.biCentralizer) f from
    Subtype.ext (mem_leftCentralizer.mp f.2.1 i).eq.symm).map _

theorem hochschildEnd_xr_univ (i : Fin n) :
    M.hochschildEnd Finset.univ ⟨M.xr i, TwistedAction.xr_mem_biCentralizer M i⟩ =
      TwistedAction.hochschildX M Finset.univ i := by
  rw [TwistedAction.hochschildX, eq_comm, ← sub_eq_zero, ← map_sub]
  exact M.hochschildEnd_theta Finset.univ (Finset.mem_univ i)

/-- A tensor product of an operator of each factor, one of them even, goes to the exchanged
tensor product. -/
theorem signedSwap_comp_map_even (M N : BimoduleComplex k n) {f : Module.End k M.carrier}
    {g : Module.End k N.carrier} {p q p' q' : ℤ} (hf : M.HasBidegree f p q)
    (hg : N.HasBidegree g p' q') (hq : Even q) (hq' : Even q') :
    (signedSwap M N).toLinearMap ∘ₗ TensorProduct.map f g =
      TensorProduct.map g f ∘ₗ (signedSwap M N).toLinearMap := by
  refine tensor_ext_of_piece M N fun a b a' b' m m' hm hm' => ?_
  have h : koszulUnit k (b + q) (b' + q') = koszulUnit k b b' := by
    rw [koszulUnit, koszulUnit]
    congr 2
    rw [Int.negOnePow_eq_iff, show (b + q) * (b' + q') - b * b' = b * q' + q * (b' + q') by ring]
    exact (hq'.mul_left b).add (hq.mul_right _)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    signedSwap_tmul M N (hf a b m hm) (hg a' b' m' hm'), signedSwap_tmul M N hm hm', map_smul, h]

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}
  {σ τ : Equiv.Perm (Fin n)}

/-- A tensor product of an operator of each factor, as an operator of `boxtimes M N`. -/
abbrev boxOp (f : M.biCentralizer) (g : N.biCentralizer) : (boxtimes M N).biCentralizer :=
  ⟨TensorProduct.map f.1 g.1, mem_biCentralizer_of_mem_biHom (tensorProductMap_mem_biHom
    (mem_biHom_of_mem_biCentralizer f.2) (mem_biHom_of_mem_biCentralizer g.2))⟩

/-- The sign of the homological degree, as an operator that commutes with both actions. -/
abbrev signOp (M : BimoduleComplex k n) : M.biCentralizer :=
  ⟨M.sign, mem_biCentralizer_of_mem_biHom (IsBimodHom.sign M).mem_biHom⟩

/-- The permutation of the slots: the slot `i` of the first block is linked with the slot `σ i`
of the second, and the slot `q` of the second with the slot `τ q` of the first. -/
abbrev boxPerm (σ τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n ⊕ Fin n) :=
  (Equiv.sumCongr σ τ).trans (Equiv.sumComm (Fin n) (Fin n))

/-- The variable of a slot on Hochschild cohomology. -/
abbrev boxX (M N : BimoduleComplex k n) (p : Fin n ⊕ Fin n) :
    Module.End k ((boxtimes M N).HochschildTotal Finset.univ) :=
  hochschildX (boxtimes M N) Finset.univ (Sum.elim (Fin.castAdd n) (Fin.natAdd n) p)

/-- The homotopy of a slot. -/
abbrev boxSlotOp (T : TwistedAction M σ) (T' : TwistedAction N τ) :
    Fin n ⊕ Fin n → (boxtimes M N).biCentralizer :=
  Sum.elim (fun i => boxOp ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ 1)
    fun q => boxOp (signOp M) ⟨T'.ξ q, T'.xi_mem_biCentralizer q⟩

/-- The homotopy of a slot on Hochschild cohomology. -/
abbrev boxSlotXi (T : TwistedAction M σ) (T' : TwistedAction N τ) (p : Fin n ⊕ Fin n) :
    Module.End k ((boxtimes M N).HochschildTotal Finset.univ) :=
  (boxtimes M N).hochschildEnd Finset.univ (boxSlotOp T T' p)

/-- The higher homotopy of the two factors with the correction for the base slot `p`. -/
abbrev boxClass (T : TwistedAction M σ) (T' : TwistedAction N τ) (p : Fin n ⊕ Fin n) (l : ℕ) :
    Module.End k ((boxtimes M N).HochschildTotal Finset.univ) :=
  (boxtimes M N).hochschildEnd Finset.univ
      (boxOp ⟨T.u l, T.u_mem_biCentralizer l⟩ 1 + boxOp 1 ⟨T'.u l, T'.u_mem_biCentralizer l⟩) +
    cycleCorrection (boxPerm σ τ) (boxX M N) (boxSlotXi T T') p l

/-- The differential in which all slots carry the variable `c`. -/
abbrev slotD {ι : Type} (T : TwistedAction M σ) (T' : TwistedAction N τ) (c : ι) :
    Module.End k (MvPolynomial ι k ⊗[k] (boxtimes M N).HochschildTotal Finset.univ) :=
  extensionDifferential (fun _ => c) ((boxtimes M N).hochschildDifferential Finset.univ)
    (boxSlotXi T T')

variable (T : TwistedAction M σ) (T' : TwistedAction N τ)

theorem boxtimes_xl_castAdd (i : Fin n) :
    (boxtimes M N).xl (Fin.castAdd n i) = TensorProduct.map (M.xl i) LinearMap.id :=
  Fin.addCases_left (motive := fun _ => Module.End k (TensorProduct k M.carrier N.carrier))
    (left := fun q => TensorProduct.map (M.xl q) LinearMap.id)
    (right := fun q => TensorProduct.map (M.xr q) LinearMap.id) i

theorem boxtimes_xl_natAdd (i : Fin n) :
    (boxtimes M N).xl (Fin.natAdd n i) = TensorProduct.map (M.xr i) LinearMap.id :=
  Fin.addCases_right (motive := fun _ => Module.End k (TensorProduct k M.carrier N.carrier))
    (left := fun q => TensorProduct.map (M.xl q) LinearMap.id)
    (right := fun q => TensorProduct.map (M.xr q) LinearMap.id) i

theorem boxtimes_xr_castAdd (i : Fin n) :
    (boxtimes M N).xr (Fin.castAdd n i) = TensorProduct.map LinearMap.id (N.xr i) :=
  Fin.addCases_left (motive := fun _ => Module.End k (TensorProduct k M.carrier N.carrier))
    (left := fun q => TensorProduct.map LinearMap.id (N.xr q))
    (right := fun q => TensorProduct.map LinearMap.id (N.xl q)) i

theorem boxtimes_xr_natAdd (i : Fin n) :
    (boxtimes M N).xr (Fin.natAdd n i) = TensorProduct.map LinearMap.id (N.xl i) :=
  Fin.addCases_right (motive := fun _ => Module.End k (TensorProduct k M.carrier N.carrier))
    (left := fun q => TensorProduct.map LinearMap.id (N.xr q))
    (right := fun q => TensorProduct.map LinearMap.id (N.xl q)) i

theorem commute_boxX (p : Fin n ⊕ Fin n) (f : (boxtimes M N).biCentralizer) :
    Commute (boxX M N p) ((boxtimes M N).hochschildEnd Finset.univ f) :=
  (boxtimes M N).commute_hochschildX_hochschildEnd _ _ f

theorem boxOp_mul (f f' : M.biCentralizer) (g g' : N.biCentralizer) :
    boxOp f g * boxOp f' g' = boxOp (f * f') (g * g') :=
  Subtype.ext (TensorProduct.ext' fun _ _ => rfl)

theorem boxOp_add_left (f f' : M.biCentralizer) (g : N.biCentralizer) :
    boxOp (f + f') g = boxOp f g + boxOp f' g :=
  Subtype.ext (TensorProduct.map_add_left _ _ _)

theorem boxOp_add_right (f : M.biCentralizer) (g g' : N.biCentralizer) :
    boxOp f (g + g') = boxOp f g + boxOp f g' :=
  Subtype.ext (TensorProduct.map_add_right _ _ _)

theorem boxOp_zero_left (g : N.biCentralizer) : boxOp (0 : M.biCentralizer) g = 0 :=
  Subtype.ext (TensorProduct.map_zero_left _)

theorem boxOp_zero_right (f : M.biCentralizer) : boxOp f (0 : N.biCentralizer) = 0 :=
  Subtype.ext (TensorProduct.map_zero_right _)

theorem signOp_mul_signOp (M : BimoduleComplex k n) : signOp M * signOp M = 1 :=
  Subtype.ext M.sign_comp_sign

theorem signOp_anticomm {f : M.biCentralizer} {p q : ℤ} (hf : M.HasBidegree f.1 p q)
    (hq : Odd q) : signOp M * f + f * signOp M = 0 :=
  Subtype.ext (add_eq_zero_iff_eq_neg.mpr (hf.sign_anticomm hq))

theorem boxSlotXi_anticomm (p q : Fin n ⊕ Fin n) :
    boxSlotXi T T' p * boxSlotXi T T' q = -(boxSlotXi T T' q * boxSlotXi T T' p) := by
  rw [eq_neg_iff_add_eq_zero, boxSlotXi, boxSlotXi, ← map_mul, ← map_mul, ← map_add]
  refine (congrArg _ ?_).trans (map_zero _)
  have hs := fun i => signOp_anticomm (f := ⟨T.ξ i, T.xi_mem_biCentralizer i⟩)
    (T.hasBidegree_ξ i) odd_neg_one
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [boxSlotOp, Sum.elim_inl, Sum.elim_inr, boxOp_mul, mul_one, one_mul,
      signOp_mul_signOp]
  · rw [← boxOp_add_left, show (⟨T.ξ i, _⟩ : M.biCentralizer) * ⟨T.ξ j, T.xi_mem_biCentralizer j⟩
      + ⟨T.ξ j, T.xi_mem_biCentralizer j⟩ * ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ = 0 from Subtype.ext
      (add_eq_zero_iff_eq_neg.mpr (T.isTwistedAction.ξ_ξ i j)), boxOp_zero_left]
  · rw [← boxOp_add_left, add_comm (⟨T.ξ i, _⟩ * signOp M), hs, boxOp_zero_left]
  · rw [← boxOp_add_left, hs, boxOp_zero_left]
  · rw [← boxOp_add_right, show (⟨T'.ξ i, _⟩ : N.biCentralizer) *
      ⟨T'.ξ j, T'.xi_mem_biCentralizer j⟩ + ⟨T'.ξ j, T'.xi_mem_biCentralizer j⟩ *
      ⟨T'.ξ i, T'.xi_mem_biCentralizer i⟩ = 0 from Subtype.ext
      (add_eq_zero_iff_eq_neg.mpr (T'.isTwistedAction.ξ_ξ i j)), boxOp_zero_right]

theorem boxSlotXi_sq (p : Fin n ⊕ Fin n) : boxSlotXi T T' p * boxSlotXi T T' p = 0 := by
  rw [boxSlotXi, ← map_mul]
  refine (congrArg _ ?_).trans (map_zero _)
  rcases p with i | i <;> simp only [boxSlotOp, Sum.elim_inl, Sum.elim_inr, boxOp_mul]
  · rw [show (⟨T.ξ i, _⟩ : M.biCentralizer) * ⟨T.ξ i, _⟩ = 0 from
      Subtype.ext (T.isTwistedAction.ξ_sq i), boxOp_zero_left]
  · rw [show (⟨T'.ξ i, _⟩ : N.biCentralizer) * ⟨T'.ξ i, _⟩ = 0 from
      Subtype.ext (T'.isTwistedAction.ξ_sq i), boxOp_zero_right]

theorem boxtimes_d_eq :
    (⟨(boxtimes M N).d, d_mem_biCentralizer (boxtimes M N)⟩ : (boxtimes M N).biCentralizer) =
      boxOp ⟨M.d, d_mem_biCentralizer M⟩ 1 + boxOp (signOp M) ⟨N.d, d_mem_biCentralizer N⟩ :=
  Subtype.ext (TensorProduct.ext' fun _ _ => rfl)

theorem hochschildDifferential_boxSlotXi (p : Fin n ⊕ Fin n) :
    (boxtimes M N).hochschildDifferential Finset.univ * boxSlotXi T T' p +
        boxSlotXi T T' p * (boxtimes M N).hochschildDifferential Finset.univ =
      boxX M N p - boxX M N (boxPerm σ τ p) := by
  rw [boxSlotXi, hochschildDifferential, ← map_mul, ← map_mul, ← map_add,
    show (⟨(boxtimes M N).d, _⟩ : (boxtimes M N).biCentralizer) = _ from boxtimes_d_eq]
  rcases p with i | i
  · have hs : signOp M * ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ +
        ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ * signOp M = 0 :=
      signOp_anticomm (T.hasBidegree_ξ i) odd_neg_one
    have hd : (⟨M.d, d_mem_biCentralizer M⟩ : M.biCentralizer) *
        ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ + ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ *
          ⟨M.d, d_mem_biCentralizer M⟩ + ⟨M.xr (σ i), xr_mem_biCentralizer M (σ i)⟩ =
        ⟨M.xl i, xl_mem_biCentralizer M i⟩ :=
      Subtype.ext (eq_sub_iff_add_eq.mp (T.isTwistedAction.d_ξ i))
    simp only [boxX, hochschildX, Sum.elim_inl, boxPerm, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl, Sum.elim_inr]
    rw [eq_sub_iff_add_eq, ← map_add]
    refine congrArg _ ?_
    simp only [add_mul, mul_add, boxOp_mul, one_mul, mul_one]
    rw [add_add_add_comm, ← boxOp_add_left, ← boxOp_add_left, hs, boxOp_zero_left, add_zero,
      show (⟨(boxtimes M N).xl (Fin.natAdd n (σ i)), _⟩ : (boxtimes M N).biCentralizer) =
        boxOp ⟨M.xr (σ i), xr_mem_biCentralizer M (σ i)⟩ 1 from
          Subtype.ext (boxtimes_xl_natAdd _), ← boxOp_add_left, hd]
    exact Subtype.ext (boxtimes_xl_castAdd i).symm
  · have hs : signOp M * ⟨M.d, d_mem_biCentralizer M⟩ +
        ⟨M.d, d_mem_biCentralizer M⟩ * signOp M = 0 := signOp_anticomm hasBidegree_d odd_one
    have hd : (⟨N.d, d_mem_biCentralizer N⟩ : N.biCentralizer) *
        ⟨T'.ξ i, T'.xi_mem_biCentralizer i⟩ + ⟨T'.ξ i, T'.xi_mem_biCentralizer i⟩ *
          ⟨N.d, d_mem_biCentralizer N⟩ + ⟨N.xr (τ i), xr_mem_biCentralizer N (τ i)⟩ =
        ⟨N.xl i, xl_mem_biCentralizer N i⟩ :=
      Subtype.ext (eq_sub_iff_add_eq.mp (T'.isTwistedAction.d_ξ i))
    simp only [boxX, Sum.elim_inr, boxPerm, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr, Sum.elim_inl, ← hochschildEnd_xr_univ]
    rw [eq_sub_iff_add_eq, ← map_add]
    refine congrArg _ ?_
    simp only [add_mul, mul_add, boxOp_mul, one_mul, mul_one,
      signOp_mul_signOp]
    rw [add_add_add_comm, ← boxOp_add_left, add_comm (⟨M.d, _⟩ * signOp M), hs, boxOp_zero_left,
      zero_add, ← boxOp_add_right,
      show (⟨(boxtimes M N).xr (Fin.castAdd n (τ i)), _⟩ : (boxtimes M N).biCentralizer) =
        boxOp 1 ⟨N.xr (τ i), xr_mem_biCentralizer N (τ i)⟩ from
          Subtype.ext (boxtimes_xr_castAdd _), ← boxOp_add_right, hd]
    exact Subtype.ext (boxtimes_xr_natAdd i).symm

theorem boxD_eq_slotD {ι : Type} {lab : Fin n → ι} {c : ι} (hlab : ∀ i, lab i = c) :
    T.boxD T' lab = slotD T T' c := by
  refine extensionDifferential_eq_of_sum_eq hlab (fun _ => rfl) ?_
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp σ fun q => boxSlotXi T T' (Sum.inr q),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => map_add ((boxtimes M N).hochschildEnd Finset.univ)
    (boxSlotOp T T' (Sum.inl i)) (boxSlotOp T T' (Sum.inr (σ i)))

/-- The higher homotopy of a tensor product, on `boxtimes M N`. -/
abbrev boxHigher (l : ℕ) : (boxtimes M N).biCentralizer :=
  boxOp ⟨T.u l, T.u_mem_biCentralizer l⟩ 1 + boxOp 1 ⟨T'.u l, T'.u_mem_biCentralizer l⟩ +
    ∑ i, hThree l ⟨_, xl_mem_biCentralizer (boxtimes M N) (Fin.castAdd n i)⟩
        ⟨_, xl_mem_biCentralizer (boxtimes M N) (Fin.natAdd n (σ i))⟩
        ⟨_, xr_mem_biCentralizer (boxtimes M N) (Fin.castAdd n (τ (σ i)))⟩ *
      (boxSlotOp T T' (Sum.inl i) * boxSlotOp T T' (Sum.inr (σ i)))

theorem mkQ_boxHigher (l : ℕ) (v : (boxtimes M N).carrier) :
    (T.tensor T').u l (boxQuot M N v) = boxQuot M N ((boxHigher T T' l).1 v) := by
  have hL : ∀ f : M.biCentralizer, boxQuot M N ∘ₗ (boxOp f (1 : N.biCentralizer)).1 =
      tensorLeftEnd M N ⟨f.1, f.2.2⟩ ∘ₗ boxQuot M N := fun f =>
    TensorProduct.ext' fun _ _ => rfl
  have hR : ∀ f : N.biCentralizer, boxQuot M N ∘ₗ (boxOp (1 : M.biCentralizer) f).1 =
      tensorRightEnd M N ⟨f.1, f.2.1⟩ ∘ₗ boxQuot M N := fun f =>
    TensorProduct.ext' fun _ _ => rfl
  have hs : ∀ q, boxQuot M N ∘ₗ (boxSlotOp T T' (Sum.inr q)).1 =
      (tensorSign M N * tensorRightEnd M N
        ⟨T'.ξ q, xi_mem_leftCentralizer T'.isTwistedAction q⟩) ∘ₗ boxQuot M N := fun q =>
    TensorProduct.ext' fun _ _ => rfl
  have hxl : ∀ i, boxQuot M N ∘ₗ (boxtimes M N).xl (Fin.castAdd n i) =
      tensorLeftEnd M N ⟨M.xl i, M.xl_mem_rightCentralizer i⟩ ∘ₗ boxQuot M N := fun i =>
    (congrArg (boxQuot M N ∘ₗ ·) (boxtimes_xl_castAdd i)).trans
      (hL ⟨M.xl i, xl_mem_biCentralizer M i⟩)
  have hxm : ∀ i, boxQuot M N ∘ₗ (boxtimes M N).xl (Fin.natAdd n i) =
      tensorLeftEnd M N ⟨M.xr i, M.xr_mem_rightCentralizer i⟩ ∘ₗ boxQuot M N := fun i =>
    (congrArg (boxQuot M N ∘ₗ ·) (boxtimes_xl_natAdd i)).trans
      (hL ⟨M.xr i, xr_mem_biCentralizer M i⟩)
  have hxr : ∀ i, boxQuot M N ∘ₗ (boxtimes M N).xr (Fin.castAdd n i) =
      tensorRightEnd M N ⟨N.xr i, N.xr_mem_leftCentralizer i⟩ ∘ₗ boxQuot M N := fun i =>
    (congrArg (boxQuot M N ∘ₗ ·) (boxtimes_xr_castAdd i)).trans
      (hR ⟨N.xr i, xr_mem_biCentralizer N i⟩)
  change (T.tensor T').u l (boxQuot M N v) = boxQuot M N ((boxHigher T T' l).1 v)
  simp only [boxHigher, AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
    LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum,
    TwistedAction.tensor_u T T' le_top,
    tensorHigher]
  have h₁ := LinearMap.congr_fun (hL ⟨T.u l, T.u_mem_biCentralizer l⟩) v
  have h₁' := LinearMap.congr_fun (hR ⟨T'.u l, T'.u_mem_biCentralizer l⟩) v
  simp only [LinearMap.comp_apply] at h₁ h₁'
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) h₁.symm h₁'.symm)
    (Finset.sum_congr rfl fun i _ => ?_)
  have h3 := comp_coe_hThree_eq (A := (boxtimes M N).biCentralizer)
    (a := ⟨_, xl_mem_biCentralizer (boxtimes M N) (Fin.castAdd n i)⟩)
    (b := ⟨_, xl_mem_biCentralizer (boxtimes M N) (Fin.natAdd n (σ i))⟩)
    (c := ⟨_, xr_mem_biCentralizer (boxtimes M N) (Fin.castAdd n (τ (σ i)))⟩)
    (hxl i) (hxm (σ i)) (hxr (τ (σ i))) l
  have h2 := comp_mul_eq (hL ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) (hs (σ i))
  have h := LinearMap.congr_fun (comp_mul_eq h3 h2) v
  simp only [LinearMap.comp_apply] at h
  exact h.symm

/-- On Hochschild cohomology the corrected homotopy of `M.tensor N` is that of the slots up to a
null homotopic operator that is compatible with the homotopies of the slots. -/
theorem exists_box_correction (hM : M.RightFree) {r : Fin n}
    (hσ : ∀ i, (τ * σ).SameCycle r i) (l : ℕ) :
    ∃ Z : Module.End k ((boxtimes M N).HochschildTotal Finset.univ),
      (∀ q, boxSlotXi T T' q * Z + Z * boxSlotXi T T' q = 0) ∧
      (boxHochschildEquiv N hM).toLinearMap ∘ₗ (boxClass T T' (Sum.inl r) l +
          ((boxtimes M N).hochschildDifferential Finset.univ * Z +
            Z * (boxtimes M N).hochschildDifferential Finset.univ)) =
        (T.tensor T').hochschildClass Finset.univ r l ∘ₗ
          (boxHochschildEquiv N hM).toLinearMap := by
  obtain ⟨Z, hZ, -, hB⟩ := exists_cycleCorrection_contraction (σ := σ) (τ := τ) (x := boxX M N)
    (ξ := boxSlotXi T T') (fun p q => commute_boxX p _) (fun p => commute_boxX p _)
    (fun p q => commute_boxX p _) (boxSlotXi_anticomm T T')
    (fun i => hochschildDifferential_boxSlotXi T T' (Sum.inl i))
    (fun i => hochschildDifferential_boxSlotXi T T' (Sum.inr i)) hσ l
  refine ⟨Z, hZ, ?_⟩
  set e := boxHochschildEquiv N hM
  set φ := e.conjRingEquiv
  have hφ : ∀ {a b}, e.toLinearMap ∘ₗ a = b ∘ₗ e.toLinearMap → φ a = b := fun {a b} h =>
    LinearMap.ext fun w => by
      have := LinearMap.congr_fun h (e.symm w)
      simpa [φ] using this
  suffices key : φ (boxClass T T' (Sum.inl r) l +
      ((boxtimes M N).hochschildDifferential Finset.univ * Z +
        Z * (boxtimes M N).hochschildDifferential Finset.univ)) =
      (T.tensor T').hochschildClass Finset.univ r l by
    rw [← key]
    exact LinearMap.ext fun v => by simp [φ]
  have hu : φ ((boxtimes M N).hochschildEnd Finset.univ (boxHigher T T' l)) =
      (T.tensor T').hochschildU Finset.univ l := by
    refine hφ (boxHochschildEquiv_hochschildEnd hM (boxHigher T T' l)
      ⟨(T.tensor T').u l, (T.tensor T').u_mem_biCentralizer l⟩ fun v => T.mkQ_boxHigher T' l v)
  have hx : ∀ i, φ (boxX M N (Sum.inl i)) = hochschildX (M.tensor N) Finset.univ i := fun i =>
    hφ (boxHochschildEquiv_hochschildEnd hM _ ⟨_, xl_mem_biCentralizer (M.tensor N) i⟩ fun v => by
      refine LinearMap.congr_fun (f := (M.tensor N).xl i ∘ₗ boxQuot M N)
        (g := boxQuot M N ∘ₗ (boxtimes M N).xl (Fin.castAdd n i))
        (TensorProduct.ext' fun m m' => ?_) v
      rw [boxtimes_xl_castAdd]
      rfl)
  have hξ : ∀ i, φ (boxSlotXi T T' (Sum.inl i) + boxSlotXi T T' (Sum.inr (σ i))) =
      (T.tensor T').hochschildXi Finset.univ i := fun i => by
    rw [boxSlotXi, boxSlotXi, ← map_add ((boxtimes M N).hochschildEnd Finset.univ)]
    exact hφ (boxHochschildEquiv_hochschildEnd hM (T.boxXi T' i)
      ⟨(T.tensor T').ξ i, (T.tensor T').xi_mem_biCentralizer i⟩ (T.mkQ_boxXi T' i))
  rw [show (boxtimes M N).hochschildDifferential Finset.univ * Z +
      Z * (boxtimes M N).hochschildDifferential Finset.univ = _ from hB.symm,
    hochschildClass, ← hu, ← funext hx, ← funext hξ,
    show cycleCorrection (τ * σ) (fun i => φ (boxX M N (Sum.inl i)))
      (fun i => φ (boxSlotXi T T' (Sum.inl i) + boxSlotXi T T' (Sum.inr (σ i)))) r l = φ _ from
      (IsTwistedAction.map_cycleCorrection φ.toRingHom _ _ _ _ _).symm, ← map_add]
  refine congrArg φ ?_
  simp only [boxClass, boxHigher, map_add, map_sum, map_mul, map_hThree, hochschildEnd_xr_univ,
    boxX,
    Sum.elim_inl, Sum.elim_inr, hochschildX, boxSlotXi]
  abel

theorem swapHochschild_comp_boxX (p : Fin n ⊕ Fin n) :
    swapHochschild M N ∘ₗ boxX M N p = boxX N M p.swap ∘ₗ swapHochschild M N := by
  have hid : ∀ P : BimoduleComplex k n, P.HasBidegree LinearMap.id 0 0 :=
    fun P a b m hm => by simpa using hm
  rcases p with i | i
  · simp only [boxX, Sum.swap_inl, Sum.elim_inl, Sum.elim_inr]
    rw [← hochschildEnd_xr_univ (boxtimes N M), hochschildX]
    refine swapHochschild_hochschildEnd M N fun v => ?_
    refine (LinearMap.congr_fun (boxtimes_xr_natAdd i) _).trans (Eq.trans ?_
      (congrArg (swapCarrier M N) (LinearMap.congr_fun (boxtimes_xl_castAdd i) v).symm))
    exact (LinearMap.congr_fun (signedSwap_comp_map_even M N (hasBidegree_xl i) (hid N)
      Even.zero Even.zero) v).symm
  · simp only [boxX, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr]
    rw [← hochschildEnd_xr_univ (boxtimes N M), hochschildX]
    refine swapHochschild_hochschildEnd M N fun v => ?_
    refine (LinearMap.congr_fun (boxtimes_xr_castAdd i) _).trans (Eq.trans ?_
      (congrArg (swapCarrier M N) (LinearMap.congr_fun (boxtimes_xl_natAdd i) v).symm))
    exact (LinearMap.congr_fun (signedSwap_comp_map_even M N (hasBidegree_xr i) (hid N)
      Even.zero Even.zero) v).symm

/-- The exchange of the factors carries the operator of a slot to that of the exchanged slot. -/
theorem swapHochschild_comp_boxClass (p : Fin n ⊕ Fin n) (l : ℕ) :
    swapHochschild M N ∘ₗ boxClass T T' p l =
      boxClass T' T p.swap l ∘ₗ swapHochschild M N := by
  let e : (boxtimes M N).HochschildTotal Finset.univ ≃ₗ[k]
      (boxtimes N M).HochschildTotal Finset.univ :=
    LinearEquiv.ofLinearMap (swapHochschild M N) (swapHochschild N M)
    (swapHochschild_comp_swapHochschild N M) (swapHochschild_comp_swapHochschild M N)
  set φ := e.conjRingEquiv
  have hφ : ∀ {a b}, swapHochschild M N ∘ₗ a = b ∘ₗ swapHochschild M N → φ a = b := fun {a b} h =>
    LinearMap.ext fun w => by
      have h' := LinearMap.congr_fun h (e.symm w)
      simp only [LinearMap.comp_apply] at h'
      exact h'.trans (congrArg b (e.apply_symm_apply w))
  suffices key : φ (boxClass T T' p l) = boxClass T' T p.swap l by
    rw [← key]
    exact LinearMap.ext fun v =>
      congrArg (fun w => swapHochschild M N (boxClass T T' p l w)) (e.symm_apply_apply v).symm
  have hid : ∀ P : BimoduleComplex k n, P.HasBidegree (1 : P.biCentralizer).1 0 0 :=
    fun P a b m hm => by simpa using hm
  have hu : φ ((boxtimes M N).hochschildEnd Finset.univ
      (boxOp ⟨T.u l, T.u_mem_biCentralizer l⟩ 1 + boxOp 1 ⟨T'.u l, T'.u_mem_biCentralizer l⟩)) =
      (boxtimes N M).hochschildEnd Finset.univ
        (boxOp ⟨T'.u l, T'.u_mem_biCentralizer l⟩ 1 +
          boxOp 1 ⟨T.u l, T.u_mem_biCentralizer l⟩) := by
    refine hφ (swapHochschild_hochschildEnd M N fun v => ?_)
    have h₁ := LinearMap.congr_fun (signedSwap_comp_map_even M N (T.hasBidegree_u l) (hid N)
      (by decide) Even.zero) v
    have h₂ := LinearMap.congr_fun (signedSwap_comp_map_even M N (hid M) (T'.hasBidegree_u l)
      Even.zero (by decide)) v
    exact ((add_comm _ _).trans (congrArg₂ (· + ·) h₁ h₂).symm).trans
      (map_add (swapCarrier M N) _ _).symm
  have hx : (fun q => φ (boxX M N q)) = boxX N M ∘ Equiv.sumComm (Fin n) (Fin n) :=
    funext fun q => hφ (swapHochschild_comp_boxX q)
  have hξ : (fun q => φ (boxSlotXi T T' q)) =
      boxSlotXi T' T ∘ Equiv.sumComm (Fin n) (Fin n) := by
    refine funext fun q => hφ (swapHochschild_hochschildEnd M N fun v => ?_)
    rcases q with i | i
    · exact (LinearMap.congr_fun (signedSwap_comp_map_left M N (T.hasBidegree_ξ i)) v).symm
    · exact (LinearMap.congr_fun (signedSwap_comp_map_right M N (T'.hasBidegree_ξ i)) v).symm
  have hp : ((Equiv.sumComm (Fin n) (Fin n)).trans (boxPerm τ σ)).trans
      (Equiv.sumComm (Fin n) (Fin n)).symm = boxPerm σ τ :=
    Equiv.ext fun q => by cases q <;> rfl
  rw [boxClass, boxClass, map_add, hu,
    show φ (cycleCorrection (boxPerm σ τ) (boxX M N) (boxSlotXi T T') p l) = _ from
      IsTwistedAction.map_cycleCorrection φ.toRingHom _ _ _ _ _]
  refine congrArg₂ (· + ·) rfl ?_
  change cycleCorrection (boxPerm σ τ) (fun q => φ (boxX M N q))
    (fun q => φ (boxSlotXi T T' q)) p l = _
  rw [hx, hξ, ← hp, cycleCorrection_comp_equiv]
  rfl

theorem labelledD_comp_boxHochschildEquiv (hM : M.RightFree) {ι : Type} {lab : Fin n → ι} {c : ι}
    (hlab : ∀ i, lab i = c) :
    LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv N hM).toLinearMap ∘ₗ slotD T T' c =
      (T.tensor T').labelledD lab ∘ₗ
        LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv N hM).toLinearMap := by
  rw [← boxD_eq_slotD T T' hlab]
  exact lTensor_extensionDifferential (boxHochschildEquiv N hM).toLinearMap lab
    (boxHochschildEquiv_hochschildEnd hM
      ⟨(boxtimes M N).d, d_mem_biCentralizer (boxtimes M N)⟩
      ⟨(M.tensor N).d, d_mem_biCentralizer (M.tensor N)⟩ fun _ => rfl)
    fun i => boxHochschildEquiv_hochschildEnd hM (T.boxXi T' i)
      ⟨(T.tensor T').ξ i, (T.tensor T').xi_mem_biCentralizer i⟩ (T.mkQ_boxXi T' i)

theorem boxPerm_sameCycle {r : Fin n} (hσ : ∀ i, (τ * σ).SameCycle r i) (p : Fin n ⊕ Fin n) :
    (boxPerm σ τ).SameCycle (Sum.inl r) p := by
  have hl : ∀ i, (boxPerm σ τ).SameCycle (Sum.inl r) (Sum.inl i) := fun i => by
    obtain ⟨m, rfl⟩ := (hσ i).exists_nat_pow_eq
    clear hσ
    induction m with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr ih)
  rcases p with i | i
  · exact hl i
  · have h := Equiv.Perm.sameCycle_apply_right.mpr (hl (σ.symm i))
    simpa [boxPerm] using h

/-- The trace isomorphism on Hochschild cohomology. -/
abbrev traceMap (hM : M.RightFree) (hN : N.RightFree) :
    (M.tensor N).HochschildTotal Finset.univ →ₗ[k] (N.tensor M).HochschildTotal Finset.univ :=
  (boxHochschildEquiv M hN).toLinearMap ∘ₗ swapHochschild M N ∘ₗ
    (boxHochschildEquiv N hM).symm.toLinearMap

/-- The trace isomorphism intertwines the corrected tautological operators for the base points
`r` and `σ r` up to homotopy. -/
theorem exists_trace_homotopy (hM : M.RightFree) (hN : N.RightFree) {ι : Type}
    {lab : Fin n → ι} {c : ι} (hlab : ∀ i, lab i = c) {r : Fin n}
    (hσ : ∀ i, (τ * σ).SameCycle r i) (hσ' : ∀ i, (σ * τ).SameCycle (σ r) i) (l : ℕ) :
    ∃ K : MvPolynomial ι k ⊗[k] (M.tensor N).HochschildTotal Finset.univ →ₗ[k]
        MvPolynomial ι k ⊗[k] (N.tensor M).HochschildTotal Finset.univ,
      (coeffDeriv _ c * scalarEnd ι ((l : Module.End k _) *
          hochschildX (N.tensor M) Finset.univ (σ r) ^ (l - 1)) +
          scalarEnd ι ((T'.tensor T).hochschildClass Finset.univ (σ r) l)) ∘ₗ
          LinearMap.lTensor (MvPolynomial ι k) (traceMap hM hN) -
        LinearMap.lTensor (MvPolynomial ι k) (traceMap hM hN) ∘ₗ
          (coeffDeriv _ c * scalarEnd ι ((l : Module.End k _) *
            hochschildX (M.tensor N) Finset.univ r ^ (l - 1)) +
            scalarEnd ι ((T.tensor T').hochschildClass Finset.univ r l)) =
        (T'.tensor T).labelledD lab ∘ₗ K + K ∘ₗ (T.tensor T').labelledD lab := by
  obtain ⟨Z, hZ, hF⟩ := exists_box_correction T T' hM hσ l
  obtain ⟨Z', hZ', hF'⟩ := exists_box_correction T' T hN hσ' l
  obtain ⟨W, Q, hW, -, hdQ, -, hξQ, hQ, hC⟩ := exists_cycleCorrection_apply (σ := boxPerm σ τ)
    (x := boxX M N) (ξ := boxSlotXi T T') (d := (boxtimes M N).hochschildDifferential Finset.univ)
    (fun p q => commute_boxX p _) (fun p => commute_boxX p _) (fun p q => commute_boxX p _)
    (boxSlotXi_anticomm T T') (boxSlotXi_sq T T') (hochschildDifferential_boxSlotXi T T')
    (boxPerm_sameCycle hσ) l
  have hA := extensionDifferential_homotopy (lab := fun _ : Fin n ⊕ Fin n => c) (c := c)
    (fun j => hW _ (fun p => (commute_boxX p _).symm) (boxSlotXi_anticomm T T' j)) hdQ
    (fun j => hξQ _ fun p => (commute_boxX p _).symm)
    (fun j => boxSlotXi_anticomm T T' j (Sum.inl r))
    ((congrArg (Q * ·) (hochschildDifferential_boxSlotXi T T' (Sum.inl r))).trans hQ)
    (hC.trans (by simp only [Finset.filter_true]))
  rw [map_sub, map_sub, mul_sub] at hA
  set H := scalarEnd ι W + coeffDeriv _ c * scalarEnd ι (Q * boxSlotXi T T' (Sum.inl r))
  have hS : slotD T' T c ∘ₗ LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N) =
      LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N) ∘ₗ slotD T T' c := by
    rw [← boxD_eq_slotD T T' hlab, ← boxD_eq_slotD T' T (lab := lab ∘ σ.symm) fun i => hlab _]
    exact T.boxD_comp_lTensor_swapHochschild T' lab fun i => (hlab _).trans (hlab i).symm
  have hF₁ := lTensor_comp_class c (LinearMap.ext fun v => LinearMap.congr_fun
    (boxHochschildEquiv_hochschildEnd hM _ ⟨_, xl_mem_biCentralizer (M.tensor N) r⟩ fun v => by
      refine LinearMap.congr_fun (f := (M.tensor N).xl r ∘ₗ boxQuot M N)
        (g := boxQuot M N ∘ₗ (boxtimes M N).xl (Fin.castAdd n r))
        (TensorProduct.ext' fun m m' => ?_) v
      rw [boxtimes_xl_castAdd]
      rfl) v :
      (boxHochschildEquiv N hM).toLinearMap ∘ₗ boxX M N (Sum.inl r) =
        hochschildX (M.tensor N) Finset.univ r ∘ₗ (boxHochschildEquiv N hM).toLinearMap) hF l
  have hF₃ := lTensor_comp_class c (LinearMap.ext fun v => LinearMap.congr_fun
    (boxHochschildEquiv_hochschildEnd hN _ ⟨_, xl_mem_biCentralizer (N.tensor M) (σ r)⟩ fun v => by
      refine LinearMap.congr_fun (f := (N.tensor M).xl (σ r) ∘ₗ boxQuot N M)
        (g := boxQuot N M ∘ₗ (boxtimes N M).xl (Fin.castAdd n (σ r)))
        (TensorProduct.ext' fun m m' => ?_) v
      rw [boxtimes_xl_castAdd]
      rfl) v :
      (boxHochschildEquiv M hN).toLinearMap ∘ₗ boxX N M (Sum.inl (σ r)) =
        hochschildX (N.tensor M) Finset.univ (σ r) ∘ₗ (boxHochschildEquiv M hN).toLinearMap) hF' l
  have hS' := lTensor_comp_class c (swapHochschild_comp_boxX (M := M) (N := N) (Sum.inr (σ r)))
    (swapHochschild_comp_boxClass T T' (Sum.inr (σ r)) l) l
  have hZD := extensionDifferential_scalarEnd_anticomm (ι := ι) (fun _ : Fin n ⊕ Fin n => c)
    (a := Z) (d := (boxtimes M N).hochschildDifferential Finset.univ) rfl hZ
  have hZD' := extensionDifferential_scalarEnd_anticomm (ι := ι) (fun _ : Fin n ⊕ Fin n => c)
    (a := Z') (d := (boxtimes N M).hochschildDifferential Finset.univ) rfl hZ'
  rw [map_add, ← hZD, ← add_assoc] at hF₁
  rw [map_add, ← hZD', ← add_assoc] at hF₃
  rw [show LinearMap.lTensor (MvPolynomial ι k) (traceMap hM hN) =
      LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv M hN).toLinearMap ∘ₗ
        LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N) ∘ₗ
          LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv N hM).symm.toLinearMap by
    simp only [traceMap, LinearMap.lTensor_comp]]
  refine exists_conjugate_homotopy (fun w => ?_) (fun w => ?_) hF₁ hF₃ hS' (Eq.trans ?_ hA) hS
    (labelledD_comp_boxHochschildEquiv T T' hM hlab)
    (labelledD_comp_boxHochschildEquiv T' T hN hlab)
  · rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    simp
  · rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    simp
  · simp only [boxClass, map_add]
    abel

end TwistedAction

end Soergel
