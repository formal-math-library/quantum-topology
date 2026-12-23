import Canon.Lemmas.Soergel.Yified.Box

/-!
# Exchanging the factors of a tensor product over the ground ring

The symmetry with the Koszul sign, together with the exchange of the two blocks of exterior
generators, identifies the Hochschild cohomology of `boxtimes M N` with that of `boxtimes N M`.
The generator of a slot goes to minus the generator of the corresponding slot of the other block.
For two twisted actions the differentials `HH(d) + ∑ y ξ` correspond.

## Main definitions

* `Soergel.BimoduleComplex.swapCochains`: the map on Koszul cochains.
* `Soergel.BimoduleComplex.swapHochschild`: the map on Hochschild cohomology.

## Main results

* `Soergel.TwistedAction.exists_swapEquiv`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

/-- The two exchanges of blocks undo each other. -/
theorem map_finAddFlip_map_finAddFlip {n : ℕ} (J : Finset (Fin (n + n))) :
    (J.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding).map
      (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding = J := by
  refine Eq.trans ?_ (map_symm_map_toEmbedding (finAddFlip : Equiv.Perm (Fin (n + n))) J)
  congr 1

/-- The exchange of the two blocks does not change `blockSign`. -/
theorem blockSign_map_finAddFlip {n : ℕ} (J : Finset (Fin (n + n))) :
    blockSign (J.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding) = blockSign J := by
  simp only [blockSign, Finset.filter_map, Finset.card_map]
  rw [mul_comm]
  congr 3 <;>
  · refine Finset.filter_congr fun j _ => ?_
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, finAddFlip_val]
    have := j.isLt
    split_ifs <;> omega

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The symmetry with the Koszul sign is its own inverse. -/
theorem signedSwap_signedSwap (M N : BimoduleComplex k n) (t : M.carrier ⊗[k] N.carrier) :
    signedSwap N M (signedSwap M N t) = t := by
  refine LinearMap.congr_fun
    (f := (signedSwap N M).toLinearMap ∘ₗ (signedSwap M N).toLinearMap) (g := LinearMap.id)
    (tensor_ext_of_piece M N fun a b a' b' m m' hm hm' => ?_) t
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, signedSwap_tmul M N hm hm',
    map_smul, signedSwap_tmul N M hm' hm, smul_smul, koszulUnit_comm b' b, koszulUnit_mul_self,
    one_smul, LinearMap.id_apply]

/-- An odd operator of the first factor becomes one of the second factor, with the sign. -/
theorem signedSwap_comp_map_left (M N : BimoduleComplex k n) {f : Module.End k M.carrier} {p : ℤ}
    (hf : M.HasBidegree f p (-1)) :
    (signedSwap M N).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id =
      TensorProduct.map N.sign f ∘ₗ (signedSwap M N).toLinearMap := by
  refine tensor_ext_of_piece M N fun a b a' b' m m' hm hm' => ?_
  have h : koszulUnit k b b' = koszulUnit k (b + -1) b' * ((b'.negOnePow : ℤ) : k) := by
    rw [← koszulUnit_succ_left, neg_add_cancel_right]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearMap.id_apply, signedSwap_tmul M N (hf a b m hm) hm', signedSwap_tmul M N hm hm',
    map_smul, N.sign_of_mem hm']
  rw [← TensorProduct.smul_tmul', smul_smul, h, mul_assoc, negOnePow_mul_self_cast, mul_one]

/-- An odd operator of the second factor, with the sign, becomes one of the first factor. -/
theorem signedSwap_comp_map_right (M N : BimoduleComplex k n) {g : Module.End k N.carrier}
    {p : ℤ} (hg : N.HasBidegree g p (-1)) :
    (signedSwap M N).toLinearMap ∘ₗ TensorProduct.map M.sign g =
      TensorProduct.map g LinearMap.id ∘ₗ (signedSwap M N).toLinearMap := by
  refine tensor_ext_of_piece M N fun a b a' b' m m' hm hm' => ?_
  have h : koszulUnit k b b' = koszulUnit k b (b' + -1) * ((b.negOnePow : ℤ) : k) := by
    rw [← koszulUnit_succ_right, neg_add_cancel_right]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearMap.id_apply, map_smul, M.sign_of_mem hm, signedSwap_tmul M N hm hm']
  rw [← TensorProduct.smul_tmul', map_smul, signedSwap_tmul M N hm (hg a' b' m' hm'), smul_smul,
    h, mul_comm]

/-- `signedSwap` between the two complexes in `n + n` variables. -/
def swapCarrier (M N : BimoduleComplex k n) :
    (boxtimes M N).carrier →ₗ[k] (boxtimes N M).carrier :=
  (signedSwap M N).toLinearMap

/-- `swapCarrier` exchanges the operators `theta` of the two blocks up to sign. -/
theorem swapCarrier_theta (M N : BimoduleComplex k n) (i : Fin (n + n))
    (v : (boxtimes M N).carrier) :
    swapCarrier M N ((boxtimes M N).theta ((finAddFlip : Equiv.Perm (Fin (n + n))) i) v) =
      -(boxtimes N M).theta i (swapCarrier M N v) := by
  induction i using Fin.addCases with
  | left q =>
    rw [finAddFlip_apply_castAdd, boxtimes_theta_natAdd, boxtimes_theta_castAdd]
    exact LinearMap.congr_fun (signedSwap_comp_innerTheta M N q) v
  | right q =>
    rw [finAddFlip_apply_natAdd, boxtimes_theta_natAdd, boxtimes_theta_castAdd]
    exact LinearMap.congr_fun (signedSwap_comp_outerTheta M N q) v

/-- The exchange of the factors on Koszul cochains: `signedSwap` on the value at the set with
exchanged blocks, with the sign `blockSign J * (-1) ^ |J|`. -/
def swapCochains (M N : BimoduleComplex k n) :
    (boxtimes M N).KoszulCochains Finset.univ →ₗ[k]
      (boxtimes N M).KoszulCochains Finset.univ :=
  LinearMap.pi fun J => ((blockSign J.1 * (-1) ^ J.1.card : ℤˣ) : ℤ) •
    (swapCarrier M N ∘ₗ LinearMap.proj
      ⟨J.1.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding, Finset.subset_univ _⟩)

theorem swapCochains_apply (M N : BimoduleComplex k n)
    (φ : (boxtimes M N).KoszulCochains Finset.univ)
    (J : {J : Finset (Fin (n + n)) // J ⊆ Finset.univ}) :
    swapCochains M N φ J = ((blockSign J.1 * (-1) ^ J.1.card : ℤˣ) : ℤ) • swapCarrier M N
      (φ ⟨J.1.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding, Finset.subset_univ _⟩) :=
  rfl

theorem swapCochains_swapCochains (M N : BimoduleComplex k n)
    (φ : (boxtimes M N).KoszulCochains Finset.univ) :
    swapCochains N M (swapCochains M N φ) = φ := by
  funext J
  rw [swapCochains_apply, swapCochains_apply, map_zsmul, smul_smul, blockSign_map_finAddFlip,
    Finset.card_map, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  exact (signedSwap_signedSwap M N _).trans
    (congrArg φ (Subtype.ext (map_finAddFlip_map_finAddFlip J.1)))

/-- The exterior generators of the two blocks are exchanged up to sign. -/
theorem swapCochains_exteriorMul (M N : BimoduleComplex k n) (i : Fin (n + n))
    (φ : (boxtimes M N).KoszulCochains Finset.univ) :
    swapCochains M N ((boxtimes M N).exteriorMul Finset.univ
        ((finAddFlip : Equiv.Perm (Fin (n + n))) i) φ) =
      -(boxtimes N M).exteriorMul Finset.univ i (swapCochains M N φ) := by
  funext J
  rw [Pi.neg_apply, swapCochains_apply, exteriorMul_apply, exteriorMul_apply]
  dsimp only
  have hmem : (finAddFlip : Equiv.Perm (Fin (n + n))) i ∈
      J.1.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding ↔ i ∈ J.1 := by
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  by_cases hi : i ∈ J.1
  · rw [if_pos (hmem.mpr hi), if_pos hi, swapCochains_apply, map_zsmul, smul_smul,
      smul_smul, ← neg_smul]
    have hφ : ∀ p q,
        φ ⟨(J.1.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding).erase
          ((finAddFlip : Equiv.Perm (Fin (n + n))) i), p⟩ =
        φ ⟨(J.1.erase i).map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding, q⟩ :=
      fun p q => congrArg φ (Subtype.ext (Finset.map_erase _ _ _).symm)
    rw [hφ _ (Finset.subset_univ _)]
    congr 1
    obtain ⟨I, hiI, hI⟩ : ∃ I, i ∉ I ∧ J.1 = insert i I :=
      ⟨J.1.erase i, Finset.notMem_erase i _, (Finset.insert_erase hi).symm⟩
    have h1 : koszulSign J.1 i = (-1) ^ (I.filter (· < i)).card := by
      rw [hI, koszulSign, Finset.filter_insert, if_neg (lt_irrefl i)]
    have h2 : koszulSign (J.1.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding)
        ((finAddFlip : Equiv.Perm (Fin (n + n))) i) =
        (-1) ^ ((I.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding).filter
          (· < (finAddFlip : Equiv.Perm (Fin (n + n))) i)).card := by
      rw [hI, koszulSign, Finset.map_insert, Finset.filter_insert, Equiv.coe_toEmbedding,
        if_neg (lt_irrefl _)]
    have h := congrArg Units.val (blockSign_insert I i hiI)
    push_cast at h ⊢
    rw [h1, h2, hI, Finset.erase_insert hiI, Finset.card_insert_of_notMem hiI, pow_succ]
    have hsq : ∀ m : ℕ, (-1 : ℤ) ^ m * (-1) ^ m = 1 := fun m => by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have ha := hsq (I.filter (· < i)).card
    have hb := hsq ((I.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding).filter
      (· < (finAddFlip : Equiv.Perm (Fin (n + n))) i)).card
    set a : ℤ := (-1) ^ (I.filter (· < i)).card
    set b : ℤ := (-1) ^ ((I.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding).filter
      (· < (finAddFlip : Equiv.Perm (Fin (n + n))) i)).card
    linear_combination -((-1 : ℤ) ^ I.card * a * b) * h +
      (-1 : ℤ) ^ I.card * ((blockSign (insert i I) : ℤˣ) : ℤ) * b * ha -
      (-1 : ℤ) ^ I.card * ((blockSign I : ℤˣ) : ℤ) * a * hb
  · rw [if_neg (mt hmem.mp hi), if_neg hi, map_zero, smul_zero, neg_zero]

theorem swapCochains_componentwise (M N : BimoduleComplex k n)
    {g : Module.End k (boxtimes M N).carrier} {g' : Module.End k (boxtimes N M).carrier}
    (h : ∀ v, g' (swapCarrier M N v) = swapCarrier M N (g v))
    (φ : (boxtimes M N).KoszulCochains Finset.univ) :
    swapCochains M N ((boxtimes M N).componentwise Finset.univ g φ) =
      (boxtimes N M).componentwise Finset.univ g' (swapCochains M N φ) := by
  funext J
  rw [componentwise_apply, swapCochains_apply, swapCochains_apply, componentwise_apply,
    map_zsmul, h]

theorem swapCochains_koszulOn (M N : BimoduleComplex k n)
    (φ : (boxtimes M N).KoszulCochains Finset.univ) :
    swapCochains M N ((boxtimes M N).koszulOn Finset.univ φ) =
      (boxtimes N M).koszulOn Finset.univ (swapCochains M N φ) := by
  simp only [koszulOn, LinearMap.sum_apply, map_sum, Module.End.mul_apply]
  refine (Fintype.sum_equiv (finAddFlip : Equiv.Perm (Fin (n + n))) _ _ fun i => ?_).symm
  rw [swapCochains_componentwise M N (g' := -(boxtimes N M).theta i)
    (fun v => (swapCarrier_theta M N i v).symm), swapCochains_exteriorMul, map_neg, map_neg,
    LinearMap.neg_apply, neg_neg]

theorem swapCochains_mem_koszulPiece (M N : BimoduleComplex k n) {a j b : ℤ}
    {φ : (boxtimes M N).KoszulCochains Finset.univ}
    (hφ : φ ∈ (boxtimes M N).koszulPiece Finset.univ a j b) :
    swapCochains M N φ ∈ (boxtimes N M).koszulPiece Finset.univ a j b := by
  rw [mem_koszulPiece] at hφ ⊢
  intro J
  rw [swapCochains_apply]
  refine ⟨zsmul_mem ?_ _, fun hJ => ?_⟩
  · exact (signedSwap_map_tensorPiece M N (a + 2 * j, b)).le (Submodule.mem_map_of_mem (hφ _).1)
  · rw [(hφ _).2 (by rwa [Finset.card_map]), map_zero, smul_zero]

/-- The exchange of the factors on Hochschild cohomology. -/
def swapHochschild (M N : BimoduleComplex k n) :
    (boxtimes M N).HochschildTotal Finset.univ →ₗ[k]
      (boxtimes N M).HochschildTotal Finset.univ :=
  Submodule.mapQ _ _
    ((swapCochains M N).restrict fun φ hφ => by
      rw [LinearMap.mem_ker] at hφ ⊢
      rw [← swapCochains_koszulOn, hφ, map_zero])
    (by
      rintro ⟨_, _⟩ ⟨ψ, rfl⟩
      exact ⟨swapCochains M N ψ, (swapCochains_koszulOn M N ψ).symm⟩)

theorem swapHochschild_comp_swapHochschild (M N : BimoduleComplex k n) :
    swapHochschild N M ∘ₗ swapHochschild M N = LinearMap.id :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    congrArg Submodule.Quotient.mk (Subtype.ext (swapCochains_swapCochains M N v.1)))

theorem swapHochschild_hochschildEnd (M N : BimoduleComplex k n)
    {g : (boxtimes M N).biCentralizer} {g' : (boxtimes N M).biCentralizer}
    (h : ∀ v, g'.1 (swapCarrier M N v) = swapCarrier M N (g.1 v)) :
    swapHochschild M N ∘ₗ (boxtimes M N).hochschildEnd Finset.univ g =
      (boxtimes N M).hochschildEnd Finset.univ g' ∘ₗ swapHochschild M N :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    congrArg Submodule.Quotient.mk (Subtype.ext (swapCochains_componentwise M N h v.1)))

theorem swapHochschild_hochschildWedge (M N : BimoduleComplex k n) (i : Fin (n + n)) :
    swapHochschild M N ∘ₗ (boxtimes M N).hochschildWedge Finset.univ
        ((finAddFlip : Equiv.Perm (Fin (n + n))) i) =
      -((boxtimes N M).hochschildWedge Finset.univ i ∘ₗ swapHochschild M N) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    congrArg Submodule.Quotient.mk (Subtype.ext (swapCochains_exteriorMul M N i v.1)))

theorem swapHochschild_mem_hochschildPiece (M N : BimoduleComplex k n) {a j b : ℤ}
    {z : (boxtimes M N).HochschildTotal Finset.univ}
    (hz : z ∈ (boxtimes M N).hochschildPiece Finset.univ a j b) :
    swapHochschild M N z ∈ (boxtimes N M).hochschildPiece Finset.univ a j b := by
  obtain ⟨v, hv, rfl⟩ := hz
  exact ⟨⟨swapCochains M N v.1, by
      rw [LinearMap.mem_ker, ← swapCochains_koszulOn, LinearMap.mem_ker.mp v.2, map_zero]⟩,
    swapCochains_mem_koszulPiece M N hv, rfl⟩

/-- The exchange of the factors respects the tridegrees after adjoining variables. -/
theorem lTensor_swapHochschild_mem {ι : Type} (M N : BimoduleComplex k n) {a j b : ℤ}
    {t : MvPolynomial ι k ⊗[k] (boxtimes M N).HochschildTotal Finset.univ}
    (ht : t ∈ extensionPiece
      (fun a b => (boxtimes M N).hochschildPiece Finset.univ a j b) a b) :
    LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N) t ∈
      extensionPiece (fun a b => (boxtimes N M).hochschildPiece Finset.univ a j b) a b := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    rw [LinearMap.lTensor_tmul]
    exact monomial_tmul_mem_extensionPiece m (swapHochschild_mem_hochschildPiece M N hv)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {M N : BimoduleComplex k n}
  {σ τ : Equiv.Perm (Fin n)}

/-- The exchange of the factors intertwines the two differentials. -/
theorem boxD_comp_lTensor_swapHochschild (T : TwistedAction M σ) (T' : TwistedAction N τ)
    (lab : Fin n → ι) (hlab : ∀ i, lab ((τ * σ) i) = lab i) :
    T'.boxD T (lab ∘ σ.symm) ∘ₗ LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N) =
      LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N) ∘ₗ T.boxD T' lab := by
  let A : Fin n → (boxtimes M N).biCentralizer := fun i =>
    ⟨TensorProduct.map (T.ξ i) LinearMap.id, mem_biCentralizer_of_mem_biHom
      (tensorProductMap_mem_biHom (mem_biHom_of_mem_biCentralizer (T.xi_mem_biCentralizer i))
        (IsBimodHom.id N).mem_biHom)⟩
  let B : Fin n → (boxtimes M N).biCentralizer := fun i =>
    ⟨TensorProduct.map M.sign (T'.ξ i), mem_biCentralizer_of_mem_biHom
      (tensorProductMap_mem_biHom (IsBimodHom.sign M).mem_biHom
        (mem_biHom_of_mem_biCentralizer (T'.xi_mem_biCentralizer i)))⟩
  let A' : Fin n → (boxtimes N M).biCentralizer := fun i =>
    ⟨TensorProduct.map N.sign (T.ξ i), mem_biCentralizer_of_mem_biHom
      (tensorProductMap_mem_biHom (IsBimodHom.sign N).mem_biHom
        (mem_biHom_of_mem_biCentralizer (T.xi_mem_biCentralizer i)))⟩
  let B' : Fin n → (boxtimes N M).biCentralizer := fun i =>
    ⟨TensorProduct.map (T'.ξ i) LinearMap.id, mem_biCentralizer_of_mem_biHom
      (tensorProductMap_mem_biHom (mem_biHom_of_mem_biCentralizer (T'.xi_mem_biCentralizer i))
        (IsBimodHom.id M).mem_biHom)⟩
  have hA : ∀ i, swapHochschild M N ∘ₗ (boxtimes M N).hochschildEnd Finset.univ (A i) =
      (boxtimes N M).hochschildEnd Finset.univ (A' i) ∘ₗ swapHochschild M N := fun i =>
    swapHochschild_hochschildEnd M N fun v =>
      (LinearMap.congr_fun (signedSwap_comp_map_left M N (T.hasBidegree_ξ i)) v).symm
  have hB : ∀ i, swapHochschild M N ∘ₗ (boxtimes M N).hochschildEnd Finset.univ (B i) =
      (boxtimes N M).hochschildEnd Finset.univ (B' i) ∘ₗ swapHochschild M N := fun i =>
    swapHochschild_hochschildEnd M N fun v =>
      (LinearMap.congr_fun (signedSwap_comp_map_right M N (T'.hasBidegree_ξ i)) v).symm
  have hd : swapHochschild M N ∘ₗ (boxtimes M N).hochschildDifferential Finset.univ =
      (boxtimes N M).hochschildDifferential Finset.univ ∘ₗ swapHochschild M N :=
    swapHochschild_hochschildEnd M N fun v =>
      (LinearMap.congr_fun (signedSwap_comp_tensorD M N) v).symm
  have hx : ∀ i, (boxtimes M N).hochschildEnd Finset.univ (T.boxXi T' i) =
      (boxtimes M N).hochschildEnd Finset.univ (A i) +
        (boxtimes M N).hochschildEnd Finset.univ (B (σ i)) := fun i =>
    map_add ((boxtimes M N).hochschildEnd Finset.univ) (A i) (B (σ i))
  have hx' : ∀ i, (boxtimes N M).hochschildEnd Finset.univ (T'.boxXi T i) =
      (boxtimes N M).hochschildEnd Finset.univ (B' i) +
        (boxtimes N M).hochschildEnd Finset.univ (A' (τ i)) := fun i =>
    map_add ((boxtimes N M).hochschildEnd Finset.univ) (B' i) (A' (τ i))
  refine TensorProduct.ext' fun p v => ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, boxD, extensionDifferential,
    LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, map_add, map_sum,
    scalarEnd_tmul, coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, Function.comp_apply]
  refine congrArg₂ (· + ·) (congrArg _ (LinearMap.congr_fun hd v).symm) ?_
  simp only [hx, hx', LinearMap.add_apply, TensorProduct.tmul_add, map_add,
    Finset.sum_add_distrib]
  have e : ∀ i, lab (τ i) = lab (σ.symm i) := fun i => by
    simpa using hlab (σ.symm i)
  rw [add_comm (∑ i : Fin n, (MvPolynomial.X (lab i) * p) ⊗ₜ[k] swapHochschild M N
    ((boxtimes M N).hochschildEnd Finset.univ (A i) v))]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (Fintype.sum_equiv σ _ _ fun i => ?_).symm
    rw [Equiv.symm_apply_apply]
    exact congrArg _ (LinearMap.congr_fun (hB (σ i)) v)
  · refine Fintype.sum_equiv τ _ _ fun i => ?_
    rw [e]
    exact congrArg _ (LinearMap.congr_fun (hA (τ i)) v).symm

/-- The exchange of the factors gives an isomorphism of the homologies of the two differentials:
it preserves the tridegrees, commutes with the variables and with the operators that correspond
under `signedSwap`, and exchanges the two blocks of exterior generators with the sign `-1`. -/
theorem exists_swapEquiv (T : TwistedAction M σ) (T' : TwistedAction N τ) (lab : Fin n → ι)
    (hlab : ∀ i, lab ((τ * σ) i) = lab i) :
    ∃ e : OperatorHomology (T.boxD T' lab) ≃ₗ[k]
        OperatorHomology (T'.boxD T (lab ∘ σ.symm)),
      (∀ a j b : ℤ, (yHomologyPiece (T.boxD T' lab) a j b).map e.toLinearMap =
        yHomologyPiece (T'.boxD T (lab ∘ σ.symm)) a j b) ∧
      (∃ h, e.toLinearMap =
        OperatorHomology.map (LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N)) h) ∧
      (∀ c (hc : Commute (T.boxD T' lab) (coeffMulX _ c))
        (hc' : Commute (T'.boxD T (lab ∘ σ.symm)) (coeffMulX _ c)),
        e.toLinearMap ∘ₗ OperatorHomology.act _ hc =
          OperatorHomology.act _ hc' ∘ₗ e.toLinearMap) ∧
      (∀ i, e.toLinearMap ∘ₗ T.boxTheta T' lab (Fin.castAdd n i) =
        -(T'.boxTheta T (lab ∘ σ.symm) (Fin.natAdd n i) ∘ₗ e.toLinearMap)) ∧
      ∀ (g : (boxtimes M N).biCentralizer) (g' : (boxtimes N M).biCentralizer),
        (∀ v, g'.1 (signedSwap M N v) = signedSwap M N (g.1 v)) →
        ∀ (h : Commute (T.boxD T' lab)
            (scalarEnd ι ((boxtimes M N).hochschildEnd Finset.univ g)))
          (h' : Commute (T'.boxD T (lab ∘ σ.symm))
            (scalarEnd ι ((boxtimes N M).hochschildEnd Finset.univ g'))),
          e.toLinearMap ∘ₗ OperatorHomology.act _ h =
            OperatorHomology.act _ h' ∘ₗ e.toLinearMap := by
  let F := LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N)
  let G := LinearMap.lTensor (MvPolynomial ι k) (swapHochschild N M)
  have hF : T'.boxD T (lab ∘ σ.symm) ∘ₗ F = F ∘ₗ T.boxD T' lab :=
    T.boxD_comp_lTensor_swapHochschild T' lab hlab
  have hGF : G ∘ₗ F = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, swapHochschild_comp_swapHochschild, LinearMap.lTensor_id]
  have hFG : F ∘ₗ G = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, swapHochschild_comp_swapHochschild, LinearMap.lTensor_id]
  have hG : T.boxD T' lab ∘ₗ G = G ∘ₗ T'.boxD T (lab ∘ σ.symm) := LinearMap.ext fun t => by
    have h1 := LinearMap.congr_fun hF (G t)
    have h2 := LinearMap.congr_fun hFG t
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [h2] at h1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, ← LinearMap.comp_apply G F, hGF,
      LinearMap.id_apply]
  let e := OperatorHomology.mapEquiv F G hF hG 0 0 (by rw [hGF]; simp) 0 0 (by rw [hFG]; simp)
  refine ⟨e, fun a j b => ?_, ⟨hF, rfl⟩,
    fun c hc hc' => (OperatorHomology.map_comp_act F hF hc hc' ?_).symm,
    fun i => ?_, fun g g' hg h h' => (OperatorHomology.map_comp_act F hF h h' ?_).symm⟩
  · refine le_antisymm ?_ fun z hz => ⟨OperatorHomology.map G hG z, ?_, ?_⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨⟨F v.1, by
          rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hF, LinearMap.comp_apply,
            LinearMap.mem_ker.mp v.2, map_zero]⟩, lTensor_swapHochschild_mem M N hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hz
      exact ⟨⟨G v.1, by
          rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hG, LinearMap.comp_apply,
            LinearMap.mem_ker.mp v.2, map_zero]⟩, lTensor_swapHochschild_mem N M hv, rfl⟩
    · exact e.apply_symm_apply z
  · exact TensorProduct.ext' fun p v => rfl
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.congr_fun (f := F ∘ₗ scalarEnd ι
        ((boxtimes M N).hochschildWedge Finset.univ (Fin.castAdd n i)))
        (g := -(scalarEnd ι ((boxtimes N M).hochschildWedge Finset.univ (Fin.natAdd n i)) ∘ₗ F))
        (TensorProduct.ext' fun p w => ?_) v.1)))
    have h := swapHochschild_hochschildWedge M N (Fin.natAdd n i)
    rw [finAddFlip_apply_natAdd] at h
    exact (congrArg (p ⊗ₜ[k] ·) (LinearMap.congr_fun h w)).trans (TensorProduct.tmul_neg _ _)
  · exact TensorProduct.ext' fun p v =>
      congrArg (p ⊗ₜ[k] ·) (LinearMap.congr_fun (swapHochschild_hochschildEnd M N hg) v).symm

end TwistedAction

end Soergel
