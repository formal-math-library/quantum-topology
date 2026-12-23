import Canon.Lemmas.Soergel.Yified.BoxEquiv
import Canon.Lemmas.Soergel.Yified.BoxSwap
import Canon.Lemmas.Soergel.Yified.ThetaIdentification
import Canon.Lemmas.Soergel.Yified.TranslationWord
import Canon.Lemmas.Soergel.Yified.Middle
import Canon.Lemmas.Soergel.Yified.RelationEquiv
import Canon.Lemmas.Soergel.RightFreeCrossing
import Canon.Lemmas.Soergel.RightFreeTensor
import Canon.Lemmas.Soergel.Trace

/-!
# y-ified homology and the exchange of the two parts of a word

For words `w₁ w₂` and `w₂ w₁` the trace property of Hochschild cohomology, natural for the
homotopies of twisted actions, gives an isomorphism of y-ified homologies. The exterior generator
of a strand changes into that of the middle slot with the opposite sign, and the translations of
the models identify it with the generator of a strand.

## Main results

* `Soergel.TwistedAction.exists_tensorCommEquiv`.
* `Soergel.yifiedRel_comm`.
-/

open scoped TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type}

namespace TwistedAction

variable {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}

theorem commute_boxD_of_commute (T : TwistedAction M σ) (T' : TwistedAction N τ)
    (lab : Fin n → ι) {g : (boxtimes M N).biCentralizer}
    (hd : g.1 * (boxtimes M N).d = (boxtimes M N).d * g.1)
    (hξ : ∀ j, g.1 * (T.boxXi T' j).1 = (T.boxXi T' j).1 * g.1) :
    Commute (T.boxD T' lab)
      (scalarEnd ι ((boxtimes M N).hochschildEnd Finset.univ g)) :=
  (commute_scalarEnd_extensionDifferential
    ((show Commute g ⟨_, d_mem_biCentralizer _⟩ from Subtype.ext hd).map _)
    (fun j => (show Commute g (T.boxXi T' j) from Subtype.ext (hξ j)).map _) lab).symm

theorem commute_labelledD_middle (T : TwistedAction M σ) (T' : TwistedAction N τ)
    (lab : Fin n → ι) (i : Fin n) :
    Commute ((T.tensor T').labelledD lab)
      (scalarEnd ι ((M.tensor N).hochschildEnd Finset.univ (middle M N i))) := by
  refine (commute_scalarEnd_extensionDifferential
    ((show Commute (middle M N i) ⟨_, d_mem_biCentralizer _⟩ from Subtype.ext ?_).map _)
    (fun j => (show Commute (middle M N i) ⟨_, (T.tensor T').xi_mem_biCentralizer j⟩ from
      Subtype.ext ?_).map _) lab).symm
  · refine tensor_ext M N fun m m' => ?_
    change (middle M N i).1 ((M.tensor N).d (tmul M N m m')) =
      (M.tensor N).d (tmul M N (M.xr i m) m')
    rw [tensor_d_tmul, tensor_d_tmul, map_add, middle_apply_mkQ, middle_apply_mkQ,
      M.d_xr_apply, ← (IsBimodHom.sign M).xr]
  · refine tensor_ext M N fun m m' => ?_
    change (middle M N i).1 (tmul M N (T.ξ j m) m' + tmul M N (M.sign m) (T'.ξ (σ j) m')) =
      tmul M N (T.ξ j (M.xr i m)) m' + tmul M N (M.sign (M.xr i m)) (T'.ξ (σ j) m')
    rw [map_add, middle_apply_mkQ, middle_apply_mkQ, (IsBimodHom.sign M).xr,
      (mem_biHom_of_mem_biCentralizer (T.xi_mem_biCentralizer j)).2]

/-- The trace isomorphism of y-ified homology. -/
theorem exists_tensorCommEquiv (T : TwistedAction M σ) (T' : TwistedAction N τ)
    (hM : M.RightFree) (hN : N.RightFree) (hΔ : ∀ i, Nonempty (T'.Translation i))
    (lab : Fin n → ι) (hlab : ∀ i, lab ((τ * σ) i) = lab i) :
    ∃ e : (T.tensor T').LabelledHomology lab ≃ₗ[k]
        (T'.tensor T).LabelledHomology (lab ∘ σ.symm),
      (∀ a j b : ℤ, ((T.tensor T').labelledPiece lab a j b).map e.toLinearMap =
        (T'.tensor T).labelledPiece (lab ∘ σ.symm) a j b) ∧
      (∃ h, e.toLinearMap = OperatorHomology.map (LinearMap.lTensor (MvPolynomial ι k)
        ((boxHochschildEquiv M hN).toLinearMap ∘ₗ swapHochschild M N ∘ₗ
          (boxHochschildEquiv N hM).symm.toLinearMap)) h) ∧
      (∀ c, e.toLinearMap ∘ₗ (T.tensor T').labelledY lab c =
        (T'.tensor T).labelledY (lab ∘ σ.symm) c ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ (T.tensor T').labelledX lab i =
          (T'.tensor T).labelledX (lab ∘ σ.symm) (τ.symm i) ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ (T.tensor T').labelledTheta lab i =
          (T'.tensor T).labelledTheta (lab ∘ σ.symm) (τ.symm i) ∘ₗ e.toLinearMap := by
  obtain ⟨e₁, hp₁, ⟨h₁', he₁⟩, hy₁, ht₁, hg₁⟩ := exists_boxEquiv T T' hM lab
  obtain ⟨e₂, hp₂, ⟨h₂', he₂⟩, hy₂, ht₂, hg₂⟩ := exists_swapEquiv T T' lab hlab
  obtain ⟨e₃, hp₃, ⟨h₃', he₃⟩, hy₃, ht₃, hg₃⟩ := exists_boxEquiv T' T hN (lab ∘ σ.symm)
  have hΦ : ∀ u, LinearMap.lTensor (MvPolynomial ι k) ((boxHochschildEquiv M hN).toLinearMap ∘ₗ
      swapHochschild M N ∘ₗ (boxHochschildEquiv N hM).symm.toLinearMap)
        (LinearMap.lTensor _ (boxHochschildEquiv N hM).toLinearMap u) =
      LinearMap.lTensor _ (boxHochschildEquiv M hN).toLinearMap
        (LinearMap.lTensor _ (swapHochschild M N) u) := fun u => by
    rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    congr 2
    exact LinearMap.ext fun v => by simp
  refine ⟨e₁.symm.trans (e₂.trans e₃), fun a j b => ?_, ⟨?_, ?_⟩, fun c => ?_, fun i => ⟨?_, ?_⟩⟩
  · have h := hp₁ (a - 2 * n) j b
    rw [sub_add_cancel] at h
    have h' := hp₃ (a - 2 * n) j b
    rw [sub_add_cancel] at h'
    rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, Submodule.map_comp, Submodule.map_comp, ← h,
      ← Submodule.map_comp _ e₁.symm.toLinearMap, ← LinearEquiv.coe_trans,
      LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, Submodule.map_id, hp₂, h']
  · refine (LinearMap.cancel_right (LinearEquiv.lTensor (MvPolynomial ι k)
      (boxHochschildEquiv N hM)).surjective).mp (LinearMap.ext fun u => ?_)
    have ha := LinearMap.congr_fun h₁' u
    have hb := LinearMap.congr_fun h₂' u
    have hc := LinearMap.congr_fun h₃' (LinearMap.lTensor _ (swapHochschild M N) u)
    simp only [LinearMap.comp_apply] at ha hb hc
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← LinearEquiv.coe_coe, LinearEquiv.coe_lTensor, ha, hΦ, hΦ, ← hb, hc]
  · refine (LinearMap.cancel_right e₁.surjective).mp (LinearMap.ext fun z => ?_)
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      simp only [LinearEquiv.coe_trans, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e₁.symm_apply_apply]
      rw [← LinearEquiv.coe_coe e₃, ← LinearEquiv.coe_coe e₂, ← LinearEquiv.coe_coe e₁, he₁, he₂,
        he₃]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (hΦ v.1).symm)
  · exact intertwine_trans k _ _ (intertwine_symm k e₁
      (hy₁ c (commute_coeffMulX_extensionDifferential c _ _ _).symm))
      (intertwine_trans k _ _ (hy₂ c _ (commute_coeffMulX_extensionDifferential c _ _ _).symm)
        (hy₃ c _))
  · let g : (boxtimes M N).biCentralizer :=
      ⟨_, xl_mem_biCentralizer (boxtimes M N) (Fin.castAdd n i)⟩
    let g' : (boxtimes N M).biCentralizer :=
      ⟨_, xr_mem_biCentralizer (boxtimes N M) (Fin.natAdd n i)⟩
    have hbox : ∀ v, ((boxtimes M N).xl (Fin.castAdd n i)) v =
        TensorProduct.map (M.xl i) LinearMap.id v := by
      intro v
      exact LinearMap.congr_fun (Fin.addCases_left
        (motive := fun _ => Module.End k (TensorProduct k M.carrier N.carrier))
        (left := fun q => TensorProduct.map (M.xl q) LinearMap.id)
        (right := fun q => TensorProduct.map (M.xr q) LinearMap.id) i) v
    have hbox' : ∀ v, ((boxtimes N M).xr (Fin.natAdd n i)) v =
        TensorProduct.map LinearMap.id (M.xl i) v := by
      intro v
      exact LinearMap.congr_fun (Fin.addCases_right
        (motive := fun _ => Module.End k (TensorProduct k N.carrier M.carrier))
        (left := fun q => TensorProduct.map LinearMap.id (M.xr q))
        (right := fun q => TensorProduct.map LinearMap.id (M.xl q)) i) v
    have hg : ∀ j, g.1 * (T.boxXi T' j).1 = (T.boxXi T' j).1 * g.1 := fun j =>
      (mem_leftCentralizer.mp (T.boxXi T' j).2.1 (Fin.castAdd n i)).eq.symm
    have hg' : ∀ j, g'.1 * (T'.boxXi T j).1 = (T'.boxXi T j).1 * g'.1 := fun j =>
      (mem_rightCentralizer.mp (T'.boxXi T j).2.2 (Fin.natAdd n i)).eq.symm
    have c₁ := commute_boxD_of_commute T T' lab ((boxtimes M N).d_xl _).symm hg
    have c₂ := commute_boxD_of_commute T' T (lab ∘ σ.symm) ((boxtimes N M).d_xr _).symm hg'
    have c₃ := commute_labelledD_middle T' T (lab ∘ σ.symm) i
    have h₁ := hg₁ g ⟨_, xl_mem_biCentralizer (M.tensor N) i⟩ (fun v => by
        change (M.tensor N).xl i ((tensorKer M N).mkQ v) =
          (tensorKer M N).mkQ ((boxtimes M N).xl (Fin.castAdd n i) v)
        refine Eq.trans ?_ (congrArg (tensorKer M N).mkQ (hbox v).symm)
        exact LinearMap.congr_fun (f := (M.tensor N).xl i ∘ₗ (tensorKer M N).mkQ)
          (g := (tensorKer M N).mkQ ∘ₗ TensorProduct.map (M.xl i) LinearMap.id)
          (TensorProduct.ext' fun m m' => rfl) v) c₁
      ((T.tensor T').commute_labelledD_x lab i)
    have h₂ := hg₂ g g' (fun v => by
        refine LinearMap.congr_fun (f := g'.1 ∘ₗ (signedSwap M N).toLinearMap)
          (g := (signedSwap M N).toLinearMap ∘ₗ g.1)
          (tensor_ext_of_piece M N fun a b a' b' m m' hm hm' => ?_) v
        change (boxtimes N M).xr (Fin.natAdd n i) (signedSwap M N (m ⊗ₜ[k] m')) =
          signedSwap M N ((boxtimes M N).xl (Fin.castAdd n i) (m ⊗ₜ[k] m'))
        refine (hbox' _).trans (Eq.trans ?_ (congrArg (signedSwap M N) (hbox _).symm))
        rw [signedSwap_tmul M N hm hm', map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, signedSwap_tmul M N (M.xl_mem i a b m hm) hm'])
        c₁ c₂
    have h₃ := hg₃ g' (middle N M i) (fun v => by
        change (middle N M i).1 ((tensorKer N M).mkQ v) =
          (tensorKer N M).mkQ ((boxtimes N M).xr (Fin.natAdd n i) v)
        refine Eq.trans ?_ (congrArg (tensorKer N M).mkQ (hbox' v).symm)
        exact LinearMap.congr_fun (f := (middle N M i).1 ∘ₗ (tensorKer N M).mkQ)
          (g := (tensorKer N M).mkQ ∘ₗ TensorProduct.map LinearMap.id (M.xl i))
          (TensorProduct.ext' fun m' m => xr_tmul N M i m' m) v) c₂ c₃
    refine intertwine_trans k _ _ (intertwine_symm k e₁ h₁) (intertwine_trans k _ _ h₂ ?_)
    rw [h₃]
    refine congrArg (· ∘ₗ e₃.toLinearMap) ?_
    have hm := act_middle_eq_labelledX T' T (lab ∘ σ.symm) (τ.symm i)
    simp only [Equiv.apply_symm_apply] at hm
    exact hm c₃
  · have hτ : T'.boxTheta T (lab ∘ σ.symm) (Fin.castAdd n (τ.symm i)) =
        -T'.boxTheta T (lab ∘ σ.symm) (Fin.natAdd n i) := by
      obtain ⟨Δ⟩ := hΔ (τ.symm i)
      have h := boxTheta_add_eq_zero T' T (lab ∘ σ.symm) (τ.symm i) Δ
      rw [Equiv.apply_symm_apply] at h
      exact eq_neg_of_add_eq_zero_left h
    refine intertwine_trans k _ _ (intertwine_symm k e₁ (ht₁ i)) (intertwine_trans k _ _
      (Q := T'.boxTheta T (lab ∘ σ.symm) (Fin.castAdd n (τ.symm i))) ?_ (ht₃ _))
    rw [hτ, ht₂ i, LinearMap.neg_comp]

end TwistedAction

open TwistedAction

/-- The twisted action of a word, on the tensor product of models of its two parts, has the same
homology for labelled strands. -/
theorem exists_labelledEquiv_append [Fintype ι] [DecidableEq ι]
    (w₁ w₂ : List (Fin (n - 1) × Bool)) (lab : Fin n → ι) {M N : BimoduleComplex k n}
    {σ τ : Equiv.Perm (Fin n)} (T : TwistedAction M σ) (T' : TwistedAction N τ)
    (hσ : Braid.strandPerm w₁ = σ) (hτ : Braid.strandPerm w₂ = τ)
    (hM : HtpyEquiv (rouquierEH k n w₁) M) (hN : HtpyEquiv (rouquierEH k n w₂) N)
    (hMb : IsHomBounded M) (hNb : IsHomBounded N) :
    ∃ e : (rouquierAction k n (w₁ ++ w₂)).LabelledHomology lab ≃ₗ[k]
        (T.tensor T').LabelledHomology lab,
      (∀ a j b : ℤ, ((rouquierAction k n (w₁ ++ w₂)).labelledPiece lab a j b).map e.toLinearMap =
        (T.tensor T').labelledPiece lab a j b) ∧
      (∀ c, e.toLinearMap ∘ₗ (rouquierAction k n (w₁ ++ w₂)).labelledY lab c =
        (T.tensor T').labelledY lab c ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ (rouquierAction k n (w₁ ++ w₂)).labelledX lab i =
          (T.tensor T').labelledX lab i ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ (rouquierAction k n (w₁ ++ w₂)).labelledTheta lab i =
          (T.tensor T').labelledTheta lab i ∘ₗ e.toLinearMap := by
  have h : (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk (w₁ ++ w₂))))⁻¹ =
      τ * σ := by
    rw [← Braid.strandPerm_eq_toPerm_inv, Braid.strandPerm_append, hσ, hτ]
  exact ((rouquierAction k n (w₁ ++ w₂)).cast h).exists_labelledEquiv_of_htpyEquiv
    (T.tensor T') lab (β := Braid.BraidGroup.mk n (FreeGroup.mk (w₁ ++ w₂)))
    (isHomBounded_rouquierEH _) (hMb.tensor hNb)
    (htpyEquiv_rouquierBraid_mk k n _)
    ((htpyEquiv_rouquierBraid_mk k n _).trans
      ((htpyEquiv_rouquierEH_append w₁ w₂).trans (hM.tensor hN)))

variable (k)

/-- The products `w₁ w₂` and `w₂ w₁` are related, when the two parts have models free on the
right with translations. -/
theorem yifiedRel_comm_of_models [Fintype ι] [DecidableEq ι] (w₁ w₂ : List (Fin (n - 1) × Bool))
    (lab lab' : Fin n → ι) (h1 : ∀ i, lab (Braid.strandPerm (w₁ ++ w₂) i) = lab i)
    (h2 : ∀ i, lab' (Braid.strandPerm w₁ i) = lab i) {M N : BimoduleComplex k n}
    {σ τ : Equiv.Perm (Fin n)} (T : TwistedAction M σ) (T' : TwistedAction N τ)
    (hσ : Braid.strandPerm w₁ = σ) (hτ : Braid.strandPerm w₂ = τ)
    (hMf : M.RightFree) (hNf : N.RightFree) (hMb : IsHomBounded M) (hNb : IsHomBounded N)
    (hM : HtpyEquiv (rouquierEH k n w₁) M) (hN : HtpyEquiv (rouquierEH k n w₂) N)
    (hΔ : ∀ i, Nonempty (T'.Translation i)) :
    YifiedRel k (⟨n, w₁ ++ w₂, lab⟩ : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι))
      ⟨n, w₂ ++ w₁, lab'⟩ := by
  have hl : ∀ i, lab ((τ * σ) i) = lab i := fun i => by
    rw [← hσ, ← hτ, ← Braid.strandPerm_append]
    exact h1 i
  obtain rfl : lab' = lab ∘ σ.symm := funext fun i => by
    have := h2 (σ.symm i)
    rwa [hσ, Equiv.apply_symm_apply] at this
  obtain ⟨e₁, hp₁, hy₁, hn₁⟩ := exists_labelledEquiv_append w₁ w₂ lab T T' hσ hτ hM hN hMb hNb
  obtain ⟨e₂, hp₂, -, hy₂, hn₂⟩ := exists_tensorCommEquiv T T' hMf hNf hΔ lab hl
  obtain ⟨e₃, hp₃, hy₃, hn₃⟩ :=
    exists_labelledEquiv_append w₂ w₁ (lab ∘ σ.symm) T' T hτ hσ hN hM hNb hMb
  let e := e₁.trans (e₂.trans e₃.symm)
  have hxt : ∀ i,
      e.toLinearMap ∘ₗ (rouquierAction k n (w₁ ++ w₂)).labelledX lab i =
          (rouquierAction k n (w₂ ++ w₁)).labelledX (lab ∘ σ.symm) (τ.symm i) ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ (rouquierAction k n (w₁ ++ w₂)).labelledTheta lab i =
          (rouquierAction k n (w₂ ++ w₁)).labelledTheta (lab ∘ σ.symm) (τ.symm i) ∘ₗ
            e.toLinearMap := fun i =>
    ⟨intertwine_trans k _ _ (hn₁ i).1
      (intertwine_trans k _ _ (hn₂ i).1 (intertwine_symm k e₃ (hn₃ _).1)),
    intertwine_trans k _ _ (hn₁ i).2
      (intertwine_trans k _ _ (hn₂ i).2 (intertwine_symm k e₃ (hn₃ _).2))⟩
  have hlt : ∀ i, lab i = (lab ∘ σ.symm) (τ.symm i) := fun i => by
    have := hl (σ.symm (τ.symm i))
    simpa using this
  refine ⟨0, 0, 0, e, fun a j b => ?_, fun c => intertwine_trans k _ _ (hy₁ c)
    (intertwine_trans k _ _ (hy₂ c) (intertwine_symm k e₃ (hy₃ c))),
    fun i => ⟨τ.symm i, hlt i, hxt i⟩, fun i' => ⟨τ i', ?_⟩, fun a j b => ?_, ?_⟩
  · simp only [add_zero, e, LinearEquiv.coe_trans, Submodule.map_comp, hp₁, hp₂, ← hp₃]
    rw [← Submodule.map_comp, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, Submodule.map_id]
  · simpa using And.intro (hlt (τ i')) (hxt (τ i'))
  · rw [add_zero, add_zero, add_zero]
    obtain ⟨g₁⟩ := ((htpyEquiv_rouquierEH_append w₁ w₂).trans (hM.tensor
      hN)).homotopyEquivalent.nonempty_linearEquiv_HHH (k := k) a j b
    obtain ⟨g₃⟩ := ((htpyEquiv_rouquierEH_append w₂ w₁).trans (hN.tensor
      hM)).homotopyEquivalent.nonempty_linearEquiv_HHH (k := k) a j b
    obtain ⟨g₂⟩ := HHH.nonempty_linearEquiv_tensor_comm ⟨M, hMf, HtpyEquiv.refl M⟩
      ⟨N, hNf, HtpyEquiv.refl N⟩ a j b
    exact ⟨g₁.trans (g₂.trans g₃.symm)⟩
  · obtain ⟨g, hg, hgn⟩ := exists_totalEquiv_tensorComm T' hMf hNf hΔ
    have h := (TotalRel.of_htpyEquiv lab
      ((htpyEquiv_rouquierEH_append w₁ w₂).trans (hM.tensor hN))).trans
      ((TotalRel.of_partner (Δa := 0) (Δj := 0) (Δb := 0) g
        (fun a j b => by simpa only [add_zero] using hg a j b) τ.symm τ.symm.surjective hlt
          hgn).trans (TotalRel.of_htpyEquiv (lab ∘ σ.symm)
            ((htpyEquiv_rouquierEH_append w₂ w₁).trans (hN.tensor hM))).symm)
    simp only [neg_zero, add_zero] at h
    exact h

/-- The products `w₁ w₂` and `w₂ w₁` are related. -/
theorem yifiedRel_comm [Fintype ι] [DecidableEq ι] (w₁ w₂ : List (Fin (n - 1) × Bool))
    (lab lab' : Fin n → ι) (h1 : ∀ i, lab (Braid.strandPerm (w₁ ++ w₂) i) = lab i)
    (h2 : ∀ i, lab' (Braid.strandPerm w₁ i) = lab i) :
    YifiedRel k (⟨n, w₁ ++ w₂, lab⟩ : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι))
      ⟨n, w₂ ++ w₁, lab'⟩ := by
  obtain ⟨M, T, hMf, hMb, hM, -⟩ := exists_translation (k := k) w₁
  obtain ⟨N, T', hNf, hNb, hN, hΔ⟩ := exists_translation (k := k) w₂
  exact yifiedRel_comm_of_models k w₁ w₂ lab lab' h1 h2 T T'
    (Braid.strandPerm_eq_toPerm_inv w₁) (Braid.strandPerm_eq_toPerm_inv w₂) hMf hNf hMb hNb hM hN
    hΔ

end Soergel
