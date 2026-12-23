import Canon.Lemmas.Soergel.Yified.NaturalHomotopy
import Canon.Lemmas.Soergel.RouquierBraid
import Canon.Soergel.Yification

/-!
# The variables `x` along a cycle, relabelling, and uniqueness of the y-ification

On the homology for labelled strands `ξ i` makes `x i` and `x (σ i)` act alike. A bijection of the
labels carries the homology for one labelling to that for the other. Every y-ification is given
by bimodule maps, one for each monomial in `y`, and so on a bounded complex without chain maps of
negative degree up to homotopy all y-ifications are homotopy equivalent.

## Main results

* `Soergel.TwistedAction.labelledX_apply_perm`, `labelledX_eq_of_sameCycle`.
* `Soergel.TwistedAction.exists_relabelEquiv`.
* `Soergel.Yification.homotopyEquivalent`, `Soergel.rouquierAction_yification_spec`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

section Coefficients

variable {k : Type} [CommRing k] {ι ι' : Type} {V W : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- An element all whose coefficients vanish is zero. -/
theorem eq_zero_of_coeffPart {t : MvPolynomial ι k ⊗[k] V} (h : ∀ α, coeffPart α t = 0) :
    t = 0 := by
  classical
  have key : ∀ (α : ι →₀ ℕ) (u : MvPolynomial ι k ⊗[k] V),
      TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials ι k) u α =
        coeffPart α u := fun α u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p v =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, coeffPart_tmul]
      rfl
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  exact (TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials ι k)).map_eq_zero_iff.mp
    (Finsupp.ext fun α => by rw [key, h, Finsupp.zero_apply])

/-- The coefficient of degree zero is the constant part. -/
theorem coeffPart_zero_eq_constantPart (t : MvPolynomial ι k ⊗[k] V) :
    coeffPart 0 t = constantPart ι V t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p v =>
    rw [coeffPart_tmul, constantPart_tmul, MvPolynomial.aeval_zero']
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The coefficients of a homogeneous element are homogeneous. -/
theorem coeffPart_mem_of_mem_extensionPiece {P : ℤ → ℤ → Submodule k V} {a b : ℤ}
    {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece P a b) (α : ι →₀ ℕ) :
    coeffPart α t ∈ P (a + 2 * α.degree) (b - 2 * α.degree) := by
  classical
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    rw [coeffPart_tmul, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      rw [one_smul]
      exact hv
    · simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Maps linear over the variables `y` are determined by their values on the `1 ⊗ v`. -/
theorem ext_of_comp_coeffMulX {F G : MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] W}
    (hF : ∀ c, F ∘ₗ coeffMulX V c = coeffMulX W c ∘ₗ F)
    (hG : ∀ c, G ∘ₗ coeffMulX V c = coeffMulX W c ∘ₗ G)
    (h : ∀ v, F (1 ⊗ₜ[k] v) = G (1 ⊗ₜ[k] v)) : F = G := by
  refine TensorProduct.ext' fun p v => ?_
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (MvPolynomial.C a : MvPolynomial ι k), ← MvPolynomial.smul_eq_C_mul,
      ← TensorProduct.smul_tmul', map_smul, map_smul, h]
  | add p q hp hq => rw [TensorProduct.add_tmul, map_add, map_add, hp, hq]
  | mul_X p c hp =>
    rw [show (p * MvPolynomial.X c) ⊗ₜ[k] v = coeffMulX V c (p ⊗ₜ[k] v) by
      rw [coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, mul_comm]]
    exact (LinearMap.congr_fun (hF c) _).trans
      ((congrArg _ hp).trans (LinearMap.congr_fun (hG c) _).symm)

/-- Renaming the variables commutes with multiplication by a variable. -/
theorem rename_comp_coeffMulX (g : ι → ι') (c : ι) :
    LinearMap.rTensor V (MvPolynomial.rename (R := k) g).toLinearMap ∘ₗ coeffMulX V c =
      coeffMulX V (g c) ∘ₗ LinearMap.rTensor V (MvPolynomial.rename g).toLinearMap :=
  TensorProduct.ext' fun p v => by simp [coeffMulX, coeffEnd_tmul]

/-- Renaming the variables commutes with the operators on the coefficients. -/
theorem rename_comp_scalarEnd (g : ι → ι') (f : Module.End k V) :
    LinearMap.rTensor V (MvPolynomial.rename (R := k) g).toLinearMap ∘ₗ scalarEnd ι f =
      scalarEnd ι' f ∘ₗ LinearMap.rTensor V (MvPolynomial.rename g).toLinearMap :=
  TensorProduct.ext' fun p v => by simp [scalarEnd_tmul]

/-- Renaming the variables preserves the tridegrees. -/
theorem rename_mem_extensionPiece (g : ι → ι') {P : ℤ → ℤ → Submodule k V} {a b : ℤ}
    {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece P a b) :
    LinearMap.rTensor V (MvPolynomial.rename (R := k) g).toLinearMap t ∈
      extensionPiece P a b := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.rename_monomial]
    refine monomial_tmul_mem_extensionPiece _ ?_
    rwa [Finsupp.degree_mapDomain]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Renaming the variables intertwines the differentials `d + ∑ y ξ`. -/
theorem rename_comp_extensionDifferential {κ : Type} [Fintype κ] (g : ι → ι') (c : κ → ι)
    (d : Module.End k V) (ξ : κ → Module.End k V) :
    LinearMap.rTensor V (MvPolynomial.rename (R := k) g).toLinearMap ∘ₗ
        extensionDifferential c d ξ =
      extensionDifferential (g ∘ c) d ξ ∘ₗ
        LinearMap.rTensor V (MvPolynomial.rename g).toLinearMap := by
  refine LinearMap.ext fun t => ?_
  simp only [extensionDifferential, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
    map_add, map_sum, Module.End.mul_apply, Function.comp_apply]
  refine congrArg₂ _ (LinearMap.congr_fun (rename_comp_scalarEnd g d) t)
    (Finset.sum_congr rfl fun i _ => ?_)
  exact (LinearMap.congr_fun (rename_comp_coeffMulX g (c i)) _).trans
    (congrArg _ (LinearMap.congr_fun (rename_comp_scalarEnd g (ξ i)) t))

end Coefficients

/-- A map that carries one submodule into another carries the classes of the cycles in the first
to those in the second. -/
theorem OperatorHomology.map_mem_map_mkQ {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {D : Module.End R V} {E : Module.End R W}
    {F : V →ₗ[R] W} (hF : E ∘ₗ F = F ∘ₗ D) {A : Submodule R V} {B : Submodule R W}
    (h : ∀ v ∈ A, F v ∈ B) {z : OperatorHomology D}
    (hz : z ∈ (A.submoduleOf (LinearMap.ker D)).map
      ((LinearMap.range D).submoduleOf (LinearMap.ker D)).mkQ) :
    OperatorHomology.map F hF z ∈ (B.submoduleOf (LinearMap.ker E)).map
      ((LinearMap.range E).submoduleOf (LinearMap.ker E)).mkQ := by
  obtain ⟨v, hv, rfl⟩ := hz
  exact ⟨_, h v.1 hv, (map_mk F hF v).symm⟩

variable {k : Type} [CommRing k] {n : ℕ}

namespace TwistedAction

open BimoduleComplex

variable {ι ι' : Type} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  (T : TwistedAction M σ)

/-- The variables of a strand and of the next one along the permutation act alike on the homology
for labelled strands. -/
theorem labelledX_apply_perm (lab : Fin n → ι) (i : Fin n) :
    T.labelledX lab (σ i) = T.labelledX lab i := by
  have hr : M.hochschildEnd Finset.univ ⟨M.xr (σ i), xr_mem_biCentralizer M (σ i)⟩ =
      hochschildX M Finset.univ (σ i) :=
    hochschildEnd_xr Finset.univ (r := i) (Finset.erase_subset _ _) T (σ i)
  have hξ : ∀ j, T.ξ j * T.ξ i + T.ξ i * T.ξ j = 0 := fun j => by
    rw [T.isTwistedAction.ξ_ξ j i, neg_add_cancel]
  have hb : Commute (T.labelledD lab) (scalarEnd ι
      (M.hochschildEnd Finset.univ ⟨M.xr (σ i), xr_mem_biCentralizer M (σ i)⟩)) :=
    hr.symm ▸ T.commute_labelledD_x lab (σ i)
  refine Eq.trans ?_ (T.act_hochschildEnd_eq_of_homotopy lab
    (a := ⟨M.xl i, xl_mem_biCentralizer M i⟩) (b := ⟨M.xr (σ i), xr_mem_biCentralizer M (σ i)⟩)
    (h := ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) (T.isTwistedAction.d_ξ i).symm hξ
    (T.commute_labelledD_x lab i) hb).symm
  exact (OperatorHomology.map_eq_of_eq _ _ (congrArg (scalarEnd ι) hr)).symm

/-- The variables of all the strands of one cycle act alike on the homology for labelled
strands. -/
theorem labelledX_eq_of_sameCycle (lab : Fin n → ι) {i i' : Fin n} (h : σ.SameCycle i i') :
    T.labelledX lab i' = T.labelledX lab i := by
  obtain ⟨z, rfl⟩ := h
  induction z with
  | zero => rw [zpow_zero, Equiv.Perm.one_apply]
  | succ z ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, T.labelledX_apply_perm, ih]
  | pred z ih =>
    rw [← T.labelledX_apply_perm lab ((σ ^ (-(z : ℤ) - 1)) i), ← Equiv.Perm.mul_apply,
      ← zpow_one_add, add_sub_cancel, ih]

/-- A bijection of the labels carries the homology for one labelling to that for the other,
compatibly with the tridegrees and the variables. -/
theorem exists_relabelEquiv (lab : Fin n → ι) (g : ι ≃ ι') :
    ∃ e : T.LabelledHomology lab ≃ₗ[k] T.LabelledHomology (g ∘ lab),
      (∀ a j b : ℤ, (T.labelledPiece lab a j b).map e.toLinearMap =
        T.labelledPiece (g ∘ lab) a j b) ∧
      (∃ h, e.toLinearMap = OperatorHomology.map (LinearMap.rTensor
        (M.HochschildTotal Finset.univ) (MvPolynomial.rename (R := k) g).toLinearMap) h) ∧
      (∀ c, e.toLinearMap ∘ₗ T.labelledY lab c = T.labelledY (g ∘ lab) (g c) ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ T.labelledX lab i = T.labelledX (g ∘ lab) i ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ T.labelledTheta lab i =
          T.labelledTheta (g ∘ lab) i ∘ₗ e.toLinearMap := by
  let V := M.HochschildTotal Finset.univ
  let F := LinearMap.rTensor V (MvPolynomial.rename (R := k) g).toLinearMap
  let G := LinearMap.rTensor V (MvPolynomial.rename (R := k) g.symm).toLinearMap
  have hF : T.labelledD (g ∘ lab) ∘ₗ F = F ∘ₗ T.labelledD lab :=
    (rename_comp_extensionDifferential g lab _ _).symm
  have hG : T.labelledD lab ∘ₗ G = G ∘ₗ T.labelledD (g ∘ lab) := by
    have h := (rename_comp_extensionDifferential (V := V) g.symm (g ∘ lab)
      (M.hochschildDifferential Finset.univ) (T.hochschildXi Finset.univ)).symm
    rwa [show ⇑g.symm ∘ ⇑g ∘ lab = lab from funext fun i => g.symm_apply_apply _] at h
  have hGF : G ∘ₗ F = LinearMap.id := TensorProduct.ext' fun p v => by
    simp [F, G, MvPolynomial.rename_rename]
  have hFG : F ∘ₗ G = LinearMap.id := TensorProduct.ext' fun p v => by
    simp [F, G, MvPolynomial.rename_rename]
  have hGF' : G ∘ₗ F - LinearMap.id = T.labelledD lab ∘ₗ 0 + 0 ∘ₗ T.labelledD lab := by
    rw [hGF, sub_self, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
  have hFG' : F ∘ₗ G - LinearMap.id =
      T.labelledD (g ∘ lab) ∘ₗ 0 + 0 ∘ₗ T.labelledD (g ∘ lab) := by
    rw [hFG, sub_self, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
  let e := OperatorHomology.mapEquiv F G hF hG 0 0 hGF' 0 0 hFG'
  refine ⟨e, fun a j b => le_antisymm ?_ ?_, ⟨hF, rfl⟩, fun c => ?_, fun i => ⟨?_, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact OperatorHomology.map_mem_map_mkQ hF (fun _ hv => rename_mem_extensionPiece g hv) hz
  · exact fun z hz => ⟨OperatorHomology.map G hG z,
      OperatorHomology.map_mem_map_mkQ hG (fun _ hv => rename_mem_extensionPiece g.symm hv) hz,
      e.apply_symm_apply z⟩
  · exact (OperatorHomology.map_comp_act F hF (P := coeffMulX V c) (Q := coeffMulX V (g c))
      (commute_coeffMulX_extensionDifferential c _ _ _).symm
      (commute_coeffMulX_extensionDifferential (g c) _ _ _).symm
      (rename_comp_coeffMulX g c).symm).symm
  · exact (OperatorHomology.map_comp_act F hF (T.commute_labelledD_x lab i)
      (T.commute_labelledD_x (g ∘ lab) i) (rename_comp_scalarEnd g _).symm).symm
  · exact (OperatorHomology.map_comp_act F hF (T.commute_labelledD_wedge lab i)
      (T.commute_labelledD_wedge (g ∘ lab) i) (rename_comp_scalarEnd g _).symm).symm

/-- The curvature of the strict y-ification, indexed by the right strands. -/
theorem yification_D_comp_self :
    T.yification.D ∘ₗ T.yification.D = ∑ i : Fin n,
      LinearMap.rTensor M.carrier
          (LinearMap.mulLeft k (MvPolynomial.X (σ.symm i) : MvPolynomial (Fin n) k)) ∘ₗ
        LinearMap.lTensor (MvPolynomial (Fin n) k) (M.xl (σ.symm i) - M.xr i) := by
  refine T.yification.D_mul_D.trans ((Equiv.sum_comp σ.symm _).symm.trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.apply_symm_apply]
  rfl

end TwistedAction

namespace Yification

open BimoduleComplex

variable {M N : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} {q : ℤ}
  {f : MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier}

/-- The coefficients of a map of y-ified modules are bimodule maps. -/
theorem isBimodHom_yCoeff_of_isLinearMap (hf : IsLinearMap M N q f) (α : Fin n →₀ ℕ) :
    IsBimodHom M N (2 * α.degree) (q - 2 * α.degree) (yCoeff α f) := by
  refine ⟨fun i m => ?_, fun i m => ?_, fun a b m hm => ?_⟩
  · exact LinearMap.congr_fun (((yCoeff_comp_lTensor α (M.xl i) f).symm.trans
      (congrArg _ (hf.2.1 i))).trans (yCoeff_lTensor_comp α (N.xl i) f)) m
  · exact LinearMap.congr_fun (((yCoeff_comp_lTensor α (M.xr i) f).symm.trans
      (congrArg _ (hf.2.2.1 i))).trans (yCoeff_lTensor_comp α (N.xr i) f)) m
  · have h : (1 : MvPolynomial (Fin n) k) ⊗ₜ[k] m ∈ extensionPiece M.piece a b := by
      rw [← MvPolynomial.C_1]
      exact monomial_tmul_mem_extensionPiece 0 (by simpa using hm)
    have h' := coeffPart_mem_of_mem_extensionPiece (hf.2.2.2 a b _ h) α
    rwa [yCoeff_apply, show b + (q - 2 * α.degree) = b + q - 2 * α.degree by ring]

/-- Between bounded complexes a map of y-ified modules is given by bimodule maps, one for each
monomial in `y`. -/
theorem exists_mem_yMaps_of_isLinearMap (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hf : IsLinearMap M N q f) :
    ∃ x ∈ yMaps Finset.univ (Fin n) M N 0 q 0, x.1 = f := by
  classical
  obtain ⟨R, hR⟩ := exists_yMaps_eq_bot (S := Finset.univ) (ι := Fin n) hM hN q
  have hb : ∀ α : Fin n →₀ ℕ,
      IsBimodHom M N (0 + 2 * α.degree) (q - 2 * α.degree) (yCoeff α f) := fun α =>
    (isBimodHom_yCoeff_of_isLinearMap hf α).congr_deg (zero_add _).symm rfl
  have h0 : ∀ α : Fin n →₀ ℕ, R ≤ α.degree → yCoeff α f = 0 := fun α hα => by
    have hm := yPair_mem_yMaps (S := Finset.univ) (f := ⟨_, (hb α).mem_biHom⟩) (hb α)
      (le_refl α.degree)
    rw [hR 0 _ hα, Submodule.mem_bot] at hm
    have h := congrArg (fun x => yCoeff α x.1) hm
    simp only [yPair_apply] at h
    rwa [yCoeff_yTerm, if_pos rfl, Prod.fst_zero, map_zero] at h
  let s := (Finset.range R).biUnion fun r => (Finset.univ : Finset (Fin n)).finsuppAntidiag r
  let x : YPair Finset.univ (Fin n) M N :=
    ∑ α ∈ s, yPair Finset.univ α ⟨_, (hb α).mem_biHom⟩
  have hx : x ∈ yMaps Finset.univ (Fin n) M N 0 q 0 :=
    sum_mem fun α _ => yPair_mem_yMaps (hb α) (Nat.zero_le _)
  refine ⟨x, hx, ext_of_comp_coeffMulX (fun c => (yMaps_commute_coeffMulX hx c).1) hf.1
    fun v => sub_eq_zero.mp (eq_zero_of_coeffPart fun β => ?_)⟩
  rw [map_sub, ← yCoeff_apply, ← yCoeff_apply, sub_eq_zero]
  refine LinearMap.congr_fun ?_ v
  simp only [x, Prod.fst_sum, map_sum, yPair_apply, yCoeff_yTerm, Finset.sum_ite_eq']
  split_ifs with hβ
  · rfl
  · refine (h0 β (not_lt.mp fun h => hβ ?_)).symm
    exact Finset.mem_biUnion.mpr
      ⟨β.degree, Finset.mem_range.mpr h, mem_finsuppAntidiag_univ_iff.mpr rfl⟩

/-- The map of a pair is a map of y-ified modules. -/
theorem isLinearMap_of_mem_yMaps {x : YPair Finset.univ (Fin n) M N}
    (hx : x ∈ yMaps Finset.univ (Fin n) M N 0 q 0) : IsLinearMap M N q x.1 := by
  refine ⟨fun c => (yMaps_commute_coeffMulX hx c).1,
    fun i => yMaps_fst_natural hx _ _ fun f => LinearMap.ext (f.2.1 i),
    fun i => yMaps_fst_natural hx _ _ fun f => LinearMap.ext (f.2.2 i), fun a b t ht => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, g, hg, -, rfl⟩ := hx
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨m, v, hv, rfl⟩ := ht
      simp only [yPair_apply, yTerm_tmul, MvPolynomial.monomial_mul, one_mul]
      refine monomial_tmul_mem_extensionPiece _ ?_
      rw [map_add]
      push_cast
      convert hg.mem _ _ v hv using 2 <;> ring
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  | zero => simp
  | add x y _ _ hx hy => rw [Prod.fst_add, LinearMap.add_apply]; exact add_mem hx hy
  | smul c x _ hx => rw [Prod.smul_fst, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hx

/-- A y-ification of a bounded complex is a differential `d + O(y)` of the standard curvature. -/
theorem exists_isYLift (hM : IsHomBounded M) (Y : Yification M σ) :
    ∃ D, IsYLift Finset.univ id σ D ∧ D.1 = Y.D := by
  obtain ⟨x, hx, hfst⟩ := exists_mem_yMaps_of_isLinearMap hM hM
    (⟨fun i => (Y.commute_y i).symm, fun i => (Y.commute_xl i).symm,
      fun i => (Y.commute_xr i).symm, Y.D_mem⟩ : IsLinearMap M M 1 Y.D)
  refine ⟨x, ⟨hx, LinearMap.ext fun v => ?_, by rw [hfst]; exact Y.D_mul_D⟩, hfst⟩
  rw [yCoeff_apply, hfst, coeffPart_zero_eq_constantPart, Y.constantPart_D, constantPart_tmul,
    map_one, one_smul]

/-- On a bounded complex without chain maps of negative degree up to homotopy all y-ifications
are homotopy equivalent. -/
theorem homotopyEquivalent (hM : IsHomBounded M) (hneg : NegHomTrivial M M)
    (A B : Yification M σ) : A.HomotopyEquivalent B := by
  classical
  obtain ⟨D, hD, hDA⟩ := exists_isYLift hM A
  obtain ⟨E, hE, hEB⟩ := exists_isYLift hM B
  obtain ⟨F, hF, G, hG, H, hH, H', hH', -, hFD, hGE, hGF, hFG⟩ :=
    exists_yHtpyEquiv hM hM hneg hneg hneg hneg (HtpyData.refl M) hD hE
  refine ⟨F.1, G.1, H.1, H'.1, isLinearMap_of_mem_yMaps hF, isLinearMap_of_mem_yMaps hG,
    isLinearMap_of_mem_yMaps hH, isLinearMap_of_mem_yMaps hH', ?_, ?_, ?_, ?_⟩
  · rw [← hDA, ← hEB]; exact congrArg Prod.fst hFD
  · rw [← hDA, ← hEB]; exact congrArg Prod.fst hGE
  · rw [← hDA]; exact congrArg Prod.fst hGF
  · rw [← hEB]; exact congrArg Prod.fst hFG

end Yification

/-- The strict y-ification of the Rouquier complex of a word has the curvature
`∑ i, (x (w i) - x' i) y (w i)`, reduces to the Rouquier complex when all `y i` vanish and is
homotopy equivalent to every y-ification. -/
theorem rouquierAction_yification_spec (k : Type) [CommRing k] (n : ℕ)
    (β : List (Fin (n - 1) × Bool)) :
    let T := rouquierAction k n β
    let M := rouquierEH k n β
    let w := Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk β))
    T.yification.D ∘ₗ T.yification.D = ∑ i : Fin n,
        LinearMap.rTensor M.carrier
            (LinearMap.mulLeft k (MvPolynomial.X (w i) : MvPolynomial (Fin n) k)) ∘ₗ
          LinearMap.lTensor (MvPolynomial (Fin n) k) (M.xl (w i) - M.xr i) ∧
      (∀ v : M.carrier, ∀ p : MvPolynomial (Fin n) k,
        (TensorProduct.lid k M.carrier) (LinearMap.rTensor M.carrier
            (MvPolynomial.aeval fun _ : Fin n => (0 : k)).toLinearMap
            (T.yification.D (p ⊗ₜ[k] v))) =
          MvPolynomial.aeval (fun _ : Fin n => (0 : k)) p • M.d v) ∧
      ∀ Y : Yification M w⁻¹, T.yification.HomotopyEquivalent Y := by
  intro T M w
  refine ⟨T.yification_D_comp_self, fun v p => ?_, fun Y => ?_⟩
  · refine (T.yification.constantPart_D _).trans ?_
    rw [constantPart_tmul, map_smul]
  · exact Yification.homotopyEquivalent (isHomBounded_rouquierEH β)
      (BimoduleComplex.negHomTrivial_of_htpyEquiv _ (htpyEquiv_rouquierBraid_mk k n β)
        (htpyEquiv_rouquierBraid_mk k n β)) _ Y

/-- On the homology of a labelled word the variables of a strand and of its successor along the
permutation act alike. -/
theorem rouquierAction_labelledX_apply_perm (k : Type) [CommRing k] {ι : Type} (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) (lab : Fin n → ι) (i : Fin n) :
    (rouquierAction k n w).labelledX lab (Braid.strandPerm w i) =
      (rouquierAction k n w).labelledX lab i := by
  rw [Braid.strandPerm_eq_toPerm_inv]
  exact (rouquierAction k n w).labelledX_apply_perm lab i

end Soergel
