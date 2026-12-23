import Canon.Lemmas.Soergel.NullHom
import Canon.Lemmas.Soergel.TensorShift
import Canon.Lemmas.Soergel.RightFree

/-!
# Tensoring with an invertible complex of graded bimodules

A complex `U` of graded bimodules over the polynomial ring is invertible up to homotopy when
there is a complex `U'` with `U' ⊗ U ≃ R ≃ U ⊗ U'` (`Soergel.BimoduleComplex.IsInvertible`); the
Rouquier complexes of braid words are invertible (`isInvertible_rouquierEH`).  For such a `U`
the functors `U ⊗ -` and `- ⊗ U` are equivalences of homotopy categories.  This file contains
what the construction of the symmetrizer complexes uses of that:

* the contractions `V ⊗ (V' ⊗ X) ≃ X` and `(X ⊗ V) ⊗ V' ≃ X` for `V ⊗ V' ≃ R`, natural in `X`
  for bimodule maps (`HtpyData.cancelLeft`, `HtpyData.cancelRight`);
* faithfulness: a chain map `F` with `1 ⊗ F` or `F ⊗ 1` null-homotopic is null-homotopic
  (`IsNullHtpy.of_tensorLeft`, `IsNullHtpy.of_tensorRight`);
* fullness on the right: every chain map `A ⊗ U → B ⊗ U` is homotopic to `g ⊗ 1` for a chain map
  `g : A → B` (`IsInvertible.exists_tensorRight_htpy`);
* the groups of chain maps up to homotopy do not change on the left:
  `NullHom (U ⊗ A) (U ⊗ B) a b` is equivalent to `NullHom A B a b`
  (`IsInvertible.nullHom_tensorLeft_iff`);
* absorption: a twisted direct sum with a contractible summand is homotopy equivalent to the
  other summand (`HtpyEquiv.twist_of_contractible_left`, `HtpyEquiv.twist_of_contractible_right`),
  so that `F_i ⊗ W ≃ W(1)[-1]` and `F_i⁻¹ ⊗ W ≃ W(-1)[1]` as soon as `B_i ⊗ W` is contractible
  (`htpyEquiv_positiveEH_tensor_of_contractible`, `htpyEquiv_negativeEH_tensor_of_contractible`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Action

variable {M N : BimoduleComplex k n}

/-- A bimodule map commutes with the left action of polynomials. -/
theorem IsBimodHom.lact_apply {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a b f) (p : MvPolynomial (Fin n) k) (m : M.carrier) :
    f (lact M p m) = lact N p (f m) := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C c => rw [lact_C, lact_C, map_smul]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | mul_X p i hp => rw [lact_mul_X, lact_mul_X, hp, hf.xl]

/-- A bimodule map commutes with the right action of polynomials. -/
theorem IsBimodHom.ract_apply {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a b f) (p : MvPolynomial (Fin n) k) (m : M.carrier) :
    f (ract M p m) = ract N p (f m) := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C c => rw [ract_C, ract_C, map_smul]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | mul_X p i hp => rw [ract_mul_X, ract_mul_X, hp, hf.xr]

end Action

section Transport

variable {X X' Y Y' : BimoduleComplex k n}

/-- A chain map whose composite with the chain map of a homotopy equivalence into its source is
null-homotopic is null-homotopic. -/
theorem IsNullHtpy.of_comp_htpyData (p : HtpyData X' X) {a b : ℤ}
    {F : X.carrier →ₗ[k] Y.carrier} (hF : IsChainMap X Y a b F)
    (h : IsNullHtpy X' Y a b (F ∘ₗ p.f)) : IsNullHtpy X Y a b F := by
  have h2 : IsNullHtpy X Y a b ((F ∘ₗ p.f) ∘ₗ p.g) :=
    (h.comp_right p.isChainMap_g).congr_deg (zero_add a) (zero_add b)
  have h3 : IsNullHtpy X Y a b (F ∘ₗ (p.f ∘ₗ p.g - LinearMap.id)) :=
    (IsNullHtpy.comp_left hF p.isNullHtpy_fg).congr_deg (zero_add a) (zero_add b)
  have hF' : F = (F ∘ₗ p.f) ∘ₗ p.g - F ∘ₗ (p.f ∘ₗ p.g - LinearMap.id) := by
    ext m; simp
  rw [hF']
  exact h2.sub h3

/-- A chain map whose composite with the chain map of a homotopy equivalence out of its target
is null-homotopic is null-homotopic. -/
theorem IsNullHtpy.of_htpyData_comp (q : HtpyData Y Y') {a b : ℤ}
    {F : X.carrier →ₗ[k] Y.carrier} (hF : IsChainMap X Y a b F)
    (h : IsNullHtpy X Y' a b (q.f ∘ₗ F)) : IsNullHtpy X Y a b F := by
  have h2 : IsNullHtpy X Y a b (q.g ∘ₗ (q.f ∘ₗ F)) :=
    (IsNullHtpy.comp_left q.isChainMap_g h).congr_deg (add_zero a) (add_zero b)
  have h3 : IsNullHtpy X Y a b ((q.g ∘ₗ q.f - LinearMap.id) ∘ₗ F) :=
    (q.isNullHtpy_gf.comp_right hF).congr_deg (add_zero a) (add_zero b)
  have hF' : F = q.g ∘ₗ (q.f ∘ₗ F) - (q.g ∘ₗ q.f - LinearMap.id) ∘ₗ F := by
    ext m; simp
  rw [hF']
  exact h2.sub h3

end Transport

section TensorMapLinear

variable {M M' N N' : BimoduleComplex k n}

/-- The tensor product of maps is additive in the first map: the case of a difference. -/
theorem tensorMap_sub_left (f₁ f₂ : M.carrier →ₗ[k] M'.carrier) (g : N.carrier →ₗ[k] N'.carrier)
    (hf₁ : ∀ i m, f₁ (M.xr i m) = M'.xr i (f₁ m)) (hf₂ : ∀ i m, f₂ (M.xr i m) = M'.xr i (f₂ m))
    (hf : ∀ i m, (f₁ - f₂) (M.xr i m) = M'.xr i ((f₁ - f₂) m))
    (hg : ∀ i m, g (N.xl i m) = N'.xl i (g m)) :
    tensorMap (f₁ - f₂) g hf hg = tensorMap f₁ g hf₁ hg - tensorMap f₂ g hf₂ hg :=
  tensor_ext M N fun m m' => by
    simp only [tensorMap_tmul, LinearMap.sub_apply, sub_tmul]

end TensorMapLinear

section Cancel

variable {V V' : BimoduleComplex k n}

/-- The left unit isomorphism `R ⊗ X ≃ X`, `f ⊗ x ↦ f x`, as a homotopy equivalence. -/
def HtpyData.leftUnit (X : BimoduleComplex k n) : HtpyData ((regular k n).tensor X) X :=
  (HtpyData.ofEquiv' (leftUnitEquiv X) (leftUnitEquiv_isBimodHom X) (leftUnitEquiv_d X)).symm

/-- The right unit isomorphism `X ⊗ R ≃ X`, `x ⊗ f ↦ x f`, as a homotopy equivalence. -/
def HtpyData.rightUnit (X : BimoduleComplex k n) : HtpyData (X.tensor (regular k n)) X :=
  (HtpyData.ofEquiv' (rightUnitEquiv X) (rightUnitEquiv_isBimodHom X) (rightUnitEquiv_d X)).symm

/-- For `V ⊗ V' ≃ R`, the homotopy equivalence `V ⊗ (V' ⊗ X) ≃ X` which on pure tensors is
`v ⊗ (v' ⊗ x) ↦ e(v ⊗ v') x`. -/
def HtpyData.cancelLeft (e : HtpyData (V.tensor V') (regular k n)) (X : BimoduleComplex k n) :
    HtpyData (V.tensor (V'.tensor X)) X :=
  ((HtpyData.assoc V V' X).symm.trans (e.tensorRight X)).trans (HtpyData.leftUnit X)

/-- The contraction `V ⊗ (V' ⊗ X) → X` is natural in `X` for bimodule maps. -/
theorem HtpyData.cancelLeft_natural (e : HtpyData (V.tensor V') (regular k n))
    {X Y : BimoduleComplex k n} {a b : ℤ} {F : X.carrier →ₗ[k] Y.carrier}
    (hF : IsBimodHom X Y a b F)
    (h : ∀ i t, tensorMap (LinearMap.id : V'.carrier →ₗ[k] V'.carrier) F (fun _ _ => rfl) hF.xl
        ((V'.tensor X).xl i t) =
      (V'.tensor Y).xl i (tensorMap (LinearMap.id : V'.carrier →ₗ[k] V'.carrier) F
        (fun _ _ => rfl) hF.xl t)) :
    F ∘ₗ (HtpyData.cancelLeft e X).f =
      (HtpyData.cancelLeft e Y).f ∘ₗ
        tensorMap (LinearMap.id : V.carrier →ₗ[k] V.carrier)
          (tensorMap (LinearMap.id : V'.carrier →ₗ[k] V'.carrier) F (fun _ _ => rfl) hF.xl)
          (fun _ _ => rfl) h :=
  tensor_ext_right V V' X fun v v' x => by
    simp only [LinearMap.comp_apply, tensorMap_tmul, LinearMap.id_coe, id_eq]
    exact hF.lact_apply (ofPoly.symm (e.f (tmul V V' v v'))) x

/-- For `V ⊗ V' ≃ R`, the homotopy equivalence `(X ⊗ V) ⊗ V' ≃ X` which on pure tensors is
`(x ⊗ v) ⊗ v' ↦ x e(v ⊗ v')`. -/
def HtpyData.cancelRight (e : HtpyData (V.tensor V') (regular k n)) (X : BimoduleComplex k n) :
    HtpyData ((X.tensor V).tensor V') X :=
  ((HtpyData.assoc X V V').trans (HtpyData.tensorLeft X e)).trans (HtpyData.rightUnit X)

/-- The contraction `(X ⊗ V) ⊗ V' → X` is natural in `X` for bimodule maps. -/
theorem HtpyData.cancelRight_natural (e : HtpyData (V.tensor V') (regular k n))
    {X Y : BimoduleComplex k n} {a b : ℤ} {F : X.carrier →ₗ[k] Y.carrier}
    (hF : IsBimodHom X Y a b F)
    (h : ∀ i t, tensorMap F (LinearMap.id : V.carrier →ₗ[k] V.carrier) hF.xr (fun _ _ => rfl)
        ((X.tensor V).xr i t) =
      (Y.tensor V).xr i (tensorMap F (LinearMap.id : V.carrier →ₗ[k] V.carrier) hF.xr
        (fun _ _ => rfl) t)) :
    F ∘ₗ (HtpyData.cancelRight e X).f =
      (HtpyData.cancelRight e Y).f ∘ₗ
        tensorMap (tensorMap F (LinearMap.id : V.carrier →ₗ[k] V.carrier) hF.xr (fun _ _ => rfl))
          (LinearMap.id : V'.carrier →ₗ[k] V'.carrier) h (fun _ _ => rfl) :=
  tensor_ext_left X V V' fun x v v' => by
    simp only [LinearMap.comp_apply, tensorMap_tmul, LinearMap.id_coe, id_eq]
    exact hF.ract_apply (ofPoly.symm (e.f (tmul V V' v v'))) x

end Cancel

section Faithful

variable {V V' : BimoduleComplex k n} {X Y : BimoduleComplex k n}

/-- Tensoring on the left with one factor of a pair with `V ⊗ V' ≃ R` is faithful up to homotopy:
a chain map `F` of homological degree zero such that `1 ⊗ F : V' ⊗ X → V' ⊗ Y` is null-homotopic
is null-homotopic. -/
theorem IsNullHtpy.of_tensorLeft (e : HtpyData (V.tensor V') (regular k n)) {a : ℤ}
    {F : X.carrier →ₗ[k] Y.carrier} (hF : IsChainMap X Y a 0 F)
    (h : IsNullHtpy (V'.tensor X) (V'.tensor Y) a 0
      (tensorMap LinearMap.id F (fun _ _ => rfl) hF.xl)) : IsNullHtpy X Y a 0 F := by
  have h1 := IsNullHtpy.tensorLeft V h
  have h2 : IsNullHtpy (V.tensor (V'.tensor X)) Y a 0 (F ∘ₗ (HtpyData.cancelLeft e X).f) := by
    rw [HtpyData.cancelLeft_natural e hF.toIsBimodHom h.isChainMap.xl]
    exact (IsNullHtpy.comp_left (HtpyData.cancelLeft e Y).isChainMap_f h1).congr_deg
      (add_zero a) (add_zero 0)
  exact IsNullHtpy.of_comp_htpyData (HtpyData.cancelLeft e X) hF h2

/-- Tensoring on the right with one factor of a pair with `V ⊗ V' ≃ R` is faithful up to
homotopy: a chain map `F` such that `F ⊗ 1 : X ⊗ V → Y ⊗ V` is null-homotopic is
null-homotopic. -/
theorem IsNullHtpy.of_tensorRight (e : HtpyData (V.tensor V') (regular k n)) {a b : ℤ}
    {F : X.carrier →ₗ[k] Y.carrier} (hF : IsChainMap X Y a b F)
    (h : IsNullHtpy (X.tensor V) (Y.tensor V) a b
      (tensorMap F LinearMap.id hF.xr (fun _ _ => rfl))) : IsNullHtpy X Y a b F := by
  have h1 := IsNullHtpy.tensorRight h V'
  have h2 : IsNullHtpy ((X.tensor V).tensor V') Y a b (F ∘ₗ (HtpyData.cancelRight e X).f) := by
    rw [HtpyData.cancelRight_natural e hF.toIsBimodHom h.isChainMap.xr]
    exact (IsNullHtpy.comp_left (HtpyData.cancelRight e Y).isChainMap_f h1).congr_deg
      (add_zero a) (add_zero b)
  exact IsNullHtpy.of_comp_htpyData (HtpyData.cancelRight e X) hF h2

end Faithful

section Full

variable {U U' : BimoduleComplex k n} {A B : BimoduleComplex k n}

/-- Tensoring on the right with an invertible complex is full up to homotopy: every chain map
`A ⊗ U → B ⊗ U` is homotopic to `g ⊗ 1` for a chain map `g : A → B` of the same bidegree. -/
theorem exists_tensorRight_htpy (e₁ : HtpyData (U.tensor U') (regular k n))
    (e₂ : HtpyData (U'.tensor U) (regular k n)) {a b : ℤ}
    {F : (A.tensor U).carrier →ₗ[k] (B.tensor U).carrier}
    (hF : IsChainMap (A.tensor U) (B.tensor U) a b F) :
    ∃ (g : A.carrier →ₗ[k] B.carrier) (hg : IsChainMap A B a b g),
      IsNullHtpy (A.tensor U) (B.tensor U) a b
        (tensorMap g LinearMap.id hg.xr (fun _ _ => rfl) - F) := by
  have hF1 := hF.tensorRight U'
  have hc : IsChainMap ((A.tensor U).tensor U') B a b
      ((HtpyData.cancelRight e₁ B).f ∘ₗ tensorMap F LinearMap.id hF.xr (fun _ _ => rfl)) :=
    ((HtpyData.cancelRight e₁ B).isChainMap_f.comp hF1).congr_deg (add_zero a) (add_zero b)
  have hg : IsChainMap A B a b
      (((HtpyData.cancelRight e₁ B).f ∘ₗ tensorMap F LinearMap.id hF.xr (fun _ _ => rfl)) ∘ₗ
        (HtpyData.cancelRight e₁ A).g) :=
    (hc.comp (HtpyData.cancelRight e₁ A).isChainMap_g).congr_deg (zero_add a) (zero_add b)
  refine ⟨_, hg, ?_⟩
  have hg1 := hg.tensorRight U
  have hD : IsChainMap (A.tensor U) (B.tensor U) a b
      (tensorMap _ LinearMap.id hg.xr (fun _ _ => rfl) - F) := hg1.sub hF
  refine IsNullHtpy.of_tensorRight e₂ hD ?_
  rw [tensorMap_sub_left _ _ _ hg1.xr hF.xr]
  have hD1 : IsChainMap ((A.tensor U).tensor U') ((B.tensor U).tensor U') a b
      (tensorMap (tensorMap _ LinearMap.id hg.xr (fun _ _ => rfl)) LinearMap.id hg1.xr
        (fun _ _ => rfl) - tensorMap F LinearMap.id hF.xr (fun _ _ => rfl)) :=
    (hg1.tensorRight U').sub hF1
  refine IsNullHtpy.of_htpyData_comp (HtpyData.cancelRight e₁ B) hD1 ?_
  rw [LinearMap.comp_sub, ← HtpyData.cancelRight_natural e₁ hg.toIsBimodHom hg1.xr]
  have h3 := (IsNullHtpy.comp_left hc (HtpyData.cancelRight e₁ A).isNullHtpy_gf).congr_deg
    (zero_add a) (zero_add b)
  have e : ((HtpyData.cancelRight e₁ B).f ∘ₗ tensorMap F LinearMap.id hF.xr (fun _ _ => rfl)) ∘ₗ
      ((HtpyData.cancelRight e₁ A).g ∘ₗ (HtpyData.cancelRight e₁ A).f - LinearMap.id) =
      (((HtpyData.cancelRight e₁ B).f ∘ₗ tensorMap F LinearMap.id hF.xr (fun _ _ => rfl)) ∘ₗ
        (HtpyData.cancelRight e₁ A).g) ∘ₗ (HtpyData.cancelRight e₁ A).f -
      (HtpyData.cancelRight e₁ B).f ∘ₗ tensorMap F LinearMap.id hF.xr (fun _ _ => rfl) := by
    ext t; simp
  rwa [e] at h3

end Full

section NullHomTensor

variable {U U' : BimoduleComplex k n} {A B : BimoduleComplex k n}

/-- If every degree-preserving chain map `A → B` is null-homotopic, then so is every
degree-preserving chain map `U ⊗ A → U ⊗ B`, for an invertible complex `U`. -/
theorem NullHom.tensorLeft_zero (e₁ : HtpyData (U'.tensor U) (regular k n))
    (e₂ : HtpyData (U.tensor U') (regular k n)) (h : NullHom A B 0 0) :
    NullHom (U.tensor A) (U.tensor B) 0 0 := by
  intro F hF
  have hF1 := hF.tensorLeft U'
  have hc : IsChainMap (U'.tensor (U.tensor A)) B 0 0
      ((HtpyData.cancelLeft e₁ B).f ∘ₗ tensorMap LinearMap.id F (fun _ _ => rfl) hF.xl) :=
    ((HtpyData.cancelLeft e₁ B).isChainMap_f.comp hF1).congr_deg (add_zero 0) (add_zero 0)
  have hg : IsChainMap A B 0 0
      (((HtpyData.cancelLeft e₁ B).f ∘ₗ tensorMap LinearMap.id F (fun _ _ => rfl) hF.xl) ∘ₗ
        (HtpyData.cancelLeft e₁ A).g) :=
    (hc.comp (HtpyData.cancelLeft e₁ A).isChainMap_g).congr_deg (zero_add 0) (zero_add 0)
  have h2 : IsNullHtpy (U'.tensor (U.tensor A)) B 0 0
      ((HtpyData.cancelLeft e₁ B).f ∘ₗ tensorMap LinearMap.id F (fun _ _ => rfl) hF.xl) :=
    IsNullHtpy.of_comp_htpyData (HtpyData.cancelLeft e₁ A).symm hc (h _ hg)
  exact IsNullHtpy.of_tensorLeft e₂ hF
    (IsNullHtpy.of_htpyData_comp (HtpyData.cancelLeft e₁ B) hF1 h2)

/-- If every chain map `A → B` of bidegree `(a, b)` is null-homotopic, then so is every chain
map `U ⊗ A → U ⊗ B` of that bidegree, for an invertible complex `U`. -/
theorem NullHom.tensorLeft (e₁ : HtpyData (U'.tensor U) (regular k n))
    (e₂ : HtpyData (U.tensor U') (regular k n)) {a b : ℤ} (h : NullHom A B a b) :
    NullHom (U.tensor A) (U.tensor B) a b := by
  have h1 : NullHom (A.shift a b) B 0 0 :=
    NullHom.shift_left_iff.2 (h.congr_deg (zero_add a).symm (zero_add b).symm)
  have h3 := NullHom.of_htpyEquiv_left (HtpyEquiv.tensorShift U A a b)
    (NullHom.tensorLeft_zero e₁ e₂ h1)
  exact (NullHom.shift_left_iff.1 h3).congr_deg (zero_add a) (zero_add b)

end NullHomTensor

/-- A complex of graded bimodules is invertible up to homotopy: some complex is a two-sided
inverse of it for the tensor product, up to homotopy equivalence. -/
def IsInvertible (U : BimoduleComplex k n) : Prop :=
  ∃ U' : BimoduleComplex k n, HtpyEquiv (U'.tensor U) (regular k n) ∧
    HtpyEquiv (U.tensor U') (regular k n)

namespace IsInvertible

variable {U V A B : BimoduleComplex k n}

/-- The regular bimodule is invertible. -/
theorem regular : IsInvertible (regular k n) :=
  ⟨Soergel.regular k n, HtpyEquiv.leftUnit _, HtpyEquiv.leftUnit _⟩

/-- The tensor product of two invertible complexes is invertible. -/
theorem tensor (hU : IsInvertible U) (hV : IsInvertible V) : IsInvertible (U.tensor V) := by
  obtain ⟨U', h1, h2⟩ := hU
  obtain ⟨V', h3, h4⟩ := hV
  refine ⟨V'.tensor U', ?_, ?_⟩
  · exact ((HtpyEquiv.assoc V' U' (U.tensor V)).trans
      ((HtpyEquiv.refl V').tensor (((HtpyEquiv.assoc U' U V).symm.trans
        (h1.tensor (HtpyEquiv.refl V))).trans (HtpyEquiv.leftUnit V)))).trans h3
  · exact ((HtpyEquiv.assoc U V (V'.tensor U')).trans
      ((HtpyEquiv.refl U).tensor (((HtpyEquiv.assoc V V' U').symm.trans
        (h4.tensor (HtpyEquiv.refl U'))).trans (HtpyEquiv.leftUnit U')))).trans h2

/-- Tensoring on the left with an invertible complex does not change the vanishing of the chain
maps of a given bidegree up to homotopy. -/
theorem nullHom_tensorLeft_iff (hU : IsInvertible U) {a b : ℤ} :
    NullHom (U.tensor A) (U.tensor B) a b ↔ NullHom A B a b := by
  obtain ⟨U', ⟨e₁⟩, ⟨e₂⟩⟩ := hU
  refine ⟨fun h => ?_, NullHom.tensorLeft e₁ e₂⟩
  exact NullHom.of_htpyEquiv_right ⟨HtpyData.cancelLeft e₁ B⟩
    (NullHom.of_htpyEquiv_left ⟨HtpyData.cancelLeft e₁ A⟩ (NullHom.tensorLeft e₂ e₁ h))

/-- Tensoring on the right with an invertible complex is full up to homotopy: every chain map
`A ⊗ U → B ⊗ U` is homotopic to `g ⊗ 1` for a chain map `g : A → B` of the same bidegree. -/
theorem exists_tensorRight_htpy (hU : IsInvertible U) {a b : ℤ}
    {F : (A.tensor U).carrier →ₗ[k] (B.tensor U).carrier}
    (hF : IsChainMap (A.tensor U) (B.tensor U) a b F) :
    ∃ (g : A.carrier →ₗ[k] B.carrier) (hg : IsChainMap A B a b g),
      IsNullHtpy (A.tensor U) (B.tensor U) a b
        (tensorMap g LinearMap.id hg.xr (fun _ _ => rfl) - F) := by
  obtain ⟨U', ⟨e₁⟩, ⟨e₂⟩⟩ := hU
  exact BimoduleComplex.exists_tensorRight_htpy e₂ e₁ hF

end IsInvertible

end BimoduleComplex

open BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ)

/-- The complex of a positive crossing is invertible, with inverse the complex of the negative
crossing. -/
theorem isInvertible_positiveEH (i : Fin (n - 1)) : IsInvertible (positiveEH k n i) :=
  ⟨negativeEH k n i, htpyEquiv_negativeEH_tensor_positiveEH k n i,
    htpyEquiv_positiveEH_tensor_negativeEH k n i⟩

/-- The complex of a negative crossing is invertible, with inverse the complex of the positive
crossing. -/
theorem isInvertible_negativeEH (i : Fin (n - 1)) : IsInvertible (negativeEH k n i) :=
  ⟨positiveEH k n i, htpyEquiv_positiveEH_tensor_negativeEH k n i,
    htpyEquiv_negativeEH_tensor_positiveEH k n i⟩

/-- The Rouquier complex of a braid word is invertible up to homotopy. -/
theorem isInvertible_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    IsInvertible (rouquierEH k n w) := by
  induction w with
  | nil => exact IsInvertible.regular
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · exact (isInvertible_negativeEH k n i).tensor ih
    · exact (isInvertible_positiveEH k n i).tensor ih

namespace BimoduleComplex

variable {k n}

section Absorb

variable {A B : BimoduleComplex k n}

/-- A twisted direct sum whose first summand is contractible is homotopy equivalent to its
second summand. -/
theorem HtpyEquiv.twist_of_contractible_left (φ : TwistMap A B) (hA : Contractible A) :
    HtpyEquiv (twist A B φ) B := by
  obtain ⟨h, hh, hid⟩ := hA
  have hh' : IsBimodHom A A 0 (-1) h := hh.congr_deg rfl (by norm_num)
  have hid' : ∀ x, A.d (h x) + h (A.d x) = x := fun x => by
    have := hid x
    simp only [LinearMap.id_coe, id_eq, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul] at this
    exact this.symm
  have hφd : ∀ m, B.d (φ.toFun m) = -φ.toFun (A.d m) := fun m =>
    eq_neg_of_add_eq_zero_right (φ.anti m)
  refine ⟨{
    f := twist.snd - φ.toFun ∘ₗ h ∘ₗ twist.fst
    g := twist.inr
    h := -(twist.inl ∘ₗ h ∘ₗ twist.fst)
    h' := 0
    hf := twist.snd_isBimodHom.sub
      ((φ.isBimodHom.comp (hh'.comp twist.fst_isBimodHom)).congr_deg (by norm_num)
        (by norm_num))
    hg := twist.inr_isBimodHom
    hh := ((twist.inl_isBimodHom.comp (hh'.comp twist.fst_isBimodHom)).congr_deg (by norm_num)
      (by norm_num)).neg
    hh' := IsBimodHom.zero B B 0 (-1)
    f_d := fun u => ?_
    g_d := fun y => (twist.d_inr y).symm
    gf := fun u => ?_
    fg := fun y => ?_ }⟩
  · have h1 := congrArg φ.toFun (hid' (twist.fst u))
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, twist.snd_d, twist.fst_d, map_sub,
      hφd, map_add] at h1 ⊢
    rw [← h1]
    abel
  · have h1 := hid' (twist.fst u)
    refine twist.ext ?_ ?_
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_sub,
        map_add, map_neg, twist.fst_inr, twist.fst_d, twist.fst_inl]
      linear_combination (norm := module) h1
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_sub,
        map_add, map_neg, twist.snd_inr, twist.snd_d, twist.snd_inl, twist.fst_inl, map_zero,
        neg_zero, add_zero]
      abel
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, twist.snd_inr, twist.fst_inr, map_zero,
      sub_zero, sub_self, LinearMap.zero_apply, add_zero]

/-- A twisted direct sum whose second summand is contractible is homotopy equivalent to its
first summand. -/
theorem HtpyEquiv.twist_of_contractible_right (φ : TwistMap A B) (hB : Contractible B) :
    HtpyEquiv (twist A B φ) A := by
  obtain ⟨h, hh, hid⟩ := hB
  have hh' : IsBimodHom B B 0 (-1) h := hh.congr_deg rfl (by norm_num)
  have hid' : ∀ y, B.d (h y) + h (B.d y) = y := fun y => by
    have := hid y
    simp only [LinearMap.id_coe, id_eq, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul] at this
    exact this.symm
  have hφd : ∀ m, φ.toFun (A.d m) = -B.d (φ.toFun m) := fun m =>
    eq_neg_of_add_eq_zero_left (φ.anti m)
  refine ⟨{
    f := twist.fst
    g := twist.inl - twist.inr ∘ₗ h ∘ₗ φ.toFun
    h := -(twist.inr ∘ₗ h ∘ₗ twist.snd)
    h' := 0
    hf := twist.fst_isBimodHom
    hg := twist.inl_isBimodHom.sub
      ((twist.inr_isBimodHom.comp (hh'.comp φ.isBimodHom)).congr_deg (by norm_num)
        (by norm_num))
    hh := ((twist.inr_isBimodHom.comp (hh'.comp twist.snd_isBimodHom)).congr_deg (by norm_num)
      (by norm_num)).neg
    hh' := IsBimodHom.zero A A 0 (-1)
    f_d := fun u => twist.fst_d u
    g_d := fun x => ?_
    gf := fun u => ?_
    fg := fun x => ?_ }⟩
  · have h1 := hid' (φ.toFun x)
    refine twist.ext ?_ ?_
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, twist.fst_inl,
        twist.fst_inr, twist.fst_d, map_zero, sub_zero]
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, twist.snd_inl,
        twist.snd_inr, twist.snd_d, twist.fst_inl, twist.fst_inr, map_zero, zero_sub, hφd,
        map_neg, neg_neg, add_zero]
      linear_combination (norm := module) h1
  · have h1 := hid' (twist.snd u)
    refine twist.ext ?_ ?_
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_sub,
        map_add, map_neg, twist.fst_inl, twist.fst_inr, twist.fst_d, map_zero, sub_zero,
        sub_self, neg_zero, add_zero]
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_sub,
        map_add, map_neg, twist.snd_inl, twist.snd_inr, twist.snd_d, twist.fst_inr, map_zero,
        zero_sub, zero_add]
      linear_combination (norm := module) h1
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, twist.fst_inl, twist.fst_inr,
      sub_zero, sub_self, LinearMap.zero_apply, map_zero, add_zero]

/-- The model of `F_i ⊗ W` is homotopy equivalent to `W(1)[-1]` when the model of `B_i ⊗ W` is
contractible. -/
theorem htpyEquiv_Fp_of_contractible (i j : Fin n) {W : BimoduleComplex k n}
    (h : Contractible (Bfun i j W)) : HtpyEquiv (Fp i j W) (W.shift (-1) 1) :=
  HtpyEquiv.twist_of_contractible_left _ h

/-- The model of `F_i⁻¹ ⊗ W` is homotopy equivalent to `W(-1)[1]` when the model of `B_i ⊗ W`
is contractible. -/
theorem htpyEquiv_Fm_of_contractible (i j : Fin n) {W : BimoduleComplex k n}
    (h : Contractible (Bfun i j W)) : HtpyEquiv (Fm i j W) (W.shift 1 (-1)) :=
  HtpyEquiv.twist_of_contractible_right _ h

end Absorb

end BimoduleComplex

section Absorb

variable {k n}

/-- The model `Bfun lo hi X` is isomorphic to `B_i ⊗ X`. -/
theorem htpyEquiv_Bfun_soergel_tensor (i : Fin (n - 1)) (X : BimoduleComplex k n) :
    HtpyEquiv (Bfun (lo n i) (hi n i) X) ((soergel k n i).tensor X) :=
  ⟨HtpyData.ofEquiv' (soergelTensorEquiv i X) (soergelTensorEquiv_isBimodHom i X)
    (soergelTensorEquiv_d i X)⟩

/-- Absorption of a positive crossing: `F_i ⊗ W ≃ W(1)[-1]` when `B_i ⊗ W` is contractible. -/
theorem htpyEquiv_positiveEH_tensor_of_contractible (i : Fin (n - 1)) {W : BimoduleComplex k n}
    (h : Contractible ((soergel k n i).tensor W)) :
    HtpyEquiv ((positiveEH k n i).tensor W) (W.shift (-1) 1) :=
  (positiveEH_tensor k n i W).trans (htpyEquiv_Fp_of_contractible _ _
    (Contractible.of_htpyEquiv (htpyEquiv_Bfun_soergel_tensor i W).symm h))

/-- Absorption of a negative crossing: `F_i⁻¹ ⊗ W ≃ W(-1)[1]` when `B_i ⊗ W` is
contractible. -/
theorem htpyEquiv_negativeEH_tensor_of_contractible (i : Fin (n - 1)) {W : BimoduleComplex k n}
    (h : Contractible ((soergel k n i).tensor W)) :
    HtpyEquiv ((negativeEH k n i).tensor W) (W.shift 1 (-1)) :=
  (negativeEH_tensor k n i W).trans (htpyEquiv_Fm_of_contractible _ _
    (Contractible.of_htpyEquiv (htpyEquiv_Bfun_soergel_tensor i W).symm h))

end Absorb

end Soergel
