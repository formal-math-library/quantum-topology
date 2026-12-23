import Canon.Lemmas.Soergel.Symmetrizer.Invertible
import Canon.Lemmas.Soergel.CrossingChange
import Canon.Lemmas.Soergel.Invariance

/-!
# Conjugating a Bott–Samelson bimodule through a Rouquier complex

Let `β` be a braid word with `σ_i β = β σ_j` in the braid group. This file proves that if
`B_j ⊗ W` is contractible, then so is `B_i ⊗ F(β) ⊗ W`, where `B_i` is the Bott–Samelson bimodule
of the strands `i`, `i + 1` and `F(β)` the Rouquier complex of `β`
(`Soergel.contractible_soergel_tensor_rouquierEH_tensor`). It is the step of Elias and
Hogancamp's construction of the complexes `K_n` that moves the bimodule killing a complex
through a braid.

The proof goes through the complex `F_i = (B_i → R(1))` of the positive crossing:

* for a cone `(A → B)`, the mapping cone of the inclusion `ι : B → (A → B)` of the second term
  is homotopy equivalent to `A` (`Soergel.BimoduleComplex.HtpyData.mconeConeInr`); hence `A ⊗ X`
  is contractible exactly when `ι ⊗ 1` is a homotopy equivalence `B ⊗ X → (A → B) ⊗ X`
  (`Soergel.BimoduleComplex.contractible_tensor_iff_isHtpyEquivMap_coneInr`);
* every degree-preserving bimodule map `R(1) → F_i` is a scalar multiple of the inclusion
  `ι_i` of the term `R(1)` (`Soergel.exists_eq_smul_posInr`);
* the homotopy equivalence `F_i ⊗ F(β) ≃ F(β) ⊗ F_j` carries `1 ⊗ ι_j` to a chain map
  `R(1) ⊗ F(β) → F_i ⊗ F(β)`, which is homotopic to `g ⊗ 1` for a chain map `g : R(1) → F_i`,
  since `F(β)` is invertible; so it is homotopic to `c (ι_i ⊗ 1)` for a scalar `c`. After
  tensoring with `W` it is a homotopy equivalence, and a chain map one of whose scalar multiples
  is a homotopy equivalence is itself one (`Soergel.BimoduleComplex.IsHtpyEquivMap.of_smul`).
-/

open TensorProduct

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section ConeCriterion

variable (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f)
  (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)

/-- The inclusion of the second term of a cone `(A → B)` is a chain map. -/
theorem isChainMap_coneInr : IsChainMap B (cone A B f hf hd) 0 0 (coneInr A B f hf hd) :=
  IsChainMap.of_comm (isBimodHom_coneInr A B f hf hd) fun y => by
    rw [cone_d_apply, coneFst_coneInr, coneSnd_coneInr, map_zero, map_zero, map_zero, zero_add,
      zero_add]

/-- The mapping cone of the inclusion `B → (A → B)` of the second term of a cone is homotopy
equivalent to the first term `A`. -/
def HtpyData.mconeConeInr :
    HtpyData (mcone (coneInr A B f hf hd) (isChainMap_coneInr A B f hf hd)) A where
  f := coneFst A B f hf hd ∘ₗ mcone.snd
  g := -(mcone.inl ∘ₗ f) + mcone.inr ∘ₗ coneInl A B f hf hd
  h := -(mcone.inl ∘ₗ coneSnd A B f hf hd ∘ₗ mcone.snd)
  h' := 0
  hf := ((isBimodHom_coneFst A B f hf hd).comp mcone.snd_isBimodHom).congr_deg (by norm_num)
    (by norm_num)
  hg := ((mcone.inl_isBimodHom.comp ((isBimodHom_zero_iff_isHom 1 f).2 hf)).congr_deg
      (by norm_num) (by norm_num)).neg.add
    ((mcone.inr_isBimodHom.comp (isBimodHom_coneInl A B f hf hd)).congr_deg (by norm_num)
      (by norm_num))
  hh := ((mcone.inl_isBimodHom.comp ((isBimodHom_coneSnd A B f hf hd).comp
    mcone.snd_isBimodHom)).congr_deg (by norm_num) (by norm_num)).neg
  hh' := IsBimodHom.zero _ _ _ _
  f_d u := by
    simp only [LinearMap.comp_apply, mcone.snd_d, map_add, coneFst_coneInr, zero_add,
      cone_d_apply, coneFst_coneInl, add_zero]
  g_d a := by
    have h1 : B.d (f a) + f (A.d a) = 0 := LinearMap.congr_fun hd a
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_add, map_neg,
      mcone.d_inl, mcone.d_inr, cone_d_apply, coneFst_coneInl, coneSnd_coneInl, map_zero,
      add_zero]
    rw [eq_neg_of_add_eq_zero_right h1]
    simp only [map_neg]
    abel
  gf u := by
    refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_add,
        map_neg, map_sub, mcone.fst_inl, mcone.fst_inr, mcone.fst_d, mcone.snd_d, add_zero,
        cone_d_apply, coneSnd_coneInl, coneSnd_coneInr, zero_add, neg_neg]
      abel
    · simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_add,
        map_neg, map_sub, mcone.snd_inl, mcone.snd_inr, mcone.snd_d, mcone.fst_inl, neg_zero,
        zero_add, add_zero, map_zero]
      have h2 := coneInl_coneFst_add_coneInr_coneSnd A B f hf hd (mcone.snd u)
      linear_combination (norm := module) h2
  fg a := by
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_add, map_neg,
      mcone.snd_inl, mcone.snd_inr, neg_zero, zero_add, coneFst_coneInl, sub_self,
      LinearMap.zero_apply, map_zero]

/-- The first term of a cone `(A → B)` is contractible exactly when the inclusion of the second
term into the cone is a homotopy equivalence. -/
theorem contractible_iff_isHtpyEquivMap_coneInr :
    Contractible A ↔ IsHtpyEquivMap B (cone A B f hf hd) (coneInr A B f hf hd) := by
  rw [← contractible_mcone_iff (isChainMap_coneInr A B f hf hd)]
  exact ⟨Contractible.of_htpyEquiv ⟨(HtpyData.mconeConeInr A B f hf hd).symm⟩,
    Contractible.of_htpyEquiv ⟨HtpyData.mconeConeInr A B f hf hd⟩⟩

/-- For a cone `(A → B)` and a complex `X`, the tensor product `A ⊗ X` is contractible exactly
when the inclusion of the second term, tensored with `X`, is a homotopy equivalence
`B ⊗ X → (A → B) ⊗ X`. -/
theorem contractible_tensor_iff_isHtpyEquivMap_coneInr (X : BimoduleComplex k n) :
    Contractible (A.tensor X) ↔
      IsHtpyEquivMap (B.tensor X) ((cone A B f hf hd).tensor X)
        (tensorMap (coneInr A B f hf hd) LinearMap.id (isBimodHom_coneInr A B f hf hd).xr
          (fun _ _ => rfl)) := by
  rw [contractible_iff_isHtpyEquivMap_coneInr (A.tensor X) (B.tensor X)
    (tensorRightMap A B X f hf) (isHom_tensorRightMap A B X f hf)
    (tensorRightMap_anticomm A B X f hf hd)]
  have key : (HtpyData.coneTensor A B X f hf hd).f ∘ₗ
      tensorMap (coneInr A B f hf hd) LinearMap.id (isBimodHom_coneInr A B f hf hd).xr
        (fun _ _ => rfl) =
      coneInr (A.tensor X) (B.tensor X) (tensorRightMap A B X f hf)
        (isHom_tensorRightMap A B X f hf) (tensorRightMap_anticomm A B X f hf hd) :=
    tensor_ext B X fun b x => by
      change coneTensorEquiv A B X f hf hd (tmul (cone A B f hf hd) X (coneInr A B f hf hd b) x) =
        _
      rw [coneTensorEquiv_tmul, coneFst_coneInr, coneSnd_coneInr, zero_tmul, map_zero, zero_add]
  rw [← key]
  exact ⟨fun h => IsHtpyEquivMap.of_comp_left ((isChainMap_coneInr A B f hf hd).tensorRight X)
      ⟨HtpyData.coneTensor A B X f hf hd, rfl⟩ h,
    fun h => IsHtpyEquivMap.comp ⟨HtpyData.coneTensor A B X f hf hd, rfl⟩ h⟩

end ConeCriterion

section Naturality

variable {M M' N N' P P' : BimoduleComplex k n}

/-- Tensoring with a fixed complex on the right is compatible with composition. -/
theorem tensorMap_comp_id (f' : M'.carrier →ₗ[k] P.carrier) (f : M.carrier →ₗ[k] M'.carrier)
    (hf' : ∀ i m, f' (M'.xr i m) = P.xr i (f' m)) (hf : ∀ i m, f (M.xr i m) = M'.xr i (f m))
    (hc : ∀ i m, (f' ∘ₗ f) (M.xr i m) = P.xr i ((f' ∘ₗ f) m)) :
    tensorMap (f' ∘ₗ f) (LinearMap.id : N.carrier →ₗ[k] N.carrier) hc (fun _ _ => rfl) =
      tensorMap f' LinearMap.id hf' (fun _ _ => rfl) ∘ₗ
        tensorMap f LinearMap.id hf (fun _ _ => rfl) :=
  tensor_ext M N fun m m' => by
    simp only [tensorMap_tmul, LinearMap.comp_apply, LinearMap.id_coe, id_eq]

/-- The associativity isomorphism is natural: it carries `(f ⊗ g) ⊗ h` to `f ⊗ (g ⊗ h)`. -/
theorem assocEquiv_comp_tensorMap (f : M.carrier →ₗ[k] M'.carrier)
    (g : N.carrier →ₗ[k] N'.carrier) (h : P.carrier →ₗ[k] P'.carrier)
    (hf : ∀ i m, f (M.xr i m) = M'.xr i (f m)) (hg : ∀ i m, g (N.xl i m) = N'.xl i (g m))
    (hg' : ∀ i m, g (N.xr i m) = N'.xr i (g m)) (hh : ∀ i m, h (P.xl i m) = P'.xl i (h m))
    (hfg : ∀ i t, tensorMap f g hf hg ((M.tensor N).xr i t) =
      (M'.tensor N').xr i (tensorMap f g hf hg t))
    (hgh : ∀ i t, tensorMap g h hg' hh ((N.tensor P).xl i t) =
      (N'.tensor P').xl i (tensorMap g h hg' hh t)) :
    (assocEquiv M' N' P').toLinearMap ∘ₗ tensorMap (tensorMap f g hf hg) h hfg hh =
      tensorMap f (tensorMap g h hg' hh) hf hgh ∘ₗ (assocEquiv M N P).toLinearMap :=
  tensor_ext_left M N P fun m m' p => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorMap_tmul, assocEquiv_tmul]

/-- The associativity isomorphism is natural in its first argument: it carries `(f ⊗ 1) ⊗ 1`
to `f ⊗ 1`. -/
theorem assocEquiv_comp_tensorMap_id (f : M.carrier →ₗ[k] M'.carrier)
    (hf : ∀ i m, f (M.xr i m) = M'.xr i (f m))
    (hf1 : ∀ i t, tensorMap f (LinearMap.id : N.carrier →ₗ[k] N.carrier) hf (fun _ _ => rfl)
        ((M.tensor N).xr i t) =
      (M'.tensor N).xr i (tensorMap f LinearMap.id hf (fun _ _ => rfl) t)) :
    (assocEquiv M' N P).toLinearMap ∘ₗ
        tensorMap (tensorMap f LinearMap.id hf (fun _ _ => rfl)) LinearMap.id hf1
          (fun _ _ => rfl) =
      tensorMap f LinearMap.id hf (fun _ _ => rfl) ∘ₗ (assocEquiv M N P).toLinearMap :=
  tensor_ext_left M N P fun m m' p => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorMap_tmul, assocEquiv_tmul,
      LinearMap.id_coe, id_eq]

end Naturality

section Scalar

variable {M N : BimoduleComplex k n}

/-- A chain map some scalar multiple of which is a homotopy equivalence is a homotopy
equivalence. -/
theorem IsHtpyEquivMap.of_smul {c : k} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsChainMap M N 0 0 f) (h : IsHtpyEquivMap M N (c • f)) : IsHtpyEquivMap M N f := by
  obtain ⟨e, he⟩ := h
  have hef : ∀ m, e.f m = c • f m := fun m => by rw [he]; rfl
  exact ⟨{ f := f
           g := c • e.g
           h := e.h
           h' := e.h'
           hf := hf.toIsBimodHom
           hg := e.hg.smul c
           hh := e.hh
           hh' := e.hh'
           f_d := hf.comm
           g_d := fun m => by
             simp only [LinearMap.smul_apply, e.g_d, map_smul]
           gf := fun m => by
             rw [LinearMap.smul_apply, ← map_smul, ← hef]
             exact e.gf m
           fg := fun m => by
             rw [LinearMap.smul_apply, map_smul, ← hef]
             exact e.fg m }, rfl⟩

/-- If `g ⊗ 1` and `f ⊗ 1` are homotopy equivalences, then so is `(g ∘ f) ⊗ 1`. -/
theorem IsHtpyEquivMap.tensorMap_comp_id {P W : BimoduleComplex k n}
    {g : N.carrier →ₗ[k] P.carrier} {f : M.carrier →ₗ[k] N.carrier}
    (hg : ∀ i m, g (N.xr i m) = P.xr i (g m)) (hf : ∀ i m, f (M.xr i m) = N.xr i (f m))
    (hgf : ∀ i m, (g ∘ₗ f) (M.xr i m) = P.xr i ((g ∘ₗ f) m))
    (h1 : IsHtpyEquivMap (N.tensor W) (P.tensor W) (tensorMap g LinearMap.id hg (fun _ _ => rfl)))
    (h2 : IsHtpyEquivMap (M.tensor W) (N.tensor W)
      (tensorMap f LinearMap.id hf (fun _ _ => rfl))) :
    IsHtpyEquivMap (M.tensor W) (P.tensor W)
      (tensorMap (g ∘ₗ f) LinearMap.id hgf (fun _ _ => rfl)) := by
  rw [BimoduleComplex.tensorMap_comp_id g f hg hf]
  exact h1.comp h2

/-- If `f' - f` is null-homotopic and `f ⊗ 1` is a homotopy equivalence, then so is
`f' ⊗ 1`. -/
theorem IsHtpyEquivMap.tensorRight_of_isNullHtpy_sub {W : BimoduleComplex k n}
    {f f' : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N 0 0 f)
    (hf' : IsChainMap M N 0 0 f')
    (h : IsHtpyEquivMap (M.tensor W) (N.tensor W)
      (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl)))
    (hn : IsNullHtpy M N 0 0 (f' - f)) :
    IsHtpyEquivMap (M.tensor W) (N.tensor W)
      (tensorMap f' LinearMap.id hf'.xr (fun _ _ => rfl)) := by
  refine h.of_isNullHtpy_sub ?_
  have h1 := hn.tensorRight W
  rwa [tensorMap_sub_left _ _ _ hf'.xr hf.xr] at h1

/-- If `f ⊗ 1` is a homotopy equivalence `M ⊗ W → N ⊗ W` for a chain map `f`, then
`(1 ⊗ f) ⊗ 1` is a homotopy equivalence `(U ⊗ M) ⊗ W → (U ⊗ N) ⊗ W`. -/
theorem IsHtpyEquivMap.tensorLeft_tensorRight (U W : BimoduleComplex k n)
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N 0 0 f)
    (h : IsHtpyEquivMap (M.tensor W) (N.tensor W)
      (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl))) :
    IsHtpyEquivMap ((U.tensor M).tensor W) ((U.tensor N).tensor W)
      (tensorMap (tensorMap LinearMap.id f (fun _ _ => rfl) hf.xl) LinearMap.id
        (hf.tensorLeft U).xr (fun _ _ => rfl)) := by
  refine IsHtpyEquivMap.of_comp_left ((hf.tensorLeft U).tensorRight W)
    ⟨HtpyData.assoc U N W, rfl⟩ ?_
  have hnat := assocEquiv_comp_tensorMap (M := U) (M' := U) (N := M) (N' := N) (P := W)
    (P' := W) LinearMap.id f LinearMap.id (fun _ _ => rfl) hf.xl hf.xr (fun _ _ => rfl)
    (hf.tensorLeft U).xr (hf.tensorRight W).xl
  change IsHtpyEquivMap _ _ ((assocEquiv U N W).toLinearMap ∘ₗ _)
  rw [hnat]
  exact (IsHtpyEquivMap.tensorLeft U h).comp ⟨HtpyData.assoc U M W, rfl⟩

/-- If `(c f ⊗ 1) ⊗ 1` is a homotopy equivalence `(M ⊗ U) ⊗ W → (N ⊗ U) ⊗ W` for a scalar `c`
and a chain map `f`, then `f ⊗ 1` is a homotopy equivalence `M ⊗ (U ⊗ W) → N ⊗ (U ⊗ W)`. -/
theorem IsHtpyEquivMap.of_smul_tensorRight_tensorRight {U W : BimoduleComplex k n} {c : k}
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N 0 0 f)
    (h : IsHtpyEquivMap ((M.tensor U).tensor W) ((N.tensor U).tensor W)
      (tensorMap (tensorMap (c • f) LinearMap.id (hf.smul c).xr (fun _ _ => rfl)) LinearMap.id
        ((hf.smul c).tensorRight U).xr (fun _ _ => rfl))) :
    IsHtpyEquivMap (M.tensor (U.tensor W)) (N.tensor (U.tensor W))
      (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl)) := by
  have h1 : tensorMap (tensorMap (c • f) LinearMap.id (hf.smul c).xr (fun _ _ => rfl))
      (LinearMap.id : W.carrier →ₗ[k] W.carrier) ((hf.smul c).tensorRight U).xr
        (fun _ _ => rfl) =
      c • tensorMap (tensorMap f (LinearMap.id : U.carrier →ₗ[k] U.carrier) hf.xr
        (fun _ _ => rfl)) LinearMap.id (hf.tensorRight U).xr (fun _ _ => rfl) :=
    tensor_ext_left M U W fun m u w => by
      simp only [tensorMap_tmul, LinearMap.smul_apply, smul_tmul]
  rw [h1] at h
  have h2 := IsHtpyEquivMap.of_smul ((hf.tensorRight U).tensorRight W) h
  refine IsHtpyEquivMap.of_comp_right (hf.tensorRight (U.tensor W))
    ⟨HtpyData.assoc M U W, rfl⟩ ?_
  have hnat := assocEquiv_comp_tensorMap_id (N := U) (P := W) f hf.xr (hf.tensorRight U).xr
  change IsHtpyEquivMap _ _ (_ ∘ₗ (assocEquiv M U W).toLinearMap)
  rw [← hnat]
  exact IsHtpyEquivMap.comp ⟨HtpyData.assoc N U W, rfl⟩ h2

end Scalar

end BimoduleComplex

open BimoduleComplex

section Positive

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The inclusion of the term `R(1)` into the complex `B_i → R(1)` of a positive crossing is a
chain map. -/
theorem isChainMap_posInr :
    IsChainMap ((regular k n).shift (-1) 1) (positiveEH k n i) 0 0 (posInr k n i) :=
  isChainMap_coneInr _ _ _ _ _

/-- For a complex `X`, the tensor product `B_i ⊗ X` is contractible exactly when the inclusion
of the term `R(1)` of the complex of a positive crossing, tensored with `X`, is a homotopy
equivalence `R(1) ⊗ X → F_i ⊗ X`. -/
theorem contractible_soergel_tensor_iff (X : BimoduleComplex k n) :
    Contractible ((soergel k n i).tensor X) ↔
      IsHtpyEquivMap (((regular k n).shift (-1) 1).tensor X) ((positiveEH k n i).tensor X)
        (tensorMap (posInr k n i) LinearMap.id (isChainMap_posInr k n i).xr (fun _ _ => rfl)) :=
  contractible_tensor_iff_isHtpyEquivMap_coneInr _ _ _ _ _ X

/-- A polynomial of internal degree zero is constant. -/
theorem eq_C_of_mem_polyPiece_zero {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  ext d
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · rw [← h]
  · by_contra hne
    have h0 := (mem_polyPiece_iff k n).1 hf d hne
    have h1 : d.degree = 0 := by omega
    exact h ((Finsupp.degree_eq_zero_iff d).1 h1).symm

/-- Every degree-preserving bimodule map from `R(1)`, placed in homological degree one, to the
complex `B_i → R(1)` of a positive crossing is a scalar multiple of the inclusion of the term
`R(1)`. -/
theorem exists_eq_smul_posInr
    {g : ((regular k n).shift (-1) 1).carrier →ₗ[k] (positiveEH k n i).carrier}
    (hg : IsBimodHom ((regular k n).shift (-1) 1) (positiveEH k n i) 0 0 g) :
    ∃ c : k, g = c • posInr k n i := by
  obtain ⟨g', rfl⟩ : ∃ g' : MvPolynomial (Fin n) k →ₗ[k] (positiveEH k n i).carrier, g' = g :=
    ⟨g, rfl⟩
  have hxl : ∀ (j : Fin n) (p : MvPolynomial (Fin n) k),
      g' (MvPolynomial.X j * p) = (positiveEH k n i).xl j (g' p) := fun j p => hg.xl j p
  have h1 : (unshift (regular k n) (-1) 1).symm (ofPoly 1) ∈
      ((regular k n).shift (-1) 1).piece (-1) 1 := by
    rw [mem_shift_piece_iff, LinearEquiv.apply_symm_apply]
    exact ofPoly_one_mem_piece
  have h2 : g' 1 ∈ (positiveEH k n i).piece (-1) 1 := hg.mem _ _ _ h1
  rw [mem_positiveEH_piece_iff] at h2
  have h3 : posFst k n i (g' 1) = 0 := by simpa using h2.1
  have h4 : posSnd k n i (g' 1) ∈ polyPiece k n 0 := by simpa using h2.2
  obtain ⟨c, hc⟩ : ∃ c : k, c = (posSnd k n i (g' 1)).coeff 0 := ⟨_, rfl⟩
  have h5 : g' 1 = c • posInr k n i 1 := by
    refine pos_ext k n i ?_ ?_
    · rw [h3, map_smul, posFst_posInr, smul_zero]
    · rw [map_smul, posSnd_posInr, MvPolynomial.smul_eq_C_mul, mul_one, hc]
      exact eq_C_of_mem_polyPiece_zero k n h4
  have key : ∀ p : MvPolynomial (Fin n) k, g' p = c • posInr k n i p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have e1 : (MvPolynomial.C a : MvPolynomial (Fin n) k) = a • 1 := by
        rw [MvPolynomial.smul_eq_C_mul, mul_one]
      rw [e1, map_smul, map_smul, h5, smul_comm]
    | add p q hp hq => rw [map_add, map_add, hp, hq, smul_add]
    | mul_X p j hp =>
      have e2 : (positiveEH k n i).xl j (posInr k n i p) =
          posInr k n i (MvPolynomial.X j * p) := by
        refine pos_ext k n i ?_ ?_
        · rw [posFst_xl, posFst_posInr, posFst_posInr, mul_zero]
        · rw [posSnd_xl, posSnd_posInr, posSnd_posInr]
      rw [mul_comm, hxl, hp, map_smul, e2]
  exact ⟨c, LinearMap.ext key⟩

end Positive

section Conjugation

variable {k : Type} [CommRing k] {n : ℕ}

/-- Conjugating a Bott–Samelson bimodule through a Rouquier complex: if the braids `σ_i β` and
`β σ_j` are equal and `B_j ⊗ W` is contractible, then `B_i ⊗ F(β) ⊗ W` is contractible. -/
theorem contractible_soergel_tensor_rouquierEH_tensor {i j : Fin (n - 1)}
    {w : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk ((i, true) :: w)) =
      Braid.BraidGroup.mk n (FreeGroup.mk (w ++ [(j, true)])))
    (W : BimoduleComplex k n) (hW : Contractible ((soergel k n j).tensor W)) :
    Contractible ((soergel k n i).tensor ((rouquierEH k n w).tensor W)) := by
  have hinv := isInvertible_rouquierEH k n w
  have he : HtpyEquiv ((positiveEH k n i).tensor (rouquierEH k n w))
      ((rouquierEH k n w).tensor (positiveEH k n j)) :=
    (rouquierEH_htpyEquiv_of_mk_eq k n _ _ h).trans
      ((htpyEquiv_rouquierEH_append w [(j, true)]).trans
        ((HtpyEquiv.refl _).tensor (HtpyEquiv.rightUnit _)))
  have ht : HtpyEquiv (((regular k n).shift (-1) 1).tensor (rouquierEH k n w))
      ((rouquierEH k n w).tensor ((regular k n).shift (-1) 1)) :=
    (HtpyEquiv.shiftRegularTensor (rouquierEH k n w) (-1) 1).trans
      ((HtpyEquiv.tensorShift (rouquierEH k n w) (regular k n) (-1) 1).trans
        ((HtpyEquiv.rightUnit (rouquierEH k n w)).shift (-1) 1)).symm
  obtain ⟨U, hU⟩ : ∃ U : BimoduleComplex k n, U = rouquierEH k n w := ⟨_, rfl⟩
  rw [← hU] at hinv he ht ⊢
  obtain ⟨e⟩ := he
  obtain ⟨t⟩ := ht
  have hιi := isChainMap_posInr k n i
  have hιj := isChainMap_posInr k n j
  obtain ⟨β, hβ, hβW⟩ : ∃ (β : (U.tensor ((regular k n).shift (-1) 1)).carrier →ₗ[k]
      (U.tensor (positiveEH k n j)).carrier)
      (hβ : IsChainMap (U.tensor ((regular k n).shift (-1) 1)) (U.tensor (positiveEH k n j)) 0 0
        β),
      IsHtpyEquivMap ((U.tensor ((regular k n).shift (-1) 1)).tensor W)
        ((U.tensor (positiveEH k n j)).tensor W)
        (tensorMap β LinearMap.id hβ.xr (fun _ _ => rfl)) :=
    ⟨_, hιj.tensorLeft U, IsHtpyEquivMap.tensorLeft_tensorRight U W hιj
      ((contractible_soergel_tensor_iff k n j W).1 hW)⟩
  have hβt := hβ.comp t.isChainMap_f
  have hΨ : IsChainMap (((regular k n).shift (-1) 1).tensor U) ((positiveEH k n i).tensor U) 0 0
      (e.g ∘ₗ β ∘ₗ t.f) :=
    (e.isChainMap_g.comp hβt).congr_deg (by norm_num) (by norm_num)
  have hΨW : IsHtpyEquivMap ((((regular k n).shift (-1) 1).tensor U).tensor W)
      (((positiveEH k n i).tensor U).tensor W)
      (tensorMap (e.g ∘ₗ β ∘ₗ t.f) LinearMap.id hΨ.xr (fun _ _ => rfl)) :=
    IsHtpyEquivMap.tensorMap_comp_id e.hg.xr hβt.xr hΨ.xr
      (IsHtpyEquivMap.tensorRight ⟨e.symm, rfl⟩ W)
      (IsHtpyEquivMap.tensorMap_comp_id hβ.xr t.hf.xr hβt.xr hβW
        (IsHtpyEquivMap.tensorRight ⟨t, rfl⟩ W))
  obtain ⟨g', hg', hnull⟩ := hinv.exists_tensorRight_htpy hΨ
  obtain ⟨c, rfl⟩ := exists_eq_smul_posInr k n i hg'.toIsBimodHom
  rw [contractible_soergel_tensor_iff]
  exact IsHtpyEquivMap.of_smul_tensorRight_tensorRight hιi
    (IsHtpyEquivMap.tensorRight_of_isNullHtpy_sub hΨ ((hιi.smul c).tensorRight U) hΨW hnull)

end Conjugation

end Soergel
