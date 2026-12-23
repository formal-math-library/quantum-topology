import Canon.Lemmas.Soergel.BlockBimodule.Retract
import Canon.Lemmas.Soergel.Symmetrizer.Invertible

/-!
# Maps between block bimodules tensored with an invertible complex

Tensoring with an invertible complex on either side is full up to homotopy
(`Soergel.BimoduleComplex.IsInvertible.exists_tensorLeft_htpy` is the side that
`Symmetrizer.Invertible` leaves out), so the endomorphisms of degree zero of
`R ⊗_{R^P} R ⊗ U` and `U ⊗ R ⊗_{R^P} R` are scalars up to homotopy, those of negative degree
vanish, and a retraction to a shifted Bott–Samelson bimodule bounds the shift.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {U A B : BimoduleComplex k n}

/-- The tensor product of maps is additive in the second map: the case of a difference. -/
theorem tensorMap_sub_right (f₁ f₂ : A.carrier →ₗ[k] B.carrier)
    (h₁ : ∀ i m, f₁ (A.xl i m) = B.xl i (f₁ m)) (h₂ : ∀ i m, f₂ (A.xl i m) = B.xl i (f₂ m))
    (h : ∀ i m, (f₁ - f₂) (A.xl i m) = B.xl i ((f₁ - f₂) m)) :
    tensorMap (LinearMap.id : U.carrier →ₗ[k] U.carrier) (f₁ - f₂) (fun _ _ => rfl) h =
      tensorMap LinearMap.id f₁ (fun _ _ => rfl) h₁ -
        tensorMap LinearMap.id f₂ (fun _ _ => rfl) h₂ :=
  tensor_ext U A fun m m' => by
    simp only [tensorMap_tmul, LinearMap.sub_apply, tmul_sub]

/-- Tensoring on the left with an invertible complex is full up to homotopy on maps of
homological degree zero. -/
theorem IsInvertible.exists_tensorLeft_htpy (hU : IsInvertible U) {a : ℤ}
    {F : (U.tensor A).carrier →ₗ[k] (U.tensor B).carrier}
    (hF : IsChainMap (U.tensor A) (U.tensor B) a 0 F) :
    ∃ (g : A.carrier →ₗ[k] B.carrier) (hg : IsChainMap A B a 0 g),
      IsNullHtpy (U.tensor A) (U.tensor B) a 0
        (tensorMap LinearMap.id g (fun _ _ => rfl) hg.xl - F) := by
  obtain ⟨U', ⟨e₁⟩, ⟨e₂⟩⟩ := hU
  have hF1 := hF.tensorLeft U'
  have hc : IsChainMap (U'.tensor (U.tensor A)) B a 0
      ((HtpyData.cancelLeft e₁ B).f ∘ₗ tensorMap LinearMap.id F (fun _ _ => rfl) hF.xl) :=
    ((HtpyData.cancelLeft e₁ B).isChainMap_f.comp hF1).congr_deg (add_zero a) (add_zero 0)
  have hg : IsChainMap A B a 0
      (((HtpyData.cancelLeft e₁ B).f ∘ₗ tensorMap LinearMap.id F (fun _ _ => rfl) hF.xl) ∘ₗ
        (HtpyData.cancelLeft e₁ A).g) :=
    (hc.comp (HtpyData.cancelLeft e₁ A).isChainMap_g).congr_deg (zero_add a) (zero_add 0)
  refine ⟨_, hg, ?_⟩
  have hg1 := hg.tensorLeft U
  refine IsNullHtpy.of_tensorLeft e₂ (hg1.sub hF) ?_
  rw [tensorMap_sub_right _ _ hg1.xl hF.xl]
  refine IsNullHtpy.of_htpyData_comp (HtpyData.cancelLeft e₁ B)
    ((hg1.tensorLeft U').sub hF1) ?_
  rw [LinearMap.comp_sub, ← HtpyData.cancelLeft_natural e₁ hg.toIsBimodHom hg1.xl]
  have h3 := (IsNullHtpy.comp_left hc (HtpyData.cancelLeft e₁ A).isNullHtpy_gf).congr_deg
    (zero_add a) (zero_add 0)
  have e : ((HtpyData.cancelLeft e₁ B).f ∘ₗ tensorMap LinearMap.id F (fun _ _ => rfl) hF.xl) ∘ₗ
      ((HtpyData.cancelLeft e₁ A).g ∘ₗ (HtpyData.cancelLeft e₁ A).f - LinearMap.id) =
      (((HtpyData.cancelLeft e₁ B).f ∘ₗ tensorMap LinearMap.id F (fun _ _ => rfl) hF.xl) ∘ₗ
        (HtpyData.cancelLeft e₁ A).g) ∘ₗ (HtpyData.cancelLeft e₁ A).f -
      (HtpyData.cancelLeft e₁ B).f ∘ₗ tensorMap LinearMap.id F (fun _ _ => rfl) hF.xl := by
    ext t; simp
  rwa [e] at h3

end BimoduleComplex

open BimoduleComplex

variable {k : Type} [Field k] {n : ℕ} {ι : Type*} {c : Fin n → ι} {U : BimoduleComplex k n}

/-- A bimodule map from a block bimodule to a Bott–Samelson bimodule of degree below minus the
length vanishes. -/
theorem eq_zero_of_isBimodHom_bsBimodule {s : List (Fin (n - 1))} {d : ℤ}
    (hd : d < -(s.length : ℤ)) {g : (blockBimodule k c).carrier →ₗ[k] (bsBimodule k n s).carrier}
    (hg : IsBimodHom (blockBimodule k c) (bsBimodule k n s) d 0 g) : g = 0 := by
  refine eq_zero_of_isBimodHom (isGradedSubalgebra_blockInvariants k c) hg ?_
  have h := hg.mem 0 0 (subalgebraOne (isGradedSubalgebra_blockInvariants k c))
    (subalgebraOne_mem_piece _)
  exact eq_zero_of_mem_bsBimodule_piece s (a := 0 + d) (by omega) h

/-- The endomorphisms of degree zero of a block bimodule are scalars. -/
theorem exists_eq_smul_id_blockBimodule
    {g : (blockBimodule k c).carrier →ₗ[k] (blockBimodule k c).carrier}
    (hg : IsBimodHom (blockBimodule k c) (blockBimodule k c) 0 0 g) :
    ∃ r : k, g = r • (LinearMap.id :
      (blockBimodule k c).carrier →ₗ[k] (blockBimodule k c).carrier) :=
  exists_eq_smul_id_of_isBimodHom (isGradedSubalgebra_blockInvariants k c) hg

/-- The endomorphisms of degree `d` of `B_P ⊗ U` for invertible `U` vanish up to homotopy for
negative `d` and are scalars for `d = 0`. -/
theorem isNullHtpy_blockBimodule_tensor (hU : IsInvertible U) {d : ℤ}
    {f : ((blockBimodule k c).tensor U).carrier →ₗ[k] ((blockBimodule k c).tensor U).carrier}
    (hf : IsChainMap ((blockBimodule k c).tensor U) ((blockBimodule k c).tensor U) d 0 f) :
    (d < 0 → IsNullHtpy ((blockBimodule k c).tensor U) ((blockBimodule k c).tensor U) d 0 f) ∧
    (d = 0 → ∃ r : k, IsNullHtpy ((blockBimodule k c).tensor U) ((blockBimodule k c).tensor U)
      d 0 (f - r • LinearMap.id)) := by
  obtain ⟨g, hg, hn⟩ := hU.exists_tensorRight_htpy hf
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have h0 : g = 0 :=
      eq_zero_of_isBimodHom_of_neg (isGradedSubalgebra_blockInvariants k c) hd hg.toIsBimodHom
    subst h0
    have e : tensorMap 0 LinearMap.id hg.xr (fun _ _ => rfl) = (0 :
        ((blockBimodule k c).tensor U).carrier →ₗ[k] ((blockBimodule k c).tensor U).carrier) :=
      tensor_ext _ U fun m u => by simp only [tensorMap_tmul, LinearMap.zero_apply, zero_tmul]
    rw [e, zero_sub] at hn
    simpa using hn.neg
  · obtain ⟨r, rfl⟩ := exists_eq_smul_id_blockBimodule (hg.toIsBimodHom.congr_deg hd rfl)
    refine ⟨r, ?_⟩
    have e : tensorMap (M := blockBimodule k c) (M' := blockBimodule k c) (N := U) (N' := U)
        (r • LinearMap.id) LinearMap.id hg.xr (fun _ _ => rfl) = r • LinearMap.id :=
      tensor_ext _ U fun m u => by
        refine (tensorMap_tmul (M := blockBimodule k c) (M' := blockBimodule k c) _ _ _ _ m u).trans
          ?_
        exact BimoduleComplex.smul_tmul _ _ r m u
    rw [e] at hn
    simpa using hn.neg

/-- The endomorphisms of degree zero of `U ⊗ B_P` for invertible `U` are scalars up to
homotopy. -/
theorem exists_isNullHtpy_tensor_blockBimodule (hU : IsInvertible U)
    {f : (U.tensor (blockBimodule k c)).carrier →ₗ[k] (U.tensor (blockBimodule k c)).carrier}
    (hf : IsChainMap (U.tensor (blockBimodule k c)) (U.tensor (blockBimodule k c)) 0 0 f) :
    ∃ r : k, IsNullHtpy (U.tensor (blockBimodule k c)) (U.tensor (blockBimodule k c)) 0 0
      (f - r • LinearMap.id) := by
  obtain ⟨g, hg, hn⟩ := hU.exists_tensorLeft_htpy hf
  obtain ⟨r, rfl⟩ := exists_eq_smul_id_blockBimodule hg.toIsBimodHom
  refine ⟨r, ?_⟩
  have e : tensorMap (M := U) (M' := U) (N := blockBimodule k c) (N' := blockBimodule k c)
      LinearMap.id (r • LinearMap.id) (fun _ _ => rfl) hg.xl = r • LinearMap.id :=
    tensor_ext U _ fun u m => by
      refine (tensorMap_tmul (N := blockBimodule k c) (N' := blockBimodule k c) _ _ _ _ u m).trans
        ?_
      exact BimoduleComplex.tmul_smul _ _ r u m
  rw [e] at hn
  simpa using hn.neg

/-- A chain map from `B_P ⊗ U` to a Bott–Samelson bimodule tensored with invertible `U`, of degree
below minus the length, is null-homotopic. -/
theorem isNullHtpy_blockBimodule_tensor_bsBimodule (hU : IsInvertible U)
    {s : List (Fin (n - 1))} {d : ℤ} (hd : d < -(s.length : ℤ))
    {f : ((blockBimodule k c).tensor U).carrier →ₗ[k] ((bsBimodule k n s).tensor U).carrier}
    (hf : IsChainMap ((blockBimodule k c).tensor U) ((bsBimodule k n s).tensor U) d 0 f) :
    IsNullHtpy ((blockBimodule k c).tensor U) ((bsBimodule k n s).tensor U) d 0 f := by
  obtain ⟨g, hg, hn⟩ := hU.exists_tensorRight_htpy hf
  have h0 : g = 0 := eq_zero_of_isBimodHom_bsBimodule hd hg.toIsBimodHom
  subst h0
  have e : tensorMap 0 LinearMap.id hg.xr (fun _ _ => rfl) = (0 :
      ((blockBimodule k c).tensor U).carrier →ₗ[k] ((bsBimodule k n s).tensor U).carrier) :=
    tensor_ext _ U fun m u => by simp only [tensorMap_tmul, LinearMap.zero_apply, zero_tmul]
  rw [e, zero_sub] at hn
  simpa using hn.neg

/-- A chain map from `U ⊗ B_P` to invertible `U` tensored with a Bott–Samelson bimodule, of
degree below minus the length, is null-homotopic. -/
theorem isNullHtpy_tensor_blockBimodule_bsBimodule (hU : IsInvertible U)
    {s : List (Fin (n - 1))} {d : ℤ} (hd : d < -(s.length : ℤ))
    {f : (U.tensor (blockBimodule k c)).carrier →ₗ[k] (U.tensor (bsBimodule k n s)).carrier}
    (hf : IsChainMap (U.tensor (blockBimodule k c)) (U.tensor (bsBimodule k n s)) d 0 f) :
    IsNullHtpy (U.tensor (blockBimodule k c)) (U.tensor (bsBimodule k n s)) d 0 f := by
  obtain ⟨g, hg, hn⟩ := hU.exists_tensorLeft_htpy hf
  have h0 : g = 0 := eq_zero_of_isBimodHom_bsBimodule hd hg.toIsBimodHom
  subst h0
  have e : tensorMap LinearMap.id 0 (fun _ _ => rfl) hg.xl = (0 :
      (U.tensor (blockBimodule k c)).carrier →ₗ[k] (U.tensor (bsBimodule k n s)).carrier) :=
    tensor_ext U _ fun u m => by simp only [tensorMap_tmul, LinearMap.zero_apply, tmul_zero]
  rw [e, zero_sub] at hn
  simpa using hn.neg

end Soergel
