import Canon.Lemmas.Soergel.Singular.Hochschild.Strands
import Canon.Lemmas.Soergel.Singular.Modelled

/-!
# The complex of a coloured braid

Words of one braid have homotopy equivalent complexes of singular Soergel bimodules. After extension
to the polynomials in all strands, this is known from the cable. These polynomials are a sum of
shifted copies of the ring of the colours, and only one of them is not shifted. So the equivalence
descends, because there are no maps of negative degree.

## Main results

* `Soergel.Singular.htpyEquiv_braidComplex_of_mk_eq`.
-/

noncomputable section

namespace Soergel

namespace GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ : Type} {wl : ι → ℤ} {wm : κ → ℤ}
  {M M' N N' : GradedBimoduleComplex k wl wm}

theorem IsBimodHom.sub {a b : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f)
    (hg : IsBimodHom M N a b g) : IsBimodHom M N a b (f - g) where
  xl i m := by simp [hf.xl, hg.xl]
  xr i m := by simp [hf.xr, hg.xr]
  mem p q m hm := sub_mem (hf.mem p q m hm) (hg.mem p q m hm)

theorem IsBimodHom.sum {J : Type*} [Fintype J] {a b : ℤ} {f : J → M.carrier →ₗ[k] N.carrier}
    (hf : ∀ j, IsBimodHom M N a b (f j)) : IsBimodHom M N a b (∑ j, f j) where
  xl i m := by simp [(hf _).xl]
  xr i m := by simp [(hf _).xr]
  mem p q m hm := by
    rw [LinearMap.sum_apply]
    exact sum_mem fun j _ ↦ (hf j).mem p q m hm

/-- The chain maps of negative degree vanish up to homotopy. -/
def NegativeMapsVanish (M N : GradedBimoduleComplex k wl wm) : Prop :=
  ∀ a < 0, ∀ f : M.carrier →ₗ[k] N.carrier, IsBimodHom M N a 0 f → (∀ m, f (M.d m) = N.d (f m)) →
    ∃ h : M.carrier →ₗ[k] N.carrier, IsBimodHom M N a (-1) h ∧ ∀ m, f m = N.d (h m) + h (M.d m)

theorem NegativeMapsVanish.congr (h : NegativeMapsVanish M N) (hM : HtpyEquiv M M')
    (hN : HtpyEquiv N N') : NegativeMapsVanish M' N' := by
  obtain ⟨e⟩ := hM
  obtain ⟨e'⟩ := hN
  intro a ha f hf hd
  obtain ⟨h, hh, hh'⟩ := h a ha (e'.g ∘ₗ f ∘ₗ e.f)
    ((e'.hg.comp (hf.comp e.hf)).congr_deg (by simp) (by simp)) fun m ↦ by simp [e.f_d, hd, e'.g_d]
  refine ⟨e'.f ∘ₗ h ∘ₗ e.g - f ∘ₗ e.h' - e'.h' ∘ₗ f ∘ₗ e.f ∘ₗ e.g, ?_, fun m ↦ ?_⟩
  · exact (((e'.hf.comp (hh.comp e.hg)).congr_deg (by simp) (by simp)).sub
      ((hf.comp e.hh').congr_deg (by simp) (by simp))).sub
        ((e'.hh'.comp (hf.comp (e.hf.comp e.hg))).congr_deg (by simp) (by simp))
  · let y := f (e.f (e.g m))
    have h₁ := congrArg e'.f (hh' (e.g m))
    have h₂ := congrArg f (e.fg m)
    rw [map_sub, map_add, hd] at h₂
    rw [map_add, e'.f_d] at h₁
    have h₃ : f m = e'.f (e'.g y) - (e'.f (e'.g y) - y) - (y - f m) := by abel
    rw [h₃, e'.fg y, h₂]
    refine (congrArg (· - _ - _) h₁).trans ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, e.g_d, e.f_d, hd, y]
    abel

theorem tensor_restrictRight_xr {κ' ρ : Type} {wr : κ' → ℤ} {wr' : ρ → ℤ}
    (X : GradedBimoduleComplex k wm wr) (p : ρ → MvPolynomial κ' k)
    (hp : IsHomogeneousFamily wr wr' p) (i : ρ) (t : (M.tensor X).carrier) :
    (M.tensor (X.restrictRight p hp)).xr i t = (M.tensor X).rightAct (p i) t := by
  induction t using tensor_induction with
  | tmul m x => exact (rightAct_tmul M X (p i) m x).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

end GradedBimoduleComplex

namespace Singular

open GradedBimoduleComplex Braid

variable {k : Type} [CommRing k] [IsDomain k] {n N : ℕ} {ν : Fin n → ℕ} {hN : ∑ a, ν a = N}
  {ι : Type} {wl : ι → ℤ} {A B : GradedBimoduleComplex k wl (colourWeight ν)}

omit [IsDomain k] in
theorem isBimodHom_tensor_blockBothSides {a b : ℤ}
    {f : (A.tensor (blockRegular k ν hN)).carrier →ₗ[k] (B.tensor (blockRegular k ν hN)).carrier}
    (hf : IsBimodHom (A.tensor (blockRegular k ν hN)) (B.tensor (blockRegular k ν hN)) a b f) :
    IsBimodHom (A.tensor (blockBothSides k ν hN)) (B.tensor (blockBothSides k ν hN)) a b f where
  xl := hf.xl
  xr i t := by
    have h₁ := tensor_restrictRight_xr (M := A) (blockRegular k ν hN) (cableVar k ν hN)
      (cableVar_family k ν hN) i t
    have h₂ := tensor_restrictRight_xr (M := B) (blockRegular k ν hN) (cableVar k ν hN)
      (cableVar_family k ν hN) i (f t)
    have h₃ := hf.rightAct (cableVar k ν hN i) t
    exact (congrArg f h₁).trans (h₃.trans h₂.symm)
  mem := hf.mem

variable (ν hN) in
/-- The exponents of the copy that is not shifted. -/
def unitExponent : blockExponents (cableBlock ν hN) :=
  ⟨0, mem_blockExponents.2 fun _ ↦ Nat.zero_le _⟩

/-- Maps of negative degree vanish if they do after extension to all strands. -/
theorem negativeMapsVanish_of_tensor (h : NegativeMapsVanish (A.tensor (blockRegular k ν hN))
    (B.tensor (blockRegular k ν hN))) : NegativeMapsVanish A B := by
  classical
  intro a ha f hf hd
  obtain ⟨K, hK, hK'⟩ := h a ha (tensorMap f .id hf.xr (IsBimodHom.id _).xl)
    ((hf.tensorMap (.id _)).congr_deg (add_zero _) (add_zero _)) (tensorMap_id_d hf hd)
  let e₀ := unitExponent ν hN
  let K₀ : (A.tensor (blockBothSides k ν hN)).carrier →ₗ[k]
    (B.tensor (blockBothSides k ν hN)).carrier := K
  refine ⟨copyProj ν hN B e₀ ∘ₗ K₀ ∘ₗ copyInj ν hN A e₀,
    ((isBimodHom_copyProj ν hN B e₀).comp ((isBimodHom_tensor_blockBothSides hK).comp
      (isBimodHom_copyInj ν hN A e₀))).congr_deg (by ring) (by ring), fun m ↦ ?_⟩
  have h₁ : copyInj ν hN B e₀ (f m) =
      (B.tensor (blockBothSides k ν hN)).d (K₀ (copyInj ν hN A e₀ m)) +
        K₀ ((A.tensor (blockBothSides k ν hN)).d (copyInj ν hN A e₀ m)) :=
    hK' (copyInj ν hN A e₀ m)
  have h₂ := congrArg (copyProj ν hN B e₀) h₁
  rw [copyProj_copyInj, if_pos rfl, map_add, copyProj_d, ← copyInj_d] at h₂
  exact h₂

/-- Maps after extension to all strands that are inverse up to homotopy are so on the copies that
are not shifted. -/
theorem exists_htpy_core (hAB : NegativeMapsVanish A B)
    {F : (A.tensor (blockBothSides k ν hN)).carrier →ₗ[k]
      (B.tensor (blockBothSides k ν hN)).carrier}
    (hF : IsBimodHom (A.tensor (blockBothSides k ν hN)) (B.tensor (blockBothSides k ν hN)) 0 0 F)
    (hFd : ∀ t, F ((A.tensor (blockBothSides k ν hN)).d t) =
      (B.tensor (blockBothSides k ν hN)).d (F t))
    {G : (B.tensor (blockBothSides k ν hN)).carrier →ₗ[k]
      (A.tensor (blockBothSides k ν hN)).carrier}
    (hG : IsBimodHom (B.tensor (blockBothSides k ν hN)) (A.tensor (blockBothSides k ν hN)) 0 0 G)
    (hGd : ∀ t, G ((B.tensor (blockBothSides k ν hN)).d t) =
      (A.tensor (blockBothSides k ν hN)).d (G t))
    {h : (A.tensor (blockBothSides k ν hN)).carrier →ₗ[k]
      (A.tensor (blockBothSides k ν hN)).carrier}
    (hh : IsBimodHom (A.tensor (blockBothSides k ν hN)) (A.tensor (blockBothSides k ν hN)) 0 (-1) h)
    (hGF : ∀ t, G (F t) - t = (A.tensor (blockBothSides k ν hN)).d (h t) +
      h ((A.tensor (blockBothSides k ν hN)).d t)) :
    ∃ H : A.carrier →ₗ[k] A.carrier, IsBimodHom A A 0 (-1) H ∧
      ∀ m, copyProj ν hN A (unitExponent ν hN) (G (copyInj ν hN B (unitExponent ν hN)
        (copyProj ν hN B (unitExponent ν hN) (F (copyInj ν hN A (unitExponent ν hN) m))))) - m =
          A.d (H m) + H (A.d m) := by
  classical
  let e₀ := unitExponent ν hN
  let φ (e) : A.carrier →ₗ[k] B.carrier := copyProj ν hN B e ∘ₗ F ∘ₗ copyInj ν hN A e₀
  let ψ (e) : B.carrier →ₗ[k] A.carrier := copyProj ν hN A e₀ ∘ₗ G ∘ₗ copyInj ν hN B e
  have hφ (e) : IsBimodHom A B (-(2 * ∑ b, (e.1 b : ℤ))) 0 (φ e) :=
    ((isBimodHom_copyProj ν hN B e).comp (hF.comp (isBimodHom_copyInj ν hN A e₀))).congr_deg
      (by simp [e₀, unitExponent]) (by simp)
  have hψ (e) : IsBimodHom B A (2 * ∑ b, (e.1 b : ℤ)) 0 (ψ e) :=
    ((isBimodHom_copyProj ν hN A e₀).comp (hG.comp (isBimodHom_copyInj ν hN B e))).congr_deg
      (by simp [e₀, unitExponent]) (by simp)
  have key (e) : ∃ K : A.carrier →ₗ[k] B.carrier, IsBimodHom A B (-(2 * ∑ b, (e.1 b : ℤ))) (-1) K ∧
      ∀ m, (if e = e₀ then 0 else φ e m) = B.d (K m) + K (A.d m) := by
    by_cases he : e = e₀
    · exact ⟨0, .zero _ _ _ _, fun m ↦ by simp [he]⟩
    · have hpos : 0 < ∑ b, (e.1 b : ℤ) := by
        refine (Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _).lt_of_ne fun h ↦
          he (Subtype.ext (funext fun x ↦ ?_))
        exact_mod_cast (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Int.natCast_nonneg (e.1 x)).1
          h.symm x (Finset.mem_univ x)
      obtain ⟨K, hK, hK'⟩ := hAB _ (by omega) (φ e) (hφ e) fun m ↦ by
        simp only [φ, LinearMap.comp_apply, copyInj_d, hFd, copyProj_d]
      exact ⟨K, hK, fun m ↦ by rw [if_neg he, hK']⟩
  choose K hK hK' using key
  refine ⟨copyProj ν hN A e₀ ∘ₗ h ∘ₗ copyInj ν hN A e₀ - ∑ e, ψ e ∘ₗ K e, ?_, fun m ↦ ?_⟩
  · exact (((isBimodHom_copyProj ν hN A e₀).comp (hh.comp
      (isBimodHom_copyInj ν hN A e₀))).congr_deg (by simp [e₀, unitExponent]) (by simp)).sub
        (.sum fun e ↦ ((hψ e).comp (hK e)).congr_deg (by ring) (by simp))
  · have hψd (e) (m) : ψ e (B.d m) = A.d (ψ e m) := by
      simp only [ψ, LinearMap.comp_apply, copyInj_d, hGd, copyProj_d]
    have h₁ : copyProj ν hN A e₀ (G (F (copyInj ν hN A e₀ m))) = ∑ e, ψ e (φ e m) := by
      conv_lhs => rw [← sum_copyInj_copyProj ν hN B (F (copyInj ν hN A e₀ m)), map_sum, map_sum]
      rfl
    have h₂ : ∑ e, ψ e (φ e m) = ψ e₀ (φ e₀ m) + ∑ e, ψ e (if e = e₀ then 0 else φ e m) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
        ← Finset.add_sum_erase _ (fun e ↦ ψ e (if e = e₀ then 0 else φ e m)) (Finset.mem_univ e₀),
        if_pos rfl, map_zero, zero_add]
      exact congrArg _ (Finset.sum_congr rfl fun e he ↦ by rw [if_neg (Finset.ne_of_mem_erase he)])
    have h₃ := congrArg (copyProj ν hN A e₀) (hGF (copyInj ν hN A e₀ m))
    rw [map_sub, h₁, h₂, copyProj_copyInj, if_pos rfl, map_add, copyProj_d, ← copyInj_d] at h₃
    simp only [hK', map_add, hψd] at h₃
    show ψ e₀ (φ e₀ m) - m = _
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sub, map_sum]
    rw [Finset.sum_add_distrib] at h₃
    linear_combination (norm := module) h₃

omit [IsDomain k] in
theorem isBimodHom_unitCopyInj (A : GradedBimoduleComplex k wl (colourWeight ν)) :
    IsBimodHom A (A.tensor (blockBothSides k ν hN)) 0 0 (copyInj ν hN A (unitExponent ν hN)) :=
  (isBimodHom_copyInj ν hN A _).congr_deg (by simp [unitExponent]) rfl

theorem isBimodHom_unitCopyProj (A : GradedBimoduleComplex k wl (colourWeight ν)) :
    IsBimodHom (A.tensor (blockBothSides k ν hN)) A 0 0 (copyProj ν hN A (unitExponent ν hN)) :=
  (isBimodHom_copyProj ν hN A _).congr_deg (by simp [unitExponent]) rfl

/-- Complexes without maps of negative degree between them are homotopy equivalent if they are so
after extension to all strands. -/
theorem htpyEquiv_of_tensor_blockRegular (hAB : NegativeMapsVanish A B)
    (hBA : NegativeMapsVanish B A)
    (h : HtpyEquiv (A.tensor (blockRegular k ν hN)) (B.tensor (blockRegular k ν hN))) :
    HtpyEquiv A B := by
  obtain ⟨e⟩ := h
  have hf := isBimodHom_tensor_blockBothSides e.hf
  have hg := isBimodHom_tensor_blockBothSides e.hg
  obtain ⟨H, hH, hH'⟩ := exists_htpy_core hAB hf e.f_d hg e.g_d
    (isBimodHom_tensor_blockBothSides e.hh) e.gf
  obtain ⟨H', hI, hI'⟩ := exists_htpy_core hBA hg e.g_d hf e.f_d
    (isBimodHom_tensor_blockBothSides e.hh') e.fg
  let F : (A.tensor (blockBothSides k ν hN)).carrier →ₗ[k]
    (B.tensor (blockBothSides k ν hN)).carrier := e.f
  let G : (B.tensor (blockBothSides k ν hN)).carrier →ₗ[k]
    (A.tensor (blockBothSides k ν hN)).carrier := e.g
  have hF (t) : F ((A.tensor (blockBothSides k ν hN)).d t) =
    (B.tensor (blockBothSides k ν hN)).d (F t) := e.f_d t
  have hG (t) : G ((B.tensor (blockBothSides k ν hN)).d t) =
    (A.tensor (blockBothSides k ν hN)).d (G t) := e.g_d t
  exact ⟨{
    f := copyProj ν hN B (unitExponent ν hN) ∘ₗ F ∘ₗ copyInj ν hN A (unitExponent ν hN)
    g := copyProj ν hN A (unitExponent ν hN) ∘ₗ G ∘ₗ copyInj ν hN B (unitExponent ν hN)
    h := H
    h' := H'
    hf := (isBimodHom_unitCopyProj B).comp (hf.comp (isBimodHom_unitCopyInj A))
    hg := (isBimodHom_unitCopyProj A).comp (hg.comp (isBimodHom_unitCopyInj B))
    hh := hH
    hh' := hI
    f_d := fun m ↦ by simp only [LinearMap.comp_apply, copyInj_d, hF, copyProj_d]
    g_d := fun m ↦ by simp only [LinearMap.comp_apply, copyInj_d, hG, copyProj_d]
    gf := hH'
    fg := hI' }⟩

/-- Complexes with the same extension to all strands are homotopy equivalent if it has no
endomorphisms of negative degree. -/
theorem htpyEquiv_of_htpyEquiv_tensor {ν' : Fin n → ℕ} (h : ν = ν') {hN' : ∑ a, ν' a = N}
    {V : GradedBimoduleComplex k wl (BimoduleComplex.twoWeight N)} (hV : NegativeMapsVanish V V)
    {B : GradedBimoduleComplex k wl (colourWeight ν')}
    (hA : HtpyEquiv V (A.tensor (blockRegular k ν hN)))
    (hB : HtpyEquiv V (B.tensor (blockRegular k ν' hN'))) : HtpyEquiv (h ▸ A) B := by
  subst h
  exact htpyEquiv_of_tensor_blockRegular (negativeMapsVanish_of_tensor (hV.congr hA hB))
    (negativeMapsVanish_of_tensor (hV.congr hB hA)) (hA.symm.trans hB)

variable {K : Type} [Field K]

/-- An invertible complex has no endomorphisms of negative degree up to homotopy, also over
the polynomials symmetric in blocks. -/
theorem negativeMapsVanish_restrictLeft {ι : Type*} {c : Fin N → ι} {ι' : Type} {wl' : ι' → ℤ}
    {U : BimoduleComplex K N} {p : ι' → MvPolynomial (Fin N) K}
    {hp : IsHomogeneousFamily (BimoduleComplex.twoWeight N) wl' p} (hc : HasIntervalFibres c)
    (hU : BimoduleComplex.IsInvertible U)
    (hgen : blockInvariants K c ≤ Algebra.adjoin K (Set.range p))
    (hmem : ∀ i, p i ∈ blockInvariants K c) :
    NegativeMapsVanish (U.toGraded.restrictLeft p hp) (U.toGraded.restrictLeft p hp) := by
  intro a ha f hf hd
  have hlact (q : MvPolynomial ι' K) (u : U.carrier) :
      (U.toGraded.restrictLeft p hp).leftAct q u =
        BimoduleComplex.lact U (MvPolynomial.aeval p q) u :=
    (restrictLeft_leftAct U.toGraded p hp q u).trans (BimoduleComplex.toGraded_leftAct U _ u)
  have hl (s) (hs : s ∈ blockInvariants K c) (u : U.carrier) :
      f (BimoduleComplex.lact U s u) = BimoduleComplex.lact U s (f u) := by
    have h₁ := hgen hs
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at h₁
    obtain ⟨q, rfl⟩ := h₁
    rw [← hlact]
    exact (hf.leftAct q u).trans (hlact q _)
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := exists_htpy_zero_of_blockLinear hc hU ha hl hf.xr
    (fun b q u hu ↦ by
      have := hf.mem b q u hu
      rwa [add_zero] at this) hd
  refine ⟨h, ⟨fun i u ↦ ?_, h₂, fun b q u hu ↦ h₃ b q u hu⟩, h₄⟩
  exact ((congrArg h (BimoduleComplex.toGraded_leftAct U (p i) u)).trans (h₁ _ (hmem i) u)).trans
    (BimoduleComplex.toGraded_leftAct U (p i) (h u)).symm

variable {μ : Fin n → ℕ} {u v : List (Fin (n - 1) × Bool)}

/-- **Words of one braid with positive colours have homotopy equivalent complexes of singular
Soergel bimodules.** -/
theorem htpyEquiv_braidComplex_of_mk_eq (hμ : ∀ s, 1 ≤ μ s)
    (h : BraidGroup.mk n (FreeGroup.mk u) = BraidGroup.mk n (FreeGroup.mk v))
    (h' : endColours u μ = endColours v μ) :
    HtpyEquiv (h' ▸ braidComplex K μ u) (braidComplex K μ v) := by
  have hu := isCableModel K μ hμ rfl u
  have hv := isCableModel K μ hμ rfl v
  unfold IsCableModel at hu hv
  rw [cableBraid_eq_of_mk_eq μ rfl (mk_flipLetters_eq_of_mk_eq h)] at hu
  refine htpyEquiv_of_htpyEquiv_tensor h' (negativeMapsVanish_restrictLeft
    (hasIntervalFibres_cableBlock μ rfl) (isInvertible_rouquierEH K _ _) (fun q hq ↦ ?_)
    fun i ↦ blockVar_mem_blockInvariants (cableBlock μ rfl) i) hu hv
  obtain ⟨q', rfl⟩ := exists_aeval_blockVar_eq (cableBlock μ rfl) (card_cableBlock μ rfl) hq
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨q', rfl⟩

end Singular

end Soergel
