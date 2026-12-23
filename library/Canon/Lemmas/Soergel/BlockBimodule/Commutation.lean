import Canon.Lemmas.Soergel.BlockBimodule.Exact
import Canon.Lemmas.Soergel.BlockBimodule.TensorEnd

/-!
# Block bimodules slide through braids that permute the blocks

If a braid `b` carries the Artin generators inside the colours of `c` to those inside the colours
of `c'`, both sets of colours being intervals, then over a field
`F(b) ⊗ B_c ≃ B_{c'} ⊗ F(b)` (`Soergel.htpyEquiv_rouquierBraid_tensor_blockBimodule`).

Both sides are retracts of `F(b)` tensored with Bott–Samelson bimodules, which slide; so
`M = B_{c'} ⊗ F(b) ⊗ B_c` factors through shifts of either side.  It is not contractible, so some
composite between the two sides of degree zero is not null-homotopic, and as both have only
scalar endomorphisms this is a homotopy equivalence up to a shift, which lowest degrees show
to be zero.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Braid

variable {k : Type} [Field k] {n : ℕ} {ι κ : Type*}

/-- A single Bott–Samelson letter slides through the complex of a braid. -/
theorem htpyEquiv_rouquierBraid_tensor_soergel {b : BraidGroup n} {i j : Fin (n - 1)}
    (h : BraidGroup.σ i * b = b * BraidGroup.σ j) :
    HtpyEquiv ((rouquierBraid k n b).tensor (soergel k n j))
      ((soergel k n i).tensor (rouquierBraid k n b)) := by
  obtain ⟨w, hw⟩ := exists_mk_mk_eq n b
  have e := htpyEquiv_rouquierBraid_of_mk_eq (k := k) hw
  have hone : ∀ l : Fin (n - 1),
      BraidGroup.mk n (FreeGroup.mk [(l, true)]) = BraidGroup.σ l := fun _ => rfl
  have hw' : BraidGroup.mk n (FreeGroup.mk ((i, true) :: w)) =
      BraidGroup.mk n (FreeGroup.mk (w ++ [(j, true)])) := by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, hw,
      hone, hone, h]
  exact ((e.tensor (HtpyEquiv.refl _)).trans (htpyEquiv_rouquierEH_tensor_soergel hw')).trans
    ((HtpyEquiv.refl _).tensor e.symm)

/-- A Bott–Samelson bimodule slides through the complex of a braid from the right to the left. -/
theorem exists_htpyEquiv_rouquierBraid_tensor_bsBimodule_left {b : BraidGroup n}
    {c : Fin n → ι} {c' : Fin n → κ}
    (h : ∀ i, c (lo n i) = c (hi n i) →
      ∃ j, c' (lo n j) = c' (hi n j) ∧ BraidGroup.σ j * b = b * BraidGroup.σ i)
    (s : List (Fin (n - 1))) (hs : ∀ i ∈ s, c (lo n i) = c (hi n i)) :
    ∃ s' : List (Fin (n - 1)), s'.length = s.length ∧
      (∀ j ∈ s', c' (lo n j) = c' (hi n j)) ∧
      HtpyEquiv ((rouquierBraid k n b).tensor (bsBimodule k n s))
        ((bsBimodule k n s').tensor (rouquierBraid k n b)) := by
  induction s with
  | nil =>
    exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil,
      (HtpyEquiv.rightUnit _).trans (HtpyEquiv.leftUnit _).symm⟩
  | cons i s ih =>
    obtain ⟨s', hlen, hin, he⟩ := ih fun l hl => hs l (List.mem_cons_of_mem i hl)
    obtain ⟨j, hj, hij⟩ := h i (hs i List.mem_cons_self)
    refine ⟨j :: s', by rw [List.length_cons, List.length_cons, hlen],
      List.forall_mem_cons.2 ⟨hj, hin⟩, ?_⟩
    exact (HtpyEquiv.assoc _ _ _).symm.trans
      (((htpyEquiv_rouquierBraid_tensor_soergel hij).tensor (HtpyEquiv.refl _)).trans
        ((HtpyEquiv.assoc _ _ _).trans
          (((HtpyEquiv.refl _).tensor he).trans (HtpyEquiv.assoc _ _ _).symm)))

/-- A Bott–Samelson bimodule slides through the complex of a braid from the left to the right. -/
theorem exists_htpyEquiv_rouquierBraid_tensor_bsBimodule_right {b : BraidGroup n}
    {c : Fin n → ι} {c' : Fin n → κ}
    (h : ∀ j, c' (lo n j) = c' (hi n j) →
      ∃ i, c (lo n i) = c (hi n i) ∧ BraidGroup.σ j * b = b * BraidGroup.σ i)
    (s' : List (Fin (n - 1))) (hs : ∀ j ∈ s', c' (lo n j) = c' (hi n j)) :
    ∃ s : List (Fin (n - 1)), s.length = s'.length ∧
      (∀ i ∈ s, c (lo n i) = c (hi n i)) ∧
      HtpyEquiv ((rouquierBraid k n b).tensor (bsBimodule k n s))
        ((bsBimodule k n s').tensor (rouquierBraid k n b)) := by
  induction s' with
  | nil =>
    exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil,
      (HtpyEquiv.rightUnit _).trans (HtpyEquiv.leftUnit _).symm⟩
  | cons j s' ih =>
    obtain ⟨s, hlen, hin, he⟩ := ih fun l hl => hs l (List.mem_cons_of_mem j hl)
    obtain ⟨i, hi, hij⟩ := h j (hs j List.mem_cons_self)
    refine ⟨i :: s, by rw [List.length_cons, List.length_cons, hlen],
      List.forall_mem_cons.2 ⟨hi, hin⟩, ?_⟩
    exact (HtpyEquiv.assoc _ _ _).symm.trans
      (((htpyEquiv_rouquierBraid_tensor_soergel hij).tensor (HtpyEquiv.refl _)).trans
        ((HtpyEquiv.assoc _ _ _).trans
          (((HtpyEquiv.refl _).tensor he).trans (HtpyEquiv.assoc _ _ _).symm)))

/-- A complex whose inclusion as a retract, up to homotopy, is null-homotopic is contractible. -/
theorem BimoduleComplex.isNullHtpy_id_of_retract {k : Type} [CommRing k] {n : ℕ}
    {A N : BimoduleComplex k n} {d e : ℤ} (hde : d + e = 0)
    {f : A.carrier →ₗ[k] N.carrier} {g : N.carrier →ₗ[k] A.carrier}
    (hg : IsChainMap N A e 0 g) (h : IsNullHtpy A A 0 0 (g ∘ₗ f - LinearMap.id))
    (hf : IsNullHtpy A N d 0 f) : Contractible A := by
  have := ((IsNullHtpy.comp_left hg hf).congr_deg hde (add_zero 0)).sub h
  rwa [sub_sub_cancel] at this

/-- Block bimodules slide through braids that carry the generators inside the colours to one
another. -/
theorem htpyEquiv_rouquierBraid_tensor_blockBimodule {b : BraidGroup n}
    {c : Fin n → ι} {c' : Fin n → κ} (hc : HasIntervalFibres c) (hc' : HasIntervalFibres c')
    (h₁ : ∀ i, c (lo n i) = c (hi n i) →
      ∃ j, c' (lo n j) = c' (hi n j) ∧ BraidGroup.σ j * b = b * BraidGroup.σ i)
    (h₂ : ∀ j, c' (lo n j) = c' (hi n j) →
      ∃ i, c (lo n i) = c (hi n i) ∧ BraidGroup.σ j * b = b * BraidGroup.σ i) :
    HtpyEquiv ((rouquierBraid k n b).tensor (blockBimodule k c))
      ((blockBimodule k c').tensor (rouquierBraid k n b)) := by
  obtain ⟨s, hs, φ, ψ, hφ, hψ, hψφ⟩ := exists_retract_bsBimodule (k := k) hc
  obtain ⟨t', ht', φ', ψ', hφ', hψ', hψφ'⟩ := exists_retract_bsBimodule (k := k) hc'
  obtain ⟨s', hlen, hs', hes⟩ :=
    exists_htpyEquiv_rouquierBraid_tensor_bsBimodule_left (k := k) h₁ s hs
  obtain ⟨t, hlen', ht, het⟩ :=
    exists_htpyEquiv_rouquierBraid_tensor_bsBimodule_right (k := k) h₂ t' ht'
  have hnc := not_contractible_blockBimodule_tensor (k := k) (c := c')
    (not_exact_rouquierBraid_tensor_blockBimodule (k := k) (c := c) b)
  have hU : IsInvertible (rouquierBraid k n b) := isInvertible_rouquierEH k n _
  obtain ⟨U, hUeq⟩ : ∃ U : BimoduleComplex k n, U = rouquierBraid k n b := ⟨_, rfl⟩
  rw [← hUeq] at hnc hes het hU ⊢
  have hB : FactorsThrough (blockBimodule k c) (bsBimodule k n s) :=
    FactorsThrough.of_retract (neg_add_cancel _) hφ hψ (by
      rw [hψφ, sub_self]; exact IsNullHtpy.zero _ _ 0 0)
  have hB' : FactorsThrough (blockBimodule k c') (bsBimodule k n t') :=
    FactorsThrough.of_retract (neg_add_cancel _) hφ' hψ' (by
      rw [hψφ', sub_self]; exact IsNullHtpy.zero _ _ 0 0)
  have hA : FactorsThrough ((blockBimodule k c').tensor (U.tensor (blockBimodule k c)))
      ((blockBimodule k c').tensor U) :=
    (((hB.tensorLeft U).tensorLeft _).trans (FactorsThrough.of_htpyEquiv
      (((HtpyEquiv.refl _).tensor hes).trans (HtpyEquiv.assoc _ _ _).symm))).trans
      ((factorsThrough_blockBimodule_tensor_bsBimodule s' hs').tensorRight U)
  have hC : FactorsThrough ((blockBimodule k c').tensor (U.tensor (blockBimodule k c)))
      (U.tensor (blockBimodule k c)) :=
    ((hB'.tensorRight _).trans (FactorsThrough.of_htpyEquiv
      ((HtpyEquiv.assoc _ _ _).symm.trans ((het.symm.tensor (HtpyEquiv.refl _)).trans
        (HtpyEquiv.assoc _ _ _))))).trans
      ((factorsThrough_bsBimodule_tensor_blockBimodule t ht).tensorLeft U)
  have hAne : ¬ Contractible ((blockBimodule k c').tensor U) := fun hc₀ => hnc (by
    have hnull : ∀ x ∈ factoredMaps ((blockBimodule k c').tensor (U.tensor (blockBimodule k c)))
        ((blockBimodule k c').tensor U),
        IsNullHtpy _ ((blockBimodule k c').tensor (U.tensor (blockBimodule k c))) 0 0 x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rcases hx with hx | ⟨d, f, g, hf, hg, rfl⟩
        · exact hx
        · exact (IsNullHtpy.comp_left hg (hc₀.nullHom_right _ d 0 f hf)).congr_deg
            (add_neg_cancel d) (add_zero 0)
      | zero => exact IsNullHtpy.zero _ _ 0 0
      | add x y _ _ hx hy => exact hx.add hy
      | smul r x _ hx => exact hx.smul r
    exact hnull _ hA)
  obtain ⟨d, u, v, hu, hv, huv⟩ : ∃ (d : ℤ)
      (u : ((blockBimodule k c').tensor U).carrier →ₗ[k] (U.tensor (blockBimodule k c)).carrier)
      (v : (U.tensor (blockBimodule k c)).carrier →ₗ[k] ((blockBimodule k c').tensor U).carrier),
      IsChainMap _ _ d 0 u ∧ IsChainMap _ _ (-d) 0 v ∧
      ¬ IsNullHtpy ((blockBimodule k c').tensor U) ((blockBimodule k c').tensor U) 0 0
        (v ∘ₗ u) := by
    by_contra hnone
    push Not at hnone
    exact hnc (FactorsThrough.contractible hA hC
      (fun d hd f hf => (isNullHtpy_blockBimodule_tensor hU hf).1 hd) hnone)
  obtain ⟨r, hr⟩ := (isNullHtpy_blockBimodule_tensor hU
    ((hv.comp hu).congr_deg (add_neg_cancel d) (add_zero 0))).2 rfl
  obtain ⟨l, hl⟩ := exists_isNullHtpy_tensor_blockBimodule hU
    ((hu.comp hv).congr_deg (neg_add_cancel d) (add_zero 0))
  have hr0 : r ≠ 0 := fun h0 => huv (by simpa [h0] using hr)
  have hlr : r = l := by
    by_contra hne
    refine huv ?_
    have h1 := (IsNullHtpy.comp_left hv (hl.comp_right hu)).congr_deg
      (show d + 0 + -d = 0 by ring) (show (0 : ℤ) + 0 + 0 = 0 by ring)
    have h2 := (IsNullHtpy.comp_left ((hv.comp hu).congr_deg (add_neg_cancel d) (add_zero 0))
      hr).congr_deg (add_zero 0) (add_zero 0)
    have h3 := (h1.sub h2).smul (r - l)⁻¹
    have e : (r - l)⁻¹ • (v ∘ₗ (u ∘ₗ v - l • LinearMap.id) ∘ₗ u -
        (v ∘ₗ u) ∘ₗ (v ∘ₗ u - r • LinearMap.id)) = v ∘ₗ u := by
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply, map_sub, map_smul]
      rw [show ∀ p q : ((blockBimodule k c').tensor U).carrier, p - l • q - (p - r • q) =
        (r - l) • q from fun p q => by module, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne),
        one_smul]
    rwa [e] at h3
  subst hlr
  have hv' := hv.smul r⁻¹
  obtain ⟨v', hv'eq⟩ : ∃ v', v' = r⁻¹ • v := ⟨_, rfl⟩
  rw [← hv'eq] at hv'
  have hgf : IsNullHtpy _ _ 0 0 (v' ∘ₗ u - LinearMap.id) := by
    have := hr.smul r⁻¹
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hr0, one_smul, ← LinearMap.smul_comp, ← hv'eq]
      at this
  have hfg : IsNullHtpy _ _ 0 0 (u ∘ₗ v' - LinearMap.id) := by
    have := hl.smul r⁻¹
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hr0, one_smul, ← LinearMap.comp_smul, ← hv'eq]
      at this
  have hd0 : d = 0 := by
    rcases lt_trichotomy d 0 with hd | hd | hd
    · exfalso
      obtain ⟨e⟩ := hes
      have hα := e.isChainMap_f.comp ((hφ.tensorLeft U).comp hu)
      have hβ := hv'.comp ((hψ.tensorLeft U).comp e.isChainMap_g)
      refine hAne (isNullHtpy_id_of_retract (show d + -(s.length : ℤ) + 0 +
        (0 + (s.length : ℤ) + -d) = 0 by ring)
        (hβ.congr_deg rfl (by ring)) ?_ (isNullHtpy_blockBimodule_tensor_bsBimodule hU
          (by omega) (hα.congr_deg rfl (by ring))))
      have h1 := (IsNullHtpy.comp_left (hv'.comp (hψ.tensorLeft U))
        (e.isNullHtpy_gf.comp_right ((hφ.tensorLeft U).comp hu))).congr_deg
        (show d + -(s.length : ℤ) + 0 + ((s.length : ℤ) + -d) = 0 by ring)
        (show (0 : ℤ) + 0 + 0 + (0 + 0) = 0 by ring)
      have h2 : tensorMap LinearMap.id ψ (fun _ _ => rfl) hψ.xl ∘ₗ
          tensorMap LinearMap.id φ (fun _ _ => rfl) hφ.xl =
          (LinearMap.id : (U.tensor (blockBimodule k c)).carrier →ₗ[k] _) :=
        tensor_ext U _ fun x y => by
          simp only [LinearMap.comp_apply, tensorMap_tmul, LinearMap.id_apply]
          exact congrArg _ (LinearMap.congr_fun hψφ y)
      convert h1.add hgf using 1
      simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.id_comp]
      rw [show (v' ∘ₗ tensorMap LinearMap.id ψ (fun _ _ => rfl) hψ.xl) ∘ₗ
          tensorMap LinearMap.id φ (fun _ _ => rfl) hφ.xl ∘ₗ u = v' ∘ₗ u from by
        rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (tensorMap LinearMap.id ψ _ _), h2,
          LinearMap.id_comp]]
      simp only [LinearMap.comp_assoc]
      abel
    · exact hd
    · exfalso
      obtain ⟨e⟩ := het
      have hφU := hφ'.tensorRight U
      have hψU := hψ'.tensorRight U
      have hα := e.isChainMap_g.comp (hφU.comp hv')
      have hβ := hu.comp (hψU.comp e.isChainMap_f)
      have hCne : ¬ Contractible (U.tensor (blockBimodule k c)) := fun hc₀ => hnc (by
        have := IsNullHtpy.tensorLeft (blockBimodule k c') hc₀
        rwa [tensorMap_id] at this)
      refine hCne (isNullHtpy_id_of_retract (show -d + -(t'.length : ℤ) + 0 +
        (0 + (t'.length : ℤ) + d) = 0 by ring)
        (hβ.congr_deg rfl (by ring)) ?_ (isNullHtpy_tensor_blockBimodule_bsBimodule hU
          (by omega) (hα.congr_deg rfl (by ring))))
      have h1 := (IsNullHtpy.comp_left (hu.comp hψU)
        (e.isNullHtpy_fg.comp_right (hφU.comp hv'))).congr_deg
        (show -d + -(t'.length : ℤ) + 0 + ((t'.length : ℤ) + d) = 0 by ring)
        (show (0 : ℤ) + 0 + 0 + (0 + 0) = 0 by ring)
      have h2 : tensorMap ψ' LinearMap.id hψ'.xr (fun _ _ => rfl) ∘ₗ
          tensorMap φ' LinearMap.id hφ'.xr (fun _ _ => rfl) =
          (LinearMap.id : ((blockBimodule k c').tensor U).carrier →ₗ[k] _) :=
        tensor_ext _ U fun x y => by
          simp only [LinearMap.comp_apply, tensorMap_tmul, LinearMap.id_apply]
          exact congrArg (BimoduleComplex.tmul _ U · y) (LinearMap.congr_fun hψφ' x)
      convert h1.add hfg using 1
      simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.id_comp]
      rw [show (u ∘ₗ tensorMap ψ' LinearMap.id hψ'.xr (fun _ _ => rfl)) ∘ₗ
          tensorMap φ' LinearMap.id hφ'.xr (fun _ _ => rfl) ∘ₗ v' = u ∘ₗ v' from by
        rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (tensorMap ψ' LinearMap.id _ _), h2,
          LinearMap.id_comp]]
      simp only [LinearMap.comp_assoc]
      abel
  subst hd0
  obtain ⟨p, hp, hp'⟩ := hgf
  obtain ⟨q, hq, hq'⟩ := hfg
  refine HtpyEquiv.symm ⟨{
    f := u
    g := v'
    h := p
    h' := q
    hf := hu.toIsBimodHom
    hg := hv'.toIsBimodHom.congr_deg neg_zero rfl
    hh := hp.congr_deg rfl (by norm_num)
    hh' := hq.congr_deg rfl (by norm_num)
    f_d := hu.comm
    g_d := (hv'.congr_deg neg_zero rfl).comm
    gf := fun m => by simpa using hp' m
    fg := fun m => by simpa using hq' m }⟩

end Soergel
