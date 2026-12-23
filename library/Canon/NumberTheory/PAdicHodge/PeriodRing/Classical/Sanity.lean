import Canon.NumberTheory.PAdicHodge.PeriodRing.Classical
import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Filtration
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Identities

universe u

open WittVector

noncomputable section

namespace PeriodRingClassicalSanity

/-- A filtration of `ℤ × ℤ`: everything in degrees `≤ 0`, the pairs `(0, y)` in degrees `> 0`. -/
def exFil (r : ℤ) : AddSubgroup (ℤ × ℤ) :=
  if r ≤ 0 then ⊤ else (AddMonoidHom.fst ℤ ℤ).ker

/-- The ring endomorphism `(x, y) ↦ (y, y)` of `⊤ ⊆ ℤ × ℤ`, a ⸢Frobenius⸣ that is not onto. -/
def exPhi : (⊤ : Subring (ℤ × ℤ)) →+* (⊤ : Subring (ℤ × ℤ)) :=
  Subring.topEquiv.symm.toRingHom.comp
    (((RingHom.snd ℤ ℤ).prod (RingHom.snd ℤ ℤ)).comp Subring.topEquiv.toRingHom)

/-- `W(𝔽_p) = ℤ_p` has no `p`-torsion: `W(𝔽_p) → F₀ = W(𝔽_p)[1/p]` is injective. -/
theorem wittZMod_injective_localizationAway (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap (WittVector p (ZMod p))
      (Localization.Away (p : WittVector p (ZMod p)))) :=
  IsLocalization.injective (M := Submonoid.powers _) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (WittVector.p_nonzero p (ZMod p)))

section WittIdeal

variable (p : ℕ) [Fact p.Prime] (n : ℕ) {A : Type*} [CommRing A]

/-- Agreement with `Ideal.map` (R9 row): `W_n(I)` is the image in `W_n(A)` of
`ker(W(A) → W_n(A/I))` (kills M1). -/
theorem wittIdeal_eq_map (I : Ideal A) : TruncatedWittVector.wittIdeal p n I =
    Ideal.map (WittVector.truncate n)
      (RingHom.ker ((WittVector.truncate n).comp (WittVector.map (Ideal.Quotient.mk I)))) :=
  rfl

/-- `W_n(0) = 0`: a truncated Witt vector with all coordinates in `0` is `0`. -/
theorem wittIdeal_bot : TruncatedWittVector.wittIdeal p n (⊥ : Ideal A) = ⊥ := by
  refine le_bot_iff.1 fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (WittVector.truncate_surjective p n A)).1 hx
  rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate] at hy
  rw [Ideal.mem_bot, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
  intro i hi
  have := hy i hi
  rwa [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at this

/-- Agreement with `Ideal.span` (R9 row): `[I]` is the span of the truncated Teichmüller lifts
of the elements of `I` (kills M2, M17). -/
theorem teichmullerIdeal_eq_span (I : Ideal A) : TruncatedWittVector.teichmullerIdeal p n I =
    Ideal.span ((fun a => WittVector.truncate n (teichmuller p a)) '' I) :=
  rfl

/-- `[I] ⊆ W_n(I)`. -/
theorem teichmullerIdeal_le_wittIdeal (I : Ideal A) :
    TruncatedWittVector.teichmullerIdeal p n I ≤ TruncatedWittVector.wittIdeal p n I := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  refine Ideal.mem_map_of_mem _ ?_
  rw [RingHom.mem_ker, RingHom.comp_apply, WittVector.map_teichmuller,
    (Ideal.Quotient.eq_zero_iff_mem).2 ha, teichmuller_zero, map_zero]

/-- `[0] = 0`. -/
theorem teichmullerIdeal_bot : TruncatedWittVector.teichmullerIdeal p n (⊥ : Ideal A) = ⊥ := by
  refine Ideal.span_eq_bot.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [Ideal.mem_bot.1 ha, teichmuller_zero, map_zero]

/-- `x ∈ W_n(I)` iff every Witt coordinate of `x` lies in `I` (this separates `W_n(I)` from
`[I]`). -/
theorem mem_wittIdeal_iff (I : Ideal A) (x : TruncatedWittVector p n A) :
    x ∈ TruncatedWittVector.wittIdeal p n I ↔ ∀ i, x.coeff i ∈ I := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n A x
  rw [TruncatedWittVector.wittIdeal,
    Ideal.mem_map_iff_of_surjective _ (WittVector.truncate_surjective p n A)]
  constructor
  · rintro ⟨z, hz, hzy⟩ i
    rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker,
      WittVector.mem_ker_truncate] at hz
    have := hz i i.2
    rw [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem] at this
    rwa [← hzy, WittVector.coeff_truncate]
  · intro h
    refine ⟨y, ?_, rfl⟩
    rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
    intro i hi
    have := h ⟨i, hi⟩
    rw [WittVector.coeff_truncate] at this
    rw [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem]
    exact this

/-- `[A] = W_n(A)`: `[1] = 1`, so `[I]` is not the zero ideal in general (kills M17). -/
theorem teichmullerIdeal_top :
    TruncatedWittVector.teichmullerIdeal p n (⊤ : Ideal A) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨1, Submodule.mem_top, ?_⟩
  simp only [map_one]

end WittIdeal

section Frobenius

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type*) [CommRing A] [CharP A p]

/-- `F` is induced by the Witt Frobenius: `F(x mod Vⁿ) = φ(x) mod Vⁿ`. -/
theorem relFrobenius_truncate (x : WittVector p A) :
    TruncatedWittVector.relFrobenius p n A (WittVector.truncate n x) =
      WittVector.truncate n (WittVector.frobenius x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ x

/-- `F(a)_i = a_i^p`: the relative Frobenius raises every Witt coordinate to the `p`-th power. -/
theorem coeff_relFrobenius (x : TruncatedWittVector p n A) (i : Fin n) :
    (TruncatedWittVector.relFrobenius p n A x).coeff i = x.coeff i ^ p := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n A x
  rw [relFrobenius_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    WittVector.coeff_frobenius_charP]

/-- Over `𝔽_p` the relative Frobenius of `W_n` is the identity of `W_n(𝔽_p) = ℤ/pⁿ`. -/
theorem relFrobenius_zmod : TruncatedWittVector.relFrobenius p n (ZMod p) = RingHom.id _ :=
  RingHom.ext fun x => TruncatedWittVector.ext fun i => by
    rw [coeff_relFrobenius, ZMod.pow_card, RingHom.id_apply]

/-- `℘(x) · x = F(x)`: `℘ = F/id`, not `id/F`. -/
theorem unitsArtinSchreier_mul (x : (TruncatedWittVector p n A)ˣ) :
    TruncatedWittVector.unitsArtinSchreier p n A x * x =
      Units.map (TruncatedWittVector.relFrobenius p n A).toMonoidHom x := by
  rw [TruncatedWittVector.unitsArtinSchreier, MonoidHom.div_apply, MonoidHom.id_apply,
    div_mul_cancel]

/-- `W_n(𝔽_p)ˣ ⊆ ker ℘`: over `𝔽_p`, `℘` is trivial. -/
theorem unitsArtinSchreier_zmod : TruncatedWittVector.unitsArtinSchreier p n (ZMod p) = 1 := by
  refine MonoidHom.ext fun x => Units.ext ?_
  rw [TruncatedWittVector.unitsArtinSchreier, relFrobenius_zmod, MonoidHom.div_apply,
    MonoidHom.id_apply, MonoidHom.one_apply]
  simp only [RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_id, Units.map_id,
    MonoidHom.id_apply, div_self', Units.val_one]

end Frobenius

/-- In `Ŝ[1/x]`, `Ŝ` the `I`-adic completion of `S`, every `s ∈ ⋂ₙ Iⁿ` maps to `0`. -/
theorem algebraMap_away_adicCompletion_eq_zero {S : Type*} [CommRing S] (I : Ideal S)
    (x : AdicCompletion I S) (s : S) (hs : ∀ n : ℕ, s ∈ I ^ n) :
    algebraMap S (Localization.Away x) s = 0 := by
  have h0 : algebraMap S (AdicCompletion I S) s = 0 := by
    refine AdicCompletion.ext fun n => ?_
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.of_apply, AdicCompletion.val_zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top]
    exact hs n
  rw [IsScalarTower.algebraMap_apply S (AdicCompletion I S), h0, map_zero]

/-- A ring map `S → T` induces `Ŝ[1/p] → T̂[1/p]` on `p`-adic completions with `p` inverted. -/
theorem exists_awayAdicCompletion_map (p : ℕ) {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) : ∃ ψ : Localization.Away (p : AdicCompletion (Ideal.span {(p : S)}) S) →+*
      Localization.Away (p : AdicCompletion (Ideal.span {(p : T)}) T),
      ∀ s : S, ψ (algebraMap S _ s) = algebraMap T _ (φ s) := by
  set I := Ideal.span {(p : S)}
  set J := Ideal.span {(p : T)}
  have hIJ : ∀ n : ℕ, I ^ n ≤ (J ^ n).comap φ := fun n => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
      map_natCast]
  let f : (n : ℕ) → AdicCompletion I S →+* T ⧸ J ^ n := fun n =>
    (Ideal.quotientMap (J ^ n) φ (hIJ n)).comp (AdicCompletion.evalₐ I n).toRingHom
  have hf : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (f n) = f m := by
    intro m n hle
    ext x
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I S x
    simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factorPow,
      Ideal.Quotient.factor_mk]
    rw [Ideal.Quotient.eq, ← map_sub]
    refine hIJ m ?_
    have h := SModEq.sub_mem.1 (a.prop hle).symm
    rwa [smul_eq_mul, Ideal.mul_top] at h
  let c : AdicCompletion I S →+* AdicCompletion J T := AdicCompletion.liftRingHom J f hf
  have hc : ∀ s, c (algebraMap S _ s) = algebraMap T _ (φ s) := fun s => by
    refine AdicCompletion.ext_evalₐ fun n => ?_
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]
  let g : AdicCompletion I S →+* Localization.Away (p : AdicCompletion J T) :=
    (algebraMap _ _).comp c
  have hg : IsUnit (g p) := by
    change IsUnit (algebraMap _ _ (c p))
    rw [map_natCast c]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : AdicCompletion J T))
      (p : AdicCompletion J T)
  refine ⟨IsLocalization.Away.lift (p : AdicCompletion I S) hg, fun s => ?_⟩
  rw [IsScalarTower.algebraMap_apply S (AdicCompletion I S), IsLocalization.Away.lift_eq,
    RingHom.comp_apply, hc, ← IsScalarTower.algebraMap_apply]

/-- For subrings `S ≤ T` of `B` and `t ∈ S`: the inclusion induces `S[1/t] → T[1/t]`. -/
theorem exists_away_subring_map {B : Type*} [CommRing B] {S T : Subring B} (hST : S ≤ T)
    {t : B} (hS : t ∈ S) (hT : t ∈ T) :
    ∃ ψ : Localization.Away (⟨t, hS⟩ : S) →+* Localization.Away (⟨t, hT⟩ : T),
      ∀ x : S, ψ (algebraMap _ _ x) = algebraMap _ _ (Subring.inclusion hST x) := by
  let g : S →+* Localization.Away (⟨t, hT⟩ : T) := (algebraMap _ _).comp (Subring.inclusion hST)
  have hg : IsUnit (g ⟨t, hS⟩) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (⟨t, hT⟩ : T))
      (⟨t, hT⟩ : T)
  exact ⟨IsLocalization.Away.lift (⟨t, hS⟩ : S) hg, fun x => IsLocalization.Away.lift_eq _ hg x⟩

/-- For a subring `S = ⊤` of `B` and `t ∈ S`: `S[1/t] ≃ B[1/t]` over `S = B`. -/
theorem exists_away_subring_equiv_of_eq_top {B : Type*} [CommRing B] {S : Subring B}
    (hS : S = ⊤) {t : B} (ht : t ∈ S) :
    ∃ φ : Localization.Away (⟨t, ht⟩ : S) ≃+* Localization.Away t,
      ∀ x : S, φ (algebraMap _ _ x) = algebraMap _ _ (x : B) := by
  let h : S ≃+* B := (RingEquiv.subringCongr hS).trans Subring.topEquiv
  have H : Submonoid.map h.toMonoidHom (Submonoid.powers (⟨t, ht⟩ : S)) = Submonoid.powers t := by
    rw [Submonoid.map_powers]; rfl
  exact ⟨IsLocalization.ringEquivOfRingEquiv _ _ h H,
    fun x => IsLocalization.ringEquivOfRingEquiv_eq H x⟩

section Fontaine

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- `h([a]) = ι(a)^♯`. -/
theorem canonicalLift_teichmuller {k : Type*} [CommRing k] (ι : k →+* PreTilt O p) (a : k) :
    WittVector.canonicalLift O p ι (teichmuller p a) = PreTilt.untilt (ι a) := by
  rw [WittVector.canonicalLift, RingHom.comp_apply, WittVector.map_teichmuller,
    fontaineTheta_teichmuller]

/-- `h(x) ≡ ι(x₀)⁽⁰⁾ mod p`: `h` lifts `ι` on residues. -/
theorem canonicalLift_mod_p {k : Type*} [CommRing k] (ι : k →+* PreTilt O p)
    (x : WittVector p k) : Ideal.Quotient.mk (Ideal.span {(p : O)})
      (WittVector.canonicalLift O p ι x) = PreTilt.coeff 0 (ι (x.coeff 0)) := by
  rw [WittVector.canonicalLift, RingHom.comp_apply, mk_fontaineTheta, WittVector.map_coeff]

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- Agreement with `RingHom.ker` (R9 row): `a₀` is the kernel of `x ↦ x⁽⁰⁾ mod p` (kills M6). -/
theorem fontaineIdealZero_eq_ker :
    PreTilt.fontaineIdealZero O p = RingHom.ker (PreTilt.coeff (O := O) (p := p) 0) :=
  rfl

/-- `x ∈ a₀ ↔ x^♯ ∈ pO` (`v_R(x) ≥ 1`). -/
theorem mem_fontaineIdealZero_iff (x : PreTilt O p) :
    x ∈ PreTilt.fontaineIdealZero O p ↔ PreTilt.untilt x ∈ Ideal.span {(p : O)} := by
  rw [PreTilt.fontaineIdealZero, RingHom.mem_ker, ← PreTilt.mk_untilt_eq_coeff_zero]
  exact Ideal.Quotient.eq_zero_iff_mem

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `a₀ ≠ R`: `1 ∉ a₀`, since `p` is not a unit in `O`. -/
theorem fontaineIdealZero_ne_top : PreTilt.fontaineIdealZero O p ≠ ⊤ := by
  rw [Ne, Ideal.eq_top_iff_one, PreTilt.fontaineIdealZero, RingHom.mem_ker, map_one]
  exact one_ne_zero

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- Agreement with `Algebra.adjoin` (R9 row): `S_a` is the adjoin of the `[x]/p` (kills M7). -/
theorem fontaineS_eq_adjoin (a : Ideal (PreTilt O p)) : PreTilt.fontaineS O p a =
    Algebra.adjoin _ ((fun x => IsLocalization.mk' (Localization.Away
      (p : WittVector p (PreTilt O p))) (teichmuller p x) (⟨p, Submonoid.mem_powers _⟩ :
        Submonoid.powers (p : WittVector p (PreTilt O p)))) '' a) :=
  rfl

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `[x]/p ∈ S_a` for `x ∈ a`. -/
theorem teichmuller_div_p_mem_fontaineS (a : Ideal (PreTilt O p)) {x : PreTilt O p}
    (hx : x ∈ a) : IsLocalization.mk' (Localization.Away (p : WittVector p (PreTilt O p)))
      (teichmuller p x) (⟨p, Submonoid.mem_powers _⟩ :
        Submonoid.powers (p : WittVector p (PreTilt O p))) ∈ PreTilt.fontaineS O p a :=
  Algebra.subset_adjoin ⟨x, hx, rfl⟩

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `S_0 = W(R)`. -/
theorem fontaineS_bot : PreTilt.fontaineS O p ⊥ = ⊥ := by
  refine le_bot_iff.1 (Algebra.adjoin_le ?_)
  rintro _ ⟨x, hx, rfl⟩
  simpa only [Ideal.mem_bot.1 hx, teichmuller_zero, IsLocalization.mk'_zero, SetLike.mem_coe]
    using zero_mem (⊥ : Subalgebra (WittVector p (PreTilt O p)) _)

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `S_{a'} ⊆ S_a` for `a' ⊆ a`. -/
theorem fontaineS_mono {a a' : Ideal (PreTilt O p)} (h : a' ≤ a) :
    PreTilt.fontaineS O p a' ≤ PreTilt.fontaineS O p a :=
  Algebra.adjoin_mono (Set.image_mono h)

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `B_{a'}⁺ → B_a⁺` for `a' ⊆ a`, extending `S_{a'} ⊆ S_a`. -/
theorem exists_fontaineBPlusA_map {a a' : Ideal (PreTilt O p)} (h : a' ≤ a) :
    ∃ ψ : PreTilt.FontaineBPlusA O p a' →+* PreTilt.FontaineBPlusA O p a,
      ∀ s : PreTilt.fontaineS O p a', ψ (algebraMap _ _ s) =
        algebraMap _ _ (Subalgebra.inclusion (fontaineS_mono O p h) s) :=
  exists_awayAdicCompletion_map p (Subalgebra.inclusion (fontaineS_mono O p h)).toRingHom

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `B_0⁺`: the image of `S_0` in `B_0⁺` is the image of `W(R)`. -/
theorem algebraMap_fontaineBPlusA_bot (s : PreTilt.fontaineS O p ⊥) :
    ∃ w : WittVector p (PreTilt O p), algebraMap _ (PreTilt.FontaineBPlusA O p ⊥) s =
      algebraMap _ (PreTilt.FontaineBPlusA O p ⊥) (algebraMap _ (PreTilt.fontaineS O p ⊥) w) := by
  have hs : (s : Localization.Away (p : WittVector p (PreTilt O p))) ∈
      (⊥ : Subalgebra (WittVector p (PreTilt O p)) _) := by
    rw [← fontaineS_bot O p]; exact s.2
  obtain ⟨w, hw⟩ := Algebra.mem_bot.1 hs
  exact ⟨w, congrArg _ (Subtype.ext hw.symm)⟩

/-- The continuity clause: if `B_a⁺` has a Fontaine embedding, `pⁿ → 0` in the natural topology
of `B_dR⁺` (as `pⁿ → 0` `p`-adically in `Ŝ_a`). -/
theorem isFontaineEmbedding_tendsto_pow_p {a : Ideal (PreTilt O p)}
    {f : PreTilt.FontaineBPlusA O p a →+* BDeRhamPlus O p}
    (hf : PreTilt.IsFontaineEmbedding O p a f) :
    @Filter.Tendsto ℕ _ (fun n => (p : BDeRhamPlus O p) ^ n) Filter.atTop
      (@nhds _ (BDeRhamPlus.naturalTopology O p) 0) := by
  set J := Ideal.span {(p : AdicCompletion (Ideal.span {(p : PreTilt.fontaineS O p a)})
    (PreTilt.fontaineS O p a))}
  have h0 : @Filter.Tendsto ℕ _ (fun n => (p : AdicCompletion (Ideal.span
      {(p : PreTilt.fontaineS O p a)}) (PreTilt.fontaineS O p a)) ^ n) Filter.atTop
      (@nhds _ J.adicTopology 0) := by
    refine (J.hasBasis_nhds_zero_adic.tendsto_right_iff).2 fun k _ => ?_
    refine Filter.eventually_atTop.2 ⟨k, fun n hn => ?_⟩
    exact Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
  have := (@Continuous.tendsto _ _ J.adicTopology (BDeRhamPlus.naturalTopology O p) _
    hf.2.2 0).comp h0
  simpa only [Function.comp_def, map_pow, map_natCast, map_zero] using this

/-- A Fontaine embedding of `B_0⁺` sends `S_0 = W(R)` into the image of `W(R)` in `B_dR⁺`. -/
theorem isFontaineEmbedding_bot_apply {f : PreTilt.FontaineBPlusA O p ⊥ →+* BDeRhamPlus O p}
    (hf : PreTilt.IsFontaineEmbedding O p ⊥ f) (s : PreTilt.fontaineS O p ⊥) :
    ∃ w : WittVector p (PreTilt O p), f (algebraMap _ _ s) =
      @id (Localization.Away (p : WittVector p (PreTilt O p)) →+* BDeRhamPlus O p)
        (algebraMap _ (AdicCompletion (RingHom.ker (fontaineThetaInvertP O p)) _))
          (algebraMap _ _ w) := by
  have hs : (s : Localization.Away (p : WittVector p (PreTilt O p))) ∈
      (⊥ : Subalgebra (WittVector p (PreTilt O p)) _) := by
    rw [← fontaineS_bot O p]; exact s.2
  obtain ⟨w, hw⟩ := Algebra.mem_bot.1 hs
  exact ⟨w, by rw [hf.2.1 s, ← hw]⟩

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- Agreement with `Localization.Away` (R9 row): `B_a⁺ = Ŝ_a[1/p]` (kills M8). -/
theorem fontaineBPlusA_eq (a : Ideal (PreTilt O p)) : PreTilt.FontaineBPlusA O p a =
    Localization.Away (p : AdicCompletion (Ideal.span {(p : PreTilt.fontaineS O p a)})
      (PreTilt.fontaineS O p a)) :=
  rfl

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- The completion in `B_a⁺ = Ŝ_a[1/p]`: an element of `S_a` divisible by every `pⁿ` in `S_a`
maps to `0` in `B_a⁺` (`Ŝ_a` is the separated completion). -/
theorem algebraMap_fontaineBPlusA_eq_zero (a : Ideal (PreTilt O p)) (s : PreTilt.fontaineS O p a)
    (hs : ∀ n : ℕ, s ∈ Ideal.span {(p : PreTilt.fontaineS O p a)} ^ n) :
    algebraMap (PreTilt.fontaineS O p a) (PreTilt.FontaineBPlusA O p a) s = 0 :=
  algebraMap_away_adicCompletion_eq_zero _ _ s hs

/-- A Fontaine embedding `f : B_a⁺ ↪ B_dR⁺` detects the kernel of `S_a → B_a⁺`: `s ∈ S_a` dies in
`B_a⁺` iff it dies in `B_dR⁺` (uses both injectivity and `f = id` on `S_a`). -/
theorem isFontaineEmbedding_algebraMap_eq_zero_iff {a : Ideal (PreTilt O p)}
    {f : PreTilt.FontaineBPlusA O p a →+* BDeRhamPlus O p}
    (hf : PreTilt.IsFontaineEmbedding O p a f) (s : PreTilt.fontaineS O p a) :
    algebraMap _ (PreTilt.FontaineBPlusA O p a) s = 0 ↔
      @id (Localization.Away (p : WittVector p (PreTilt O p)) →+* BDeRhamPlus O p)
        (algebraMap _ (AdicCompletion (RingHom.ker (fontaineThetaInvertP O p)) _)) s = 0 := by
  rw [← hf.2.1 s]
  exact ⟨fun h => by rw [h, map_zero], fun h => hf.1 (by rw [h, map_zero])⟩

/-- `W(R) ⊆ B⁺`: every `B_a⁺` contains `W(R) ⊆ S_a`. -/
theorem algebraMap_mem_fontaineBPlus (e : ∀ a, a ≠ ⊥ → a ≤ PreTilt.fontaineIdealZero O p →
    {f : PreTilt.FontaineBPlusA O p a →+* BDeRhamPlus O p // PreTilt.IsFontaineEmbedding O p a f})
    (w : WittVector p (PreTilt O p)) :
    @id (Localization.Away (p : WittVector p (PreTilt O p)) →+* BDeRhamPlus O p)
      (algebraMap _ (AdicCompletion (RingHom.ker (fontaineThetaInvertP O p)) _))
        (algebraMap _ _ w) ∈ PreTilt.fontaineBPlus O p e := by
  simp only [PreTilt.fontaineBPlus, Subring.mem_iInf]
  intro a ha h
  exact ⟨algebraMap _ _ (⟨algebraMap _ _ w, Subalgebra.algebraMap_mem _ w⟩ :
    PreTilt.fontaineS O p a), (e a ha h).2.2.1 _⟩

/-- `B⁺` is an intersection over the NONZERO `a ⊆ a₀` only: when `a₀ = 0` (e.g. `O = ℤ_p`, whose
tilt is `𝔽_p`) no `B_a⁺` is intersected and `B⁺ = B_dR⁺`; including `a = 0` would instead give
`B⁺ ⊆ B_0⁺ = W(R)[1/p]`. -/
theorem fontaineBPlus_eq_top_of_fontaineIdealZero_eq_bot
    (e : ∀ a, a ≠ ⊥ → a ≤ PreTilt.fontaineIdealZero O p →
      {f : PreTilt.FontaineBPlusA O p a →+* BDeRhamPlus O p // PreTilt.IsFontaineEmbedding O p a f})
    (h0 : PreTilt.fontaineIdealZero O p = ⊥) : PreTilt.fontaineBPlus O p e = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  simp only [PreTilt.fontaineBPlus, Subring.mem_iInf]
  intro a ha h
  exact absurd (le_bot_iff.1 (h0 ▸ h)) ha

variable [Algebra ℚ (Localization.Away (p : WittVector p (PreTilt O p)))]
  (ε : PreTilt.tateTwistUnits O p) (hε : PreTilt.untilt
    ((frobeniusEquiv (PreTilt O p) p).symm ((ε : (PreTilt O p)ˣ) : PreTilt O p)) ≠ 1)

/-- Agreement with `Localization.Away` (R9 row): `B_a = B_a⁺[1/t]`, `B_a⁺` the image of `e`
(kills M12). -/
theorem fontaineBA_eq {a : Ideal (PreTilt O p)}
    (e : {f : PreTilt.FontaineBPlusA O p a →+* BDeRhamPlus O p //
      PreTilt.IsFontaineEmbedding O p a f}) (ht : BDeRhamPlus.periodT O p ε hε ∈ e.1.range) :
    PreTilt.FontaineBA O p ε hε e ht = Localization.Away (⟨_, ht⟩ : e.1.range) :=
  rfl

/-- Agreement with `Localization.Away` (R9 row): `B = B⁺[1/t]` (kills M11). -/
theorem fontaineB_eq (e : ∀ a, a ≠ ⊥ → a ≤ PreTilt.fontaineIdealZero O p →
    {f : PreTilt.FontaineBPlusA O p a →+* BDeRhamPlus O p // PreTilt.IsFontaineEmbedding O p a f})
    (ht : BDeRhamPlus.periodT O p ε hε ∈ PreTilt.fontaineBPlus O p e) :
    PreTilt.FontaineB O p ε hε e ht = Localization.Away (⟨_, ht⟩ : PreTilt.fontaineBPlus O p e) :=
  rfl

/-- `B → B_a`: `B⁺ ⊆ B_a⁺ = range e_a` induces a ring map `B⁺[1/t] → B_a⁺[1/t]` over it. -/
theorem exists_fontaineB_map_fontaineBA
    (e : ∀ a, a ≠ ⊥ → a ≤ PreTilt.fontaineIdealZero O p →
      {f : PreTilt.FontaineBPlusA O p a →+* BDeRhamPlus O p // PreTilt.IsFontaineEmbedding O p a f})
    (ht : BDeRhamPlus.periodT O p ε hε ∈ PreTilt.fontaineBPlus O p e)
    {a : Ideal (PreTilt O p)} (ha : a ≠ ⊥) (h : a ≤ PreTilt.fontaineIdealZero O p)
    (ht' : BDeRhamPlus.periodT O p ε hε ∈ (e a ha h).1.range) :
    ∃ hle : PreTilt.fontaineBPlus O p e ≤ (e a ha h).1.range,
      ∃ ψ : PreTilt.FontaineB O p ε hε e ht →+* PreTilt.FontaineBA O p ε hε (e a ha h) ht',
        ∀ x : PreTilt.fontaineBPlus O p e,
          ψ (algebraMap _ _ x) = algebraMap _ _ (Subring.inclusion hle x) := by
  have hle : PreTilt.fontaineBPlus O p e ≤ (e a ha h).1.range := fun x hx =>
    Subring.mem_iInf.1 (Subring.mem_iInf.1 (Subring.mem_iInf.1 hx a) ha) h
  exact ⟨hle, exists_away_subring_map hle ht ht'⟩

/-- Degenerate case of `B_a`: when `e_a` is onto, `B_a = B_dR⁺[1/t]` over `B_a⁺ = B_dR⁺`. -/
theorem fontaineBA_of_range_eq_top {a : Ideal (PreTilt O p)}
    (e : {f : PreTilt.FontaineBPlusA O p a →+* BDeRhamPlus O p //
      PreTilt.IsFontaineEmbedding O p a f}) (ht : BDeRhamPlus.periodT O p ε hε ∈ e.1.range)
    (htop : e.1.range = ⊤) :
    ∃ φ : PreTilt.FontaineBA O p ε hε e ht ≃+* Localization.Away (BDeRhamPlus.periodT O p ε hε),
      ∀ x : e.1.range, φ (algebraMap _ _ x) = algebraMap _ _ (x : BDeRhamPlus O p) :=
  exists_away_subring_equiv_of_eq_top htop ht

/-- Degenerate case of `B`: when `B⁺ = B_dR⁺`, `B = B_dR⁺[1/t]` over it. -/
theorem fontaineB_of_fontaineBPlus_eq_top
    (e : ∀ a, a ≠ ⊥ → a ≤ PreTilt.fontaineIdealZero O p →
      {f : PreTilt.FontaineBPlusA O p a →+* BDeRhamPlus O p // PreTilt.IsFontaineEmbedding O p a f})
    (ht : BDeRhamPlus.periodT O p ε hε ∈ PreTilt.fontaineBPlus O p e)
    (htop : PreTilt.fontaineBPlus O p e = ⊤) :
    ∃ φ : PreTilt.FontaineB O p ε hε e ht ≃+* Localization.Away (BDeRhamPlus.periodT O p ε hε),
      ∀ x : PreTilt.fontaineBPlus O p e,
        φ (algebraMap _ _ x) = algebraMap _ _ (x : BDeRhamPlus O p) :=
  exists_away_subring_equiv_of_eq_top htop ht

end Fontaine

/-- `I^[0]A = A` for every subring `A ⊆ A_cris`. -/
theorem ACrys.filSubring_zero (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (A : Subring (ACrys O p)) :
    ACrys.filSubring O p A 0 = ⊤ := by
  have h : DividedPowerEnvelope.pdFil (RingHom.ker (fontaineTheta O p)) 0 = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0,
      by simp only [Multiset.map_zero, Multiset.sum_zero, Std.le_refl],
      by simp only [Multiset.map_zero, Multiset.prod_zero]⟩)
  simp only [ACrys.filSubring, ACrys.fil, h]
  simp only [Ideal.map_top, Ideal.comap_top, iInf_top]

/-- Agreement with Mathlib's `AddSubgroup.addSubgroupOf` (R9 row): `Fil^r A = (Fil^r B) ⊓ A`,
viewed in `A` (kills M13, whose `F (r + 1)` is not `F r`). -/
theorem inducedFil_eq_addSubgroupOf {B : Type*} [CommRing B] (F : ℤ → AddSubgroup B)
    (A : Subring B) (r : ℤ) : Subring.inducedFil F A r = (F r).addSubgroupOf A.toAddSubgroup :=
  rfl

/-- In the example filtration, `(1, 0) ∈ Fil⁰ A` and `(1, 0) ∉ Fil¹ A` for `A = ℤ × ℤ`. -/
theorem inducedFil_ex :
    (⟨(1, 0), trivial⟩ : (⊤ : Subring (ℤ × ℤ))) ∈ Subring.inducedFil exFil ⊤ 0 ∧
      (⟨(1, 0), trivial⟩ : (⊤ : Subring (ℤ × ℤ))) ∉ Subring.inducedFil exFil ⊤ 1 := by
  refine ⟨?_, ?_⟩
  · show ((1, 0) : ℤ × ℤ) ∈ exFil 0
    simp only [exFil, Std.le_refl, ↓reduceIte, AddSubgroup.mem_top]
  · show ((1, 0) : ℤ × ℤ) ∉ exFil 1
    simp only [exFil, Int.reduceLE, ↓reduceIte, AddMonoidHom.ker_fst, AddSubgroup.mem_prod,
      AddSubgroup.mem_bot, one_ne_zero, zero_mem, and_true, not_false_eq_true]

section DeRham

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

set_option hygiene false in
local notation "𝕃" => Localization.Away (p : WittVector p (PreTilt O p))
set_option hygiene false in
local notation "𝕀" => RingHom.ker (fontaineThetaInvertP O p)
set_option quotPrecheck false in
set_option hygiene false in
local notation "𝔹" => Localization (M := BDeRhamPlus O p)
  (Submonoid.closure (AdicCompletion.of 𝕀 𝕃 '' {a | 𝕀 = Ideal.span {a}}))

/-- `1 ∈ Fil⁰ B_dR⁺` (`𝕃/𝕀⁰ = 0`). -/
theorem one_mem_bDeRhamPlus_fil_zero : (1 : BDeRhamPlus O p) ∈ BDeRhamPlus.fil O p 0 := by
  change AdicCompletion.evalₐ 𝕀 0 1 = 0
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ 𝕀 0 1)
  rw [← hy, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

/-- The characterisation of the notion at `F = Fil^• B_dR` (`BDeRham.fil`): for a subring `A ⊆ B_dR`,
`x ∈ Fil⁰ A` iff `x ∈ B_dR⁺`, i.e. `Fil⁰ A = A ∩ B_dR⁺`. -/
theorem mem_inducedFil_bDeRham_zero_iff (A : Subring 𝔹) (x : A) :
    x ∈ Subring.inducedFil (fun r => (BDeRham.fil O p r).toAddSubgroup) A 0 ↔
      (x : 𝔹) ∈ (algebraMap (BDeRhamPlus O p) 𝔹).range := by
  change (x : 𝔹) ∈ BDeRham.fil O p 0 ↔ _
  constructor
  · intro hx
    obtain ⟨z, -, hz⟩ := hx 0 le_rfl 1 (one_mem_bDeRhamPlus_fil_zero O p)
    exact ⟨z, by rw [← hz, map_one, mul_one]⟩
  · rintro ⟨y, hy⟩ n _ w hw
    refine ⟨y * w, ?_, by rw [← hy, map_mul]⟩
    simpa only [zero_add, Int.toNat_natCast] using Ideal.mul_mem_left _ y hw

end DeRham

/-- `I^[r]A ⊆ Fil^r A` (the case `n = 0`). -/
theorem frobeniusFil_le {B : Type*} [CommRing B] (F : ℤ → AddSubgroup B) (A : Subring B)
    (φ : A →+* A) (r : ℤ) : Subring.frobeniusFil F A φ r ≤ Subring.inducedFil F A r :=
  fun _ hx => AddSubgroup.mem_iInf.1 hx 0

/-- For `φ(x, y) = (y, y)` and `Fil¹ = {(0, y)}`: `I^[1] = 0`, though `Fil¹ ≠ 0` and
`φ⁻¹(Fil¹) ∋ (1, 0)`; every `n ≥ 0` is needed. -/
theorem frobeniusFil_ex : Subring.frobeniusFil exFil ⊤ exPhi 1 = ⊥ := by
  refine le_bot_iff.1 fun x hx => ?_
  have h0 : (x : ℤ × ℤ).1 = 0 := AddSubgroup.mem_iInf.1 hx 0
  have h1 : (x : ℤ × ℤ).2 = 0 := AddSubgroup.mem_iInf.1 hx 1
  exact (AddSubgroup.mem_bot).2 (Subtype.ext (Prod.ext h0 h1))

section ContinuousFunctions

variable (G E : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [Field E]
  [TopologicalSpace E] [IsTopologicalRing E]

/-- `(g f)(h) = f(g⁻¹h)`: left translation. -/
theorem leftTranslation_apply (g h : G) (f : C(G, E)) :
    (letI := ContinuousMap.leftTranslation G E; g • f) h = f (g⁻¹ * h) :=
  rfl

/-- `B^G = E`: `f` is `G`-invariant iff it is constant. -/
theorem leftTranslation_fixed_iff (f : C(G, E)) :
    (letI := ContinuousMap.leftTranslation G E; ∀ g : G, g • f = f) ↔ ∀ h, f h = f 1 := by
  let _inst := ContinuousMap.leftTranslation G E
  constructor
  · intro hf h
    have := congrArg (fun f' : C(G, E) => f' 1) (hf h⁻¹)
    change f ((h⁻¹)⁻¹ * 1) = f 1 at this
    rwa [inv_inv, mul_one] at this
  · intro hf g
    ext h
    change f (g⁻¹ * h) = f h
    rw [hf, hf h]

/-- A continuous character `χ : G → E` lies in `B_alg`: its translates are the `χ(g⁻¹) χ`. -/
theorem mem_translationFinite_of_mul (χ : C(G, E)) (hχ : ∀ g h, χ (g * h) = χ g * χ h) :
    χ ∈ ContinuousMap.translationFinite G E := by
  let _inst := ContinuousMap.leftTranslation G E
  have hle : Submodule.span E (Set.range fun g : G => g • χ) ≤ Submodule.span E {χ} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨χ g⁻¹, ?_⟩
    ext h
    rw [ContinuousMap.smul_apply, smul_eq_mul]
    exact (hχ g⁻¹ h).symm
  exact Submodule.finiteDimensional_of_le hle

/-- The translation action commutes with `E`-scalars: `g (c f) = c (g f)`. -/
theorem leftTranslation_smul_comm (g : G) (c : E) (f : C(G, E)) :
    (letI := ContinuousMap.leftTranslation G E; g • (c • f)) =
      c • (letI := ContinuousMap.leftTranslation G E; g • f) :=
  rfl

/-- `B^G = E`: the `G`-invariant functions are the image of `algebraMap E C(G, E)`. -/
theorem leftTranslation_fixed_iff_mem_range (f : C(G, E)) :
    (letI := ContinuousMap.leftTranslation G E; ∀ g : G, g • f = f) ↔
      f ∈ Set.range (algebraMap E C(G, E)) := by
  rw [leftTranslation_fixed_iff]
  constructor
  · exact fun hf => ⟨f 1, ContinuousMap.ext fun h => (hf h).symm⟩
  · rintro ⟨c, rfl⟩ h
    rfl

/-- For finite `G`, `B_alg = B`. -/
theorem mem_translationFinite_of_finite [Finite G] (f : C(G, E)) :
    f ∈ ContinuousMap.translationFinite G E := by
  let _inst := ContinuousMap.leftTranslation G E
  exact FiniteDimensional.span_of_finite E (Set.finite_range _)

/-- `B_alg` is stable under the translation action: the translates of `g f` are translates of
`f`. -/
theorem smul_mem_translationFinite (g : G) {f : C(G, E)}
    (hf : f ∈ ContinuousMap.translationFinite G E) :
    (letI := ContinuousMap.leftTranslation G E; g • f) ∈ ContinuousMap.translationFinite G E := by
  let _inst := ContinuousMap.leftTranslation G E
  have hle : Submodule.span E (Set.range fun h : G => h • (g • f)) ≤
      Submodule.span E (Set.range fun h : G => h • f) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨h * g, mul_smul h g f⟩
  have : FiniteDimensional E (Submodule.span E (Set.range fun h : G => h • f)) := hf
  exact Submodule.finiteDimensional_of_le hle

end ContinuousFunctions

end PeriodRingClassicalSanity

