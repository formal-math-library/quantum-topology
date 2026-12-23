import Canon.NumberTheory.PAdicHodge.Thickening
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.NumberTheory.Padics.RingHoms

universe u v w u₁ v₁

open CategoryTheory Ideal WittVector
open scoped TensorProduct

noncomputable section

namespace PAdicHodgeThickeningSanity

section Ramification

open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- In characteristic `0` the absolute ramification index `e = v_K(p)` is finite (`p ≠ 0` in
`𝒪_K`), as `e = [K : K_0]` must be. -/
theorem absoluteRamificationIdx_ne_top (D : PAdicFieldData p O) :
    IsDiscreteValuationRing.absoluteRamificationIdx O ≠ ⊤ := by
  have := D.charP_residueField
  have := D.charZero
  unfold IsDiscreteValuationRing.absoluteRamificationIdx
  rw [ringChar.eq (ResidueField O) p, Ne, IsDiscreteValuationRing.addVal_eq_top_iff]
  exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

/-- Unramified case: if `W(k) → 𝒪_K` is surjective then `p` is a uniformiser of `𝒪_K` and
`e = v_K(p) = 1` (`K = K_0`, so `[K : K_0] = 1`). -/
theorem absoluteRamificationIdx_eq_one_of_surjective (D : PAdicFieldData p O)
    (hD : Function.Surjective D.witt) : IsDiscreteValuationRing.absoluteRamificationIdx O = 1 := by
  have := D.charP_residueField
  have := D.perfectField
  unfold IsDiscreteValuationRing.absoluteRamificationIdx
  rw [ringChar.eq (ResidueField O) p]
  refine IsDiscreteValuationRing.addVal_uniformizer
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (le_antisymm (fun a ha ↦ ?_) ?_))
  · obtain ⟨x, rfl⟩ := hD a
    have hx : x ∈ maximalIdeal (WittVector p (ResidueField O)) :=
      (mem_maximalIdeal _).2 fun hu ↦ (mem_maximalIdeal _).1 ha (hu.map D.witt)
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (WittVector.irreducible p),
      mem_span_singleton'] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul, map_natCast]
    exact mem_span_singleton'.2 ⟨_, rfl⟩
  · rw [span_singleton_le_iff_mem, ← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]

end Ramification

section Thickenings

/-- `id : A → A` has zero kernel. -/
theorem ker_algHomId (A : Type u) [CommRing A] : RingHom.ker (AlgHom.id A A) = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).1 fun _ _ h ↦ h

/-- `(A, id)` is an `A`-pro-infinitesimal thickening of `A`. -/
theorem isProInfinitesimalThickening_id (A : Type u) [CommRing A] :
    (AlgHom.id A A).IsProInfinitesimalThickening := by
  refine ⟨fun x ↦ ⟨x, rfl⟩, ?_⟩
  rw [ker_algHomId]
  infer_instance

/-- `fst : ℤ × ℤ → ℤ` is not pro-infinitesimal: its kernel `0 × ℤ` is idempotent, so `ℤ × ℤ` is
not separated for the `ker`-adic topology. -/
theorem not_isProInfinitesimalThickening_fst :
    ¬ (AlgHom.fst ℤ ℤ ℤ).IsProInfinitesimalThickening := by
  rintro ⟨-, h⟩
  have h1 : ((0, 1) : ℤ × ℤ) ∈ RingHom.ker (AlgHom.fst ℤ ℤ ℤ) := by simp [RingHom.mem_ker]
  have hx : ∀ n : ℕ, ((0, 1) : ℤ × ℤ) ∈ RingHom.ker (AlgHom.fst ℤ ℤ ℤ) ^ n := by
    rintro (_ | n)
    · simp
    · simpa [Prod.pow_mk] using Ideal.pow_mem_pow h1 (n + 1)
  have := h.toIsHausdorff.haus ((0, 1) : ℤ × ℤ) fun n ↦ by
    simpa [SModEq.zero, smul_eq_mul, mul_top] using hx n
  simp at this

/-- The diagonal `ZMod 2 → ZMod 2 × ZMod 2` is not a thickening: it is not surjective. -/
theorem not_isProInfinitesimalThickening_diag :
    ¬ ((AlgHom.id ℤ (ZMod 2)).prod (AlgHom.id ℤ (ZMod 2))).IsProInfinitesimalThickening := by
  rintro ⟨h, -⟩
  obtain ⟨x, hx⟩ := h (0, 1)
  have h0 := congrArg Prod.fst hx
  have h1 := congrArg Prod.snd hx
  simp only [AlgHom.prod_apply, AlgHom.coe_id, id_eq] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

/-- `ℤ` is not `2`-adically complete: `2` is not in the Jacobson radical (`1 + 2 = 3`). -/
theorem not_isAdicComplete_two_int : ¬ IsAdicComplete (span {(2 : ℤ)}) ℤ := fun h ↦ by
  have h2 := IsAdicComplete.le_jacobson_bot (span {(2 : ℤ)}) (mem_span_singleton_self 2)
  have h3 := (mem_jacobson_bot.1 h2) 1
  norm_num [Int.isUnit_iff] at h3

/-- Reduction `ℤ → 𝔽_2` is surjective with `ℤ` `(2)`-adically Hausdorff, but it is not
pro-infinitesimal: `ℤ` is not complete. Kills the ⸢Hausdorff only⸣ variant of 1.1.1. -/
theorem not_isProInfinitesimalThickening_intCast :
    ¬ (Int.castRingHom (ZMod 2)).toIntAlgHom.IsProInfinitesimalThickening := by
  rintro ⟨-, h⟩
  have hk : RingHom.ker (Int.castRingHom (ZMod 2)).toIntAlgHom = span {(2 : ℤ)} := by
    ext x
    simp [RingHom.mem_ker, ZMod.intCast_zmod_eq_zero_iff_dvd, mem_span_singleton]
  exact not_isAdicComplete_two_int (hk ▸ h)

/-- `(A, id)` is an infinitesimal thickening of `A` of every order `≤ m`, including `m = 0`. -/
theorem isInfinitesimalThickeningOfOrder_id (A : Type u) [CommRing A] (m : ℕ) :
    (AlgHom.id A A).IsInfinitesimalThickeningOfOrder m :=
  ⟨isProInfinitesimalThickening_id A, by rw [ker_algHomId, Ideal.bot_pow (n := m + 1) (by omega)]⟩

/-- `ZMod 4 → ZMod 2` is not of order `≤ 0`: its kernel `(2)` is nonzero. -/
theorem not_isInfinitesimalThickeningOfOrder_zero_zmod4 :
    ¬ (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toIntAlgHom.IsInfinitesimalThickeningOfOrder 0
    := by
  rintro ⟨-, h⟩
  have h2 : (2 : ZMod 4) ∈
      RingHom.ker (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toIntAlgHom := by
    rw [RingHom.mem_ker]; rfl
  rw [zero_add, pow_one] at h
  rw [h] at h2
  exact absurd ((Submodule.mem_bot _).1 h2) (by decide)

/-- `ZMod 4 → ZMod 2` is of order `≤ 1` with nonzero kernel `(2)`, `(2)² = 0`: `ZMod 4` is
complete for a square-zero ideal. This rules out a variant of 1.1.2 in which the order is
ignored. -/
theorem isInfinitesimalThickeningOfOrder_one_zmod4 :
    (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toIntAlgHom.IsInfinitesimalThickeningOfOrder 1
    := by
  set K := RingHom.ker (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toIntAlgHom
  have hK : K ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro r hr s hs
    rw [RingHom.mem_ker] at hr hs
    rw [Submodule.mem_bot]
    exact (by decide : ∀ r s : ZMod 4, ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2) r = 0 →
      ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2) s = 0 → r * s = 0) r s hr hs
  have h2 (x y : ZMod 4) : x ≡ y [SMOD K ^ 2 • (⊤ : Submodule (ZMod 4) (ZMod 4))] → x = y := by
    rw [hK, Submodule.bot_smul, SModEq.bot]
    exact id
  refine ⟨⟨ZMod.castHom_surjective (by norm_num : 2 ∣ 4), ?_⟩, hK⟩
  refine { haus' x hx := h2 x 0 (hx 2), prec' f hf := ⟨f 2, fun m ↦ ?_⟩ }
  by_cases h : m ≤ 2
  · exact hf h
  · rw [h2 _ _ (hf (by omega : 2 ≤ m))]

variable {A : Type u} {D : Type w} {V : Type v} [CommRing A] [CommRing D] [CommRing V]
  [Algebra A D] [Algebra A V]

/-- For `𝔭 = 0`, formal `𝔭`-adic pro-infinitesimal thickenings are pro-infinitesimal ones. -/
theorem isFormalProInfinitesimalThickening_bot_iff (θ : D →ₐ[A] V) :
    θ.IsFormalProInfinitesimalThickening ⊥ ↔ θ.IsProInfinitesimalThickening := by
  rw [AlgHom.IsFormalProInfinitesimalThickening, Ideal.map_bot]
  exact and_iff_left inferInstance

/-- For `𝔭 = 0`, formal `𝔭`-adic thickenings of order `≤ m` are thickenings of order `≤ m`. -/
theorem isFormalInfinitesimalThickeningOfOrder_bot_iff (m : ℕ) (θ : D →ₐ[A] V) :
    θ.IsFormalInfinitesimalThickeningOfOrder ⊥ m ↔ θ.IsInfinitesimalThickeningOfOrder m := by
  rw [AlgHom.IsFormalInfinitesimalThickeningOfOrder, AlgHom.IsInfinitesimalThickeningOfOrder,
    isFormalProInfinitesimalThickening_bot_iff]

/-- For `𝔭 = A` the `𝔭`-adic topology is indiscrete: a formal `A`-adic thickening is zero. -/
theorem subsingleton_of_isFormalProInfinitesimalThickening_top (θ : D →ₐ[A] V)
    (h : θ.IsFormalProInfinitesimalThickening ⊤) : Subsingleton D := by
  obtain ⟨-, h⟩ := h
  rw [Ideal.map_top] at h
  refine ⟨fun x y ↦ sub_eq_zero.1 (h.toIsHausdorff.haus (x - y) fun n ↦ ?_)⟩
  simp only [SModEq.zero, smul_eq_mul, mul_top, Ideal.top_pow, Submodule.mem_top]

/-- `id : ℤ → ℤ` is pro-infinitesimal but not a formal `(2)`-adic one. Kills the
⸢`𝔭`-adically Hausdorff only⸣ variant of 1.1.3. -/
theorem not_isFormalProInfinitesimalThickening_id_int :
    ¬ (AlgHom.id ℤ ℤ).IsFormalProInfinitesimalThickening (span {(2 : ℤ)}) := by
  rintro ⟨-, h⟩
  rw [Algebra.algebraMap_self, Ideal.map_id] at h
  exact not_isAdicComplete_two_int h

/-- The `ℤ`-thickening `(ℤ_2, θ)` of `𝔽_2`, `θ = PadicInt.toZMod` the reduction mod `2`: the
Witt vectors `W(𝔽_2) = ℤ_2` over the perfect ring `𝔽_2`, Fontaine's `A_inf(𝔽_2/ℤ)`.
Catalogue: nt-def-pro-infinitesimal-thickening-and-its-universal-object. -/
def zp2 : Algebra.Thickening.{0, 0, 0} ℤ (ZMod 2) :=
  { carrier := ℤ_[2], θ := (PadicInt.toZMod (p := 2)).toIntAlgHom }

/-- `(ℤ_2, θ)` is a `ℤ`-pro-infinitesimal thickening of `𝔽_2`: `θ` is onto, `ker θ = (2)` is the
maximal ideal and `ℤ_2` is separated and complete for it. -/
theorem zp2_isProInfinitesimalThickening : zp2.θ.IsProInfinitesimalThickening := by
  refine ⟨ZMod.ringHom_surjective PadicInt.toZMod, ?_⟩
  have h : RingHom.ker zp2.θ = IsLocalRing.maximalIdeal ℤ_[2] := PadicInt.ker_toZMod
  rw [h]
  exact (inferInstance : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[2]) ℤ_[2])

/-- A non-trivial formal thickening: `zp2`, `θ : ℤ_2 = W(𝔽_2) → 𝔽_2`, is a formal
`(2)`-adic `ℤ`-pro-infinitesimal thickening of `𝔽_2` (`ker θ = (2)` is the maximal ideal, and
`ℤ_2` is `2`-adically separated and complete). -/
theorem zp2_isFormalProInfinitesimalThickening :
    zp2.θ.IsFormalProInfinitesimalThickening (span {(2 : ℤ)}) := by
  refine ⟨zp2_isProInfinitesimalThickening, ?_⟩
  change IsAdicComplete ((span {(2 : ℤ)}).map (algebraMap ℤ ℤ_[2])) ℤ_[2]
  have h : span {(2 : ℤ_[2])} = IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Nat.cast_ofNat]
  rw [Ideal.map_span, Set.image_singleton, map_ofNat, h]
  infer_instance

/-- `(V, id)` as a thickening of `V` over `V`. -/
abbrev selfThickening (V : Type u) [CommRing V] : Algebra.Thickening.{u, u, u} V V :=
  { carrier := V, θ := AlgHom.id V V }

/-- `(V, id)` is the universal `V`-pro-infinitesimal thickening of `V`. -/
theorem isUniversal_selfThickening (V : Type u) [CommRing V] :
    (selfThickening V).IsUniversal (·.θ.IsProInfinitesimalThickening) := by
  refine ⟨isProInfinitesimalThickening_id V, fun E _ ↦ ⟨?_⟩⟩
  let f : selfThickening V ⟶ E :=
    (⟨Algebra.ofId V E.carrier, AlgHom.ext fun x ↦ by simp⟩ :
      {f : V →ₐ[V] E.carrier // E.θ.comp f = AlgHom.id V V})
  exact { default := f, uniq := fun g ↦ Subtype.ext (Subsingleton.elim _ _) }

/-- Universal objects are unique up to isomorphism. -/
theorem IsUniversal.nonempty_iso {P : Algebra.Thickening.{u, v, w} A V → Prop}
    {T T' : Algebra.Thickening.{u, v, w} A V} (hT : T.IsUniversal P) (hT' : T'.IsUniversal P) :
    Nonempty (T ≅ T') := by
  obtain ⟨u₁⟩ := hT.2 T' hT'.1
  obtain ⟨u₂⟩ := hT'.2 T hT.1
  obtain ⟨u₃⟩ := hT.2 T hT.1
  obtain ⟨u₄⟩ := hT'.2 T' hT'.1
  exact ⟨Iso.mk default default (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- `(ZMod 2 × ZMod 2, id)` as a thickening of `ZMod 2 × ZMod 2` over `ℤ`. -/
abbrev idThickening : Algebra.Thickening.{0, 0, 0} ℤ (ZMod 2 × ZMod 2) :=
  { carrier := ZMod 2 × ZMod 2, θ := AlgHom.id ℤ _ }

/-- `(ZMod 2 × ZMod 2, (a, b) ↦ (a, a))` as a thickening of `ZMod 2 × ZMod 2` over `ℤ`. -/
abbrev diagThickening : Algebra.Thickening.{0, 0, 0} ℤ (ZMod 2 × ZMod 2) :=
  { carrier := ZMod 2 × ZMod 2, θ := (AlgHom.fst ℤ _ _).prod (AlgHom.fst ℤ _ _) }

/-- Morphisms commute with the structure maps: there is none from `(V, id)` to `(V, diag)`,
though the identity is an algebra map. -/
theorem isEmpty_hom_idThickening_diagThickening : IsEmpty (idThickening ⟶ diagThickening) :=
  ⟨fun f ↦ by
    have h := congrArg (fun g ↦ g ((0, 1) : ZMod 2 × ZMod 2))
      (Subtype.property (f : {g : ZMod 2 × ZMod 2 →ₐ[ℤ] ZMod 2 × ZMod 2 //
        diagThickening.θ.comp g = idThickening.θ}))
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    simp only [AlgHom.comp_apply, AlgHom.prod_apply, AlgHom.fst_apply, AlgHom.coe_id, id_eq]
      at h0 h1
    exact zero_ne_one (h0.symm.trans h1)⟩

end Thickenings

section Ainf

variable (A : Type u) (V : Type v) [CommRing A] [CommRing V] [Algebra A V] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (span {(p : V)}) V]

/-- `θ_A(1 ⊗ [x]) = x^{(0)} = x♯`: `θ` sends a Teichmüller lift to its untilt. -/
theorem fontaineThetaBaseChange_one_tmul_teichmuller (x : PreTilt V p) :
    fontaineThetaBaseChange A V p (1 ⊗ₜ teichmuller p x) = x.untilt := by
  simp [fontaineThetaBaseChange]

/-- `θ_A(a ⊗ 1) = a · 1`: `θ_A` is `A`-linear, extending the structure map `A → V`. -/
theorem fontaineThetaBaseChange_tmul_one (a : A) :
    fontaineThetaBaseChange A V p (a ⊗ₜ 1) = algebraMap A V a := by
  simp [fontaineThetaBaseChange, Algebra.smul_def]

/-- `θ_A` is surjective when Frobenius is surjective on `V/pV`. -/
theorem fontaineThetaBaseChange_surjective (hF : Function.Surjective (frobenius (ModP V p) p)) :
    Function.Surjective (fontaineThetaBaseChange A V p) := fun v ↦ by
  obtain ⟨x, rfl⟩ := surjective_fontaineTheta hF v
  exact ⟨1 ⊗ₜ x, by simp [fontaineThetaBaseChange]⟩

/-- The ideal of definition of `A_inf(V/A)` contains `p`. -/
theorem span_p_le_idealOfDefinition :
    span {(p : A ⊗[ℤ] Ainf V p)} ≤ RelativeAinf.idealOfDefinition A V p :=
  le_sup_left

/-- The ideal of definition of `A_inf(V/A)` contains `ker θ_A`. -/
theorem ker_le_idealOfDefinition :
    RingHom.ker (fontaineThetaBaseChange A V p) ≤ RelativeAinf.idealOfDefinition A V p :=
  le_sup_right

/-- `θ` on `A_inf(V/A)` extends `θ_A` along `A ⊗ W(R_V) → A_inf(V/A)`. -/
theorem theta_of (x : A ⊗[ℤ] Ainf V p) :
    RelativeAinf.theta A V p (AdicCompletion.of _ _ x) = fontaineThetaBaseChange A V p x := by
  refine congrFun (IsHausdorff.funext' (span {(p : V)})
    (f := fun x ↦ RelativeAinf.theta A V p (AdicCompletion.of _ _ x))
    (g := fontaineThetaBaseChange A V p) fun n y ↦ ?_) x
  simp only [RelativeAinf.theta, RelativeAinf.thetaAlgHom, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  generalize_proofs
  rw [IsAdicComplete.mk_liftAlgHom]
  all_goals first | assumption | simp

/-- The `A`-algebra map `θ` of the thickening `(A_inf(V/A), θ)` extends `θ_A`: on the image of
`a ⊗ w` it is `a θ(w)`. -/
theorem thickening_θ_of (x : A ⊗[ℤ] Ainf V p) :
    (RelativeAinf.thickening A V p).θ (AdicCompletion.of _ _ x) =
      fontaineThetaBaseChange A V p x :=
  theta_of A V p x

/-- `Fil^0 A_inf = A_inf`. -/
theorem fil_zero : RelativeAinf.fil A V p 0 = ⊤ := by
  rw [RelativeAinf.fil, pow_zero, Ideal.one_eq_top]

/-- `Fil^1 A_inf = ker θ`. -/
theorem fil_one : RelativeAinf.fil A V p 1 = RingHom.ker (RelativeAinf.theta A V p) := by
  rw [RelativeAinf.fil, pow_one]

/-- `A_inf^(0) = A_inf / ker θ`: the kernel of `A_inf → A_inf^(0)` is `ker θ`. -/
theorem ker_mk_truncation_zero :
    RingHom.ker (Ideal.Quotient.mk _ : RelativeAinf A V p →+* RelativeAinf.truncation A V p 0) =
      RingHom.ker (RelativeAinf.theta A V p) := by
  rw [Ideal.mk_ker, RelativeAinf.fil]
  exact pow_one _

/-- `θ : A_inf^(m) → V` has kernel of order `≤ m`: `(ker θ)^(m+1) = 0` in `A_inf^(m)`. -/
theorem ker_truncationTheta_pow (m : ℕ) :
    RingHom.ker (RelativeAinf.truncationTheta A V p m) ^ (m + 1) = ⊥ := by
  have h : RingHom.ker (RelativeAinf.truncationTheta A V p m) =
      (RingHom.ker (RelativeAinf.theta A V p)).map (Ideal.Quotient.mk _) :=
    Ideal.ker_quotient_lift (RelativeAinf.thetaAlgHom A V p).toRingHom _
  rw [h, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _

/-- `θ : A_inf^(0) → V` is injective: the thickening `A_inf^(0)` is `V` itself. -/
theorem ker_truncationThickening_zero :
    RingHom.ker (RelativeAinf.truncationThickening A V p 0).θ = ⊥ :=
  (pow_one _).symm.trans (ker_truncationTheta_pow A V p 0)

end Ainf

section Sheaf

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {A : Type u} [CommRing A]

/-- `id : O → O` is an infinitesimal thickening of every order `≤ m`, including `m = 0`. -/
theorem isInfinitesimalThickeningOfOrder_sheafId (O : Sheaf J (CommAlgCat.{w} A)) (m : ℕ) :
    Sheaf.IsInfinitesimalThickeningOfOrder m (𝟙 O) := by
  refine ⟨inferInstance, fun U ↦ ?_⟩
  have : RingHom.ker ((𝟙 O : O ⟶ O).hom.app U).hom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).1 fun _ _ h ↦ h
  rw [this, Ideal.bot_pow (n := m + 1) (by omega)]

/-- The universal infinitesimal thickening sheaf is unique up to isomorphism. -/
theorem universalInfinitesimalThickening_nonempty_iso {O : Sheaf J (CommAlgCat.{w} A)} {m : ℕ}
    (T T' : Sheaf.UniversalInfinitesimalThickening O m) : Nonempty (T.sheaf ≅ T'.sheaf) := by
  obtain ⟨f, hf, -⟩ := T.universal T'.sheaf T'.θ T'.isThickening
  obtain ⟨g, hg, -⟩ := T'.universal T.sheaf T.θ T.isThickening
  obtain ⟨e, -, h⟩ := T.universal T.sheaf T.θ T.isThickening
  obtain ⟨e', -, h'⟩ := T'.universal T'.sheaf T'.θ T'.isThickening
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · exact (h _ (show (f ≫ g) ≫ T.θ = T.θ by rw [Category.assoc, hg, hf])).trans
      (h _ (Category.id_comp _)).symm
  · exact (h' _ (show (g ≫ f) ≫ T'.θ = T'.θ by rw [Category.assoc, hf, hg])).trans
      (h' _ (Category.id_comp _)).symm

/-- The sheaf with sections `R` on the one-object site `Discrete PUnit` with the trivial topology
`⊥` (every presheaf is a sheaf). -/
abbrev pointSheaf (R : Type) [CommRing R] :
    Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{1})) (CommAlgCat.{0} ℤ) :=
  ⟨(Functor.const _).obj (CommAlgCat.of ℤ R), Presheaf.isSheaf_bot _⟩

/-- Morphisms of `ℤ`-algebras out of `ZMod n` are unique. -/
theorem commAlgCat_hom_zmod_ext {n : ℕ} {X : CommAlgCat.{0} ℤ}
    (f g : CommAlgCat.of ℤ (ZMod n) ⟶ X) : f = g :=
  CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective (Subsingleton.elim _ _))

/-- The reduction `ZMod 4 → ZMod 2` on sections, as a map of point sheaves. -/
def pointSheafReduction : pointSheaf (ZMod 4) ⟶ pointSheaf (ZMod 2) :=
  ObjectProperty.homMk ((Functor.const _).map
    (CommAlgCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toIntAlgHom))

/-- `ZMod 4 → ZMod 2` is an infinitesimal thickening of order `≤ 1` of point sheaves. -/
theorem isInfinitesimalThickeningOfOrder_pointSheafReduction :
    Sheaf.IsInfinitesimalThickeningOfOrder 1 pointSheafReduction := by
  refine ⟨Presheaf.isLocallySurjective_of_surjective _ _ fun _ ↦
    ZMod.castHom_surjective (by norm_num : 2 ∣ 4), fun _ ↦ ?_⟩
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro r hr s hs
  rw [RingHom.mem_ker] at hr hs
  rw [Submodule.mem_bot]
  exact (by decide : ∀ r s : ZMod 4, ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2) r = 0 →
    ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2) s = 0 → r * s = 0) r s hr hs

/-- Any `ℤ`-algebra `R` whose `2` lies in an ideal of square zero has `4 = 0`. -/
theorem four_eq_zero_of_two_mem {R : Type} [CommRing R] {I : Ideal R} (hI : I ^ 2 = ⊥)
    (h2 : (2 : R) ∈ I) : ((4 : ℕ) : R) = 0 := by
  have h := Ideal.pow_mem_pow h2 2
  rw [hI, Submodule.mem_bot] at h
  norm_num at h ⊢
  exact h

/-- `θ : ZMod 4 → ZMod 2` on the one-object site with the trivial topology `⊥` is the universal
infinitesimal thickening of order `≤ 1` of the point sheaf `ZMod 2` of `ℤ`-algebras (Fontaine's
`A_inf(𝔽_2/ℤ)/Fil² = ℤ_2/4`): the sheaf layer is vacuous, so this is the degenerate witness.
Catalogue: nt-con-sheafified-universal-infinitesimal-thickenings-on-the-syntom. -/
def pointUniversal :
    Sheaf.UniversalInfinitesimalThickening (pointSheaf (ZMod 2)) 1 where
  sheaf := pointSheaf (ZMod 4)
  θ := pointSheafReduction
  isThickening := isInfinitesimalThickeningOfOrder_pointSheafReduction
  universal G θG hG := by
    have h4 (U) : ((4 : ℕ) : G.obj.obj U) = 0 :=
      four_eq_zero_of_two_mem (hG.2 U) (by rw [RingHom.mem_ker, map_ofNat]; rfl)
    let f : pointSheaf (ZMod 4) ⟶ G := ObjectProperty.homMk
      { app U := CommAlgCat.ofHom
          { ZMod.castHom (ringChar.dvd (h4 U)) (G.obj.obj U) with commutes' _ := by simp }
        naturality _ _ _ := commAlgCat_hom_zmod_ext _ _ }
    refine ⟨f, Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ commAlgCat_hom_zmod_ext _ _)),
      fun g _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ commAlgCat_hom_zmod_ext _ _))⟩

/-- The diagonal `ZMod 2 → ZMod 2 × ZMod 2` on sections, as a map of point sheaves. -/
def pointSheafDiag : pointSheaf (ZMod 2) ⟶ pointSheaf (ZMod 2 × ZMod 2) :=
  ObjectProperty.homMk ((Functor.const _).map
    (CommAlgCat.ofHom ((AlgHom.id ℤ (ZMod 2)).prod (AlgHom.id ℤ (ZMod 2)))))

/-- The diagonal `ZMod 2 → ZMod 2 × ZMod 2` of point sheaves on the site with the trivial topology
`⊥` is not locally surjective (`(0, 1)` is not in the image, and the only covering sieve is `⊤`),
so it is not an infinitesimal thickening of any order. -/
theorem not_isInfinitesimalThickeningOfOrder_pointSheafDiag (m : ℕ) :
    ¬ Sheaf.IsInfinitesimalThickeningOfOrder m pointSheafDiag := by
  rintro ⟨h, -⟩
  have hs := Presheaf.imageSieve_mem ⊥ pointSheafDiag.hom (U := Opposite.op ⟨⟨⟩⟩)
    (((0, 1) : ZMod 2 × ZMod 2) :
      ToType ((pointSheaf (ZMod 2 × ZMod 2)).obj.obj (Opposite.op ⟨⟨⟩⟩)))
  rw [GrothendieckTopology.bot_covering] at hs
  obtain ⟨t, ht⟩ : Presheaf.imageSieve pointSheafDiag.hom
      (((0, 1) : ZMod 2 × ZMod 2) :
        ToType ((pointSheaf (ZMod 2 × ZMod 2)).obj.obj (Opposite.op ⟨⟨⟩⟩))) (𝟙 _) := by
    rw [hs]; trivial
  have h0 := congrArg Prod.fst ht
  have h1 := congrArg Prod.snd ht
  change (t : ZMod 2) = 0 at h0
  change (t : ZMod 2) = 1 at h1
  exact zero_ne_one (α := ZMod 2) (h0.symm.trans h1)

end Sheaf

section ConstSheaf

open TopologicalSpace

open Classical in
/-- The characteristic of the sections over `U` of the constant sheaf `ℤ/n`: `1` on `∅`. -/
def level {X : Type} [TopologicalSpace X] (n : ℕ) (U : Opens X) : ℕ :=
  if U = ⊥ then 1 else n

variable {X : Type} [TopologicalSpace X]

theorem level_bot (n : ℕ) : level n (⊥ : Opens X) = 1 := by
  simp [level]

theorem level_of_ne_bot (n : ℕ) {U : Opens X} (h : U ≠ ⊥) : level n U = n := by
  simp [level, h]

theorem level_dvd_of_le (n : ℕ) {U V : Opens X} (h : V ≤ U) : level n V ∣ level n U := by
  by_cases hV : V = ⊥
  · rw [hV, level_bot]; exact one_dvd _
  · rw [level_of_ne_bot n hV, level_of_ne_bot n fun hU ↦ hV (le_bot_iff.1 (hU ▸ h))]

theorem level_dvd_level (U : Opens X) : level 2 U ∣ level 4 U := by
  by_cases hU : U = ⊥
  · simp [hU, level_bot]
  · rw [level_of_ne_bot 2 hU, level_of_ne_bot 4 hU]; norm_num

theorem level_four (U : Opens X) : level 4 U = level 2 U ^ 2 := by
  by_cases hU : U = ⊥
  · simp [hU, level_bot]
  · rw [level_of_ne_bot 2 hU, level_of_ne_bot 4 hU]; norm_num

theorem level_two (U : Opens X) : level 2 U = 1 ∨ level 2 U = 2 := by
  by_cases hU : U = ⊥
  · exact .inl (by rw [hU, level_bot])
  · exact .inr (level_of_ne_bot 2 hU)

theorem level_dvd_of_ne_bot (n : ℕ) (U : Opens X) {V : Opens X} (hV : V ≠ ⊥) :
    level n U ∣ level n V := by
  by_cases hU : U = ⊥
  · rw [hU, level_bot]; exact one_dvd _
  · rw [level_of_ne_bot n hU, level_of_ne_bot n hV]

/-- The presheaf `U ↦ ℤ/n` (`0` on `∅`) of `ℤ`-algebras on `X`. -/
def constPresheaf (n : ℕ) : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} ℤ where
  obj U := CommAlgCat.of ℤ (ZMod (level n U.unop))
  map f := CommAlgCat.ofHom
    (ZMod.castHom (level_dvd_of_le n f.unop.le) (ZMod (level n _))).toIntAlgHom
  map_id _ := commAlgCat_hom_zmod_ext _ _
  map_comp _ _ := commAlgCat_hom_zmod_ext _ _

theorem subsingleton_constPresheaf_bot (n : ℕ) :
    Subsingleton ((constPresheaf n).obj (Opposite.op (⊥ : Opens X))) := by
  change Subsingleton (ZMod (level n (⊥ : Opens X)))
  rw [level_bot]
  infer_instance

/-- Maps into the zero ring are unique. -/
theorem commAlgCat_hom_ext_of_subsingleton {E Y : CommAlgCat.{0} ℤ} [Subsingleton Y]
    (f g : E ⟶ Y) : f = g :=
  CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)

/-- The unique map into the zero ring. -/
def toSubsingleton (E Y : CommAlgCat.{0} ℤ) [Subsingleton Y] : E ⟶ Y :=
  CommAlgCat.ofHom
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' _ _ := Subsingleton.elim _ _
      map_zero' := rfl
      map_add' _ _ := Subsingleton.elim _ _
      commutes' _ := Subsingleton.elim _ _ }

/-- Maps out of the sections of `ℤ/n` are unique. -/
theorem constPresheaf_hom_ext {n : ℕ} {U : (Opens X)ᵒᵖ} {Y : CommAlgCat.{0} ℤ}
    (f g : (constPresheaf n).obj U ⟶ Y) : f = g :=
  commAlgCat_hom_zmod_ext f g

/-- On an irreducible space the presheaf `U ↦ ℤ/n` (`0` on `∅`) is a sheaf: a covering of a
nonempty `U` has a nonempty member `V`, any two nonempty members meet, and restriction between
nonempty opens is the identity of `ℤ/n`. -/
theorem isSheaf_constPresheaf [PreirreducibleSpace X] (n : ℕ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (constPresheaf n) := by
  intro E U S hS x hx
  by_cases hU : U = ⊥
  · subst hU
    have := subsingleton_constPresheaf_bot (X := X) n
    refine ⟨toSubsingleton _ _, fun V f _ ↦ ?_, fun t _ ↦ commAlgCat_hom_ext_of_subsingleton _ _⟩
    obtain rfl : V = ⊥ := le_bot_iff.1 f.le
    exact commAlgCat_hom_ext_of_subsingleton _ _
  obtain ⟨p, hp⟩ := (Opens.ne_bot_iff_nonempty U).1 hU
  obtain ⟨V, f, hf, hpV⟩ := hS p hp
  have hV : V ≠ ⊥ := (Opens.ne_bot_iff_nonempty V).2 ⟨p, hpV⟩
  let c : (constPresheaf n).obj (Opposite.op V) ⟶ (constPresheaf n).obj (Opposite.op U) :=
    CommAlgCat.ofHom (ZMod.castHom (level_dvd_of_ne_bot n U hV) (ZMod (level n U))).toIntAlgHom
  refine ⟨x f hf ≫ c, fun W g hg ↦ ?_, fun t ht ↦ ?_⟩
  · change x f hf ≫ c ≫ (constPresheaf n).map g.op = x g hg
    by_cases hW : W = ⊥
    · subst hW
      have := subsingleton_constPresheaf_bot (X := X) n
      exact commAlgCat_hom_ext_of_subsingleton _ _
    have hVW : V ⊓ W ≠ ⊥ := by
      rw [Opens.ne_bot_iff_nonempty]
      exact nonempty_preirreducible_inter V.isOpen W.isOpen
        ((Opens.ne_bot_iff_nonempty V).1 hV) ((Opens.ne_bot_iff_nonempty W).1 hW)
    let i : V ⊓ W ⟶ V := homOfLE inf_le_left
    let j : V ⊓ W ⟶ W := homOfLE inf_le_right
    have hm : x f hf ≫ (constPresheaf n).map i.op = x g hg ≫ (constPresheaf n).map j.op :=
      hx i j hf hg (Subsingleton.elim _ _)
    let d : (constPresheaf n).obj (Opposite.op (V ⊓ W)) ⟶ (constPresheaf n).obj (Opposite.op W) :=
      CommAlgCat.ofHom
        (ZMod.castHom (level_dvd_of_ne_bot n W hVW) (ZMod (level n W))).toIntAlgHom
    calc x f hf ≫ c ≫ (constPresheaf n).map g.op = x f hf ≫ (constPresheaf n).map i.op ≫ d := by
          rw [constPresheaf_hom_ext (c ≫ _) (_ ≫ d)]
      _ = x g hg ≫ (constPresheaf n).map j.op ≫ d := by
          rw [← Category.assoc, hm, Category.assoc]
      _ = x g hg := by rw [constPresheaf_hom_ext (_ ≫ d) (𝟙 _), Category.comp_id]
  · have h : t ≫ (constPresheaf n).map f.op = x f hf := ht f hf
    calc t = t ≫ (constPresheaf n).map f.op ≫ c := by
          rw [constPresheaf_hom_ext (_ ≫ c) (𝟙 _), Category.comp_id]
      _ = x f hf ≫ c := by rw [← Category.assoc, h]

variable (X) in
/-- The constant sheaf `ℤ/n` of `ℤ`-algebras on an irreducible space `X`. -/
def constSheaf [PreirreducibleSpace X] (n : ℕ) :
    Sheaf (Opens.grothendieckTopology X) (CommAlgCat.{0} ℤ) :=
  ⟨constPresheaf n, isSheaf_constPresheaf n⟩

variable [PreirreducibleSpace X]

/-- The reduction `ℤ/4 → ℤ/2` of constant sheaves. -/
def constReduction : constSheaf X 4 ⟶ constSheaf X 2 :=
  ObjectProperty.homMk
    { app U := CommAlgCat.ofHom
        (ZMod.castHom (level_dvd_level U.unop) (ZMod (level 2 U.unop))).toIntAlgHom
      naturality _ _ _ := constPresheaf_hom_ext _ _ }

theorem sq_zero_aux (a b : ℕ) (h : b ∣ a) (hab : a = b ^ 2) (hb : b = 1 ∨ b = 2)
    (r s : ZMod a) (hr : ZMod.castHom h (ZMod b) r = 0) (hs : ZMod.castHom h (ZMod b) s = 0) :
    r * s = 0 := by
  rcases hb with rfl | rfl <;> norm_num at hab <;> subst hab <;> decide +revert

/-- `ℤ/4 → ℤ/2` is an infinitesimal thickening of order `≤ 1` of constant sheaves. -/
theorem isInfinitesimalThickeningOfOrder_constReduction :
    Sheaf.IsInfinitesimalThickeningOfOrder 1 (constReduction (X := X)) := by
  refine ⟨Presheaf.isLocallySurjective_of_surjective _ _ fun _ ↦
    ZMod.ringHom_surjective _, fun U ↦ ?_⟩
  rw [eq_bot_iff, one_add_one_eq_two, pow_two, Ideal.mul_le]
  intro r hr s hs
  rw [RingHom.mem_ker] at hr hs
  rw [Submodule.mem_bot]
  exact sq_zero_aux _ _ (level_dvd_level _) (level_four U.unop) (level_two U.unop) r s hr hs

/-- `θ : ℤ/4 → 𝔽_2` is the universal `ℤ`-infinitesimal thickening of order `≤ 1` of the constant
sheaf `𝔽_2` on an irreducible space: a thickening `G → 𝔽_2` of order `≤ 1` has `2² = 0` on every
open, so `ℤ/4 → G` exists and is unique. -/
def constUniversal : Sheaf.UniversalInfinitesimalThickening (constSheaf X 2) 1 where
  sheaf := constSheaf X 4
  θ := constReduction
  isThickening := isInfinitesimalThickeningOfOrder_constReduction
  universal G θG hG := by
    have h4 (U : (Opens X)ᵒᵖ) : ((level 4 U.unop : ℕ) : G.obj.obj U) = 0 := by
      have h2 : ((level 2 U.unop : ℕ) : G.obj.obj U) ∈ RingHom.ker (θG.hom.app U).hom := by
        rw [RingHom.mem_ker, map_natCast]
        exact ZMod.natCast_self _
      have h := Ideal.pow_mem_pow h2 (1 + 1)
      rw [hG.2 U, Submodule.mem_bot, pow_succ, pow_one] at h
      rw [level_four, Nat.cast_pow, pow_two]
      exact h
    let f : constSheaf X 4 ⟶ G := ObjectProperty.homMk
      { app U := CommAlgCat.ofHom
          { ZMod.castHom (ringChar.dvd (h4 U)) (G.obj.obj U) with commutes' _ := by simp }
        naturality _ _ _ := constPresheaf_hom_ext _ _ }
    refine ⟨f, Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ constPresheaf_hom_ext _ _)),
      fun g _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ constPresheaf_hom_ext _ _))⟩

end ConstSheaf

/-- The universal `ℤ`-infinitesimal thickening of order `≤ 1` of the constant sheaf `𝔽_2` of
`ℤ`-algebras on the Zariski site of `Spec ℤ` (irreducible, `ℤ` a domain): the constant sheaf
`ℤ/4 = A_inf(𝔽_2/ℤ)/Fil²` with `θ` the reduction mod `2` (Fontaine, Remark 1.2.4(f), on the
Zariski instead of the syntomic site).
Catalogue: nt-con-sheafified-universal-infinitesimal-thickenings-on-the-syntom. -/
def specZUniv :
    Sheaf.UniversalInfinitesimalThickening (constSheaf (PrimeSpectrum ℤ) 2) 1 :=
  constUniversal

section FnSheaf

open Opposite TopologicalSpace

variable {X : Type} [TopologicalSpace X]

/-- The presheaf `U ↦ (U → ℤ/n)` of `ℤ`-algebras on `X` (all functions on the points of `U`),
with restriction of functions as restriction maps. -/
def fnPresheaf (n : ℕ) : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} ℤ where
  obj U := CommAlgCat.of ℤ (U.unop → ZMod n)
  map f := CommAlgCat.ofHom
    (AlgHom.pi fun x ↦ Pi.evalAlgHom ℤ (fun _ ↦ ZMod n) ⟨x.1, f.unop.le x.2⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `U ↦ (U → ℤ/n)` is a sheaf: a compatible family of maps `E → (V → ℤ/n)` on a cover of `U`
glues pointwise. -/
theorem isSheaf_fnPresheaf (n : ℕ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (fnPresheaf n) := by
  intro E U S hS x hx
  choose V f hf hV using hS
  have key (W : Opens X) (g : W ⟶ U) (hg : S g) (e : E) (q : X) (hq : q ∈ W) :
      (x g hg).hom e ⟨q, hq⟩ = (x (f q (g.le hq)) (hf q (g.le hq))).hom e ⟨q, hV q (g.le hq)⟩ :=
    congrArg (fun φ : E ⟶ (fnPresheaf n).obj (op (W ⊓ V q (g.le hq))) ↦
        φ.hom e ⟨q, hq, hV q (g.le hq)⟩)
      (hx (homOfLE inf_le_left) (homOfLE inf_le_right) hg (hf q (g.le hq))
        (Subsingleton.elim _ _))
  refine ⟨CommAlgCat.ofHom (AlgHom.pi fun q ↦ (Pi.evalAlgHom ℤ (fun _ ↦ ZMod n)
      ⟨q.1, hV q.1 q.2⟩).comp (x (f q.1 q.2) (hf q.1 q.2)).hom), fun W g hg ↦ ?_, fun t ht ↦ ?_⟩
  · exact CommAlgCat.hom_ext (AlgHom.ext fun e ↦ funext fun q ↦ (key W g hg e q.1 q.2).symm)
  · refine CommAlgCat.hom_ext (AlgHom.ext fun e ↦ funext fun q ↦ ?_)
    exact congrArg (fun φ : E ⟶ (fnPresheaf n).obj (op (V q.1 q.2)) ↦ φ.hom e ⟨q.1, hV q.1 q.2⟩)
      (ht (f q.1 q.2) (hf q.1 q.2))

variable (X) in
/-- The sheaf `U ↦ (U → ℤ/n)` of `ℤ`-algebras on `X`. -/
def fnSheaf (n : ℕ) : Sheaf (Opens.grothendieckTopology X) (CommAlgCat.{0} ℤ) :=
  ⟨fnPresheaf n, isSheaf_fnPresheaf n⟩

/-- Maps out of the `ℤ/n`-valued functions on a subsingleton are unique. -/
theorem fn_hom_ext {S : Type} [Subsingleton S] {n : ℕ} [NeZero n] {Y : CommAlgCat.{0} ℤ}
    (f g : CommAlgCat.of ℤ (S → ZMod n) ⟶ Y) : f = g := by
  classical
  ext a
  have ha : a = (((if h : Nonempty S then (a h.some).val else 0 : ℕ)) : S → ZMod n) := by
    funext s
    have hS : Nonempty S := ⟨s⟩
    simp [hS, ← Subsingleton.elim s hS.some]
  rw [ha, map_natCast, map_natCast]

/-- The pointwise reduction `(U → ℤ/4) → (U → 𝔽_2)`. -/
def fnReduction : fnSheaf X 4 ⟶ fnSheaf X 2 :=
  ObjectProperty.homMk
    { app U := CommAlgCat.ofHom
        ((ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toIntAlgHom.compLeft U.unop)
      naturality _ _ _ := rfl }

/-- `(U → ℤ/4) → (U → 𝔽_2)` is an infinitesimal thickening of order `≤ 1` of sheaves. -/
theorem isInfinitesimalThickeningOfOrder_fnReduction :
    Sheaf.IsInfinitesimalThickeningOfOrder 1 (fnReduction (X := X)) := by
  refine ⟨Presheaf.isLocallySurjective_of_surjective _ _ fun _ ↦
    (ZMod.castHom_surjective (by norm_num : 2 ∣ 4)).comp_left, fun U ↦ ?_⟩
  rw [eq_bot_iff, one_add_one_eq_two, pow_two, Ideal.mul_le]
  intro r hr s hs
  rw [RingHom.mem_ker] at hr hs
  rw [Submodule.mem_bot]
  funext q
  exact (by decide : ∀ r s : ZMod 4, ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2) r = 0 →
    ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2) s = 0 → r * s = 0) _ _
    (congrFun hr q) (congrFun hs q)

variable [DiscreteTopology X]

/-- The open singleton `{x}` of a discrete space. -/
def pt (x : X) : Opens X := ⟨{x}, isOpen_discrete _⟩

instance (x : X) : Subsingleton (pt x) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩

theorem pt_le {U : Opens X} (x : U) : pt (x : X) ≤ U := Set.singleton_subset_iff.2 x.2

/-- A sheaf on a discrete space glues (uniquely) over the cover of `U` by its points. -/
theorem sheaf_glue (G : Sheaf (Opens.grothendieckTopology X) (CommAlgCat.{0} ℤ))
    (E : CommAlgCat.{0} ℤ) (U : Opens X) (c : ∀ x : U, E ⟶ G.obj.obj (op (pt (x : X)))) :
    ∃! t : E ⟶ G.obj.obj (op U), ∀ x : U, t ≫ G.obj.map (homOfLE (pt_le x)).op = c x := by
  have hS : Sieve.generate (Presieve.ofArrows (fun x : U ↦ pt (x : X)) fun x ↦ homOfLE (pt_le x))
      ∈ Opens.grothendieckTopology X U := fun x hx ↦
    ⟨pt x, homOfLE (pt_le ⟨x, hx⟩), Sieve.le_generate _ _ _
      (Presieve.ofArrows.mk (⟨x, hx⟩ : U)), rfl⟩
  have h := (Presieve.isSheafFor_iff_generate _).2 (G.property E _ hS)
  refine (Presieve.isSheafFor_arrows_iff _ _).1 h c fun x y W gx gy _ ↦ ?_
  by_cases hxy : (x : X) = y
  · obtain rfl := Subtype.ext hxy
    rw [Subsingleton.elim gx gy]
  · have hW : W = ⊥ := le_bot_iff.1 fun q hq ↦ by
      have h1 : q = x := leOfHom gx hq
      have h2 : q = y := leOfHom gy hq
      exact absurd (h1.symm.trans h2) hxy
    subst hW
    exact (G.property E ⊥ fun _ h ↦ by simp at h).isSeparatedFor.ext fun _ _ h ↦ by simp at h

/-- Two maps into `G(U)` agree once they agree at every point of `U`. -/
theorem sheaf_hom_ext (G : Sheaf (Opens.grothendieckTopology X) (CommAlgCat.{0} ℤ))
    {E : CommAlgCat.{0} ℤ} {U : Opens X} {t₁ t₂ : E ⟶ G.obj.obj (op U)}
    (h : ∀ x : U,
      t₁ ≫ G.obj.map (homOfLE (pt_le x)).op = t₂ ≫ G.obj.map (homOfLE (pt_le x)).op) :
    t₁ = t₂ :=
  (sheaf_glue G E U _).unique h fun _ ↦ rfl

/-- On a discrete space, `θ : (U ↦ (U → ℤ/4)) → (U ↦ (U → 𝔽_2))` is the universal
`ℤ`-infinitesimal thickening of order `≤ 1` of the sheaf `U ↦ (U → 𝔽_2)`. A thickening
`θG : G → (U ↦ (U → 𝔽_2))` of order `≤ 1` has `4 = 0` on every open; the maps
`({x} → ℤ/4) = ℤ/4 → G({x})` glue over the points of each `U` by the sheaf condition of `G`; and
maps out of `ℤ/4` are unique. -/
def fnUniversal : Sheaf.UniversalInfinitesimalThickening (fnSheaf X 2) 1 where
  sheaf := fnSheaf X 4
  θ := fnReduction
  isThickening := isInfinitesimalThickeningOfOrder_fnReduction
  universal G θG hG := by
    have h4 (U : (Opens X)ᵒᵖ) : ((4 : ℕ) : G.obj.obj U) = 0 :=
      four_eq_zero_of_two_mem (hG.2 U) (by rw [RingHom.mem_ker, map_ofNat]; funext; rfl)
    let φ (x : X) : (fnSheaf X 4).obj.obj (op (pt x)) ⟶ G.obj.obj (op (pt x)) :=
      CommAlgCat.ofHom (AlgHom.comp
        { ZMod.castHom (ringChar.dvd (h4 _)) (G.obj.obj (op (pt x))) with
          commutes' _ := by simp }
        (Pi.evalAlgHom ℤ (fun _ ↦ ZMod 4) ⟨x, rfl⟩))
    choose F hF hFu using fun U : Opens X ↦ sheaf_glue G ((fnSheaf X 4).obj.obj (op U)) U
      fun x ↦ (fnSheaf X 4).obj.map (homOfLE (pt_le x)).op ≫ φ x
    let f : fnSheaf X 4 ⟶ G := ObjectProperty.homMk
      { app U := F U.unop
        naturality U V g := sheaf_hom_ext G fun x ↦ by
          rw [Category.assoc, hF V.unop x, Category.assoc, ← G.obj.map_comp,
            show g ≫ (homOfLE (pt_le x)).op =
              (homOfLE (pt_le (⟨x, g.unop.le x.2⟩ : U.unop))).op from rfl,
            hF U.unop, ← Category.assoc, ← Functor.map_comp]
          rfl }
    refine ⟨f, Sheaf.hom_ext (NatTrans.ext (funext fun U ↦
      sheaf_hom_ext (fnSheaf X 2) fun x ↦ ?_)),
      fun g _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ hFu U.unop _ fun x ↦ ?_))⟩
    · change (F U.unop ≫ θG.hom.app U) ≫ _ = _
      rw [Category.assoc, ← θG.hom.naturality, ← Category.assoc, hF, Category.assoc,
        ← fnReduction.hom.naturality]
      congr 1
      exact fn_hom_ext _ _
    · rw [← g.hom.naturality]
      congr 1
      exact fn_hom_ext _ _

/-- The universal `ℤ`-infinitesimal thickening of order `≤ 1` of the sheaf `U ↦ (U → 𝔽_2)` on the
discrete two-point space `Bool`: `U ↦ (U → ℤ/4)` with `θ` the pointwise reduction mod `2`.
Restriction from `Bool` to `{b}` is the projection `(ℤ/n)² → ℤ/n`, neither zero nor the identity.
Catalogue: nt-con-sheafified-universal-infinitesimal-thickenings-on-the-syntom. -/
def boolUniv : Sheaf.UniversalInfinitesimalThickening (fnSheaf Bool 2) 1 :=
  fnUniversal

/-- The universal thickening `θ` of order `≤ 1` of `U ↦ (U → 𝔽_2)` on `Bool` is not an
isomorphism: `θ⁻¹` followed by the factorisation of `fnReduction` through `θ` would be a map of
`ℤ`-algebras `(Bool → 𝔽_2) → (Bool → ℤ/4)`, which must send `2 = 0` to `2 ≠ 0`. -/
theorem not_isIso_universalInfinitesimalThickening_fnSheaf_bool
    (T : Sheaf.UniversalInfinitesimalThickening (fnSheaf Bool 2) 1) : ¬ IsIso T.θ := by
  intro hT
  obtain ⟨f, -, -⟩ := T.universal (fnSheaf Bool 4) fnReduction
    isInfinitesimalThickeningOfOrder_fnReduction
  let g : CommAlgCat.of ℤ ((⊤ : Opens Bool) → ZMod 2) ⟶
      CommAlgCat.of ℤ ((⊤ : Opens Bool) → ZMod 4) :=
    (inv T.θ ≫ f).hom.app (op ⊤)
  have h2 : (2 : (⊤ : Opens Bool) → ZMod 2) = 0 := funext fun _ ↦ rfl
  have h := congrArg g.hom h2
  rw [map_ofNat, map_zero] at h
  exact absurd (congrFun h ⟨true, trivial⟩) (by decide)

end FnSheaf

end PAdicHodgeThickeningSanity
