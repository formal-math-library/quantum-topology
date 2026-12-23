import Canon.NumberTheory.Automorphic.BeyondEndoscopy
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.QuotientRing

noncomputable section

open Filter IsDedekindDomain TraceFormula Endoscopy
open scoped NNReal Classical

namespace BeyondEndoscopySanity

/-- The place `(p)` of `ℤ`, `p` prime. -/
def primePlace (p : ℕ) [hp : Fact p.Prime] : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp.out)
  ne_bot := by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.out.ne_zero

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `V = {(2), (3), (5)}`. -/
def V3 : Set (HeightOneSpectrum ℤ) := {primePlace 2, primePlace 3, primePlace 5}

/-- `ᴸG = ℤ/2`. -/
abbrev LG2 := Multiplicative (ZMod 2)

/-- The classes `1` and `−1` of `ℤ/2`. -/
def cls1 : ConjClasses LG2 := ConjClasses.mk 1
/-- The class of the generator. -/
def cls2 : ConjClasses LG2 := ConjClasses.mk (Multiplicative.ofAdd 1)

/-- The constant families of classes. -/
def c₁ : Germ (cofinite : Filter ℕ) (ConjClasses LG2) := ↑(fun _ : ℕ => cls1)
/-- The constant family at the generator. -/
def c₂ : Germ (cofinite : Filter ℕ) (ConjClasses LG2) := ↑(fun _ : ℕ => cls2)

/-- `fφ = φ f` on `H = ℂ`, `H(G_v, K_v) = ℂ`. -/
def convT : ∀ v : ℕ, (fun _ : ℕ => ℂ) v → ℂ →ₗ[ℂ] ℂ := fun _ φ => φ • LinearMap.id

/-- `φ_G(c_v) = φ χ(c_v)`, except at the place `0`, where it is `0`. -/
def satT (v : ℕ) (φ : ℂ) (cl : ConjClasses LG2) : ℂ :=
  if v = 0 then 0 else φ * if cl = cls1 then 1 else -1

/-- `S_t,disc = id` at `t = 0`, `0` otherwise. -/
def StT (t : ℝ≥0) : Module.Dual ℂ ℂ := if t = 0 then LinearMap.id else 0

/-- `S_c = id` at `(0, c₁)`, `0` otherwise. -/
def ScT (t : ℝ≥0) (c : Germ (cofinite : Filter ℕ) (ConjClasses LG2)) : Module.Dual ℂ ℂ :=
  if t = 0 ∧ c = c₁ then LinearMap.id else 0

/-- `S_c = id` at `(0, c₂)`, `0` otherwise. -/
def ScT2 (t : ℝ≥0) (c : Germ (cofinite : Filter ℕ) (ConjClasses LG2)) : Module.Dual ℂ ℂ :=
  if t = 0 ∧ c = c₂ then LinearMap.id else 0

/-- `Ĝ = GL₁(ℂ)`. -/
def Ghat1 : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ) := ⊤
/-- The trivial action of the trivial `W`. -/
def ρ1 : Unit →* MulAut Ghat1 := 1
/-- `ᴸG = GL₁(ℂ) ⋊ 1`. -/
abbrev LGT := Ghat1 ⋊[ρ1] Unit

/-- The element `2 ∈ GL₁(ℂ)`. -/
def g2 : Ghat1 :=
  ⟨Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom
    (Units.mk0 2 two_ne_zero), Subgroup.mem_top _⟩

/-- `x ↦ det x_Ĝ`, a homomorphism `ᴸG → ℂˣ` as `W` acts trivially. -/
def detL : LGT →* ℂˣ where
  toFun x := Matrix.GeneralLinearGroup.det (x.left : Matrix.GeneralLinearGroup (Fin 1) ℂ)
  map_one' := by simp
  map_mul' x y := by simp [SemidirectProduct.mul_left, ρ1]

/-- The families of the classes of `1` and of `2`. -/
def b₁ : Germ (cofinite : Filter ℕ) (ConjClasses LGT) := ↑(fun _ : ℕ => ConjClasses.mk (1 : LGT))
/-- The family of the class of `2`. -/
def b₂ : Germ (cofinite : Filter ℕ) (ConjClasses LGT) :=
  ↑(fun _ : ℕ => ConjClasses.mk (SemidirectProduct.inl g2 : LGT))

/-- `S_c = id` at `(0, b₁)` and `(0, b₂)`, `0` otherwise. -/
def Sc4 (t : ℝ≥0) (c : Germ (cofinite : Filter ℕ) (ConjClasses LGT)) : Module.Dual ℂ ℂ :=
  if t = 0 ∧ (c = b₁ ∨ c = b₂) then LinearMap.id else 0

theorem finite_primePlace (p : ℕ) [hp : Fact p.Prime] : Finite (ℤ ⧸ (primePlace p).asIdeal) :=
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).toEquiv.symm

theorem card_primePlace (p : ℕ) [Fact p.Prime] : Nat.card (ℤ ⧸ (primePlace p).asIdeal) = p :=
  (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)

theorem primePlace_two_ne_three : primePlace 2 ≠ primePlace 3 := by
  intro h
  have h2 := card_primePlace 2
  rw [h, card_primePlace 3] at h2
  omega

theorem id_ne_zero : (LinearMap.id : Module.Dual ℂ ℂ) ≠ 0 := fun h => one_ne_zero (LinearMap.congr_fun h 1)

theorem cls2_ne_cls1 : cls2 ≠ cls1 := by
  rw [Ne, cls2, cls1, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq]
  decide

theorem detL_conj (y x : LGT) : detL (y * x * y⁻¹) = detL x := by
  rw [map_mul, map_mul, map_inv, mul_comm (detL y), mul_inv_cancel_right]

theorem detL_g2 : detL (SemidirectProduct.inl g2) = Units.mk0 2 two_ne_zero := by
  ext
  simp [detL, g2]

theorem inl_g2_ne_one : (SemidirectProduct.inl g2 : LGT) ≠ 1 := by
  intro h
  have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) (detL_g2.symm.trans (h ▸ map_one detL))
  norm_num at h2

theorem bot_ne_top_LGT : (⊥ : Subgroup LGT) ≠ ⊤ := by
  intro h
  have : (SemidirectProduct.inl g2 : LGT) ∈ (⊥ : Subgroup LGT) := h ▸ Subgroup.mem_top _
  exact inl_g2_ne_one (Subgroup.mem_bot.1 this)

/-- No conjugate of `2` has its powers in a compact subset of `GL₁(ℂ)`: their determinants are `2^k`. -/
theorem not_bounded_g2 (x : LGT) (hx : ConjClasses.mk x = ConjClasses.mk (SemidirectProduct.inl g2))
    (K : Set Ghat1) (hK : IsCompact K) (hxK : ∀ k : ℤ, (x ^ k).left ∈ K) : False := by
  obtain ⟨y, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hx).symm
  set F : Ghat1 → ℂ := fun g => ((g : Matrix.GeneralLinearGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det
  have hF : Continuous F := (Units.continuous_val.comp continuous_subtype_val).matrix_det
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hK.image hF).isBounded
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hval : F ((y * SemidirectProduct.inl g2 * y⁻¹) ^ (k : ℤ)).left = 2 ^ k := by
    change ((detL _ : ℂˣ) : ℂ) = _
    rw [zpow_natCast, map_pow, detL_conj, detL_g2, Units.val_pow_eq_pow_val, Units.val_mk0]
  have h := hC _ ⟨_, hxK k, hval⟩
  rw [norm_pow, Complex.norm_two] at h
  linarith

theorem bounded_one : ∃ x : LGT, ConjClasses.mk x = ConjClasses.mk 1 ∧
    ∃ K : Set Ghat1, IsCompact K ∧ ∀ k : ℤ, (x ^ k).left ∈ K :=
  ⟨1, rfl, {1}, isCompact_singleton, fun k => by simp⟩

/-- Agreement with `Set.encard`: `{v ∈ {(2), (3), (5)} : q_v ≤ 3} = {(2), (3)}`. -/
theorem residueCardCount_eq_encard :
    HeightOneSpectrum.residueCardCount V3 3 = Set.encard {primePlace 2, primePlace 3} := by
  rw [HeightOneSpectrum.residueCardCount]
  congr 1
  ext v
  simp only [V3, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, -, h⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [card_primePlace] at h; norm_num at h
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, finite_primePlace 2, by rw [card_primePlace]; norm_num⟩
    · exact ⟨Or.inr (Or.inl rfl), finite_primePlace 3, by rw [card_primePlace]; norm_num⟩

/-- For `V = {(2), (3), (5)}`, `V_3 = 2` (`q_v ≤ N` inclusive; `q_v < N` would give `1`). -/
theorem residueCardCount_example : HeightOneSpectrum.residueCardCount V3 3 = 2 := by
  rw [residueCardCount_eq_encard, Set.encard_pair primePlace_two_ne_three]

/-- Degenerate: no place has `q_v ≤ 1`, so `V_1 = 0`. -/
theorem residueCardCount_one : HeightOneSpectrum.residueCardCount V3 1 = 0 := by
  rw [HeightOneSpectrum.residueCardCount, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  simp only [V3, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro v ⟨rfl | rfl | rfl, -, h⟩ <;> rw [card_primePlace] at h <;> norm_num at h

/-- `S_c = id` at `(0, c₁)` decomposes `S_t,disc`, although `φ_G(c_v) = 0 ≠ φ` at the
single place `0`: the eigen-identity is required at almost all places only. -/
theorem isDiscreteEigendecomposition_example : IsDiscreteEigendecomposition convT satT StT ScT := by
  intro t
  refine ⟨fun c => ?_, fun f => ?_⟩
  · by_cases h : t = 0 ∧ c = c₁
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun _ => cls1, rfl, fun f => ?_⟩
      filter_upwards [eventually_cofinite_ne 0] with v hv φ
      simp [ScT, satT, convT, hv, mul_comm]
    · induction c using Filter.Germ.inductionOn with
      | h c₀ =>
        exact ⟨c₀, rfl, fun f => Eventually.of_forall fun v φ => by simp [ScT, h]⟩
  · by_cases ht : t = 0
    · subst ht
      refine ⟨(Set.finite_singleton c₁).subset fun c hc => ?_, ?_⟩
      · by_contra h
        exact hc (by simp [ScT, Set.mem_singleton_iff.not.1 h])
      · rw [finsum_eq_single _ c₁ fun c hc => by simp [ScT, hc]]
        simp [StT, ScT]
    · simp [StT, ScT, ht]

/-- Non-instance: `S_c = id` placed at `c₂` (eigenvalue `χ = −1`) does not decompose `S_t,disc`. -/
theorem not_isDiscreteEigendecomposition_class :
    ¬ IsDiscreteEigendecomposition convT satT StT ScT2 := by
  intro h
  obtain ⟨c₀, hc₀, hev⟩ := (h 0).1 c₂
  obtain ⟨v, hv1, hv2, hv3⟩ := ((hev 1).and ((Germ.coe_eq.1 hc₀).and
    (eventually_cofinite_ne 0))).exists
  have := hv1 1
  simp [ScT2, satT, convT, hv2, hv3, cls2_ne_cls1] at this
  norm_num at this

/-- Non-instance (degenerate): `S_c = 0` for all `c` does not decompose `S_t,disc ≠ 0`. -/
theorem not_isDiscreteEigendecomposition_zero :
    ¬ IsDiscreteEigendecomposition convT satT StT fun _ _ => 0 := by
  intro h
  have := ((h 0).2 1).2
  simp [StT] at this

/-- `C_0,disc(G) = {c₁}`. -/
theorem discreteClasses_example : discreteClasses ScT 0 = {c₁} := by
  ext c
  by_cases h : c = c₁ <;> simp [discreteClasses, ScT, h, id_ne_zero]

/-- `C_1,disc(G) = ∅`: the classes depend on `t`. -/
theorem discreteClasses_one : discreteClasses ScT 1 = ∅ := by
  ext c
  simp [discreteClasses, ScT]

/-- The family of the class of `1` is tempered cuspidal. -/
theorem mem_temperedCuspidalClasses_example :
    b₁ ∈ temperedCuspidalClasses Sc4 ∅ (fun _ => ∅) :=
  ⟨⟨0, by simp [discreteClasses, Sc4, id_ne_zero]⟩, fun _ h => h.elim,
    Germ.liftPred_coe.2 (Eventually.of_forall fun _ => bounded_one)⟩

/-- Non-instance: the family of the class of `2` is in `C_disc(G)` but not bounded. -/
theorem not_mem_temperedCuspidalClasses_unbounded :
    b₂ ∉ temperedCuspidalClasses Sc4 ∅ (fun _ => ∅) := by
  rintro ⟨-, -, hb⟩
  obtain ⟨v, x, hx, K, hK, hxK⟩ := (Germ.liftPred_coe.1 hb).exists
  exact not_bounded_g2 x hx K hK hxK

/-- Characterisation: `ᴸG` itself among the Levis excludes nothing (`M ≠ G`). -/
theorem mem_temperedCuspidalClasses_top :
    b₁ ∈ temperedCuspidalClasses Sc4 {⊤} (fun _ => Set.univ) :=
  ⟨⟨0, by simp [discreteClasses, Sc4, id_ne_zero]⟩, fun _ h hne => (hne h).elim,
    Germ.liftPred_coe.2 (Eventually.of_forall fun _ => bounded_one)⟩

/-- Non-instance: the family of `1` is the image of `C_disc(M)` for the Levi `ᴸM = 1`. -/
theorem not_mem_temperedCuspidalClasses_levi :
    b₁ ∉ temperedCuspidalClasses Sc4 {⊥} (fun _ => Set.univ) := by
  rintro ⟨-, hL, -⟩
  exact hL ⊥ rfl bot_ne_top_LGT ⟨((fun _ : ℕ => ConjClasses.mk (1 : (⊥ : Subgroup LGT))) :
    Germ (cofinite : Filter ℕ) _), Set.mem_univ _, by rw [Germ.map_coe]; rfl⟩

theorem Sc4_eq_zero (p : {p : ℝ≥0 × Germ (cofinite : Filter ℕ) (ConjClasses LGT) //
    p.2 ∈ temperedCuspidalClasses Sc4 ∅ (fun _ => ∅)})
    (hp : p ≠ ⟨(0, b₁), mem_temperedCuspidalClasses_example⟩) : Sc4 p.1.1 p.1.2 = 0 := by
  obtain ⟨⟨t, c⟩, hc⟩ := p
  rw [Sc4, if_neg]
  rintro ⟨rfl, rfl | rfl⟩
  · exact hp rfl
  · exact not_mem_temperedCuspidalClasses_unbounded hc

/-- The hypothesis of `S_temp,cusp` is satisfiable: here the sum is finite. -/
theorem summable_example (f : ℂ) :
    Summable fun p : {p : ℝ≥0 × Germ (cofinite : Filter ℕ) (ConjClasses LGT) //
      p.2 ∈ temperedCuspidalClasses Sc4 ∅ (fun _ => ∅)} => Sc4 p.1.1 p.1.2 f :=
  summable_of_ne_finset_zero (s := {⟨(0, b₁), mem_temperedCuspidalClasses_example⟩})
    fun p hp => by rw [Sc4_eq_zero p (Finset.notMem_singleton.1 hp), LinearMap.zero_apply]

/-- `S_temp,cusp(1) = 1`: only `(0, b₁)` counts (summing over `C_disc(G)` gives `2`). -/
theorem temperedCuspidalPart_example :
    ∀ hS, temperedCuspidalPart Sc4 ∅ (fun _ => ∅) hS (1 : ℂ) = 1 := by
  intro hS
  change ∑' p : {p : ℝ≥0 × Germ (cofinite : Filter ℕ) (ConjClasses LGT) //
    p.2 ∈ temperedCuspidalClasses Sc4 ∅ (fun _ => ∅)}, Sc4 p.1.1 p.1.2 1 = 1
  rw [tsum_eq_single ⟨(0, b₁), mem_temperedCuspidalClasses_example⟩
    fun p hp => by rw [Sc4_eq_zero p hp, LinearMap.zero_apply]]
  simp [Sc4]

/-- Degenerate: with no discrete classes, `S_temp,cusp = 0`. -/
theorem temperedCuspidalPart_zero {ι W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    (levis : Set (Subgroup (Ghat ⋊[ρG] W)))
    (CM : ∀ ℒ : Subgroup (Ghat ⋊[ρG] W), Set (Germ (cofinite : Filter ι) (ConjClasses ℒ))) (hS) :
    temperedCuspidalPart (H := ℂ) (fun _ _ => 0) levis CM hS = 0 := by
  ext
  simp [temperedCuspidalPart]

/-- Test (degenerate): with no elliptic L-embeddings, `Π_prim(G) = Π_temp,cusp(G) = {true}`. -/
theorem primitiveRepresentations_empty :
    primitiveRepresentations (ρG := ρ1) (m := fun _ : Empty => 0) (Hhat := fun _ => ⊤)
      (E := fun _ => Unit) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) ({true} : Set Bool)
      (fun _ => b₁) (R' := fun _ => Unit) (fun j => j.elim) (fun j => j.elim) = {true} := by
  ext π
  simp [primitiveRepresentations]

variable {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
  {J : Type*} {m : J → ℕ} {Hhat : ∀ j, Subgroup (Matrix.GeneralLinearGroup (Fin (m j)) ℂ)}
  {E : J → Type*} [∀ j, Group (E j)] (e : ∀ j, GroupExtension (Hhat j) (E j) W)
  (σ : ∀ j, (e j).Section) (ρ : ∀ j, E j →* Ghat ⋊[ρG] W) {ι R : Type*} {R' : J → Type*}
  (P : Set R) (c : R → Germ (cofinite : Filter ι) (ConjClasses (Ghat ⋊[ρG] W)))
  (P' : ∀ j, Set (R' j)) (c' : ∀ j, R' j → Germ (cofinite : Filter ι) (ConjClasses (E j)))

/-- Characterisation: a functorial image under an elliptic L-embedding with proper image is not
primitive. -/
theorem not_mem_primitiveRepresentations (π : R) (j : J)
    (hρ : IsEllipticLEmbedding (e j) (σ j) (ρ j)) (hne : (ρ j).range ≠ ⊤) (π' : R' j)
    (hπ' : π' ∈ P' j) (h : c π = Germ.map (ConjClasses.map (ρ j)) (c' j π')) :
    π ∉ primitiveRepresentations e σ ρ P c P' c' :=
  fun hπ => hπ.2 j hρ hne π' hπ' h

/-- Characterisation: L-embeddings onto `ᴸG` exclude nothing. -/
theorem primitiveRepresentations_of_range_eq_top (hρ : ∀ j, (ρ j).range = ⊤) :
    primitiveRepresentations e σ ρ P c P' c' = P := by
  ext π
  exact ⟨And.left, fun h => ⟨h, fun j _ hne => (hne (hρ j)).elim⟩⟩

/-- Characterisation: L-homomorphisms that are not elliptic L-embeddings exclude nothing. -/
theorem primitiveRepresentations_of_not_elliptic
    (hρ : ∀ j, ¬ IsEllipticLEmbedding (e j) (σ j) (ρ j)) :
    primitiveRepresentations e σ ρ P c P' c' = P := by
  ext π
  exact ⟨And.left, fun h => ⟨h, fun j hj => (hρ j hj).elim⟩⟩

end BeyondEndoscopySanity
