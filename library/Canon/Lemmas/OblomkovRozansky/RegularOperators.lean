/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.RootModule

/-!
# The operators of a factorization on regular maps

On the regular maps to the carrier of an equivariant factorization act the differential without
generators, which is linear over the functions, and for each root the infinitesimal action plus
the correction with that one generator. Modulo forms with two more generators these are the total
operator. The operators of the roots are locally nilpotent, as the corrections raise a finite
filtration by subrepresentations.

## Main definitions

* `MatrixFactorization.BorelSpace.regularModule`: the regular maps as a module over the functions.
* `MatrixFactorization.EquivariantFactorization.baseOp`,
  `MatrixFactorization.EquivariantFactorization.rootOp`: the operators.

## Main results

* `MatrixFactorization.EquivariantFactorization.total_apply_eq`: the total operator through them.
* `MatrixFactorization.EquivariantFactorization.exists_rootOp_pow_eq_zero`: local nilpotence.
-/

noncomputable section

open OblomkovRozansky

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- A perturbation of a locally nilpotent operator by one that raises a finite filtration is
locally nilpotent. -/
theorem exists_pow_apply_eq_zero_of_filtration {W : Type*} [AddCommGroup W] [Module ℂ W]
    (L L₀ : Module.End ℂ W) (F : ℕ → Submodule ℂ W) {N : ℕ} (hF0 : F 0 = ⊤) (hFN : F N = ⊥)
    (hL₀ : ∀ i, ∀ w ∈ F i, L₀ w ∈ F i) (hnil : ∀ w, ∃ p : ℕ, (L₀ ^ p) w = 0)
    (hE : ∀ i, ∀ w ∈ F i, L w - L₀ w ∈ F (i + 1)) (w : W) : ∃ k : ℕ, (L ^ k) w = 0 := by
  suffices key : ∀ d i, i + d = N → ∀ w ∈ F i, ∃ k : ℕ, (L ^ k) w = 0 from
    key N 0 (Nat.zero_add N) w (hF0 ▸ Submodule.mem_top)
  intro d
  induction d with
  | zero =>
    intro i hi w hw
    rw [show i = N by omega, hFN, Submodule.mem_bot] at hw
    exact ⟨0, by rw [pow_zero, Module.End.one_apply, hw]⟩
  | succ d ih =>
    intro i hi w hw
    obtain ⟨p, hp⟩ := hnil w
    induction p generalizing w with
    | zero => exact ⟨0, by simpa using hp⟩
    | succ p ihp =>
      rw [pow_succ, Module.End.mul_apply] at hp
      obtain ⟨k₁, hk₁⟩ := ihp (L₀ w) (hL₀ i w hw) hp
      obtain ⟨k₂, hk₂⟩ := ih (i + 1) (by omega) _ (hE i w hw)
      refine ⟨max k₁ k₂ + 1, ?_⟩
      rw [pow_succ, Module.End.mul_apply, ← add_sub_cancel (L₀ w) (L w), map_add,
        Module.End.pow_map_zero_of_le (le_max_left k₁ k₂) hk₁,
        Module.End.pow_map_zero_of_le (le_max_right k₁ k₂) hk₂, add_zero]

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ) (W : Type*) [AddCommGroup W] [Module ℂ W]

/-- The regular maps to a space, as a module over the functions. -/
def regularModule : Submodule S.ring (S.Point → W) where
  carrier := regularMaps S.ring W
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' a _ hf := smul_mem_regularMaps a.2 hf

variable {S W}

theorem coe_smul_regularModule (a : S.ring) (f : S.regularModule W) (z : S.Point) :
    (a • f : S.regularModule W).1 z = (a : S.Point → ℂ) z • f.1 z :=
  rfl

/-- The regular maps to a finite-dimensional space are finite over the functions. -/
instance instFiniteRegularModule [FiniteDimensional ℂ W] :
    Module.Finite S.ring (S.regularModule W) := by
  classical
  let b := Module.finBasis ℂ W
  let e : Fin (Module.finrank ℂ W) → S.regularModule W :=
    fun i => ⟨fun _ => b i, const_mem_regularMaps _⟩
  refine Module.Finite.of_surjective
    (Fintype.linearCombination S.ring e) fun f => ?_
  obtain ⟨f, hf⟩ := f
  suffices h : ∃ c : Fin (Module.finrank ℂ W) → S.ring,
      (Fintype.linearCombination S.ring e c).1 = f by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, Subtype.ext hc⟩
  refine regularMaps_induction
    (P := fun f => ∃ c : Fin (Module.finrank ℂ W) → S.ring,
      (Fintype.linearCombination S.ring e c).1 = f) hf (fun a ha v => ?_)
    fun f g ⟨c, hc⟩ ⟨c', hc'⟩ => ⟨c + c', by rw [map_add, Submodule.coe_add, hc, hc']⟩
  refine ⟨fun i => b.repr v i • (⟨a, ha⟩ : S.ring), funext fun z => ?_⟩
  conv_rhs => rw [← b.sum_repr v, Finset.smul_sum]
  simp only [Fintype.linearCombination_apply, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (b.repr v i * a z) • b i = a z • b.repr v i • b i
  rw [smul_smul, mul_comm]

end BorelSpace

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (P : MixedFactorization S F)

/-- The differential without generators, on regular maps. -/
def baseOp : S.regularModule P.carrier →ₗ[S.ring] S.regularModule P.carrier where
  toFun f := ⟨fun z => P.diff ∅ z (f.1 z),
    BorelSpace.apply_mem_regularMaps (P.homogeneous.regular ∅) f.2⟩
  map_add' f g := Subtype.ext (funext fun z => map_add (P.diff ∅ z) (f.1 z) (g.1 z))
  map_smul' _ _ := Subtype.ext (funext fun z => map_smul (P.diff ∅ z) _ _)

/-- The infinitesimal action plus the correction with one generator, on regular maps. -/
def rootOp (a : Root n ℓ) : Module.End ℂ (S.regularModule P.carrier) where
  toFun f := ⟨S.lie P.rep a f.1 + fun z => P.diff {a} z (f.1 z),
    add_mem (BorelSpace.lie_mem_regularMaps P.rational a f.2)
      (BorelSpace.apply_mem_regularMaps (P.homogeneous.regular {a}) f.2)⟩
  map_add' f g := Subtype.ext (funext fun z => by
    show S.lie P.rep a (f.1 + g.1) z + P.diff {a} z (f.1 z + g.1 z) =
      (S.lie P.rep a f.1 z + P.diff {a} z (f.1 z)) + (S.lie P.rep a g.1 z + P.diff {a} z (g.1 z))
    rw [BorelSpace.lie_add P.rational a f.2 g.2, Pi.add_apply, map_add]
    abel)
  map_smul' c f := Subtype.ext (funext fun z => by
    show S.lie P.rep a (c • f.1) z + P.diff {a} z (c • f.1 z) =
      c • (S.lie P.rep a f.1 z + P.diff {a} z (f.1 z))
    rw [BorelSpace.lie_smul P.rational a c f.2, Pi.smul_apply, map_smul, smul_add])

theorem coe_rootOp (a : Root n ℓ) (f : S.regularModule P.carrier) :
    (P.rootOp a f).1 = S.lie P.rep a f.1 + fun z => P.diff {a} z (f.1 z) :=
  rfl

/-- The operators of the roots are derivations over the functions. -/
theorem rootOp_smul (a : Root n ℓ) (g : S.ring) (f : S.regularModule P.carrier) :
    P.rootOp a (g • f) = S.rootDerivation a g • f + g • P.rootOp a f := by
  refine Subtype.ext ?_
  have h := BorelSpace.lie_bilinear (S := S) (ρ'' := P.rep) (isRationalRep_trivial (R₀ := R₀))
    P.rational (LinearMap.lsmul ℂ P.carrier)
    (fun h c w => map_smul (P.rep h) c w) a (regularMaps_complex.2 g.2) f.2
  funext z
  have hz : S.lie P.rep a (fun z => (g : S.Point → ℂ) z • f.1 z) z =
      S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) a (g : S.Point → ℂ) z • f.1 z +
        (g : S.Point → ℂ) z • S.lie P.rep a f.1 z := congrFun h z
  rw [← S.coe_rootDerivation] at hz
  show S.lie P.rep a (fun z => (g : S.Point → ℂ) z • f.1 z) z +
      P.diff {a} z ((g : S.Point → ℂ) z • f.1 z) =
    (S.rootDerivation a g : S.Point → ℂ) z • f.1 z +
      (g : S.Point → ℂ) z • (S.lie P.rep a f.1 z + P.diff {a} z (f.1 z))
  rw [hz, map_smul, smul_add, add_assoc]

/-- The correction with several generators, on the component of a form. -/
def higherPart (x : Finset (Root n ℓ) → S.Point → P.carrier) (T : Finset (Root n ℓ)) :
    S.Point → P.carrier :=
  fun z => ∑ U ∈ T.powerset with 2 ≤ U.card,
    Forms.shuffle U (T \ U) • ((conjParity P.sign P.sign ^ (T \ U).card) (P.diff U z)) (x (T \ U) z)

/-- The total operator is the differential without generators with the sign of the degree, plus
the differential of forms of the operators of the roots, plus the higher corrections. -/
theorem total_apply_eq (x : Finset (Root n ℓ) → S.regularModule P.carrier)
    (T : Finset (Root n ℓ)) :
    P.total (fun U => (x U).1) T =
      (((-1 : ℂ) ^ T.card • P.baseOp (x T) + rootDifferential P.rootOp x T :
          S.regularModule P.carrier) : S.Point → P.carrier) +
        P.higherPart (fun U => (x U).1) T := by
  classical
  funext z
  have hc : ∀ (k : ℕ) (U : Finset (Root n ℓ)) w,
      ((conjParity P.sign P.sign ^ k) (P.diff U z)) w =
        (-1 : ℂ) ^ (k * (1 + U.card)) • P.diff U z w := by
    intro k U
    induction k with
    | zero => simp
    | succ k ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, conjParity_apply, ih, map_smul,
        P.homogeneous.parity, P.sign_sign, smul_smul]
      congr 1
      rw [show ((1 : ℤ) + (U.card : ℤ)) = ((1 + U.card : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        ← pow_add]
      congr 1
      ring
  have hsplit : T.powerset.filter (fun U => ¬ 2 ≤ U.card) =
      insert ∅ (T.image fun a => ({a} : Finset (Root n ℓ))) := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset, not_le, Finset.mem_insert,
      Finset.mem_image]
    refine ⟨fun ⟨hU, h2⟩ => ?_, ?_⟩
    · rcases Nat.lt_succ_iff.1 h2 |>.eq_or_lt with h1 | h1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
        exact Or.inr ⟨a, Finset.singleton_subset_iff.1 hU, rfl⟩
      · exact Or.inl (Finset.card_eq_zero.1 (by omega))
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · simp
      · simp [ha]
  have hact : S.act P.sign P.sign P.diff (fun U => (x U).1) T z =
      (-1 : ℂ) ^ T.card • P.diff ∅ z ((x T).1 z) +
        (∑ a ∈ T, Forms.shuffle {a} (T.erase a) • P.diff {a} z ((x (T.erase a)).1 z)) +
        P.higherPart (fun U => (x U).1) T z := by
    rw [BorelSpace.act, Forms.mul, ← Finset.sum_filter_add_sum_filter_not _ (fun U => 2 ≤ U.card),
      add_comm, hsplit, Finset.sum_insert (by simp),
      Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => ?_)) rfl
    · simp [hc]
    · rw [LinearMap.id_apply, Finset.sdiff_singleton_eq_erase, hc, Finset.card_singleton,
        mul_comm, pow_mul, neg_one_sq, one_pow, one_smul]
  have hce : S.ce P.rep (fun U => (x U).1) T z +
      ∑ a ∈ T, Forms.shuffle {a} (T.erase a) • P.diff {a} z ((x (T.erase a)).1 z) =
      (rootDifferential P.rootOp x T).1 z := by
    have hA : ∑ a ∈ T, Forms.shuffle {a} (T.erase a) • P.diff {a} z ((x (T.erase a)).1 z) =
        ∑ a : Root n ℓ, if a ∈ T then
          Forms.shuffle {a} (T.erase a) • P.diff {a} z ((x (T.erase a)).1 z) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [rootDifferential, rootBracket, BorelSpace.ce, BorelSpace.ceOn,
      BorelSpace.bracketForm, Finset.mem_univ, Finset.filter_true, LinearMap.sub_apply,
      LinearMap.sum_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib,
      Submodule.coe_sub, Submodule.coe_sum, Module.End.mul_apply]
    rw [hA, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun a _ => ?_)
      (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_)
    · rw [Forms.ext_apply]
      show _ = (if a ∈ T then Forms.shuffle {a} (T.erase a) • P.rootOp a (x (T.erase a))
        else (0 : S.regularModule P.carrier)).1 z
      split_ifs
      · rw [← smul_add]
        rfl
      · simp
    · let e := (LinearMap.proj (R := ℂ) (φ := fun _ : S.Point => P.carrier) z) ∘ₗ
        ((S.regularModule P.carrier).subtype.restrictScalars ℂ)
      have he : ∀ (b : Root n ℓ) (y : Finset (Root n ℓ) → S.regularModule P.carrier)
          (U : Finset (Root n ℓ)), Forms.ext b (fun V => (y V).1) U z = (formsExt b y U).1 z := by
        intro b y U
        rw [Forms.ext_apply]
        show _ = (if b ∈ U then Forms.shuffle {b} (U.erase b) • y (U.erase b)
          else (0 : S.regularModule P.carrier)).1 z
        split_ifs <;> rfl
      have hi : Forms.int a (fun V => (x V).1) = fun V => (formsInt a x V).1 := by
        funext V w
        show _ = (if a ∈ V then (0 : S.regularModule P.carrier)
          else Forms.shuffle {a} V • x (insert a V)).1 w
        by_cases h : a ∈ V <;> simp [Forms.int, h]
      rw [hi, ← he]
      congr 2
      funext V w
      rw [Forms.ext_apply]
      show _ = (if _ ∈ V then Forms.shuffle _ (V.erase _) • formsInt a x (V.erase _)
        else (0 : S.regularModule P.carrier)).1 w
      split_ifs <;> rfl
  show S.ce P.rep (fun U => (x U).1) T z + S.act P.sign P.sign P.diff (fun U => (x U).1) T z = _
  rw [hact]
  show _ = (-1 : ℂ) ^ T.card • P.diff ∅ z ((x T).1 z) + (rootDifferential P.rootOp x T).1 z +
    P.higherPart (fun U => (x U).1) T z
  rw [← hce]
  abel

/-- The higher corrections vanish on forms that vanish two degrees below. -/
theorem higherPart_eq_zero {x : Finset (Root n ℓ) → S.Point → P.carrier}
    {T : Finset (Root n ℓ)} (hx : ∀ U, U.card + 2 ≤ T.card → x U = 0) :
    P.higherPart x T = 0 := by
  funext z
  refine Finset.sum_eq_zero fun U hU => ?_
  obtain ⟨hUT, h2⟩ := Finset.mem_filter.1 hU
  rw [Finset.mem_powerset] at hUT
  have := Finset.card_sdiff_add_card_eq_card hUT
  rw [hx _ (by omega), Pi.zero_apply, map_zero, smul_zero]

/-- The infinitesimal action on regular maps is locally nilpotent. -/
theorem exists_lie_iterate_eq_zero (a : Root n ℓ) {f : S.Point → P.carrier}
    (hf : f ∈ regularMaps S.ring P.carrier) : ∃ k : ℕ, (S.lie P.rep a)^[k] f = 0 := by
  let θ : Representation ℂ (EquivGroup G n ℓ) (regularMaps S.ring P.carrier) :=
    restrictAction (S.mapRep P.rep) _ fun h _ hv => BorelSpace.mapRep_mem_regularMaps h hv
  have hθ : IsRationalRep R₀ θ := fun g => by
    refine codRestrict_mem_regularMaps (U := regularMaps S.ring P.carrier)
      (f := fun h => S.mapRep P.rep h g.1) ?_ fun h => (θ h g).2
    refine regularMaps_induction (P := fun f => (fun h => S.mapRep P.rep h f) ∈
      regularMaps (equivGroupRing R₀ n ℓ) (S.Point → P.carrier)) g.2 (fun b hb v => ?_)
      fun f f' hf hf' => by simp only [map_add]; exact add_mem hf hf'
    have h₂ : (fun h z => b (h⁻¹ • z)) ∈
        regularMaps (equivGroupRing R₀ n ℓ) (S.Point → ℂ) :=
      comp_mem_regularMaps (fun h : EquivGroup G n ℓ => h⁻¹)
        (fun _ ha => inv_mem_equivGroupRing S.regular_inv ha)
        (curry_mem_regularMaps (S.regular_smul b hb))
    have := bilinear_mem_regularMaps
      (LinearMap.mk₂ ℂ (fun (c : S.Point → ℂ) (w : P.carrier) => fun z => c z • w)
        (fun c d w => funext fun z => add_smul (c z) (d z) w)
        (fun r c w => funext fun z => mul_smul r (c z) w)
        (fun c v w => funext fun z => smul_add (c z) v w)
        (fun r c w => funext fun z => smul_comm (c z) r w)) h₂ (P.rational v)
    convert this using 2 with h
    funext z
    simp
  obtain ⟨k, hk⟩ := exists_rootOperator_pow_eq_zero hθ a ⟨f, hf⟩
  have hop : ∀ g : regularMaps S.ring P.carrier, (rootOperator hθ a g).1 = S.lie P.rep a g.1 :=
    fun g => ((curveDeriv_linearMap (regularMaps S.ring P.carrier).subtype
      (rootCurve_mem hθ a g)).symm : _)
  have key : ∀ j, ((rootOperator hθ a ^ j) ⟨f, hf⟩).1 = (S.lie P.rep a)^[j] f := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, hop, ih, Function.iterate_succ_apply']
  exact ⟨k, (key k).symm.trans (congrArg Subtype.val hk)⟩

/-- The operators of the roots are locally nilpotent. -/
theorem exists_rootOp_pow_eq_zero (a : Root n ℓ) (f : S.regularModule P.carrier) :
    ∃ k : ℕ, (P.rootOp a ^ k) f = 0 := by
  obtain ⟨N, Φ, h0, hN, -, hrep, -, hraise⟩ := P.filtered
  let L₀ : Module.End ℂ (S.regularModule P.carrier) :=
    { toFun := fun f => ⟨S.lie P.rep a f.1, BorelSpace.lie_mem_regularMaps P.rational a f.2⟩
      map_add' := fun f g => Subtype.ext (BorelSpace.lie_add P.rational a f.2 g.2)
      map_smul' := fun c f => Subtype.ext (BorelSpace.lie_smul P.rational a c f.2) }
  let V : ℕ → Submodule ℂ (S.Point → P.carrier) := fun i => Submodule.pi Set.univ fun _ => Φ i
  let Fil : ℕ → Submodule ℂ (S.regularModule P.carrier) := fun i =>
    (V i).comap ((S.regularModule P.carrier).subtype.restrictScalars ℂ)
  refine exists_pow_apply_eq_zero_of_filtration _ L₀ Fil (N := N) ?_ ?_ ?_ ?_ ?_ f
  · exact eq_top_iff.2 fun g _ z _ => by simp [h0]
  · refine (Submodule.eq_bot_iff _).2 fun g hg => Subtype.ext (funext fun z => ?_)
    have : g.1 z ∈ Φ N := hg z (Set.mem_univ z)
    rw [hN, Submodule.mem_bot] at this
    exact this
  · intro i g hg
    exact BorelSpace.curveDeriv_mem (U := V i) (BorelSpace.curve_mem P.rational a g.2)
      fun t z _ => hrep i _ _ (hg _ (Set.mem_univ _))
  · intro g
    obtain ⟨p, hp⟩ := P.exists_lie_iterate_eq_zero a g.2
    have key : ∀ j, ((L₀ ^ j) g).1 = (S.lie P.rep a)^[j] g.1 := fun j => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
        rfl
    exact ⟨p, Subtype.ext ((key p).trans hp)⟩
  · intro i g hg z _
    show (P.rootOp a g - L₀ g).1 z ∈ Φ (i + 1)
    rw [show (P.rootOp a g - L₀ g).1 = fun z => P.diff {a} z (g.1 z) from
      add_sub_cancel_left (S.lie P.rep a g.1) fun z => P.diff {a} z (g.1 z)]
    exact hraise {a} (Finset.singleton_ne_empty a) z i _ (hg z (Set.mem_univ z))

end EquivariantFactorization

end MatrixFactorization
