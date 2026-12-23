import Canon.NumberTheory.ArithmeticDuality.Singular
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Filtration
import Mathlib.AlgebraicGeometry.Noetherian

universe u

open CategoryTheory Limits Opposite IsLocalRing AlgebraicGeometry

noncomputable section

namespace NT.Witnesses.NumberTheory.ArithmeticDuality.Singular

open scoped nonZeroDivisors TensorProduct

section Algebra

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {t : O}

/-- Every nonzero element is `t ^ n * u` with `u` a unit (Krull's intersection theorem). -/
theorem exists_eq_pow_mul_unit (ht : maximalIdeal O = Ideal.span {t}) {c : O} (hc : c ≠ 0) :
    ∃ (n : ℕ) (u : O), IsUnit u ∧ c = t ^ n * u := by
  have hI : ⨅ n : ℕ, (maximalIdeal O) ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top
  have hex : ∃ n : ℕ, c ∉ (maximalIdeal O) ^ n := by
    by_contra! h
    exact hc (by simpa [hI] using (Ideal.mem_iInf.2 h : c ∈ ⨅ n : ℕ, (maximalIdeal O) ^ n))
  classical
  let N := Nat.find hex
  have hN0 : N ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 from h0, pow_zero, Ideal.one_eq_top] at this
    exact this Submodule.mem_top
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hin : c ∈ (maximalIdeal O) ^ n := by
    by_contra h
    exact Nat.find_min hex (by omega : n < N) h
  rw [ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hin
  obtain ⟨u, rfl⟩ := hin
  refine ⟨n, u, ?_, rfl⟩
  by_contra hu
  have hu' : u ∈ maximalIdeal O := hu
  rw [ht, Ideal.mem_span_singleton] at hu'
  obtain ⟨w, rfl⟩ := hu'
  apply Nat.find_spec hex
  rw [show Nat.find hex = n.succ from hn, ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨w, by rw [pow_succ]; ring⟩

omit [IsNoetherianRing O] in
theorem pow_mul_ne_zero (ht0 : t ∈ O⁰) (n : ℕ) {u : O} (hu : IsUnit u) : t ^ n * u ≠ 0 := by
  intro h
  have : t ^ n ∈ O⁰ := pow_mem ht0 n
  have h1 : t ^ n * u * ↑hu.unit⁻¹ = 0 := by rw [h, zero_mul]
  rw [mul_assoc, IsUnit.mul_val_inv, mul_one] at h1
  exact nonZeroDivisors.ne_zero this h1

theorem isDomain_of_span (ht : maximalIdeal O = Ideal.span {t}) (ht0 : t ∈ O⁰) : IsDomain O := by
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {a b} hab => ?_⟩
  by_contra! h
  obtain ⟨n, u, hu, rfl⟩ := exists_eq_pow_mul_unit ht h.1
  obtain ⟨k, w, hw, rfl⟩ := exists_eq_pow_mul_unit ht h.2
  exact pow_mul_ne_zero ht0 (n + k) (hu.mul hw) (by rw [← hab]; ring)

omit [IsNoetherianRing O] in
theorem ord_t (ht : maximalIdeal O = Ideal.span {t}) : Ring.ord O t = 1 := by
  rw [Ring.ord, Module.length_eq_one_iff, ← ht, isSimpleModule_iff_isCoatom,
    ← Ideal.isMaximal_def]
  exact maximalIdeal.isMaximal O

omit [IsNoetherianRing O] in
theorem ord_pow_mul (ht : maximalIdeal O = Ideal.span {t}) (ht0 : t ∈ O⁰) (n : ℕ) {u : O}
    (hu : IsUnit u) : Ring.ord O (t ^ n * u) = n := by
  rw [Ring.ord_mul_of_isUnit_right hu, Ring.ord_pow ht0, ord_t ht]
  simp

/-- `ord` of a nonzero element is finite, and `ord (a * b) = ord a + ord b` on `toNat`. -/
theorem ord_ne_top' (ht : maximalIdeal O = Ideal.span {t}) (ht0 : t ∈ O⁰) {c : O} (hc : c ≠ 0) :
    Ring.ord O c ≠ ⊤ := by
  obtain ⟨n, u, hu, rfl⟩ := exists_eq_pow_mul_unit ht hc
  rw [ord_pow_mul ht ht0 n hu]
  exact ENat.natCast_ne_top n

theorem mem_nonZeroDivisors_of_span (ht : maximalIdeal O = Ideal.span {t}) (ht0 : t ∈ O⁰)
    {c : O} (hc : c ≠ 0) : c ∈ O⁰ :=
  haveI := isDomain_of_span ht ht0
  mem_nonZeroDivisors_of_ne_zero hc

end Algebra

/-- `ℚ_2` is `ℤ_2` with `2` inverted. -/
instance isLocalization_padicTwo : IsLocalization (Submonoid.powers (2 : ℤ_[2])) ℚ_[2] := by
  rw [isLocalization_iff]
  refine ⟨?_, fun z => ?_, fun {x y} h => ⟨1, by
    rw [IsFractionRing.injective ℤ_[2] ℚ_[2] h]⟩⟩
  · rintro ⟨_, n, rfl⟩
    refine IsUnit.mk0 _ ?_
    rw [map_pow]
    exact pow_ne_zero _ (by norm_num)
  · obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[2]) z
    have hb : (b : ℤ_[2]) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    have h2 : Irreducible (2 : ℤ_[2]) := by exact_mod_cast PadicInt.irreducible_p (p := 2)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb h2
    refine ⟨⟨a * ↑u⁻¹, ⟨2 ^ n, n, rfl⟩⟩, ?_⟩
    have hu' : (2 : ℤ_[2]) ^ n = ↑u⁻¹ * b := by rw [hu, ← mul_assoc, Units.inv_mul, one_mul]
    simp only
    rw [hu', map_mul, map_mul, ← mul_assoc, mul_comm z, mul_assoc, h, mul_comm]

/-- `X = Spec ℤ_2`. -/
abbrev X₀ : Scheme.{0} := Spec (CommRingCat.of ℤ_[2])

/-- `η = Spec ℚ_2`, the generic point of `X`. -/
abbrev η₀ : Scheme.{0} := Spec (CommRingCat.of ℚ_[2])

/-- `j : η → X`, the inclusion of the generic point. -/
abbrev j₀ : η₀ ⟶ X₀ := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[2] ℚ_[2]))

theorem fibre_facts_aux {O : Type} [CommRing O] [Algebra ℤ_[2] O]
    (h2 : algebraMap ℤ_[2] O 2 ∈ O⁰) :
    let f : Spec (CommRingCat.of O) ⟶ X₀ := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[2] O))
    Function.Injective ((Scheme.ΓSpecIso _).inv ≫ (pullback.fst f j₀).appTop).hom ∧
    ∀ r : Γ(pullback f j₀, ⊤), ∃ (c : O) (n : ℕ),
      r * ((Scheme.ΓSpecIso _).inv ≫ (pullback.fst f j₀).appTop).hom (algebraMap ℤ_[2] O 2)
        ^ n = ((Scheme.ΓSpecIso _).inv ≫ (pullback.fst f j₀).appTop).hom c := by
  intro f
  let e := pullbackSpecIso ℤ_[2] O ℚ_[2]
  let κi : Γ(pullback f j₀, ⊤) ≅ CommRingCat.of (O ⊗[ℤ_[2]] ℚ_[2]) :=
    (Scheme.Γ.mapIso e.op).symm ≪≫ Scheme.ΓSpecIso _
  let κ : Γ(pullback f j₀, ⊤) ⟶ CommRingCat.of (O ⊗[ℤ_[2]] ℚ_[2]) := κi.hom
  have hκ : Function.Injective κ.hom := κi.commRingCatIsoToRingEquiv.injective
  have key : ((Scheme.ΓSpecIso _).inv ≫ (pullback.fst f j₀).appTop) ≫ κ =
      CommRingCat.ofHom (algebraMap O (O ⊗[ℤ_[2]] ℚ_[2])) := by
    change _ ≫ (e.inv.appTop ≫ _) = _
    rw [Category.assoc, ← Category.assoc (pullback.fst _ j₀).appTop, ← Scheme.Hom.comp_appTop,
      pullbackSpecIso_inv_fst, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hM : Algebra.algebraMapSubmonoid O (Submonoid.powers (2 : ℤ_[2])) ≤ O⁰ := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [map_pow]
    exact pow_mem h2 n
  have hinj : Function.Injective (algebraMap O (O ⊗[ℤ_[2]] ℚ_[2])) :=
    IsLocalization.injective _ hM
  have hk : ∀ x, κ.hom (((Scheme.ΓSpecIso _).inv ≫ (pullback.fst f j₀).appTop).hom x) =
      algebraMap O (O ⊗[ℤ_[2]] ℚ_[2]) x := fun x => by
    rw [← CommRingCat.comp_apply, key]; rfl
  refine ⟨fun x y hxy => hinj ?_, fun r => ?_⟩
  · have := congrArg κ.hom hxy
    rwa [hk, hk] at this
  · obtain ⟨⟨c, _, ⟨_, ⟨n, rfl⟩, rfl⟩⟩, hc⟩ := IsLocalization.surj
      (Algebra.algebraMapSubmonoid O (Submonoid.powers (2 : ℤ_[2]))) (κ.hom r)
    refine ⟨c, n, hκ ?_⟩
    rw [map_mul, map_pow, hk, hk]
    simpa [map_pow] using hc

/-- For `f : Spec O → Spec ℤ_2` with `2` a nonzerodivisor of `O`, the map
`O → Γ(Spec O ×_X η)` is injective and inverts only `2`: it is `O → O[1/2]`. -/
theorem fibre_facts {O : CommRingCat.{0}} (f : Spec O ⟶ X₀)
    (h2 : (Spec.preimage f).hom 2 ∈ O⁰) :
    Function.Injective ((Scheme.ΓSpecIso O).inv ≫ (pullback.fst f j₀).appTop).hom ∧
    ∀ r : Γ(pullback f j₀, ⊤), ∃ (c : O) (n : ℕ),
      r * ((Scheme.ΓSpecIso O).inv ≫ (pullback.fst f j₀).appTop).hom ((Spec.preimage f).hom 2)
        ^ n = ((Scheme.ΓSpecIso O).inv ≫ (pullback.fst f j₀).appTop).hom c := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  rw [Spec.preimage_map] at h2 ⊢
  let : Algebra ℤ_[2] O := φ.hom.toAlgebra
  exact fibre_facts_aux (O := O) h2

/-- The closed point `x` of `X = Spec ℤ_2`. -/
abbrev x₀ : X₀ := IsLocalRing.closedPoint ℤ_[2]

variable {Y : Scheme.{0}} (f : Y ⟶ X₀) (y : Y)

/-- `ψ_y : ℤ_2 → O_{Y,y}`, the ring map with `Spec ψ_y = (Spec O_{Y,y} → Y → X)`. -/
def ψ : CommRingCat.of ℤ_[2] ⟶ Y.presheaf.stalk y :=
  Spec.preimage (Y.fromSpecStalk y ≫ f)

theorem Spec_map_ψ : Spec.map (ψ f y) = Y.fromSpecStalk y ≫ f :=
  Spec.map_preimage _

theorem ψ_eq : ψ f y = ((Scheme.ΓSpecIso _).inv ≫ X₀.presheaf.germ ⊤ (f.base y) trivial) ≫
      f.stalkMap y := by
  apply Spec.map_injective
  rw [Spec_map_ψ, Spec.map_comp, ← Spec.fromSpecStalk_eq, Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem germ_eq_toStalk (x : X₀) :
    (Scheme.ΓSpecIso _).inv ≫ X₀.presheaf.germ ⊤ x trivial = StructureSheaf.toStalk ℤ_[2] x := by
  apply Spec.map_injective
  rw [← Spec.fromSpecStalk_eq, Spec.fromSpecStalk_eq']
  rfl

theorem map_maximalIdeal_of_hom {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (hf : f.FormallyUnramified)
    (hf' : f.EssFiniteType) : (maximalIdeal R).map f = maximalIdeal S := by
  algebraize [f]
  exact Algebra.FormallyUnramified.map_maximalIdeal

instance : IsLocalRing ((Spec.structureSheaf ℤ_[2]).presheaf.stalk x₀) :=
  inferInstanceAs (IsLocalRing (X₀.presheaf.stalk x₀))

instance : IsLocalization.AtPrime ((Spec.structureSheaf ℤ_[2]).presheaf.stalk x₀)
    (maximalIdeal ℤ_[2]) :=
  StructureSheaf.IsLocalization.to_stalk ℤ_[2] _

theorem map_maximalIdeal_toStalk :
    (maximalIdeal ℤ_[2]).map (StructureSheaf.toStalk ℤ_[2] x₀).hom =
      maximalIdeal (X₀.presheaf.stalk x₀) :=
  IsLocalization.AtPrime.map_eq_maximalIdeal (maximalIdeal ℤ_[2])
    ((Spec.structureSheaf ℤ_[2]).presheaf.stalk x₀)

theorem flat_toStalk : (StructureSheaf.toStalk ℤ_[2] x₀).hom.Flat :=
  IsLocalization.flat ((Spec.structureSheaf ℤ_[2]).presheaf.stalk x₀)
    (maximalIdeal ℤ_[2]).primeCompl

theorem map_maximalIdeal_germ (x : X₀) (hx : x = x₀) :
    (maximalIdeal ℤ_[2]).map ((Scheme.ΓSpecIso _).inv ≫ X₀.presheaf.germ ⊤ x trivial).hom =
      maximalIdeal (X₀.presheaf.stalk x) := by
  subst hx
  rw [germ_eq_toStalk]
  exact map_maximalIdeal_toStalk

theorem flat_germ (x : X₀) (hx : x = x₀) :
    ((Scheme.ΓSpecIso _).inv ≫ X₀.presheaf.germ ⊤ x trivial).hom.Flat := by
  subst hx
  rw [germ_eq_toStalk]
  exact flat_toStalk

variable [Etale f]

theorem maximalIdeal_stalk (hy : f.base y = x₀) :
    maximalIdeal (Y.presheaf.stalk y) = Ideal.span {(ψ f y).hom 2} := by
  have h1 := map_maximalIdeal_of_hom (f.stalkMap y).hom
    (FormallyUnramified.stalkMap f y) (LocallyOfFiniteType.stalkMap f y)
  rw [← h1, ← map_maximalIdeal_germ _ hy, Ideal.map_map, ← CommRingCat.hom_comp, ← ψ_eq,
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton]
  simp

theorem ψ_two_mem (hy : f.base y = x₀) : (ψ f y).hom 2 ∈ (Y.presheaf.stalk y)⁰ := by
  have hf : (ψ f y).hom.Flat := by
    rw [ψ_eq, CommRingCat.hom_comp]
    exact RingHom.Flat.comp (flat_germ _ hy) (Flat.stalkMap f y)
  algebraize [(ψ f y).hom]
  have h2 : (2 : ℤ_[2]) ∈ ℤ_[2]⁰ := mem_nonZeroDivisors_of_ne_zero (by norm_num)
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Y.presheaf.stalk y) h2
  have key : ∀ x, (ψ f y).hom 2 * x = 0 → x = 0 := fun x hx => hreg (by
    show (2 : ℤ_[2]) • x = (2 : ℤ_[2]) • (0 : Y.presheaf.stalk y)
    rw [smul_zero, Algebra.smul_def]; exact hx)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

include f in
theorem isLocallyNoetherian_of_etale : IsLocallyNoetherian Y :=
  LocallyOfFiniteType.isLocallyNoetherian f

omit [Etale f] in
/-- Restriction `Γ(Y ×_X η) → Γ(Spec O_{Y,y} ×_X η)`. -/
abbrev ρ : Γ(pullback f j₀, ⊤) ⟶ Γ(pullback (Y.fromSpecStalk y ≫ f) j₀, ⊤) :=
  (pullback.map _ j₀ f j₀ (Y.fromSpecStalk y) (𝟙 η₀) (𝟙 X₀) (by simp) (by simp)).appTop

omit [Etale f] in
/-- `O_{Y,y} → Γ(Spec O_{Y,y} ×_X η)`. -/
abbrev ι : Y.presheaf.stalk y ⟶ Γ(pullback (Y.fromSpecStalk y ≫ f) j₀, ⊤) :=
  (Scheme.ΓSpecIso _).inv ≫ (pullback.fst (Y.fromSpecStalk y ≫ f) j₀).appTop

omit [Etale f] in
/-- `(a, b)` presents `r` as `a / b`. -/
def IsFrac (r : Γ(pullback (Y.fromSpecStalk y ≫ f) j₀, ⊤))
    (p : Y.presheaf.stalk y × Y.presheaf.stalk y) : Prop :=
  p.1 ∈ (Y.presheaf.stalk y)⁰ ∧ p.2 ∈ (Y.presheaf.stalk y)⁰ ∧ r * (ι f y).hom p.2 = (ι f y).hom p.1

omit [Etale f] in
open Classical in
/-- The order of `r` at `y`: `ord a − ord b` for any presentation `r = a / b`, else `0`. -/
def val (r : Γ(pullback (Y.fromSpecStalk y ≫ f) j₀, ⊤)) : ℤ :=
  if H : ∃ p, IsFrac f y r p then
    ((Ring.ord _ H.choose.1).toNat : ℤ) - (Ring.ord _ H.choose.2).toNat else 0

theorem ord_eq_nat (hy : f.base y = x₀) {c : Y.presheaf.stalk y} (hc : c ∈ (Y.presheaf.stalk y)⁰) :
    ∃ n : ℕ, Ring.ord _ c = n := by
  have := isLocallyNoetherian_of_etale f
  exact ENat.ne_top_iff_exists.1 (ord_ne_top' (maximalIdeal_stalk f y hy) (ψ_two_mem f y hy)
    (nonZeroDivisors.ne_zero hc)) |>.imp fun _ h => h.symm

theorem isFrac_wd (hy : f.base y = x₀) {r} {p q} (hp : IsFrac f y r p) (hq : IsFrac f y r q) :
    ((Ring.ord _ p.1).toNat : ℤ) - (Ring.ord _ p.2).toNat =
      ((Ring.ord _ q.1).toNat : ℤ) - (Ring.ord _ q.2).toNat := by
  obtain ⟨ha, hb, h⟩ := hp
  obtain ⟨ha', hb', h'⟩ := hq
  have hinj := (fibre_facts (Y.fromSpecStalk y ≫ f) (ψ_two_mem f y hy)).1
  have e : p.1 * q.2 = q.1 * p.2 := hinj (by
    simp only [map_mul]
    rw [← h, ← h']
    ring)
  have e' := congrArg (Ring.ord (Y.presheaf.stalk y)) e
  rw [Ring.ord_mul _ hb', Ring.ord_mul _ hb] at e'
  obtain ⟨n1, h1⟩ := ord_eq_nat f y hy ha
  obtain ⟨n2, h2⟩ := ord_eq_nat f y hy hb
  obtain ⟨n3, h3⟩ := ord_eq_nat f y hy ha'
  obtain ⟨n4, h4⟩ := ord_eq_nat f y hy hb'
  rw [h1, h2, h3, h4] at e' ⊢
  simp only [ENat.toNat_natCast]
  have : n1 + n4 = n3 + n2 := by exact_mod_cast e'
  omega

theorem val_eq (hy : f.base y = x₀) {r} {p} (hp : IsFrac f y r p) :
    val f y r = ((Ring.ord _ p.1).toNat : ℤ) - (Ring.ord _ p.2).toNat := by
  have H : ∃ p, IsFrac f y r p := ⟨p, hp⟩
  rw [val, dif_pos H]
  exact isFrac_wd f y hy H.choose_spec hp

theorem exists_isFrac (hy : f.base y = x₀) {r : Γ(pullback (Y.fromSpecStalk y ≫ f) j₀, ⊤)}
    (hr : IsUnit r) : ∃ p, IsFrac f y r p := by
  have := isLocallyNoetherian_of_etale f
  have ht := maximalIdeal_stalk f y hy
  have ht0 := ψ_two_mem f y hy
  obtain ⟨hinj, hsurj⟩ := fibre_facts (Y.fromSpecStalk y ≫ f) ht0
  obtain ⟨c, n, hc⟩ := hsurj r
  change r * (ι f y).hom ((ψ f y).hom 2) ^ n = (ι f y).hom c at hc
  refine ⟨(c, (ψ f y).hom 2 ^ n), mem_nonZeroDivisors_of_span ht ht0 ?_, pow_mem ht0 n, ?_⟩
  · rintro rfl
    rw [map_zero] at hc
    have h0 : (ι f y).hom ((ψ f y).hom 2 ^ n) = (ι f y).hom 0 := by
      rw [map_zero, map_pow]
      obtain ⟨u, rfl⟩ := hr
      calc _ = ↑u⁻¹ * (↑u * ((ι f y).hom ((ψ f y).hom 2)) ^ n) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [hc, mul_zero]
    exact nonZeroDivisors.ne_zero (pow_mem ht0 n) (hinj h0)
  · simpa [map_pow] using hc

theorem val_mul (hy : f.base y = x₀) {r s : Γ(pullback (Y.fromSpecStalk y ≫ f) j₀, ⊤)}
    (hr : IsUnit r) (hs : IsUnit s) : val f y (r * s) = val f y r + val f y s := by
  obtain ⟨p, hp⟩ := exists_isFrac f y hy hr
  obtain ⟨q, hq⟩ := exists_isFrac f y hy hs
  have hpq : IsFrac f y (r * s) (p.1 * q.1, p.2 * q.2) := by
    refine ⟨mul_mem hp.1 hq.1, mul_mem hp.2.1 hq.2.1, ?_⟩
    simp only [map_mul]
    rw [← hp.2.2, ← hq.2.2]
    ring
  rw [val_eq f y hy hp, val_eq f y hy hq, val_eq f y hy hpq]
  simp only
  rw [Ring.ord_mul _ hq.1, Ring.ord_mul _ hq.2.1]
  obtain ⟨n1, h1⟩ := ord_eq_nat f y hy hp.1
  obtain ⟨n2, h2⟩ := ord_eq_nat f y hy hp.2.1
  obtain ⟨n3, h3⟩ := ord_eq_nat f y hy hq.1
  obtain ⟨n4, h4⟩ := ord_eq_nat f y hy hq.2.1
  rw [h1, h2, h3, h4, ← Nat.cast_add, ← Nat.cast_add]
  simp only [ENat.toNat_natCast]
  push_cast
  ring

section Natural

variable {Y Y' : Scheme.{0}} (f : Y ⟶ X₀) [Etale f] (g : Y' ⟶ Y) [Etale (g ≫ f)] (y' : Y')

omit [Etale f] [Etale (g ≫ f)] in
theorem ψ_comp : ψ (g ≫ f) y' = ψ f (g.base y') ≫ g.stalkMap y' := by
  apply Spec.map_injective
  rw [Spec_map_ψ, Spec.map_comp, Spec_map_ψ, Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]

theorem ord_stalkMap (hy : (g ≫ f).base y' = x₀) {c : Y.presheaf.stalk (g.base y')}
    (hc : c ∈ (Y.presheaf.stalk (g.base y'))⁰) :
    (g.stalkMap y').hom c ∈ (Y'.presheaf.stalk y')⁰ ∧
      Ring.ord _ ((g.stalkMap y').hom c) = Ring.ord _ c := by
  have hx : f.base (g.base y') = x₀ := hy
  have := isLocallyNoetherian_of_etale f
  have := isLocallyNoetherian_of_etale (g ≫ f)
  have ht := maximalIdeal_stalk f (g.base y') hx
  have ht0 := ψ_two_mem f (g.base y') hx
  have ht' := maximalIdeal_stalk (g ≫ f) y' hy
  have ht0' := ψ_two_mem (g ≫ f) y' hy
  rw [ψ_comp, CommRingCat.hom_comp, RingHom.comp_apply] at ht' ht0'
  obtain ⟨n, u, hu, rfl⟩ := exists_eq_pow_mul_unit ht (nonZeroDivisors.ne_zero hc)
  rw [map_mul, map_pow]
  have hu' := hu.map (g.stalkMap y').hom
  refine ⟨mem_nonZeroDivisors_of_span ht' ht0' (pow_mul_ne_zero ht0' n hu'), ?_⟩
  rw [ord_pow_mul ht' ht0' n hu', ord_pow_mul ht ht0 n hu]

theorem val_natural (hy : (g ≫ f).base y' = x₀) (G : pullback (g ≫ f) j₀ ⟶ pullback f j₀)
    (hG1 : G ≫ pullback.fst f j₀ = pullback.fst (g ≫ f) j₀ ≫ g)
    (hG2 : G ≫ pullback.snd f j₀ = pullback.snd (g ≫ f) j₀)
    (h : Γ(pullback f j₀, ⊤)) (hu : IsUnit h) :
    val (g ≫ f) y' ((ρ (g ≫ f) y').hom (G.appTop.hom h)) =
      val f (g.base y') ((ρ f (g.base y')).hom h) := by
  have hx : f.base (g.base y') = x₀ := hy
  let PM := pullback.map (Y'.fromSpecStalk y' ≫ g ≫ f) j₀ (Y.fromSpecStalk (g.base y') ≫ f) j₀
    (Spec.map (g.stalkMap y')) (𝟙 η₀) (𝟙 X₀)
    (by rw [Category.comp_id, Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]) (by simp)
  have T1 : ι f (g.base y') ≫ PM.appTop = g.stalkMap y' ≫ ι (g ≫ f) y' := by
    simp only [ι, Category.assoc, ← Scheme.Hom.comp_appTop, PM, pullback.lift_fst]
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  have T2 : ρ f (g.base y') ≫ PM.appTop = G.appTop ≫ ρ (g ≫ f) y' := by
    simp only [ρ, ← Scheme.Hom.comp_appTop]
    congr 1
    apply pullback.hom_ext
    · simp [PM, pullback.map, hG1, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp [PM, pullback.map, hG2, pullback.lift_snd]
  obtain ⟨p, hp⟩ := exists_isFrac f (g.base y') hx (hu.map (ρ f (g.base y')).hom)
  have e1 := ord_stalkMap f g y' hy hp.1
  have e2 := ord_stalkMap f g y' hy hp.2.1
  have hq : IsFrac (g ≫ f) y' ((ρ (g ≫ f) y').hom (G.appTop.hom h))
      ((g.stalkMap y').hom p.1, (g.stalkMap y').hom p.2) := by
    refine ⟨e1.1, e2.1, ?_⟩
    have t1 : ∀ c, PM.appTop.hom ((ι f (g.base y')).hom c) =
        (ι (g ≫ f) y').hom ((g.stalkMap y').hom c) := fun c => by
      rw [← CommRingCat.comp_apply, T1, CommRingCat.comp_apply]
    have t2 : PM.appTop.hom ((ρ f (g.base y')).hom h) = (ρ (g ≫ f) y').hom (G.appTop.hom h) := by
      rw [← CommRingCat.comp_apply, T2, CommRingCat.comp_apply]
    simp only
    rw [← t1, ← t1, ← t2, ← map_mul, hp.2.2]
  rw [val_eq _ _ hy hq, val_eq _ _ hx hp, e1.2, e2.2]

end Natural

theorem val_natural' {Y Y' : Scheme.{0}} (f : Y ⟶ X₀) (f' : Y' ⟶ X₀) [Etale f] [Etale f']
    (g : Y' ⟶ Y) (hgf : g ≫ f = f') (y' : Y') (hy : f'.base y' = x₀)
    (G : pullback f' j₀ ⟶ pullback f j₀) (hG1 : G ≫ pullback.fst f j₀ = pullback.fst f' j₀ ≫ g)
    (hG2 : G ≫ pullback.snd f j₀ = pullback.snd f' j₀) (h : Γ(pullback f j₀, ⊤)) (hu : IsUnit h) :
    val f' y' ((ρ f' y').hom (G.appTop.hom h)) = val f (g.base y') ((ρ f (g.base y')).hom h) := by
  subst hgf
  exact val_natural f g y' hy G hG1 hG2 h hu

theorem val_one {Y : Scheme.{0}} (f : Y ⟶ X₀) [Etale f] (y : Y) (hy : f.base y = x₀) :
    val f y 1 = 0 := by
  have := val_mul f y hy isUnit_one isUnit_one
  rw [mul_one] at this
  omega

theorem mem_closedFibre (V : X₀.Etale) (s : {v : V.left // V.hom.base v ∈ ({x₀} : Set X₀)} → ℤ) :
    s ∈ Scheme.closedFibreSubgroup {x₀} V :=
  fun _ => ⟨⊤, trivial, (Set.finite_singleton x₀).subset (by rintro _ ⟨w, -, rfl⟩; exact w.2)⟩

/-- The section `v ↦ ord_v(h)` of `i_*ℤ` over `V`. -/
def ordFun (V : X₀.Etale) (h : Γ(pullback V.hom j₀, ⊤)ˣ) : Scheme.closedFibreSubgroup {x₀} V :=
  ⟨fun w => val (Y := V.left) V.hom w.1 ((ρ (Y := V.left) V.hom w.1).hom h), mem_closedFibre V _⟩

theorem ordFun_mul (V : X₀.Etale) (h k : Γ(pullback V.hom j₀, ⊤)ˣ) :
    ordFun V (h * k) = ordFun V h + ordFun V k := by
  have := V.prop
  apply Subtype.ext
  funext w
  rw [AddSubgroup.coe_add, Pi.add_apply]
  simp only [ordFun]
  rw [Units.val_mul, map_mul]
  exact val_mul V.hom w.1 w.2 ((Units.isUnit _).map _) ((Units.isUnit _).map _)

/-- The sections over `V` of `ord`: `h ↦ (v ↦ ord_v(h))` on the points `v` over `x`. -/
def ordApp (V : X₀.Etale) :
    Additive Γ(pullback V.hom j₀, ⊤)ˣ →+ Scheme.closedFibreSubgroup {x₀} V :=
  AddMonoidHom.mk' (fun h => ordFun V h.toMul) (fun _ _ => ordFun_mul V _ _)

theorem ordApp_natural {V V' : X₀.Etale} (φ : V' ⟶ V) (h : Γ(pullback V.hom j₀, ⊤)ˣ)
    (w : {v : V'.left // V'.hom.base v ∈ ({x₀} : Set X₀)}) :
    val (Y := V'.left) V'.hom w.1 ((ρ (Y := V'.left) V'.hom w.1).hom
      (((Scheme.Hom.etaleBaseChange j₀).map φ).left.appTop.hom (h : Γ(pullback V.hom j₀, ⊤)))) =
      val (Y := V.left) V.hom (φ.left.base w.1)
        ((ρ (Y := V.left) V.hom (φ.left.base w.1)).hom h) := by
  have := V.prop
  have := V'.prop
  have hφ : φ.left ≫ V.hom = V'.hom := by simpa using φ.w
  exact val_natural' V.hom V'.hom φ.left hφ w.1 w.2 ((Scheme.Hom.etaleBaseChange j₀).map φ).left
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) _ (Units.isUnit _)

theorem ordApp_apply (V : X₀.Etale) (v : V.left) (hv : V.hom.base v ∈ ({x₀} : Set X₀))
    (h : Γ(pullback V.hom j₀, ⊤)ˣ) :
    (ordApp V (Additive.ofMul h)).1 ⟨v, hv⟩ =
      val (Y := V.left) V.hom v ((ρ (Y := V.left) V.hom v).hom h) :=
  rfl

/-- `ord : j_*G_m → i_*ℤ` as a morphism of presheaves on `X_et`. -/
def ordHom : (j₀.etaleDirectImage AddCommGrpCat.{0}).obj η₀.etaleUnits ⟶
    Scheme.closedFibreSections {x₀} where
  app V := AddCommGrpCat.ofHom (ordApp V.unop)
  naturality V V' φ := by
    ext h
    apply Subtype.ext
    funext w
    exact ordApp_natural φ.unop (Additive.toMul h) w

theorem ordHom_apply (V : X₀.Etale) (v : V.left) (hv : V.hom.base v ∈ ({x₀} : Set X₀))
    (h : Γ(pullback V.hom j₀, ⊤)ˣ) :
    ((ordHom.app (op V)).hom (Additive.ofMul h)).1 ⟨v, hv⟩ =
      val (Y := V.left) V.hom v ((ρ (Y := V.left) V.hom v).hom h) :=
  ordApp_apply V v hv h

/-- The order map `ord : j_*G_m → i_*ℤ` on `X = Spec ℤ_2`, `j : Spec ℚ_2 → Spec ℤ_2`,
`Z = {x}` the closed point: on each étale `V`, it is given by the valuation `ord_v` at every
point `v` of `V` lying over `x`.
See more: milne-adt, II §1 'Singular schemes' (`R` a henselian discrete valuation ring,
`G ≃ G_m`). -/
def ordZ2 : j₀.OrderMap {x₀} where
  hom := ordHom
  hom_apply V v hv h a b ha hb hab := by
    have : Etale V.hom := V.prop
    rw [ordHom_apply]
    refine val_eq (p := (a, b)) _ _ hv ⟨ha, hb, hab⟩

end NT.Witnesses.NumberTheory.ArithmeticDuality.Singular
