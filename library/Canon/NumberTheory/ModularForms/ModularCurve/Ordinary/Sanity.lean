import Canon.NumberTheory.ModularForms.ModularCurve.Ordinary
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix

noncomputable section

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace ModularCurveOrdinarySanity

section Hecke

variable {G V : Type*} [Group G] (R : Type*) [Semiring R] [AddCommMonoid V] [Module R V]

/-- If `K g K` is a single left coset `c₀`, then `(T f)(x) = f(x c₀)`. -/
theorem heckeSum_of_eq_singleton (K : Subgroup G) (g : G) (c₀ : G ⧸ K)
    (hS : (Set.range fun k : K => (((k : G) * g : G) : G ⧸ K)) = {c₀}) (f : G → V) (x : G) :
    DoubleCoset.heckeSum R K g f x = f (x * c₀.out) := by
  have hfin : (Set.range fun k : K => (((k : G) * g : G) : G ⧸ K)).Finite := by
    rw [hS]; exact Set.finite_singleton c₀
  have ht : hfin.toFinset = {c₀} := by
    ext c; simp only [Set.Finite.mem_toFinset, hS, Set.mem_singleton_iff, Finset.mem_singleton]
  simp only [DoubleCoset.heckeSum, dif_pos hfin, ht, Finset.sum_singleton,
    LinearMap.funLeft_apply]

/-- `[K g K]` for `g ∈ K` is the identity on right-`K`-invariant functions (`T_1 = 1`).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem heckeSum_of_mem (K : Subgroup G) {g : G} (hg : g ∈ K) (f : G → V)
    (hf : ∀ x, ∀ k ∈ K, f (x * k) = f x) : DoubleCoset.heckeSum R K g f = f := by
  funext x
  have hS : (Set.range fun k : K => (((k : G) * g : G) : G ⧸ K)) = {((1 : G) : G ⧸ K)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨g, hg⟩⁻¹, by
      simp only [InvMemClass.coe_inv, inv_mul_cancel]⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact QuotientGroup.eq.2 (by rw [_root_.mul_one]; exact K.inv_mem (K.mul_mem k.2 hg))
  have hm : ((1 : G) : G ⧸ K).out ∈ K := by
    simpa only [_root_.mul_one, inv_mem_iff] using
      QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : G) : G ⧸ K))
  rw [heckeSum_of_eq_singleton R K g _ hS]
  exact hf x _ hm

/-- At trivial level `K = 1`, `[K g K]` is right translation by `g`: `(T f)(x) = f(x g)`
(not `f(x g⁻¹)`, not `f(g x)`).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem heckeSum_bot (g : G) (f : G → V) (x : G) :
    DoubleCoset.heckeSum R (⊥ : Subgroup G) g f x = f (x * g) := by
  have hS : (Set.range fun k : (⊥ : Subgroup G) =>
      (((k : G) * g : G) : G ⧸ (⊥ : Subgroup G))) = {(g : G ⧸ (⊥ : Subgroup G))} := by
    refine Set.eq_singleton_iff_unique_mem.2
      ⟨⟨1, by simp only [OneMemClass.coe_one, _root_.one_mul]⟩, ?_⟩
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    obtain rfl := Subgroup.mem_bot.1 hk
    simp only [_root_.one_mul]
  have hm := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ (⊥ : Subgroup G)))
  rw [heckeSum_of_eq_singleton R _ g _ hS, inv_mul_eq_one.1 (Subgroup.mem_bot.1 hm)]

/-- For central `g`, `K g K = g K` is one left coset, and `[K g K]` is right
translation by `g` on right-`K`-invariant functions. -/
theorem heckeSum_of_mem_center (K : Subgroup G) {g : G} (hg : g ∈ Subgroup.center G)
    (f : G → V) (hf : ∀ x, ∀ k ∈ K, f (x * k) = f x) (x : G) :
    DoubleCoset.heckeSum R K g f x = f (x * g) := by
  have hS : (Set.range fun k : K => (((k : G) * g : G) : G ⧸ K)) = {(g : G ⧸ K)} := by
    refine Set.eq_singleton_iff_unique_mem.2
      ⟨⟨1, by simp only [OneMemClass.coe_one, _root_.one_mul]⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    change (((k : G) * g : G) : G ⧸ K) = g
    rw [Subgroup.mem_center_iff.1 hg k]
    exact QuotientGroup.eq.2 (by rw [_root_.mul_inv_rev, inv_mul_cancel_right]; exact K.inv_mem k.2)
  have hm := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ K))
  rw [heckeSum_of_eq_singleton R K g _ hS, ← hf _ _ hm, ← _root_.mul_assoc,
    mul_inv_cancel_right]

/-- Degree identity: when `K g K` is a finite union of left cosets, `[K g K]` multiplies a
constant function by their number (one term per left coset, the finite branch taken).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem heckeSum_const (K : Subgroup G) (g : G)
    (h : (Set.range fun k : K => (((k : G) * g : G) : G ⧸ K)).Finite) (v : V) (x : G) :
    DoubleCoset.heckeSum R K g (fun _ => v) x = h.toFinset.card • v := by
  classical
  unfold DoubleCoset.heckeSum
  rw [dif_pos h]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply, Finset.sum_const]

/-- In `S₃`, `⟨(0 1)⟩ = {1, (0 1)}`. -/
theorem mem_zpowers_swap_iff (k : Equiv.Perm (Fin 3)) :
    k ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ↔ k = 1 ∨ k = Equiv.swap 0 1 := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf, orderOf_eq_prime (p := 2) (by decide) (by decide)]
  revert k
  decide

/-- In `S₃` with `K = ⟨(0 1)⟩`, `g = (1 2)`, the left cosets in `K g K` are `g K` and
`(0 1) g K`. -/
theorem range_swap_cosets :
    (Set.range fun k : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) =>
      (((k : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) :
        Equiv.Perm (Fin 3) ⧸ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))) =
      {((Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) :
          Equiv.Perm (Fin 3) ⧸ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)),
        ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) :
          Equiv.Perm (Fin 3) ⧸ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))} := by
  ext c
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.exists,
    exists_prop]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases (mem_zpowers_swap_iff k).1 hk with rfl | rfl
    · left; rw [_root_.one_mul]
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨1, Subgroup.one_mem _, by rw [_root_.one_mul]⟩
    · exact ⟨_, Subgroup.mem_zpowers _, rfl⟩

/-- A genuine two-coset double coset: in `S₃` with `K = ⟨(0 1)⟩` and `g = (1 2)`, `K g K` is the
union of exactly two left cosets, `g K ≠ (0 1) g K`.
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem ncard_swap_cosets :
    (Set.range fun k : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) =>
      (((k : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) :
        Equiv.Perm (Fin 3) ⧸ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))).ncard = 2 := by
  rw [range_swap_cosets]
  refine Set.ncard_pair fun h => ?_
  have h' := (mem_zpowers_swap_iff _).1 (QuotientGroup.eq.1 h)
  revert h'
  decide

/-- On that two-coset double coset, `[K g K]` is multiplication by `2` on constant functions
(not right translation by `g`, which is the identity there, and not the `0` junk branch).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem heckeSum_swap_const (v : V) (x : Equiv.Perm (Fin 3)) :
    DoubleCoset.heckeSum R (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (Equiv.swap 1 2)
      (fun _ => v) x = 2 • v := by
  have hfin : (Set.range fun k : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) =>
      (((k : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) :
        Equiv.Perm (Fin 3) ⧸ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))).Finite :=
    Set.toFinite _
  classical
  unfold DoubleCoset.heckeSum
  rw [dif_pos hfin]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply, Finset.sum_const]
  rw [← Set.ncard_eq_toFinset_card _ hfin, ncard_swap_cosets]

variable (p : ℕ) [Fact p.Prime]

/-- `T_p` is the double coset of `diag(1, ϖ_p)` (not `diag(1, ϖ_p⁻¹)`, not the rational
`diag(1, p)`).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem heckeElement_val :
    (ModularTower.heckeElement p).val =
      diagonal ![1, (ModularTower.padicUniformizer p : 𝔸f)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

open scoped Classical in
/-- `ϖ_p` is `p` at the place `p` and `1` at every other place.
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem padicUniformizer_apply :
    (ModularTower.padicUniformizer p : 𝔸f) (ModularTower.primePlace p) = p ∧
      ∀ v ≠ ModularTower.primePlace p, (ModularTower.padicUniformizer p : 𝔸f) v = 1 := by
  refine ⟨?_, fun v hv => ?_⟩
  · change Pi.mulSingle (M := fun v => v.adicCompletion ℚ) (ModularTower.primePlace p)
      ((p : ℕ) : (ModularTower.primePlace p).adicCompletion ℚ) (ModularTower.primePlace p) = _
    exact Pi.mulSingle_eq_same _ _
  · change Pi.mulSingle (M := fun v => v.adicCompletion ℚ) (ModularTower.primePlace p)
      ((p : ℕ) : (ModularTower.primePlace p).adicCompletion ℚ) v = _
    exact Pi.mulSingle_eq_of_ne hv _

/-- For central `g` (one coset `g K_n`), `[K_n g K_n]` on `levelRep k n` is right translation
by `g`: `(T f)(x) = f(x g)`, not `f(x g⁻¹)`.
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem heckeRep_apply_of_mem_center (k n : ℕ) {g : GL (Fin 2) 𝔸f}
    (hg : g ∈ Subgroup.center _) (f : ModularTower.levelRep k n) (x : GL (Fin 2) 𝔸f) :
    ((ModularTower.heckeRep k n g).hom f).1 x = f.1 (x * g) :=
  heckeSum_of_mem_center ℚ _ hg f.1 f.2 x

/-- At level `0`, `K_0 = ker(GL₂(Ẑ) → GL₂(Ẑ/0)) = 1`. -/
theorem levelSubgroup_zero : ModularTower.levelSubgroup 0 = ⊥ := by
  rw [ModularTower.levelSubgroup]
  have h : Matrix.GeneralLinearGroup.principalCongruenceSubgroupGL2
      (IsDedekindDomain.FiniteAdeleRing.integralAdeles ℤ ℚ) 0 = ⊥ := by
    rw [Matrix.GeneralLinearGroup.principalCongruenceSubgroupGL2, MonoidHom.ker_eq_bot_iff]
    intro a b hab
    refine Units.ext (Matrix.ext fun i j => ?_)
    have := congrArg (fun g => (g.val : Matrix (Fin 2) (Fin 2) _) i j) hab
    simp only [GeneralLinearGroup.map_apply] at this
    rw [Ideal.Quotient.eq, Nat.cast_zero, Ideal.span_singleton_eq_bot.2 rfl,
      Ideal.mem_bot, sub_eq_zero] at this
    exact this
  rw [h, Subgroup.map_bot]

/-- Degenerate level `n = 0`: `K_0 = 1`, and `T_p` on
`levelRep k 0` is right translation by `diag(1, ϖ_p)`, `(T_p f)(x) = f(x diag(1, ϖ_p))`.
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem heckeRep_zero_heckeElement (k : ℕ) (f : ModularTower.levelRep k 0)
    (x : GL (Fin 2) 𝔸f) :
    ((ModularTower.heckeRep k 0 (ModularTower.heckeElement p)).hom f).1 x =
      f.1 (x * ModularTower.heckeElement p) := by
  change DoubleCoset.heckeSum ℚ (ModularTower.levelSubgroup 0) _ f.1 x = _
  rw [levelSubgroup_zero]
  exact heckeSum_bot ℚ _ f.1 x

/-- For central `g`, `h`, `[K_n g K_n]` then `[K_n h K_n]` is `[K_n g h K_n]`. -/
theorem heckeRep_comp_of_mem_center (k n : ℕ) {g h : GL (Fin 2) 𝔸f}
    (hg : g ∈ Subgroup.center _) (hh : h ∈ Subgroup.center _) :
    ModularTower.heckeRep k n g ≫ ModularTower.heckeRep k n h =
      ModularTower.heckeRep k n (g * h) := by
  apply Rep.hom_ext
  ext f : 2
  refine Subtype.ext (funext fun x => ?_)
  change ((ModularTower.heckeRep k n h).hom ((ModularTower.heckeRep k n g).hom f)).1 x =
    ((ModularTower.heckeRep k n (g * h)).hom f).1 x
  rw [heckeRep_apply_of_mem_center k n hh, heckeRep_apply_of_mem_center k n hg,
    heckeRep_apply_of_mem_center k n (Subgroup.mul_mem _ hg hh), _root_.mul_assoc,
    Subgroup.mem_center_iff.1 hg h]

/-- The same on `H^i(GL₂(ℚ)⁺, levelRep k n)`. -/
theorem heckeOperator_comp_of_mem_center (k n i : ℕ) {g h : GL (Fin 2) 𝔸f}
    (hg : g ∈ Subgroup.center _) (hh : h ∈ Subgroup.center _) :
    ModularTower.heckeOperator k n g i ≫ ModularTower.heckeOperator k n h i =
      ModularTower.heckeOperator k n (g * h) i := by
  unfold ModularTower.heckeOperator
  rw [← heckeRep_comp_of_mem_center k n hg hh]
  exact ((groupCohomology.functor ℚ _ i).map_comp _ _).symm

/-- Degenerate case: `[K_n 1 K_n]` is the identity of `H^i(GL₂(ℚ)⁺, levelRep k n)`.
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem heckeOperator_one (k n i : ℕ) : ModularTower.heckeOperator k n 1 i = 𝟙 _ := by
  have h : ModularTower.heckeRep k n 1 = 𝟙 _ := by
    apply Rep.hom_ext
    ext f : 2
    refine Subtype.ext (funext fun x => ?_)
    change ((ModularTower.heckeRep k n 1).hom f).1 x = f.1 x
    rw [heckeRep_apply_of_mem_center k n (Subgroup.one_mem _), _root_.mul_one]
  unfold ModularTower.heckeOperator
  rw [h]
  exact (groupCohomology.functor ℚ _ i).map_id _

/-- `z⁻¹ = diag(u⁻¹, u⁻¹)` is the scalar matrix `u⁻¹ · 1`. -/
theorem heckeScalar_val :
    (ModularTower.heckeScalar p).val = scalar (Fin 2) (ModularTower.idelicScalar p : 𝔸f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `z⁻¹ = diag(u⁻¹, u⁻¹)` is central in `GL₂(𝔸_f)`. -/
theorem heckeScalar_mem_center : ModularTower.heckeScalar p ∈ Subgroup.center _ :=
  Subgroup.mem_center_iff.2 fun g => Units.ext <| by
    rw [Units.val_mul, Units.val_mul, heckeScalar_val]
    exact ((scalar_commute _ (fun r => Commute.all _ r) g.val).eq).symm

/-- `I_p^*` is an automorphism of `H^i(GL₂(ℚ)⁺, levelRep k n)` (the source's assertion),
with inverse `[K_n z K_n]`; `T_p` is not (its eigenvalues `a_p` can be `0`).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem isIso_heckeI (k n i : ℕ) : IsIso (ModularTower.heckeI p k n i) := by
  have hz := heckeScalar_mem_center p
  have hz' := Subgroup.inv_mem _ hz
  refine ⟨ModularTower.heckeOperator k n (ModularTower.heckeScalar p)⁻¹ i, ?_, ?_⟩
  · rw [ModularTower.heckeI, heckeOperator_comp_of_mem_center k n i hz hz', mul_inv_cancel,
      heckeOperator_one]
  · rw [ModularTower.heckeI, heckeOperator_comp_of_mem_center k n i hz' hz, inv_mul_cancel,
      heckeOperator_one]

open scoped Classical in
/-- `(u⁻¹)_v = p⁻¹ · (ϖ_p)_v`. -/
theorem idelicScalar_apply_eq (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    (ModularTower.idelicScalar p : 𝔸f) v = (p : v.adicCompletion ℚ)⁻¹ *
      Pi.mulSingle (M := fun v => v.adicCompletion ℚ) (ModularTower.primePlace p)
        ((p : ℕ) : (ModularTower.primePlace p).adicCompletion ℚ) v := by
  rw [ModularTower.idelicScalar, Units.val_mul]
  change algebraMap ℚ (v.adicCompletion ℚ) ((p : ℚ)⁻¹) *
    (ModularTower.padicUniformizer p : 𝔸f) v = _
  rw [map_inv₀, map_natCast]
  rfl

/-- `u⁻¹ = p⁻¹ · ϖ_p` is `1` at the place `p` and `p⁻¹` at every other place. -/
theorem idelicScalar_apply :
    (ModularTower.idelicScalar p : 𝔸f) (ModularTower.primePlace p) = 1 ∧
      ∀ v ≠ ModularTower.primePlace p,
        (ModularTower.idelicScalar p : 𝔸f) v = (p : v.adicCompletion ℚ)⁻¹ := by
  classical
  have h : (p : (ModularTower.primePlace p).adicCompletion ℚ) ≠ 0 := by
    simpa only [ne_eq, map_natCast] using
      (map_ne_zero (algebraMap ℚ ((ModularTower.primePlace p).adicCompletion ℚ))).2
        (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨?_, fun v hv => ?_⟩
  · rw [idelicScalar_apply_eq, Pi.mulSingle_eq_same]
    exact inv_mul_cancel₀ h
  · rw [idelicScalar_apply_eq, Pi.mulSingle_eq_of_ne hv, _root_.mul_one]

/-- `I_p^*` is `[K_n z⁻¹ K_n]` for `z⁻¹ = diag(u⁻¹, u⁻¹)`, `u⁻¹ = p⁻¹ · ϖ_p`: `u⁻¹` is `p⁻¹` at
every place `ℓ ≠ p` and `1` at `p` (not `p · ϖ_p⁻¹`, which gives the inverse operator
`[K_n z K_n]`, the pull-back along `I_p⁻¹`).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem heckeI_scalar_apply (k n i : ℕ) :
    ModularTower.heckeI p k n i =
        ModularTower.heckeOperator k n (ModularTower.heckeScalar p) i ∧
      (ModularTower.heckeScalar p).val = scalar (Fin 2) (ModularTower.idelicScalar p : 𝔸f) ∧
      (ModularTower.idelicScalar p : 𝔸f) (ModularTower.primePlace p) = 1 ∧
      ∀ v ≠ ModularTower.primePlace p,
        (ModularTower.idelicScalar p : 𝔸f) v = (p : v.adicCompletion ℚ)⁻¹ :=
  ⟨rfl, heckeScalar_val p, idelicScalar_apply p⟩

/-- `diag(ϖ_p, ϖ_p) ∈ GL₂(𝔸_f)`, the element whose double class is `R_p`.
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def rElement : GL (Fin 2) 𝔸f :=
  Units.map (diagonalRingHom (Fin 2) 𝔸f).toMonoidHom
    (MulEquiv.piUnits.symm ![ModularTower.padicUniformizer p, ModularTower.padicUniformizer p])

/-- The rational scalar `p · 1 ∈ GL₂(𝔸_f)` (`p` at every place), the image of the central
`p · 1 ∈ GL₂(ℚ)⁺`.
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def ratScalar : GL (Fin 2) 𝔸f :=
  Units.map (diagonalRingHom (Fin 2) 𝔸f).toMonoidHom
    (MulEquiv.piUnits.symm ![Units.map (algebraMap ℚ 𝔸f).toMonoidHom
        (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)),
      Units.map (algebraMap ℚ 𝔸f).toMonoidHom
        (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))])

/-- `p · 1` is central in `GL₂(𝔸_f)`. -/
theorem ratScalar_mem_center : ratScalar p ∈ Subgroup.center _ :=
  Subgroup.mem_center_iff.2 fun g => Units.ext <| by
    have h : (ratScalar p).val = scalar (Fin 2) (algebraMap ℚ 𝔸f p) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [Units.val_mul, Units.val_mul, h]
    exact ((scalar_commute _ (fun r => Commute.all _ r) g.val).eq).symm

/-- `diag(ϖ_p, ϖ_p) = (p · 1) · z⁻¹`: `ϖ_p = p · u⁻¹` with `u⁻¹ = p⁻¹ · ϖ_p` (not
`p⁻¹ · (p · ϖ_p⁻¹)`, which is `ϖ_p⁻¹`).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem rElement_eq_ratScalar_mul : rElement p = ratScalar p * ModularTower.heckeScalar p := by
  rw [rElement, ratScalar, ModularTower.heckeScalar, ← map_mul, ← map_mul]
  congr 2
  funext j
  fin_cases j <;> exact (mul_inv_cancel_left _ _).symm

/-- Prop. 3.18(ii), the part that fixes the direction of `I_p^*`: on `H^i`,
`R_p = [K_n diag(ϖ_p, ϖ_p) K_n]` is `[K_n (p · 1) K_n]` followed by `I_p^*`. It remains that the
rational scalar `p · 1` acts on `H^i` as `p^k` (see the unproved `heckeOperator_rElement` below).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem heckeOperator_rElement_eq_comp (k n i : ℕ) :
    ModularTower.heckeOperator k n (rElement p) i =
      ModularTower.heckeOperator k n (ratScalar p) i ≫ ModularTower.heckeI p k n i := by
  rw [rElement_eq_ratScalar_mul, ModularTower.heckeI,
    heckeOperator_comp_of_mem_center k n i (ratScalar_mem_center p) (heckeScalar_mem_center p)]

/-- `primePlace p` is Mathlib's place of `ℚ` attached to the prime `p`
(`Rat.HeightOneSpectrum.primesEquiv`).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
theorem primePlace_eq_primesEquiv_symm :
    ModularTower.primePlace p =
      (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm (⟨p, Fact.out⟩ : Nat.Primes) := by
  refine Eq.symm (((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm_apply_eq).2 ?_)
  refine (Subtype.ext (p := Nat.Prime) ?_ : _)
  symm
  change Rat.HeightOneSpectrum.natGenerator _ = p
  have h := Rat.HeightOneSpectrum.span_natGenerator (R := ℤ) (ModularTower.primePlace p)
  have e : ∀ x : ℤ, Rat.IsIntegralClosure.intEquiv ℤ x = x := fun x =>
    map_intCast (Rat.IsIntegralClosure.intEquiv ℤ) x
  have hm : (ModularTower.primePlace p).asIdeal.map (Rat.IsIntegralClosure.intEquiv ℤ) =
      Ideal.span {(p : ℤ)} := by
    rw [ModularTower.primePlace, Ideal.map_span, Set.image_singleton, e]
  rw [hm, Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at h
  simpa only [Int.natAbs_natCast] using h

end Hecke

namespace Scheme

open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Scheme.{u}} {hS : (p : Γ(S, ⊤)) = 0}
  {A : LevelCurve n S}

/-- `q₂ φ₂(E, α) = (E, pα)`: the Verschiebung diagram ends at `E` with the basis `(P, Q)`
multiplied by `p`, i.e. `(E, α ∘ [p]⁻¹) = I_p⁻¹(E, α)` for `α : E_n ≅ (ℤ/n)²` (not the source's
`I_p(E, α) = (E, αp)`), because `V ∘ F = p`.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
theorem targetProj_phi₂ (D : A.FrobeniusVerschiebung p hS) :
    ∃ h : IsLevelStructure A.E.obj n (A.P ^ p) (A.Q ^ p),
      HeckeModuli.targetProj D.phi₂ = Quot.mk _ ⟨A.E, A.P ^ p, A.Q ^ p, h⟩ := by
  have e : ∀ R : 𝟙_ (Over S) ⟶ A.E.obj.X, (R ≫ (CommGrp.forget _).map D.frobenius.hom) ≫
      (CommGrp.forget _).map D.verschiebung.hom = R ^ p := by
    intro R
    have h2 := congrArg (R ≫ ·) D.frobenius_comp_verschiebung
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at h2
    exact (Category.assoc _ _ _).trans (h2.trans ((MonObj.comp_pow (𝟙 A.E.obj.X) p R).trans
      (congrArg (· ^ p) (Category.comp_id R))))
  refine ⟨by rw [← e A.P, ← e A.Q]; exact D.isLevelStructure_verschiebung, ?_⟩
  show Quot.mk _ (LevelCurve.mk A.E _ _ D.isLevelStructure_verschiebung) = _
  congr 2 <;> exact e _

/-- The Frobenius followed by the projection `E^(p) → E` is the absolute Frobenius of `E`.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
theorem frobenius_comp_fst (D : A.FrobeniusVerschiebung p hS)
    (hE : (p : Γ(A.E.obj.X.left, ⊤)) = 0) :
    ((CommGrp.forget _).map D.frobenius.hom).left ≫
        pullback.fst A.E.obj.X.hom (S.absoluteFrobenius p hS) =
      A.E.obj.X.left.absoluteFrobenius p hE := by
  rw [D.frobenius_left]
  exact pullback.lift_fst _ _ _

/-- Over a nonempty base the Frobenius is not an isomorphism: it has degree `p ≠ 1`.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
theorem not_isIso_frobenius [Nonempty S] (D : A.FrobeniusVerschiebung p hS) :
    ¬ IsIso D.frobenius := by
  intro hi
  have : IsIso D.frobenius.hom := inferInstanceAs (IsIso ((IsEllipticCurve S).ι.map D.frobenius))
  have : IsIso ((CommGrp.forget _).map D.frobenius.hom).left :=
    inferInstanceAs (IsIso ((Over.forget S).map ((CommGrp.forget _).map D.frobenius.hom)))
  obtain ⟨s⟩ := ‹Nonempty S›
  have hy := D.isIsogenyOfDegree_frobenius.2
    ((η[(A.E.frobeniusTwist p hS).obj.X].left : S ⟶ _) s)
  rw [Scheme.Hom.finrank_eq_one_of_isIso] at hy
  exact (Fact.out : p.Prime).one_lt.ne hy

/-- Over `S = ∅` any two morphisms in `Over ∅` agree: every object lies over the empty scheme.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
theorem hom_ext_empty {X Y : Over (∅ : Scheme.{0})} (a b : X ⟶ Y) : a = b := by
  have : IsEmpty X.left := Function.isEmpty X.hom.base
  exact Over.OverMorphism.ext ((isInitialOfIsEmpty (X := X.left)).hom_ext _ _)

/-- The trivial group over the empty scheme is an elliptic curve (every condition is vacuous).
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
def emptyEllipticCurve : EllipticCurve (∅ : Scheme.{0}) :=
  ⟨CommGrp.trivial (Over (∅ : Scheme.{0})),
    ⟨inferInstanceAs (IsProper (𝟙 (∅ : Scheme.{0}))),
      ⟨fun x => isEmptyElim (show (∅ : Scheme.{0}) from x)⟩,
      ⟨fun _ _ y => isEmptyElim (y (default : Spec (.of _)))⟩⟩⟩

/-- Over `S = ∅` every pair of sections of a group is a level-`n` structure (vacuous fibres).
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
theorem isLevelStructure_empty (E : CommGrp (Over (∅ : Scheme.{0}))) (n : ℕ)
    (P Q : 𝟙_ (Over (∅ : Scheme.{0})) ⟶ E.X) : IsLevelStructure E n P Q :=
  ⟨MonoidHom.mem_ker.2 (hom_ext_empty _ _), MonoidHom.mem_ker.2 (hom_ext_empty _ _),
    fun K _ _ x => isEmptyElim (x (default : Spec (.of K)))⟩

/-- The trivial curve over `∅` with `P = Q = 0`, a curve with a level-`3` structure.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
def levelCurveEmpty : LevelCurve 3 (∅ : Scheme.{0}) :=
  ⟨emptyEllipticCurve, 𝟙 _, 𝟙 _, isLevelStructure_empty _ 3 _ _⟩

/-- In characteristic `2` over `∅`: `Γ(∅, ⊤)` is the zero ring.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
theorem two_eq_zero_empty : ((2 : ℕ) : Γ((∅ : Scheme.{0}), ⊤)) = 0 := by
  exact Subsingleton.elim _ _

/-- Over `∅` any two objects of `Over ∅` are isomorphic (both are empty).
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
def isoOfEmpty (X Y : Over (∅ : Scheme.{0})) : X ≅ Y :=
  have : IsEmpty X.left := Function.isEmpty X.hom.base
  have : IsEmpty Y.left := Function.isEmpty Y.hom.base
  ⟨Over.homMk ((isInitialOfIsEmpty (X := X.left)).to _)
      ((isInitialOfIsEmpty (X := X.left)).hom_ext _ _),
    Over.homMk ((isInitialOfIsEmpty (X := Y.left)).to _)
      ((isInitialOfIsEmpty (X := Y.left)).hom_ext _ _),
    hom_ext_empty _ _, hom_ext_empty _ _⟩

/-- The unique homomorphism between two elliptic curves over `∅`.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
def homOfEmpty (E E' : EllipticCurve (∅ : Scheme.{0})) : E ⟶ E' :=
  ((IsEllipticCurve _).isoMk
    (CommGrp.mkIso (isoOfEmpty E.obj.X E'.obj.X) (hom_ext_empty _ _) (hom_ext_empty _ _))).hom

/-- Over `∅` every homomorphism of elliptic curves is a `d`-isogeny (no points, all vacuous).
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
theorem isIsogenyOfDegree_empty (d : ℕ) {E E' : EllipticCurve (∅ : Scheme.{0})}
    (φ : E ⟶ E') : EllipticCurve.IsIsogenyOfDegree d φ := by
  have : IsEmpty E.obj.X.left := Function.isEmpty E.obj.X.hom.base
  have : IsEmpty E'.obj.X.left := Function.isEmpty E'.obj.X.hom.base
  have : IsIso ((CommGrp.forget _).map φ.hom).left :=
    ⟨(isInitialOfIsEmpty (X := E'.obj.X.left)).to _,
      (isInitialOfIsEmpty (X := E.obj.X.left)).hom_ext _ _,
      (isInitialOfIsEmpty (X := E'.obj.X.left)).hom_ext _ _⟩
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩,
    fun y => isEmptyElim (E'.obj.X.hom.base y)⟩

end Scheme

/-- Degenerate witness: over `S = ∅` (so `2 = 0` on `S`), Frobenius and Verschiebung of the
trivial curve with its level-`3` structure; `p = 2`, `n = 3`, every field vacuous. This is not
the source's model: no elliptic curve over a nonempty base exists in Mathlib or Canon.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
def frobVerEmpty : Scheme.levelCurveEmpty.FrobeniusVerschiebung 2 Scheme.two_eq_zero_empty :=
  have : IsEmpty Scheme.levelCurveEmpty.E.obj.X.left :=
    Function.isEmpty Scheme.levelCurveEmpty.E.obj.X.hom.base
  { frobenius := Scheme.homOfEmpty _ _
    frobenius_left :=
      (AlgebraicGeometry.isInitialOfIsEmpty (X := Scheme.levelCurveEmpty.E.obj.X.left)).hom_ext _ _
    verschiebung := Scheme.homOfEmpty _ _
    frobenius_comp_verschiebung := Scheme.hom_ext_empty _ _
    isIsogenyOfDegree_frobenius := Scheme.isIsogenyOfDegree_empty 2 _
    isIsogenyOfDegree_verschiebung := Scheme.isIsogenyOfDegree_empty 2 _
    isLevelStructure_frobenius := Scheme.isLevelStructure_empty _ 3 _ _
    isLevelStructure_verschiebung := Scheme.isLevelStructure_empty _ 3 _ _ }

end ModularCurveOrdinarySanity
