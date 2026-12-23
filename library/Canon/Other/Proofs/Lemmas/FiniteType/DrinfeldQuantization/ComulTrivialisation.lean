import Canon.Other.Proofs.Lemmas.Algebra.Lie.AdjointLocallyFinite
import Canon.Other.Proofs.Lemmas.Algebra.Lie.SeriesConjugation
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.InvariantTwist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Substitution
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.LegCalculus

/-!
# Trivialising deformed coproducts of an enveloping algebra

For a Lie algebra `g` over a commutative algebra over a field of characteristic zero, spanned by a
form with non-degenerate Killing form, the first cohomology in the adjoint module `U(g)^{⊗n}`
vanishes. So every deformation of the coproduct of `U(g)` that keeps the counit is the twist of
the undeformed one by a twist starting with one.

## Main results

* `Canon.ComulTrivialisation.exists_eq_commutator`: the first cohomology vanishes.
* `Canon.ComulTrivialisation.exists_twistComul_eq`: the coproduct is trivialised.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.ComulTrivialisation

open Canon.FiniteType Canon.FiniteType.EnvelopingPower PowerSeries

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The diagonal embedding `x ↦ x ⊗ 1 ⊗ ⋯ + ⋯ + 1 ⊗ ⋯ ⊗ x` of `g`. -/
abbrev diag (n : ℕ) : g →ₗ⁅k⁆ EnvelopingPower k g n :=
  legFibre (fun _ : Fin n => some (0 : Fin 1)) 0

theorem diag_apply (n : ℕ) (x : g) : diag k g n x = ∑ i, leg i x := by
  simp [legFibre_apply]

section Cohomology

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [Algebra K k] {n : ℕ}

/-- The diagonal adjoint action on `U(g)^{⊗n}` is locally finite for a finite-dimensional form
`j : L → g`. -/
theorem isLocallyFinite (j : L → g) (hadd : ∀ x y, j (x + y) = j x + j y)
    (hsmul : ∀ (r : K) x, j (r • x) = algebraMap K k r • j x)
    (hlie : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆) (hspan : Submodule.span k (Set.range j) = ⊤)
    (a : EnvelopingPower k g n) :
    AdjointLocallyFinite.IsLocallyFinite K (fun x => diag k g n (j x)) a := by
  refine AdjointLocallyFinite.exists_stable_submodule
    (k := k) (BraidedPair.adjoin_leg (k := k) (g := g)) ?_ a
  rintro _ ⟨⟨i, x⟩, rfl⟩
  have hx : x ∈ Submodule.span k (Set.range j) := hspan ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    let f : L →ₗ[K] EnvelopingPower k g n :=
      { toFun := fun y => leg (k := k) i (j y)
        map_add' := fun y z => by simp only [hadd, map_add]
        map_smul' := fun r y => by
          simp only [hsmul, map_smul, RingHom.id_apply, algebraMap_smul] }
    refine ⟨LinearMap.range f, LinearMap.range_eq_map f ▸ Module.Finite.fg_top.map f,
      ⟨x, rfl⟩, fun y w hw => ?_⟩
    obtain ⟨z, rfl⟩ := hw
    refine ⟨⁅y, z⁆, ?_⟩
    change leg i (j ⁅y, z⁆) = diag k g n (j y) * leg i (j z) - leg i (j z) * diag k g n (j y)
    rw [diag_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i, hlie, LieHom.map_lie, LieRing.of_associative_ring_bracket]
    · exact fun l _ hl => sub_eq_zero.2 (commute_leg hl _ _).eq
    · simp
  | zero =>
    simpa using AdjointLocallyFinite.isLocallyFinite_algebraMap (K := K) (k := k)
      (A := EnvelopingPower k g n) (d := fun x => diag k g n (j x)) 0
  | add x y _ _ hx hy => simpa using hx.add hy
  | smul r x _ hx =>
    simpa [← Algebra.smul_def] using
      (AdjointLocallyFinite.isLocallyFinite_algebraMap (K := K) (k := k) r).mul hx

/-- One-cocycles of `g` in the diagonal adjoint module `U(g)^{⊗n}` are inner, if `g` has a form
with non-degenerate Killing form over a field of characteristic zero. -/
theorem exists_eq_commutator [CharZero K] [LieAlgebra.IsKilling K L] (j : L → g)
    (hadd : ∀ x y, j (x + y) = j x + j y)
    (hsmul : ∀ (r : K) x, j (r • x) = algebraMap K k r • j x)
    (hlie : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆) (hspan : Submodule.span k (Set.range j) = ⊤)
    (c : g →ₗ[k] EnvelopingPower k g n)
    (hc : ∀ x y, c ⁅x, y⁆ =
      diag k g n x * c y - c y * diag k g n x - (diag k g n y * c x - c x * diag k g n y)) :
    ∃ m, ∀ x, c x = diag k g n x * m - m * diag k g n x :=
  AdjointLocallyFinite.exists_eq_commutator j hadd hsmul hlie hspan _
    (isLocallyFinite j hadd hsmul hlie hspan) c hc

end Cohomology

section Legs

variable {m n : ℕ}

/-- The counit maps are maps of legs. -/
theorem counitLeg_eq :
    HAdic.counitLeg (envelopingCounit k g) 0 =
        legMap (k := k) (g := g) ![some (1 : Fin 2)] ∧
      HAdic.counitLeg (envelopingCounit k g) 1 = legMap (k := k) (g := g) ![some (0 : Fin 2)] := by
  constructor <;> refine BraidedPair.algHom_ext (n := 2) fun i x ↦ ?_ <;>
    refine (tensorPowerLift_single _ _ i _).trans ?_ <;>
    rw [legMap_leg] <;>
    fin_cases i <;>
    simp [envelopingCounit, Fin.insertNth, Fin.succAboveCases] <;> rfl

/-- A series commuting with every leg commutes with every series. -/
theorem commute_of_legs {c : PowerSeries (EnvelopingPower k g n)}
    (h : ∀ i x, Commute c (C (leg (k := k) i x))) (v : PowerSeries (EnvelopingPower k g n)) :
    Commute c v := by
  have hall : ∀ a, Commute c (C a) := fun a => by
    have ha : a ∈ Algebra.adjoin k (Set.range fun p : Fin n × g ↦ leg (k := k) p.1 p.2) := by
      rw [BraidedPair.adjoin_leg]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem _ hp => obtain ⟨⟨i, x⟩, rfl⟩ := hp; exact h i x
    | algebraMap r =>
      rw [← algebraMap_apply (r := r)]
      exact Algebra.commute_algebraMap_right r c
    | add a b _ _ ha hb => rw [map_add]; exact ha.add_right hb
    | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul_right hb
  refine PowerSeries.ext fun N => ?_
  have hc : ∀ i a, coeff i c * a = a * coeff i c := fun i a => by
    simpa [coeff_mul_C, coeff_C_mul] using congrArg (coeff i) (hall a).eq
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => hc p.2 _

/-- A map of legs that leaves leg `l` empty has values commuting with that leg. -/
theorem commute_legMapSeries_C_leg (f : Fin n → Option (Fin m)) {l : Fin n} (hl : f l = none)
    (v : PowerSeries (EnvelopingPower k g m)) (x : g) :
    Commute (legMapSeries f v) (C (leg (k := k) l x)) := by
  refine PowerSeries.ext fun N => ?_
  rw [coeff_mul_C, coeff_C_mul, coeff_legMapSeries]
  generalize coeff N v = w
  have hw : w ∈ Algebra.adjoin k (Set.range fun q : Fin m × g ↦ leg (k := k) q.1 q.2) := by
    rw [BraidedPair.adjoin_leg]; trivial
  induction hw using Algebra.adjoin_induction with
  | mem _ hp =>
    obtain ⟨⟨z, y⟩, rfl⟩ := hp
    rw [legMap_leg, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => (commute_leg (fun h => ?_) _ _).eq
    simp [h, hl] at hb
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | add a b _ _ ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

end Legs

/-- A series in two legs whose counit images are central is normalised by a central factor. -/
theorem exists_central_normalisation (F : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (h0 : coeff 0 F.val = 1)
    (hc : ∀ j x, Commute (legMapSeries ![some j] F.val) (C (leg (k := k) (0 : Fin 1) x))) :
    ∃ G : (PowerSeries (EnvelopingPower k g 2))ˣ, coeff 0 G.val = 1 ∧
      (∀ v, Commute G.val v) ∧ ∀ j : Fin 2, legMapSeries ![some j] (F.val * G.val) = 1 := by
  let c : Fin 2 → (PowerSeries (EnvelopingPower k g 1))ˣ := fun j =>
    Units.map (legMapSeries ![some j]).toMonoidHom F
  let e : Fin 1 → Option (Fin 1) := ![none]
  let p : Fin 2 → Fin 2 → Option (Fin 1) := ![![some 0, none], ![none, some 0]]
  let η : PowerSeries (EnvelopingPower k g 1) := legMapSeries e (c 0).val
  have hce : ∀ j, legMapSeries e (c j).val = η := fun j => by
    change legMapSeries e (legMapSeries _ _) = legMapSeries e (legMapSeries _ _)
    rw [legMapSeries_legMapSeries, legMapSeries_legMapSeries]
    exact congrArg (legMapSeries · F.val) (funext fun a => by fin_cases a; rfl)
  have hee : ∀ v : PowerSeries (EnvelopingPower k g 1),
      legMapSeries e (legMapSeries e v) = legMapSeries e v := fun v =>
    (legMapSeries_legMapSeries _ _ v).trans
      (congrArg (legMapSeries · v) (funext fun a => by fin_cases a; rfl))
  have hcen : ∀ (j : Fin 2) (v : PowerSeries (EnvelopingPower k g 1)),
      Commute (↑(c j)⁻¹) v := fun j v =>
    (commute_of_legs (fun i x => by rw [Subsingleton.elim i 0]; exact hc j x) v).units_inv_left
  have hη : ∀ v, Commute η v := commute_of_legs fun i x => by
    rw [Subsingleton.elim i 0]
    exact commute_legMapSeries_C_leg e rfl _ x
  have hp : ∀ (i : Fin 2) (v : PowerSeries (EnvelopingPower k g 1)), (∀ u, Commute v u) →
      ∀ u, Commute (legMapSeries (p i) v) u := fun i v hv => commute_of_legs fun l x => by
    by_cases hl : l = i
    · subst hl
      have h := (hv (C (leg (k := k) (0 : Fin 1) x))).map (legMapSeries (p l))
      have e : legMap (p l) (leg (k := k) (0 : Fin 1) x) = leg l x := by
        rw [legMap_leg]
        fin_cases l <;> simp [p, Finset.sum_filter, Fin.sum_univ_two]
      rwa [legMapSeries, PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, e] at h
    · refine commute_legMapSeries_C_leg _ ?_ _ x
      fin_cases i <;> fin_cases l <;> first | exact absurd rfl hl | rfl
  let G : (PowerSeries (EnvelopingPower k g 2))ˣ :=
    Units.map (legMapSeries (p 0)).toMonoidHom (c 0)⁻¹ *
      Units.map (legMapSeries (p 1)).toMonoidHom (c 1)⁻¹ *
      Units.map (legMapSeries (p 1)).toMonoidHom (Units.map (legMapSeries e).toMonoidHom (c 0))
  have hG : G.val = legMapSeries (p 0) ↑(c 0)⁻¹ * legMapSeries (p 1) ↑(c 1)⁻¹ *
      legMapSeries (p 1) η := rfl
  have hkeep : ∀ (i : Fin 2) (v : PowerSeries (EnvelopingPower k g 1)),
      legMapSeries ![some i] (legMapSeries (p i) v) = v := fun i v => by
    rw [legMapSeries_legMapSeries,
      show (fun a => (![some i] a).bind (p i)) = (some : Fin 1 → _) from
        funext fun a => by fin_cases i <;> fin_cases a <;> rfl,
      legMapSeries_some]
  have hdrop : ∀ i i' : Fin 2, i ≠ i' → ∀ v : PowerSeries (EnvelopingPower k g 1),
      legMapSeries ![some i] (legMapSeries (p i') v) = legMapSeries e v := fun i i' h v =>
    (legMapSeries_legMapSeries _ _ v).trans (congrArg (legMapSeries · v) (funext fun a => by
      fin_cases i <;> fin_cases i' <;> fin_cases a <;> first | exact absurd rfl h | rfl))
  have hinv : ∀ i, legMapSeries e (↑(c i)⁻¹ : PowerSeries (EnvelopingPower k g 1)) * η = 1 :=
    fun i => by rw [← hce i, ← map_mul, Units.inv_mul, map_one]
  refine ⟨G, ?_, ?_, fun j => ?_⟩
  · have h1 : ∀ {a b : ℕ} (f : Fin b → Option (Fin a))
        (u : PowerSeries (EnvelopingPower k g a)),
        coeff 0 u = 1 → coeff 0 (legMapSeries f u) = 1 := fun f u hu => by
      rw [coeff_legMapSeries, hu, map_one]
    have hci : ∀ j, coeff 0 (↑(c j)⁻¹ : PowerSeries (EnvelopingPower k g 1)) = 1 := fun j => by
      have h := congrArg (coeff 0) (c j).inv_mul
      rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        show coeff 0 (c j).val = 1 from h1 _ _ h0, mul_one, coeff_one, if_pos rfl] at h
      exact h
    simp only [hG, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      h1 _ _ (hci _), h1 _ _ (show coeff 0 η = 1 from h1 _ _ (h1 _ _ h0)), mul_one]
  · intro v
    rw [hG]
    exact (((hp 0 _ (hcen 0)) v).mul_left (hp 1 _ (hcen 1) v)).mul_left (hp 1 _ hη v)
  · rw [map_mul, hG, map_mul, map_mul]
    fin_cases j
    · change (c 0).val * (legMapSeries ![some (0 : Fin 2)] _ * legMapSeries ![some (0 : Fin 2)] _ *
        legMapSeries ![some (0 : Fin 2)] _) = 1
      rw [hkeep, hdrop 0 1 (by decide), hdrop 0 1 (by decide),
        show legMapSeries e η = η from hee _, mul_assoc, hinv, mul_one, Units.mul_inv]
    · change (c 1).val * (legMapSeries ![some (1 : Fin 2)] _ * legMapSeries ![some (1 : Fin 2)] _ *
        legMapSeries ![some (1 : Fin 2)] _) = 1
      rw [hkeep, hkeep, hdrop 1 0 (by decide), ← (hcen 1 _).eq, mul_assoc _ (legMapSeries e _) η,
        hinv, mul_one, Units.mul_inv]

/-- A deformation of the coproduct of `U(g)` that keeps the counit is the twist of `Δ₀` by a twist
starting with one, when `g` has a form with non-degenerate Killing form over a field of
characteristic zero. -/
theorem exists_twistComul_eq {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsKilling K L] [Algebra K k]
    (j : L → g) (hadd : ∀ x y, j (x + y) = j x + j y)
    (hsmul : ∀ (r : K) x, j (r • x) = algebraMap K k r • j x)
    (hlie : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆) (hspan : Submodule.span k (Set.range j) = ⊤)
    (Δ : UniversalEnvelopingAlgebra k g →ₐ[k]
      PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))
    (h0 : ∀ x, coeff 0 (Δ (UniversalEnvelopingAlgebra.ι k x)) = diag k g 2 x)
    (hl : ∀ x, PowerSeries.mapAlgHom (HAdic.counitLeg (envelopingCounit k g) 0) (Δ x) =
      legSeries 0 (C x))
    (hr : ∀ x, PowerSeries.mapAlgHom (HAdic.counitLeg (envelopingCounit k g) 1) (Δ x) =
      legSeries 0 (C x)) :
    ∃ F : (PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))ˣ,
      HAdic.IsTwist (envelopingCounit k g) F ∧ coeff 0 F.val = 1 ∧
        HAdic.twistComul (envelopingComul k g) F = Δ := by
  obtain ⟨F, hF0, hF⟩ := SeriesConjugation.exists_conjugate (diag k g 2)
    (Δ.toLinearMap ∘ₗ (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ _).toLinearMap)
    (exists_eq_commutator j hadd hsmul hlie hspan)
    (fun x y => by
      simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
        LieRing.of_associative_ring_bracket, AlgHom.toLinearMap_apply, map_sub, map_mul])
    (fun x => h0 x)
  have hD : ∀ x, envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) = C (diag k g 2 x) :=
    fun x => by
    simp [envelopingComul, constSeries, diag,
      show (![some (0 : Fin 1), some 0] : Fin 2 → Option (Fin 1)) = fun _ => some 0 from
        funext fun i => by fin_cases i <;> rfl]
  have hFx : ∀ x, F.val * C (diag k g 2 x) = Δ (UniversalEnvelopingAlgebra.ι k x) * F.val := hF
  obtain ⟨G, hG0, hGc, hGj⟩ := exists_central_normalisation F hF0 fun i x => by
    have h := congrArg (legMapSeries ![some i]) (hFx x)
    have hΔ : legMapSeries ![some i] (Δ (UniversalEnvelopingAlgebra.ι k x)) =
        C (leg (k := k) (0 : Fin 1) x) := by
      have e : ∀ l : Fin 2, HAdic.counitLeg (envelopingCounit k g) l =
          legMap (k := k) (g := g) ![some i] → PowerSeries.mapAlgHom
            (HAdic.counitLeg (envelopingCounit k g) l) (Δ (UniversalEnvelopingAlgebra.ι k x)) =
            legSeries 0 (C (UniversalEnvelopingAlgebra.ι k x)) →
          legMapSeries ![some i] (Δ (UniversalEnvelopingAlgebra.ι k x)) =
            C (leg (k := k) (0 : Fin 1) x) := fun l hl h => by
        rw [hl] at h
        refine h.trans (PowerSeries.ext fun n => ?_)
        rcases n with _ | n <;> simp [legSeries, PowerSeries.mapAlgHom_apply, leg, coeff_C]
      fin_cases i
      · exact e 1 counitLeg_eq.2 (hr _)
      · exact e 0 counitLeg_eq.1 (hl _)
    have hd : legMapSeries ![some i] (C (diag k g 2 x)) = C (leg (k := k) (0 : Fin 1) x) := by
      rw [legMapSeries, PowerSeries.map_C]
      refine congrArg C ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, diag_apply, map_sum, legMap_leg]
      fin_cases i <;> simp [Fin.sum_univ_two]
    rw [map_mul, map_mul, hΔ, hd] at h
    exact h
  refine ⟨F * G, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [counitLeg_eq.1]; exact hGj 1
  · rw [counitLeg_eq.2]; exact hGj 0
  · rw [Units.val_mul, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hF0, hG0,
      mul_one]
  · refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)
    change (F * G).val * envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) * (F * G)⁻¹.val =
      Δ (UniversalEnvelopingAlgebra.ι k x)
    rw [hD, Units.val_mul, mul_assoc F.val, (hGc _).eq, ← mul_assoc, hFx, mul_assoc (Δ _),
      ← Units.val_mul, mul_assoc, Units.mul_inv, mul_one]

/-- An algebra map from `U(g)` to a commutative algebra kills `g`, when `g` is spanned by a form
with non-degenerate Killing form: in particular a deformed counit is the counit. -/
theorem algHom_ι_eq_zero {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L] [Algebra K k]
    (j : L → g) (hadd : ∀ x y, j (x + y) = j x + j y)
    (hsmul : ∀ (r : K) x, j (r • x) = algebraMap K k r • j x)
    (hlie : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆) (hspan : Submodule.span k (Set.range j) = ⊤)
    {B : Type*} [CommRing B] [Algebra k B] (φ : UniversalEnvelopingAlgebra k g →ₐ[k] B) (x : g) :
    φ (UniversalEnvelopingAlgebra.ι k x) = 0 := by
  have hbr : ∀ a b : g, φ (UniversalEnvelopingAlgebra.ι k ⁅a, b⁆) = 0 := fun a b => by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, mul_comm,
      sub_self]
  have hj : ∀ a : L, φ (UniversalEnvelopingAlgebra.ι k (j a)) = 0 := fun a => by
    have ha : a ∈ (⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ : LieIdeal K L).toSubmodule := by
      rw [Whitehead.lie_self]; exact Submodule.mem_top
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at ha
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨u, -, v, -, rfl⟩ := h; rw [hlie, hbr]
    | zero =>
      have h0 : j 0 = 0 := by simpa using hsmul 0 0
      rw [h0, map_zero, map_zero]
    | add u v _ _ hu hv => rw [hadd, map_add, map_add, hu, hv, add_zero]
    | smul r u _ hu => rw [hsmul, map_smul, map_smul, hu, smul_zero]
  have hx : x ∈ Submodule.span k (Set.range j) := hspan ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨a, rfl⟩ := h; exact hj a
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | smul r u _ hu => rw [map_smul, map_smul, hu, smul_zero]

/-- The twist that trivialises a coproduct commutes with the undeformed coproduct of every element
whose coproduct is not deformed. -/
theorem commute_of_twistComul_eq
    {F : (PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))ˣ}
    {Δ : UniversalEnvelopingAlgebra k g →ₐ[k]
      PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g)}
    (hF : HAdic.twistComul (envelopingComul k g) F = Δ) {u : UniversalEnvelopingAlgebra k g}
    (hu : Δ u = envelopingComul k g u) : Commute F.val (envelopingComul k g u) := by
  have h : F.val * envelopingComul k g u * F⁻¹.val = envelopingComul k g u :=
    (AlgHom.congr_fun hF u).trans hu
  have h' := congrArg (· * F.val) h
  rwa [mul_assoc, Units.inv_mul, mul_one] at h'

end Canon.ComulTrivialisation

end
