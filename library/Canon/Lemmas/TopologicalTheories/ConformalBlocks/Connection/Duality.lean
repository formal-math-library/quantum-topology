/-
Residue duality between the tuples of expansions of functions and those of forms.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.GlobalTails
import Canon.Lemmas.ConformalBlock.Sugawara.VectorFields

/-!
# Residue duality for a tuple of vector fields

Let `E` be the tuples of expansions at finitely many points of the functions holomorphic off them,
`E^⊥` the tuples orthogonal to it under the sum of the residues of products, and `ℓ` the expansions
of a holomorphic vector field.  If `ℓ` maps holomorphic forms and one form of the second kind for
each polar term into `E`, it maps all of `E^⊥` into `E`.  The polar monomials are, up to `E` and
power series, combinations of finitely many tuples `φ`, with holomorphic forms as coefficients.
The regular parts `R` left over give forms in `E^⊥` with one pole, and a number made from `φ`, `R`
and `ℓ` is a sixth of the residue of `ℓ` times the series of the projective connection.

## Main definitions

* `FarTopology.ConformalBlocks.Connection.residueSum`: the sum of the residues of products.
* `FarTopology.ConformalBlocks.Connection.IsFieldData`: what is used of a vector field.
* `FarTopology.ConformalBlocks.Connection.Reduction`: the reduction of the polar monomials.

## Main results

* `FarTopology.ConformalBlocks.Connection.IsFieldData.mul_mem_of_orthogonal`.
* `FarTopology.ConformalBlocks.Connection.Reduction.scalar_eq`.
-/

open Finset HahnSeries
open CFT.InsertionData (powerTuples monomialTuples monomialTuples_sup_powerTuples polarMonomial)

noncomputable section


namespace FarTopology.ConformalBlocks.Connection

/-- A scalar times a product of series, on the left factor. -/
theorem series_smul_mul (a : ℂ) (f g : LaurentSeries ℂ) : (a • f) * g = a • (f * g) := by
  rw [← C_mul_eq_smul, ← C_mul_eq_smul, mul_assoc]

/-- A scalar times a product of series, on the right factor. -/
theorem series_mul_smul (a : ℂ) (f g : LaurentSeries ℂ) : f * (a • g) = a • (f * g) := by
  rw [← C_mul_eq_smul, ← C_mul_eq_smul, mul_left_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The monomial `s ^ p` at one point. -/
def monomialAt (i : ι) (p : ℤ) : ι → LaurentSeries ℂ :=
  Pi.single i (single p (1 : ℂ))

/-- The sum over the points of the residues of the products. -/
def residueSum : (ι → LaurentSeries ℂ) →ₗ[ℂ] (ι → LaurentSeries ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f t => ∑ i, (f i * t i).coeff (-1))
    (fun f g t => by simp [add_mul, Finset.sum_add_distrib])
    (fun a f t => by simp [series_smul_mul, Finset.mul_sum])
    (fun f t u => by simp [mul_add, Finset.sum_add_distrib])
    (fun a f t => by simp [series_mul_smul, Finset.mul_sum])

omit [DecidableEq ι] in
/-- The sum of residues as a formula. -/
theorem residueSum_apply (f t : ι → LaurentSeries ℂ) :
    residueSum f t = ∑ i, (f i * t i).coeff (-1) := rfl

/-- A monomial at one point reads one coefficient. -/
theorem residueSum_monomialAt (i : ι) (p : ℤ) (t : ι → LaurentSeries ℂ) :
    residueSum (monomialAt i p) t = (t i).coeff (-1 - p) := by
  rw [residueSum_apply, Finset.sum_eq_single i (fun j _ hj => by simp [monomialAt, hj])
    (fun h => absurd (Finset.mem_univ i) h), monomialAt, Pi.single_eq_same]
  have h := coeff_single_mul_add (r := (1 : ℂ)) (b := p) (a := -1 - p) (x := t i)
  rwa [sub_add_cancel, one_mul] at h

/-- The residue pairing of the Kac–Moody cocycle, summed over the points. -/
def pairingSum : (ι → LaurentSeries ℂ) →ₗ[ℂ] (ι → LaurentSeries ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, (LaurentSeries.residuePairing ℂ).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

omit [DecidableEq ι] in
/-- The summed pairing as a formula. -/
theorem pairingSum_apply (f g : ι → LaurentSeries ℂ) :
    pairingSum f g = ∑ i, LaurentSeries.residuePairing ℂ (f i) (g i) := by
  simp [pairingSum]

/-- The derivatives of a tuple of series. -/
def differential : (ι → LaurentSeries ℂ) →ₗ[ℂ] ι → LaurentSeries ℂ where
  toFun g i := single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (g i)
  map_add' g h := funext fun i => by simp [mul_add]
  map_smul' a g := funext fun i => by simp [series_mul_smul]

omit [DecidableEq ι] in
/-- The pairing is the residue of the first derivative times the second, with a sign exchanged. -/
theorem pairingSum_eq (f g : ι → LaurentSeries ℂ) :
    pairingSum f g = -residueSum f (differential g) := by
  rw [pairingSum_apply, residueSum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := (0 : ℤ))
    (x := f i * LaurentSeries.eulerDerivation ℂ (g i))
  rw [zero_add, one_mul] at h
  rw [show f i * differential g i = single (-1 : ℤ) (1 : ℂ) *
      (f i * LaurentSeries.eulerDerivation ℂ (g i)) from mul_left_comm _ _ _, h]
  have h0 : (LaurentSeries.eulerDerivation ℂ (f i * g i)).coeff 0 = 0 := by
    rw [LaurentSeries.coeff_eulerDerivation]
    simp
  rw [Derivation.leibniz, coeff_add, smul_eq_mul, smul_eq_mul, add_comm,
    mul_comm (g i)] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- The tuple of power series whose coefficient of `s ^ k` at `j` is the value of a functional at
`s ^ (-k - 1)` at `j`. -/
def dualSeries (lam : (ι → LaurentSeries ℂ) →ₗ[ℂ] ℂ) : ι → LaurentSeries ℂ := fun j =>
  HahnSeries.ofSuppBddBelow (fun n : ℤ => if 0 ≤ n then lam (monomialAt j (-1 - n)) else 0)
    ⟨0, fun _ hn => le_of_not_gt fun hlt => hn (if_neg (not_le.2 hlt))⟩

omit [Fintype ι] in
/-- The coefficients of the dual series. -/
theorem coeff_dualSeries (lam : (ι → LaurentSeries ℂ) →ₗ[ℂ] ℂ) (j : ι) (n : ℤ) :
    (dualSeries lam j).coeff n = if 0 ≤ n then lam (monomialAt j (-1 - n)) else 0 := rfl

omit [Fintype ι] in
/-- The dual series are power series. -/
theorem dualSeries_mem (lam : (ι → LaurentSeries ℂ) →ₗ[ℂ] ℂ) :
    dualSeries lam ∈ powerTuples ι := fun j n hn => by
  rw [coeff_dualSeries, if_neg (not_le.2 hn)]

omit [DecidableEq ι] in
/-- Two tuples of power series have no residues. -/
theorem residueSum_eq_zero_of_mem {f t : ι → LaurentSeries ℂ} (hf : f ∈ powerTuples ι)
    (ht : t ∈ powerTuples ι) : residueSum f t = 0 :=
  Finset.sum_eq_zero fun i _ =>
    LaurentSeries.coeff_mul_eq_zero_of_lt (hf i) (ht i) (by omega)

/-- A functional which vanishes on power series is the residue against its dual series. -/
theorem residueSum_dualSeries {lam : (ι → LaurentSeries ℂ) →ₗ[ℂ] ℂ}
    (hlam : ∀ t ∈ powerTuples ι, lam t = 0) (t : ι → LaurentSeries ℂ) :
    residueSum t (dualSeries lam) = lam t := by
  have ht : t ∈ monomialTuples ι ⊔ powerTuples ι := monomialTuples_sup_powerTuples.ge trivial
  obtain ⟨m, hm, p, hp, rfl⟩ := Submodule.mem_sup.1 ht
  rw [map_add, map_add, LinearMap.add_apply, hlam p hp,
    residueSum_eq_zero_of_mem hp (dualSeries_mem lam), add_zero, add_zero]
  clear ht
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, k⟩, rfl⟩ := hx
    change residueSum (monomialAt j _) _ = lam (monomialAt j _)
    rw [residueSum_monomialAt, coeff_dualSeries, if_pos (by simp), sub_sub_cancel]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

variable (E : Submodule ℂ (ι → LaurentSeries ℂ))

/-- What the action of a vector field on the blocks uses: `E` is closed under products, its power
series are constant on each class of `base`, the indicators of the classes lie in it, and it
contains for each point a tuple with its only pole at the base point of the class which is not
constant at the point; the forms `η` with one pole are orthogonal to it; the field `ℓ` maps these
and all orthogonal power series into it; and the derivative of `ℓ ω`, for such a series `ω`, is
the combination of the `η` with the same polar parts. -/
structure IsFieldData (base : ι → ι) (ℓ : ι → LaurentSeries ℂ)
    (η : ι → ℕ → ι → LaurentSeries ℂ) : Prop where
  base_base : ∀ i, base (base i) = base i
  finite : Module.Finite ℂ ((ι → LaurentSeries ℂ) ⧸ (E ⊔ powerTuples ι))
  mul_mem : ∀ f ∈ E, ∀ g ∈ E, f * g ∈ E
  coeff_eq_zero : ∀ h ∈ E, h ∈ powerTuples ι → ∀ i, ∀ n : ℤ, 0 < n → (h i).coeff n = 0
  coeff_base : ∀ h ∈ E, h ∈ powerTuples ι → ∀ i, (h i).coeff 0 = (h (base i)).coeff 0
  indicator_mem : ∀ i,
    (fun j => single (0 : ℤ) (if base j = base i then (1 : ℂ) else 0)) ∈ E
  exists_pole : ∀ i, ∃ g ∈ E, (∀ k ≠ base i, ∀ n < 0, (g k).coeff n = 0) ∧
    ∃ n : ℤ, n ≠ 0 ∧ (g i).coeff n ≠ 0
  coeff_polar : ∀ i m j, ∀ n : ℤ, n < 0 →
    (η i m j).coeff n = if j = i ∧ n = -((m : ℤ) + 2) then 1 else 0
  residue : ∀ i m, ∀ g ∈ E, residueSum g (η i m) = 0
  mul_form : ∀ i m, ℓ * η i m ∈ E
  mul_holomorphic : ∀ w ∈ powerTuples ι, (∀ g ∈ E, residueSum g w = 0) → ℓ * w ∈ E
  derivative : ∀ w ∈ powerTuples ι, (∀ g ∈ E, residueSum g w = 0) → ∀ M : ℕ,
    (∀ j, ∀ n : ℤ, n < -(M : ℤ) → (ℓ j * w j).coeff n = 0) →
      differential (ℓ * w) = -∑ j, ∑ r ∈ Finset.range M,
        ((r + 1 : ℂ) * (ℓ j * w j).coeff (-(r + 1 : ℤ))) • η j r

variable {E} {base : ι → ι} {ℓ : ι → LaurentSeries ℂ} {η : ι → ℕ → ι → LaurentSeries ℂ}

/-- Against a tuple of power series a form with one pole reads one coefficient. -/
theorem IsFieldData.residueSum_form (h : IsFieldData E base ℓ η) {t : ι → LaurentSeries ℂ}
    (ht : t ∈ powerTuples ι) (i : ι) (m : ℕ) :
    residueSum t (η i m) = (t i).coeff (m + 1 : ℤ) := by
  have hrest : η i m - monomialAt i (-((m : ℤ) + 2)) ∈ powerTuples ι := fun j n hn => by
    rw [Pi.sub_apply, coeff_sub, h.coeff_polar i m j n hn, monomialAt]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, coeff_single]
      by_cases hn' : n = -((m : ℤ) + 2) <;> simp [hn']
    · simp [hj]
  have h0 := residueSum_eq_zero_of_mem ht hrest
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, residueSum_apply, Finset.sum_eq_single i (fun j _ hj => by simp [monomialAt, hj])
    (fun hi => absurd (Finset.mem_univ i) hi), monomialAt, Pi.single_eq_same, mul_comm]
  have h1 := coeff_single_mul_add (r := (1 : ℂ)) (b := -((m : ℤ) + 2)) (a := (m + 1 : ℤ))
    (x := t i)
  rw [one_mul, show (m + 1 : ℤ) + -((m : ℤ) + 2) = -1 by ring] at h1
  exact h1

/-- Tuples up to functions and constants: the residues of a product of `ℓ` and an orthogonal tuple
against every form vanish. -/
theorem IsFieldData.exists_add_constant (h : IsFieldData E base ℓ η) {t : ι → LaurentSeries ℂ}
    (ht : ∀ g ∈ E, residueSum g t = 0) :
    ∃ F ∈ E, ∃ C : ι → ℂ, ℓ * t = F + fun j => single (0 : ℤ) (C j) := by
  have hzero : ∀ {w : ι → LaurentSeries ℂ}, ℓ * w ∈ E → residueSum (ℓ * t) w = 0 := fun {w} hw => by
    rw [← ht _ hw, residueSum_apply, residueSum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.mul_apply, Pi.mul_apply, mul_right_comm]
  have hsup : ℓ * t ∈ E ⊔ powerTuples ι := by
    rw [← Submodule.Quotient.mk_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => ?_
    set lam : (ι → LaurentSeries ℂ) →ₗ[ℂ] ℂ := f.comp (E ⊔ powerTuples ι).mkQ
    have hlam : ∀ u ∈ E ⊔ powerTuples ι, lam u = 0 := fun u hu => by
      simp [lam, (Submodule.Quotient.mk_eq_zero _).2 hu]
    have hlamP : ∀ u ∈ powerTuples ι, lam u = 0 := fun u hu => hlam u (Submodule.mem_sup_right hu)
    have := hzero (h.mul_holomorphic _ (dualSeries_mem lam) fun g hg => by
      rw [residueSum_dualSeries hlamP, hlam g (Submodule.mem_sup_left hg)])
    rwa [residueSum_dualSeries hlamP] at this
  obtain ⟨F, hF, p, hp, he⟩ := Submodule.mem_sup.1 hsup
  refine ⟨F, hF, fun j => (p j).coeff 0, ?_⟩
  rw [← he]
  congr 1
  funext j
  ext n
  rw [coeff_single]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [if_neg hn.ne, hp j n hn]
  · rw [if_pos rfl]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [if_neg hn.ne']
    have h1 := hzero (h.mul_form j m)
    rwa [← he, map_add, LinearMap.add_apply, h.residue j m F hF, zero_add,
      h.residueSum_form hp] at h1

/-- **The field maps every orthogonal tuple into the functions.** -/
theorem IsFieldData.mul_mem_of_orthogonal (h : IsFieldData E base ℓ η)
    {t : ι → LaurentSeries ℂ} (ht : ∀ g ∈ E, residueSum g t = 0) : ℓ * t ∈ E := by
  obtain ⟨F, hF, C, he⟩ := h.exists_add_constant ht
  have hC : ∀ j, C j = C (base j) := by
    intro j
    obtain ⟨g, hg, hpole, n, hn, hne⟩ := h.exists_pole j
    obtain ⟨F', hF', C', he'⟩ := h.exists_add_constant (t := g * t) fun u hu => by
      rw [← ht _ (h.mul_mem u hu g hg), residueSum_apply, residueSum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.mul_apply, Pi.mul_apply, mul_assoc]
    set G : ι → LaurentSeries ℂ :=
      (g * fun k => single (0 : ℤ) (C k)) - (fun k => single (0 : ℤ) (C' k)) - C (base j) • g
      with hG
    have hGE : G ∈ E := by
      have e : ℓ * (g * t) = g * (ℓ * t) := mul_left_comm _ _ _
      rw [e, he, mul_add] at he'
      have e' : G = F' - g * F - C (base j) • g := by
        rw [hG]
        congr 1
        linear_combination he'
      rw [e']
      exact E.sub_mem (E.sub_mem hF' (h.mul_mem _ hg _ hF)) (E.smul_mem _ hg)
    have hcoeff : ∀ (k : ι) (m : ℤ), (G k).coeff m =
        (C k - C (base j)) * (g k).coeff m - if m = 0 then C' k else 0 := fun k m => by
      have h1 := coeff_single_mul_add (r := C k) (b := (0 : ℤ)) (a := m) (x := g k)
      rw [add_zero] at h1
      simp only [hG, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, coeff_sub, HahnSeries.coeff_smul,
        coeff_single, smul_eq_mul]
      rw [mul_comm (g k), h1]
      split_ifs <;> ring
    have hGP : G ∈ powerTuples ι := fun k m hm => by
      rw [hcoeff, if_neg hm.ne, sub_zero]
      rcases eq_or_ne k (base j) with rfl | hk
      · rw [sub_self, zero_mul]
      · rw [hpole k hk m hm, mul_zero]
    have hGn : (G j).coeff n = 0 := by
      rcases hn.lt_or_gt with hlt | hgt
      · exact hGP j n hlt
      · exact h.coeff_eq_zero G hGE hGP j n hgt
    rw [hcoeff, if_neg hn, sub_zero] at hGn
    exact sub_eq_zero.1 ((mul_eq_zero.1 hGn).resolve_right hne)
  rw [he]
  refine E.add_mem hF ?_
  classical
  have key : (fun j => single (0 : ℤ) (C j) : ι → LaurentSeries ℂ) =
      ∑ c ∈ Finset.univ.image base,
        C c • fun j => single (0 : ℤ) (if base j = base c then (1 : ℂ) else 0) := by
    funext j
    ext m
    simp only [Finset.sum_apply, Pi.smul_apply, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      coeff_single, smul_eq_mul]
    rw [Finset.sum_eq_single (base j)]
    · rw [h.base_base, if_pos rfl, hC j]
      split_ifs <;> simp
    · intro c hc hne
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
      rw [h.base_base, if_neg hne.symm]
      simp
    · exact fun hj => absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩) hj
  rw [key]
  exact E.sum_mem fun c _ => E.smul_mem _ (h.indicator_mem c)

variable (E) in
/-- A reduction of the polar monomials: up to `E` the monomial `s ^ (-k - 1)` at `j` is the
combination of the `φ` by the coefficients of `s ^ k` at `j` of the `ω`, less the power series
`R j k`; the `ω` are orthogonal tuples of power series. -/
structure Reduction where
  /-- The number of tuples. -/
  rank : ℕ
  /-- The tuples which complete the functions and power series. -/
  φ : Fin rank → ι → LaurentSeries ℂ
  /-- The orthogonal power series which give the coefficients. -/
  ω : Fin rank → ι → LaurentSeries ℂ
  /-- The regular parts. -/
  R : ι → ℕ → ι → LaurentSeries ℂ
  ω_mem : ∀ a, ω a ∈ powerTuples ι
  residue_ω : ∀ a, ∀ g ∈ E, residueSum g (ω a) = 0
  R_mem : ∀ j k, R j k ∈ powerTuples ι
  mem : ∀ (j : ι) (k : ℕ),
    monomialAt j (-((k : ℤ) + 1)) - ∑ a, (ω a j).coeff (k : ℤ) • φ a + R j k ∈ E

/-- A reduction exists. -/
theorem IsFieldData.nonempty_reduction (h : IsFieldData E base ℓ η) :
    Nonempty (Reduction E) := by
  set W := E ⊔ powerTuples ι with hW
  have := h.finite
  set bs := Module.finBasis ℂ ((ι → LaurentSeries ℂ) ⧸ W)
  choose φ hφ using fun a => W.mkQ_surjective (bs a)
  set lam : Fin (Module.finrank ℂ ((ι → LaurentSeries ℂ) ⧸ W)) →
      (ι → LaurentSeries ℂ) →ₗ[ℂ] ℂ := fun a => (bs.coord a).comp W.mkQ
  have hlam : ∀ a, ∀ u ∈ W, lam a u = 0 := fun a u hu => by
    simp [lam, (Submodule.Quotient.mk_eq_zero W).2 hu]
  have hred : ∀ j (k : ℕ), ∃ R ∈ powerTuples ι, monomialAt j (-((k : ℤ) + 1)) -
      ∑ a, (dualSeries (lam a) j).coeff (k : ℤ) • φ a + R ∈ E := by
    intro j k
    have hmem : monomialAt j (-((k : ℤ) + 1)) -
        ∑ a, (dualSeries (lam a) j).coeff (k : ℤ) • φ a ∈ W := by
      refine (Submodule.Quotient.mk_eq_zero W).1 ?_
      rw [← Submodule.mkQ_apply, map_sub, sub_eq_zero, map_sum]
      conv_lhs => rw [← bs.sum_repr (W.mkQ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, hφ, coeff_dualSeries, if_pos (Int.natCast_nonneg k),
        show (-1 : ℤ) - k = -((k : ℤ) + 1) by ring]
      rfl
    obtain ⟨F, hF, p, hp, he⟩ := Submodule.mem_sup.1 hmem
    exact ⟨-p, neg_mem hp, by rw [← he]; simpa using hF⟩
  choose R hR hmem using hred
  exact ⟨⟨_, φ, fun a => dualSeries (lam a), R, fun a => dualSeries_mem _, fun a g hg => by
    rw [residueSum_dualSeries (fun u hu => hlam a u (Submodule.mem_sup_right hu)),
      hlam a g (Submodule.mem_sup_left hg)], hR, hmem⟩⟩

namespace Reduction

variable (P : Reduction E)

/-- The tuple with the pole `s ^ (-r - 1)` at `i` and the regular parts dual to the reduction. -/
def form (i : ι) (r : ℕ) : ι → LaurentSeries ℂ := fun j =>
  monomialAt i (-((r : ℤ) + 1)) j -
    HahnSeries.ofSuppBddBelow
      (fun n : ℤ => if 0 ≤ n then (P.R j n.toNat i).coeff (r : ℤ) else 0)
      ⟨0, fun _ hn => le_of_not_gt fun hlt => hn (if_neg (not_le.2 hlt))⟩

/-- The coefficients of the forms of the reduction. -/
theorem coeff_form (i j : ι) (r : ℕ) (n : ℤ) :
    (P.form i r j).coeff n = (monomialAt i (-((r : ℤ) + 1)) j).coeff n -
      if 0 ≤ n then (P.R j n.toNat i).coeff (r : ℤ) else 0 := rfl

/-- Every function differs from its polar part, reduced, by a function without poles. -/
theorem exists_residueSum_form (P : Reduction E) {g : ι → LaurentSeries ℂ} (hg : g ∈ E) :
    ∃ u ∈ E, u ∈ powerTuples ι ∧
      ∀ i (r : ℕ), residueSum g (P.form i r) = (u i).coeff (r : ℤ) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j, ∀ n : ℤ, n < -(M : ℤ) → (g j).coeff n = 0 :=
    ⟨∑ j, (-(g j).order).toNat, fun j n hn => coeff_eq_zero_of_lt_order (by
      have := Finset.single_le_sum (f := fun j => (-(g j).order).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega)⟩
  set a : ι → ℕ → ℂ := fun j k => (g j).coeff (-((k : ℤ) + 1)) with ha
  set F : ι → ℕ → ι → LaurentSeries ℂ := fun j k =>
    monomialAt j (-((k : ℤ) + 1)) - ∑ b, (P.ω b j).coeff (k : ℤ) • P.φ b + P.R j k
  set u : ι → LaurentSeries ℂ := g - ∑ j, ∑ k ∈ Finset.range M, a j k • F j k
  have hsum : ∀ t : ι → LaurentSeries ℂ, t ∈ powerTuples ι →
      residueSum g t = ∑ j, ∑ k ∈ Finset.range M, a j k * (t j).coeff (k : ℤ) := by
    intro t ht
    have hrest : g - ∑ j, ∑ k ∈ Finset.range M, a j k • monomialAt j (-((k : ℤ) + 1)) ∈
        powerTuples ι := by
      intro i n hn
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, coeff_sub, HahnSeries.coeff_sum,
        HahnSeries.coeff_smul, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [monomialAt, Ne.symm hj])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      by_cases hk : k < M
      · rw [Finset.sum_eq_single k (fun l _ hl => by
          rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne (by omega), mul_zero])
          (fun h => absurd (Finset.mem_range.2 hk) h)]
        simp [monomialAt, ha]
      · rw [hM i _ (by omega), Finset.sum_eq_zero fun l hl => by
          rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne
            (by have := Finset.mem_range.1 hl; omega), mul_zero]]
        simp
    have h0 := residueSum_eq_zero_of_mem hrest ht
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    rw [h0]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      residueSum_monomialAt]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [show (-1 : ℤ) - -((k : ℤ) + 1) = k by ring]
  have hu : u = g - ∑ j, ∑ k ∈ Finset.range M, a j k • monomialAt j (-((k : ℤ) + 1)) -
      ∑ j, ∑ k ∈ Finset.range M, a j k • P.R j k := by
    have h0 : ∑ j, ∑ k ∈ Finset.range M, a j k • ∑ b, (P.ω b j).coeff (k : ℤ) • P.φ b = 0 := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [← Finset.sum_smul]
      rw [← hsum _ (P.ω_mem b), P.residue_ω b g hg, zero_smul]
    simp only [u, F, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h0,
      sub_zero]
    abel
  have huE : u ∈ E :=
    E.sub_mem hg (E.sum_mem fun j _ => E.sum_mem fun k _ => E.smul_mem _ (P.mem j k))
  have huP : u ∈ powerTuples ι := by
    rw [hu]
    refine sub_mem ?_ (sum_mem fun j _ => sum_mem fun k _ => Submodule.smul_mem _ _ (P.R_mem j k))
    intro i n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, coeff_sub, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [monomialAt, Ne.symm hj])
      (fun hi => absurd (Finset.mem_univ i) hi)]
    by_cases hk : k < M
    · rw [Finset.sum_eq_single k (fun l _ hl => by
        rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne (by omega), mul_zero])
        (fun h => absurd (Finset.mem_range.2 hk) h)]
      simp [monomialAt, ha]
    · rw [hM i _ (by omega), Finset.sum_eq_zero fun l hl => by
        rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne
          (by have := Finset.mem_range.1 hl; omega), mul_zero]]
      simp
  refine ⟨u, huE, huP, fun i r => ?_⟩
  have hreg : monomialAt i (-((r : ℤ) + 1)) - P.form i r ∈ powerTuples ι := fun j n hn => by
    rw [Pi.sub_apply, coeff_sub, coeff_form, if_neg (not_le.2 hn), sub_zero, sub_self]
  have h1 : residueSum g (monomialAt i (-((r : ℤ) + 1))) = (g i).coeff (r : ℤ) := by
    rw [residueSum_apply, Finset.sum_eq_single i (fun j _ hj => by simp [monomialAt, hj])
      (fun hi => absurd (Finset.mem_univ i) hi), monomialAt, Pi.single_eq_same, mul_comm]
    have h := coeff_single_mul_add (r := (1 : ℂ)) (b := -((r : ℤ) + 1)) (a := (r : ℤ)) (x := g i)
    rwa [one_mul, show (r : ℤ) + -((r : ℤ) + 1) = -1 by ring] at h
  have h2 := hsum _ hreg
  rw [map_sub, h1] at h2
  have h3 : (u i).coeff (r : ℤ) = (g i).coeff (r : ℤ) -
      ∑ j, ∑ k ∈ Finset.range M, a j k * (P.R j k i).coeff (r : ℤ) := by
    rw [hu]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, coeff_sub, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    rcases eq_or_ne i j with rfl | hij
    · rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne (by omega), mul_zero]
    · rw [monomialAt, Pi.single_eq_of_ne hij, coeff_zero, mul_zero]
  have hR : ∀ j (k : ℕ), ((monomialAt i (-((r : ℤ) + 1)) - P.form i r) j).coeff (k : ℤ) =
      (P.R j k i).coeff (r : ℤ) := fun j k => by
    rw [Pi.sub_apply, coeff_sub, coeff_form, if_pos (Int.natCast_nonneg k), Int.toNat_natCast]
    ring
  simp only [hR] at h2
  rw [h3]
  linear_combination -h2

/-- The field maps the forms of order at least two into the functions. -/
theorem mul_form_mem (h : IsFieldData E base ℓ η) (i : ι) (r : ℕ) :
    ℓ * P.form i (r + 1) ∈ E := by
  refine h.mul_mem_of_orthogonal fun g hg => ?_
  obtain ⟨u, huE, huP, hu⟩ := P.exists_residueSum_form hg
  rw [hu, h.coeff_eq_zero u huE huP i _ (by omega)]

/-- The field maps a difference of forms with a simple pole in one class into the functions. -/
theorem mul_form_sub_mem (h : IsFieldData E base ℓ η) (i : ι) :
    ℓ * (P.form i 0 - P.form (base i) 0) ∈ E := by
  refine h.mul_mem_of_orthogonal fun g hg => ?_
  obtain ⟨u, huE, huP, hu⟩ := P.exists_residueSum_form hg
  rw [map_sub, hu, hu, Nat.cast_zero, h.coeff_base u huE huP i, sub_self]

/-- The pairing of the regular parts with the field. -/
theorem pairingSum_R (M : ℕ) (hM : ∀ j, ∀ n : ℤ, n < -(M : ℤ) → (ℓ j).coeff n = 0) (j : ι) (k : ℕ) :
    pairingSum (P.R j k) (Pi.single j (ℓ j * single (k : ℤ) 1)) =
      ∑ r ∈ Finset.range M,
        (r + 1 : ℂ) * (P.R j k j).coeff (r + 1 : ℤ) * (ℓ j).coeff (-((k : ℤ) + (r + 1))) := by
  rw [pairingSum_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi])
    (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same]
  set c := P.R j k j
  have hc : ∀ n < 0, c.coeff n = 0 := P.R_mem j k j
  have hk : ∀ n < (k : ℤ) - M, (ℓ j * single (k : ℤ) (1 : ℂ)).coeff n = 0 := fun n hn =>
    LaurentSeries.coeff_mul_eq_zero_of_lt (hM j) (b := (k : ℤ))
      (fun q hq => coeff_single_of_ne hq.ne) (by omega)
  show (LaurentSeries.eulerDerivation ℂ c * (ℓ j * single (k : ℤ) 1)).coeff 0 = _
  set T := LaurentSeries.truncation c 0 M with hT
  have hdiff : ∀ q < (M : ℤ) + 1, (c - T).coeff q = 0 := fun q hq =>
    LaurentSeries.coeff_sub_truncation hc hq
  have h0 : (LaurentSeries.eulerDerivation ℂ (c - T) * (ℓ j * single (k : ℤ) 1)).coeff 0 = 0 :=
    LaurentSeries.coeff_mul_eq_zero_of_lt (a := (M : ℤ) + 1)
      (fun q hq => by rw [LaurentSeries.coeff_eulerDerivation, hdiff q hq, mul_zero]) hk
      (by omega)
  rw [map_sub, sub_mul, coeff_sub, sub_eq_zero] at h0
  rw [h0, hT, LaurentSeries.truncation, map_sum, Finset.sum_mul, HahnSeries.coeff_sum,
    show Finset.Icc (0 : ℤ) M = (Finset.range (M + 1)).map Nat.castEmbedding by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
      constructor
      · exact fun hq => ⟨q.toNat, by omega, by omega⟩
      · rintro ⟨p, hp, rfl⟩
        omega,
    Finset.sum_map, Finset.sum_range_succ']
  simp only [Nat.castEmbedding_apply, Nat.cast_zero, Derivation.map_smul,
    LaurentSeries.eulerDerivation_single, Int.cast_zero, zero_smul, smul_zero, zero_mul,
    coeff_zero, add_zero, smul_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [series_smul_mul, HahnSeries.coeff_smul, mul_left_comm, single_mul_single, one_mul, mul_comm]
  have h1 := coeff_single_mul_add (r := (1 : ℂ)) (b := ((r + 1 : ℕ) : ℤ) + k)
    (a := -((k : ℤ) + (r + 1))) (x := ℓ j)
  rw [one_mul, show -((k : ℤ) + (r + 1)) + (((r + 1 : ℕ) : ℤ) + k) = 0 by push_cast; ring] at h1
  rw [mul_comm (single (_ : ℤ) (1 : ℂ)) (ℓ j)] at h1
  rw [h1, smul_eq_mul]
  push_cast
  ring

/-- **The number of the reduction is a sixth of the residue of the field times the series of the
connection.** -/
theorem scalar_eq (h : IsFieldData E base ℓ η) {σ : ι → LaurentSeries ℂ}
    (hσ0 : ∀ j, ∀ n < 0, (σ j).coeff n = 0)
    (hσ : ∀ j (k : ℕ), (σ j).coeff (k : ℤ) =
      6 * ∑ m ∈ Finset.range (k + 1), (m + 1 : ℂ) * (η j m j).coeff ((k : ℤ) - m))
    {M : ℕ} (hM : ∀ j, ∀ n : ℤ, n < -(M : ℤ) → (ℓ j).coeff n = 0) :
    ∑ a, pairingSum (P.φ a) (ℓ * P.ω a) -
        ∑ j, ∑ k ∈ Finset.range M, pairingSum (P.R j k) (Pi.single j (ℓ j * single (k : ℤ) 1)) =
      (∑ j, (σ j * ℓ j).coeff (-1)) / 6 := by
  set μ : Fin P.rank → ι → ℕ → ℂ := fun a j r => residueSum (P.φ a) (η j r) with hμ
  have hR : ∀ j (k r : ℕ), (P.R j k j).coeff (r + 1 : ℤ) =
      (∑ a, (P.ω a j).coeff (k : ℤ) * μ a j r) - (η j r j).coeff (k : ℤ) := by
    intro j k r
    have h0 := h.residue j r _ (P.mem j k)
    simp only [map_add, map_sub, map_sum, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, residueSum_monomialAt,
      h.residueSum_form (P.R_mem j k)] at h0
    rw [show (-1 : ℤ) - -((k : ℤ) + 1) = k by ring] at h0
    linear_combination h0
  have hω : ∀ a, pairingSum (P.φ a) (ℓ * P.ω a) =
      ∑ j, ∑ r ∈ Finset.range M,
        (r + 1 : ℂ) * (ℓ j * P.ω a j).coeff (-(r + 1 : ℤ)) * μ a j r := by
    intro a
    rw [pairingSum_eq, h.derivative _ (P.ω_mem a) (P.residue_ω a) M fun j n hn =>
      LaurentSeries.coeff_mul_eq_zero_of_lt (hM j) (P.ω_mem a j) (by omega), map_neg, neg_neg]
    simp [hμ]
  have hprod : ∀ (j : ι) (t : LaurentSeries ℂ), (∀ n < 0, t.coeff n = 0) → ∀ r : ℕ,
      (ℓ j * t).coeff (-(r + 1 : ℤ)) =
        ∑ k ∈ Finset.range M, t.coeff (k : ℤ) * (ℓ j).coeff (-((k : ℤ) + (r + 1))) := by
    intro j t ht r
    have h0 : (ℓ j * (t - LaurentSeries.truncation t 0 ((M : ℤ) - 1))).coeff (-(r + 1 : ℤ)) = 0 :=
      LaurentSeries.coeff_mul_eq_zero_of_lt (hM j)
        (fun q hq => LaurentSeries.coeff_sub_truncation ht hq) (by omega)
    rw [mul_sub, coeff_sub, sub_eq_zero] at h0
    rw [h0, LaurentSeries.truncation,
      show Finset.Icc (0 : ℤ) ((M : ℤ) - 1) = (Finset.range M).map Nat.castEmbedding by
        ext q
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
        constructor
        · exact fun hq => ⟨q.toNat, by omega, by omega⟩
        · rintro ⟨p, hp, rfl⟩
          omega,
      Finset.sum_map, Finset.mul_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.castEmbedding_apply, series_mul_smul, HahnSeries.coeff_smul, smul_eq_mul,
      mul_comm (ℓ j)]
    have h1 := coeff_single_mul_add (r := (1 : ℂ)) (b := (k : ℤ))
      (a := -((k : ℤ) + (r + 1))) (x := ℓ j)
    rw [one_mul, show -((k : ℤ) + ((r : ℤ) + 1)) + k = -(r + 1 : ℤ) by ring] at h1
    rw [h1]
  have hσℓ : ∀ j, (σ j * ℓ j).coeff (-1) / 6 = ∑ k ∈ Finset.range M, ∑ r ∈ Finset.range M,
      (r + 1 : ℂ) * (η j r j).coeff (k : ℤ) * (ℓ j).coeff (-((k : ℤ) + (r + 1))) := by
    intro j
    have h1 := hprod j (σ j) (hσ0 j) 0
    rw [show -(((0 : ℕ) : ℤ) + 1) = -1 by simp, mul_comm] at h1
    rw [h1, Finset.sum_div, Finset.sum_comm]
    simp only [hσ, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_sigma', ← Finset.sum_product']
    refine Finset.sum_bij_ne_zero (fun q _ _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
    · rintro ⟨k, m⟩ hq -
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨k, m⟩ hq - ⟨k', m'⟩ hq' - e
      simp only [Finset.mem_sigma, Finset.mem_range] at hq hq'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain rfl : k = k' := by omega
      rfl
    · rintro ⟨r, k⟩ hq hne
      have hlt : k + r < M := by
        by_contra hc
        exact hne (by rw [hM j _ (by omega), mul_zero])
      refine ⟨⟨k + r, r⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, ?_, by simp⟩
      intro h0
      refine hne ?_
      rw [show ((k + r : ℕ) : ℤ) - (r : ℤ) = k by push_cast; ring,
        show -(((k + r : ℕ) : ℤ) + (((0 : ℕ) : ℤ) + 1)) = -((k : ℤ) + (r + 1)) by push_cast; ring]
        at h0
      linear_combination h0
    · rintro ⟨k, m⟩ hq -
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      rw [Nat.cast_sub (by omega : m ≤ k),
        show -((k : ℤ) - m + ((m : ℤ) + 1)) = -((k : ℤ) + (((0 : ℕ) : ℤ) + 1)) by push_cast; ring]
      ring
  simp only [hω, P.pairingSum_R M hM, hR, Finset.sum_div, hσℓ, hprod _ _ (P.ω_mem _ _)]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [sub_sub_eq_add_sub, add_sub_assoc]
  refine add_eq_of_eq_sub' ?_
  refine congrArg _ ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end Reduction

end FarTopology.ConformalBlocks.Connection

end
