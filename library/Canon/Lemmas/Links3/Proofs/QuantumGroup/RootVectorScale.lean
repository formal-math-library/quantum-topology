/-
The negative root vectors as multiples of the images of the positive ones.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationChevalley

/-!
# Root vectors and the Chevalley involution

Lusztig's braid operators commute with the Chevalley involution `ω` up to scalars.  The root vector
`F_β` of a word is therefore a multiple of `ω(E_β)`, and the factor is
`(-1) ^ (ht β - 1) * q ^ ((ρ, β) - (β, β) / 2)`, where `(ρ, α_i) = (α_i, α_i) / 2 = d_i`.

## Main definitions

* `Published3.Links.RootVectorScale.scale`: the factor.

## Main results

* `Published3.Links.RootVectorScale.negRootVector_eq`: for the quantum group over a field.
* `Published3.Links.RootVectorScale.spec_negRootVector_eq`: for the specialised form.
* `Published3.Links.RootVectorScale.scale_pow`: at a root of unity of odd order `l` the factor of
  the powers `F_β ^ l` is a sign.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq

namespace Published3.Links.RootVectorScale

variable {I : Type*} [Fintype I] {R : Type*} [CommRing R]

/-- The character of the root lattice with the value `-(v ^ d_i)` on `α_i`. -/
def character (v : Rˣ) (C : CartanDatum I) (μ : I →₀ ℤ) : Rˣ := ∏ i, (-(v ^ C.d i)) ^ μ i

/-- The factor between `F_β` and `ω(E_β)` for the root `β` in the place `r` of a word. -/
def scale (v : Rˣ) (C : CartanDatum I) (w : List I) (r : Fin w.length) : Rˣ :=
  character v C (C.wordRoot w r) * (-(v ^ C.d (w.get r)))⁻¹

/-- The factor under a ring homomorphism. -/
theorem map_scale {S : Type*} [CommRing S] (f : R →+* S) (v : Rˣ) (C : CartanDatum I) (w : List I)
    (r : Fin w.length) :
    Units.map (f : R →* S) (scale v C w r) = scale (Units.map (f : R →* S) v) C w r := by
  have h : ∀ n : ℕ, Units.map (f : R →* S) (-(v ^ n)) = -(Units.map (f : R →* S) v) ^ n :=
    fun n => Units.ext (by simp)
  simp only [scale, character, map_mul, map_prod, map_zpow, map_inv, h]

/-- At a root of unity of odd order `l` the power of the factor is a sign, `(-1) ^ (ht β - 1)`. -/
theorem scale_pow {v : Rˣ} {l : ℕ} (hl : Odd l) (hv : v ^ l = 1) (C : CartanDatum I) (w : List I)
    (r : Fin w.length) : scale v C w r ^ l = (-1) ^ (∑ i, C.wordRoot w r i - 1) := by
  have h : ∀ i, (-(v ^ C.d i)) ^ l = -1 := fun i => by
    rw [hl.neg_pow, ← pow_mul, mul_comm, pow_mul, hv, one_pow]
  have h' : ∀ i (n : ℤ), ((-(v ^ C.d i)) ^ n) ^ l = (-1) ^ n := fun i n => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h]
  have hs : ∀ s : Finset I, ∏ i ∈ s, (-1 : Rˣ) ^ C.wordRoot w r i =
      (-1) ^ ∑ i ∈ s, C.wordRoot w r i := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]
  rw [scale, character, mul_pow, ← Finset.prod_pow, inv_pow, h, zpow_sub_one]
  simp only [h', hs]

/-- The character on a multiple of a simple root. -/
theorem character_single (v : Rˣ) (C : CartanDatum I) (i : I) (n : ℤ) :
    character v C (Finsupp.single i n) = (-(v ^ C.d i)) ^ n := by
  rw [character, Finset.prod_eq_single i
    (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, zpow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same]

/-- The character of a reflected element. -/
theorem character_reflection (v : Rˣ) (C : CartanDatum I) (i : I) (μ : I →₀ ℤ) :
    character v C (C.rootLatticeReflection i μ) =
      character v C μ * (-(v ^ C.d i)) ^ (-C.simpleCoroot i μ) := by
  rw [← character_single, character, character, character, ← Finset.prod_mul_distrib,
    CartanDatum.rootLatticeReflection_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_add, Finsupp.sub_apply, Finsupp.single_neg, Finsupp.neg_apply, sub_eq_add_neg]

variable [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- **`F_β` is a multiple of `ω(E_β)`.** -/
theorem negRootVector_eq (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I)
    (r : Fin w.length) : Uq.negRootVector k q C w r =
      (scale q C w r : k) •
        chevalleyHom k q (RootDatum.rootLattice C) (Uq.posRootVector k q C w r) := by
  rw [(rootVector_eq_foldr_braid hC hq w r).1, (rootVector_eq_foldr_braid hC hq w r).2, scale,
    CartanDatum.wordRoot]
  generalize w.get r = j
  suffices H : ∀ l : List I, l.foldr (fun i y => braidHomFamily hC hq i y)
      (E k q (RootDatum.rootLattice C) j) ∈
        gradedPart k q (RootDatum.rootLattice C) (C.wordProd l (Finsupp.single j 1)) ∧
      l.foldr (fun i y => braidHomFamily hC hq i y) (F k q (RootDatum.rootLattice C) j) =
        ((character q C (C.wordProd l (Finsupp.single j 1)) * (-(q ^ C.d j))⁻¹ : kˣ) : k) •
          chevalleyHom k q (RootDatum.rootLattice C)
            (l.foldr (fun i y => braidHomFamily hC hq i y) (E k q (RootDatum.rootLattice C) j)) from
    (H _).2
  intro l
  induction l with
  | nil =>
    refine ⟨E_mem_gradedPart k q (RootDatum.rootLattice C) j, ?_⟩
    have h : C.wordProd [] (Finsupp.single j 1) = Finsupp.single j 1 := rfl
    rw [h, character_single, zpow_one, mul_inv_cancel, Units.val_one, one_smul, List.foldr_nil,
      List.foldr_nil, chevalleyHom_E]
  | cons i l ih =>
    have h : C.wordProd (i :: l) (Finsupp.single j 1) =
      C.rootLatticeReflection i (C.wordProd l (Finsupp.single j 1)) := rfl
    refine ⟨h ▸ braid_mem_gradedPart hC hq i ih.1, ?_⟩
    rw [List.foldr_cons, List.foldr_cons, ih.2, map_smul,
      map_chevalleyHom_eq_braidChar_smul (braidHomFamily hC hq i) i (fun l => braid_E hC hq i l)
        (fun l => braid_F hC hq i l) (fun ν => braid_K hC hq i ν) ih.1, smul_smul, h,
      character_reflection, ← Units.val_mul, mul_right_comm, braidChar]

/-- **`F_β` is a multiple of `ω(E_β)`** in the specialised form. -/
theorem spec_negRootVector_eq {ζ : kˣ} (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ) (w : List I)
    (r : Fin w.length) : deConciniKacSpecialization.negRootVector k C ζ w r =
      (scale ζ C w r : k) •
        chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r) := by
  obtain ⟨x, hx, hx'⟩ := (specRootVector_eq hζ hC w r).1
  obtain ⟨y, hy, hy'⟩ := (specRootVector_eq hζ hC w r).2
  set s : regularAt k (ζ : k) := ↑(scale (regularAtParameter ζ) C w r)
  have hs : (s : RatFunc k) = (scale (genericParameter k) C w r : (RatFunc k)ˣ) := by
    rw [← map_regularAtParameter ζ, ← map_scale]
    rfl
  have hs' : evalAt k (ζ : k) s = (scale ζ C w r : kˣ) := by
    conv_rhs => rw [← eval_regularAtParameter ζ, ← map_scale]
    rfl
  have hyx : (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      (s : RatFunc k) •
        chevalleyHom (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) x := by
    rw [hy, hx, hs, negRootVector_eq hC genericParameter_not_root]
  rw [← hx', chevalleySpec_mk, ← hy', ← hs', ← dckLocalMk_smul s _ (hyx ▸ y.2)]
  exact congrArg _ (Subtype.ext hyx)

end Published3.Links.RootVectorScale
