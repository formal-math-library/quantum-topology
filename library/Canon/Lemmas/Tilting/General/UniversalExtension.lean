/-
The universal extension of a module by copies of a quotient of a relative projective.
-/
import Canon.Lemmas.Tilting.ExtensionSplitting

/-!
# Universal extensions

Let `p : P → D` be a surjection of modules with kernel `K`, and `g : K → M` a homomorphism.
The pushout of the inclusion `K → P` along `g` is an extension of `D` by `M`, to which `g`
extends from `P`.

For modules over the restricted quantum group `U`, let `f 0, …, f (n - 1)` span the
homomorphisms `K → M` over the ground field.  The pushout `E` of `K ^ n → P ^ n` along
`(κ_l) ↦ ∑ l, f l (κ_l)` is the *universal extension* of `D ^ n` by `M`.  If `P` is
projective relative to the extensions of `D` by `E` (the surjection `p` lifts to their middle
terms) and `K` has no nonzero homomorphism to `D`, then every extension of `D` by `E` splits.
This is the step of Ringel's construction of tilting modules.

* `Tilting.pushoutRel`, `Tilting.pushoutInl`, `Tilting.pushoutInr`, `Tilting.pushoutDesc`: the
  pushout and its three maps.
* `Tilting.extensionsSplit_pushout`: every extension of `D` by the universal extension splits.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace Tilting

section Pushout

variable {A : Type*} [Ring A] {M P D : Type*} [AddCommGroup M] [Module A M] [AddCommGroup P]
  [Module A P] [AddCommGroup D] [Module A D] (p : P →ₗ[A] D) (g : LinearMap.ker p →ₗ[A] M)

/-- The relations of the pushout of the inclusion of the kernel of `p : P → D` along a
homomorphism `g` from the kernel to `M`: the pairs `(-g κ, κ)`. -/
def pushoutRel : Submodule A (M × P) :=
  LinearMap.range ((-g).prod (LinearMap.ker p).subtype)

/-- The map from `M` to the pushout `(M × P) / {(-g κ, κ)}`. -/
def pushoutInl : M →ₗ[A] (M × P) ⧸ pushoutRel p g :=
  (pushoutRel p g).mkQ ∘ₗ LinearMap.inl A M P

/-- The map from `P` to the pushout `(M × P) / {(-g κ, κ)}`. -/
def pushoutInr : P →ₗ[A] (M × P) ⧸ pushoutRel p g :=
  (pushoutRel p g).mkQ ∘ₗ LinearMap.inr A M P

/-- The map from the pushout `(M × P) / {(-g κ, κ)}` to `D` induced by `p` on `P` and by zero
on `M`. -/
def pushoutDesc : (M × P) ⧸ pushoutRel p g →ₗ[A] D :=
  (pushoutRel p g).liftQ (p ∘ₗ LinearMap.snd A M P) (by
    rintro _ ⟨κ, rfl⟩
    exact κ.2)

/-- Every element of the pushout is the sum of an element of `M` and an element of `P`. -/
theorem exists_eq_pushoutInl_add_pushoutInr (e : (M × P) ⧸ pushoutRel p g) :
    ∃ (m : M) (x : P), e = pushoutInl p g m + pushoutInr p g x := by
  obtain ⟨⟨m, x⟩, rfl⟩ := Submodule.mkQ_surjective _ e
  refine ⟨m, x, ?_⟩
  rw [pushoutInl, pushoutInr, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
  simp

/-- The map from `M` to the pushout is injective. -/
theorem pushoutInl_injective : Function.Injective (pushoutInl p g) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  obtain ⟨κ, hκ⟩ : (m, (0 : P)) ∈ pushoutRel p g :=
    (Submodule.Quotient.mk_eq_zero _).1 hm
  have h1 : -g κ = m := congrArg Prod.fst hκ
  have h2 : (κ : P) = 0 := congrArg Prod.snd hκ
  have h3 : κ = 0 := Subtype.ext h2
  rw [← h1, h3, map_zero, neg_zero]

/-- On the kernel of `p` the map from `P` to the pushout is `g` followed by the map from
`M`. -/
theorem pushoutInr_coe (κ : LinearMap.ker p) :
    pushoutInr p g (κ : P) = pushoutInl p g (g κ) := by
  rw [← sub_eq_zero, pushoutInl, pushoutInr, LinearMap.comp_apply, LinearMap.comp_apply,
    ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨κ, ?_⟩
  simp

/-- The map from the pushout to `D` restricts to `p` on `P`. -/
theorem pushoutDesc_pushoutInr (x : P) : pushoutDesc p g (pushoutInr p g x) = p x := rfl

/-- The map from the pushout to `D` vanishes on `M`. -/
theorem pushoutDesc_pushoutInl (m : M) : pushoutDesc p g (pushoutInl p g m) = 0 :=
  map_zero p

/-- The pushout is an extension of `D` by `M`: it is exact in the middle. -/
theorem exact_pushoutInl_pushoutDesc : Function.Exact (pushoutInl p g) (pushoutDesc p g) := by
  intro e
  constructor
  · intro he
    obtain ⟨m, x, rfl⟩ := exists_eq_pushoutInl_add_pushoutInr p g e
    rw [map_add, pushoutDesc_pushoutInl, pushoutDesc_pushoutInr, zero_add] at he
    refine ⟨m + g ⟨x, he⟩, ?_⟩
    rw [map_add, ← pushoutInr_coe]
  · rintro ⟨m, rfl⟩
    exact pushoutDesc_pushoutInl p g m

/-- The map from the pushout to `D` is surjective when `p` is. -/
theorem pushoutDesc_surjective (hp : Function.Surjective p) :
    Function.Surjective (pushoutDesc p g) := fun d => by
  obtain ⟨x, rfl⟩ := hp d
  exact ⟨pushoutInr p g x, rfl⟩

end Pushout

section Universal

open QuantumGroup

universe w

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ) {M P D : Type*}
  [AddCommGroup M] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M]
  [AddCommGroup P] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) P]
  [AddCommGroup D] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) D]
  (p : P →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] D) {n : ℕ}
  (f : Fin n → LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M)

/-- The homomorphism `(κ_l) ↦ ∑ l, f l (κ_l)` to `M` from the kernel of
`p ^ n : P ^ n → D ^ n`, the `n`-tuples of elements of the kernel of `p`. -/
noncomputable def sumKer : LinearMap.ker (p.compLeft (Fin n))
    →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M :=
  ∑ l, f l ∘ₗ
    (LinearMap.proj l ∘ₗ (LinearMap.ker (p.compLeft (Fin n))).subtype).codRestrict
      (LinearMap.ker p) (fun κ => congrFun κ.2 l)

/-- The homomorphism `(κ_l) ↦ ∑ l, f l (κ_l)` on the `n`-tuple with `κ` in the place `l` and
zero elsewhere. -/
theorem sumKer_single [DecidableEq (Fin n)] (l : Fin n) (κ : LinearMap.ker p)
    (h : (Pi.single l (κ : P) : Fin n → P) ∈ LinearMap.ker (p.compLeft (Fin n))) :
    sumKer C ζ p f ⟨_, h⟩ = f l κ := by
  rw [sumKer, LinearMap.sum_apply, Finset.sum_eq_single l]
  · rw [LinearMap.comp_apply]
    congr 1
    exact Subtype.ext (show (Pi.single l (κ : P) : Fin n → P) l = (κ : P) from
      Pi.single_eq_same (M := fun _ => P) l _)
  · intro l' _ hl'
    rw [LinearMap.comp_apply]
    have h0 : (LinearMap.proj l' ∘ₗ (LinearMap.ker (p.compLeft (Fin n))).subtype).codRestrict
        (LinearMap.ker p) (fun κ => congrFun κ.2 l') ⟨_, h⟩ = 0 :=
      Subtype.ext (show (Pi.single l (κ : P) : Fin n → P) l' = 0 from
        Pi.single_eq_of_ne (M := fun _ => P) hl' _)
    rw [h0, map_zero]
  · intro hl
    exact (hl (Finset.mem_univ l)).elim

variable [Module k M] [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M]

/-- **The universal extension.**  Let `p : P → D` be a surjection of modules over the
restricted quantum group with kernel `K`, such that `K` has no nonzero homomorphism to `D`,
and let `f 0, …, f (n - 1)` span the homomorphisms from `K` to `M` over the ground field.  Let
`E` be the pushout of `K ^ n → P ^ n` along `(κ_l) ↦ ∑ l, f l (κ_l)`, an extension of `D ^ n`
by `M`.  If `p` lifts to the middle term of every extension of `D` by `E`, then every
extension of `D` by `E` splits: the lift of `p` maps `K` to `E`, hence to `M`, where it is a
combination of the `f l`, which extend to `P` by construction; the lift corrected by these
extensions vanishes on `K` and gives a section. -/
theorem extensionsSplit_pushout (hp : Function.Surjective p)
    (hHom : ∀ h : LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] D, h = 0)
    (hf : ∀ h : LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M,
      ∃ c : Fin n → k, h = ∑ l, c l • f l)
    (hlift : ∀ (B : Type w) [AddCommGroup B] [Module k B]
      [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
      [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B] [Module.Finite k B],
      RestrictedUq.IsTypeOne (Algebra.lsmul k k B :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B) →
      ∀ (i : (M × (Fin n → P)) ⧸ pushoutRel (p.compLeft (Fin n)) (sumKer C ζ p f)
          →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
        (q : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] D),
        Function.Injective i → Function.Surjective q → Function.Exact i q →
        ∃ g : P →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B, q ∘ₗ g = p) :
    ExtensionsSplit.{w} C ζ D
      ((M × (Fin n → P)) ⧸ pushoutRel (p.compLeft (Fin n)) (sumKer C ζ p f)) := by
  classical
  intro B _ _ _ _ _ hB i q hi hq hiq
  obtain ⟨g, hg⟩ := hlift B hB i q hi hq hiq
  have hg' : ∀ x, q (g x) = p x := fun x => LinearMap.congr_fun hg x
  have hj := pushoutInl_injective (p.compLeft (Fin n)) (sumKer C ζ p f)
  -- the lift of `p` maps the kernel of `p` into the image of the universal extension
  have h1 : ∀ κ : LinearMap.ker p, g (κ : P) ∈ LinearMap.range i := fun κ => by
    refine (hiq _).1 ?_
    rw [hg']
    exact κ.2
  let gK : LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      (M × (Fin n → P)) ⧸ pushoutRel (p.compLeft (Fin n)) (sumKer C ζ p f) :=
    (LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ
      (g ∘ₗ (LinearMap.ker p).subtype).codRestrict (LinearMap.range i) h1
  have hgK : ∀ κ : LinearMap.ker p, i (gK κ) = g (κ : P) := fun κ =>
    congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply
      ((g ∘ₗ (LinearMap.ker p).subtype).codRestrict (LinearMap.range i) h1 κ))
  -- and there into `M`, as the kernel of `p` has no nonzero homomorphism to `D`
  have h2 : ∀ κ : LinearMap.ker p, gK κ ∈
      LinearMap.range (pushoutInl (p.compLeft (Fin n)) (sumKer C ζ p f)) := fun κ => by
    refine (exact_pushoutInl_pushoutDesc (p.compLeft (Fin n)) (sumKer C ζ p f) _).1 ?_
    funext l
    exact LinearMap.congr_fun (hHom (LinearMap.proj l ∘ₗ
      pushoutDesc (p.compLeft (Fin n)) (sumKer C ζ p f) ∘ₗ gK)) κ
  let hK : LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M :=
    (LinearEquiv.ofInjective _ hj).symm.toLinearMap ∘ₗ gK.codRestrict _ h2
  have hhK : ∀ κ : LinearMap.ker p,
      pushoutInl (p.compLeft (Fin n)) (sumKer C ζ p f) (hK κ) = gK κ := fun κ =>
    congrArg Subtype.val ((LinearEquiv.ofInjective _ hj).apply_symm_apply
      (gK.codRestrict _ h2 κ))
  obtain ⟨c, hc⟩ := hf hK
  -- the extensions of the `f l` to `P`
  let ext : Fin n → P →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      (M × (Fin n → P)) ⧸ pushoutRel (p.compLeft (Fin n)) (sumKer C ζ p f) := fun l =>
    pushoutInr (p.compLeft (Fin n)) (sumKer C ζ p f) ∘ₗ
      LinearMap.single (RestrictedUq (RootDatum.rootLattice C) k ζ) (fun _ : Fin n => P) l
  have hext : ∀ (l : Fin n) (κ : LinearMap.ker p),
      ext l (κ : P) = pushoutInl (p.compLeft (Fin n)) (sumKer C ζ p f) (f l κ) := by
    intro l κ
    have hmem : (Pi.single l (κ : P) : Fin n → P) ∈ LinearMap.ker (p.compLeft (Fin n)) := by
      rw [LinearMap.mem_ker]
      funext l'
      rw [LinearMap.compLeft_apply, Function.comp_apply, Pi.zero_apply]
      by_cases h : l' = l
      · subst h
        rw [Pi.single_eq_same]
        exact κ.2
      · rw [Pi.single_eq_of_ne h, map_zero]
    have h3 := pushoutInr_coe (p.compLeft (Fin n)) (sumKer C ζ p f) ⟨_, hmem⟩
    rw [sumKer_single C ζ p f l κ hmem] at h3
    exact h3
  -- the corrected lift vanishes on the kernel of `p` and still lifts `p`
  let g' : P →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B :=
    g - ∑ l, c l • (i ∘ₗ ext l)
  have hg'K : ∀ x ∈ LinearMap.ker p, g' x = 0 := by
    intro x hx
    have h4 : g x = i (pushoutInl (p.compLeft (Fin n)) (sumKer C ζ p f) (hK ⟨x, hx⟩)) := by
      rw [hhK, hgK]
    have h5 : ∀ l, (c l • (i ∘ₗ ext l)) x =
        i (pushoutInl (p.compLeft (Fin n)) (sumKer C ζ p f) ((c l • f l) ⟨x, hx⟩)) := by
      intro l
      rw [LinearMap.smul_apply, LinearMap.comp_apply, hext l ⟨x, hx⟩, LinearMap.smul_apply,
        ← smul_one_smul (RestrictedUq (RootDatum.rootLattice C) k ζ) (c l) (f l ⟨x, hx⟩),
        map_smul, map_smul, smul_one_smul]
    change g x - (∑ l, c l • (i ∘ₗ ext l)) x = 0
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun l _ => h5 l, ← map_sum, ← map_sum,
      ← LinearMap.sum_apply, ← hc, h4, sub_self]
  have hqg' : ∀ x, q (g' x) = p x := by
    intro x
    have h6 : ∀ l, q ((c l • (i ∘ₗ ext l)) x) = 0 := by
      intro l
      rw [LinearMap.smul_apply, LinearMap.comp_apply,
        ← smul_one_smul (RestrictedUq (RootDatum.rootLattice C) k ζ) (c l) (i (ext l x)),
        map_smul, hiq.apply_apply_eq_zero, smul_zero]
    change q (g x - (∑ l, c l • (i ∘ₗ ext l)) x) = p x
    rw [map_sub, LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun l _ => h6 l, sub_zero,
      hg']
  -- it factors through `p`, and the factor is a section
  let s : D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B :=
    (LinearMap.ker p).liftQ g' hg'K ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap
  have hs : ∀ x, s (p x) = g' x := by
    intro x
    have h7 : (p.quotKerEquivOfSurjective hp).symm (p x) = (LinearMap.ker p).mkQ x := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change (LinearMap.ker p).liftQ g' hg'K ((p.quotKerEquivOfSurjective hp).symm (p x)) = _
    rw [h7]
    rfl
  refine ⟨s, LinearMap.ext fun d => ?_⟩
  obtain ⟨x, rfl⟩ := hp d
  rw [LinearMap.comp_apply, hs, hqg']
  rfl

end Universal

end Tilting
