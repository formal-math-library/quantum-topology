/-
Codes of closed surface groups.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Generators
import Canon.Lemmas.LowDimensionalTopology.IBundle.SurfaceSubgroups
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Codes of closed surface groups

A code of a closed surface group is orientability and genus.  Its presentation has the standard
relator in numbered letters, and codes of positive genus with isomorphic groups are equal: the
homomorphisms to the group of order two are counted, and all lift to the integers exactly in the
orientable case.

## Main definitions

* `LowDimensionalTopology.IBundle.SurfaceCode`, `LowDimensionalTopology.IBundle.presentation`.

## Main results

* `LowDimensionalTopology.IBundle.nonempty_orientable_iso`, `exists_squares_iso`.
* `LowDimensionalTopology.IBundle.eq_of_mulEquiv`: isomorphic groups have equal codes.
* `LowDimensionalTopology.IBundle.primrec_presentation`.
-/

open Port.SurfaceWord NormalSurfaces.Conjugacy
open LowDimensionalTopology.Sol (eval gen)
open scoped commutatorElement

namespace LowDimensionalTopology.IBundle

/-- A code of a closed surface group: orientability and genus. -/
abbrev SurfaceCode : Type := Bool × ℕ

/-- The relator of a code. -/
def surfaceRelator (c : SurfaceCode) : GenWord :=
  (List.range c.2).flatMap fun j => bif c.1 then
    [(2 * j, true), (2 * j + 1, true), (2 * j, false), (2 * j + 1, false)]
  else [(j, true), (j, true)]

/-- The presentation of a code. -/
def presentation (c : SurfaceCode) : Presentation :=
  (bif c.1 then 2 * c.2 else c.2, [surfaceRelator c])

/-- The value of a flattened word. -/
theorem eval_flatMap {H : Type*} [Group H] (f : ℕ → H) (w : ℕ → GenWord) (l : List ℕ) :
    eval f (l.flatMap w) = (l.map fun j => eval f (w j)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The number of a generator of an orientable group. -/
def handleIndex {g : ℕ} (p : Fin g × Fin 2) : ℕ := 2 * p.1 + p.2

/-- The relator of an orientable code means the product of commutators. -/
theorem eval_surfaceRelator_true {g : ℕ} {H : Type*} [Group H] (f : ℕ → H) :
    eval f (surfaceRelator (true, g)) =
      FreeGroup.lift (fun p : Fin g × Fin 2 => f (handleIndex p)) (orientableWord g) := by
  rw [surfaceRelator, eval_flatMap, ← List.map_coe_finRange_eq_range, List.map_map,
    orientableWord, List.ofFn_eq_map, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  simp [handleIndex, commutatorElement_def, mul_assoc]

/-- The relator of a nonorientable code means the product of squares. -/
theorem eval_surfaceRelator_false {k : ℕ} {H : Type*} [Group H] (f : ℕ → H) :
    eval f (surfaceRelator (false, k)) =
      FreeGroup.lift (fun i : Fin k => f i) (squaresWord k) := by
  rw [surfaceRelator, eval_flatMap, ← List.map_coe_finRange_eq_range, List.map_map,
    squaresWord, List.ofFn_eq_map, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  simp [pow_two]

/-- A presentation whose only relator means that of a one-relator group presents it, generator by
generator. -/
theorem exists_iso_of_eval {α : Type} {r : FreeGroup α} {P : Presentation} {w : GenWord}
    (hw : P.2 = [w]) (num : α → ℕ) (hnum : Function.Injective num)
    (hlt : ∀ a, num a < P.1) (hsurj : ∀ i < P.1, ∃ a, num a = i)
    (hev : ∀ {H : Type} [Group H] (f : ℕ → H), eval f w = FreeGroup.lift (f ∘ num) r) :
    ∃ e : PresentedGroup {r} ≃* listedGroup P, ∀ a, e (.of a) = gen P (num a) := by
  have hf : ∀ x ∈ ({r} : Set (FreeGroup α)), FreeGroup.lift (gen P ∘ num) x = 1 := by
    rintro x rfl
    rw [← hev]
    exact Sol.eval_gen_relator (by rw [hw]; exact List.mem_singleton_self _)
  let v : α → PresentedGroup {r} := PresentedGroup.of
  have hv : Function.extend num v 1 ∘ num = v := funext fun a => hnum.extend_apply _ _ a
  obtain ⟨ψ, hψ⟩ := Sol.exists_hom_of_eval (P := P) (Function.extend num v 1)
    (fun k hk => by
      rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => by have := hlt a; omega), Pi.one_apply])
    (fun x hx => by
      obtain rfl := List.mem_singleton.1 (hw ▸ hx)
      rw [hev, hv, show FreeGroup.lift v = PresentedGroup.mk _ from
        FreeGroup.ext_hom _ _ fun a => by simp [v]; rfl]
      exact PresentedGroup.one_of_mem (Set.mem_singleton _))
  refine ⟨(PresentedGroup.toGroup hf).toMulEquiv ψ (PresentedGroup.ext fun a => ?_)
    (Sol.hom_ext_gen fun k hk => ?_), fun a => PresentedGroup.toGroup.of hf⟩
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply, PresentedGroup.toGroup.of, Function.comp_apply,
      hψ, hnum.extend_apply]
  · obtain ⟨a, rfl⟩ := hsurj k hk
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, hψ, hnum.extend_apply,
      PresentedGroup.toGroup.of]
    rfl

/-- **An orientable code presents the surface group.** -/
theorem nonempty_orientable_iso (g : ℕ) :
    Nonempty (PresentedGroup {orientableWord g} ≃* listedGroup (presentation (true, g))) :=
  Exists.nonempty <| exists_iso_of_eval (P := presentation (true, g)) rfl handleIndex
    (fun p q h => by
      obtain ⟨⟨i, hi⟩, ⟨a, ha⟩⟩ := p
      obtain ⟨⟨j, hj⟩, ⟨b, hb⟩⟩ := q
      simp only [handleIndex] at h
      simp only [Prod.mk.injEq, Fin.mk.injEq]
      omega)
    (fun p => by simp [handleIndex, presentation]; omega)
    (fun i hi => ⟨(⟨i / 2, by simp [presentation] at hi; omega⟩, ⟨i % 2, by omega⟩),
      Nat.div_add_mod i 2⟩)
    fun f => eval_surfaceRelator_true f

/-- **A nonorientable code presents the surface group**, generator by generator. -/
theorem exists_squares_iso (k : ℕ) :
    ∃ e : PresentedGroup {squaresWord k} ≃* listedGroup (presentation (false, k)),
      ∀ i : Fin k, e (.of i) = gen (presentation (false, k)) i :=
  exists_iso_of_eval (P := presentation (false, k)) rfl (Fin.val : Fin k → ℕ) Fin.val_injective
    (fun a => by simp [presentation]) (fun i hi => ⟨⟨i, by simpa [presentation] using hi⟩, rfl⟩)
    fun f => eval_surfaceRelator_false f

/-- A nonorientable code presents the surface group. -/
theorem nonempty_squares_iso (k : ℕ) :
    Nonempty (PresentedGroup {squaresWord k} ≃* listedGroup (presentation (false, k))) :=
  (exists_squares_iso k).nonempty

/-- Homomorphisms of a one-relator group to a commutative group that kills the relator are the
values on the generators. -/
theorem card_hom_of_forall {α : Type} [Fintype α] {r : FreeGroup α}
    (h : ∀ v : α → Multiplicative (ZMod 2), FreeGroup.lift v r = 1) :
    Nat.card (PresentedGroup {r} →* Multiplicative (ZMod 2)) = 2 ^ Fintype.card α := by
  let e : (PresentedGroup {r} →* Multiplicative (ZMod 2)) ≃ (α → Multiplicative (ZMod 2)) :=
    { toFun := fun φ a => φ (.of a)
      invFun := fun v => PresentedGroup.toGroup (f := v) fun x hx => by
        rw [Set.mem_singleton_iff.1 hx]; exact h v
      left_inv := fun φ => PresentedGroup.ext fun a => by simp
      right_inv := fun v => funext fun a => by simp }
  classical
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp

/-- **Codes of positive genus with isomorphic groups are equal.** -/
theorem eq_of_mulEquiv {c d : SurfaceCode} (hc : c.2 ≠ 0) (hd : d.2 ≠ 0)
    (φ : listedGroup (presentation c) ≃* listedGroup (presentation d)) : c = d := by
  obtain ⟨ε, g⟩ := c
  obtain ⟨ε', g'⟩ := d
  have key : ∀ (ε : Bool) (g : ℕ), g ≠ 0 →
      Nat.card (listedGroup (presentation (ε, g)) →* Multiplicative (ZMod 2)) =
          2 ^ (bif ε then 2 * g else g) ∧
        ((∀ f : listedGroup (presentation (ε, g)) →* Multiplicative (ZMod 2),
          ∃ F : listedGroup (presentation (ε, g)) →* Multiplicative ℤ,
            ∀ x, f x = Multiplicative.ofAdd ((F x).toAdd : ZMod 2)) ↔ ε = true) := by
    intro ε g hg
    cases ε
    · obtain ⟨e⟩ := nonempty_squares_iso g
      have hrel : ∀ v : Fin g → Multiplicative (ZMod 2),
          FreeGroup.lift v (squaresWord g) = 1 := fun v => by
        rw [squaresWord, map_list_prod, List.map_ofFn]
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
        rw [Function.comp_apply, map_pow, FreeGroup.lift_apply_of]
        generalize v l = z
        revert z
        decide
      refine ⟨?_, iff_of_false (fun hall => ?_) (by simp)⟩
      · rw [← Nat.card_congr (e.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2))),
          card_hom_of_forall hrel]
        simp
      · let i₀ : Fin g := ⟨0, Nat.pos_of_ne_zero hg⟩
        let f₀ : PresentedGroup {squaresWord g} →* Multiplicative (ZMod 2) :=
          PresentedGroup.toGroup (f := fun i => Multiplicative.ofAdd (if i = i₀ then 1 else 0))
            fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hrel _
        obtain ⟨F, hF⟩ := hall (f₀.comp e.symm.toMonoidHom)
        let G : Fin g → ℤ := fun i => (F (e (.of i))).toAdd
        have hsum : (List.ofFn fun i => 2 * G i).sum = 0 := by
          let ψ : FreeGroup (Fin g) →* Multiplicative ℤ :=
            (F.comp e.toMonoidHom).comp (PresentedGroup.mk {squaresWord g})
          have h : ψ (List.ofFn fun i => FreeGroup.of i ^ 2).prod = 1 := by
            show F (e (PresentedGroup.mk _ (squaresWord g))) = 1
            rw [PresentedGroup.one_of_mem (Set.mem_singleton _), map_one, map_one]
          rw [map_list_prod, List.map_ofFn] at h
          have h' := congrArg Multiplicative.toAdd h
          rw [toAdd_list_sum, List.map_ofFn, toAdd_one] at h'
          refine Eq.trans (congrArg List.sum (congrArg List.ofFn (funext fun i => ?_))) h'
          simp [G, ψ, two_mul, pow_two, PresentedGroup.of]
        have hG : ∀ i, ((G i : ℤ) : ZMod 2) = if i = i₀ then 1 else 0 := fun i => by
          have := hF (e (.of i))
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
            f₀, PresentedGroup.toGroup.of] at this
          exact (Multiplicative.ofAdd.injective this).symm
        have h0 : (List.ofFn G).sum = 0 := by
          simp only [List.sum_ofFn, ← Finset.mul_sum] at hsum
          rw [List.sum_ofFn]
          omega
        have h1 : (((List.ofFn G).sum : ℤ) : ZMod 2) = 1 := by
          rw [List.sum_ofFn, Int.cast_sum]
          simp [hG]
        rw [h0] at h1
        simp at h1
    · obtain ⟨e⟩ := nonempty_orientable_iso g
      refine ⟨?_, iff_of_true (fun f => ?_) rfl⟩
      · rw [← Nat.card_congr (e.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2))),
          card_hom_of_forall fun v => by
            rw [orientableWord, map_list_prod, List.map_ofFn]
            refine List.prod_eq_one fun x hx => ?_
            obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
            rw [Function.comp_apply, map_commutatorElement,
              commutatorElement_eq_one_iff_mul_comm, mul_comm]]
        simp [mul_comm]
      · refine exists_lift_of_surjective (π := e.toMonoidHom.comp (PresentedGroup.mk _))
          (e.surjective.comp (PresentedGroup.mk_surjective _)) ?_ f
        rw [show (e.toMonoidHom.comp (PresentedGroup.mk {orientableWord g})).ker =
          (PresentedGroup.mk {orientableWord g}).ker from Subgroup.ext fun u => by simp]
        exact QuotientGroup.ker_mk' _
  obtain ⟨hcard, hl⟩ := key ε g hc
  obtain ⟨hcard', hl'⟩ := key ε' g' hd
  have hN := Nat.card_congr (φ.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2)))
  rw [hcard, hcard'] at hN
  have hN' := Nat.pow_right_injective le_rfl hN
  have hε : ε = true ↔ ε' = true := by
    rw [← hl, ← hl']
    constructor
    · intro h f
      obtain ⟨F, hF⟩ := h (f.comp φ.toMonoidHom)
      exact ⟨F.comp φ.symm.toMonoidHom, fun x => by simpa using hF (φ.symm x)⟩
    · intro h f
      obtain ⟨F, hF⟩ := h (f.comp φ.symm.toMonoidHom)
      exact ⟨F.comp φ.toMonoidHom, fun x => by simpa using hF (φ x)⟩
  obtain rfl : ε = ε' := Bool.eq_iff_iff.2 hε
  cases ε <;> simp at hN' ⊢ <;> omega

/-- The presentation is primitive recursive. -/
theorem primrec_presentation : Primrec presentation := by
  have hj : Primrec fun p : SurfaceCode × ℕ => 2 * p.2 :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have l : ∀ b : Bool, Primrec fun p : SurfaceCode × ℕ => (2 * p.2, b) :=
    fun b => hj.pair (Primrec.const b)
  have l' : ∀ b : Bool, Primrec fun p : SurfaceCode × ℕ => (2 * p.2 + 1, b) :=
    fun b => (Primrec.succ.comp hj).pair (Primrec.const b)
  have m : Primrec fun p : SurfaceCode × ℕ => (p.2, true) :=
    Primrec.snd.pair (Primrec.const true)
  exact (Primrec.cond Primrec.fst (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      Primrec.snd).pair
    (Primrec.list_cons.comp (Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd)
      (Primrec.cond (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (l true) (Primrec.list_cons.comp (l' true)
          (Primrec.list_cons.comp (l false) (Primrec.list_cons.comp (l' false)
            (Primrec.const [])))))
        (Primrec.list_cons.comp m (Primrec.list_cons.comp m (Primrec.const [])))).to₂)
      (Primrec.const []))

end LowDimensionalTopology.IBundle
