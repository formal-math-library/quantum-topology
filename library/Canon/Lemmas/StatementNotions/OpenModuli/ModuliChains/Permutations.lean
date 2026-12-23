/-
Permutations of the factors of disjoint unions of open surfaces.
-/
import Canon.StatementNotions.OpenModuli.ModuliUnion

/-!
# Permutations of factors

The symmetric group acts on the products of `n` objects of the category of chains by strips that put
the boundaries in another order.

## Main definitions

* `StatementNotions.OpenModuli.ModuliChains.prod`: the product of `n` objects.
* `StatementNotions.OpenModuli.ModuliChains.permutation`: the isomorphisms that permute its factors.
-/

open CategoryTheory ChainFactorization DGSymmetricMonoidalCategory Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli.ModuliChains

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {n : ℕ}

theorem strips_comp {X Y Z : ModuliChains K d L} (e : BoundaryIso X.boundary.1 Y.boundary.1)
    (f : BoundaryIso Y.boundary.1 Z.boundary.1) :
    (stripsIso e).hom ≫ (stripsIso f).hom = (stripsIso (K := K) (d := d) (e.trans f)).hom :=
  SurfaceChains.strips_comp_strips e f

theorem tensorHom_strips {X X' Y Y' : ModuliChains K d L}
    (e : BoundaryIso X.boundary.1 X'.boundary.1) (f : BoundaryIso Y.boundary.1 Y'.boundary.1) :
    tensorHom (R := K) (stripsIso e).hom (stripsIso f).hom =
      (stripsIso (X := tensorObj (R := K) X Y) (Y := tensorObj (R := K) X' Y') (e.union f)).hom :=
  SurfaceChains.union_strips e f

/-- The product `a 0 ⊗ (a 1 ⊗ ⋯)` of `n` objects. -/
def prod : ∀ {n : ℕ}, (Fin n → ModuliChains K d L) → ModuliChains K d L
  | 0, _ => ⟨OpenBoundary.empty L⟩
  | _ + 1, a => tensorObj (R := K) (a 0) (prod fun i => a i.succ)

/-- The place in the product of an open boundary of a factor. -/
def place : ∀ {n : ℕ} (a : Fin n → ModuliChains K d L) (i : Fin n),
    Fin (a i).boundary.1.numOpen → Fin (prod a).boundary.1.numOpen
  | _ + 1, a, i => i.cases (motive := fun i => Fin (a i).boundary.1.numOpen → _) (Fin.castAdd _)
      fun i k => Fin.natAdd _ (place (fun i => a i.succ) i k)

theorem bijective_place (a : Fin n → ModuliChains K d L) :
    Bijective fun p : Σ i, Fin (a i).boundary.1.numOpen => place a p.1 p.2 := by
  induction n with
  | zero => exact ⟨fun p => p.1.elim0, fun k => Fin.elim0 k⟩
  | succ n ih =>
    refine ⟨?_, fun k => ?_⟩
    · rintro ⟨i, k⟩ ⟨j, l⟩ h
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact congrArg _ (Fin.castAdd_injective _ _ h)
        | succ j => exact absurd (congrArg Fin.val h) (k.2.trans_le (Nat.le_add_right _ _)).ne
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd (congrArg Fin.val h).symm (l.2.trans_le (Nat.le_add_right _ _)).ne
        | succ j =>
          cases (ih fun i => a i.succ).1 (a₁ := ⟨i, k⟩) (a₂ := ⟨j, l⟩) (Fin.natAdd_injective _ _ h)
          rfl
    · induction k using Fin.addCases with
      | left k => exact ⟨⟨0, k⟩, rfl⟩
      | right k =>
        obtain ⟨⟨i, l⟩, h⟩ := (ih fun i => a i.succ).2 k
        exact ⟨⟨i.succ, l⟩, congrArg (Fin.natAdd _) h⟩

theorem branes_place (a : Fin n → ModuliChains K d L) (i : Fin n)
    (k : Fin (a i).boundary.1.numOpen) :
    (prod a).boundary.1.src (place a i k) = (a i).boundary.1.src k ∧
      (prod a).boundary.1.tgt (place a i k) = (a i).boundary.1.tgt k := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact ⟨Fin.append_left _ _ k, Fin.append_left _ _ k⟩
    | succ i => exact ⟨(Fin.append_right _ _ _).trans (ih (fun i => a i.succ) i k).1,
        (Fin.append_right _ _ _).trans (ih (fun i => a i.succ) i k).2⟩

variable {a b : Fin n → ModuliChains K d L} {σ : Equiv.Perm (Fin n)}

/-- A permutation of the factors identifies the boundaries of the products. -/
theorem existsUnique_permutation (h : ∀ i, b i = a (σ i)) :
    ∃! e : BoundaryIso (prod b).boundary.1 (prod a).boundary.1,
      ∀ i k l, k.val = l.val → e.intervals (place b i k) = place a (σ i) l := by
  obtain rfl : b = fun i => a (σ i) := funext h
  let p := Equiv.ofBijective _ (bijective_place fun i => a (σ i))
  let s := p.symm.trans ((Equiv.sigmaCongrLeft (β := fun i => Fin (a i).boundary.1.numOpen) σ).trans
    (.ofBijective _ (bijective_place a)))
  have hs : ∀ i k l, k.val = l.val → s (place (fun i => a (σ i)) i k) = place a (σ i) l := by
    intro i k l hl
    obtain rfl : k = l := Fin.ext hl
    exact congrArg (fun u => place a (σ u.1) u.2) (p.symm_apply_apply ⟨i, k⟩)
  have hp : ∀ o, ∃ i k, place (fun i => a (σ i)) i k = o := fun o =>
    let ⟨u, h⟩ := p.surjective o
    ⟨_, _, h⟩
  refine ⟨⟨finCongr ((prod _).boundary.2.trans (prod _).boundary.2.symm), s, fun o => ?_,
    fun o => ?_⟩, hs, fun e he => BoundaryIso.ext_apply (fun c => ?_) fun o => ?_⟩
  · obtain ⟨i, k, rfl⟩ := hp o
    rw [hs i k k rfl, (branes_place _ _ _).1, (branes_place _ _ _).1]
  · obtain ⟨i, k, rfl⟩ := hp o
    rw [hs i k k rfl, (branes_place _ _ _).2, (branes_place _ _ _).2]
  · exact absurd (c.2.trans_eq (prod _).boundary.2) (Nat.not_lt_zero _)
  · obtain ⟨i, k, rfl⟩ := hp o
    exact congrArg Fin.val ((he i k k rfl).trans (hs i k k rfl).symm)

/-- The isomorphism that puts the factors of a product in another order. -/
def permutation (σ : Equiv.Perm (Fin n)) (h : ∀ i, b i = a (σ i)) : prod b ≅ prod a :=
  stripsIso (existsUnique_permutation h).choose

end StatementNotions.OpenModuli.ModuliChains
