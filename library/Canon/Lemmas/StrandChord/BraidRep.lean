/-
The braid relations for the elements that an associator defines on chord diagrams on strands.
-/
import Canon.Braid.Perm
import Canon.StrandChord.Associator
import Canon.Lemmas.StrandChord.TwistAssociator
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The braid group representation of an associator

Let `Φ` be an invertible element of the completed algebra of chord diagrams on three strands and
`r` an invertible element of the completed algebra on two strands that satisfy the pentagon
relation, one hexagon relation and the symmetry of `r` (`StrandChord.IsBraidingPair`).  On `n`
strands let `Φ_i` be `Φ` with its first strand replaced by the strands `0, …, i - 1` and its
other two strands placed on the strands `i` and `i + 1`, and let `r_i` be `r` placed on the
strands `i` and `i + 1`.  In the semidirect product of the units of the completed algebra of
chord diagrams on `n` strands with the permutations of the strands, the elements
`Φ_i⁻¹ * (r_i * s_i) * Φ_i`, where `s_i` is the transposition of `i` and `i + 1`, satisfy the
relations of the braid group (`StrandChord.BraidRep.gen_comm`, `StrandChord.BraidRep.gen_braid`),
so they define a homomorphism `StrandChord.braidRepOfPair` from the braid group on `n` strands.

The braid relation is reduced to four strands: the pentagon relation moves the two conjugating
associators to a common one, and then the hexagon relation and the sliding of a chord past a
doubled strand give the relation (`StrandChord.braid_of_pentagon_hexagon`).
-/

namespace StrandChord

open CompletedChordAlgebra

/-- Abstract Yang-Baxter from pentagon, hexagon, sliding, naturality. -/
theorem braid_of_pentagon_hexagon {G : Type*} [Group G] {a b w₁ w₂ u r s c : G}
    (P : w₂ * b = u * w₁ * a) (S1 : Commute w₁ r) (S2 : Commute w₂ s)
    (H : u⁻¹ * s * u * r = c * u) (N : c * s = r * c) :
    (a⁻¹ * r * a) * (b⁻¹ * s * b) * (a⁻¹ * r * a) =
      (b⁻¹ * s * b) * (a⁻¹ * r * a) * (b⁻¹ * s * b) := by
  have hA : a⁻¹ * r * a = (w₁ * a)⁻¹ * r * (w₁ * a) := by
    have : w₁⁻¹ * r * w₁ = r := by rw [mul_assoc, ← S1.eq, inv_mul_cancel_left]
    calc a⁻¹ * r * a = a⁻¹ * (w₁⁻¹ * r * w₁) * a := by rw [this]
      _ = (w₁ * a)⁻¹ * r * (w₁ * a) := by group
  have hW : w₁ * a = u⁻¹ * w₂ * b := by
    rw [mul_assoc, P, mul_assoc, inv_mul_cancel_left]
  have hB : b⁻¹ * s * b = (w₁ * a)⁻¹ * (u⁻¹ * s * u) * (w₁ * a) := by
    have : w₂⁻¹ * s * w₂ = s := by rw [mul_assoc, ← S2.eq, inv_mul_cancel_left]
    rw [hW]
    calc b⁻¹ * s * b = b⁻¹ * (w₂⁻¹ * s * w₂) * b := by rw [this]
      _ = (u⁻¹ * w₂ * b)⁻¹ * (u⁻¹ * s * u) * (u⁻¹ * w₂ * b) := by group
  have key : r * (u⁻¹ * s * u) * r = (u⁻¹ * s * u) * r * (u⁻¹ * s * u) := by
    have h1 : (u⁻¹ * s * u) * r * (u⁻¹ * s * u) = r * c * u := by
      rw [H, ← N]; group
    rw [h1, mul_assoc r c u, ← H]; group
  rw [hA, hB]
  generalize w₁ * a = W
  generalize u⁻¹ * s * u = B' at key ⊢
  calc W⁻¹ * r * W * (W⁻¹ * B' * W) * (W⁻¹ * r * W) = W⁻¹ * (r * B' * r) * W := by group
    _ = W⁻¹ * (B' * r * B') * W := by rw [key]
    _ = W⁻¹ * B' * W * (W⁻¹ * r * W) * (W⁻¹ * B' * W) := by group

section Units

variable (R : Type*) [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  [Fintype κ] [Fintype μ]

/-- The cabling map on units. -/
noncomputable def pullU (f : κ → Option ι) :
    (CompletedChordAlgebra R ι)ˣ →* (CompletedChordAlgebra R κ)ˣ :=
  Units.map (pull R f : CompletedChordAlgebra R ι →* CompletedChordAlgebra R κ)

/-- The cabling map on units is the cabling map on the underlying elements. -/
@[simp]
theorem val_pullU (f : κ → Option ι) (x : (CompletedChordAlgebra R ι)ˣ) :
    (pullU R f x).val = pull R f x.val := rfl

/-- Cabling a unit along `f` and then along `g` is cabling it along the composite map of
strands. -/
theorem pullU_pullU (f : κ → Option ι) (g : μ → Option κ) (x : (CompletedChordAlgebra R ι)ˣ) :
    pullU R g (pullU R f x) = pullU R (fun c => (g c).bind f) x :=
  Units.ext (pull_pull R f g x.val)

/-- Cabling a unit along the identity map of strands does not change it. -/
theorem pullU_some [Fintype ι] (x : (CompletedChordAlgebra R ι)ˣ) :
    pullU R (some : ι → Option ι) x = x :=
  Units.ext (pull_some R x.val)

omit [Fintype κ] in
/-- Sliding for units: a unit cabled along `f` commutes with every unit placed, along `e`, on
strands that all lie over the one strand `j`. -/
theorem commute_pullU_pullU_of_fibre (f : μ → Option ι) (e : μ → Option κ) (j : ι)
    (h : ∀ a, e a ≠ none → f a = some j) (y : (CompletedChordAlgebra R ι)ˣ)
    (x : (CompletedChordAlgebra R κ)ˣ) : Commute (pullU R f y) (pullU R e x) :=
  Units.ext (commute_pull_pull_of_fibre R f e j h y.val x.val)

omit [Fintype κ] in
/-- Locality for units: units placed on disjoint sets of strands commute. -/
theorem commute_pullU_pullU_of_disjoint (f : μ → Option ι) (e : μ → Option κ)
    (h : ∀ a, f a = none ∨ e a = none) (y : (CompletedChordAlgebra R ι)ˣ)
    (x : (CompletedChordAlgebra R κ)ˣ) : Commute (pullU R f y) (pullU R e x) :=
  Units.ext (commute_pull_pull_of_disjoint R f e h y.val x.val)

variable (ι) in
/-- The action of the permutations of the strands on the units of the completed algebra. -/
noncomputable def permAut [Fintype ι] :
    Equiv.Perm ι →* MulAut (CompletedChordAlgebra R ι)ˣ where
  toFun τ :=
    { toFun := pullU R fun a => some (τ.symm a)
      invFun := pullU R fun a => some (τ a)
      left_inv := fun x => by
        rw [pullU_pullU]
        simpa using pullU_some R x
      right_inv := fun x => by
        rw [pullU_pullU]
        simpa using pullU_some R x
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun x => pullU_some R x
  map_mul' σ τ := MulEquiv.ext fun x =>
    (pullU_pullU R (fun a => some (τ.symm a)) (fun a => some (σ.symm a)) x).symm

/-- A permutation of the strands acts on a unit by cabling along its inverse. -/
theorem permAut_apply [Fintype ι] (τ : Equiv.Perm ι) (x : (CompletedChordAlgebra R ι)ˣ) :
    permAut R ι τ x = pullU R (fun a => some (τ.symm a)) x := rfl

/-- A permutation of the strands applied to a unit cabled along `f` is the unit cabled along `f`
composed with the inverse permutation. -/
theorem permAut_pullU (τ : Equiv.Perm κ) (f : κ → Option ι) (x : (CompletedChordAlgebra R ι)ˣ) :
    permAut R κ τ (pullU R f x) = pullU R (fun a => f (τ.symm a)) x := by
  rw [permAut_apply, pullU_pullU]
  rfl

/-- A permutation `τ` of the strands sends a unit cabled along `f` to the unit cabled along `f'`
when `f'` is `f` composed with the inverse of `τ`. -/
theorem permAut_pullU_eq (τ : Equiv.Perm κ) (f f' : κ → Option ι)
    (h : ∀ a, f (τ.symm a) = f' a) (x : (CompletedChordAlgebra R ι)ˣ) :
    permAut R κ τ (pullU R f x) = pullU R f' x := by
  rw [permAut_pullU]
  exact congrArg (fun g => pullU R g x) (funext h)

/-- Cabling a unit along `f` and then along `g` is cabling it along `k` when `k` is the composite
map of strands. -/
theorem pullU_pullU_eq (f : κ → Option ι) (g : μ → Option κ) (k : μ → Option ι)
    (h : ∀ c, (g c).bind f = k c) (x : (CompletedChordAlgebra R ι)ˣ) :
    pullU R g (pullU R f x) = pullU R k x := by
  rw [pullU_pullU]
  exact congrArg (fun g => pullU R g x) (funext h)

end Units

section Semidirect

open SemidirectProduct

variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}

/-- In a semidirect product, an element of the acting group passes an element of the normal
subgroup by acting on it. -/
theorem inr_mul_inl (g : G) (x : N) :
    (inr g * inl x : N ⋊[φ] G) = inl (φ g x) * inr g := by
  rw [inl_aut, map_inv, inv_mul_cancel_right]

/-- In a semidirect product, an element `x` of the normal subgroup commutes with `y * g` when it
commutes with `y` and is fixed by `g`. -/
theorem commute_inl_mul_inr {x y : N} {g : G} (hc : Commute x y) (hg : φ g x = x) :
    Commute (inl x : N ⋊[φ] G) (inl y * inr g) := by
  show inl x * (inl y * inr g) = inl y * inr g * inl x
  rw [mul_assoc, inr_mul_inl, hg, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc.eq]

end Semidirect

section Core

open SemidirectProduct

variable (R : Type*) [CommRing R]

/-- The relations between an element `Φ` on three strands and an element `r` on two strands
that make the braid relations hold. -/
structure IsBraidingPair (Φ : (CompletedChordAlgebra R (Fin 3))ˣ)
    (r : (CompletedChordAlgebra R (Fin 2))ˣ) : Prop where
  /-- The pentagon relation for `Φ`, on four strands. -/
  pentagon : pullU R ![none, some 0, some 1, some 2] Φ *
      pullU R ![some 0, some 1, some 1, some 2] Φ *
      pullU R ![some 0, some 1, some 2, none] Φ =
    pullU R ![some 0, some 1, some 2, some 2] Φ * pullU R ![some 0, some 0, some 1, some 2] Φ
  /-- The hexagon relation between `Φ` and `r`, on three strands. -/
  hexagon : pullU R ![some 2, some 0, some 1] Φ * pullU R ![some 0, some 1, some 1] r * Φ =
    pullU R ![some 0, none, some 1] r * pullU R ![some 1, some 0, some 2] Φ *
      pullU R ![some 0, some 1, none] r
  /-- The element `r` does not change when its two strands are exchanged. -/
  symm : pullU R ![some 1, some 0] r = r

variable {R}

section FourStrands

variable {Φ : (CompletedChordAlgebra R (Fin 3))ˣ} {r : (CompletedChordAlgebra R (Fin 2))ˣ}

/-- On four strands the associator with its middle strand doubled commutes with the element `r`
on the two copies. -/
theorem commute_pullU_double_one (Φ : (CompletedChordAlgebra R (Fin 3))ˣ)
    (r : (CompletedChordAlgebra R (Fin 2))ˣ) :
    Commute (pullU R ![some 0, some 1, some 1, some 2] Φ)
      (pullU R ![none, some 0, some 1, none] r) :=
  commute_pullU_pullU_of_fibre R _ _ 1 (by decide) _ _

/-- On four strands the associator with its last strand doubled commutes with the element `r`
on the two copies. -/
theorem commute_pullU_double_two (Φ : (CompletedChordAlgebra R (Fin 3))ˣ)
    (r : (CompletedChordAlgebra R (Fin 2))ˣ) :
    Commute (pullU R ![some 0, some 1, some 2, some 2] Φ)
      (pullU R ![none, none, some 0, some 1] r) :=
  commute_pullU_pullU_of_fibre R _ _ 2 (by decide) _ _

/-- The hexagon relation on the last three of four strands, in the form used for the braid
relation. -/
theorem IsBraidingPair.hexagon_four (h : IsBraidingPair R Φ r) :
    (pullU R ![none, some 0, some 1, some 2] Φ)⁻¹ * pullU R ![none, none, some 0, some 1] r *
        permAut R (Fin 4) (Equiv.swap 2 3) (pullU R ![none, some 0, some 1, some 2] Φ) *
        permAut R (Fin 4) (Equiv.swap 2 3) (pullU R ![none, some 0, some 1, none] r) =
      permAut R (Fin 4) (Equiv.swap 2 3)
          (permAut R (Fin 4) (Equiv.swap 1 2) (pullU R ![none, some 0, some 1, some 1] r)) *
        permAut R (Fin 4) (Equiv.swap 2 3)
          (permAut R (Fin 4) (Equiv.swap 1 2) (pullU R ![none, some 0, some 1, some 2] Φ)) := by
  have hex := congrArg (pullU R ![none, some 1, some 2, some 0]) h.hexagon
  rw [map_mul, map_mul, map_mul, map_mul,
    pullU_pullU_eq R _ _ ![none, some 0, some 1, some 2] (by decide),
    pullU_pullU_eq R _ _ ![none, some 1, some 1, some 0] (by decide),
    pullU_pullU_eq R _ _ ![none, none, some 1, some 0] (by decide),
    pullU_pullU_eq R _ _ ![none, some 0, some 2, some 1] (by decide),
    pullU_pullU_eq R _ _ ![none, some 1, none, some 0] (by decide)] at hex
  have e1 : pullU R ![none, none, some 1, some 0] r = pullU R ![none, none, some 0, some 1] r := by
    conv_lhs => rw [← h.symm]
    exact pullU_pullU_eq R _ _ _ (by decide) r
  have e2 : pullU R ![none, some 1, none, some 0] r = pullU R ![none, some 0, none, some 1] r := by
    conv_lhs => rw [← h.symm]
    exact pullU_pullU_eq R _ _ _ (by decide) r
  rw [e1, e2] at hex
  rw [permAut_pullU_eq R (Equiv.swap 2 3) _ ![none, some 0, some 2, some 1] (by decide),
    permAut_pullU_eq R (Equiv.swap 2 3) _ ![none, some 0, none, some 1] (by decide),
    permAut_pullU_eq R (Equiv.swap 1 2) _ ![none, some 1, some 0, some 1] (by decide),
    permAut_pullU_eq R (Equiv.swap 2 3) _ ![none, some 1, some 1, some 0] (by decide),
    permAut_pullU_eq R (Equiv.swap 1 2) _ ![none, some 1, some 0, some 2] (by decide),
    permAut_pullU_eq R (Equiv.swap 2 3) _ ![none, some 1, some 2, some 0] (by decide),
    mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc]
  exact hex.symm

/-- Naturality on four strands: the element `r` between the second strand and the doubled third
one commutes with `r` on the two copies, up to the permutation of the strands. -/
theorem naturality_four (r : (CompletedChordAlgebra R (Fin 2))ˣ) :
    permAut R (Fin 4) (Equiv.swap 2 3)
          (permAut R (Fin 4) (Equiv.swap 1 2) (pullU R ![none, some 0, some 1, some 1] r)) *
        permAut R (Fin 4) (Equiv.swap 2 3)
          (permAut R (Fin 4) (Equiv.swap 1 2) (pullU R ![none, none, some 0, some 1] r)) =
      pullU R ![none, some 0, some 1, none] r *
        permAut R (Fin 4) (Equiv.swap 1 2) (permAut R (Fin 4) (Equiv.swap 2 3)
          (permAut R (Fin 4) (Equiv.swap 1 2) (pullU R ![none, some 0, some 1, some 1] r))) := by
  rw [permAut_pullU_eq R (Equiv.swap 1 2) _ ![none, some 1, some 0, some 1] (by decide),
    permAut_pullU_eq R (Equiv.swap 2 3) _ ![none, some 1, some 1, some 0] (by decide),
    permAut_pullU_eq R (Equiv.swap 1 2) _ ![none, some 0, none, some 1] (by decide),
    permAut_pullU_eq R (Equiv.swap 2 3) _ ![none, some 0, some 1, none] (by decide),
    permAut_pullU_eq R (Equiv.swap 1 2) _ ![none, some 1, some 1, some 0] (by decide)]
  exact commute_pullU_pullU_of_fibre R _ _ 1 (by decide) _ _

end FourStrands

section Place

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A cabling map intertwines two permutations of the strands that it matches. -/
theorem permAut_pullU_of_comp {ι : Type*} [Fintype ι] [DecidableEq ι] (h : κ → Option ι)
    (s : Equiv.Perm κ) (s' : Equiv.Perm ι) (hs : ∀ c, h (s.symm c) = (h c).map s'.symm)
    (x : (CompletedChordAlgebra R ι)ˣ) :
    permAut R κ s (pullU R h x) = pullU R h (permAut R ι s' x) := by
  rw [permAut_pullU, permAut_apply, pullU_pullU]
  refine congrArg (fun g => pullU R g x) (funext fun c => ?_)
  rw [hs c]
  cases h c <;> rfl

/-- The braid relation for the elements built from a braiding pair on any strands that are
placed over four strands, for two permutations that lie over the transpositions of the second
and third and of the third and fourth of the four strands. -/
theorem IsBraidingPair.braid_of_place {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
    {r : (CompletedChordAlgebra R (Fin 2))ˣ} (h : IsBraidingPair R Φ r) (p : κ → Option (Fin 4))
    (s t : Equiv.Perm κ) (hs : ∀ c, p (s.symm c) = (p c).map (Equiv.swap 1 2).symm)
    (ht : ∀ c, p (t.symm c) = (p c).map (Equiv.swap 2 3).symm) (hst : t * s * t = s * t * s)
    (a b x y : (CompletedChordAlgebra R κ)ˣ ⋊[permAut R κ] Equiv.Perm κ)
    (ha : a = inl (pullU R p (pullU R ![some 0, some 1, some 2, none] Φ)))
    (hb : b = inl (pullU R p (pullU R ![some 0, some 0, some 1, some 2] Φ)))
    (hx : x = inl (pullU R p (pullU R ![none, some 0, some 1, none] r)) * inr s)
    (hy : y = inl (pullU R p (pullU R ![none, none, some 0, some 1] r)) * inr t) :
    (a⁻¹ * x * a) * (b⁻¹ * y * b) * (a⁻¹ * x * a) =
      (b⁻¹ * y * b) * (a⁻¹ * x * a) * (b⁻¹ * y * b) := by
  have cs := permAut_pullU_of_comp (R := R) p s (Equiv.swap 1 2) hs
  have ct := permAut_pullU_of_comp (R := R) p t (Equiv.swap 2 3) ht
  refine braid_of_pentagon_hexagon
    (w₁ := inl (pullU R p (pullU R ![some 0, some 1, some 1, some 2] Φ)))
    (w₂ := inl (pullU R p (pullU R ![some 0, some 1, some 2, some 2] Φ)))
    (u := inl (pullU R p (pullU R ![none, some 0, some 1, some 2] Φ)))
    (c := inr (t * s) * inl (pullU R p (pullU R ![none, some 0, some 1, some 1] r))) ?_ ?_ ?_ ?_ ?_
  · -- pentagon
    rw [ha, hb, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, h.pentagon]
  · -- sliding 1
    rw [hx]
    refine commute_inl_mul_inr ?_ ?_
    · exact (commute_pullU_double_one Φ r).map (pullU R p)
    · rw [cs, permAut_pullU_eq R (Equiv.swap 1 2) _ ![some 0, some 1, some 1, some 2] (by decide)]
  · -- sliding 2
    rw [hy]
    refine commute_inl_mul_inr ?_ ?_
    · exact (commute_pullU_double_two Φ r).map (pullU R p)
    · rw [ct, permAut_pullU_eq R (Equiv.swap 2 3) _ ![some 0, some 1, some 2, some 2] (by decide)]
  · -- hexagon
    rw [hx, hy]
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
        map_one, one_mul, mul_one, map_mul, MulAut.one_apply, inv_one]
      rw [MulAut.mul_apply, MulAut.mul_apply, cs, cs, ct, ct, ct, ct]
      have key := congrArg (pullU R p) h.hexagon_four
      rwa [map_mul, map_mul, map_mul, map_mul, map_inv] at key
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, SemidirectProduct.inv_right, inv_one, one_mul, mul_one]
  · -- naturality
    rw [hx, hy]
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, map_one, one_mul, mul_one, map_mul]
      rw [MulAut.mul_apply, MulAut.mul_apply, cs, cs, ct, ct, cs]
      have key := congrArg (pullU R p) (naturality_four r)
      rwa [map_mul, map_mul] at key
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, one_mul, mul_one]
      exact hst

end Place

end Core

namespace BraidRep

open Braid BraidGroup

/-- The strands `0, …, i - 1` lie over the strand `0`, and the strands `i`, `i + 1`, `i + 2` over
the strands `1`, `2`, `3`. -/
def place (n i : ℕ) : Fin n → Option (Fin 4) := fun c =>
  if c.val < i then some 0 else if c.val = i then some 1 else if c.val = i + 1 then some 2
  else if c.val = i + 2 then some 3 else none

/-- The strands `0, …, i - 1` lie over the strand `0`, and the strands `i`, `i + 1` over the
strands `1`, `2`. -/
def cab (n i : ℕ) : Fin n → Option (Fin 3) := fun c =>
  if c.val < i then some 0 else if c.val = i then some 1 else if c.val = i + 1 then some 2
  else none

/-- The strands `i`, `i + 1` lie over the strands `0`, `1`. -/
def pair (n i : ℕ) : Fin n → Option (Fin 2) := fun c =>
  if c.val = i then some 0 else if c.val = i + 1 then some 1 else none

/-- The inverse of the transposition of the strands `i` and `i + 1`, on the numbers of the
strands. -/
theorem adjSwap_symm_apply (n : ℕ) (i : Fin (n - 1)) (c : Fin n) :
    ((adjSwap n i).symm c).val =
      if c.val = i.val then i.val + 1 else if c.val = i.val + 1 then i.val else c.val := by
  unfold adjSwap
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [Fin.ext_iff]

/-- Under `place n i`, the transposition of the strands `i` and `i + 1` lies over the
transposition of the strands `1` and `2`. -/
theorem place_adjSwap (n : ℕ) (i : Fin (n - 1)) (c : Fin n) :
    place n i.val ((adjSwap n i).symm c) = (place n i.val c).map (Equiv.swap 1 2).symm := by
  unfold place
  rw [adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

/-- Under `place n i`, the transposition of the strands `i + 1` and `i + 2` lies over the
transposition of the strands `2` and `3`. -/
theorem place_adjSwap_succ (n : ℕ) (i j : Fin (n - 1)) (hij : i.val + 1 = j.val) (c : Fin n) :
    place n i.val ((adjSwap n j).symm c) = (place n i.val c).map (Equiv.swap 2 3).symm := by
  unfold place
  rw [adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

/-- The map of strands `cab n i` is `place n i` followed by forgetting the strand `3`. -/
theorem place_bind_cab (n i : ℕ) (c : Fin n) :
    (place n i c).bind ![some 0, some 1, some 2, none] = cab n i c := by
  unfold place cab
  split_ifs <;> first | omega | rfl

/-- The map of strands `cab n (i + 1)` is `place n i` followed by merging the strands `0` and
`1`. -/
theorem place_bind_cab_succ (n i : ℕ) (c : Fin n) :
    (place n i c).bind ![some 0, some 0, some 1, some 2] = cab n (i + 1) c := by
  unfold place cab
  split_ifs <;> first | omega | rfl

/-- The map of strands `pair n i` is `place n i` followed by forgetting the strands `0` and
`3`. -/
theorem place_bind_pair (n i : ℕ) (c : Fin n) :
    (place n i c).bind ![none, some 0, some 1, none] = pair n i c := by
  unfold place pair
  split_ifs <;> first | omega | rfl

/-- The map of strands `pair n (i + 1)` is `place n i` followed by forgetting the strands `0`
and `1`. -/
theorem place_bind_pair_succ (n i : ℕ) (c : Fin n) :
    (place n i c).bind ![none, none, some 0, some 1] = pair n (i + 1) c := by
  unfold place pair
  split_ifs <;> first | omega | rfl


section Far

variable (n : ℕ) (i j : Fin (n - 1))

/-- For `i + 2 ≤ j`, every strand on which `cab n i` is defined lies over the strand `0` of
`cab n j`. -/
theorem cab_eq_some_zero_of_cab_ne_none (hij : i.val + 2 ≤ j.val) (a : Fin n)
    (h : cab n i.val a ≠ none) : cab n j.val a = some 0 := by
  unfold cab at h ⊢
  split_ifs at h ⊢ <;> first | omega | rfl | exact absurd rfl h

/-- For `i + 2 ≤ j`, every strand on which `pair n i` is defined lies over the strand `0` of
`cab n j`. -/
theorem cab_eq_some_zero_of_pair_ne_none (hij : i.val + 2 ≤ j.val) (a : Fin n)
    (h : pair n i.val a ≠ none) : cab n j.val a = some 0 := by
  unfold pair at h
  unfold cab
  split_ifs at h ⊢ <;> first | omega | rfl | exact absurd rfl h

/-- For `i + 2 ≤ j`, no strand lies in the domains of both `cab n i` and `pair n j`. -/
theorem cab_eq_none_or_pair_eq_none (hij : i.val + 2 ≤ j.val) (a : Fin n) :
    cab n i.val a = none ∨ pair n j.val a = none := by
  unfold cab pair
  split_ifs <;> first | omega | exact Or.inl rfl | exact Or.inr rfl

/-- For `i + 2 ≤ j`, no strand lies in the domains of both `pair n i` and `pair n j`. -/
theorem pair_eq_none_or_pair_eq_none (hij : i.val + 2 ≤ j.val) (a : Fin n) :
    pair n i.val a = none ∨ pair n j.val a = none := by
  unfold pair
  split_ifs <;> first | omega | exact Or.inl rfl | exact Or.inr rfl

/-- For `i + 2 ≤ j`, the transposition of the strands `j` and `j + 1` does not change
`cab n i`. -/
theorem cab_adjSwap_of_lt (hij : i.val + 2 ≤ j.val) (c : Fin n) :
    cab n i.val ((adjSwap n j).symm c) = cab n i.val c := by
  unfold cab
  rw [adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

/-- For `i + 2 ≤ j`, the transposition of the strands `i` and `i + 1` does not change
`cab n j`. -/
theorem cab_adjSwap_of_gt (hij : i.val + 2 ≤ j.val) (c : Fin n) :
    cab n j.val ((adjSwap n i).symm c) = cab n j.val c := by
  unfold cab
  rw [adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

/-- For `i + 2 ≤ j`, the transposition of the strands `j` and `j + 1` does not change
`pair n i`. -/
theorem pair_adjSwap_of_lt (hij : i.val + 2 ≤ j.val) (c : Fin n) :
    pair n i.val ((adjSwap n j).symm c) = pair n i.val c := by
  unfold pair
  rw [adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

/-- For `i + 2 ≤ j`, the transposition of the strands `i` and `i + 1` does not change
`pair n j`. -/
theorem pair_adjSwap_of_gt (hij : i.val + 2 ≤ j.val) (c : Fin n) :
    pair n j.val ((adjSwap n i).symm c) = pair n j.val c := by
  unfold pair
  rw [adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

end Far

section Gen

open SemidirectProduct

variable {R : Type*} [CommRing R] (Φ : (CompletedChordAlgebra R (Fin 3))ˣ)
  (r : (CompletedChordAlgebra R (Fin 2))ˣ) (n : ℕ)

/-- The element `Φ_i⁻¹ * (r_i * s_i) * Φ_i` of the semidirect product of the units of the
completed algebra of chord diagrams on `n` strands with the permutations of the strands: `Φ_i` is
`Φ` with its first strand replaced by the strands `0, …, i - 1` and its other strands placed on
`i` and `i + 1`, `r_i` is `r` placed on the strands `i` and `i + 1`, and `s_i` is the
transposition of `i` and `i + 1`. -/
noncomputable def gen (i : Fin (n - 1)) :
    (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n) :=
  (inl (pullU R (cab n i.val) Φ))⁻¹ * (inl (pullU R (pair n i.val) r) * inr (adjSwap n i)) *
    inl (pullU R (cab n i.val) Φ)

variable {Φ r}

/-- Far commutation for the elements `gen`. -/
theorem gen_comm (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    gen Φ r n i * gen Φ r n j = gen Φ r n j * gen Φ r n i := by
  have hXX' : Commute (inl (pullU R (cab n i.val) Φ) :
      (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (inl (pullU R (cab n j.val) Φ)) :=
    ((commute_pullU_pullU_of_fibre R (cab n j.val) (cab n i.val) 0
      (cab_eq_some_zero_of_cab_ne_none n i j hij) Φ Φ).symm).map inl
  have hXY' : Commute (inl (pullU R (cab n i.val) Φ) :
      (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (inl (pullU R (pair n j.val) r) * inr (adjSwap n j)) :=
    commute_inl_mul_inr
      (commute_pullU_pullU_of_disjoint R _ _ (cab_eq_none_or_pair_eq_none n i j hij) Φ r)
      (permAut_pullU_eq R _ _ _ (cab_adjSwap_of_lt n i j hij) Φ)
  have hYX' : Commute (inl (pullU R (pair n i.val) r) * inr (adjSwap n i) :
      (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (inl (pullU R (cab n j.val) Φ)) :=
    (commute_inl_mul_inr
      (commute_pullU_pullU_of_fibre R _ _ 0 (cab_eq_some_zero_of_pair_ne_none n i j hij) Φ r)
      (permAut_pullU_eq R _ _ _ (cab_adjSwap_of_gt n i j hij) Φ)).symm
  have hYY' : Commute (inl (pullU R (pair n i.val) r) * inr (adjSwap n i) :
      (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (inl (pullU R (pair n j.val) r) * inr (adjSwap n j)) := by
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, map_one, one_mul, mul_one]
      rw [permAut_pullU_eq R _ _ _ (pair_adjSwap_of_gt n i j hij) r,
        permAut_pullU_eq R _ _ _ (pair_adjSwap_of_lt n i j hij) r]
      exact commute_pullU_pullU_of_disjoint R _ _ (pair_eq_none_or_pair_eq_none n i j hij) r r
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, one_mul]
      exact adjSwap_comm n i j hij
  have h1 := (hXX'.inv_left.mul_left hYX').mul_left hXX'
  have h2 := (hXY'.inv_left.mul_left hYY').mul_left hXY'
  exact (h1.inv_right.mul_right h2).mul_right h1

/-- The braid relation for the elements `gen` of a braiding pair. -/
theorem gen_braid (h : IsBraidingPair R Φ r) (i j : Fin (n - 1)) (hij : i.val + 1 = j.val) :
    gen Φ r n i * gen Φ r n j * gen Φ r n i = gen Φ r n j * gen Φ r n i * gen Φ r n j := by
  refine h.braid_of_place (place n i.val) (adjSwap n i) (adjSwap n j) (place_adjSwap n i)
    (place_adjSwap_succ n i j hij) (adjSwap_braid n i j hij).symm _ _ _ _ ?_ ?_ ?_ ?_
  · rw [pullU_pullU_eq R _ _ _ (place_bind_cab n i.val)]
  · rw [pullU_pullU_eq R _ _ _ (place_bind_cab_succ n i.val), hij]
  · rw [pullU_pullU_eq R _ _ _ (place_bind_pair n i.val)]
  · rw [pullU_pullU_eq R _ _ _ (place_bind_pair_succ n i.val), hij]

end Gen

end BraidRep


section Hom

open SemidirectProduct Braid

variable {R : Type*} [CommRing R] {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
  {r : (CompletedChordAlgebra R (Fin 2))ˣ}

/-- The homomorphism from the braid group on `n` strands to the semidirect product of the units
of the completed algebra of chord diagrams on `n` strands with the permutations of the strands
that a braiding pair `(Φ, r)` defines: the generator `σ i` goes to `Φ_i⁻¹ * (r_i * s_i) * Φ_i`. -/
noncomputable def braidRepOfPair (h : IsBraidingPair R Φ r) (n : ℕ) :
    BraidGroup n →* (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n) :=
  BraidGroup.lift (BraidRep.gen Φ r n) (BraidRep.gen_comm n) (BraidRep.gen_braid n h)

/-- The image of the generator `σ i` under the representation of a braiding pair. -/
@[simp]
theorem braidRepOfPair_σ (h : IsBraidingPair R Φ r) (n : ℕ) (i : Fin (n - 1)) :
    braidRepOfPair h n (BraidGroup.σ i) = BraidRep.gen Φ r n i :=
  BraidGroup.lift_σ _ _ _ i

/-- The permutation part of the image of a braid is the permutation of the braid. -/
theorem right_braidRepOfPair (h : IsBraidingPair R Φ r) (n : ℕ) (β : BraidGroup n) :
    (braidRepOfPair h n β).right = BraidGroup.toPerm n β := by
  have key : (rightHom.comp (braidRepOfPair h n)) = BraidGroup.toPerm n := by
    apply BraidGroup.hom_ext
    intro i
    rw [MonoidHom.comp_apply, braidRepOfPair_σ]
    show (BraidRep.gen Φ r n i).right = _
    unfold BraidRep.gen BraidGroup.toPerm
    rw [BraidGroup.lift_σ]
    simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, SemidirectProduct.inv_right, inv_one, one_mul, mul_one]
  exact DFunLike.congr_fun key β

end Hom

section Associator

open Braid

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- A cabling map along which each of the strands `i` and `j` has a single copy, `a` and `b`,
sends `R_ij` to `R_ab`. -/
theorem pullU_rMatrix_of_filter {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    (f : κ → Option ι) {i j : ι} (hij : i ≠ j) {a b : κ}
    (ha : Finset.univ.filter (fun c => f c = some i) = {a})
    (hb : Finset.univ.filter (fun c => f c = some j) = {b}) :
    pullU R f (rMatrix R i j) = rMatrix R a b := by
  apply Units.ext
  show pull R f (rMatrix R i j).val = (rMatrix R a b).val
  have h1 : pull R f (halfChord R i j) = halfChord R a b := by
    apply GradedCompletion.ext
    intro d
    rw [component_pull, component_halfChord, component_halfChord]
    split_ifs with hd
    · rw [map_smul, ChordAlgebra.pull_of_chord R _ hij, ha, hb, Finset.sum_singleton,
        Finset.sum_singleton]
    · rw [map_zero]
  rw [pull_rMatrix, h1]
  rfl

/-- The element `R_ij` does not depend on the order of the two strands. -/
theorem rMatrix_comm {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    rMatrix R i j = rMatrix R j i := by
  apply Units.ext
  show GradedCompletion.exp (halfChord R i j) = GradedCompletion.exp (halfChord R j i)
  unfold halfChord
  rw [Diagram.chord_comm hij]

variable {R}

/-- An associator as a unit of the completed algebra of chord diagrams on three strands; its
inverse is its image under the exchange of the first and the last strand. -/
noncomputable def IsAssociator.unit {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) :
    (CompletedChordAlgebra R (Fin 3))ˣ :=
  ⟨Φ, permute R (Equiv.swap 0 2) Φ, h.mul_permute, h.permute_mul⟩

/-- The underlying element of an associator as a unit is the associator. -/
@[simp]
theorem IsAssociator.val_unit {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) :
    h.unit.val = Φ := rfl

/-- An associator and the element `R = exp(u / 2)` form a braiding pair. -/
theorem IsAssociator.isBraidingPair {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) : IsBraidingPair R h.unit (rMatrix R (0 : Fin 2) 1) where
  pentagon := by
    apply Units.ext
    have e1 : addStrand R (0 : Fin 4) Φ = pull R ![none, some 0, some 1, some 2] Φ :=
      congrArg (fun f => pull R f Φ) (by decide)
    have e2 : double R (1 : Fin 3) Φ = pull R ![some 0, some 1, some 1, some 2] Φ :=
      congrArg (fun f => pull R f Φ) (by decide)
    have e3 : addStrand R (3 : Fin 4) Φ = pull R ![some 0, some 1, some 2, none] Φ :=
      congrArg (fun f => pull R f Φ) (by decide)
    have e4 : double R (2 : Fin 3) Φ = pull R ![some 0, some 1, some 2, some 2] Φ :=
      congrArg (fun f => pull R f Φ) (by decide)
    have e5 : double R (0 : Fin 3) Φ = pull R ![some 0, some 0, some 1, some 2] Φ :=
      congrArg (fun f => pull R f Φ) (by decide)
    have := h.pentagon
    rw [e1, e2, e3, e4, e5] at this
    exact this
  hexagon := by
    apply Units.ext
    have e1 : permute R (finRotate 3) Φ = pull R ![some 2, some 0, some 1] Φ :=
      congrArg (fun f => pull R f Φ) (by decide)
    have e2 : double R (1 : Fin 2) (rMatrix R (0 : Fin 2) 1).val =
        pull R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1).val :=
      congrArg (fun f => pull R f (rMatrix R (0 : Fin 2) 1).val) (by decide)
    have e3 : (rMatrix R (0 : Fin 3) 2).val =
        pull R ![some 0, none, some 1] (rMatrix R (0 : Fin 2) 1).val :=
      (congrArg Units.val (pullU_rMatrix_of_filter R ![some 0, none, some 1]
        (i := (0 : Fin 2)) (j := 1) (a := (0 : Fin 3)) (b := 2) (by decide) (by decide)
        (by decide))).symm
    have e4 : permute R (Equiv.swap 0 1) Φ = pull R ![some 1, some 0, some 2] Φ :=
      congrArg (fun f => pull R f Φ) (by decide)
    have e5 : (rMatrix R (0 : Fin 3) 1).val =
        pull R ![some 0, some 1, none] (rMatrix R (0 : Fin 2) 1).val :=
      (congrArg Units.val (pullU_rMatrix_of_filter R ![some 0, some 1, none]
        (i := (0 : Fin 2)) (j := 1) (a := (0 : Fin 3)) (b := 1) (by decide) (by decide)
        (by decide))).symm
    have := h.hexagon
    rw [e1, e2, e3, e4, e5] at this
    exact this
  symm := by
    rw [pullU_rMatrix_of_filter R ![some 1, some 0] (i := (0 : Fin 2)) (j := 1)
      (a := (1 : Fin 2)) (b := 0) (by decide) (by decide) (by decide)]
    exact rMatrix_comm R (by decide)

/-- The braid group representation of an associator `Φ`: the homomorphism from the braid group
on `n` strands to the semidirect product of the units of the completed algebra of chord diagrams
on `n` strands with the permutations of the strands that sends the generator `σ i` to
`Φ_i⁻¹ * (R_i * s_i) * Φ_i`.  Here `Φ_i` is `Φ` with its first strand replaced by the strands
`0, …, i - 1` and its other strands placed on `i` and `i + 1`, `R_i = exp(u_{i,i+1} / 2)` and
`s_i` is the transposition of `i` and `i + 1`. -/
noncomputable def braidRep {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) (n : ℕ) :
    BraidGroup n →* (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n) :=
  braidRepOfPair h.isBraidingPair n

end Associator

end StrandChord
