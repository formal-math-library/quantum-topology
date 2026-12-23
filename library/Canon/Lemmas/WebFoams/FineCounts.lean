/-
Chain maps and homotopies from the numbers of solutions on one bundle.
-/
import Canon.Lemmas.WebFoams.Entries
import Canon.Lemmas.WebFoams.Orbits

/-!
# Counts on one bundle

The instantons on the bundles of one class are counted on one bundle.  There the critical
connections at the two ends have finer classes, which are permuted by the automorphisms of the
bundle.  If the fine numbers of solutions satisfy the boundary formula, so do the numbers of
instantons.

## Main definition

* `WebFoams.IsFine G p q m m' D D'`: fine classes at the two ends.

## Main results

* `WebFoams.IsFine.countMap_comp_comm`: chain maps.
* `WebFoams.IsFine.exists_homotopy`: homotopies.
-/

namespace WebFoams

variable {G S T X Y : Type*} [Group G] [MulAction G S] [MulAction G T] {p : S → X} {q : T → Y}
  {m : S → S → ZMod 2} {m' : T → T → ZMod 2} {D : X → X → Type*} {D' : Y → Y → Type*}

variable (G p q m m' D D') in
open Classical in
/-- The group `G` acts on fine classes `S` and `T` over the generators `X` and `Y` of two complexes,
whose differentials count the elements of `D` and `D'`.  The fine numbers of these are `m` and
`m'`. -/
structure IsFine : Prop where
  apply_smul_left (g : G) (s : S) : p (g • s) = p s
  apply_smul_right (g : G) (t : T) : q (g • t) = q t
  eq_one (g : G) (s : S) (t : T) : g • s = s → g • t = t → g = 1
  smul_left (g : G) (s s' : S) : m (g • s) (g • s') = m s s'
  smul_right (g : G) (t t' : T) : m' (g • t) (g • t') = m' t t'
  card_left (x : X) (s : S) :
    (Nat.card (D x (p s)) : ZMod 2) = ∑ᶠ s', if p s' = x then m s' s else 0
  card_right (t : T) (y : Y) :
    (Nat.card (D' (q t) y) : ZMod 2) = ∑ᶠ t', if q t' = y then m' t t' else 0

namespace IsFine

variable [Finite S] [Finite T] [Finite Y] (hG : IsFine G p q m m' D D') {h h' k : S → T → ZMod 2}
  {M N : X → Y → Type*}
include hG

private theorem comp_right (hh : ∀ (g : G) s t, h (g • s) (g • t) = h s t)
    (hM : ∀ x y, (Nat.card (M x y) : ZMod 2) = orbitMatrix G p q h x y) (x : X) (y : Y) :
    (countMap D' ∘ₗ countMap M) (Finsupp.single x 1) y =
      orbitMatrix G p q (fun s t => ∑ᶠ t', h s t' * m' t' t) x y := by
  rw [countMap_comp_apply]
  simp only [hM]
  exact orbitMatrix_mul_right hG.apply_smul_left hG.apply_smul_right hh hG.eq_one hG.smul_right
    (d := fun x y => (Nat.card (D' x y) : ZMod 2)) hG.card_right x y

variable [Finite X]

private theorem comp_left (hh : ∀ (g : G) s t, h (g • s) (g • t) = h s t)
    (hM : ∀ x y, (Nat.card (M x y) : ZMod 2) = orbitMatrix G p q h x y) (x : X) (y : Y) :
    (countMap M ∘ₗ countMap D) (Finsupp.single x 1) y =
      orbitMatrix G p q (fun s t => ∑ᶠ s', m s s' * h s' t) x y := by
  rw [countMap_comp_apply]
  simp only [hM]
  exact orbitMatrix_mul_left hG.apply_smul_left hG.apply_smul_right hh hG.eq_one hG.smul_left
    (d := fun x y => (Nat.card (D x y) : ZMod 2)) hG.card_left x y

/-- **A count is a chain map** if the fine numbers are a cycle. -/
theorem countMap_comp_comm (hh : ∀ (g : G) s t, h (g • s) (g • t) = h s t)
    (hM : ∀ x y, (Nat.card (M x y) : ZMod 2) = orbitMatrix G p q h x y)
    (hc : ∀ s t, ∑ᶠ s', m s s' * h s' t + ∑ᶠ t', h s t' * m' t' t = 0) :
    countMap M ∘ₗ countMap D = countMap D' ∘ₗ countMap M :=
  linearMap_ext_entries fun x y => by
    rw [hG.comp_left hh hM, hG.comp_right hh hM]
    exact congrArg (orbitMatrix G p q · x y)
      (funext fun s => funext fun t => CharTwo.add_eq_zero.1 (hc s t))

/-- **Two counts are homotopic** if the sum of the fine numbers is a boundary. -/
theorem exists_homotopy (hk : ∀ (g : G) s t, k (g • s) (g • t) = k s t)
    (hM : ∀ x y, (Nat.card (M x y) : ZMod 2) = orbitMatrix G p q h x y)
    (hN : ∀ x y, (Nat.card (N x y) : ZMod 2) = orbitMatrix G p q h' x y)
    (hc : ∀ s t, h s t + h' s t = ∑ᶠ s', m s s' * k s' t + ∑ᶠ t', k s t' * m' t' t) :
    ∃ H : (X →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2,
      countMap M + countMap N = countMap D' ∘ₗ H + H ∘ₗ countMap D := by
  have h1 (x : X) (y : Y) : (Nat.card (Fin (orbitMatrix G p q k x y).val) : ZMod 2) =
      orbitMatrix G p q k x y := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.natCast_zmod_val]
  refine ⟨countMap fun x y => Fin (orbitMatrix G p q k x y).val,
    linearMap_ext_entries fun x y => ?_⟩
  rw [LinearMap.add_apply, Finsupp.add_apply, countMap_single_apply, countMap_single_apply,
    LinearMap.add_apply, Finsupp.add_apply, hG.comp_left hk h1, hG.comp_right hk h1, hM, hN,
    ← orbitMatrix_add, add_comm, ← orbitMatrix_add]
  simp only [hc]

end IsFine

end WebFoams
