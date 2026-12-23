import Canon.Lemmas.Soergel.Rasmussen.Tower

/-!
# Functoriality of the towers of Bott–Samelson functors

The map `Soergel.BimoduleComplex.bsOnMap u f` induced on the towers of a list `u` of braid
generators by a linear map `f` is functorial and additive in `f`, it is injective, surjective or
exact when `f` is, and it commutes with the multiplications by the variables that `f` commutes
with. The multiplications by the strands that no letter of `u` touches, the right
multiplications and the differential of a tower are the maps induced by those of the complex.
-/

noncomputable section

open Soergel

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

section Map

variable {X Y Z : BimoduleComplex k n} (u : List (Fin (n - 1)))

/-- The map induced on the towers by the identity is the identity. -/
theorem bsOnMap_id : bsOnMap u (LinearMap.id : Y.carrier →ₗ[k] Y.carrier) = LinearMap.id := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [bsOnMap_cons, ih]
    exact LinearMap.prodMap_id

/-- The map induced on the towers by a composite is the composite of the induced maps. -/
theorem bsOnMap_comp (g : Y.carrier →ₗ[k] Z.carrier) (f : X.carrier →ₗ[k] Y.carrier) :
    bsOnMap u (g ∘ₗ f) = bsOnMap u g ∘ₗ bsOnMap u f := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [bsOnMap_cons, ih]
    exact LinearMap.prodMap_comp _ _ _ _

/-- The map induced on the towers by a sum is the sum of the induced maps. -/
theorem bsOnMap_add (f g : Y.carrier →ₗ[k] Z.carrier) :
    bsOnMap u (f + g) = bsOnMap u f + bsOnMap u g := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [bsOnMap_cons, ih]
    exact LinearMap.prodMap_add _ _ _ _

/-- The map induced on the towers by a difference is the difference of the induced maps. -/
theorem bsOnMap_sub (f g : Y.carrier →ₗ[k] Z.carrier) :
    bsOnMap u (f - g) = bsOnMap u f - bsOnMap u g := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [bsOnMap_cons, ih]
    refine LinearMap.ext fun x => Bfun.ext ?_ ?_
    · rw [Bfun.fst_map]
      rfl
    · rw [Bfun.snd_map]
      rfl

/-- The map induced on the towers by an injective map is injective. -/
theorem bsOnMap_injective {f : Y.carrier →ₗ[k] Z.carrier} (hf : Function.Injective f) :
    Function.Injective (bsOnMap u f) := by
  induction u with
  | nil => exact hf
  | cons i u ih => exact Function.Injective.prodMap ih ih

/-- The map induced on the towers by a surjective map is surjective. -/
theorem bsOnMap_surjective {f : Y.carrier →ₗ[k] Z.carrier} (hf : Function.Surjective f) :
    Function.Surjective (bsOnMap u f) := by
  induction u with
  | nil => exact hf
  | cons i u ih => exact Function.Surjective.prodMap ih ih

/-- The towers are exact: the maps induced by an exact pair of maps form an exact pair. -/
theorem range_bsOnMap_eq_ker {f : X.carrier →ₗ[k] Y.carrier} {g : Y.carrier →ₗ[k] Z.carrier}
    (h : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range (bsOnMap u f) = LinearMap.ker (bsOnMap u g) := by
  induction u with
  | nil => exact h
  | cons i u ih =>
    change LinearMap.range ((bsOnMap u f).prodMap (bsOnMap u f)) =
      LinearMap.ker ((bsOnMap u g).prodMap (bsOnMap u g))
    rw [LinearMap.range_prodMap, LinearMap.ker_prodMap, ih]

/-- The map induced on the towers by a map that commutes with a right multiplication commutes
with that right multiplication. -/
theorem bsOnMap_xr {f : Y.carrier →ₗ[k] Z.carrier} (p : Fin n)
    (hf : ∀ y, f (Y.xr p y) = Z.xr p (f y)) (y : (bsOn u Y).carrier) :
    bsOnMap u f ((bsOn u Y).xr p y) = (bsOn u Z).xr p (bsOnMap u f y) := by
  induction u with
  | nil => exact hf y
  | cons i u ih =>
    refine Bfun.ext ?_ ?_
    · exact ih (Bfun.fst y)
    · exact ih (Bfun.snd y)

/-- The map induced on the towers by a map that commutes with the left multiplications by a set
`P` of strands commutes with these left multiplications, when `P` contains both strands of a
letter of the list as soon as it contains one. -/
theorem bsOnMap_xl (P : Fin n → Prop) (hP : ∀ i ∈ u, (P (lo n i) ↔ P (hi n i)))
    {f : Y.carrier →ₗ[k] Z.carrier} (hf : ∀ p, P p → ∀ y, f (Y.xl p y) = Z.xl p (f y))
    (p : Fin n) (hp : P p) (y : (bsOn u Y).carrier) :
    bsOnMap u f ((bsOn u Y).xl p y) = (bsOn u Z).xl p (bsOnMap u f y) := by
  induction u generalizing p with
  | nil => exact hf p hp y
  | cons i u ih =>
    have ih' : ∀ q, P q → ∀ z, bsOnMap u f ((bsOn u Y).xl q z) = (bsOn u Z).xl q (bsOnMap u f z) :=
      fun q hq z => ih (fun i' hi' => hP i' (List.mem_cons_of_mem _ hi')) q hq z
    have hlohi : P (lo n i) ↔ P (hi n i) := hP i List.mem_cons_self
    suffices key : ∀ z : (Bfun (lo n i) (hi n i) (bsOn u Y)).carrier,
        Bfun.map (lo n i) (hi n i) (bsOnMap u f) ((Bfun (lo n i) (hi n i) (bsOn u Y)).xl p z) =
          (Bfun (lo n i) (hi n i) (bsOn u Z)).xl p (Bfun.map (lo n i) (hi n i) (bsOnMap u f) z) from
      key y
    intro z
    by_cases hlo : P (lo n i)
    · have hhi : P (hi n i) := hlohi.1 hlo
      refine Bfun.ext ?_ ?_
      · rw [Bfun.fst_map, Bfun.fst_xl, Bfun.fst_xl, Bfun.fst_map, Bfun.snd_map]
        simp only [map_add, map_smul, map_sub, map_neg, ih' p hp, ih' _ hlo, ih' _ hhi]
      · rw [Bfun.snd_map, Bfun.snd_xl, Bfun.snd_xl, Bfun.fst_map, Bfun.snd_map]
        simp only [map_add, map_smul, ih' p hp, ih' _ hhi]
    · have hhi : ¬ P (hi n i) := fun h => hlo (hlohi.2 h)
      have hplo : p ≠ lo n i := fun h => hlo (h ▸ hp)
      have hphi : p ≠ hi n i := fun h => hhi (h ▸ hp)
      refine Bfun.ext ?_ ?_
      · rw [Bfun.fst_map, Bfun.fst_xl, Bfun.fst_xl, Bfun.fst_map, eps_of_ne hplo hphi, zero_smul,
          zero_smul, add_zero, add_zero, ih' p hp]
      · rw [Bfun.snd_map, Bfun.snd_xl, Bfun.snd_xl, Bfun.snd_map, eps_of_ne hplo hphi, zero_smul,
          zero_smul, add_zero, add_zero, ih' p hp]

/-- A strand that no letter of the list touches acts on the tower term by term: its left
multiplication is the map induced by the left multiplication of the complex. -/
theorem bsOn_xl_eq_bsOnMap (Y : BimoduleComplex k n) (p : Fin n)
    (hp : ∀ i ∈ u, lo n i ≠ p ∧ hi n i ≠ p) : (bsOn u Y).xl p = bsOnMap u (Y.xl p) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    have h := hp i List.mem_cons_self
    rw [bsOnMap_cons, ← ih fun i' hi' => hp i' (List.mem_cons_of_mem _ hi')]
    change ((bsOn u Y).xl p).prodMap ((bsOn u Y).xl p) +
      eps k (lo n i) (hi n i) p • bfunOp (lo n i) (hi n i) (bsOn u Y) = _
    rw [eps_of_ne h.1.symm h.2.symm, zero_smul, add_zero]
    rfl

/-- The right multiplications act on the tower term by term: they are the maps induced by the
right multiplications of the complex. -/
theorem bsOn_xr_eq_bsOnMap (Y : BimoduleComplex k n) (p : Fin n) :
    (bsOn u Y).xr p = bsOnMap u (Y.xr p) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [bsOnMap_cons, ← ih]
    rfl

/-- The differential of a tower acts term by term: it is the map induced by the differential of
the complex. -/
theorem bsOn_d_eq_bsOnMap (Y : BimoduleComplex k n) : (bsOn u Y).d = bsOnMap u Y.d := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [bsOnMap_cons, ← ih]
    rfl

end Map

end BimoduleComplex

end Soergel
