import Canon.Lemmas.Braid.WordInduction
import Canon.Lemmas.Soergel.BraidTowers
import Canon.Lemmas.Soergel.ExtendSoergel
import Canon.Lemmas.Soergel.Rasmussen.FreeStrand
import Canon.Lemmas.Soergel.Rasmussen.TowerExtend
import Canon.Lemmas.Soergel.Rasmussen.TowerRetract
import Canon.Lemmas.Soergel.Rasmussen.WideEdge

/-!
# The model of the Rouquier complex of a braid word is concentrated

A complex of bimodules over the polynomials in `n` variables is concentrated for the exponent
`N + 1` when the homology of its Hochschild homology, for the maps induced by the exterior
multiplication by the operators `π_i`, vanishes below the top Hochschild degree `n`
(`Soergel.BimoduleComplex.IsConcentrated`). This file proves that, over the rational numbers,

* every tower of Bott–Samelson functors over the polynomial ring is concentrated
  (`Soergel.isConcentrated_bsOn_regular`), and
* the model of the Rouquier complex of every braid word is concentrated
  (`Soergel.isConcentrated_rouquierModel`).

The first statement is proved by induction on the number of strands. By the induction on words
`Braid.forall_list_of_count_last_le_one` and the retraction out of a homotopy equivalence of the
models of two words of one braid (`Soergel.BimoduleComplex.isConcentrated_bsOn_of_htpyEquiv`), it
is enough to treat the lists in which the last generator occurs at most once. A list without the
last generator is a list of generators on one strand less, and its tower is the tower on one
strand less with a variable added (`Soergel.BimoduleComplex.IsConcentrated.extend`); a list with
the last generator once is a tower over one wide edge on the last two strands
(`Soergel.BimoduleComplex.isConcentrated_bsOn_bfun_extend`). The second statement follows, since
the terms of the model of a word are the towers of the sublists of the word
(`Soergel.BimoduleComplex.isConcentrated_bsOn_modelOn`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The towers of a list of generators over two complexes of bimodules with an isomorphism of
modules between them that commutes with the multiplications by the variables are concentrated
together. -/
theorem isConcentrated_bsOn_iff_of_linearEquiv {Y Z : BimoduleComplex k n} (N : ℕ)
    (u : List (Fin (n - 1))) (e : Y.carrier ≃ₗ[k] Z.carrier)
    (hl : ∀ i x, e (Y.xl i x) = Z.xl i (e x)) (hr : ∀ i x, e (Y.xr i x) = Z.xr i (e x)) :
    (bsOn u Y).IsConcentrated N ↔ (bsOn u Z).IsConcentrated N := by
  have hl' : ∀ i x, e.symm (Z.xl i x) = Y.xl i (e.symm x) := fun i x =>
    e.symm_apply_eq.mpr (by rw [hl, e.apply_symm_apply])
  have hr' : ∀ i x, e.symm (Z.xr i x) = Y.xr i (e.symm x) := fun i x =>
    e.symm_apply_eq.mpr (by rw [hr, e.apply_symm_apply])
  have h1 : ∀ x, bsOnMap u e.symm.toLinearMap (bsOnMap u e.toLinearMap x) = x := fun x => by
    rw [← LinearMap.comp_apply, ← bsOnMap_comp, e.symm_comp, bsOnMap_id, LinearMap.id_apply]
  have h2 : ∀ x, bsOnMap u e.toLinearMap (bsOnMap u e.symm.toLinearMap x) = x := fun x => by
    rw [← LinearMap.comp_apply, ← bsOnMap_comp, e.comp_symm, bsOnMap_id, LinearMap.id_apply]
  have xl : ∀ {A B : BimoduleComplex k n} (f : A.carrier →ₗ[k] B.carrier),
      (∀ i x, f (A.xl i x) = B.xl i (f x)) → ∀ i x,
        bsOnMap u f ((bsOn u A).xl i x) = (bsOn u B).xl i (bsOnMap u f x) := fun f hf i x =>
    bsOnMap_xl u (fun _ => True) (fun _ _ => Iff.rfl) (fun p _ y => hf p y) i trivial x
  have xr : ∀ {A B : BimoduleComplex k n} (f : A.carrier →ₗ[k] B.carrier),
      (∀ i x, f (A.xr i x) = B.xr i (f x)) → ∀ i x,
        bsOnMap u f ((bsOn u A).xr i x) = (bsOn u B).xr i (bsOnMap u f x) := fun f hf i x =>
    bsOnMap_xr u i (hf i) x
  exact ⟨fun h => h.of_retract _ _ h2 (xl _ hl') (xr _ hr') (xl _ hl) (xr _ hr),
    fun h => h.of_retract _ _ h1 (xl _ hl) (xr _ hr) (xl _ hl') (xr _ hr')⟩

/-- A tower of generators of the braid group on `n + 1` strands over a tower of the generators
of the braid group on `n` strands over the polynomials in `n + 1` variables is concentrated
exactly when the same tower over the tower of the old generators over the polynomials in `n`
variables, with a variable added, is. -/
theorem isConcentrated_bsOn_append_map_liftGen (N : ℕ) (w : List (Fin (n + 1 - 1)))
    (u : List (Fin (n - 1))) :
    (bsOn (w ++ u.map liftGen) (regular k (n + 1))).IsConcentrated N ↔
      (bsOn w (bsOn u (regular k n)).extend).IsConcentrated N := by
  rw [← isConcentrated_bsOn_iff_of_linearEquiv N (w ++ u.map liftGen) (extendRegularEquiv k n)
    (extendRegularEquiv_isBimodHom k n).xl (extendRegularEquiv_isBimodHom k n).xr, bsOn_append]
  exact (isConcentrated_bsOn_iff_of_linearEquiv N w (bsOnExtendEquiv u (regular k n))
    (fun i x => bsOnExtendEquiv_xl u _ i x) (fun i x => bsOnExtendEquiv_xr u _ i x)).symm

/-- A list of generators of the braid group on `n + 1` strands without the last generator is
a list of generators of the braid group on `n` strands. -/
theorem exists_eq_map_liftGen (v : List (Fin (n + 1 - 1))) (hv : ∀ t ∈ v, t.1 + 2 ≠ n + 1) :
    ∃ u : List (Fin (n - 1)), v = u.map liftGen := by
  induction v with
  | nil => exact ⟨[], rfl⟩
  | cons t v ih =>
    obtain ⟨u, rfl⟩ := ih fun s hs => hv s (List.mem_cons_of_mem _ hs)
    have ht := hv t List.mem_cons_self
    have ht' := t.2
    exact ⟨⟨t.1, by omega⟩ :: u, rfl⟩

end BimoduleComplex

open BimoduleComplex

/-- Every tower of Bott–Samelson functors over the polynomial ring in `n` variables over the
rational numbers is concentrated. -/
theorem isConcentrated_bsOn_regular (N : ℕ) (n : ℕ) (v : List (Fin (n - 1))) :
    (BimoduleComplex.bsOn v (regular ℚ n)).IsConcentrated N := by
  have hN : IsUnit ((N + 1 : ℕ) : ℚ) := (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)).isUnit
  induction n with
  | zero => exact fun c hc => absurd hc (Nat.not_lt_zero c)
  | succ m ih =>
    revert v
    refine Braid.forall_list_of_count_last_le_one _ (fun v hv => ?_) fun x x' hxx' h' h =>
      isConcentrated_bsOn_of_htpyEquiv N x x' (rouquierModel_htpyEquiv_of_mk_eq ℚ (m + 1) x x' hxx')
        h' h
    by_cases hlast : ∃ t ∈ v, t.1 + 2 = m + 1
    · obtain ⟨t, ht, htl⟩ := hlast
      obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem ht
      have hc := hv t htl
      rw [List.count_append, List.count_cons_self] at hc
      have hne : ∀ s, s ∈ v₁ ∨ s ∈ v₂ → s.1 + 2 ≠ m + 1 := by
        intro s hs hsl
        obtain rfl : s = t := Fin.ext (by omega)
        rcases hs with hs | hs
        · have := List.count_pos_iff.mpr hs
          omega
        · have := List.count_pos_iff.mpr hs
          omega
      obtain ⟨u₁, rfl⟩ := exists_eq_map_liftGen v₁ fun s hs => hne s (Or.inl hs)
      obtain ⟨u₂, rfl⟩ := exists_eq_map_liftGen v₂ fun s hs => hne s (Or.inr hs)
      have ht' := t.2
      have key := isConcentrated_bsOn_bfun_extend N hN (bsOn u₂ (regular ℚ m))
        ((isBalanced_regular ℚ m N).bsOn u₂) ⟨t.1, by omega⟩ u₁ (by
          rw [← bsOn_append]
          exact ih (u₁ ++ u₂))
      have hhi : hi (m + 1) t = Fin.last m := Fin.ext (by
        change t.1 + 1 = m
        omega)
      rw [List.append_cons, isConcentrated_bsOn_append_map_liftGen, bsOn_append, bsOn_cons,
        bsOn_nil, hhi]
      exact key
    · obtain ⟨u, rfl⟩ := exists_eq_map_liftGen v fun s hs hsl => hlast ⟨s, hs, hsl⟩
      exact (isConcentrated_bsOn_append_map_liftGen N [] u).mpr
        (IsConcentrated.extend hN ((isBalanced_regular ℚ m N).bsOn u) (ih u))

/-- The model of the Rouquier complex of a braid word over the rational numbers is
concentrated. -/
theorem isConcentrated_rouquierModel (N : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    (rouquierModel ℚ m w).IsConcentrated N :=
  isConcentrated_bsOn_modelOn N (regular ℚ m) w [] fun v _ => isConcentrated_bsOn_regular N m v

end Soergel
