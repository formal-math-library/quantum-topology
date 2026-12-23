/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Changes of base point, paths and generators of a surface

Paths may wind around the circles they lead to, a handle may be twisted along itself, and the
circles of each kind may be taken in any order; in particular every outgoing circle may carry the
base point of the surface.

## Main definitions

* `QuantisationTheory.SurfacePresentation.PathChange.winding`: paths wound around their circles.
* `QuantisationTheory.SurfacePresentation.PathChange.handleTwist`: a Dehn twist on a handle.

## Main results

* `PathChange.exists_perm`: every reordering of the circles is a change of presentation.
* `PathChange.exists_homeomorph_perm`: hence the flat connections with the restrictions do not
  depend on the order of the circles or on the one that carries the base point.
-/

noncomputable section

namespace QuantisationTheory.SurfacePresentation

open KTheory KTheory.ConjugationTwisting
open FreeGroup (of lift lift_apply_of)

variable {H : Type*} [Group H] {g p m : ℕ}

/-- The image of the loop around the first outgoing circle is fixed by those of the generators. -/
theorem map_outLoop_zero (f : Loops g p m →* H) :
    f (outLoop 0) =
      ((List.ofFn fun i : Fin g => f (of (.inl (.inl i))) * f (of (.inl (.inr i))) *
          (f (of (.inl (.inl i))))⁻¹ * (f (of (.inl (.inr i))))⁻¹).prod *
        (List.ofFn fun j : Fin p => (f (of (.inr (.inl j))))⁻¹).prod)⁻¹ *
      ((List.ofFn fun k : Fin m => f (of (.inr (.inr k)))).prod)⁻¹ := by
  simp [outLoop, map_list_prod, List.map_ofFn, Function.comp_def]

theorem outLoop_succ (k : Fin m) : (outLoop k.succ : Loops g p m) = of (.inr (.inr k)) :=
  rfl

/-- The endomorphism with the given images of the loops around the outgoing circles after the
first. -/
def outEndo (E : Fin (m + 1) → Loops g p m) : Loops g p m →* Loops g p m :=
  lift (Sum.elim (fun h => of (.inl h))
    (Sum.elim (fun j => of (.inr (.inl j))) fun k => E k.succ))

/-- The endomorphism with the given images of the loops around the incoming circles. -/
def inEndo (C : Fin p → Loops g p m) : Loops g p m →* Loops g p m :=
  lift (Sum.elim (fun h => of (.inl h)) (Sum.elim C fun k => of (.inr (.inr k))))

/-- If the product over the circles is unchanged the first loop goes to the given one as well. -/
theorem outEndo_outLoop {E : Fin (m + 1) → Loops g p m}
    (hE : (List.ofFn E).prod = (List.ofFn (outLoop (g := g) (p := p))).prod) (i : Fin (m + 1)) :
    outEndo E (outLoop i) = E i := by
  induction i using Fin.cases with
  | succ k => exact lift_apply_of
  | zero =>
    have h0 := map_outLoop_zero (MonoidHom.id (Loops g p m))
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons] at hE
    rw [map_outLoop_zero]
    simp only [outEndo, lift_apply_of, Sum.elim_inl, Sum.elim_inr]
    simp only [MonoidHom.id_apply] at h0
    simp only [outLoop_succ] at hE
    rw [h0] at hE
    rw [← eq_mul_inv_iff_mul_eq] at hE
    rw [hE]
    group

/-- If the product over the incoming circles is unchanged every outgoing loop is fixed. -/
theorem inEndo_outLoop {C : Fin p → Loops g p m}
    (hC : (List.ofFn fun j => (C j)⁻¹).prod =
      (List.ofFn fun j => (of (.inr (.inl j)) : Loops g p m)⁻¹).prod) (i : Fin (m + 1)) :
    inEndo C (outLoop i) = outLoop i := by
  induction i using Fin.cases with
  | succ k => exact lift_apply_of
  | zero =>
    rw [map_outLoop_zero]
    simp only [inEndo, lift_apply_of, Sum.elim_inl, Sum.elim_inr]
    rw [hC]
    exact (map_outLoop_zero (MonoidHom.id (Loops g p m))).symm

/-- A product changes only through a product of two neighbours. -/
theorem prod_ofFn_eq_of_neighbours :
    ∀ {n : ℕ} (D E : Fin (n + 1) → H) (i : Fin n),
      E i.castSucc * E i.succ = D i.castSucc * D i.succ →
      (∀ k, k ≠ i.castSucc → k ≠ i.succ → E k = D k) → (List.ofFn E).prod = (List.ofFn D).prod
  | 0, _, _, i, _, _ => i.elim0
  | n + 1, D, E, i, hi, ho => by
    induction i using Fin.cases with
    | zero =>
      have h : ∀ k : Fin n, E k.succ.succ = D k.succ.succ := fun k =>
        ho _ (Fin.succ_ne_zero _) fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      simp only [List.ofFn_succ, List.prod_cons, h, ← mul_assoc]
      exact congrArg (· * _) hi
    | succ i =>
      have h0 : E 0 = D 0 := ho 0
        (by rw [Fin.castSucc_succ]; exact (Fin.succ_ne_zero _).symm) (Fin.succ_ne_zero _).symm
      have hr : ∀ k, k ≠ i.castSucc → k ≠ i.succ → E k.succ = D k.succ := fun k h₁ h₂ =>
        ho _ (by rw [Fin.castSucc_succ]; exact fun h => h₁ (Fin.succ_injective _ h))
          fun h => h₂ (Fin.succ_injective _ h)
      rw [List.ofFn_succ, List.prod_cons, h0, List.ofFn_succ (f := D), List.prod_cons]
      refine congrArg (D 0 * ·)
        (prod_ofFn_eq_of_neighbours (fun k => D k.succ) (fun k => E k.succ) i ?_ hr)
      simpa only [Fin.castSucc_succ] using hi

namespace PathChange

/-- No change. -/
def refl (g p m : ℕ) : PathChange g p m where
  loops := MulEquiv.refl _
  outPerm := 1
  inPerm := 1
  outShift _ := 1
  inShift _ := 1
  loops_outLoop i := by simp
  loops_inLoop j := by simp

/-- One change after another. -/
def trans (c d : PathChange g p m) : PathChange g p m where
  loops := d.loops.trans c.loops
  outPerm := c.outPerm * d.outPerm
  inPerm := c.inPerm * d.inPerm
  outShift i := c.loops (d.outShift i) * c.outShift (d.outPerm i)
  inShift j := c.loops (d.inShift j) * c.inShift (d.inPerm j)
  loops_outLoop i := by
    simp [d.loops_outLoop, c.loops_outLoop, Equiv.Perm.mul_apply, mul_assoc]
  loops_inLoop j := by
    simp [d.loops_inLoop, c.loops_inLoop, Equiv.Perm.mul_apply, mul_assoc]

/-- **Other paths.** The path to the `i`th outgoing circle winds `n i` times around it. -/
def winding (n : Fin (m + 1) → ℤ) : PathChange g p m where
  loops := MulEquiv.refl _
  outPerm := 1
  inPerm := 1
  outShift i := outLoop i ^ n i
  inShift _ := 1
  loops_outLoop i := by
    change outLoop i = outLoop i ^ n i * outLoop i * (outLoop i ^ n i)⁻¹
    group
  loops_inLoop j := by simp

/-- The Dehn twist on the `i`th handle: `b ↦ b a ^ e`. -/
def twistEndo (i : Fin g) (e : ℤ) : Loops g p m →* Loops g p m :=
  lift fun s => if s = .inl (.inr i) then of (.inl (.inr i)) * of (.inl (.inl i)) ^ e else of s

theorem twistEndo_comp_neg (i : Fin g) (e : ℤ) :
    (twistEndo i e).comp (twistEndo (p := p) (m := m) i (-e)) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun s => ?_
  by_cases hs : s = .inl (.inr i) <;> simp [twistEndo, hs, mul_assoc]

/-- **Other generators.** A Dehn twist on a handle. -/
def handleTwist (i : Fin g) (e : ℤ) : PathChange g p m where
  loops := MonoidHom.toMulEquiv (twistEndo i e) (twistEndo i (-e))
    (by simpa using twistEndo_comp_neg i (-e)) (twistEndo_comp_neg i e)
  outPerm := 1
  inPerm := 1
  outShift _ := 1
  inShift _ := 1
  loops_outLoop k := by
    simp only [Equiv.Perm.one_apply, one_mul, inv_one, mul_one]
    change twistEndo i e (outLoop k) = outLoop k
    induction k using Fin.cases with
    | succ k => simp [outLoop_succ, twistEndo]
    | zero =>
      rw [map_outLoop_zero]
      refine Eq.trans ?_ (map_outLoop_zero (MonoidHom.id (Loops g p m))).symm
      simp only [twistEndo, lift_apply_of, MonoidHom.id_apply, reduceCtorEq, if_false,
        Sum.inl.injEq, Sum.inr.injEq]
      congr 5
      funext l
      by_cases hl : l = i
      · subst hl
        simp only [if_true]
        group
      · simp [hl]
  loops_inLoop j := by
    simp only [Equiv.Perm.one_apply, one_mul, inv_one, mul_one]
    change twistEndo i e (of (.inr (.inl j))) = _
    simp [twistEndo]

/-- The loops after two neighbouring outgoing circles are exchanged. -/
def swappedOut (i : Fin m) : Fin (m + 1) → Loops g p m :=
  Function.update (Function.update outLoop i.castSucc
    (outLoop i.castSucc * outLoop i.succ * (outLoop i.castSucc)⁻¹)) i.succ (outLoop i.castSucc)

/-- The loops before two neighbouring outgoing circles were exchanged. -/
def swappedOutInv (i : Fin m) : Fin (m + 1) → Loops g p m :=
  Function.update (Function.update outLoop i.succ
    ((outLoop i.succ)⁻¹ * outLoop i.castSucc * outLoop i.succ)) i.castSucc (outLoop i.succ)

theorem prod_swappedOut (i : Fin m) :
    (List.ofFn (swappedOut (g := g) (p := p) i)).prod =
      (List.ofFn (outLoop (g := g) (p := p))).prod :=
  prod_ofFn_eq_of_neighbours _ _ i
    (by simp [swappedOut, (Fin.castSucc_lt_succ (i := i)).ne, mul_assoc])
    fun k h₁ h₂ => by simp [swappedOut, h₁, h₂]

theorem prod_swappedOutInv (i : Fin m) :
    (List.ofFn (swappedOutInv (g := g) (p := p) i)).prod =
      (List.ofFn (outLoop (g := g) (p := p))).prod :=
  prod_ofFn_eq_of_neighbours _ _ i
    (by simp [swappedOutInv, (Fin.castSucc_lt_succ (i := i)).ne', mul_assoc])
    fun k h₁ h₂ => by simp [swappedOutInv, h₁, h₂]

theorem outEndo_comp {E E' : Fin (m + 1) → Loops g p m}
    (h : ∀ i, outEndo E (E' i) = outLoop i) :
    (outEndo E).comp (outEndo E') = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun s => ?_
  rcases s with s | j | k
  · simp [outEndo]
  · simp [outEndo]
  · simpa [outEndo, outLoop_succ] using h k.succ

/-- Two neighbouring outgoing circles exchanged. -/
def outSwap (i : Fin m) : PathChange g p m where
  loops := MonoidHom.toMulEquiv (outEndo (swappedOut i)) (outEndo (swappedOutInv i))
    (outEndo_comp fun k => by
      have he : ∀ l, outEndo (swappedOutInv i) (outLoop l) = swappedOutInv (g := g) (p := p) i l :=
        outEndo_outLoop (prod_swappedOutInv i)
      have hne := (Fin.castSucc_lt_succ (i := i)).ne
      rcases eq_or_ne k i.succ with rfl | h₂
      · simp [swappedOut, he]
        simp [swappedOutInv]
      rcases eq_or_ne k i.castSucc with rfl | h₁
      · simp [swappedOut, hne, he]
        simp [swappedOutInv, hne.symm, mul_assoc]
      simp [swappedOut, h₁, h₂, he]
      simp [swappedOutInv, h₁, h₂])
    (outEndo_comp fun k => by
      have he : ∀ l, outEndo (swappedOut i) (outLoop l) = swappedOut (g := g) (p := p) i l :=
        outEndo_outLoop (prod_swappedOut i)
      have hne := (Fin.castSucc_lt_succ (i := i)).ne
      rcases eq_or_ne k i.succ with rfl | h₂
      · simp [swappedOutInv, hne.symm, he]
        simp [swappedOut, hne, mul_assoc]
      rcases eq_or_ne k i.castSucc with rfl | h₁
      · simp [swappedOutInv, he]
        simp [swappedOut]
      simp [swappedOutInv, h₁, h₂, he]
      simp [swappedOut, h₁, h₂])
  outPerm := Equiv.swap i.castSucc i.succ
  inPerm := 1
  outShift := Function.update 1 i.castSucc (outLoop i.castSucc)
  inShift _ := 1
  loops_outLoop k := by
    change outEndo (swappedOut i) (outLoop k) = _
    rw [outEndo_outLoop (prod_swappedOut i)]
    rcases eq_or_ne k i.succ with rfl | h₂
    · simp [swappedOut, (Fin.castSucc_lt_succ (i := i)).ne']
    rcases eq_or_ne k i.castSucc with rfl | h₁
    · simp [swappedOut, (Fin.castSucc_lt_succ (i := i)).ne]
    simp [swappedOut, h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  loops_inLoop j := by
    change outEndo (swappedOut i) (of (.inr (.inl j))) = _
    simp [outEndo]

theorem inEndo_comp {C C' : Fin p → Loops g p m}
    (h : ∀ j, inEndo C (C' j) = of (.inr (.inl j))) :
    (inEndo C).comp (inEndo C') = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun s => ?_
  rcases s with s | j | k
  · simp [inEndo]
  · simpa [inEndo] using h j
  · simp [inEndo]

/-- The loops after two neighbouring incoming circles are exchanged. -/
def swappedIn (i : Fin p) : Fin (p + 1) → Loops g (p + 1) m :=
  Function.update (Function.update (fun j => of (.inr (.inl j))) i.castSucc
    ((of (.inr (.inl i.castSucc)))⁻¹ * of (.inr (.inl i.succ)) * of (.inr (.inl i.castSucc))))
    i.succ (of (.inr (.inl i.castSucc)))

/-- The loops before two neighbouring incoming circles were exchanged. -/
def swappedInInv (i : Fin p) : Fin (p + 1) → Loops g (p + 1) m :=
  Function.update (Function.update (fun j => of (.inr (.inl j))) i.succ
    (of (.inr (.inl i.succ)) * of (.inr (.inl i.castSucc)) * (of (.inr (.inl i.succ)))⁻¹))
    i.castSucc (of (.inr (.inl i.succ)))

theorem inEndo_apply (C : Fin p → Loops g p m) (j : Fin p) :
    inEndo C (of (.inr (.inl j))) = C j :=
  lift_apply_of

/-- Two neighbouring incoming circles exchanged. -/
def inSwap (i : Fin p) : PathChange g (p + 1) m where
  loops := MonoidHom.toMulEquiv (inEndo (swappedIn i)) (inEndo (swappedInInv i))
    (inEndo_comp fun k => by
      have hne := (Fin.castSucc_lt_succ (i := i)).ne
      rcases eq_or_ne k i.succ with rfl | h₂
      · simp [swappedIn, inEndo_apply]
        simp [swappedInInv]
      rcases eq_or_ne k i.castSucc with rfl | h₁
      · simp [swappedIn, hne, inEndo_apply]
        simp [swappedInInv, hne.symm, mul_assoc]
      simp [swappedIn, h₁, h₂, inEndo_apply]
      simp [swappedInInv, h₁, h₂])
    (inEndo_comp fun k => by
      have hne := (Fin.castSucc_lt_succ (i := i)).ne
      rcases eq_or_ne k i.succ with rfl | h₂
      · simp [swappedInInv, hne.symm, inEndo_apply]
        simp [swappedIn, hne, mul_assoc]
      rcases eq_or_ne k i.castSucc with rfl | h₁
      · simp [swappedInInv, inEndo_apply]
        simp [swappedIn]
      simp [swappedInInv, h₁, h₂, inEndo_apply]
      simp [swappedIn, h₁, h₂])
  outPerm := 1
  inPerm := Equiv.swap i.castSucc i.succ
  outShift _ := 1
  inShift := Function.update 1 i.castSucc (of (.inr (.inl i.castSucc)))⁻¹
  loops_outLoop k := by
    have hne := (Fin.castSucc_lt_succ (i := i)).ne
    change inEndo (swappedIn i) (outLoop k) = _
    rw [inEndo_outLoop (prod_ofFn_eq_of_neighbours
      (fun j => (of (.inr (.inl j)) : Loops g (p + 1) m)⁻¹) (fun j => (swappedIn i j)⁻¹) i
      (by simp [swappedIn, hne, mul_assoc]) fun l h₁ h₂ => by simp [swappedIn, h₁, h₂])]
    simp
  loops_inLoop j := by
    have hne := (Fin.castSucc_lt_succ (i := i)).ne
    change inEndo (swappedIn i) (of (.inr (.inl j))) = _
    rw [inEndo_apply]
    rcases eq_or_ne j i.succ with rfl | h₂
    · simp [swappedIn, hne.symm]
    rcases eq_or_ne j i.castSucc with rfl | h₁
    · simp [swappedIn, hne]
    simp [swappedIn, h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Every order of the circles of each kind is that of some presentation. -/
theorem exists_perm (σ : Equiv.Perm (Fin p)) (π : Equiv.Perm (Fin (m + 1))) :
    ∃ c : PathChange g p m, c.inPerm = σ ∧ c.outPerm = π := by
  have hout : ∀ π : Equiv.Perm (Fin (m + 1)), ∃ c : PathChange g p m,
      c.inPerm = 1 ∧ c.outPerm = π := by
    intro π
    have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hπ using Submonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨outSwap i, rfl, rfl⟩
    | one => exact ⟨refl g p m, rfl, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hy
      exact ⟨c.trans d, by simp [trans, hc, hd], rfl⟩
  have hin : ∀ σ : Equiv.Perm (Fin p), ∃ c : PathChange g p m,
      c.inPerm = σ ∧ c.outPerm = 1 := by
    cases p with
    | zero => exact fun σ => ⟨refl g 0 m, Subsingleton.elim _ _, rfl⟩
    | succ q =>
      intro σ
      have hσ : σ ∈
          Submonoid.closure (Set.range fun i : Fin q => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction hσ using Submonoid.closure_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨inSwap i, rfl, rfl⟩
      | one => exact ⟨refl g (q + 1) m, rfl, rfl⟩
      | mul x y _ _ hx hy =>
        obtain ⟨c, rfl, hc⟩ := hx
        obtain ⟨d, rfl, hd⟩ := hy
        exact ⟨c.trans d, rfl, by simp [trans, hc, hd]⟩
  obtain ⟨c, hc, hc'⟩ := hin σ
  obtain ⟨d, hd, hd'⟩ := hout π
  exact ⟨c.trans d, by simp [trans, hc, hd], by simp [trans, hc', hd']⟩

/-- **The order of the circles and the circle with the base point are harmless.** For every order
some homeomorphism of the flat connections, equivariant for the relabelled gauge group, carries
each restriction to the relabelled one, up to natural gauge transformations at the incoming
circles. -/
theorem exists_homeomorph_perm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (σ : Equiv.Perm (Fin p)) (π : Equiv.Perm (Fin (m + 1))) :
    ∃ (e : SurfaceConnection G g p m ≃ₜ SurfaceConnection G g p m)
      (z : SurfaceConnection G g p m → Fin p → G),
      (∀ (u : Fin (m + 1) → G) x, e (u • x) = (u ∘ π) • e x) ∧
      (∀ (u : Fin (m + 1) → G) x j, z (u • x) j = u (π 0) * z x j * (u 0)⁻¹) ∧
      (∀ x i, (SurfaceConnection.outMap _ _ _ _).1 (e x) i =
        (SurfaceConnection.outMap _ _ _ _).1 x (π i)) ∧
      ∀ x j, ((SurfaceConnection.inMap G g p m).1 (e x)).out j =
        z x j • ((SurfaceConnection.inMap G g p m).1 x).out (σ j) := by
  obtain ⟨c, rfl, rfl⟩ := exists_perm (g := g) σ π
  exact ⟨c.homeomorph, c.inConj, c.homeomorph_smul, c.inConj_smul, c.outMap_homeomorph,
    c.inMap_homeomorph⟩

end PathChange

end QuantisationTheory.SurfacePresentation

end
