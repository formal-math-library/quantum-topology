/-
Sliding one handle of a surface over another: new standard generators.
-/
import Canon.Lemmas.SU2Rep.StandardGenerators

/-!
# Handle slides

Let `a`, `b` be standard generators of a surface group and `i < j` two handles.  The loop `w` that
runs round one foot of the handle `i` and one of the handle `j` crosses only `a i`, `b i` and `a j`;
the Dehn twist along it gives new standard generators.  So does the twist `b i ↦ b i * a i` along
`a i`.  Both are written as formulas in any group.

## Main definitions

* `ComparisonTheorems.Walker.between a b i j`: the product of the commutators between `i` and `j`.
* `ComparisonTheorems.Walker.joinWord a b i j`: the loop `w`.
* `ComparisonTheorems.Walker.slideA`, `ComparisonTheorems.Walker.slideB`: the generators after the twist.

## Main results

* `ComparisonTheorems.Walker.isStandardGenerators_slide`, `ComparisonTheorems.Walker.isStandardGenerators_turn`
-/

open Function SU2Rep

namespace ComparisonTheorems.Walker

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] {g : ℕ} {a b a' b' : Fin g → Γ} {i j : Fin g}

/-- The product of the commutators of the handles strictly between `i` and `j`, for `i < j`. -/
def between (a b : Fin g → Γ) (i j : Fin g) : Γ :=
  (commutatorProd a b (i + 1))⁻¹ * commutatorProd a b j

/-- The loop round a foot of the handle `i` and a foot of the handle `j`. -/
def joinWord (a b : Fin g → Γ) (i j : Fin g) : Γ :=
  (b i)⁻¹ * (between a b i j * (a j * b j * (a j)⁻¹) * (between a b i j)⁻¹)

/-- The first generators of the handles after the handles `i` and `j` have been conjugated by `u`
on the side of the loop `joinWord a b i j`. -/
def slideA (a b : Fin g → Γ) (i j : Fin g) (u : Γ) : Fin g → Γ :=
  update (update a i (a i * u)) j ((between a b i j)⁻¹ * u⁻¹ * between a b i j * a j)

/-- The second generators of the handles after this change. -/
def slideB (b : Fin g → Γ) (i : Fin g) (u : Γ) : Fin g → Γ :=
  update b i (u⁻¹ * b i * u)

/-- Partial products of commutators depend on the handles before only. -/
theorem commutatorProd_congr {m : ℕ} (hm : m ≤ g) (ha : ∀ k : Fin g, (k : ℕ) < m → a' k = a k)
    (hb : ∀ k : Fin g, (k : ℕ) < m → b' k = b k) :
    commutatorProd a' b' m = commutatorProd a b m := by
  induction m with
  | zero => simp [commutatorProd]
  | succ m ih =>
    have h := fun (a b : Fin g → Γ) => commutatorProd_succ a b ⟨m, hm⟩
    simp only at h
    rw [h, h, ih (by omega) (fun _ hk => ha _ (by omega)) (fun _ hk => hb _ (by omega)),
      ha _ (Nat.lt_succ_self m), hb _ (Nat.lt_succ_self m)]

/-- The quotient of two partial products depends on the handles between them only. -/
theorem commutatorProd_div_congr {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ g)
    (ha : ∀ k : Fin g, m ≤ k → (k : ℕ) < n → a' k = a k)
    (hb : ∀ k : Fin g, m ≤ k → (k : ℕ) < n → b' k = b k) :
    (commutatorProd a' b' m)⁻¹ * commutatorProd a' b' n =
      (commutatorProd a b m)⁻¹ * commutatorProd a b n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h := fun (a b : Fin g → Γ) => commutatorProd_succ a b ⟨n, hn⟩
    simp only at h
    rw [h, h, ← mul_assoc, ← mul_assoc (commutatorProd a b m)⁻¹,
      ih (by omega) (fun k hk hk' => ha k hk (by omega)) (fun k hk hk' => hb k hk (by omega)),
      ha _ hmn (Nat.lt_succ_self n), hb _ hmn (Nat.lt_succ_self n)]

/-- The product of all commutators, with the two handles `i < j` in evidence. -/
theorem commutatorProd_eq_between (a b : Fin g → Γ) (i j : Fin g) :
    commutatorProd a b g = commutatorProd a b i *
      (a i * b i * (a i)⁻¹ * (b i)⁻¹ * between a b i j * (a j * b j * (a j)⁻¹ * (b j)⁻¹)) *
      ((commutatorProd a b (j + 1))⁻¹ * commutatorProd a b g) := by
  rw [commutatorProd_succ a b j, between, commutatorProd_succ a b i]
  group

section Slide

variable (hij : i < j) (u : Γ)
include hij

/-- The first generator of the handle `i` after the slide. -/
theorem slideA_fst : slideA a b i j u i = a i * u := by
  rw [slideA, update_of_ne hij.ne, update_self]

omit hij in
/-- The first generator of the handle `j` after the slide. -/
theorem slideA_snd : slideA a b i j u j = (between a b i j)⁻¹ * u⁻¹ * between a b i j * a j := by
  rw [slideA, update_self]

omit hij in
/-- The slide keeps the first generators of the other handles. -/
theorem slideA_of_ne {k : Fin g} (hi : k ≠ i) (hj : k ≠ j) : slideA a b i j u k = a k := by
  rw [slideA, update_of_ne hj, update_of_ne hi]

omit hij in
/-- The second generator of the handle `i` after the slide. -/
theorem slideB_fst : slideB b i u i = u⁻¹ * b i * u := by
  rw [slideB, update_self]

omit hij in
/-- The slide keeps the second generators of the other handles. -/
theorem slideB_of_ne {k : Fin g} (hi : k ≠ i) : slideB b i u k = b k := by
  rw [slideB, update_of_ne hi]

/-- The handles between `i` and `j` stay. -/
theorem between_slide : between (slideA a b i j u) (slideB b i u) i j = between a b i j :=
  commutatorProd_div_congr hij j.2.le
    (fun _ hk hk' => slideA_of_ne u (Fin.ne_of_gt hk) (Fin.ne_of_lt hk'))
    fun _ hk _ => slideB_of_ne u (Fin.ne_of_gt hk)

/-- The loop is conjugated. -/
theorem joinWord_slide :
    joinWord (slideA a b i j u) (slideB b i u) i j = u⁻¹ * joinWord a b i j * u := by
  rw [joinWord, between_slide hij, slideA_snd, slideB_fst, slideB_of_ne u hij.ne', joinWord]
  group

/-- Conjugating back gives the old generators. -/
theorem slideA_slide : slideA (slideA a b i j u) (slideB b i u) i j u⁻¹ = a := by
  funext k
  by_cases hi : k = i
  · rw [hi, slideA_fst hij, slideA_fst hij, mul_inv_cancel_right]
  by_cases hj : k = j
  · rw [hj, slideA_snd, slideA_snd, between_slide hij]
    group
  rw [slideA_of_ne _ hi hj, slideA_of_ne _ hi hj]

omit hij in
/-- Conjugating back gives the old generators. -/
theorem slideB_slide : slideB (slideB b i u) i u⁻¹ = b := by
  funext k
  by_cases hi : k = i
  · rw [hi, slideB_fst, slideB_fst]
    group
  rw [slideB_of_ne _ hi, slideB_of_ne _ hi]

/-- The product of the commutators does not change when `u` commutes with the loop. -/
theorem commutatorProd_slide (hu : Commute u (joinWord a b i j)) :
    commutatorProd (slideA a b i j u) (slideB b i u) g = commutatorProd a b g := by
  have h1 : commutatorProd (slideA a b i j u) (slideB b i u) i = commutatorProd a b i :=
    commutatorProd_congr i.2.le
      (fun k hk => slideA_of_ne u (Fin.ne_of_lt hk) (Fin.ne_of_lt (hk.trans hij)))
      fun k hk => slideB_of_ne u (Fin.ne_of_lt hk)
  have h2 : (commutatorProd (slideA a b i j u) (slideB b i u) (j + 1))⁻¹ *
      commutatorProd (slideA a b i j u) (slideB b i u) g =
      (commutatorProd a b (j + 1))⁻¹ * commutatorProd a b g :=
    commutatorProd_div_congr j.2 le_rfl
      (fun k hk _ => slideA_of_ne u (Fin.ne_of_gt (hij.trans hk)) (Fin.ne_of_gt hk))
      fun k hk _ => slideB_of_ne u (Fin.ne_of_gt (hij.trans hk))
  conv_rhs => rw [commutatorProd_eq_between a b i j]
  rw [commutatorProd_eq_between _ _ i j, h1, h2, between_slide hij, slideA_fst hij, slideB_fst,
    slideA_snd, slideB_of_ne u hij.ne']
  congr 2
  set P := between a b i j
  have hD : P * (a j * b j * (a j)⁻¹) = b i * joinWord a b i j * P := by
    rw [joinWord, mul_inv_cancel_left, inv_mul_cancel_right]
  generalize joinWord a b i j = w at hu hD
  calc _ = a i * b i * (a i)⁻¹ * u⁻¹ * (b i)⁻¹ * (P * (a j * b j * (a j)⁻¹)) * P⁻¹ * u * P *
        (b j)⁻¹ := by group
    _ = a i * b i * (a i)⁻¹ * (u⁻¹ * (w * u)) * P * (b j)⁻¹ := by rw [hD]; group
    _ = a i * b i * (a i)⁻¹ * (b i)⁻¹ * (b i * w * P) * (b j)⁻¹ := by
      rw [← hu.eq, inv_mul_cancel_left]; group
    _ = _ := by rw [← hD]; group

end Slide

/-! ### Standard generators -/

section Standard

/-- The product of the commutators between two handles commutes with homomorphisms. -/
theorem map_between (φ : Γ →* Γ') (a b : Fin g → Γ) (i j : Fin g) :
    φ (between a b i j) = between (fun k => φ (a k)) (fun k => φ (b k)) i j := by
  simp only [between, map_mul, map_inv, map_commutatorProd]

/-- The loop `joinWord` commutes with homomorphisms. -/
theorem map_joinWord (φ : Γ →* Γ') (a b : Fin g → Γ) (i j : Fin g) :
    φ (joinWord a b i j) = joinWord (fun k => φ (a k)) (fun k => φ (b k)) i j := by
  simp only [joinWord, map_mul, map_inv, map_between]

/-- The new first generators commute with homomorphisms. -/
theorem map_slideA (φ : Γ →* Γ') (a b : Fin g → Γ) (i j : Fin g) (u : Γ) (k : Fin g) :
    φ (slideA a b i j u k) = slideA (fun k => φ (a k)) (fun k => φ (b k)) i j (φ u) k := by
  simp only [slideA, update_apply]
  split_ifs <;> simp only [map_mul, map_inv, map_between]

/-- The new second generators commute with homomorphisms. -/
theorem map_slideB (φ : Γ →* Γ') (b : Fin g → Γ) (i : Fin g) (u : Γ) (k : Fin g) :
    φ (slideB b i u k) = slideB (fun k => φ (b k)) i (φ u) k := by
  simp only [slideB, update_apply]
  split_ifs <;> simp only [map_mul, map_inv]

/-- An automorphism of the free group that fixes the product of the commutators carries standard
generators to standard generators. -/
theorem isStandardGenerators_of_inverse (hab : IsStandardGenerators a b)
    (s t : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g))
    (hst : s.comp t = MonoidHom.id _) (hts : t.comp s = MonoidHom.id _)
    (hs : commutatorProd (fun k => s (FreeGroup.of (Sum.inl k)))
        (fun k => s (FreeGroup.of (Sum.inr k))) g =
      commutatorProd (fun k => FreeGroup.of (Sum.inl k : Fin g ⊕ Fin g))
        (fun k => FreeGroup.of (Sum.inr k)) g)
    (ha : ∀ k, FreeGroup.lift (Sum.elim a b) (s (FreeGroup.of (Sum.inl k))) = a' k)
    (hb : ∀ k, FreeGroup.lift (Sum.elim a b) (s (FreeGroup.of (Sum.inr k))) = b' k) :
    IsStandardGenerators a' b' := by
  set e := s.toMulEquiv t hts hst
  have h : FreeGroup.lift (Sum.elim a' b') = (FreeGroup.lift (Sum.elim a b)).comp e.toMonoidHom :=
    FreeGroup.ext_hom _ _ (by rintro (k | k) <;> simp [e, ha, hb])
  refine ⟨?_, ?_⟩
  · rw [h]
    exact hab.1.comp e.surjective
  · have he : e.symm (commutatorProd (fun k => FreeGroup.of (Sum.inl k : Fin g ⊕ Fin g))
        (fun k => FreeGroup.of (Sum.inr k)) g) = commutatorProd
        (fun k => FreeGroup.of (Sum.inl k : Fin g ⊕ Fin g))
        (fun k => FreeGroup.of (Sum.inr k)) g := by
      rw [MulEquiv.symm_apply_eq]
      exact hs.symm.trans (map_commutatorProd s _ _ g).symm
    rw [h, ← MonoidHom.comap_ker, hab.2, MulEquiv.toMonoidHom_eq_coe,
      Subgroup.comap_equiv_eq_map_symm]
    refine (Subgroup.map_normalClosure _ e.symm.toMonoidHom e.symm.surjective).trans ?_
    rw [Set.image_singleton]
    exact congrArg (fun r => Subgroup.normalClosure {r}) he

/-- **Handle slides.**  Twisting along the loop that joins two handles gives standard generators. -/
theorem isStandardGenerators_slide (hab : IsStandardGenerators a b) (hij : i < j) :
    IsStandardGenerators (slideA a b i j (joinWord a b i j)) (slideB b i (joinWord a b i j)) := by
  let x : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun k => FreeGroup.of (Sum.inl k)
  let y : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun k => FreeGroup.of (Sum.inr k)
  set w := joinWord x y i j
  let tw : FreeGroup (Fin g ⊕ Fin g) → FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) :=
    fun u => FreeGroup.lift (Sum.elim (slideA x y i j u) (slideB y i u))
  have hx : ∀ u k, tw u (x k) = slideA x y i j u k := fun u k => FreeGroup.lift_apply_of ..
  have hy : ∀ u k, tw u (y k) = slideB y i u k := fun u k => FreeGroup.lift_apply_of ..
  have hx' : ∀ k, FreeGroup.lift (Sum.elim a b) (x k) = a k := fun k => FreeGroup.lift_apply_of ..
  have hy' : ∀ k, FreeGroup.lift (Sum.elim a b) (y k) = b k := fun k => FreeGroup.lift_apply_of ..
  have hw : ∀ u, Commute u w → tw u w = w := fun u hu => by
    rw [map_joinWord]
    simp only [hx, hy]
    rw [joinWord_slide hij, mul_assoc, ← hu.eq, inv_mul_cancel_left]
  have hinv : ∀ u, Commute u w → tw u u = u → (tw u).comp (tw u⁻¹) = MonoidHom.id _ := fun u _ hu =>
    FreeGroup.ext_hom _ _ (by
      rintro (k | k)
      · refine (congrArg (tw u) (hx u⁻¹ k)).trans ?_
        rw [map_slideA]
        simp only [hx, hy, map_inv, hu]
        rw [slideA_slide hij]
        rfl
      · refine (congrArg (tw u) (hy u⁻¹ k)).trans ?_
        rw [map_slideB]
        simp only [hy, map_inv, hu]
        rw [slideB_slide]
        rfl)
  have hc : Commute w⁻¹ w := (Commute.refl w).inv_left
  refine isStandardGenerators_of_inverse hab (tw w) (tw w⁻¹)
    (hinv w (Commute.refl w) (hw w (Commute.refl w))) ?_ ?_ (fun k => ?_) fun k => ?_
  · have h := hinv w⁻¹ hc (by rw [map_inv, hw w⁻¹ hc])
    rwa [inv_inv] at h
  · have h := commutatorProd_slide (a := x) (b := y) hij w (Commute.refl w)
    rwa [← funext (hx w), ← funext (hy w)] at h
  · refine (congrArg _ (hx w k)).trans ?_
    rw [map_slideA, map_joinWord]
    simp only [hx', hy']
  · refine (congrArg _ (hy w k)).trans ?_
    rw [map_slideB, map_joinWord]
    simp only [hx', hy']

/-- Twisting along `a i` gives standard generators. -/
theorem isStandardGenerators_turn (hab : IsStandardGenerators a b) (i : Fin g) :
    IsStandardGenerators a (update b i (b i * a i)) := by
  let x : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun k => FreeGroup.of (Sum.inl k)
  let y : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun k => FreeGroup.of (Sum.inr k)
  let tw : FreeGroup (Fin g ⊕ Fin g) → FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) :=
    fun u => FreeGroup.lift (Sum.elim x (update y i (y i * u)))
  have hx : ∀ u k, tw u (x k) = x k := fun u k => FreeGroup.lift_apply_of ..
  have hy : ∀ u k, tw u (y k) = update y i (y i * u) k := fun u k => FreeGroup.lift_apply_of ..
  have hinv : ∀ u v, (∀ w, tw w u = u) → v * u = 1 →
      (tw v).comp (tw u) = MonoidHom.id _ := fun u v hu hvu =>
    FreeGroup.ext_hom _ _ (by
      rintro (k | k)
      · exact (congrArg (tw v) (hx u k)).trans (hx v k)
      · refine (congrArg (tw v) (hy u k)).trans ?_
        by_cases hk : k = i
        · rw [hk, update_self, map_mul, hy, update_self, hu, mul_assoc, hvu, mul_one]
          rfl
        · rw [update_of_ne hk, hy, update_of_ne hk]
          rfl)
  refine isStandardGenerators_of_inverse hab (tw (x i)) (tw (x i)⁻¹)
    (hinv _ _ (fun w => by rw [map_inv, hx]) (mul_inv_cancel _))
    (hinv _ _ (fun w => hx w i) (inv_mul_cancel _)) ?_ (fun k => ?_) fun k => ?_
  · unfold commutatorProd
    congr 3
    funext k
    change tw (x i) (x k) * tw (x i) (y k) * (tw (x i) (x k))⁻¹ * (tw (x i) (y k))⁻¹ =
      x k * y k * (x k)⁻¹ * (y k)⁻¹
    rw [hx, hy]
    by_cases hk : k = i
    · rw [hk, update_self]
      group
    · rw [update_of_ne hk]
  · exact (congrArg _ (hx (x i) k)).trans (FreeGroup.lift_apply_of ..)
  · refine (congrArg _ (hy (x i) k)).trans ?_
    by_cases hk : k = i
    · rw [hk, update_self, update_self, map_mul]
      exact congrArg₂ (· * ·) (FreeGroup.lift_apply_of ..) (FreeGroup.lift_apply_of ..)
    · rw [update_of_ne hk, update_of_ne hk]
      exact FreeGroup.lift_apply_of ..

end Standard

end ComparisonTheorems.Walker
