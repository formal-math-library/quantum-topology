import Canon.Zigzag.Algebra

/-!
# The zigzag algebra by generators and relations

The zigzag algebra of the chain with `m ≥ 2` vertices is the path algebra of the doubled chain
modulo the relations that a path of length two is zero unless it returns to its start, that the
two paths of length two from an interior vertex to itself agree, and, for `m = 2`, that paths of
length three vanish. `ZigzagAlgebra.existsUnique_algHom_iff` states this as the universal property
of that quotient.
-/

universe u v

namespace ZigzagAlgebra

variable {k : Type u} [CommRing k] {m : ℕ}

/-- Two linear maps on the zigzag algebra agree if they agree on the idempotents, the arrows and
the loops. -/
theorem linearMap_ext {V : Type v} [AddCommGroup V] [Module k V]
    {f g : ZigzagAlgebra k m →ₗ[k] V} (he : ∀ i, f (e i) = g (e i))
    (hp : ∀ p, f (path p) = g (path p)) (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  let φ : ((Fin m → k) × (ZigzagArrow m → k) × (Fin m → k)) →ₗ[k] ZigzagAlgebra k m :=
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : f ∘ₗ φ = g ∘ₗ φ := by
    refine LinearMap.prod_ext ?_ (LinearMap.prod_ext ?_ ?_) <;>
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    exacts [he i, hp i, hX i]
  exact LinearMap.ext fun a => LinearMap.congr_fun h (a.idem, a.arrow, a.loop)

section products

private theorem e_mul_e (i j : Fin m) :
    (e i * e j : ZigzagAlgebra k m) = if i = j then e i else 0 := by
  split_ifs with h <;> ext x <;> simp [e, arrowAt, Pi.single_apply] <;> grind

private theorem e_mul_path (i : Fin m) (p : ZigzagArrow m) :
    (e i * path p : ZigzagAlgebra k m) = if i = p.1.1 then path p else 0 := by
  split_ifs with h <;> ext x <;> simp [e, path, arrowAt, Pi.single_apply] <;> grind

private theorem path_mul_e (i : Fin m) (p : ZigzagArrow m) :
    (path p * e i : ZigzagAlgebra k m) = if p.1.2 = i then path p else 0 := by
  split_ifs with h <;> ext x <;> simp [e, path, arrowAt, Pi.single_apply] <;> grind

private theorem e_mul_X (i j : Fin m) :
    (e i * X j : ZigzagAlgebra k m) = if i = j then X j else 0 := by
  split_ifs with h <;> ext x <;> simp [e, X, arrowAt, Pi.single_apply] <;> grind

private theorem X_mul_e (i j : Fin m) :
    (X i * e j : ZigzagAlgebra k m) = if i = j then X i else 0 := by
  split_ifs with h <;> ext x <;> simp [e, X, arrowAt, Pi.single_apply] <;> grind

private theorem X_mul_X (i j : Fin m) : (X i * X j : ZigzagAlgebra k m) = 0 := by
  ext x <;> simp [X, arrowAt]

private theorem X_mul_path (i : Fin m) (p : ZigzagArrow m) :
    (X i * path p : ZigzagAlgebra k m) = 0 := by
  ext x <;> simp [X, path, arrowAt]

private theorem path_mul_X (i : Fin m) (p : ZigzagArrow m) :
    (path p * X i : ZigzagAlgebra k m) = 0 := by
  ext x <;> simp [X, path, arrowAt]

private theorem path_mul_path (p q : ZigzagArrow m) :
    (path p * path q : ZigzagAlgebra k m) =
      if p.1.1 = q.1.2 ∧ p.1.2 = q.1.1 then X p.1.1 else 0 := by
  obtain ⟨⟨a, b⟩, h⟩ := p
  obtain ⟨⟨c, d⟩, h'⟩ := q
  have hl : ∀ i, (∑ j, (path ⟨(a, b), h⟩ : ZigzagAlgebra k m).arrowAt i j *
      (path ⟨(c, d), h'⟩ : ZigzagAlgebra k m).arrowAt j i) =
      if i = a ∧ a = d ∧ b = c then 1 else 0 := fun i => by
    rw [Finset.sum_eq_single b]
    · simp only [path, arrowAt, Pi.single_apply]
      grind
    · intro j _ hj
      simp only [path, arrowAt, Pi.single_apply]
      grind
    · simp
  ext x
  · split_ifs <;> simp [path, X]
  · split_ifs <;> simp [path, X]
  · rw [mul_loop, hl]
    split_ifs <;> simp_all [path, X, Pi.single_apply]

private theorem sum_e : (∑ i, e i : ZigzagAlgebra k m) = 1 := by
  have h : LinearMap.mulLeft k (∑ i, e i : ZigzagAlgebra k m) = LinearMap.id := by
    refine linearMap_ext ?_ ?_ ?_ <;> intro i <;>
      simp [Finset.sum_mul, e_mul_e, e_mul_path, e_mul_X]
  simpa using LinearMap.congr_fun h 1

end products

/-- **The zigzag algebra is a quotient of the path algebra** of the doubled chain on `m ≥ 2`
vertices. An algebra map to `B` is the same as elements `E i` for the vertices and `A p` for the
arrows such that the `E i` are orthogonal idempotents with sum one and `A p` lies between those of
the ends of `p`, which gives a map on the path algebra, and such that a path of length two with
different ends goes to zero, all paths of length two from a vertex to itself go to the same
element, and for `m = 2` paths of length three go to zero. -/
theorem existsUnique_algHom_iff {B : Type v} [Ring B] [Algebra k B] (hm : 2 ≤ m)
    (E : Fin m → B) (A : ZigzagArrow m → B) :
    (∃! f : ZigzagAlgebra k m →ₐ[k] B, (∀ i, f (e i) = E i) ∧ ∀ p, f (path p) = A p) ↔
      (∀ i j, E i * E j = if i = j then E i else 0) ∧ ∑ i, E i = 1 ∧
      (∀ p, E p.1.1 * A p * E p.1.2 = A p) ∧
      (∀ p q, p.1.2 = q.1.1 → p.1.1 ≠ q.1.2 → A p * A q = 0) ∧
      (∀ p p' q q', p'.1 = p.1.swap → q'.1 = q.1.swap → p.1.1 = q.1.1 →
        A p * A p' = A q * A q') ∧
      (m = 2 → ∀ p q r, A p * A q * A r = 0) := by
  constructor
  · rintro ⟨f, ⟨hfe, hfp⟩, -⟩
    refine ⟨fun i j => ?_, ?_, fun p => ?_, fun p q _ h => ?_, fun p p' q q' hp hq h => ?_,
      fun _ p q r => ?_⟩
    · rw [← hfe, ← hfe, ← map_mul, e_mul_e]
      split_ifs <;> simp
    · simp [← hfe, ← map_sum, sum_e]
    · rw [← hfe, ← hfe, ← hfp, ← map_mul, ← map_mul, e_mul_path, if_pos rfl, path_mul_e,
        if_pos rfl]
    · rw [← hfp, ← hfp, ← map_mul, path_mul_path, if_neg fun h' => h h'.1, map_zero]
    · rw [← hfp, ← hfp, ← hfp, ← hfp, ← map_mul, ← map_mul, path_mul_path, path_mul_path,
        if_pos (by simp [hp]), if_pos (by simp [hq]), h]
    · rw [← hfp, ← hfp, ← hfp, ← map_mul, path_mul_path, ← map_mul]
      split_ifs
      · rw [X_mul_path, map_zero]
      · rw [zero_mul, map_zero]
  · rintro ⟨hE, hone, hA, hopen, hloop, hthree⟩
    have hnb : ∀ i : Fin m, ∃ p : ZigzagArrow m, p.1.1 = i := fun i => by
      by_cases hi : (i : ℕ) + 1 < m
      · exact ⟨⟨(i, ⟨i + 1, hi⟩), Or.inl rfl⟩, rfl⟩
      · exact ⟨⟨(i, ⟨i - 1, by omega⟩), Or.inr (by simp; omega)⟩, rfl⟩
    choose nb hnb using hnb
    let op : ZigzagArrow m → ZigzagArrow m := fun p => ⟨p.1.swap, p.2.symm⟩
    let L : Fin m → B := fun i => A (nb i) * A (op (nb i))
    have hEA : ∀ i p, E i * A p = if i = p.1.1 then A p else 0 := fun i p => by
      rw [← hA p, ← mul_assoc, ← mul_assoc, hE]
      split_ifs with h
      · rw [h]
      · rw [zero_mul, zero_mul]
    have hAE : ∀ i p, A p * E i = if p.1.2 = i then A p else 0 := fun i p => by
      rw [← hA p, mul_assoc, hE]
      split_ifs
      · rfl
      · rw [mul_zero]
    have hAA : ∀ p q, A p * A q = if p.1.1 = q.1.2 ∧ p.1.2 = q.1.1 then L p.1.1 else 0 := by
      intro p q
      by_cases h : p.1.2 = q.1.1
      · by_cases h' : p.1.1 = q.1.2
        · rw [if_pos ⟨h', h⟩]
          exact hloop _ _ _ _ (Prod.ext h.symm h'.symm) rfl (hnb _).symm
        · rw [if_neg fun h₁ => h' h₁.1, hopen p q h h']
      · rw [if_neg fun h₁ => h h₁.2, ← hA p, mul_assoc _ _ (A q), hEA _ q, if_neg h, mul_zero]
    have hAAA : ∀ p q r, A p * A q * A r = 0 := by
      intro p q r
      by_cases h2 : m = 2
      · exact hthree h2 p q r
      by_cases hpq : p.1.1 = q.1.2 ∧ p.1.2 = q.1.1
      swap; · rw [hAA, if_neg hpq, zero_mul]
      by_cases hqr : q.1.1 = r.1.2 ∧ q.1.2 = r.1.1
      swap; · rw [mul_assoc, hAA, if_neg hqr, mul_zero]
      obtain ⟨c, ⟨hc, hc'⟩ | ⟨hc, hc'⟩⟩ : ∃ c : ZigzagArrow m,
          (c.1.1 = p.1.1 ∧ c.1.2 ≠ p.1.2) ∨ (c.1.1 = p.1.2 ∧ c.1.2 ≠ p.1.1) := by
        obtain ⟨⟨a, b⟩, h⟩ := p
        have hne : ∀ {x y : Fin m}, (x : ℕ) ≠ y → x ≠ y := fun h => Fin.ne_of_val_ne h
        dsimp only at h ⊢
        have hlt : max (a : ℕ) b + 1 < m ∨ 0 < min (a : ℕ) b := by omega
        rcases h with h | h <;> rcases hlt with hlt | hlt
        · exact ⟨⟨(b, ⟨b + 1, by omega⟩), Or.inl rfl⟩, Or.inr ⟨rfl, hne (by dsimp only; omega)⟩⟩
        · exact ⟨⟨(a, ⟨a - 1, by omega⟩), Or.inr (by dsimp only; omega)⟩,
            Or.inl ⟨rfl, hne (by dsimp only; omega)⟩⟩
        · exact ⟨⟨(a, ⟨a + 1, by omega⟩), Or.inl rfl⟩, Or.inl ⟨rfl, hne (by dsimp only; omega)⟩⟩
        · exact ⟨⟨(b, ⟨b - 1, by omega⟩), Or.inr (by dsimp only; omega)⟩,
            Or.inr ⟨rfl, hne (by dsimp only; omega)⟩⟩
      · rw [hloop p q c (op c) (Prod.ext hpq.2.symm hpq.1.symm) rfl hc.symm, mul_assoc, hAA,
          if_neg, mul_zero]
        exact fun h => hc' (h.1.trans (hqr.1.symm.trans hpq.2.symm))
      · rw [mul_assoc, hloop q r c (op c) (Prod.ext hqr.2.symm hqr.1.symm) rfl
          (hpq.2.symm.trans hc.symm), ← mul_assoc, hAA, if_neg, zero_mul]
        exact fun h => hc' h.1.symm
    have hEL : ∀ i j, E i * L j = if i = j then L j else 0 := fun i j => by
      simp only [L, ← mul_assoc, hEA, hnb]
      split_ifs <;> simp
    have hLE : ∀ i j, L i * E j = if i = j then L i else 0 := fun i j => by
      simp only [L, mul_assoc, hAE, op, Prod.snd_swap, hnb]
      split_ifs <;> simp
    have hLA : ∀ i p, L i * A p = 0 := fun i p => hAAA _ _ _
    have hAL : ∀ i p, A p * L i = 0 := fun i p => by rw [← mul_assoc]; exact hAAA _ _ _
    have hLL : ∀ i j, L i * L j = 0 := fun i j => by
      rw [← mul_assoc, hLA, zero_mul]
    let F : ZigzagAlgebra k m →ₗ[k] B :=
      { toFun := fun a => ∑ i, a.idem i • E i + ∑ p, a.arrow p • A p + ∑ i, a.loop i • L i
        map_add' := fun a b => by
          simp only [add_idem, add_arrow, add_loop, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        map_smul' := fun c a => by
          simp only [smul_idem, smul_arrow, smul_loop, Pi.smul_apply, smul_assoc, smul_add,
            Finset.smul_sum, RingHom.id_apply] }
    have hFe : ∀ i, F (e i) = E i := fun i => by simp [F, e, Pi.single_apply]
    have hFp : ∀ p, F (path p) = A p := fun p => by simp [F, path, Pi.single_apply]
    have hFX : ∀ i, F (X i) = L i := fun i => by simp [F, X, Pi.single_apply]
    have hF1 : F 1 = 1 := by simp [F, hone]
    have hmul : (LinearMap.mul k (ZigzagAlgebra k m)).compr₂ F =
        (LinearMap.mul k B).compl₁₂ F F := by
      refine linearMap_ext ?_ ?_ ?_ <;> intro i <;> refine linearMap_ext ?_ ?_ ?_ <;> intro j <;>
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', e_mul_e,
          e_mul_path, e_mul_X, path_mul_e, path_mul_path, path_mul_X, X_mul_e, X_mul_path, X_mul_X,
          hFe, hFp, hFX, hE, hEA, hAE, hAA, hEL, hLE, hLA, hAL, hLL, map_zero] <;>
        split_ifs <;> simp [hFe, hFp, hFX]
    refine ⟨AlgHom.ofLinearMap F hF1 fun a b => LinearMap.congr_fun₂ hmul a b,
      ⟨hFe, hFp⟩, fun f hf => AlgHom.toLinearMap_injective ?_⟩
    refine linearMap_ext (fun i => (hf.1 i).trans (hFe i).symm)
      (fun p => (hf.2 p).trans (hFp p).symm) fun i => ?_
    have h : (X i : ZigzagAlgebra k m) = path (nb i) * path (op (nb i)) := by
      rw [path_mul_path, if_pos ⟨rfl, rfl⟩, hnb]
    change f (X i) = F (X i)
    rw [hFX, h, map_mul, hf.2, hf.2]

end ZigzagAlgebra
