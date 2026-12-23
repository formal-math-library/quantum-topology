import Canon.Lemmas.TensorCat.MignardSchauenburg.Arithmetic
import Canon.Lemmas.TensorCat.MignardSchauenburg.Cocycle
import Canon.Lemmas.TensorCat.MignardSchauenburg.MonomialBraiding
import Canon.Lemmas.TensorCat.MignardSchauenburg.ShiftTransport
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# A braided invariant of the centres for inflated cocycles of groups of order `pq`

Three kinds of central objects of `Vec_G^ω`, `ω` inflated along `π : G →* ZMod p`, are singled
out by the properties of their degrees and of their matrices at lines:

* `IsCharLine π η c`: a line of degree `1` with the character `g ↦ exp (2πi c π(g) / p)`;
* `IsRackSector π X k N θ`: an object of sector `k`, with basis `ZMod q`, whose self-braiding is
  the map `(i, y) ↦ (y, y + N (i - y))` times the scalar `θ`;
* `IsOrbitSector π n X x y`: an object of sector `0`, with basis `ZMod p`, on which `π g`
  shifts the basis and the kernel acts diagonally, the double braiding being given by the orbit
  of `(x, y)` under `(n, n⁻¹)`.

If every simple object of the centre for `v` is of one of these kinds, a linear braided
equivalence from the centre for `u`, which has a line of character `1`, a rack sector with
`k = 1` and an orbit sector with `x y = 1`, forces `u = v` modulo `p`
(`natCast_eq_of_braidedEquivalence`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
  Functor.LaxMonoidal

namespace TensorCat

namespace MignardSchauenburg

open VecG DrinfeldCenter

/-- An equivalence that preserves zero morphisms sends simple objects to simple objects. -/
theorem simple_map_of_isEquivalence {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.IsEquivalence] (X : C)
    [Simple X] : Simple (F.obj X) := by
  refine ⟨fun {Z} g hg => ?_⟩
  obtain ⟨f, hf⟩ := F.map_surjective ((F.objObjPreimageIso Z).hom ≫ g)
  have : Mono f := F.mono_of_mono_map (hf ▸ inferInstance)
  have h1 : IsIso g ↔ IsIso f := by
    rw [← isIso_iff_of_reflects_iso f F, hf]
    exact ⟨fun _ => inferInstance, fun _ => IsIso.of_isIso_comp_left (F.objObjPreimageIso Z).hom g⟩
  have h2 : g = 0 ↔ f = 0 := by
    rw [← F.map_eq_zero_iff, hf]
    exact ⟨fun h => by rw [h, comp_zero],
      fun h => (cancel_epi (F.objObjPreimageIso Z).hom).1 (h.trans comp_zero.symm)⟩
  rw [h1, Simple.mono_isIso_iff_nonzero f, Ne, Ne, h2]

section Iso

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C]

/-- A scalar double braiding is the same scalar at isomorphic objects. -/
theorem doubleBraiding_eq_smul_of_iso {X X' Y Y' : C} (a : X ≅ X') (b : Y ≅ Y') {c : ℂ}
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y)) :
    (β_ X' Y').hom ≫ (β_ Y' X').hom = c • 𝟙 (X' ⊗ Y') := by
  have e : (β_ X' Y').hom ≫ (β_ Y' X').hom =
      (a.inv ⊗ₘ b.inv) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (a.hom ⊗ₘ b.hom) := by
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
      tensorHom_comp_tensorHom]
    simp
  rw [e, h, Linear.smul_comp, Category.id_comp, Linear.comp_smul, tensorHom_comp_tensorHom]
  simp

/-- A scalar power of a self-braiding is the same scalar at isomorphic objects. -/
theorem braiding_pow_eq_smul_of_iso {X X' : C} (a : X ≅ X') {c : ℂ} {m : ℕ}
    (h : End.of (β_ X X).hom ^ m = c • (1 : End (X ⊗ X))) :
    End.of (β_ X' X').hom ^ m = c • (1 : End (X' ⊗ X')) := by
  have e : ∀ m : ℕ, (End.of (β_ X' X').hom ^ m : X' ⊗ X' ⟶ X' ⊗ X') =
      (a.inv ⊗ₘ a.inv) ≫ (End.of (β_ X X).hom ^ m : X ⊗ X ⟶ X ⊗ X) ≫ (a.hom ⊗ₘ a.hom) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]
      change 𝟙 _ = (a.inv ⊗ₘ a.inv) ≫ 𝟙 _ ≫ (a.hom ⊗ₘ a.hom)
      rw [Category.id_comp, tensorHom_comp_tensorHom]
      simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      change (β_ X' X').hom ≫ (End.of (β_ X' X').hom ^ m : X' ⊗ X' ⟶ X' ⊗ X') =
        (a.inv ⊗ₘ a.inv) ≫ ((β_ X X).hom ≫ (End.of (β_ X X).hom ^ m : X ⊗ X ⟶ X ⊗ X)) ≫
          (a.hom ⊗ₘ a.hom)
      rw [ih, Category.assoc, BraidedCategory.braiding_naturality_assoc]
  refine (e m).trans ?_
  rw [h]
  change (a.inv ⊗ₘ a.inv) ≫ (c • 𝟙 (X ⊗ X)) ≫ (a.hom ⊗ₘ a.hom) = c • 𝟙 (X' ⊗ X')
  rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, tensorHom_comp_tensorHom]
  simp

end Iso

section Matrices

variable {α β H : Type*} [Fintype α] [Fintype β]

omit [Fintype α] in
/-- The product of a diagonal matrix out of `α × β`, `α` a point, with its inverse. -/
theorem diagonalAction_mul_inv [DecidableEq α] [DecidableEq β] (hα : ∀ a b : α, a = b)
    (d : β → ℂˣ) :
    (Matrix.of fun (a : α × β) j => if a.2 = j then (d j : ℂ) else 0) *
      (Matrix.of fun j (a : α × β) => if a.2 = j then (((d j)⁻¹ : ℂˣ) : ℂ) else 0) = 1 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Fintype.sum_eq_single a.2 fun t ht => by simp [Ne.symm ht]]
  by_cases h : b.2 = a.2
  · obtain rfl : a = b := Prod.ext (hα _ _) h.symm
    simp
  · simp [h, show a ≠ b from fun h' => h (by rw [h'])]

/-- The product of the inverse of a diagonal matrix out of `α × β`, `α` a point, with it. -/
theorem inv_mul_diagonalAction [DecidableEq β] (a₀ : α) (hα : ∀ a b : α, a = b)
    (d : β → ℂˣ) :
    (Matrix.of fun j (a : α × β) => if a.2 = j then (((d j)⁻¹ : ℂˣ) : ℂ) else 0) *
      (Matrix.of fun (a : α × β) j => if a.2 = j then (d j : ℂ) else 0) = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single a₀ fun b hb => absurd (hα b a₀) hb,
    Fintype.sum_eq_single i fun t ht => by simp [ht]]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- A diagonal matrix intertwines matrices that are shifted monomials up to a character. -/
theorem diagonalAction_intertwine [DecidableEq β] (χ : ℂ)
    (d : β → ℂˣ) (M : Matrix β β ℂ) (L : Matrix (α × β) (α × β) ℂ) (a₀ : α)
    (hα : ∀ a b : α, a = b) (hL : ∀ a b i j, L (a, i) (b, j) = χ * M i j)
    (hd : ∀ i j, M i j ≠ 0 → (d i : ℂ) = χ * d j) :
    (Matrix.of fun (a : α × β) j => if a.2 = j then (d j : ℂ) else 0) * M =
      L * (Matrix.of fun (a : α × β) j => if a.2 = j then (d j : ℂ) else 0) := by
  refine Matrix.ext fun a j => ?_
  obtain ⟨a, i⟩ := a
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun l hl => by simp [Ne.symm hl],
    Fintype.sum_eq_single a₀ fun b hb => absurd (hα b a₀) hb,
    Fintype.sum_eq_single j fun l hl => by simp [hl], hL]
  by_cases h : M i j = 0
  · simp [h]
  · simp [hd i j h]
    ring

/-- An intertwiner up to a character between matrices that shift a basis indexed by `ZMod p`
and separate it on the diagonal is diagonal, with ratios given by the character. -/
theorem entries_of_intertwine {p : ℕ} (e : β ≃ ZMod p) (F : β → β → ℂ) (M : H → Matrix β β ℂ)
    (t : H → ZMod p) (χ : AddChar (ZMod p) ℂˣ)
    (hrel : ∀ g i j, ∑ l, F i l * M g l j = (χ (t g) : ℂ) * ∑ l, M g i l * F l j)
    (hv : ∀ g i j, M g i j ≠ 0 → e j = e i - t g)
    (hnz : ∀ g i j, e j = e i - t g → M g i j ≠ 0) (ht : Function.Surjective t)
    (hsep : ∀ i j, i ≠ j → F i j = 0 ∨ ∃ g, t g = 0 ∧ M g i i ≠ M g j j) :
    (∀ i j, i ≠ j → F i j = 0) ∧ ∀ i j, F i i = (χ (e i - e j) : ℂ) * F j j := by
  have hdiag : ∀ i j, i ≠ j → F i j = 0 := by
    intro i j hne
    rcases hsep i j hne with h | ⟨g, hg, hgne⟩
    · exact h
    · have hzero : ∀ i' j', i' ≠ j' → M g i' j' = 0 := fun i' j' hne' => by
        by_contra h0
        have := hv g i' j' h0
        rw [hg, sub_zero] at this
        exact hne' (e.injective this).symm
      have e1 := hrel g i j
      rw [Fintype.sum_eq_single j fun l hl => by simp [hzero l j hl],
        Fintype.sum_eq_single i fun l hl => by simp [hzero i l (Ne.symm hl)],
        hg, AddChar.map_zero_eq_one, Units.val_one, one_mul] at e1
      have : F i j * (M g j j - M g i i) = 0 := by linear_combination e1
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hgne))
  refine ⟨hdiag, fun i j => ?_⟩
  obtain ⟨g, hg⟩ := ht (e i - e j)
  have hM : M g i j ≠ 0 := hnz g i j (by rw [hg, sub_sub_cancel])
  have e1 := hrel g i j
  rw [Fintype.sum_eq_single i fun l hl => by simp [hdiag i l (Ne.symm hl)],
    Fintype.sum_eq_single j fun l hl => by simp [hdiag l j hl], hg] at e1
  refine mul_right_cancel₀ hM ?_
  linear_combination e1

end Matrices

variable {G : Type} [Group G] {p q : ℕ} [NeZero p] [NeZero q]
  (π : G →* Multiplicative (ZMod p))

/-- The power `n ^ [d]` of a unit modulo `q`, for `d` modulo `p`. -/
def orbitMul (n : (ZMod q)ˣ) (d : ZMod p) : ZMod q :=
  (n : ZMod q) ^ d.val

variable {u : ℕ}

/-- A line of degree `1` with the character `g ↦ exp (2πi c π(g) / p)`. -/
structure IsCharLine (X : DrinfeldCenter (VecG ℂ (inflCocycle π u))) (c : ZMod p) : Prop where
  /-- There is a basis vector. -/
  nonempty : Nonempty (centerι X)
  /-- There is only one basis vector. -/
  subsingleton : ∀ i j : centerι X, i = j
  /-- The degree is `1`. -/
  deg : ∀ i, centerDeg X i = 1
  /-- The matrices at lines are the values of the character. -/
  lineMat : ∀ g i, centerLineMat X g i i = (rootChar p (c * (π g).toAdd) : ℂ)

/-- An object of sector `k` with basis `ZMod q` whose self-braiding is the map of
`TensorCat.MignardSchauenburg.rackMap` times a scalar. -/
structure IsRackSector (X : DrinfeldCenter (VecG ℂ (inflCocycle π u))) (k : ZMod p)
    (N : ZMod q) (θ : ℂ) : Prop where
  /-- The degrees lie over `k`. -/
  deg : ∀ i, (π (centerDeg X i)).toAdd = k
  /-- The self-braiding is a monomial with the one scalar `θ`. -/
  exists_basis : ∃ e : centerι X ≃ ZMod q, ∀ i y j, centerLineMat X (centerDeg X y) i j =
    if e j = e y + N * (e i - e y) then θ else 0

/-- An object of sector `0` with basis `ZMod p`, shifted by `π`, on which the kernel of `π`
separates the basis vectors and whose double braiding is given by the orbit of `(x, y)` under
`(n, n⁻¹)`. -/
structure IsOrbitSector (n : (ZMod q)ˣ) (X : DrinfeldCenter (VecG ℂ (inflCocycle π u)))
    (x y : ZMod q) : Prop where
  /-- The degrees lie in the kernel of `π`. -/
  deg : ∀ i, π (centerDeg X i) = 1
  /-- The properties of the matrices at lines in a basis indexed by `ZMod p`. -/
  exists_basis : ∃ e : centerι X ≃ ZMod p,
    (∀ i j, centerLineMat X (centerDeg X j) i i =
      (rootChar q (x * y * orbitMul n (e j - e i)) : ℂ)) ∧
    (∀ g i j, centerLineMat X g i j ≠ 0 → e j = e i - (π g).toAdd) ∧
    (∀ g i j, e j = e i - (π g).toAdd → centerLineMat X g i j ≠ 0) ∧
    (∀ i j, i ≠ j → centerDeg X i ≠ centerDeg X j ∨
      ∃ g, π g = 1 ∧ centerLineMat X g i i ≠ centerLineMat X g j j)

variable {π}

/-- The inflated cocycle is trivial when its first argument is in the kernel of `π`. -/
theorem inflCocycle_eq_one_of_first {g : G} (h l : G) (hg : π g = 1) :
    (inflCocycle π u).1 g h l = 1 :=
  inflatedCocycle_of_map_eq_one_left π (inflRoot p u) (inflRoot_pow_sq p u) hg h l

/-- The inflated cocycle is trivial when its middle argument is in the kernel of `π`. -/
theorem inflCocycle_eq_one_of_mid (g : G) {h : G} (l : G) (hh : π h = 1) :
    (inflCocycle π u).1 g h l = 1 :=
  inflatedCocycle_of_map_eq_one_mid π (inflRoot p u) (inflRoot_pow_sq p u) hh g l

/-- The normalisation of the inflated cocycle is trivial. -/
theorem lineNorm_inflCocycle (g : G) : lineNorm (inflCocycle π u) g = 1 :=
  lineNorm_inflatedCocycle π (inflRoot p u) (inflRoot_pow_sq p u) g

/-- The scalar of a morphism of central objects: the matrix of a multiple of the identity. -/
theorem centerMat_smul_id (X : DrinfeldCenter (VecG ℂ (inflCocycle π u))) (c : ℂ)
    (i j : centerι X) [Decidable (i = j)] :
    centerMat (c • 𝟙 X) i j = if i = j then c else 0 := by
  classical
  refine (congrFun (congrFun ((congrArg mat (forget_map_smul ℂ c (𝟙 X))).trans (mat_smul _ _)) i)
    j).trans ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (congrArg (c * ·) ((congrArg (fun f => mat f i j)
    ((forget (VecG ℂ (inflCocycle π u))).map_id X)).trans
    (mat_id_apply _ i j))).trans ?_
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- Two characters of a sector are scalars of double braidings only when they agree. -/
theorem eq_of_smul_id_eq {X : DrinfeldCenter (VecG ℂ (inflCocycle π u))} (i : centerι X)
    {c d : ℂ} (h : c • 𝟙 X = d • 𝟙 X) : c = d := by
  classical
  have e := congrArg (fun f : X ⟶ X => centerMat f i i) h
  simpa [centerMat_smul_id] using e

section Objects

variable {η X : DrinfeldCenter (VecG ℂ (inflCocycle π u))} {c k : ZMod p} {n : (ZMod q)ˣ}
  {x y : ZMod q} {N : ZMod q} {θ : ℂ}

/-- The matrices at lines of a character line are the character. -/
theorem IsCharLine.lineMat_apply (h : IsCharLine π η c) (g : G) (i j : centerι η) :
    centerLineMat η g i j = (rootChar p (c * (π g).toAdd) : ℂ) := by
  rw [h.subsingleton j i]
  exact h.lineMat g i

/-- The double braiding of a line with an object of sector `k`. -/
theorem IsCharLine.doubleBraiding (h : IsCharLine π η c) (hk : ∀ i, (π (centerDeg X i)).toAdd = k) :
    (β_ η X).hom ≫ (β_ X η).hom = (rootChar p (c * k) : ℂ) • 𝟙 (η ⊗ X) := by
  classical
  refine DrinfeldCenter.hom_ext (hom_ext fun a b => ?_)
  obtain ⟨e, i⟩ := a
  obtain ⟨e', i'⟩ := b
  obtain rfl := h.subsingleton e e'
  refine (centerMat_doubleBraiding η X e e i i').trans ?_
  refine Eq.trans ?_ (centerMat_smul_id (η ⊗ X) _ (e, i) (e, i')).symm
  refine (congrArg₂ (· * ·) ((h.lineMat_apply _ e e).trans
    (congrArg (fun a => ((rootChar p (c * a) : ℂˣ) : ℂ)) (hk i)))
    ((congrArg (fun g => centerLineMat X g i i') (h.deg e)).trans
      (centerLineMat_one_apply X i i'))).trans ?_
  have h1 : ((lineNorm (inflCocycle π u) (centerDeg X i) : ℂˣ) : ℂ) = 1 :=
    (congrArg Units.val (lineNorm_inflCocycle _)).trans Units.val_one
  rw [h1]
  by_cases hi : i = i'
  · subst hi
    exact ((congrArg (_ * ·) (if_pos rfl)).trans (mul_one _)).trans (if_pos rfl).symm
  · exact ((congrArg (_ * ·) (if_neg hi)).trans (mul_zero _)).trans
      (if_neg fun h => hi (congrArg Prod.snd h)).symm

/-- A line has trivial self-braiding. -/
theorem IsCharLine.braiding_self (h : IsCharLine π η c) :
    End.of (β_ η η).hom ^ 1 = (1 : ℂ) • (1 : End (η ⊗ η)) := by
  classical
  rw [pow_one]
  refine DrinfeldCenter.hom_ext (hom_ext fun a b => ?_)
  obtain ⟨e, e₁⟩ := a
  obtain ⟨e₂, e₃⟩ := b
  obtain rfl := h.subsingleton e e₁
  obtain rfl := h.subsingleton e e₂
  obtain rfl := h.subsingleton e e₃
  refine ((centerMat_braiding η η e e e e).trans (if_pos rfl)).trans ?_
  refine Eq.trans ?_ (centerMat_smul_id (η ⊗ η) 1 (e, e) (e, e)).symm
  refine ((h.lineMat_apply _ e e).trans ?_).trans (if_pos rfl).symm
  refine (congrArg (fun g => ((rootChar p (c * (π g).toAdd) : ℂˣ) : ℂ)) (h.deg e)).trans ?_
  simp

omit [NeZero q] in
/-- The self-braiding of a rack sector has a scalar power. -/
theorem IsRackSector.braiding_pow [Fact q.Prime] (h : IsRackSector π X k N θ) (hN : N ^ p = 1)
    (hN' : -N ≠ 1) :
    End.of (β_ X X).hom ^ (2 * p) = θ ^ (2 * p) • (1 : End (X ⊗ X)) := by
  classical
  obtain ⟨e, he⟩ := h.exists_basis
  refine DrinfeldCenter.hom_ext (hom_ext fun a b => ?_)
  refine (centerMat_braiding_pow X θ (fun i y => e.symm (e y + N * (e i - e y)))
    (fun i y j => (he i y j).trans ?_) (2 * p) a b).trans ?_
  · by_cases hj : e j = e y + N * (e i - e y)
    · rw [if_pos hj, if_pos (by rw [← hj, Equiv.symm_apply_apply])]
    · rw [if_neg hj, if_neg fun h' => hj (by rw [← h', Equiv.apply_symm_apply])]
  refine Eq.trans ?_ (centerMat_smul_id (X ⊗ X) _ a b).symm
  have hsemi : Function.Semiconj (fun z : centerι X × centerι X => (e z.1, e z.2))
      (fun z => (z.2, e.symm (e z.2 + N * (e z.1 - e z.2)))) (rackMap N) :=
    fun z => by simp [rackMap]
  have hit : (fun z : centerι X × centerι X =>
      (z.2, e.symm (e z.2 + N * (e z.1 - e z.2))))^[2 * p] a = a := by
    have h1 := (hsemi.iterate_right (2 * p)).eq a
    rw [rackMap_iterate hN hN'] at h1
    exact Prod.ext (e.injective (congrArg Prod.fst h1)) (e.injective (congrArg Prod.snd h1))
  rw [hit]
  by_cases hab : a = b
  · exact (if_pos hab).trans (if_pos hab).symm
  · exact (if_neg hab).trans (if_neg hab).symm

/-- The matrices at lines of a line times an object. -/
theorem IsCharLine.lineMat_tensor (h : IsCharLine π η c) (g : G) (a b : centerι η)
    (i j : centerι X) :
    centerLineMat (η ⊗ X) g (a, i) (b, j) =
      (rootChar p (c * (π g).toAdd) : ℂ) * centerLineMat X g i j := by
  have ha : ∀ e, π (centerDeg η e) = 1 := fun e =>
    (congrArg (fun t => π t) (h.deg e)).trans (map_one π)
  refine (centerLineMat_tensor_apply η X g a i b j).trans ?_
  rw [inflCocycle_eq_one_of_first _ _ (ha a), inflCocycle_eq_one_of_first _ _ (ha a),
    inflCocycle_eq_one_of_mid _ _ (ha b), inv_one, mul_one, mul_one, Units.val_one, one_mul]
  exact congrArg (· * _) (h.lineMat_apply g a b)

/-- A morphism from a line times an object intertwines the matrices at lines up to the
character. -/
theorem IsCharLine.sum_entry_mul (h : IsCharLine π η c) (f : η ⊗ X ⟶ X) (g : G) (a : centerι η)
    (i j : centerι X) :
    ∑ l, centerMat f (a, i) l * centerLineMat X g l j =
      (rootChar p (c * (π g).toAdd) : ℂ) *
        ∑ l, centerLineMat X g i l * centerMat f (a, l) j := by
  classical
  have e := congrFun (congrFun (mat_mul_centerLineMat f g) (a, i)) j
  refine (Matrix.mul_apply.symm.trans e).trans ?_
  refine ((Matrix.mul_apply).trans (Fintype.sum_prod_type _)).trans ?_
  refine (Fintype.sum_eq_single a fun b hb => absurd (h.subsingleton b a) hb).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ =>
    (congrArg (· * _) (h.lineMat_tensor g a a i l)).trans (mul_assoc _ _ _)

/-- The double braiding of an orbit sector with itself. -/
theorem centerMat_doubleBraiding_orbit (h : IsOrbitSector π n X x y) (e : centerι X ≃ ZMod p)
    (hd : ∀ i j, centerLineMat X (centerDeg X j) i i =
      (rootChar q (x * y * orbitMul n (e j - e i)) : ℂ))
    (hv : ∀ g i j, centerLineMat X g i j ≠ 0 → e j = e i - (π g).toAdd)
    (a b : centerι X × centerι X) [Decidable (a = b)] :
    centerMat ((β_ X X).hom ≫ (β_ X X).hom) a b =
      if a = b then (rootChar q
        (x * y * (orbitMul n (e a.1 - e a.2) + orbitMul n (-(e a.1 - e a.2)))) : ℂ) else 0 := by
  classical
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := b
  refine (centerMat_doubleBraiding X X i i' j j').trans ?_
  have hzero : ∀ (g : G), π g = 1 → ∀ i i', i ≠ i' → centerLineMat X g i i' = 0 :=
    fun g hg i i' hne => by
      by_contra h0
      have := hv g i i' h0
      rw [hg, toAdd_one, sub_zero] at this
      exact hne (e.injective this).symm
  by_cases hab : (i, j) = (i', j')
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
    refine Eq.trans ?_ (if_pos rfl).symm
    refine (congrArg₂ (· * ·) (hd i j) (hd j i)).trans ?_
    rw [← Units.val_mul, ← AddChar.map_add_eq_mul]
    refine congrArg (fun t => ((rootChar q t : ℂˣ) : ℂ)) ?_
    rw [neg_sub]
    ring
  · refine Eq.trans ?_ (if_neg hab).symm
    by_cases hi : i = i'
    · exact mul_eq_zero_of_right _ (hzero _ (h.deg i') j j' fun hj => hab (Prod.ext hi hj))
    · exact mul_eq_zero_of_left (hzero _ (h.deg j) i i' hi) _

/-- An orbit sector is isomorphic to its product with a line, by a diagonal action with the
scalars of the character. -/
theorem exists_isDiagonalAction (hη : IsCharLine π η c) (h : IsOrbitSector π n X x y)
    (e : centerι X ≃ ZMod p)
    (he : ∀ g i j, centerLineMat X g i j ≠ 0 → e j = e i - (π g).toAdd) (a₀ : centerι η) :
    ∃ φ : η ⊗ X ⟶ X, IsIso φ ∧
      IsDiagonalAction η X φ a₀ fun i => (rootChar p (c * e i) : ℂ) := by
  classical
  let d : centerι X → ℂˣ := fun i => rootChar p (c * e i)
  let A : Matrix (centerι (η ⊗ X)) (centerι X) ℂ :=
    Matrix.of fun (a : centerι η × centerι X) j => if a.2 = j then (d j : ℂ) else 0
  let A' : Matrix (centerι X) (centerι (η ⊗ X)) ℂ :=
    Matrix.of fun j (a : centerι η × centerι X) => if a.2 = j then (((d j)⁻¹ : ℂˣ) : ℂ) else 0
  have hdeg : PreservesDeg (centerDeg (η ⊗ X)) (centerDeg X) A := fun a j hne =>
    if_neg fun hij : a.2 = j => hne
      (((congrArg₂ (· * ·) (hη.deg a.1) rfl).trans (one_mul _)).trans
        (congrArg (centerDeg X) hij))
  have hcomm : ∀ g, A * centerLineMat X g = centerLineMat (η ⊗ X) g * A := fun g =>
    diagonalAction_intertwine (rootChar p (c * (π g).toAdd) : ℂ) d (centerLineMat X g)
      (centerLineMat (η ⊗ X) g) a₀ hη.subsingleton (fun a b i j => hη.lineMat_tensor g a b i j)
      fun i j h0 => by
        rw [← Units.val_mul, ← AddChar.map_add_eq_mul, he g i j h0, ← mul_add, add_sub_cancel]
  refine ⟨centerHomOfMat A hdeg hcomm, ?_, {
    unique := fun e' => hη.subsingleton e' a₀
    entry_self := fun i => if_pos rfl
    entry_ne := fun i i' hne => if_neg hne
    ne_zero := fun i => Units.ne_zero _
    lineMat := fun i => (hη.lineMat_apply _ a₀ a₀).trans (by
      rw [h.deg, toAdd_one, mul_zero, AddChar.map_zero_eq_one, Units.val_one])
    cocycle := fun i j => inflCocycle_eq_one_of_first _ _ (h.deg i) }⟩
  exact isIso_of_centerMat _ A' (fun j a hne => if_neg fun hij : a.2 = j => hne
      (((congrArg₂ (· * ·) (hη.deg a.1) rfl).trans (one_mul _)).trans
        (congrArg (centerDeg X) hij)).symm)
    (diagonalAction_mul_inv hη.subsingleton d) (inv_mul_diagonalAction a₀ hη.subsingleton d)

/-- An isomorphism from a line times an orbit sector is a diagonal action whose ratios are those
of the character. -/
theorem isDiagonalAction_of_isIso (hπ : Function.Surjective π) (hη : IsCharLine π η c)
    (h : IsOrbitSector π n X x y) (f : η ⊗ X ⟶ X) [IsIso f] :
    ∃ (e : centerι X ≃ ZMod p) (a₀ : centerι η) (d : centerι X → ℂ),
      IsDiagonalAction η X f a₀ d ∧ (∀ i j, d i / d j = (rootChar p (c * (e i - e j)) : ℂ)) ∧
      ∀ a b : centerι X × centerι X, ∀ [Decidable (a = b)],
        centerMat ((β_ X X).hom ≫ (β_ X X).hom) a b =
          if a = b then (rootChar q
            (x * y * (orbitMul n (e a.1 - e a.2) + orbitMul n (-(e a.1 - e a.2)))) : ℂ) else 0 := by
  classical
  obtain ⟨e, hd, hv, hnz, hsep⟩ := h.exists_basis
  obtain ⟨a₀⟩ := hη.nonempty
  obtain ⟨hdiag, hrel⟩ := entries_of_intertwine e (fun i l => centerMat f (a₀, i) l)
    (fun g => centerLineMat X g) (fun g => (π g).toAdd)
    ((rootChar p).compAddMonoidHom (AddMonoidHom.mulLeft c))
    (fun g i j => hη.sum_entry_mul f g a₀ i j) hv hnz
    (fun a => (hπ (Multiplicative.ofAdd a)).imp fun g hg => by simp [hg])
    (fun i j hne => (hsep i j hne).imp
      (fun hdeg => mat_eq_zero _ fun h' => hdeg
        (((congrArg₂ (· * ·) (hη.deg a₀) rfl).trans (one_mul _)).symm.trans h'))
      fun ⟨g, hg, hgne⟩ => ⟨g, by rw [hg, toAdd_one], hgne⟩)
  have hne : ∀ i, centerMat f (a₀, i) i ≠ 0 := by
    intro i h0
    have hall : ∀ j l, centerMat f (a₀, j) l = 0 := fun j l => by
      by_cases hjl : j = l
      · subst hjl
        exact (hrel j i).trans (mul_eq_zero_of_right _ h0)
      · exact hdiag j l hjl
    refine zero_ne_one (α := ℂ) ?_
    calc (0 : ℂ) = mat ((DrinfeldCenter.forget _).map f ≫
          (DrinfeldCenter.forget _).map (inv f)) (a₀, i) (a₀, i) :=
          ((mat_comp_apply _ _ _ _).trans
            (Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left (hall i l) _)).symm
      _ = 1 := by
        rw [← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
        exact (mat_id_apply _ _ _).trans (if_pos rfl)
  refine ⟨e, a₀, fun i => centerMat f (a₀, i) i, {
    unique := fun e' => hη.subsingleton e' a₀
    entry_self := fun i => rfl
    entry_ne := hdiag
    ne_zero := hne
    lineMat := fun i => (hη.lineMat_apply _ a₀ a₀).trans (by
      rw [h.deg, toAdd_one, mul_zero, AddChar.map_zero_eq_one, Units.val_one])
    cocycle := fun i j => inflCocycle_eq_one_of_first _ _ (h.deg i) },
    fun i j => (div_eq_iff (hne j)).mpr (hrel i j),
    fun a b _ => centerMat_doubleBraiding_orbit h e hd hv a b⟩

end Objects

section Main

omit [NeZero q] in
/-- The powers of `n` depend on the exponent modulo `p`. -/
theorem orbitMul_intCast {n : (ZMod q)ˣ} (hn : orderOf n = p) (z : ℤ) :
    orbitMul n (z : ZMod p) = ((n ^ z : (ZMod q)ˣ) : ZMod q) := by
  rw [orbitMul, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
  refine congrArg Units.val (zpow_eq_zpow_iff_modEq.2 ?_)
  rw [hn, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]

omit [NeZero q] in
/-- The exponent `0` gives `1`. -/
theorem orbitMul_zero {n : (ZMod q)ˣ} (hn : orderOf n = p) : orbitMul n (0 : ZMod p) = 1 := by
  simpa using orbitMul_intCast hn 0

/-- A polynomial with prescribed values at the values of `rootChar`. -/
theorem exists_polynomial_eval_rootChar (g : ZMod p → ℂ) :
    ∃ P : Polynomial ℂ, ∀ d : ZMod p, P.eval ((rootChar p d : ℂˣ) : ℂ) = g d := by
  classical
  refine ⟨Lagrange.interpolate Finset.univ (fun d : ZMod p => ((rootChar p d : ℂˣ) : ℂ)) g,
    fun d => ?_⟩
  refine Lagrange.eval_interpolate_at_node (v := fun d : ZMod p => ((rootChar p d : ℂˣ) : ℂ)) g
    (fun a _ b _ hab => ?_) (Finset.mem_univ d)
  exact rootChar_injective (Units.ext hab)

omit [NeZero q] in
/-- The exponent by which a line acts is `1` or `-1` when the functions of the orbit sums agree. -/
theorem eq_one_or_eq_neg_one_of_orbit [Fact q.Prime] (hq : (2 : ZMod q) ≠ 0) {n : (ZMod q)ˣ}
    (hn : orderOf n = p) {c : ZMod p} {r : ZMod q}
    (h : ∀ d : ZMod p,
      r * (orbitMul n d + orbitMul n (-d)) = orbitMul n (c * d) + orbitMul n (-(c * d))) :
    c = 1 ∨ c = -1 := by
  have hr : r = 1 := by
    have h0 := h 0
    rw [mul_zero, neg_zero, orbitMul_zero hn] at h0
    refine mul_right_cancel₀ hq ?_
    linear_combination h0
  have h1 := h 1
  rw [hr, one_mul, mul_one] at h1
  have hc : ((c.val : ℤ) : ZMod p) = c := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have e1 : orbitMul n (1 : ZMod p) = (n : ZMod q) := by
    have := orbitMul_intCast hn 1
    rwa [Int.cast_one, zpow_one] at this
  have e2 : orbitMul n (-1 : ZMod p) = ((n⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    have := orbitMul_intCast hn (-1)
    rwa [Int.cast_neg, Int.cast_one, zpow_neg_one] at this
  have e3 := orbitMul_intCast hn (c.val : ℤ)
  have e4 := orbitMul_intCast hn (-(c.val : ℤ))
  rw [hc] at e3
  rw [Int.cast_neg, hc] at e4
  rw [e1, e2, e3, e4] at h1
  exact (modEq_one_or_modEq_neg_one hn h1.symm).imp (fun h' => hc ▸ h') fun h' => hc ▸ h'

/-- A rack sector and an orbit sector have more than one basis vector, so only a character line
has a scalar self-braiding. -/
theorem not_braiding_self_of_equiv {u : ℕ} {Z : DrinfeldCenter (VecG ℂ (inflCocycle π u))}
    {A : Type*} [Nontrivial A] (e : centerι Z ≃ A) :
    ¬End.of (β_ Z Z).hom ^ 1 = (1 : ℂ) • (1 : End (Z ⊗ Z)) := by
  intro h
  rw [pow_one] at h
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact hab (e.symm.injective (eq_of_braiding_eq_smul one_ne_zero h (e.symm a) (e.symm b)))

/-- The classification hypothesis: the kinds of simple objects of the centre for `v`. -/
def IsStandardSector (π : G →* Multiplicative (ZMod p)) (n : (ZMod q)ˣ) {v : ℕ}
    (Z : DrinfeldCenter (VecG ℂ (inflCocycle π v))) : Prop :=
  (∃ c, IsCharLine π Z c) ∨
    (∃ k N θ, k ≠ 0 ∧ IsRackSector π Z k N θ ∧ N ^ p = (1 : ZMod q) ∧ -N ≠ 1 ∧
      θ ^ (2 * p) = (rootChar p (2 * (v : ZMod p) * k ^ 2) : ℂ)) ∨
    ∃ x y, IsOrbitSector π n Z x y

/-- A linear braided equivalence from the centre for `u` to the centre for `v`, all of whose
simple objects are standard sectors, forces `u = v` modulo `p`. -/
theorem natCast_eq_of_braidedEquivalence [Fact q.Prime] [Fact (1 < p)] {u v : ℕ}
    (hπ : Function.Surjective π) {n : (ZMod q)ˣ} (hn : orderOf n = p)
    (hp2 : IsUnit (2 : ZMod p)) (hq2 : (2 : ZMod q) ≠ 0)
    {η Y X : DrinfeldCenter (VecG ℂ (inflCocycle π u))} [Simple η] [Simple Y] [Simple X]
    (hη : IsCharLine π η 1) {N : ZMod q} {θ : ℂ} (hY : IsRackSector π Y 1 N θ) (hN : N ^ p = 1)
    (hN' : -N ≠ 1) (hθ : θ ^ (2 * p) = (rootChar p (2 * (u : ZMod p)) : ℂ))
    {x y : ZMod q} (hxy : x * y = 1) (hX : IsOrbitSector π n X x y)
    (hclass : ∀ Z : DrinfeldCenter (VecG ℂ (inflCocycle π v)), Simple Z →
      ∃ Z', Nonempty (Z ≅ Z') ∧ IsStandardSector π n Z')
    (F : DrinfeldCenter (VecG ℂ (inflCocycle π u)) ⥤ DrinfeldCenter (VecG ℂ (inflCocycle π v)))
    [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence] :
    (u : ZMod p) = v := by
  classical
  obtain ⟨η', ⟨a⟩, hη'⟩ := hclass (F.obj η) (simple_map_of_isEquivalence F η)
  obtain ⟨Y', ⟨b⟩, hY'⟩ := hclass (F.obj Y) (simple_map_of_isEquivalence F Y)
  obtain ⟨X', ⟨d⟩, hX'⟩ := hclass (F.obj X) (simple_map_of_isEquivalence F X)
  have hs : End.of (β_ η' η').hom ^ 1 = (1 : ℂ) • (1 : End (η' ⊗ η')) :=
    braiding_pow_eq_smul_of_iso a (braiding_pow_map_eq_smul ℂ F hη.braiding_self)
  obtain ⟨c, hc⟩ : ∃ c, IsCharLine π η' c := by
    rcases hη' with h | ⟨k, N', θ', -, h, -⟩ | ⟨x', y', h⟩
    · exact h
    · obtain ⟨e, -⟩ := h.exists_basis
      exact absurd hs (not_braiding_self_of_equiv e)
    · obtain ⟨e, -⟩ := h.exists_basis
      exact absurd hs (not_braiding_self_of_equiv e)
  -- the double braiding with `η'` finds the sector of `Y'`
  have hmY := doubleBraiding_eq_smul_of_iso a b
    (TensorCat.doubleBraiding_map_eq_smul F (hη.doubleBraiding hY.deg))
  obtain ⟨a₀⟩ := hc.nonempty
  obtain ⟨k, N', θ', -, hk, hN1, hN2, hθ'⟩ : ∃ k N θ, k ≠ 0 ∧ IsRackSector π Y' k N θ ∧
      N ^ p = (1 : ZMod q) ∧ -N ≠ 1 ∧
      θ ^ (2 * p) = (rootChar p (2 * (v : ZMod p) * k ^ 2) : ℂ) := by
    have h0 : ∀ (i : centerι Y'), (∀ j, (π (centerDeg Y' j)).toAdd = (0 : ZMod p)) → False := by
      intro i hdeg
      have e := eq_of_smul_id_eq (X := η' ⊗ Y') (a₀, i) ((hc.doubleBraiding hdeg).symm.trans hmY)
      rw [mul_zero, one_mul] at e
      exact zero_ne_one (rootChar_injective (Units.ext e))
    rcases hY' with ⟨m, hm⟩ | h | ⟨x', y', h⟩
    · obtain ⟨i⟩ := hm.nonempty
      exact (h0 i fun j => by rw [hm.deg, map_one, toAdd_one]).elim
    · exact h
    · obtain ⟨e, -⟩ := h.exists_basis
      exact (h0 (e.symm 0) fun j => by rw [h.deg, toAdd_one]).elim
  obtain ⟨eY, -⟩ := hk.exists_basis
  have hck : c * k = 1 := by
    have e := eq_of_smul_id_eq (X := η' ⊗ Y') (a₀, eY.symm 0)
      ((hc.doubleBraiding hk.deg).symm.trans hmY)
    rw [one_mul] at e
    exact rootChar_injective (Units.ext e)
  -- the image of the orbit sector is an orbit sector
  obtain ⟨eX, hdX, hvX, -, -⟩ := hX.exists_basis
  obtain ⟨e₁⟩ := hη.nonempty
  obtain ⟨φ, hφiso, hφ⟩ := exists_isDiagonalAction hη hX eX hvX e₁
  have hmX := doubleBraiding_eq_smul_of_iso a d (TensorCat.doubleBraiding_map_eq_smul F
    (hη.doubleBraiding (k := 0) fun i => by rw [hX.deg, toAdd_one]))
  let ψ : η' ⊗ X' ⟶ X' := (a.inv ⊗ₘ d.inv) ≫ (μ F η X ≫ F.map φ) ≫ d.hom
  have : IsIso ψ := by unfold ψ; infer_instance
  obtain ⟨x', y', hxy'⟩ : ∃ x y, IsOrbitSector π n X' x y := by
    rcases hX' with ⟨m, hm⟩ | ⟨k', N'', θ'', hk'0, hk', -⟩ | h
    · exfalso
      obtain ⟨i⟩ := hm.nonempty
      obtain ⟨g, hg⟩ := hπ (Multiplicative.ofAdd (1 : ZMod p))
      have e := hc.sum_entry_mul ψ g a₀ i i
      have huniq : ∀ l : centerι X', l = i := fun l => hm.subsingleton l i
      rw [Fintype.sum_eq_single i fun l hl => absurd (huniq l) hl,
        Fintype.sum_eq_single i fun l hl => absurd (huniq l) hl, hm.lineMat, hg, toAdd_ofAdd,
        mul_one, mul_one] at e
      have hne : centerMat ψ (a₀, i) i ≠ 0 := by
        intro h0
        refine zero_ne_one (α := ℂ) ?_
        calc (0 : ℂ) = mat ((DrinfeldCenter.forget _).map ψ ≫
              (DrinfeldCenter.forget _).map (inv ψ)) (a₀, i) (a₀, i) :=
              ((mat_comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun l _ =>
                mul_eq_zero_of_left (by rw [huniq l]; exact h0) _)).symm
          _ = 1 := by
            rw [← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
            exact (mat_id_apply _ _ _).trans (if_pos rfl)
      have e' : ((rootChar p (0 : ZMod p) : ℂˣ) : ℂ) = (rootChar p c : ℂ) := by
        rw [AddChar.map_zero_eq_one, Units.val_one]
        refine mul_right_cancel₀ (mul_ne_zero hne (Units.ne_zero (rootChar p m))) ?_
        linear_combination e
      rw [← rootChar_injective (Units.ext e'), zero_mul] at hck
      exact zero_ne_one hck
    · exfalso
      obtain ⟨e, -⟩ := hk'.exists_basis
      have e' := eq_of_smul_id_eq (X := η' ⊗ X') (a₀, e.symm 0)
        ((hc.doubleBraiding hk'.deg).symm.trans hmX)
      rw [mul_zero] at e'
      refine hk'0 ?_
      have := rootChar_injective (Units.ext e')
      calc k' = (c * k) * k' := by rw [hck, one_mul]
        _ = (c * k') * k := by ring
        _ = 0 := by rw [this, zero_mul]
    · exact h
  obtain ⟨e', a', d', hd', hratio, hdouble⟩ := isDiagonalAction_of_isIso hπ hc hxy' ψ
  obtain ⟨P, hP⟩ := exists_polynomial_eval_rootChar (p := p) fun d =>
    ((rootChar q (orbitMul n d + orbitMul n (-d)) : ℂˣ) : ℂ)
  have hsrc : ∀ s t : centerι X × centerι X,
      centerMat ((β_ X X).hom ≫ (β_ X X).hom) s t =
        if s = t then P.eval ((rootChar p (1 * eX s.1) : ℂ) / (rootChar p (1 * eX s.2) : ℂ))
        else 0 := by
    intro s t
    rw [centerMat_doubleBraiding_orbit hX eX hdX hvX s t, one_mul, one_mul,
      ← Units.val_div_eq_div_val, ← AddChar.map_sub_eq_div, hP, hxy, one_mul]
  have htarget := doubleBraiding_eq_eval_map F hφ a d hd' P hsrc
  have horb : ∀ e : ZMod p,
      x' * y' * (orbitMul n e + orbitMul n (-e)) = orbitMul n (c * e) + orbitMul n (-(c * e)) := by
    intro e
    refine rootChar_injective (Units.ext ?_)
    have h1 := (hdouble (e'.symm e, e'.symm 0) (e'.symm e, e'.symm 0)).symm.trans
      (htarget (e'.symm e, e'.symm 0) (e'.symm e, e'.symm 0))
    rw [if_pos rfl, if_pos rfl, hratio, hP] at h1
    simpa using h1
  -- the self-braiding of the rack sector gives the cocycle
  have hpow := braiding_pow_eq_smul_of_iso b
    (braiding_pow_map_eq_smul ℂ F (hY.braiding_pow hN hN'))
  have huv : θ ^ (2 * p) = θ' ^ (2 * p) :=
    eq_of_smul_id_eq (X := Y' ⊗ Y') (eY.symm 0, eY.symm 0)
      (hpow.symm.trans (hk.braiding_pow hN1 hN2))
  rw [hθ, hθ'] at huv
  have h2 := rootChar_injective (Units.ext huv)
  have hk2 : k ^ 2 = 1 := by
    rcases eq_one_or_eq_neg_one_of_orbit hq2 hn horb with rfl | rfl
    · rw [one_mul] at hck
      rw [hck, one_pow]
    · rw [neg_one_mul, neg_eq_iff_eq_neg] at hck
      rw [hck, neg_one_sq]
  rw [hk2, mul_one] at h2
  exact hp2.mul_left_cancel h2

end Main

end MignardSchauenburg

end TensorCat
