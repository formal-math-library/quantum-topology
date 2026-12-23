/-
A closing map at the image of the plat word of a braid word.
-/
import Canon.Lemmas.StrandChord.ClosedPlat.Middle

/-!
# The plat word under a closing map

Under a map that closes a plat, the image of the nesting of the pairs in front of an element
keeps only the associators `Φ^{A,a,d}` and its permutation, and so does its inverse behind an
element (`StrandChord.ClosedPlat.map_nest`, `StrandChord.ClosedPlat.map_nest_inv`).  So the plat
closure of the plat word of a word `v` is the closing map at the associators, the image of `v` on
the ascending strands and the inverse associators (`StrandChord.ClosedPlat.comb_platWord`).
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

namespace SlicedPlat

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {V : Type*} [AddCommGroup V] [Module R V]
  {K : CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] V} {τ : Equiv.Perm (Fin (2 * n))}

open Plat in
/-- **Over a new cup.**  Above an element of `low M` with `M = 2 j`, a factor cabled so that the
two strands of the cup `j` lie over one strand may lose these strands. -/
theorem IsClosing.map_birth_bot (hK : IsClosing K τ) (j : Fin n) {X G : Strands R (2 * n)}
    (hG : G ∈ low R (2 * j.val)) (hτ : (X * G).right = τ) {ι : Type} [DecidableEq ι]
    (f : Fin (2 * n) → Option ι) (hf : f (even j) = f (odd j))
    (y : (CompletedChordAlgebra R ι)ˣ) (hy : pullU R (dropPair (even j) (odd j) f) y = 1) :
    K (X * inl (pullU R f y) * G).left.val = K (X * G).left.val := by
  refine hK.map_over_cup j (keepBelow (2 * n) (2 * j.val)) hG.2
    ⟨if_neg ?_, if_neg ?_⟩ ⟨hG.1 _ ?_, hG.1 _ ?_⟩ hτ f hf y hy <;>
    simp only [val_even, val_odd] <;> omega

end SlicedPlat

namespace ClosedPlat

open SlicedPlat

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ) {n : ℕ}

/-- A slide lives below every place above it. -/
theorem braidRep_slideBraid_mem_low {N i k M : ℕ} (hM : i + k + 2 ≤ M) :
    braidRep h N (slideBraid N i k) ∈ low R M := by
  induction k generalizing i with
  | zero => simp [slideBraid]
  | succ k ih =>
    show braidRep h N (slideBraid N (i + 1) k * _ * _) ∈ _
    rw [map_mul, map_mul]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (ih (by omega))
      (braidRep_letterBraid_mem_low h (by omega))) (braidRep_letterBraid_mem_low h (by omega))

/-- The nesting of the first `p` pairs lives below `2 * p`. -/
theorem braidRep_nestBraid_mem_low {N : ℕ} (p : ℕ) :
    braidRep h N (nestBraid N p) ∈ low R (2 * p) := by
  induction p with
  | zero => simp [nestBraid]
  | succ p ih =>
    show braidRep h N (nestBraid N p * slideBraid N p p) ∈ _
    rw [map_mul]
    exact Subgroup.mul_mem _ (low_mono (by omega) ih) (braidRep_slideBraid_mem_low h (by omega))

/-- The image of one slide of the nesting: the associator of the pair on top, the factor that
vanishes, and what remains. -/
theorem braidRep_slide_nest {p : ℕ} (hp : p < n) :
    braidRep h (2 * n) (slideBraid (2 * n) p p) =
      (inl (assoc h (2 * n) (2 * p)))⁻¹ * inl (slideFactor h (2 * n) p p) *
        (inr (slidePerm (2 * n) p p) * inl (assoc h (2 * n) p)) := by
  have hs := inl_assoc_mul_slideBraid (N := 2 * n) h p p (by omega)
  rw [show p + p = 2 * p by omega] at hs
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, hs, mul_assoc]

variable {V : Type*} [AddCommGroup V] [Module R V]
  {K : CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] V} {τ : Equiv.Perm (Fin (2 * n))}

/-- The merging map of a pair, as the cabling map of the factor of a slide. -/
theorem exists_slideFactor_cabled {p : ℕ} (hp : p < n) :
    ∃ (f : Fin (2 * n) → Option (Fin (2 * n))) (y : (CompletedChordAlgebra R (Fin (2 * n)))ˣ),
      f (Plat.even ⟨p, hp⟩) = f (Plat.odd ⟨p, hp⟩) ∧
        pullU R f y = slideFactor h (2 * n) p p ∧
          pullU R (dropPair (Plat.even ⟨p, hp⟩) (Plat.odd ⟨p, hp⟩) f) y = 1 := by
  set a := Plat.even (⟨p, hp⟩ : Fin n)
  set b := Plat.odd (⟨p, hp⟩ : Fin n)
  obtain ⟨⟨y, hy⟩, hy1⟩ := slideFactor_pair h p p a b (by show 2 * p = _; omega)
    (by show 2 * p + 1 = _; omega)
  refine ⟨fun c => some (if c = b then a else c), y, by simp, hy, ?_⟩
  rw [← hy1, ← hy, pullU_pullU]
  refine congrArg (fun f => pullU R f y) (funext fun c => ?_)
  unfold dropPair
  by_cases hc : c = a ∨ c = b
  · rw [if_pos hc, if_pos hc]
    rfl
  · rw [if_neg hc, if_neg hc]
    rfl

/-- The nesting in front of an element, under a closing map. -/
theorem map_nest (hK : IsClosing K τ) {p : ℕ} (hp : p ≤ n) (X : Strands R (2 * n)) :
    K (braidRep h (2 * n) (nestBraid (2 * n) p) * X).left.val =
      K (nestImage h (2 * n) p * X).left.val := by
  induction p generalizing X with
  | zero => simp [nestBraid, nestImage]
  | succ p ih =>
    obtain ⟨f, y, hf, hy, hy1⟩ := exists_slideFactor_cabled h (show p < n by omega)
    have hG := braidRep_nestBraid_mem_low h (N := 2 * n) p
    set G := braidRep h (2 * n) (nestBraid (2 * n) p) with hGdef
    set X' := inr (slidePerm (2 * n) p p) * inl (assoc h (2 * n) p) * X with hX'
    set T : Strands R (2 * n) := inl (assoc h (2 * n) (2 * p)) with hT
    have hc : Commute T G :=
      commute_inl_pullU_of_mem_low hG _ (some 0) (fun c hc => if_pos hc) _
    have e : braidRep h (2 * n) (nestBraid (2 * n) (p + 1)) * X =
        T⁻¹ * (G * inl (pullU R f y) * X') := by
      simp only [nestBraid, map_mul, braidRep_slide_nest h (show p < n by omega), hy, ← hGdef,
        ← hT, hX']
      simp only [← mul_assoc]
      rw [hc.inv_left.eq]
    rw [e, ← hK.map_assoc_mul h (show p ≤ n by omega) (T⁻¹ * _), ← hT, mul_inv_cancel_left,
      hK.map_birth ⟨p, by omega⟩ hG f hf y hy1, hGdef, ih (by omega)]
    simp only [nestImage, hX', mul_assoc]

/-- The inverse of the nesting behind an element, under a closing map. -/
theorem map_nest_inv (hK : IsClosing K τ) {p : ℕ} (hp : p ≤ n) (X : Strands R (2 * n))
    (hτ : (X * (braidRep h (2 * n) (nestBraid (2 * n) p))⁻¹).right = τ) :
    K (X * (braidRep h (2 * n) (nestBraid (2 * n) p))⁻¹).left.val =
      K (X * (nestImage h (2 * n) p)⁻¹).left.val := by
  induction p generalizing X with
  | zero => simp [nestBraid, nestImage]
  | succ p ih =>
    obtain ⟨f, y, hf, hy, hy1⟩ := exists_slideFactor_cabled h (show p < n by omega)
    have hG := Subgroup.inv_mem _ (braidRep_nestBraid_mem_low h (N := 2 * n) p)
    set G := braidRep h (2 * n) (nestBraid (2 * n) p) with hGdef
    set X' := X * (inr (slidePerm (2 * n) p p) * inl (assoc h (2 * n) p))⁻¹ with hX'
    set T : Strands R (2 * n) := inl (assoc h (2 * n) (2 * p)) with hT
    have hc : Commute T G⁻¹ :=
      commute_inl_pullU_of_mem_low hG _ (some 0) (fun c hc => if_pos hc) _
    have e : X * (braidRep h (2 * n) (nestBraid (2 * n) (p + 1)))⁻¹ =
        X' * inl (pullU R f y⁻¹) * G⁻¹ * T := by
      simp only [nestBraid, map_mul, braidRep_slide_nest h (show p < n by omega), mul_inv_rev,
        inv_inv, map_inv, hy, ← hGdef, ← hT, hX']
      simp only [mul_assoc]
      rw [hc.eq]
    have hr : (X' * inl (pullU R f y⁻¹) * G⁻¹ * T).right = τ := by rw [← e]; exact hτ
    have hr' : (X' * G⁻¹).right = τ := by
      rw [← hr]
      simp only [mul_right, right_inl, hT, mul_one]
    rw [e, ← hK.map_mul_assoc_inv h (show p ≤ n by omega) hr, ← hT, mul_inv_cancel_right,
      hK.map_birth_bot ⟨p, by omega⟩ hG hr' f hf y⁻¹ (by rw [map_inv, hy1, inv_one]),
      ih (by omega) X' hr']
    simp only [nestImage, hX', mul_inv_rev, mul_assoc]

open Plat in
/-- The even places of `2 * n` places, each over the number of its pair. -/
def evenPlaces (n : ℕ) : Fin (2 * n) → Option (Fin n) := fun c =>
  if c.val % 2 = 0 then some (slot c) else none

/-- **The plat closure of a plat word.** -/
theorem comb_platWord {k : ℕ} (f : Fin k → Fin n) (v : List (Fin (n - 1) × Bool)) :
    Plat.comb h (Kontsevich.Plat.platWord v) f =
      Plat.kappaC R
        (toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk (Kontsevich.Plat.platWord v)))) f
        (nestFactor h (2 * n) n *
          pullU R (evenPlaces n) (braidRep h n (BraidGroup.mk n (FreeGroup.mk v))).left *
          permAut R (Fin (2 * n))
            (toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk (Kontsevich.Plat.platWord v))))
            (nestFactor h (2 * n) n)⁻¹).val := by
  set τ := toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk (Kontsevich.Plat.platWord v)))
    with hτ
  have hright : (braidRep h (2 * n)
      (BraidGroup.mk (2 * n) (FreeGroup.mk (Kontsevich.Plat.platWord v)))).right = τ :=
    right_braidRepOfPair h.isBraidingPair (2 * n) _
  unfold Plat.comb
  rw [← hτ]
  have hK := Plat.isClosing_kappaC (R := R) τ f
  rw [mk_platWord, map_mul, map_mul, map_inv] at hright ⊢
  set Q := braidRep h (2 * n) (nestBraid (2 * n) n) with hQ
  set W := braidRep h (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk (firstWord (2 * n) v)))
    with hW
  have hrA : (nestImage h (2 * n) n).right = Q.right := right_nestImage h n
  rw [mul_assoc, map_nest h hK le_rfl, ← mul_assoc, hQ,
    map_nest_inv h hK le_rfl _ (by
      rw [← hQ, mul_right, inv_right, mul_right, hrA, ← hright, mul_right, inv_right, mul_right])]
  congr 2
  set A := nestImage h (2 * n) n with hA
  have hA' : A = inl (nestFactor h (2 * n) n) * inr (nestPerm (2 * n) n) :=
    nestImage_eq h le_rfl
  have hτ' : (A * W * A⁻¹).right = τ := by
    rw [← hright]
    simp only [mul_right, inv_right, hrA]
  have hsplit : A * W * A⁻¹ = inl (nestFactor h (2 * n) n) *
      (inr (nestPerm (2 * n) n) * W * inr (nestPerm (2 * n) n)⁻¹) *
        inl (nestFactor h (2 * n) n)⁻¹ := by
    rw [hA', map_inv, map_inv]
    group
  rw [hsplit, mul_left, mul_left, mul_right, left_inl, left_inl, right_inl, one_mul, map_one,
    MulAut.one_apply]
  have hmid : (inr (nestPerm (2 * n) n) * W * inr (nestPerm (2 * n) n)⁻¹).left =
      pullU R (evenPlaces n) (braidRep h n (BraidGroup.mk n (FreeGroup.mk v))).left := by
    rw [mul_left, mul_left, left_inr, left_inr, map_one, mul_one, one_mul, right_inr, hW,
      (exists_first h (by omega) v).1]
    refine permAut_pullU_eq R _ _ _ (fun a => ?_) _
    set e := (nestPerm (2 * n) n).symm a with he
    have hv : a.val = (nestPerm (2 * n) n e).val := by rw [he, Equiv.apply_symm_apply]
    rw [nestPerm_val le_rfl] at hv
    unfold firstPlaces evenPlaces
    split_ifs at hv ⊢ <;> first
      | rfl
      | omega
      | exact congrArg some (Fin.ext (by simp only [Plat.val_slot]; omega))
  have hrmid : (inr (nestPerm (2 * n) n) * W * inr (nestPerm (2 * n) n)⁻¹).right = τ := by
    rw [← hτ', hsplit]
    simp only [mul_right, right_inl, one_mul, mul_one]
  rw [hmid, hrmid]

end ClosedPlat

end StrandChord
