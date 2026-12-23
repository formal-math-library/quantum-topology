/-
The trace of a C*-planar algebra is positive definite.
-/
import Canon.Lemmas.PlanarAlgebra.RightLeftPositive
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The trace of a C*-planar algebra is positive definite

In a C*-planar algebra the value of the closure of `y* y` vanishes only if `y` presents zero
(`PlanarAlgebraB.Presentation.IsCStar.toFun_eq_zero_of_closureValue_eq_zero`), on either side
(`PlanarAlgebraB.Presentation.IsCStar.toFun_eq_zero_of_closureLeft_eq_zero`), whether or not it
is spherical.
The closure of `y* x` is a positive Hermitian form, so an element `x` of length zero is
orthogonal to everything by the inequality of Cauchy and Schwarz; every annular tangle without
outer end points acts as the pairing with a fixed tangle, after strings have been added on
both sides, which keeps the length zero; and a non-degenerate presentation is zero on the
elements that all these annular tangles kill.
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-! ### Adjoints of tangles -/

section Star

variable [∀ k, Star (L k)]

/-- The adjoint reverses stacking. -/
theorem TangleB.star_mul {s : Bool} {k : ℕ} (T T' : TangleB L s k k) :
    (T * T').star = T'.star * T.star := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨w', hw'⟩ := T'
  exact congrArg (Quot.mk _) (Subtype.ext (starWord_append w w'))

/-- The adjoint commutes with closing the last string around the right. -/
theorem TangleB.star_closeRight {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) :
    T.closeRight.star = T.star.closeRight := by
  obtain ⟨w, hw⟩ := T
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show starWord (Slice.cap a :: (w ++ [Slice.cup b])) = Slice.cap b :: (starWord w ++ [Slice.cup a])
  rw [starWord_cons, starWord_append]
  rfl

/-- The adjoint commutes with closing all strings around the right. -/
theorem TangleB.star_closure {s : Bool} (k : ℕ) (T : TangleB L s k k) :
    (TangleB.closure k T).star = TangleB.closure k T.star := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (TangleB.closure k T.closeRight).star = TangleB.closure k T.star.closeRight
    rw [ih, TangleB.star_closeRight]

end Star

section Involutive

variable [∀ k, InvolutiveStar (L k)]

/-- The adjoint of tangles is an involution. -/
theorem TangleB.star_star {s : Bool} {a b : ℕ} (T : TangleB L s a b) : T.star.star = T := by
  obtain ⟨w, hw⟩ := T
  exact congrArg (Quot.mk _) (Subtype.ext (starWord_involutive w))

variable {𝕜 : Type w} [RCLike 𝕜]

/-- The adjoint of combinations of tangles is conjugate linear. -/
theorem TangleB.starCombination_smul {s : Bool} {a b : ℕ} (c : 𝕜)
    (x : MonoidAlgebra 𝕜 (TangleB L s a b)) :
    TangleB.starCombination (c • x) = starRingEnd 𝕜 c • TangleB.starCombination x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, TangleB.starCombination_zero, smul_zero]
  | add f g hf hg =>
    rw [smul_add, TangleB.starCombination_add, hf, hg, TangleB.starCombination_add, smul_add]
  | single T d =>
    rw [MonoidAlgebra.smul_single, TangleB.starCombination_single, TangleB.starCombination_single,
      MonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, map_mul]

/-- The adjoint of combinations of tangles reverses products. -/
theorem TangleB.starCombination_mul {s : Bool} {k : ℕ} (x y : MonoidAlgebra 𝕜 (TangleB L s k k)) :
    TangleB.starCombination (x * y) = TangleB.starCombination y * TangleB.starCombination x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, TangleB.starCombination_zero, mul_zero]
  | add f g hf hg =>
    rw [add_mul, TangleB.starCombination_add, hf, hg, TangleB.starCombination_add, mul_add]
  | single T c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, TangleB.starCombination_zero, zero_mul]
    | add f g hf hg =>
      rw [mul_add, TangleB.starCombination_add, hf, hg, TangleB.starCombination_add, add_mul]
    | single T' d =>
      rw [MonoidAlgebra.single_mul_single, TangleB.starCombination_single,
        TangleB.starCombination_single, TangleB.starCombination_single,
        MonoidAlgebra.single_mul_single, TangleB.star_mul, map_mul, mul_comm]

/-- The adjoint of combinations of tangles is an involution. -/
theorem TangleB.starCombination_starCombination {s : Bool} {a b : ℕ}
    (x : MonoidAlgebra 𝕜 (TangleB L s a b)) :
    TangleB.starCombination (TangleB.starCombination x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [TangleB.starCombination_zero, TangleB.starCombination_zero]
  | add f g hf hg => rw [TangleB.starCombination_add, TangleB.starCombination_add, hf, hg]
  | single T c =>
    rw [TangleB.starCombination_single, TangleB.starCombination_single, TangleB.star_star,
      starRingEnd_self_apply]

/-- A map of tangles that commutes with the adjoints commutes with the adjoints of
combinations. -/
theorem TangleB.starCombination_mapDomain {s s' : Bool} {a b a' b' : ℕ}
    (f : TangleB L s a b → TangleB L s' a' b') (g : TangleB L s b a → TangleB L s' b' a')
    (hfg : ∀ T, (f T).star = g T.star) (x : MonoidAlgebra 𝕜 (TangleB L s a b)) :
    TangleB.starCombination (MonoidAlgebra.mapDomain f x) =
      MonoidAlgebra.mapDomain g (TangleB.starCombination x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [MonoidAlgebra.mapDomain_zero, TangleB.starCombination_zero, TangleB.starCombination_zero,
      MonoidAlgebra.mapDomain_zero]
  | add x y hx hy =>
    rw [MonoidAlgebra.mapDomain_add, TangleB.starCombination_add, hx, hy,
      TangleB.starCombination_add, MonoidAlgebra.mapDomain_add]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, TangleB.starCombination_single,
      TangleB.starCombination_single, MonoidAlgebra.mapDomain_single, hfg]

end Involutive

/-! ### Annular tangles without outer end points as closures -/

section Annular

/-- Every annular tangle without outer end points acts as a closure: the tangle is put on some
of a larger number of straight strings, the region on its left being unshaded, it is
multiplied by a fixed tangle, and all strings are closed around the right. -/
theorem AnnularTangle.exists_act_eq_closure_map_shift_mul {k : ℕ} (A : AnnularTangle L k 0) :
    ∃ (p r : ℕ) (W : TangleB L false (p + k + r) (p + k + r)), shade false p = false ∧
      ∀ (t : List (Slice L)) (ht : Valid false k t k)
        (h' : Valid false (p + k + r) (t.map (Slice.shift p)) (p + k + r)),
        A.act (TangleB.ofWord t ht) =
          TangleB.closure (p + k + r) (TangleB.ofWord (t.map (Slice.shift p)) h' * W) := by
  obtain ⟨u, v, p, c, hu, hpc, hp, hv, hA⟩ := A.exists_act_eq_context
  obtain ⟨r, rfl⟩ : ∃ r, c = p + k + r := ⟨c - (p + k), by omega⟩
  refine ⟨p, r, TangleB.ofWord (v ++ u) (hv.append hu), hp, fun t ht h' => ?_⟩
  obtain ⟨h'', e⟩ := hA t ht
  rw [e]
  have hY : Valid false (p + k + r) (t.map (Slice.shift p) ++ v) 0 := h'.append hv
  have key := TangleB.closure_comp_comm (TangleB.ofWord u hu)
    (TangleB.ofWord (t.map (Slice.shift p) ++ v) hY)
  refine Eq.trans ?_ (key.trans ?_)
  · exact TangleB.ofWord_congr (List.append_assoc _ _ _) _ _
  · exact congrArg (TangleB.closure _) (TangleB.ofWord_congr (List.append_assoc _ _ _) _ _)

/-- The closure of a tangle that has been put on some of a larger number of straight strings,
the region on its left being unshaded: the straight strings on its right become nested closed
loops on the right of the tangle, under its closing strings, and those on its left become
nested closed loops around the whole, which is the action of an annular tangle. -/
theorem TangleB.exists_closure_map_shift (p k r : ℕ) (hp : shade false p = false) :
    ∃ (D : AnnularTangle L 0 0) (N : TangleB L false k k),
      ∀ (t : List (Slice L)) (ht : Valid false k t k)
        (h' : Valid false (p + k + r) (t.map (Slice.shift p)) (p + k + r)),
        TangleB.closure (p + k + r) (TangleB.ofWord (t.map (Slice.shift p)) h') =
          D.act (TangleB.closure k (TangleB.ofWord t ht * N)) := by
  have hN : Valid (L := L) false k
      ((nestCaps r).map (Slice.shift k) ++ (nestCups r).map (Slice.shift k)) k := by
    have h1 := (valid_nestCaps (L := L) (shade false k) 0 r).shift (s := false) (i := k) 0
    have h2 := (valid_nestCups (L := L) (shade false k) 0 r).shift (s := false) (i := k) 0
    exact (h1.cast (by omega) rfl).append (h2.cast rfl (by omega))
  have hD : Valid (L := Holed L) false 0
      ((nestCaps p).map Slice.unholed ++ (p, Sum.inr ⟨0, none⟩) ::
        (nestCups p).map Slice.unholed) 0 ∧
      holes ((nestCaps (L := L) p).map Slice.unholed ++ (p, Sum.inr ⟨0, none⟩) ::
        (nestCups p).map Slice.unholed) = [0] := by
    constructor
    · refine (valid_nestCaps false 0 p).map_unholed.append
        ⟨⟨show p + 0 ≤ 0 + (p + p) by omega, hp⟩, ?_⟩
      exact (valid_nestCups false 0 p).map_unholed
    · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  refine ⟨AnnularTangle.ofWord _ hD, TangleB.ofWord _ hN, fun t ht h' => ?_⟩
  have hfill : ∀ z : List (Slice L), fill z ((nestCaps p).map Slice.unholed ++
      (p, Sum.inr ⟨0, none⟩) :: (nestCups p).map Slice.unholed) =
      nestCaps p ++ z.map (Slice.shift p) ++ nestCups p := by
    intro z
    rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.append_assoc]
    rfl
  have e1 : TangleB.ofWord t ht * TangleB.ofWord _ hN = TangleB.ofWord (t ++
      ((nestCaps r).map (Slice.shift k) ++ (nestCups r).map (Slice.shift k))) (ht.append hN) :=
    rfl
  rw [e1, TangleB.closure_ofWord_eq, TangleB.closure_ofWord_eq, AnnularTangle.act_ofWord]
  have hR := Valid.fill (valid_nestCaps_append_nestCups (ht.append hN)) hD.1
    fun _ hn => List.mem_singleton.1 (hD.2 ▸ hn)
  have e₁ : fill (nestCaps k ++ (t ++ ((nestCaps r).map (Slice.shift k) ++
      (nestCups r).map (Slice.shift k)) ++ nestCups k))
      ((nestCaps p).map Slice.unholed ++ (p, Sum.inr ⟨0, none⟩) ::
        (nestCups p).map Slice.unholed) =
      (nestCaps p ++ (nestCaps k).map (Slice.shift p)) ++
        (t.map (Slice.shift p) ++ (nestCaps r).map (Slice.shift (p + k))) ++
        ((nestCups r).map (Slice.shift (p + k)) ++ ((nestCups k).map (Slice.shift p) ++
          nestCups p)) := by
    rw [hfill]
    simp only [List.map_append, map_shift_map_shift, List.append_assoc]
  have h₁ := IsotopicB.interchange t ht (nestCaps r) p (p + k) (p + k) rfl rfl
    (nestCaps p ++ (nestCaps k).map (Slice.shift p))
    ((nestCups r).map (Slice.shift (p + k)) ++ ((nestCups k).map (Slice.shift p) ++ nestCups p))
    (e₁ ▸ hR)
  have e₂ : (nestCaps p ++ (nestCaps k).map (Slice.shift p)) ++
        ((nestCaps r).map (Slice.shift (p + k)) ++ t.map (Slice.shift p)) ++
        ((nestCups r).map (Slice.shift (p + k)) ++ ((nestCups k).map (Slice.shift p) ++
          nestCups p)) =
      nestCaps (p + k + r) ++ (t.map (Slice.shift p) ++ nestCups (p + k + r)) := by
    simp only [nestCaps_add, nestCups_add, List.append_assoc]
  rw [e₂] at h₁
  exact (h₁.ofWord_eq (e₁ ▸ hR) _).symm.trans (TangleB.ofWord_congr e₁.symm _ _)

end Annular

/-! ### The closure form of a C*-planar algebra -/

namespace Presentation

section CStar

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- In a C*-planar algebra the value of the closure of the adjoint of a combination of tangles
is the conjugate of the value of its closure. -/
theorem IsCStar.closureValue_starCombination {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (n : ℕ) (z : MonoidAlgebra 𝕜 (TangleB L false n n)) :
    Φ.closureValue n (TangleB.starCombination z) = starRingEnd 𝕜 (Φ.closureValue n z) := by
  refine partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hc.1) _ _ ?_
  rw [← TangleB.starCombination_mapDomain (TangleB.closure n) (TangleB.closure n)
    (TangleB.star_closure n), hc.2.2.2.1 0, IsPlanar.toFun_mapDomain_closure hc.1,
    ← algebraMap_star_comm]
  rfl

/-- The inequality of Cauchy and Schwarz for the closure form of a C*-planar algebra:
a combination of tangles of length zero is orthogonal to every combination. -/
theorem IsCStar.closureValue_star_mul_eq_zero {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (n : ℕ) (x y : MonoidAlgebra 𝕜 (TangleB L false n n))
    (hx : Φ.closureValue n (TangleB.starCombination x * x) = 0) :
    Φ.closureValue n (TangleB.starCombination x * y) = 0 := by
  let c : PreInnerProductSpace.Core 𝕜 (MonoidAlgebra 𝕜 (TangleB L false n n)) :=
    { inner := fun a b => Φ.closureValue n (TangleB.starCombination a * b)
      conj_inner_symm := fun a b => by
        show starRingEnd 𝕜 (Φ.closureValue n (TangleB.starCombination b * a)) =
          Φ.closureValue n (TangleB.starCombination a * b)
        rw [← IsCStar.closureValue_starCombination hc, TangleB.starCombination_mul,
          TangleB.starCombination_starCombination]
      re_inner_nonneg := fun a => by
        obtain ⟨r, hr, e⟩ := IsCStar.closureValue_star_mul_self hc n a
        show 0 ≤ RCLike.re (Φ.closureValue n (TangleB.starCombination a * a))
        rw [e, RCLike.ofReal_re]
        exact hr
      add_left := fun a b d => by
        show Φ.closureValue n (TangleB.starCombination (a + b) * d) =
          Φ.closureValue n (TangleB.starCombination a * d) +
            Φ.closureValue n (TangleB.starCombination b * d)
        rw [TangleB.starCombination_add, add_mul, IsPlanar.closureValue_add hc.1]
      smul_left := fun a b r => by
        show Φ.closureValue n (TangleB.starCombination (r • a) * b) =
          starRingEnd 𝕜 r * Φ.closureValue n (TangleB.starCombination a * b)
        rw [TangleB.starCombination_smul, smul_mul_assoc, IsPlanar.closureValue_smul hc.1] }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le 𝕜 _ _ _ _ c x y
  have h1 : @inner 𝕜 _ c.toInner x x = 0 := hx
  have h2 := @InnerProductSpace.Core.norm_inner_symm 𝕜 _ _ _ _ c y x
  have h3 : ‖Φ.closureValue n (TangleB.starCombination x * y)‖ *
      ‖Φ.closureValue n (TangleB.starCombination x * y)‖ ≤ 0 := by
    have h4 : ‖@inner 𝕜 _ c.toInner x y‖ * ‖@inner 𝕜 _ c.toInner x y‖ ≤ 0 := by
      rw [h2] at h
      refine h.trans (le_of_eq ?_)
      show RCLike.re (@inner 𝕜 _ c.toInner x x) * _ = 0
      rw [h1, map_zero, zero_mul]
    exact h4
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm h3 (mul_self_nonneg _)))

omit [∀ k, StarRing (P k)] [∀ k, StarModule 𝕜 (P k)] in
/-- The adjoint of a combination of tangles of length zero has length zero. -/
theorem closureValue_mul_star_self_eq_zero (Φ : Presentation 𝕜 L P incl)
    (n : ℕ) (x : MonoidAlgebra 𝕜 (TangleB L false n n))
    (hx : Φ.closureValue n (TangleB.starCombination x * x) = 0) :
    Φ.closureValue n (TangleB.starCombination (TangleB.starCombination x) *
      TangleB.starCombination x) = 0 := by
  rw [TangleB.starCombination_starCombination, closureValue_mul_comm]
  exact hx

/-- In a C*-planar algebra the closure of a combination of tangles of length zero
times any combination has the value zero. -/
theorem IsCStar.closureValue_mul_eq_zero {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (n : ℕ) (x y : MonoidAlgebra 𝕜 (TangleB L false n n))
    (hx : Φ.closureValue n (TangleB.starCombination x * x) = 0) :
    Φ.closureValue n (x * y) = 0 := by
  have h := IsCStar.closureValue_star_mul_eq_zero hc n (TangleB.starCombination x) y
    (closureValue_mul_star_self_eq_zero Φ n x hx)
  rwa [TangleB.starCombination_starCombination] at h

/-- **The closure form of a C*-planar algebra is positive definite**: a combination of
tangles presents zero as soon as the closure of its adjoint times itself has the value zero. -/
theorem IsCStar.toFun_eq_zero_of_closureValue_eq_zero {Φ : Presentation 𝕜 L P incl}
    (hc : Φ.IsCStar) (k : ℕ) (x : MonoidAlgebra 𝕜 (TangleB L false k k))
    (hx : Φ.closureValue k (TangleB.starCombination x * x) = 0) : Φ.toFun k x = 0 := by
  refine hc.2.2.1 k x fun A => ?_
  obtain ⟨p, r, W, hp, hA⟩ := A.exists_act_eq_closure_map_shift_mul
  have hn : p + k ≤ p + k + r := Nat.le_add_right _ _
  obtain ⟨B, hB⟩ := AnnularTangle.exists_act_eq_map_shift (L := L) hp hn
  obtain ⟨D, N, hD⟩ := TangleB.exists_closure_map_shift (L := L) p k r hp
  have hBmul : ∀ T T' : TangleB L false k k, B.act (T * T') = B.act T * B.act T' := by
    intro T T'
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    obtain ⟨t', ht', rfl⟩ := T'.exists_ofWord
    have e : TangleB.ofWord t ht * TangleB.ofWord t' ht' =
        TangleB.ofWord (t ++ t') (ht.append ht') := rfl
    rw [e, hB, hB, hB]
    exact TangleB.ofWord_congr List.map_append _ _
  have hBstar : ∀ T : TangleB L false k k, (B.act T).star = B.act T.star := by
    intro T
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    have e : (TangleB.ofWord t ht).star = TangleB.ofWord (starWord t) ht.star := rfl
    rw [e, hB, hB]
    exact TangleB.ofWord_congr (starWord_map_shift p t) _ _
  have hA' : ∀ T : TangleB L false k k,
      A.act T = TangleB.closure (p + k + r) (B.act T * W) := by
    intro T
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    rw [hA t ht (valid_map_shift hp hn ht), hB]
  have hD' : ∀ T : TangleB L false k k,
      TangleB.closure (p + k + r) (B.act T) = D.act (TangleB.closure k (T * N)) := by
    intro T
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    rw [hB]
    exact hD t ht _
  have h1 : MonoidAlgebra.mapDomain A.act x =
      MonoidAlgebra.mapDomain (TangleB.closure (p + k + r))
        (MonoidAlgebra.mapDomain B.act x * MonoidAlgebra.single W 1) := by
    clear hx
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [MonoidAlgebra.mapDomain_zero, zero_mul]
    | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, add_mul, hf, hg]
    | single T c =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.mapDomain_single, mul_one, hA']
  have h2 : ∀ z : MonoidAlgebra 𝕜 (TangleB L false k k),
      MonoidAlgebra.mapDomain (TangleB.closure (p + k + r)) (MonoidAlgebra.mapDomain B.act z) =
        MonoidAlgebra.mapDomain D.act (MonoidAlgebra.mapDomain (TangleB.closure k)
          (z * MonoidAlgebra.single N 1)) := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp only [MonoidAlgebra.mapDomain_zero, zero_mul]
    | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, add_mul, hf, hg]
    | single T c =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.mapDomain_single, mul_one, hD']
  have h3 : TangleB.starCombination (MonoidAlgebra.mapDomain B.act x) *
      MonoidAlgebra.mapDomain B.act x =
      MonoidAlgebra.mapDomain B.act (TangleB.starCombination x * x) := by
    rw [TangleB.starCombination_mapDomain B.act B.act hBstar]
    exact (MonoidAlgebra.mapDomain_mul (⟨B.act, hBmul⟩ : TangleB L false k k →ₙ* _) _ _).symm
  have h4 : Φ.closureValue k (TangleB.starCombination x * x * MonoidAlgebra.single N 1) = 0 := by
    rw [mul_assoc]
    exact IsCStar.closureValue_star_mul_eq_zero hc k x _ hx
  have h5 : Φ.toFun 0 (MonoidAlgebra.mapDomain (TangleB.closure k)
      (TangleB.starCombination x * x * MonoidAlgebra.single N 1)) = 0 := by
    rw [IsPlanar.toFun_mapDomain_closure hc.1, h4, map_zero]
  have h6 : Φ.closureValue (p + k + r)
      (MonoidAlgebra.mapDomain B.act (TangleB.starCombination x * x)) = 0 :=
    IsPlanar.closureValue_eq_zero hc.1 _ _ (by rw [h2]; exact Φ.annular 0 0 D _ h5)
  have h7 : Φ.closureValue (p + k + r)
      (MonoidAlgebra.mapDomain B.act x * MonoidAlgebra.single W 1) = 0 :=
    IsCStar.closureValue_mul_eq_zero hc _ _ _ (by rw [h3]; exact h6)
  rw [h1, IsPlanar.toFun_mapDomain_closure hc.1, h7, map_zero]

/-! ### The normalised trace of a C*-planar algebra -/

/-- The normalised trace of a C*-planar algebra takes adjoints to conjugates. -/
theorem IsCStar.trace_star {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (k : ℕ) (a : P k) : Φ.trace k (star a) = starRingEnd 𝕜 (Φ.trace k a) := by
  obtain ⟨δ, -, hδ⟩ := IsCStar.loopParameter_pos hc false
  obtain ⟨y, rfl⟩ := Φ.surjective k a
  rw [← hc.2.2.2.1 k y, trace_toFun_eq_closureValue, trace_toFun_eq_closureValue,
    IsCStar.closureValue_starCombination hc, map_mul, map_pow, map_inv₀, hδ, RCLike.conj_ofReal]

/-- The normalised trace of a C*-planar algebra is positive: the trace of the adjoint of an
element times the element is a non-negative real number. -/
theorem IsCStar.trace_star_mul_self {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (k : ℕ) (a : P k) :
    ∃ r : ℝ, 0 ≤ r ∧ Φ.trace k (star a * a) = (r : 𝕜) := by
  obtain ⟨δ, hδ0, hδ⟩ := IsCStar.loopParameter_pos hc false
  obtain ⟨y, rfl⟩ := Φ.surjective k a
  obtain ⟨r, hr, e⟩ := IsCStar.closureValue_star_mul_self hc k y
  refine ⟨δ⁻¹ ^ k * r, mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ0.le) k) hr, ?_⟩
  rw [← hc.2.2.2.1 k y, ← map_mul, trace_toFun_eq_closureValue, e, hδ]
  push_cast
  rfl

/-- **The normalised trace of a C*-planar algebra is positive definite**: an element is zero as
soon as the trace of its adjoint times itself is zero. -/
theorem IsCStar.eq_zero_of_trace_star_mul_self {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (k : ℕ) (a : P k) (h : Φ.trace k (star a * a) = 0) : a = 0 := by
  obtain ⟨y, rfl⟩ := Φ.surjective k a
  rw [← hc.2.2.2.1 k y, ← map_mul, trace_toFun_eq_closureValue] at h
  have h0 := pow_ne_zero k (inv_ne_zero (IsPlanar.loopParameter_ne_zero hc.1 false))
  exact IsCStar.toFun_eq_zero_of_closureValue_eq_zero hc k y
    ((mul_eq_zero.mp h).resolve_left h0)

/-! ### The closure around the left -/

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule 𝕜 (P k)] in
/-- On an odd number of strings, one more straight string on the right of a combination of
tangles becomes, in the closure around the left, a loop around everything. -/
theorem IsPlanar.partitionFunction_closureLeft_addStrand {Φ : Presentation 𝕜 L P incl}
    (hΦ : Φ.IsPlanar) (k : ℕ) (hk : shade false k = true)
    (z : MonoidAlgebra 𝕜 (TangleB L false k k)) :
    Φ.partitionFunction (shade false (k + 1)) (MonoidAlgebra.mapDomain (TangleB.closureLeft (k + 1))
        (MonoidAlgebra.mapDomain TangleB.addStrand z)) =
      Φ.partitionFunction (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k) z) *
        Φ.loopParameter false := by
  have hk' : shade false (k + 1) = false := by
    show (!shade false k) = false
    rw [hk, Bool.not_true]
  induction z using MonoidAlgebra.induction_linear with
  | zero =>
    have h0 : ∀ s, Φ.partitionFunction s (0 : MonoidAlgebra 𝕜 (TangleB L s 0 0)) = 0 := by
      intro s
      have h1 := IsPlanar.partitionFunction_smul hΦ s (0 : 𝕜)
        (0 : MonoidAlgebra 𝕜 (TangleB L s 0 0))
      rwa [zero_smul, zero_mul] at h1
    simp only [MonoidAlgebra.mapDomain_zero, h0, zero_mul]
  | add f g hf hg =>
    simp only [MonoidAlgebra.mapDomain_add, IsPlanar.partitionFunction_add hΦ, add_mul, hf, hg]
  | single T c =>
    have e : ∀ {G : Type u} [MulOneClass G] (g : G) (a : 𝕜),
        MonoidAlgebra.single g a = a • MonoidAlgebra.of 𝕜 G g := fun g a => by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    simp only [MonoidAlgebra.mapDomain_single]
    rw [e (TangleB.closureLeft (k + 1) T.addStrand), e (TangleB.closureLeft k T),
      IsPlanar.partitionFunction_smul hΦ, IsPlanar.partitionFunction_smul hΦ, mul_assoc]
    congr 1
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    obtain ⟨h1, e1⟩ : ∃ h : Valid (shade false (k + 1)) 0
        (nestCaps (k + 1) ++ (t.map (Slice.shift (k + 1)) ++ nestCups (k + 1))) 0,
        TangleB.closureLeft (k + 1) (TangleB.ofWord t ht).addStrand = TangleB.ofWord _ h :=
      ⟨_, rfl⟩
    obtain ⟨h2, e2⟩ : ∃ h : Valid (shade false k) 0
        (nestCaps k ++ (t.map (Slice.shift k) ++ nestCups k)) 0,
        TangleB.closureLeft k (TangleB.ofWord t ht) = TangleB.ofWord _ h :=
      ⟨_, rfl⟩
    rw [e1, e2]
    have ew : nestCaps (k + 1) ++ (t.map (Slice.shift (k + 1)) ++ nestCups (k + 1)) =
        [Slice.cap 0] ++ (nestCaps k ++ (t.map (Slice.shift k) ++ nestCups k)).map (Slice.shift 1) ++
          [Slice.cup 0] := by
      rw [Nat.add_comm k 1, nestCaps_add, nestCups_add]
      simp only [List.map_append, map_shift_map_shift, List.append_assoc]
      rfl
    rw [partitionFunction_ofWord_congr Φ hk' (IsotopicB.refl _ _ _ _) h1 (hk' ▸ h1)]
    refine partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) _ _ ?_
    have hloop := IsPlanar.toFun_zero hΦ
      (MonoidAlgebra.of 𝕜 _ (TangleB.closeRight (1 : TangleB L false 1 1)))
    have hcap : Valid (L := L) false 0 [Slice.cap 0] 2 := ⟨Nat.le_refl 0, rfl⟩
    have hcup : Valid (L := L) false 2 [Slice.cup 0] 0 := ⟨Nat.le_refl 2, rfl⟩
    rw [TangleB.ofWord_congr ew _ (ew ▸ (hk' ▸ h1)),
      IsPlanar.toFun_ofWord_network hΦ (show shade false 1 = shade false k from hk.symm) hcap hcup
        (by omega) h2, map_mul, ← Algebra.smul_def]
    exact congrArg _ hloop

/-- The adjoint of `y` times `y`, with one more straight string on the right. -/
theorem starCombination_mapDomain_addStrand_mul (k : ℕ)
    (x y : MonoidAlgebra 𝕜 (TangleB L false k k)) :
    TangleB.starCombination (MonoidAlgebra.mapDomain TangleB.addStrand x) *
        MonoidAlgebra.mapDomain TangleB.addStrand y =
      MonoidAlgebra.mapDomain TangleB.addStrand (TangleB.starCombination x * y) := by
  have hmul : ∀ T T' : TangleB L false k k,
      (T * T').addStrand = T.addStrand * T'.addStrand := by
    intro T T'
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    obtain ⟨t', ht', rfl⟩ := T'.exists_ofWord
    rfl
  have hstar : ∀ T : TangleB L false k k, T.addStrand.star = T.star.addStrand := by
    intro T
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    rfl
  rw [TangleB.starCombination_mapDomain TangleB.addStrand TangleB.addStrand hstar]
  exact (MonoidAlgebra.mapDomain_mul (⟨TangleB.addStrand, hmul⟩ : TangleB L false k k →ₙ* _) _ _).symm

/-- **The left form of a C*-planar algebra is positive definite**: a combination of tangles
presents zero as soon as the closure around the left of its adjoint times itself has the value
zero. -/
theorem IsCStar.toFun_eq_zero_of_closureLeft_eq_zero {Φ : Presentation 𝕜 L P incl}
    (hc : Φ.IsCStar) (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k))
    (hy : Φ.partitionFunction (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k)
      (TangleB.starCombination y * y)) = 0) : Φ.toFun k y = 0 := by
  have even : ∀ (n : ℕ) (z : MonoidAlgebra 𝕜 (TangleB L false n n)), shade false n = false →
      Φ.partitionFunction (shade false n) (MonoidAlgebra.mapDomain (TangleB.closureLeft n)
        (TangleB.starCombination z * z)) = 0 → Φ.toFun n z = 0 := by
    intro n z hn hz
    obtain ⟨A, B, hBA, hA⟩ := IsPlanar.exists_act_left hc.1 n hn
    have h0 : Φ.toFun (n + n) (TangleB.starCombination (MonoidAlgebra.mapDomain A.act z) *
        MonoidAlgebra.mapDomain A.act z) = 0 := by rw [hA, hz, zero_smul]
    have h1 : Φ.closureValue (n + n) (TangleB.starCombination (MonoidAlgebra.mapDomain A.act z) *
        MonoidAlgebra.mapDomain A.act z) = 0 :=
      IsPlanar.closureValue_eq_zero hc.1 _ _ (Φ.toFun_mapDomain_closure_eq_zero _ _ h0)
    have h2 := Φ.annular _ _ B _ (IsCStar.toFun_eq_zero_of_closureValue_eq_zero hc _ _ h1)
    have e : MonoidAlgebra.mapDomain B.act (MonoidAlgebra.mapDomain A.act z) = z := by
      clear hz h0 h1 h2
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp only [MonoidAlgebra.mapDomain_zero]
      | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, hf, hg]
      | single T c => rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, hBA]
    rwa [e] at h2
  cases hk : shade false k with
  | false => exact even k y hk hy
  | true =>
    have hk' : shade false (k + 1) = false := by
      show (!shade false k) = false
      rw [hk, Bool.not_true]
    have h1 := even (k + 1) (MonoidAlgebra.mapDomain TangleB.addStrand y) hk' (by
      rw [starCombination_mapDomain_addStrand_mul,
        IsPlanar.partitionFunction_closureLeft_addStrand hc.1 k hk, hy, zero_mul])
    rw [toFun_mapDomain_addStrand] at h1
    exact Φ.incl_injective k (h1.trans (map_zero _).symm)

omit [∀ k, StarRing (P k)] [∀ k, StarModule 𝕜 (P k)] in
/-- Conversely, in a planar algebra the closure around the left of the adjoint of a combination
of tangles times that combination has a non-negative real value when all such closures around
the right have. -/
theorem IsPlanar.closureLeft_star_mul_self_nonneg {Φ : Presentation 𝕜 L P incl}
    (hΦ : Φ.IsPlanar)
    (h : ∀ (n : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false n n)),
      ∃ r : ℝ, 0 ≤ r ∧ Φ.closureValue n (TangleB.starCombination y * y) = (r : 𝕜))
    (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)) :
    ∃ r : ℝ, 0 ≤ r ∧ Φ.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
        (r : 𝕜) := by
  have e1 : ∀ k, TangleB.starCombination (1 : MonoidAlgebra 𝕜 (TangleB L false k k)) = 1 := by
    intro k
    rw [MonoidAlgebra.one_def, TangleB.starCombination_single, map_one]
    rfl
  have pos : ∀ (t : Bool) (r : ℝ), 0 ≤ r → Φ.loopParameter t = (r : 𝕜) →
      ∃ r : ℝ, 0 < r ∧ Φ.loopParameter t = (r : 𝕜) := fun t r hr e =>
    ⟨r, lt_of_le_of_ne hr fun h => IsPlanar.loopParameter_ne_zero hΦ t
      (by rw [e, ← h, RCLike.ofReal_zero]), e⟩
  have hF : ∃ r : ℝ, 0 < r ∧ Φ.loopParameter false = (r : 𝕜) := by
    obtain ⟨r, hr, e⟩ := h 1 1
    rw [e1, one_mul, IsPlanar.closureValue_one hΦ, Finset.prod_range_one] at e
    exact pos false r hr e
  have hl : ∀ s, ∃ r : ℝ, 0 < r ∧ Φ.loopParameter s = (r : 𝕜) := by
    intro s
    cases s with
    | false => exact hF
    | true =>
      obtain ⟨r₁, hr₁, e₁⟩ := hF
      obtain ⟨r, hr, e⟩ := h 2 1
      rw [e1, one_mul, IsPlanar.closureValue_one hΦ, Finset.prod_range_succ,
        Finset.prod_range_one] at e
      have h3 : Φ.loopParameter false * Φ.loopParameter true = (r : 𝕜) := e
      refine pos true (r / r₁) (div_nonneg hr hr₁.le) ?_
      rw [RCLike.ofReal_div, ← h3, e₁, mul_div_cancel_left₀ _ (RCLike.ofReal_ne_zero.2 hr₁.ne')]
  have even : ∀ (n : ℕ) (z : MonoidAlgebra 𝕜 (TangleB L false n n)), shade false n = false →
      ∃ r : ℝ, 0 ≤ r ∧ Φ.partitionFunction (shade false n)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft n) (TangleB.starCombination z * z)) =
          (r : 𝕜) := by
    intro n z hn
    obtain ⟨A, -, -, hA⟩ := IsPlanar.exists_act_left hΦ n hn
    obtain ⟨c, hc0, ec⟩ := IsPlanar.closureValue_one_pos hΦ hl n
    obtain ⟨r, hr, e⟩ := h (n + n) (MonoidAlgebra.mapDomain A.act z)
    have e2 : Φ.closureValue (n + n) (TangleB.starCombination (MonoidAlgebra.mapDomain A.act z) *
        MonoidAlgebra.mapDomain A.act z) = Φ.closureValue (n + n)
        (Φ.partitionFunction (shade false n) (MonoidAlgebra.mapDomain (TangleB.closureLeft n)
          (TangleB.starCombination z * z)) • MonoidAlgebra.of 𝕜 _ (TangleB.nestCupsCaps n)) :=
      Φ.partitionFunction_closure_congr _ (by rw [hA, map_smul])
    rw [e2, IsPlanar.closureValue_smul hΦ, closureValue_nestCupsCaps, ec] at e
    refine ⟨r / c, div_nonneg hr hc0.le, ?_⟩
    rw [RCLike.ofReal_div, ← e, mul_div_assoc, div_self (RCLike.ofReal_ne_zero.2 hc0.ne'), mul_one]
  rcases Bool.eq_false_or_eq_true (shade false k) with hk | hk
  · have hk' : shade false (k + 1) = false := by
      show (!shade false k) = false
      rw [hk, Bool.not_true]
    obtain ⟨r, hr, e⟩ := even (k + 1) (MonoidAlgebra.mapDomain TangleB.addStrand y) hk'
    obtain ⟨δ, hδ0, hδ⟩ := hF
    rw [starCombination_mapDomain_addStrand_mul,
      IsPlanar.partitionFunction_closureLeft_addStrand hΦ k hk, hδ] at e
    refine ⟨r / δ, div_nonneg hr hδ0.le, ?_⟩
    rw [RCLike.ofReal_div, ← e, mul_div_assoc, div_self (RCLike.ofReal_ne_zero.2 hδ0.ne'), mul_one]
  · exact even k y hk

end CStar

end Presentation

end PlanarAlgebraB
