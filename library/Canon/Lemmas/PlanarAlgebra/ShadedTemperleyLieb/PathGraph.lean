/-
The principal graphs of the Temperley–Lieb planar algebras at a loop value at least two.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.PathPrincipalGraph
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Subfactor
import Canon.Lemmas.PlanarAlgebra.TemperleyLiebBend
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# The principal graph of Temperley–Lieb boxes

Let a subfactor planar algebra be computed in the calculus of Temperley–Lieb boxes, with every
box of each colour occurring.  Its algebra `P (+, n)` is then the Temperley–Lieb algebra, the
ideal of the Jones projection is the kernel of the coefficient of the identity diagram, and the
Jones–Wenzl idempotent absorbs all elements, so the principal graph is the one-sided infinite
path.  This applies to the Temperley–Lieb planar algebra at a loop value at least two and to its
dual.

## Main results

* `ShadedPlanar.BoxModel.isomorphic_dynkinAInfty`: the general statement.
* `ShadedPlanar.boxModel_temperleyLieb`, `ShadedPlanar.boxModel_dual_temperleyLieb`: the two
  examples.
-/

noncomputable section

namespace ShadedPlanar

open TemperleyLiebB PlanarEmbedding

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- Operations computed in the calculus of Temperley–Lieb boxes at the loop value `δ`, through
linear embeddings `e` onto all boxes of every colour. -/
structure BoxModel (O : Operations P) (δ : ℝ) (e : ∀ c, P c →ₗ[ℂ] Boxes) : Prop where
  injective : ∀ c, Function.Injective (e c)
  range_eq : ∀ c, LinearMap.range (e c) = LinearMap.range (boxEmb (2 * c.2))
  act_eq : ∀ {κ : Type} {Z : κ → Colour} {Y : Colour} (T : Picture Z Y) (z : ∀ i, P (Z i)),
    e Y (O.act T z) = (starCalculus δ).eval (c := fun i => (Z i).1) (s := Y.1)
      (fun i => e (Z i) (z i)) T.word ((starCalculus δ).unit Y.1)

namespace BoxModel

variable {δ : ℝ}

/-- At a loop value at least two the values of the Chebyshev polynomials are units. -/
theorem isUnit_eval_S (hδ : 2 ≤ δ) (j : ℕ) :
    IsUnit ((Polynomial.Chebyshev.S ℂ j).eval (δ : ℂ)) := by
  rw [← Polynomial.Chebyshev.map_S Complex.ofRealHom, ← Complex.ofRealHom_eq_coe,
    Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
  exact IsUnit.mk0 _ (Complex.ofReal_ne_zero.2 (eval_S_pos_of_two_le hδ j).ne')

variable {O : Operations P} {e : ∀ c, P c →ₗ[ℂ] Boxes} (M : BoxModel O δ e) {n : ℕ}

include M

/-- The image of an element has the points of its colour. -/
theorem mem (x : P (false, n)) : e (false, n) x ∈ (starCalculus δ).gr false (n + n) := by
  show _ ∈ LinearMap.range (boxEmb (n + n))
  rw [← two_mul, ← M.range_eq (false, n)]
  exact LinearMap.mem_range_self _ x

/-- `P (+, n)` is the Temperley–Lieb algebra. -/
def toTL (n : ℕ) : P (false, n) ≃ₗ[ℂ] TL ℂ (δ : ℂ) n :=
  ((LinearEquiv.ofInjective (e (false, n)) (M.injective _)).trans
    (LinearEquiv.ofEq _ _ ((M.range_eq (false, n)).trans
      (show LinearMap.range (boxEmb (2 * n)) = LinearMap.range (bendBox n) by
        rw [range_bendBox, two_mul])))).trans
    (LinearEquiv.ofInjective (bendBox n) bendBox_injective).symm

/-- The bent image of an element is its box. -/
theorem bendBox_toTL (x : P (false, n)) :
    bendBox n (show Diagram n n →₀ ℂ from M.toTL n x) = e (false, n) x :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (bendBox n) bendBox_injective).apply_symm_apply
      (LinearEquiv.ofEq _ _ ((M.range_eq (false, n)).trans
        (show LinearMap.range (boxEmb (2 * n)) = LinearMap.range (bendBox n) by
          rw [range_bendBox, two_mul]))
        (LinearEquiv.ofInjective (e (false, n)) (M.injective _) x)))

/-- An element of the Temperley–Lieb algebra is recognised by its bent box. -/
theorem toTL_eq {x : P (false, n)} {a : TL ℂ (δ : ℂ) n}
    (h : e (false, n) x = bendBox n (show Diagram n n →₀ ℂ from a)) : M.toTL n x = a :=
  bendBox_injective ((M.bendBox_toTL x).trans h)

/-- Products go to products. -/
theorem toTL_mul (x y : P (false, n)) : M.toTL n (O.mul x y) = M.toTL n x * M.toTL n y := by
  refine M.toTL_eq ?_
  show _ = bendBox n (compose (δ : ℂ) (show Diagram n n →₀ ℂ from M.toTL n y)
    (show Diagram n n →₀ ℂ from M.toTL n x))
  rw [bendBox_mul (δ : ℂ) false, M.bendBox_toTL, M.bendBox_toTL, Operations.mul, M.act_eq]
  show (starCalculus δ).eval (c := fun _ : Bool => false) (s := false)
    (fun b => e (false, n) (bif b then y else x))
    (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n) _ = _
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons]
  refine ((starCalculus δ).eval_maxes (X := fun _ : Bool => ((false, n) : Colour))
    (x := fun b => e (false, n) (bif b then y else x)) n n _).trans ?_
  refine congrArg _ ?_
  show (starCalculus δ).ins (2 * n) (e (false, n) y)
    ((starCalculus δ).ins 0 (e (false, n) x) ((starCalculus δ).unit false)) = _
  rw [(starCalculus δ).ins_unit (M.mem x), two_mul]
  exact ((starCalculus δ).ins_zero_comm (M.mem x) (M.mem y) ⟨n, rfl⟩).symm

/-- The unit goes to the unit. -/
theorem toTL_unit (n : ℕ) : M.toTL n (O.unit false n) = 1 := by
  refine M.toTL_eq ?_
  show _ = bendBox n (Finsupp.single (Diagram.id n) 1)
  rw [bendBox_one (δ : ℂ) false, Operations.unit, M.act_eq]
  show (starCalculus δ).eval _ (mins 0 n) _ = _
  rw [(starCalculus δ).eval_mins le_rfl ((starCalculus δ).unit_mem false),
    PlanarEmbedding.shade_zero, (starCalculus δ).ins_unit ((starCalculus δ).idn_mem n)]
  rfl

/-- One more strand goes to one more strand. -/
theorem toTL_incl (x : P (false, n)) :
    M.toTL (n + 1) (O.incl x) = TL.addStrand ℂ (δ : ℂ) n (M.toTL n x) := by
  refine M.toTL_eq ?_
  show _ = bendBox (n + 1) (tensorLin (show Diagram n n →₀ ℂ from M.toTL n x)
    (Finsupp.single (Diagram.id 1) 1))
  rw [bendBox_addStrand (δ : ℂ), M.bendBox_toTL, Operations.incl, M.act_eq]
  show (starCalculus δ).eval (c := fun _ : Unit => false) (s := false)
    (fun _ => e (false, n) x) [Slice.disc 0 (), Slice.min n] _ = _
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons, SliceCalculus.eval_nil]
  exact congrArg (boxCup (δ : ℂ) n) ((starCalculus δ).ins_unit (M.mem x))

/-- The cap and cup on the last strands go to the last generator. -/
theorem toTL_capCup (m : ℕ) (z : ∀ i, P (Empty.elim i)) :
    M.toTL (m + 2) (O.act (Picture.capCup false m) z) =
      TL.gen ℂ (δ : ℂ) m (Nat.lt_succ_self (m + 1)) := by
  refine M.toTL_eq ?_
  rw [TL.gen_eq, TL.basis_apply]
  show _ = bendBox (m + 2) (Finsupp.single (Diagram.cupCap m _) 1)
  rw [bendBox_gen (δ : ℂ) false, M.act_eq]
  show (starCalculus δ).eval _ (mins 0 m ++ [Slice.min m, Slice.min (m + 2)]) _ = _
  rw [SliceCalculus.eval_append, SliceCalculus.eval_cons, SliceCalculus.eval_cons,
    SliceCalculus.eval_nil, (starCalculus δ).eval_mins le_rfl ((starCalculus δ).unit_mem false),
    PlanarEmbedding.shade_zero, (starCalculus δ).ins_unit ((starCalculus δ).idn_mem m)]
  rfl

variable (h : IsSubfactor O δ)
include h

/-- The Jones projection goes to a multiple of the last generator. -/
theorem toTL_jonesProjection (m : ℕ) :
    M.toTL (m + 2) (O.jonesProjection m) =
      (δ : ℂ)⁻¹ • TL.gen ℂ (δ : ℂ) m (Nat.lt_succ_self (m + 1)) := by
  rw [Operations.jonesProjection, map_smul, O.loopParameter_of_isSubfactor h]
  exact congrArg _ (M.toTL_capCup m _)

/-- The ideal of the Jones projection consists of the elements without identity diagram. -/
theorem mem_basicIdeal_iff (hδ : 2 ≤ δ) (x : P (false, n)) :
    x ∈ O.basicIdeal n ↔ TL.eps ℂ (δ : ℂ) n (M.toTL n x) = 0 := by
  constructor
  · intro hx
    match n, x, hx with
    | 0, x, hx => rw [(Submodule.mem_bot ℂ).1 hx, map_zero, map_zero]
    | 1, x, hx => rw [(Submodule.mem_bot ℂ).1 hx, map_zero, map_zero]
    | m + 2, x, hx =>
      refine (Submodule.span_le (p := LinearMap.ker
        (TL.eps ℂ (δ : ℂ) (m + 2) ∘ₗ (M.toTL (m + 2)).toLinearMap)) |>.2 ?_) hx
      rintro _ ⟨a, b, rfl⟩
      simp [M.toTL_mul, M.toTL_jonesProjection h, TL.eps_mul, TL.eps_gen]
  · intro hx
    have hclosed : ∀ {a : P (false, n)} (y : P (false, n)), a ∈ O.basicIdeal n →
        O.mul y a ∈ O.basicIdeal n ∧ O.mul a y ∈ O.basicIdeal n :=
      fun y ha => mul_mem_basicIdeal h ha
    let J : TwoSidedIdeal (TL ℂ (δ : ℂ) n) := TwoSidedIdeal.mk'
      {t | (M.toTL n).symm t ∈ O.basicIdeal n}
      (by rw [Set.mem_ofPred_eq, map_zero]; exact Submodule.zero_mem _)
      (fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq, map_add]; exact Submodule.add_mem _ ha hb)
      (fun {a} ha => by rw [Set.mem_ofPred_eq, map_neg]; exact Submodule.neg_mem _ ha)
      (fun {a b} hb => by
        rw [Set.mem_ofPred_eq, show a * b = M.toTL n (O.mul ((M.toTL n).symm a) ((M.toTL n).symm b))
          by rw [M.toTL_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply],
          LinearEquiv.symm_apply_apply]
        exact (hclosed _ hb).1)
      (fun {a b} ha => by
        rw [Set.mem_ofPred_eq, show a * b = M.toTL n (O.mul ((M.toTL n).symm a) ((M.toTL n).symm b))
          by rw [M.toTL_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply],
          LinearEquiv.symm_apply_apply]
        exact (hclosed _ ha).2)
    have hJ : ∀ t, t ∈ J ↔ (M.toTL n).symm t ∈ O.basicIdeal n := fun t =>
      TwoSidedIdeal.mem_mk' _ _ _ _ _ _ t
    have hgen : ∀ (d i : ℕ) (hi : i + 1 < n), i + 2 + d = n →
        TL.gen ℂ (δ : ℂ) i hi ∈ J := by
      intro d
      induction d with
      | zero =>
        intro i hi e
        obtain rfl : n = i + 2 := by omega
        rw [hJ]
        have hmem : O.mul (O.mul (O.incl (O.unit false (i + 1))) (O.jonesProjection i))
            (O.incl (O.unit false (i + 1))) ∈ O.basicIdeal (i + 2) :=
          Submodule.subset_span ⟨_, _, rfl⟩
        have he : TL.gen ℂ (δ : ℂ) i hi = M.toTL (i + 2) ((δ : ℂ) •
            O.mul (O.mul (O.incl (O.unit false (i + 1))) (O.jonesProjection i))
              (O.incl (O.unit false (i + 1)))) := by
          rw [map_smul, M.toTL_mul, M.toTL_mul, M.toTL_incl, M.toTL_unit,
            M.toTL_jonesProjection h, TL.addStrand_one, one_mul, mul_one, smul_smul,
            mul_inv_cancel₀ (by exact_mod_cast h.pos_delta.ne'), one_smul]
        rw [he, LinearEquiv.symm_apply_apply]
        exact Submodule.smul_mem _ _ hmem
      | succ d ih =>
        intro i hi e
        rw [← TL.gen_mul_gen_mul_gen i (i + 1) hi (by omega) (Or.inl rfl)]
        exact J.mul_mem_right _ _ (J.mul_mem_left _ _ (ih (i + 1) (by omega) (by omega)))
    have hspan : jonesWenzl ℂ (δ : ℂ) n - 1 ∈ J :=
      TwoSidedIdeal.span_le.2 (by
        rintro _ ⟨i, hi, rfl⟩
        exact hgen (n - (i + 2)) i hi (by omega)) (jonesWenzl_sub_one_mem_span (δ : ℂ) n)
    have key := J.neg_mem (J.mul_mem_left (M.toTL n x) _ hspan)
    rw [mul_sub, mul_jonesWenzl (fun j _ => BoxModel.isUnit_eval_S hδ j), hx, zero_smul, zero_sub,
      neg_neg, mul_one, hJ, LinearEquiv.symm_apply_apply] at key
    exact key

/-- The Jones–Wenzl idempotents absorb all elements. -/
theorem absorbing (hδ : 2 ≤ δ) :
    Absorbing O (fun n => (M.toTL n).symm (jonesWenzl ℂ (δ : ℂ) n))
      (fun n => TL.eps ℂ (δ : ℂ) n ∘ₗ (M.toTL n).toLinearMap) where
  eps_self n := by simp [eps_jonesWenzl]
  self_mul n x := by
    refine (M.toTL n).injective ?_
    rw [M.toTL_mul, map_smul, LinearEquiv.apply_symm_apply,
      jonesWenzl_mul (fun j _ => BoxModel.isUnit_eval_S hδ j)]
    rfl
  mul_self' n x := by
    refine (M.toTL n).injective ?_
    rw [M.toTL_mul, map_smul, LinearEquiv.apply_symm_apply,
      mul_jonesWenzl (fun j _ => BoxModel.isUnit_eval_S hδ j)]
    rfl
  mem_ideal n x := M.mem_basicIdeal_iff h hδ x
  eps_incl n x := by
    show TL.eps ℂ (δ : ℂ) (n + 1) (M.toTL (n + 1) (O.incl x)) = _
    rw [M.toTL_incl, TL.eps_addStrand]
    rfl

/-- **The principal graph is the one-sided infinite path**, pointed at its end. -/
theorem isomorphic_dynkinAInfty (hδ : 2 ≤ δ) :
    PointedGraph.Isomorphic
      ⟨(Operations.principalGraph h).1.adj, (Operations.principalGraph h).1.adj_comm,
        (Operations.principalGraph h).2⟩ PointedGraph.dynkinAInfty :=
  (M.absorbing h hδ).isomorphic_dynkinAInfty h

end BoxModel

/-- The Temperley–Lieb planar algebra is computed in the calculus of boxes. -/
theorem boxModel_temperleyLieb (δ : ℝ) :
    BoxModel (temperleyLieb δ) δ fun c => boxEmb (2 * c.2) where
  injective _ := boxEmb_injective _
  range_eq _ := rfl
  act_eq T z := boxEmb_stackWord δ z T.word T.valid _

/-- The dual of the Temperley–Lieb planar algebra is computed in the calculus of boxes. -/
theorem boxModel_dual_temperleyLieb (δ : ℝ) :
    BoxModel (temperleyLieb δ).dual δ fun c => boxEmb (2 * c.flip.2) where
  injective _ := boxEmb_injective _
  range_eq _ := rfl
  act_eq T z := (boxEmb_stackWord δ z T.word T.flipShading.valid _).trans
    (eval_shading δ _ _ _ _ _ _ _)

end ShadedPlanar

end
