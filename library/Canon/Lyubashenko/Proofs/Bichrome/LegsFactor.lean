import Canon.Lyubashenko.Proofs.Bichrome.CutExpression

/-!
# Families that are dinatural in every pair of a line

A family on lines that is dinatural in the colour of each of some neighbouring pairs factors
through the word of legs of the coend on these pairs.  The expression of a cut word has the
value of the word.

## Main definitions

* `Lyubashenko.Bichrome.legsWord`: the word of the legs on pairs.
* `Lyubashenko.Bichrome.IsPairsDinatural`: dinaturality in every pair.

## Main results

* `Lyubashenko.Bichrome.exists_pullW_legsWord`: such a family factors through the legs.
* `Lyubashenko.Bichrome.evalPath_legsWord`: the value of the word of legs.
* `Lyubashenko.Bichrome.eval_cutExpression`: the morphism of the expression of a cut word.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [BraidedCategory C] [Canon.RibbonCategory C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}

variable (j) in
/-- The legs on the pairs of the colours after `l` and before `S`, the first pair first. -/
def legsWord : List C → List (TangleEnd C) → List (TangleEnd C) → List (Sl C)
  | [], _, _ => []
  | c :: cs, l, S => legS j l (redPairs cs ++ S) false c :: legsWord cs (l ++ [(F, true)]) S

omit [Preadditive C] in
theorem isPath_legsWord : ∀ (cs : List C) (l S : List (TangleEnd C)),
    IsPath (l ++ (redPairs cs ++ S)) (legsWord j cs l S)
      (l ++ (List.replicate cs.length (F, true) ++ S))
  | [], _, _ => rfl
  | c :: cs, l, S => ⟨by simp [legS, Slice.src, Generator.src, redPairs, pairLine], by
      simpa [legS, Slice.tgt, Generator.tgt, List.replicate_succ] using
        isPath_legsWord cs (l ++ [(F, true)]) S⟩

/-- The family is dinatural in the colour of each of `n` pairs between `l` and `S`. -/
def IsPairsDinatural (n : ℕ) (l S : List (TangleEnd C)) (K : Val C) : Prop :=
  ∀ (cs cs' : List C), cs.length + (cs'.length + 1) = n → ∀ ⦃A B : C⦄ (g : A ⟶ B),
    pullW [upS (l ++ redPairs cs ++ [(B, false)]) (redPairs cs' ++ S) g] K
        (l ++ redPairs cs ++ ((B, false) :: (A, true) :: (redPairs cs' ++ S))) =
      pullW [downS (l ++ redPairs cs) ((A, true) :: (redPairs cs' ++ S)) g] K
        (l ++ redPairs cs ++ ((B, false) :: (A, true) :: (redPairs cs' ++ S)))

omit [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C] [BraidedCategory C]
  [Canon.RibbonCategory C] in
theorem redPairs_append : ∀ cs cs' : List C, redPairs (cs ++ cs') = redPairs cs ++ redPairs cs'
  | [], _ => rfl
  | c :: cs, cs' => by simp [redPairs, redPairs_append cs cs']

/-- A morphism beside a leg passes it. -/
theorem pullW_legS_arrowS (l m r : List (TangleEnd C)) (X : C) {a b : TangleEnd C}
    (f : endObject id a ⟶ endObject id b) (K : Val C) :
    pullW [legS j l (m ++ a :: r) false X, arrowS (l ++ (F, true) :: m) r f] K
        (l ++ (pairLine false X X ++ (m ++ a :: r))) =
      pullW [arrowS (l ++ (pairLine false X X ++ m)) r f, legS j l (m ++ b :: r) false X] K
        (l ++ (pairLine false X X ++ (m ++ a :: r))) :=
  pullW_interchange (.coupon (legBox j false X)) (.coupon (arrow f)) l m r K

/-- **A family dinatural in every pair factors through the legs.** -/
theorem exists_pullW_legsWord (hj : IsRightDualCoend F j) :
    ∀ (n : ℕ) (l S : List (TangleEnd C)) (K : Val C), IsPairsDinatural n l S K →
      ∃ K' : Val C, ∀ cs : List C, cs.length = n →
        pullW (legsWord j cs l S) K' (l ++ (redPairs cs ++ S)) = K (l ++ (redPairs cs ++ S))
  | 0, l, S, K, _ => ⟨K, fun cs h => by rw [List.length_eq_zero_iff.1 h]; rfl⟩
  | n + 1, l, S, K, hK => by
    classical
    let K₁ : Val C := fun M =>
      if h : ∃ H, IsLift j l (M.drop (l.length + 1)) false K H then h.choose M else 0
    have lift : ∀ cs : List C, cs.length = n → IsLift j l (redPairs cs ++ S) false K K₁ := by
      intro cs hcs
      have hex : ∃ H, IsLift j l (redPairs cs ++ S) false K H := by
        refine exists_isLift hj _ _ _ K fun A B g => ?_
        refine eq_of_line_eq (show _ =
          l ++ redPairs [] ++ ((B, false) :: (A, true) :: (redPairs cs ++ S)) by
            simp [pairLine, redPairs]) ?_
        simpa [upW, downW, upS, downS, arrowS, Slice.whisker, redPairs] using
          hK [] cs (by simp [hcs]) g
      intro X
      refine (pullW_congr (t := l ++ (F, true) :: (redPairs cs ++ S)) ?_ ?_).trans
        (hex.choose_spec X)
      · simp [IsPath, legS, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      · have e : (l ++ (F, true) :: (redPairs cs ++ S)).drop (l.length + 1) =
            redPairs cs ++ S := by simp
        have key : ∀ r, r = redPairs cs ++ S → ∀ M,
            (if h : ∃ H, IsLift j l r false K H then h.choose M else 0) = hex.choose M := by
          rintro _ rfl M
          rw [dif_pos hex]
        exact key _ e _
    have hK₁ : IsPairsDinatural n (l ++ [(F, true)]) S K₁ := by
      intro cs cs' hn A B g
      set rest := redPairs cs' ++ S
      refine eq_of_line_eq (show _ = l ++ (F, true) ::
        (redPairs cs ++ (B, false) :: (A, true) :: rest) by simp) ?_
      refine legS_hom_ext hj l _ false fun X => ?_
      have hl : ∀ D : C,
          IsLift j l (redPairs cs ++ (D, false) :: (D, true) :: rest) false K K₁ := fun D => by
        simpa [redPairs_append, redPairs, rest] using lift (cs ++ D :: cs') (by simp; omega)
      have e₁ := pullW_legS_arrowS (j := j) l (redPairs cs ++ [(B, false)]) rest X
        (a := (A, true)) (b := (B, true)) g K₁
      have e₂ := pullW_legS_arrowS (j := j) l (redPairs cs) ((A, true) :: rest) X
        (a := (B, false)) (b := (A, false)) (rightAdjointMate g) K₁
      simp only [List.append_assoc, List.cons_append, List.nil_append, pairLine] at e₁ e₂
      have up : pullW [legS j l (redPairs cs ++ (B, false) :: (A, true) :: rest) false X]
          (pullW [upS (l ++ [(F, true)] ++ redPairs cs ++ [(B, false)]) rest g] K₁)
          (l ++ (pairLine false X X ++ (redPairs cs ++ (B, false) :: (A, true) :: rest))) =
          pullW [upS (l ++ redPairs (X :: cs) ++ [(B, false)]) rest g] K
            (l ++ (pairLine false X X ++ (redPairs cs ++ (B, false) :: (A, true) :: rest))) := by
        rw [pullW_run]
        simp only [upS, List.append_assoc, List.cons_append,
          List.nil_append]
        refine Eq.trans (eq_of_line_eq (by simp) e₁) (eq_of_line_eq (L' := l ++
          (pairLine false X X ++ (redPairs cs ++ (B, false) :: (A, true) :: rest))) (by simp) ?_)
        change pullW [_] (pullW [legS j l _ false X] K₁) _ = _
        refine Eq.trans (pullW_congr (t := l ++ (pairLine false X X ++
          (redPairs cs ++ (B, false) :: (B, true) :: rest))) ?_ (hl B X)) ?_
        · simp [IsPath, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
        · simp [pairLine, redPairs]
      have down : pullW [legS j l (redPairs cs ++ (B, false) :: (A, true) :: rest) false X]
          (pullW [downS (l ++ [(F, true)] ++ redPairs cs) ((A, true) :: rest) g] K₁)
          (l ++ (pairLine false X X ++ (redPairs cs ++ (B, false) :: (A, true) :: rest))) =
          pullW [downS (l ++ redPairs (X :: cs)) ((A, true) :: rest) g] K
            (l ++ (pairLine false X X ++ (redPairs cs ++ (B, false) :: (A, true) :: rest))) := by
        rw [pullW_run]
        simp only [downS, List.append_assoc, List.cons_append,
          List.nil_append]
        refine e₂.trans ?_
        change pullW [_] (pullW [legS j l _ false X] K₁) _ = _
        refine Eq.trans (pullW_congr (t := l ++ (pairLine false X X ++
          (redPairs cs ++ (A, false) :: (A, true) :: rest))) ?_ (hl A X)) ?_
        · simp [IsPath, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
        · simp [redPairs]
      refine (pullW_singleton_src (legS j l _ false X) _).symm.trans ?_
      refine Eq.trans ?_ (pullW_singleton_src (legS j l _ false X) _)
      refine up.trans (Eq.trans ?_ down.symm)
      exact eq_of_line_eq (by simp [pairLine, redPairs, rest])
        (hK (X :: cs) cs' (by simp; omega) g)
    obtain ⟨K', hK'⟩ := exists_pullW_legsWord hj n (l ++ [(F, true)]) S K₁ hK₁
    refine ⟨K', fun cs hcs => ?_⟩
    match cs, hcs with
    | c :: cs, hcs =>
      have hcs' : cs.length = n := by simpa using hcs
      show pullW ([legS j l (redPairs cs ++ S) false c] ++ legsWord j cs (l ++ [(F, true)]) S) K'
        _ = _
      rw [pullW_append]
      refine Eq.trans ?_ (lift cs hcs' c)
      refine pullW_congr (t := l ++ [(F, true)] ++ (redPairs cs ++ S)) ?_ (hK' cs hcs')
      simp [IsPath, legS, Slice.src, Slice.tgt, Generator.src, Generator.tgt, redPairs]

variable (F) in
/-- Strands of the coend at the left of a line, as a tensor power of the coend. -/
def powLineIso : ∀ (n : ℕ) (S : List (TangleEnd C)),
    lineObj (List.replicate n (F, true) ++ S) ≅ BraidRep.tensorPow F n ⊗ lineObj S
  | 0, S => (λ_ (lineObj S)).symm
  | n + 1, S => whiskerLeftIso F (powLineIso n S) ≪≫
      (α_ F (BraidRep.tensorPow F n) (lineObj S)).symm

omit [Preadditive C] in
theorem legsWord_append (l' : List (TangleEnd C)) : ∀ (cs : List C) (l S : List (TangleEnd C)),
    legsWord j cs (l' ++ l) S = (legsWord j cs l S).map (Slice.whisker · l' [])
  | [], _, _ => rfl
  | c :: cs, l, S => by
    simp only [legsWord, List.append_assoc]
    rw [legsWord_append l' cs (l ++ [(F, true)]) S]
    simp [legS, Slice.whisker]

omit [Preadditive C] in
/-- **The value of the word of legs** is given by the legs on the line. -/
theorem evalPath_legsWord : ∀ (cs : List C) (S : List (TangleEnd C))
    (h : IsPath (redPairs cs ++ S) (legsWord j cs [] S)
      (List.replicate cs.length (F, true) ++ S)),
    evalPath id boxMap _ h ≫ (powLineIso F cs.length S).hom = legsLine j cs S
  | [], S, h => Category.id_comp _
  | c :: cs, S, h => by
    have h₀ := isPath_legsWord (j := j) cs [] S
    have e : evalPath id boxMap _ (isPath_legsWord (j := j) cs [(F, true)] S) =
        F ◁ evalPath id boxMap _ h₀ := by
      let d : SlicedTangle C (Box C) _ _ := ⟨_, h₀⟩
      refine Eq.trans ?_ ((eval_whiskerLeft id boxMap [(F, true)] d).trans ?_)
      · exact eq_of_heq (evalPath_heq id boxMap rfl rfl
          (by simpa [SlicedTangle.whiskerLeft] using legsWord_append [(F, true)] cs [] S) _ _)
      · simp [padLeft, tensorListAppendIso_cons, tensorListAppendIso_nil, d, SlicedTangle.eval]
        rfl
    have e' : evalPath id boxMap _ h =
        (legS j [] (redPairs cs ++ S) false c).eval id boxMap ≫
          evalPath id boxMap _ (isPath_legsWord (j := j) cs [(F, true)] S) :=
      Category.id_comp _
    rw [e']
    erw [e, eval_legS_false]
    change (((α_ (cᘁ : C) c (lineObj (redPairs cs ++ S))).inv ≫
        j c ▷ lineObj (redPairs cs ++ S)) ≫ F ◁ evalPath id boxMap _ h₀) ≫
      F ◁ (powLineIso F cs.length S).hom ≫ (α_ F _ _).inv = _
    have ih := evalPath_legsWord cs S h₀
    change _ = (α_ _ _ _).inv ≫ (j c ⊗ₘ legsLine j cs S) ≫ (α_ _ _ _).inv
    rw [← ih, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

omit [Preadditive C] in
open RibbonDiagramB.OtherBridge in
/-- **The morphism of the expression of a cut word** is the value of the word. -/
theorem eval_cutExpression (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom) {n : ℕ} {X : Fin n → C}
    {V : C} (W : SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)])
      [(V, true)]) :
    (lineIso (bottomRow n X V)).hom ≫ RibbonDiagramB.eval θ (cutExpression W) =
      eqToHom (congrArg lineObj ((ends_lineRow (K := CouponColour C) (bottomRow n X V)).trans
          (ends_bottomRow n X V))) ≫
        (forgetWord W).eval id Canon.RenormalizedInvariant.couponColour ≫ (ρ_ V).hom := by
  rw [← evaluation_map_sliced θ hθ, sliced_cutExpression]
  erw [Functor.map_comp, eqToHom_map]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ _ ≫ ·) (Category.comp_id _))

end Lyubashenko.Bichrome

end
