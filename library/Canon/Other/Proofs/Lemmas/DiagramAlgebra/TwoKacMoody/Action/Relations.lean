import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Evaluation

/-!
# Representations satisfy the relations of a 2-Kac–Moody algebra

In a representation the evaluation of every relation of `Canon.TwoKacMoody.presentation`, with
whiskers and with diagrams below and above it, is zero. Evaluation is thus defined on 2-arrows.

## Main statements

* `Canon.TwoKacMoody.Action.IsRepresentation.eval_relations`: relations evaluate to zero.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody

open SignedIndex GradedTwoQuiver

universe u v w z

variable {k : Type z} [CommRing k] {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  {I : Type u} {X Γ : Type*} [AddCommGroup X] [AddCommGroup Γ] {Ca : GeneralizedCartanMatrix I}

namespace Action

variable {A : Action k C I} {R : GeneralizedRootDatum Ca X} {deg : X → Generator I → Γ}
  {Q : I → I → MvPolynomial (Fin 2) k} {HasWeight : C → X → Prop} {lam : X} {M : C}

/-- A power of a slice is the diagram of its repetitions. -/
lemma dotAt_pow (l : SignedSequence I) (i : I) (r : SignedSequence I) (m : ℕ) :
    dotAt k R deg l i r ^ m =
      MonoidAlgebra.single (FreeMonoid.of (⟨l, .dot i, r⟩ : (quiver R deg).Slice) ^ m) 1 := by
  rw [dotAt, GradedTwoQuiver.slice, MonoidAlgebra.single_pow, one_pow]

lemma dotPow_succ' (i : I) (m : ℕ) : A.dotPow i (m + 1) = A.dot i ≫ A.dotPow i m := by
  induction m with
  | zero => simp [dotPow_zero, dotPow_succ]
  | succ m ih =>
    calc A.dotPow i (m + 1 + 1) = A.dotPow i (m + 1) ≫ A.dot i := rfl
      _ = A.dot i ≫ A.dotPow i (m + 1) := by rw [ih, Category.assoc, ← dotPow_succ, ih]

/-- Peeling dots off a diagram, up to casts. -/
lemma evalList_dots {y : SignedSequence I} (l : SignedSequence I) (i : I) (r : SignedSequence I)
    (m : ℕ) {p : List (quiver R deg).Slice}
    {f : A.pathObj l (A.pathObj [pos i] (A.pathObj r M)) ⟶ A.pathObj y M}
    (h : A.evalList R deg lam M y (l ++ [pos i] ++ r) p ≍ f) :
    A.evalList R deg lam M y (l ++ [pos i] ++ r)
        (FreeMonoid.toList (FreeMonoid.of (⟨l, .dot i, r⟩ : (quiver R deg).Slice) ^ m) ++ p) ≍
      A.pathMap l ((A.dotPow i m).app (A.pathObj r M)) ≫ f := by
  induction m with
  | zero =>
    rw [pow_zero, FreeMonoid.toList_one, List.nil_append]
    refine h.trans (heq_of_eq ?_)
    simp only [dotPow_zero, NatTrans.id_app]
    erw [A.pathMap_id, Category.id_comp]
  | succ m ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
      dotPow_succ']
    refine (evalList_step l (.dot i) r ih).trans (heq_of_eq ?_)
    rw [NatTrans.comp_app, pathMap_comp]
    exact (Category.assoc _ _ _).symm

/-- A power of a dot, up to casts. -/
lemma evalList_dots_last (l : SignedSequence I) (i : I) (r : SignedSequence I) (m : ℕ) :
    A.evalList R deg lam M (l ++ [pos i] ++ r) (l ++ [pos i] ++ r)
        (FreeMonoid.toList (FreeMonoid.of (⟨l, .dot i, r⟩ : (quiver R deg).Slice) ^ m)) ≍
      A.pathMap l ((A.dotPow i m).app (A.pathObj r M)) := by
  have hnil : A.evalList R deg lam M (l ++ [pos i] ++ r) (l ++ [pos i] ++ r) [] ≍
      𝟙 (A.pathObj (l ++ [pos i] ++ r) M) := by
    rw [evalList, dif_pos rfl, eqToHom_refl]
  have hp : A.pathObj (l ++ [pos i] ++ r) M = A.pathObj l (A.pathObj [pos i] (A.pathObj r M)) := by
    rw [pathObj_append, pathObj_append]
  have h := evalList_dots (A := A) (R := R) (deg := deg) (lam := lam) (M := M) l i r m
    (p := []) (f := eqToHom hp.symm) (hnil.trans (eqToHom_heq_id_cod _ _ hp.symm).symm)
  rw [List.append_nil] at h
  exact h.trans (comp_eqToHom_heq _ _)

/-- A generator with nothing beside it evaluates to its morphism. -/
lemma eval_gen (g : Generator I) :
    A.eval R deg lam M g.source g.target ((quiver R deg).slice k [] g []) =
      A.genApp R lam M g := by
  rw [GradedTwoQuiver.slice, eval_single_one, FreeMonoid.toList_of, evalList,
    dif_pos (by simp [Slice.source]), evalList, dif_pos (by simp [Slice.target])]
  simp only [sliceApp, pathMap_nil, GradedTwoQuiver.pathWeight_nil, add_zero]
  exact eq_of_heq (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))

/-- A dot lies between its boundaries. -/
lemma dotAt_mem (l : SignedSequence I) (i : I) (r : SignedSequence I) {x : SignedSequence I}
    (hx : x = l ++ pos i :: r) :
    dotAt k R deg l i r ∈ (quiver R deg).diagrams k x x :=
  slice_mem_diagrams_of_eq l _ r (by simp [hx, Generator.source]) (by simp [hx, Generator.target])

variable (R deg) in
/-- A slice lies between its boundaries. -/
lemma gen_mem (l : SignedSequence I) (g : Generator I) (r : SignedSequence I) {x y : SignedSequence I}
    (hx : l ++ g.source ++ r = x) (hy : l ++ g.target ++ r = y) :
    (quiver R deg).slice k l g r ∈ (quiver R deg).diagrams k x y :=
  GradedTwoQuiver.slice_mem_diagrams_of_eq (Q := quiver R deg) (k := k) l g r hx hy

/-- The comparison lies between its boundaries. -/
lemma sigma_mem (i j : I) :
    TwoKacMoody.sigma k R deg i j ∈ (quiver R deg).diagrams k [pos i, neg j] [neg j, pos i] :=
  mul_mem_diagrams (mul_mem_diagrams (y := [neg j, pos j, pos i, neg j])
      (gen_mem R deg [] (.unit j) [pos i, neg j] rfl rfl)
      (gen_mem R deg [neg j] (.cross j i) [neg j] (y := [neg j, pos i, pos j, neg j]) rfl rfl))
    (gen_mem R deg [neg j, pos i] (.counit j) [] rfl rfl)

/-- A dotted counit lies between its boundaries. -/
lemma dottedCounit_mem (i : I) (m : ℕ) :
    TwoKacMoody.dottedCounit k R deg i m ∈ (quiver R deg).diagrams k [pos i, neg i] [] :=
  mul_mem_diagrams (pow_mem_diagrams (dotAt_mem [] i [neg i] rfl) m)
    (gen_mem R deg [] (.counit i) [] rfl rfl)

/-- A dotted unit lies between its boundaries. -/
lemma dottedUnit_mem (i : I) (m : ℕ) :
    TwoKacMoody.dottedUnit k R deg i m ∈ (quiver R deg).diagrams k [] [neg i, pos i] :=
  mul_mem_diagrams (gen_mem R deg [] (.unit i) [] (y := [neg i, pos i]) rfl rfl)
    (pow_mem_diagrams (dotAt_mem [neg i] i [] rfl) m)

variable (R deg) in
/-- A generator with nothing beside it lies between its boundaries. -/
lemma gen_mem' (g : Generator I) :
    (quiver R deg).slice k [] g [] ∈ (quiver R deg).diagrams k g.source g.target :=
  gen_mem R deg [] g [] (List.append_nil _) (List.append_nil _)

/-- A generator stacked on a combination of diagrams. -/
lemma eval_mul_gen {x : SignedSequence I} {a : (quiver R deg).DiagramAlgebra k} (g : Generator I)
    (ha : a ∈ (quiver R deg).diagrams k x g.source) :
    A.eval R deg lam M x g.target (a * (quiver R deg).slice k [] g []) =
      A.eval R deg lam M x g.source a ≫ A.genApp R lam M g := by
  rw [eval_mul ha (gen_mem' R deg g), eval_gen]

/-- A combination of diagrams stacked on a generator. -/
lemma eval_gen_mul {y : SignedSequence I} {a : (quiver R deg).DiagramAlgebra k} (g : Generator I)
    (ha : a ∈ (quiver R deg).diagrams k g.target y) :
    A.eval R deg lam M g.source y ((quiver R deg).slice k [] g [] * a) =
      A.genApp R lam M g ≫ A.eval R deg lam M g.target y a := by
  rw [eval_mul (gen_mem' R deg g) ha, eval_gen]

omit [Preadditive C] in
/-- Composites of equal morphisms are equal. -/
lemma comp_congr {X₁ X₂ X₃ : C} {f f' : X₁ ⟶ X₂} {g g' : X₂ ⟶ X₃} (hf : f = f') (hg : g = g') :
    f ≫ g = f' ≫ g' := by
  rw [hf, hg]

variable (hA : A.IsRepresentation R Q HasWeight)

section values

variable (i j : I)

lemma eval_sigma : A.eval R deg lam M [pos i, neg j] [neg j, pos i]
    (TwoKacMoody.sigma k R deg i j) = A.sigma i j M := by
  simp only [TwoKacMoody.sigma, GradedTwoQuiver.slice, MonoidAlgebra.single_mul_single, mul_one]
  rw [eval_single_one]
  exact eq_of_heq (evalList_step [] (.unit j) [pos i, neg j]
    (evalList_step [neg j] (.cross j i) [neg j] (evalList_last [neg j, pos i] (.counit j) [])))

lemma eval_dottedCounit (m : ℕ) :
    A.eval R deg lam M [pos i, neg i] [] (TwoKacMoody.dottedCounit k R deg i m) =
      A.dottedCounit i m M := by
  rw [TwoKacMoody.dottedCounit, dotAt_pow, GradedTwoQuiver.slice,
    MonoidAlgebra.single_mul_single, mul_one, eval_single_one, FreeMonoid.toList_mul,
    FreeMonoid.toList_of]
  exact eq_of_heq (evalList_dots [] i [neg i] m (evalList_last [] (.counit i) []))

lemma eval_dottedUnit (m : ℕ) :
    A.eval R deg lam M [] [neg i, pos i] (TwoKacMoody.dottedUnit k R deg i m) =
      A.dottedUnit i m M := by
  rw [TwoKacMoody.dottedUnit, dotAt_pow, GradedTwoQuiver.slice,
    MonoidAlgebra.single_mul_single, mul_one, eval_single_one, FreeMonoid.toList_mul,
    FreeMonoid.toList_of, List.singleton_append]
  exact eq_of_heq (evalList_step [] (.unit i) [] (evalList_dots_last [neg i] i [] m))

lemma eval_evalPair (p : MvPolynomial (Fin 2) k) :
    A.eval R deg lam M [pos i, pos j] [pos i, pos j]
      (KLR.evalPair p (dotAt k R deg [] i [pos j]) (dotAt k R deg [pos i] j [])) =
        A.evalTwo p i j M := by
  rw [KLR.evalPair, map_sum, evalTwo]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, dotAt_pow, dotAt_pow, MonoidAlgebra.single_mul_single, mul_one, eval_single_one,
    FreeMonoid.toList_mul]
  exact congrArg _ (eq_of_heq
    (evalList_dots [] i [pos j] (m 0) (evalList_dots_last [pos i] j [] (m 1))))

lemma eval_dividedDiff (p : MvPolynomial (Fin 2) k) :
    A.eval R deg lam M [pos i, pos j, pos i] [pos i, pos j, pos i]
      (KLR.dividedDiff p (dotAt k R deg [] i [pos j, pos i]) (dotAt k R deg [pos i] j [pos i])
        (dotAt k R deg [pos i, pos j] i [])) = A.evalDiff p i j M := by
  rw [KLR.dividedDiff, map_sum, evalDiff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Finset.sum_mul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
  rw [dotAt_pow, dotAt_pow, dotAt_pow, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.single_mul_single, mul_one, eval_single_one, FreeMonoid.toList_mul,
    FreeMonoid.toList_mul, List.append_assoc, Category.assoc]
  exact eq_of_heq (evalList_dots [] i [pos j, pos i] n
    (evalList_dots [pos i, pos j] i [] (m 0 - 1 - n) (evalList_dots_last [pos i] j [pos i] (m 1))))

end values

include hA in
/-- The interchange of two generators holds. -/
lemma IsRepresentation.eval_interchange (hM : HasWeight M lam) (g h : Generator I)
    (m : SignedSequence I) :
    A.eval R deg lam M (g.source ++ m ++ h.source) (g.target ++ m ++ h.target)
      ((quiver R deg).slice k [] g (m ++ h.source) *
        (quiver R deg).slice k (g.target ++ m) h [] -
        (quiver R deg).slice k (g.source ++ m) h [] *
          (quiver R deg).slice k [] g (m ++ h.target)) = 0 := by
  have hw : (quiver R deg).pathWeight (m ++ h.target) =
      (quiver R deg).pathWeight (m ++ h.source) := by
    simp [GradedTwoQuiver.pathWeight, Generator.map_signedRoot_target R h]
  set φ : A.pathObj (m ++ h.source) M ⟶ A.pathObj (m ++ h.target) M :=
    eqToHom (pathObj_append A m h.source M) ≫ A.pathMap m (A.genApp R lam M h) ≫
      eqToHom (pathObj_append A m h.target M).symm with hφ
  have hwhisk : ∀ w : SignedSequence I,
      A.pathMap (w ++ m) (A.genApp R lam M h) ≍ A.pathMap w φ := by
    intro w
    rw [pathMap_append, hφ, pathMap_comp, pathMap_comp, pathMap_eqToHom, pathMap_eqToHom]
    exact (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)
  have hlast : ∀ w : SignedSequence I,
      A.evalList R deg lam M (w ++ (m ++ h.target)) (w ++ (m ++ h.source)) [⟨w ++ m, h, []⟩] ≍
        A.pathMap w φ := by
    intro w
    have e : ∀ t, w ++ (m ++ t) = w ++ m ++ t ++ [] := fun t => by simp
    rw [e, e]
    refine (evalList_last (w ++ m) h []).trans (HEq.trans ?_ (hwhisk w))
    rw [GradedTwoQuiver.pathWeight_nil, add_zero]
    rfl
  rw [List.append_assoc g.source, List.append_assoc g.target, map_sub, sub_eq_zero,
      GradedTwoQuiver.slice, GradedTwoQuiver.slice, GradedTwoQuiver.slice,
    GradedTwoQuiver.slice, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    mul_one, eval_single_one, eval_single_one]
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
  have hw₀ : lam + (quiver R deg).pathWeight (m ++ h.target) =
      lam + (quiver R deg).pathWeight (m ++ h.source) := congrArg _ hw
  have e₁ := evalList_step (A := A) (R := R) (deg := deg) (lam := lam) (M := M)
    (y := g.target ++ (m ++ h.target)) [] g (m ++ h.source) (p := [⟨g.target ++ m, h, []⟩])
    (f := A.pathMap g.target φ ≫ eqToHom (A.pathObj_append _ _ M).symm)
    ((hlast g.target).trans (comp_eqToHom_heq _ _).symm)
  have e₂ := evalList_last (A := A) (R := R) (deg := deg) (lam := lam) (M := M) [] g (m ++ h.target)
  simp only [List.nil_append, pathMap_nil] at e₁ e₂
  rw [hw₀] at e₂
  have e₃ : A.evalList R deg lam M (g.target ++ (m ++ h.target)) (g.source ++ (m ++ h.source))
      [⟨g.source ++ m, h, []⟩, ⟨[], g, m ++ h.target⟩] ≍
      A.pathMap g.source φ ≫ A.genApp R (lam + (quiver R deg).pathWeight (m ++ h.source))
        (A.pathObj (m ++ h.target) M) g := by
    have hs : g.source ++ (m ++ h.source) =
        (⟨g.source ++ m, h, []⟩ : (quiver R deg).Slice).source := by simp [Slice.source]
    have ht : (⟨g.source ++ m, h, []⟩ : (quiver R deg).Slice).target =
        g.source ++ (m ++ h.target) := by simp [Slice.target]
    rw [evalList, dif_pos hs]
    refine (eqToHom_comp_heq _ _).trans ?_
    refine heq_comp' ?_ ?_ ?_ ((sliceApp_heq _ h []).trans (HEq.trans ?_ (hwhisk g.source))) ?_
    · rw [← hs, pathObj_append]
    · rw [ht, pathObj_append]
    · rw [pathObj_append]
    · rw [GradedTwoQuiver.pathWeight_nil, add_zero]; rfl
    · rw [ht]; exact e₂
  refine eq_of_heq (e₁.trans (HEq.trans ?_ e₃.symm))
  refine HEq.trans ?_ (heq_of_eq (hA.genApp_natural (hA.pathObj_weight deg hM _)
    (by rw [← hw₀]; exact hA.pathObj_weight deg hM _) φ g).symm)
  exact heq_comp' rfl rfl (pathObj_append A g.target (m ++ h.target) M) HEq.rfl
    (comp_eqToHom_heq _ _)

include hA in
/-- Each relation of the presentation evaluates to zero. -/
lemma IsRepresentation.eval_relation (hM : HasWeight M lam) {s t : SignedSequence I}
    {r : (quiver R deg).DiagramAlgebra k} (h : Relation R deg Q lam s t r) :
    A.eval R deg lam M s t r = 0 := by
  cases h with
  | zigzagPos i =>
    rw [map_sub, sub_eq_zero, eval_one, GradedTwoQuiver.slice, GradedTwoQuiver.slice,
      MonoidAlgebra.single_mul_single, mul_one, eval_single_one]
    exact (eq_of_heq (evalList_step [pos i] (.unit i) []
      (evalList_last [] (.counit i) [pos i]))).trans (hA.zigzag_pos i hM)
  | zigzagNeg i =>
    rw [map_sub, sub_eq_zero, eval_one, GradedTwoQuiver.slice, GradedTwoQuiver.slice,
      MonoidAlgebra.single_mul_single, mul_one, eval_single_one]
    exact (eq_of_heq (evalList_step [] (.unit i) [neg i]
      (evalList_last [neg i] (.counit i) []))).trans (hA.zigzag_neg i hM)
  | nilHeckeLeft i =>
    simp only [TwoKacMoody.dotAt, GradedTwoQuiver.slice, MonoidAlgebra.single_mul_single,
      mul_one]
    rw [map_sub, map_sub, sub_eq_zero, eval_one, eval_single_one, eval_single_one]
    exact (congrArg₂ (fun a b : A.pathObj [pos i, pos i] M ⟶ A.pathObj [pos i, pos i] M => a - b)
        (eq_of_heq (evalList_step [] (.dot i) [pos i]
        (evalList_last [] (.cross i i) []))) (eq_of_heq (evalList_step [] (.cross i i) []
        (evalList_last [pos i] (.dot i) [])))).trans (hA.nilHecke_left i hM)
  | nilHeckeRight i =>
    simp only [TwoKacMoody.dotAt, GradedTwoQuiver.slice, MonoidAlgebra.single_mul_single,
      mul_one]
    rw [map_sub, map_sub, sub_eq_zero, eval_one, eval_single_one, eval_single_one]
    exact (congrArg₂ (fun a b : A.pathObj [pos i, pos i] M ⟶ A.pathObj [pos i, pos i] M => a - b)
        (eq_of_heq (evalList_step [] (.cross i i) []
        (evalList_last [] (.dot i) [pos i]))) (eq_of_heq (evalList_step [pos i] (.dot i) []
        (evalList_last [] (.cross i i) [])))).trans (hA.nilHecke_right i hM)
  | @dotSlideLeft i j hij =>
    simp only [TwoKacMoody.dotAt, GradedTwoQuiver.slice, MonoidAlgebra.single_mul_single,
      mul_one]
    rw [map_sub, sub_eq_zero, eval_single_one, eval_single_one]
    exact (eq_of_heq (evalList_step [] (.dot i) [pos j]
        (evalList_last [] (.cross i j) []))).trans
      ((hA.dotSlide_left i j hij hM).trans (eq_of_heq (evalList_step [] (.cross i j) []
        (evalList_last [pos j] (.dot i) []))).symm)
  | @dotSlideRight i j hij =>
    simp only [TwoKacMoody.dotAt, GradedTwoQuiver.slice, MonoidAlgebra.single_mul_single,
      mul_one]
    rw [map_sub, sub_eq_zero, eval_single_one, eval_single_one]
    exact (eq_of_heq (evalList_step [pos i] (.dot j) []
        (evalList_last [] (.cross i j) []))).trans
      ((hA.dotSlide_right i j hij hM).trans (eq_of_heq (evalList_step [] (.cross i j) []
        (evalList_last [] (.dot j) [pos i]))).symm)
  | crossSquare i j =>
    rw [map_sub, sub_eq_zero, eval_evalPair, GradedTwoQuiver.slice, GradedTwoQuiver.slice,
      MonoidAlgebra.single_mul_single, mul_one, eval_single_one]
    exact (eq_of_heq (evalList_step [] (.cross i j) []
      (evalList_last [] (.cross j i) []))).trans (hA.cross_square i j hM)
  | braid i j l hl =>
    simp only [GradedTwoQuiver.slice, MonoidAlgebra.single_mul_single, mul_one]
    rw [map_sub, sub_eq_zero, eval_single_one, eval_single_one]
    exact (eq_of_heq (evalList_step [] (.cross i j) [pos l] (evalList_step [pos j] (.cross i l) []
        (evalList_last [] (.cross j l) [pos i])))).trans
      ((hA.braid i j l hl hM).trans (eq_of_heq (evalList_step [pos i] (.cross j l) []
        (evalList_step [] (.cross i l) [pos j]
          (evalList_last [pos l] (.cross i j) [])))).symm)
  | @braidDifference i j hij =>
    simp only [GradedTwoQuiver.slice, MonoidAlgebra.single_mul_single, mul_one]
    rw [map_sub, map_sub, sub_eq_zero, eval_dividedDiff, eval_single_one, eval_single_one]
    exact (congrArg₂ (fun a b : A.pathObj [pos i, pos j, pos i] M ⟶
        A.pathObj [pos i, pos j, pos i] M => a - b) (eq_of_heq
            (evalList_step [] (.cross i j) [pos i]
        (evalList_step [pos j] (.cross i i) [] (evalList_last [] (.cross j i) [pos i]))))
      (eq_of_heq (evalList_step [pos i] (.cross j i) [] (evalList_step [] (.cross i i) [pos j]
        (evalList_last [pos i] (.cross i j) []))))).trans (hA.braid_difference i j hij hM)
  | @sigmaInv i j hij =>
    have := hA.isIso_sigma i j hij hM
    rw [map_sub, sub_eq_zero, eval_one]
    refine (eval_mul_gen (.crossInv i j) (sigma_mem i j)).trans ?_
    refine (comp_congr (eval_sigma i j) (genApp_crossInv_of_ne lam M hij)).trans ?_
    simp only [Action.sigmaInv, dif_pos this]
    exact @IsIso.hom_inv_id _ _ _ _ (A.sigma i j M) this
  | @invSigma i j hij =>
    have := hA.isIso_sigma i j hij hM
    rw [map_sub, sub_eq_zero, eval_one]
    refine (eval_gen_mul (.crossInv i j) (sigma_mem i j)).trans ?_
    refine (comp_congr (genApp_crossInv_of_ne lam M hij) (eval_sigma i j)).trans ?_
    simp only [Action.sigmaInv, dif_pos this]
    exact @IsIso.inv_hom_id _ _ _ _ (A.sigma i j M) this
  | rhoInv i =>
    have h := entries_spec (hA.exists_inverse i hM)
    rw [map_sub, map_add, map_sum, sub_eq_zero, eval_one]
    exact (congrArg₂ (fun a b : A.pathObj [pos i, neg i] M ⟶ A.pathObj [pos i, neg i] M => a + b)
      ((eval_mul_gen (.crossInv i i) (sigma_mem i i)).trans
        (comp_congr (eval_sigma i i) (genApp_crossInv_self lam M i)))
      (Finset.sum_congr rfl fun m _ => (eval_mul_gen (.cupInv i m) (dottedCounit_mem i m)).trans
        (comp_congr (eval_dottedCounit i m) rfl))).trans h.hom_inv
  | invRho i =>
    have h := entries_spec (hA.exists_inverse i hM)
    rw [map_sub, map_add, map_sum, sub_eq_zero, eval_one]
    exact (congrArg₂ (fun a b : A.pathObj [neg i, pos i] M ⟶ A.pathObj [neg i, pos i] M => a + b)
      ((eval_gen_mul (.crossInv i i) (sigma_mem i i)).trans
        (comp_congr (genApp_crossInv_self lam M i) (eval_sigma i i)))
      (Finset.sum_congr rfl fun m _ => (eval_gen_mul (.capInv i m) (dottedUnit_mem i m)).trans
        (comp_congr rfl (eval_dottedUnit i m)))).trans h.inv_hom
  | crossInvDottedCounit i m hm =>
    exact ((eval_gen_mul (.crossInv i i) (dottedCounit_mem i m)).trans
      (comp_congr (genApp_crossInv_self lam M i) (eval_dottedCounit i m))).trans
        ((entries_spec (hA.exists_inverse i hM)).crossInv_counit m hm)
  | cupInvSigma i m hm =>
    exact ((eval_gen_mul (.cupInv i m) (sigma_mem i i)).trans
      (comp_congr rfl (eval_sigma i i))).trans
        ((entries_spec (hA.exists_inverse i hM)).cupInv_sigma m hm)
  | cupInvDottedCounit i m l hm hl =>
    rw [map_sub, sub_eq_zero, apply_ite (A.eval R deg lam M [] []), eval_one, map_zero]
    exact ((eval_gen_mul (.cupInv i m) (dottedCounit_mem i l)).trans
      (comp_congr rfl (eval_dottedCounit i l))).trans
        ((entries_spec (hA.exists_inverse i hM)).cupInv_counit m l hm hl)
  | dottedUnitCrossInv i m hm =>
    exact ((eval_mul_gen (.crossInv i i) (dottedUnit_mem i m)).trans
      (comp_congr (eval_dottedUnit i m) (genApp_crossInv_self lam M i))).trans
        ((entries_spec (hA.exists_inverse i hM)).unit_crossInv m hm)
  | sigmaCapInv i m hm =>
    exact ((eval_mul_gen (.capInv i m) (sigma_mem i i)).trans
      (comp_congr (eval_sigma i i) rfl)).trans
        ((entries_spec (hA.exists_inverse i hM)).sigma_capInv m hm)
  | dottedUnitCapInv i m l hm hl =>
    rw [map_sub, sub_eq_zero, apply_ite (A.eval R deg lam M [] []), eval_one, map_zero]
    exact ((eval_mul_gen (.capInv i l) (dottedUnit_mem i m)).trans
      (comp_congr (eval_dottedUnit i m) rfl)).trans
        ((entries_spec (hA.exists_inverse i hM)).unit_capInv m l hm hl)
  | cupInvOutside i m hm =>
    exact (eval_gen (.cupInv i m)).trans
      ((entries_spec (hA.exists_inverse i hM)).cupInv_outside m hm)
  | capInvOutside i m hm =>
    exact (eval_gen (.capInv i m)).trans
      ((entries_spec (hA.exists_inverse i hM)).capInv_outside m hm)

include hA in
/-- Each local relation evaluates to zero. -/
lemma IsRepresentation.eval_localRelation (hM : HasWeight M lam) {s t : SignedSequence I}
    {r : (quiver R deg).DiagramAlgebra k}
    (h : (TwoKacMoody.presentation R deg Q).LocalRelation lam s t r) :
    A.eval R deg lam M s t r = 0 := by
  rcases h with ⟨g, h, m⟩ | hr
  · exact hA.eval_interchange hM g h m
  · exact hA.eval_relation hM hr

include hA in
/-- All relations of the presentation evaluate to zero at an object of the rightmost weight. -/
theorem IsRepresentation.eval_relations (hM : HasWeight M lam) {x y : SignedSequence I}
    {e : (quiver R deg).DiagramAlgebra k}
    (he : e ∈ (TwoKacMoody.presentation R deg Q).relations lam x y) :
    A.eval R deg lam M x y e = 0 := by
  induction he using Submodule.span_induction with
  | zero => simp
  | add e e' _ _ h h' => simp [h, h']
  | smul c e _ h => simp [h]
  | mem e he =>
    obtain ⟨u, v, s, t, r, a, b, hr, ha, hb, rfl⟩ := he
    have hr' : r ∈ (quiver R deg).diagrams k s t := by
      cases hr with
      | interchange g h m =>
        refine sub_mem (mul_mem_diagrams (slice_mem_diagrams_of_eq _ _ _ ?_ rfl)
          (slice_mem_diagrams_of_eq _ _ _ ?_ ?_))
          (mul_mem_diagrams (slice_mem_diagrams_of_eq _ _ _ ?_ rfl)
            (slice_mem_diagrams_of_eq _ _ _ ?_ ?_)) <;>
          simp
      | given h => exact Relation.mem_diagrams R deg h
    rw [eval_mul (mul_mem_diagrams ha (whisker_mem_diagrams u v hr')) hb,
      eval_mul ha (whisker_mem_diagrams u v hr'), eval_whisker u v hr',
      hA.eval_localRelation (hA.pathObj_weight deg hM v) hr]
    simp

end Action

end Canon.TwoKacMoody
