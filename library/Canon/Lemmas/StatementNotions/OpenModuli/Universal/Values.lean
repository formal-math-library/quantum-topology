/-
The extended Calabi-Yau category of morphisms into sequences of intervals.
-/
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.ClosedJoin
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.AcyclicDouble
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.DiscSystem

/-!
# Morphisms into sequences of intervals

A system of discs acts on the morphisms from an object to sequences of intervals. Their acyclic
doubles form a unital extended Calabi–Yau category, with comparison maps zero.

## Main definitions

* `StatementNotions.OpenModuli.Universal.post`: composition with a morphism, on doubles.
* `StatementNotions.OpenModuli.Universal.DiscSystem.values`: the extended Calabi–Yau category.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension
open scoped TensorProduct

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}
  (X : ChainCategory S K d) {a b c : List (L × L)}

/-- The morphisms to sequences of intervals. -/
@[reducible]
def homFamily : ComplexFamily.{u, u} K (List (L × L)) where
  obj a := ModuleCat.of K (X ⟶ sequence a)
  deg a := homDeg X (sequence a)
  decomposition a := ChainDGCategory.decomposition X (sequence a)
  d a := ChainDGCategory.d X (sequence a)
  d_mem h := ChainDGCategory.d_mem h
  d_d f := ChainDGCategory.d_d f

/-- A morphism acts on the doubles by composition. -/
def post (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    (double (homFamily X)).obj a →ₗ[K] (double (homFamily X)).obj b :=
  (Linear.rightComp K X f).prodMap (Linear.rightComp K X f)

variable {X}

theorem post_post (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (g : (sequence b : ChainCategory S K d) ⟶ sequence c) (x : (double (homFamily X)).obj a) :
    post X g (post X f x) = post X (f ≫ g) x :=
  Prod.ext (Category.assoc x.1 f g) (Category.assoc x.2 f g)

theorem post_post₄ {a₀ a₁ a₂ a₃ a₄ : List (L × L)}
    (f₁ : (sequence a₀ : ChainCategory S K d) ⟶ sequence a₁)
    (f₂ : (sequence a₁ : ChainCategory S K d) ⟶ sequence a₂)
    (f₃ : (sequence a₂ : ChainCategory S K d) ⟶ sequence a₃)
    (f₄ : (sequence a₃ : ChainCategory S K d) ⟶ sequence a₄) (x : (double (homFamily X)).obj a₀) :
    post X f₄ (post X f₃ (post X f₂ (post X f₁ x))) = post X (f₁ ≫ f₂ ≫ f₃ ≫ f₄) x := by
  rw [post_post, post_post, post_post]

theorem post_post₅ {a₀ a₁ a₂ a₃ a₄ a₅ : List (L × L)}
    (f₁ : (sequence a₀ : ChainCategory S K d) ⟶ sequence a₁)
    (f₂ : (sequence a₁ : ChainCategory S K d) ⟶ sequence a₂)
    (f₃ : (sequence a₂ : ChainCategory S K d) ⟶ sequence a₃)
    (f₄ : (sequence a₃ : ChainCategory S K d) ⟶ sequence a₄)
    (f₅ : (sequence a₄ : ChainCategory S K d) ⟶ sequence a₅) (x : (double (homFamily X)).obj a₀) :
    post X f₅ (post X f₄ (post X f₃ (post X f₂ (post X f₁ x)))) =
      post X (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) x := by
  rw [post_post₄, post_post]

theorem post_id (x : (double (homFamily X)).obj a) : post X (𝟙 _) x = x :=
  Prod.ext (Category.comp_id x.1) (Category.comp_id x.2)

theorem post_zero (x : (double (homFamily X)).obj a) :
    post X (0 : sequence a ⟶ sequence b) x = 0 :=
  Prod.ext (Limits.comp_zero (f := x.1)) (Limits.comp_zero (f := x.2))

theorem post_add (f g : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (x : (double (homFamily X)).obj a) : post X (f + g) x = post X f x + post X g x :=
  Prod.ext (Preadditive.comp_add _ _ _ x.1 f g) (Preadditive.comp_add _ _ _ x.2 f g)

theorem post_smul (r : K) (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (x : (double (homFamily X)).obj a) : post X (r • f) x = r • post X f x :=
  Prod.ext (Linear.comp_smul _ _ _ x.1 r f) (Linear.comp_smul _ _ _ x.2 r f)

theorem post_comp_smul_comp {a₀ a₁ a₂ a₃ : List (L × L)} (r : ℤ)
    (f : (sequence a₀ : ChainCategory S K d) ⟶ sequence a₁)
    (g : (sequence a₁ : ChainCategory S K d) ⟶ sequence a₂)
    (h : (sequence a₂ : ChainCategory S K d) ⟶ sequence a₃) (x : (double (homFamily X)).obj a₀) :
    post X (f ≫ ((r : K) • g) ≫ h) x = r • post X h (post X g (post X f x)) := by
  rw [Linear.smul_comp, Linear.comp_smul, post_smul, Int.cast_smul_eq_zsmul, post_post, post_post]

theorem post_units_smul (r : ℤˣ) (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (x : (double (homFamily X)).obj a) : post X (r • f) x = r • post X f x :=
  Prod.ext (Preadditive.comp_zsmul x.1 f r) (Preadditive.comp_zsmul x.2 f r)

theorem comp_units_smul_comp {A B C E : ChainCategory S K d} (f : A ⟶ B) (r : ℤˣ) (g : B ⟶ C)
    (h : C ⟶ E) : f ≫ (r • g) ≫ h = r • (f ≫ g ≫ h) := by
  simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul]

theorem regroup {A B C E F G H I : ChainCategory S K d} (p : A ⟶ B) (p' : B ⟶ C) (f : C ⟶ E)
    (q : E ⟶ F) (g : F ⟶ G) (r : G ⟶ H) (f' : A ⟶ I) (s : I ⟶ F)
    (h : (p ≫ p') ≫ f ≫ q = f' ≫ s) : p ≫ (p' ≫ f ≫ q ≫ g) ≫ r = f' ≫ s ≫ g ≫ r := by
  rw [← Category.assoc f' s, ← h]
  simp only [Category.assoc]

theorem post_mem {f : (sequence a : ChainCategory S K d) ⟶ sequence b} {p q : ℤ}
    (hf : f ∈ homDeg _ _ q) {x : (double (homFamily X)).obj a}
    (hx : x ∈ (double (homFamily X)).deg a p) :
    post X f x ∈ (double (homFamily X)).deg b (p + q) := by
  refine ⟨comp_mem hx.1 hf, ?_⟩
  have := comp_mem hx.2 hf
  rwa [sub_add_eq_add_sub] at this

theorem degreeSign_comp {f : (sequence a : ChainCategory S K d) ⟶ sequence b} {q : ℤ}
    (hf : f ∈ homDeg _ _ q) (x : X ⟶ sequence a) :
    (degreeSign (homFamily X) b (x ≫ f) : X ⟶ sequence b) =
      q.negOnePow • ((degreeSign (homFamily X) a x : X ⟶ sequence a) ≫ f) := by
  induction x using DirectSum.Decomposition.inductionOn (homDeg X (sequence a)) with
  | zero => simp
  | homogeneous x =>
    rw [degreeSign_apply (homFamily X) (comp_mem x.2 hf), degreeSign_apply (homFamily X) x.2,
      Units.smul_def, Units.smul_def, Units.smul_def, Preadditive.zsmul_comp, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add, add_comm q]
  | add x y hx hy => simp only [Preadditive.add_comp, map_add, hx, hy, smul_add]

theorem d_post {f : (sequence a : ChainCategory S K d) ⟶ sequence b} {q : ℤ}
    (hf : f ∈ homDeg _ _ q) (x : (double (homFamily X)).obj a) :
    (double (homFamily X)).d b (post X f x) =
      q.negOnePow • post X f ((double (homFamily X)).d a x) +
        post X (ChainDGCategory.d _ _ f) x := by
  refine Prod.ext ?_ ?_
  · show ChainDGCategory.d _ _ (x.1 ≫ f) + degreeSign (homFamily X) b (x.2 ≫ f) =
      q.negOnePow • ((ChainDGCategory.d _ _ x.1 + degreeSign (homFamily X) a x.2) ≫ f) +
        x.1 ≫ ChainDGCategory.d _ _ f
    refine (congrArg₂ (· + ·) (d_comp _ hf) (degreeSign_comp hf x.2)).trans ?_
    rw [Preadditive.add_comp, smul_add]
    abel
  · show ChainDGCategory.d _ _ (x.2 ≫ f) = q.negOnePow • (ChainDGCategory.d _ _ x.2 ≫ f) +
      x.2 ≫ ChainDGCategory.d _ _ f
    rw [d_comp _ hf, add_comm]

/-- The functor on sequences of intervals. -/
@[reducible]
def homIntervals : IntervalFunctor.{u, u, u} K L where
  toComplexFamily := double (homFamily X)
  perm σ := post X (perm σ)
  comparison _ _ := 0
  perm_mem σ _ _ hx := by simpa using post_mem (perm_mem σ) hx
  d_perm σ x := by
    have h : ChainDGCategory.d _ _ (perm σ) = (0 : (sequence _ : ChainCategory S K d) ⟶ _) :=
      d_strips (X := sequence _) (Y := sequence _) _
    rw [d_post (perm_mem σ), h, Int.negOnePow_zero, one_smul, post_zero, add_zero]
  perm_refl α x := post_id x
  perm_trans σ τ x := by rw [post_post, perm_comp]
  comparison_mem _ _ := zero_mem _
  d_comparison _ _ := by simp
  comparison_perm _ _ _ _ := by simp
  comparison_assoc _ _ _ _ _ _ := by simp
  comparison_symm _ _ := by simp
  isHomologyIso_comparison _ _ := isHomologyIso_zero_double _ _ _ _ _

namespace DiscSystem

variable (D : DiscSystem S K d)

theorem actBetween_apply (g : Disc L) (a b : List (L × L))
    (x : (double (homFamily X)).obj ((a ++ g.source) ++ b)) :
    (homIntervals (X := X)).actBetween (fun g a => post X (beside a (D.disc g))) g a b x =
      post X (between a (D.disc g) b) x :=
  (congrArg (post X (perm (IntervalPerm.swapLast a b g.target))) (post_post _ _ x)).trans
    ((post_post _ _ x).trans (congrArg (fun f => post X f x) (Category.assoc _ _ _)))

omit D in
theorem perm_swapLast_nil (a b : List (L × L)) : (perm (IntervalPerm.swapLast a [] b) :
    (sequence ((a ++ []) ++ b) : ChainCategory S K d) ⟶ _) = same (by simp) := by
  refine congrArg perm (IntervalPerm.ext_pos fun i => ?_)
  have := i.2
  simp only [List.length_append] at this
  simp only [IntervalPerm.pos_ofEq, IntervalPerm.pos_swapLast]
  grind

omit D in
omit D in
theorem same_comp_eq_zero {a b : List (L × L)} {Y : ChainCategory S K d} {p : a = b}
    {f : sequence b ⟶ Y} (h : same p ≫ f = 0) : f = 0 := by
  subst p
  exact (Category.id_comp f).symm.trans h

omit D in
theorem same_comp_comp {a b c : List (L × L)} {p : a = a} {q : b = b} {r : c = c}
    (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (g : (sequence b : ChainCategory S K d) ⟶ sequence c) :
    same p ≫ f ≫ same q ≫ g ≫ same r = f ≫ g := by
  simp only [same_rfl, Category.id_comp, Category.comp_id]

omit D in
theorem unit_last {c b e : List (L × L)} {f : (sequence [] : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence e : ChainCategory S K d) ⟶ sequence c} {p : c = (c ++ []) ++ []}
    {q : (c ++ b) ++ [] = e} {r : c = c}
    (h : same p ≫ beside (c ++ []) f ≫ perm (IntervalPerm.swapLast c [] b) ≫ same q ≫ g =
      same r) :
    perm (IntervalPerm.ofEq (List.append_nil c).symm) ≫ beside c f ≫
      perm (IntervalPerm.ofEq ((List.append_nil _).symm.trans q)) ≫ g = 𝟙 _ := by
  rw [perm_swapLast_nil, beside_congr (List.append_nil c)] at h
  simp only [Category.assoc, same_same_assoc] at h
  exact h

omit D in
theorem unit_first {c c' b e t : List (L × L)} (hc : c' = c)
    {f : (sequence [] : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence t : ChainCategory S K d) ⟶ sequence (c ++ e)} {p : c ++ e = (c' ++ e) ++ []}
    {q : (c' ++ b) ++ e = t} {r : c ++ e = c ++ e}
    (h : same p ≫ beside (c' ++ e) f ≫ perm (IntervalPerm.swapLast c' e b) ≫ same q ≫ g = same r) :
    perm (IntervalPerm.ofEq (List.append_nil (c ++ e)).symm) ≫ beside (c ++ e) f ≫
      perm (IntervalPerm.swapLast c e b) ≫ perm (IntervalPerm.ofEq (hc ▸ q)) ≫ g = 𝟙 _ := by
  subst hc
  exact h

omit D in
theorem zigzag_congr {c c' a b a' b' e : List (L × L)} (hc : c' = c)
    {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b'}
    {p : c ++ e = (c ++ e) ++ a} {q : (c ++ e) ++ b = (c' ++ a') ++ e}
    {r : (c' ++ b') ++ e = c ++ e}
    (h : same p ≫ beside (c ++ e) f ≫ same q ≫ between c' g e ≫ same r = 𝟙 _) :
    perm (IntervalPerm.ofEq p) ≫ beside (c ++ e) f ≫ perm (IntervalPerm.ofEq (hc ▸ q)) ≫
      between c g e ≫ perm (IntervalPerm.ofEq (hc ▸ r)) = 𝟙 _ := by
  subst hc
  exact h

omit D in
theorem closed_congr {c c' a b a' b' e t t' : List (L × L)} (hc : c' = c)
    {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b'}
    {p : (c ++ a) ++ e = (c' ++ a) ++ e} {q : (c' ++ b) ++ e = t ++ a'} {r : t ++ b' = t'} :
    same p ≫ between c' f e ≫ same q ≫ beside t g ≫ same r =
      between c f e ≫ perm (IntervalPerm.ofEq (hc ▸ q)) ≫ beside t g ≫
        perm (IntervalPerm.ofEq r) := by
  subst hc
  exact Category.id_comp _

omit D in
theorem beside_rotation (a c : L) (P : List L) (α : List (L × L)) {t : List (L × L)}
    {p : (α ++ arcs (a :: c :: P)) ++ [((a :: c :: P).getLast (List.cons_ne_nil _ _), a)] =
      α ++ (([] ++ arcs (a :: c :: P)) ++ [((a :: c :: P).getLast (List.cons_ne_nil _ _), a)])}
    {q : α ++ (([] ++ arcs ((c :: P) ++ [a])) ++ [(((c :: P) ++ [a]).getLast (by simp), c)]) = t}
    {r : (α ++ arcs ((c :: P) ++ [a])) ++ [(((c :: P) ++ [a]).getLast (by simp), c)] = t} :
    (same p ≫ perm ((IntervalPerm.refl α).append (IntervalFunctor.rotateFirst a c P [])) ≫ same q :
      (sequence _ : ChainCategory S K d) ⟶ _) =
        perm (IntervalFunctor.rotateFirst a c P α) ≫ same r := by
  subst q
  refine (perm_comp_assoc _ _ _).trans ((perm_comp _ _).trans (Eq.trans (congrArg perm ?_)
    (perm_comp _ _).symm))
  refine IntervalPerm.ext_pos fun i => ?_
  have h := i.isLt
  have e₁ := TheoryCalabiYau.pos_rotateFirst a c P [] (i := ⟨i.val - α.length, by
    simp only [List.length_append, length_arcs, List.length_cons, List.length_nil] at h ⊢
    omega⟩)
  simp only [List.length_append, length_arcs, List.length_cons, List.length_nil] at h e₁
  simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
    IntervalPerm.pos_refl]
  refine Eq.trans ?_ (TheoryCalabiYau.pos_rotateFirst a c P α i).symm
  by_cases h₁ : i.val < α.length
  · exact (dif_pos h₁).trans (if_pos h₁).symm
  · refine (dif_neg h₁).trans ?_
    refine (congrArg (α.length + ·) e₁).trans ?_
    grind

theorem closedOperation_apply (P : List L) (h : 3 ≤ P.length) (hP : P ≠ []) (c : List (L × L))
    (x : (double (homFamily X)).obj ((c ++ arcs P) ++ [(P.getLast hP, P.head hP)])) :
    (homIntervals (X := X)).closedOperation (fun g a => post X (beside a (D.disc g))) P h c x =
      post X (same (List.append_assoc c (arcs P) [(P.getLast hP, P.head hP)]) ≫
        beside c (closedDisc D.disc P h hP) ≫ same (List.append_nil c)) x := by
  refine (congrArg (fun y => post X (perm (IntervalPerm.ofEq (List.append_nil c)))
    (post X (beside c (D.disc (.pairing _ _))) (post X (perm (IntervalPerm.ofEq _)) y)))
      (D.actBetween_apply (.mult P h) c [(P.getLast hP, P.head hP)] x)).trans
        ((post_post₄ _ _ _ _ x).trans (congrArg (fun f => post X f x) ?_))
  rw [closedDisc_eq]
  simp only [beside_comp, beside_same, beside_between, Category.assoc, same_same_assoc, same_same]
  exact (closed_congr (List.append_nil c)).symm

theorem beside_unitDisc (c : List (L × L)) (P : List L) (h : 3 ≤ P.length) (i : ℕ)
    (hi : i + 1 < P.length) (e : P[i] = P[i + 1]) :
    beside c (unitDisc D.disc P h i hi e) =
      same (show c ++ (arcs (P.take (i + 1)) ++ arcs (P.drop (i + 1))) =
        ((c ++ arcs (P.take (i + 1))) ++ arcs (P.drop (i + 1))) ++ (Disc.unit P[i]).source from
          ((List.append_nil _).trans (List.append_assoc _ _ _)).symm) ≫
      beside ((c ++ arcs (P.take (i + 1))) ++ arcs (P.drop (i + 1))) (D.disc (.unit P[i])) ≫
        perm (IntervalPerm.swapLast (c ++ arcs (P.take (i + 1))) (arcs (P.drop (i + 1)))
          (Disc.unit P[i]).target) ≫
          same (show ((c ++ arcs (P.take (i + 1))) ++ (Disc.unit P[i]).target) ++
              arcs (P.drop (i + 1)) = c ++ (Disc.mult P h).source from
            (congrArg (· ++ _) (List.append_assoc _ _ _)).trans ((List.append_assoc _ _ _).trans
              (congrArg (c ++ ·) (nil_append_arcs_unit P i hi e)))) ≫
            beside c (D.disc (.mult P h)) := by
  rw [unitDisc]
  simp only [beside_comp, beside_same, beside_between, Category.assoc, same_same_assoc]
  simp only [between, Category.assoc, Disc.source, perm_swapLast_nil]
  exact same_same_assoc _ _ _

theorem beside_cyclic (a c : L) (P : List L) (h : 3 ≤ (a :: c :: P).length)
    (h' : 3 ≤ ((c :: P) ++ [a]).length) (α : List (L × L)) :
    same (List.append_assoc α (arcs (a :: c :: P)) [((a :: c :: P).getLast (List.cons_ne_nil _ _),
        (a :: c :: P).head (List.cons_ne_nil _ _))]) ≫
      beside α (closedDisc D.disc (a :: c :: P) h (List.cons_ne_nil _ _)) ≫
        same (List.append_nil α) = ((P.length : ℤ) + 1).negOnePow •
      (perm (IntervalFunctor.rotateFirst a c P α) ≫
        same (show (α ++ arcs ((c :: P) ++ [a])) ++ [(((c :: P) ++ [a]).getLast (by simp), c)] =
            α ++ (arcs ((c :: P) ++ [a]) ++ [(((c :: P) ++ [a]).getLast (by simp),
              ((c :: P) ++ [a]).head (by simp))]) from List.append_assoc _ _ _) ≫
        beside α (closedDisc D.disc ((c :: P) ++ [a]) h' (by simp)) ≫
          same (List.append_nil α)) := by
  have key := congrArg (beside α) (D.cyclic a c P h h')
  rw [beside_units_smul, beside_comp, beside_comp, beside_comp, beside_perm, beside_same,
    beside_same] at key
  rw [key]
  refine (comp_units_smul_comp _ _ _ _).trans (congrArg _ (regroup _ _ _ _ _ _ _ _ ?_))
  rw [same_same]
  exact beside_rotation a c P α

theorem relationTerm_apply (P : List L) (hP : 3 ≤ P.length) (r s : ℕ) (h : r + s < P.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length) (c : List (L × L))
    (x : (double (homFamily X)).obj (c ++ arcs P)) :
    (homIntervals (X := X)).relationTerm (fun g a => post X (beside a (D.disc g))) P (by omega) r s
      h hs hs' c x = post X (beside c (relationTerm D.disc P hP r s h hs hs')) x := by
  let g : Disc L := .mult (block P r s) (length_block P r s h hs)
  let g' : Disc L := .mult (outer P r s) (length_outer P r s h hs')
  refine (congrArg (fun y => post X (perm (IntervalPerm.ofEq _)) (post X (beside c (D.disc g'))
    (post X (perm (IntervalPerm.ofEq _)) y))) (D.actBetween_apply g (c ++ arcs (P.take (r + 1)))
      (arcs (P.drop (r + s))) _)).trans
        ((post_post₅ _ _ _ _ _ x).trans (congrArg (fun f => post X f x) ?_))
  rw [relationTerm]
  simp only [beside_comp, beside_same, beside_between, Category.assoc, same_same_assoc]
  rfl

theorem relationSum_apply (P : List L) (hP : 3 ≤ P.length) (c : List (L × L))
    (x : (double (homFamily X)).obj (c ++ arcs P)) :
    (homIntervals (X := X)).relationSum (fun g a => post X (beside a (D.disc g))) P (by omega) c x =
      ∑ r ∈ Finset.range P.length, ∑ s ∈ Finset.range P.length,
        if h : r + s < P.length ∧ 2 ≤ s ∧ s + 2 ≤ P.length then
          (((r : ℤ) + s * ((P.length : ℤ) - 1 - r - s)).negOnePow : ℤ) •
            post X (beside c (relationTerm D.disc P hP r s h.1 h.2.1 h.2.2)) x
        else 0 := by
  rw [IntervalFunctor.relationSum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hrs
  · rw [LinearMap.smul_apply, relationTerm_apply]
    rfl
  · rfl

/-- Composition with a morphism beside further intervals, as a linear function of the morphism. -/
def postBeside {a b : List (L × L)} (c : List (L × L)) (x : (double (homFamily X)).obj (c ++ a)) :
    ((sequence a : ChainCategory S K d) ⟶ sequence b) →ₗ[K]
      (double (homFamily X)).obj (c ++ b) where
  toFun f := post X (beside c f) x
  map_add' f g := by rw [beside_add, post_add]
  map_smul' r f := by rw [beside_smul, post_smul]; rfl

theorem post_beside_d (g : Disc L) (c : List (L × L))
    (x : (double (homFamily X)).obj (c ++ g.source)) :
    post X (beside c (ChainDGCategory.d _ _ (D.disc g))) x =
      (homIntervals (X := X)).discBoundary (fun g a => post X (beside a (D.disc g))) g c x := by
  cases g with
  | mult P h =>
    refine (congrArg (postBeside c x) (D.d_mult P h)).trans ?_
    refine Eq.trans ?_ (congrArg Neg.neg (D.relationSum_apply P h c x).symm)
    rw [map_neg, relationSum, map_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hrs
    · exact map_zsmul _ _ _
    · exact map_zero _
  | unit a => rw [D.d_unit, beside_zero, post_zero]; rfl
  | pairing a b => rw [D.d_pairing, beside_zero, post_zero]; rfl
  | copairing a b => rw [D.d_copairing, beside_zero, post_zero]; rfl

variable (X) in
/-- The extended Calabi–Yau category. -/
def values : UnitalExtendedCalabiYau.{u, u, u} K L d where
  toIntervalFunctor := homIntervals (X := X)
  act g a := post X (beside a (D.disc g))
  act_mem g a _ _ hx := post_mem (beside_mem (D.disc_mem g)) hx
  d_act g a x := by
    rw [d_post (beside_mem (D.disc_mem g)), d_beside]
    exact congrArg _ (D.post_beside_d g a x)
  act_perm g a b σ x := by
    rw [post_post, post_post, perm_beside]
  act_comparison g c a _ _ y _ := by simp
  act_act g h a x := by
    rw [actBetween_apply, actBetween_apply, post_post, post_post,
      between_beside (D.disc_mem g) (D.disc_mem h), post_units_smul]
  mult_unit_right a b α x := by
    have h := (beside_unitDisc D α [a, b, b] (by simp) 1 (by simp) rfl).symm.trans
      ((congrArg (beside α) (D.unit_right a b)).trans (beside_same _))
    refine (post_post₄ _ _ _ _ x).trans (Eq.trans (congrArg (fun f => post X f x) ?_) (post_id x))
    exact unit_last (c := α ++ [(a, b)]) (b := [(b, b)]) h
  mult_unit_left a b α x := by
    have h := (beside_unitDisc D α [a, a, b] (by simp) 0 (by simp) rfl).symm.trans
      ((congrArg (beside α) (D.unit_left a b)).trans (beside_same _))
    refine (post_post₅ _ _ _ _ _ x).trans
      (Eq.trans (congrArg (fun f => post X f x) ?_) (post_id x))
    exact unit_first (c := α) (e := [(a, b)]) (b := [(a, a)]) (List.append_nil α) h
  mult_unit_higher P hP i hi e α x := by
    have h := (beside_unitDisc D α P (by omega) i hi e).symm.trans
      ((congrArg (beside α) (D.unit_higher P hP i hi e)).trans beside_zero)
    refine (post_post₅ _ _ _ _ _ x).trans
      (Eq.trans (congrArg (fun f => post X f x) ?_) (post_zero x))
    refine Eq.trans (congrArg (perm (IntervalPerm.ofEq (List.append_nil _).symm) ≫ ·)
      (same_comp_eq_zero h)) Limits.comp_zero
  pairing_symm a b α x := by
    refine Eq.trans (congrArg (fun f => post X f x) ?_) (post_post _ _ x).symm
    have h := congrArg (beside α) (D.pairing_swap a b)
    simp only [beside_comp, beside_same, beside_perm] at h
    exact h.trans (same_comp_comp _ _)
  zigzag a b α x := by
    have h := congrArg (beside α) (D.zigzag a b)
    simp only [beside_comp, beside_same, beside_beside_eq_same, beside_between, beside_id,
      Category.assoc, same_same_assoc, same_same] at h
    refine (congrArg (post X (perm (IntervalPerm.ofEq _))) (D.actBetween_apply (.pairing a b) α
      [(a, b)] _)).trans ((post_post₅ _ _ _ _ _ x).trans
        (Eq.trans (congrArg (fun f => post X f x) ?_) (post_id x)))
    exact zigzag_congr (c := α) (e := [(a, b)]) (List.append_nil α) h
  cyclic a c P h h' α x := by
    refine (D.closedOperation_apply (a :: c :: P) h (List.cons_ne_nil _ _) α x).trans (Eq.trans ?_
      (congrArg (((P.length : ℤ) + 1).negOnePow • ·)
        ((D.closedOperation_apply ((c :: P) ++ [a]) h' (by simp) α _).trans
          (post_post _ _ x))).symm)
    exact (congrArg (fun f => post X f x) (D.beside_cyclic a c P h h' α)).trans
      (post_units_smul _ _ x)

end DiscSystem

end StatementNotions.OpenModuli.Universal

end
