import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.TwistedArrow.LeftFibration
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Twisted arrows of a category

The edgewise subdivision of the nerve of a category `C` is the nerve of the category of twisted
arrows of `C`, the category of elements of the functor `Hom` of two variables, and this
identification is over `Cᵒᵖ × C`.  The edgewise subdivision of a quasicategory is a quasicategory.

## Main results

* `SatakeTheory.isIso_twistedChains`: `S(N C) ≅ N (TwistedArrow C)`.
* `SatakeTheory.quasicategory_edgewiseSubdivision`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplexCategory

namespace SatakeTheory

variable {C : Type u} [Category.{v} C]

/-- The chain of twisted arrows of a chain of `C` between positions that move to the left and
positions that move to the right. -/
def twistedChain {N m : ℕ} (s : ComposableArrows C N) (l r : Fin (m + 1) → Fin (N + 1))
    (hl : Antitone l) (hr : Monotone r) (hlr : ∀ i, l i ≤ r i) :
    ComposableArrows (TwistedArrow C) m where
  obj i := ⟨(op (s.obj (l i)), s.obj (r i)), s.map (homOfLE (hlr i))⟩
  map {i j} f := ⟨((s.map (homOfLE (hl (leOfHom f)))).op, s.map (homOfLE (hr (leOfHom f)))), by
    change s.map _ ≫ s.map _ ≫ s.map _ = s.map _
    rw [← s.map_comp, ← s.map_comp]
    exact congrArg s.map (Subsingleton.elim _ _)⟩
  map_id i := CategoryOfElements.ext _ _ _
    (Prod.ext (Quiver.Hom.unop_inj (s.map_id _)) (s.map_id _))
  map_comp f g := CategoryOfElements.ext _ _ _ (Prod.ext
    (Quiver.Hom.unop_inj ((congrArg s.map (Subsingleton.elim _ _)).trans (s.map_comp _ _)))
    ((congrArg s.map (Subsingleton.elim _ _)).trans (s.map_comp _ _)))

/-- The first copies of the vertices run from the middle to the left. -/
theorem antitone_leftCopy {m : SimplexCategory} : Antitone (leftCopy (m := m)) := fun _ _ h =>
  h.eq_or_lt.elim (fun e => (congrArg leftCopy e).ge) fun h => (leftCopy_lt_leftCopy.2 h).le

/-- The second copies of the vertices run from the middle to the right. -/
theorem monotone_rightCopy {m : SimplexCategory} : Monotone (rightCopy (m := m)) := fun _ _ h =>
  h.eq_or_lt.elim (fun e => (congrArg rightCopy e).le) fun h => (rightCopy_lt_rightCopy.2 h).le

variable (C) in
/-- A chain of odd length of `C` as a chain of twisted arrows, from the middle outwards: the
comparison of the edgewise subdivision of the nerve with the nerve of the twisted arrows. -/
def twistedChains : SSet.edgewiseSubdivision.obj (nerve C) ⟶ nerve (TwistedArrow C) where
  app n := TypeCat.ofHom fun s => twistedChain (m := n.unop.len) s leftCopy rightCopy
    antitone_leftCopy monotone_rightCopy fun i => (leftCopy_lt_rightCopy i i).le
  naturality n n' f := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    have hl : (fun i => (edgewise.map f.unop).toOrderHom (leftCopy i)) =
        fun i => leftCopy (f.unop.toOrderHom i) := funext fun i => edgewise_map_leftCopy f.unop i
    have hr : (fun i => (edgewise.map f.unop).toOrderHom (rightCopy i)) =
        fun i => rightCopy (f.unop.toOrderHom i) := funext fun i => edgewise_map_rightCopy f.unop i
    have key : ∀ (l l' r r' : Fin (n'.unop.len + 1) → Fin ((edgewise.obj n.unop).len + 1))
        (hl : Antitone l) (hr : Monotone r) (hlr : ∀ i, l i ≤ r i)
        (hl' : Antitone l') (hr' : Monotone r') (hlr' : ∀ i, l' i ≤ r' i), l = l' → r = r' →
        twistedChain (C := C) s l r hl hr hlr = twistedChain s l' r' hl' hr' hlr' := by
      intros
      subst_vars
      rfl
    exact key _ _ _ _ ((edgewise.map f.unop).toOrderHom.monotone.comp_antitone antitone_leftCopy)
      ((edgewise.map f.unop).toOrderHom.monotone.comp monotone_rightCopy)
      (fun i => (edgewise.map f.unop).toOrderHom.monotone (leftCopy_lt_rightCopy i i).le)
      (antitone_leftCopy.comp_monotone f.unop.toOrderHom.monotone)
      (monotone_rightCopy.comp f.unop.toOrderHom.monotone)
      (fun i => (leftCopy_lt_rightCopy _ _).le) hl hr

/-- The morphisms of a chain between equal positions agree. -/
theorem heq_map_of_eq {N : ℕ} (s : ComposableArrows C N) {a b a' b' : Fin (N + 1)} (f : a ⟶ b)
    (f' : a' ⟶ b') (ha : a = a') (hb : b = b') : HEq (s.map f) (s.map f') := by
  subst ha hb
  rw [Subsingleton.elim f f']

/-- The comparison is over the second factor. -/
theorem twistedChains_snd {n : SimplexCategoryᵒᵖ}
    (s : (SSet.edgewiseSubdivision.obj (nerve C)).obj n) :
    (((twistedChains C).app n s : ComposableArrows (TwistedArrow C) n.unop.len) ⋙
        CategoryOfElements.π (Functor.hom C) ⋙ CategoryTheory.Prod.snd _ _ :
        ComposableArrows C n.unop.len) = ((nerve C).twistedDiagonal.app n s).2 := by
  rfl

/-- The comparison is over the first factor. -/
theorem twistedChains_fst {n : SimplexCategoryᵒᵖ}
    (s : (SSet.edgewiseSubdivision.obj (nerve C)).obj n) :
    (SSet.nerveOppositeIso C).hom.app n
      (((twistedChains C).app n s : ComposableArrows (TwistedArrow C) n.unop.len) ⋙
        CategoryOfElements.π (Functor.hom C) ⋙ CategoryTheory.Prod.fst _ _ :
        ComposableArrows Cᵒᵖ n.unop.len) = ((nerve C).twistedDiagonal.app n s).1 := by
  have h : ∀ i : Fin (n.unop.len + 1), leftCopy i.rev =
      (AugmentedSimplexCategory.inl' (rev.obj n.unop) n.unop).toOrderHom i := fun i => by
    rw [leftCopy, Fin.rev_rev]
  let s' : ComposableArrows C (edgewise.obj n.unop).len := s
  exact Functor.hext (fun i ↦ congrArg s'.obj (h i)) fun i j f ↦
    heq_map_of_eq s' _ _ (h i) (h j)

/-- The twisted arrows of a quasicategory form a left fibration. -/
theorem leftFibrations_twistedDiagonal (A : SSet.{u}) [SSet.Quasicategory A] :
    SSet.leftFibrations A.twistedDiagonal :=
  fun _ _ _ ⟨_, hn⟩ => SSet.TwistedArrow.isLeftFibration_twistedDiagonal A _ _ hn

/-- The edgewise subdivision of a quasicategory is a quasicategory. -/
theorem quasicategory_edgewiseSubdivision (A : SSet.{u}) [SSet.Quasicategory A] :
    SSet.Quasicategory (SSet.edgewiseSubdivision.obj A) := by
  have : SSet.Quasicategory A.op := SSet.JoyalHorn.quasicategory_op
  have : SSet.Quasicategory (A.op ⊗ A : SSet.{u}) := InfinityCat.quasicategory_tensorObj _ _
  have : SSet.InnerFibration A.twistedDiagonal := (leftFibrations_twistedDiagonal A).innerFibration
  exact SSet.quasicategory_of_innerFibration A.twistedDiagonal

/-- Two chains of odd length that agree on the two halves and in the middle are equal. -/
theorem eq_of_twistedDiagonal {n : SimplexCategoryᵒᵖ}
    (s t : (SSet.edgewiseSubdivision.obj (nerve C)).obj n)
    (h : (nerve C).twistedDiagonal.app n s = (nerve C).twistedDiagonal.app n t)
    (h₀ : Arrow.mk ((show ComposableArrows C (edgewise.obj n.unop).len from s).map
        (homOfLE (leftCopy_lt_rightCopy (m := n.unop) 0 0).le)) =
      Arrow.mk ((show ComposableArrows C (edgewise.obj n.unop).len from t).map
        (homOfLE (leftCopy_lt_rightCopy (m := n.unop) 0 0).le))) :
    s = t := by
  let s' : ComposableArrows C (edgewise.obj n.unop).len := s
  let t' : ComposableArrows C (edgewise.obj n.unop).len := t
  have hl : ∀ (a b : Fin (n.unop.len + 1)) (f : leftCopy a ⟶ leftCopy b),
      Arrow.mk (s'.map f) = Arrow.mk (t'.map f) := fun a b f =>
    congrArg (fun z : ComposableArrows C n.unop.len => Arrow.mk (z.map
      (homOfLE (strictMono_inl'.le_iff_le.1 (leOfHom f)) : a.rev ⟶ b.rev))) (congrArg Prod.fst h)
  have hr : ∀ (a b : Fin (n.unop.len + 1)) (f : rightCopy a ⟶ rightCopy b),
      Arrow.mk (s'.map f) = Arrow.mk (t'.map f) := fun a b f =>
    congrArg (fun z : ComposableArrows C n.unop.len => Arrow.mk (z.map
      (homOfLE (strictMono_inr'.le_iff_le.1 (leOfHom f)) : a ⟶ b))) (congrArg Prod.snd h)
  have key : ∀ p q (f : p ⟶ q), q.val ≤ p.val + 1 → Arrow.mk (s'.map f) = Arrow.mk (t'.map f) := by
    intro p q f hpq
    rcases exists_copy p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases exists_copy q with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact hl a b f
    · have ha : a = 0 := Fin.ext (by
        rw [leftCopy_val, rightCopy_val] at hpq
        have := a.isLt
        simp only [Fin.val_zero]
        omega)
      have hb : b = 0 := Fin.ext (by
        rw [leftCopy_val, rightCopy_val] at hpq
        simp only [Fin.val_zero]
        omega)
      subst ha hb
      exact h₀
    · exact absurd (leOfHom f) (leftCopy_lt_rightCopy b a).not_ge
    · exact hr a b f
  have hobj : ∀ p, s'.obj p = t'.obj p := fun p =>
    congrArg Comma.left (key p p (𝟙 p) (Nat.le_succ _))
  refine ComposableArrows.ext (F := s') (G := t') hobj fun i hi => ?_
  have := key _ _ (homOfLE (show (⟨i, by omega⟩ : Fin ((edgewise.obj n.unop).len + 1)) ≤
    ⟨i + 1, by omega⟩ from Nat.le_succ i)) le_rfl
  rw [Arrow.mk_eq_mk_iff] at this
  obtain ⟨h1, h2, h3⟩ := this
  exact h3

/-- **The twisted arrows of a category.**  The edgewise subdivision of the nerve of a small category
is the nerve of the category of elements of `Hom`. -/
theorem isIso_twistedChains (C : Type u) [SmallCategory C] : IsIso (twistedChains C) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((twistedChains C).app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun s t h => ?_, fun x => ?_⟩
    · refine eq_of_twistedDiagonal s t (Prod.ext ?_ ?_) ?_
      · exact (twistedChains_fst s).symm.trans ((congrArg (fun x : ComposableArrows (TwistedArrow C)
          n.unop.len => (SSet.nerveOppositeIso C).hom.app n (x ⋙
            CategoryOfElements.π (Functor.hom C) ⋙ CategoryTheory.Prod.fst _ _ :
            ComposableArrows Cᵒᵖ n.unop.len)) h).trans
          (twistedChains_fst t))
      · exact (twistedChains_snd s).symm.trans ((congrArg (fun x : ComposableArrows (TwistedArrow C)
          n.unop.len => (x ⋙ CategoryOfElements.π (Functor.hom C) ⋙
            CategoryTheory.Prod.snd _ _ : ComposableArrows C n.unop.len)) h).trans
          (twistedChains_snd t))
      · exact congrArg (fun x : ComposableArrows (TwistedArrow C) n.unop.len =>
          Arrow.mk (show (x.obj 0).1.1.unop ⟶ (x.obj 0).1.2 from (x.obj 0).2)) h
    · let x' : ComposableArrows (TwistedArrow C) n.unop.len := x
      let τ : ((nerve C).op ⊗ nerve C : SSet.{u}).obj n :=
        ((SSet.nerveOppositeIso C).hom.app n (x' ⋙ CategoryOfElements.π (Functor.hom C) ⋙
            CategoryTheory.Prod.fst _ _ : ComposableArrows Cᵒᵖ n.unop.len),
          (x' ⋙ CategoryOfElements.π (Functor.hom C) ⋙
            CategoryTheory.Prod.snd _ _ : ComposableArrows C n.unop.len))
      let e : (SSet.edgewiseSubdivision.obj (nerve C)) _⦋0⦌ :=
        ComposableArrows.mk₁ (show (x'.obj 0).1.1.unop ⟶ (x'.obj 0).1.2 from (x'.obj 0).2)
      have := InfinityCat.leftAnodyne_vertexZero n.unop.len _
        (leftFibrations_twistedDiagonal (nerve C))
      have he : (nerve C).twistedDiagonal.app _ e =
          ((nerve C).op ⊗ nerve C : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op τ := by
        refine Prod.ext ?_ ?_
        · refine ComposableArrows.ext₀ (C := C) (Eq.trans ?_
            (congrArg (fun i => (x'.obj i).1.1.unop) (Fin.rev_rev 0).symm))
          rfl
        · exact ComposableArrows.ext₀ (C := C) rfl
      have sq : CommSq (SSet.const e)
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[n.unop.len])
          (nerve C).twistedDiagonal (SSet.yonedaEquiv.symm τ) := ⟨by
        rw [SSet.const_comp, SSet.const_comp, he]
        exact congrArg SSet.const (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm⟩
      have hl : (SSet.edgewiseSubdivision.obj (nerve C)).map (SimplexCategory.const ⦋0⦌ n.unop 0).op
          (SSet.yonedaEquiv sq.lift) = e := by
        have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) sq.fac_left
        have hc : ∀ (X : SSet.{u}) (y : X _⦋0⦌), (SSet.const y).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = y := fun X y =>
          (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => X.map f.op y)
            (SimplexCategory.isTerminalZero.hom_ext _ _)).trans (Functor.map_id_apply X _ y)
        rw [SSet.const_comp] at h
        refine Eq.trans ?_ (((hc _ _).symm.trans h).trans (hc _ e))
        exact (NatTrans.naturality_apply sq.lift (SimplexCategory.const ⦋0⦌ n.unop 0).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))).symm
      refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
      have hd : (nerve C).twistedDiagonal.app n (SSet.yonedaEquiv sq.lift) = τ := by
        rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
      have hinj : Function.Injective ((SSet.nerveOppositeIso C).hom.app n) :=
        ((isIso_iff_bijective _).1 inferInstance).1
      refine InfinityCat.elements_simplex_ext (Functor.hom C) _ _ ?_ ?_
      · exact congrArg₂ Functor.prod'
          (hinj ((twistedChains_fst (SSet.yonedaEquiv sq.lift)).trans (congrArg Prod.fst hd)))
          ((twistedChains_snd (SSet.yonedaEquiv sq.lift)).symm.trans (congrArg Prod.snd hd))
      · exact congrArg (fun z : (SSet.edgewiseSubdivision.obj (nerve C)) _⦋0⦌ =>
          ((twistedChains C).app _ z : ComposableArrows (TwistedArrow C) 0).obj 0) hl
  exact NatIso.isIso_of_isIso_app _

end SatakeTheory
