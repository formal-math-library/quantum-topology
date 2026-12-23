import Canon.AlgebraicTopology.Quasicategory.KanExtension
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.SliceSeparated
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Right Kan extensions into the nerve of a category

A functor `Ψ : C ⟶ N(A)` with the identity counit is a right Kan extension of its restriction
along `F : D ⟶ C` exactly under the condition of ordinary category theory that is proved here to
suffice: every transformation from a restriction `F ≫ Y` to `F ≫ Ψ` extends in exactly one way to
a transformation from `Y` to `Ψ`.

## Main results

* `SSet.trivialFibrations_toUnit_homSpace_comma`: terminal vertices of a comma over a vertex, for
  simplicial sets separated by slices.
* `SSet.isRightKanExtension_nerve_of_existsUnique`: the criterion.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

noncomputable section

namespace SSet

variable {K X W : SSet.{u}}

/-- The map of the value at `t` of a curried map is its slice at `t`. -/
theorem homOfVertex_curry_app (G : K ⊗ W ⟶ X) (t : W _⦋0⦌) :
    homOfVertex ((curry G).app _ t) = lift (𝟙 K) (const t) ≫ G := by
  rw [homOfVertex, yonedaEquiv_symm_zero, ← const_comp t (curry G), uncurry_natural_left,
    uncurry_curry, lift_whiskerLeft_assoc, comp_const]

/-- Restriction of function complexes is precomposition. -/
theorem curry_comp_eHomWhiskerRight_eq {A A' : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ X) :
    curry k ≫ eHomWhiskerRight SSet f X = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- The map of a restricted vertex is the restricted map. -/
theorem homOfVertex_eHomWhiskerRight_app {A A' : SSet.{u}} (f : A' ⟶ A)
    (y : (sHom A X) _⦋0⦌) :
    homOfVertex ((eHomWhiskerRight SSet f X).app _ y) = f ≫ homOfVertex (C := A) (D := X) y := by
  have e : uncurry (yonedaEquiv.symm ((eHomWhiskerRight SSet f X).app _ y) :
      Δ[0] ⟶ (ihom A').obj X) = f ▷ Δ[0] ≫ uncurry (yonedaEquiv.symm y : Δ[0] ⟶ (ihom A).obj X) :=
    (congrArg uncurry ((yonedaEquiv_symm_comp y (eHomWhiskerRight SSet f X)).symm.trans
      ((congrArg (· ≫ eHomWhiskerRight SSet f X) (curry_uncurry _).symm).trans
        (curry_comp_eHomWhiskerRight_eq f _)))).trans (uncurry_curry _)
  change lift (𝟙 A') (stdSimplex.isTerminalObj₀.from A') ≫ uncurry _ = f ≫ lift (𝟙 A) _ ≫ uncurry _
  rw [e, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The map of the value at `t` of a family of vertices of a function complex is its slice. -/
theorem homOfVertex_app (f : W ⟶ (ihom K).obj X) (t : W _⦋0⦌) :
    homOfVertex (f.app _ t) = lift (𝟙 K) (const t) ≫ uncurry f := by
  conv_lhs => rw [← curry_uncurry f]
  exact homOfVertex_curry_app _ _

section Comma

variable {E B : SSet.{u}} (p : E ⟶ B) (q : Δ[0] ⟶ B)

/-- The constant map into arrows, after a map. -/
theorem comp_toEHomStdSimplexZero_eq (P : W ⟶ B) :
    P ≫ B.toEHomStdSimplexZero = curry (snd Δ[0] W ≫ P) :=
  ((congrArg (P ≫ ·) (show B.toEHomStdSimplexZero = curry (snd Δ[0] B) by ext n x; rfl)).trans
    (curry_natural_left P (snd Δ[0] B)).symm).trans (congrArg curry (whiskerLeft_snd _ _))

/-- An end of a family of arrows is its slice. -/
theorem comp_evVertex_eq_iff (i : Fin 2) (A : Δ[1] ⊗ W ⟶ B) (P : W ⟶ B) :
    curry A ≫ B.evVertex i = P ≫ B.toEHomStdSimplexZero ↔
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) ≫ A = P := by
  have e1 : curry A ≫ B.evVertex i =
      curry ((const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ▷ W ≫ A) :=
    curry_comp_eHomWhiskerRight_eq _ _
  constructor
  · intro c
    have c' := curry_injective ((e1.symm.trans c).trans (comp_toEHomStdSimplexZero_eq P))
    have c'' := congrArg (lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W) ≫ ·) c'
    simpa using c''
  · intro c
    refine e1.trans (Eq.trans (congrArg curry ?_) (comp_toEHomStdSimplexZero_eq P).symm)
    have hsnd : snd Δ[0] W ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) =
        (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ▷ W := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    rw [← c, ← hsnd, Category.assoc]

variable {F : SSet.{u}} (q' : F ⟶ B)

/-- The ends of the arrows of a family of vertices of a comma object. -/
theorem comma_slices (f : W ⟶ comma p q') :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ uncurry (f ≫ comma.toArrow p q') =
        f ≫ comma.toProd p q' ≫ fst _ _ ≫ p ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) ≫ uncurry (f ≫ comma.toArrow p q') =
        f ≫ comma.toProd p q' ≫ snd _ _ ≫ q' := by
  have c : comma.toArrow p q' ≫ lift (B.evVertex 0) (B.evVertex 1) =
      comma.toProd p q' ≫ ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q' ≫ B.toEHomStdSimplexZero)) :=
    pullback.condition
  refine ⟨(comp_evVertex_eq_iff 0 _ _).1 ?_, (comp_evVertex_eq_iff 1 _ _).1 ?_⟩
  · refine ((congrArg (· ≫ B.evVertex 0) (curry_uncurry _)).trans (Category.assoc _ _ _)).trans ?_
    refine Eq.trans ?_ (show f ≫ comma.toProd p q' ≫ fst _ _ ≫ p ≫ B.toEHomStdSimplexZero = _ by
      simp only [Category.assoc])
    refine congrArg (f ≫ ·) ?_
    exact ((congrArg (_ ≫ ·) (lift_fst (B.evVertex 0) (B.evVertex 1))).symm.trans
      ((Category.assoc _ _ _).symm.trans (c =≫ fst _ _))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensorHom_fst _ _)))
  · refine ((congrArg (· ≫ B.evVertex 1) (curry_uncurry _)).trans (Category.assoc _ _ _)).trans ?_
    refine Eq.trans ?_ (show f ≫ comma.toProd p q' ≫ snd _ _ ≫ q' ≫ B.toEHomStdSimplexZero = _ by
      simp only [Category.assoc])
    refine congrArg (f ≫ ·) ?_
    exact ((congrArg (_ ≫ ·) (lift_snd (B.evVertex 0) (B.evVertex 1))).symm.trans
      ((Category.assoc _ _ _).symm.trans (c =≫ snd _ _))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensorHom_snd _ _)))

/-- A family of arrows with the ends `g ≫ p` and `r ≫ q'` is a family of vertices of the comma
object. -/
theorem exists_comma_lift (A : Δ[1] ⊗ W ⟶ B) (g : W ⟶ E) (r : W ⟶ F)
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ A = g ≫ p)
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) ≫ A = r ≫ q') :
    ∃ d : W ⟶ comma p q', d ≫ comma.toArrow p q' = curry A ∧
      d ≫ comma.toProd p q' = lift g r := by
  have c : curry A ≫ lift (B.evVertex 0) (B.evVertex 1) =
      lift g r ≫ ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q' ≫ B.toEHomStdSimplexZero)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        ((comp_evVertex_eq_iff 0 A (g ≫ p)).2 h0))).trans ?_
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_fst _ _)).trans ?_)).symm
      exact (lift_fst_assoc _ _ _).trans (Category.assoc _ _ _).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((comp_evVertex_eq_iff 1 A (r ≫ q')).2 h1))).trans ?_
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_snd _ _)).trans ?_)).symm
      exact (lift_snd_assoc _ _ _).trans (Category.assoc _ _ _).symm
  exact ⟨pullback.lift _ _ c, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- A vertex of a comma over a point is determined by its arrow and its first component. -/
theorem comma_vertex_ext (q : Δ[0] ⟶ B) {z z' : (comma p q) _⦋0⦌}
    (e1 : homOfVertex (C := Δ[1]) (D := B) ((comma.toArrow p q).app _ z) =
      homOfVertex (C := Δ[1]) (D := B) ((comma.toArrow p q).app _ z'))
    (e2 : (comma.toProd p q ≫ fst _ _).app _ z = (comma.toProd p q ≫ fst _ _).app _ z') :
    z = z' := by
  apply SSet.yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ ?_
  · change yonedaEquiv.symm z ≫ comma.toArrow p _ = yonedaEquiv.symm z' ≫ comma.toArrow p _
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg yonedaEquiv.symm ((diagramVertex_homOfVertex_eq _).symm.trans
      ((congrArg diagramVertex e1).trans (diagramVertex_homOfVertex_eq _)))
  · change yonedaEquiv.symm z ≫ comma.toProd p _ = yonedaEquiv.symm z' ≫ comma.toProd p _
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg yonedaEquiv.symm (Prod.ext e2 (stdSimplex.ext _ _ fun j =>
      Subsingleton.elim (α := Fin 1) _ _))

/-- A vertex `v` of `p ↓ q` over a vertex `b` of `B`, with constant arrow and first component `x`,
is terminal when every arrow `p y ⟶ b` lifts to exactly one edge `y ⟶ x`, for simplicial sets
separated by slices, `B` being rigid. -/
theorem trivialFibrations_toUnit_homSpace_comma (hE : SliceSeparated E) (hB : SliceSeparated B)
    (hR : SquareRigid B) {b : B _⦋0⦌} (hq : q = const b) {x : E _⦋0⦌} (v : (comma p q) _⦋0⦌)
    (hvx : (comma.toProd p q ≫ fst _ _).app _ v = x)
    (hvb : homOfVertex (C := Δ[1]) (D := B) ((comma.toArrow p q).app _ v) = const b)
    (h : ∀ (y : E _⦋0⦌) (e : Δ[1] ⟶ B), e.app _ (stdSimplex.obj₀Equiv.symm 0) = p.app _ y →
      e.app _ (stdSimplex.obj₀Equiv.symm 1) = b → ∃! g : Δ[1] ⟶ E,
        g.app _ (stdSimplex.obj₀Equiv.symm 0) = y ∧ g.app _ (stdSimplex.obj₀Equiv.symm 1) = x ∧
          g ≫ p = e)
    (w : (comma p q) _⦋0⦌) : trivialFibrations (toUnit (homSpace (comma p q) w v)) := by
  subst hq
  set a : Δ[1] ⟶ B := homOfVertex (C := Δ[1]) (D := B) ((comma.toArrow p (const b)).app _ w) with ha
  set y : E _⦋0⦌ := (comma.toProd p (const b) ≫ fst _ _).app _ w
  have hw := comma_slices p (const b : Δ[0] ⟶ B)
    (const w : Δ[0] ⟶ comma p (const b : Δ[0] ⟶ B))
  have hend (i : Fin 2) : a.app _ (stdSimplex.obj₀Equiv.symm i) =
      (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[0]) ≫ uncurry
        ((const w : Δ[0] ⟶ _) ≫ comma.toArrow p (const b))).app _
        (stdSimplex.obj₀Equiv.symm 0) := by
    have e : a = lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        uncurry ((const w : Δ[0] ⟶ _) ≫ comma.toArrow p (const b)) := by
      refine (congrArg (homOfVertex (C := Δ[1]) (D := B)) ?_).trans
        (homOfVertex_app ((const w : Δ[0] ⟶ _) ≫ comma.toArrow p (const b))
          (stdSimplex.obj₀Equiv.symm 0))
      exact congrArg ((comma.toArrow p (const b)).app _)
        (const_app_vertex_zero w (stdSimplex.obj₀Equiv.symm 0)).symm
    rw [app_lift_const, e, app_const_lift]
  have ha0 : a.app _ (stdSimplex.obj₀Equiv.symm 0) = p.app _ y := by
    rw [hend, hw.1, const_comp, const_app_vertex_zero]
    rfl
  have ha1 : a.app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
    rw [hend, hw.2, ← Category.assoc, ← Category.assoc, comp_const, const_app_vertex_zero]
  obtain ⟨g, ⟨hg0, hg1, hgp⟩, hguniq⟩ := h y a ha0 ha1
  have hQ : SliceSeparated (comma p (const b : Δ[0] ⟶ B)) :=
    hE.comma (.of_isTerminal stdSimplex.isTerminalObj₀) hB p _
  obtain ⟨d, hdA, hdP⟩ := exists_comma_lift p (const b : Δ[0] ⟶ B) (InfinityCat.supSquare ≫ a) g
    (stdSimplex.isTerminalObj₀.from Δ[1])
    (by rw [← Category.assoc, InfinityCat.lift_zero_const_supSquare, Category.id_comp, hgp])
    (by rw [← Category.assoc, InfinityCat.lift_one_const_supSquare, const_comp, ha1, comp_const])
  refine hQ.trivialFibrations_toUnit_homSpace d (comma_vertex_ext p _ ?_ ?_)
    (comma_vertex_ext p _ ?_ ?_) ?_
  · rw [← NatTrans.comp_app_apply, hdA]
    erw [homOfVertex_curry_app]
    rw [← Category.assoc,
      InfinityCat.lift_const_zero_supSquare, Category.id_comp]
  · rw [← NatTrans.comp_app_apply, ← Category.assoc, hdP, lift_fst, hg0]
  · rw [← NatTrans.comp_app_apply, hdA]
    erw [homOfVertex_curry_app]
    rw [← Category.assoc,
      InfinityCat.lift_const_one_supSquare, const_comp, ha1, hvb]
  · rw [← NatTrans.comp_app_apply, ← Category.assoc, hdP, lift_fst, hg1, hvx]
  intro e he0 he1
  have hslice (i : Fin 2) {z : (comma p (const b : Δ[0] ⟶ B)) _⦋0⦌}
      (hz : e.app _ (stdSimplex.obj₀Equiv.symm i) = z) :
      lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm i)) ≫
          uncurry (e ≫ comma.toArrow p (const b)) =
        homOfVertex (C := Δ[1]) (D := B) ((comma.toArrow p (const b)).app _ z) := by
    subst hz
    exact (homOfVertex_app (e ≫ comma.toArrow p (const b)) (stdSimplex.obj₀Equiv.symm i)).symm
  have hs := comma_slices p (const b : Δ[0] ⟶ B) e
  have hsb : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫
      uncurry (e ≫ comma.toArrow p (const b)) = const b := by
    rw [hs.2, ← Category.assoc, ← Category.assoc, comp_const]
  have hA : uncurry (e ≫ comma.toArrow p (const b)) =
      uncurry (d ≫ comma.toArrow p (const b)) → e ≫ comma.toProd p (const b) ≫ fst _ _ = g →
        e = d := by
    intro h1 h2
    refine pullback.hom_ext (uncurry_injective h1) ?_
    change e ≫ comma.toProd p (const b) = d ≫ comma.toProd p (const b)
    rw [hdP]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h2)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hep : (e ≫ comma.toProd p (const b) ≫ fst _ _) ≫ p = a := by
    rw [Category.assoc, Category.assoc, ← hs.1, hR _ b hsb ((hslice 1 he1).trans hvb)]
    exact hslice 0 he0
  have heg : e ≫ comma.toProd p (const b) ≫ fst _ _ = g := by
    refine hguniq _ ⟨?_, ?_, hep⟩
    · rw [NatTrans.comp_app_apply, he0]
    · rw [NatTrans.comp_app_apply, he1, hvx]
  have hdu : uncurry (d ≫ comma.toArrow p (const b)) = InfinityCat.supSquare ≫ a :=
    (congrArg uncurry hdA).trans (uncurry_curry _)
  refine hA (hB _ _ (fun t => ?_) fun t => ?_) heg
  all_goals
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [hdu]
    fin_cases i
  · dsimp only [Fin.zero_eta]
    rw [← Category.assoc _ InfinityCat.supSquare a, InfinityCat.lift_zero_const_supSquare,
      Category.id_comp, hs.1, ← Category.assoc, ← Category.assoc, Category.assoc e, hep]
  · dsimp only [Fin.mk_one]
    rw [← Category.assoc _ InfinityCat.supSquare a, InfinityCat.lift_one_const_supSquare,
      const_comp, ha1, hsb]
  · dsimp only [Fin.zero_eta]
    rw [← Category.assoc _ InfinityCat.supSquare a, InfinityCat.lift_const_zero_supSquare,
      Category.id_comp, hslice 0 he0]
  · dsimp only [Fin.mk_one]
    rw [← Category.assoc _ InfinityCat.supSquare a, InfinityCat.lift_const_one_supSquare,
      const_comp, ha1, hslice 1 he1, hvb]

/-- An edge at a terminal vertex `v` of `p ↓ q` with constant arrow, given by an edge of `E` that
`p` makes constant, is constant in the nerve of a category. -/
theorem comp_eq_const_of_comma {A : Type u} [SmallCategory A] {b : B _⦋0⦌} (hq : q = const b)
    {x : E _⦋0⦌} (v : (comma p q) _⦋0⦌) (hvx : (comma.toProd p q ≫ fst _ _).app _ v = x)
    (hvb : homOfVertex (C := Δ[1]) (D := B) ((comma.toArrow p q).app _ v) = const b)
    (hv : trivialFibrations (toUnit (homSpace (comma p q) v v))) (g : Δ[1] ⟶ E)
    (g0 : g.app _ (stdSimplex.obj₀Equiv.symm 0) = x)
    (g1 : g.app _ (stdSimplex.obj₀Equiv.symm 1) = x)
    (hgp : g ≫ p = const b) (π : E ⟶ nerve A) : g ≫ π = const (π.app _ x) := by
  subst hq
  obtain ⟨d, hdA, hdP⟩ := exists_comma_lift p (const b : Δ[0] ⟶ B)
    (const b : Δ[1] ⊗ Δ[1] ⟶ B) g (stdSimplex.isTerminalObj₀.from Δ[1])
    ((comp_const _ _).trans hgp.symm) ((comp_const _ _).trans (comp_const _ _).symm)
  have hend (t : (Δ[1] : SSet.{u}) _⦋0⦌) (ht : g.app _ t = x) : d.app _ t = v := by
    refine comma_vertex_ext p (const b : Δ[0] ⟶ B) ?_ ?_
    · rw [← NatTrans.comp_app_apply, hdA]
      exact ((homOfVertex_curry_app _ _).trans (comp_const _ _)).trans hvb.symm
    · rw [← NatTrans.comp_app_apply, ← Category.assoc, hdP, lift_fst, ht, hvx]
  have key := comp_eq_of_trivialFibrations_toUnit_homSpace hv
    (comma.toProd p (const b : Δ[0] ⟶ B) ≫ fst _ _ ≫ π) d (const v) (hend _ g0) (hend _ g1)
    (const_app_vertex_zero _ _) (const_app_vertex_zero _ _)
  rw [reassoc_of% hdP, lift_fst_assoc, const_comp] at key
  rw [key, ← hvx]
  rfl

end Comma

/-- A functor `Ψ` into the nerve of a category, with the identity counit, is a right Kan
extension of its restriction along `F` when every transformation from a restriction `F ≫ Y` to
`F ≫ Ψ` is the restriction of exactly one transformation from `Y` to `Ψ`. -/
theorem isRightKanExtension_nerve_of_existsUnique {C D : SSet.{u}} [hC : Quasicategory C]
    [hD : Quasicategory D] {A : Type u} [SmallCategory A] (F : D ⟶ C) (Ψ : C ⟶ nerve A)
    (h : ∀ (Y : C ⟶ nerve A) (e : D ⊗ Δ[1] ⟶ nerve A),
      lift (𝟙 D) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ e = F ≫ Y →
      lift (𝟙 D) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ e = F ≫ Ψ →
      ∃! g : C ⊗ Δ[1] ⟶ nerve A,
        lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ g = Y ∧
          lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ g = Ψ ∧ F ▷ Δ[1] ≫ g = e) :
    IsRightKanExtension F (F ≫ Ψ) Ψ (snd _ _ ≫ F ≫ Ψ) := by
  refine ⟨hC, hD, inferInstance, ?_⟩
  have hq : (curry (fst D Δ[0] ≫ F ≫ Ψ) : Δ[0] ⟶ sHom D (nerve A)) =
      const (diagramVertex (F ≫ Ψ)) := by
    rw [← yonedaEquiv_symm_zero, diagramVertex, Equiv.symm_apply_apply]
  set B := sHom D (nerve A)
  set p := eHomWhiskerRight SSet F (nerve A)
  have hΨ : (curry (fst C Δ[0] ≫ Ψ) : Δ[0] ⟶ sHom C (nerve A)) ≫ p =
      const (diagramVertex (F ≫ Ψ)) := by
    rw [← hq]
    exact (curry_comp_eHomWhiskerRight_eq _ _).trans
      (congrArg curry (whiskerRight_fst_assoc _ _ _))
  obtain ⟨d, hdA, hdP⟩ := exists_comma_lift p
    (curry (fst D Δ[0] ≫ F ≫ Ψ) : Δ[0] ⟶ B)
    (const (diagramVertex (F ≫ Ψ))) (curry (fst C Δ[0] ≫ Ψ)) (𝟙 _)
    ((comp_const _ _).trans hΨ.symm)
    ((comp_const _ _).trans (hq.symm.trans (Category.id_comp _).symm))
  refine ⟨yonedaEquiv d, ?_, ?_, ?_⟩
  · rw [Equiv.symm_apply_apply]
    refine hdA.trans (congrArg curry ?_)
    refine ((comp_const (fst Δ[1] Δ[0] ≫ stdSimplex.isTerminalObj₀.from _) _).symm.trans
      (congrArg (_ ≫ ·) hq.symm)).trans ?_
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    simp [← Category.assoc]
  · rw [Equiv.symm_apply_apply]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) hdP)).trans (lift_fst _ _)
  refine trivialFibrations_toUnit_homSpace_comma p _ (sliceSeparated_nerve.ihom C)
    (sliceSeparated_nerve.ihom D) (squareRigid_nerve.ihom sliceSeparated_nerve D) hq
    (x := diagramVertex Ψ) _ ?_ ?_ fun y e he0 he1 => ?_
  · rw [← yonedaEquiv_comp]
    exact congrArg yonedaEquiv
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) hdP)).trans (lift_fst _ _))
  · rw [← yonedaEquiv_comp, hdA]
    exact (congrArg homOfVertex (congrArg yonedaEquiv (congrArg curry (comp_const (fst Δ[1] Δ[0])
      (diagramVertex (F ≫ Ψ))).symm))).trans (homOfVertex_diagramVertex_eq _)
  obtain ⟨g, ⟨g0, g1, g2⟩, gu⟩ := h (homOfVertex (C := C) (D := nerve A) y) (uncurry e)
    (((homOfVertex_app e _).symm.trans (congrArg homOfVertex he0)).trans
      (homOfVertex_eHomWhiskerRight_app F y))
    (((homOfVertex_app e _).symm.trans (congrArg homOfVertex he1)).trans
      (homOfVertex_diagramVertex_eq _))
  refine ⟨curry g, ⟨?_, ?_, ?_⟩, fun g' hg' => ?_⟩
  · exact ((diagramVertex_homOfVertex_eq _).symm.trans
      (congrArg diagramVertex ((homOfVertex_curry_app g _).trans g0))).trans
        (diagramVertex_homOfVertex_eq y)
  · exact (diagramVertex_homOfVertex_eq _).symm.trans
      (congrArg diagramVertex ((homOfVertex_curry_app g _).trans g1))
  · exact (curry_comp_eHomWhiskerRight_eq F g).trans ((congrArg curry g2).trans (curry_uncurry e))
  · refine (curry_uncurry g').symm.trans (congrArg curry (gu _ ⟨?_, ?_, ?_⟩))
    · exact (homOfVertex_app g' _).symm.trans (congrArg homOfVertex hg'.1)
    · exact ((homOfVertex_app g' _).symm.trans (congrArg homOfVertex hg'.2.1)).trans
        (homOfVertex_diagramVertex_eq _)
    · apply curry_injective
      exact ((curry_comp_eHomWhiskerRight_eq F (uncurry g')).symm.trans
        (congrArg (· ≫ eHomWhiskerRight SSet F (nerve A)) (curry_uncurry g'))).trans
          (hg'.2.2.trans (curry_uncurry e).symm)

/-- For a right Kan extension into the nerve of a category with the identity counit, a
transformation of `Ψ` to itself that is the identity after restriction is the identity. -/
theorem eq_const_of_isRightKanExtension_nerve {C D : SSet.{u}} {A : Type u} [SmallCategory A]
    (F : D ⟶ C) (Ψ : C ⟶ nerve A) (h : IsRightKanExtension F (F ≫ Ψ) Ψ (snd _ _ ≫ F ≫ Ψ))
    (g : C ⊗ Δ[1] ⟶ nerve A)
    (g0 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ g = Ψ)
    (g1 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ g = Ψ)
    (g2 : F ▷ Δ[1] ≫ g = fst _ _ ≫ F ≫ Ψ) (c : C _⦋0⦌) :
    lift (const c) (𝟙 Δ[1]) ≫ g = const (Ψ.app _ c) := by
  obtain ⟨-, -, -, v, hvA, hvP, hv⟩ := h
  have hcurry : curry (fst D Δ[1] ≫ F ≫ Ψ) =
      (const (diagramVertex (F ≫ Ψ)) : Δ[1] ⟶ sHom D (nerve A)) := by
    refine Eq.trans ?_ (comp_const (stdSimplex.isTerminalObj₀.from Δ[1]) _)
    rw [← yonedaEquiv_symm_zero, diagramVertex, Equiv.symm_apply_apply]
    exact (congrArg curry (whiskerLeft_fst_assoc _ _ _).symm).trans (curry_natural_left _ _)
  have key := comp_eq_const_of_comma (eHomWhiskerRight SSet F (nerve A))
    (curry (fst D Δ[0] ≫ F ≫ Ψ)) (b := diagramVertex (F ≫ Ψ)) ?_ (x := diagramVertex Ψ) v ?_ ?_
    (hv v) (curry g) ?_ ?_ ?_ (evalAt (nerve A) c)
  · refine ((congrArg (lift (const c) (𝟙 _) ≫ ·) (uncurry_curry g).symm).trans
      (lift_const_uncurry_eq c (curry g))).trans (key.trans (congrArg const ?_))
    exact evalAt_app_diagramVertex Ψ c
  · exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (yonedaEquiv_symm_zero _)
  · exact ((Equiv.apply_symm_apply SSet.yonedaEquiv _).symm.trans
      (congrArg yonedaEquiv (yonedaEquiv_symm_comp v _).symm)).trans (congrArg yonedaEquiv hvP)
  · refine (congrArg (homOfVertex (C := Δ[1]) (D := sHom D (nerve A)))
      (((Equiv.apply_symm_apply SSet.yonedaEquiv _).symm.trans
        (congrArg yonedaEquiv (yonedaEquiv_symm_comp v _).symm)).trans 
          (congrArg yonedaEquiv hvA))).trans ?_
    refine Eq.trans ?_ hcurry
    refine (congrArg (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·)
      ((congrArg uncurry (Equiv.symm_apply_apply SSet.yonedaEquiv _)).trans
        (uncurry_curry _))).trans ?_
    refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
    simp
  · exact (diagramVertex_homOfVertex_eq _).symm.trans
      (congrArg diagramVertex ((homOfVertex_curry_app g _).trans g0))
  · exact (diagramVertex_homOfVertex_eq _).symm.trans
      (congrArg diagramVertex ((homOfVertex_curry_app g _).trans g1))
  · exact ((curry_comp_eHomWhiskerRight_eq F g).trans (congrArg curry g2)).trans hcurry

end SSet

end
