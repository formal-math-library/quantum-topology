import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.StrictSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Fibres over contractible Kan complexes and transport of their classes of paths

The fibre of a Kan fibration over a contractible Kan complex is weakly equivalent to the total
space. So for a Kan fibration `q : E ⟶ M` and a map `c : C ⟶ M` from a contractible Kan complex,
the simplices of `E` over the image of `C` have the classes of paths of any fibre: two paths out
of one of them into a fibre, lying over paths in `C`, differ by a unique class of paths in the
fibre.

## Main definitions

* `Canon.overPaths`: the pairs `(x, y)` with `q y = c x`.
* `Canon.overPaths.transport`: the class in a fibre of the difference of two paths into it.
* `Canon.overPaths.IsOver`: lying over the image of `c`, the base given by a retraction of `c`.
* `Canon.overPaths.difference`: the same class, for two paths in `E` lying over the image.

## Main results

* `Canon.isWeakEquivalence_of_isPullback_const`
* `Canon.overPaths.transport_eq_iff`, `Canon.overPaths.map_transport`
* `Canon.overPaths.map_difference`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Canon

/-- The inclusion of the fibre over a point of a contractible Kan complex is a weak
equivalence. -/
theorem isWeakEquivalence_of_isPullback_const {L P X : SSet.{0}} [SSet.KanComplex X]
    (hX : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from X)) {p : P ⟶ X} [Fibration p]
    {x : X _⦋0⦌} {i : L ⟶ P}
    (sq : IsPullback i (SSet.stdSimplex.isTerminalObj₀.from L) p (SSet.const x)) :
    IsWeakEquivalence i := by
  have := kanComplex_point
  refine IsWeakEquivalence.of_isPullback ((IsWeakEquivalence.comp_iff_left hX).1 ?_) sq
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.const x ≫ _) (𝟙 Δ[0])]
  exact IsWeakEquivalence.id _

variable {C E M : SSet.{0}} (q : E ⟶ M) (c : C ⟶ M)

/-- The pairs of a simplex `x` of `C` and a simplex of `E` over `c x`. -/
def overPaths : (C ⊗ E).Subcomplex where
  obj l := {z | q.app l z.2 = c.app l z.1}
  map {l l'} f z hz := by
    show q.app l' (E.map f z.2) = c.app l' (C.map f z.1)
    rw [NatTrans.naturality_apply c f, NatTrans.naturality_apply q f]
    exact congrArg (M.map f) hz

namespace overPaths

variable {q c}

/-- The base point of a pair. -/
def base : (overPaths q c : SSet.{0}) ⟶ C :=
  (overPaths q c).ι ≫ fst C E

theorem isPullback_base :
    IsPullback ((overPaths q c).ι ≫ snd C E) base q c := by
  refine IsPullback.of_isLimit' ⟨SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun z ↦ z.2⟩ ?_
  refine Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ SSet.Subcomplex.lift (lift s.snd s.fst) fun l ↦ by
      rintro _ ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition l) x)
    (fun s ↦ SSet.hom_ext fun l ↦ rfl) (fun s ↦ SSet.hom_ext fun l ↦ rfl) fun s m h₁ h₂ ↦ ?_
  refine (cancel_mono (overPaths q c).ι).1 (Eq.trans ?_ (SSet.Subcomplex.lift_ι _ _).symm)
  exact CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, Category.assoc]; exact h₂)
    (by rw [lift_snd, Category.assoc]; exact h₁)

instance fibration_base [Fibration q] : Fibration (base (q := q) (c := c)) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.of_isPullback isPullback_base
      ((SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance))

instance kanComplex [SSet.KanComplex C] [Fibration q] :
    SSet.KanComplex (overPaths q c : SSet.{0}) :=
  isFibrant_of_fibration base

variable {x₀ : C _⦋0⦌} {L : E.Subcomplex}
  (hL : ∀ l y, y ∈ L.obj l ↔ q.app l y = c.app l ((SSet.const (X := E) x₀).app l y))

/-- The fibre over `x₀` among the pairs. -/
def incl : (L : SSet.{0}) ⟶ overPaths q c :=
  SSet.Subcomplex.lift (lift (SSet.const x₀) L.ι) fun l ↦ by
    rintro _ ⟨y, rfl⟩
    exact (hL l y.1).1 y.2

theorem isPullback_incl :
    IsPullback (incl hL) (SSet.stdSimplex.isTerminalObj₀.from (L : SSet.{0}))
      (base (q := q) (c := c)) (SSet.const x₀) := by
  refine IsPullback.of_isLimit' ⟨SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun y ↦ rfl⟩ ?_
  refine Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ SSet.Subcomplex.lift (s.fst ≫ (overPaths q c).ι ≫ snd C E) fun l ↦ by
      rintro _ ⟨x, rfl⟩
      refine (hL l _).2 ((s.fst.app l x).2.trans (congrArg (c.app l) ?_))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition l) x)
    (fun s ↦ ?_) (fun s ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m hm _ ↦ ?_
  · refine (cancel_mono (overPaths q c).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · refine Eq.trans ?_ (Eq.trans s.condition.symm (Category.assoc _ _ _).symm)
      exact SSet.hom_ext fun l ↦ rfl
    · exact SSet.hom_ext fun l ↦ rfl
  · refine (cancel_mono L.ι).1 (Eq.trans ?_ (SSet.Subcomplex.lift_ι _ _).symm)
    rw [← hm]
    exact SSet.hom_ext fun l ↦ rfl

include hL in
theorem kanComplex_fibre [SSet.KanComplex C] [Fibration q] :
    SSet.KanComplex (L : SSet.{0}) := by
  have := kanComplex_point
  have : Fibration (SSet.stdSimplex.isTerminalObj₀.from (L : SSet.{0})) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (MorphismProperty.of_isPullback (isPullback_incl hL)
        ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  exact isFibrant_of_fibration (SSet.stdSimplex.isTerminalObj₀.from (L : SSet.{0}))


/-! When `c` has a retraction `r` the base of a simplex over `c` is determined by it, so the
difference of two paths depends on the paths in `E` alone. -/

variable (q c) in
/-- A simplex lies over the image of `c`, its base being given by the retraction `r`. -/
def IsOver (r : M ⟶ C) {l : SimplexCategoryᵒᵖ} (y : E.obj l) : Prop :=
  q.app l y = c.app l (r.app l (q.app l y))

variable {r : M ⟶ C} (hr : c ≫ r = 𝟙 C)

include hr in
/-- A simplex over `c x` lies over the image of `c` and has base `x`. -/
theorem isOver_of_eq {l : SimplexCategoryᵒᵖ} {y : E.obj l} {x : C.obj l}
    (h : q.app l y = c.app l x) : IsOver q c r y ∧ r.app l (q.app l y) = x := by
  have e : r.app l (q.app l y) = x :=
    (congrArg (r.app l) h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hr l) x)
  exact ⟨h.trans (congrArg (c.app l) e.symm), e⟩

/-- The pair of a simplex over the image of `c` and its base. -/
def pair {l : SimplexCategoryᵒᵖ} (y : E.obj l) (h : IsOver q c r y) :
    (overPaths q c : SSet.{0}).obj l :=
  ⟨(r.app l (q.app l y), y), h⟩

theorem IsOver.base_map {l l' : SimplexCategoryᵒᵖ} (a : l ⟶ l') (y : E.obj l) :
    r.app l' (q.app l' (E.map a y)) = C.map a (r.app l (q.app l y)) := by
  rw [NatTrans.naturality_apply q a, NatTrans.naturality_apply r a]

/-- Lying over the image passes to faces and degeneracies. -/
theorem IsOver.map_simplex {l l' : SimplexCategoryᵒᵖ} (a : l ⟶ l') {y : E.obj l}
    (h : IsOver q c r y) : IsOver q c r (E.map a y) :=
  ((overPaths q c).map a (pair y h).2).trans (congrArg (c.app l') (IsOver.base_map a y).symm)

variable {y : E _⦋0⦌} {σ σ' : (L : SSet.{0}) _⦋0⦌}

/-- A path to a point of the fibre, among the pairs. -/
def edge (hy : IsOver q c r y) (H : E _⦋1⦌) (h₁ : SimplicialObject.δ E 1 H = y)
    (h₀ : SimplicialObject.δ E 0 H = σ.1) (hH : IsOver q c r H) :
    SSet.Edge (pair y hy) ((incl hL).app (op ⦋0⦌) σ) :=
  SSet.Edge.mk (pair H hH)
    (Subtype.ext (Prod.ext ((IsOver.base_map _ H).symm.trans
      (congrArg (fun z ↦ r.app _ (q.app _ z)) h₁)) h₁))
    (Subtype.ext (Prod.ext (((IsOver.base_map _ H).symm.trans
      (congrArg (fun z ↦ r.app _ (q.app _ z)) h₀)).trans
        (isOver_of_eq hr ((hL _ σ.1).1 σ.2)).2) h₀))

variable [SSet.KanComplex C] [Fibration q] [SSet.KanComplex (L : SSet.{0})]
  (hC : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from C))

include hC in
theorem isEquivalence_map_incl : (PathGroupoid.map (incl hL)).IsEquivalence :=
  PathGroupoid.isEquivalence_map
    (isWeakEquivalence_of_isPullback_const hC (isPullback_incl hL))

/-- The difference of two paths from one pair into the fibre, as a class of paths in the
fibre. -/
noncomputable def transport {z : (overPaths q c : SSet.{0}) _⦋0⦌} {σ σ' : (L : SSet.{0}) _⦋0⦌}
    (h : PathGroupoid.vertex z ⟶ (PathGroupoid.map (incl hL)).obj (PathGroupoid.vertex σ))
    (h' : PathGroupoid.vertex z ⟶ (PathGroupoid.map (incl hL)).obj (PathGroupoid.vertex σ')) :
    PathGroupoid.vertex σ ⟶ PathGroupoid.vertex σ' :=
  haveI := isEquivalence_map_incl hL hC
  (PathGroupoid.map (incl hL)).preimage (CategoryTheory.inv h ≫ h')

theorem comp_map_transport {z : (overPaths q c : SSet.{0}) _⦋0⦌}
    {σ σ' : (L : SSet.{0}) _⦋0⦌}
    (h : PathGroupoid.vertex z ⟶ (PathGroupoid.map (incl hL)).obj (PathGroupoid.vertex σ))
    (h' : PathGroupoid.vertex z ⟶ (PathGroupoid.map (incl hL)).obj (PathGroupoid.vertex σ')) :
    h ≫ (PathGroupoid.map (incl hL)).map (transport hL hC h h') = h' := by
  have := isEquivalence_map_incl hL hC
  simp [transport]

/-- The difference is the only class which carries the one path to the other. -/
theorem transport_eq_iff {z : (overPaths q c : SSet.{0}) _⦋0⦌} {σ σ' : (L : SSet.{0}) _⦋0⦌}
    (h : PathGroupoid.vertex z ⟶ (PathGroupoid.map (incl hL)).obj (PathGroupoid.vertex σ))
    (h' : PathGroupoid.vertex z ⟶ (PathGroupoid.map (incl hL)).obj (PathGroupoid.vertex σ'))
    (g : PathGroupoid.vertex σ ⟶ PathGroupoid.vertex σ') :
    transport hL hC h h' = g ↔ h ≫ (PathGroupoid.map (incl hL)).map g = h' := by
  have := isEquivalence_map_incl hL hC
  refine ⟨fun e ↦ e ▸ comp_map_transport hL hC h h',
    fun e ↦ (PathGroupoid.map (incl hL)).map_injective ?_⟩
  rw [← cancel_epi h, comp_map_transport, e]

/-- The class of paths in the fibre by which two paths from one simplex into it differ. -/
noncomputable def difference (hy : IsOver q c r y) {H H' : E _⦋1⦌}
    (h₁ : SimplicialObject.δ E 1 H = y) (h₀ : SimplicialObject.δ E 0 H = σ.1)
    (hH : IsOver q c r H) (h₁' : SimplicialObject.δ E 1 H' = y)
    (h₀' : SimplicialObject.δ E 0 H' = σ'.1) (hH' : IsOver q c r H') :
    PathGroupoid.vertex σ ⟶ PathGroupoid.vertex σ' :=
  transport hL hC (PathGroupoid.cls (edge hL hr hy H h₁ h₀ hH))
    (PathGroupoid.cls (edge hL hr hy H' h₁' h₀' hH'))

section Map

variable {C' E' M' : SSet.{0}} {q' : E' ⟶ M'} {c' : C' ⟶ M'} {φC : C ⟶ C'} {φE : E ⟶ E'}
  {φM : M ⟶ M'} (wq : q ≫ φM = φE ≫ q') (wc : c ≫ φM = φC ≫ c')

/-- The map of pairs given by a commutative diagram. -/
def map : (overPaths q c : SSet.{0}) ⟶ overPaths q' c' :=
  SSet.Subcomplex.lift ((overPaths q c).ι ≫ (φC ⊗ₘ φE)) fun l ↦ by
    rintro _ ⟨z, rfl⟩
    have h₁ : ∀ y, φM.app l (q.app l y) = q'.app l (φE.app l y) :=
      fun y ↦ ConcreteCategory.congr_hom (NatTrans.congr_app wq l) y
    have h₂ : φM.app l (c.app l z.1.1) = c'.app l (φC.app l z.1.1) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app wc l) z.1.1
    show q'.app l (φE.app l z.1.2) = c'.app l (φC.app l z.1.1)
    rw [← h₂, ← h₁]
    exact congrArg (φM.app l) z.2

variable [SSet.KanComplex C'] [Fibration q'] {L' : E'.Subcomplex}
  [SSet.KanComplex (L' : SSet.{0})]
  (hL' : ∀ l y, y ∈ L'.obj l ↔
    q'.app l y = c'.app l ((SSet.const (X := E') (φC.app _ x₀)).app l y))
  (hC' : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from C'))
  {φL : (L : SSet.{0}) ⟶ L'}

/-- A commutative diagram carries differences to differences. -/
theorem map_transport (wL : incl hL ≫ map wq wc = φL ≫ incl hL')
    {z : (overPaths q c : SSet.{0}) _⦋0⦌} {σ σ' : (L : SSet.{0}) _⦋0⦌}
    (h : PathGroupoid.vertex z ⟶ (PathGroupoid.map (incl hL)).obj (PathGroupoid.vertex σ))
    (h' : PathGroupoid.vertex z ⟶ (PathGroupoid.map (incl hL)).obj (PathGroupoid.vertex σ')) :
    (PathGroupoid.map φL).map (transport hL hC h h') =
      transport hL' hC'
        ((PathGroupoid.map (map wq wc)).map h ≫ eqToHom (by
          exact congrArg PathGroupoid.vertex
            (ConcreteCategory.congr_hom (NatTrans.congr_app wL (op ⦋0⦌)) σ)))
        ((PathGroupoid.map (map wq wc)).map h' ≫ eqToHom (by
          exact congrArg PathGroupoid.vertex
            (ConcreteCategory.congr_hom (NatTrans.congr_app wL (op ⦋0⦌)) σ'))) := by
  refine ((transport_eq_iff hL' hC' _ _ _).2 ?_).symm
  have e : PathGroupoid.map φL ⋙ PathGroupoid.map (incl hL') =
      PathGroupoid.map (incl hL) ⋙ PathGroupoid.map (map wq wc) := by
    rw [← PathGroupoid.map_comp_eq, ← PathGroupoid.map_comp_eq, wL]
  have := Functor.congr_hom e (transport hL hC h h')
  simp only [Functor.comp_map] at this
  refine (congrArg (_ ≫ ·) this).trans ?_
  conv_rhs => rw [← comp_map_transport hL hC h h', Functor.map_comp]
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

variable {r : M ⟶ C} {r' : M' ⟶ C'} (wr : r ≫ φC = φM ≫ r')

omit [SSet.KanComplex C] [Fibration q] [SSet.KanComplex (L : SSet.{0})] [SSet.KanComplex C']
  [Fibration q'] [SSet.KanComplex (L' : SSet.{0})] in
include wq wr in
/-- A commutative diagram carries bases to bases. -/
theorem map_base {l : SimplexCategoryᵒᵖ} (y : E.obj l) :
    φC.app l (r.app l (q.app l y)) = r'.app l (q'.app l (φE.app l y)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app wr l) _).trans
    (congrArg (r'.app l) (ConcreteCategory.congr_hom (NatTrans.congr_app wq l) y))

omit [SSet.KanComplex C] [Fibration q] [SSet.KanComplex (L : SSet.{0})] [SSet.KanComplex C']
  [Fibration q'] [SSet.KanComplex (L' : SSet.{0})] in
include wq wc wr in
theorem IsOver.of_map {l : SimplexCategoryᵒᵖ} {y : E.obj l} (h : IsOver q c r y) :
    IsOver q' c' r' (φE.app l y) :=
  ((map wq wc).app l (pair y h)).2.trans (congrArg (c'.app l) (map_base wq wr y))

/-- A commutative diagram carries differences of paths to differences. -/
theorem map_difference {x₀' : C' _⦋0⦌} (hx : φC.app _ x₀ = x₀')
    (hL₀ : ∀ l y, y ∈ L'.obj l ↔
      q'.app l y = c'.app l ((SSet.const (X := E') x₀').app l y))
    (hr : c ≫ r = 𝟙 C) (hr' : c' ≫ r' = 𝟙 C') (wL : φL ≫ L'.ι = L.ι ≫ φE)
    {y : E _⦋0⦌} {σ σ' : (L : SSet.{0}) _⦋0⦌} (hy : IsOver q c r y) {H H' : E _⦋1⦌}
    (h₁ : SimplicialObject.δ E 1 H = y) (h₀ : SimplicialObject.δ E 0 H = σ.1)
    (hH : IsOver q c r H) (h₁' : SimplicialObject.δ E 1 H' = y)
    (h₀' : SimplicialObject.δ E 0 H' = σ'.1) (hH' : IsOver q c r H') :
    (PathGroupoid.map φL).map (difference hL hr hC hy h₁ h₀ hH h₁' h₀' hH') =
      difference hL₀ hr' hC' (IsOver.of_map wq wc wr hy)
        (σ := φL.app _ σ) (σ' := φL.app _ σ') (H := φE.app _ H) (H' := φE.app _ H')
        ((NatTrans.naturality_apply φE _ H).symm.trans (congrArg _ h₁))
        ((NatTrans.naturality_apply φE _ H).symm.trans ((congrArg _ h₀).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app wL _) σ).symm))
        (IsOver.of_map wq wc wr hH)
        ((NatTrans.naturality_apply φE _ H').symm.trans (congrArg _ h₁'))
        ((NatTrans.naturality_apply φE _ H').symm.trans ((congrArg _ h₀').trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app wL _) σ').symm))
        (IsOver.of_map wq wc wr hH') := by
  subst hx
  have wI : incl hL ≫ map wq wc = φL ≫ incl hL₀ := by
    refine (cancel_mono (overPaths q' c').ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦
        NatTrans.naturality_apply φC (SimplexCategory.const l.unop ⦋0⦌ 0).op x₀
    · exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦
        (ConcreteCategory.congr_hom (NatTrans.congr_app wL l) s).symm
  have key : ∀ {l : SimplexCategoryᵒᵖ} (z : E.obj l) (hz : IsOver q c r z),
      (map wq wc).app l (pair z hz) = pair (φE.app l z) (IsOver.of_map wq wc wr hz) :=
    fun z _ ↦ Subtype.ext (Prod.ext (map_base wq wr z) rfl)
  have tgt : ∀ s, (map wq wc).app _ ((incl hL).app (op ⦋0⦌) s) =
      (incl hL₀).app _ (φL.app _ s) := fun s ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app wI (op ⦋0⦌)) s
  refine ((transport_eq_iff hL₀ hC' _ _ _).2 ?_).symm
  have e := (transport_eq_iff hL₀ hC' _ _ _).1
    (map_transport hL hC wq wc hL₀ hC' wI (PathGroupoid.cls (edge hL hr hy H h₁ h₀ hH))
      (PathGroupoid.cls (edge hL hr hy H' h₁' h₀' hH'))).symm
  refine (congrArg (· ≫ _) (PathGroupoid.cls_ofEq ((edge hL hr hy H h₁ h₀ hH).map (map wq wc)) _
    (key y hy) (tgt σ) ?_)).trans (Eq.trans ?_ (PathGroupoid.cls_ofEq
      ((edge hL hr hy H' h₁' h₀' hH').map (map wq wc)) _ (key y hy) (tgt σ') ?_).symm)
  · exact key H hH
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e)
  · exact key H' hH'

end Map

end overPaths

end Canon
