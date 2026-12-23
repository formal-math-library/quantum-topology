import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.SSet.KanHomotopy
import Canon.Lemmas.StableMappingClass.RationalLoop.HomotopyExtension
import Canon.Lemmas.StableMappingClass.RationalLoop.HomotopyMonoid

/-!
# Two interchanging multiplications and the component of the unit

Two multiplications with a common unit up to homotopy that interchange strictly make a commutative
monoid up to homotopy, which restricts to the component of the unit of a Kan complex.

## Main definitions

* `StableMappingClass.RationalLoop.hMonoidOfInterchange`: the monoid.
* `StableMappingClass.RationalLoop.HMonoid.component`: its restriction to the component.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {X : SSet.{0}}

section Interchange

variable (p q : X ⊗ X ⟶ X) (e : X _⦋0⦌)

/-- Multiplications respect homotopy in both maps. -/
theorem lift_comp_congr (r : X ⊗ X ⟶ X) {L : SSet.{0}} {f f' g g' : L ⟶ X}
    (hf : Homotopic f f') (hg : Homotopic g g') :
    Homotopic (lift f g ≫ r) (lift f' g' ≫ r) :=
  ((hf.lift_left g).trans (Homotopic.lift_right f' hg)).comp_right _

/-- A left unit law for the identity gives one for every map. -/
theorem lift_const_comp {r : X ⊗ X ⟶ X} {e : X _⦋0⦌}
    (h : Homotopic (lift (SSet.const e) (𝟙 X) ≫ r) (𝟙 X)) {L : SSet.{0}} (f : L ⟶ X) :
    Homotopic (lift (SSet.const e) f ≫ r) f := by
  have h' := h.comp_left f
  rwa [Category.comp_id, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const] at h'

/-- A right unit law for the identity gives one for every map. -/
theorem lift_comp_const {r : X ⊗ X ⟶ X} {e : X _⦋0⦌}
    (h : Homotopic (lift (𝟙 X) (SSet.const e) ≫ r) (𝟙 X)) {L : SSet.{0}} (f : L ⟶ X) :
    Homotopic (lift f (SSet.const e) ≫ r) f := by
  have h' := h.comp_left f
  rwa [Category.comp_id, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const] at h'

variable {p q e} (hp : Homotopic (lift (SSet.const e) (𝟙 X) ≫ p) (𝟙 X))
  (hp' : Homotopic (lift (𝟙 X) (SSet.const e) ≫ p) (𝟙 X))
  (hq : Homotopic (lift (SSet.const e) (𝟙 X) ≫ q) (𝟙 X))
  (hq' : Homotopic (lift (𝟙 X) (SSet.const e) ≫ q) (𝟙 X))
  (hpq : ∀ {L : SSet.{0}} (a b c d : L ⟶ X),
    lift (lift a b ≫ q) (lift c d ≫ q) ≫ p = lift (lift a c ≫ p) (lift b d ≫ p) ≫ q)

include hp hp' hq hq' hpq

/-- The two multiplications are homotopic. -/
theorem homotopic_interchange {L : SSet.{0}} (a b : L ⟶ X) :
    Homotopic (lift a b ≫ p) (lift a b ≫ q) :=
  (lift_comp_congr p (lift_comp_const hq' a).symm (lift_const_comp hq b).symm).trans
    ((Homotopic.of_eq (hpq a (SSet.const e) (SSet.const e) b)).trans
      (lift_comp_congr q (lift_comp_const hp' a) (lift_const_comp hp b)))

/-- The first multiplication is commutative. -/
theorem interchange_comm {L : SSet.{0}} (a b : L ⟶ X) :
    Homotopic (lift a b ≫ p) (lift b a ≫ p) :=
  (lift_comp_congr p (lift_const_comp hq a).symm (lift_comp_const hq' b).symm).trans
    ((Homotopic.of_eq (hpq (SSet.const e) a b (SSet.const e))).trans
      ((lift_comp_congr q (lift_const_comp hp b) (lift_comp_const hp' a)).trans
        (homotopic_interchange hp hp' hq hq' hpq b a).symm))

/-- The first multiplication is associative. -/
theorem interchange_assoc {L : SSet.{0}} (a b c : L ⟶ X) :
    Homotopic (lift a (lift b c ≫ p) ≫ p) (lift (lift a b ≫ p) c ≫ p) :=
  (lift_comp_congr p (lift_comp_const hq' a).symm
      (homotopic_interchange hp hp' hq hq' hpq b c)).trans
    ((Homotopic.of_eq (hpq a (SSet.const e) b c)).trans
      ((lift_comp_congr q (Homotopic.refl _) (lift_const_comp hp c)).trans
        (homotopic_interchange hp hp' hq hq' hpq _ c).symm))

/-- Two interchanging multiplications with a common unit give a monoid up to homotopy. -/
def hMonoidOfInterchange : HMonoid X where
  mul := p
  one := e
  one_mul := hp
  mul_assoc := by
    have h := interchange_assoc hp hp' hq hq' hpq (fst (X ⊗ X) X ≫ fst X X)
      (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X)
    have e1 : lift (fst (X ⊗ X) X ≫ fst X X)
        (lift (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X) ≫ p) = (α_ X X X).hom ≫ X ◁ p := by
      ext <;> rfl
    have e2 : lift (lift (fst (X ⊗ X) X ≫ fst X X) (fst (X ⊗ X) X ≫ snd X X) ≫ p)
        (snd (X ⊗ X) X) = p ▷ X := by
      ext <;> rfl
    rw [e1, e2, Category.assoc] at h
    exact h
  mul_comm := by
    have h := interchange_comm hp hp' hq hq' hpq (snd X X) (fst X X)
    rw [lift_fst_snd, Category.id_comp,
      show lift (snd X X) (fst X X) = (β_ X X).hom by ext <;> simp] at h
    exact h

end Interchange

open HigherCat

/-- The component of a vertex. -/
abbrev vertexComponent (X : SSet.{0}) (e : X _⦋0⦌) : X.Subcomplex :=
  componentsSubcomplex X {SSet.π₀.mk e}

/-- The component of a vertex of a Kan complex is a Kan complex. -/
instance kanComplex_vertexComponent [SSet.KanComplex X] (e : X _⦋0⦌) :
    SSet.KanComplex (vertexComponent X e : SSet.{0}) :=
  kanComplex_componentsSubcomplex _

/-- A vertex of the component is joined to the base vertex by an edge of the component. -/
theorem nonempty_edge_component [SSet.KanComplex X] (e : X _⦋0⦌)
    (he : e ∈ (vertexComponent X e).obj (op ⦋0⦌))
    (v : (vertexComponent X e : SSet.{0}) _⦋0⦌) :
    Nonempty (SSet.Edge (X := (vertexComponent X e : SSet.{0})) ⟨e, he⟩ v) := by
  obtain ⟨ed⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq X (x := e) (y := v.1)
    (mem_componentsSubcomplex_zero.1 v.2).symm
  have h : ed.edge ∈ (vertexComponent X e).obj (op ⦋1⦌) := by
    refine mem_componentsSubcomplex_of_vertex 0 ?_
    rw [show vertex (n := ⦋1⦌) ed.edge 0 = e from Eq.trans
      (congrArg (fun χ => X.map χ ed.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j => by fin_cases j; rfl))))) ed.src_eq]
    rfl
  exact ⟨SSet.Edge.mk ⟨ed.edge, h⟩ (Subtype.ext ed.src_eq) (Subtype.ext ed.tgt_eq)⟩

/-- Maps into a component that are homotopic in the Kan complex are homotopic in the component. -/
theorem Homotopic.of_comp_ι [SSet.KanComplex X] {S : Set (SSet.π₀ X)} {L : SSet.{0}}
    {f g : L ⟶ (componentsSubcomplex X S : SSet.{0})}
    (h : Homotopic (f ≫ (componentsSubcomplex X S).ι) (g ≫ (componentsSubcomplex X S).ι)) :
    Homotopic f g := by
  obtain ⟨H⟩ := h.nonempty
  obtain ⟨l, hl⟩ := (isComponentwiseMono_componentsSubcomplex S).exists_lift H.h fun w => by
    obtain ⟨x, t⟩ := w
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine ⟨f.app _ x, ?_⟩
      have := congrArg (fun φ => φ.app (op ⦋0⦌) x) H.h₀
      exact this.symm.trans (congrArg (H.h.app (op ⦋0⦌)) (Prod.ext rfl
        (SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl))))
    · refine ⟨g.app _ x, ?_⟩
      have := congrArg (fun φ => φ.app (op ⦋0⦌) x) H.h₁
      exact this.symm.trans (congrArg (H.h.app (op ⦋0⦌)) (Prod.ext rfl
        (SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl))))
  refine Homotopic.of_map l ?_ ?_
  · exact (isComponentwiseMono_componentsSubcomplex S).eq_of_comp
      (by rw [Category.assoc, hl, H.h₀])
  · exact (isComponentwiseMono_componentsSubcomplex S).eq_of_comp
      (by rw [Category.assoc, hl, H.h₁])

namespace HMonoid

variable (A : HMonoid X)

/-- The base vertex lies in its component. -/
theorem one_mem_component : A.one ∈ (vertexComponent X A.one).obj (op ⦋0⦌) :=
  mem_componentsSubcomplex_zero.2 rfl

/-- A product of vertices of the component lies in the component. -/
theorem mul_mem_component [SSet.KanComplex X]
    (h1 : A.mul.app (op ⦋0⦌) (A.one, A.one) = A.one) {v w : X _⦋0⦌}
    (hv : SSet.π₀.mk v = SSet.π₀.mk A.one) (hw : SSet.π₀.mk w = SSet.π₀.mk A.one) :
    SSet.π₀.mk (A.mul.app (op ⦋0⦌) (v, w)) = SSet.π₀.mk A.one := by
  obtain ⟨a⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq X hv
  obtain ⟨b⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq X hw
  refine (SSet.π₀.mk_eq_mk_iff _ _).2 (Relation.EqvGen.rel _ _ ⟨SSet.Edge.mk
    (A.mul.app (op ⦋1⦌) (a.edge, b.edge)) ?_ ?_⟩)
  · have h : ((X ⊗ X).δ (1 : Fin 2)) (a.edge, b.edge) = (v, w) := Prod.ext a.src_eq b.src_eq
    exact (NatTrans.naturality_apply A.mul (SimplexCategory.δ (1 : Fin 2)).op
      ((a.edge, b.edge) : (X ⊗ X) _⦋1⦌)).symm.trans (congrArg (A.mul.app (op ⦋0⦌)) h)
  · have h : ((X ⊗ X).δ (0 : Fin 2)) (a.edge, b.edge) = (A.one, A.one) :=
      Prod.ext a.tgt_eq b.tgt_eq
    exact ((NatTrans.naturality_apply A.mul (SimplexCategory.δ (0 : Fin 2)).op
      ((a.edge, b.edge) : (X ⊗ X) _⦋1⦌)).symm.trans (congrArg (A.mul.app (op ⦋0⦌)) h)).trans h1

/-- The multiplication of the component. -/
def componentMul [SSet.KanComplex X] (h1 : A.mul.app (op ⦋0⦌) (A.one, A.one) = A.one) :
    ((vertexComponent X A.one : SSet.{0}) ⊗ (vertexComponent X A.one : SSet.{0})) ⟶
      (vertexComponent X A.one : SSet.{0}) :=
  SSet.Subcomplex.lift (((vertexComponent X A.one).ι ⊗ₘ (vertexComponent X A.one).ι) ≫ A.mul)
    (by
      rintro ⟨⟨n⟩⟩ _ ⟨⟨x, y⟩, rfl⟩ i
      exact Set.mem_singleton_iff.2 ((congrArg SSet.π₀.mk
        ((NatTrans.naturality_apply A.mul (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
          ((x.1, y.1) : (X ⊗ X) _⦋n⦌)).symm)).trans
          (A.mul_mem_component h1 (Set.mem_singleton_iff.1 (x.2 i))
            (Set.mem_singleton_iff.1 (y.2 i)))))

/-- The multiplication of the component is that of the whole. -/
theorem componentMul_ι [SSet.KanComplex X] (h1 : A.mul.app (op ⦋0⦌) (A.one, A.one) = A.one) :
    A.componentMul h1 ≫ (vertexComponent X A.one).ι =
      ((vertexComponent X A.one).ι ⊗ₘ (vertexComponent X A.one).ι) ≫ A.mul :=
  rfl

/-- A monoid up to homotopy restricts to the component of its unit. -/
def component [SSet.KanComplex X] (h1 : A.mul.app (op ⦋0⦌) (A.one, A.one) = A.one) :
    HMonoid (vertexComponent X A.one : SSet.{0}) where
  mul := A.componentMul h1
  one := ⟨A.one, A.one_mem_component⟩
  one_mul := by
    refine Homotopic.of_comp_ι ?_
    have e : (lift (SSet.const (Y := (vertexComponent X A.one : SSet.{0}))
        ⟨A.one, A.one_mem_component⟩) (𝟙 _) ≫ A.componentMul h1) ≫
        (vertexComponent X A.one).ι =
        (vertexComponent X A.one).ι ≫ lift (SSet.const A.one) (𝟙 X) ≫ A.mul := by
      rw [Category.assoc, componentMul_ι, ← Category.assoc, ← Category.assoc]
      congr 1
    rw [e, Category.id_comp]
    have h := A.one_mul.comp_left (vertexComponent X A.one).ι
    rwa [Category.comp_id] at h
  mul_assoc := by
    refine Homotopic.of_comp_ι ?_
    let ι := (vertexComponent X A.one).ι
    have h := A.mul_assoc.comp_left ((ι ⊗ₘ ι) ⊗ₘ ι)
    have e1 : ((α_ _ _ _).hom ≫ _ ◁ A.componentMul h1 ≫ A.componentMul h1) ≫ ι =
        ((ι ⊗ₘ ι) ⊗ₘ ι) ≫ (α_ X X X).hom ≫ X ◁ A.mul ≫ A.mul := by
      (ext; rfl)
    have e2 : (A.componentMul h1 ▷ _ ≫ A.componentMul h1) ≫ ι =
        ((ι ⊗ₘ ι) ⊗ₘ ι) ≫ A.mul ▷ X ≫ A.mul := by
      (ext; rfl)
    rw [e1, e2]
    exact h
  mul_comm := by
    refine Homotopic.of_comp_ι ?_
    let ι := (vertexComponent X A.one).ι
    have h := A.mul_comm.comp_left (ι ⊗ₘ ι)
    exact h

end HMonoid

end StableMappingClass.RationalLoop
