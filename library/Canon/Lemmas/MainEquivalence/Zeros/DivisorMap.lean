import Canon.ClassicalLanglands.BunStack
import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.MainEquivalence.Zeros.DivisorLine
import Canon.Lemmas.MainEquivalence.Zeros.UniqueLine

/-!
# The line of a moving divisor

Points `x i` of a curve `X` over a base are the zeros of a section of a line, and the line with its
section is unique up to a unique isomorphism. So it is a functor of the tuple `x`. It only depends
on the ideal of the divisor, not on the order of the points.

## Main definitions

* `MainEquivalence.divisorLine`, `MainEquivalence.divisorSection`: the line and its section.
* `MainEquivalence.divisorMap`: the map from tuples of points to lines on the curve.

## Main results

* `MainEquivalence.SectionOfLine.HasZeros.existsUnique_mapAlong`
* `MainEquivalence.pointsStackMap_comp_divisorMap`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X S S' : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι]

/-- Lines with sections that have the zeros `x`, `x'`: exactly one map over a map of the bases that
takes `x` to `x'` respects the sections. -/
theorem SectionOfLine.HasZeros.existsUnique_mapAlong {x : ι → (S ⟶ X)} {x' : ι → (S' ⟶ X)}
    {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {L' : SchemeTorsor (lineUnits k) (X ⊗ S')}
    {s : SectionOfLine L} {s' : SectionOfLine L'} (h : s.HasZeros x) (h' : s'.HasZeros x')
    {a : S' ⟶ S} (ha : ∀ i, a ≫ x i = x' i) :
    ∃! e : SchemeTorsor.MapOver (X ◁ a) L' L, e.hom ≫ s.toFun = s'.toFun := by
  obtain rfl : (fun i => a ≫ x i) = x' := funext ha
  obtain ⟨e, he, hu⟩ := h'.existsUnique_mapOver (h.pullback a)
  refine ⟨e.compOver (.ofPullback L (X ◁ a)) (Category.id_comp _), he, fun f hf => ?_⟩
  let g := (SchemeTorsor.MapOver.ofPullback L (X ◁ a)).lift f (𝟙 _) (Category.id_comp _)
  have hg : g.hom ≫ L.pullbackFst _ = f.hom := SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  have h₁ := hu g (by rw [← hf, ← hg, Category.assoc]; rfl)
  refine SchemeTorsor.MapOver.ext ?_
  rw [← hg, h₁]
  rfl

/-- The ideal `J` is that of the zeros of a section of a line. -/
def IsSectionIdeal (J : (X ⊗ S).left.IdealSheafData) : Prop :=
  ∃ p : Σ L : SchemeTorsor (lineUnits k) (X ⊗ S), SectionOfLine L,
    J.comap p.1.proj.left = (lineZero k).comap p.2.toFun.left

theorem isSectionIdeal_graphsIdeal (x : ι → (S ⟶ X)) : IsSectionIdeal (graphsIdeal x) :=
  have ⟨L, s, h⟩ := SectionOfLine.exists_line_hasZeros x
  ⟨⟨L, s⟩, h⟩

/-- The line of the divisor with the points `x`. -/
def divisorLine (x : ι → (S ⟶ X)) : SchemeTorsor (lineUnits k) (X ⊗ S) :=
  (isSectionIdeal_graphsIdeal x).choose.1

/-- The section of the line of a divisor that vanishes at its points. -/
def divisorSection (x : ι → (S ⟶ X)) : SectionOfLine (divisorLine x) :=
  (isSectionIdeal_graphsIdeal x).choose.2

theorem hasZeros_divisorSection (x : ι → (S ⟶ X)) : (divisorSection x).HasZeros x :=
  (isSectionIdeal_graphsIdeal x).choose_spec

section

variable {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C)
  {x x' : ι → ((algSpec (.of k)).obj (op A) ⟶ X)} {y y' : ι → ((algSpec (.of k)).obj (op B) ⟶ X)}
  {z : ι → ((algSpec (.of k)).obj (op C) ⟶ X)}

/-- The map from the line of a divisor to that of its inverse image that respects the sections. -/
def divisorHom (h : ∀ i, (algSpec (.of k)).map f.op ≫ x i = y i) :
    (⟨A, divisorLine x⟩ : BunPoint X (lineUnits k)) ⟶ ⟨B, divisorLine y⟩ :=
  ⟨f, ((hasZeros_divisorSection x).existsUnique_mapAlong (hasZeros_divisorSection y) h).choose⟩

theorem divisorHom_comp_divisorSection (h : ∀ i, (algSpec (.of k)).map f.op ≫ x i = y i) :
    (divisorHom f h).torsor.hom ≫ (divisorSection x).toFun = (divisorSection y).toFun :=
  ((hasZeros_divisorSection x).existsUnique_mapAlong (hasZeros_divisorSection y) h).choose_spec.1

/-- A map of lines that respects the sections is the one of the divisors. -/
theorem eq_divisorHom
    (g : (⟨A, divisorLine x⟩ : BunPoint X (lineUnits k)) ⟶ ⟨B, divisorLine y⟩)
    (h : ∀ i, (algSpec (.of k)).map g.map.op ≫ x i = y i)
    (hg : g.torsor.hom ≫ (divisorSection x).toFun = (divisorSection y).toFun) :
    g = divisorHom g.map h := by
  have := ((hasZeros_divisorSection x).existsUnique_mapAlong (hasZeros_divisorSection y)
    h).choose_spec.2 g.torsor hg
  exact BunPoint.Hom.ext rfl (congrArg SchemeTorsor.MapOver.hom this)

theorem divisorHom_comp (h : ∀ i, (algSpec (.of k)).map f.op ≫ x i = y i)
    (h' : ∀ i, (algSpec (.of k)).map g.op ≫ y i = z i)
    (h'' : ∀ i, (algSpec (.of k)).map (f ≫ g).op ≫ x i = z i) :
    divisorHom (f ≫ g) h'' = divisorHom f h ≫ divisorHom g h' :=
  (eq_divisorHom (divisorHom f h ≫ divisorHom g h') h'' ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (divisorHom_comp_divisorSection f h)).trans
      (divisorHom_comp_divisorSection g h')))).symm

/-- It only depends on the ideals of the divisors. -/
theorem heq_divisorHom (h : ∀ i, (algSpec (.of k)).map f.op ≫ x i = y i)
    (h' : ∀ i, (algSpec (.of k)).map f.op ≫ x' i = y' i) (hx : graphsIdeal x = graphsIdeal x')
    (hy : graphsIdeal y = graphsIdeal y') : HEq (divisorHom f h) (divisorHom f h') := by
  have key : ∀ {p p' : Σ L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A)),
      SectionOfLine L} (_ : p = p')
      {q q' : Σ L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op B)),
      SectionOfLine L} (_ : q = q')
      (h : ∃! e : SchemeTorsor.MapOver (X ◁ (algSpec (.of k)).map f.op) q.1 p.1,
        e.hom ≫ p.2.toFun = q.2.toFun)
      (h' : ∃! e : SchemeTorsor.MapOver (X ◁ (algSpec (.of k)).map f.op) q'.1 p'.1,
        e.hom ≫ p'.2.toFun = q'.2.toFun),
      HEq (⟨f, h.choose⟩ : (⟨A, p.1⟩ : BunPoint X (lineUnits k)).Hom ⟨B, q.1⟩)
        (⟨f, h'.choose⟩ : (⟨A, p'.1⟩ : BunPoint X (lineUnits k)).Hom ⟨B, q'.1⟩) := by
    rintro p _ rfl q _ rfl h h'
    rfl
  have choose_eq : ∀ {A : CommAlgCat.{u} k}
      {J J' : (X ⊗ (algSpec (.of k)).obj (op A)).left.IdealSheafData} (_ : J = J')
      (h : IsSectionIdeal J) (h' : IsSectionIdeal J'), h.choose = h'.choose := by
    rintro A J _ rfl h h'
    rfl
  exact key (choose_eq hx _ _) (choose_eq hy _ _) _ _

end

variable (X ι)

/-- The line of a divisor as a functor of its points. -/
def divisorFunctor :
    ((algSpec (.of k)).rightOp ⋙ markedPoints X ι).Elements ⥤ BunPoint X (lineUnits k) where
  obj a := ⟨a.1, divisorLine a.2⟩
  map m := divisorHom m.1 fun i => congrFun m.2 i
  map_id a := (eq_divisorHom (𝟙 _) (fun i => congrFun (𝟙 a :).2 i) (Category.id_comp _)).symm
  map_comp m n := divisorHom_comp m.1 n.1 _ _ fun i => congrFun (m ≫ n).2 i

/-- **The line of a divisor**: the map from tuples of points to lines on the curve. -/
def divisorMap :
    (pointsStack X ι).toBasedCategory ⥤ᵇ (bunStack X (lineUnits k)).toBasedCategory where
  toFunctor := divisorFunctor X ι
  w := rfl

variable {ι}

/-- The line of a divisor does not depend on the order of the points. -/
theorem pointsStackMap_comp_divisorMap (e : ι ≃ ι) :
    (pointsStackMap X e).comp (divisorMap X ι) = divisorMap X ι := by
  have he {S : Over (Spec (CommRingCat.of k))} (x : ι → (S ⟶ X)) :
      graphsIdeal (x ∘ e) = graphsIdeal x :=
    e.prod_comp fun i => (Limits.pullback.lift (x i).left (𝟙 S.left) (by simp)).ker
  have choose_eq {A : CommAlgCat.{u} k}
      {J J' : (X ⊗ (algSpec (.of k)).obj (op A)).left.IdealSheafData} (h : J = J')
      (h₁ : IsSectionIdeal J) (h₂ : IsSectionIdeal J') : h₁.choose.1 = h₂.choose.1 := by
    subst h
    rfl
  have h : (pointsStackMap X e).toFunctor ⋙ divisorFunctor X ι = divisorFunctor X ι :=
    CategoryTheory.Functor.hext (fun a => congrArg (BunPoint.mk a.1) (choose_eq (he a.2) _ _))
      fun a b m => heq_divisorHom m.1 (fun i => congrFun ((pointsStackMap X e).map m).2 i)
        (fun i => congrFun m.2 i) (he a.2) (he b.2)
  have key {F G : (pointsStack X ι).toBasedCategory ⥤ᵇ
      (bunStack X (lineUnits k)).toBasedCategory} (h : F.toFunctor = G.toFunctor) : F = G := by
    obtain ⟨F, _⟩ := F
    obtain rfl := h
    rfl
  exact key h

end MainEquivalence
