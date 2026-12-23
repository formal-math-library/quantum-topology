import Canon.Lemmas.MainEquivalence.Hecke.FramesAfterExtension
import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyRoots
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ProductValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.UniqueMaps
import Canon.Lemmas.MainEquivalence.Zeros.ZerosApart

/-!
# Families of modifications with roots, zeros and frames

Let bundles over a smooth domain agree with a given one where a section of a line has no zeros.
After an extension of the domain they have roots, the section has zeros with multiplicities whose
graphs do not meet, and the bundles have sections over the discs at these zeros.

## Main results

* `MainEquivalence.hasZeros_comp`: zeros after a base change in two steps.
* `SatakeTheory.MainEquivalence.exists_rooted_family`: families with roots, zeros and frames.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

/-- The zeros of a section after a base change in two steps. -/
theorem hasZeros_comp {ι : Type*} [Fintype ι] {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
    {s : SectionOfLine ℓ} {A B : CommAlgCat.{u} k} {f : S ⟶ A} {φ : A ⟶ B} {f' : S ⟶ B}
    (h : f ≫ φ = f') {y : ι → (testScheme A ⟶ X)}
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros y) :
    (s.pullback (X ◁ (algSpec (.of k)).map f'.op)).HasZeros fun i => testHom φ ≫ y i := by
  subst h
  exact (hz.pullback (testHom φ)).of_mapOver (whiskerLeft_algSpec_comp X _ _)
    ((SchemeTorsor.MapOver.ofPullback _ (X ◁ testHom φ)).comp (.ofPullback _ _)) (.ofPullback _ _)
      (Category.assoc _ _ _) rfl

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Sections over discs map along maps of bundles. -/
theorem nonempty_pointSection {P Q : BunPoint X (hopfGroup k H)} (m : P ⟶ Q) {A : CommAlgCat.{u} k}
    {f : P.algebra ⟶ A} {g : A ⟶ Q.algebra} (h : f ≫ g = m.map) {x : testScheme Q.algebra ⟶ X}
    {l : testScheme (PuncturedDiscData.functionsFunctor.obj (pointDisc x)) ⟶
      (P.torsor.pullback (X ◁ testHom f)).tot}
    (hl : l ≫ SchemeTorsor.proj _ = pointDiscι x ≫ X ◁ testHom g) :
    Nonempty (PointSection Q x) := by
  have e : (l ≫ P.torsor.pullbackFst (X ◁ testHom f)) ≫ P.torsor.proj =
      pointDiscι x ≫ X ◁ (algSpec (.of k)).map m.map.op := by
    rw [Category.assoc, P.torsor.pullbackFst_proj, reassoc_of% hl, ← h]
    exact congrArg (_ ≫ ·) (whiskerLeft_algSpec_comp X f g)
  exact ⟨⟨m.torsor.isPullback.lift _ _ e, by
    rw [m.torsor.isPullback.lift_snd]
    exact isDiscToCurve_pointDiscι x⟩⟩

/-- **Roots, ordered zeros and frames** over an extension of a family of modifications. -/
theorem exists_rooted_family [CharZero k] [Algebra.FiniteType k H] {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {m : ℕ} (hs : s.HasDegree m) {L : StackLine (bunStack X (hopfGroup k H))}
    {E : BunPoint X (hopfGroup k H)} {g : E.algebra ⟶ S} (a : (s.modifications E g).obj)
    [Algebra.Smooth k a.fst.fst.algebra] [IsDomain a.fst.fst.algebra] :
    ∃ (q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle E g))).obj)
      (μ : a ⟶ (mapFirst (squareRootGerbeProj _) (restrictBundles s.partToBase _ s.partToCurve)
        _).obj q) (J : Type u) (_ : Fintype J) (n : J → ℕ)
      (y : J → (testScheme q.fst.point.fst.algebra ⟶ X)),
      Algebra.FiniteType k q.fst.point.fst.algebra ∧ IsDomain q.fst.point.fst.algebra ∧
      Function.Injective μ.fst.fst.map.hom ∧ (∀ j, 0 < n j) ∧ AreApart y ∧
      (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure q.fst).op)).HasZeros
        (fun i : Σ j, Fin (n j) => y i.1) ∧
      ∀ {q'} (l : q ⟶ q') (j : J),
        Nonempty (PointSection q'.fst.point.fst (testHom l.fst.point.fst.map ≫ y j)) := by
  obtain ⟨q₁, m₁, h₁, h₂, hm₁⟩ := @exists_root_of_isDomain k _ _ _ _ (lineOver L S)
    (restrictBundles s.partToBase (hopfGroup k H) s.partToCurve)
    (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle E g)) a
    ‹Algebra.Smooth k a.fst.fst.algebra› ‹IsDomain a.fst.fst.algebra›
  have : Algebra.Smooth k q₁.fst.point.fst.algebra := h₁
  have : IsDomain q₁.fst.point.fst.algebra := h₂
  obtain ⟨A₂, f, J, _, c, y, _, _, hf, hc, hy, hz⟩ :=
    SectionOfLine.exists_hasZeros_of_isDomain _ (hs.pullback (rootStructure q₁.fst))
  obtain ⟨A, f', _, _, hf', hl⟩ := exists_frames_of_injective y
    (q₁.fst.point.fst.torsor.pullback (X ◁ testHom f))
  obtain ⟨q, m, hm⟩ := ClassicalPrestack.exists_lift _ q₁ (f ≫ f')
  have e := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ m hm
  obtain rfl : q.fst.point.fst.algebra = A := e
  have hm' : m.fst.point.fst.map = f ≫ f' := (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ m hm).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  refine ⟨q, m₁ ≫ (mapFirst _ _ _).map m, J, inferInstance, fun j => Nat.card {i // c i = j},
    fun j => testHom f' ≫ y j, ‹_›, ‹_›, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (m₁ ≫ (mapFirst (squareRootGerbeProj _) (restrictBundles s.partToBase _ s.partToCurve)
        _).map m).fst.fst.map = m₁.fst.fst.map ≫ f ≫ f' := congrArg (m₁.fst.fst.map ≫ ·) hm'
    rw [e]
    exact (hf'.comp hf).comp hm₁
  · intro j
    obtain ⟨i, hi⟩ := hc j
    exact Nat.card_pos_iff.2 ⟨⟨⟨i, hi⟩⟩, inferInstance⟩
  · exact fun i j h => (hy h).restrict (testHom f').left
  · have hr : rootStructure q₁.fst ≫ m.fst.point.fst.map = rootStructure q.fst :=
      PartialBundle.Hom.base_map ((restrictRoots L s.partToBase s.partToCurve).map m.fst)
    refine hasZeros_comp (f := rootStructure q₁.fst ≫ f) (φ := f')
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm').symm.trans hr)) ?_
    exact (hz.fibres (q := c) (y := y) fun _ => rfl).of_mapOver (whiskerLeft_algSpec_comp X _ _)
      ((MapOver.ofPullback _ _).comp (.ofPullback _ _)) (.ofPullback _ _) (Category.assoc _ _ _) rfl
  · intro q' l j
    refine nonempty_pointSection (m.fst.point.fst ≫ l.fst.point.fst) (f := f)
      (g := f' ≫ l.fst.point.fst.map) ?_ (hl l.fst.point.fst.map (j := j) ?_).choose_spec
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ l.fst.point.fst.map) hm').symm
    · rw [PuncturedDiscData.testHom_comp, Category.assoc]

end SatakeTheory.MainEquivalence

end
