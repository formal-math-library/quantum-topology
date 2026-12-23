/-
The equation of four vertices for the readings of data on a part of an operadic nerve.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveCube.Tetrahedron
import Canon.Lemmas.PrOperad.Reading.Cells

/-!
# Tetrahedra of four paths and a homotopy

Four paths of morphisms of families over three composable morphisms, whose two composites are
homotopic, give a tetrahedron of the operadic nerve.

* `readCell_cocycle`: the resulting equation between the readings.
-/

open CategoryTheory Simplicial Opposite InfinityCat

open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

theorem homotopic_cast {Y : Type*} [TopologicalSpace Y] {a b a' b' : Y} {p q : Path a b}
    (h : p.Homotopic q) (ha : a' = a) (hb : b' = b) {p' q' : Path a' b'}
    (hp : ∀ t, p' t = p t) (hq : ∀ t, q' t = q t) : p'.Homotopic q' := by
  subst ha hb
  rwa [show p' = p from Path.ext (funext hp), show q' = q from Path.ext (funext hq)]

theorem trans_apply_congr {Y : Type*} [TopologicalSpace Y] {a b c a' b' c' : Y} {p : Path a b}
    {q : Path b c} {p' : Path a' b'} {q' : Path b' c'} (hp : ∀ t, p' t = p t)
    (hq : ∀ t, q' t = q t) (t : unitInterval) : (p'.trans q') t = (p.trans q) t := by
  simp only [Path.trans_apply, hp, hq]

/-- A composite of paths mapped, up to the values of the two paths. -/
theorem trans_apply_map {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (φ : Y → Z)
    {a b c : Y} {a' b' c' : Z} {p : Path a b} {q : Path b c} {p' : Path a' b'}
    {q' : Path b' c'} (hp : ∀ t, p' t = φ (p t)) (hq : ∀ t, q' t = φ (q t)) (t : I) :
    (p'.trans q') t = φ ((p.trans q) t) := by
  simp only [Path.trans_apply]
  split
  · exact hp _
  · exact hq _

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'} {k : Type w} [CommRing k] (D : CellMap k (P.sub : SSet.{w + 2}))
  {X₀ X₁ X₂ X₃ : {X : C' // P.mem X}}

/-- Four paths whose two composites are homotopic give an equation between the readings. -/
theorem readCell_cocycle {f : X₀.1 ⟶ X₁.1} {g : X₁.1 ⟶ X₂.1} {l : X₂.1 ⟶ X₃.1}
    {fg : X₀.1 ⟶ X₂.1} {gl : X₁.1 ⟶ X₃.1} {e : X₀.1 ⟶ X₃.1} (c₃ : Path fg (f ≫ g))
    (c₀ : Path gl (g ≫ l)) (c₁ : Path e (fg ≫ l)) (c₂ : Path e (f ≫ gl))
    (hc : (c₂.trans (pathPrecomp P.continuous_comp f c₀ rfl
        (Category.assoc f g l).symm)).Homotopic
      (c₁.trans (pathPostcomp P.continuous_comp c₃ l rfl rfl)))
    (x : (readObj D X₀).total) :
    cellApp (readCell D fg l c₁) x ≫ (Hom.functor (readHom D l)).map
        (cellApp (readCell D f g c₃) x) =
      cellApp (readCell D f gl c₂) x ≫
        cellApp (readCell D g l c₀) ((Hom.functor (readHom D f)).obj x) := by
  obtain ⟨s, e₃, e₀, e₂, e₁⟩ := exists_tetrahedron (γ := P.mapPath c₂) (β := P.mapPath c₀)
    (δ := P.mapPath c₁) (α := P.mapPath c₃)
    (homotopic_cast (hc.map ⟨_, P.continuous_map _ _⟩) rfl
      (by simp only [ContinuousMap.coe_mk, Functor.map_comp, Category.assoc])
      (trans_apply_map P.toFam.map (fun _ => rfl) fun _ => (P.toFam.map_comp _ _).symm)
      (trans_apply_map P.toFam.map (fun _ => rfl) fun _ => (P.toFam.map_comp _ _).symm))
  have mem : s ∈ P.sub.obj (op ⦋3⦌) := P.tetrahedron_mem s fun i => by
    fin_cases i
    · exact Eq.mpr (congrArg (· ∈ P.sub.obj (op ⦋2⦌)) e₀) (partTriangle g l c₀).simplex.2
    · exact Eq.mpr (congrArg (· ∈ P.sub.obj (op ⦋2⦌)) e₁) (partTriangle fg l c₁).simplex.2
    · exact Eq.mpr (congrArg (· ∈ P.sub.obj (op ⦋2⦌)) e₂) (partTriangle f gl c₂).simplex.2
    · exact Eq.mpr (congrArg (· ∈ P.sub.obj (op ⦋2⦌)) e₃) (partTriangle f g c₃).simplex.2
  exact D.cocycle (partTriangle f g c₃) (partTriangle g l c₀) (partTriangle fg l c₁)
    (partTriangle f gl c₂) ⟨s, mem⟩ (Subtype.ext e₀) (Subtype.ext e₁) (Subtype.ext e₂)
    (Subtype.ext e₃) x

end FactorizationHomology.Bridge

end
