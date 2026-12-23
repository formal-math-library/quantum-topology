/-
The isomorphisms of paths read from data on a part of an operadic nerve, and their laws.
-/
import Canon.Lemmas.PrOperad.Reading.Tetrahedron
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# The isomorphisms of paths

* `readPath`: the isomorphism of a path of morphisms of families, with `readPath_congr`,
  `readPath_refl` and `readPath_trans`.
* `readComp`: the comparison for a composite, with its naturality and associativity.
* `readCell_eq`: a triangle is read as its path followed by the comparison.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

/-! ### Isomorphisms of morphisms of families -/

section Aux

variable {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k}

theorem whiskerRight_aux {u : X ⟶ X} (hu : u = 𝟙 X) {p q : X ⟶ Y} {L : Y ⟶ Z} {r s : X ⟶ Z}
    (c₃ : p ⟶ u ≫ q) (c₀ : s ⟶ q ≫ L) (c₁ : r ⟶ p ≫ L) (c₂ : r ⟶ u ≫ s)
    (h : ∀ x, cellApp c₁ x ≫ (Hom.functor L).map (cellApp c₃ x) =
      cellApp c₂ x ≫ cellApp c₀ ((Hom.functor u).obj x))
    (hq : u ≫ q = q) (hs : u ≫ s = s) :
    c₁ ≫ whiskerRight (c₃ ≫ eqToHom hq) L = (c₂ ≫ eqToHom hs) ≫ c₀ := by
  subst hu
  refine cell_ext fun x => ?_
  simp only [cellApp_comp, cellApp_whiskerRight, cellApp_eqToHom]
  exact (congrArg (fun m => cellApp c₁ x ≫ (Hom.functor L).map m) (Category.comp_id _)).trans
    ((h x).trans (congrArg (· ≫ cellApp c₀ x) (Category.comp_id _).symm))

theorem whiskerLeft_aux {u : Y ⟶ Y} (hu : u = 𝟙 Y) {F : X ⟶ Y} {L s : Y ⟶ Z} {r : X ⟶ Z}
    (c₃ : F ⟶ F ≫ u) (hc₃ : ∃ e, c₃ = eqToHom e) (c₀ : s ⟶ u ≫ L) (c₁ : r ⟶ F ≫ L)
    (c₂ : r ⟶ F ≫ s)
    (h : ∀ x, cellApp c₁ x ≫ (Hom.functor L).map (cellApp c₃ x) =
      cellApp c₂ x ≫ cellApp c₀ ((Hom.functor F).obj x))
    (hL : u ≫ L = L) : c₁ = c₂ ≫ whiskerLeft F (c₀ ≫ eqToHom hL) := by
  subst hu
  obtain ⟨e, rfl⟩ := hc₃
  refine cell_ext fun x => ?_
  simp only [cellApp_comp, cellApp_whiskerLeft, cellApp_eqToHom]
  have e' : cellApp c₁ x ≫ (Hom.functor L).map (cellApp (eqToHom e) x) = cellApp c₁ x :=
    (congrArg (fun m => cellApp c₁ x ≫ (Hom.functor L).map m) (cellApp_eqToHom e x)).trans
      ((congrArg (cellApp c₁ x ≫ ·) ((Hom.functor L).map_id _)).trans (Category.comp_id _))
  exact e'.symm.trans ((h x).trans (congrArg (cellApp c₂ x ≫ ·) (Category.comp_id _).symm))

end Aux

/-! ### The readings -/

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'} {k : Type w} [CommRing k] (D : CellMap k (P.sub : SSet.{w + 2}))
  {X Y Z T : {X : C' // P.mem X}}

theorem id_comp_readHom (f : X.1 ⟶ Y.1) : readHom D (𝟙 X.1) ≫ readHom D f = readHom D f := by
  rw [readHom_id, Category.id_comp]

theorem readHom_comp_id (f : X.1 ⟶ Y.1) : readHom D f ≫ readHom D (𝟙 Y.1) = readHom D f := by
  rw [readHom_id, Category.comp_id]

/-- The isomorphism of a path of morphisms. -/
def readPath {f g : X.1 ⟶ Y.1} (γ : Path f g) : readHom D f ⟶ readHom D g :=
  readCell D (𝟙 X.1) g (γ.cast rfl (Category.id_comp g)) ≫ eqToHom (id_comp_readHom D g)

theorem readPath_refl (f : X.1 ⟶ Y.1) : readPath D (Path.refl f) = 𝟙 _ := by
  rw [readPath, readCell_id_left D f _ (fun _ => (Category.id_comp f).symm)
    (id_comp_readHom D f).symm, eqToHom_trans, eqToHom_refl]

/-- Composites of an isomorphism of a path with the readings of triangles, on the right. -/
theorem readCell_whiskerRight {f fg : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {e gl : X.1 ⟶ Z.1}
    (γ : Path fg f) (c₀ : Path gl (f ≫ g)) (c₁ : Path e (fg ≫ g)) (σ : Path e gl)
    (h : (σ.trans c₀).Homotopic
      (c₁.trans (pathPostcomp P.continuous_comp γ g rfl rfl))) :
    readCell D fg g c₁ ≫ whiskerRight (readPath D γ) (readHom D g) =
      readPath D σ ≫ readCell D f g c₀ :=
  whiskerRight_aux (readHom_id D) _ _ _ _ (fun x => readCell_cocycle D
    (γ.cast rfl (Category.id_comp f)) c₀ c₁ (σ.cast rfl (Category.id_comp gl))
    (homotopic_cast h rfl (by rw [Category.id_comp])
      (trans_apply_congr (fun _ => rfl) fun s => Category.id_comp (c₀ s))
      (trans_apply_congr (fun _ => rfl) fun _ => rfl)) x) _ _

/-- Composites of an isomorphism of a path with the readings of triangles, on the left. -/
theorem readCell_whiskerLeft {f : X.1 ⟶ Y.1} {g gl : Y.1 ⟶ Z.1} {e : X.1 ⟶ Z.1}
    (δ : Path gl g) (c₁ : Path e (f ≫ g)) (c₂ : Path e (f ≫ gl))
    (h : (c₂.trans (pathPrecomp P.continuous_comp f δ rfl rfl)).Homotopic
      c₁) :
    readCell D f g c₁ = readCell D f gl c₂ ≫ whiskerLeft (readHom D f) (readPath D δ) :=
  whiskerLeft_aux (readHom_id D) _
    ⟨_, readCell_id_right D f ((Path.refl f).cast rfl (Category.comp_id f))
      (fun _ => (Category.comp_id f).symm) (readHom_comp_id D f).symm⟩ _ _ _
    (fun x => readCell_cocycle D ((Path.refl f).cast rfl (Category.comp_id f))
      (δ.cast rfl (Category.id_comp g)) c₁ c₂
      (homotopic_cast (Path.Homotopic.trans h (Path.Homotopic.trans_refl c₁).symm) rfl
        (by rw [Category.comp_id])
        (trans_apply_congr (fun _ => rfl) fun _ => rfl)
        (trans_apply_congr (fun _ => rfl) fun _ => rfl)) x) _

/-- The comparison for a composite. -/
def readComp (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) (h : X.1 ⟶ Z.1) (w : f ≫ g = h) :
    readHom D h ⟶ readHom D f ≫ readHom D g :=
  readCell D f g ((Path.refl h).cast rfl w)

/-- A triangle is read as its path followed by the comparison. -/
theorem readCell_eq {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {e h : X.1 ⟶ Z.1} (w : f ≫ g = h)
    (c : Path e (f ≫ g)) (σ : Path e h)
    (hσ : (σ.cast rfl w).Homotopic c) :
    readCell D f g c = readPath D σ ≫ readComp D f g h w := by
  subst w
  have := readCell_whiskerRight D (Path.refl f) (Path.refl (f ≫ g)) c σ
    (Path.Homotopic.trans (Path.Homotopic.trans_refl σ)
      (Path.Homotopic.trans hσ (Path.Homotopic.trans_refl c).symm))
  rw [readPath_refl, whiskerRight, hcomp_id, Category.comp_id] at this
  exact this

theorem readPath_congr {f g : X.1 ⟶ Y.1} {γ γ' : Path f g} (h : γ.Homotopic γ') :
    readPath D γ = readPath D γ' := by
  unfold readPath
  rw [readCell_eq D (Category.id_comp g) (γ.cast rfl (Category.id_comp g)) γ
    (Path.Homotopic.refl _), readCell_eq D (Category.id_comp g)
    (γ'.cast rfl (Category.id_comp g)) γ (h.pathCast rfl (Category.id_comp g))]

theorem readPath_trans {f g h : X.1 ⟶ Y.1} (σ : Path f g) (γ : Path g h) :
    readPath D (σ.trans γ) = readPath D σ ≫ readPath D γ := by
  have := readCell_whiskerRight D (Path.refl (𝟙 X.1)) (γ.cast rfl (Category.id_comp h))
    ((σ.trans γ).cast rfl (Category.id_comp h)) σ
    (homotopic_cast (Path.Homotopic.trans_refl (σ.trans γ)).symm rfl (Category.id_comp h)
      (fun t => rfl)
      (trans_apply_congr (fun _ => rfl) fun _ => Category.id_comp h))
  rw [readPath_refl, whiskerRight, hcomp_id, Category.comp_id] at this
  rw [readPath, this, Category.assoc]
  rfl

theorem readComp_natural_left {f f' : X.1 ⟶ Y.1} (α : Path f f') (g : Y.1 ⟶ Z.1)
    {h h' : X.1 ⟶ Z.1} (w : f ≫ g = h) (w' : f' ≫ g = h') :
    readPath D (pathPostcomp P.continuous_comp α g w w') ≫
        readComp D f' g h' w' =
      readComp D f g h w ≫ whiskerRight (readPath D α) (readHom D g) := by
  subst w w'
  exact (readCell_whiskerRight D α (Path.refl _) (Path.refl _) _
    (Path.Homotopic.trans (Path.Homotopic.trans_refl _)
      (Path.Homotopic.refl_trans _).symm)).symm

theorem readComp_natural_right (f : X.1 ⟶ Y.1) {g g' : Y.1 ⟶ Z.1} (β : Path g g')
    {h h' : X.1 ⟶ Z.1} (w : f ≫ g = h) (w' : f ≫ g' = h') :
    readPath D (pathPrecomp P.continuous_comp f β w w') ≫
        readComp D f g' h' w' =
      readComp D f g h w ≫ whiskerLeft (readHom D f) (readPath D β) := by
  subst w w'
  refine (readCell_eq D rfl (pathPrecomp P.continuous_comp f β rfl rfl) _
    (Path.Homotopic.refl _)).symm.trans ?_
  exact readCell_whiskerLeft D β _ (Path.refl _) (Path.Homotopic.refl_trans _)

theorem readComp_assoc (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) (l : Z.1 ⟶ T.1) (fg : X.1 ⟶ Z.1)
    (gl : Y.1 ⟶ T.1) (e : X.1 ⟶ T.1) (h₁ : f ≫ g = fg) (h₂ : g ≫ l = gl) (h₃ : fg ≫ l = e)
    (h₄ : f ≫ gl = e) (x : (readObj D X).total) :
    cellApp (readComp D fg l e h₃) x ≫
        (Hom.functor (readHom D l)).map (cellApp (readComp D f g fg h₁) x) =
      cellApp (readComp D f gl e h₄) x ≫
        cellApp (readComp D g l gl h₂) ((Hom.functor (readHom D f)).obj x) := by
  subst h₁ h₂ h₃
  exact readCell_cocycle D _ _ _ _ (homotopic_cast (Path.Homotopic.refl (Path.refl _)) rfl rfl
    (fun t => by
      rw [Path.trans_apply]
      split
      · rfl
      · exact (Category.assoc f g l).symm)
    (fun t => by
      rw [Path.trans_apply]
      split <;> rfl)) x

theorem readComp_id_left (g : X.1 ⟶ Y.1) :
    readComp D (𝟙 X.1) g g (Category.id_comp g) = eqToHom (id_comp_readHom D g).symm :=
  readCell_id_left D g _ (fun _ => (Category.id_comp g).symm) _

theorem readComp_id_right (f : X.1 ⟶ Y.1) :
    readComp D f (𝟙 Y.1) f (Category.comp_id f) = eqToHom (readHom_comp_id D f).symm :=
  readCell_id_right D f _ (fun _ => (Category.comp_id f).symm) _

end FactorizationHomology.Bridge

end
