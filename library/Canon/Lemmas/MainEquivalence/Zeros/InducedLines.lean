import Canon.Lemmas.MainEquivalence.Zeros.UniqueLine
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite

/-!
# Lines with sections that are induced from bundles

Let a function on a bundle `E` of a group `G` move by a character `χ`. If it has the same zeros as
a section of a line, the line with its section is induced from `E` along `χ`. This holds for
families of bundles and lines, too.

## Main results

* `MainEquivalence.SectionOfLine.exists_equivariant`: one bundle.
* `MainEquivalence.nonempty_hom_bunStackMap`: families.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsTheory.BunPicard SatakeTheory.Tori
open AlgebraicGeometry.SchemeTorsor (MapOver existsUnique_induced_desc isPullback_of_equivariant)
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (χ : G ⟶ lineUnits k)

/-- A function on a torsor that moves by a character and has the zeros of a section of a line is the
section after an equivariant map to the line. -/
theorem SectionOfLine.exists_equivariant {Y : Over (Spec (CommRingCat.of k))}
    {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L} {E : SchemeTorsor G Y}
    {f : E.tot ⟶ lineMonoid k}
    (hf : (E.act ≫ f) * (snd E.tot G ≫ χ ≫ lineUnitsInclusion k) = fst E.tot G ≫ f)
    {J : Y.left.IdealSheafData} (hJ : HasRegularEquations J)
    (h : J.comap E.proj.left = (lineZero k).comap f.left)
    (h' : J.comap L.proj.left = (lineZero k).comap s.toFun.left) :
    ∃ e : E.tot ⟶ L.tot, e ≫ L.proj = E.proj ∧ e ≫ s.toFun = f ∧
      E.act ≫ e = lift (fst E.tot G ≫ e) (snd E.tot G ≫ χ) ≫ L.act := by
  have := E.flat
  obtain ⟨e, hp, he⟩ := exists_comp_toFun_eq hJ h h'
  refine ⟨e, hp, he, s.eq_of_comp_toFun_eq ?_ ?_ ?_⟩
  · rw [Category.assoc, hp, Category.assoc, L.lift_act_proj, Category.assoc, hp, E.act_proj]
  · refine eq_of_mul_lineUnitsInclusion (snd E.tot G ≫ χ) ?_
    rw [Category.assoc E.act, he, Category.assoc _ L.act, s.lift_act_mul, Category.assoc (fst _ _),
      he, ← hf, Category.assoc]
  · have : Flat E.act.left :=
      MorphismProperty.of_isPullback (E.isPullback.map (Over.forget _)).flip E.flat
    rw [Category.assoc, he, Over.comp_left, Scheme.IdealSheafData.comap_comp, ← h]
    exact (hJ.comap _).comap _

variable [IsMonHom χ] [IsAffineHom (lineUnits k).hom] [Flat (lineUnits k).hom]
  [LocallyOfFinitePresentation (lineUnits k).hom]

section

variable {Y₁ Y₂ Z₁ Z₂ : Over (Spec (CommRingCat.of k))} {E₁ : SchemeTorsor G Z₁}
  {E₂ : SchemeTorsor G Z₂} {L₁ : SchemeTorsor (lineUnits k) Y₁} {L₂ : SchemeTorsor (lineUnits k) Y₂}
  {g₁ : Z₁ ⟶ Y₁} {g₂ : Z₂ ⟶ Y₂} {a : Y₂ ⟶ Y₁} {b : Z₂ ⟶ Z₁}

/-- Maps from induced lines that respect functions are natural. -/
theorem comp_eq_inducedMapOver_comp {m : MapOver a L₂ L₁} {n : MapOver b E₂ E₁}
    {θ₁ : MapOver g₁ (inducedAlong χ E₁) L₁} {θ₂ : MapOver g₂ (inducedAlong χ E₂) L₂}
    (w : g₂ ≫ a = b ≫ g₁) {s₁ : SectionOfLine L₁} {s₂ : SectionOfLine L₂}
    {f₁ : E₁.tot ⟶ lineMonoid k} {f₂ : E₂.tot ⟶ lineMonoid k} (hm : m.hom ≫ s₁.toFun = s₂.toFun)
    (hn : n.hom ≫ f₁ = f₂) (h₁ : toInducedAlong χ E₁ ≫ θ₁.hom ≫ s₁.toFun = f₁)
    (h₂ : toInducedAlong χ E₂ ≫ θ₂.hom ≫ s₂.toFun = f₂)
    (hr : HasRegularEquations ((lineZero k).comap f₂.left)) :
    θ₂.hom ≫ m.hom = (inducedMapOver χ n).hom ≫ θ₁.hom := by
  refine congrArg MapOver.hom (compOver_eq_of_induced χ (m₁ := θ₂) (n₁ := m)
    (m₂ := inducedMapOver χ n) (n₂ := θ₁) w rfl ?_)
  have h : (toInducedAlong χ E₂ ≫ θ₂.hom ≫ m.hom) ≫ s₁.toFun = f₂ := by
    rw [Category.assoc, Category.assoc, hm, h₂]
  refine s₁.eq_of_comp_toFun_eq ?_ ?_ (h ▸ hr)
  · simp only [Category.assoc]
    rw [m.isPullback.w, θ₁.isPullback.w, reassoc_of% θ₂.isPullback.w,
      reassoc_of% (inducedMapOver χ n).isPullback.w, w]
  · rw [h, toInducedAlong_inducedMapOver_assoc, Category.assoc, Category.assoc, h₁, hn]

end

variable {Y : ClassicalPrestack k}

omit [IsAffineHom (lineUnits k).hom] [Flat (lineUnits k).hom]
  [LocallyOfFinitePresentation (lineUnits k).hom] in
/-- The algebras of two families of bundles are identified naturally. -/
theorem eqToHom_algebra_naturality {G' : Over (Spec (CommRingCat.of k))} [GrpObj G']
    (E : Y.toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory)
    (F : Y.toBasedCategory ⥤ᵇ (bunStack X G').toBasedCategory) {y z : Y.obj} (m : y ⟶ z) :
    BunPoint.Hom.map (F.map m) ≫ eqToHom ((F.w_obj z).trans (E.w_obj z).symm) =
      eqToHom ((F.w_obj y).trans (E.w_obj y).symm) ≫ BunPoint.Hom.map (E.map m) := by
  have key {R₁ R₂ R₃ R₄ R₅ R₆ : CommAlgCat.{u} k} (p₁ : R₁ = R₂) (f : R₂ ⟶ R₃) (p₂ : R₃ = R₄)
      (p₃ : R₄ = R₅) (q₁ : R₁ = R₆) (q₂ : R₆ = R₂) (q₃ : R₃ = R₅) :
      (eqToHom p₁ ≫ f ≫ eqToHom p₂) ≫ eqToHom p₃ =
        eqToHom q₁ ≫ eqToHom q₂ ≫ f ≫ eqToHom q₃ := by
    subst p₁ p₂ p₃ q₂
    simp
  exact (congrArg (· ≫ eqToHom ((F.w_obj z).trans (E.w_obj z).symm))
    (Functor.congr_hom F.w m)).trans ((key _ _ _ _ ((F.w_obj y).trans (E.w_obj y).symm) _ _).trans
      (congrArg (eqToHom ((F.w_obj y).trans (E.w_obj y).symm) ≫ ·) (Functor.congr_hom E.w m)).symm)

variable {E : Y.toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory}
  {F : Y.toBasedCategory ⥤ᵇ (bunStack X (lineUnits k)).toBasedCategory}

/-- **A family of lines with sections is induced from a family of bundles** if the bundles map to
the lines equivariantly along a character, and the sections are not zero divisors there. -/
theorem nonempty_hom_bunStackMap {f : ∀ y, (BunPoint.torsor (E.obj y)).tot ⟶ lineMonoid k}
    {s : ∀ y, SectionOfLine (BunPoint.torsor (F.obj y))}
    (hf : ∀ {y z : Y.obj} (m : y ⟶ z), (BunPoint.Hom.torsor (E.map m)).hom ≫ f y = f z)
    (hs : ∀ {y z : Y.obj} (m : y ⟶ z),
      (BunPoint.Hom.torsor (F.map m)).hom ≫ (s y).toFun = (s z).toFun)
    (hr : ∀ y, HasRegularEquations ((lineZero k).comap (f y).left))
    (he : ∀ y, ∃ e : (BunPoint.torsor (E.obj y)).tot ⟶ (BunPoint.torsor (F.obj y)).tot,
      e ≫ (BunPoint.torsor (F.obj y)).proj = (BunPoint.torsor (E.obj y)).proj ≫
        X ◁ (algSpec (.of k)).map (eqToHom ((F.w_obj y).trans (E.w_obj y).symm)).op ∧
      e ≫ (s y).toFun = f y ∧ (BunPoint.torsor (E.obj y)).act ≫ e =
        lift (fst _ G ≫ e) (snd _ G ≫ χ) ≫ (BunPoint.torsor (F.obj y)).act) :
    Nonempty (F ⟶ E.comp (bunStackMap X χ)) := by
  choose e hp he ha using he
  choose θ hθ hθp hθa using fun y => (existsUnique_induced_desc χ (toInducedAlong χ _)
    (toInducedAlong_proj χ _) (act_toInducedAlong χ _) (e y) (hp y) (ha y)).exists
  let β (y : Y.obj) : (F.obj y : BunPoint X (lineUnits k)) ⟶
      (inducedFunctor X χ).obj (E.obj y) :=
    ⟨eqToHom ((F.w_obj y).trans (E.w_obj y).symm), θ y,
      isPullback_of_equivariant (θ y) (hθp y) (hθa y), hθa y⟩
  have hX {R R₁ R₂ R₃ : CommAlgCat.{u} k} {f : R ⟶ R₁} {g : R₁ ⟶ R₃} {f' : R ⟶ R₂} {g' : R₂ ⟶ R₃}
      (h : f ≫ g = f' ≫ g') : X ◁ (algSpec (.of k)).map g.op ≫ X ◁ (algSpec (.of k)).map f.op =
        X ◁ (algSpec (.of k)).map g'.op ≫ X ◁ (algSpec (.of k)).map f'.op := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h]
  have h (y : Y.obj) : toInducedAlong χ _ ≫ θ y ≫ (s y).toFun = f y := by
    rw [reassoc_of% hθ y, he]
  have hnat {y z : Y.obj} (m : y ⟶ z) : (F.map m : (F.obj y : BunPoint X _) ⟶ F.obj z) ≫ β z =
      β y ≫ (inducedFunctor X χ).map (E.map m) :=
    BunPoint.Hom.ext (eqToHom_algebra_naturality E F m) (comp_eq_inducedMapOver_comp χ
      (hX (eqToHom_algebra_naturality E F m)) (hs m) (hf m) (h y) (h z) (hr z))
  exact ⟨{ app := β
           naturality := fun y z m => hnat m
           isHomLift' := fun y => isHomLift_id_of_map_eq (bunStack X (lineUnits k)) (β y)
            (F.w_obj y) (E.w_obj y) rfl }⟩

end MainEquivalence

end
