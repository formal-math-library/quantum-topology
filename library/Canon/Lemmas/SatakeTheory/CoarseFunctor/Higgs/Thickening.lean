import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DeformationValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.FlatCharts

/-!
# Deformations of a bundle that are reglued along a disc

A cover of a scheme by an open and a disc gives one over the dual numbers.  A deformation of a
bundle with a frame on the disc can be reglued by a point `γ` of the group on the punctured disc
that is `1` modulo `ε`.  This adds to the value of a covector its value on the constant deformation
reglued by `γ`.

## Main definitions

* `SatakeTheory.CoarseFunctor.DiscCover.thick`: the cover over the dual numbers.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.deformationValue_reglue`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace SatakeTheory.CoarseFunctor

section Flat

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Flat maps of algebras give flat maps of products. -/
theorem flat_whiskerLeft_testHom {R A : CommAlgCat.{u} k} (φ : R ⟶ A)
    (h : φ.hom.toRingHom.Flat) : Flat (X ◁ testHom φ).left := by
  have h1 : Flat (testHom φ).left := (HasRingHomProperty.Spec_iff (P := @Flat)).2 h
  exact MorphismProperty.of_isPullback
    ((BeilinsonDrinfeld.isPullback_whiskerLeft_snd X (testHom φ)).map (Over.forget _)).flip h1

/-- Dual numbers are flat. -/
theorem flat_dualι (R : CommAlgCat.{u} k) : (dualι R).hom.toRingHom.Flat := by
  have : Module.Flat R (DualNumber R) := inferInstanceAs (Module.Flat R (R × R))
  exact RingHom.flat_algebraMap_iff.2 this

end Flat

namespace DiscCover

section Thick

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R A B : CommAlgCat.{u} k}

instance (R : CommAlgCat.{u} k) : Flat (X ◁ testHom (dualι R)).left :=
  flat_whiskerLeft_testHom _ (flat_dualι R)

theorem whiskerLeft_testHom_comp (f : R ⟶ A) (g : A ⟶ B) :
    X ◁ testHom g ≫ X ◁ testHom f = X ◁ testHom (f ≫ g) := by
  simp [testHom]

instance (R : CommAlgCat.{u} k) : Flat (X ◁ testHom (dualι R ≫ dualι (dual R))).left :=
  flat_whiskerLeft_testHom _ ((flat_dualι R).comp (flat_dualι (dual R)))

variable (C : DiscCover (X ⊗ testScheme R))

/-- The cover over the dual numbers. -/
abbrev thick : DiscCover (X ⊗ testScheme (dual R)) := C.pullback (X ◁ testHom (dualι R))

variable (f : R ⟶ A) [Flat (X ◁ testHom f).left] (g : R ⟶ B) [Flat (X ◁ testHom g).left]

/-- Pullbacks of a cover are compatible with maps of algebras. -/
abbrev change (φ : A ⟶ B) (h : f ≫ φ = g) :
    Hom (X ◁ testHom φ) (C.pullback (X ◁ testHom g)) (C.pullback (X ◁ testHom f)) :=
  (C.pullbackFst (X ◁ testHom g)).lift _ (by rw [whiskerLeft_testHom_comp, h])

/-- The cover as a closed fibre of a pullback. -/
abbrev fibre (φ : A ⟶ R) (h : f ≫ φ = 𝟙 R) : Hom (X ◁ testHom φ) C (C.pullback (X ◁ testHom f)) :=
  (Hom.id C).lift _ (by rw [whiskerLeft_testHom_comp, h]; simp [testHom])

end Thick

section Families

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {Y₀ Y₁ Y₂ : Over (Spec (CommRingCat.of k))} {C₀ : DiscCover Y₀}
  {C₁ : DiscCover Y₁} {C₂ : DiscCover Y₂} {f : Y₂ ⟶ Y₁} {g : Y₀ ⟶ Y₂} (j : Hom f C₂ C₁)
  (α : Hom g C₀ C₂) {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C₁.off}
  {κ : C₂.punctured ⟶ (Q.pullback j.off).tot}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C₀.off} {τ : C₀.punctured ⟶ P.tot}

/-- Maps to a torsor glued from a pullback. -/
theorem Glued.exists_map_pullback (F : C₂.Glued (Q.pullback j.off) κ) (E : C₀.Glued P τ)
    (hτ : τ ≫ P.proj = C₀.toOff) (hκ : κ ≫ (Q.pullback j.off).proj = C₂.toOff) {h : C₀.off ⟶ C₁.off}
    (m : MapOver h P Q) (hh : α.off ≫ j.off = h)
    (hm : τ ≫ m.hom = α.punctured ≫ κ ≫ Q.pullbackFst j.off) :
    ∃ n : MapOver g E.torsor F.torsor, E.off.hom ≫ n.hom =
      ((MapOver.ofPullback Q j.off).lift m α.off hh).hom ≫ F.off.hom := by
  obtain ⟨n, hn, -⟩ := F.exists_map α E ((MapOver.ofPullback Q j.off).lift m α.off hh) 1 (by
    rw [MonObj.comp_one, (Q.pullback j.off).action.act_one_point]
    refine (Q.isPullback_pullbackFst j.off).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans
        ((congrArg (τ ≫ ·) (MapOver.lift_hom_fst _ _ _ _)).trans ?_)
      rw [hm, Category.assoc]
    · rw [Category.assoc, MapOver.isPullback _ |>.w, ← Category.assoc, hτ, Category.assoc, hκ,
        α.punctured_comp_toOff]) hτ
  exact ⟨n, hn⟩

end Families

section Composites

variable {k : Type u} [Field k] {Y Y' Y'' : Over (Spec (CommRingCat.of k))} (C : DiscCover Y)

/-- The map of the punctured disc. -/
def puncι : C.punctured ⟶ Y := C.toOff ≫ C.offι

variable {C} {C' : DiscCover Y'} {f : Y' ⟶ Y}

@[reassoc]
theorem Hom.punctured_comp_puncι (φ : Hom f C' C) : φ.punctured ≫ C.puncι = C'.puncι ≫ f := by
  rw [puncι, ← Category.assoc, φ.punctured_comp_toOff, Category.assoc, φ.off_comp, puncι,
    Category.assoc]

theorem punctured_hom_ext [Flat f.left] {T : Over (Spec (CommRingCat.of k))}
    {a b : T ⟶ (C.pullback f).punctured}
    (h : a ≫ (C.pullbackFst f).punctured = b ≫ (C.pullbackFst f).punctured)
    (h' : a ≫ (C.pullback f).puncι = b ≫ (C.pullback f).puncι) : a = b := by
  have e : (C.pullback f).puncι = pullback.snd (C.toOff ≫ C.offι) f := pullback.lift_snd _ _ _
  rw [e] at h'
  exact pullback.hom_ext h h'

theorem off_hom_ext [Flat f.left] {T : Over (Spec (CommRingCat.of k))}
    {a b : T ⟶ (C.pullback f).off} (h : a ≫ (C.pullbackFst f).off = b ≫ (C.pullbackFst f).off)
    (h' : a ≫ (C.pullback f).offι = b ≫ (C.pullback f).offι) : a = b :=
  pullback.hom_ext h h'

variable {C'' : DiscCover Y''} {f' : Y'' ⟶ Y} (φ : Hom f' C'' C) (g : Y'' ⟶ Y') (h : g ≫ f = f')

@[reassoc (attr := simp)]
theorem Hom.lift_off_fst [Flat f.left] : (φ.lift g h).off ≫ (C.pullbackFst f).off = φ.off :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem Hom.lift_punctured_fst [Flat f.left] :
    (φ.lift g h).punctured ≫ (C.pullbackFst f).punctured = φ.punctured :=
  pullback.lift_fst _ _ _

end Composites

section Composites₂

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R A B D : CommAlgCat.{u} k}
  (C : DiscCover (X ⊗ testScheme R)) (f : R ⟶ A) [Flat (X ◁ testHom f).left] (g : R ⟶ B)
  [Flat (X ◁ testHom g).left] (h : R ⟶ D) [Flat (X ◁ testHom h).left] (φ : A ⟶ B) (ψ : B ⟶ D)
  (χ : A ⟶ D) (hφ : f ≫ φ = g) (hψ : g ≫ ψ = h) (hχ : f ≫ χ = h)

/-- Changes of algebras compose, on opens and on punctured discs. -/
theorem change_comp (e : φ ≫ ψ = χ) :
    (C.change g h ψ hψ).off ≫ (C.change f g φ hφ).off = (C.change f h χ hχ).off ∧
      (C.change g h ψ hψ).punctured ≫ (C.change f g φ hφ).punctured =
        (C.change f h χ hχ).punctured := by
  refine ⟨off_hom_ext (by simp) ?_, punctured_hom_ext (by simp) ?_⟩
  · rw [Category.assoc, Hom.off_comp, ← Category.assoc, Hom.off_comp, Hom.off_comp, Category.assoc,
      whiskerLeft_testHom_comp, e]
  · rw [Category.assoc, Hom.punctured_comp_puncι, Hom.punctured_comp_puncι_assoc,
      Hom.punctured_comp_puncι, whiskerLeft_testHom_comp, e]

/-- The change along the identity is the identity. -/
theorem change_id (e : f ≫ 𝟙 A = f) :
    (C.change f f (𝟙 A) e).off = 𝟙 _ ∧ (C.change f f (𝟙 A) e).punctured = 𝟙 _ := by
  have e' : X ◁ testHom (𝟙 A) = 𝟙 _ := by simp [testHom]
  refine ⟨off_hom_ext (by simp) ?_, punctured_hom_ext (by simp) ?_⟩
  · rw [Hom.off_comp, e', Category.comp_id, Category.id_comp]
  · rw [Hom.punctured_comp_puncι, e', Category.comp_id, Category.id_comp]

/-- The closed fibre is compatible with changes of algebras. -/
theorem fibre_comp_change (ρ : B ⟶ R) (hρ : g ≫ ρ = 𝟙 R) (ρ' : A ⟶ R) (hρ' : f ≫ ρ' = 𝟙 R)
    (e : φ ≫ ρ = ρ') :
    (C.fibre g ρ hρ).off ≫ (C.change f g φ hφ).off = (C.fibre f ρ' hρ').off ∧
      (C.fibre g ρ hρ).punctured ≫ (C.change f g φ hφ).punctured =
        (C.fibre f ρ' hρ').punctured := by
  refine ⟨off_hom_ext (by simp) ?_, punctured_hom_ext (by simp) ?_⟩
  · rw [Category.assoc, Hom.off_comp, ← Category.assoc, Hom.off_comp, Hom.off_comp, Category.assoc,
      whiskerLeft_testHom_comp, e]
  · rw [Category.assoc, Hom.punctured_comp_puncι, Hom.punctured_comp_puncι_assoc,
      Hom.punctured_comp_puncι, whiskerLeft_testHom_comp, e]

/-- A change of algebras that factors through the closed fibre. -/
theorem change_eq_fibre (ρ : A ⟶ R) (hρ : f ≫ ρ = 𝟙 R) (e : ρ ≫ g = φ) :
    (C.change f g φ hφ).off = (C.pullbackFst (X ◁ testHom g)).off ≫ (C.fibre f ρ hρ).off ∧
      (C.change f g φ hφ).punctured =
        (C.pullbackFst (X ◁ testHom g)).punctured ≫ (C.fibre f ρ hρ).punctured := by
  refine ⟨off_hom_ext ?_ ?_, punctured_hom_ext ?_ ?_⟩
  · simp only [Hom.lift_off_fst, Category.assoc]
    exact (Category.comp_id _).symm
  · rw [Category.assoc, Hom.off_comp, Hom.off_comp, ← Category.assoc, Hom.off_comp, Category.assoc,
      whiskerLeft_testHom_comp, e]
  · simp only [Hom.lift_punctured_fst, Category.assoc]
    exact (Category.comp_id _).symm
  · rw [Category.assoc, Hom.punctured_comp_puncι, Hom.punctured_comp_puncι,
      Hom.punctured_comp_puncι_assoc, whiskerLeft_testHom_comp, e]

end Composites₂

section Reglue

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {Y₀ Y₁ Y₂ : Over (Spec (CommRingCat.of k))} {C₀ : DiscCover Y₀}
  {C₁ : DiscCover Y₁} {C₂ : DiscCover Y₂} {fi : Y₀ ⟶ Y₁} {fp : Y₁ ⟶ Y₀} {fj fj' : Y₂ ⟶ Y₁}
  {fα fβ fδ : Y₁ ⟶ Y₂} {i : Hom fi C₀ C₁} {p : Hom fp C₁ C₀} {j : Hom fj C₂ C₁} {j' : Hom fj' C₂ C₁}
  {α : Hom fα C₁ C₂} {β : Hom fβ C₁ C₂} {δ : Hom fδ C₁ C₂}

/-- Two deformations of a glued torsor, one of which is reglued by a loop, form a family. -/
theorem exists_family [CompactSpace Y₂.left]
    (hαj : α.off ≫ j.off = 𝟙 _ ∧ α.punctured ≫ j.punctured = 𝟙 _)
    (hδj : δ.off ≫ j.off = 𝟙 _ ∧ δ.punctured ≫ j.punctured = 𝟙 _)
    (hβj : β.off ≫ j.off = p.off ≫ i.off ∧ β.punctured ≫ j.punctured = p.punctured ≫ i.punctured)
    (hαj' : α.punctured ≫ j'.punctured = p.punctured ≫ i.punctured)
    (hδj' : δ.punctured ≫ j'.punctured = 𝟙 _) (hβj' : β.punctured ≫ j'.punctured = 𝟙 _)
    (hβ : i.off ≫ β.off = i.off ≫ α.off) (hδ : i.off ≫ δ.off = i.off ≫ α.off)
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C₀.off} {τ : C₀.punctured ⟶ P.tot}
    (T₀ : C₀.Glued P τ) {γ : C₁.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (hγ : i.punctured ≫ γ = 1)
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C₁.off}
    {κ : C₁.punctured ⟶ Q.tot} (hκ : κ ≫ Q.proj = C₁.toOff)
    (m : MapOver i.off P Q) (hm : τ ≫ m.hom = i.punctured ≫ κ)
    (T : C₁.Glued Q κ) (n : MapOver fi T₀.torsor T.torsor)
    (hn : T₀.off.hom ≫ n.hom = m.hom ≫ T.off.hom)
    {κ' : C₁.punctured ⟶ Q.tot} (hκ' : κ' = lift κ γ ≫ Q.act) (T' : C₁.Glued Q κ')
    (n' : MapOver fi T₀.torsor T'.torsor)
    (hn' : T₀.off.hom ≫ n'.hom = m.hom ≫ T'.off.hom)
    {Q₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C₁.off}
    {κ₀ : C₁.punctured ⟶ Q₀.tot} (hκ₀ : κ₀ ≫ Q₀.proj = C₁.toOff)
    (e₀ : MapOver p.off Q₀ P) (he₀ : κ₀ ≫ e₀.hom = p.punctured ≫ τ)
    {κ₁ : C₁.punctured ⟶ Q₀.tot} (hκ₁ : κ₁ = lift κ₀ γ ≫ Q₀.act) (T₁ : C₁.Glued Q₀ κ₁)
    (n₁ : MapOver fi T₀.torsor T₁.torsor)
    (m₁ : MapOver i.off P Q₀) (hm₁ : m₁.hom ≫ e₀.hom = 𝟙 _)
    (hn₁ : T₀.off.hom ≫ n₁.hom = m₁.hom ≫ T₁.off.hom) :
    ∃ (F : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y₂) (a₁ : MapOver fα T.torsor F)
      (a₂ : MapOver fβ T₁.torsor F) (a₃ : MapOver fδ T'.torsor F),
      ∀ (_ : fi ≫ fβ = fi ≫ fα) (_ : fi ≫ fδ = fi ≫ fα),
        n₁.hom ≫ a₂.hom = n.hom ≫ a₁.hom ∧ n'.hom ≫ a₃.hom = n.hom ≫ a₁.hom := by
  subst hκ' hκ₁
  let κ₁ : C₂.punctured ⟶ (Q.pullback j.off).tot := (Q.isPullback_pullbackFst j.off).lift
    (j.punctured ≫ κ) C₂.toOff (by rw [Category.assoc, hκ, j.punctured_comp_toOff])
  let κF := lift κ₁ (j'.punctured ≫ γ) ≫ (Q.pullback j.off).act
  have hκF : κF ≫ (Q.pullback j.off).proj = C₂.toOff := by
    rw [act_lift_proj]
    exact IsPullback.lift_snd _ _ _ _
  have hκF' : κF ≫ Q.pullbackFst j.off =
      lift (j.punctured ≫ κ) (j'.punctured ≫ γ) ≫ Q.act := by
    refine (act_lift_mapOver (MapOver.ofPullback Q j.off) _ _).trans ?_
    exact congrArg (fun a => lift a _ ≫ Q.act) (IsPullback.lift_fst _ _ _ _)
  obtain ⟨F⟩ := nonempty_glued hκF
  have key {Z : Over (Spec (.of k))} (t : Z ⟶ C₂.punctured) : t ≫ κF ≫ Q.pullbackFst j.off =
      lift ((t ≫ j.punctured) ≫ κ) ((t ≫ j'.punctured) ≫ γ) ≫ Q.act := by
    rw [hκF', comp_lift_assoc, Category.assoc, Category.assoc]
  obtain ⟨a₁, ha₁⟩ := F.exists_map_pullback j α T hκ hκF (MapOver.idMap Q rfl) hαj.1 (by
    rw [key, hαj.2, hαj', Category.assoc, hγ, MonObj.comp_one, Q.action.act_one_point]
    simp)
  obtain ⟨a₂, ha₂⟩ := F.exists_map_pullback j β T₁ (by rw [act_lift_proj, hκ₀]) hκF (e₀.comp m)
    hβj.1 (by
      rw [key, hβj.2, hβj', Category.id_comp, act_lift_mapOver, Category.assoc, ← hm]
      refine congrArg (fun a => lift a γ ≫ Q.act) ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.hom) he₀).trans
        (Category.assoc _ _ _)))
  obtain ⟨a₃, ha₃⟩ := F.exists_map_pullback j δ T' (by rw [act_lift_proj, hκ]) hκF
    (MapOver.idMap Q rfl) hδj.1 (by
      rw [key, hδj.2, hδj']
      simp)
  refine ⟨F.torsor, a₁, a₂, a₃, fun w₂ w₃ => ⟨?_, ?_⟩⟩
  · refine congrArg MapOver.hom (T₀.map_ext (n := n₁.compOver a₂ w₂) (n' := n.compOver a₁ rfl) ?_)
    change T₀.off.hom ≫ n₁.hom ≫ a₂.hom = T₀.off.hom ≫ n.hom ≫ a₁.hom
    rw [reassoc_of% hn, ha₁, reassoc_of% hn₁, ha₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ F.off.hom) ((Q.isPullback_pullbackFst j.off).hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (m₁.hom ≫ ·)
        (MapOver.lift_hom_fst _ _ _ _)).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (m.hom ≫ ·) (MapOver.lift_hom_fst _ _ _ _))).symm))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.hom) hm₁).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
    · rw [Category.assoc, Category.assoc, (MapOver.isPullback _).w, (MapOver.isPullback _).w,
        reassoc_of% m₁.isPullback.w, reassoc_of% m.isPullback.w, hβ]
  · refine congrArg MapOver.hom (T₀.map_ext (n := n'.compOver a₃ w₃) (n' := n.compOver a₁ rfl) ?_)
    change T₀.off.hom ≫ n'.hom ≫ a₃.hom = T₀.off.hom ≫ n.hom ≫ a₁.hom
    rw [reassoc_of% hn, ha₁, reassoc_of% hn', ha₃, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ F.off.hom) ((Q.isPullback_pullbackFst j.off).hom_ext ?_ ?_)
    · exact (Category.assoc _ _ _).trans ((congrArg (m.hom ≫ ·)
        (MapOver.lift_hom_fst _ _ _ _)).trans ((Category.assoc _ _ _).trans
          (congrArg (m.hom ≫ ·) (MapOver.lift_hom_fst _ _ _ _))).symm)
    · rw [Category.assoc, Category.assoc, (MapOver.isPullback _).w, (MapOver.isPullback _).w,
        reassoc_of% m.isPullback.w, reassoc_of% m.isPullback.w, hδ]

end Reglue

section Thickening

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  (C : DiscCover (X ⊗ testScheme R))

/-- The closed fibre of the cover over the dual numbers. -/
abbrev closed : Hom (X ◁ testHom (dualπ R)) C C.thick :=
  C.fibre (dualι R) (dualπ R) dualι_dualπ

/-- The projection of the cover over the dual numbers. -/
abbrev thickFst : Hom (X ◁ testHom (dualι R)) C.thick C :=
  C.pullbackFst (X ◁ testHom (dualι R))

variable {C}

/-- **Regluing a deformation** by a loop `γ = 1 + ε v` adds the value of the covector on the
constant deformation reglued by `γ`. -/
theorem deformationValue_reglue [QuasiCompact X.hom]
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}
    (T₀ : C.Glued P τ)
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R T₀.torsor))
    {γ : C.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (hγ : C.closed.punctured ≫ γ = 1)
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.thick.off}
    {κ : C.thick.punctured ⟶ Q.tot} (hκ : κ ≫ Q.proj = C.thick.toOff)
    (m : MapOver C.closed.off P Q) (hm : τ ≫ m.hom = C.closed.punctured ≫ κ)
    (T : C.thick.Glued Q κ) (n : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T.torsor)
    (hn : T₀.off.hom ≫ n.hom = m.hom ≫ T.off.hom)
    {κ' : C.thick.punctured ⟶ Q.tot} (hκ' : κ' = lift κ γ ≫ Q.act) (T' : C.thick.Glued Q κ')
    (n' : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T'.torsor)
    (hn' : T₀.off.hom ≫ n'.hom = m.hom ≫ T'.off.hom)
    {Q₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.thick.off}
    {κ₀ : C.thick.punctured ⟶ Q₀.tot} (hκ₀ : κ₀ ≫ Q₀.proj = C.thick.toOff)
    (e₀ : MapOver C.thickFst.off Q₀ P) (he₀ : κ₀ ≫ e₀.hom = C.thickFst.punctured ≫ τ)
    {κ₁ : C.thick.punctured ⟶ Q₀.tot} (hκ₁ : κ₁ = lift κ₀ γ ≫ Q₀.act) (T₁ : C.thick.Glued Q₀ κ₁)
    (n₁ : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T₁.torsor) (m₁ : MapOver C.closed.off P Q₀)
    (hm₁ : m₁.hom ≫ e₀.hom = 𝟙 _) (hn₁ : T₀.off.hom ≫ n₁.hom = m₁.hom ≫ T₁.off.hom) :
    deformationValue ξ n' = deformationValue ξ n + deformationValue ξ n₁ := by
  let ι₂ := dualι R ≫ dualι (dual R)
  let b := dualLift (dualπ R ≫ dualι R) DualNumber.eps DualNumber.eps_mul_eps
  let d := dualLift (𝟙 (dual R)) DualNumber.eps DualNumber.eps_mul_eps
  have hι : ι₂ ≫ dualπ (dual R) = dualι R := by simp [ι₂]
  have hb : ι₂ ≫ b = dualι R := by simp [ι₂, b]
  have hd : ι₂ ≫ d = dualι R := by simp [ι₂, d]
  have hq : ι₂ ≫ dualπ (dual R) ≫ dualπ R = 𝟙 R := by simp [ι₂]
  have w₂ : b ≫ dualπ R = dualπ (dual R) ≫ dualπ R := (dualLift_eps_dualπ _).trans (by simp)
  have w₃ : d ≫ dualπ R = dualπ (dual R) ≫ dualπ R := (dualLift_eps_dualπ _).trans (by simp)
  have h1 := C.change_id (dualι R) (Category.comp_id _)
  have h0 := C.change_eq_fibre (dualι R) (dualι R) (dualπ R ≫ dualι R) (by simp) (dualπ R)
    dualι_dualπ rfl
  have hαj := C.change_comp (dualι R) ι₂ (dualι R) (dualι (dual R)) (dualπ (dual R)) (𝟙 _) rfl hι
    (Category.comp_id _) dualι_dualπ
  have hδj := C.change_comp (dualι R) ι₂ (dualι R) (dualι (dual R)) d (𝟙 _) rfl hd
    (Category.comp_id _) (dualι_dualLift _ _ _)
  have hβj := C.change_comp (dualι R) ι₂ (dualι R) (dualι (dual R)) b (dualπ R ≫ dualι R) rfl hb
    (by simp) (dualι_dualLift _ _ _)
  have hαj' := C.change_comp (dualι R) ι₂ (dualι R) (dualShift R) (dualπ (dual R))
    (dualπ R ≫ dualι R) dualι_dualShift hι (by simp) dualShift_dualπ
  have hδj' := C.change_comp (dualι R) ι₂ (dualι R) (dualShift R) d (𝟙 _) dualι_dualShift hd
    (Category.comp_id _) ((dualShift_dualLift _ _ _).trans (by
      simp only [Category.comp_id, dualLift_dualι_eps]))
  have hβj' := C.change_comp (dualι R) ι₂ (dualι R) (dualShift R) b (𝟙 _) dualι_dualShift hb
    (Category.comp_id _) ((dualShift_dualLift _ _ _).trans (by
      simp only [dualι_dualπ_assoc, dualLift_dualι_eps]))
  have c₁ := C.fibre_comp_change ι₂ (dualι R) (dualπ (dual R)) hι (dualπ R) dualι_dualπ _ hq rfl
  have c₂ := C.fibre_comp_change ι₂ (dualι R) b hb (dualπ R) dualι_dualπ _ hq w₂
  have c₃ := C.fibre_comp_change ι₂ (dualι R) d hd (dualπ R) dualι_dualπ _ hq w₃
  rw [h1.1, h1.2] at hαj hδj hδj' hβj'
  rw [h0.1, h0.2] at hβj hαj'
  obtain ⟨F, a₁, a₂, a₃, h⟩ := exists_family hαj hδj hβj hαj'.2 hδj'.2 hβj'.2 (c₂.1.trans c₁.1.symm)
    (c₃.1.trans c₁.1.symm) T₀ hγ hκ m hm T n hn hκ' T' n' hn' hκ₀ e₀ he₀ hκ₁ T₁ n₁ m₁ hm₁ hn₁
  obtain ⟨e₂, e₃⟩ := h (by simp only [whiskerLeft_testHom_comp, w₂])
    (by simp only [whiskerLeft_testHom_comp, w₃])
  let N := n.compOver a₁ (whiskerLeft_testHom_comp (dualπ (dual R)) (dualπ R))
  rw [deformationValue_eq ξ n (dualπ (dual R)) a₁ rfl (n' := N) rfl,
    deformationValue_eq ξ n₁ b a₂ w₂ (n' := N) e₂, deformationValue_eq ξ n' d a₃ w₃ (n' := N) e₃,
    ← map_add]
  refine congrArg (familyValue ξ N) (Subtype.ext (LinearMap.ext fun x => ?_))
  have hbx := congrArg TrivSqZeroExt.snd (dualLift_apply (dualπ R ≫ dualι R) DualNumber.eps
    DualNumber.eps_mul_eps x)
  have hdx := congrArg TrivSqZeroExt.snd (dualLift_apply (𝟙 (dual R)) DualNumber.eps
    DualNumber.eps_mul_eps x)
  refine hdx.trans (Eq.trans ?_ (congrArg (x.fst.snd + ·) hbx).symm)
  simp

end Thickening

end DiscCover

end SatakeTheory.CoarseFunctor
