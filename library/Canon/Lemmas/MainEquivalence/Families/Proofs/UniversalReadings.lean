import Canon.Lemmas.MainEquivalence.Families.Proofs.OutputReadings

/-!
# Arrows with universal readings

If an arrow over an operation has a universal reading and maps over the identity are given by their
readings, then all arrows over the operation are given by their readings.

## Main result

* `SatakeTheory.MainEquivalence.ImagedReadings.readsArrows_of_universal`
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange IsStronglyCocartesian)

noncomputable section

namespace SatakeTheory.MainEquivalence.ImagedReadings

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O} (R : ImagedReadings hlift hfac P)

/-- The reading of a map at the output of an operation is the inverse image of that at the
identity. -/
theorem map_read_output (ρ : Operation π) {z y : 𝒴} (hz : P.obj z = ρ.tgt) (hy : P.obj y = ρ.tgt)
    (b : z ⟶ y) (h : P.IsHomLift (𝟙 ρ.tgt) b) :
    (R.read ρ).map (⟨𝟙 _, b, h⟩ : (⟨RootTuple.output ρ, z, hz⟩ : BaseChange _ P) ⟶
        ⟨RootTuple.output ρ, y, hy⟩) ≫ eqToHom (R.read_output ρ hy) =
      eqToHom (R.read_output ρ hz) ≫ (pullImaged (toOutput ρ.hom ρ.root)).map
        ((R.read (Operation.identity ρ.tgt ρ.root)).map (⟨𝟙 _, b, h⟩ :
          (⟨RootTuple.output _, z, hz⟩ : BaseChange _ P) ⟶ ⟨RootTuple.output _, y, hy⟩)) := by
  let g : (⟨RootTuple.output _, z, hz⟩ :
    BaseChange (RootTuple.operator (Operation.identity ρ.tgt ρ.root)) P) ⟶
      ⟨RootTuple.output _, y, hy⟩ := ⟨𝟙 _, b, h⟩
  have key : ∀ {Y : RootTuple ρ} (_ : (RootTuple.along (toOutput ρ.hom ρ.root)).obj
      (RootTuple.output (Operation.identity ρ.tgt ρ.root)) = Y) (hz' : P.obj z = Y.tuple.whole)
      (hy' : P.obj y = Y.tuple.whole) (h' : P.IsHomLift ((RootTuple.operator ρ).map (𝟙 Y)) b) e e',
      (R.read ρ).map (⟨𝟙 Y, b, h'⟩ : (⟨Y, z, hz'⟩ : BaseChange _ P) ⟶ ⟨Y, y, hy'⟩) ≫ eqToHom e =
        eqToHom e' ≫ (pullImaged (toOutput ρ.hom ρ.root)).map ((R.read _).map g) := by
    rintro _ rfl _ _ _ _ _
    exact (comp_eqToHom_iff _ _ _).2 ((Functor.congr_hom (R.moveBase_read _) g).trans
      (Category.assoc _ _ _).symm)
  exact key (RootTuple.along_output ρ) _ _ _ _ _

/-- **All arrows over an operation are given by their readings** if one of them has a universal
reading and maps from its target are given by their readings at the identity. -/
theorem readsArrows_of_universal {ρ : Operation π} {x z y : 𝒴} {φ : x ⟶ z}
    (hφ : P.IsStronglyCocartesian ρ.hom φ) (hu : R.ReadsUniversally ρ φ)
    (h : R.ReadsMaps ρ.root z y) : R.ReadsArrows ρ x y := by
  intro hx hy g hg
  have hz : P.obj z = ρ.tgt := IsHomLift.codomain_eq P ρ.hom φ
  have hφ' : P.IsHomLift ρ.hom φ := inferInstance
  have hg' : (imagedIndex hlift hfac ρ).IsHomLift
      ((RootTuple.part ρ).map (RootTuple.operation ρ) ≫ 𝟙 _)
      (g ≫ eqToHom (R.read_output ρ hy)) := by
    rw [Category.comp_id]
    infer_instance
  obtain ⟨f, ⟨hf, ef⟩, uf⟩ := hu hx hz hφ' (W := (R.read _).obj ⟨RootTuple.output _, y, hy⟩) _ hg'
  obtain ⟨b, ⟨hb, eb⟩, ub⟩ := h hz hy f hf
  have key : ∀ (b' : z ⟶ y) (hb' : P.IsHomLift (𝟙 ρ.tgt) b') (ha : P.IsHomLift ρ.hom (φ ≫ b')),
      (R.read ρ).map (⟨RootTuple.operation ρ, φ ≫ b', ha⟩ :
        (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, y, hy⟩) ≫ eqToHom (R.read_output ρ hy) =
      ((R.read ρ).map (⟨RootTuple.operation ρ, φ, hφ'⟩ :
        (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, z, hz⟩) ≫ eqToHom (R.read_output ρ hz)) ≫
        (pullImaged (toOutput ρ.hom ρ.root)).map ((R.read _).map (⟨𝟙 _, b', hb'⟩ :
          (⟨RootTuple.output _, z, hz⟩ : BaseChange _ P) ⟶ ⟨RootTuple.output _, y, hy⟩)) := by
    intro b' hb' ha
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (R.map_read_output ρ hz hy b' hb')).trans
      (Category.assoc _ _ _).symm)
    refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
    refine Eq.trans (congrArg (R.read ρ).map ?_) ((R.read ρ).map_comp _ _)
    exact BaseChange.Hom.ext (Category.comp_id _).symm rfl
  have ha : P.IsHomLift ρ.hom (φ ≫ b) := by
    rw [← Category.comp_id ρ.hom]
    infer_instance
  refine ⟨φ ≫ b, ⟨ha, (cancel_mono (eqToHom (R.read_output ρ hy))).1 ((key b hb ha).trans
    ((congrArg (fun f => _ ≫ (pullImaged (toOutput ρ.hom ρ.root)).map f) eb).trans ef))⟩, ?_⟩
  rintro a ⟨ha', rfl⟩
  obtain ⟨b', ⟨hb', rfl⟩, -⟩ := IsStronglyCocartesian.universal_property P ρ.hom φ
    (𝟙 ρ.tgt) ρ.hom (Category.comp_id _).symm a
  rw [ub b' ⟨hb', uf _ ⟨isHomLift_of_comp_eq (R.read_index _) (⟨𝟙 _, b', hb'⟩ :
    (⟨RootTuple.output _, z, hz⟩ : BaseChange _ P) ⟶ ⟨RootTuple.output _, y, hy⟩),
      (key b' hb' ha').symm⟩⟩]

end SatakeTheory.MainEquivalence.ImagedReadings

end
