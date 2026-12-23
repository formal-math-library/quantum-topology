import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.InducedObjects
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.FaithfulSections

/-!
# Induced sheaves on products

Let `R` be the regular representation, a sheaf on the classifying stack `B` of an affine group, and
let `π` be its trivial torsor.  On a product `B × D` tensoring with `R` is pullback along the
trivial bundle `D → B × D` followed by its right adjoint, by base change and the projection formula.
The exterior powers of `R` have the same property for the powers of `B`.

## Main definitions and results

* `SatakeTheory.IsInducedClass s c`: classes of sheaves induced along a map.
* `SatakeTheory.InducesProducts π c`: classes of sheaves that are induced on all products.
* `SatakeTheory.inducesProducts_trivialTorsor`: the regular representation.
* `SatakeTheory.InducesProducts.pi`: finite powers.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.Tori

noncomputable section

namespace SatakeTheory

/-- The image of the unit under a right adjoint with the projection formula is induced. -/
theorem isInducedAlong_of_projection {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalCategory E] {F : C ⥤ E} [F.Monoidal] {G : E ⥤ C} (adj : F ⊣ G)
    (h : ∀ X, IsIso (adj.projectionMap X (𝟙_ E))) : IsInducedAlong F (G.obj (𝟙_ E)) :=
  have : IsIso (adj.projectionNatTrans (𝟙_ E)) :=
    have : ∀ X, IsIso ((adj.projectionNatTrans (𝟙_ E)).app X) := h
    NatIso.isIso_of_isIso_app _
  ⟨G, adj, ⟨BraidedCategory.tensorLeftIsoTensorRight _ ≪≫ asIso (adj.projectionNatTrans (𝟙_ E)) ≪≫
    Functor.isoWhiskerLeft F (Functor.isoWhiskerRight (rightUnitorNatIso E) G)⟩⟩

variable {k : Type u} [Field k] [CharZero k] {B K L Y : Prestack k}

/-- Tensoring with sheaves of the class is pullback along the map followed by its right adjoint. -/
def IsInducedClass (s : K ⟶ Y) (c : SheafClasses Y) : Prop :=
  ∀ C : sheafColours Y, toSkeleton C = c → IsInducedAlong (colourPullback s) C

theorem isInducedClass_toSkeleton {s : K ⟶ Y} {C : sheafColours Y} :
    IsInducedClass s (toSkeleton C) ↔ IsInducedAlong (colourPullback s) C :=
  ⟨fun h => h C rfl, fun h _ e =>
    h.of_iso (.refl _) (CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 e.symm).some⟩

/-- Along an equivalence the structure sheaf is induced. -/
theorem isInducedClass_one {s : K ⟶ Y} (hs : IsPointwiseEquivalence s) : IsInducedClass s 1 :=
  have := isEquivalence_colourPullback hs
  isInducedClass_toSkeleton.2 (isInducedAlong_unit _)

/-- Pullback along composites. -/
def colourPullbackComp (t : L ⟶ K) (s : K ⟶ Y) :
    colourPullback s ⋙ colourPullback t ≅ colourPullback (t ≫ s) :=
  InfinityCat.Operators.colourMapComp (isSymmetricMonoidalFunctor_pullback s)
    (isSymmetricMonoidalFunctor_pullback t) (isSymmetricMonoidalFunctor_pullback (t ≫ s))
    (pullback_comp t s).symm

/-- **Induced sheaves along composites.** -/
theorem IsInducedClass.comp {s : K ⟶ Y} {t : L ⟶ K} {b c : SheafClasses Y} (hs : IsInducedClass s c)
    (ht : IsInducedClass t (pullbackClass s b)) : IsInducedClass (t ≫ s) (c * b) := by
  obtain ⟨C, rfl⟩ : ∃ C : sheafColours Y, toSkeleton C = c := Quotient.exists_rep c
  obtain ⟨B, rfl⟩ : ∃ B : sheafColours Y, toSkeleton B = b := Quotient.exists_rep b
  rw [← Skeleton.toSkeleton_tensorObj, isInducedClass_toSkeleton]
  exact ((hs C rfl).comp (ht _ (toSkeleton_colourPullback s B))).of_iso (colourPullbackComp t s)
    (.refl _)

/-- On products with `B` tensoring with the pullback of the class is pullback along the section with
value `π`, followed by its right adjoint. -/
def InducesProducts (π : point k ⟶ B) (c : SheafClasses B) : Prop :=
  ∀ D, IsInducedClass (prod.lift (toPoint D ≫ π) (𝟙 D)) (pullbackClass (prod.fst B D) c)

/-- **Finite powers**: let the maps to `Y` be those to `D` with a family of maps to `B`.  Then the
exterior power of the class is induced along the section of `Y` with all values `π`. -/
theorem InducesProducts.pi {π : point k ⟶ B} {c : SheafClasses B} (hc : InducesProducts π c)
    (J : Type*) [Fintype J] : ∀ {Y D : Prestack k} {q : J → (Y ⟶ B)} {p : Y ⟶ D}
      (_ : ∀ {Z : Prestack k} (h : Z ⟶ D) (g : J → (Z ⟶ B)), ∃! f : Z ⟶ Y, f ≫ p = h ∧
        ∀ j, f ≫ q j = g j) {s : D ⟶ Y} (_ : s ≫ p = 𝟙 D) (_ : ∀ j, s ≫ q j = toPoint D ≫ π),
          IsInducedClass s (∏ j, pullbackClass (q j) c) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ {Y D : Prestack k} {q : J → (Y ⟶ B)}
    {p : Y ⟶ D} (_ : ∀ {Z : Prestack k} (h : Z ⟶ D) (g : J → (Z ⟶ B)), ∃! f : Z ⟶ Y, f ≫ p = h ∧
      ∀ j, f ≫ q j = g j) {s : D ⟶ Y} (_ : s ≫ p = 𝟙 D) (_ : ∀ j, s ≫ q j = toPoint D ≫ π),
        IsInducedClass s (∏ j, pullbackClass (q j) c))
    (fun J J' _ e ih Y D q p h s hp hq => ?_) (fun {Y D q p} h s hp hq => ?_)
    (fun J _ ih Y D q p h s hp hq => ?_) J
  · let _ := Fintype.ofEquiv J' e.symm
    rw [← e.prod_comp]
    refine ih (fun h' g => ?_) hp fun j => hq (e j)
    refine (congrArg ExistsUnique (funext fun f => propext (and_congr_right fun _ => ?_))).mp
      (h h' fun j => g (e.symm j))
    exact ⟨fun H j => by rw [H, e.symm_apply_apply], fun H j => by
      rw [← H, e.apply_symm_apply]⟩
  · have : IsIso s := ⟨p, hp, (h p fun j => j.elim).unique
      ⟨by rw [Category.assoc, hp, Category.comp_id], fun j => j.elim⟩
      ⟨Category.id_comp p, fun j => j.elim⟩⟩
    rw [Fintype.prod_empty]
    exact isInducedClass_one (isPointwiseEquivalence_of_isIso s)
  · obtain ⟨t, ⟨ht, htq⟩, -⟩ := h (prod.snd B D) fun j =>
      j.elim (prod.fst B D) fun _ => toPoint _ ≫ π
    have hts : prod.lift (toPoint D ≫ π) (𝟙 D) ≫ t = s := by
      refine (h (𝟙 D) fun _ => toPoint D ≫ π).unique ⟨?_, fun j => ?_⟩ ⟨hp, hq⟩
      · rw [Category.assoc, ht, prod.lift_snd]
      · rw [Category.assoc, htq]
        cases j with
        | none => exact prod.lift_fst _ _
        | some j => exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ π)
            (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Hom.points_proj _))))
    rw [Fintype.prod_option, mul_comm, ← hts]
    refine (ih (p := prod.lift (q none) p) (fun h' g => ?_) (prod.hom_ext ?_ ?_) fun j =>
      htq (some j)).comp ?_
    · refine (congrArg ExistsUnique (funext fun f => propext ?_)).mp
        (h (h' ≫ prod.snd B D) fun j => j.elim (h' ≫ prod.fst B D) g)
      refine ⟨fun ⟨H, H'⟩ => ⟨prod.hom_ext ?_ ?_, fun j => H' (some j)⟩, ?_⟩
      · rw [Category.assoc, prod.lift_fst]
        exact H' none
      · rw [Category.assoc, prod.lift_snd, H]
      · rintro ⟨rfl, H⟩
        refine ⟨by rw [Category.assoc, prod.lift_snd], fun j => ?_⟩
        cases j with
        | none => exact ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (prod.lift_fst _ _))).symm
        | some j => exact H j
    · rw [Category.assoc, prod.lift_fst, Category.id_comp]
      exact htq none
    · rw [Category.assoc, prod.lift_snd, Category.id_comp, ht]
    · rw [pullbackClass_pullbackClass, htq none]
      exact hc D

/-- **The regular representation is induced on products** with the classifying stack: it is the
pushforward of the structure sheaf from the trivial torsor. -/
theorem inducesProducts_trivialTorsor {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
    {π : point k ⟶ B} (hπ : IsTrivialTorsorPoint k H η π)
    {S : sheafColours (pointSlice B (η.left.app _ (trivialTorsor k H))) ⥤ sheafColours B}
    (adj : colourPullback (pointSlice.toBase B (η.left.app _ (trivialTorsor k H))) ⊣ S) :
    InducesProducts π (toSkeleton (S.obj (𝟙_ _))) := fun D => by
  have := quasicategory_dgAlgebra k
  obtain ⟨ha, hz⟩ := isAffineMorphism_trivialTorsor hη
  obtain ⟨c, hc, -⟩ := exists_lift_pointSlice_trivialTorsor (isEquivalence_toAnimated k) hπ
  obtain ⟨Γ, adjΓ, hΓ, ⟨i⟩⟩ := exists_pushforward_sliceProduct _ ha adj D
  let s := prod.lift (toPoint D ≫ π) (𝟙 D)
  obtain ⟨l, hl, ⟨e⟩⟩ := exists_square_section _ hz (q := prod.fst B D) (p := prod.snd B D)
    (s := s) (by
      rw [prod.lift_snd]
      exact isPointwiseEquivalence_id D) (c := toPoint D ≫ c)
    (by rw [Category.assoc, hc, prod.lift_fst])
  have h : s ≫ prod.lift (prod.fst B D) (prod.snd B D) = s := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst]) (by rw [Category.assoc, prod.lift_snd])
  rw [← toSkeleton_colourPullback, isInducedClass_toSkeleton]
  have := isEquivalence_colourPullback hl
  refine ((isInducedAlong_of_projection adjΓ fun X => hΓ X _).comp (E' := colourPullback l)
    (B := 𝟙_ _) ((isInducedAlong_unit _).of_iso (.refl _)
      (Functor.Monoidal.εIso (colourPullback _)))).of_iso (e.symm ≪≫ colourPullbackComp s _ ≪≫
        eqToIso (congrArg colourPullback h)) (ρ_ _ ≪≫ i.symm)

end SatakeTheory

end
