import Canon.Lemmas.InfinityCat.Replacement.Proofs.GivenArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.DiagramTStructure

/-!
# t-structures on sections that descend

Let coCartesian sections over `K` descend along a diagram of bases.  If the categories of sections
over the members of the diagram carry t-structures that restriction keeps, the sections over `K` do:
a section is connective or coconnective if its restrictions to all members are.

See more: Lurie, *Higher topos theory*, 3.3.3.2.

## Main results

* `SatakeTheory.CoarseFunctor.isTStructure_relativeNerve`: sections of a relative nerve.
* `SatakeTheory.CoarseFunctor.isTStructure_of_descends`: sections that descend.
* `SatakeTheory.CoarseFunctor.exists_tStructure_of_descends`: on homotopy categories.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Pretriangulated Triangulated
open InfinityCat InfinityCat.Monadicity InfinityCat.replacement
open InfinityCat.MarkedPair (sectionsOver restriction familyOver Descends sectionsOverValue)
open Export (relativeNerve)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {J : Type u} [SmallCategory J]

section RelativeNerve

variable {F : J ⥤ SSet.{u}} {P Q : ∀ j, Set ((F.obj j) _⦋0⦌)}

variable (P) in
/-- The vertices of a relative nerve whose values are among given ones. -/
def nerveValues : Set ((relativeNerve F) _⦋0⦌) :=
  {z | ∃ j, ∃ x ∈ P j, (valueIncl F j).app _ x = z}

/-- The fibres of a relative nerve are the values. -/
theorem fibreValueIso_inv_comp_valueIncl (j : J) :
    (fibreValueIso F (𝟙 (nerve J)) j).inv ≫ valueIncl F j = (fibre _ _).ι :=
  (Iso.inv_comp_eq _).2 (show valueIncl F j = valueToFibre F _ j ≫ _ from rfl)

/-- A value belongs to them if it is among the given ones. -/
theorem valueIncl_mem_nerveValues {j : J} {x : (F.obj j) _⦋0⦌} :
    (valueIncl F j).app _ x ∈ nerveValues P ↔ x ∈ P j := by
  refine ⟨fun ⟨i, y, hy, h⟩ => ?_, fun h => ⟨j, x, h, rfl⟩⟩
  obtain rfl : i = j := congrArg (fun z : ComposableArrows J 0 => z.obj 0)
    (congrArg ((Export.relativeNerve.proj F).app _) h)
  have hι (z : (F.obj i) _⦋0⦌) : (valueIncl F i).app _ z =
      ((fibreValueIso F (𝟙 (nerve J)) i).hom.app _ z).1 := rfl
  rw [hι, hι] at h
  have h' := congrArg ((fibreValueIso F (𝟙 (nerve J)) i).inv.app _) (Subtype.ext h)
  have hi (z : (F.obj i) _⦋0⦌) : (fibreValueIso F (𝟙 (nerve J)) i).inv.app _
      ((fibreValueIso F (𝟙 (nerve J)) i).hom.app _ z) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibreValueIso F (𝟙 (nerve J)) i).hom_inv_id (op ⦋0⦌)) z
  rw [hi, hi] at h'
  exact h' ▸ hy

variable (P) in
/-- The vertices of a fibre whose values are among given ones. -/
theorem preimage_fibreValueIso_inv (j : J) :
    (fibreValueIso F (𝟙 (nerve J)) j).inv.app _ ⁻¹' P j = {y | y.1 ∈ nerveValues P} := by
  ext y
  refine (valueIncl_mem_nerveValues (P := P)).symm.trans ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (fibreValueIso_inv_comp_valueIncl (F := F) j) (op ⦋0⦌)) y
  exact iff_of_eq (congrArg (· ∈ nerveValues P) h)

variable (ht : ∀ j, IsTStructure (F.obj j) (P j) (Q j))

include ht

/-- The t-structures on the fibres of a relative nerve. -/
theorem isTStructure_fibre_relativeNerve (c : (nerve J) _⦋0⦌) :
    IsTStructure (fibre (Export.relativeNerve.proj F ≫ 𝟙 _) ((𝟙 (nerve J) : nerve J ⟶ _).app _ c) :
      SSet.{u}) {y | y.1 ∈ nerveValues P} {y | y.1 ∈ nerveValues Q} := by
  obtain ⟨j, rfl⟩ : ∃ j, objVertex j = c :=
    ⟨(show ComposableArrows J 0 from c).obj 0, ComposableArrows.ext₀ rfl⟩
  have := (ht j).isStableCategory.quasicategory
  have := InfinityCat.quasicategory_of_iso (fibreValueIso F (𝟙 (nerve J)) j)
  rw [← preimage_fibreValueIso_inv P j, ← preimage_fibreValueIso_inv Q j]
  exact (ht j).preimage (isEquivalence_of_isIso (fibreValueIso F (𝟙 (nerve J)) j).inv)

variable (hF : ∀ {i j : J} (f : i ⟶ j), SSet.PreservesSmallColimits.{v} (F.map f) ∧
    (∀ x ∈ P i, (F.map f).app _ x ∈ P j) ∧ ∀ x ∈ Q i, (F.map f).app _ x ∈ Q j)

include hF

/-- The transports of a relative nerve keep the t-structures. -/
theorem exists_isAssociatedFunctor_relativeNerve {c d : (nerve J) _⦋0⦌} (f : Edge c d) :
    ∃ G, IsAssociatedFunctor (Export.relativeNerve.proj F ≫ 𝟙 _) (f.map (𝟙 (nerve J))) G ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) G ∧
      (∀ x, IsZeroVertex (fibre _ _ : SSet.{u}) x → IsZeroVertex (fibre _ _ : SSet.{u})
        (G.app _ x)) ∧
      (∀ x, x.1 ∈ nerveValues P → (G.app _ x).1 ∈ nerveValues P) ∧
      ∀ x, x.1 ∈ nerveValues Q → (G.app _ x).1 ∈ nerveValues Q := by
  obtain ⟨i, rfl⟩ : ∃ j, objVertex j = c :=
    ⟨(show ComposableArrows J 0 from c).obj 0, ComposableArrows.ext₀ rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, objVertex j = d :=
    ⟨(show ComposableArrows J 0 from d).obj 0, ComposableArrows.ext₀ rfl⟩
  have hFq (j) : Quasicategory (F.obj j) := (ht j).isStableCategory.quasicategory
  have hq (j) := InfinityCat.quasicategory_of_iso (fibreValueIso F (𝟙 (nerve J)) j)
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨h₁, h₂, h₃⟩ := hF g
  have hi := isEquivalence_of_isIso (fibreValueIso F (𝟙 (nerve J)) i).inv
  have hj := isEquivalence_of_isIso (fibreValueIso F (𝟙 (nerve J)) j).hom
  have hG : SSet.PreservesSmallColimits.{v} (fibreTransport F (𝟙 _) g) :=
    PresentableObj.preservesSmallColimits_comp hi.preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp h₁ hj.preservesSmallColimits)
  have hG' {A : ∀ j, Set ((F.obj j) _⦋0⦌)} (hA : ∀ x ∈ A i, (F.map g).app _ x ∈ A j) (x)
      (hx : x.1 ∈ nerveValues A) : ((fibreTransport F (𝟙 _) g).app _ x).1 ∈ nerveValues A := by
    have h := (preimage_fibreValueIso_inv A i).symm.subset hx
    exact ⟨j, _, hA _ h, rfl⟩
  refine ⟨fibreTransport F (𝟙 _) g, isAssociatedFunctor_fibreTransport g hFq _ rfl,
    (preservesSmallColimits_iff _).1 hG _ fun n => ?_, fun x hx =>
      isZeroVertex_app_of_preservesSmallColimits hG
        (isTStructure_fibre_relativeNerve ht _).isStableCategory.exists_zero hx, hG' h₂, hG' h₃⟩
  have : Finite ((Λ[2, 0] : SSet.{u}).obj n) := Subtype.finite
  exact Countable.toSmall _

/-- **The t-structure on the sections of a relative nerve.** -/
theorem isTStructure_relativeNerve {q : relativeNerve F ⟶ nerve J}
    (hq : Export.relativeNerve.proj F ≫ 𝟙 _ = q) :
    IsTStructure (sectionsOver q (𝟙 (nerve J)) : SSet.{u})
      {s | ∀ c, ((sectionsOverValue q (𝟙 _) c).app _ s).1 ∈ nerveValues P}
      {s | ∀ c, ((sectionsOverValue q (𝟙 _) c).app _ s).1 ∈ nerveValues Q} := by
  subst hq
  have hFq (j) : Quasicategory (F.obj j) := (ht j).isStableCategory.quasicategory
  exact isTStructure_sectionsOver (isCoCartesianFibration_proj_comp hFq (𝟙 (nerve J)))
    (isTStructure_fibre_relativeNerve ht) fun f => exists_isAssociatedFunctor_relativeNerve ht hF f

end RelativeNerve

variable {P : Jᵒᵖ ⥤ SSet.{u}} {K X S : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S}
  {ε : P ⟶ (Functor.const Jᵒᵖ).obj K} [Quasicategory S] (hq : IsCoCartesianFibration q)

omit [SmallCategory J] [Quasicategory S] in
/-- The vertices of a composite with values in a subcomplex. -/
theorem val_app_eq_of_comp_ι {A B C Z : SSet.{u}} {D : Z.Subcomplex} {c : A ⟶ B} {f : B ⟶ C}
    {g : C ⟶ (D : SSet.{u})} {r : B ⟶ K} {h : K ⟶ Z} (e : (f ≫ g) ≫ D.ι = r ≫ h) (x : A _⦋0⦌) :
    (g.app _ ((c ≫ f).app _ x)).1 = h.app _ ((c ≫ r).app _ x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (c.app _ x)
  simp only [NatTrans.comp_app_apply] at h ⊢
  exact h

/-- The values of sections over the base. -/
theorem baseSectionsMap_comp_sectionsOverValue (j : J) :
    (baseSectionsMap v ε hq ≫ sectionsOverValue _ (𝟙 _) (objVertex j)) ≫ (fibre _ _).ι =
      restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j) ≫
        valueIncl (sectionsDiagram q v ε) j := by
  rw [comp_sectionsOverValue_ι, ← lift_baseSectionsMap hq j, ← Category.assoc, lift_whiskerLeft,
    Category.id_comp]

variable (hd : Descends q v (desc ε)) {Q : SSet.{u}} {R : J → SSet.{u}} {c : Q ⟶ sectionsOver q v}
  (hc : IsEquivalence c) {d : ∀ j, R j ⟶ (sectionsDiagram q v ε).obj j}
  (hdj : ∀ j, IsEquivalence (d j)) {r : ∀ j, Q ⟶ R j}
  (hr : ∀ j, AreNaturallyEquivalent (r j ≫ d j)
    (c ≫ restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j)))
  {A B : ∀ j, Set ((R j) _⦋0⦌)} (ht : ∀ j, IsTStructure (R j) (A j) (B j))
  (hT : ∀ {i j : J} (f : i ⟶ j), ∃ T : R i ⟶ R j, SSet.PreservesSmallColimits.{v} T ∧
    AreNaturallyEquivalent (d i ≫ (sectionsDiagram q v ε).map f) (T ≫ d j) ∧
    (∀ x ∈ A i, T.app _ x ∈ A j) ∧ ∀ x ∈ B i, T.app _ x ∈ B j)

include hq hd hc hdj hr ht hT

/-- **The t-structure on sections that descend**, for categories equivalent to those of sections. -/
theorem isTStructure_of_descends :
    IsTStructure Q {x | ∀ j, (r j).app _ x ∈ A j} {x | ∀ j, (r j).app _ x ∈ B j} := by
  have h := (isTStructure_relativeNerve.{v} (fun j => isTStructure_image (hdj j) (ht j))
    (fun {i j} f => by
      obtain ⟨T, hT, h, hA, hB⟩ := hT f
      have := (hdj i).2.1
      have := (hdj j).2.1
      exact ⟨preservesSmallColimits_of_square (hdj i) (hdj j) h hT,
        fun x => mem_image_of_square h hA, fun x => mem_image_of_square h hB⟩)
    (Category.comp_id _)).preimage (hc.comp (isEquivalence_baseSectionsMap hq hd))
  have hmem {A : ∀ j, Set ((R j) _⦋0⦌)} (hA : ∀ j {x y : (R j) _⦋0⦌},
      Nonempty (hoObj x ≅ hoObj y) → x ∈ A j → y ∈ A j) :
      (c ≫ baseSectionsMap v ε hq).app _ ⁻¹' {s | ∀ i, ((sectionsOverValue _ (𝟙 _) i).app _ s).1 ∈
        nerveValues fun j => {y | ∃ x ∈ A j, Nonempty (hoObj ((d j).app _ x) ≅ hoObj y)}} =
      {x | ∀ j, (r j).app _ x ∈ A j} := by
    ext x
    have key (j : J) : ((sectionsOverValue _ (𝟙 _) (objVertex j)).app _
        ((c ≫ baseSectionsMap v ε hq).app _ x)).1 ∈ nerveValues (fun j =>
          {y | ∃ x ∈ A j, Nonempty (hoObj ((d j).app _ x) ≅ hoObj y)}) ↔ (r j).app _ x ∈ A j := by
      have := (hdj j).2.1
      obtain ⟨e⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (hr j) x
      rw [val_app_eq_of_comp_ι (baseSectionsMap_comp_sectionsOverValue (ε := ε) (v := v) hq j)]
      refine valueIncl_mem_nerveValues.trans ⟨fun ⟨y, hy, ⟨i⟩⟩ => ?_, fun h => ⟨_, h, ⟨e⟩⟩⟩
      have := isEquivalence_hoFunctor_map (hdj j)
      exact hA j ⟨(hoFunctor.map (d j)).toFunctor.preimageIso (i ≪≫ e.symm)⟩ hy
    refine ⟨fun h j => (key j).1 (h _), fun h i => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, objVertex j = i :=
      ⟨(show ComposableArrows J 0 from i).obj 0, ComposableArrows.ext₀ rfl⟩
    exact (key j).2 (h j)
  exact hmem (fun j => (ht j).connective_of_iso) ▸ hmem (fun j => (ht j).coconnective_of_iso) ▸ h

omit ht hT

/-- **The t-structure on sections that descend**, on homotopy categories. -/
theorem exists_tStructure_of_descends [UnivLE.{v, u}] (hQ : IsStableCategory Q)
    (hR : ∀ j, IsStableCategory (R j)) (t : ∀ j, TStructure (StableHomotopy (hR j)))
    (hT : ∀ {i j : J} (f : i ⟶ j), ∃ T : R i ⟶ R j, SSet.PreservesSmallColimits.{v} T ∧
      AreNaturallyEquivalent (d i ≫ (sectionsDiagram q v ε).map f) (T ≫ d j) ∧
      (∀ M, (t i).le 0 M → (t j).le 0 ((StableHomotopy.map (hR i) (hR j) T).obj M)) ∧
      ∀ M, (t i).ge 0 M → (t j).ge 0 ((StableHomotopy.map (hR i) (hR j) T).obj M))
    (hrc : ∀ j, SSet.PreservesSmallColimits.{v} (r j)) :
    ∃ T : TStructure (StableHomotopy hQ),
      (∀ n M, T.le n M ↔ ∀ j, (t j).le n ((StableHomotopy.map hQ (hR j) (r j)).obj M)) ∧
      ∀ n M, T.ge n M ↔ ∀ j, (t j).ge n ((StableHomotopy.map hQ (hR j) (r j)).obj M) := by
  have h := isTStructure_of_descends hq hd hc hdj hr
    (fun j => isTStructure_of_stableHomotopy (hR j) (t j)) fun f => by
      obtain ⟨T, hT, hf, hP, hQ⟩ := hT f
      exact ⟨T, hT, hf, fun x hx => hP _ hx, fun x hx => hQ _ hx⟩
  obtain ⟨T, hP, hQ'⟩ := exists_tStructure_stableHomotopy hQ h
  choose _ _ using fun j => StableHomotopy.exists_isTriangulated_map (hC := hQ) (hD := hR j) (hrc j)
  let F (j : J) := StableHomotopy.map hQ (hR j) (r j)
  exact ⟨T, fun n M => (le_iff_le_zero T n M).trans ((hP (M⟦n⟧).as.as).trans
      (forall_congr' fun j => (le_map_iff (t j) (F j) n M).symm)),
    fun n M => (ge_iff_ge_zero T n M).trans ((hQ' (M⟦n⟧).as.as).trans
      (forall_congr' fun j => (ge_map_iff (t j) (F j) n M).symm))⟩

end SatakeTheory.CoarseFunctor

end
