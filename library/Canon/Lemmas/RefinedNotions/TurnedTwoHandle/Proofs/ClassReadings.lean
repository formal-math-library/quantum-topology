/-
Classes in Floer homology over the field with two elements.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedClasses
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassTheory

/-!
# The theory of classes of Floer homology

An element of the Floer homology of a based three-manifold, in the hat flavour, is read on the
surface of a side in the complex of a pair of handlebodies. Unless it is zero, its reading is not
zero. So the elements are the classes of a theory.

## Main definition

* `RefinedNotions.hatClasses`: the theory of classes over the field with two elements.

## Main results

* `RefinedNotions.injective_readGroup`: different elements have different readings.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {Y : BasedThreeManifold} {s : Y.SpinClass} {n : FloerVertex Y .hat s}

/-- The complex of one structure is a summand of that of all generators. -/
theorem inclusion_comp_projection : inclusion n ≫ projection n = 𝟙 (vertexComplex n) := by
  refine (VariableComplex.homMk_comp (C := vertexComplex n) (C' := totalComplex n)
    (C'' := vertexComplex n) _ _).trans ((VariableComplex.homMk_eq_iff _ .id).2 ((congrArg
      (AreEquivariantlyHomotopic _ _ _ _ · LinearMap.id) (partOn_comp_chainsOn
        (injective_member n))).mpr IsEquivariantChainMap.id.homotopic))

private theorem comp_eq_id {C : Type*} [Category C] {A B D D' : C} {ι : A ⟶ D} {p : D ⟶ A}
    {π : D ⟶ B} {r : B ⟶ A} {k : A ⟶ B} (hι : ι ≫ p = 𝟙 A) (hπ : ι ≫ π = k) (hr : π ≫ r = p)
    {m : B ≅ D'} {k' : A ⟶ D'} (hk : k ≫ m.hom = k') : k' ≫ m.inv ≫ r = 𝟙 A := by
  rw [← hk, ← hπ, Category.assoc, m.hom_inv_id_assoc, Category.assoc, hr, hι]

/-- The complex of a structure is a summand of that of its pair of handlebodies. -/
theorem exists_hom_comp_eq_id {g : ℕ}
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ modelSurface g} {P : BodyPair (modelSurface g)}
    (h : IsDiagramPair s n.diagram d P) :
    ∃ r : (pairModel .hat).obj P ⟶ vertexComplex n, (pairReading .hat s).hom h ≫ r = 𝟙 _ := by
  cases g with
  | zero => exact (isEmpty_bodyPair.false P).elim
  | succ g =>
    by_cases hne : (n.diagram.spinGenerators s).Nonempty
    · let S := modelStage g
      obtain ⟨w, hw⟩ := h.exists_isReadVertex S.k_eq_one S.isReadOn_chart hne
      obtain ⟨r, hr⟩ := exists_totalPart_comp S.k_eq_one h hw n.isAdmissible h
      exact ⟨_, comp_eq_id inclusion_comp_projection
        (inclusion_comp_totalPart S.k_eq_one h hw n.isAdmissible h) hr
          (h.hom_eq S.k_eq_one S.isReadOn_chart hw (S.vertex .hat P))⟩
    · exact ⟨(isZero_vertexComplex hne).from_ _, (isZero_vertexComplex hne).eq_of_src _ _⟩

variable {F : BasedSurface} {P : BodyPair F} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

/-- Different elements have different readings. -/
theorem injective_readGroup (h : IsDiagramPair s n.diagram d P) : Injective (readGroup h) := by
  obtain ⟨r, hr⟩ := exists_hom_comp_eq_id (h.map ((pairModel .hat).chart F))
  refine LeftInverse.injective (g := (homologyFunctor (ZMod 2)).map r) fun x => ?_
  have e := congrArg (fun φ => ((homologyFunctor (ZMod 2)).map φ).hom x) hr
  rw [Functor.map_comp, (homologyFunctor (ZMod 2)).map_id] at e
  exact e

/-- A structure without generators has no classes. -/
theorem eq_zero_of_isEmpty {n : FloerVertex Y .hat s}
    (hn : ¬(n.diagram.spinGenerators s).Nonempty) (a : FloerLimit Y .hat s) : a = 0 := by
  have h1 : Subsingleton n.floerGroup := ModuleCat.subsingleton_of_isZero
    ((homologyFunctor (ZMod 2)).map_isZero (isZero_vertexComplex hn))
  exact (bijective_floerLimit_of n).surjective.subsingleton.elim _ _

/-- The class of a vertex is read there. -/
theorem isClassReading_of {n : FloerVertex Y .hat s} {i : C(F, Y.carrier)}
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (h : IsDiagramPair s n.diagram d P)
    (hi : ∀ y, i (d y) = n.diagram.inclusion y) (x : n.floerGroup) :
    IsClassReading n.side i P (FloerLimit.of n x) (readGroup h x) :=
  ⟨n, d, h, x, rfl, hi, rfl, rfl⟩

/-- The classes of Floer homology over the field with two elements, in the hat flavour. -/
def hatClasses : ClassTheory where
  Class s := FloerLimit _ .hat s
  Value P := pairHomology P
  IsReading V i P a z := IsClassReading V i P a z
  exists_vertex := fun ⟨n, d, h, _, hn, hd, _, _⟩ => ⟨n, d, h, hn, hd⟩
  exists_isReading {Y s F n d P} h i hi a := by
    obtain ⟨x, rfl⟩ := (bijective_floerLimit_of n).2 a
    exact ⟨_, isClassReading_of h hi x⟩
  unique := IsClassReading.unique
  eq_zero_iff {Y s F V i P a z} h := by
    refine ⟨fun hz => ?_, h.eq_zero⟩
    obtain ⟨n, d, h, x, hn, hd, rfl, rfl⟩ := h
    rw [injective_readGroup h (hz.trans (map_zero _).symm), map_zero]
  eq_zero := eq_zero_of_isEmpty
  Exchange := IsUpperExchange
  lower_eq h := h.lower_eq
  map h := exchangeMap h
  map_zero h := map_zero _

end RefinedNotions

end
