/-
Classes of discs of a multi-diagram with another complex structure on the surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.ImageCharacters
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.MarkedFamilies
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedLinks

/-!
# Classes of discs on marked surfaces

A multi-diagram can be read with every complex structure on its surface.  The identity of the
surface carries the classes of discs, and so does every diffeomorphism of the symmetric products
that is isotopic to it relative to the tori.

## Main definitions

* `RefinedNotions.SignedNaturality.markedCls`: the class of discs with another complex structure.

## Main results

* `RefinedNotions.SignedNaturality.isOver_markedCls`: isotopic maps carry representatives.
* `RefinedNotions.SignedNaturality.disc_classTwist_markedCls`: characters of these classes.
-/

open scoped Manifold ContDiff unitInterval
open Set HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FarFloer.Sutured (classImage isOver_pushRep pushRep)
open FloerAnalysis.Degeneration (Cls)
open FurtherProofs.ContactClass (IsIsotopicRel)

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Isotopies deform discs**, if they fix the points of the tori. -/
theorem homotopicWith_of_isIsotopicRel {X : Type*} [TopologicalSpace X] {T Tα Tβ : Set X}
    {g : C(X, X)} (h : IsIsotopicRel T g) (hα : Tα ⊆ T) (hβ : Tβ ⊆ T) {x y : X} (hx : x ∈ T)
    (hy : y ∈ T) {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) :
    u.HomotopicWith (g.comp u) (IsWhitneyDisk Tα Tβ x y) := by
  obtain ⟨G, hG, hT, h0, h1⟩ := h
  refine ⟨⟨⟨⟨fun p : I × _ => G p.1 (u p.2), hG.comp_continuous (f := fun p : I × _ =>
    ((p.1 : ℝ), u p.2)) (by fun_prop) fun p => ⟨p.1.2, mem_univ _⟩⟩, fun z => h0 _, fun z => h1 _⟩,
    fun τ => ?_⟩⟩
  have hf := (hT τ τ.2).2
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · exact (congrArg (G τ) (hu.1 z hz)).trans (hf x hx)
  · exact (congrArg (G τ) (hu.2.1 z hz)).trans (hf y hy)
  · have h := hu.2.2.1 z hz hz'
    exact mem_of_eq_of_mem (hf _ (hα h)) h
  · have h := hu.2.2.2 z hz hz'
    exact mem_of_eq_of_mem (hf _ (hβ h)) h

variable {N : ℕ} {M : MultiDiagram N} (X : MarkedSurface M.Surface) {i j : Fin N}
  {x y : M.Generator i j}

/-- The tori of the families are carried to those on the marked surface. -/
theorem image_torus_marked (i : Fin N) :
    symmetricHomeomorph X.map '' torus (range ∘ M.curve i) =
      torus (range ∘ (markedMulti M X).curve i) :=
  (torus_image_symmetricHomeomorph (h := X.map) (M.curve i)).symm

/-- The class of discs with the complex structure of a marked surface. -/
def markedCls : Cls (M.curve i) (M.curve j) x y ≃
    Cls ((markedMulti M X).curve i) ((markedMulti M X).curve j) (markedPoint M X i j x)
      (markedPoint M X i j y) :=
  PlaneModel.whitneyClassEquiv (symmetricHomeomorph X.map)
    (mapsTo_iff_image_subset.2 (image_torus_marked X i).le)
    (mapsTo_iff_image_subset.2 (image_torus_marked X j).le) (by
      rw [← image_torus_marked]
      rintro _ ⟨z, hz, rfl⟩
      rwa [Homeomorph.symm_apply_apply]) (by
      rw [← image_torus_marked]
      rintro _ ⟨z, hz, rfl⟩
      rwa [Homeomorph.symm_apply_apply]) rfl rfl

/-- **The characters** of a class of discs with the complex structure of a marked surface. -/
theorem disc_classTwist_markedCls (V : C(M.Surface, Circle))
    {A : Set (Fin M.d → Circle → M.Surface)} {A' : Set (Fin M.d → Circle → X.Carrier)}
    (hi : M.curve i ∈ A ↔ (markedMulti M X).curve i ∈ A')
    (hj : M.curve j ∈ A ↔ (markedMulti M X).curve j ∈ A') (φ : Cls (M.curve i) (M.curve j) x y) :
    (classTwist (V.comp (X.map.toHomeomorph.symm : C(X.Carrier, M.Surface))) A').disc
        (x := markedPoint M X i j x) (x' := markedPoint M X i j y) (markedCls X φ) =
      (classTwist V A).disc φ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  exact disc_classTwist_comp (F := symmetricMap X.map) (productMap_symmetricMap X.map V) hi hj hu _

variable {X} {T : Set (SymmetricProductSpace M.Surface M.d)}
  {Φ : SymmetricProductSpace M.Surface M.d ≃ₘ^∞⟮𝓘(ℝ, Fin M.d → ℂ), 𝓘(ℝ, Fin M.d → ℂ)⟯
    SymmetricProductSpace X.Carrier M.d}
  (h : IsIsotopicRel T ((symmetricHomeomorph X.map).symm ∘ Φ))

include h

/-- Maps that are isotopic to the identity of the surface agree with it on the given set. -/
theorem apply_eq_of_isIsotopicRel {z : SymmetricProductSpace M.Surface M.d} (hz : z ∈ T) :
    Φ z = symmetricHomeomorph X.map z :=
  ((Homeomorph.symm_apply_eq _).1 (h.apply_eq hz))

/-- They carry the tori to the tori. -/
theorem image_torus_of_isIsotopicRel (hi : torus (range ∘ M.curve i) ⊆ T) :
    Φ '' torus (range ∘ M.curve i) = torus (range ∘ (markedMulti M X).curve i) :=
  (image_congr fun _ hz => apply_eq_of_isIsotopicRel h (hi hz)).trans (image_torus_marked X i)

/-- **They carry the representatives** of a class of discs. -/
theorem isOver_markedCls (hi : torus (range ∘ M.curve i) ⊆ T) (hj : torus (range ∘ M.curve j) ⊆ T)
    {φ : Cls (M.curve i) (M.curve j) x y} {r : StripRep M.d (SymmetricProductSpace M.Surface M.d)}
    (hr : r.IsOver φ) : (pushRep Φ r).IsOver (markedCls X φ) := by
  have hx : Φ x.1 = (markedPoint M X i j x).1 := apply_eq_of_isIsotopicRel h (hi x.2.1)
  have hy : Φ y.1 = (markedPoint M X i j y).1 := apply_eq_of_isIsotopicRel h (hi y.2.1)
  have hr' := isOver_pushRep (image_torus_of_isIsotopicRel h hi) (image_torus_of_isIsotopicRel h hj)
    hx hy hr
  suffices e : classImage (image_torus_of_isIsotopicRel h hi) (image_torus_of_isIsotopicRel h hj)
      hx hy φ = markedCls X φ from e ▸ hr'
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  let H := symmetricHomeomorph (d := M.d) X.map
  have e := MaslovTransport.homotopicWith_comp (symmetricMap X.map)
    (mapsTo_iff_image_subset.2 (image_torus_marked X i).le)
    (mapsTo_iff_image_subset.2 (image_torus_marked X j).le) rfl rfl
    (homotopicWith_of_isIsotopicRel (g := ⟨H.symm ∘ Φ, H.symm.continuous.comp Φ.continuous⟩) h hi hj
      (hi x.2.1) (hi y.2.1) hu)
  refine (Quot.sound ((congrArg (ContinuousMap.HomotopicWith _ · _) ?_).mp e)).symm
  exact ContinuousMap.ext fun z => H.apply_symm_apply _

end RefinedNotions.SignedNaturality
