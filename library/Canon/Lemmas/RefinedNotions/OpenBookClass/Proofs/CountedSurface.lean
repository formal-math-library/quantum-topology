/-
Lemmas only: discs that count over the integers, seen on another surface with the same circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Reorder
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfClassParity
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DiffeoMultiplicity
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.RefinedNotions.OpenBookClass.CountedDomain
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.RibbonCore

/-!
# Discs that count, on another surface

The surface of a diagram with analytic data and another surface with the same place in the manifold
are diffeomorphic.  So if the number of discs between two generators over the integers is not zero,
and the circles are the same in the manifold, there is a class with a positive domain on the other
surface, too.  Its ends are different, as a class from a generator to itself has even index.

## Main results

* `RefinedNotions.OpenBookClass.exists_isDomain_of_surface`
-/

open Set Function HeegaardFloer FloerAnalysis FurtherProofs.ContactClass
open FloerAnalysis.SymFamily FloerTheory.BorderedUniqueness
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The tori of circles that go to one another correspond. -/
theorem mapsTo_torus {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
    [ChartedSpace ℂ S'] (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {d : ℕ} {a : Fin d → Circle → S}
    {a' : Fin d → Circle → S'} {π : Equiv.Perm (Fin d)}
    (h : ∀ k, range (e ∘ a k) = range (a' (π k))) :
    MapsTo (symmetricHomeomorph e) (torus (range ∘ a)) (torus (range ∘ a')) ∧
      MapsTo (symmetricHomeomorph e).symm (torus (range ∘ a')) (torus (range ∘ a)) := by
  have ht : torus (fun k => range (e ∘ a k)) = torus (range ∘ a') := torus_eq_of_perm h
  refine ⟨ht ▸ mapsTo_symmetricMap e fun k => ?_, ht ▸ mapsTo_symmetricMap e.symm fun k => ?_⟩
  · rw [comp_apply, range_comp]
  · rw [comp_apply, range_comp, e.symm_image_image]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- **Discs that count, on another surface.** -/
theorem exists_isDomain_of_surface {g : ℕ} (hg : 0 < g + 1 - 1) {H : Set Y} {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y}
    {α β : Fin (g + 1 - 1) → Circle → S} {w : S}
    (h : IsComplexHeegaardDiagram o g 1 D.lowerBody H (fun i => ι ∘ α i) (fun i => ι ∘ β i)
      (fun _ => ι w) ι)
    (ha : (range fun i => range (D.inclusion ∘ D.lower i)) = range fun i => range (ι ∘ α i))
    (hb : (range fun i => range (D.inclusion ∘ D.upper i)) = range fun i => range (ι ∘ β i))
    (hw : D.inclusion D.basepoint = ι w) {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {or : D.Orientations} {G : Set D.Generator} {x y : G} {k : ℤ}
    (hne : orientedCount or J x y k ≠ 0) :
    ∃ x' ∈ torus (range ∘ α) ∩ torus (range ∘ β), ∃ y' ∈ torus (range ∘ α) ∩ torus (range ∘ β),
      (SymmetricProductSpace.points x').map ι =
        (SymmetricProductSpace.points x.1.1).map D.inclusion ∧
      (SymmetricProductSpace.points y').map ι =
        (SymmetricProductSpace.points y.1.1).map D.inclusion ∧ x' ≠ y' ∧
      ∃ (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x' y') (f : S → ℤ),
        IsDomain (range ∘ α) (range ∘ β) φ f ∧
        (∀ p ∈ offCurves (range ∘ α) (range ∘ β), 0 ≤ f p) ∧ f w = k := by
  have hD : 0 < D.genus + 1 - 1 := by
    obtain ⟨i, -⟩ := ha.ge (mem_range_self ⟨0, hg⟩)
    exact i.pos
  obtain ⟨e, he, heι⟩ := exists_diffeomorph_of_lowerBody hD hg h
  have hι : Injective D.inclusion := D.isDiagram.complexStructure.isEmbedding.injective
  obtain ⟨φ, f, hφ, hf, hpos, hk⟩ := exists_isDomain_of_orientedCount_ne_zero hJ hne
  -- the circles
  have hcirc : ∀ {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}
      {γ' : Fin (g + 1 - 1) → Circle → S},
      ((range fun i => range (D.inclusion ∘ γ i)) = range fun i => range (ι ∘ γ' i)) →
      (range fun i => range (γ i)) = range fun i => range (e ∘ γ' i) := fun {γ γ'} h => by
    have h1 : (fun i => range (D.inclusion ∘ γ i)) = image D.inclusion ∘ fun i => range (γ i) :=
      funext fun i => range_comp _ _
    have h2 : (fun i => range (ι ∘ γ' i)) = image D.inclusion ∘ fun i => range (e ∘ γ' i) :=
      funext fun i => (congrArg range (funext fun u => (heι _).symm)).trans (range_comp _ _)
    rw [h1, h2, range_comp, range_comp] at h
    exact hι.image_injective.image_injective h
  obtain ⟨hDl, hDu, -⟩ := DiagramClasses.isCurveFamily_and_crosses (a := D.lower) (b := D.upper)
    D.isDiagram fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨hl, hu, -⟩ := DiagramClasses.isCurveFamily_and_crosses (a := α) (b := β) h
    fun _ _ => ⟨rfl, rfl⟩
  have hperm : ∀ {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}
      {γ' : Fin (g + 1 - 1) → Circle → S}, CurveFamily.IsCurveFamily γ →
      CurveFamily.IsCurveFamily γ' →
      ((range fun i => range (D.inclusion ∘ γ i)) = range fun i => range (ι ∘ γ' i)) →
      ∃ π : Fin (g + 1 - 1) ≃ Fin (D.genus + 1 - 1), ∀ k, range (e ∘ γ' k) = range (γ (π k)) :=
    fun {γ γ'} hγ hγ' h => Transport.exists_equiv_of_range_eq
      (Transport.injective_range_of_disjoint hγ.disjoint)
      (Transport.injective_range_of_disjoint fun i j hij => by
        have h1 : Disjoint (e '' range (γ' i)) (e '' range (γ' j)) :=
          (disjoint_image_iff e.injective).2 (hγ'.disjoint hij)
        rwa [← range_comp, ← range_comp] at h1)
      (hcirc h)
  obtain ⟨π, hπ⟩ := hperm hDl hl ha
  obtain ⟨ρ, hρ⟩ := hperm hDu hu hb
  obtain rfl : g = D.genus := by simpa using Fintype.card_congr π
  obtain ⟨hA, hA'⟩ := mapsTo_torus e hπ
  obtain ⟨hB, hB'⟩ := mapsTo_torus e hρ
  have hoff : ∀ p ∈ offCurves (range ∘ α) (range ∘ β), e p ∈ offCurves (range ∘ D.lower)
      (range ∘ D.upper) := fun p hp h => by
    have key : ∀ {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}
        {γ' : Fin (D.genus + 1 - 1) → Circle → S} {τ : Equiv.Perm (Fin (D.genus + 1 - 1))},
        (∀ k, range (e ∘ γ' k) = range (γ (τ k))) → e p ∈ curveUnion (range ∘ γ) →
        p ∈ curveUnion (range ∘ γ') := fun {γ γ' τ} h hp => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      rw [comp_apply, ← τ.apply_symm_apply k, ← h] at hk
      obtain ⟨u, hu⟩ := hk
      exact mem_iUnion.2 ⟨_, u, e.injective hu⟩
    exact hp (h.imp (key hπ) (key hρ))
  -- the class
  let E := symmetricHomeomorph (d := D.genus + 1 - 1) e
  have hpts : ∀ z, (SymmetricProductSpace.points (E.symm z)).map ι =
      (SymmetricProductSpace.points z).map D.inclusion := fun z => by
    have h1 : SymmetricProductSpace.map e (E.symm z) = z := E.apply_symm_apply z
    conv_rhs => rw [← h1, SymmetricProductSpace.points_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun p _ => (heι p).symm
  let q := PlaneModel.whitneyClassEquiv E hA hB hA' hB' (E.apply_symm_apply x.1.1)
    (E.apply_symm_apply y.1.1)
  refine ⟨_, ⟨hA' x.1.2.1, hB' x.1.2.2⟩, _, ⟨hA' y.1.2.1, hB' y.1.2.2⟩, hpts _, hpts _,
    fun hxy => ?_, q.symm φ, f ∘ e, fun p hp m => ?_, fun p hp => hpos _ (hoff p hp),
    (congrArg f (hι ((heι w).trans hw.symm))).trans hk⟩
  · obtain rfl : x = y := Subtype.ext (Subtype.ext (E.symm.injective hxy))
    have := FloerTheory.TorsionNonvanishing.even_maslov_self (D := AnalyticBridge.pointed D hD) x.1 hφ
    simp at this
  · have h1 := isClassMultiplicity_whitneyClassEquiv_iff e he hA hB hA' hB'
      (E.apply_symm_apply x.1.1) (E.apply_symm_apply y.1.1) p (q.symm φ) m
    rw [q.apply_symm_apply] at h1
    exact h1.symm.trans (hf (e p) (hoff p hp) m)

end RefinedNotions.OpenBookClass

end
