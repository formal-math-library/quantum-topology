/-
The hat group of a complex without differential and the classes of its generators.
-/
import Canon.HeegaardFloer.ContactClass

/-!
# The classes of generators without differential

## Main results

* `StatementNotions.exists_equiv_finsupp`: without differential the hat homology is free on the
  generators, whose classes form the standard basis.
-/

open FloerAnalysis HeegaardFloer

open scoped Polynomial

namespace StatementNotions

/-- **Without differential** the hat homology is free on the generators, and their classes are the
standard basis. -/
theorem exists_equiv_finsupp {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R}
    (hc : ∀ x y n, c x y n = 0) :
    ∃ e : levelHomology c Flavour.hat.levels ≃+ (G →₀ R),
      ∀ x h, IsGeneratorClass x h ↔ e h = Finsupp.single x 1 := by
  let L := Flavour.hat.levels
  let U := lowerLevel R G L
  have hδ : levelDifferential c L = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelDifferential, hc]
  have hcyc : stableCycles U (levelDifferential c L) = ⊤ :=
    eq_top_iff.2 fun v _ P => by rw [hδ]; rfl
  have hbd : (Submodule.span R[X] (Module.AEval'.of U ''
      (LinearMap.range (levelDifferential c L) : Set _))).submoduleOf
        (stableCycles U (levelDifferential c L)) = ⊥ := by
    have h0 : Submodule.span R[X] (Module.AEval'.of U ''
        (LinearMap.range (levelDifferential c L) : Set _)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨u, hu, rfl⟩
      rw [hδ, LinearMap.range_zero] at hu
      rw [show u = 0 from hu, map_zero]
    rw [h0]
    exact Submodule.ker_subtype _
  let p : levelHomology c L ≃ₗ[R[X]] Module.AEval' U :=
    (Submodule.quotEquivOfEqBot _ hbd).trans
      ((LinearEquiv.ofEq _ _ hcyc).trans Submodule.topEquiv)
  have : Unique L := ⟨⟨⟨0, rfl⟩⟩, fun a => Subtype.ext a.2⟩
  let e : levelHomology c L ≃+ (G →₀ R) := p.toAddEquiv.trans
    ((Module.AEval'.of U).symm.toAddEquiv.trans (Finsupp.domCongr (Equiv.prodUnique G L)))
  have he : ∀ x, e (p.symm (Module.AEval'.of U (Finsupp.single (x, ⟨0, rfl⟩) 1))) =
      Finsupp.single x 1 := fun x => by
    simp [e]
  refine ⟨e, fun x h => ⟨?_, fun h1 => ⟨hcyc ▸ trivial, e.injective (Eq.trans ?_ h1.symm)⟩⟩⟩
  · rintro ⟨hx, rfl⟩
    exact he x
  · exact he x

end StatementNotions
