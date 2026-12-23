import Canon.Lemmas.MainEquivalence.Uniformisation.PointCover

/-!
# The part of a curve off a point near a rational point

A point of a curve with values in an algebra `S` is near a rational point `y` if it is `y` at every
prime of `S`.  Then the product of the curve with `Spec S` has the same part off the graph of the
point as off `y`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral Opposite

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage y)} (ht : IsUniformizerAt y t)

/-- The part of a curve off `y` misses the graph of a point near `y`. -/
theorem exists_off_graphsComplement {S K : CommAlgCat.{u} k} {x : testScheme S ⟶ X} (f : S ⟶ K)
    (hf : Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom))
    (h₀ : testHom f ≫ x = toUnit _ ≫ y) (I : Type*) [Fintype I] :
    ∃ u : (pointCover ht).off.obj (op S) ⟶ graphsComplement fun _ : I => x,
      u ≫ graphsComplementι _ = (pointCover ht).offMap.app (op S) := by
  have h : punctureAt y (testScheme S) ≤ graphsComplementOpens fun _ : I => x := fun z hz => by
    refine (mem_graphsComplementOpens (fun _ : I => x) z).2 ?_
    rintro - ⟨s, rfl⟩
    obtain ⟨p, rfl⟩ := hf s
    exact hz ((congrArg (fun g : _ ⟶ X.left => g _) (Limits.pullback.lift_fst x.left (𝟙 _) _)).trans
      ((congrArg (fun g => g.left p) h₀).trans
        (congrArg y.left (Subsingleton.elim (α := PrimeSpectrum k) _ _))))
  exact ⟨Over.homMk (Scheme.homOfLE _ h) ((Scheme.homOfLE_ι_assoc _ h _)),
    Over.OverMorphism.ext (Scheme.homOfLE_ι _ h)⟩

end SatakeTheory.MainEquivalence

end
