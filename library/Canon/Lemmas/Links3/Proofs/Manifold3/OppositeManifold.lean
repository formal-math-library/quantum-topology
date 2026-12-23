import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.PrimeReverse

/-!
# The opposite of a closed oriented three-manifold

A closed oriented smooth three-manifold `X` has an underlying oriented topological manifold.  The
opposite of this manifold, `UniversalPairing.opposite`, underlies the official manifold `X.reverse`
with the opposite smooth orientation.

## Main results

* `Published3.Links.opposite_toTopological`
-/

open TopManifold BordismB KneserMilnor AlgebraicTopology

namespace Published3.Links

/-- An orientation of a topological manifold is determined by its local classes in the manifold. -/
theorem orientation_eq_of_localClass_eq {n : ℕ} [NeZero n] {M : Type}
    [TopologicalSpace M] (hM : IsTopologicalManifold n M) {o o' : TopManifold.Orientation n M}
    (h : localClass o = localClass o') : o = o' := by
  have := hM.t2Space
  have hext : ∀ {p : ↥(manifoldInterior n M)}
      {a b : LocalOrientation ℤ n ↥(manifoldInterior n M) p}, a.val = b.val → a = b := by
    rintro p ⟨a, ha⟩ ⟨b, hb⟩ rfl
    rfl
  have key : o.toFun = o'.toFun := funext fun p => hext <|
    (homologyAlong.bijective_map ℤ _ (isOpen_manifoldInterior hM).isOpenEmbedding_subtypeVal p
      n).injective ((localClass_eq o p).trans ((congrFun h p).trans (localClass_eq o' p).symm))
  cases o
  cases o'
  congr

/-- **The opposite manifold.** The oriented topological manifold of a closed oriented smooth
three-manifold with the opposite orientation is the opposite of that of the manifold. -/
theorem opposite_toTopological (X : ClosedOrientedManifold 3) :
    UniversalPairing.opposite (UniversalPairing.toTopological X) =
      UniversalPairing.toTopological X.reverse := by
  have hM := UniversalPairing.isTopologicalManifold_closed X
  have h := (UniversalPairing.isTopologicalOrientation_toTopological X).localClass_neg
    (UniversalPairing.isTopologicalOrientation_toTopological X.reverse) hM
  have e := orientation_eq_of_localClass_eq hM (UniversalPairing.localClass_opposite.trans h.symm)
  exact congrArg (fun o => (⟨X.carrier, hM, o⟩ : OrientedManifold.{0} 3)) e

end Published3.Links
