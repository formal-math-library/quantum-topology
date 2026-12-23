/-
The exterior of a cable as an official splitting along a torus.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.TorusGluing
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableGluing

/-!
# Splitting off a cable space

A link in a 3-manifold is given by solid tori around its components.  If one of them is replaced by
parallel thinner ones, the exterior of the new link is glued from the exterior of the old one and a
cable space.  This gluing is an official splitting of the new exterior along one torus.

## Main results

* `Published3.Links.CableGluing.exists_torusSplitting_gluing`
-/

namespace Published3.Links.CableGluing

open SeibergWitten.TorsionSide TorusEndedManifold TorusGluings

variable {A E N : TorusManifold} {n k m : ℕ} {T : TorusTubes A n} {i : Fin n}
  {P : PlanePattern k} {T' : TorusTubes A m}

/-- **The gluing of a cable space** is an official splitting `s` of the new exterior `N` along one
torus, with the old exterior `E` on the first side and the cable space on the second side.  The
torus is the end of `E` at the replaced solid torus and the outer end of the cable space, with the
same coordinates.  In the manifold `A` the old exterior is compressed along this end, and the cable
space lies in the replaced solid torus. -/
theorem exists_torusSplitting_gluing (S : Splitting T i P T') (ρ : EndProfile) (d : Drilling T E)
    (d' : Drilling T' N) :
    ∃ s : TorusSplitting (TorusEnds.equiv N).2 (Fin 1)
        fun b => (TorusEnds.equiv (factor E (T.cableSpace i ρ P) b)).2,
      toSplitting (S.gluing ρ d d') = s ∧
        s.side (.inl (0, false)) = ⟨false, d.endEquiv (.inl i)⟩ ∧
        s.side (.inl (0, true)) = ⟨true, T.outerEnd i ρ P⟩ ∧
        s.gluing 0 = Diffeomorph.refl _ _ _ ∧
        (∀ y, d'.incl (s.incl ⟨false, y⟩) = d.incl (E.shrinkEnd (d.endEquiv (.inl i)) ρ y)) ∧
        ∀ y, d'.incl (s.incl ⟨true, y⟩) = T.cableIncl i ρ P y :=
  ⟨toSplitting (S.gluing ρ d d'), rfl, rfl, rfl, rfl, S.incl_incl₁ ρ d d', S.incl_incl₂ ρ d'⟩

end Published3.Links.CableGluing
