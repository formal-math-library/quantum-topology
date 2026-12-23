import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.KilledFibres
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.KilledPoints
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.LocalSystemMembers

/-!
# Idempotents of the vacuum object and the members of a family over the ground field

Let the values of a family of local systems be finite.  If an idempotent of the vacuum object kills
the values at the members over the ground field, then it kills them at all members over fields.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.isKilledAt_of_closedPoints`: the statement.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack Limits CategoryTheory.Triangulated

noncomputable section

namespace SatakeTheory.MainEquivalence.LanglandsDatum

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hGd : HopfAlgebra.IsReductive k Hd)
  {D : LanglandsDatum X P Pd}
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} {p : D.vacuum ⟶ D.vacuum} (hp : p ≫ p = p)
  {A C : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
  [Algebra.FiniteType k C.toBunPoint.algebra]

include hGd hp

/-- **Members over the ground field suffice** for an idempotent of the vacuum object to kill the
values at all members of a family with finite values. -/
theorem isKilledAt_of_closedPoints
    (hfin : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), Nonempty (C ⟶ A) →
      Algebra.Smooth k A.toBunPoint.algebra →
        ∀ (Q : StableHomotopy (isStableCategory_qcoh _) ⥤ D.Sheaves)
          (_ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f A)) ⊣ Q) (i : ℤ),
          IsFiniteFrom (Q ⋙ D.e) (D.vacuum⟦i⟧) (hoObj (structureSheaf _)))
    (h : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), Nonempty (C ⟶ A) →
      Function.Bijective (algebraMap k A.toBunPoint.algebra) → D.IsKilledAt f p A)
    (hA : IsField A.toBunPoint.algebra) (m : C ⟶ A) : D.IsKilledAt f p A := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  have : Algebra.Smooth k Hd := hGd.1
  have hη := D.isClassifyingStack
  have hY := isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  let := D.adj.leftAdjointCommShift ℤ
  have := D.adj.commShift_of_rightAdjoint ℤ
  have := D.adj.isTriangulated_leftAdjoint
  have := D.isLocalizing_killed hGd hp
  obtain ⟨C', hC', ⟨c⟩, h'⟩ := exists_smooth_pointImages_le hGd hη (f := f) hA m
  have : IsNoetherianRing ((localSystemAlgebras X Hd).obj ⟨C', trivial⟩) :=
    Algebra.FiniteType.isNoetherianRing k C'.toBunPoint.algebra
  obtain ⟨G, adj, _, _, _⟩ := exists_rightAdjoint_pointValue hY (hs.algebra_app ⟨C', trivial⟩)
  refine h'.trans (hs.pointImages_le_killedBy D.e adj hp (fun i => hs.isFiniteFrom_value rfl
    (fun Q adjQ => hfin C' ⟨c⟩ hC' Q adjQ i) adj) fun M hM => ?_)
  let M' : Ideal C'.toBunPoint.algebra := M
  have : M'.IsMaximal := hM
  obtain ⟨B, b, hb, hbM, hB⟩ := exists_hom_of_isMaximal M'
  exact ⟨⟨B, trivial⟩, ObjectProperty.homMk b, hb, hbM, h B ⟨c ≫ b⟩ hB⟩

end SatakeTheory.MainEquivalence.LanglandsDatum

end
