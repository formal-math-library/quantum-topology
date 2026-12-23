/-
Generic paths and systems of orientations of a balanced diagram and of a closed diagram it lies in.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.SharedLemmasB.FilledSurface.Orientations

/-!
# A balanced diagram inside the diagram of a closed manifold

The surface of a balanced diagram lies in the Heegaard surface of a closed three-manifold, away from
the basepoint and with the same circles, as when a ball is removed from the manifold (Juhász,
*Holomorphic discs and sutured manifolds*, Proposition 9.1).  For data that correspond, a property
holds for a generic path of the one diagram exactly when it holds for a generic path of the other,
and the coherent systems of orientations of the closed diagram restrict to the balanced one.

## Main definitions and results

* `SharedLemmasB.IsFilledBy T H e G`: the relation of the two diagrams and their data.
* `SharedLemmasB.IsFilledBy.holdsForGenericPath_iff`, `_closed_iff`: generic paths.
* `SharedLemmasB.IsFilledBy.exists_restriction`: systems of orientations.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace SharedLemmasB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {D : Sutured.BalancedDiagram γ} [Nonempty D.Surface]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o' : Manifold.Orientation (𝓡 3) Y}

/-- The balanced diagram `D` with the data `T` *is filled by* the diagram `H` of a closed manifold
with its data, for the map `e` of the surfaces and the map `G` of the tuples of points: the data on
the surfaces fill each other, the tori of `D` are carried to those of `H`, and the basepoint of `H`
is outside the surface of `D`. -/
structure IsFilledBy (T : Sutured.SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
    (H : AnalyticDiagram o') (e : OpenPartialHomeomorph D.Surface H.Surface)
    (G : D.SymProduct → H.SymProduct) : Prop
    extends IsFilling e G T.nearDiagonal H.nearDiagonal T.metric H.metric where
  /-- The tori of the lower circles correspond. -/
  image_lower : G '' torus (range ∘ D.lower) = torus (range ∘ H.lower)
  /-- The tori of the upper circles correspond. -/
  image_upper : G '' torus (range ∘ D.upper) = torus (range ∘ H.upper)
  /-- The basepoint is outside. -/
  basepoint_notMem : H.basepoint ∉ e.target

variable {T : Sutured.SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {H : AnalyticDiagram o'}
  {e : OpenPartialHomeomorph D.Surface H.Surface} {G : D.SymProduct → H.SymProduct}

namespace IsFilledBy

variable (h : IsFilledBy T H e G)

include h

/-- **A property of a generic path of the closed diagram** is, on the balanced diagram, that of the
paths carried from a generic path. -/
theorem holdsForGenericPath_closed_iff {Q : H.StructurePath → Prop} :
    H.HoldsForGenericPath Q ↔ T.HoldsForGenericPath fun J => ∀ J' : H.StructurePath,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk H.nearDiagonal H.metric J' →
        CarriesPath G J.1 J' → Q J' := by
  obtain ⟨F, hF⟩ := id T.exists_isNearlySymmetric
  obtain ⟨F', hF'⟩ := id H.exists_isNearlySymmetric
  refine (exists_model_iff H.exists_isNearlySymmetric).trans ((h.isGenericNear_iff hF'.1.2.2.1
    (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hF.1.2.2.2.1 T.metric)).trans ?_)
  refine Iff.trans ?_ (exists_model_iff T.exists_isNearlySymmetric).symm
  have key : ∀ J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct, ∀ p : T.Path,
      EqOn p.1 J (Icc 0 1) → ∀ J', CarriesPath G p.1 J' ↔ CarriesPath G J J' := fun J p hp J' =>
    forall₂_congr fun s hs => by rw [hp hs]
  constructor <;> refine fun hQ => hQ.mono fun J hJ hQ => ?_
  · obtain ⟨p, hp, -⟩ := T.existsUnique_path_eqOn (J := J)
      (Sutured.SurfaceFloerData.nearlySymmetricPaths_structures.ge hJ)
    exact ⟨p, hp, fun J' hJ' hc => hQ J' hJ' ((key J p hp J').1 hc)⟩
  · obtain ⟨p, hp, hQ⟩ := hQ
    exact fun J' hJ' hc => hQ J' hJ' ((key J p hp J').2 hc)

/-- **A property of a generic path of the balanced diagram** is, on the closed diagram, that of the
path that is carried to a generic path. -/
theorem holdsForGenericPath_iff {P : T.Path → Prop} :
    T.HoldsForGenericPath P ↔
      H.HoldsForGenericPath fun J' => ∃ J : T.Path, CarriesPath G J.1 J' ∧ P J := by
  obtain ⟨F', hF'⟩ := id H.exists_isNearlySymmetric
  rw [h.holdsForGenericPath_closed_iff]
  refine ⟨fun hP => hP.mono fun J hJ _ _ hc => ⟨J, hc, hJ⟩, fun hP => hP.mono fun J hJ => ?_⟩
  obtain ⟨J', hJ', hc, hu⟩ := h.exists_carriesPath hF'.1.2.2.1 J.2.1.1
  obtain ⟨J₁, hc₁, hP₁⟩ := hJ J' hJ' hc
  have he : J₁ = J := Subtype.ext <| funext fun s => by
    rw [J₁.2.2 s, J.2.2 s]
    exact hu _ hc₁ (projIcc 0 1 zero_le_one s).2
  exact he ▸ hP₁

/-- **Systems of orientations of the closed diagram restrict to the balanced diagram.**  Discs have
the signs of their images, and equivalent systems restrict to equivalent ones. -/
theorem exists_restriction : ∃ res : H.Orientations → T.Orientations,
    (∀ (or : H.Orientations) (J : T.Path) (J' : H.StructurePath),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk H.nearDiagonal H.metric J' →
      CarriesPath G J.1 J' → ∀ (x y : D.Generator) (x' y' : H.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (φ' : WhitneyClass (torus (range ∘ H.lower)) (torus (range ∘ H.upper)) x'.1 y'.1),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) J.1 _ _ _ _ φ,
        ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin (H.genus + 1 - 1) → ℂ) J' _ _ _ _ φ',
          (∀ z, u' z = G (u z)) → (res or).diskSign J.1 φ {v | IsTranslate u v} =
            CoherentOrientation.diskSign or J' φ' {v | IsTranslate u' v}) ∧
    ∀ or or' : H.Orientations, H.AreEquivalent or or' univ →
      T.AreEquivalentOrientations (res or) (res or') := by
  obtain ⟨F', hF'⟩ := id H.exists_isNearlySymmetric
  obtain ⟨res, hsign, heq⟩ := h.toIsFilling.exists_restriction hF'.1.2.2.1 h.image_lower
    h.image_upper (𝒥 := T.paths) (fun J hJ => hJ.1.1) h.basepoint_notMem
  exact ⟨res, fun or J J' hJ' hc => hsign or J.1 J.2 J' hJ' hc, fun or or' hoo => heq or or'
    fun x φ J r c hφ hJ hr hc => hoo x trivial φ J r c (Or.inl hφ) hJ hr hc⟩

end IsFilledBy

end SharedLemmasB
