import Canon.Lemmas.MainEquivalence.Hecke.ChangedDeformations
import Canon.Lemmas.MainEquivalence.Uniformisation.TwoVariations

/-!
# Values of covectors on deformations of bundles changed by a loop at a moving point

A first-order deformation of a bundle with a section at a moving point and one of a loop deform the
bundle changed by the loop.  In the frame of the changed bundle the covectors there are forms on the
loop algebra, and their values on this deformation are values of these forms.

## Main result

* `SatakeTheory.MainEquivalence.exists_hom_toFun_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsSpectral LaurentSeries Opposite
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.OpenWindow (IsDiscIn)
open scoped LaurentSeries PowerSeries TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  {ht : IsUniformizerAt y t} {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {P E : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {σ : PointSection P x} {n : P ⟶ E} {r : DiscFrame ht E}

section Values

variable {g₀ : LoopGroup k H E.algebra}
  (F : Glueing (r.offPoint.move (loopSection k H E.algebra g₀)))

/-- The values of covectors on the bundle changed by a loop, when both vary. -/
theorem toFun_hom_ofVariation (Φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun)
    (v w z : tangentSpace k H E.algebra⸨X⸩)
    (h : (pointCover ht).meet.map (r.offPoint.ofVariation v).map.op ≫
      loopSection k H (dualNumbers E.algebra)
        (pointsMap k H (mapCoeffAlgHom (toDualNumbers E.algebra).hom) g₀ * tangentLoop (w - z)) =
          loopSection k H E.algebra g₀)
    (G' : Glueing ((r.offPoint.variation v).move (loopSection k H (dualNumbers E.algebra)
        (pointsMap k H (mapCoeffAlgHom (toDualNumbers E.algebra).hom) g₀ * tangentLoop (w - z))))) :
    Φ.toFun (G'.hom F (OffPoint.moveHom (r.offPoint.ofVariation v) h)) (dualVector E.algebra) =
      loopForm (discFrame F) Φ (tangentAdjoint g₀⁻¹ v + w - z) := by
  have h₁ : Φ.toFun (G'.hom F (OffPoint.moveHom (r.offPoint.ofVariation v) h))
      (dualVector E.algebra) = loopForm (discFrame F) Φ (tangentAdjoint g₀⁻¹ v + (w - z)) :=
    Glueing.toFun_hom_tangentLoop (N := r.offPoint) (F := F) (g := g₀) Φ v (w - z) rfl h G'
  have h₂ : tangentAdjoint g₀⁻¹ v + w - z = tangentAdjoint g₀⁻¹ v + (w - z) :=
    add_sub_assoc (tangentAdjoint g₀⁻¹ v) w z
  exact h₁.trans (congrArg (loopForm (discFrame F) Φ) h₂.symm)

end Values

section Change

variable [Algebra.FinitePresentation k H] {Q : BunPoint X (hopfGroup k H)}
  {ψ : P.algebra ⟶ Q.algebra} {g : LoopGroup k H Q.algebra} (hg : IsChangedBy hV hs hx σ ψ g)
  (hr : r.hom ≫ n.torsor.hom = discOverMap n.map ≫ σ.series hV hs hx)
  {hy : ratPointImage y ∈ V} (hst : X.left.presheaf.germ V _ hy s = t)
  (hn : testHom n.map ≫ x = toUnit _ ≫ y) {e : Q.algebra ⟶ E.algebra} (he : ψ ≫ e = n.map)
  {g₀ : LoopGroup k H E.algebra} (hg₀ : pointsMap k H (mapCoeffAlgHom e.hom) g = g₀)
  (F : Glueing (r.offPoint.move (loopSection k H E.algebra g₀)))

include hg hr hst hn he hg₀

/-- **The values of covectors on the deformations of a bundle changed by a loop**, in terms of the
deformation of the bundle and that of the loop.  The last term comes from the motion of the
point. -/
theorem exists_hom_toFun_eq : ∃ u : Q ⟶ F.toBun, u.map = e ∧
    ∀ (D : tangentVectors u.map.hom) (D' : tangentVectors n.map.hom)
      (v w : tangentSpace k H E.algebra⸨X⸩), (∀ a, D.1 (ψ.hom a) = D'.1 a) →
      IsDeformedBy hV hs hx σ n r D' v →
      pointsMap k H (mapCoeffAlgHom (expansionAlong u.map.hom D)) g =
        pointsMap k H (mapCoeffAlgHom (toDualNumbers E.algebra).hom) g₀ * tangentLoop w →
      ∀ Φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun, Φ.toFun u D =
        loopForm (discFrame F) Φ (tangentAdjoint g₀⁻¹ v + w -
          (HahnSeries.C (D'.1 (curveValue x hx s)) : E.algebra⸨X⸩) •
            tangentAdjoint g₀⁻¹ (velocity (derivationT k E.algebra) g₀)) := by
  obtain ⟨u, hu, hu'⟩ := exists_hom_variation hg hr hst hn he hg₀ F
  refine ⟨u, hu, fun D D' v w hD hv hw Φ => ?_⟩
  obtain ⟨G, m, hm, hmn, hmσ⟩ := hv
  let δ : Q.algebra ⟶ dualNumbers E.algebra := CommAlgCat.ofHom (expansionAlong u.map.hom D)
  have hδ : δ ≫ ofDualNumbers E.algebra = e :=
    (CommAlgCat.hom_ext (AlgHom.ext (fst_expansionAlong u.map.hom D))).trans hu
  have hmδ : m.map = ψ ≫ δ := hm.trans (CommAlgCat.hom_ext (AlgHom.ext fun a => TrivSqZeroExt.ext
    ((fst_expansionAlong n.map.hom D' a).trans ((congrArg (fun f : P.algebra ⟶ E.algebra => f.hom a)
      (he.symm.trans (congrArg (ψ ≫ ·) hδ.symm))).trans rfl))
    ((snd_expansionAlong n.map.hom D' a).trans
      ((hD a).symm.trans (snd_expansionAlong u.map.hom D _).symm))))
  have hc : D'.1 (curveValue x hx s) = (m.map.hom (curveValue x hx s) : DualNumber E.algebra).snd :=
    (snd_expansionAlong n.map.hom D' _).symm.trans (congrArg (fun f : P.algebra ⟶
      dualNumbers E.algebra => (f.hom (curveValue x hx s) : DualNumber E.algebra).snd) hm.symm)
  rw [hc] at hmσ ⊢
  obtain ⟨G'⟩ := Glueing.nonempty ((r.offPoint.variation v).move
    (loopSection k H (dualNumbers E.algebra) _))
  obtain ⟨m', hm', h⟩ := hu' δ hδ v G m hmδ hmn hmσ _ ((pointsMap_dualShift _ g₀ w).trans hw.symm)
    (Glueing.map_loopSection_mul_tangentLoop (N := r.offPoint) g₀ _) G'
  have h₁ := Φ.toFun_eq (m := m') (D := D) (D' := dualVector E.algebra) h fun a =>
    (snd_expansionAlong u.map.hom D a).symm.trans (congrArg (fun f : Q.algebra ⟶
      dualNumbers E.algebra => (f.hom a : DualNumber E.algebra).snd) hm'.symm)
  exact h₁.trans (toFun_hom_ofVariation F Φ v w _ _ G')

end Change

end SatakeTheory.MainEquivalence
