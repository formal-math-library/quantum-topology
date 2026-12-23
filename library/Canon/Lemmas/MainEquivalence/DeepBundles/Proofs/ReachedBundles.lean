import Canon.ClassicalLanglands.BunDeformation.Proofs
import Canon.Lemmas.LanglandsStatement.Whittaker.BunCharts
import Canon.Lemmas.MainEquivalence.Lines.Proofs.BundleCoproducts
import Canon.Lemmas.MainEquivalence.Truncation.OpenUnions
import Canon.Lemmas.MainEquivalence.Truncation.StepCharts

/-!
# Bundles are reached by charts through bundles over the ground field

Let each bundle over the ground field in finitely many open parts of the stack of bundles be a
member of a given smooth chart. Then each bundle in these parts is reached by these charts, locally
for smooth maps.

## Main result

* `MainEquivalence.exists_smooth_of_forall_bundle`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {I : Type*} [Finite I]
  {V : I → ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))}
  {Q : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- **Bundles are reached by charts through bundles over the ground field.** -/
theorem exists_smooth_of_forall_bundle (hH : HopfAlgebra.IsReductive k H)
    (hV : ∀ i, (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).IsOpenPart (V i))
    (hQ : ∀ v, Function.Bijective (algebraMap k v.algebra) → (∀ i, V i v) → ∃ w, Q w ∧
      Algebra.Smooth k w.algebra ∧
      (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w ∧
      Nonempty (w ⟶ v))
    {x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} 
    (hx : ∀ i, V i x) (p : PrimeSpectrum x.algebra) :
    ∃ (w b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (m : x ⟶ b), Q w ∧
      Nonempty (w ⟶ b) ∧ m.map.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap m.map.hom.toRingHom) := by
  let _ : HasDerivedCategory.{u + 1} X.left.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} (ModuleCat.{u} (CommRingCat.of k)) :=
    HasDerivedCategory.standard _
  obtain ⟨-, -, hΔ, hd, -⟩ := bunG_isSmooth_algebraicStack_proved X H hH
  obtain ⟨_, a, ha, hl, hr⟩ := exists_smooth_bunCharts hΔ hd
  obtain ⟨w, b, m, n, hm, hp, hw⟩ := exists_smooth_of_rational
    (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k))))
    (isOpenPart_iInf hV) (fun x p => by
      obtain ⟨b, m, hm, hp, i, ⟨n⟩⟩ := hr x p
      exact ⟨a i, b, m, n, hm, hp, ha i, hl i⟩) (Q := Q) (fun t v f _ _ hv hVv => by
      obtain ⟨w, hw, hs, hl, ⟨g⟩⟩ := hQ v hv hVv
      have : Algebra.Smooth k ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj w) := hs
      obtain ⟨d, m, n, hm, hu⟩ := exists_smooth_coproduct_bunStack hH hl t
      obtain ⟨s, ⟨h, -⟩, -⟩ := hu f g
      exact ⟨w, d, m, n, s, hm, h, hw⟩) hx p
  exact ⟨w, b, m, hw, ⟨n⟩, hm, hp⟩

end MainEquivalence

end
