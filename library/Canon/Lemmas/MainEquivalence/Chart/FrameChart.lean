import Canon.Lemmas.MainEquivalence.Chart.CocycleDerivations
import Canon.Lemmas.MainEquivalence.Chart.ExistsAdapted
import Canon.Lemmas.MainEquivalence.Chart.SimpleRootForm

/-!
# Adapted charts at the bundles glued by points of the torus

A frame of a bundle of the torus on a curve glues a bundle of the group. For each linear form at the
simple roots there is a chart at this bundle with adapted coordinates. The derivations of positive
weight that change the gluing are those of the cocycles of the positive roots.

## Main results

* `LanglandsStatement.TorusFrame.RootCocycles.exists_isAdapted`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Module
open HopfAlgebra TensorProduct ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry
open HopfAlgebra.AffineTorsor (translateLeft unit)
open LanglandsSpectral (FamilyAlong)
open SatakeTheory.CoarseFunctor

namespace LanglandsStatement.TorusFrame.RootCocycles

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {ι Y : Type u} [Fintype ι] [DecidableEq ι]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} (c : w.RootCocycles D)

/-- **Adapted charts at the bundle of a point of the torus**, for a linear form `f` at the simple
roots. -/
theorem exists_isAdapted (hG : IsReductive k H) (hD : D.torus = P.torus) {b : D.P.Base}
    (hb : P.HasBasedRootDatum D.P b) (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
    {T₀ : TwoChartTorsor H w.curve k} {F₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) w.curve k}
    (r : FamilyAlong P.torus T₀ F₀) {e₀ : Module.End k T₀.P₀} {e₁ : Module.End k T₀.P₁}
    {e : Module.End k T₀.P} {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
    {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁} (he : IsFamilyGrading T₀ e₀ e₁ e)
    (her : ∀ a χ, F₀.P.coaction.coact (r.hom.toAlgHom a) = r.hom.toAlgHom a ⊗ₜ .single χ 1 →
      r.hom.toAlgHom (e a) = ((-D.level b) χ : k) • r.hom.toAlgHom a)
    (hT : translateLeft (overlapPoint D w.point k) (T₀.ι₁.mapTrivialisation τ₁) =
      T₀.ι₀.mapTrivialisation τ₀)
    (he' : e = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
      ((Int.castAddHom (k ⊗[k] w.curve.A)).comp (-D.level b), 0)).1)
    {η : Fin c.number → nilpotentDerivations T₀.P}
    (hη : ∀ j, (η j).1 = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
      (0, Pi.single (c.index j) (-1 ⊗ₜ c.value j))).1)
    {l : ι → Dual k w.curve.A} (hl : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j))
    (hl₁ : ∀ j, l j ≠ 0 ↔ b.height j = 1) {f : Dual k (Module.End k T₀.P)}
    (hf : ∀ c a, f (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (c, a)).1 =
      ∑ j, l j (Algebra.TensorProduct.lid k w.curve.A (a j))) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (d n : ℕ) (V : RootedChart L T₀ R d (c.number + n)) (s : ℕ) (t : Fin s → Atiyah T₀)
      (J : Fin s ↪ Fin (d + (c.number + n))), V.IsAdapted e f t J ∧
        (∀ i : Fin c.number, (V.pointDerivation (i.castAdd n)).1 = (η i).1 ∧
          V.weight (i.castAdd n) = b.height (c.index i)) ∧
            ∀ i, V.weight (Fin.natAdd c.number i) < 0 := by
  have hν (j : ι) : (-D.level b) (D.P.root j) = -(2 * b.height j) :=
    congrArg Neg.neg (D.level_root b j)
  have hc (i) : 0 < b.height (c.index i) := by
    obtain ⟨j, hj, h⟩ := hpos ▸ c.root_mem i
    exact D.P.root.injective h ▸ hj
  refine SatakeTheory.CoarseFunctor.exists_isAdapted hG P L r (fun α hα ↦ ?_) he her
    (sup_extensions_le_ker hf hT hl) (fun m hm ↦ weightDerivations_le_ker_of_rootForm hf he'
      (fun j hj ↦ by rw [hν, (hl₁ j).1 hj]; rfl) hm)
    (fun h h₀ _ h₁ h₂ ↦ eq_zero_of_forall_lie hf he' hG hν he.isGrading
      (fun j x ↦ hl j (Submodule.mem_sup_left ⟨x, rfl⟩)) hl₁ h₀.1 h₁ h₂) hc (fun i ↦ ?_)
    (c.linearIndependent_derivations hT hη) fun m hm ↦ c.weightDerivations_le hT hη hG hD
      (fun α hα ↦ ?_) he' hm
  · obtain ⟨j, rfl⟩ := hb.range_root ▸ hα
    rw [hν]
    exact ⟨by simpa using b.height_ne_zero j, (even_two_mul _).neg⟩
  · rw [hη]
    refine (cellDerivation_mem_weightDerivations_iff D _ he' _ _ _).2 ⟨smul_zero _, fun j ↦ ?_⟩
    by_cases h : j = c.index i
    · subst h
      rw [hν, add_neg_cancel, Int.cast_zero, zero_smul]
    · rw [Pi.single_eq_of_ne h, smul_zero]
  · obtain ⟨j, hj, rfl⟩ := hpos ▸ hα
    have : 0 < b.height j := hj
    rw [hν]
    omega

end LanglandsStatement.TorusFrame.RootCocycles
