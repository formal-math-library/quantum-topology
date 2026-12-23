import Canon.Lemmas.MainEquivalence.Doubled.Proofs.PointValues
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.WordTransfer
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviWords

/-!
# Values of a Levi subgroup with two equal blocks

Let `M` be a Levi subgroup with two equal blocks of a larger group.  The sheaves on the local
systems of a block have two inverse images on those of `M`, and both map to the direct image along
the diagonal.  If a Langlands functor of the larger group has equal values of the two inverse images
there, then so has one of `M`, at all products of labels.

## Main results

* `SatakeTheory.MainEquivalence.exists_valueTransfer`: Langlands functors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits Pretriangulated
  DerivedGeometry.Prestack HopfAlgebra SatakeTheory.Parabolic SatakeTheory.CoarseFunctor
  MonoidalCategory _root_.MainEquivalence
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}

omit [CharZero k] in
/-- A curve has a point. -/
theorem nonempty_point_schemeDeRham : Nonempty (point k ⟶ schemeDeRham X) := by
  obtain ⟨z⟩ := Tori.nonempty_curvePoint (X := X)
  exact ⟨BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap
    (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map z))⟩

section Block

variable [Algebra.FiniteType k Hd]
  {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)]
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  (hG₂ : HopfAlgebra.IsReductive k H₂) {P₂ : HopfAlgebra.Pinning k H₂ Λ₂}
  (hGd₂ : HopfAlgebra.IsReductive k Hd₂) {Pd₂ : HopfAlgebra.Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  (hdual₂ : P₂.IsDual Pd₂) {l : Λ₂ →+ ℤ} (hl : P₂.IsDominant l) {m : Module.Dual ℤ Λ₂ →+ ℤ}
  (hm : Pd₂.IsDominant m)
  (hdual' : (leviPinning hG₂ P₂ hl).IsDual (leviPinning hGd₂ Pd₂ hm))
  {M : DoubledGroup Z P Pd (leviPinning hG₂ P₂ hl) (leviPinning hGd₂ Pd₂ hm)}
  {n : ℕ} {β : Fin n → Module.Dual ℤ Λ} {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ₂}
  (hM : M.IsBlockLevi Pd₂ m β β')

include hGd hdual₂ hdual' hM

/-- **Values transfer to a Levi subgroup with two equal blocks**: an equality of values of the larger
group gives one of values of the Levi subgroup, at sheaves from which the values at the sheaves of
closed points are reached. -/
theorem exists_valueTransfer (hlr : P₂.toBorelTorus.radicalCoroots l = l)
    (D₂ : LanglandsDatum X P₂ Pd₂) {BM : Prestack k}
    {ηM : classifyingPoints k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m) ⟶ BM.obj}
    (hηM : IsClassifyingStack k _ ηM) :
    ∃ E : LanglandsDatum X (leviPinning hG₂ P₂ hl) (leviPinning hGd₂ Pd₂ hm), E.θ = D₂.θ ∧
      (⟨E.BG, E.η⟩ : Σ B : Prestack k, classifyingPoints k _ ⟶ B.obj) = ⟨BM, ηM⟩ ∧
      ∀ S : BlockStacks M E.η D₂.η,
        ∃ 𝒮 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X S.BG))),
          (∀ {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫
              animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X S.BG).obj}
            {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))},
            Function.Bijective (algebraMap k A.toBunPoint.algebra) → ∀ {N : _},
            IsPointSheaf (localSystems X S.BG) (localSystemPoint f A).pt N → ∀ n : ℤ,
              reachedObjects 𝒮 (hoPull (localSystemsMap X S.fst) ⋙ E.e) (E.vacuum⟦n⟧) N) ∧
          ∀ {R : _} (a : hoPull (localSystemsMap X S.diagonal) ⊣ R)
            {R₂ : _} (_ : hoPull (localSystemsMap X S.inclusion) ⊣ R₂), ∃ i₁ i₂, ∀ N, 𝒮 N →
            ∀ (i : ℤ) (x : E.Value ((hoPull (localSystemsMap X S.fst)).obj N) i),
              ∃ b : D₂.Value (R₂.obj ((hoPull (localSystemsMap X S.fst)).obj N)) i,
                ∀ b' : D₂.Value (R₂.obj ((hoPull (localSystemsMap X S.snd)).obj N)) i,
                  b ≫ (shiftFunctor _ i).map (D₂.e.map (R₂.map (toImage a i₁ (𝟙 N)))) =
                    b' ≫ (shiftFunctor _ i).map (D₂.e.map (R₂.map (toImage a i₂ (𝟙 N)))) →
                  ∃ x' : E.Value ((hoPull (localSystemsMap X S.snd)).obj N) i,
                    x ≫ (shiftFunctor _ i).map (E.e.map (toImage a i₁ (𝟙 N))) =
                      x' ≫ (shiftFunctor _ i).map (E.e.map (toImage a i₂ (𝟙 N))) := by
  -- a point of the curve and the maximal Levi subgroup
  have hx := nonempty_point_schemeDeRham (X := X)
  obtain ⟨x⟩ := hx
  have hα : β' ⟨n, by omega⟩ ∈ Pd₂.toBorelTorus.simpleRoots :=
    hM.isTypeA'.range_eq.le ⟨_, rfl⟩
  have h₀ : 0 < m (β' ⟨n, by omega⟩) :=
    lt_of_le_of_ne (hm _ hα.1) fun h => (hM.apply_eq_zero_iff _).1 h.symm rfl
  have h₁ (γ) (hγ : γ ∈ Pd₂.toBorelTorus.simpleRoots) (hγ' : γ ≠ β' ⟨n, by omega⟩) : m γ = 0 := by
    obtain ⟨i, rfl⟩ := hM.isTypeA'.range_eq.ge hγ
    exact (hM.apply_eq_zero_iff i).2 fun h => hγ' (congrArg β' (Fin.ext h))
  have hP := exists_agreeOnWords_levi hG₂ hGd₂ hdual₂ hl hm hdual' hlr D₂ hα h₀ h₁ hηM x
  obtain ⟨E, hE, hE', m', A, _, _, π, ι, ρ, ζ, hm', hD, hι, hw⟩ := hP
  refine ⟨E, hE, hE', fun S => ?_⟩
  have hL := isReductive_levi hGd₂ Pd₂.toBorelTorus m
  have D₀ := hD.nonempty_highestPart
  obtain ⟨D₀⟩ := D₀
  have hG' := exists_isRealisation E.isClassifyingStack
  obtain ⟨G, hG'⟩ := hG'
  have hG₀ := exists_isRealisation S.isClassifyingStack
  obtain ⟨G₀, hG₀⟩ := hG₀
  refine ⟨fun N => IsLabelProduct x hG₀.sheaves ((toColours _).obj N),
    E.reachedObjects_isLabelProduct hL hGd S.isClassifyingStack x hG₀ S.fst,
    fun {R} a {R₂} a₂ => ?_⟩
  have h := exists_transfer_of_agreeOnWords hGd hG₂ hGd₂ hl hm hM hm' hD hι D₀
    E.isClassifyingStack S x hG' hG₀ a
  obtain ⟨i₁, i₂, h⟩ := h
  refine ⟨i₁, i₂, fun N hN i y => ?_⟩
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  have : Algebra.Smooth k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m) := hL.1
  have hY := isPerfectArtinStack_localSystems (X := X) hL E.isClassifyingStack
  have hY₂ := isPerfectArtinStack_localSystems (X := X) hGd₂ D₂.isClassifyingStack
  have hF' := isHomological_vacuumValues hY (isCocomplete_halfTwisted E.L)
    E.preservesSmallColimits E.adj i
  have hF := isHomological_directImage_comp hY hY₂ a₂ (isHomological_vacuumValues hY₂
    (isCocomplete_halfTwisted D₂.L) D₂.preservesSmallColimits D₂.adj i)
  obtain ⟨_, _⟩ := hF
  obtain ⟨_, _⟩ := hF'
  exact h N hN (hw D₀ hG' S.isInduced_inclusion a₂ i) y

end Block

end SatakeTheory.MainEquivalence

end
