import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.CoherentValues
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StepBound

/-!
# Steps of truncations at coherent sheaves are bounded below by one number

Let `c` be a functor from half-twisted crystals to the sheaves on the local systems of a reductive
group, `r` its right adjoint, and `U m` open parts of the square root gerbe, each one in the next.
If contracting charts cover the new points of each step, and maps to crystals of bounded degrees see
what the truncations split off there, then the steps between the truncations of `r M` have one lower
bound, for all coherent sheaves `M` of degrees at least zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_isZero_step_rightAdjoint`: the common lower bound.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated AlgebraicGeometry Simplicial Opposite SSet
  InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack ClassicalLanglands
  LanglandsStatement LanglandsSpectral
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (connectiveSheaves isStableCategory_qcoh supportedCoherent)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The steps of `r M` are bounded below by one number**, for all coherent `M` of degrees at least
zero. -/
theorem exists_forall_isZero_step_rightAdjoint {Y : ClassicalPrestack k} {L : StackLine Y}
    (hG : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG))
    {c : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    [c.CommShift ℤ] [c.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) c]
    {e r : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ c) (adj' : c ⊣ r) [IsIso adj.unit]
    (hc : ∀ F, factorsFiniteSums.{u} _ F → ∀ G, Function.Bijective (c.map : (G ⟶ F) → _))
    {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
    (ht : IsReadOn t fun w => ofHalfTwisted L ⋙ chartHomology w)
    {n : ℤ} (hn : ∀ m F, t.le m F → T.le (m + n) (c.obj F))
    (hX : ∀ (x : (squareRootGerbe L).obj) (p : PrimeSpectrum ((squareRootGerbe L).p.obj x)),
      ∃ (t b : (squareRootGerbe L).obj) (m : x ⟶ b) (_ : t ⟶ b),
        ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) ∧
            Algebra.Smooth k ((squareRootGerbe L).p.obj t) ∧
              (squareRootGerbe L).HasInfinitesimalLifting t)
    (hp : ∀ a b : Chart (squareRootGerbe L), HaveSmoothCoproduct a.1 b.1)
    (hw : ∀ x w : (squareRootGerbe L).obj, Algebra.Smooth k ((squareRootGerbe L).p.obj w) →
      (squareRootGerbe L).HasInfinitesimalLifting w →
      ∃ (b : (squareRootGerbe L).obj) (m : x ⟶ b) (n : w ⟶ b),
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : (squareRootGerbe L).obj} (f : x ⟶ y) (g : w ⟶ y),
          ∃! s : b ⟶ y, m ≫ s = f ∧ n ≫ s = g)
    {U : ℕ → ObjectProperty (squareRootGerbe L).obj}
    (hU : ∀ m, (squareRootGerbe L).IsOpenPart (U m)) (hmono : ∀ m, U m ≤ U (m + 1))
    {τ : ℕ → TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
    (hτ : ∀ m n F, (τ m).ge n F ↔ ZeroOver {a | U m a} ((ofHalfTwisted L).obj F))
    {𝒞 : ℕ → Set (squareRootGerbe L).ContractingChart} (h : ∀ m, ∀ c ∈ 𝒞 m, U (m + 1) c.point)
    (h𝒞 : ∀ m x, Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj x)) → U (m + 1) x →
      ¬ U m x → ∃ c ∈ 𝒞 m, Nonempty (c.point ⟶ x)) {a : ℤ}
    (hF : ∀ m, ∀ c ∈ 𝒞 m, ∀ F (j : ℤ),
      ¬ IsZero ((stepHomology (τ m) (contractingChart c)).obj (F⟦j⟧)) →
        ∃ G, t.le a G ∧ ∃ f : F⟦j⟧ ⟶ G, f ≠ 0) :
    ∃ b : ℤ, ∀ M : StableHomotopy (isStableCategory_qcoh (localSystems X BG)),
      M.as.as ∈ (supportedCoherent (localSystems X BG) ⊤).obj (op ⦋0⦌) →
      T.ge 0 M → ∀ m Q, (τ m).ge 0 Q →
      (∃ (s : ((τ m).truncLE 0).obj (r.obj M) ⟶ ((τ (m + 1)).truncLE 0).obj (r.obj M)) (g : _ ⟶ Q)
        (δ : _), Triangle.mk s g δ ∈ distTriang _) →
      ∀ w : Chart (squareRootGerbe L), U (m + 1) w.1 → ∀ j < b,
        IsZero ((ofHalfTwisted L ⋙ chartHomology w).obj (Q⟦j⟧)) := by
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  have hτ' (m : ℕ) (n : ℤ) : (τ m).ge n = (τ m).ge 0 := by
    ext F
    exact (hτ m n F).trans (hτ m 0 F).symm
  let F (i : Σ m, 𝒞 m) := stepHomology (τ i.1) (contractingChart i.2.1)
  have (i : Σ m, 𝒞 m) : (F i).IsHomological := isHomological_stepHomology (hτ' _) _
  obtain ⟨b, hb⟩ := exists_forall_isZero_shift_rightAdjoint hG hη hT adj adj' hc hn F (fun i => by
    obtain ⟨r, hr⟩ := exists_forall_isZero_stepHomology (hU _) (hτ i.1) ht (contractingChart i.2.1)
      fun x => hw x _ i.2.1.smooth_point i.2.1.hasInfinitesimalLifting
    exact ⟨-n - r, fun X hX m hm => hr _ X hX m hm⟩) fun i X m => hF i.1 i.2.1 i.2.2 X m
  refine ⟨b, fun M hM hM' m Q hQ ⟨s, g, δ, hT⟩ w hw j hj => isZero_chartHomology_step (hU m) (hτ m)
    hX hp (hU (m + 1)) (hmono m) (hτ (m + 1)) (𝒞 := contractingChart '' 𝒞 m) ?_
    (fun x hx h₁ h₂ => ?_) ?_ hQ hT hw⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact h m c hc
  · obtain ⟨c, hc, hx⟩ := h𝒞 m x hx h₁ h₂
    exact ⟨_, ⟨c, hc, rfl⟩, hx⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact hb ⟨m, c, hc⟩ M hM hM' j hj

end SatakeTheory.MainEquivalence

end
