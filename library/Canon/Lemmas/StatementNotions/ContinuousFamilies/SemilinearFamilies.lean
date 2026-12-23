/-
Piecewise-linear families of homeomorphisms over compact semilinear sets.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.HomeoSpace
import Canon.Lemmas.StatementNotions.PLPolytope.Semilinear

/-!
# Semilinear sets of parameters

The parameters at which two piecewise-linear families of homeomorphisms agree form a semilinear set.

## Main results

* `PLBlob.HomeoSpace.isSemilinear_graph`: the graph of a family.
* `PLBlob.HomeoSpace.isSemilinear_eq`: where two families agree.
-/

open PiecewiseLinear Set

namespace PLBlob

variable {k : ℕ} {X : Manifold (k + 1)}

theorem Manifold.isSemilinear_carrier {k : ℕ} (X : Manifold k) : IsSemilinear X.carrier :=
  isSemilinear_of_isLocallyCube X.isCompact X.isLocallyCube

namespace HomeoSpace

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {P : Set V} {P' : Set V'} {f : P → HomeoSpace X} {g : P' → HomeoSpace X}

/-- The graph of a piecewise-linear family of homeomorphisms is semilinear. -/
theorem isSemilinear_graph (hc : IsCompact P) (hP : IsSemilinear P)
    (hf : IsPLFamily fun p => ⇑(f p)) :
    IsSemilinear {z : (V × (Fin X.ambientDim → ℝ)) × (Fin X.ambientDim → ℝ) |
      ∃ (h : z.1.1 ∈ P) (h' : z.1.2 ∈ X.carrier), (f ⟨_, h⟩ ⟨_, h'⟩ : Fin _ → ℝ) = z.2} := by
  have hPX : IsSemilinear (P ×ˢ X.carrier) :=
    (hP.preimage (LinearMap.fst ℝ V (Fin X.ambientDim → ℝ)).toAffineMap).and
      (X.isSemilinear_carrier.preimage (LinearMap.snd ℝ V (Fin X.ambientDim → ℝ)).toAffineMap)
  refine Eq.subst (Set.ext fun z => ?_) (IsPL.isSemilinear_graph (hc.prod X.isCompact) hPX hf)
  exact ⟨fun ⟨h, h'⟩ => ⟨h.1, h.2, h'⟩, fun ⟨h, h', h''⟩ => ⟨⟨h, h'⟩, h''⟩⟩

/-- The pairs of parameters at which two piecewise-linear families agree form a semilinear set. -/
theorem isSemilinear_eq (hc : IsCompact P) (hP : IsSemilinear P)
    (hf : IsPLFamily fun p => ⇑(f p)) (hc' : IsCompact P') (hP' : IsSemilinear P')
    (hg : IsPLFamily fun p => ⇑(g p)) :
    IsSemilinear {z : V × V' | ∃ (h : z.1 ∈ P) (h' : z.2 ∈ P'), f ⟨_, h⟩ = g ⟨_, h'⟩} := by
  let E := Fin X.ambientDim → ℝ
  let p : (V × V') × E × E →ₗ[ℝ] V × V' := .fst ℝ _ _
  let q : (V × V') × E × E →ₗ[ℝ] E × E := .snd ℝ _ _
  have h1 := (isSemilinear_graph hc hP hf).preimage
    (((.fst ℝ V V' ∘ₗ p).prod (.fst ℝ E E ∘ₗ q)).prod (.snd ℝ E E ∘ₗ q)).toAffineMap
  have h2 := (isSemilinear_graph hc' hP' hg).preimage
    (((.snd ℝ V V' ∘ₗ p).prod (.fst ℝ E E ∘ₗ q)).prod (.snd ℝ E E ∘ₗ q)).toAffineMap
  refine Eq.subst (Set.ext fun z => ?_) ((hP.preimage (LinearMap.fst ℝ V V').toAffineMap).and
    ((hP'.preimage (LinearMap.snd ℝ V V').toAffineMap).and (h1.imp h2).forall_snd))
  constructor
  · rintro ⟨h, h', H⟩
    refine ⟨h, h', DFunLike.ext _ _ fun x => ?_⟩
    obtain ⟨_, _, hx⟩ := H (x.1, f ⟨z.1, h⟩ x) ⟨h, x.2, rfl⟩
    exact (Subtype.ext hx).symm
  · rintro ⟨h, h', H⟩
    refine ⟨h, h', fun w => ?_⟩
    rintro ⟨_, hx, h''⟩
    exact ⟨h', hx, H ▸ h''⟩

end HomeoSpace

end PLBlob
