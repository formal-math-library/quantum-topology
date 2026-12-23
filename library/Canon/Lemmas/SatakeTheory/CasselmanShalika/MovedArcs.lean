import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.SatakeTheory.ArcOrbits.FarPoints
import Canon.Lemmas.SatakeTheory.ArcOrbits.ImmersedOrbits
import Canon.Lemmas.SatakeTheory.CasselmanShalika.Coefficients
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphRange

/-!
# Lattices of moved arcs

Loops over the ground field translate lattices.  So the lattices of the loops `t^(-l - κ) n t^l`,
for the arcs `n` in the unipotent radical modulo deep ones, form an immersed affine space.

## Main results

* `SatakeTheory.exists_loopTranslation`: translations by loops.
* `SatakeTheory.isImmersion_loopPointOver_movedArc`: the immersion.
* `SatakeTheory.exists_isFar`: all points of an orbit in the closure of another are in its image, for
  `l` far in the dominant chamber.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits HopfAlgebra LanglandsSatake LanglandsStatement Opposite
  PositiveGradedBialgebra
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints

section Translation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

/-- **Translation by a loop.** -/
theorem exists_loopTranslation {M : ℕ} {g : LoopGroup k H k} (hg : HasLevel ρ M g) (N : ℕ) :
    ∃ τ : ρ.latticeAmbient N k ⟶ ρ.latticeAmbient (N + M) k,
      ∀ (R : CommAlgCat.{u} k) (h : LoopGroup k H R) (hh : HasLevel ρ N h)
        (h' : HasLevel ρ (N + M)
          (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) g * h)),
        loopPointOver hh ≫ τ = loopPointOver h' := by
  let p (T : Over (Spec (CommRingCat.of k))) : T ⟶ (algSpec (.of k)).obj (op (.of k k)) :=
    Over.homMk T.hom ((congrArg (T.hom ≫ ·) (Spec.map_id _)).trans (Category.comp_id _))
  have hp {T T' : Over (Spec (CommRingCat.of k))} (f : T ⟶ T') : f ≫ p T' = p T :=
    Over.OverMorphism.ext (Over.w f)
  let x : (algSpec (.of k)).obj (op (.of k k)) ⟶ graphAmbient ρ N (N + M) :=
    graphPointOver (R := .of k k) hg le_rfl
  refine ⟨prod.lift (p _ ≫ x) (𝟙 _) ≫ graphAct ρ N (N + M), fun R h hh h' => ?_⟩
  have e : p ((algSpec (.of k)).obj (op R)) =
      (algSpec (.of k)).map (CommAlgCat.ofHom (Algebra.ofId k R) : .of k k ⟶ R).op :=
    Over.OverMorphism.ext rfl
  rw [prod.comp_lift_assoc, Category.comp_id, ← Category.assoc, hp, e]
  refine (congrArg (fun y => prod.lift y _ ≫ _) (graphPointOver_pointsMap (R := .of k k) hg le_rfl
    (CommAlgCat.ofHom (Algebra.ofId k R) : .of k k ⟶ R))).trans ?_
  exact graphPointOver_graphAct _ hh h' le_rfl

end Translation

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  [P.radical.IsHopfIdeal k] {ρ : MatrixRealisation k H} {N : ℕ} {R : CommAlgCat.{u} k}
  {l κ : X →+ ℤ}

omit [CharZero k] in
variable (P) in
/-- Moved arcs have a common level. -/
theorem exists_hasLevel_movedArc (ρ : MatrixRealisation k H) (l κ : X →+ ℤ) :
    ∃ N, ∀ (R : CommAlgCat.{u} k) (n : Points k (H ⧸ P.radical) (PowerSeries R)),
      HasLevel ρ N (P.movedArc l κ n) := by
  obtain ⟨N₁, h₁⟩ := ρ.exists_isBounded (P.loopPoint (l + κ))⁻¹
  obtain ⟨N₂, h₂⟩ := ρ.exists_isBounded (P.loopPoint l)
  refine ⟨N₂ + 0 + N₁, fun R n => ?_⟩
  have h₃ := (hasLevel_iff_isBounded.2 h₁).map (Algebra.ofId k R)
  rw [map_inv] at h₃
  have h₄ := (hasLevel_one (ρ := ρ) (R := R) 0).mul_toLoopGroup (subgroupPoints P.radical n)
  rw [one_mul] at h₄
  exact h₃.mul (h₄.mul ((hasLevel_iff_isBounded.2 h₂).map (Algebra.ofId k R)))

variable (hH : IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]

include hH

/-- The lattice of a moved arc depends on the arc modulo deep ones. -/
theorem loopPointOver_movedArc_eq (hl : P.IsDominant l)
    {n n' : Points k (H ⧸ P.radical) (PowerSeries R)} (hn : IsDeep P.radicalGrading l (n⁻¹ * n'))
    (h : HasLevel ρ N (P.movedArc l κ n)) (h' : HasLevel ρ N (P.movedArc l κ n')) :
    loopPointOver h = loopPointOver h' := by
  have := hH.1
  obtain ⟨a, ha⟩ := loopTorsorClass_eq_iff.1
    ((BorelTorus.loopTorsorClass_arcLoop_eq_iff hH hl).2 hn)
  refine Over.OverMorphism.ext ((windowPoint_eq_iff h h').2 ⟨a, ?_⟩)
  rw [BorelTorus.movedArc, mul_assoc, ha, BorelTorus.movedArc]

/-- **The lattices of moved arcs form an immersed affine space.** -/
theorem isImmersion_loopPointOver_movedArc (hl : P.IsDominant l) {m : ℕ}
    {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}
    (hu : IsUniversalArc P.radicalGrading l u) (h : HasLevel ρ N (P.movedArc l κ u)) :
    IsImmersion (loopPointOver h).left := by
  have := hH.1
  obtain ⟨M, hM⟩ := ρ.exists_isBounded (P.loopPoint (l + κ))
  obtain ⟨τ, hτ⟩ := exists_loopTranslation (hasLevel_iff_isBounded.2 hM) N
  have h₁ : pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k (affineAlgebra k m)))
      (P.loopPoint (l + κ)) * P.movedArc l κ u = P.arcLoop l u := mul_inv_cancel_left _ _
  have h₂ := ((hasLevel_iff_isBounded.2 hM).map (Algebra.ofId k (affineAlgebra k m))).mul h
  have h₃ := congrArg Over.Hom.left (hτ _ _ h h₂)
  have h₄ : IsImmersion (loopPointOver h₂).left := by
    generalize pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k (affineAlgebra k m)))
      (P.loopPoint (l + κ)) * P.movedArc l κ u = x at h₁ h₂
    subst h₁
    exact BorelTorus.isImmersion_windowPoint_arcLoop hH hl hu h₂
  rw [← h₃, Over.comp_left] at h₄
  exact IsImmersion.of_comp _ τ.left

/-- **Moved arcs reach all points of an orbit in the closure of another.** -/
theorem exists_isFar (ρ : MatrixRealisation k H) (κ ν : X →+ ℤ) :
    ∃ d : ℤ, ∀ l : X →+ ℤ, (∀ α ∈ P.positiveRoots, d ≤ l α) → P.IsFar l κ ν := by
  have := hH.1
  obtain ⟨N, hN⟩ := ρ.exists_isBounded (P.loopPoint ν)
  obtain ⟨d, hd⟩ := P.exists_loopPoint_mul_eq_arcLoop hH ρ N
  obtain ⟨c, hc⟩ := (P.finite_positiveRoots.image fun α => -κ α).bddAbove
  refine ⟨d + c, fun l hl z hz => ?_⟩
  obtain ⟨g, hg, rfl⟩ := ρ.exists_isBounded_of_mem_closure hH P
    ⟨_, _, ⟨hN, 1, by simp⟩, rfl⟩ hz.2
  obtain ⟨l', hl', -, n, a, ha⟩ := hd (l + κ) (fun α hα => by
    have h₁ := hc (Set.mem_image_of_mem _ hα)
    have h₂ := hl α hα
    simp only [AddMonoidHom.add_apply] at h₁ ⊢
    omega) g (hasLevel_iff_isBounded.2 hg)
  obtain rfl := P.eq_of_mem_semiInfiniteOrbit hH hl' hz.1
  rw [add_neg_cancel_right] at ha
  refine ⟨n, loopQuotientPoint_ground_eq_iff.2 ⟨a, ?_⟩⟩
  have ht : pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k k)) (P.loopPoint (l + κ)) =
      P.loopPoint (l + κ) := rfl
  rw [BorelTorus.movedArc, mul_inv_rev, inv_inv, ht, mul_assoc, ha, inv_mul_cancel_left]

end SatakeTheory

end
