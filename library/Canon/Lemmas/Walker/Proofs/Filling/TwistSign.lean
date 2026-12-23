/-
The sign of the twist of a band that acts on one handle.
-/
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.Covering.IntegralCover
import Canon.Lemmas.Walker.Proofs.Filling.BandSign
import Canon.Lemmas.Walker.Proofs.Filling.TwistedBand

/-!
# The sign of the twist of a band that acts on one handle

Let the twist along a band of a marked Heegaard splitting change the slope of the second handlebody
on one handle by the transvection along a class.  Then the twist is positive: its model has the
coefficient `1`.  The exponent of the generator of the handle in the second handlebody is the number
of turns of a map of the surface to the circle, and its intersection number with the map after the
twist is `-1`.

## Main results

* `ComparisonTheorems.Walker.exists_turns_eq`: maps to the circle with given turns;
* `ComparisonTheorems.Walker.MovesSlopes.exists_twistModel`: the sign;
* `ComparisonTheorems.Walker.exists_band_twistModel`: positive bands of the handles.
-/

open Set Topology Function FundamentalGroup Casson Casson.IsCassonOrientation
open Casson.IsWalkerInvariant (bracket)
open FiniteTypeFoundations.Regluing
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

open Filling

variable {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The number of turns of a composite. -/
theorem turns_comp_of_eq {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {A : C(X, Circle)} {f : C(P, X)} {x : P} {y : X} (h : f x = y) (w : FundamentalGroup P x) :
    turns (A.comp f) x (Additive.ofMul w) = turns A y (Additive.ofMul (mapOfEq f h w)) := by
  subst h
  rw [turns_comp, mapOfEq_rfl_apply]

/-- Every homomorphism from the group of a Heegaard surface to the integers is the number of turns
of a map to the circle. -/
theorem exists_turns_eq (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) {y : ↥(H₁ ∩ H₂)}
    (φ : FundamentalGroup ↥(H₁ ∩ H₂) y →* Multiplicative ℤ) :
    ∃ A : C(↥(H₁ ∩ H₂), Circle), ∀ z, turns A y (Additive.ofMul z) = (φ z).toAdd := by
  obtain ⟨e⟩ := hs.nonempty_homeomorph_inter_standard
  have : PathConnectedSpace (Surface.standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
  have := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have : CompactSpace ↥(H₁ ∩ H₂) :=
    isCompact_iff_compactSpace.1 (hs.isCompact_fst.inter_right hs.isClosed_snd)
  let := ChartedSpace.ofForallExistsChart _ _ (exists_surface_chart hs)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) ↥(H₁ ∩ H₂)
  obtain ⟨A, hA⟩ := Circle.exists_fundamentalGroupEquiv_map_eq
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) ↥(H₁ ∩ H₂)) φ
  exact ⟨A, fun z => congrArg (fun n : Multiplicative ℤ => (n.toAdd : ℝ)) (hA z)⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)}

/-- **The sign of a twist.**  If the twist along a band moves the slope of the second handlebody on
the handle `j` by the transvection along `d`, then it is a positive twist. -/
theorem MovesSlopes.exists_twistModel (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) {x₀ : M}
    {hx₀ : x₀ ∈ H₁ ∩ H₂} {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ}
    {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
    {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
    {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
    {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) {s : Fin g → ℤ × ℤ}
    (hv : ∀ k, x₂.repr (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩
      (c k)) = slopeWord s k) (hb : IsEmbedding b) {j : Fin g} {d : ℤ × ℤ}
    (hd : IsUnit (bracket (s j) d)) (h : MovesSlopes c (bandTwist b 1) (transvect j d 1)) :
    ∃ D : TwistModel o H₁ H₂ (bandTwist b 1), D.q = 1 := by
  obtain ⟨D, hD⟩ := exists_twistModel_bandTwist hs hm hb 1
  refine ⟨D, ?_⟩
  let i : C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂)) :=
    ⟨inclusion sdiff_subset, continuous_inclusion _⟩
  let i₂ : C(↥(H₁ ∩ H₂), ↥H₂) := ⟨inclusion inter_subset_right, continuous_inclusion _⟩
  -- the exponent of the generator of the handle in the second handlebody
  let E : FreeGroup (Fin g) →* Multiplicative ℤ := FreeGroup.lift (Pi.mulSingle j (.ofAdd 1))
  obtain ⟨A, hA⟩ := exists_turns_eq hs
    ((E.comp x₂.repr.toMonoidHom).comp (FundamentalGroup.map i₂ ⟨x₀, hx₀⟩))
  have hc : ∀ t k, c.lift (slopeWord t) (c k) = slopeWord t k := by simp
  have hAi : ∀ a, turns (A.comp i) ⟨x₀, hψ⟩ (Additive.ofMul a) =
      (E (c.lift (slopeWord s) a)).toAdd := fun a => by
    have h2 : x₂.repr.toMonoidHom.comp ((FundamentalGroup.map i₂ ⟨x₀, hx₀⟩).comp
        (FundamentalGroup.map i ⟨x₀, hψ⟩)) = c.lift (slopeWord s) := c.ext_hom _ _ fun k =>
      ((congrArg x₂.repr (FundamentalGroup.map_comp_apply i₂ i _ (c k)).symm).trans (hv k)).trans
        (hc s k).symm
    rw [← h2, turns_comp]
    exact hA _
  obtain ⟨r, hr, hrf, hra⟩ := h
  let A' : C(↥(H₁ ∩ H₂), Circle) := A.comp ⟨bandTwist b 1, continuous_bandTwist hs hb 1⟩
  have hA' : ∀ a, turns (A'.comp i) ⟨x₀, hψ⟩ (Additive.ofMul a) =
      (E (c.lift (slopeWord (transvect j d 1 s)) a)).toAdd := fun a => by
    rw [← hra, ← hAi, ← turns_comp_of_eq]
    congr 2
    exact ContinuousMap.ext fun y => congrArg A (Subtype.ext (hrf y)).symm
  -- the exponents of the slopes
  have hE : ∀ (t : Fin g → ℤ × ℤ) (k : Fin g),
      (E (c.lift (slopeWord t) (evenTerms c k))).toAdd = (Pi.single j (t j).1 : Fin g → ℤ) k ∧
      (E (c.lift (slopeWord t) (oddTerms c k))).toAdd = (Pi.single j (-(t j).2) : Fin g → ℤ) k := by
    intro t k
    have h0 := evenTerms_slopeWord t k
    have h1 := oddTerms_slopeWord t k
    rw [evenTerms_eq] at h0 ⊢
    rw [oddTerms_eq] at h1 ⊢
    rw [hc, hc, h0, h1]
    rcases eq_or_ne k j with rfl | hk
    · simp [E]
    · simp [E, hk]
  refine (hD A A' (-1) (fun _ => rfl) ?_).trans (by simp)
  change intersectionForm _ _ (turns (A.comp i) ⟨x₀, hψ⟩) (turns (A'.comp i) ⟨x₀, hψ⟩) = _
  simp only [intersectionForm, hAi, hA', hE]
  rw [Finset.sum_eq_single j (by simp +contextual) (by simp)]
  have h1 := Int.isUnit_mul_self hd
  simp only [Pi.single_eq_same, transvect, update_self, bracket, one_mul] at h1 ⊢
  norm_cast
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination -h1

/-- **The positive band of a handle.**  Let the second handlebody of a Heegaard splitting be given
by slopes, and let `⟨s, d⟩ = ±1` for the slope `s` of the handle `j` and a class `d`.  Then there is
a band with a positive twist such that `k` turns along it add `k ⟨s, d⟩ d` to `s`. -/
theorem exists_band_twistModel (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    {u : Fin (2 * g) → FreeGroup (Fin g)} {s : Fin g → ℤ × ℤ}
    (hw : HasWords o H₁ H₂ u (slopeWord s)) (j : Fin g) {d : ℤ × ℤ}
    (hd : IsUnit (bracket (s j) d)) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)) (hb : IsEmbedding b)
      (D : TwistModel o H₁ H₂ (bandTwistHomeomorph hs hb 1)), D.q = 1 ∧
        ∀ k : ℤ, HasTwistedWords o H₁ H₂ (bandTwist b k) u
          (slopeWord (update s j (s j + (k * bracket (s j) d) • d))) := by
  have hd' : IsCoprime d.1 d.2 := by
    refine ⟨-(bracket (s j) d * (s j).2), bracket (s j) d * (s j).1, ?_⟩
    rw [← Int.isUnit_mul_self hd, bracket]
    ring
  obtain ⟨ψ, ℓ, c, x₁, x₂, b, hm, hu, hv, hb, hbψ, h⟩ := exists_isMarking_band hs hw j hd'
  obtain ⟨D, hD⟩ := h.exists_twistModel hs hm hv hb hd
  exact ⟨b, hb, D, hD, fun k => (movesSlopes_bandTwist hb.injective h k).hasTwistedWords hm hu hv
    fun y hy => extend_apply' _ _ _ fun ⟨p, hp⟩ => hy (hp ▸ hbψ p)⟩

end ComparisonTheorems.Walker

end
