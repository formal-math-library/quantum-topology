/-
Representations whose volume is nearly that of the manifold.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.ConjugateLimit
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.Rigidity

/-!
# Representations of nearly maximal volume

A representation of the group of an oriented hyperbolic manifold of finite volume with cusps, whose
volume is nearly that of the manifold, has a conjugate near the inclusion.

## Main results

* `RefinedNotions.exists_cusp_ne`: there is more than one parabolic fixed point.
* `RefinedNotions.exists_conj_dist_lt`: the statement above.
-/

noncomputable section

open Filter FiniteTypeFoundations Hyperbolic Hyperbolic.CompleteStructure Set Topology
open KashaevVolumeConjecture.VolumeRigidity
open scoped MatrixGroups OnePoint

namespace RefinedNotions

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **There is more than one parabolic fixed point**: otherwise the group would keep the heights at
the only one, and no point would be low. -/
theorem exists_cusp_ne (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (p : S.Cusp) :
    ∃ q : S.Cusp, q ≠ p := by
  by_contra! hp
  let _ := cuspAction hΓ
  let H : Hyperbolic.UpperHalfSpace → ℝ := fun x => ((h.coord hΓ p)⁻¹ • x).t
  have hH : ∀ T x, x ∈ h.above hΓ T p ↔ T < H x := fun T x =>
    ⟨fun ⟨q, hq, e⟩ => by
      subst e
      show T < ((h.coord hΓ p)⁻¹ • h.coord hΓ p • q).t
      rwa [inv_smul_smul], fun hx => ⟨_, hx, smul_inv_smul _ _⟩⟩
  have hγ : ∀ (γ : S.Γ) x, H (γ • x) = H x := fun γ x => eq_of_forall_lt_iff fun T => by
    rw [← hH, ← hH, ← h.smul_mem_above hΓ T γ p x, hp (γ • p)]
  obtain ⟨K, hK, hcov⟩ := h.exists_cover
  have hHc : Continuous H := (continuous_snd.comp continuous_subtype_val).comp
    (moebius (h.coord hΓ p)⁻¹).continuous
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ x ∈ K, c ≤ H x := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨y, -, hy⟩ := hK.exists_isMinOn hne hHc.continuousOn
      exact ⟨H y, Hyperbolic.UpperHalfSpace.t_pos _, hy⟩
  let x := h.coord hΓ p • Hyperbolic.UpperHalfSpace.mk 0 (min c 1 / 2) (by positivity)
  have hx : H x = min c 1 / 2 := congrArg Hyperbolic.UpperHalfSpace.t (inv_smul_smul _ _)
  obtain ⟨γ, hγS, hx'⟩ := hcov x
  have e : H (γ x) = H x := hγ ⟨γ, hγS⟩ x
  rcases hx' with hx' | hx'
  · linarith [hcK _ hx', min_le_left c 1]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    have h1 : moebius 1 ∈ S.Γ := by rw [map_one]; exact S.Γ.one_mem
    have h3 : γ x ∈ h.above hΓ 1 p := by
      rw [← hp ⟨_, h.isParabolicFixedPoint_centre hΓ h1 i⟩, h.above_eq hΓ 1 h1 rfl, one_mul]
      exact hi
    linarith [(hH 1 _).1 h3, min_le_right c 1]

/-- **Volume rigidity is stable.** If a map of the points at infinity carries the group of an
oriented hyperbolic manifold of finite volume with a cusp to Möbius transformations, and ideal
tetrahedra glued by the group to tetrahedra with nearly the volume of the manifold, then a conjugate
of the representation is near the inclusion. -/
theorem exists_conj_dist_lt (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (i₀ : Fin k)
    (hvol : S.volume ≠ ⊤) {ι : Type} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → Hyperbolic.UpperHalfSpace}
    (hx : blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) ≠ 0)
    (F : Finset (S.Γ × Hyperbolic.UpperHalfSpace)) {δ : ℝ} (hδ : 0 < δ) :
    letI := infinityAction hΓ
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    ∃ η > 0, ∀ φ : OnePoint ℂ → OnePoint ℂ,
      (∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ w, φ (γ • w) = moebiusAtInfinity A (φ w)) →
      |blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ ∘ x t)) -
        blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t))| < η →
      ∃ B : SL(2, ℂ), ∀ q ∈ F, ∀ A : SL(2, ℂ), (∀ w, φ (q.1 • w) = moebiusAtInfinity A (φ w)) →
        dist (moebius (B * A * B⁻¹) q.2) (q.1.1 q.2) < δ := by
  classical
  let _ := infinityAction hΓ
  intro hglue
  -- all such maps, as their volumes tend to that of the manifold
  let T := {φ : OnePoint ℂ → OnePoint ℂ //
    ∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ w, φ (γ • w) = moebiusAtInfinity A (φ w)}
  let V : T → ℝ := fun φ => blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ.1 ∘ x t))
  let L : Filter T := comap V (𝓝 (blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t))))
  have h1 : moebius 1 ∈ S.Γ := by rw [map_one]; exact S.Γ.one_mem
  let p : S.Cusp := ⟨_, h.isParabolicFixedPoint_centre hΓ h1 i₀⟩
  obtain ⟨q, hq⟩ := exists_cusp_ne hΓ h p
  obtain ⟨B, hB⟩ := exists_conj_tendsto hΓ q.2 p.2 (Subtype.coe_injective.ne hq)
    (tendsto_crossRatio_of_tendsto_volume hΓ h hvol (L := L) (φ := fun φ : T => φ.1) hpair hsign hx
      tendsto_comap (fun φ => φ.2) hglue)
  have hF : ∀ q ∈ F, ∀ᶠ φ : T in L, ∀ A : SL(2, ℂ),
      (∀ w, φ.1 (q.1 • w) = moebiusAtInfinity A (φ.1 w)) →
        dist (moebius (B φ * A * (B φ)⁻¹) q.2) (q.1.1 q.2) < δ := fun q _ => by
    -- take the worst matrix for each map
    let P : T → SL(2, ℂ) → Prop := fun φ A => (∀ w, φ.1 (q.1 • w) = moebiusAtInfinity A (φ.1 w)) ∧
      ¬ dist (moebius (B φ * A * (B φ)⁻¹) q.2) (q.1.1 q.2) < δ
    let A : T → SL(2, ℂ) := fun φ => if h : ∃ A, P φ A then h.choose else (φ.2 q.1).choose
    have hA : ∀ φ w, φ.1 (q.1 • w) = moebiusAtInfinity (A φ) (φ.1 w) := fun φ => by
      by_cases hP : ∃ A, P φ A
      · simp only [A, dif_pos hP]
        exact hP.choose_spec.1
      · simp only [A, dif_neg hP]
        exact (φ.2 q.1).choose_spec
    filter_upwards [Metric.tendsto_nhds.1 (hB q.1 A hA q.2) δ hδ] with φ hφ C hC
    by_contra hn
    have hP : ∃ A, P φ A := ⟨C, hC, hn⟩
    simp only [A, dif_pos hP] at hφ
    exact hP.choose_spec.2 hφ
  obtain ⟨U, hU, hUV⟩ := (eventually_all_finset F).2 hF
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨η, hη, fun φ hφ hv => ⟨B ⟨φ, hφ⟩, fun q hq A hA =>
    hUV (show V ⟨φ, hφ⟩ ∈ U from hηU hv) q hq A hA⟩⟩

end RefinedNotions
