/-
Schrödinger's form of the Heisenberg representations of a triangulation.
-/
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.MonomialIntertwiner

/-!
# Schrödinger's form of the Heisenberg representations

The representations with central character of the Heisenberg algebra of a triangulation are, up to
a unitary, those on square-integrable functions of some variables in which each generator is a real
combination of the variables `y`, of the derivatives `-i ∂/∂y` and of a constant.

## Main results

* `WeylSystem.smul_schrodinger`: Schrödinger's operators along coordinates of a form.
* `FareySet.IdealTriangulation.isHeisenbergRepresentation_iff_exists_derivatives`
-/

open QuantumTeichmuller Cluster WeylSystem Module MeasureTheory
open scoped Matrix

noncomputable section

namespace WeylSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V} {m : ℕ}

/-- The standard form is nondegenerate. -/
theorem eq_zero_of_stdForm {x : (Fin m → ℝ) × (Fin m → ℝ)} (h : ∀ y, stdForm (Fin m) x y = 0) :
    x = 0 :=
  Prod.ext (funext fun k => by simpa [stdForm] using h (0, Pi.single k 1))
    (funext fun k => by simpa [stdForm] using h (Pi.single k 1, 0))

/-- Schrödinger's operators along coordinates of a form, times the exponential of a functional, are
an irreducible Weyl system. -/
theorem smul_schrodinger {L : V →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ)} (hL : Function.Surjective L)
    (hform : ∀ u v, ω u v = stdForm (Fin m) (L u) (L v)) (θ : V →ₗ[ℝ] ℝ) :
    WeylSystem ω (fun v => Complex.exp ((θ v : ℝ) * Complex.I) • schrodinger (L v)) ∧
      Irreducible fun v => Complex.exp ((θ v : ℝ) * Complex.I) • schrodinger (L v) := by
  have hS := weylSystem_schrodinger (ι := Fin m)
  refine ⟨⟨fun v => by rw [hform, hS.alt], by simp [hS.map_zero], fun u v => ?_, fun u f => ?_,
    fun u f => ?_⟩, fun K hK hinv => irreducible_schrodinger K hK fun c x hx => ?_⟩
  · rw [smul_mul_smul_comm, hS.map_mul, ← hform, smul_smul, smul_smul, _root_.map_add L,
      _root_.map_add θ, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    ring_nf
  · rw [smul_apply, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hS.norm_map]
  · simp only [smul_apply, map_smul, smul_eq_mul]
    exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp ((t * θ u : ℝ) * Complex.I)).smul (hS.continuous (L u) f)
  · obtain ⟨v, rfl⟩ := hL c
    exact (Submodule.smul_mem_iff _ (Complex.exp_ne_zero _)).1 (hinv v x hx)

/-- What a unitary carries to an irreducible Weyl system is one. -/
theorem of_linearIsometryEquiv {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {W : V → H →L[ℂ] H} {W' : V → H' →L[ℂ] H'}
    (hW : WeylSystem ω W') (hirr : Irreducible W') (U : H ≃ₗᵢ[ℂ] H')
    (hU : ∀ v x, U (W v x) = W' v (U x)) : WeylSystem ω W ∧ Irreducible W := by
  refine ⟨⟨hW.alt, ?_, fun u v => ?_, fun v x => ?_, fun v x => ?_⟩, fun K hK hinv => ?_⟩
  · exact ContinuousLinearMap.ext fun x => U.injective (by rw [hU, hW.map_zero]; rfl)
  · refine ContinuousLinearMap.ext fun x => U.injective ?_
    have h := DFunLike.congr_fun (hW.map_mul u v) (U x)
    simp only [mul_apply_eq_comp, smul_apply] at h ⊢
    rw [hU, hU, h, _root_.map_smul, hU]
  · rw [← U.norm_map, hU, hW.norm_map, U.norm_map]
  · refine (U.symm.continuous.comp (hW.continuous v (U x))).congr fun t => ?_
    rw [Function.comp_apply, ← hU, U.symm_apply_apply]
  · have h := hirr (K.comap U.symm.toLinearEquiv.toLinearMap) (hK.preimage U.symm.continuous)
      fun v x hx => by
        change U.symm _ ∈ K
        rw [← U.apply_symm_apply x, ← hU, U.symm_apply_apply]
        exact hinv v _ hx
    have hc (x : H) : U x ∈ K.comap U.symm.toLinearEquiv.toLinearMap ↔ x ∈ K := by
      change U.symm (U x) ∈ K ↔ _
      rw [U.symm_apply_apply]
    refine h.imp (fun h => (Submodule.eq_bot_iff _).2 fun x hx => U.injective ?_) fun h =>
      Submodule.eq_top_iff'.2 fun x => (hc x).1 (by rw [h]; exact Submodule.mem_top)
    exact ((Submodule.eq_bot_iff _).1 h _ ((hc x).2 hx)).trans (_root_.map_zero U).symm

end WeylSystem

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ħ : ℝ} {lam : C → ℝ} {W : (ι → ℝ) → H →L[ℂ] H}

/-- **The Heisenberg representations on functions.**  On a Hilbert space, the operators `W v` form a
Heisenberg representation with central character `lam` exactly when a unitary carries them to the
operators `exp (i (θ v + a v · y + s v · (-i ∂/∂y)))` on the square-integrable functions of some
variables `y`.  Here `a`, `s` and `θ` are linear, all pairs `(a v, s v)` occur, the commutators are
given by `a u · s v - a v · s u = 2 π ħ σ(u, v)`, and `θ` has the value `lam c` at the vector of the
numbers of ends at each puncture `c`. -/
theorem isHeisenbergRepresentation_iff_exists_derivatives (hħ : ħ ≠ 0) (hT : T.IsNondegenerate) :
    T.IsHeisenbergRepresentation ħ lam W ↔
      ∃ (m : ℕ) (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin m → ℝ)))
        (a s : (ι → ℝ) →ₗ[ℝ] Fin m → ℝ) (θ : (ι → ℝ) →ₗ[ℝ] ℝ),
        (∀ c d, ∃ v, a v = c ∧ s v = d) ∧
        (∀ u v, a u ⬝ᵥ s v - a v ⬝ᵥ s u =
          2 * Real.pi * ħ * ∑ e, ∑ f, u e * v f * T.adjacency e f) ∧
        (∀ c, θ (fun e => (T.cuspEndCount c e : ℝ)) = lam c) ∧
        ∀ v x, U (W v x) =ᵐ[volume] fun y =>
          Complex.exp ((θ v + (a v ⬝ᵥ y + a v ⬝ᵥ s v / 2) : ℝ) * Complex.I) * U x (y + s v) := by
  classical
  have hae (m : ℕ) (L : (ι → ℝ) →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ)) (θ : (ι → ℝ) →ₗ[ℝ] ℝ)
      (v : ι → ℝ) (f : Lp ℂ 2 (volume : Measure (Fin m → ℝ))) :
      (Complex.exp ((θ v : ℝ) * Complex.I) • schrodinger (L v)) f =ᵐ[volume] fun y =>
        Complex.exp ((θ v + ((L v).1 ⬝ᵥ y + (L v).1 ⬝ᵥ (L v).2 / 2) : ℝ) * Complex.I) *
          f (y + (L v).2) := by
    filter_upwards [Lp.coeFn_smul (Complex.exp ((θ v : ℝ) * Complex.I)) (schrodinger (L v) f),
      coeFn_schrodinger (L v) f] with y h1 h2
    rw [smul_apply, h1, Pi.smul_apply, h2, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  constructor
  · intro hW
    obtain ⟨θ, hθ⟩ := hW.exists_character
    have hc := hW.isCharacterSystem hT hθ
    obtain ⟨m, L, j, hLj, hform, hker⟩ := exists_stdForm hc.weyl.alt
    obtain ⟨h1, h2⟩ := smul_schrodinger (fun c => ⟨j c, hLj c⟩) hform θ
    have := hW.nontrivial
    have := nontrivial_L2 m
    obtain ⟨U, hU⟩ := exists_intertwiner hc.weyl h1 hW.irreducible h2 fun r hr =>
      ⟨_, hc.character r ((forall_xForm_eq_zero_iff hħ).1 hr), by
        rw [eq_zero_of_stdForm (x := L r) fun c => by rw [← hLj c, ← hform, hr],
          weylSystem_schrodinger.map_zero]⟩
    refine ⟨m, U, (LinearMap.fst ℝ _ _).comp L, (LinearMap.snd ℝ _ _).comp L, θ, fun c d =>
      ⟨j (c, d), by simp [hLj]⟩, fun u v => ?_, hθ, fun v x => ?_⟩
    · rw [hT.sum_adjacency, ← xForm_one_apply, hform]
      rfl
    · rw [hU]
      exact hae m L θ v (U x)
  · rintro ⟨m, U, a, s, θ, hsurj, hform, hθ, hU⟩
    have := nontrivial_L2 m
    have hL : ∀ u v, xForm ħ T.signedAdjacency (fun _ => 1) u v =
        stdForm (Fin m) (a.prod s u) (a.prod s v) := fun u v => by
      rw [xForm_one_apply, ← hT.sum_adjacency, ← hform]
      rfl
    have hs : Function.Surjective (a.prod s) := fun c =>
      (hsurj c.1 c.2).imp fun v hv => Prod.ext hv.1 hv.2
    have hU' (v x) : U (W v x) =
        (Complex.exp ((θ v : ℝ) * Complex.I) • schrodinger (a.prod s v)) (U x) :=
      Lp.ext ((hU v x).trans (hae m (a.prod s) θ v (U x)).symm)
    obtain ⟨h1, h2⟩ := smul_schrodinger hs hL θ
    obtain ⟨h3, h4⟩ := of_linearIsometryEquiv h1 h2 U hU'
    refine IsCharacterSystem.isHeisenbergRepresentation (θ := θ)
      ⟨h3, h4, fun r hr => ?_, U.toLinearEquiv.toEquiv.nontrivial⟩ hT hθ
    refine ContinuousLinearMap.ext fun x => U.injective ?_
    have h0 : a.prod s r = 0 := eq_zero_of_stdForm fun c => by
      obtain ⟨v, rfl⟩ := hs c
      rw [← hL, (forall_xForm_eq_zero_iff hħ).2 hr]
    rw [hU', h0, weylSystem_schrodinger.map_zero, smul_apply, smul_apply, _root_.map_smul]
    rfl

end FareySet.IdealTriangulation
