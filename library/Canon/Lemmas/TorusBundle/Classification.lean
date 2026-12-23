import Canon.Lemmas.TorusBundle.Classification.Deck
import Canon.Lemmas.Topology.MappingTorus.Presentation
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Instances.Matrix

/-!
# Homeomorphic torus bundles have conjugate monodromies

A torus `T` is given here by a projection `π : ℝ² → T`, an open quotient map whose fibres are
the cosets of `ℤ²`, and a linear automorphism by the relation `φ (π x) = π (A x)`.  The mapping
torus of `φ` is covered by `ℝ² × ℝ`, with the group `ℤ² ⋊_A ℤ` as deck group.  A homeomorphism
lifts to these simply connected spaces and conjugates one deck group into the other.
-/

open Matrix Topology Set
open scoped MatrixGroups

namespace TorusBundle

/-- Two quotient coverings of one space by a simply connected space differ by a homeomorphism
that is equivariant along an isomorphism of their groups. -/
theorem exists_equivariant_homeomorph_of_isQuotientCoveringMap {E X G H : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] [Group G] [Group H] [MulAction G E] [MulAction H E]
    {p q : E → X} (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q H) :
    ∃ (h : E ≃ₜ E) (φ : G ≃* H), (∀ e, q (h e) = p e) ∧ ∀ g e, h (g • e) = φ g • h e := by
  have := hp.toContinuousConstSMul
  have := hq.toContinuousConstSMul
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨e₁, he₁⟩ := hq.toIsQuotientMap.surjective (p e₀)
  obtain ⟨h, ⟨hh0, hh⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨p, hp.isCoveringMap.continuous⟩ e₀ e₁ he₁
  obtain ⟨k, ⟨hk0, hk⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨q, hq.isCoveringMap.continuous⟩ e₁ e₀ he₁.symm
  replace hh : ∀ e, q (h e) = p e := fun e => congrFun hh e
  replace hk : ∀ e, p (k e) = q e := fun e => congrFun hk e
  have hkh : ∀ e, k (h e) = e := congrFun <| hp.isCoveringMap.eq_of_comp_eq
    (k.continuous.comp h.continuous) continuous_id
    (funext fun e => (hk (h e)).trans (hh e)) e₀ (by simp [hh0, hk0])
  have hhk : ∀ e, h (k e) = e := congrFun <| hq.isCoveringMap.eq_of_comp_eq
    (h.continuous.comp k.continuous) continuous_id
    (funext fun e => (hh (k e)).trans (hk e)) e₁ (by simp [hh0, hk0])
  have hex : ∀ g : G, ∃ x : H, x • h e₀ = h (g • e₀) := fun g =>
    hq.apply_eq_iff_mem_orbit.1 (by rw [hh, hh, hp.map_smul])
  choose φ hφ using hex
  have hall : ∀ g e, φ g • h e = h (g • e) := fun g => congrFun <|
    hq.isCoveringMap.eq_of_comp_eq ((continuous_const_smul _).comp h.continuous)
      (h.continuous.comp (continuous_const_smul _))
      (funext fun e => by simp [hq.map_smul, hh, hp.map_smul]) e₀ (hφ g)
  have hfreeH := hq.isCancelSMul
  have hfreeG := hp.isCancelSMul
  refine ⟨⟨⟨h, k, hkh, hhk⟩, h.continuous, k.continuous⟩,
    MulEquiv.ofBijective (MonoidHom.mk' φ fun a b => ?_) ⟨fun a b hab => ?_, fun x => ?_⟩,
    hh, fun g e => (hall g e).symm⟩
  · refine IsCancelSMul.right_cancel _ _ (h e₀) ?_
    rw [hφ, mul_smul, mul_smul, hall, hall]
  · have := hall a e₀
    change φ a = φ b at hab
    rw [hab, hall b e₀] at this
    exact IsCancelSMul.right_cancel _ _ e₀ (by simpa [hkh] using (congrArg k this).symm)
  · have hx : p (k (x • h e₀)) = p e₀ := by rw [hk, hq.map_smul, hh]
    obtain ⟨g, hg : g • e₀ = k (x • h e₀)⟩ := hp.apply_eq_iff_mem_orbit.1 hx
    refine ⟨g, IsCancelSMul.right_cancel _ _ (h e₀) ?_⟩
    change φ g • h e₀ = x • h e₀
    rw [hφ, hg, hhk]

/-- Two quotient coverings of one space by a simply connected space have isomorphic groups. -/
theorem nonempty_mulEquiv_of_isQuotientCoveringMap {E X G H : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [Group G]
    [Group H] [MulAction G E] [MulAction H E] {p q : E → X}
    (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q H) : Nonempty (G ≃* H) :=
  let ⟨_, φ, _⟩ := exists_equivariant_homeomorph_of_isQuotientCoveringMap hp hq
  ⟨φ⟩

/-- The integral matrices among the real ones. -/
abbrev realMatrix : SL(2, ℤ) →* SL(2, ℝ) :=
  SpecialLinearGroup.map (Int.castRingHom ℝ)

/-- The deck group of a torus bundle acts on the plane times the line by
`(x, t) ↦ (A ^ n x + v, t + n)`. -/
noncomputable instance Deck.instMulAction (A : SL(2, ℤ)) :
    MulAction (Deck A) ((Fin 2 → ℝ) × ℝ) where
  smul g e := (((realMatrix (A ^ g.deg) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e.1 +
    fun i => (g.vec i : ℝ), e.2 + g.deg)
  one_smul e := by
    change (_ *ᵥ e.1 + _, e.2 + _) = e
    simp only [Deck.deg_one, Deck.vec_one, zpow_zero, map_one, SpecialLinearGroup.coe_one,
      one_mulVec, Pi.zero_apply, Int.cast_zero, add_zero]
    exact Prod.ext (add_zero _) rfl
  mul_smul g h e := by
    change (_ *ᵥ e.1 + _, e.2 + _) = (_ *ᵥ (_ *ᵥ e.1 + _) + _, e.2 + _ + _)
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [mulVec_add, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul, ← zpow_add,
        Deck.deg_mul, add_assoc]
      congr 1
      funext i
      rw [Deck.vec_mul, SpecialLinearGroup.map_apply_coe]
      simp [mulVec, dotProduct, add_comm]
    · simp only [Deck.deg_mul, Int.cast_add]
      ring

/-- Formula for the action of the deck group. -/
theorem Deck.smul_def {A : SL(2, ℤ)} (g : Deck A) (e : (Fin 2 → ℝ) × ℝ) :
    g • e = (((realMatrix (A ^ g.deg) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e.1 +
      fun i => (g.vec i : ℝ), e.2 + g.deg) := rfl

variable {T M : Type*} [TopologicalSpace T] [TopologicalSpace M] {π : (Fin 2 → ℝ) → T}
  {φ : T ≃ₜ T} {A : SL(2, ℤ)} {q : T × ℝ → M}

/-- A homeomorphism covered by a linear map has its powers covered by the powers of that map. -/
theorem zpow_apply_proj
    (hφ : ∀ x, φ (π x) = π (((realMatrix A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x))
    (n : ℤ) (x : Fin 2 → ℝ) : (φ ^ n) (π x) =
      π (((realMatrix (A ^ n) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Homeomorph.mul_apply, hφ, ih, _root_.zpow_add_one, map_mul,
      SpecialLinearGroup.coe_mul, mulVec_mulVec]
  | pred k ih =>
    have hinv : φ⁻¹ (π x) =
        π (((realMatrix A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) := by
      change φ.symm (π x) = _
      rw [Homeomorph.symm_apply_eq, hφ, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul,
        mul_inv_cancel, map_one, SpecialLinearGroup.coe_one, one_mulVec]
    rw [zpow_sub_one, Homeomorph.mul_apply, hinv, ih, zpow_sub_one, map_mul,
      SpecialLinearGroup.coe_mul, mulVec_mulVec]

/-- A torus bundle is covered by the plane times the line with deck group `ℤ² ⋊_A ℤ`. -/
theorem isQuotientCoveringMap_deck (hπ : IsOpenQuotientMap π)
    (hfib : ∀ x y, π x = π y ↔ ∃ v : Fin 2 → ℤ, x = y + fun i => (v i : ℝ))
    (hφ : ∀ x, φ (π x) = π (((realMatrix A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x))
    (hq : MappingTorusB.IsPresentation φ q) :
    IsQuotientCoveringMap (q ∘ Prod.map π id) (Deck A) where
  toIsQuotientMap := (IsOpenQuotientMap.comp ⟨hq.surjective, hq.continuous, hq.isOpenMap⟩
    (hπ.prodMap IsOpenQuotientMap.id)).isQuotientMap
  toContinuousConstSMul := ⟨fun g => by
    simp only [Deck.smul_def]
    exact ((Continuous.matrix_mulVec continuous_const continuous_fst).add
      continuous_const).prodMk (continuous_snd.add continuous_const)⟩
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    simp only [Function.comp_apply, hq.apply_eq_iff, MulAction.mem_orbit_iff]
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := hs.symm
      simp only [MappingTorusB.shift_apply, Prod.ext_iff, Prod.map_fst, Prod.map_snd, id,
        zpow_apply_proj hφ, hfib] at hn
      obtain ⟨⟨v, hv⟩, ht⟩ := hn
      exact ⟨⟨v, n⟩, Prod.ext hv.symm ht.symm⟩
    · rintro ⟨g, rfl⟩
      refine MappingTorusB.SameOrbit.symm ⟨g.deg, ?_⟩
      rw [MappingTorusB.shift_apply, Prod.map_fst, zpow_apply_proj hφ, Deck.smul_def]
      exact Prod.ext ((hfib _ _).2 ⟨g.vec, rfl⟩) rfl
  disjoint e := by
    refine ⟨Metric.ball e (1 / 2), Metric.ball_mem_nhds _ (by norm_num), ?_⟩
    rintro g ⟨_, ⟨a, ha, rfl⟩, hga⟩
    rw [Metric.mem_ball] at ha hga
    have key : dist (g • a) a < 1 := by
      calc dist (g • a) a ≤ dist (g • a) e + dist e a := dist_triangle _ _ _
        _ < 1 := by rw [dist_comm e a]; linarith
    rw [Deck.smul_def, Prod.dist_eq, max_lt_iff] at key
    obtain ⟨h1, h2⟩ := key
    have hn : g.deg = 0 := by
      rw [Real.dist_eq, add_sub_cancel_left, ← Int.cast_abs] at h2
      have : |g.deg| < 1 := by exact_mod_cast h2
      exact Int.abs_lt_one_iff.1 this
    simp only [hn, zpow_zero, map_one, SpecialLinearGroup.coe_one, one_mulVec] at h1
    rw [dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff one_pos] at h1
    refine Deck.ext (funext fun i => ?_) hn
    have h := h1 i
    rw [Real.norm_eq_abs, ← Int.cast_abs] at h
    have : |g.vec i| < 1 := by exact_mod_cast h
    exact Int.abs_lt_one_iff.1 this

/-- **Homeomorphic torus bundles have conjugate monodromies, up to inversion.**  For mapping
tori of the linear automorphisms of two tori by matrices with traces other than two, a
homeomorphism between them makes one matrix conjugate in `GL(2, ℤ)` to the other or to its
inverse. -/
theorem exists_conj_of_homeomorph {T' M' : Type*} [TopologicalSpace T'] [TopologicalSpace M']
    {π' : (Fin 2 → ℝ) → T'} {φ' : T' ≃ₜ T'} {B : SL(2, ℤ)} {q' : T' × ℝ → M'}
    (hπ : IsOpenQuotientMap π)
    (hfib : ∀ x y, π x = π y ↔ ∃ v : Fin 2 → ℤ, x = y + fun i => (v i : ℝ))
    (hφ : ∀ x, φ (π x) = π (((realMatrix A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x))
    (hq : MappingTorusB.IsPresentation φ q)
    (hπ' : IsOpenQuotientMap π')
    (hfib' : ∀ x y, π' x = π' y ↔ ∃ v : Fin 2 → ℤ, x = y + fun i => (v i : ℝ))
    (hφ' : ∀ x, φ' (π' x) = π' (((realMatrix B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x))
    (hq' : MappingTorusB.IsPresentation φ' q')
    (hA : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2)
    (hB : Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2) (e : M ≃ₜ M') :
    ∃ P : GL (Fin 2) ℤ,
      P * SpecialLinearGroup.toGL A * P⁻¹ = SpecialLinearGroup.toGL B ∨
        P * SpecialLinearGroup.toGL A * P⁻¹ = (SpecialLinearGroup.toGL B)⁻¹ := by
  obtain ⟨ψ⟩ := nonempty_mulEquiv_of_isQuotientCoveringMap
    ((isQuotientCoveringMap_deck hπ hfib hφ hq).homeomorph_comp e)
    (isQuotientCoveringMap_deck hπ' hfib' hφ' hq')
  exact Deck.exists_conj_of_mulEquiv hA hB ψ

end TorusBundle
