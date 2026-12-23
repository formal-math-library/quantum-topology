import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LogTubeLift
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris

/-!
# The turns of one-chains in a collar

A map into a space in which the collar of a shifted tube is closed gives an additive pair of
integers on one-chains, zero on boundaries, which on a loop is its translation of the lattice.

## Main definitions

* `Canon.ShiftedTube.turnsBetween`.

## Main results

* `Canon.ShiftedTube.exists_turnsHom`.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

namespace ShiftedTube

/-- The periods entered from a point of the coordinates to a second one. -/
def turnsBetween (p q : ℝ × ℝ × ℝ) : ℤ × ℤ :=
  (⌊q.1⌋ - ⌊p.1⌋, ⌊q.2.1 / (2 * Real.pi)⌋ - ⌊p.2.1 / (2 * Real.pi)⌋)

theorem turnsBetween_add (p q : ℝ × ℝ × ℝ) (n m : ℤ) :
    turnsBetween (p + ((n : ℝ), 2 * Real.pi * m, 0)) (q + ((n : ℝ), 2 * Real.pi * m, 0)) =
      turnsBetween p q := by
  have h : ∀ x : ℝ, (x + 2 * Real.pi * m) / (2 * Real.pi) = x / (2 * Real.pi) + m := fun x => by
    field_simp
  simp [turnsBetween, h]

theorem turnsBetween_translate (p : ℝ × ℝ × ℝ) (n m : ℤ) :
    turnsBetween p (p + ((n : ℝ), 2 * Real.pi * m, 0)) = (n, m) := by
  have h : (p.2.1 + 2 * Real.pi * m) / (2 * Real.pi) = p.2.1 / (2 * Real.pi) + m := by field_simp
  simp [turnsBetween, h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (S : ShiftedTube M)

theorem isOpen_collar : IsOpen S.collar :=
  (IsLocalDiffeomorph.isLocalHomeomorph S.isLocalDiffeomorphAt_logTube).isOpenMap _
    isOpen_logDomain

variable {X : Type} [TopologicalSpace X]

/-- A map into a space in which the collar is closed has turns on one-chains, zero on boundaries,
which on a simplex are those between the ends of a lift. -/
theorem exists_turnsHom (f : C(X, M)) (hclosed : IsClosed (f ⁻¹' S.collar)) :
    ∃ Φ : singularChains X 1 →+ ℤ × ℤ, (∀ d, Φ (singularBoundary X 1 d) = 0) ∧
      ∀ (σ : SingularSimplex X 1) (Γ : stdSimplex ℝ (Fin 2) → ℝ × ℝ × ℝ), Continuous Γ →
        (∀ t, Γ t ∈ logDomain ∧ S.logTube (Γ t) = f (σ t)) →
        Φ σ.toChain = turnsBetween (Γ (stdSimplex.vertex 0)) (Γ (stdSimplex.vertex 1)) := by
  classical
  let Lifts : SingularSimplex X 1 → (stdSimplex ℝ (Fin 2) → ℝ × ℝ × ℝ) → Prop := fun σ Γ =>
    Continuous Γ ∧ ∀ t, Γ t ∈ logDomain ∧ S.logTube (Γ t) = f (σ t)
  let Φ₀ : SingularSimplex X 1 → ℤ × ℤ := fun σ => if h : ∃ Γ, Lifts σ Γ then
    turnsBetween (h.choose (stdSimplex.vertex 0)) (h.choose (stdSimplex.vertex 1)) else 0
  have : ∀ k, PathConnectedSpace (stdSimplex ℝ (Fin (k + 1))) := fun k =>
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_stdSimplex ℝ (Fin (k + 1))).isPathConnected ⟨_, single_mem_stdSimplex ℝ 0⟩)
  have hΦ₀ : ∀ {σ Γ}, Lifts σ Γ →
      Φ₀ σ = turnsBetween (Γ (stdSimplex.vertex 0)) (Γ (stdSimplex.vertex 1)) := by
    intro σ Γ hΓ
    have hex : ∃ Γ, Lifts σ Γ := ⟨Γ, hΓ⟩
    simp only [Φ₀, dif_pos hex]
    obtain ⟨n, m, e⟩ := S.exists_eq_add_lattice hΓ.1 hex.choose_spec.1 (fun t => (hΓ.2 t).1)
      (fun t => (hex.choose_spec.2 t).1) fun t => (hΓ.2 t).2.trans (hex.choose_spec.2 t).2.symm
    rw [e, e, turnsBetween_add]
  refine ⟨evalChain Φ₀, ?_, fun σ Γ hΓ hlift => by rw [evalChain_toChain, hΦ₀ ⟨hΓ, hlift⟩]⟩
  refine DFunLike.congr_fun (singularChains_addHom_ext (g := 0)
    (f := (evalChain Φ₀).comp (singularBoundary X 1)) fun τ => ?_)
  have hs : ((fun t => f (τ t)) ⁻¹' S.collar) = ∅ ∨ ((fun t => f (τ t)) ⁻¹' S.collar) = univ :=
    isClopen_iff.1 ⟨hclosed.preimage τ.continuous,
      (S.isOpen_collar.preimage f.continuous).preimage τ.continuous⟩
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, singularBoundary_toChain,
    map_sum, map_zsmul, evalChain_toChain]
  rcases hs with hs | hs
  · have h0 : ∀ i : Fin 3, Φ₀ (τ.face i) = 0 := fun i => dif_neg fun ⟨Γ, _, hΓ⟩ => by
      have hmem : f (τ.face i (stdSimplex.vertex 0)) ∈ S.collar :=
        ⟨_, (hΓ (stdSimplex.vertex 0)).1, (hΓ (stdSimplex.vertex 0)).2⟩
      exact eq_empty_iff_forall_notMem.1 hs _ hmem
    exact Finset.sum_eq_zero fun i _ => by rw [h0 i, smul_zero]
  · have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
      (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
    have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 3)) :=
      (convex_stdSimplex ℝ (Fin 3)).locallyPathConnectedSpace
    obtain ⟨Γ, hΓ, hlift⟩ := S.exists_lift (f.continuous.comp τ.continuous)
      fun t => eq_univ_iff_forall.1 hs t
    have hface : ∀ i : Fin 3, Φ₀ (τ.face i) = turnsBetween
        (Γ (stdSimplex.vertex (i.succAbove 0))) (Γ (stdSimplex.vertex (i.succAbove 1))) :=
      fun i => by
      rw [hΦ₀ (Γ := fun t => Γ (stdSimplex.map i.succAbove t))
        ⟨hΓ.comp (stdSimplex.continuous_map _), fun t => hlift _⟩]
      simp [stdSimplex.map_vertex]
    change ∑ i : Fin 3, _ = _
    simp [Fin.sum_univ_three, hface, turnsBetween, Fin.succAbove, Prod.ext_iff]

/-- On a loop with a lift the turns are its translation. -/
theorem turnsHom_pathSimplex {f : C(X, M)} {Φ : singularChains X 1 →+ ℤ × ℤ}
    (hΦ : ∀ (σ : SingularSimplex X 1) (Γ : stdSimplex ℝ (Fin 2) → ℝ × ℝ × ℝ), Continuous Γ →
      (∀ t, Γ t ∈ logDomain ∧ S.logTube (Γ t) = f (σ t)) →
      Φ σ.toChain = turnsBetween (Γ (stdSimplex.vertex 0)) (Γ (stdSimplex.vertex 1)))
    (γ : C(unitInterval, X)) {Γ : ℝ → ℝ × ℝ × ℝ} (hΓ : Continuous Γ)
    (hlift : ∀ t : unitInterval, Γ t ∈ logDomain ∧ S.logTube (Γ t) = f (γ t)) {n m : ℤ}
    (hone : Γ 1 = Γ 0 + ((n : ℝ), 2 * Real.pi * m, 0)) :
    Φ (pathSimplex γ).toChain = (n, m) := by
  rw [hΦ (pathSimplex γ) (fun t => Γ (t 1))
    (hΓ.comp ((continuous_apply 1).comp continuous_subtype_val))
    fun t => hlift ⟨t 1, stdSimplex.zero_le t 1, stdSimplex.le_one t 1⟩]
  simp [hone, turnsBetween_translate]

end ShiftedTube

end Canon

end
