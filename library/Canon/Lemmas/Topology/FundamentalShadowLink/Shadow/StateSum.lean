/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.LocalRegions
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Weights
import Canon.Lemmas.Topology.FundamentalShadowLink.StateSum

/-!
# The state sum of a shadow from its cells

The state sum of a shadow is written with charts of the simple polyhedron.  It can be computed from
a list of the regions, the edges and the vertices that says which regions meet at each edge and at
each vertex and which regions have a given component of the link on their boundary.

## Main results

* `LinkShadow.gleamedStateSum_eq`: the state sum from the cells.
-/

noncomputable section

open Set QuantumGroup TuraevViro SimplePolyhedron FundamentalShadowLink
open scoped Manifold Real

namespace QuantumGroup

/-- Admissibility of three colours, as a condition on the set of the colours. -/
theorem isAdmissibleColorTriple_iff (r : ℕ) (f : Fin 3 → ℕ) :
    IsAdmissibleColorTriple r (f 0) (f 1) (f 2) ↔ (∀ a, f a ∈ levelColors r ∧ 2 * f a ≤ ∑ b, f b) ∧
      Even (∑ a, f a) ∧ ∑ a, f a ≤ 2 * (r - 2) := by
  simp only [IsAdmissibleColorTriple, Fin.forall_fin_succ, Fin.sum_univ_three, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨⟨⟨h₀, by omega⟩, ⟨h₁, by omega⟩, h₂, by omega⟩, h₆, h₇⟩
  · rintro ⟨⟨⟨h₀, h₃⟩, ⟨h₁, h₄⟩, h₂, h₅⟩, h₆, h₇⟩
    exact ⟨h₀, h₁, h₂, by omega, by omega, by omega, h₆, h₇⟩

/-- Admissibility does not depend on the order of the colours. -/
theorem isAdmissibleColorTriple_comp (r : ℕ) (f : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    IsAdmissibleColorTriple r (f (σ 0)) (f (σ 1)) (f (σ 2)) ↔
      IsAdmissibleColorTriple r (f 0) (f 1) (f 2) := by
  rw [isAdmissibleColorTriple_iff r f]
  refine (isAdmissibleColorTriple_iff r (f ∘ σ)).trans ?_
  rw [show ∑ a, (f ∘ σ) a = ∑ a, f a from Equiv.sum_comp σ f]
  exact and_congr_left' (σ.surjective.forall (p := fun a => f a ∈ levelColors r ∧
    2 * f a ≤ ∑ b, f b)).symm

end QuantumGroup

namespace SimplePolyhedron

variable {X : Type} [TopologicalSpace X] {x : X}

/-- The colours at a point of an edge, up to their order. -/
theorem exists_localColors_edge {e : OpenPartialHomeomorph X LocalModel.edge.carrier}
    (he : IsChartAt e x) {R : Fin 3 → Region X} (hR : ∀ k, IsRegionNear e (wing k) (R k))
    (c : Region X → ℕ) :
    ∃ σ : Equiv.Perm (Fin 3), localColors .edge x wing c = fun k => c (R (σ k)) := by
  have h : ∃ f : Fin 3 → ℕ, ∃ e : OpenPartialHomeomorph X LocalModel.edge.carrier, IsChartAt e x ∧
      ∀ i, ∃ R, IsRegionNear e (wing i) R ∧ c R = f i :=
    ⟨fun k => c (R k), e, he, fun k => ⟨R k, hR k, rfl⟩⟩
  obtain ⟨e', he', h'⟩ := h.choose_spec
  obtain ⟨σ, hσ⟩ := exists_perm_edge he' he
  refine ⟨σ, funext fun k => ?_⟩
  obtain ⟨R', hR', hc⟩ := h' k
  rw [localColors, dif_pos h, ← hc, eq_of_isRegionNear ((hσ k R').1 hR') (hR (σ k))]

/-- The weight at a vertex, from the regions in one chart. -/
theorem vertexWeight_localColors (q : ℂˣ) {e : OpenPartialHomeomorph X LocalModel.vertex.carrier}
    (he : IsChartAt e x) {R : Fin 6 → Region X}
    (hR : ∀ i j, i ≠ j → IsRegionNear e (tetVertex i + tetVertex j) (R (strandBetween i j)))
    (c : Region X → ℕ) :
    LinkShadow.vertexWeight q (localColors .vertex x
      (fun s => Sym2.lift ⟨fun i j => tetVertex i + tetVertex j, fun _ _ => add_comm _ _⟩ s.1) c) =
      tetrahedralCoefficient q (c (R 0)) (c (R 1)) (c (R 2)) (c (R 3)) (c (R 4)) (c (R 5)) := by
  let f : TetrahedronEdge → ℕ := fun s =>
    c (R (Sym2.lift ⟨strandBetween, strandBetween_comm⟩ s.1))
  let p : Equiv.Perm (Fin 4) → TetrahedronEdge → TetrahedronEdge := fun σ s =>
    ⟨s.1.map σ, fun h => s.2 ((Sym2.isDiag_map σ.injective).1 h)⟩
  have h : ∃ f : TetrahedronEdge → ℕ, ∃ e : OpenPartialHomeomorph X LocalModel.vertex.carrier,
      IsChartAt e x ∧ ∀ s : TetrahedronEdge, ∃ R, IsRegionNear e (Sym2.lift
        ⟨fun i j => tetVertex i + tetVertex j, fun _ _ => add_comm _ _⟩ s.1) R ∧ c R = f s := by
    refine ⟨f, e, he, fun ⟨s, hs⟩ => ?_⟩
    induction s with | h i j => exact ⟨_, hR i j hs, rfl⟩
  obtain ⟨e', he', h'⟩ := h.choose_spec
  obtain ⟨σ, hσ⟩ := exists_perm_vertex he' he
  have hf : localColors .vertex x (fun s : TetrahedronEdge => Sym2.lift
      ⟨fun i j => tetVertex i + tetVertex j, fun _ _ => add_comm _ _⟩ s.1) c = f ∘ p σ := by
    refine funext fun s => ?_
    obtain ⟨R', hR', hc⟩ := h' s
    rw [localColors, dif_pos h, ← hc]
    obtain ⟨s, hs⟩ := s
    induction s with
    | h i j => exact congrArg c (eq_of_isRegionNear ((hσ i j hs R').1 hR')
        (hR _ _ (σ.injective.ne hs)))
  rw [hf, LinkShadow.vertexWeight_comp q f σ fun _ => rfl,
    ← LinkShadow.vertexWeight_comp q f Fin.revPerm (p := p Fin.revPerm) fun _ => rfl]
  rfl

end SimplePolyhedron

namespace LinkShadow

variable {N : Type} [TopologicalSpace N] {L : Set N} (S : LinkShadow N L) {V E R : Type}
  {adjoins : R → ConnectedComponents L → Prop} {wings : V → Fin 6 → R} {sides : E → Fin 3 → R}
  (ρ : R ≃ Region S.P) (ε : E ≃ ConnectedComponents (pointsOf S.P .edge))
  (ν : V ≃ pointsOf S.P .vertex)
  (hE : ∀ x : pointsOf S.P .edge, ∃ d : OpenPartialHomeomorph S.P LocalModel.edge.carrier,
    IsChartAt d x.1 ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ k,
      IsRegionNear d (wing k) (ρ (sides (ε.symm (ConnectedComponents.mk x)) (σ k))))

include hE

/-- The admissible states, from the cells. -/
theorem isAdmissibleState_iff
    (hB : ∀ (x : S.P) (n : L), (S.boundaryEquiv n : S.W) = x →
      ∀ d : OpenPartialHomeomorph S.P LocalModel.boundaryPlane.carrier, IsChartAt d x → ∀ Y,
        IsRegionNear d (wing 0) (ρ Y) ↔ adjoins Y (ConnectedComponents.mk n))
    (b : ConnectedComponents L → ℕ) (r : ℕ) (c : Region S.P → ℕ) :
    S.IsAdmissibleState b r c ↔ ShadowSum.IsLevelState adjoins sides r b (c ∘ ρ) := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun Y => h₁ _, fun Y l hl => ?_, fun e => ?_⟩
    · obtain ⟨n, rfl⟩ := ConnectedComponents.surjective_coe l
      have hn : (S.boundaryEquiv n : S.W) ∈ S.P ∩ (𝓡∂ 4).boundary S.W := by
        rw [S.inter_boundary]
        exact ⟨_, ⟨_, n.2, rfl⟩, rfl⟩
      obtain ⟨d, hd⟩ | hx := (S.mem_boundary_iff ⟨_, hn.1⟩).1 hn.2
      · exact h₃ _ d _ n hd ((hB _ n rfl d hd Y).2 hl) rfl
      · rw [S.boundaryEdge_eq_empty] at hx
        exact hx.elim
    · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (ε e)
      obtain ⟨d, hd, σ, hσ⟩ := hE x
      rw [show ConnectedComponents.mk x = ε e from hx, ε.symm_apply_apply] at hσ
      exact (isAdmissibleColorTriple_comp r (fun k => c (ρ (sides e k))) σ).1 (h₂ _ d _ hd hσ)
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun Y => ?_, fun x e Q he hQ => ?_, fun x d Y n hd hY hx => ?_⟩
    · simpa using h₁ (ρ.symm Y)
    · obtain ⟨d, hd, σ, hσ⟩ := hE ⟨x, e, he⟩
      obtain ⟨τ, hτ⟩ := exists_perm_edge he hd
      have h : ∀ k, Q k = _ := fun k => eq_of_isRegionNear ((hτ k _).1 (hQ k)) (hσ (τ k))
      rw [h 0, h 1, h 2]
      exact (isAdmissibleColorTriple_comp r (fun k => c (ρ (sides _ k))) (τ.trans σ)).2 (h₃ _)
    · have := h₂ (ρ.symm Y) (ConnectedComponents.mk n) ((hB x n hx d hd _).1 (by simpa using hY))
      simpa using this

variable (hV : ∀ v, ∃ d : OpenPartialHomeomorph S.P LocalModel.vertex.carrier,
    IsChartAt d (ν v).1 ∧ ∀ i j, i ≠ j →
      IsRegionNear d (tetVertex i + tetVertex j) (ρ (wings v (strandBetween i j))))
  {χ : R → ℤ} {χ' : E → ℤ}
  (hχ : ∀ Y, eulerChar (ConnectedComponents.mk ⁻¹' {ρ Y} : Set (pointsOf S.P .plane)) = χ Y)
  (hχ' : ∀ e, eulerChar (ConnectedComponents.mk ⁻¹' {ε e} : Set (pointsOf S.P .edge)) = χ' e)

include hV hχ hχ'

/-- The weight of a state, from the cells. -/
theorem stateWeight_eq (gl : Region S.P → ℤ) (u : ℂˣ) (c : Region S.P → ℕ) :
    S.stateWeight gl u c =
      ShadowSum.stateWeight wings sides χ χ' (fun Y => gl (ρ Y)) u (c ∘ ρ) := by
  rw [stateWeight, mul_right_comm, ShadowSum.stateWeight]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [← finprod_comp_equiv ρ]
    exact finprod_congr fun Y => by rw [hχ, Function.comp_apply]
  · rw [← finprod_subtype_eq_finprod_cond, ← finprod_comp_equiv ν]
    refine finprod_congr fun v => ?_
    obtain ⟨d, hd, h⟩ := hV v
    rw [tet_sq]
    exact vertexWeight_localColors _ hd (R := fun k => ρ (wings v k)) h c
  · rw [← finprod_comp_equiv ε]
    refine finprod_congr fun e => ?_
    obtain ⟨d, hd, σ, hσ⟩ := hE (ConnectedComponents.surjective_coe (ε e)).choose
    rw [show ConnectedComponents.mk _ = ε e from
      (ConnectedComponents.surjective_coe (ε e)).choose_spec, ε.symm_apply_apply] at hσ
    obtain ⟨τ, hτ⟩ := exists_localColors_edge hd hσ c
    rw [theta_sq, hτ, hχ']
    exact congrArg (· ^ _) (trihedralCoefficient_comp _ (fun k => c (ρ (sides e k))) (τ.trans σ))

/-- **The state sum of a shadow from its cells**: `ρ`, `ε` and `ν` list the regions, the edges and
the vertices, `hE` and `hV` say which regions meet at each edge and at each vertex, and `hB` which
regions have a component of the link on their boundary. -/
theorem gleamedStateSum_eq
    (hB : ∀ (x : S.P) (n : L), (S.boundaryEquiv n : S.W) = x →
      ∀ d : OpenPartialHomeomorph S.P LocalModel.boundaryPlane.carrier, IsChartAt d x → ∀ Y,
        IsRegionNear d (wing 0) (ρ Y) ↔ adjoins Y (ConnectedComponents.mk n))
    (gl : Region S.P → ℤ) (b : ConnectedComponents L → ℕ) (r : ℕ) :
    S.gleamedStateSum gl b r = ∑ᶠ s ∈ {s | ShadowSum.IsLevelState adjoins sides r b s},
      ShadowSum.stateWeight wings sides χ χ' (fun Y => gl (ρ Y))
        (Units.mk0 (Complex.exp (π * Complex.I / (4 * r))) (Complex.exp_ne_zero _)) s := by
  refine finsum_mem_eq_of_bijOn (fun c => c ∘ ρ) ⟨fun c hc => ?_, fun c _ c' _ h => ?_,
    fun s hs => ⟨s ∘ ρ.symm, ?_, ?_⟩⟩ fun c _ => S.stateWeight_eq ρ ε ν hE hV hχ hχ' gl _ c
  · exact (S.isAdmissibleState_iff ρ ε hE hB b r c).1 hc
  · exact ρ.surjective.injective_comp_right h
  · refine (S.isAdmissibleState_iff ρ ε hE hB b r _).2 ?_
    rwa [Function.comp_assoc, ρ.symm_comp_self]
  · exact funext fun Y => congrArg s (ρ.symm_apply_apply Y)

end LinkShadow
