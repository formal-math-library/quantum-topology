/-
A covered cone is developed onto the complex of orbits.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.DevelopedMarks
import Canon.Lemmas.LowDimensionalTopology.Tower.DevelopedWeights

/-!
# The developed slice of a straight cover

The slice at time one of a cone covered by straight simplices, with its cusps and its equivariant
marks, is developed: the closed cell of an element is compact, as it is bounded and closed under
limits.  The complex of orbits has boundedly many vertices, and a simplex has at most as many
vertices as the dimension of the space, as the marks of a chain are linearly independent.

## Main results

* `LowDimensionalTopology.Tower.IsStraightCover.isCompact_cell`: the closed cell of an element is compact.
* `LowDimensionalTopology.Tower.IsStraightCover.exists_isDeveloped`: the slice is developed.
* `LowDimensionalTopology.Tower.IsStraightCover.card_chainOrbit_le`: the number of vertices.
* `LowDimensionalTopology.Tower.IsDeveloped.card_le_finrank_of_mem_faces`: the size of a simplex.
-/

open Set Filter Pointwise
open scoped Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future : Set V} {t : ℕ}
  {z : Fin t → Fin 4 → V} {P : Fin t → Finset (Fin 4)} {g₀ : Fin t → G}

namespace IsStraightCover

variable (hS : IsLabelSpace ρ B τ future) (hC : IsStraightCover ρ B future z P g₀)
include hS hC

/-- **The closed cell of an element is compact.** -/
theorem isCompact_cell {o : V} (ho : o ∈ future) (ho1 : (1 : G) ∈ labels B o) (g : G) :
    IsCompact {x ∈ developedSlice ρ τ future z P | g ∈ labels B x} := by
  have hgo : g ∈ labels B (ρ g o) := by
    rw [hS.labels_map]
    exact ⟨1, ho1, mul_one g⟩
  have heq : {x ∈ developedSlice ρ τ future z P | g ∈ labels B x} =
      closure {u | τ u = 1 ∧ u ∈ future ∧ g ∈ labels B u} :=
    Subset.antisymm
      (fun x hx => hC.mem_closure_of_mem_labels hS (hS.map_future g o ho) hgo hx.1 hx.2)
      fun x hx => hC.mem_developedSlice_of_limit hS hx
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨D, -, hD⟩ := hS.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded (heq ▸ isClosed_closure)
    ((Metric.isBounded_closedBall (x := (0 : V)) (r := D)).subset fun x hx => ?_)
  have := hD x (hC.mem_closure hS hx.1)
  rw [hx.1.1, abs_one, mul_one] at this
  simpa using this

/-- **The slice of a straight cover is developed.** -/
theorem exists_isDeveloped (htf : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g) {o : V} (ho : o ∈ future)
    (ho1 : (1 : G) ∈ labels B o) :
    ∃ q, IsDeveloped ρ B τ future (developedSlice ρ τ future z P) q := by
  obtain ⟨q, hq, hcell⟩ := hC.exists_marks hS htf ho ho1
  refine ⟨q, ⟨hS, fun x hx => hx.1, fun x hx h1 => ⟨h1, .inl hx⟩, fun x hx => hC.mem_closure hS hx,
    fun x hx hxf => fun h => hxf (hC.mem_future_of_finite hS hx h),
    fun g x hx => (hC.map_mem hS hx g).2, hC.isLabelFamily hS htf ho ho1, hcell, ?_, ?_,
    hC.isCompact_cell hS ho ho1⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hq x hx).1
  · rintro g _ ⟨x, hx, rfl⟩
    exact (hq x hx).2.2.2 g

omit [FiniteDimensional ℝ V] in
/-- **The number of vertices** of the complex of orbits. -/
theorem card_chainOrbit_le (htf : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g) {o : V} (ho : o ∈ future)
    (ho1 : (1 : G) ∈ labels B o) {N : ℕ} (F : Fin t → Finset G) (hN : ∀ k, (F k).card ≤ N)
    (hF : ∀ k, nearElements B (z k) (P k) (g₀ k) ⊆ F k) :
    Finite (ChainOrbit (labels B '' developedSlice ρ τ future z P)) ∧
      Nat.card (ChainOrbit (labels B '' developedSlice ρ τ future z P)) ≤
        2 ^ (t * 2 ^ N * (N + 4)) :=
  have hL := hC.isLabelFamily hS htf ho ho1
  ⟨hL.finite_chainOrbit, hL.card_chainOrbit_le.trans
    (Nat.pow_le_pow_right two_pos (hC.finite_labels_one hS ho ho1 F hN hF).2)⟩

end IsStraightCover

namespace IsDeveloped

variable {C : Set V} {q : Set G → V} (h : IsDeveloped ρ B τ future C q)
include h

/-- A chain has at most as many labels as the dimension. -/
theorem card_le_finrank (c : LabelChain (labels B '' C)) :
    c.1.card ≤ Module.finrank ℝ V := by
  classical
  set p : (Set G)ᵒᵈ → V := fun A => (τ (q (OrderDual.ofDual A)))⁻¹ • q (OrderDual.ofDual A)
  let T : Finset (Set G)ᵒᵈ := c.1.map OrderDual.toDual.toEmbedding
  have hT : (T : Set (Set G)ᵒᵈ) ⊆ (fun x => OrderDual.toDual (labels B x)) '' C := by
    intro A hA
    obtain ⟨A, hA', rfl⟩ := Finset.mem_map.1 hA
    obtain ⟨x, hx, rfl⟩ := c.2.2.1 hA'
    exact ⟨x, hx, rfl⟩
  have hchain : IsChain (· ≤ ·) (T : Set (Set G)ᵒᵈ) := by
    intro A hA A' hA' hne
    obtain ⟨A, hA₁, rfl⟩ := Finset.mem_map.1 hA
    obtain ⟨A', hA₂, rfl⟩ := Finset.mem_map.1 hA'
    exact (c.2.2.2.total (Finset.mem_coe.2 hA₁) (Finset.mem_coe.2 hA₂)).symm
  have hli : LinearIndependent ℝ fun A : T => (p A, (1 : ℝ)) :=
    h.labelling.linearIndepOn_mark hT hchain
  have hlift : ∀ A : T, ((LinearMap.id : V →ₗ[ℝ] V).prod τ.toLinearMap) (p A) = (p A, 1) := by
    rintro ⟨A, hA⟩
    obtain ⟨x, hx, rfl⟩ := hT hA
    simp [p, (h.mark_pos _ (mem_image_of_mem _ hx)).ne']
  have : LinearIndependent ℝ fun A : T => p A := by
    refine LinearIndependent.of_comp ((LinearMap.id : V →ₗ[ℝ] V).prod τ.toLinearMap) ?_
    rwa [show (⇑((LinearMap.id : V →ₗ[ℝ] V).prod τ.toLinearMap) ∘ fun A : T => p A) =
      fun A : T => (p A, (1 : ℝ)) from funext hlift]
  simpa [T] using this.fintype_card_le_finrank

/-- **The size of a simplex** of the complex of orbits. -/
theorem card_le_finrank_of_mem_faces {s : Finset (ChainOrbit (labels B '' C))}
    (hs : s ∈ (chainComplex (labels B '' C)).faces) : s.card ≤ Module.finrank ℝ V := by
  obtain ⟨-, D, hD, hsD⟩ := hs
  have : ∀ v : s, ∃ c ∈ D, LabelChain.orbit c = v.1 := fun v => hsD.subset (Finset.mem_coe.2 v.2)
  choose c hc hcv using this
  calc s.card = (Finset.univ : Finset s).card := by rw [Finset.card_univ, Fintype.card_coe]
    _ ≤ (Finset.Icc 1 (Module.finrank ℝ V)).card :=
        Finset.card_le_card_of_injOn (fun v => (c v).1.card)
          (fun v _ => Finset.mem_Icc.2 ⟨(c v).2.1.card_pos, h.card_le_finrank _⟩)
          fun v _ w _ he => by
            have hvw : c v = c w := by
              rcases hD.total (hc v) (hc w) with hle | hle
              · exact Subtype.ext (Finset.eq_of_subset_of_card_le hle he.ge)
              · exact Subtype.ext (Finset.eq_of_subset_of_card_le hle he.le).symm
            exact Subtype.ext (by rw [← hcv v, hvw, hcv w])
    _ = Module.finrank ℝ V := by simp

end IsDeveloped

end LowDimensionalTopology.Tower
