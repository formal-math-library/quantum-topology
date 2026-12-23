/-
Lattice vertices pass the test of lattice vertices.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeKind
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeModelStandard
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel

/-!
# Completeness of the test of lattice vertices

A vertex of a code that is not small and has no fibre, with the lattice data of a lattice model,
even ends, mirrors that are odd involutions and every odd involution listed, has a passing
certificate.  A renumbered model hands
these data to the vertex, so the lattice vertices of a modelled code pass.

## Main results

* `LowDimensionalTopology.Refuter.exists_latticeKindTest`.
* `LowDimensionalTopology.Refuter.IsModelledCode.exists_latticeKindTest`.
-/

open Hyperbolic LowDimensionalTopology.GraphSystems
open NormalSurfaces.Conjugacy (GenWord)

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {c : PieceCode} {χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}

/-- **A lattice vertex passes the test.** -/
theorem exists_latticeKindTest (hχ : IsCodeParity c χc) (hm : c.1.HasMarks m)
    {v : Fin c.1.toGraphCode.numVertices} (hs : c.isSmall v = false) (hf : (c.kind v).2.1 = none)
    (hX : IsLatticeModel (c.markedVertex χc m v))
    (htf : ∀ g, (c.markedVertex χc m v).parity g = 1 → IsOfFinOrder g → g = 1)
    (hev : ∀ e ∈ (c.markedVertex χc m v).ends,
      IsEvenEnd (c.markedVertex χc m v).parity ((c.markedVertex χc m v).mark e))
    (hall : ∀ g, g * g = 1 → (c.markedVertex χc m v).parity g ≠ 1 →
      ∃ j ∈ (c.markedVertex χc m v).mirrors, IsConj g ((c.markedVertex χc m v).mirror j))
    (hinv : ∀ j ∈ (c.markedVertex χc m v).mirrors,
      (c.markedVertex χc m v).mirror j * (c.markedVertex χc m v).mirror j = 1 ∧
        (c.markedVertex χc m v).parity ((c.markedVertex χc m v).mirror j) ≠ 1) :
    ∃ κ, latticeKindTest c v κ = true := by
  obtain ⟨hfin, k, D, σ, hD, htrans, hmarks⟩ := hX
  obtain ⟨C, hC⟩ := Exact.exists_latticeVertexTest (isCodedVertex_markedVertex hm v)
    (parity_eq_one_iff hχ v) (fun g hg => htf g hg) hD htrans hmarks
    (fun e he => by
      have h1 := hev e he
      rcases hf' : (c.markedVertex χc m v).mark e with f | f <;> rw [hf'] at h1 <;> exact h1)
    hall hinv
  exact ⟨C, latticeKindTest_iff.2 ⟨hs, hf, hC⟩⟩

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {M : ∀ x, VertexModel T χ x} {small klein : Set X}
  {Ψ : listedGroup c.1.toGraphCode.presentation ≃* O}
  {pos : Fin c.1.toGraphCode.numVertices → X}

/-- Lattice data of a model pass to a renumbering of it in equal presentations. -/
theorem isLatticeModel_of_isRenumbering {P Q : Presentation} (hPQ : P = Q)
    {Z : MarkedVertex (listedGroup P)} {Y : MarkedVertex (listedGroup Q)}
    {ψ : listedGroup P ≃* listedGroup Q} (hψ : ∀ w, ψ (listedVal P w) = listedVal Q w)
    {σ τ : ℕ → ℕ} (h : Z.IsRenumbering Y ψ σ τ) (hnd : Y.ends.Nodup) (hY : IsLatticeModel Y)
    (hev : ∀ e ∈ Y.ends, IsEvenEnd Y.parity (Y.mark e))
    (htf : ∀ g, Y.parity g = 1 → IsOfFinOrder g → g = 1)
    (hall : ∀ g, g * g = 1 → Y.parity g ≠ 1 → ∃ j ∈ Y.mirrors, IsConj g (Y.mirror j))
    (hinv : ∀ j ∈ Y.mirrors, Y.mirror j * Y.mirror j = 1 ∧ Y.parity (Y.mirror j) ≠ 1) :
    IsLatticeModel Z ∧ (∀ g, Z.parity g = 1 → IsOfFinOrder g → g = 1) ∧
      (∀ e ∈ Z.ends, IsEvenEnd Z.parity (Z.mark e)) ∧
      (∀ g, g * g = 1 → Z.parity g ≠ 1 → ∃ j ∈ Z.mirrors, IsConj g (Z.mirror j)) ∧
      ∀ j ∈ Z.mirrors, Z.mirror j * Z.mirror j = 1 ∧ Z.parity (Z.mirror j) ≠ 1 := by
  subst hPQ
  obtain rfl : ψ = MulEquiv.refl _ := MulEquiv.ext fun g => by
    obtain ⟨w, rfl⟩ := exists_listedVal_eq g
    exact hψ w
  have hpar : Z.parity = Y.parity := MonoidHom.ext fun g => (h.parity_eq g).symm
  have hinj : ∀ e ∈ Z.ends, ∀ e' ∈ Z.ends, σ e = σ e' → e = e' :=
    fun e he e' he' => List.inj_on_of_nodup_map (h.ends_eq ▸ hnd) he he'
  have hmem : ∀ e ∈ Z.ends, σ e ∈ Y.ends := fun e he => h.ends_eq ▸ List.mem_map_of_mem he
  have hmark : ∀ e ∈ Z.ends, Y.mark (σ e) = Z.mark e := fun e he => by
    rw [h.mark_eq e he]
    rcases Z.mark e with f | f <;> rfl
  obtain ⟨hfin, k, D, ρ, hD, htrans, hmarks⟩ := hY
  refine ⟨?_, fun g hg => htf g (hpar ▸ hg), fun e he => ?_, fun g hg hodd => ?_, fun i hi => ?_⟩
  · rw [IsLatticeModel, hpar]
    refine ⟨hfin, k, D, ρ, hD, htrans, ⟨fun e he => ?_, fun e he => ?_,
      fun e he e' he' x hx => hinj e he e' he' (hmarks.inj _ (hmem e he) _ (hmem e' he') x ?_),
      fun j => ?_⟩⟩
    · rw [← hmark e he]
      exact hmarks.injective _ (hmem e he)
    · rw [← hmark e he]
      exact hmarks.exists_cusp _ (hmem e he)
    · rwa [hmark e he, hmark e' he']
    · obtain ⟨e₀, he₀, x, hx⟩ := hmarks.surj j
      rw [← h.ends_eq] at he₀
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 he₀
      exact ⟨e, he, x, by rwa [← hmark e he]⟩
  · rw [hpar, ← hmark e he]
    exact hev _ (hmem e he)
  · rw [hpar] at hodd
    obtain ⟨j, hj, hconj⟩ := hall g hg hodd
    rw [← h.mirrors_eq] at hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact ⟨i, hi, by rwa [h.mirror_eq i hi] at hconj⟩
  · have hY' := hinv (τ i) (h.mirrors_eq ▸ List.mem_map_of_mem hi)
    rw [h.mirror_eq i hi] at hY'
    rwa [hpar]

/-- **A vertex of a modelled code at a lattice model passes the test.** -/
theorem IsModelledCode.exists_latticeKindTest (h : IsModelledCode M small klein c χc m Ψ pos)
    {v : Fin c.1.toGraphCode.numVertices} (hv : pos v ∉ small) (hfib : (M (pos v)).vertex.fibre = 1)
    (hY : IsLatticeModel (M (pos v)).vertex)
    (hev : ∀ e ∈ (M (pos v)).vertex.ends,
      IsEvenEnd (M (pos v)).vertex.parity ((M (pos v)).vertex.mark e))
    (htf : ∀ g, (M (pos v)).vertex.parity g = 1 → IsOfFinOrder g → g = 1)
    (hall : ∀ g, g * g = 1 → (M (pos v)).vertex.parity g ≠ 1 →
      ∃ j ∈ (M (pos v)).vertex.mirrors, IsConj g ((M (pos v)).vertex.mirror j))
    (hinv : ∀ j ∈ (M (pos v)).vertex.mirrors,
      (M (pos v)).vertex.mirror j * (M (pos v)).vertex.mirror j = 1 ∧
        (M (pos v)).vertex.parity ((M (pos v)).vertex.mirror j) ≠ 1) :
    ∃ κ, latticeKindTest c v κ = true := by
  obtain ⟨ψ, σ, τ, k, hψ, hren, -, -⟩ := h.exists_renumbering v
  obtain ⟨hX, htf', hev', hall', hinv'⟩ := isLatticeModel_of_isRenumbering (h.vertex_eq v)
    hψ hren (M (pos v)).nodup hY hev htf hall hinv
  exact Refuter.exists_latticeKindTest h.isCodeParity h.hasMarks
    (Bool.not_eq_true _ ▸ mt (h.isSmall_iff v).1 hv) (h.fibre_none v hfib) hX htf' hev' hall' hinv'

end LowDimensionalTopology.Refuter
