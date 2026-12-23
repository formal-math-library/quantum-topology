/-
Lemmas on the modular groupoid: the symmetries of the Farey set on the ideal triangulations.
-/
import Canon.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.FareySet.FlipUnique
import Canon.Lemmas.FareySet.FlipCommute

/-!
# The mapping classes on ideal triangulations

The symmetries of the Farey set carry diagonal exchanges to diagonal exchanges, all ideal
triangulations of a surface are fixed by the same symmetries, and the elements of the fundamental
group act on the cusps by symmetries that fix every triangulation.  The objects of the modular
groupoid are the orbits of this action.

## Main results

* `FareySet.IdealTriangulation.IsFlip.smul`, `FareySet.IdealTriangulation.smul_eq_iff_smul_eq`:
  symmetries, diagonal exchanges and the symmetries that fix a triangulation.
* `FareySet.IdealTriangulation.modularClass_eq_iff`: two triangulations have the same type
  exactly when a symmetry carries one to the other.
* `FareySet.smulPerm`, `FareySet.IdealTriangulation.smulPerm_smul`: the fundamental group acts
  trivially on the triangulations.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-! ### Symmetries, indices and diagonal exchanges -/

namespace IdealTriangulation

variable {T T' : IdealTriangulation G p cusp ι}

/-- Re-indexing commutes with the action of the symmetries. -/
theorem smul_reindex (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)
    (α : Equiv.Perm ι) : φ • T.reindex α = (φ • T).reindex α :=
  ext_label rfl

/-- A symmetry fixes a re-indexed triangulation exactly when it fixes the triangulation. -/
theorem smul_reindex_eq_iff (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)
    (α : Equiv.Perm ι) : φ • T.reindex α = T.reindex α ↔ φ • T = T := by
  rw [smul_reindex]
  exact ⟨fun h => reindex_injective α h, fun h => by rw [h]⟩

/-- The index of a pair of cusps in the image of a triangulation under a symmetry, for a pair
which is the image of a pair. -/
theorem smul_label_map (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) (s : Sym2 C) :
    (φ • T).label (Sym2.map (φ : Equiv.Perm C) s) = T.label s := by
  rw [smul_label, orderNormalizer.map_inv_map]

/-- A symmetry carries the edges of a triangulation to the edges of its image. -/
theorem isEdge_smul_map_iff (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)
    (s : Sym2 C) : (φ • T).IsEdge (Sym2.map (φ : Equiv.Perm C) s) ↔ T.IsEdge s := by
  unfold IsEdge
  rw [smul_label_map]

/-- A symmetry carries a diagonal exchange to a diagonal exchange in the edge of the same
index. -/
theorem IsFlip.smul {i : ι} (hf : T.IsFlip T' i) (φ : orderNormalizer G C) :
    (φ • T).IsFlip (φ • T') i := by
  refine ⟨fun h => hf.1 ?_, fun s j hj => ?_⟩
  · have h2 := congrArg (fun U => φ⁻¹ • U) h
    simpa only [inv_smul_smul] using h2
  · rw [smul_label, smul_label]
    exact hf.2 _ j hj

/-- The two triangulations of a diagonal exchange are fixed by the same symmetries. -/
theorem IsFlip.smul_eq_iff [IsFareyAction G C] {i : ι} (hf : T.IsFlip T' i)
    (φ : orderNormalizer G C) : φ • T = T ↔ φ • T' = T' := by
  constructor
  · intro h
    have h2 := hf.smul φ
    rw [h] at h2
    exact h2.unique hf
  · intro h
    have h2 := hf.symm.smul φ
    rw [h] at h2
    exact h2.unique hf.symm

/-- All ideal triangulations of a surface are fixed by the same symmetries of the Farey set, since
any two are joined by diagonal exchanges. -/
theorem smul_eq_iff_smul_eq (T T' : IdealTriangulation G p cusp ι) (φ : orderNormalizer G C) :
    φ • T = T ↔ φ • T' = T' := by
  have := T.isFareyAction
  have := T.finite_index
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T T'
  rw [← smul_reindex_eq_iff φ T' α]
  generalize T'.reindex α = U at hα
  induction hα with
  | refl => exact Iff.rfl
  | tail _ h ih =>
    obtain ⟨i, hi⟩ := h
    exact ih.trans (hi.smul_eq_iff φ)

/-! ### Combinatorial types -/

/-- Two triangulations have the same combinatorial type exactly when a symmetry of the Farey set
carries the first to the second. -/
theorem modularClass_eq_iff :
    T.modularClass = T'.modularClass ↔ ∃ φ : orderNormalizer G C, φ • T = T' :=
  eq_comm.trans Quotient.eq''

/-- The image of a triangulation under a symmetry has the same combinatorial type. -/
theorem modularClass_smul (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) :
    (φ • T).modularClass = T.modularClass :=
  (modularClass_eq_iff.2 ⟨φ, rfl⟩).symm

/-- Every object of the modular groupoid is the combinatorial type of a triangulation. -/
theorem exists_modularClass_eq (a : modularGroupoid G p cusp ι) :
    ∃ T : IdealTriangulation G p cusp ι, T.modularClass = a :=
  Quotient.exists_rep a

end IdealTriangulation

/-- The action of an element of the fundamental group on the cusps, as a symmetry of the Farey
set. -/
def smulPerm [IsFareyAction G C] (g : G) : orderNormalizer G C :=
  ⟨MulAction.toPerm g, fun _ _ _ => btw_smul_iff g,
    fun h => ⟨g * h * g⁻¹, fun x => by
      simp only [MulAction.toPerm_apply, mul_smul, inv_smul_smul]⟩,
    fun h => ⟨g⁻¹ * h * g, fun x => by
      simp only [MulAction.toPerm_apply, mul_smul, smul_inv_smul]⟩⟩

/-- The elements of the fundamental group fix every triangulation. -/
theorem IdealTriangulation.smulPerm_smul
    [IsFareyAction G C] (g : G) (T : IdealTriangulation G p cusp ι) :
    (smulPerm g : orderNormalizer G C) • T = T :=
  smul_eq_of_mem_deckSymmetries (mem_deckSymmetries.2 ⟨g, fun _ => rfl⟩) T

end FareySet
