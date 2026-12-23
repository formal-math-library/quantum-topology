/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConfigurationSection
import Canon.Lemmas.OblomkovRozansky.FactorisationCech
import Canon.Lemmas.OblomkovRozansky.FrameMinors
import Canon.Lemmas.OblomkovRozansky.FreeSliceCech
import Canon.Lemmas.OblomkovRozansky.InvariantCoordinates
import Canon.Lemmas.OblomkovRozansky.Markov.BlockObj
import Canon.Lemmas.OblomkovRozansky.Markov.BlockTriangularPresentation
import Canon.Lemmas.OblomkovRozansky.Markov.ThinQuotient
import Canon.Lemmas.OblomkovRozansky.RestrictedCochains

/-!
# The column section in the triangular strands

On the locus of the last strands where `g₂⁻¹ g₁` is upper triangular the two frames are a free
slice, and the column section is its section.  So restricting a factorisation of zero on these
points to the section is an isomorphism on the Čech homology of the cover by the minors of the
frame of the second copy.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.triangularSpace n`: these points as a space.
* `OblomkovRozansky.Markov.columnInclusion n`: the section in them.
* `OblomkovRozansky.Markov.columnObj P`: a factorisation restricted to the section.
* `OblomkovRozansky.Markov.triangularCover n`: the minors of the frame of the second copy.

## Main results

* `OblomkovRozansky.Markov.nonempty_homology_columnObj`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.Markov

variable {n : ℕ}

variable (n) in
/-- The framed configurations over the locus of the last strands with triangular `g₂⁻¹ g₁`. -/
abbrev triangularSpace :
    BorelSpace (GL (Fin (n + 1)) ℂ) (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 2 :=
  (framedStrands n).restrictSpace (triangularStrands n)

theorem mem_triangularStrands {z : (framedStrands n).Point} :
    z ∈ triangularStrands n ↔ backTransition z.1.config ∈ borelSubgroup (n + 1) := by
  show (∀ k l : Fin (n + 1), l < k →
    transition ((selectCopies ![1, 0]).toFun z.1.config) k l = 0) ↔ _
  have h : transition ((selectCopies ![1, 0]).toFun z.1.config) =
      (backTransition z.1.config).val := by
    simp [transition, backTransition, selectCopies]
  rw [h]
  exact ⟨fun h i j hij => h i j hij, fun h k l hkl => h hkl⟩

theorem framed_mem_triangularSpace {a : FramedPoint (n + 1) 2 → ℂ}
    (ha : a ∈ framedRing (n + 1) 2) :
    (fun z : (triangularSpace n).Point => a z.1.1) ∈ (triangularSpace n).ring :=
  ⟨_, ⟨a, ha, rfl⟩, rfl⟩

/-! ### The slice and its section -/

variable (n) in
/-- The two frames as a free slice. -/
def strandsFrame : FreeSlice (triangularSpace n) where
  right := (borelSubgroup (n + 1)).subtype
  frame z := z.1.1.config.g 1
  back z := ⟨backTransition z.1.1.config, mem_triangularStrands.1 z.2⟩
  frame_smul _ _ := rfl
  back_smul h z := Subtype.ext (backTransition_smul h z.1.1.config)
  frame_regular _ ha :=
    framed_mem_triangularSpace (config_mem_framedRing ((coordinateSection 1).regular _ ha))
  back_regular i j :=
    framed_mem_triangularSpace (config_mem_framedRing
      (a := fun c => (backTransition c).val i j) (by
        simpa [backTransition] using
          matrixMul_mem (gInv_mem_configRing 1) (g_mem_configRing 0) i j))
  backInv_regular i := by
    refine (congrArg (· ∈ (triangularSpace n).ring) (funext fun z => ?_)).mp
      (framed_mem_triangularSpace (config_mem_framedRing
        (a := fun c => ((c.g 0)⁻¹ * c.g 1).val i i) (by
          simpa using matrixMul_mem (gInv_mem_configRing 0) (g_mem_configRing 1) i i)))
    refine eq_inv_of_mul_eq_one_left ?_
    have h := borel_diag_mul_inv
      (⟨backTransition z.1.1.config, mem_triangularStrands.1 z.2⟩ : borelSubgroup (n + 1)) i
    simpa [backTransition, mul_comm] using h

theorem config_mem_lastStrandsLocus (y : (columnSection n).Point) :
    y.1.config ∈ lastStrandsLocus n := by
  refine mem_lastStrandsLocus.2 ⟨fun i => ?_, fun i => ?_⟩
  · simp [backTransition, y.2.1, y.2.2.1, one_apply, Fin.succ_ne_zero]
  · simpa [secondX, y.2.2.1] using columnSection_firstColumn y i

theorem mem_triangularStrands_column (y : (columnSection n).Point) :
    (⟨y.1, config_mem_lastStrandsLocus y⟩ : (framedStrands n).Point) ∈ triangularStrands n := by
  rw [mem_triangularStrands, backTransition, y.2.1, y.2.2.1, inv_one, one_mul]
  exact one_mem _

variable (n) in
/-- The column section in the triangular strands. -/
def columnInclusion : CopyMap (columnSection n) (triangularSpace n) where
  toFun y := ⟨⟨y.1, config_mem_lastStrandsLocus y⟩, mem_triangularStrands_column y⟩
  copies _ := 0
  groupPart := (gaugeData ∅ (firstRowRoots n) (fun _ ha => absurd ha (Finset.notMem_empty _))
    isWideClosed_firstRowRoots).groupPart
  groupPart_regular := (gaugeData ∅ (firstRowRoots n) (fun _ ha => absurd ha (Finset.notMem_empty _))
    isWideClosed_firstRowRoots).groupPart_regular
  regular := by
    rintro a ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, rfl⟩
  map_smul _ _ := rfl

theorem isSection_columnInclusion : (strandsFrame n).IsSection (columnInclusion n) where
  groupPart_eq _ := rfl
  injective _ _ e := Subtype.ext (congrArg (fun p => p.1.1) e)
  range_eq := by
    refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.2.2.1, Subtype.ext (by
        simp [strandsFrame, columnInclusion, backTransition, y.2.1, y.2.2.1])⟩
    · obtain ⟨h1, hb⟩ := hz
      have h1 : z.1.1.config.g 1 = 1 := h1
      have h0 : z.1.1.config.g 0 = 1 := by
        have := congrArg (fun b : borelSubgroup (n + 1) => (b : GL (Fin (n + 1)) ℂ)) hb
        simpa [strandsFrame, backTransition, h1] using this
      refine ⟨⟨z.1.1, h0, h1, fun _ ha => absurd ha (Finset.notMem_empty _), fun a ha => ?_⟩, rfl⟩
      obtain ⟨c, hc⟩ := Fin.exists_succ_eq.2
        (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) a.row_lt_col))
      show z.1.1.config.X a.col a.row = 0
      rw [mem_firstRowRoots.1 ha, ← hc]
      simpa [secondX, h1] using (mem_lastStrandsLocus.1 z.1.2).2 c
  exists_extend := by
    rintro a ⟨b, hb, rfl⟩
    exact ⟨_, framed_mem_triangularSpace hb, fun _ => rfl⟩

/-- A factorisation of zero restricted to the section. -/
def columnObj (P : MixedFactorization (triangularSpace n) (0 : (triangularSpace n).Point → ℂ)) :
    MixedFactorization (columnSection n) (0 : (columnSection n).Point → ℂ) :=
  EquivariantFactorization.ofPotentialEqObj (fun _ => rfl)
    ((columnInclusion n).pullbackObj P (isSection_columnInclusion.exists_lift P.rational))

variable (P : MixedFactorization (triangularSpace n) (0 : (triangularSpace n).Point → ℂ))

theorem columnObj_rep (h : EquivGroup Unit (n + 1) 1) (w : P.carrier) :
    (columnObj P).rep h w = P.rep (closureHom (n + 1) h) w :=
  rfl

theorem columnObj_diff (T : Finset (Root (n + 1) 1)) (y : (columnSection n).Point)
    (w : P.carrier) : (columnObj P).diff T y w =
      ∑ A, Forms.reindexCoeff (fun a : Root (n + 1) 2 => a.moveTo (0 : Fin 1)) A T •
        P.diff A ((columnInclusion n).toFun y) w := by
  show (columnInclusion n).pull P.diff T y w = _
  rw [CopyMap.pull, Forms.reindex_apply, LinearMap.sum_apply]
  rfl

/-! ### The cover -/

variable (n) in
/-- The minors of the frame of the second copy on the triangular strands. -/
abbrev triangularCover : (triangularSpace n).CoverFamily (ChartIndex (n + 1)) :=
  (strandsCover n).along (fun z : (triangularSpace n).Point => z.1) (fun _ _ => rfl)
    fun a ha => ⟨a, ha, rfl⟩

/-- **On the section the cover is that of the gauge section.** -/
theorem pull_triangularCover :
    CoverFamily.pull (columnInclusion n) (triangularCover n) =
      gaugeCover (frameCover 1) ∅ (firstRowRoots n) (fun _ ha => absurd ha (Finset.notMem_empty _))
        isWideClosed_firstRowRoots :=
  CoverFamily.ext_of_fn_weight rfl rfl

theorem triangularCover_weight_monomial (i : ChartIndex (n + 1)) :
    ∃ e : Fin (n + 1) → ℤ, ∀ c : Fin (n + 1) → ℂˣ,
      (triangularCover n).weight i (fun k => if k = 0 then c else 1, 1, 1) = ∏ j, c j ^ e j :=
  ⟨0, fun c => by
    show frameWeight 1 (ofLex i.1) ((strandsInclusion n).torusHom
      (fun k => if k = 0 then c else 1, 1, 1)) = _
    have h : frameScale (1, 1) = fun _ => 1 := funext fun a => by
      fin_cases a <;> simp [frameScale]
    simp [CopyMap.torusHom, strandsInclusion, frameWeight, h]⟩

/-- **Restricting to the section is an isomorphism on Čech homology.** -/
theorem nonempty_homology_columnObj (q t : ℤ) (ε : ZMod 2) :
    Nonempty ((P.cechModule (triangularCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 2 q t ε) ≃ₗ[ℂ]
      ((columnObj P).cechModule (gaugeCover (frameCover 1) ∅ (firstRowRoots n)
        (fun _ ha => absurd ha (Finset.notMem_empty _)) isWideClosed_firstRowRoots)).Homology
        Finset.univ (cochainDegree (n + 1) 1 q t ε)) := by
  obtain ⟨e⟩ := isSection_columnInclusion.nonempty_homology_equiv P
    (isSection_columnInclusion.exists_lift P.rational) (triangularCover n)
    triangularCover_weight_monomial (w := cochainDegree (n + 1) 2 q t ε) (f := 0)
    fun c => by simp [cochainDegree]
  rw [cochainDegree_signedTorusMap fun _ => rfl, pull_triangularCover] at e
  exact ⟨e⟩

end OblomkovRozansky.Markov
