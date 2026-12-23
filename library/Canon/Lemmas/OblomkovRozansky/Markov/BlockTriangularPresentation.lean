/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingLoci
import Canon.Lemmas.OblomkovRozansky.Markov.UnitBaseSpaces

/-!
# The triangular transition inside the locus of the last strands

Some equations of the unit present their common zeros among those of others, also with the two
copies exchanged.  So the entries below the diagonal of the block of `g₂⁻¹ g₁` present, on the
framed configurations over the locus of the last strands, the points where it is upper triangular.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.triangularStrands`: these points.
* `OblomkovRozansky.Markov.backRow`: the entries.

## Main results

* `OblomkovRozansky.Markov.isRelativePresentation_backRows`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial

namespace OblomkovRozansky

variable {n : ℕ}

/-- **Equations of the unit present their zeros among those of others.** -/
theorem isRelativePresentation_unitRowsWithin {ι : Type} [Fintype ι] [LinearOrder ι]
    {r : ι → Root n 2} (hr : Function.Injective r) {S : Finset (Root n 2)}
    (hS : ∀ i, r i ∉ S)
    {Z₁ Z₂ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    (hZ₁ : ∀ z, z ∈ Z₁ ↔ ∀ a ∈ S, unitRow a z = 0)
    (hZ₂ : ∀ z, z ∈ Z₂ ↔ z ∈ Z₁ ∧ ∀ i, unitRow (r i) z = 0) :
    IsRelativePresentation (configurationSpace n 2) Z₁ Z₂
      fun i => ⟨unitRow (r i), unitRow_mem (r i)⟩ := by
  classical
  let l : List ι := Finset.univ.toList
  let L : List (Root n 2) := S.toList
  have hn : ((L ++ l.map r).map frameRootVar).Nodup :=
    (List.nodup_append.2 ⟨Finset.nodup_toList _, (Finset.nodup_toList _).map hr,
      fun a ha b hb => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
        rintro rfl
        exact hS i (Finset.mem_toList.1 ha)⟩).map frameRootVar_injective
  have hsub : ∀ L' : List (Root n 2), {v | v ∈ L'.map frameRootVar} ⊆ Set.range frameRootVar :=
    fun L' v hv => let ⟨a, _, ha⟩ := List.mem_map.1 hv; ⟨a, ha⟩
  have hU : CutsOutRegularly (frameDet n (0 : Fin 2)) ((L.map frameRootVar).map X) :=
    cutsOutRegularly_variables (List.Nodup.sublist
      ((List.sublist_append_left _ _).map _) hn) (killVars_frameDet_ne_zero fun k hk i h =>
          frameGVar_notMem_range_frameRootVar k hk i (hsub _ h))
  refine (isInvariantCoordinates_frameHom n (0 : Fin 2)).isRelativePresentation_of_cutsOutRegularly
    hU (l := l) (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i))
    (E := fun i => X (frameRootVar (r i))) ?_ (fun i => ?_) (fun z => ?_) fun z => ?_
  · have h :=
      cutsOutRegularly_variables hn (killVars_frameDet_ne_zero fun k hk i h =>
          frameGVar_notMem_range_frameRootVar k hk i (hsub _ h))
    simpa [List.map_map, Function.comp_def] using h
  · exact Associated.of_eq (Subtype.ext (funext fun z => frameHom_frameRootVar (r i) z))
  · rw [hZ₁]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, L,
      Finset.mem_toList]
    exact forall₂_congr fun a _ => by rw [frameHom_frameRootVar]
  · exact hZ₂ z

variable {Z₁ Z₂ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}

/-- The functions of a presentation at the exchanged copies. -/
def exchangedInvariant (a : (configurationSpace n 2).leftInvariants) :
    (configurationSpace n 2).leftInvariants :=
  ⟨fun z => a.1 ((selectCopies ![1, 0]).toFun z),
    (selectCopies (n := n) (![1, 0] : Fin 2 → Fin 2)).regular _ a.2.1, fun g z => by
      show a.1 _ = a.1 _
      rw [(selectCopies (n := n) (![1, 0] : Fin 2 → Fin 2)).map_smul]
      exact a.2.2 g _⟩

/-- **A presentation with the copies exchanged.** -/
theorem _root_.MatrixFactorization.IsRelativePresentation.exchange {ι : Type} [Fintype ι] [LinearOrder ι]
    {row : ι → (configurationSpace n 2).leftInvariants}
    (hP : IsRelativePresentation (configurationSpace n 2) Z₁ Z₂ row) :
    IsRelativePresentation (configurationSpace n 2) ((selectCopies ![1, 0]).preimageLocus Z₁)
      ((selectCopies ![1, 0]).preimageLocus Z₂) fun i => exchangedInvariant (row i) := by
  have hinv : ∀ z : (configurationSpace n 2).Point,
      (selectCopies ![1, 0]).toFun ((selectCopies ![1, 0]).toFun z) = z := fun z =>
    ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
      (funext fun k => by fin_cases k <;> rfl)
  exact hP.product (selectCopies ![1, 0]).toFun (fun _ => ())
    (fun w _ => (selectCopies ![1, 0]).toFun w) Set.univ (fun a => (exchangedInvariant a).2)
    (fun z hz => ⟨hz, trivial⟩) (fun z hz => ⟨hP.le hz, hz⟩)
    (fun w hw _ _ => show (selectCopies ![1, 0]).toFun ((selectCopies ![1, 0]).toFun w) ∈ Z₁ by
      rwa [hinv])
    (fun w hw _ _ => show (selectCopies ![1, 0]).toFun ((selectCopies ![1, 0]).toFun w) ∈ Z₂ by
      rwa [hinv])
    (fun a z _ => by rw [hinv]) (fun _ _ => rfl)
    (fun a w _ _ _ => congrArg (row a).1 (hinv w))
    fun c => ⟨1, fun _ => exchangedInvariant c, fun _ _ => 1,
      fun _ => (configurationSpace n 2).leftInvariants.one_mem,
      fun w _ => by simp [exchangedInvariant]⟩

namespace Markov

variable (n) in
/-- The framed configurations over the locus of the last strands with triangular `g₂⁻¹ g₁`. -/
def triangularStrands :
    SubMulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) (framedStrands n).Point :=
  ((framedSpace (n + 1) 2).inclusion (strandsLocus n)).preimageLocus
    (framedLocus ((selectCopies ![1, 0]).preimageLocus (triangularLocus (n + 1))))

instance : Fact ((framedStrands n).IsClosedLocus (triangularStrands n)) :=
  inferInstanceAs (Fact (IsClosedLocus _ (Morphism.preimageLocus _ _)))

/-- An entry below the diagonal of the block of `g₂⁻¹ g₁`. -/
def backRow (a : Root n 1) : (framedStrands n).leftInvariants :=
  restrictInvariant (S := framedSpace (n + 1) 2) (strandsLocus n)
    (framedInvariant (exchangedInvariant
      ⟨unitRow (a.succ.moveTo 1), unitRow_mem (a.succ.moveTo 1)⟩))

theorem backRow_apply (a : Root n 1) (z : (framedStrands n).Point) :
    (backRow a : (framedStrands n).Point → ℂ) z =
      (backTransition z.1.config).val a.col.succ a.row.succ := by
  show unitRow (a.succ.moveTo (1 : Fin 2)) ((selectCopies ![1, 0]).toFun z.1.config) = _
  simp [unitRow, Root.succ, transition, backTransition, selectCopies]

theorem eq_moveTo_succ_of_row_ne_zero {a : Root (n + 1) 2} (hc : a.copy = 1) (hr : a.row ≠ 0) :
    ∃ b : Root n 1, (b.succ.moveTo 1 : Root (n + 1) 2) = a := by
  obtain ⟨b, rfl⟩ := Root.exists_succ_eq hr
  exact ⟨b.moveTo 0, Root.ext hc.symm rfl rfl⟩

variable (n) in
/-- **The block presents the triangular points.** -/
theorem isRelativePresentation_backRows :
    IsRelativePresentation (framedStrands n) ⊤ (triangularStrands n) backRow := by
  classical
  let S : Finset (Root (n + 1) 2) := Finset.univ.filter fun a => a.row = 0
  have hiff : ∀ z : (configurationSpace (n + 1) 2).Point,
      (selectCopies ![1, 0]).toFun z ∈ lastStrandsLocus n ↔ ∀ a ∈ S,
        unitRow a z = 0 := fun z => by
    have h : (selectCopies ![1, 0]).toFun z ∈ lastStrandsLocus n ↔
        FirstColumn (transition z) ∧ FirstColumn (framedX z) := Iff.rfl
    rw [h]
    constructor
    · rintro ⟨hu, hX⟩ ⟨k, r, c, hrc⟩ ha
      obtain rfl : r = 0 := by simpa [S] using ha
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hrc)
      rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
      · simpa [unitRow] using hX i
      · simpa [unitRow] using hu i
    · intro h
      exact ⟨fun i => by simpa [unitRow] using h ⟨1, 0, i.succ, Fin.succ_pos i⟩ (by simp [S]),
        fun i => by simpa [unitRow] using h ⟨0, 0, i.succ, Fin.succ_pos i⟩ (by simp [S])⟩
  have hinv : ∀ z : (configurationSpace (n + 1) 2).Point,
      (selectCopies ![1, 0]).toFun ((selectCopies ![1, 0]).toFun z) = z := fun z =>
    ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
      (funext fun k => by fin_cases k <;> rfl)
  have hP := isRelativePresentation_unitRowsWithin (n := n + 1)
    (r := fun a : Root n 1 => (a.succ.moveTo 1 : Root (n + 1) 2))
    (fun a b h => Root.succ_injective (Root.ext (Subsingleton.elim _ _)
      (congrArg (fun x : Root (n + 1) 2 => x.row) h :)
      (congrArg (fun x : Root (n + 1) 2 => x.col) h :)))
    (S := S) (fun a => by simp [S, Root.moveTo, Root.succ, Fin.succ_ne_zero])
    (Z₁ := (selectCopies ![1, 0]).preimageLocus (lastStrandsLocus n))
    (Z₂ := (selectCopies ![1, 0]).preimageLocus (lastStrandsLocus n) ⊓ triangularLocus (n + 1))
    hiff fun z => and_congr_right fun hz => ?_
  · have e : framedLocus ((selectCopies (![1, 0] : Fin 2 → Fin 2)).preimageLocus
        ((selectCopies (![1, 0] : Fin 2 → Fin 2)).preimageLocus (lastStrandsLocus n))) =
          strandsLocus n := by
      ext z
      exact iff_of_eq (congrArg (· ∈ lastStrandsLocus n) (hinv z.config))
    have hF := isRelativePresentation_framed 0 hP.exchange
    rw [e] at hF
    have h := IsRelativePresentation.restrict (framedSection 0) hF
    convert h using 1
    ext z
    refine ⟨fun hz => ⟨?_, hz⟩, fun hz => hz.2⟩
    exact (congrArg (· ∈ lastStrandsLocus n) (hinv z.1.config)).mpr z.2
    rfl
  · refine ⟨fun h a => ?_, fun h k l hkl => ?_⟩
    · simpa [unitRow, Root.moveTo] using h _ _ (a.succ.moveTo (1 : Fin 2)).row_lt_col
    · by_cases hl : l = 0
      · subst hl
        simpa [unitRow] using (hiff z).1 hz ⟨1, 0, k, hkl⟩ (by simp [S])
      · obtain ⟨b, hb⟩ := eq_moveTo_succ_of_row_ne_zero (a := ⟨1, l, k, hkl⟩) rfl hl
        have e : unitRow (b.succ.moveTo 1 : Root (n + 1) 2) z = 0 := h b
        rw [hb] at e
        simpa [unitRow] using e

end Markov

end OblomkovRozansky
