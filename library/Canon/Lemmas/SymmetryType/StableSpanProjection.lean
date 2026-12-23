import Canon.Lemmas.StableHomotopy.ShiftCollapse
import Canon.Lemmas.SymmetryType.LowerSpectra
import Canon.Lemmas.SymmetryType.SpanProjection

/-!
# The positive leg of the stable span is a weak equivalence

On the sheet of sign `1` of each stage, the positive leg of the stable span is the map to `MTH`
followed by the unit of the loop spectrum and the circle as a new coordinate. Every class of `MTH`
comes from such a stage and one that dies there dies at a later stage, and the homotopy groups of
the middle of the stable span are the colimits of those of the stages. So the positive leg is a
weak equivalence, as Proposition 8.2 of Freed–Hopkins needs of the twist by `γ`.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.sheet_comp_splitMap`
* `SymmetryType.Stabilization.ReflectionLift.sheet_stableSpan_proj`
* `SymmetryType.Stabilization.ReflectionLift.borelWeakEquivalences_stableSpan_proj`
-/

open Matrix CategoryTheory StiefelThom
open scoped unitInterval

noncomputable section

namespace StiefelThom

/-- A new coordinate in front commutes with appended coordinate vectors. -/
theorem Disc.insertLine_extend {P P' : Type} {q n N : ℕ} {c : Bool} (h : n ≤ N) (f : P → P')
    (t : I) (x : Disc P c q n n) :
    Disc.insertLine t (Disc.extend h f x) = Disc.extend h f (Disc.insertLine t x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · show consLeftFrame (extendFrame h x.1.2.1) = extendFrame h (consLeftFrame x.1.2.1)
    ext i j
    rcases i with i | b
    · induction i using Fin.cases <;> by_cases hj : (j : ℕ) < n <;>
        simp [consLeftFrame, extendFrame, hj]
    · by_cases hj : (j : ℕ) < n <;> by_cases hb : (b : ℕ) < n <;>
        simp [consLeftFrame, extendFrame, extendZero, hj, hb]
  · show consLeft (extendZero h x.1.2.2) (lineHeight t (extendZero h x.1.2.2)) =
      extendZero h (consLeft x.1.2.2 (lineHeight t x.1.2.2))
    rw [show lineHeight t (extendZero h x.1.2.2) = lineHeight t x.1.2.2 by
      rw [lineHeight, lineHeight, extendZero_dotProduct]]
    funext i
    rcases i with i | b
    · induction i using Fin.cases <;> simp
    · by_cases hb : (b : ℕ) < n <;> simp [extendZero, hb]

end StiefelThom

namespace SequentialSpectrum

/-- Maps of sequences of spectra commute with the composites of their maps. -/
theorem comp_toStage {A F : ℕ → SequentialSpectrum.{0}} (a : ∀ k, A k ⟶ A (k + 1))
    (f : ∀ k, F k ⟶ F (k + 1)) (s : ∀ k, A k ⟶ F k) (h : ∀ k, a k ≫ s (k + 1) = s k ≫ f k)
    (i d : ℕ) : s i ≫ toStage F f i d = toStage A a i d ≫ s (i + d) := by
  induction d with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ d ih =>
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f (i + d)) ih).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h (i + d)).symm).trans
        (Category.assoc _ _ _).symm)))

end SequentialSpectrum

namespace GSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- A map out of the colimit of a sequence of closed embeddings is a weak equivalence if, read on
a weakly equivalent sequence, it is a map to `Z` followed by a weak equivalence, every class of
`Z` comes from a term of that sequence, and a class that goes to `1` dies in a later term. -/
theorem weakEquivalences_of_colimit (F : ℕ → GSpectrum.{0} G) (f : ∀ k, F k ⟶ F (k + 1))
    (hf : ∀ k q, Topology.IsClosedEmbedding (SequentialSpectrum.Hom.app (f k).hom q))
    (hT : ∀ k q, T1Space ((F k).space q)) {Y Z : SequentialSpectrum.{0}}
    (g : (colimit F f).toSequentialSpectrum ⟶ Y) {A : ℕ → SequentialSpectrum.{0}}
    {a : ∀ k, A k ⟶ A (k + 1)} {s : ∀ k, A k ⟶ (F k).toSequentialSpectrum}
    (hs : ∀ k, SequentialSpectrum.weakEquivalences (s k))
    (hcomm : ∀ k, s k ≫ (f k).hom = a k ≫ s (k + 1)) {u : ∀ k, A k ⟶ Z} {v : Z ⟶ Y}
    (hv : SequentialSpectrum.weakEquivalences v)
    (hu : ∀ k, s k ≫ (colimitIncl F f k).hom ≫ g = u k ≫ v)
    (hsurj : ∀ p w, ∃ k y, (u k).homotopyGroupMap p y = w)
    (hinj : ∀ k p y, (u k).homotopyGroupMap p y = 1 → ∃ e,
      (SequentialSpectrum.toStage A a (k + 1) e).homotopyGroupMap p
        ((a k).homotopyGroupMap p y) = 1) :
    SequentialSpectrum.weakEquivalences g := by
  let F' : ℕ → SequentialSpectrum.{0} := fun k => (F k).toSequentialSpectrum
  let f' : ∀ k, F' k ⟶ F' (k + 1) := fun k => (f k).hom
  have hstage : ∀ i d, s i ≫ SequentialSpectrum.toStage F' f' i d =
      SequentialSpectrum.toStage A a i d ≫ s (i + d) :=
    SequentialSpectrum.comp_toStage a f' s fun k => (hcomm k).symm
  have hg : ∀ k p y, g.homotopyGroupMap p ((colimitIncl F f k).hom.homotopyGroupMap p
      ((s k).homotopyGroupMap p y)) = v.homotopyGroupMap p ((u k).homotopyGroupMap p y) :=
    fun k p y => by
      rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp,
        ← SequentialSpectrum.Hom.homotopyGroupMap_comp, hu k,
        SequentialSpectrum.Hom.homotopyGroupMap_comp]
  intro p
  refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨d, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupMap_colimitIncl_eq
      F' f' hf hT 0 p z
    obtain ⟨y, rfl⟩ := (hs (0 + d) p).2 x
    obtain ⟨e, he⟩ := hinj (0 + d) p y
      ((hv p).1 (((hg (0 + d) p y).symm.trans hz).trans (map_one _).symm))
    have h : s (0 + d) ≫ SequentialSpectrum.colimitIncl F' f' (0 + d) =
        a (0 + d) ≫ SequentialSpectrum.toStage A a (0 + d + 1) e ≫ s (0 + d + 1 + e) ≫
          SequentialSpectrum.colimitIncl F' f' (0 + d + 1 + e) := by
      rw [← Category.assoc (SequentialSpectrum.toStage A a (0 + d + 1) e), ← hstage,
        Category.assoc, SequentialSpectrum.toStage_comp_colimitIncl, ← Category.assoc, ← hcomm]
      exact ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (SequentialSpectrum.colimitIncl_comp F' f' (0 + d)))).symm
    rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp]
    refine (congrArg (fun φ => SequentialSpectrum.Hom.homotopyGroupMap φ p y) h).trans ?_
    rw [SequentialSpectrum.Hom.homotopyGroupMap_comp, SequentialSpectrum.Hom.homotopyGroupMap_comp,
      he, map_one]
    rfl
  · obtain ⟨z, rfl⟩ := (hv p).2 w
    obtain ⟨k, y, rfl⟩ := hsurj p z
    exact ⟨_, hg k p y⟩

end GSpectrum

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- The circle as a new coordinate commutes with the maps to `MTH`. -/
theorem suspensionMap_lowerToStable_comp_shift (k : ℕ) :
    SequentialSpectrum.suspensionMap (T.lowerToStable k) ≫ T.madsenTillmannShift =
      suspensionToShift (MilnorJoin (T.lowerGroup k)) true (T.lowerRep k).toMonoidHom ≫
        SequentialSpectrum.shiftOneMap (T.lowerToStable k) := by
  refine SequentialSpectrum.hom_ext fun q => Quot.ind fun ⟨z, t⟩ => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (fun y => Quot.mk (T.StageRel (q + 1)) ⟨k + 3, y⟩)
        (congrArg (Space.mk _)
          (Disc.insertLine_extend (by omega : m + k ≤ m + 1 + (k + 3)) _ t x))
    · rfl

namespace ReflectionLift

variable (L : T.ReflectionLift)

/-- The sheets commute with the stabilisations. -/
theorem sheet_comp_splitMap (k : ℕ) :
    L.sheet k ≫ (L.splitMap k).hom = T.lowerMap k ≫ L.sheet (k + 1) := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk _) (Disc.extend_stab (by omega : m + k ≤ m + 1 + k)
        (fun p => Prod.ext ((MilnorJoin.mapFun_comp _ _ _).symm.trans
          (MilnorJoin.mapFun_comp _ _ _)) rfl) x).symm
    · rfl

/-- On the sheet of sign `1` the positive leg of the stable span is the map to `MTH`, the unit
`X → Ω(X ∧ S¹)` and the circle as a new coordinate. -/
theorem sheet_stableSpan_proj (k : ℕ) :
    L.sheet k ≫ (GSpectrum.colimitIncl (fun k => (L.span k).boundary)
        (fun k => (L.spanMap k).boundary) k).hom ≫ L.stableSpan.proj.hom =
      T.lowerToStable k ≫ T.madsenTillmann.loopUnit ≫
        SequentialSpectrum.loopMap T.madsenTillmannShift := by
  have h : (GSpectrum.colimitIncl (fun k => (L.span k).boundary)
        (fun k => (L.spanMap k).boundary) k).hom ≫ L.stableSpan.proj.hom =
      (L.span k).proj.hom ≫
        SequentialSpectrum.loopMap (SequentialSpectrum.shiftOneMap (T.lowerToStable k)) :=
    rfl
  refine (congrArg (L.sheet k ≫ ·) h).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (L.sheet_proj k)).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (SequentialSpectrum.loopUnit_naturality (T.lowerToStable k)).symm).trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg ((T.lowerSpectrum k).loopUnit ≫ ·) ?_
  refine SequentialSpectrum.hom_ext fun q p => Path.ext (funext fun t => ?_)
  exact (congrArg (fun f : (T.lowerSpectrum k).suspension ⟶ T.madsenTillmann.shiftOne =>
      SequentialSpectrum.Hom.app f q ((p : Path _ _) t))
    (suspensionMap_lowerToStable_comp_shift k)).symm

/-- The positive leg of the stable span is a Borel weak equivalence: the middle spectrum is the
twist of `MTH` by `γ`. -/
theorem borelWeakEquivalences_stableSpan_proj :
    GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.proj := by
  let U := T.madsenTillmann.loopUnit ≫ SequentialSpectrum.loopMap T.madsenTillmannShift
  have hU : SequentialSpectrum.weakEquivalences U :=
    SequentialSpectrum.weakEquivalences.comp_mem _ _
      (SequentialSpectrum.weakEquivalences_loopUnit _)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff (f := _)).2
        T.weakEquivalences_madsenTillmannShift)
  exact GSpectrum.weakEquivalences_of_colimit _ _
    (fun k q => L.isClosedEmbedding_splitMap_app k q)
    (fun k q => L.t1Space_splitSpectrum_space k q) _
    (fun k => L.weakEquivalences_sheet k) (fun k => L.sheet_comp_splitMap k) hU
    (fun k => L.sheet_stableSpan_proj k) (fun p w => L.exists_lowerToStable_eq p w)
    (fun k p y hy => L.exists_lowerStage_eq_one k p y hy)

end ReflectionLift

end SymmetryType.Stabilization
