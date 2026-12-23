import Canon.Lemmas.StableHomotopy.StabilisationColimit
import Canon.Lemmas.SymmetryType.SignKernel
import Canon.Lemmas.SymmetryType.StableSpanProjection

/-!
# The leg of the stable span into `MTH^β` is a weak equivalence

On the sheet of sign `1` of a stage the leg is the map of Thom spectra of the inclusion of the
stabiliser of the auxiliary direction into the kernel of the sign of `Ĥ_{n+k}`. Every class of
the kernel comes from a later stabiliser, and a class of a stabiliser that dies in `MTH^β` dies
in `MTH`, so at a later stage. So the leg is a Borel weak equivalence: the stable splitting of
Proposition 8.2 of Freed–Hopkins, for every lift of the reflection.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.borelWeakEquivalences_stableSpan_incl`
-/

open Matrix CategoryTheory StiefelThom

noncomputable section

namespace GSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  (F : ℕ → GSpectrum.{0} G) (f : ∀ k, F k ⟶ F (k + 1))
  (hf : ∀ k q, Topology.IsClosedEmbedding (SequentialSpectrum.Hom.app (f k).hom q))
  (hT : ∀ k q, T1Space ((F k).space q))
include hf hT

/-- Every class of a colimit comes from a stage, and from the one after it. -/
theorem exists_homotopyGroupMap_succ_eq (p : ℤ)
    (w : (colimit F f).toSequentialSpectrum.homotopyGroup p) :
    ∃ k x, (colimitIncl F f (k + 1)).hom.homotopyGroupMap p ((f k).hom.homotopyGroupMap p x) =
      w := by
  obtain ⟨d, x, hx⟩ := SequentialSpectrum.exists_homotopyGroupMap_colimitIncl_eq
    (fun k => (F k).toSequentialSpectrum) (fun k => (f k).hom) hf hT 0 p w
  refine ⟨0 + d, x, ?_⟩
  rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, GSpectrum.hom_comp_colimitIncl_hom,
    Category.id_comp]
  exact hx

/-- A class of a stage that dies in the colimit dies at a later stage. -/
theorem exists_toStage_eq_one (k : ℕ) (p : ℤ) (x : (F k).toSequentialSpectrum.homotopyGroup p)
    (hx : (colimitIncl F f k).hom.homotopyGroupMap p x = 1) :
    ∃ d, (SequentialSpectrum.toStage (fun k => (F k).toSequentialSpectrum) (fun k => (f k).hom)
      k d).homotopyGroupMap p x = 1 :=
  SequentialSpectrum.exists_toStage_eq_one (fun k => (F k).toSequentialSpectrum)
    (fun k => (f k).hom) hf hT k p x hx

end GSpectrum

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- Every class of `MTH^β` comes from a stabiliser of the auxiliary direction. -/
theorem exists_lowerToKernel_eq
    (hw : ∀ k, SequentialSpectrum.weakEquivalences (T.kernelSheet k)) (p : ℤ)
    (w : T.equivariantMadsenTillmann.toSequentialSpectrum.homotopyGroup p) :
    ∃ k y, ((T.lowerToKernel k ≫ T.kernelSheet k) ≫
      (T.toEquivariantMadsenTillmann k).hom).homotopyGroupMap p y = w := by
  obtain ⟨k, z, hz⟩ := GSpectrum.exists_homotopyGroupMap_succ_eq
    T.equivariantMadsenTillmannSuspension T.equivariantSuspensionMap
    T.isClosedEmbedding_equivariantSuspensionMap_app
    T.t1Space_equivariantMadsenTillmannSuspension_space p w
  obtain ⟨b, hb⟩ := (hw k p).2 z
  obtain ⟨y, hy⟩ := T.exists_lowerToKernel_eq_kernelStab k p b
  refine ⟨k + 1, y, ?_⟩
  rw [SequentialSpectrum.Hom.homotopyGroupMap_comp, SequentialSpectrum.Hom.homotopyGroupMap_comp,
    hy, ← SequentialSpectrum.Hom.homotopyGroupMap_comp (T.kernelStab k),
    ← T.kernelSheet_comp_equivariantSuspensionMap, SequentialSpectrum.Hom.homotopyGroupMap_comp, hb]
  exact hz

namespace ReflectionLift

variable (L : T.ReflectionLift)

/-- On the sheet of sign `1` the map to the bulk is the inclusion into the kernel of the sign. -/
theorem sheet_comp_splitToBulk (k : ℕ) :
    L.sheet k ≫ (L.splitToBulk k).hom = T.lowerToKernel k ≫ T.kernelSheet k := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
      refine (MilnorJoin.mapFun_comp _ _ _).symm.trans ((congrArg
        (fun φ : T.lowerGroup k →* T.extendedGroup (k + 1) => MilnorJoin.mapFun φ x.1.1)
        (MonoidHom.ext fun g => ?_)).trans (MilnorJoin.mapFun_comp _ _ _))
      show T.extendedIncl k (L.splitting k (g, 1)) = T.extendedIncl k g.1
      refine congrArg (T.extendedIncl k) ?_
      show g.1 * L.signHom k 1 = g.1
      rw [map_one, mul_one]
    · rfl

include L in
/-- The sign is onto on every extended group. -/
theorem surjective_sign_extendedRep (k : ℕ) :
    Function.Surjective (sign (T.extendedRep k)) := fun s =>
  ⟨L.splitting k (1, s), (L.extendedHom_splitting k (1, s)).1⟩

include L in
/-- A class of a stabiliser that dies in `MTH^β` dies in a later one. -/
theorem exists_lowerStage_eq_one_of_bulk
    (hw : ∀ k, SequentialSpectrum.weakEquivalences (T.kernelSheet k))
    (hstep : ∀ k, T.lowerMap k ≫ T.lowerToKernel (k + 1) ≫ T.kernelSheet (k + 1) =
      (T.lowerToKernel k ≫ T.kernelSheet k) ≫ (T.equivariantSuspensionMap k).hom)
    (k : ℕ) (p : ℤ) (y : (T.lowerSpectrum k).homotopyGroup p)
    (hy : ((T.lowerToKernel k ≫ T.kernelSheet k) ≫
      (T.toEquivariantMadsenTillmann k).hom).homotopyGroupMap p y = 1) :
    ∃ e, (SequentialSpectrum.toStage T.lowerSpectrum T.lowerMap (k + 1) e).homotopyGroupMap p
      ((T.lowerMap k).homotopyGroupMap p y) = 1 := by
  let F : ℕ → SequentialSpectrum.{0} := fun k =>
    (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum
  let f : ∀ k, F k ⟶ F (k + 1) := fun k => (T.equivariantSuspensionMap k).hom
  obtain ⟨d, hd⟩ := GSpectrum.exists_toStage_eq_one
    T.equivariantMadsenTillmannSuspension T.equivariantSuspensionMap
    T.isClosedEmbedding_equivariantSuspensionMap_app
    T.t1Space_equivariantMadsenTillmannSuspension_space k p
    ((T.lowerToKernel k ≫ T.kernelSheet k).homotopyGroupMap p y)
    ((SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ p y).symm.trans hy)
  have h : ∀ d, (T.lowerToKernel k ≫ T.kernelSheet k) ≫ SequentialSpectrum.toStage F f k d =
      SequentialSpectrum.toStage T.lowerSpectrum T.lowerMap k d ≫
        T.lowerToKernel (k + d) ≫ T.kernelSheet (k + d) :=
    SequentialSpectrum.comp_toStage T.lowerMap f (fun k => T.lowerToKernel k ≫ T.kernelSheet k)
      hstep k
  have hstable : ∀ d, SequentialSpectrum.toStage T.lowerSpectrum T.lowerMap k d ≫
      T.lowerToStable (k + d) = T.lowerToStable k := fun d => by
    induction d with
    | zero => exact Category.id_comp _
    | succ d ih =>
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (T.lowerMap_lowerToStable (k + d))).trans ih)
  rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, h,
    SequentialSpectrum.Hom.homotopyGroupMap_comp,
    SequentialSpectrum.Hom.homotopyGroupMap_comp] at hd
  refine L.exists_lowerStage_eq_one k p y ?_
  rw [← hstable d, ← T.lowerToKernel_kernelToStable (k + d),
    SequentialSpectrum.Hom.homotopyGroupMap_comp, SequentialSpectrum.Hom.homotopyGroupMap_comp,
    (hw (k + d) p).1 (hd.trans (map_one _).symm), map_one]

/-- The leg of the stable span into `MTH^β` is a Borel weak equivalence. -/
theorem borelWeakEquivalences_stableSpan_incl :
    GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.incl := by
  let incl : ∀ k, (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum ⟶
      T.equivariantMadsenTillmann.toSequentialSpectrum := fun k =>
    (T.toEquivariantMadsenTillmann k).hom
  let u : ∀ k, T.lowerSpectrum k ⟶ T.equivariantMadsenTillmann.toSequentialSpectrum := fun k =>
    (T.lowerToKernel k ≫ T.kernelSheet k) ≫ incl k
  have hw : ∀ k, SequentialSpectrum.weakEquivalences (T.kernelSheet k) := fun k =>
    T.weakEquivalences_kernelSheet k (L.surjective_sign_extendedRep k)
  have hu : ∀ k, L.sheet k ≫ (GSpectrum.colimitIncl (fun k => (L.span k).boundary)
      (fun k => (L.spanMap k).boundary) k).hom ≫ L.stableSpan.incl.hom = u k ≫ 𝟙 _ := fun k => by
    have h : (GSpectrum.colimitIncl (fun k => (L.span k).boundary)
        (fun k => (L.spanMap k).boundary) k).hom ≫ L.stableSpan.incl.hom =
        (L.splitToBulk k).hom ≫ incl k := rfl
    refine (congrArg (L.sheet k ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ incl k) (L.sheet_comp_splitToBulk k)).trans (Category.comp_id _).symm))
  have hstep : ∀ k, T.lowerMap k ≫ T.lowerToKernel (k + 1) ≫ T.kernelSheet (k + 1) =
      (T.lowerToKernel k ≫ T.kernelSheet k) ≫ (T.equivariantSuspensionMap k).hom := fun k => by
    rw [← L.sheet_comp_splitToBulk k, ← L.sheet_comp_splitToBulk (k + 1)]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (L.splitToBulk (k + 1)).hom)
      (L.sheet_comp_splitMap k).symm).trans ((Category.assoc _ _ _).trans
        (Eq.trans ?_ (Category.assoc _ _ _).symm)))
    exact congrArg (L.sheet k ≫ ·) (congrArg GSpectrum.Hom.hom (L.splitToBulk_stab k)).symm
  exact GSpectrum.weakEquivalences_of_colimit _ _
    (fun k q => L.isClosedEmbedding_splitMap_app k q)
    (fun k q => L.t1Space_splitSpectrum_space k q) _
    (fun k => L.weakEquivalences_sheet k) (fun k => L.sheet_comp_splitMap k)
    (SequentialSpectrum.weakEquivalences.of_isIso (𝟙 _)) hu
    (fun p w => exists_lowerToKernel_eq hw p w)
    (fun k p y hy => L.exists_lowerStage_eq_one_of_bulk hw hstep k p y hy)

end ReflectionLift

end SymmetryType.Stabilization
