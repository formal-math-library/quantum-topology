import Canon.Lemmas.StableHomotopy.ColimitCompact
import Canon.Lemmas.StableHomotopy.StageEmbeddings
import Canon.Lemmas.StableHomotopy.AppendedCoordinate
import Canon.Lemmas.StableHomotopy.ThomConjugation
import Canon.Lemmas.StableHomotopy.UniversalBundleEquivalence
import Canon.Lemmas.SymmetryType.LowerTower

/-!
# The homotopy of `MTH` is the colimit of that of the spectra `Σ^{n+k-1} MTH_{n+k-1}`

The conjugations of `H_{n+j}` onto the stabilisers of the auxiliary direction give weak
equivalences `Σ^{n+j} MTH_{n+j} → Σ^{n+j} MTH_{n+j}` from the stages of the tower to those with
the auxiliary direction, compatible with the stabilisations. On homotopy groups they commute with
the maps to `MTH`, as conjugation over the component of `1` acts trivially. So every class of
`MTH` comes from some `Σ^{n+k-1} MTH_{n+k-1}`, and a class that dies in `MTH` dies in a later one.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.exists_lowerToStable_eq`
* `SymmetryType.Stabilization.ReflectionLift.exists_lowerStage_eq_one`
-/

open Matrix CategoryTheory StiefelThom

noncomputable section

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} {j : ℕ} {h : T.group (j + 4)} (hh : T.MovesToFront j h)

/-- The representation of `H_{n+j}` through the conjugation. -/
def MovesToFront.conjugateRep : T.group j →* orthogonalGroup (Fin (m + (j + 1))) ℝ :=
  (T.lowerRep (j + 1)).toMonoidHom.comp hh.lowerConjugate.toMonoidHom

/-- The map of Thom spectra of the conjugation. -/
def MovesToFront.spectrumHom : T.madsenTillmannSuspension j ⟶ T.lowerSpectrum (j + 1) :=
  spectrumRename (P := MilnorJoin (T.group j)) (ρ := T.ρ j) (ρ' := hh.conjugateRep)
      (finCongr (by omega : m + 1 + j = m + (j + 1))) (fun γ => hh.lowerRep_lowerConjugate γ) true ≫
    spectrumMap (ρ := hh.conjugateRep) (ρ' := (T.lowerRep (j + 1)).toMonoidHom)
      (φ := hh.lowerConjugate.toMonoidHom) (fun _ => rfl)
      (fun γ p => MilnorJoin.mapFun_smul _ γ p)
      (MilnorJoin.continuous_mapFun hh.lowerConjugate.continuous_toFun) true

/-- The conjugation onto the front gives a weak equivalence of spectra. -/
theorem MovesToFront.weakEquivalences_spectrumHom :
    SequentialSpectrum.weakEquivalences hh.spectrumHom := by
  obtain ⟨ψ, hψ, hψ'⟩ := hh.exists_inverse
  have := T.isTopologicalGroup j
  exact SequentialSpectrum.weakEquivalences.comp_mem _ _
    (weakEquivalences_spectrumRename _ _ true)
    (weakEquivalences_spectrumMap_of_join (MonoidHom.id _) (fun _ _ => rfl) (MonoidHom.id _)
      (fun _ _ => rfl) (φ := hh.lowerConjugate.toMonoidHom) (ψ := ψ.toMonoidHom) hψ hψ'
      (fun _ => rfl) (fun γ p => MilnorJoin.mapFun_smul _ γ p)
      (MilnorJoin.continuous_mapFun hh.lowerConjugate.continuous_toFun)
      (g := MilnorJoin.mapFun ψ.toMonoidHom)
      (fun γ p => MilnorJoin.mapFun_smul _ γ p)
      (MilnorJoin.continuous_mapFun ψ.continuous_toFun) true)

/-- Followed by the map to `MTH`, the map of the conjugation is the stabilisation in the homotopy
category. -/
theorem MovesToFront.map_spectrumHom_lowerToStable (hj : Joined (T.ρ (j + 4) h) 1) :
    SequentialSpectrum.toHomotopyCategory.map (hh.spectrumHom ≫ T.lowerToStable (j + 1)) =
      SequentialSpectrum.toHomotopyCategory.map (T.stabilization j) := by
  have := T.isTopologicalGroup (j + 4)
  let four : T.madsenTillmannSuspension j ⟶ T.madsenTillmannSuspension (j + 4) :=
    T.suspensionMap j ≫ T.suspensionMap (j + 1) ≫ T.suspensionMap (j + 2) ≫ T.suspensionMap (j + 3)
  let conj : T.madsenTillmannSuspension (j + 4) ⟶ T.madsenTillmannSuspension (j + 4) :=
    spectrumConjugate (T.ρ (j + 4)) h true
  have key : hh.spectrumHom ≫ T.lowerToStable (j + 1) =
      four ≫ conj ≫ T.stabilization (j + 4) := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · obtain ⟨y, hy1, hy2, hy3, hy⟩ := spectrumConjugate_mk (T.ρ (j + 4)) h true q
          (Disc.stab (MilnorJoin.mapFun (T.incl (j + 3))) (Disc.stab
            (MilnorJoin.mapFun (T.incl (j + 2))) (Disc.stab (MilnorJoin.mapFun (T.incl (j + 1)))
              (Disc.stab (MilnorJoin.mapFun (T.incl j)) x))))
        refine Eq.trans ?_ (congrArg (SequentialSpectrum.Hom.app (T.stabilization (j + 4)) q)
          hy).symm
        refine congrArg (fun d => SequentialSpectrum.Hom.app (T.stabilization (j + 4)) q
          (Space.mk (T.ρ (j + 4)) d)) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · refine Eq.trans ?_ hy1.symm
          show MilnorJoin.mapFun (T.lowerToGroup (j + 1))
              (MilnorJoin.mapFun hh.lowerConjugate.toMonoidHom x.1.1) =
            MilnorJoin.mapFun _ (MilnorJoin.mapFun _ (MilnorJoin.mapFun _
              (MilnorJoin.mapFun _ (MilnorJoin.mapFun _ x.1.1))))
          simp only [← MilnorJoin.mapFun_comp]
          exact congrArg (fun φ : T.group j →* T.group (j + 4) => MilnorJoin.mapFun φ x.1.1)
            (MonoidHom.ext fun _ => rfl)
        · refine Eq.trans ?_ hy2.symm
          show extendFrame _ (x.1.2.1.submatrix _ _) = fromBlocks _ _ _ _ *
            consFrame (consFrame (consFrame (consFrame x.1.2.1))) * _
          rw [extendFrame_eq_placeFrame, submatrix_rename_eq_placeFrame, placeFrame_placeFrame,
            consFrame_eq_placeFrame, consFrame_eq_placeFrame, consFrame_eq_placeFrame,
            consFrame_eq_placeFrame, placeFrame_placeFrame, placeFrame_placeFrame,
            placeFrame_placeFrame]
          exact ((fromBlocks_mul_placeFrame ((mem_orthogonalGroup_iff _ ℝ).1 (T.ρ (j + 4) h).2)
            hh.mul_embedMatrix _).trans rfl).symm
        · refine Eq.trans ?_ hy3.symm
          show extendZero (by omega : m + (j + 1) ≤ m + 1 + (j + 4)) (x.1.2.2 ∘ _) =
            _ *ᵥ cons (cons (cons (cons x.1.2.2 0) 0) 0) 0
          rw [extendZero_eq_placeVec, comp_rename_eq_placeVec, placeVec_placeVec,
            cons_eq_placeVec, cons_eq_placeVec, cons_eq_placeVec, cons_eq_placeVec,
            placeVec_placeVec, placeVec_placeVec, placeVec_placeVec]
          exact ((fromBlocks_mulVec_placeVec hh.mul_embedMatrix _).trans rfl).symm
      · exact (T.stageRel_base q _).trans (T.stageRel_base q _).symm
  have hs : ∀ i, T.suspensionMap i ≫ T.stabilization (i + 1) = T.stabilization i := fun i =>
    SequentialSpectrum.hom_ext fun q x =>
      show Quot.mk (T.StageRel q) ⟨i + 1, SequentialSpectrum.Hom.app (T.suspensionMap i) q x⟩ =
        Quot.mk (T.StageRel q) ⟨i, x⟩ from
          (Quot.sound (show T.StageRel q ⟨i, x⟩ ⟨i + 1, _⟩ from rfl)).symm
  have hfour : four ≫ T.stabilization (j + 4) = T.stabilization j := by
    simp only [four, Category.assoc]
    rw [hs (j + 3), hs (j + 2), hs (j + 1), hs j]
  refine (congrArg SequentialSpectrum.toHomotopyCategory.map key).trans
    (((Functor.map_comp _ four _).trans ?_).trans (congrArg _ hfour))
  refine Eq.trans ?_ (Functor.map_comp _ four _).symm
  refine congrArg (_ ≫ ·) ((Functor.map_comp _ conj _).trans ?_)
  exact (congrArg (· ≫ _) ((map_spectrumConjugate_eq (T.ρ (j + 4)) h hj true).trans
    (CategoryTheory.Functor.map_id _ _))).trans (Category.id_comp _)

/-- Followed by the map to `MTH`, the map of the conjugation is the stabilisation on homotopy
groups. -/
theorem MovesToFront.homotopyGroupMap_spectrumHom_lowerToStable
    (hj : Joined (T.ρ (j + 4) h) 1) (p : ℤ)
    (x : (T.madsenTillmannSuspension j).homotopyGroup p) :
    (T.lowerToStable (j + 1)).homotopyGroupMap p (hh.spectrumHom.homotopyGroupMap p x) =
      (T.stabilization j).homotopyGroupMap p x := by
  rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, ← SequentialSpectrum.hoHomotopyGroup_map,
    hh.map_spectrumHom_lowerToStable hj, SequentialSpectrum.hoHomotopyGroup_map]

/-- Compatible conjugations give maps that commute with the stabilisations. -/
theorem MovesToFront.spectrumHom_comp_lowerMap {h' : T.group (j + 1 + 4)}
    (hh' : T.MovesToFront (j + 1) h')
    (hc : ∀ g, hh'.lowerConjugate (T.incl j g) = T.lowerIncl (j + 1) (hh.lowerConjugate g)) :
    hh.spectrumHom ≫ T.lowerMap (j + 1) = T.suspensionMap j ≫ hh'.spectrumHom := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · exact (MilnorJoin.mapFun_comp _ _ _).symm.trans ((congrArg
          (fun φ : T.group j →* T.lowerGroup (j + 1 + 1) => MilnorJoin.mapFun φ x.1.1)
          (MonoidHom.ext fun g => (hc g).symm)).trans (MilnorJoin.mapFun_comp _ _ _))
      · show consFrame (x.1.2.1.submatrix _ _) = (consFrame x.1.2.1).submatrix _ _
        rw [consFrame_eq_placeFrame, submatrix_rename_eq_placeFrame, placeFrame_placeFrame,
          submatrix_rename_eq_placeFrame, consFrame_eq_placeFrame, placeFrame_placeFrame]
        rfl
      · show cons (x.1.2.2 ∘ _) 0 = cons x.1.2.2 0 ∘ _
        rw [cons_eq_placeVec, comp_rename_eq_placeVec, placeVec_placeVec,
          comp_rename_eq_placeVec, cons_eq_placeVec, placeVec_placeVec]
        rfl
    · rfl

namespace ReflectionLift

variable (L : T.ReflectionLift)

include L in
/-- Every class of `MTH` comes from some `Σ^{n+k-1} MTH_{n+k-1}`. -/
theorem exists_lowerToStable_eq (p : ℤ) (z : T.madsenTillmann.homotopyGroup p) :
    ∃ k y, (T.lowerToStable k).homotopyGroupMap p y = z := by
  obtain ⟨h, hh, hj, -⟩ := L.exists_conjugators
  obtain ⟨d, x, hx⟩ := SequentialSpectrum.exists_homotopyGroupMap_colimitIncl_eq
    T.madsenTillmannSuspension T.suspensionMap T.isClosedEmbedding_suspensionMap_app
    T.t1Space_madsenTillmannSuspension_space 0 p z
  exact ⟨0 + d + 1, (hh (0 + d)).spectrumHom.homotopyGroupMap p x,
    ((hh (0 + d)).homotopyGroupMap_spectrumHom_lowerToStable (hj _) p x).trans hx⟩

include L in
/-- A class of `Σ^{n+k-1} MTH_{n+k-1}` that dies in `MTH` dies at a later stage. -/
theorem exists_lowerStage_eq_one (k : ℕ) (p : ℤ) (y : (T.lowerSpectrum k).homotopyGroup p)
    (hy : (T.lowerToStable k).homotopyGroupMap p y = 1) :
    ∃ d, (SequentialSpectrum.toStage T.lowerSpectrum T.lowerMap (k + 1) d).homotopyGroupMap p
      ((T.lowerMap k).homotopyGroupMap p y) = 1 := by
  obtain ⟨h, hh, hj, hc⟩ := L.exists_conjugators
  obtain ⟨x, hx⟩ := ((hh k).weakEquivalences_spectrumHom p).2 ((T.lowerMap k).homotopyGroupMap p y)
  have hx1 : (T.stabilization k).homotopyGroupMap p x = 1 := by
    rw [← (hh k).homotopyGroupMap_spectrumHom_lowerToStable (hj k), hx,
      ← SequentialSpectrum.Hom.homotopyGroupMap_comp, T.lowerMap_lowerToStable, hy]
  obtain ⟨d, hd⟩ := SequentialSpectrum.exists_toStage_eq_one
    T.madsenTillmannSuspension T.suspensionMap T.isClosedEmbedding_suspensionMap_app
    T.t1Space_madsenTillmannSuspension_space k p x hx1
  refine ⟨d, ?_⟩
  have key : ∀ d, ∃ θ : T.madsenTillmannSuspension (k + d) ⟶ T.lowerSpectrum (k + 1 + d),
      (hh k).spectrumHom ≫ SequentialSpectrum.toStage T.lowerSpectrum T.lowerMap (k + 1) d =
        SequentialSpectrum.toStage T.madsenTillmannSuspension T.suspensionMap k d ≫ θ := by
    intro d
    suffices h' : ∀ d, (hh k).spectrumHom ≫
        SequentialSpectrum.toStage T.lowerSpectrum T.lowerMap (k + 1) d ≫
          eqToHom (congrArg T.lowerSpectrum (Nat.add_right_comm k 1 d)) =
        SequentialSpectrum.toStage T.madsenTillmannSuspension T.suspensionMap k d ≫
          (hh (k + d)).spectrumHom by
      refine ⟨(hh (k + d)).spectrumHom ≫
        eqToHom (congrArg T.lowerSpectrum (Nat.add_right_comm k 1 d).symm), ?_⟩
      rw [← reassoc_of% (h' d)]
      simp
    intro d
    induction d with
    | zero =>
      show (hh k).spectrumHom ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (hh k).spectrumHom
      rw [Category.id_comp, Category.comp_id, Category.id_comp]
    | succ d ih =>
      have nat : ∀ {i i' : ℕ} (e : i = i'),
          T.lowerMap i ≫ eqToHom (congrArg T.lowerSpectrum (congrArg (· + 1) e)) =
            eqToHom (congrArg T.lowerSpectrum e) ≫ T.lowerMap i' := fun e => by
        subst e
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      show (hh k).spectrumHom ≫ (SequentialSpectrum.toStage T.lowerSpectrum T.lowerMap (k + 1) d ≫
          T.lowerMap (k + 1 + d)) ≫ _ =
        (SequentialSpectrum.toStage T.madsenTillmannSuspension T.suspensionMap k d ≫
          T.suspensionMap (k + d)) ≫ (hh (k + d + 1)).spectrumHom
      rw [Category.assoc, Category.assoc, nat (Nat.add_right_comm k 1 d), reassoc_of% ih,
        (hh (k + d)).spectrumHom_comp_lowerMap (hh (k + d + 1)) (hc (k + d))]
  obtain ⟨θ, hθ⟩ := key d
  rw [← hx, ← SequentialSpectrum.Hom.homotopyGroupMap_comp, hθ,
    SequentialSpectrum.Hom.homotopyGroupMap_comp, hd, map_one]

end ReflectionLift

end SymmetryType.Stabilization
