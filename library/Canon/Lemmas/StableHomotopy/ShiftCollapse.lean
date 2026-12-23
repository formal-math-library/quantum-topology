import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.Lemmas.StableHomotopy.SuspensionToShift

/-!
# The circle as a new coordinate of `MTH` is a weak equivalence

The map `MTH ∧ S¹ → MTH[1]` that makes the circle a new coordinate is, through the sweep of
`Canon.Lemmas.StableHomotopy.LineSweep` in every stage of the colimit, homotopic in every level to
the structure map or to that with the circle reversed, so it is a weak equivalence.

## Main statements

* `SymmetryType.Stabilization.weakEquivalences_madsenTillmannShift`.
-/

open CategoryTheory Matrix
open scoped unitInterval Topology

noncomputable section

namespace SymmetryType.Stabilization

open SequentialSpectrum StiefelThom

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization) {q : ℕ} (M : C(I, Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))
  (hM : ∀ r, (M r)ᵀ * M r = 1)

/-- The sweep in every stage of `MTH`, at a time and a height. -/
def sweepFun (p : (I × I) × T.madsenTillmann.space q) : T.madsenTillmann.space (q + 1) :=
  Quot.liftOn p.2
    (fun a : Σ k, (T.madsenTillmannSuspension k).space q =>
      Quot.mk (T.StageRel (q + 1)) ⟨a.1, Space.sweep M hM (T.ρ a.1) (p.1, a.2)⟩)
    fun a b h => by
      subst h
      refine Quot.sound (congrArg (Sigma.mk (a.1 + 1)) ?_)
      exact Space.sweep_stab M hM (φ := T.incl a.1)
        (fun γ => congrArg Subtype.val (T.ρ_incl a.1 γ))
        (fun γ z => MilnorJoin.mapFun_smul (T.incl a.1) γ z) p.1 a.2

theorem continuous_sweepFun : Continuous (T.sweepFun M hM) :=
  isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_prod_sigma fun k =>
    continuous_quot_mk.comp (continuous_sigmaMk.comp (Space.continuous_sweep M hM (T.ρ k))))

theorem sweepFun_eq_base (r t : I) (z : T.madsenTillmann.space q)
    (h : z = T.madsenTillmann.base q ∨ t ∈ ({0, 1} : Set I)) :
    T.sweepFun M hM ((r, t), z) = T.madsenTillmann.base (q + 1) := by
  rcases h with rfl | h
  · rfl
  induction z using Quot.ind with
  | _ a =>
    exact (congrArg (fun y => Quot.mk (T.StageRel (q + 1)) ⟨a.1, y⟩)
      (Space.sweep_eq_base M hM (T.ρ a.1) r t a.2 (Or.inr h))).trans (T.stageRel_base (q + 1) a.1)

/-- The sweep as a homotopy of maps `MTH_q ∧ S¹ → MTH_{q+1}`. -/
def sweepHomotopy : C(I × T.madsenTillmann.suspension.space q, T.madsenTillmann.space (q + 1)) :=
  ⟨fun p => Quot.lift (fun zt : T.madsenTillmann.space q × I =>
      T.sweepFun M hM ((p.1, zt.2), zt.1))
      (fun _ _ h => (T.sweepFun_eq_base M hM p.1 _ _ h.1).trans
        (T.sweepFun_eq_base M hM p.1 _ _ h.2).symm) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right ((T.continuous_sweepFun M hM).comp
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd)))⟩

/-- The two ends of the sweep are homotopic relative to the base point. -/
theorem homotopicRel_of_sweep {f g : C(T.madsenTillmann.suspension.space q,
      T.madsenTillmann.space (q + 1))}
    (hf : ∀ k (x : (T.madsenTillmannSuspension k).space q) t,
      f (T.madsenTillmann.suspensionMk q (Quot.mk _ ⟨k, x⟩, t)) =
        Quot.mk (T.StageRel (q + 1)) ⟨k, Space.sweep M hM (T.ρ k) ((0, t), x)⟩)
    (hg : ∀ k (x : (T.madsenTillmannSuspension k).space q) t,
      g (T.madsenTillmann.suspensionMk q (Quot.mk _ ⟨k, x⟩, t)) =
        Quot.mk (T.StageRel (q + 1)) ⟨k, Space.sweep M hM (T.ρ k) ((1, t), x)⟩) :
    f.HomotopicRel g {T.madsenTillmann.suspension.base q} := by
  have hf' : ∀ z, T.sweepHomotopy M hM (0, z) = f z := Quot.ind fun ⟨z, t⟩ => by
    induction z using Quot.ind with
    | _ a => exact (hf a.1 a.2 t).symm
  have hg' : ∀ z, T.sweepHomotopy M hM (1, z) = g z := Quot.ind fun ⟨z, t⟩ => by
    induction z using Quot.ind with
    | _ a => exact (hg a.1 a.2 t).symm
  refine ⟨{
    toFun := T.sweepHomotopy M hM
    continuous_toFun := (T.sweepHomotopy M hM).continuous
    map_zero_left := hf'
    map_one_left := hg'
    prop' := ?_ }⟩
  rintro r _ rfl
  exact (T.sweepFun_eq_base M hM r _ _ (Or.inl rfl)).trans
    ((T.sweepFun_eq_base M hM 0 0 (T.madsenTillmann.base q) (Or.inl rfl)).symm.trans
      (hf' (T.madsenTillmann.suspension.base q)))

/-- The map `MTH ∧ S¹ → MTH[1]` that makes the circle a new coordinate is a weak equivalence. -/
theorem weakEquivalences_madsenTillmannShift :
    SequentialSpectrum.weakEquivalences T.madsenTillmannShift := by
  refine weakEquivalences_of_homotopicRel_suspensionCollapse _ fun q => ?_
  obtain ⟨M, hM, h0, h1⟩ := exists_sweepPath q
  have start : ∀ k (x : (T.madsenTillmannSuspension k).space q) t,
      Hom.app T.madsenTillmannShift q
          (T.madsenTillmann.suspensionMk q (Quot.mk _ ⟨k, x⟩, t)) =
        Quot.mk (T.StageRel (q + 1)) ⟨k, Space.sweep M hM (T.ρ k) ((0, t), x)⟩ := fun k x t => by
    refine congrArg (fun y => Quot.mk (T.StageRel (q + 1)) ⟨k, y⟩) ?_
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk _) (Disc.sweep_zero (hM 0) (h0 _) t x).symm
      · rfl
  rcases h1 with h1 | h1
  · refine Or.inl (T.homotopicRel_of_sweep M hM start fun k x t => ?_)
    refine congrArg (fun y => Quot.mk (T.StageRel (q + 1)) ⟨k, y⟩) ?_
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk _) (Disc.sweep_one (hM 1) (ε := 1) (t := t) (u := t)
          (fun f a => by rw [h1, one_mul]) (one_mul _).symm (one_mul 1) x).symm
      · rfl
  · refine Or.inr (T.homotopicRel_of_sweep M hM start fun k x t => ?_)
    refine congrArg (fun y => Quot.mk (T.StageRel (q + 1)) ⟨k, y⟩) ?_
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk _) (Disc.sweep_one (hM 1) (ε := -1) (t := t) (u := σ t)
          (fun f a => by rw [h1, neg_one_mul]) (by rw [unitInterval.coe_symm_eq]; ring)
          (by norm_num) x).symm
      · rfl

end SymmetryType.Stabilization
