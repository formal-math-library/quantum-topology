import Canon.Lemmas.StableHomotopy.ShiftCollapse

/-!
# The map from the suspension of `MTH` to its shift through the structure maps

The permutations of `q` letters act on the space `MTH_q` by permuting the first `q` coordinates.
The map `λ : MTH ∧ S¹ → MTH[1]` makes the circle a new first coordinate and the structure map makes
it a new last one.  So in every level `λ` is, up to homotopy, the structure map followed by the
cyclic permutation that puts the last coordinate first, as `λ` is defined for symmetric spectra.

## Main definitions

* `SymmetryType.Stabilization.permute`: the action of the permutations on `MTH_q`.

## Main statements

* `SymmetryType.Stabilization.homotopicRel_madsenTillmannShift`.
-/

open CategoryTheory Matrix
open scoped unitInterval

noncomputable section

namespace StiefelThom

variable {Γ Γ' P P' : Type} [Group Γ] [Group Γ'] {c : Bool} {q n : ℕ}

/-- The point with the coordinate `i` in the place `π i`, for the first `q` coordinates `i`. -/
def Disc.permute (π : Equiv.Perm (Fin q)) (x : Disc P c q n n) : Disc P c q n n :=
  ⟨(x.1.1, x.1.2.1.submatrix (π.symm.sumCongr (Equiv.refl _)) id,
      x.1.2.2 ∘ π.symm.sumCongr (Equiv.refl _)), by
    have h (v w : Fin q ⊕ Fin n → ℝ) : (v ∘ π.symm.sumCongr (Equiv.refl _)) ⬝ᵥ
        (w ∘ π.symm.sumCongr (Equiv.refl _)) = v ⬝ᵥ w :=
      Equiv.sum_comp (π.symm.sumCongr (Equiv.refl _)) fun i => v i * w i
    exact ⟨Matrix.ext fun i j => (h _ _).trans (congrFun (congrFun x.2.1 i) j),
      fun hc => funext fun i => (h _ _).trans (congrFun (x.2.2.1 hc) i),
      (h _ _).trans_le x.2.2.2⟩⟩

theorem Disc.permute_dotProduct (π : Equiv.Perm (Fin q)) (x : Disc P c q n n) :
    (Disc.permute π x).1.2.2 ⬝ᵥ (Disc.permute π x).1.2.2 = x.1.2.2 ⬝ᵥ x.1.2.2 :=
  Equiv.sum_comp (π.symm.sumCongr (Equiv.refl _)) fun i => x.1.2.2 i * x.1.2.2 i

theorem Disc.continuous_permute [TopologicalSpace P] (π : Equiv.Perm (Fin q)) :
    Continuous (Disc.permute π : Disc P c q n n → Disc P c q n n) := by
  have hval : Continuous fun x : Disc P c q n n => x.1 := continuous_subtype_val
  exact Continuous.subtype_mk (hval.fst.prodMk ((hval.snd.fst.matrix_submatrix _ _).prodMk
    (continuous_pi fun i => (continuous_apply _).comp hval.snd.snd))) _

/-- Permutations of the first coordinates commute with stabilization. -/
theorem Disc.permute_stab (π : Equiv.Perm (Fin q)) (g : P → P') (x : Disc P c q n n) :
    Disc.permute π (Disc.stab g x) = Disc.stab g (Disc.permute π x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext (Matrix.ext fun i k => ?_) (funext fun i => ?_)))
  all_goals
    rcases i with i | j
    · rfl
    · induction j using Fin.cases <;> rfl

variable [MulAction Γ P] [MulAction Γ' P']

/-- The action of a permutation of the first coordinates on the Thom space. -/
def Space.permute (ρ : Γ →* orthogonalGroup (Fin n) ℝ) (π : Equiv.Perm (Fin q)) :
    Space ρ P c n q → Space ρ P c n q :=
  Quotient.map' (Sum.map (Disc.permute π) id) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with x | u
        exacts [(Disc.permute_dotProduct π x).trans h.1, trivial]
      · rcases b with x | u
        exacts [(Disc.permute_dotProduct π x).trans h.2, trivial]
    · refine Or.inr ⟨γ, ?_⟩
      rcases a with x | u <;> rfl)

theorem Space.continuous_permute [TopologicalSpace P] (ρ : Γ →* orthogonalGroup (Fin n) ℝ)
    (π : Equiv.Perm (Fin q)) : Continuous (Space.permute ρ π : Space ρ P c n q → _) :=
  ((Disc.continuous_permute π).sumMap continuous_id).quotient_map' _

theorem Space.permute_stab {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ))
    {g : P → P'} (hg : ∀ γ p, g (γ • p) = φ γ • g p) (π : Equiv.Perm (Fin q))
    (z : Space ρ P c n q) :
    Space.permute ρ' π (Space.stab hρ hg z) = Space.stab hρ hg (Space.permute ρ π z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ') (Disc.permute_stab π g x)
    · rfl

end StiefelThom

namespace SymmetryType.Stabilization

open SequentialSpectrum StiefelThom

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization) {q : ℕ}

/-- The action of a permutation of the first `q` coordinates on `MTH_q`. -/
def permute (π : Equiv.Perm (Fin q)) : C(T.madsenTillmann.space q, T.madsenTillmann.space q) :=
  ⟨Quot.lift (fun a : Σ k, (T.madsenTillmannSuspension k).space q =>
      (Quot.mk (T.StageRel q) ⟨a.1, Space.permute (T.ρ a.1) π a.2⟩ : T.madsenTillmann.space q))
      fun a b h => by
        subst h
        refine Quot.sound (congrArg (Sigma.mk (a.1 + 1)) ?_)
        exact Space.permute_stab (φ := T.incl a.1) (fun γ => congrArg Subtype.val (T.ρ_incl a.1 γ))
          (fun γ z => MilnorJoin.mapFun_smul (T.incl a.1) γ z) π a.2,
    continuous_quot_lift _ (continuous_sigma fun k => continuous_quot_mk.comp
      (continuous_sigmaMk.comp (Space.continuous_permute (T.ρ k) π)))⟩

/-- **The map `λ : MTH ∧ S¹ → MTH[1]` through the structure maps**: in every level it is homotopic,
relative to the base point, to the structure map followed by the cyclic permutation that puts the
last coordinate first. -/
theorem homotopicRel_madsenTillmannShift :
    (Hom.app T.madsenTillmannShift q : C(T.madsenTillmann.suspension.space q,
        T.madsenTillmann.space (q + 1))).HomotopicRel
      ((T.permute (finRotate (q + 1))).comp (T.madsenTillmann.suspensionCollapse q))
      {T.madsenTillmann.suspension.base q} := by
  obtain ⟨M, hM, hπ, -⟩ := exists_permPath (finRotate (q + 1)).symm
  have hb (n : ℕ) (f : Fin (q + 1) ⊕ Fin n → ℝ) :
      leftBlock n (M 0) *ᵥ f = f ∘ (finRotate (q + 1)).symm.sumCongr (Equiv.refl _) := by
    rw [leftBlock_mulVec, hπ]
    funext i
    rcases i with i | i <;> rfl
  refine T.homotopicRel_of_sweep ⟨fun _ => M 0, continuous_const⟩ (fun _ => hM 0)
    (fun k x t => ?_) fun k x t => ?_
  · refine congrArg (fun y => Quot.mk (T.StageRel (q + 1)) ⟨k, y⟩) ?_
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · refine congrArg (Space.mk _) (Disc.sweep_zero (hM 0) (fun f a => ?_) t x).symm
        rw [hb]
        funext i
        rcases i with i | i
        · induction i using Fin.cases with
          | zero =>
            show snoc f a (.inl ((finRotate (q + 1)).symm 0)) = _
            rw [(Equiv.symm_apply_eq _).2 finRotate_last.symm]
            simp
          | succ i =>
            show snoc f a (.inl ((finRotate (q + 1)).symm i.succ)) = _
            rw [(Equiv.symm_apply_eq _).2 (show i.succ = finRotate (q + 1) i.castSucc by simp)]
            simp
        · simp
      · rfl
  · refine congrArg (fun y => Quot.mk (T.StageRel (q + 1)) ⟨k, y⟩) ?_
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_)))
        · exact Matrix.transpose_injective (funext fun j => (hb _ ((snocRow x.1.2.1)ᵀ j)).symm)
        · refine Eq.trans (congrArg (· ∘ _) ?_) (hb _ _).symm
          show snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) =
            snoc (√(1 - ((1 : I) : ℝ) * (2 * (t : ℝ) - 1) ^ 2) • x.1.2.2)
              ((2 * (t : ℝ) - 1) * √(1 - (1 - ((1 : I) : ℝ)) * (x.1.2.2 ⬝ᵥ x.1.2.2)))
          simp [Pi.smul_def]
      · rfl

end SymmetryType.Stabilization
