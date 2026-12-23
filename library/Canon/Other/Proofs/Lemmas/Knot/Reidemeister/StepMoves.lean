import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CuspEvent
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TangencyEvent
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TripleEvent

/-!
# Moves of marked codes from steps

The marked codes of two times joined by steps are equivalent by moves at crossings with the free
mark; near a cusp the codes on one side turn into those on the other by one first move.
-/

noncomputable section

open Set Filter Topology

namespace Canon.CurveFamily

variable {F : CurveFamily} {K : Type*} {μ : Fin F.numComponents × ℝ → K} {free : K} {τ σ τ₀ : ℝ}

/-- The components of the visits carried agree. -/
lemma Carries.comp_iff {C C' : Type} {P : C × Bool → Fin F.numComponents × ℝ}
    {Q : C' × Bool → Fin F.numComponents × ℝ} {ι : C → C'} {φ : C × Bool → C' × Bool}
    (h : F.Carries μ τ σ P Q ι φ) (x y : C × Bool) :
    (P x).1 = (P y).1 ↔ (Q (φ x)).1 = (Q (φ y)).1 := by
  rw [h.comp, h.comp]

variable {hτ : τ ∈ Icc (0 : ℝ) 1} {hσ : σ ∈ Icc (0 : ℝ) 1} {X Y : MarkedCode K}
  (hμ : ∀ p q, SameParam p q → μ p = μ q) (hX : X.IsProjectionOf (F.link hτ) μ)
  (hY : Y.IsProjectionOf (F.link hσ) μ)

include hμ hX hY

/-- Marked codes of times with the same crossings are isomorphic. -/
theorem IsSameStep.isIso (h : F.IsSameStep μ hτ hσ) : X.IsIso Y := by
  obtain ⟨C, P, Q, hP, hQ, hc⟩ := h
  exact MarkedCode.isIso_of_floor hX hY hμ hμ rfl hP hQ hc.comp_iff hc.floor
    (fun c => by simpa [planeCross_link] using hc.sign c) fun c => (hc.mark c).symm

/-- One crossing more with visits that follow each other is a first move. -/
theorem IsLoopStep.isMoveOne (h : F.IsLoopStep μ free hτ hσ) : X.IsMoveOne Y free := by
  obtain ⟨C, Q, P, b, hQ, hP, hc, hfree, hb, hgap⟩ := h
  exact MarkedCode.isMoveOne_of_adjacent hX hY hμ hμ rfl hQ hP hc.comp_iff hc.floor
    (fun c => by simpa [planeCross_link] using hc.sign c) (fun c => (hc.mark c).symm) hfree hb hgap

/-- Two crossings more that bound a bigon are a second move. -/
theorem IsBigonStep.isMoveTwo (h : F.IsBigonStep μ free hτ hσ) : X.IsMoveTwo Y free := by
  obtain ⟨C, Q, P, β, k, hQ, hP, hc, hopp, hfree, ⟨hA, hAgap⟩, hB, hBgap⟩ := h
  exact MarkedCode.isMoveTwo_of_adjacent_pair hX hY hμ hμ rfl hQ hP hc.comp_iff hc.floor
    (fun c => by simpa [planeCross_link] using hc.sign c)
    (by simpa [planeCross_link] using hopp) (fun c => (hc.mark c).symm) hfree hA hAgap hB hBgap

/-- A triangle slid is a third move. -/
theorem IsTriangleStep.isMoveThree (h : F.IsTriangleStep μ free hτ hσ) :
    X.IsMoveThree Y free := by
  obtain ⟨C, _, P, P', c₁, c₂, c₃, hP, hP', hc, ⟨h₁₂, h₂₃, h₁₃⟩, hcomp, hnext, hM, hB, hfree⟩ := h
  refine MarkedCode.isMoveThree_of_triangle hX hY hμ hμ hP hP' (Equiv.refl _) (Equiv.refl _)
    hcomp h₁₂ h₂₃ h₁₃ (p := fun c => decide (0 < F.cross τ (P (c, true)) (P (c, false))))
    (fun c => by simp [planeCross_link]) (fun c => by simpa [planeCross_link] using hc.sign c)
    (fun x _ => ((hcomp _).symm.trans (hc.comp x))) (fun x hx hpos => (hnext x hx hpos).2)
    hc.floor hM hB (fun c => hc.mark c) hfree

omit hX hY in
/-- The marked codes of two times joined by steps are equivalent. -/
theorem moveEquiv_of_eqvGen (h : Relation.EqvGen (F.Step μ free) τ σ)
    (hX : X.IsProjectionOf (F.link hτ) μ) (hY : Y.IsProjectionOf (F.link hσ) μ) :
    MarkedCode.MoveEquiv (F.IsCode μ) free X Y := by
  induction h generalizing X Y with
  | rel τ σ h =>
    obtain ⟨_, _, -, -, h | h | h | h⟩ := h
    · exact .of_isIso ⟨_, hτ, hX⟩ ⟨_, hσ, hY⟩ (h.isIso hμ hX hY)
    · exact .of_move ⟨_, hτ, hX⟩ ⟨_, hσ, hY⟩ (Or.inl (h.isMoveOne hμ hX hY))
    · exact .of_move ⟨_, hτ, hX⟩ ⟨_, hσ, hY⟩ (Or.inr (Or.inl (h.isMoveTwo hμ hX hY)))
    · exact .of_move ⟨_, hτ, hX⟩ ⟨_, hσ, hY⟩ (Or.inr (Or.inr (h.isMoveThree hμ hX hY)))
  | refl τ =>
    obtain ⟨v, hlist, -⟩ := hX.2
    exact .of_isIso ⟨_, hτ, hX⟩ ⟨_, hσ, hY⟩ (MarkedCode.isIso_of_floor hX hY hμ hμ rfl hlist
      hlist (fun _ _ => .rfl) (fun _ _ _ _ => rfl) (fun _ => .rfl) fun _ => rfl)
  | symm τ σ _ ih => exact .symm _ _ (ih hY hX)
  | trans τ ρ σ h h' ih ih' =>
    rcases eq_or_ne τ ρ with rfl | hne
    · exact ih' hX hY
    obtain ⟨hρ, hg⟩ := ((eq_or_isGeneric_of_eqvGen h).resolve_left hne).2
    obtain ⟨E, hE⟩ := hg.exists_isProjectionOf
    obtain ⟨Z, -, hZ⟩ := MarkedCode.exists_isProjectionOf hE μ
    exact .trans _ _ _ (ih hX hZ) (ih' hZ hY)

omit hμ hX hY in
/-- If every time is joined to the times near it, the marked codes at the two ends are
equivalent. -/
theorem moveEquiv_of_isJoinedAt {h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1} {h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1}
    (hμ : F.IsMarking μ) (hF : ∀ τ ∈ Icc (0 : ℝ) 1, F.IsJoinedAt μ free τ) {D D' : MarkedCode K}
    (hD : D.IsProjectionOf (F.link h₀) μ) (hD' : D'.IsProjectionOf (F.link h₁) μ) :
    MarkedCode.MoveEquiv (F.IsCode μ) free D D' :=
  moveEquiv_of_eqvGen hμ.invariant (eqvGen_of_isJoinedAt hF hD.1.1 hD'.1.1) hD hD'

omit hμ hX hY in
/-- Near the time of a cusp the links at other times are in general position, those on one side
have one code, and each code on the other side turns into it by one first move. -/
theorem IsCuspAt.exists_isReidemeisterOne (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    {x : Fin F.numComponents × ℝ} (h : F.IsCuspAt τ₀ x) :
    ∃ (η : ℝ) (κ σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (D₀ : LinkDiagram), 0 < η ∧
      Metric.ball τ₀ η ⊆ Icc (0 : ℝ) 1 ∧ σ ∈ Metric.ball τ₀ η ∧ 0 < κ * (σ - τ₀) ∧
      D₀.IsProjectionOf (F.link hσ) ∧
      (∀ τ ∈ Metric.ball τ₀ η, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → (F.link hτ).IsGeneric) ∧
      ∀ τ ∈ Metric.ball τ₀ η, ∀ (hτ : τ ∈ Icc (0 : ℝ) 1) (D : LinkDiagram),
        D.IsProjectionOf (F.link hτ) → (0 ≤ κ * (τ - τ₀) → D.IsIso D₀) ∧
          (κ * (τ - τ₀) < 0 → D.IsReidemeisterOne D₀) := by
  obtain ⟨η, κ, σ, hσ, hη, hball, hσb, hσside, hgσ, hgen, hside⟩ :=
    h.exists_loopStep hτ₀ (isMarking_const ()) (free := ()) (Eventually.of_forall fun _ => rfl)
  obtain ⟨D₀, hD₀⟩ := hgσ.exists_isProjectionOf
  obtain ⟨X₀, rfl, hX₀⟩ := MarkedCode.exists_isProjectionOf hD₀ fun _ => ()
  refine ⟨η, κ, σ, hσ, X₀.diagram, hη, hball, hσb, hσside, hD₀, hgen,
    fun τ hτb hτ D hD => ?_⟩
  obtain ⟨X, rfl, hX⟩ := MarkedCode.exists_isProjectionOf hD fun _ => ()
  exact ⟨fun hs => (((hside τ hτb hτ).1 hs).isIso (fun _ _ _ => rfl) hX hX₀).toDiagram,
    fun hs => (((hside τ hτb hτ).2 hs).isMoveOne (fun _ _ _ => rfl) hX hX₀).toDiagram⟩

end Canon.CurveFamily
