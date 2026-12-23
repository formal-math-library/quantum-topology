import Canon.Lemmas.Soergel.Yified.TautologicalConjugation
import Canon.Lemmas.Soergel.Yified.TautologicalStabilisation
import Canon.Lemmas.Soergel.Yified.Components
import Canon.Lemmas.Soergel.Yified.TautologicalEquiv
import Canon.Lemmas.Soergel.Yified.TautologicalHomology
import Canon.Lemmas.Soergel.Yified.XIdentification
import Canon.Lemmas.Soergel.Invariance
import Canon.Braid.Closure

/-!
# Invariance of the tautological operators of knots

The y-ified homologies of two braid words with the same knot as closure are related by
`Soergel.TautologicalRel`.

## Main results

* `Soergel.tautologicalRel_of_isClosure`.
-/

open scoped Manifold

noncomputable section

namespace Soergel

open BimoduleComplex TwistedAction

variable (k : Type) [CommRing k] {ι : Type}

theorem tautologicalRel_refl (x : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) :
    TautologicalRel k x x := by
  refine ⟨Iff.rfl, fun r hσ r' hσ' => ⟨0, 0, 0, LinearEquiv.refl k _,
    isMarkovShift_of_exponentSum_eq x.2.2 x.2.2 rfl, fun a j b => by simp, ?_⟩⟩
  have hy := (rouquierAction k x.1 x.2.1).yAct_eq_of_sameCycle (hσ' r)
  have hx := (rouquierAction k x.1 x.2.1).xAct_eq_of_sameCycle (hσ' r)
  have hθ : (rouquierAction k x.1 x.2.1).thetaAct r = (rouquierAction k x.1 x.2.1).thetaAct r' := by
    classical
    exact eq_of_sameCycle (F := (rouquierAction k x.1 x.2.1).thetaAct)
      (fun i => labelledTheta_apply_perm k x.2.1 (Quotient.mk _) i) (hσ' r)
  refine ⟨?_, ?_, ?_, fun l => ?_⟩
  · rw [hx]; rfl
  · rw [hy]; rfl
  · rw [hθ]; rfl
  · rw [(rouquierAction k x.1 x.2.1).tautologicalHomology_eq_of_sameCycle hσ hσ' l]; rfl

variable {k}

theorem TautologicalRel.symm {x y : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)}
    (h : TautologicalRel k x y) : TautologicalRel k y x := by
  refine ⟨h.1.symm, fun r' hσ' r hσ => ?_⟩
  obtain ⟨Δa, Δj, Δb, e, hs, hp, hx, hy, ht, hF⟩ := h.2 r hσ r' hσ'
  refine ⟨-Δa, -Δj, -Δb, e.symm, hs.symm, fun a j b => ?_, intertwine_symm k e hx,
    intertwine_symm k e hy, intertwine_symm k e ht, fun l => intertwine_symm k e (hF l)⟩
  have := congrArg (Submodule.map e.symm.toLinearMap) (hp (a + -Δa) (j + -Δj) (b + -Δb))
  simpa [← Submodule.map_comp] using this.symm

theorem TautologicalRel.trans {x y z : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)}
    (h : TautologicalRel k x y) (h' : TautologicalRel k y z) : TautologicalRel k x z := by
  refine ⟨h.1.trans h'.1, fun r hσ r'' hσ'' => ?_⟩
  obtain ⟨r', hσ'⟩ := h.1.mp ⟨r, hσ⟩
  obtain ⟨Δa, Δj, Δb, e, hs, hp, hx, hy, ht, hF⟩ := h.2 r hσ r' hσ'
  obtain ⟨Δa', Δj', Δb', e', hs', hp', hx', hy', ht', hF'⟩ := h'.2 r' hσ' r'' hσ''
  refine ⟨Δa + Δa', Δj + Δj', Δb + Δb', e.trans e', hs.trans hs', fun a j b => ?_,
    intertwine_trans k e e' hx hx', intertwine_trans k e e' hy hy',
    intertwine_trans k e e' ht ht', fun l => intertwine_trans k e e' (hF l) (hF' l)⟩
  rw [LinearEquiv.coe_trans, Submodule.map_comp, hp, hp']
  simp only [add_assoc]

variable (k) (ι) in
/-- The relation is an equivalence relation. -/
theorem tautologicalRel_equivalence : Equivalence (TautologicalRel k (ι := ι)) :=
  ⟨tautologicalRel_refl k, fun h => h.symm, fun h h' => h.trans h'⟩

variable (k)

/-- Two words of one braid are related. -/
theorem tautologicalRel_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)} (lab : Fin n → ι)
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    TautologicalRel k (⟨n, w, lab⟩ : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι))
      ⟨n, w', lab⟩ := by
  have key : ∀ {τ : Equiv.Perm (Fin n)} (T : TwistedAction (rouquierEH k n w) τ)
      (r : Fin n) (hσ : ∀ i, τ.SameCycle r i),
      ∀ (hτ : τ = (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w')))⁻¹)
        (r' : Fin n)
        (hσ' : ∀ i, ((Braid.BraidGroup.toPerm n
          (Braid.BraidGroup.mk n (FreeGroup.mk w')))⁻¹).SameCycle r' i),
      let T' := rouquierAction k n w'
      ∃ (Δa Δj Δb : ℤ) (e : T.YifiedHomology ≃ₗ[k] T'.YifiedHomology),
        IsMarkovShift (⟨n, w, lab⟩ : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι))
          ⟨n, w', lab⟩ Δa Δj Δb ∧
        (∀ a j b : ℤ, (T.homologyPiece a j b).map e.toLinearMap =
          T'.homologyPiece (a + Δa) (j + Δj) (b + Δb)) ∧
        e.toLinearMap ∘ₗ T.xAct r = T'.xAct r' ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ T.yAct (Quotient.mk _ r) = T'.yAct (Quotient.mk _ r') ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ T.thetaAct r = T'.thetaAct r' ∘ₗ e.toLinearMap ∧
        ∀ l : ℕ, e.toLinearMap ∘ₗ
            T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l =
          T'.tautologicalHomology (fun _ => r') (mk_eq_of_forall_sameCycle hσ') l ∘ₗ
              e.toLinearMap := by
    intro τ T r hσ hτ r' hσ'
    subst hτ
    obtain ⟨-, hrefl⟩ := tautologicalRel_refl k
      (⟨n, w', lab⟩ : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι))
    obtain ⟨e, hp, hy, hn, hF⟩ := T.exists_tautologicalEquiv_of_htpyEquiv (rouquierAction k n w')
      (isHomBounded_rouquierEH w) (isHomBounded_rouquierEH w')
      (htpyEquiv_rouquierBraid_of_mk_eq h) (htpyEquiv_rouquierBraid_mk k n w') r hσ
    obtain ⟨Δa, Δj, Δb, e', hs', hp', hx', hy', ht', hF'⟩ := hrefl r hσ r' hσ'
    refine ⟨Δa, Δj, Δb, e.trans e',
      by simpa using (isMarkovShift_of_exponentSum_eq lab lab (by rw [h])).trans hs',
      fun a j b => ?_, intertwine_trans k e e' (hn r).1 hx',
      intertwine_trans k e e' (hy _) hy', intertwine_trans k e e' (hn r).2 ht',
      fun l => intertwine_trans k e e' (hF l) (hF' l)⟩
    rw [LinearEquiv.coe_trans, Submodule.map_comp, hp, hp']
  refine ⟨by simp only [h], fun r hσ r' hσ' => ?_⟩
  exact key (rouquierAction k n w) r hσ (by rw [h]) r' hσ'

/-- Words with one knot as closure are related. -/
theorem tautologicalRel_of_isClosure {n n' : ℕ} {β : List (Fin (n - 1) × Bool)}
    {β' : List (Fin (n' - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk β)) L)
    (hL' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk β')) L) :
    TautologicalRel k (⟨n, β, fun _ => 0⟩ : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → Fin 1))
      ⟨n', β', fun _ => 0⟩ := by
  obtain ⟨w, C, hw, ⟨f, hC⟩, hCL⟩ := hL
  obtain ⟨w', C', hw', ⟨f', hC'⟩, hC'L⟩ := hL'
  refine (tautologicalRel_of_mk_eq k _ hw.symm).trans (TautologicalRel.trans ?_
    (tautologicalRel_of_mk_eq k _ hw'))
  exact Braid.rel_of_lMarkovEquiv (TautologicalRel k) (tautologicalRel_equivalence k (Fin 1))
    (fun _ _ _ lab _ h => tautologicalRel_of_mk_eq k lab h)
    (fun _ w₁ w₂ lab lab' _ _ => tautologicalRel_comm k _ w₁ w₂ lab lab')
    (fun n hn w e lab lab' _ _ _ => tautologicalRel_stabilisation k n hn w e lab lab')
    w w' _ _ (fun _ => rfl)
    (Braid.lMarkovEquiv_of_isotopic_closedBraids hC hC' (hCL.trans hC'L.symm) (fun _ => rfl)
      (fun _ => (Subsingleton.elim _ _)) (fun _ => rfl) fun _ => Subsingleton.elim _ _)

end Soergel
