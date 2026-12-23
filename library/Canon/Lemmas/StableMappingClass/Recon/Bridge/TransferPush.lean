/-
Transfers pushed along maps of fibrations over a connected base.
-/
import Canon.Lemmas.StableMappingClass.Recon.Transfer.Integral

/-!
# Pushing transfers along maps of fibrations

Along a map of fibrations over a connected base a transfer pushes forward to a transfer, for every
cocycle of degree two of the target: the value of the cocycle on the first chains is a cocycle of
degree zero of the base, so constant.  Hence, if the integral of a class of the target along every
transfer over the map is a multiple of a class of the base, so is the integral of the pulled-back
class upstairs a multiple of the pull-back of that class.

## Main results

* `StableMappingClass.FibreTransfer.IsTransfer.exists_map`: the pushed transfer.
* `StableMappingClass.FibreTransfer.IsTransfer.exists_integral_sub_mem`: the consequence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace StableMappingClass.FibreTransfer

open Classifying

variable {k : Type u} [CommRing k] {E E' B B' : SSet.{u}} {p : E ⟶ B} {p' : E' ⟶ B'}
  {g : E ⟶ E'} {f : B ⟶ B'} {e : E _⦋2⦌ → k} {e' : E' _⦋2⦌ → k} {r : k}
  {T : ∀ n, B _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (n + 2)}

/-- **A transfer over a connected base pushes forward** along a map of fibrations to a transfer,
for every cocycle of degree two of the target and some value. -/
theorem IsTransfer.exists_map (hT : IsTransfer p e r (𝟙 B) T) (hB : Subsingleton (SSet.π₀ B))
    (he' : SSet.coboundary e' = 0) (hg : g ≫ p' = p ≫ f) :
    ∃ r', IsTransfer p' e' r' f fun n σ => chainMap (g ▷ Δ[n]) (n + 2) (T n σ) := by
  classical
  let w : B _⦋0⦌ → k := fun v =>
    Finsupp.linearCombination k (lift (SSet.pullCochain g e')) (T 0 v)
  have hw : SSet.coboundary w = 0 := funext fun σ => by
    have h := value_coboundary (SSet.pullCochain g e') (T 1 σ)
    rw [hT.boundary, value_faces, SSet.coboundary_pullCochain, he'] at h
    refine h.symm.trans ?_
    rw [show lift (n := 1) (SSet.pullCochain g (0 : E' _⦋3⦌ → k)) = 0 from rfl,
      Finsupp.linearCombination_zero, LinearMap.zero_apply]
    rfl
  have hedge : ∀ ⦃v v' : B _⦋0⦌⦄ (_ : B.Edge v v'), w v = w v' := fun v v' l => by
    have h : w (B.δ 0 l.edge) - w (B.δ 1 l.edge) = 0 := by
      simpa [SSet.coboundary, Fin.sum_univ_two, sub_eq_add_neg] using congrFun hw l.edge
    rw [l.src_eq, l.tgt_eq, sub_eq_zero] at h
    exact h.symm
  obtain ⟨r', hr'⟩ : ∃ r', ∀ v, w v = r' := by
    rcases isEmpty_or_nonempty (B _⦋0⦌) with h | ⟨⟨v₀⟩⟩
    · exact ⟨0, fun v => (h.false v).elim⟩
    · exact ⟨w v₀, fun v =>
        congrArg (SSet.π₀.lift w hedge) (hB.elim (SSet.π₀.mk v) (SSet.π₀.mk v₀))⟩
  have hT' : IsTransfer p (SSet.pullCochain g e') r' (𝟙 B) T := { hT with value := hr' }
  refine ⟨r', ?_⟩
  have h := hT'.map (f := f) hg
  rwa [Category.id_comp] at h

/-- **The integral upstairs is a multiple of the pull-back**: if along every transfer over `f` the
integral of a cochain of the target is a multiple of `b` up to coboundaries, then so is the
integral of its pull-back along a transfer upstairs. -/
theorem IsTransfer.exists_integral_sub_mem (hT : IsTransfer p e r (𝟙 B) T)
    (hB : Subsingleton (SSet.π₀ B)) (he' : SSet.coboundary e' = 0) (hg : g ≫ p' = p ≫ f) {n : ℕ}
    {a : E' _⦋n + 2⦌ → k} {b : B' _⦋n⦌ → k}
    (hb : ∀ r' T', IsTransfer p' e' r' f T' →
      integral (T' n) a - r' • SSet.pullCochain f b ∈ coboundaries k B n) :
    ∃ r' : k, integral (T n) (SSet.pullCochain g a) - r' • SSet.pullCochain f b ∈
      coboundaries k B n := by
  obtain ⟨r', hr'⟩ := hT.exists_map hB he' hg
  refine ⟨r', ?_⟩
  have e₁ : integral (fun σ => chainMap (g ▷ Δ[n]) (n + 2) (T n σ)) a =
      integral (T n) (SSet.pullCochain g a) := funext fun σ => by
    rw [integral_apply, integral_apply, ← linearCombination_pullCochain]
    exact congrArg (fun φ => Finsupp.linearCombination k φ (T n σ)) (funext fun s => rfl)
  rw [← e₁]
  have h' := hb r' _ hr'
  exact h'

end StableMappingClass.FibreTransfer
