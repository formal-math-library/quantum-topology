/-
The coproduct in the quantum torus of the twice punctured disc.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck
import Canon.QuantumGroup.BorelDouble.Coproduct
import Canon.QuantumGroup.ClusterRealisation.HalfTwist.Inclusion
import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix

/-!
# The coproduct and the amalgamation

An exponent of two punctured discs comes from the twice punctured disc if its two halves agree on
the glued column.  The partial products along paths in the images of the coproducts of the
generators do, so the coproduct takes its values there.

* `QuantumGroup.ClusterRealisation.pathExponent_boundary`: partial paths on the columns `x = 0`.
* `QuantumGroup.ClusterRealisation.tensorEmbedding_comul_mem`: the coproduct lands in `Z_n`.
-/

universe u

namespace QuantumGroup.ClusterRealisation

open Cluster Skein TensorProduct

variable {n : ℕ}

/-- A piece of a path at a vertex with `x = 0`: the path has only its two ends there. -/
theorem pathExponent_boundary (s t : Bool) (i : Fin n) {j : ℕ} (hj : j ≤ 2 * (i : ℕ) + 3)
    (p : TriangleVertex (n + 1)) (hp : 0 < p.y) (hx : p.x = 0) :
    pathExponent s i j ⟨t, p, hp⟩ =
      if (t = s ∧ p.z = (i : ℕ) + 1 ∧ 0 < j) ∨
          (t = !s ∧ p.y = (i : ℕ) + 1 ∧ j = 2 * (i : ℕ) + 3) then 1 else 0 := by
  have := i.isLt
  have := p.sum_eq
  have hl : ∀ l : Fin (2 * (i : ℕ) + 3), (⟨t, p, hp⟩ : DiscVertex n) = pathVertex s i l ↔
      (t = s ∧ p.z = (i : ℕ) + 1 ∧ (l : ℕ) = 0) ∨
        (t = !s ∧ p.y = (i : ℕ) + 1 ∧ (l : ℕ) = 2 * (i : ℕ) + 2) := by
    intro l
    have := l.isLt
    unfold pathVertex
    split_ifs with h <;> simp only [DiscVertex.ext_iff, TriangleVertex.ext_iff] <;>
      cases s <;> cases t <;> simp [-Fin.val_eq_zero_iff] <;> omega
  rw [pathExponent, Finset.sum_apply,
    Finset.sum_congr rfl fun l _ => (Pi.single_apply _ _ _).trans (if_congr (hl l) rfl rfl),
    Finset.sum_filter]
  split_ifs with h
  · rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * (i : ℕ) + 3))]
      · rw [if_pos h₃, if_pos (Or.inl ⟨h₁, h₂, rfl⟩)]
      · intro l _ hne
        have : (l : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
        split_ifs with h₄ h₅ <;> try rfl
        rcases h₅ with ⟨a, -, c⟩ | ⟨a, -, c⟩
        · omega
        · rw [h₁] at a
          cases s <;> simp at a
      · simp
    · rw [Finset.sum_eq_single (⟨2 * (i : ℕ) + 2, by omega⟩ : Fin (2 * (i : ℕ) + 3))]
      · rw [if_pos (show 2 * (i : ℕ) + 2 < j by omega), if_pos (Or.inr ⟨h₁, h₂, rfl⟩)]
      · intro l _ hne
        have : (l : ℕ) ≠ 2 * (i : ℕ) + 2 := fun h => hne (Fin.ext h)
        split_ifs with h₄ h₅ <;> try rfl
        rcases h₅ with ⟨a, -, c⟩ | ⟨a, -, c⟩
        · rw [h₁] at a
          cases s <;> simp at a
        · omega
      · simp
  · refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with h₄ h₅ <;> try rfl
    rcases h₅ with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact absurd (Or.inl ⟨a, b, by omega⟩) h
    · exact absurd (Or.inr ⟨a, b, by omega⟩) h

/-- The halves `a`, `b` agree on the glued column. -/
def AgreeOnArc (a b : DiscVertex n → ℤ) : Prop :=
  ∀ p r : TriangleVertex (n + 1), p.x = 0 → r.x = 0 → r.y = p.z → ∀ (hp : 0 < p.y) (hr : 0 < r.y),
    a ⟨true, r, hr⟩ = b ⟨false, p, hp⟩

/-- Halves that agree on the glued column come from the twice punctured disc. -/
theorem exists_exponentPullback_eq {a b : DiscVertex n → ℤ} (h : AgreeOnArc a b) :
    ∃ c, exponentPullback n c = Sum.elim a b := by
  refine ⟨fun u => Sum.elim a b u.val, funext fun x => ?_⟩
  show Sum.elim a b (amalgMap n x).val = _
  obtain u | ⟨t, p, hp⟩ := x
  · rfl
  by_cases hg : t = false ∧ p.x = 0
  · obtain ⟨rfl, hx⟩ := hg
    rw [amalgMap, dif_pos ⟨rfl, hx⟩]
    exact h p _ hx rfl rfl hp _
  · rw [amalgMap, dif_neg hg]

/-- Two partial paths with the same end on the glued column. -/
theorem agreeOnArc_pieces (s : Bool) (i : Fin n) {j j' : ℕ} (hj : j ≤ 2 * (i : ℕ) + 3)
    (hj' : j' ≤ 2 * (i : ℕ) + 3)
    (h₁ : s = true → (0 < j ↔ j' = 2 * (i : ℕ) + 3))
    (h₂ : s = false → (j = 2 * (i : ℕ) + 3 ↔ 0 < j')) :
    AgreeOnArc (pathExponent s i j) (pathExponent s i j') := fun p r hx hrx hry hp hr => by
  have := p.sum_eq
  have := r.sum_eq
  rw [pathExponent_boundary s true i hj r hr hrx, pathExponent_boundary s false i hj' p hp hx]
  refine if_congr ?_ rfl rfl
  cases s <;> simp at h₁ h₂ ⊢ <;> omega

variable {k : Type u} [Field k] (v : kˣ)

/-- The product of monomials of the two discs, if they agree on the glued column, is in `Z_n`. -/
theorem factor_mul_mem {a b : DiscVertex n → ℤ} (h : AgreeOnArc a b) :
    firstFactor v (QuantumTorus.e v _ a) * secondFactor v (QuantumTorus.e v _ b) ∈
      (inclusion v n).range := by
  obtain ⟨c, hc⟩ := exists_exponentPullback_eq h
  refine ⟨TwiceTorus.monomial v c, ?_⟩
  show inclusion v n (QuantumTorus.e v _ c) = _
  refine (QuantumTorus.map_e _ _ c).trans ?_
  rw [hc, firstFactor, secondFactor, QuantumTorus.map_e, QuantumTorus.map_e,
    QuantumTorus.e_mul_e,
    show firstExponent n a = Sum.elim a (0 : DiscVertex n → ℤ) from rfl,
    show secondExponent n b = Sum.elim (0 : DiscVertex n → ℤ) b from rfl, form_doubleMatrix,
    ← Sum.elim_add_add, add_zero, zero_add]
  simp

/-- **The amalgamation is compatible with the coproduct.** -/
theorem tensorEmbedding_comul_mem {a₀ b₀ : k} (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k _ n i) = a₀ • pathImage v false i ∧
      ι (BorelDouble.F k _ n i) = b₀ • pathImage v true i.rev ∧
      ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i)
    (x : BorelDouble k (v ^ 2) n) :
    tensorEmbedding v ι (BorelDouble.comul k (v ^ 2) n x) ∈ (inclusion v n).range := by
  let g := ((tensorEmbedding v ι).comp (BorelDouble.comul k (v ^ 2) n)).comp
    (BorelDouble.mk k (v ^ 2) n)
  suffices h : ∀ y, g y ∈ (inclusion v n).range by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (BorelDouble.Rel k (v ^ 2) n) x
    exact h y
  have ht : ∀ y z, tensorEmbedding v ι (y ⊗ₜ[k] z) = firstFactor v (ι y) * secondFactor v (ι z) :=
    fun y z => Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hgen : ∀ t, tensorEmbedding v ι (BorelDouble.comulGen k (v ^ 2) n t) ∈
      (inclusion v n).range := by
    have hinv : ∀ (a : DiscVertex n → ℤ) (y z : BorelDouble k (v ^ 2) n),
        ι y = QuantumTorus.e v _ a → z * y = 1 → ι z = QuantumTorus.e v _ (-a) := by
      intro a y z hy h
      have h' : QuantumTorus.e v (quiverForm (discMatrix n)) a * QuantumTorus.e v _ (-a) = 1 := by
        have := form_discMatrix_swap a a
        rw [QuantumTorus.e_mul_e, map_neg, show quiverForm (discMatrix n) a a = 0 by omega,
          add_neg_cancel, QuantumTorus.e_zero]
        simp
      rw [← mul_one (ι z), ← h', ← mul_assoc, ← hy, ← map_mul, h, map_one, one_mul]
    have neg : ∀ {a b : DiscVertex n → ℤ}, AgreeOnArc a b → AgreeOnArc (-a) (-b) :=
      fun h p r h₁ h₂ h₃ hp hr => congrArg Neg.neg (h p r h₁ h₂ h₃ hp hr)
    have hone : ∀ a, AgreeOnArc a (0 : DiscVertex n → ℤ) →
        firstFactor v (QuantumTorus.e v _ a) ∈ (inclusion v n).range := fun a h => by
      simpa [QuantumTorus.e_zero] using factor_mul_mem v h
    have hone' : ∀ b, AgreeOnArc (0 : DiscVertex n → ℤ) b →
        secondFactor v (QuantumTorus.e v _ b) ∈ (inclusion v n).range := fun b h => by
      simpa [QuantumTorus.e_zero] using factor_mul_mem v h
    have hK : ∀ i : Fin n, AgreeOnArc (exponentK i) (exponentK i) := fun i =>
      agreeOnArc_pieces false i le_rfl le_rfl (by simp) (by intro; omega)
    have hK' : ∀ i : Fin n, AgreeOnArc (exponentK' i) (exponentK' i) := fun i =>
      agreeOnArc_pieces true i.rev le_rfl le_rfl (by intro; omega) (by simp)
    intro t
    cases t with
    | E i =>
      simp only [BorelDouble.comulGen, map_add, ht, map_one, mul_one, (hι i).1, (hι i).2.2.1,
        pathImage, imageK, map_smul, map_sum, mul_smul_comm, Finset.mul_sum]
      refine add_mem (Subalgebra.smul_mem _ (sum_mem fun j hj => ?_) _)
        (Subalgebra.smul_mem _ (sum_mem fun j hj => ?_) _) <;> rw [Finset.mem_Icc] at hj
      · refine hone _ ?_
        have := agreeOnArc_pieces false i (j := j) (j' := 0) (by omega) (by omega) (by simp)
          (by intro; omega)
        rwa [pathExponent_zero] at this
      · exact factor_mul_mem v (agreeOnArc_pieces false i le_rfl (by omega) (by simp)
          (by intro; omega))
    | F i =>
      simp only [BorelDouble.comulGen, map_add, ht, map_one, one_mul, (hι i).2.1, (hι i).2.2.2,
        pathImage, imageK', map_smul, map_sum, smul_mul_assoc, Finset.sum_mul]
      refine add_mem (Subalgebra.smul_mem _ (sum_mem fun j hj => ?_) _)
        (Subalgebra.smul_mem _ (sum_mem fun j hj => ?_) _) <;> rw [Finset.mem_Icc] at hj
      · exact factor_mul_mem v (agreeOnArc_pieces true i.rev (by omega) le_rfl (by intro; omega)
          (by simp))
      · refine hone' _ ?_
        have := agreeOnArc_pieces true i.rev (j := 0) (j' := j) (by omega) (by omega)
          (by intro; omega) (by simp)
        rwa [pathExponent_zero] at this
    | K i =>
      simp only [BorelDouble.comulGen, ht, (hι i).2.2.1, imageK]
      exact factor_mul_mem v (hK i)
    | Kinv i =>
      simp only [BorelDouble.comulGen, ht]
      rw [hinv _ _ (BorelDouble.Kinv k _ n i) (hι i).2.2.1 ((map_mul _ _ _).symm.trans
        ((BorelDouble.mk_rel k _ n (.Kinv_K i)).trans (map_one _)))]
      exact factor_mul_mem v (neg (hK i))
    | K' i =>
      simp only [BorelDouble.comulGen, ht, (hι i).2.2.2, imageK']
      exact factor_mul_mem v (hK' i)
    | K'inv i =>
      simp only [BorelDouble.comulGen, ht]
      rw [hinv _ _ (BorelDouble.K'inv k _ n i) (hι i).2.2.2 ((map_mul _ _ _).symm.trans
        ((BorelDouble.mk_rel k _ n (.K'inv_K' i)).trans (map_one _)))]
      exact factor_mul_mem v (neg (hK' i))
  intro y
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 t =>
    show tensorEmbedding v ι (RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k t)))
      ∈ _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    exact hgen t
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end QuantumGroup.ClusterRealisation
