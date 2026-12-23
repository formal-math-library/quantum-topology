/-
Alternating sums of configuration space integrals over a family of manifolds in pieces.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold3.KKT.Universality.Contraction
import Canon.Lemmas.Manifold3.KKT.Universality.Region

/-!
# Alternating sums of configuration space integrals

For `k` members, each either changed or not, let the manifold of a subset of changed members be
cut into one piece for each member and one for the rest, the pieces of the same state being
identified compatibly with the forms on pairs.  Then an arrangement of the points in which some
member has no point gives nothing to the alternating sum.  So the integrals of graphs with fewer
than `k` vertices cancel, and of those with `k` vertices only the arrangements with one point at
each member remain.

## Main results

* `Manifold3.SplitFamily.alternatingSum_eq_zero`;
* `Manifold3.SplitFamily.alternatingSum_eq_sum_perm`;
* `Manifold3.SplitFamily.alternatingSum_eq_product`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

open Jacobi Jacobi.Diagram

/-- The model space of a three-manifold. -/
private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sets `I` and `J` of changed members agree at a place: the rest, or a member. -/
def SameState {k : ℕ} (o : Option (Fin k)) (I J : Finset (Fin k)) : Prop :=
  ∀ i, o = some i → (i ∈ I ↔ i ∈ J)

/-- A manifold with a form on pairs for every set of changed members among `k`, each cut into a
piece for every member and one for the rest, with identifications of the pieces in the same
state which preserve orientations and carry the forms into each other. -/
structure SplitFamily (k : ℕ) where
  /-- The manifold of a set of changed members. -/
  manifold : Finset (Fin k) → BordismB.ClosedOrientedManifold 3
  /-- The form on pairs of its points. -/
  form : ∀ I, (q : (manifold I).carrier × (manifold I).carrier) →
    TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ
  /-- The piece of a member, or of the rest. -/
  piece : ∀ I, Option (Fin k) → Set (manifold I).carrier
  /-- The pieces are measurable. -/
  measurableSet_piece : ∀ I o, MeasurableSet[borel (manifold I).carrier] (piece I o)
  /-- Different pieces are disjoint. -/
  disjoint_piece : ∀ I, Pairwise (Disjoint on piece I)
  /-- The pieces cover the manifold. -/
  iUnion_piece : ∀ I, ⋃ o, piece I o = univ
  /-- The identification of pieces in the same state. -/
  change : ∀ I J o, SameState o I J →
    PartialDiffeomorph (𝓡 3) (𝓡 3) (manifold I).carrier (manifold J).carrier ∞
  /-- It is defined near the piece. -/
  piece_subset_source : ∀ I J o h, piece I o ⊆ (change I J o h).source
  /-- It carries the piece onto the piece. -/
  image_piece : ∀ I J o h, change I J o h '' piece I o = piece J o
  /-- It preserves orientation. -/
  preservesAt : ∀ I J o h, ∀ x ∈ (change I J o h).source,
    (manifold I).orientation.PreservesAt (manifold J).orientation (change I J o h) x
  /-- It carries the form at pairs of points of two pieces to the form. -/
  form_change : ∀ I J o o' h h', ∀ x ∈ piece I o, ∀ y ∈ piece I o', x ≠ y → ∀ a b : 𝔼 × 𝔼,
    form J (change I J o h x, change I J o' h' y)
      ![(mfderiv (𝓡 3) (𝓡 3) (change I J o h) x a.1,
          mfderiv (𝓡 3) (𝓡 3) (change I J o' h') y a.2),
        (mfderiv (𝓡 3) (𝓡 3) (change I J o h) x b.1,
          mfderiv (𝓡 3) (𝓡 3) (change I J o' h') y b.2)] =
      form I (x, y) ![a, b]

namespace SplitFamily

variable {k m : ℕ} (P : SplitFamily k)

/-- The integral over an arrangement of the points in the pieces, for a partition of unity. -/
def arranged (D : Diagram (Fin m) Empty)
    (ρ : ∀ I, SmoothPartitionOfUnity (P.manifold I).carrier (𝓡 3) (P.manifold I).carrier Set.univ)
    (I : Finset (Fin k)) (f : Fin m → Option (Fin k)) : ℝ :=
  regionSum (P.manifold I).orientation (D.configurationDensity (P.form I)) (ρ I)
    fun v => P.piece I (f v)

variable {D : Diagram (Fin m) Empty}
  {ρ : ∀ I, SmoothPartitionOfUnity (P.manifold I).carrier (𝓡 3) (P.manifold I).carrier Set.univ}
  (hρ : ∀ I, (ρ I).IsSubordinate fun c => (chartAt 𝔼 c).source)
  {r : Finset (Fin k) → ℝ}
  (hr : ∀ I, D.IsConfigurationIntegral (P.manifold I).orientation (P.form I) (r I))

include hρ hr

/-- The integral is the sum over the arrangements. -/
theorem integral_eq_sum_arranged (I : Finset (Fin k)) :
    r I = ∑ f : Fin m → Option (Fin k), P.arranged D ρ I f := by
  borelize (P.manifold I).carrier
  have h := regionSum_iUnion (isIntegrableTop_of_isIntegral (hr I).2.2 (hρ I))
    (P := fun (_ : Fin m) o => P.piece I o) (fun _ o => P.measurableSet_piece I o)
    fun _ => P.disjoint_piece I
  simp only [P.iUnion_piece I] at h
  rw [← regionSum_univ (hr I).2.2 (hρ I)]
  exact h

/-- The integral over an arrangement depends only on the states of the places that it uses. -/
theorem arranged_eq_of_sameState {I J : Finset (Fin k)} {f : Fin m → Option (Fin k)}
    (h : ∀ v, SameState (f v) I J) : P.arranged D ρ J f = P.arranged D ρ I f := by
  borelize (P.manifold I).carrier
  borelize (P.manifold J).carrier
  have key := regionSum_transport (isLinearTopForm_configurationDensity D (P.form J)) (hρ I) (hρ J)
    (isIntegrableTop_of_isIntegral (hr I).2.2 (hρ I))
    (isIntegrableTop_of_isIntegral (hr J).2.2 (hρ J))
    (fun v => P.change I J (f v) (h v)) (fun v => P.measurableSet_piece I (f v))
    (fun v => P.piece_subset_source I J (f v) (h v)) (fun v => P.preservesAt I J (f v) (h v))
    fun x hx hinj u => configurationDensity_map D ((Vacuum.isLoopFree_iff D).1 (hr I).2.1)
      (η := P.form I) (η' := P.form J) (x := x)
      (fun v => (mfderiv (𝓡 3) (𝓡 3) (P.change I J (f v) (h v)) (x v)).toLinearMap)
      (fun p q hpq a a' b b' => P.form_change I J (f p) (f q) (h p) (h q) (x p) (hx p) (x q)
        (hx q) (hinj.ne hpq) (a, b) (a', b')) u
  simp only [P.image_piece] at key
  exact key

/-- An arrangement which misses a member gives nothing to the alternating sum. -/
theorem alternatingSum_arranged_eq_zero {f : Fin m → Option (Fin k)} {i : Fin k}
    (hi : ∀ v, f v ≠ some i) :
    ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card * P.arranged D ρ I f = 0 := by
  classical
  refine Finset.sum_involution (fun I _ => symmDiff I {i}) (fun I _ => ?_)
    (fun I _ _ h => ?_) (fun _ _ => Finset.mem_univ _) fun I _ => by simp
  · have hsame : ∀ v, SameState (f v) I (symmDiff I {i}) := by
      intro v j hj
      have hji : j ≠ i := fun e => hi v (hj.trans (congrArg some e))
      simp [Finset.mem_symmDiff, hji]
    rw [P.arranged_eq_of_sameState hρ hr hsame, ← add_mul]
    refine mul_eq_zero_of_left ?_ _
    by_cases hI : i ∈ I
    · have hc : symmDiff I {i} = I.erase i := by
        ext j
        by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hI]
      rw [hc, ← Finset.card_erase_add_one hI, pow_succ]
      ring
    · have hc : symmDiff I {i} = insert i I := by
        ext j
        by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hI]
      rw [hc, Finset.card_insert_of_notMem hI, pow_succ]
      ring
  · have : (i ∈ symmDiff I {i}) ↔ i ∈ I := by rw [h]
    simp [Finset.mem_symmDiff] at this

/-- With fewer vertices than members the alternating sum vanishes. -/
theorem alternatingSum_eq_zero (hm : m < k) :
    ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card * r I = 0 := by
  classical
  simp only [P.integral_eq_sum_arranged hρ hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  obtain ⟨i, hi⟩ : ∃ i : Fin k, ∀ v, f v ≠ some i := by
    by_contra h
    push Not at h
    choose g hg using h
    have hinj : Injective g := fun a b hab => Option.some_injective _ (by rw [← hg a, ← hg b, hab])
    simpa [hm.not_ge] using Fintype.card_le_of_injective g hinj
  exact P.alternatingSum_arranged_eq_zero hρ hr hi

omit hρ hr in
/-- An arrangement of as many points as members which misses none is a bijection. -/
theorem exists_perm_of_forall_exists {f : Fin k → Option (Fin k)}
    (h : ∀ i, ∃ v, f v = some i) : ∃ σ : Equiv.Perm (Fin k), ∀ v, f v = some (σ v) := by
  choose g hg using h
  have hinj : Injective g := fun a b hab => Option.some_injective _ (by rw [← hg a, ← hg b, hab])
  let e : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj)
  exact ⟨e.symm, fun v => by
    rw [← hg (e.symm v)]
    exact congrArg f (e.apply_symm_apply v).symm⟩

end SplitFamily

namespace SplitFamily

variable {k : ℕ} (P : SplitFamily k) {D : Diagram (Fin k) Empty}
  {ρ : ∀ I, SmoothPartitionOfUnity (P.manifold I).carrier (𝓡 3) (P.manifold I).carrier Set.univ}
  (hρ : ∀ I, (ρ I).IsSubordinate fun c => (chartAt 𝔼 c).source)
  {r : Finset (Fin k) → ℝ}
  (hr : ∀ I, D.IsConfigurationIntegral (P.manifold I).orientation (P.form I) (r I))

include hρ hr

/-- With as many vertices as members only the arrangements with one point at each member
remain. -/
theorem alternatingSum_eq_sum_perm :
    ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card * r I =
      ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card *
        ∑ σ : Equiv.Perm (Fin k), P.arranged D ρ I fun v => some (σ v) := by
  classical
  simp only [P.integral_eq_sum_arranged hρ hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_of_injOn (fun σ v => some (σ v)) ?_ (by simp) ?_ ?_ |>.symm
  · exact fun σ _ τ _ h => Equiv.ext fun v => Option.some_injective _ (congrFun h v)
  · intro f _ hf
    obtain ⟨i, hi⟩ : ∃ i, ∀ v, f v ≠ some i := by
      by_contra h
      push Not at h
      obtain ⟨σ, hσ⟩ := exists_perm_of_forall_exists h
      exact hf ⟨σ, Finset.mem_univ σ, funext fun v => (hσ v).symm⟩
    exact P.alternatingSum_arranged_eq_zero hρ hr hi
  · exact fun σ _ => rfl

/-- If the form at pairs of points of two members off null sets is the contraction of `E` with
three forms of degree one at each member, whose triple integrals depend only on the state of the
member, the alternating sum is a product of differences of the triple integrals. -/
theorem alternatingSum_eq_product {E : Diagram (Fin k) Empty} {lam : ℝ}
    (α : ∀ I, Fin k → (P.manifold I).carrier → Fin 3 → 𝔼 →ₗ[ℝ] ℝ) (μ : Fin k → Bool → ℝ)
    (Z : ∀ I, Set (P.manifold I).carrier) (hZm : ∀ I, IsClosed (Z I))
    (hZ : ∀ I c, volume (chartPiece c (Z I)) = 0)
    (hform : ∀ I i j, i ≠ j → ∀ z ∈ P.piece I (some i) \ Z I, ∀ w ∈ P.piece I (some j) \ Z I,
      z ≠ w →
      ∀ a b : 𝔼 × 𝔼, P.form I (z, w) ![a, b] =
        lam * ∑ s, ∑ t, if E.slotPair (i, s) = (j, t) then
          α I i z s a.1 * α I j w t b.2 - α I i z s b.1 * α I j w t a.2 else 0)
    (hμ : ∀ I i, regionSum (P.manifold I).orientation
      (vertexProduct fun _ : Fin 1 => tripleForm (α I i)) (ρ I)
        (fun _ => P.piece I (some i)) = μ i (decide (i ∈ I))) :
    ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card * r I =
      (lam ^ D.tailSlots.card * ∏ i, (μ i false - μ i true)) *
        ∑ σ : Equiv.Perm (Fin k), Vacuum.slotSum D (E.relabel σ) := by
  classical
  rw [P.alternatingSum_eq_sum_perm hρ hr]
  have h1 : ∀ I : Finset (Fin k), ∑ σ : Equiv.Perm (Fin k), P.arranged D ρ I (fun v => some (σ v)) =
      (lam ^ D.tailSlots.card * ∏ i, μ i (decide (i ∈ I))) *
        ∑ σ : Equiv.Perm (Fin k), Vacuum.slotSum D (E.relabel σ) := by
    intro I
    borelize (P.manifold I).carrier
    have h := sum_regionSum_slotSum D E (hr I).2.1 (P.form I) (o := (P.manifold I).orientation)
      (ρ := ρ I) (fun i => P.piece I (some i) \ Z I)
      (fun i => MeasurableSet.diff (P.measurableSet_piece I _) (hZm I).measurableSet) (α I) lam (hform I)
    simp only [regionSum_sdiff_null (hZ I)] at h
    simp only [← hμ I]
    exact h
  simp only [h1, ← mul_assoc, ← Finset.sum_mul]
  refine congrArg (· * _) ?_
  have hsplit : ∀ I : Finset (Fin k), ∏ i, μ i (decide (i ∈ I)) =
      (∏ i ∈ I, μ i true) * ∏ i ∈ Iᶜ, μ i false := fun I => by
    rw [← Finset.prod_mul_prod_compl I]
    exact congrArg₂ _ (Finset.prod_congr rfl fun i hi => by simp [hi])
      (Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi])
  have hexp : ∏ i, (μ i false - μ i true) =
      ∑ I : Finset (Fin k), (-1 : ℝ) ^ I.card * ((∏ i ∈ I, μ i true) * ∏ i ∈ Iᶜ, μ i false) := by
    rw [show (∏ i, (μ i false - μ i true)) = ∏ i, (-μ i true + μ i false) from
      Finset.prod_congr rfl fun i _ => by ring, Fintype.prod_add]
    exact Finset.sum_congr rfl fun I _ => by
      rw [Finset.prod_neg, mul_assoc]
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hsplit]
  ring

end SplitFamily

end Manifold3
