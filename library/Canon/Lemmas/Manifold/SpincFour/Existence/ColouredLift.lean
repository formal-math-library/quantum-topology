/-
Integral lifts over a coloured cover, where a torsion class lives.
-/
import Canon.Lemmas.Manifold.ColouredCover
import Canon.Lemmas.Manifold.SpincFour.Existence.DegreeTwo
import Canon.Lemmas.Manifold.SpincFour.Existence.ParityValue
import Mathlib.Topology.ShrinkingLemma

/-!
# Coloured lifts

A closed four-manifold has arbitrarily fine covers in five colours with members of one colour
disjoint.  A normalised two-cochain on the indices of a closed shrinking of such a cover vanishes
except at the points lying in three of its members.  These points form a compact set inside the
union of three colours, and near it, once the other two colours are cut away, no four members
meet: there a normalised cocycle modulo two lifts to an integral one.

## Main results

* `CechDeRham.Retract.exists_coloured_lift`: the cover, the lift and the moved class.
-/

open Set Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

variable {X R : Type*} [CommRing R]

/-- The coboundary of a one-cochain on a triple. -/
theorem coboundary_three (h : (Fin 2 → X) → R) (v : Fin 3 → X) :
    coboundary h v = h ![v 1, v 2] - h ![v 0, v 2] + h ![v 0, v 1] := by
  refine (Fin.sum_univ_three _).trans ?_
  rw [show Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] by funext i; fin_cases i <;> rfl,
    show Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] by funext i; fin_cases i <;> rfl,
    show Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] by funext i; fin_cases i <;> rfl]
  simp
  ring

/-- The coboundary of a coboundary of a one-cochain vanishes. -/
theorem coboundary_coboundary_one (h : (Fin 2 → X) → R) (v : Fin 4 → X) :
    coboundary (coboundary h) v = 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, v = ![a, b, c, d] :=
    ⟨v 0, v 1, v 2, v 3, by funext i; fin_cases i <;> rfl⟩
  simp only [coboundary_four, coboundary_three]
  simp
  ring

/-- A cocycle on the quadruples of a family of sets is a small cocycle. -/
theorem isSmallCocycle_of_coboundary {N : Set X → Prop} {x : (Fin 3 → X) → R}
    (h : ∀ v : Fin 4 → X, N (range v) → coboundary x v = 0) : IsSmallCocycle N x :=
  fun a b c d hN => (coboundary_four x a b c d).symm.trans (h _ (by
    rwa [show range ![a, b, c, d] = {a, b, c, d} by
      ext i; simp only [mem_range, Fin.exists_fin_succ, mem_insert_iff, mem_singleton_iff]; simp [eq_comm]]))

/-- A normalised cochain vanishes on the small triples that are not injective. -/
theorem IsNormalised.apply_eq_zero {G : Type*} [AddCommGroup G] {N : Set X → Prop}
    {x : (Fin 3 → X) → G} (hx : IsNormalised N x) {w : Fin 3 → X} (hN : ∀ i j, N {w i, w j})
    (hw : ¬ Function.Injective w) : x w = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hw
  have h3 : w 0 = w 1 ∨ w 1 = w 2 ∨ w 0 = w 2 := by
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hne
        | exact Or.inl hij
        | exact Or.inl hij.symm
        | exact Or.inr (Or.inl hij)
        | exact Or.inr (Or.inl hij.symm)
        | exact Or.inr (Or.inr hij)
        | exact Or.inr (Or.inr hij.symm)
  rw [show w = ![w 0, w 1, w 2] by funext l; fin_cases l <;> rfl]
  rcases h3 with h | h | h
  · rw [← h]; exact (hx _ _ (hN 0 2)).1
  · rw [← h]; exact (hx _ _ (hN 0 1)).2.1
  · rw [← h]; exact (hx _ _ (hN 0 1)).2.2

namespace Retract

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

/-- **Coloured lift.**  A cocycle `ε` modulo two and an integral torsion cocycle `x` on nearby
points of a closed four-manifold give a partition with small supports, an open `W`, a closed
`K ⊆ W`, an integral cocycle `n` over `W` of the parity of `ε`, and a cocycle `x₂` of the class
of `x`, still torsion, which vanishes at the points outside `K`. -/
theorem exists_coloured_lift (R : Retract 4 M) {δ : ℝ} (hδ : 0 < δ)
    {ε : (Fin 3 → M) → ZMod 2} (hε : ∀ v, R.Near δ v → coboundary ε v = 0)
    {x : (Fin 3 → M) → ℤ} (hx : ∀ v, R.Near δ v → coboundary x v = 0)
    {m : ℤ} {y : (Fin 2 → M) → ℤ} (hy : ∀ v, R.Near δ v → m * x v = coboundary y v) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → Set M) (pt q : ι → M) (σ : ι → M → ℝ) (W K : Set M)
      (n x₂ : (Fin 3 → ι) → ℤ) (h : (Fin 2 → ι) → ℤ),
      (∀ i, IsOpen (B i)) ∧ IsPartition (𝓡 4) σ ∧ (∀ i, tsupport (σ i) ⊆ B i) ∧
      (∀ i, ∀ z ∈ B i,
        dist (R.emb z) (R.emb (pt i)) < δ / 8 ∧ dist (R.emb z) (R.emb (q i)) < δ / 8) ∧
      IsOpen W ∧ IsClosed K ∧ K ⊆ W ∧
      (∀ (v : Fin 3 → ι) (p : M), p ∈ W → (∀ i, p ∈ B (v i)) → (n v : ZMod 2) = ε (pt ∘ v)) ∧
      (∀ (v : Fin 4 → ι) (p : M), p ∈ W → (∀ i, p ∈ B (v i)) → coboundary n v = 0) ∧
      (∀ (v : Fin 4 → ι) (p : M), (∀ i, p ∈ B (v i)) → coboundary x₂ v = 0) ∧
      (∀ (v : Fin 3 → ι) (p : M), (∀ i, p ∈ B (v i)) → x₂ v = x (q ∘ v) + coboundary h v) ∧
      (∃ e : (Fin 2 → ι) → ℤ,
        ∀ (v : Fin 3 → ι) (p : M), (∀ i, p ∈ B (v i)) → m * x₂ v = coboundary e v) ∧
      ∀ (v : Fin 3 → ι) (p : M), (∀ i, p ∈ B (v i)) → p ∉ K → x₂ v = 0 := by
  classical
  -- the coloured cover, a shrinking, and the centres
  obtain ⟨k, col, O, -, hO, hcov, hin, hdisj, -⟩ :=
    Manifold.exists_coloured_cover (I := 𝓡 4) (fun p : M => R.emb ⁻¹' ball (R.emb p) (δ / 8))
      (fun p => isOpen_ball.preimage R.smooth_emb.continuous)
      (eq_univ_of_forall fun p => mem_iUnion.2 ⟨p, mem_ball_self (by linarith)⟩)
  choose c hc using hin
  obtain ⟨O'', hcov'', hO'', hcl⟩ :=
    exists_iUnion_eq_closure_subset hO (fun _ => Set.toFinite _) hcov
  have hnear : ∀ {l : ℕ} (a : Fin l → Fin k) (p : M), (∀ i, p ∈ O (a i)) → R.Near δ (c ∘ a) :=
    fun a p hp i j => by
      calc dist (R.emb (c (a i))) (R.emb (c (a j)))
          ≤ dist (R.emb p) (R.emb (c (a i))) + dist (R.emb p) (R.emb (c (a j))) :=
            dist_triangle_left _ _ _
        _ < δ := by linarith [mem_ball.1 (hc _ (hp i)), mem_ball.1 (hc _ (hp j))]
  -- points in three members of the shrinking lie in three colours
  have hcol : ∀ (a b : Fin k) (p : M), p ∈ O a → p ∈ O b → col a = col b → a = b :=
    fun a b p ha hb hab => of_not_not fun hne => disjoint_left.1 (hdisj a b hne hab) ha hb
  set K : Set M := ⋃ t ∈ {t : Fin 3 → Fin k | Function.Injective t},
    ⋂ i, closure (O'' (t i))
  have hKc : IsClosed K :=
    (Set.toFinite _).isClosed_biUnion fun t _ => isClosed_iInter fun _ => isClosed_closure
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  set A : Set M := ⋃ a ∈ {a : Fin k | (col a).val < 3}, O a
  have hKA : K ⊆ A := fun p hp => by
    obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.1 hp
    have hpO : ∀ i, p ∈ O (t i) := fun i => hcl _ (mem_iInter.1 hpt i)
    by_contra hpA
    have h3 : ∀ i, 3 ≤ (col (t i)).val := fun i => le_of_not_gt fun hlt =>
      hpA (mem_iUnion₂.2 ⟨t i, hlt, hpO i⟩)
    have hne : ∀ i j, i ≠ j → (col (t i)).val ≠ (col (t j)).val := fun i j hij hv =>
      hij (ht (hcol _ _ p (hpO i) (hpO j) (Fin.ext hv)))
    have h01 := hne 0 1 (by decide)
    have h02 := hne 0 2 (by decide)
    have h12 := hne 1 2 (by decide)
    have := h3 0
    have := h3 1
    have := h3 2
    have := (col (t 0)).isLt
    have := (col (t 1)).isLt
    have := (col (t 2)).isLt
    omega
  obtain ⟨W, hW, hKW, hWA⟩ := normal_exists_closure_subset hKc
    (isOpen_biUnion fun a _ => hO a) hKA
  -- the two families
  set O' : Fin k → Set M := fun a => if (col a).val < 3 then O a else O a \ closure W with hO'
  have hO'o : ∀ a, IsOpen (O' a) := fun a => by
    simp only [hO']
    split_ifs
    · exact hO a
    · exact (hO a).sdiff isClosed_closure
  have hO'O : ∀ a, O' a ⊆ O a := fun a => by
    simp only [hO']
    split_ifs
    · exact subset_rfl
    · exact sdiff_subset
  have hO'cov : ∀ p, ∃ a, p ∈ O' a := fun p => by
    by_cases hp : p ∈ A
    · obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hp
      exact ⟨a, by simp only [hO', if_pos ha.out]; exact hpa⟩
    · obtain ⟨a, hpa⟩ := mem_iUnion.1 (hcov ▸ mem_univ p : p ∈ ⋃ i, O i)
      refine ⟨a, ?_⟩
      simp only [hO']
      split_ifs
      · exact hpa
      · exact ⟨hpa, fun h => hp (hWA h)⟩
  set B : Fin k × Fin k → Set M := fun i => O' i.1 ∩ O'' i.2
  have hBo : ∀ i, IsOpen (B i) := fun i => (hO'o i.1).inter (hO'' i.2)
  have hO''O : ∀ b, O'' b ⊆ O b := fun b => subset_closure.trans (hcl b)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ B hBo
    fun p _ => by
      obtain ⟨a, ha⟩ := hO'cov p
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov''.symm ▸ mem_univ p : p ∈ ⋃ i, O'' i)
      exact mem_iUnion.2 ⟨(a, b), ha, hb⟩
  -- the normalised cocycles on the indices
  set N : Set (Fin k) → Prop := fun S => ∃ p, ∀ a ∈ S, p ∈ O a
  have hNmono : ∀ ⦃S T⦄, S ⊆ T → N T → N S := fun S T h ⟨p, hp⟩ => ⟨p, fun a ha => hp a (h ha)⟩
  set N' : Set (Fin k) → Prop := fun S => ∃ p ∈ W, ∀ a ∈ S, p ∈ O' a
  have hN'mono : ∀ ⦃S T⦄, S ⊆ T → N' T → N' S :=
    fun S T h ⟨p, hpW, hp⟩ => ⟨p, hpW, fun a ha => hp a (h ha)⟩
  have hxN : IsSmallCocycle N fun v => x (c ∘ v) :=
    isSmallCocycle_of_coboundary fun v ⟨p, hp⟩ =>
      (coboundary_comp c x v).trans (hx _ (hnear v p fun i => hp _ (mem_range_self i)))
  have hεN : IsSmallCocycle N' fun v => ε (c ∘ v) :=
    isSmallCocycle_of_coboundary fun v ⟨p, _, hp⟩ =>
      (coboundary_comp c ε v).trans
        (hε _ (hnear v p fun i => hO'O _ (hp _ (mem_range_self i))))
  obtain ⟨yx, hyx⟩ := exists_sub_coboundary_normalised hNmono hxN
  obtain ⟨ye, hye⟩ := exists_sub_coboundary_normalised hN'mono hεN
  simp only [← coboundary_three] at hyx hye
  have hεn : IsSmallCocycle N' fun v => ε (c ∘ v) - coboundary ye v :=
    isSmallCocycle_of_coboundary fun v hv => by
      obtain ⟨p, -, hp⟩ := hv
      change coboundary ((fun v => ε (c ∘ v)) - coboundary ye) v = 0
      rw [coboundary_sub, Pi.sub_apply, coboundary_coboundary_one, sub_zero, coboundary_comp]
      exact hε _ (hnear v p fun i => hO'O _ (hp _ (mem_range_self i)))
  obtain ⟨n₀, hn₀, hn₀c, -⟩ := exists_int_lift_of_no_quadruple hN'mono hεn hye
    fun a b d e hquad => by
      obtain ⟨p, hpW, hp⟩ := hquad
      have hlow : ∀ i ∈ ({a, b, d, e} : Set (Fin k)), (col i).val < 3 ∧ p ∈ O i := fun i hi => by
        refine ⟨of_not_not fun hcn => ?_, hO'O i (hp i hi)⟩
        have hpi := hp i hi
        simp only [hO', if_neg hcn] at hpi
        exact hpi.2 (subset_closure hpW)
      have hsame : ∀ i j, i ∈ ({a, b, d, e} : Set (Fin k)) → j ∈ ({a, b, d, e} : Set (Fin k)) →
          (col i).val = (col j).val → i = j :=
        fun i j hi hj hij => hcol i j p (hlow i hi).2 (hlow j hj).2 (Fin.ext hij)
      have ha := (hlow a (by simp)).1
      have hb := (hlow b (by simp)).1
      have hd := (hlow d (by simp)).1
      have he := (hlow e (by simp)).1
      rcases (by omega : (col a).val = (col b).val ∨ (col a).val = (col d).val ∨
        (col a).val = (col e).val ∨ (col b).val = (col d).val ∨ (col b).val = (col e).val ∨
        (col d).val = (col e).val) with h | h | h | h | h | h
      · exact Or.inl (hsame _ _ (by simp) (by simp) h)
      · exact Or.inr (Or.inl (hsame _ _ (by simp) (by simp) h))
      · exact Or.inr (Or.inr (Or.inl (hsame _ _ (by simp) (by simp) h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hsame _ _ (by simp) (by simp) h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsame _ _ (by simp) (by simp) h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsame _ _ (by simp) (by simp) h)))))
  -- the cochains on the pairs
  set q : Fin k × Fin k → M := fun i => c i.2 with hq
  set h : (Fin 2 → Fin k × Fin k) → ℤ := fun w => -yx (Prod.snd ∘ w) with hh
  set n : (Fin 3 → Fin k × Fin k) → ℤ :=
    (fun v => n₀ (Prod.fst ∘ v)) +
      coboundary fun w => ((ye (Prod.fst ∘ w)).val : ℤ) with hn
  set x₂ : (Fin 3 → Fin k × Fin k) → ℤ :=
    fun v => x (c ∘ Prod.snd ∘ v) - coboundary yx (Prod.snd ∘ v) with hx₂
  have hclass : ∀ v, x₂ v = x (q ∘ v) + coboundary h v := fun v => by
    simp only [hx₂, hh, ← coboundary_comp Prod.snd yx v]
    simp [coboundary, hq, Function.comp_def, sub_eq_add_neg]
  have hBfst : ∀ {l : ℕ} {v : Fin l → Fin k × Fin k} {p : M}, (∀ i, p ∈ B (v i)) →
      ∀ a ∈ range (Prod.fst ∘ v), p ∈ O' a := fun {l v p} hv a ha => by
    obtain ⟨i, rfl⟩ := ha
    exact (hv i).1
  refine ⟨Fin k × Fin k, inferInstance, B, fun i => c i.1, q, fun i p => f i p, W, K, n, x₂, h,
    hBo, ⟨fun i => (f i).contMDiff, fun p => ?_⟩, hf, fun i z hz => ⟨?_, ?_⟩, hW, hKc, hKW,
    fun v p hpW hv => ?_, fun v p hpW hv => ?_, fun v p hv => ?_, fun v p _ => hclass v,
    ⟨(fun w => y (q ∘ w)) + fun w => m * h w, fun v p hv => ?_⟩, fun v p hv hpK => ?_⟩
  · rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (mem_univ p)
  · exact mem_ball.1 (hc _ (hO'O _ hz.1))
  · exact mem_ball.1 (hc _ (hO''O _ hz.2))
  · have hcast : ((coboundary (fun w => ((ye (Prod.fst ∘ w)).val : ℤ)) v : ℤ) : ZMod 2) =
        coboundary ye (Prod.fst ∘ v) :=
      (map_coboundary (Int.castRingHom (ZMod 2)) _ v).trans (by simp [← coboundary_comp])
    rw [hn, Pi.add_apply, Int.cast_add, hcast, hn₀, sub_add_cancel]
    rfl
  · rw [hn, coboundary_add, Pi.add_apply, coboundary_coboundary_one, add_zero, coboundary_comp]
    set w := Prod.fst ∘ v with hw
    rw [show w = ![w 0, w 1, w 2, w 3] by funext i; fin_cases i <;> rfl, coboundary_four]
    exact hn₀c _ _ _ _ ⟨p, hpW, fun a ha => hBfst hv a (by
      rcases ha with rfl | rfl | rfl | rfl <;> exact mem_range_self _)⟩
  · rw [show x₂ = (fun v => x (q ∘ v)) + coboundary h from funext hclass, coboundary_add,
      Pi.add_apply, coboundary_coboundary_one, add_zero, coboundary_comp]
    exact hx _ (hnear (Prod.snd ∘ v) p fun i => hO''O _ (hv i).2)
  · have hnv : R.Near δ (q ∘ v) := hnear (Prod.snd ∘ v) p fun i => hO''O _ (hv i).2
    rw [coboundary_add, Pi.add_apply, coboundary_comp, hclass, mul_add, hy _ hnv]
    simp only [coboundary_three]
    ring
  · set w := Prod.snd ∘ v with hw
    have hwp : ∀ i, p ∈ closure (O'' (w i)) := fun i => subset_closure (hv i).2
    have hinj : ¬ Function.Injective w := fun hi =>
      hpK (mem_iUnion₂.2 ⟨w, hi, mem_iInter.2 hwp⟩)
    have hwN : ∀ i j, N {w i, w j} := fun i j =>
      ⟨p, by rintro a (rfl | rfl) <;> exact hcl _ (hwp _)⟩
    exact hyx.apply_eq_zero hwN hinj

end Retract

end CechDeRham
