import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BlockSplice
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BraidTwist

/-!
# A closed braid does not see a twist of the associator

In the glued value of a braid closed by nested cups and caps the factors of a twist at the inner
nodes slide off the cups and caps; the remaining factors on the single pairs move round the
circles and cancel.

## Main results

* `Canon.FiniteType.CupTree.glue_component_braidValue_twist`.
-/

noncomputable section

namespace Canon.FiniteType

open ChordSeries Gluing

variable {R : Type*} [CommRing R] {N M k c n : ℕ} {p : Fin c → List (Fin M × Bool)}

namespace ChordSeries

/-- A series placed on its own strands is itself. -/
theorem onClusters_castSucc (x : ChordSeries R k) :
    onClusters (Fin.castSucc : Fin k → Fin (k + 1)) x = x := by
  refine ext fun n => ?_
  rw [component_onClusters]
  refine Eq.trans (congrArg (fun σ => FramedChordSpace.substStrands σ _) (funext fun s => ?_))
    (FramedChordSpace.substStrands_id _)
  exact filter_finRange_eq_singleton fun t => (Fin.castSucc_injective _).eq_iff

/-- At the bottom of a glued series, a set of strands of one cluster that is paired off by cups may
be left bare. -/
theorem glue_component_mul_onClusters_congr (hp : IsGluing p) (f f' : Fin M → Fin (k + 1))
    (P : Finset (Fin M)) (a : Fin k) (hP : ∀ s ∈ P, f s = a.castSucc ∧ f' s = Fin.last k)
    (hP' : ∀ s ∉ P, f' s = f s) (τ : Fin M → Fin M)
    (hτ : ∀ s ∈ P, τ s ∈ P ∧ τ (τ s) = s ∧ τ s ≠ s ∧ (IsCup p s (τ s) ∨ IsCup p (τ s) s))
    (x : ChordSeries R M) (y : ChordSeries R k) (m : ℕ) :
    FramedChordSpace.glue hp (component R M m (x * onClusters f y)) =
      FramedChordSpace.glue hp (component R M m (x * onClusters f' y)) := by
  rw [component_mul_eq_sum, component_mul_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [FramedChordSpace.glue_degreeCast, FramedChordSpace.glue_degreeCast, component_onClusters,
    component_onClusters, FramedChordSpace.glue_stack_clusters_congr hp _ f f' P a hP hP' τ hτ]

/-- At the top of a glued series, a set of strands of one cluster that is paired off by caps may
be left bare. -/
theorem glue_component_onClusters_mul_congr (hp : IsGluing p) (f f' : Fin M → Fin (k + 1))
    (P : Finset (Fin M)) (a : Fin k) (hP : ∀ s ∈ P, f s = a.castSucc ∧ f' s = Fin.last k)
    (hP' : ∀ s ∉ P, f' s = f s) (τ : Fin M → Fin M)
    (hτ : ∀ s ∈ P, τ s ∈ P ∧ τ (τ s) = s ∧ τ s ≠ s ∧ (IsCap p s (τ s) ∨ IsCap p (τ s) s))
    (y : ChordSeries R k) (x : ChordSeries R M) (m : ℕ) :
    FramedChordSpace.glue hp (component R M m (onClusters f y * x)) =
      FramedChordSpace.glue hp (component R M m (onClusters f' y * x)) := by
  rw [component_mul_eq_sum, component_mul_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [FramedChordSpace.glue_degreeCast, FramedChordSpace.glue_degreeCast, component_onClusters,
    component_onClusters, FramedChordSpace.glue_clusters_stack_congr hp f f' P a hP hP' τ hτ]

end ChordSeries

namespace CupTree

/-- The two strands of the outer position. -/
def ringPair (n : ℕ) : Fin 2 ↪ Fin ((n + 1) + (n + 1)) where
  toFun := ![leftStrand 0, rightStrand 0]
  inj' a b h := by
    fin_cases a <;> fin_cases b <;>
      simp [leftStrand, rightStrand, Fin.ext_iff] at h ⊢

/-- The product of one factor `F` on the pair of strands of each position. -/
def pairProd (F : ChordSeries R 2) : ∀ n, ChordSeries R (n + n)
  | 0 => 1
  | n + 1 => extendStrands (ringPair n) F * extendStrands (innerEmb n) (pairProd F n)

theorem leftStrand_ne_rightStrand (q q' : Fin n) : leftStrand q ≠ rightStrand q' := fun h => by
  have h' : (q : ℕ) = n + q' := congrArg Fin.val h
  omega

theorem strand_cases {P : Fin (n + n) → Prop} (hl : ∀ q, P (leftStrand q))
    (hr : ∀ q, P (rightStrand q)) (s : Fin (n + n)) : P s :=
  Fin.addCases hl hr s

theorem range_innerEmb_iff (t : Fin ((n + 1) + (n + 1))) :
    t ∉ Set.range (innerEmb n) ↔ t = leftStrand 0 ∨ t = rightStrand 0 := by
  induction t using strand_cases with
  | hl q =>
    induction q using Fin.cases with
    | zero =>
      refine iff_of_true ?_ (.inl rfl)
      rintro ⟨s, hs⟩
      induction s using strand_cases with
      | hl q =>
        rw [innerEmb_leftStrand] at hs
        exact Fin.succ_ne_zero q ((Fin.castAdd_inj).1 hs)
      | hr q =>
        rw [innerEmb_rightStrand] at hs
        exact leftStrand_ne_rightStrand _ _ hs.symm
    | succ q =>
      refine iff_of_false (fun h => h ⟨_, innerEmb_leftStrand q⟩) ?_
      exact fun h => h.elim (fun h => Fin.succ_ne_zero q ((Fin.castAdd_inj).1 h))
        (leftStrand_ne_rightStrand _ _)
  | hr q =>
    induction q using Fin.cases with
    | zero =>
      refine iff_of_true ?_ (.inr rfl)
      rintro ⟨s, hs⟩
      induction s using strand_cases with
      | hl q =>
        rw [innerEmb_leftStrand] at hs
        exact leftStrand_ne_rightStrand _ _ hs
      | hr q =>
        rw [innerEmb_rightStrand] at hs
        exact Fin.succ_ne_zero q ((Fin.natAdd_inj _).1 hs)
    | succ q =>
      refine iff_of_false (fun h => h ⟨_, innerEmb_rightStrand q⟩) ?_
      exact fun h => h.elim (fun h => leftStrand_ne_rightStrand _ _ h.symm)
        fun h => Fin.succ_ne_zero q ((Fin.natAdd_inj _).1 h)

theorem ringMap_leftStrand {α : Type*} (l r rest : α) :
    ringMap (n := n) l r rest (leftStrand 0) = l := by
  simp only [ringMap, leftStrand, Fin.addCases_left, Fin.cases_zero]

theorem ringMap_rightStrand {α : Type*} (l r rest : α) :
    ringMap (n := n) l r rest (rightStrand 0) = r := by
  simp only [ringMap, rightStrand, Fin.addCases_right, Fin.cases_zero]

theorem ringMap_innerEmb {α : Type*} (l r rest : α) (s : Fin (n + n)) :
    ringMap l r rest (innerEmb n s) = rest := by
  induction s using strand_cases with
  | hl q =>
    rw [innerEmb_leftStrand]
    simp only [ringMap, leftStrand, Fin.addCases_left, Fin.cases_succ]
  | hr q =>
    rw [innerEmb_rightStrand]
    simp only [ringMap, rightStrand, Fin.addCases_right, Fin.cases_succ]

theorem extendStrands_ringPair (F : ChordSeries R 2) :
    extendStrands (ringPair n) F = onClusters (ringMap 0 1 2) F := by
  conv_lhs => rw [← onClusters_castSucc F]
  refine extendStrands_onClusters _ _ _ (fun s => ?_) (fun t ht => ?_) F
  · fin_cases s
    exacts [ringMap_leftStrand _ _ _, ringMap_rightStrand _ _ _]
  · by_cases hi : t ∈ Set.range (innerEmb n)
    · obtain ⟨s, rfl⟩ := hi
      exact ringMap_innerEmb _ _ _ s
    · rcases (range_innerEmb_iff t).1 hi with rfl | rfl
      exacts [absurd ⟨0, rfl⟩ ht, absurd ⟨1, rfl⟩ ht]

/-- A series placed on clusters of which one is empty is that series with a strand deleted. -/
theorem onClusters_ringMap_deleted {F : ChordSeries R 2} (h : deleteStrand 0 F = 1) :
    onClusters (ringMap (n := n) 2 1 2) F = 1 := by
  have e : (![1, 2] : Fin 2 → Fin 3) ∘ ringMap (n := n) (1 : Fin 2) 0 1 = ringMap 2 1 2 := by
    funext t
    by_cases hi : t ∈ Set.range (innerEmb n)
    · obtain ⟨s, rfl⟩ := hi
      simp [ringMap_innerEmb]
    · rcases (range_innerEmb_iff t).1 hi with rfl | rfl <;>
        simp [ringMap_leftStrand, ringMap_rightStrand]
  rw [← e, ← onClusters_pullStrands (ringMap (1 : Fin 2) 0 1) (Fin.succAbove (0 : Fin 2)) ![1, 2]
    (by decide) rfl]
  exact (congrArg _ h).trans (map_one _)

theorem commute_ringMap_nested {k l : ℕ} (x : ChordSeries R l) (y : ChordSeries R k)
    (a b : Fin (k + 1)) (g₀ g : Fin (l + 1)) :
    Commute (onClusters (ringMap (n := n) (Fin.last l) g₀ g) x)
      (onClusters (ringMap a b b) y) := by
  refine commute_onClusters _ _ b (fun t ht => ?_) x y
  by_cases hi : t ∈ Set.range (innerEmb n)
  · obtain ⟨s, rfl⟩ := hi
    exact ringMap_innerEmb _ _ _ s
  · rcases (range_innerEmb_iff t).1 hi with rfl | rfl
    · exact absurd (ringMap_leftStrand _ _ _) ht
    · exact ringMap_rightStrand _ _ _

theorem treeFactor_mul (G F : ChordSeries R 2) :
    ∀ n, treeFactor (G * F) n = treeFactor G n * treeFactor F n
  | 0 => (one_mul 1).symm
  | n + 1 => by
    simp only [treeFactor, map_mul, treeFactor_mul G F n]
    rw [((commute_innerEmb _ _ _ _ _).mul_right (commute_innerEmb _ _ _ _ _)).mul_mul_mul_comm,
      (show Commute (onClusters (ringMap (n := n) 2 1 0) G) (onClusters (ringMap 0 1 1) F) from
        commute_ringMap_nested G F 0 1 1 0).symm.symm.mul_mul_mul_comm]

theorem treeFactor_one : ∀ n, treeFactor (1 : ChordSeries R 2) n = 1
  | 0 => rfl
  | n + 1 => by simp only [treeFactor, treeFactor_one n, map_one, mul_one]

theorem pairProd_mul (G F : ChordSeries R 2) :
    ∀ n, pairProd (G * F) n = pairProd G n * pairProd F n
  | 0 => (one_mul 1).symm
  | n + 1 => by
    simp only [pairProd, map_mul, pairProd_mul G F n]
    exact Commute.mul_mul_mul_comm
      (extendStrands_ringPair (n := n) F ▸ (commute_innerEmb _ _ _ _ _)) _ _ |>.symm

theorem pairProd_one : ∀ n, pairProd (1 : ChordSeries R 2) n = 1
  | 0 => rfl
  | n + 1 => by simp only [pairProd, pairProd_one n, map_one, mul_one]

/-- The other strand of the pair of a position. -/
def mirror (s : Fin (n + n)) : Fin (n + n) :=
  finSumFinEquiv (finSumFinEquiv.symm s).swap

theorem mirror_leftStrand (q : Fin n) : mirror (leftStrand q) = rightStrand q := by
  simp [mirror, leftStrand, rightStrand, -Fin.natAdd_eq_addNat]

theorem mirror_rightStrand (q : Fin n) : mirror (rightStrand q) = leftStrand q := by
  simp [mirror, leftStrand, rightStrand, -Fin.natAdd_eq_addNat]

/-- The data that let the inner strands, paired off, drop out of a cluster of the outer position. -/
theorem exists_inner_data (ι : Fin ((n + 1) + (n + 1)) ↪ Fin M) (r : Fin M → Fin M → Prop)
    (hr : ∀ q : Fin n, r (ι (leftStrand q.succ)) (ι (rightStrand q.succ)) ∨
      r (ι (rightStrand q.succ)) (ι (leftStrand q.succ))) :
    ∃ (P : Finset (Fin M)) (τ : Fin M → Fin M),
      (∀ (a b c' d : Fin (k + 1)), ∀ s ∈ P,
        Function.extend ι (ringMap a b c') (fun _ => d) s = c') ∧
      (∀ (a b c' c'' d : Fin (k + 1)), ∀ s ∉ P,
        Function.extend ι (ringMap a b c'') (fun _ => d) s =
          Function.extend ι (ringMap a b c') (fun _ => d) s) ∧
      ∀ s ∈ P, τ s ∈ P ∧ τ (τ s) = s ∧ τ s ≠ s ∧ (r s (τ s) ∨ r (τ s) s) := by
  classical
  let e := (innerEmb n).trans ι
  refine ⟨Finset.univ.map e, Function.extend e (e ∘ mirror) id, fun a b c' d s hs => ?_,
    fun a b c' c'' d s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hs
    rw [show e t = ι (innerEmb n t) from rfl, ι.injective.extend_apply, ringMap_innerEmb]
  · by_cases hι : ∃ t, ι t = s
    · obtain ⟨t, rfl⟩ := hι
      rw [ι.injective.extend_apply, ι.injective.extend_apply]
      have ht : t ∉ Set.range (innerEmb n) := fun ⟨u, hu⟩ =>
        hs (Finset.mem_map.2 ⟨u, Finset.mem_univ _, congrArg ι hu⟩)
      rcases (range_innerEmb_iff t).1 ht with rfl | rfl <;>
        simp only [ringMap_leftStrand, ringMap_rightStrand]
    · rw [Function.extend_apply' _ _ _ hι, Function.extend_apply' _ _ _ hι]
  · obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hs
    simp only [e.injective.extend_apply, Function.comp_apply]
    refine ⟨Finset.mem_map_of_mem e (Finset.mem_univ _), ?_⟩
    induction t using strand_cases with
    | hl q =>
      rw [mirror_leftStrand, mirror_rightStrand]
      refine ⟨rfl, fun h => ?_, ?_⟩
      · exact leftStrand_ne_rightStrand _ _ (e.injective h).symm
      · exact (hr q).imp (fun h => by
            simpa only [e, Function.Embedding.trans_apply, innerEmb_leftStrand,
                innerEmb_rightStrand]
              using h) fun h => by
            simpa only [e, Function.Embedding.trans_apply, innerEmb_leftStrand,
                innerEmb_rightStrand]
              using h
    | hr q =>
      rw [mirror_rightStrand, mirror_leftStrand]
      refine ⟨rfl, fun h => ?_, ?_⟩
      · exact leftStrand_ne_rightStrand _ _ (e.injective h)
      · exact (hr q).symm.imp (fun h => by
            simpa only [e, Function.Embedding.trans_apply, innerEmb_leftStrand,
                innerEmb_rightStrand]
              using h) fun h => by
            simpa only [e, Function.Embedding.trans_apply, innerEmb_leftStrand,
                innerEmb_rightStrand]
              using h

theorem extendStrands_onClusters_extend (ι : Fin N ↪ Fin M) (f : Fin N → Fin (k + 1))
    (x : ChordSeries R k) :
    extendStrands ι (onClusters f x) =
      onClusters (Function.extend ι f fun _ => Fin.last k) x :=
  extendStrands_onClusters ι f _ (fun s => ι.injective.extend_apply f _ s)
    (fun _ hs => Function.extend_apply' f _ _ hs) x

variable {F : ChordSeries R 2}

/-- Above nested cups the product over the nodes of the tree is the product over the pairs. -/
theorem glue_component_mul_treeFactor (hp : IsGluing p) (hF : deleteStrand 0 F = 1) :
    ∀ {n : ℕ} (ι : Fin (n + n) ↪ Fin M),
      (∀ q, IsCup p (ι (leftStrand q)) (ι (rightStrand q))) → ∀ (x : ChordSeries R M) (m : ℕ),
      FramedChordSpace.glue hp (component R M m (x * extendStrands ι (treeFactor F n))) =
        FramedChordSpace.glue hp (component R M m (x * extendStrands ι (pairProd F n)))
  | 0, _, _, _, _ => rfl
  | n + 1, ι, h, x, m => by
    obtain ⟨P, τ, hP, hP', hτ⟩ := exists_inner_data (k := 2) ι (IsCup p) fun q => .inl (h q.succ)
    have e : ∀ y : ChordSeries R (n + n), extendStrands ι (extendStrands (innerEmb n) y) =
        extendStrands ((innerEmb n).trans ι) y :=
      extendStrands_extendStrands _ _ _ fun _ => rfl
    have comm : ∀ y : ChordSeries R (n + n),
        Commute (extendStrands ι (extendStrands (innerEmb n) y))
          (extendStrands ι (onClusters (ringMap 0 1 2) F)) := fun y =>
      (commute_innerEmb _ _ _ y F).map (extendStrands ι)
    calc FramedChordSpace.glue hp (component R M m (x * extendStrands ι (treeFactor F (n + 1))))
        = FramedChordSpace.glue hp (component R M m (x *
            extendStrands ι (extendStrands (innerEmb n) (treeFactor F n)) *
            extendStrands ι (onClusters (ringMap 0 1 1) F) *
            extendStrands ι (onClusters (ringMap 2 1 0) F))) := by
          rw [treeFactor, ← ((commute_innerEmb _ _ _ _ _).mul_right
            (commute_innerEmb _ _ _ _ _)).eq, map_mul (extendStrands ι), map_mul (extendStrands ι)]
          simp only [mul_assoc]
      _ = FramedChordSpace.glue hp (component R M m (x *
            extendStrands ι (extendStrands (innerEmb n) (treeFactor F n)) *
            extendStrands ι (onClusters (ringMap 0 1 1) F) *
            extendStrands ι (onClusters (ringMap 2 1 2) F))) := by
          simp only [extendStrands_onClusters_extend]
          exact glue_component_mul_onClusters_congr hp _ _ P 0
            (fun s hs => ⟨hP _ _ _ _ s hs, hP _ _ _ _ s hs⟩) (hP' _ _ _ _ _) τ hτ _ _ m
      _ = FramedChordSpace.glue hp (component R M m (x *
            extendStrands ι (extendStrands (innerEmb n) (treeFactor F n)) *
            extendStrands ι (onClusters (ringMap 0 1 2) F))) := by
          rw [onClusters_ringMap_deleted hF, map_one, mul_one]
          simp only [extendStrands_onClusters_extend]
          exact glue_component_mul_onClusters_congr hp _ _ P 1
            (fun s hs => ⟨hP _ _ _ _ s hs, hP _ _ _ _ s hs⟩) (hP' _ _ _ _ _) τ hτ _ _ m
      _ = FramedChordSpace.glue hp (component R M m (x * extendStrands ι (pairProd F (n + 1)))) :=
          by
          rw [mul_assoc, (comm _).eq, ← mul_assoc, e,
            glue_component_mul_treeFactor hp hF _ (fun q => by
              simpa only [Function.Embedding.trans_apply, innerEmb_leftStrand, innerEmb_rightStrand]
                using h q.succ) _ m,
            pairProd, map_mul (extendStrands ι), e, extendStrands_ringPair, mul_assoc]

/-- Below nested caps the product over the nodes of the tree is the product over the pairs. -/
theorem glue_component_treeFactor_mul (hp : IsGluing p) (hF : deleteStrand 0 F = 1) :
    ∀ {n : ℕ} (ι : Fin (n + n) ↪ Fin M),
      (∀ q, IsCap p (ι (rightStrand q)) (ι (leftStrand q))) → ∀ (x : ChordSeries R M) (m : ℕ),
      FramedChordSpace.glue hp (component R M m (extendStrands ι (treeFactor F n) * x)) =
        FramedChordSpace.glue hp (component R M m (extendStrands ι (pairProd F n) * x))
  | 0, _, _, _, _ => rfl
  | n + 1, ι, h, x, m => by
    obtain ⟨P, τ, hP, hP', hτ⟩ := exists_inner_data (k := 2) ι (IsCap p) fun q => .inr (h q.succ)
    have e : ∀ y : ChordSeries R (n + n), extendStrands ι (extendStrands (innerEmb n) y) =
        extendStrands ((innerEmb n).trans ι) y :=
      extendStrands_extendStrands _ _ _ fun _ => rfl
    have comm : ∀ y : ChordSeries R (n + n),
        Commute (extendStrands ι (extendStrands (innerEmb n) y))
          (extendStrands ι (onClusters (ringMap 0 1 2) F)) := fun y =>
      (commute_innerEmb _ _ _ y F).map (extendStrands ι)
    calc FramedChordSpace.glue hp (component R M m (extendStrands ι (treeFactor F (n + 1)) * x))
        = FramedChordSpace.glue hp (component R M m
            (extendStrands ι (onClusters (ringMap 2 1 0) F) *
            (extendStrands ι (onClusters (ringMap 0 1 1) F) *
            (extendStrands ι (extendStrands (innerEmb n) (treeFactor F n)) * x)))) := by
          rw [treeFactor, ← (show Commute (onClusters (ringMap (n := n) 2 1 0) F)
            (onClusters (ringMap 0 1 1) F) from commute_ringMap_nested F F 0 1 1 0).eq,
            map_mul (extendStrands ι), map_mul (extendStrands ι)]
          simp only [mul_assoc]
      _ = FramedChordSpace.glue hp (component R M m
            (extendStrands ι (onClusters (ringMap 2 1 2) F) *
            (extendStrands ι (onClusters (ringMap 0 1 1) F) *
            (extendStrands ι (extendStrands (innerEmb n) (treeFactor F n)) * x)))) := by
          simp only [extendStrands_onClusters_extend]
          exact glue_component_onClusters_mul_congr hp _ _ P 0
            (fun s hs => ⟨hP _ _ _ _ s hs, hP _ _ _ _ s hs⟩) (hP' _ _ _ _ _) τ hτ _ _ m
      _ = FramedChordSpace.glue hp (component R M m
            (extendStrands ι (onClusters (ringMap 0 1 2) F) *
            (extendStrands ι (extendStrands (innerEmb n) (treeFactor F n)) * x))) := by
          rw [onClusters_ringMap_deleted hF, map_one, one_mul]
          simp only [extendStrands_onClusters_extend]
          exact glue_component_onClusters_mul_congr hp _ _ P 1
            (fun s hs => ⟨hP _ _ _ _ s hs, hP _ _ _ _ s hs⟩) (hP' _ _ _ _ _) τ hτ _ _ m
      _ = FramedChordSpace.glue hp (component R M m (extendStrands ι (pairProd F (n + 1)) * x)) :=
          by
          rw [← mul_assoc, ← (comm _).eq, mul_assoc, e,
            glue_component_treeFactor_mul hp hF _ (fun q => by
              simpa only [Function.Embedding.trans_apply, innerEmb_leftStrand, innerEmb_rightStrand]
                using h q.succ) _ m,
            ← mul_assoc, ← e, (comm _).eq, ← map_mul (extendStrands ι),
            pairProd, extendStrands_ringPair]

/-- The factors on the pairs at the caps move to the pairs at the cups of the same circles. -/
theorem glue_component_pairProd_mul (hp : IsGluing p) :
    ∀ {n : ℕ} (ι ι' : Fin (n + n) ↪ Fin M),
      (∀ q, ∃ d, (∃ Q, p d ~r (ι' (rightStrand q), true) :: (ι' (leftStrand q), false) :: Q) ∧
        ∃ Q, p d ~r (ι (leftStrand q), false) :: (ι (rightStrand q), true) :: Q) →
      ∀ (x : ChordSeries R M) (m : ℕ),
      FramedChordSpace.glue hp (component R M m (extendStrands ι' (pairProd F n) * x)) =
        FramedChordSpace.glue hp (component R M m (x * extendStrands ι (pairProd F n)))
  | 0, _, _, _, _, _ => by simp [pairProd]
  | n + 1, ι, ι', h, x, m => by
    obtain ⟨d, ⟨Q, hQ⟩, ⟨Q', hQ'⟩⟩ := h 0
    have e : ∀ (ν : Fin ((n + 1) + (n + 1)) ↪ Fin M) (y : ChordSeries R (n + n)),
        extendStrands ν (extendStrands (innerEmb n) y) =
          extendStrands ((innerEmb n).trans ν) y := fun ν =>
      extendStrands_extendStrands _ _ _ fun _ => rfl
    have e' : ∀ (ν : Fin ((n + 1) + (n + 1)) ↪ Fin M) (y : ChordSeries R 2),
        extendStrands ν (extendStrands (ringPair n) y) =
          extendStrands ((ringPair n).trans ν) y := fun ν =>
      extendStrands_extendStrands _ _ _ fun _ => rfl
    simp only [pairProd, map_mul (extendStrands ι), map_mul (extendStrands ι'), e, e']
    rw [mul_assoc, glue_component_extendStrands_mul hp (c := d) (Q := Q) (Q' := Q')
        (ι := (ringPair n).trans ι') (by exact hQ) (κ := (ringPair n).trans ι) (by exact hQ'),
      mul_assoc, glue_component_pairProd_mul hp ((innerEmb n).trans ι) ((innerEmb n).trans ι')
        (fun q => by
          simpa only [Function.Embedding.trans_apply, innerEmb_leftStrand, innerEmb_rightStrand]
                using h q.succ),
      mul_assoc]

/-- In the closure of a braid the circle through a cup also runs through the cap above its
returning strand. -/
theorem exists_closureGluing_rotations {π : Equiv.Perm (Fin n)} {x : Fin k → Fin n}
    (hp : IsGluing (closureGluing π x)) (q : Fin n) :
    ∃ d, (∃ Q, closureGluing π x d ~r
        (rightStrand (π⁻¹ q), true) :: (leftStrand q, false) :: Q) ∧
      ∃ Q, closureGluing π x d ~r (leftStrand q, false) :: (rightStrand q, true) :: Q := by
  obtain ⟨d, hd⟩ : ∃ d, leftStrand q ∈ (closureGluing π x d).map Prod.fst := by
    by_contra hne
    simp only [not_exists] at hne
    simpa [List.count_eq_zero.2 (hne _)] using hp (leftStrand q)
  obtain ⟨j, hj⟩ : ∃ j, π^[j] (x d) = q := by
    simp only [closureGluing, List.map_flatMap, List.mem_flatMap] at hd
    obtain ⟨j, -, hj⟩ := hd
    refine ⟨j, ?_⟩
    rw [Equiv.Perm.iterate_eq_pow]
    simp [leftStrand, rightStrand, Fin.ext_iff] at hj
    rcases hj with hj | hj
    · exact Fin.ext hj.symm
    · omega
  let g : Fin n → List (Fin (n + n) × Bool) := fun s =>
    [(leftStrand s, false), (rightStrand s, true)]
  have hx : x d ∈ Function.periodicPts π := π.injective.mem_periodicPts _
  have hrot : closureGluing π x d ~r
      ((List.range (Function.minimalPeriod π q)).map fun i => π^[i] q).flatMap g := by
    have h := (Function.periodicOrbit_apply_iterate_eq hx j).symm
    rw [hj, Function.periodicOrbit, Function.periodicOrbit, Cycle.coe_eq_coe] at h
    refine .trans ?_ (isRotated_flatMap h g)
    rw [List.flatMap_map]
    simp only [closureGluing, ← Equiv.Perm.iterate_eq_pow]
    exact .refl _
  obtain ⟨P, hP⟩ : ∃ P, Function.minimalPeriod π q = P + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Function.minimalPeriod_pos_of_mem_periodicPts
      (π.injective.mem_periodicPts q)).ne'
  have hlast : π^[P] q = π⁻¹ q := by
    have h := Function.iterate_minimalPeriod (f := π) (x := q)
    rw [hP, Function.iterate_succ_apply'] at h
    exact (Equiv.Perm.eq_inv_iff_eq.2 h)
  refine ⟨d, ?_, ⟨((List.range P).map fun i => π^[i + 1] q).flatMap g, ?_⟩⟩
  · rw [hP, List.range_succ, List.map_append, List.flatMap_append] at hrot
    cases P with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hlast
      refine ⟨[], hrot.trans ?_⟩
      simpa [g, ← hlast] using List.isRotated_concat (rightStrand q, true) [(leftStrand q, false)]
    | succ P =>
      rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons] at hrot
      refine ⟨(rightStrand q, true) :: (((List.range P).map Nat.succ).map fun i => π^[i] q).flatMap
          g
        ++ [(leftStrand (π^[P + 1] q), false)], hrot.trans ?_⟩
      have := List.isRotated_concat (rightStrand (π⁻¹ q), true)
        ((leftStrand q, false) :: (rightStrand q, true) ::
          ((((List.range P).map Nat.succ).map fun i => π^[i] q).flatMap g ++
            [(leftStrand (π^[P + 1] q), false)]))
      simpa [g, hlast] using this
  · rw [hP, List.range_succ_eq_map] at hrot
    simpa [g, Function.comp_def] using hrot

variable [Algebra ℚ R]

/-- The glued value of a braid closed by nested cups is the same for a twisted associator. -/
theorem glue_component_braidValue_twist (F : (ChordSeries R 2)ˣ)
    (hs : IsSymmetric (F : ChordSeries R 2)) (hF : deleteStrand 0 (F : ChordSeries R 2) = 1)
    {Φ : ChordSeries R 3} (hΦ : IsSkewSymmetric Φ) (w : List (Fin (n - 1) × Bool))
    {x : Fin k → Fin n}
    (hp : IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x)) (m : ℕ) :
    FramedChordSpace.glue hp (component R (n + n) m (braidValue (twist F Φ) w)) =
      FramedChordSpace.glue hp (component R (n + n) m (braidValue Φ w)) := by
  set σ := BraidGroup.toPerm (BraidGroup.ofWord w) with hσ
  let ι := Function.Embedding.refl (Fin (n + n))
  let ι' := (rightPerm σ).toEmbedding
  have hF' : deleteStrand 0 (↑F⁻¹ : ChordSeries R 2) = 1 := by
    simpa [hF] using map_inv_mul (deleteStrand 0) F
  have hinv : permuteStrands (rightPerm σ) (treeFactor (↑F⁻¹ : ChordSeries R 2) n) *
      permuteStrands (rightPerm σ) (treeFactor (F : ChordSeries R 2) n) = 1 := by
    rw [← map_mul, ← treeFactor_mul, Units.inv_mul, treeFactor_one, map_one]
  have h : braidValue (twist F Φ) w =
      extendStrands ι' (treeFactor (↑F⁻¹ : ChordSeries R 2) n) *
        (braidValue Φ w * extendStrands ι (treeFactor (F : ChordSeries R 2) n)) := by
    rw [extendStrands_refl, ← permuteStrands_mul_braidValue_twist F hΦ hs w, ← hσ, ← mul_assoc]
    exact (one_mul _).symm.trans (congrArg (· * _) hinv.symm)
  have hrot := exists_closureGluing_rotations hp
  have hcap : ∀ q, IsCap (closureGluing σ⁻¹ x) (ι' (rightStrand q)) (ι' (leftStrand q)) := fun q =>
      by
    obtain ⟨d, hQ, -⟩ := hrot q
    simpa [IsCap, ι', rightPerm_leftStrand, rightPerm_rightStrand] using
      (⟨d, hQ⟩ : ∃ d, ∃ Q, _)
  have hcup : ∀ q, IsCup (closureGluing σ⁻¹ x) (ι (leftStrand q)) (ι (rightStrand q)) := fun q =>
    have ⟨d, _, hQ⟩ := hrot q
    ⟨d, hQ⟩
  rw [h, ← mul_assoc, glue_component_mul_treeFactor hp hF ι hcup _ m, mul_assoc,
    glue_component_treeFactor_mul hp hF' ι' hcap _ m,
    glue_component_pairProd_mul hp ι ι' (fun q => by
      simpa [ι, ι', rightPerm_leftStrand, rightPerm_rightStrand] using hrot q) _ m,
    extendStrands_refl, extendStrands_refl, mul_assoc, ← pairProd_mul, Units.mul_inv, pairProd_one,
    mul_one]

end CupTree

end Canon.FiniteType
