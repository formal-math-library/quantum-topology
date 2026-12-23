/-
The pairing of the generators of a finger system by the bigons at the ends of its fingers.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.Sutured.AcyclicPairing
import Canon.Lemmas.Sutured.ClassDomains
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.NotTaut.AcyclicLoop
import Canon.Lemmas.Sutured.NotTaut.Defect
import Canon.Lemmas.Sutured.NotTaut.StripCorners

/-!
# The acyclic pairing of a finger system

The pivot of a generator depends on its defects only, so it is the same for generators joined by
a class.  The point of the generator on the pushed circle of the pivot is an end of a segment;
exchanging it for the other end pairs the generators, and the pair is joined by the bigon beyond
the segment.  Between different pairs the non-zero counts of non-negative classes of index one
admit no loop.

What the counts and indices have to satisfy is taken as hypotheses: the defects agree along
classes, the index of a periodic class is that of its combination of the piece domains, the
bigon is a class of index one, and a non-zero count has such a non-negative class.

## Main results

* `Sutured.FingerSystem.exists_generator_exchange`: exchanging the two ends of a segment.
* `Sutured.FingerSystem.exists_acyclicPairing`: the pairing, the domain of every non-negative
  class within a pair, and the absence of loops.
* `Sutured.FingerSystem.subsingleton_homologyModTwo`: the homology modulo two vanishes.
-/

open Set
open Complex (I)
open Manifold3 (circleSet)
open HeegaardFloer (torus)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}

/-- A vertical at a level lies on one lower circle across the rectangle. -/
theorem FingerPush.exists_vertical_mem_lower (F : FingerPush E Pl Pu) (C : Fin F.count) {t : ℝ}
    (ht : t ∈ F.levels C) :
    ∃ i, ∀ y ∈ Ioo (-1 : ℝ) 1, F.chart C ⟨t, y⟩ ∈ range (E.lower i) := by
  have hfam := E.isCurveFamily_lower
  obtain ⟨h0, h1⟩ := F.levels_subset C ht
  set J : Set ℂ := (fun y : ℝ => (t : ℂ) + (y : ℂ) * I) '' Ioo (-1 : ℝ) 1
  have hbox : J ⊆ fingerBox := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hy⟩
  have hlow : F.chart C '' J ⊆ circleSet E.lower := by
    rintro _ ⟨z, hz, rfl⟩
    refine (F.mem_lower C z (hbox hz)).2 ?_
    obtain ⟨y, -, rfl⟩ := hz
    simpa using ht
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hlow ⟨_, ⟨0, by norm_num, rfl⟩, rfl⟩)
  set V : Set E.Surface := ⋃ k ∈ ({i}ᶜ : Set (Fin E.size)), range (E.lower k)
  have hd : ∀ p ∈ range (E.lower i), p ∉ V := fun p hp h => by
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hfam.disjoint hk) hpk hp
  have hsub : F.chart C '' J ⊆ range (E.lower i) := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      ((isPreconnected_Ioo.image _ (Continuous.continuousOn (by fun_prop))).image _
        ((F.isDisc C).contMDiffOn.continuousOn.mono hbox)) _ V
      (isCompact_range (hfam.continuous i)).isClosed
      ((toFinite _).isClosed_biUnion fun k _ => (isCompact_range (hfam.continuous k)).isClosed)
      (fun p hp => ?_) (eq_empty_iff_forall_notMem.2 fun p hp => hd p hp.2.1 hp.2.2)).resolve_right
      fun h => hd _ hi (h ⟨_, ⟨0, by norm_num, rfl⟩, rfl⟩)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hlow hp)
    rcases eq_or_ne k i with rfl | hne
    · exact Or.inl hk
    · exact Or.inr (mem_iUnion₂.2 ⟨k, hne, hk⟩)
  exact ⟨i, fun y hy => hsub ⟨_, ⟨y, hy, rfl⟩, congrArg _ (Complex.ext (by simp) (by simp))⟩⟩

namespace FingerSystem

variable (F : FingerSystem E Pl Pu)

/-- The two ends of a segment lie on one lower circle. -/
theorem exists_edge_mem_lower (C : Fin F.count) {t : ℝ} (ht : t ∈ F.levels C) :
    ∃ i, ∀ b, F.edge C t b ∈ range (E.lower i) := by
  obtain ⟨i, hi⟩ := F.exists_vertical_mem_lower C ht
  obtain ⟨⟨h0, h1⟩, -⟩ := fingerHeight_spec
    (⟨(F.levels_subset C ht).1, by linarith [(F.levels_subset C ht).2]⟩ : t ∈ Ioo (0 : ℝ) (3 / 2))
  refine ⟨i, fun b => ?_⟩
  cases b <;>
    · simp only [FingerPush.edge, ↓reduceIte, Bool.false_eq_true]
      exact hi _ ⟨by linarith, by linarith⟩

omit F in
open Classical in
/-- Changing one entry of a tuple changes one point. -/
theorem points_mk_update {d : ℕ} {S : Type*} [TopologicalSpace S] (P : Fin d → S) (k : Fin d)
    (q : S) : SymmetricProductSpace.points (SymmetricProductSpace.mk (Function.update P k q)) =
      (SymmetricProductSpace.points (SymmetricProductSpace.mk P)).erase (P k) + {q} := by
  have key : ∀ Q : Fin d → S, SymmetricProductSpace.points (SymmetricProductSpace.mk Q) =
      Q k ::ₘ (Finset.univ.erase k).val.map Q := fun Q => by
    rw [SymmetricProductSpace.points_mk, ← Fin.univ_val_map, Finset.erase_val,
      ← Multiset.map_cons, Multiset.cons_erase (Finset.mem_univ_val k)]
  rw [key, key, Multiset.erase_cons_head, Function.update_self, Multiset.add_comm,
    Multiset.singleton_add]
  refine congrArg _ (Multiset.map_congr rfl fun l hl => Function.update_of_ne ?_ q P)
  exact (Finset.mem_erase.1 (show l ∈ Finset.univ.erase k from hl)).1

open Classical in
/-- **The exchange.**  A generator with one end of a segment among its points gives one with the
other end instead. -/
theorem exists_generator_exchange (x : E.Generator) {C : Fin F.count} {t : ℝ}
    (ht : t ∈ F.levels C) {b : Bool}
    (hx : F.edge C t b ∈ SymmetricProductSpace.points (x : E.SymProduct)) :
    ∃ y : E.Generator, SymmetricProductSpace.points (y : E.SymProduct) =
      (SymmetricProductSpace.points (x : E.SymProduct)).erase (F.edge C t b) +
        {F.edge C t !b} := by
  obtain ⟨i, hi⟩ := F.exists_edge_mem_lower C ht
  have key : ∀ {c : Fin E.size → Circle → E.Surface}, HeegaardFloer.CurveFamily.IsCurveFamily c →
      ∀ {j}, F.edge C t b ∈ range (c j) → F.edge C t (!b) ∈ range (c j) →
      (x : E.SymProduct) ∈ torus (range ∘ c) →
      ∃ y ∈ torus (range ∘ c), SymmetricProductSpace.points y =
        (SymmetricProductSpace.points (x : E.SymProduct)).erase (F.edge C t b) +
          {F.edge C t !b} := by
    intro c hc j hp hq hxc
    obtain ⟨P, hP, hPx⟩ := hxc
    rw [← hPx] at hx ⊢
    obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hx
    obtain rfl : k = j := by
      by_contra hne
      exact disjoint_left.1 (hc.disjoint hne) (hP k) (hk ▸ hp)
    refine ⟨_, ⟨Function.update P k (F.edge C t !b), fun l => ?_, rfl⟩,
      by rw [points_mk_update, hk]⟩
    rcases eq_or_ne l k with rfl | hne
    · rw [Function.update_self]; exact hq
    · rw [Function.update_of_ne hne]; exact hP l
  obtain ⟨y, hy, hye⟩ := key E.isCurveFamily_lower (hi b) (hi !b) x.2.1
  obtain ⟨z, hz, hze⟩ := key E.isCurveFamily_upper (F.edge_mem_crossing C ht b).2
    (F.edge_mem_crossing C ht !b).2 x.2.2
  exact ⟨⟨y, hy, SymmetricProductSpace.ext (hze.trans hye.symm) ▸ hz⟩, hye⟩

/-- A generator has at most one point on a pushed circle. -/
theorem eq_of_edge_mem_points (x : E.Generator) {C : Fin F.count} {t t' : ℝ}
    (ht : t ∈ F.levels C) (ht' : t' ∈ F.levels C) {b b' : Bool}
    (h : F.edge C t b ∈ SymmetricProductSpace.points (x : E.SymProduct))
    (h' : F.edge C t' b' ∈ SymmetricProductSpace.points (x : E.SymProduct)) :
    t = t' ∧ b = b' := by
  classical
  refine F.edge_injective ht ht' ?_
  by_contra hne
  have h0 := count_eq_of_mem_upper x.2.2 h' (F.edge_mem_crossing C ht' b').2
    (F.edge_mem_crossing C ht b).2
  rw [if_neg hne, Multiset.count_eq_zero] at h0
  exact h0 h

variable [Nonempty E.Surface]

open Classical in
/-- **The pairing.**  The generators fall into sources, with the upper end of a segment of the
finger of the pivot, and targets, with the lower end; the exchange pairs them, and the counts
that have non-negative classes of index one have no loop between different pairs. -/
theorem exists_acyclicPairing {R : Type*} [Zero R] (n : E.Generator → E.Generator → R)
    (hχ : ∀ C, AlgebraicTopology.eulerCharacteristic ↥(F.piece C) +
      pieceEnds E.lower F.source Pl Pu (F.piece C) ≤ 0)
    (hdefect : ∀ x y f μ, E.IsClassDomain x y f μ → ∀ C,
      F.defect (x : E.SymProduct) C = F.defect (y : E.SymProduct) C)
    (hindex : ∀ x f μ, E.IsClassDomain x x f μ → ∀ m : Fin F.count → ℤ,
      (∀ p ∉ circleSet E.lower ∪ circleSet E.upper, f p = ∑ C, m C * F.dom C p) →
        μ = ∑ C, m C * F.pieceIndex (x : E.SymProduct) C)
    (htail : ∀ x y : E.Generator, ∀ C, ∀ t ∈ F.levels C,
      F.edge C t false ∈ SymmetricProductSpace.points (x : E.SymProduct) →
      SymmetricProductSpace.points (y : E.SymProduct) =
        (SymmetricProductSpace.points (x : E.SymProduct)).erase (F.edge C t false) +
          {F.edge C t true} →
      E.IsClassDomain x y ((F.tail C t).indicator 1) 1)
    (hcount : ∀ x y, n x y ≠ 0 →
      ∃ f, E.IsClassDomain x y f 1 ∧ ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, 0 ≤ f p) :
    ∃ (A : Set E.Generator) (e : ↥A ≃ ↥Aᶜ),
      (∀ a : A, ∃ C, ∃ t ∈ F.levels C,
        F.edge C t false ∈ SymmetricProductSpace.points ((a : E.Generator) : E.SymProduct) ∧
        SymmetricProductSpace.points ((e a : E.Generator) : E.SymProduct) =
          (SymmetricProductSpace.points ((a : E.Generator) : E.SymProduct)).erase
            (F.edge C t false) + {F.edge C t true}) ∧
      (∀ a : A, ∀ C, ∀ t ∈ F.levels C,
        F.edge C t false ∈ SymmetricProductSpace.points ((a : E.Generator) : E.SymProduct) →
        SymmetricProductSpace.points ((e a : E.Generator) : E.SymProduct) =
          (SymmetricProductSpace.points ((a : E.Generator) : E.SymProduct)).erase
            (F.edge C t false) + {F.edge C t true} →
        ∀ f, E.IsClassDomain a (e a) f 1 → (∀ p ∉ circleSet E.lower ∪ circleSet E.upper, 0 ≤ f p) →
          ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, f p = (F.tail C t).indicator 1 p) ∧
      ∀ a : A, ¬ Relation.TransGen (fun a a' : A => a ≠ a' ∧ n a (e a') ≠ 0) a a := by
  -- the pivot, a function of the defects
  let Q : (Fin F.count → ℤ) → Fin F.count → Prop := fun δ C => δ C < 0 ∧
    ∀ T : Finset (Fin F.count), C ∈ T → (∀ C' ∈ T, C' ≠ C → ∃ p ∈ T, F.parent C' = some p) →
      ∑ C' ∈ T, (AlgebraicTopology.eulerCharacteristic ↥(F.piece C') +
        pieceEnds E.lower F.source Pl Pu (F.piece C') + δ C') < 0
  let pv : E.Generator → Fin F.count := fun x => (F.exists_pivot hχ x.2).choose
  have hQ : ∀ x : E.Generator, Q (F.defect (x : E.SymProduct)) (pv x) :=
    fun x => (F.exists_pivot hχ x.2).choose_spec
  have hpv : ∀ {x y f μ}, E.IsClassDomain x y f μ → pv y = pv x := fun {x y f μ} h => by
    have hfun : F.defect (x : E.SymProduct) = F.defect (y : E.SymProduct) :=
      funext (hdefect x y f μ h)
    simp only [pv, pieceIndex, hfun]
  have htot : ∀ x : E.Generator, ∃ t ∈ F.levels (pv x), ∃ b,
      F.edge (pv x) t b ∈ SymmetricProductSpace.points (x : E.SymProduct) := fun x => by
    obtain ⟨t, ht, b, -, h⟩ := F.exists_isUsed_of_defect_neg (hQ x).1
    exact ⟨t, ht, b, h⟩
  let A : Set E.Generator := {x | ∃ t ∈ F.levels (pv x),
    F.edge (pv x) t false ∈ SymmetricProductSpace.points (x : E.SymProduct)}
  -- exchanged generators
  have hswap : ∀ {x y : E.Generator} {t : ℝ}, t ∈ F.levels (pv x) →
      F.edge (pv x) t false ∈ SymmetricProductSpace.points (x : E.SymProduct) →
      SymmetricProductSpace.points (y : E.SymProduct) =
        (SymmetricProductSpace.points (x : E.SymProduct)).erase (F.edge (pv x) t false) +
          {F.edge (pv x) t true} →
      pv y = pv x ∧ F.edge (pv x) t true ∈ SymmetricProductSpace.points (y : E.SymProduct) ∧
        y ∉ A := by
    intro x y t ht hx hy
    have he := hpv (htail x y _ t ht hx hy)
    have hmem : F.edge (pv x) t true ∈ SymmetricProductSpace.points (y : E.SymProduct) := by
      rw [hy]; simp
    refine ⟨he, hmem, fun ⟨t', ht', h'⟩ => ?_⟩
    rw [he] at ht' h'
    simpa using (F.eq_of_edge_mem_points y ht' ht h' hmem).2
  choose t ht hta using fun a : A => a.2
  choose f hf using fun a : A => F.exists_generator_exchange (a : E.Generator) (ht a) (hta a)
  simp only [Bool.not_false] at hf
  let ef : A → ↥Aᶜ := fun a => ⟨f a, (hswap (ht a) (hta a) (hf a)).2.2⟩
  have hback : ∀ a : A, SymmetricProductSpace.points ((a : E.Generator) : E.SymProduct) =
      (SymmetricProductSpace.points (f a : E.SymProduct)).erase (F.edge (pv a) (t a) true) +
        {F.edge (pv a) (t a) false} := fun a => by
    rw [hf a, Multiset.add_comm _ {F.edge _ _ true}, Multiset.singleton_add,
      Multiset.erase_cons_head, Multiset.add_comm, Multiset.singleton_add,
      Multiset.cons_erase (hta a)]
  have hinj : Function.Injective ef := fun a a' h => by
    have hff : f a = f a' := congrArg Subtype.val h
    obtain ⟨he, hmem, -⟩ := hswap (ht a) (hta a) (hf a)
    obtain ⟨he', hmem', -⟩ := hswap (ht a') (hta a') (hf a')
    have hC : pv a' = pv (a : E.Generator) := by rw [← he', ← hff, he]
    rw [← hff, hC] at hmem'
    have htt := (F.eq_of_edge_mem_points (f a) (hC ▸ ht a') (ht a) hmem' hmem).1
    refine Subtype.ext (Subtype.ext (SymmetricProductSpace.ext ?_))
    rw [hback a, hback a', hff, hC, htt]
  have hsurj : Function.Surjective ef := fun ⟨y, hy⟩ => by
    obtain ⟨t₀, ht₀, b, hb⟩ := htot y
    cases b with
    | false => exact absurd ⟨t₀, ht₀, hb⟩ hy
    | true =>
      obtain ⟨x, hx⟩ := F.exists_generator_exchange y ht₀ hb
      simp only [Bool.not_true] at hx
      have hxm : F.edge (pv y) t₀ false ∈ SymmetricProductSpace.points (x : E.SymProduct) := by
        rw [hx]; simp
      have hyx : SymmetricProductSpace.points (y : E.SymProduct) =
          (SymmetricProductSpace.points (x : E.SymProduct)).erase (F.edge (pv y) t₀ false) +
            {F.edge (pv y) t₀ true} := by
        rw [hx, Multiset.add_comm _ {F.edge _ _ false}, Multiset.singleton_add,
          Multiset.erase_cons_head, Multiset.add_comm, Multiset.singleton_add,
          Multiset.cons_erase hb]
      have hC : pv x = pv y := (hpv (htail x y _ t₀ ht₀ hxm hyx)).symm
      have hxA : x ∈ A := ⟨t₀, hC ▸ ht₀, hC ▸ hxm⟩
      have htt := (F.eq_of_edge_mem_points x (ht ⟨x, hxA⟩) (hC ▸ ht₀) (hta ⟨x, hxA⟩)
        (hC ▸ hxm)).1
      exact ⟨⟨x, hxA⟩, Subtype.ext (Subtype.ext (SymmetricProductSpace.ext (by
        rw [hf ⟨x, hxA⟩, htt, hC, hyx])))⟩
  refine ⟨A, Equiv.ofBijective ef ⟨hinj, hsurj⟩,
    fun a => ⟨pv a, t a, ht a, hta a, hf a⟩, ?_⟩
  let cls : E.Generator → E.Generator →
      (↥(circleSet E.lower ∪ circleSet E.upper)ᶜ → ℤ) → ℤ → Prop :=
    fun x y D μ => ∃ g, E.IsClassDomain x y g μ ∧ ∀ p, D p = g p.1
  have hB : ∀ a : A, ∀ p, p.1 ∉ F.strip (pv a) →
      (fun p : ↥(circleSet E.lower ∪ circleSet E.upper)ᶜ =>
        (F.tail (pv a) (t a)).indicator (1 : E.Surface → ℤ) p.1) p = 0 := fun a p hp =>
    indicator_of_notMem (fun h => hp (image_mono
      (fingerTail_subset (F.levels_subset _ (ht a)).1.le) h)) _
  have hvanish : ∀ {a : A} {D}, cls a a D 0 →
      (∀ p ∉ {p : ↥(circleSet E.lower ∪ circleSet E.upper)ᶜ | p.1 ∈ F.strip (pv a)}, 0 ≤ D p) →
      D = 0 := by
    intro a D hD hoff
    refine eq_zero_of_nonneg_off_strip (parent := F.parent)
      (ι := fun a : A => (a : E.Generator)) (cls := cls) (pivot := fun a => pv a)
      (strip := fun C => {p | p.1 ∈ F.strip C}) (fun C p => F.dom C p.1)
      (fun a => F.pieceIndex ((a : E.Generator) : E.SymProduct))
      {p | p.1 ∈ F.spots} (fun C => ⟨F.sample C, (F.sample_notMem C).1⟩)
      (fun C => ⟨F.tip C, F.tip_notMem_circles C⟩) ?_ ?_ ?_
      (fun m C => F.sum_dom_sample m C) (fun m C => F.sum_dom_tip m C) ?_ ?_ hD hoff
    · exact fun p hp C h => (F.spots_notMem _ hp).2.2 C
        (image_mono (fingerStrip_subset.trans closedStrip_subset_fingerBox) h)
    · exact fun C C' h => (F.sample_notMem C).2.2 C'
        (image_mono (fingerStrip_subset.trans closedStrip_subset_fingerBox) h)
    · exact fun C C' hne h => hne ((F.mem_strip_box FingerPush.tip_mem_fingerBox).1 h).1.symm
    · rintro a D μ ⟨g, hg, hD⟩ hspot
      obtain ⟨m, hm⟩ := F.span g hg.isPeriodicDomain fun s hs => by
        simpa [hD] using hspot ⟨s, (F.spots_notMem s hs).1⟩ hs
      exact ⟨m, fun p => by rw [hD p]; exact hm p.1 p.2, hindex _ g μ hg m hm⟩
    · exact fun a m h0 hdec hsum => eq_zero_of_decreasing_of_sum_mul_eq_zero F.parent_wellFounded
        _ m (pv a) h0 hdec (hQ a).2 hsum
  refine ⟨fun a C s hs hsa hes g hg hg0 p hp => ?_, fun a => ?_⟩
  · -- the classes from a source to its target
    obtain ⟨he, hmem, -⟩ := hswap (ht a) (hta a) (hf a)
    have hmem' : F.edge C s true ∈ SymmetricProductSpace.points (f a : E.SymProduct) := by
      rw [show SymmetricProductSpace.points (f a : E.SymProduct) = _ from hes]; simp
    obtain ⟨rfl, rfl⟩ : C = pv a ∧ s = t a := by
      have hC : C = pv a := by
        by_contra hne
        rw [hf a, Multiset.mem_add, Multiset.mem_singleton] at hmem'
        rcases hmem' with h | h
        · simpa using
            (F.eq_of_edge_mem_points (a : E.Generator) hs hs (Multiset.mem_of_mem_erase h) hsa).2
        · exact disjoint_left.1 (F.chart_disjoint hne)
            (mem_image_of_mem _ (F.edgePoint_mem_fingerBox hs true))
            (show F.edge C s true ∈ _ by
              rw [h]; exact mem_image_of_mem _ (F.edgePoint_mem_fingerBox (ht a) true))
      subst hC
      exact ⟨rfl, (F.eq_of_edge_mem_points (a : E.Generator) hs (ht a) hsa (hta a)).1⟩
    have hQ0 : cls a a (fun q => g q.1 - (F.tail (pv a) (t a)).indicator 1 q.1) 0 :=
      ⟨g + -((F.tail (pv a) (t a)).indicator 1),
        by simpa using hg.trans (htail _ _ _ _ (ht a) (hta a) (hf a)).symm,
        fun q => by simp [sub_eq_add_neg]⟩
    have h0 := congrFun (hvanish hQ0 fun q hq => by
      simpa [show (F.tail (pv a) (t a)).indicator (1 : E.Surface → ℤ) q.1 = 0 from hB a q hq]
        using hg0 q.1 q.2) ⟨p, hp⟩
    simpa [sub_eq_zero] using h0
  -- no loops
  refine not_transGen_of_fingers (S := ↥(circleSet E.lower ∪ circleSet E.upper)ᶜ)
    (ι := fun a : A => (a : E.Generator))
    (e := f) (B := fun a p => (F.tail (pv a) (t a)).indicator 1 p.1)
    (strip := fun C => {p | p.1 ∈ F.strip C}) (pivot := fun a => pv a) (cls := cls)
    ?_ ?_ (fun a => ⟨_, htail _ _ _ _ (ht a) (hta a) (hf a), fun _ => rfl⟩) hB
    (fun ⟨_, hg, _⟩ => hpv hg) ?_ hvanish ?_ a
  · rintro x y z D D' μ ν ⟨g, hg, hD⟩ ⟨g', hg', hD'⟩
    exact ⟨g + g', hg.trans hg', fun p => by simp [hD, hD']⟩
  · rintro x y D μ ⟨g, hg, hD⟩
    exact ⟨-g, hg.symm, fun p => by simp [hD]⟩
  · rintro a a' ⟨hne, hn⟩
    obtain ⟨g, hg, hg0⟩ := hcount _ _ hn
    exact ⟨hne, fun p => g p.1, ⟨g, hg, fun _ => rfl⟩, fun p => hg0 p.1 p.2⟩
  · rintro a a' D ⟨g, ⟨φ, hφ, -, -⟩, hD⟩ hC hoff
    have ht' : t a' ∈ F.levels (pv a) := hC ▸ ht a'
    have hm' : F.edge (pv a) (t a') true ∈ SymmetricProductSpace.points (f a' : E.SymProduct) := by
      rw [hf a', ← hC]; simp
    obtain ⟨-, hp⟩ := F.points_eq_of_class_in_strip (a : E.Generator).2 (f a').2 hφ
      (fun p hp hps => by rw [← hD ⟨p, hp⟩]; exact hoff ⟨p, hp⟩ hps) (ht a) ht' (hta a) hm'
    exact hinj (Subtype.ext (Subtype.ext (SymmetricProductSpace.ext ((hp.trans (hf a).symm).symm))))

open Classical in
/-- **The homology modulo two vanishes**, once the differential squares to zero, the bigons have
odd counts and the counted classes with disks have non-negative domains.  For the count of a
bigon one may assume that every counted class with disks between its ends has the bigon as
domain. -/
theorem subsingleton_homologyModTwo
    (T : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper)) (J : T.Path)
    (hχ : ∀ C, AlgebraicTopology.eulerCharacteristic ↥(F.piece C) +
      pieceEnds E.lower F.source Pl Pu (F.piece C) ≤ 0)
    (hdefect : ∀ x y f μ, E.IsClassDomain x y f μ → ∀ C,
      F.defect (x : E.SymProduct) C = F.defect (y : E.SymProduct) C)
    (hindex : ∀ x f μ, E.IsClassDomain x x f μ → ∀ m : Fin F.count → ℤ,
      (∀ p ∉ circleSet E.lower ∪ circleSet E.upper, f p = ∑ C, m C * F.dom C p) →
        μ = ∑ C, m C * F.pieceIndex (x : E.SymProduct) C)
    (htail : ∀ x y : E.Generator, ∀ C, ∀ t ∈ F.levels C,
      F.edge C t false ∈ SymmetricProductSpace.points (x : E.SymProduct) →
      SymmetricProductSpace.points (y : E.SymProduct) =
        (SymmetricProductSpace.points (x : E.SymProduct)).erase (F.edge C t false) +
          {F.edge C t true} →
      E.IsClassDomain x y ((F.tail C t).indicator 1) 1)
    (hbigon : ∀ x y : E.Generator, ∀ C, ∀ t ∈ F.levels C,
      F.edge C t false ∈ SymmetricProductSpace.points (x : E.SymProduct) →
      SymmetricProductSpace.points (y : E.SymProduct) =
        (SymmetricProductSpace.points (x : E.SymProduct)).erase (F.edge C t false) +
          {F.edge C t true} →
      (∀ φ, E.IsCounted x y φ →
        (HeegaardFloer.unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1 (torus (range ∘ E.lower))
          (torus (range ∘ E.upper)) (x : E.SymProduct) (y : E.SymProduct) φ).Nonempty →
        ∀ f, FloerAnalysis.IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
          ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, f p = (F.tail C t).indicator 1 p) →
      HeegaardFloer.diskCount SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) J.1
        (x : E.SymProduct) (y : E.SymProduct) (E.IsCounted x y) = 1)
    (hpos : ∀ x y : E.Generator, ∀ φ, E.IsCounted x y φ →
      (HeegaardFloer.unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1 (torus (range ∘ E.lower))
        (torus (range ∘ E.upper)) (x : E.SymProduct) (y : E.SymProduct) φ).Nonempty →
      ∀ f, FloerAnalysis.IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
        ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, 0 ≤ f p)
    (hd : ∀ c, Finsupp.linearCombination (ZMod 2) (fun x : E.Generator => ∑ᶠ y : E.Generator,
        Finsupp.single y (HeegaardFloer.diskCount SymmetricProductSpace.mk (range ∘ E.lower)
          (range ∘ E.upper) J.1 (x : E.SymProduct) (y : E.SymProduct) (E.IsCounted x y)))
      (Finsupp.linearCombination (ZMod 2) (fun x : E.Generator => ∑ᶠ y : E.Generator,
        Finsupp.single y (HeegaardFloer.diskCount SymmetricProductSpace.mk (range ∘ E.lower)
          (range ∘ E.upper) J.1 (x : E.SymProduct) (y : E.SymProduct) (E.IsCounted x y))) c) = 0) :
    Subsingleton (E.homologyModTwo T J) := by
  have := E.t2Space_surface
  have : Finite E.Generator := (FloerAnalysis.finite_generators E.isCurveFamily_lower
    E.isCurveFamily_upper E.transverse).to_subtype
  obtain ⟨A, e, he, huniq, hacyclic⟩ := F.exists_acyclicPairing
    (fun x y : E.Generator => HeegaardFloer.diskCount SymmetricProductSpace.mk (range ∘ E.lower)
      (range ∘ E.upper) J.1 (x : E.SymProduct) (y : E.SymProduct) (E.IsCounted x y))
    hχ hdefect hindex htail fun x y hn => by
      obtain ⟨φ, hφ⟩ := not_forall.1 fun h => hn (finsum_eq_zero_of_forall_eq_zero h)
      split_ifs at hφ with h
      · obtain ⟨f, hf, hcls⟩ := h.2.exists_isClassDomain
        exact ⟨f, hcls, hpos x y φ h.2
          (Set.nonempty_of_ncard_ne_zero fun h0 => hφ ((congrArg _ h0).trans Nat.cast_zero)) f hf⟩
      · exact absurd rfl hφ
  refine HeegaardFloer.subsingleton_differentialHomology_of_acyclicPairing _ e hd (fun a => ?_)
    hacyclic
  obtain ⟨C, t, ht, hx, hy⟩ := he a
  refine hbigon _ _ C t ht hx hy fun φ hφ hne f hf => ?_
  exact huniq a C t ht hx hy f
    ⟨φ, hf, (hφ.1 1).2 rfl, fun p hp => (hφ.2 p hp (f p)).1 ((hf p hp.1 (f p)).2 rfl)⟩
    (hpos _ _ φ hφ hne f hf)

end Sutured.FingerSystem

end
