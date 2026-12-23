/-
The pushforward of the locus of a cap composed with its cup.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.CechFinite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Subfamily
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPairCover
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPairFibre
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.BubbleLocus
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardStructure
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardTwoMembers

/-!
# The pushforward of the locus of a cap composed with its cup

The chains of length `n + 2` related by one cap to two chains of length `n` form a projective line
bundle over the diagonal, trivialised over each intersection of charts by the two charts of the
words with a pair of letters inserted.  So the derived pushforward of its structure sheaf along the
factor of the longer chains is the structure sheaf of the diagonal.

## Main results

* `KernelCalculus.CautisKamnitzer.isTwoCover_bubbleIdeal`: the cover by two charts.
* `KernelCalculus.CautisKamnitzer.nonempty_pushforwardSnd_bubbleSheaf_iso`: the pushforward.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open scoped TensorProduct

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

section Equal

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  {J : ∀ U, Ideal ((X.prod Y).ring U)}
  (hJ : ∀ {U V : {s : Finset ι // s.Nonempty} × Q} (h : U ≤ V), ∀ x ∈ J U,
    (X.prod Y).res h x ∈ J V)
  (hJ₀ : ∀ U, ∀ x ∈ J U, ∀ d, ((X.prod Y).coaction U x).coeff d ∈ J U)
  {M : (X.prod Y).Modules} (hM : M = structureSheaf J hJ)

include hJ₀ hM

/-- The criterion for the pushforward of a structure sheaf, for a sheaf equal to it. -/
theorem nonempty_pushforwardSnd_iso_of_eq {I : ∀ V, Ideal (Y.ring V)}
    (hI : ∀ {U V : Q} (h : U ≤ V), ∀ x ∈ I U, Y.res h x ∈ I V)
    (hmap : ∀ U V, ∀ b ∈ I V, sndRing X Y V U b ∈ J (U, V))
    {N : Y.Modules} (hN : N = structureSheaf I hI)
    (hinj : ∀ V b, (∀ j : ι, sndRing X Y V (chartPos {j}) b ∈ J (chartPos {j}, V)) → b ∈ I V)
    (hglue : ∀ (V : Q) (f : ∀ j : ι, (X.prod Y).ring (chartPos {j}, V)),
      (∀ j j' : ι,
        (X.prod Y).res (pair_le chartPos (fun hS h => chartPos_mono hS h) V
            (Finset.singleton_nonempty j) (show {j} ⊆ ({j, j'} : Finset ι) by simp)) (f j) -
          (X.prod Y).res (pair_le chartPos (fun hS h => chartPos_mono hS h) V
            (Finset.singleton_nonempty j') (show {j'} ⊆ ({j, j'} : Finset ι) by simp)) (f j') ∈
          J (chartPos {j, j'}, V)) →
        ∃ b, ∀ j, f j - sndRing X Y V (chartPos {j}) b ∈ J (chartPos {j}, V))
    (hvan : ∀ (V : Q) (q : ℕ), 1 ≤ q → Limits.IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology (q : ℤ))) :
    Nonempty ((derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj N) := by
  subst hM hN
  exact nonempty_pushforwardSnd_structureSheaf_iso @hJ @hI hJ₀ hmap hinj hglue hvan

/-- The vanishing for the structure sheaf, for a sheaf equal to it. -/
theorem isZero_homology_cech_of_eq (hcoh : IsCoherent M) (f : Fin 2 → ι) (V : Q)
    (hcov : IsTwoCover f V J)
    (hsurj : ∀ y : (X.prod Y).ring (twoOpen f V {0, 1}), ∃ p q,
      y - ((X.prod Y).res (le_twoOpen_right f V) q - (X.prod Y).res (le_twoOpen_left f V) p) ∈
        J (twoOpen f V {0, 1}))
    {q : ℕ} (hq : 1 ≤ q) : Limits.IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology (q : ℤ)) := by
  subst hM
  exact isZero_homology_cech_of_two @hJ hJ₀ hcoh f V hcov hsurj hq

end Equal

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Chain

variable {N n i : ℕ} (hN : n + 2 ≤ N) (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The word of a tuple of letters, extended by zeros. -/
@[reducible] def extendWord (v : Fin n → Fin 2) (k : ℕ) : Fin 2 :=
  if h : k < n then v ⟨k, h⟩ else 0

/-- The universal chains over the intersections of the charts form an overlap family. -/
theorem isOverlapFamily_chartChain :
    IsOverlapFamily (fun v : Fin (n + 2) → Fin 2 => wordFrame (N := N) hN v)
      (fun S => chartChain hN (GradedRingDiagram.chartPos S)) := by
  refine ⟨wordFrame_injective hN, fun S hS => ?_⟩
  have h : chartFrames hN (GradedRingDiagram.chartPos S) = S.image (wordFrame hN) := by
    rw [GradedRingDiagram.chartPos_of_nonempty hS, chartFrames]
  exact h ▸ isUniversalFor_chartChain hN _

/-- The words of the two charts over an open of the shorter factors. -/
def IsBubbleWords (i : ℕ) (V : ChartSet n × ChartSet n) (f : Fin 2 → Fin (n + 2) → Fin 2) : Prop :=
  ∃ u, u ∈ V.1.1 ∧ ∃ v : Fin 2 → ℕ → Fin 2,
    (∀ c, IsPairInsertion i (extendWord u) (v c) ∧ v c i = c) ∧
      ∀ c, f c = fun k : Fin (n + 2) => v c k

theorem exists_isBubbleWords (i : ℕ) (V : ChartSet n × ChartSet n) :
    ∃ f, IsBubbleWords i V f := by
  obtain ⟨u, hu⟩ := V.1.2
  choose v hv using fun c => IsPairInsertion.exists_of_letter i (extendWord u) c
  exact ⟨fun c k => v c k, u, hu, v, hv, fun _ => rfl⟩

variable [LinearOrder (Fin (n + 2) → Fin 2)]

/-- **The charts of two words cover closed sets of chains related to a chain in the chart of the
word they extend.** -/
theorem isTwoCover_of_capRel (hi : i ≤ n) {Q : Type} [Preorder Q] (Y : GradedRingDiagram Q)
    (J : ∀ U, Ideal (((chartDiagram hN d w).prod Y).ring U)) (V : Q) {u : ℕ → Fin 2}
    {v : Fin 2 → ℕ → Fin 2} (hv : ∀ c, IsPairInsertion i u (v c) ∧ v c i = c)
    {f : Fin 2 → Fin (n + 2) → Fin 2} (hfv : ∀ c, f c = fun k : Fin (n + 2) => v c k)
    (hJ : ∀ (U₀ : ChartSet (n + 2)) (F : Type) [Field F] [Algebra ℂ F]
      (φ : chartOverlap hN U₀ ⊗[ℂ] Y.ring V →ₐ[ℂ] F), (∀ x ∈ J (U₀, V), φ x = 0) →
      ∃ M : Chain F N n, M.IsFramedBy (stackFrame u (Nat.le_of_add_right_le hN)) ∧
        CapRel i M
          ((chartChain hN U₀).map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)) :
    IsTwoCover (X := chartDiagram hN d w) (Y := Y) f V J := by
  intro s hs
  let : DecidableEq (Fin (n + 2) → Fin 2) := LinearOrder.toDecidableEq
  obtain ⟨j, hj⟩ := hs
  let s' := s ∪ (∅ : Finset (Fin 2)).image f
  have hj' : j ∈ s' := Finset.mem_union_left _ hj
  have hU := isOverlapFamily_chartChain (N := N) hN
  refine ⟨fun k => overlapRatio hU s' j (f k), fun t => ?_, ?_⟩
  · exact isLocalizationAway_overlapRatio_image hU hj'
      (Finset.union_subset_union subset_rfl (Finset.image_subset_image t.empty_subset)) t f
      (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
        Finset.subset_union_right)
      Finset.subset_union_right (map_chartRes hN
        (monotone_subfamily (fun hS h => GradedRingDiagram.chartPos_mono hS h) f ⟨j, hj⟩
          t.empty_subset))
  · have hfr (c : Fin 2) : wordFrame hN (f c) = stackFrame (v c) hN := by
      rw [hfv c]
      exact wordFrame_restrict hN (v c)
    have h := span_sup_eq_top_of_capRel (i := i) hi hN (overlapHom hU hj')
      (map_overlapHom hU hj') hv
      (S := chartOverlap hN (GradedRingDiagram.chartPos s') ⊗[ℂ] Y.ring V)
      Algebra.TensorProduct.includeLeft (J := J (GradedRingDiagram.chartPos s', V))
      (hJ (GradedRingDiagram.chartPos s'))
    refine Eq.trans (congrArg (fun r : Fin 2 → _ => Ideal.span (Set.range r) ⊔ _) ?_) h
    funext c
    exact congrArg _ ((overlapRatio_of_mem hU hj' (f c)).trans
      (congrArg (fun t => overlapHom hU hj' (frameMinor (wordFrame hN j) t)) (hfr c)))

/-- **The two charts cover the locus over every intersection of charts.** -/
theorem isTwoCover_bubbleIdeal (hi : i ≤ n) (V : ChartSet n × ChartSet n)
    {f : Fin 2 → Fin (n + 2) → Fin 2} (hf : IsBubbleWords i V f) :
    IsTwoCover (X := chartDiagram hN d w)
      (Y := (chartDiagram hn d w).prod (chartDiagram hn d w)) f V (bubbleIdeal hN hn d w i) := by
  obtain ⟨u, hu, v, hv, hfv⟩ := hf
  refine isTwoCover_of_capRel hN d w hi _ _ V hv hfv fun U₀ F _ _ φ hφ => ?_
  have h₁ := (isUniversalFor_chartChain hn V.1).1 _ (Finset.mem_image_of_mem (wordFrame hn) hu)
  exact ⟨_, h₁.map _, ((forall_mem_capPairIdeal_iff (i := i) hN
    ((isUniversalFor_chartChain hN U₀).1 _ (nonempty_chartFrames hN U₀).choose_spec) h₁
    ((isUniversalFor_chartChain hn V.2).1 _ (nonempty_chartFrames hn V.2).choose_spec) φ).1 hφ).1⟩

omit [LinearOrder (Fin (n + 2) → Fin 2)] in
/-- The chains of the functions on the two shorter factors and of the equal ones. -/
theorem equalPairs_chartChain (V : ChartSet n × ChartSet n) :
    EqualPairs (chartChain hn V.1) (chartChain hn V.2)
      (chartChain hn ⟨V.1.1 ∪ V.2.1, V.1.2.mono Finset.subset_union_left⟩)
      (chartFrames hn V.1) (chartFrames hn V.2)
      (chartRes hn (show V.1 ≤ _ from Finset.subset_union_left (s₂ := V.2.1)))
      (chartRes hn (show V.2 ≤ _ from Finset.subset_union_right (s₁ := V.1.1))) where
  nonempty₁ := nonempty_chartFrames hn V.1
  nonempty₂ := nonempty_chartFrames hn V.2
  universal₁ := isUniversalFor_chartChain hn V.1
  universal₂ := isUniversalFor_chartChain hn V.2
  universal := by
    have h : chartFrames hn V.1 ∪ chartFrames hn V.2 =
        chartFrames hn ⟨V.1.1 ∪ V.2.1, V.1.2.mono Finset.subset_union_left⟩ :=
      (Finset.image_union _ _).symm
    exact h.symm ▸ isUniversalFor_chartChain hn _
  map₁ := map_chartRes hn _
  map₂ := map_chartRes hn _

omit [LinearOrder (Fin (n + 2) → Fin 2)] in
/-- Restriction along the longer factor fixes the functions of the shorter ones. -/
theorem res_bubbleDiagram_fst {U U' : ChartSet (n + 2)} {V : ChartSet n × ChartSet n}
    (h : ((U, V) : ChartSet (n + 2) × (ChartSet n × ChartSet n)) ≤ (U', V))
    (x : (bubbleDiagram hN hn d w).ring (U, V)) :
    (bubbleDiagram hN hn d w).res h x =
      Algebra.TensorProduct.map (chartRes hN h.1)
        (AlgHom.id ℂ (chartOverlap hn V.1 ⊗[ℂ] chartOverlap hn V.2)) x := by
  rw [show AlgHom.id ℂ (chartOverlap hn V.1 ⊗[ℂ] chartOverlap hn V.2) =
      Algebra.TensorProduct.map (chartRes hn (le_refl V.1)) (chartRes hn (le_refl V.2)) from
    (AlgHom.ext fun x => ((chartDiagram hn d w).prod (chartDiagram hn d w)).res_self V x).symm]
  rfl

/-- The universal chains of the two charts and of both are universal for the frames of the words
with a pair of letters inserted. -/
theorem isUniversalFor_twoOpen (V : ChartSet n × ChartSet n) {f : Fin 2 → Fin (n + 2) → Fin 2}
    {v : Fin 2 → ℕ → Fin 2} (hfv : ∀ c, f c = fun k : Fin (n + 2) => v c k) :
    (chartChain hN (twoOpen f V {0}).1).IsUniversalFor {stackFrame (v 0) hN} ∧
      (chartChain hN (twoOpen f V {1}).1).IsUniversalFor {stackFrame (v 1) hN} ∧
      (chartChain hN (twoOpen f V {0, 1}).1).IsUniversalFor
        {stackFrame (v 0) hN, stackFrame (v 1) hN} := by
  let : DecidableEq (Fin (n + 2) → Fin 2) := LinearOrder.toDecidableEq
  have huniv (t : Finset (Fin 2)) (ht : t.Nonempty) :
      (chartChain hN (GradedRingDiagram.chartPos (t.image f))).IsUniversalFor
        (t.image fun c => stackFrame (v c) hN) := by
    have h : chartFrames hN (GradedRingDiagram.chartPos (t.image f)) =
        t.image fun c => stackFrame (v c) hN := by
      rw [GradedRingDiagram.chartPos_of_nonempty (ht.image f), chartFrames, Finset.image_image]
      refine Finset.image_congr fun c _ => ?_
      show wordFrame hN (f c) = _
      rw [hfv c]
      exact wordFrame_restrict hN (v c)
    exact h ▸ isUniversalFor_chartChain hN _
  exact ⟨by simpa using huniv {0} (Finset.singleton_nonempty _),
    by simpa using huniv {1} (Finset.singleton_nonempty _),
    by simpa using huniv {0, 1} (Finset.insert_nonempty _ _)⟩

/-- The universal chains over the two charts make the line over equal pairs. -/
theorem bubble_twoCharts (hi : i ≤ n) (V : ChartSet n × ChartSet n)
    {f : Fin 2 → Fin (n + 2) → Fin 2} (hf : IsBubbleWords i V f) :
    let K (t : Finset (Fin 2)) := chartChain hN (twoOpen f V t).1
    let g₀ := Algebra.TensorProduct.map (chartRes hN (le_twoOpen_left f V).1)
      (AlgHom.id ℂ (chartOverlap hn V.1 ⊗[ℂ] chartOverlap hn V.2))
    let g₁ := Algebra.TensorProduct.map (chartRes hN (le_twoOpen_right f V).1)
      (AlgHom.id ℂ (chartOverlap hn V.1 ⊗[ℂ] chartOverlap hn V.2))
    (∀ y, ∃ p q,
      y - (g₁ q - g₀ p) ∈ capPairIdeal (K {0, 1}) (chartChain hn V.1) (chartChain hn V.2) i) ∧
    (∀ p q, g₀ p - g₁ q ∈ capPairIdeal (K {0, 1}) (chartChain hn V.1) (chartChain hn V.2) i →
      ∃ b, p - Algebra.TensorProduct.includeRight b ∈
          capPairIdeal (K {0}) (chartChain hn V.1) (chartChain hn V.2) i ∧
        q - Algebra.TensorProduct.includeRight b ∈
          capPairIdeal (K {1}) (chartChain hn V.1) (chartChain hn V.2) i) ∧
    ∀ b, Algebra.TensorProduct.includeRight b ∈
        capPairIdeal (K {0}) (chartChain hn V.1) (chartChain hn V.2) i →
      Algebra.TensorProduct.productMap
        (chartRes hn (show V.1 ≤ ⟨V.1.1 ∪ V.2.1, V.1.2.mono Finset.subset_union_left⟩ from
          Finset.subset_union_left (s₂ := V.2.1)))
        (chartRes hn (show V.2 ≤ ⟨V.1.1 ∪ V.2.1, V.1.2.mono Finset.subset_union_left⟩ from
          Finset.subset_union_right (s₁ := V.1.1))) b = 0 := by
  obtain ⟨u, hu, v, hv, hfv⟩ := hf
  have h := isUniversalFor_twoOpen (N := N) hN V hfv
  exact (equalPairs_chartChain hn V).twoCharts (i := i) hN hi
    (u := extendWord u) (Finset.mem_union_left _ (Finset.mem_image_of_mem (wordFrame hn) hu))
    (hv 0).1 (hv 1).1 (by rw [(hv 0).2, (hv 1).2]; decide)
    h.1 h.2.1 h.2.2
    (map_chartRes hN (le_twoOpen_left f V).1) (map_chartRes hN (le_twoOpen_right f V).1)

/-- **The functions on both charts are differences of functions on the charts.** -/
theorem exists_res_sub_res_bubbleIdeal (hi : i ≤ n) (V : ChartSet n × ChartSet n)
    {f : Fin 2 → Fin (n + 2) → Fin 2} (hf : IsBubbleWords i V f) :
    ∀ y, ∃ p q, y -
        ((bubbleDiagram hN hn d w).res (le_twoOpen_right f V) q -
          (bubbleDiagram hN hn d w).res (le_twoOpen_left f V) p) ∈
      bubbleIdeal hN hn d w i (twoOpen f V {0, 1}) := fun y => by
  refine ((bubble_twoCharts hN hn hi V hf).1 y).imp fun p => Exists.imp fun q hq => ?_
  rw [res_bubbleDiagram_fst hN hn d w, res_bubbleDiagram_fst hN hn d w]
  exact hq

/-- **Functions agreeing on both charts come from the shorter factors.** -/
theorem exists_sndRing_sub_mem_bubbleIdeal (hi : i ≤ n) (V : ChartSet n × ChartSet n)
    {f : Fin 2 → Fin (n + 2) → Fin 2} (hf : IsBubbleWords i V f) :
    ∀ p q, (bubbleDiagram hN hn d w).res (le_twoOpen_left f V) p -
        (bubbleDiagram hN hn d w).res (le_twoOpen_right f V) q ∈
          bubbleIdeal hN hn d w i (twoOpen f V {0, 1}) →
      ∃ b,
        p - sndRing (chartDiagram hN d w) ((chartDiagram hn d w).prod (chartDiagram hn d w)) V _ b
          ∈ bubbleIdeal hN hn d w i (twoOpen f V {0}) ∧
        q - sndRing (chartDiagram hN d w) ((chartDiagram hn d w).prod (chartDiagram hn d w)) V _ b
          ∈ bubbleIdeal hN hn d w i (twoOpen f V {1}) := fun p q hpq => by
  rw [res_bubbleDiagram_fst hN hn d w, res_bubbleDiagram_fst hN hn d w] at hpq
  exact (bubble_twoCharts hN hn hi V hf).2.1 p q hpq

/-- **The functions of the shorter factors vanishing on a chart vanish on the diagonal.** -/
theorem mem_locusIdeal_of_sndRing_mem (hi : i ≤ n) (V : ChartSet n × ChartSet n)
    {f : Fin 2 → Fin (n + 2) → Fin 2} (hf : IsBubbleWords i V f) :
    ∀ b, sndRing (chartDiagram hN d w) ((chartDiagram hn d w).prod (chartDiagram hn d w)) V _ b ∈
        bubbleIdeal hN hn d w i (twoOpen f V {0}) →
      b ∈ locusIdeal hn hn (fun _ _ M M' => M = M') V := fun b hb =>
  ((equalPairs_chartChain hn V).diag_eq_zero_iff b).1 ((bubble_twoCharts hN hn hi V hf).2.2 b hb)

omit [LinearOrder (Fin (n + 2) → Fin 2)] in
/-- The functions vanishing on the diagonal vanish on the locus. -/
theorem sndRing_mem_bubbleIdeal (U : ChartSet (n + 2)) (V : ChartSet n × ChartSet n) {b}
    (hb : b ∈ locusIdeal hn hn (fun _ _ M M' => M = M') V) :
    sndRing (chartDiagram hN d w) ((chartDiagram hn d w).prod (chartDiagram hn d w)) V U b ∈
      bubbleIdeal hN hn d w i (U, V) := fun A _ _ φ hφ =>
  hb A (φ.comp Algebra.TensorProduct.includeRight) (hφ.1.left_unique hφ.2 hN)

/-- **The derived pushforward of the structure sheaf of the locus of a cap composed with its cup
is the structure sheaf of the diagonal.** -/
theorem nonempty_pushforwardSnd_bubbleSheaf_iso (hi : i ≤ n) :
    Nonempty ((derivedPushforwardSnd (chartDiagram hN d w)
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (bubbleSheaf hN hn d w i)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn d w)) := by
  refine nonempty_pushforwardSnd_iso_of_eq
    (X := chartDiagram hN d w) (Y := (chartDiagram hn d w).prod (chartDiagram hn d w))
    (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
    (fun U x hx e => coeff_mem_bubbleIdeal hN hn d w x hx e) (M := bubbleSheaf hN hn d w i) rfl
    (fun h x hx => res_mem_locusIdeal hn hn _ h x hx)
    (fun U V b hb => sndRing_mem_bubbleIdeal hN hn d w U V hb) (N := diagonalSheaf hn d w) rfl
    (fun V b hb => ?_) (fun V a ha => ?_) fun V q hq => ?_
  · obtain ⟨f, hf⟩ := exists_isBubbleWords i V
    refine mem_locusIdeal_of_sndRing_mem hN hn d w hi V hf b ?_
    refine mem_of_res_mem (X := bubbleDiagram hN hn d w)
      (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
      (U := twoOpen f V {0}) (V := (GradedRingDiagram.chartPos {f 0}, V))
      ⟨GradedRingDiagram.chartPos_mono ((Finset.singleton_nonempty _).image f) (by simp), le_rfl⟩
      ⟨GradedRingDiagram.chartPos_mono (Finset.singleton_nonempty _) (by simp), le_rfl⟩ ?_
    rw [res_sndRing_fst]
    exact hb (f 0)
  · obtain ⟨f, hf⟩ := exists_isBubbleWords i V
    exact exists_sndRing_of_two (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
      (fun U x hx e => coeff_mem_bubbleIdeal hN hn d w x hx e) (isCoherent_bubbleSheaf hN hn d w)
      f V (isTwoCover_bubbleIdeal hN hn d w hi V hf)
      (exists_sndRing_sub_mem_bubbleIdeal hN hn d w hi V hf) a ha
  · have hf := (exists_isBubbleWords i V).choose_spec
    exact isZero_homology_cech_of_eq (X := chartDiagram hN d w)
      (Y := (chartDiagram hn d w).prod (chartDiagram hn d w))
      (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
      (fun U x hx e => coeff_mem_bubbleIdeal hN hn d w x hx e) (M := bubbleSheaf hN hn d w i) rfl
      (isCoherent_bubbleSheaf hN hn d w) _ V (isTwoCover_bubbleIdeal hN hn d w hi V hf)
      (exists_res_sub_res_bubbleIdeal hN hn d w hi V hf) hq

end KernelCalculus.CautisKamnitzer

end
