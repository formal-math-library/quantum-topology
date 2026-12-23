/-
Linear maps between the skein modules for different directions of the framed points.
-/
import Canon.Lemmas.Supplements.TurnedArcs.EndTurn
import Canon.Lemmas.Supplements.TurnedArcs.Unique
import Canon.Lemmas.FurtherNotions.TransverseEnds.Class
import Canon.Lemmas.Skein.Relative.Classes

/-!
# The skein modules for different directions of the framed points

A half turn near each of the framed points whose direction has changed carries the bands which
respect one choice of directions to bands which respect another.  This gives a linear map of the
skein modules.

## Main results

* `Supplements.TurnedArcs.IsTurned.eq`: the class of the rectangles turned by a given number of
  half turns is determined.
* `Supplements.TurnedArcs.exists_linearMap_of_reverse`: the linear map of one half turn more.
* `Supplements.TurnedArcs.exists_linearMap_isTurned`: the linear map of the half turns.
-/

open scoped Manifold ContDiff Topology
open Set Skein KRel

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- A strip of a standard picture in the ball `φ` which is cut across one of the rectangles `a` is
cut across all rectangles which agree with them at the points of the ball. -/
theorem isArcCrossStrip_congr {m : ℕ} {a a' : Fin m → ℝ × ℝ → W}
    {φ : EuclideanSpace ℝ (Fin 3) → W} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsArcCrossStrip a φ σ)
    (ha : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∈ φ '' standardBall → a' j q = a j q)
    (hσ : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ p ∈ standardBall) :
    IsArcCrossStrip a' φ σ := by
  obtain ⟨j, t₀, c, e, hc, he, hst⟩ := h
  refine ⟨j, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hst t ht s hs
  have hes : e * s ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs)
  refine ⟨h0, h1, ?_⟩
  rw [ha j _ ⟨⟨h0, h1⟩, hes⟩ (h2 ▸ mem_image_of_mem φ (hσ (t, s) ⟨ht, hs⟩)), h2]

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ ζ : Fin k → ℝ → W}

/-- **A skein triple changed off the ball.**  The three links of a skein triple stay a skein triple
when the same set is taken out of each and the same set is put in, both off the ball, provided that
the new sets are relative framed links and that the rectangles of the first do not change in the
ball. -/
theorem isRelSkeinTriple_of_surgery {ζ' : Fin k → ℝ → W} {o : Manifold.Orientation I W} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a a' : Fin m → ℝ × ℝ → W} {φ : EuclideanSpace ℝ (Fin 3) → W}
    {L0 Li C T : Set W} (hφ : IsOrientedBall o φ) (hφN : φ '' standardBall ⊆ interior N)
    (hover : IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip)
    (hunder : IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)
    (h1 : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (h2 : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (h3 : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (h4 : (bandSet b ∪ arcSet a) \ φ '' standardBall = L0 \ φ '' standardBall)
    (h5 : (bandSet b ∪ arcSet a) \ φ '' standardBall = Li \ φ '' standardBall)
    (hC : C ⊆ (φ '' standardBall)ᶜ) (hT : T ⊆ (φ '' standardBall)ᶜ)
    (hp : IsRelLinkParam I N ζ' b a')
    (ha : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∈ φ '' standardBall → a' j q = a j q)
    (hs : bandSet b ∪ arcSet a' = ((bandSet b ∪ arcSet a) \ C) ∪ T)
    (h0' : Directed.IsRelLink I N ζ' ((L0 \ C) ∪ T))
    (hi' : Directed.IsRelLink I N ζ' ((Li \ C) ∪ T)) :
    Directed.IsRelSkeinTriple o N ζ' (((bandSet b ∪ arcSet a) \ C) ∪ T) ((L0 \ C) ∪ T)
      ((Li \ C) ∪ T) := by
  have hinter : ∀ L : Set W, ((L \ C) ∪ T) ∩ φ '' standardBall = L ∩ φ '' standardBall := by
    intro L
    ext x
    constructor
    · rintro ⟨⟨hx, -⟩ | hx, hxB⟩
      · exact ⟨hx, hxB⟩
      · exact absurd hxB (hT hx)
    · rintro ⟨hx, hxB⟩
      exact ⟨Or.inl ⟨hx, fun hxC => hC hxC hxB⟩, hxB⟩
  have hdiff : ∀ L : Set W, ((L \ C) ∪ T) \ φ '' standardBall =
      ((L \ φ '' standardBall) \ C) ∪ T := by
    intro L
    ext x
    constructor
    · rintro ⟨⟨hx, hxC⟩ | hx, hxB⟩
      · exact Or.inl ⟨⟨hx, hxB⟩, hxC⟩
      · exact Or.inr hx
    · rintro (⟨⟨hx, hxB⟩, hxC⟩ | hx)
      · exact ⟨Or.inl ⟨hx, hxC⟩, hxB⟩
      · exact ⟨Or.inr hx, hT hx⟩
  refine ⟨h0', hi', φ, hφ, hφN, ⟨n, m, b, a', hp, hs.symm,
    hover.imp_right fun h => isArcCrossStrip_congr h ha fun p hp => overStrip_mem_standardBall hp,
    hunder.imp_right fun h =>
      isArcCrossStrip_congr h ha fun p hp => underStrip_mem_standardBall hp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinter, h1]
  · rw [hinter, h2]
  · rw [hinter, h3]
  · rw [hdiff, hdiff, h4]
  · rw [hdiff, hdiff, h5]

/-- **A trivial component after a change off the ball.**  The union of a relative framed link with a
trivial framed knot stays such a union when the same set is taken out of both links and the same set
is put in, both off the ball of the knot. -/
theorem isRelTrivialUnion_of_surgery {ζ' : Fin k → ℝ → W} {o : Manifold.Orientation I W}
    {φ : EuclideanSpace ℝ (Fin 3) → W} {L C T : Set W} (hφ : IsOrientedBall o φ)
    (hφN : φ '' standardBall ⊆ interior N) (hd : Disjoint (φ '' standardBall) L)
    (hC : C ⊆ (φ '' standardBall)ᶜ) (hT : T ⊆ (φ '' standardBall)ᶜ)
    (h : Directed.IsRelLink I N ζ' ((L \ C) ∪ T))
    (h' : Directed.IsRelLink I N ζ' (((L ∪ φ '' standardAnnulus) \ C) ∪ T)) :
    Directed.IsRelTrivialUnion o N ζ' ((L \ C) ∪ T) (((L ∪ φ '' standardAnnulus) \ C) ∪ T) := by
  refine ⟨h, h', φ, hφ, hφN, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x hx (⟨hxL, -⟩ | hxT)
    · exact Set.disjoint_left.1 hd hx hxL
    · exact hT hxT hx
  · have hA : φ '' standardAnnulus \ C = φ '' standardAnnulus :=
      sdiff_eq_left.2 <| Set.disjoint_left.2 fun x hx hxC =>
        hC hxC (image_mono standardAnnulus_subset_standardBall hx)
    rw [union_sdiff_distrib, hA, union_right_comm]

variable {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {o : Manifold.Orientation I W}
  {R : Type*} [CommRing R] {A : Rˣ} {x x' : Directed.RelSkeinModule o N ξ R A}

/-- The class of the rectangles of a relative framed link turned by `z` half turns is determined. -/
theorem IsTurned.eq (hE : Module.finrank ℝ E = 3) (hξ : IsFramedPoints I N ξ)
    (h : IsRelLinkParam I N ζ b a) {z : ℤ} (hx : IsTurned o N ξ R A b a z x)
    (hx' : IsTurned o N ξ R A b a z x') : x' = x := by
  obtain ⟨r, hr, hx⟩ := hx.unique hE hξ h hx'
  obtain rfl : r = 0 := by omega
  simpa using hx

/-- **The class of a link with a half turn more.**  Let there be a linear map on the skein module
for the framed points `ζ`, with `ζ i` run through backwards, which has on each relative framed link
the class of its rectangles turned by `z` half turns.  Then the rectangles of a relative framed link
for the framed points `ζ` can be turned by a half turn more, and the class is the same for all
parametrisations of the link. -/
theorem exists_isTurned_of_reverse (hE : Module.finrank ℝ E = 3)
    (hξ : IsFramedPoints I N ξ) (hζ : IsFramedPoints I N ζ) (i : Fin k) {z : ℤ}
    (f : Directed.RelSkeinModule o N (Function.update ζ i fun t => ζ i (-t)) R A →ₗ[R]
      Directed.RelSkeinModule o N ξ R A)
    (hf : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W},
      IsRelLinkParam I N (Function.update ζ i fun t => ζ i (-t)) b a →
      IsTurned o N ξ R A b a z (f (Directed.RelSkeinModule.mk o N _ R A (bandSet b ∪ arcSet a))))
    {L : Set W} (hL : Directed.IsRelLink I N ζ L) :
    ∃ x : Directed.RelSkeinModule o N ξ R A,
      ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}, IsRelLinkParam I N ζ b a →
        L = bandSet b ∪ arcSet a → IsTurned o N ξ R A b a (z + 1) x := by
  obtain ⟨n₀, m₀, b₀, a₀, h₀, hL₀⟩ := hL
  obtain ⟨C, T, -, hCT⟩ := exists_endTurn o hE hζ h₀ i isOpen_univ (fun _ _ => mem_univ _) ξ R A
  obtain ⟨r₀, a₁, h₁, -, -, hz⟩ := (hCT h₀ rfl).exists
  refine ⟨f (Directed.RelSkeinModule.mk o N _ R A (bandSet b₀ ∪ arcSet a₁)),
    fun {n m b a} h hL => ?_⟩
  have hLL : bandSet b ∪ arcSet a = bandSet b₀ ∪ arcSet a₀ := hL.symm.trans hL₀
  obtain ⟨r, ⟨a₂, h₂, hs₂, -, hz₂⟩, a₃, h₃, hs₃, -, hz₃⟩ :=
    ((hCT h₀ rfl).and (hCT h (by rw [hLL]))).exists
  have e := (hz _ _ (hf h₁)).eq hE hξ h₀ (hz₂ _ _ (hf h₂))
  have e' := hz₃ _ _ (hf h₃)
  rwa [hs₃, hLL, ← hs₂, e] at e'

/-- **A half turn near one framed point.**  Let there be a linear map on the skein module for the
framed points `ζ`, with `ζ i` run through backwards, which has on each relative framed link the
class of its rectangles turned by `z` half turns.  Then there is such a map for the framed points
`ζ`, with a half turn more. -/
theorem exists_linearMap_of_reverse (o : Manifold.Orientation I W) (hE : Module.finrank ℝ E = 3)
    (hξ : IsFramedPoints I N ξ) (hζ : IsFramedPoints I N ζ) (R : Type*) [CommRing R] (A : Rˣ)
    (i : Fin k) {z : ℤ}
    (f : Directed.RelSkeinModule o N (Function.update ζ i fun t => ζ i (-t)) R A →ₗ[R]
      Directed.RelSkeinModule o N ξ R A)
    (hf : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W},
      IsRelLinkParam I N (Function.update ζ i fun t => ζ i (-t)) b a →
      IsTurned o N ξ R A b a z (f (Directed.RelSkeinModule.mk o N _ R A (bandSet b ∪ arcSet a)))) :
    ∃ g : Directed.RelSkeinModule o N ζ R A →ₗ[R] Directed.RelSkeinModule o N ξ R A,
      ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}, IsRelLinkParam I N ζ b a →
        IsTurned o N ξ R A b a (z + 1)
          (g (Directed.RelSkeinModule.mk o N ζ R A (bandSet b ∪ arcSet a))) := by
  classical
  choose! F hF using fun L (hL : Directed.IsRelLink I N ζ L) =>
    exists_isTurned_of_reverse (R := R) (A := A) hE hξ hζ i f hf hL
  -- the value of a link is the class of the link with a half turn put in
  have key : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a a' : Fin m → ℝ × ℝ → W} {L' : Set W},
      IsRelLinkParam I N ζ b a →
      IsRelLinkParam I N (Function.update ζ i fun t => ζ i (-t)) b a' →
      bandSet b ∪ arcSet a' = L' →
      (∀ (z : ℤ) (x : Directed.RelSkeinModule o N ξ R A), IsTurned o N ξ R A b a' z x →
        IsTurned o N ξ R A b a (z + 1) x) →
      F (bandSet b ∪ arcSet a) = f (Directed.RelSkeinModule.mk o N _ R A L') := by
    rintro n m b a a' L' h h' rfl hz
    exact (hz _ _ (hf h')).eq hE hξ h (hF _ ⟨n, m, b, a, h, rfl⟩ h rfl)
  refine ⟨Directed.RelSkeinModule.lift F ?_ ?_ ?_, fun {n m b a} h => ?_⟩
  · rintro L L' ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩
    have h0 := hp 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hp 1 ⟨zero_le_one, le_rfl⟩
    exact (hF _ ⟨n, m, b 1, a 1, h1, rfl⟩ h1 rfl).eq hE hξ h1
      (IsTurned.of_family hE hζ ⟨hb, ha, hp⟩ (hF _ ⟨n, m, b 0, a 0, h0, rfl⟩ h0 rfl))
  · rintro Lp L0 Li ⟨⟨n₀, m₀, b₀, a₀, hp₀, rfl⟩, ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩, φ, hφ, hφN,
      ⟨n, m, b, a, hp, rfl, hover, hunder⟩, h1, h2, h3, h4, h5⟩
    obtain ⟨C, T, hCT, h⟩ := exists_endTurn o hE hζ hp i hφ.isOpen_compl_image
      (fun t ht => hζ.notMem_image_standardBall hφ hφN i ht) ξ R A
    obtain ⟨r, ⟨hC, hT⟩, ⟨a', hp', hs', ha', hz'⟩, ⟨a₀', hp₀', hs₀', -, hz₀'⟩,
      a₁', hp₁', hs₁', -, hz₁'⟩ := (hCT.and ((h hp rfl).and ((h hp₀
        (by rw [← sdiff_eq, ← sdiff_eq, h4])).and (h hp₁
        (by rw [← sdiff_eq, ← sdiff_eq, h5]))))).exists
    rw [key hp hp' hs' hz', key hp₀ hp₀' hs₀' hz₀', key hp₁ hp₁' hs₁' hz₁',
      Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple _ _ _ _ _
        (isRelSkeinTriple_of_surgery hφ hφN hover hunder h1 h2 h3 h4 h5 hC hT hp'
          (fun j q hq hqB => ha' j q hq fun hqU => hqU hqB) hs' ⟨_, _, _, _, hp₀', hs₀'.symm⟩
          ⟨_, _, _, _, hp₁', hs₁'.symm⟩), map_add, map_smul, map_smul]
  · rintro L L' ⟨⟨n₀, m₀, b₀, a₀, hp₀, rfl⟩, ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩, φ, hφ, hφN, hd, hL'⟩
    obtain ⟨C, T, hCT, h⟩ := exists_endTurn o hE hζ hp₀ i hφ.isOpen_compl_image
      (fun t ht => hζ.notMem_image_standardBall hφ hφN i ht) ξ R A
    have hLU : (bandSet b₁ ∪ arcSet a₁) ∩ (φ '' standardBall)ᶜ =
        (bandSet b₀ ∪ arcSet a₀) ∩ (φ '' standardBall)ᶜ := by
      rw [hL', union_inter_distrib_right]
      exact union_eq_left.2 fun x hx =>
        absurd (image_mono standardAnnulus_subset_standardBall hx.1) hx.2
    obtain ⟨r, ⟨hC, hT⟩, ⟨a₀', hp₀', hs₀', -, hz₀'⟩, a₁', hp₁', hs₁', -, hz₁'⟩ :=
      (hCT.and ((h hp₀ rfl).and (h hp₁ hLU))).exists
    rw [key hp₀ hp₀' hs₀' hz₀', key hp₁ hp₁' hs₁' hz₁', hL',
      Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion _ _ _ _ _
        (isRelTrivialUnion_of_surgery hφ hφN hd hC hT ⟨_, _, _, _, hp₀', hs₀'.symm⟩
          ⟨_, _, _, _, hp₁', by rw [hs₁', hL']⟩), map_neg, map_smul]
  · rw [Directed.RelSkeinModule.lift_mk _ _ _ _ ⟨n, m, b, a, h, rfl⟩]
    exact hF _ ⟨n, m, b, a, h, rfl⟩ h rfl

/-- **The linear map of the half turns.**  For every choice `δ` of directions of the framed points
there is a linear map from the skein module of the bands which respect `δ` to the skein module for
the given directions, which has on each relative framed link the class of its rectangles, turned by
as many half turns as there are framed points whose direction has changed. -/
theorem exists_linearMap_isTurned (o : Manifold.Orientation I W) (hE : Module.finrank ℝ E = 3)
    (hξ : IsFramedPoints I N ξ) (R : Type*) [CommRing R] (A : Rˣ) {δ : Fin k → ℝ}
    (hδ : ∀ i, |δ i| = 1) :
    ∃ g : Directed.RelSkeinModule o N (fun i t => ξ i (δ i * t)) R A →ₗ[R]
        Directed.RelSkeinModule o N ξ R A,
      ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W},
        IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a →
        IsTurned o N ξ R A b a (Finset.univ.filter fun i => δ i = -1).card
          (g (Directed.RelSkeinModule.mk o N _ R A (bandSet b ∪ arcSet a))) := by
  induction hc : (Finset.univ.filter fun i => δ i = -1).card generalizing δ with
  | zero =>
    have h1 : (fun i t => ξ i (δ i * t)) = ξ := by
      funext i t
      have h : δ i ≠ -1 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
        exact hc (Finset.mem_univ i)
      rw [(eq_or_eq_neg_of_abs_eq (hδ i)).resolve_right h, one_mul]
    rw [h1]
    exact ⟨LinearMap.id, fun h => isTurned_mk h⟩
  | succ c ih =>
    obtain ⟨i, hi⟩ : ∃ i, δ i = -1 := by
      obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 (hc.trans_ne c.succ_ne_zero)
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    have hδ' : ∀ l, |Function.update δ i 1 l| = 1 := fun l => by
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self, abs_one]
      · rw [Function.update_of_ne hl, hδ]
    have hc' : (Finset.univ.filter fun l => Function.update δ i 1 l = -1).card = c := by
      have h1 : (Finset.univ.filter fun l => Function.update δ i 1 l = -1) =
          (Finset.univ.filter fun l => δ l = -1).erase i := by
        ext l
        by_cases hl : l = i
        · subst hl
          norm_num
        · simp [hl]
      rw [h1, Finset.card_erase_of_mem (by simp [hi]), hc, Nat.add_sub_cancel]
    have hih := ih hδ' hc'
    have hrev : (fun l t => ξ l (Function.update δ i 1 l * t)) =
        Function.update (fun l t => ξ l (δ l * t)) i fun t => ξ i (δ i * -t) := by
      funext l
      by_cases hl : l = i
      · subst hl
        simp [hi]
      · simp [Function.update_of_ne hl]
    rw [hrev] at hih
    obtain ⟨f, hf⟩ := hih
    obtain ⟨g, hg⟩ := exists_linearMap_of_reverse o hE hξ
      (FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hδ) R A i f hf
    exact ⟨g, fun h => by exact_mod_cast hg h⟩

end Supplements.TurnedArcs
