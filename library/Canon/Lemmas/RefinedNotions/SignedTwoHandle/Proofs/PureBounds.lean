/-
Triangles of low index between the circles of null-homologous and of free exchanges.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.SurfaceTheory
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureExchange
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatBends
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.PairLabels

/-!
# Triangles of low index of simple exchanges

Short necks need bounds for the domains of the triangles and discs of low index.  For the circles of
a null-homologous exchange the classes of triangles with the same corners differ by discs at the
corner of the first pair, and for an exchange of linearly independent circles by discs at the corner
of the second pair.  So guards for the generators of this pair bound the triangles.

## Main definitions

* `RefinedNotions.IsSimpleExchange`: the exchanges.

## Main results

* `RefinedNotions.inf_sup_windingSpan_le`: windings along the third circles that come from the others.
* `RefinedNotions.exists_lowBounds_of_first`: bounds from guards for the first pair.
* `RefinedNotions.exists_isHatFamily_hasDomainGuard`: guarded circles of the three handlebodies.
* `RefinedNotions.IsSimpleExchange.exists_lowBounds`: circles with the bounds.
-/

open Set FloerAnalysis Bruschlinsky FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open BasedSurface FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open FloerTheory.AbsoluteGrading FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- *Simple* exchanges of circles of the second handlebody: the exchanged circles are
null-homologous, or they are linearly independent. -/
def IsSimpleExchange {F : BasedSurface} (P Q : BodyPair F) : Prop :=
  IsNullExchange P Q ∨ IsFreeExchange P Q

namespace IsSimpleExchange

variable {F F' : BasedSurface}

/-- Simple exchanges are pure. -/
theorem isPureExchange {P Q : BodyPair F} (h : IsSimpleExchange P Q) : IsPureExchange P Q :=
  h.elim (·.isPureExchange) (·.isPureExchange)

/-- Diffeomorphisms carry simple exchanges along. -/
theorem move (g : Diffeo F F') {P Q : BodyPair F} (h : IsSimpleExchange P Q) :
    IsSimpleExchange (BodyPair.move g P) (BodyPair.move g Q) :=
  h.imp (·.move g) (·.move g)

/-- Simple exchanges of the second handlebody with one more handle. -/
theorem bend (K : Cut F) (e : K.Dual) {P Q : BodyPair K.base} (h : IsSimpleExchange P Q) :
    IsSimpleExchange (BodyPair.bend K e P) (BodyPair.bend K e Q) :=
  h.imp (·.bend K e) (·.bend K e)

end IsSimpleExchange

section Spans

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {n : ℕ} {z : S} {a b b' : Fin n → Circle → S}

/-- When the windings along `b` come from those along `a` and those common to `b` and `b'`, the
windings along `b'` that come from `a` and `b` are windings along `b`. -/
theorem inf_sup_windingSpan_le (hS : _root_.Surface.IsOfType S n 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hb' : IsAttachingFamily b' z)
    (h : windingSpan (range (range ∘ b)) ≤ windingSpan (range (range ∘ a)) ⊔
      (windingSpan (range (range ∘ b)) ⊓ windingSpan (range (range ∘ b')))) :
    windingSpan (range (range ∘ b')) ⊓
      (windingSpan (range (range ∘ a)) ⊔ windingSpan (range (range ∘ b))) ≤
        windingSpan (range (range ∘ b)) := by
  rintro L ⟨hL', hL⟩
  obtain ⟨Q, hQ, -, hn, hfin, hdim⟩ := exists_intersectionForm_of_system ℚ hS hb
  refine (rationalClass_mem_systemSpan_iff hb hS).1 ?_
  rw [← hQ.orthogonal_systemSpan hn hdim hb]
  refine fun x hx => systemSpan_le hb (W := LinearMap.ker (Q.flip (rationalClass L)))
    (fun B hB => ?_) hx
  have mem {c : Fin n → Circle → S} (hc : IsAttachingFamily c z) {L₁ L₂ : H1 S →ₗ[ℤ] ℤ}
      (h₁ : L₁ ∈ windingSpan (range (range ∘ c))) (h₂ : L₂ ∈ windingSpan (range (range ∘ c))) :
      Q (rationalClass L₁) (rationalClass L₂) = 0 :=
    hQ.systemSpan_isotropic hc _ (rationalClass_mem_systemSpan hc h₁) _
      (rationalClass_mem_systemSpan hc h₂)
  obtain ⟨A, hA, U, hU, rfl⟩ := Submodule.mem_sup.1 (h hB)
  obtain ⟨A', hA', B', hB', rfl⟩ := Submodule.mem_sup.1 hL
  have hAb : A ∈ windingSpan (range (range ∘ b)) := (add_sub_cancel_right A U) ▸ sub_mem hB hU.1
  show Q (rationalClass (A + U)) (rationalClass (A' + B')) = 0
  rw [map_add, map_add, LinearMap.add_apply, mem hb' hU.2 hL', map_add, map_add, mem ha hA hA',
    mem hb hAb hB', add_zero, add_zero]

end Spans

/-- **The bounds of low triangles and discs** when second corners are torsion generators, and
windings along the third circles that come from the others are windings along the second ones. -/
theorem exists_lowBounds_of_first {D : MultiDiagram 3} {m : Fin D.k}
    {V : ∀ i j, Set (D.Generator i j)} (hk : D.k = 1) {B B₁ B₂ : AddSubgroup (D.Surface → ℤ)}
    (hV : V 1 2 = torsionGenerators D m 1 2)
    (h : familySpan D 2 ⊓ (familySpan D 0 ⊔ familySpan D 1) ≤ familySpan D 1)
    (hB : blockDomains D {1, 2} ≤ B) (h₀₁ : HasDomainGuard D B ∅ (V 0 1))
    (h₀₂ : HasDomainGuard D B₁ ∅ (V 0 2)) (h₁₂ : HasDomainGuard D B₂ ∅ (V 1 2)) :
    ∃ n, HasLowTriangleBound D V n ∧
      ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n := by
  have : Finite (D.Generator 0 1) := (D.pair 0 1 (by decide)).finite_generator
  have : Finite (D.Generator 1 2) := (D.pair 1 2 (by decide)).finite_generator
  have : Finite (D.Generator 0 2) := (D.pair 0 2 (by decide)).finite_generator
  have hc := D.isCurveFamily_curve
  have ht := fun {i j} => D.transverse i j
  choose! N hN using fun (x : D.Generator 0 1) (hx : x ∈ V 0 1) (y : D.Generator 1 2)
    (hy : y ∈ V 1 2) (v : D.Generator 0 2) =>
    (hasCornerLoops_first (x := y) (y := swapGenerator v) (v := swapGenerator x) hk m (by decide)
      (by decide) (by decide) hB (hV.subset hy) (sup_comm (familySpan D 0) _ ▸ h)).exists_bound
        (by decide) (by decide) (by decide) (hasDomainGuard_swap (by decide) h₀₁) hx
  obtain ⟨L, hL⟩ := Finite.exists_le fun q : D.Generator 0 1 × D.Generator 1 2 × D.Generator 0 2 =>
    N q.1 q.2.1 q.2.2
  refine exists_lowBounds_of_guards (B := ⊥) hk ⟨L, fun x hx y hy v hv ψ f μ m hf hμ hm hnn p hp =>
    (hN x hx y hy v (rotateClass (rotateClass ψ)) f μ m (fun w h₁ h₂ h₃ =>
      isTriangleMultiplicity_rotateClass_iff.2 (isTriangleMultiplicity_rotateClass_iff.2
        (hf w h₃ h₁ h₂))) ?_ (by rwa [hk, Nat.cast_one, mul_one] at hm) hnn p hp).trans
          (Nat.cast_le.2 (hL (x, y, v)))⟩ fun i j hij => ?_
  · exact (isTriangleIndex_rotateClass_iff (hc 2) (hc 0) (hc 1) (ht (by decide)) (ht (by decide))
      (ht (by decide))).2 ((isTriangleIndex_rotateClass_iff (hc 0) (hc 1) (hc 2) (ht (by decide))
        (ht (by decide)) (ht (by decide))).2 hμ)
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    exacts [h₀₁.mono bot_le le_rfl le_rfl, h₀₂.mono bot_le le_rfl le_rfl,
      h₁₂.mono bot_le le_rfl le_rfl]

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {P Q : BodyPair F} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
include hk hd

/-- **There are circles of the three handlebodies** off a disc whose periodic domains are guarded
all together for the generators of one of the pairs. -/
theorem exists_isHatFamily_hasDomainGuard (h : IsUpperExchange P Q) (L : NeckPlace E) {b : Fin 3}
    (hb : 0 ≠ b) : ∃ (a : Fin 3 → CircleFamily E) (H : AreFamilies E a),
      IsHatFamily d m P Q a ![0, 1, 2] ∧ (∀ i j t, a i j t ∉ L.closedDisc) ∧
        HasDomainGuard H.multi (blockDomains H.multi {1, 2}) ∅
          (H.turnGens m (pairTuples d m P) (pairTuples d m Q) 0 b) := by
  obtain ⟨R, hS, h₀, h₁⟩ : ∃ R : BodyPair F,
      ![pairTuples d m P, pairTuples d m P, pairTuples d m Q] b = pairTuples d m R ∧
      exchangeSides d m P Q 0 = bodyCircles d m R.lower ∧
      exchangeSides d m P Q (![0, 1, 2] b) = bodyCircles d m R.upper := by
    fin_cases b
    exacts [absurd rfl hb, ⟨P, rfl, rfl, rfl⟩,
      ⟨Q, rfl, congrArg (bodyCircles d m) h.lower_eq.symm, rfl⟩]
  obtain ⟨χ, hχ⟩ := nonempty_pairPairings (d := d) R hk
  have hs := isSystem_exchangeSides P Q hk hd
  obtain ⟨c, hc⟩ := exists_isAdmissibleFamily hk hs
  obtain ⟨F₀, hF₀⟩ := exists_cutFamily_of_circles (hs 0).isSmoothEmbedding (hs 0).disjoint
  have := neBot_woundFamilies (hs 0) hF₀
  -- the upper circles alone are guarded for every pairing
  have hu : IsGuardedFamily χ m (exchangeSides d m P Q) 0 (c ∘ ![1, 2])
      (![0, 1, 2] ∘ ![1, 2]) := by
    obtain ⟨hf, hA, hj⟩ := hc.comp hk (e := ![1, 2]) (by decide) le_rfl
    have e : (![0, 1, 2] ∘ ![1, 2] : Fin 2 → Fin 3) ⁻¹' {0} = ∅ := by
      ext i
      fin_cases i <;> simp
    exact ⟨hf, hj, by rw [preimage_compl, e]; exact hf.areGuarded hk hA _⟩
  obtain ⟨a, ha, hg⟩ := ((eventually_isHatFamily hk hd h hc F₀).and
    (hu.eventually_snoc hk hχ.choose_spec.2.apply_realClass (hs 0) F₀)).exists
  replace hg : IsGuardedFamily χ m (exchangeSides d m P Q) 0 ![a, c 1, c 2] ![0, 1, 2] := by
    convert hg.comp (e := ![2, 0, 1]) (by decide) (by norm_num) using 1 <;>
      exact funext fun i => by fin_cases i <;> rfl
  -- they are pushed off the disc
  obtain ⟨X, hX, ha, hoff, -⟩ := ha.exists_motion hk hd L
  obtain ⟨g, hg₀, hgX⟩ := hX.exists_diffeo hd
  replace hg := hg.map X fun i => hX.areEquivalentFamilies m
    ((isDiagramFamily_iff_isSystem hk).2 (range_w_eq_singleton hk E.w m ▸ hs i))
  obtain ⟨κ, hκ, hχκ⟩ := push_mem_pairPairings hgX (bodyPairs.move_of_isTrivial _ hg₀ R) hχ
  have H := hg.areFamilies
  refine ⟨_, H, ha, hoff, ?_⟩
  have e : H.turnGens m (pairTuples d m P) (pairTuples d m Q) 0 b = H.gens (chernTuples m _) 0 b :=
    congrArg (preimage Subtype.val) ((congrFun₂ hS _ _).trans (pairTuples_eq hk hd hκ
      (H.isDiagramFamily 0) (H.isDiagramFamily b) (H.crosses 0 b hb) (h₀ ▸ hg.joined 0)
      (h₁ ▸ hg.joined b)))
  rw [e]
  refine (hg.isGuarded.hasDomainGuard hk hχκ.apply_realClass H IsGuardedFamily.disjoint
    (a := 0) (b := b) rfl ?_ ((hχκ.isPairedSystem hk m _ _).pairing H hb (hg.joined 0)
      (hg.joined b)) (.inl (mem_Iio.2 neg_one_lt_zero))).mono
        ((blockDomains_mono ?_).trans le_sup_right) subset_rfl subset_rfl
  · fin_cases b <;> simp at hb ⊢
  · intro i hi
    fin_cases i <;> simp at hi ⊢

/-- **The windings along the circles** of a null-homologous exchange. -/
theorem IsNullExchange.inf_sup_circleSpan_le (h : IsNullExchange P Q) {c : Fin 3 → CircleFamily E}
    (hc : IsAdmissibleFamily m (exchangeSides d m P Q) c ![0, 1, 2]) :
    circleSpan (c 2) ⊓ (circleSpan (c 0) ⊔ circleSpan (c 1)) ≤ circleSpan (c 1) := by
  have e i : circleSpan (exchangeSides d m P Q (![0, 1, 2] i)) = circleSpan (c i) :=
    FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies (hc.choose_spec.2 i)
  have ha i := isAttachingFamily_of_isDiagramFamily hk (hc.choose.isDiagramFamily i) m
  have := E.isOfType.compactSpace
  refine inf_sup_windingSpan_le ((by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType)
    (ha 0) (ha 1) (ha 2) ?_
  have hw := h.windings_le
  rw [windings_eq_map (bodyCircles_spec hk hd P.exists_lower).2,
    windings_eq_map (bodyCircles_spec hk hd P.exists_upper).2,
    windings_eq_map (bodyCircles_spec hk hd Q.exists_upper).2,
    ← Submodule.map_inf _ (LinearEquiv.injective _), ← Submodule.map_sup,
    Submodule.map_le_map_iff_of_injective (LinearEquiv.injective _)] at hw
  change circleSpan (c 1) ≤ circleSpan (c 0) ⊔ (circleSpan (c 1) ⊓ circleSpan (c 2))
  rw [← e, ← e, ← e]
  exact hw

/-- **The windings along the circles** of a free exchange. -/
theorem IsFreeExchange.inf_sup_circleSpan_le (h : IsFreeExchange P Q)
    {c : Fin 3 → CircleFamily E} (hc : IsAdmissibleFamily m (exchangeSides d m P Q) c ![0, 1, 2]) :
    circleSpan (c 1) ⊓ (circleSpan (c 0) ⊔ circleSpan (c 2)) ≤ circleSpan (c 2) := by
  have e i : circleSpan (exchangeSides d m P Q (![0, 1, 2] i)) = circleSpan (c i) :=
    FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies (hc.choose_spec.2 i)
  have hw := h.inf_windings_le
  rw [windings_eq_map (bodyCircles_spec hk hd P.exists_lower).2,
    windings_eq_map (bodyCircles_spec hk hd P.exists_upper).2,
    windings_eq_map (bodyCircles_spec hk hd Q.exists_upper).2, ← Submodule.map_sup,
    ← Submodule.map_inf _ (LinearEquiv.injective _), Submodule.map_le_map_iff_of_injective
      (LinearEquiv.injective _)] at hw
  rw [← e, ← e, ← e]
  exact hw

/-- **Circles of the three handlebodies off a disc**, with bounds of low triangles and discs. -/
theorem IsSimpleExchange.exists_lowBounds (h : IsSimpleExchange P Q) (L : NeckPlace E) :
    ∃ (a : Fin 3 → CircleFamily E) (H : AreFamilies E a) (n : ℕ),
      IsHatFamily d m P Q a ![0, 1, 2] ∧ (∀ i j t, a i j t ∉ L.closedDisc) ∧
        HasLowTriangleBound H.multi (H.turnGens m (pairTuples d m P) (pairTuples d m Q)) n ∧
          ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
            (H.turnGens m (pairTuples d m P) (pairTuples d m Q) i j) n := by
  have strong {R : BodyPair F} {f : Fin 3 → CircleFamily E} {T T' : Set (Fin 3)}
      (hf : IsPairSetting d m R .minus f T T') :=
    ((isSidedClass_isPairSetting hk hd).isSided hf).choose_spec.strong (mem_Iio.2 neg_one_lt_zero)
  obtain h | h := h
  · obtain ⟨a, H, ha, hoff, hg⟩ := exists_isHatFamily_hasDomainGuard hk hd h.toIsUpperExchange L
      (b := 1) (by decide)
    obtain ⟨n, hn⟩ := exists_lowBounds_of_first (V := H.turnGens m _ _) hk rfl
      (h.inf_sup_circleSpan_le hk hd ha.admissible) le_rfl hg
      (strong ha.snd 0 rfl 2 rfl) (hasDomainGuard_of_isAdmissible hk m (by decide)
        ha.admissible.choose_spec.1 le_rfl ∅ le_rfl)
    exact ⟨_, H, n, ha, hoff, hn⟩
  · obtain ⟨a, H, ha, hoff, hg⟩ := exists_isHatFamily_hasDomainGuard hk hd h.toIsUpperExchange L
      (b := 2) (by decide)
    obtain ⟨n, hn⟩ := exists_lowBounds_of_span (V := H.turnGens m _ _) hk rfl
      (h.inf_sup_circleSpan_le hk hd ha.admissible) le_rfl hg
      (strong ha.fst 0 rfl 1 rfl) (hasDomainGuard_of_isAdmissible hk m (by decide)
        ha.admissible.choose_spec.1 le_rfl ∅ le_rfl)
    exact ⟨_, H, n, ha, hoff, hn⟩

end RefinedNotions
