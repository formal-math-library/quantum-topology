/-
Signs of all pairs of static ends in a plug exist.
-/
import Canon.Lemmas.MonopoleFloer.Signs.EndSignsExist
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.AffineTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticLimits

/-!
# Signs of static ends exist

The path of limits of a static end is unique, and the bounds of the wide strip have no part in it.
So the signs of pairs of such paths are signs of pairs of static ends.

## Main results

* `SeibergWitten.HeegaardPlug.EndCurve.IsPath.unique`: the path of an end is unique.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStripSize.exists_forall_areEndNumbers`: the signs on
  one strip.
* `SeibergWitten.HeegaardPlug.AlignedField.areStopSigns_of_forall`: from one strip to all of them.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_areStopSigns`: **signs of all pairs exist.**
-/

open FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

namespace EndCurve.IsPath

variable {D : SliceDatum} {g : ℕ} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {v w : D.Slice → Fin 3 → ℝ} {Z : StripSize g} {r : ℝ}
  {β : D.ZeroTerm} {X : EndCurve D.Slice g} {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
  {t t' : D.Limit}
  {s s' : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
  (h : X.IsPath he u v w Z r β l t s)
include h

/-- The path of the limits of an end, with larger bounds of the strip. -/
theorem mono {b : StripBounds} (hb : Z.K ≤ b.K) :
    X.IsPath he u v w { Z with toStripBounds := b } r β l t s :=
  { h with isStaticEnd := h.isStaticEnd.mono hb }

/-- **The path of the limits of an end is unique.** -/
theorem unique (h' : X.IsPath he u v w Z r β l t' s') (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hη : ∀ j, Continuous (Z.cutoff j)) (hD : (D.line (.const ℝ β)).IsInvertible) :
    t = t' ∧ s = s' := by
  have h1 := h.isLimitAt.unique h'.isLimitAt
  have hR := denseRange_oppositeOperator (SliceDatum.denseRange_green hD)
  have h2 := h.isStaticEnd.unique h'.isStaticEnd hα hβ hη hR
  have h3 (θ : unitInterval) := (h.isPairOperator θ).unique (h'.isPairOperator θ) hR
  have h4 := h.start_eq.trans ((congrArg (fun t : D.Limit => β - t.term) h1).trans h'.start_eq.symm)
  refine ⟨h1, ?_⟩
  obtain ⟨s, a, p⟩ := s
  obtain ⟨s', a', p'⟩ := s'
  obtain rfl : s = s' := h2
  obtain rfl : a = a' := h4
  obtain rfl : p = p' := Path.ext (funext h3)
  rfl

/-- The path of the limits of an end does not see the bounds of the strip. -/
theorem eq {b : StripBounds} (h' : X.IsPath he u v w { Z with toStripBounds := b } r β l t' s')
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) (hη : ∀ j, Continuous (Z.cutoff j))
    (hD : (D.line (.const ℝ β)).IsInvertible) : t = t' ∧ s = s' := by
  rcases le_total Z.K b.K with h1 | h1
  · exact unique (Z := { Z with toStripBounds := b }) (h.mono h1) h' hα hβ hη hD
  · exact h.unique (h'.mono (b := Z.toStripBounds) h1) hα hβ hη hD

end EndCurve.IsPath

/-- Signs of pairs of paths which belong to labels. -/
private theorem exists_forall_units {X Y P P' : Type*} {E : P → P' → ℤ}
    (hE : ∀ p q, E p q * E p q = 1) {C : X → Y → P → P' → ℤ → Prop}
    (hC : ∀ {x y p q i p' q' j}, C x y p q i → C x y p' q' j → p = p' ∧ q = q' ∧ i = j) :
    ∃ S : X → Y → ℤˣ, ∀ x y p q i, C x y p q i → E p q = ((i / 2).negOnePow * S x y : ℤˣ) := by
  have h (x : X) (y : Y) : ∃ S : ℤˣ, ∀ p q i, C x y p q i →
      E p q = ((i / 2).negOnePow * S : ℤˣ) := by
    by_cases h1 : ∃ p q i, C x y p q i
    · obtain ⟨p, q, i, h1⟩ := h1
      obtain ⟨S, hS⟩ := IsUnit.of_mul_eq_one _ (hE p q)
      refine ⟨(i / 2).negOnePow * S, fun p' q' j h2 => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := hC h1 h2
      rw [← mul_assoc, Int.units_mul_self, one_mul, hS]
    · exact ⟨1, fun p q i h2 => (h1 ⟨p, q, i, h2⟩).elim⟩
  choose S hS using h
  exact ⟨S, hS⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {r : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q Q' : DataPath Y V} {v : V}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)} {G G' : ExactField (-o)}
  {C₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
    (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}

section Numbers

variable {β : (Q.datum v).ZeroTerm} {β' : (Q'.datum v).ZeroTerm}

/-- **The path of a label is unique**, and it does not see the bounds of the strip. -/
theorem AlignedField.StripLabel.IsPath.eq {l : N.StripLabel Ω s n₀ m} {b b' : StripBounds}
    {t t' a a'} (h : l.IsPath Q v { Z with toStripBounds := b } r β t a)
    (h' : l.IsPath Q v { Z with toStripBounds := b' } r β t' a') (hZ : N.IsStripSize s Z)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) (hβ : ((Q.datum v).line (.const ℝ β)).IsInvertible) :
    t = t' ∧ a = a' := by
  have h1 : 0 < μ := by linarith [hZ.r_eq, Z.r_pos]
  have h2 : Z.α ≤ 0 := by
    rw [hZ.α_eq]
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (N.rayPlace s s.strip j)
    linarith
  exact EndCurve.IsPath.eq (Z := { Z with toStripBounds := b }) h.2 h'.2 h2
    (by linarith [hZ.β_eq] : (1 : ℝ) ≤ Z.β)
    (fun j => ((StripSize.isEdgeCutoff_cutoff hη).contDiff j).continuous) hβ

variable (N Ω s n₀ r Q Q' v Z β β') in
/-- The paths of limits `p` and `q` belong to the labels `x` and `y`, and the monopole of the second
one has the degree `i`. -/
private def ArePaths (x : StopEnd E × ℤ) (y : StopEnd E)
    (p : LimitPath ((Q.datum v).besideLimit Z β fun l : N.StripLabel Ω s n₀ m => l.term Z))
    (q : LimitPath ((Q'.datum v).besideLimit Z β' fun l : N.StripLabel Ω s n₀ m => l.term Z))
    (i : ℤ) : Prop :=
  ∃ (b : StripBounds) (l l' : N.StripLabel Ω s n₀ m) (t : (Q.datum v).Limit)
    (t' : (Q'.datum v).Limit) (a a' : MovedEnd _ _), l.1 = x ∧ l'.1 = (y, 0) ∧
      (Q'.datum v).HasDegree (reverseField (fun _ => l'.curve.monopole r) 0) i ∧
      l.IsPath Q v { Z with toStripBounds := b } r β t a ∧
      l'.IsPath Q' v { Z with toStripBounds := b } r β' t' a' ∧
      p.1 = ((l, t), ⇑(a.path (Z.M / Z.r))) ∧ q.1 = ((l', t'), ⇑(a'.path (Z.M / Z.r)))

variable (hZ : N.IsStripSize s Z) (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
  (hβ : ((Q.datum v).line (.const ℝ β)).IsInvertible)
  (hβ' : ((Q'.datum v).line (.const ℝ β')).IsInvertible)
include hZ hη hβ hβ'

private theorem ArePaths.unique {x y p q i p' q' j}
    (h : ArePaths N Ω s n₀ r Q Q' v Z β β' (m := m) x y p q i)
    (h' : ArePaths N Ω s n₀ r Q Q' v Z β β' x y p' q' j) : p = p' ∧ q = q' ∧ i = j := by
  obtain ⟨b, l, l', t, t', a, a', h1, h2, hi, hl, hl', hp, hq⟩ := h
  obtain ⟨b', k, k', u, u', c, c', h3, h4, hj, hk, hk', hp', hq'⟩ := h'
  obtain rfl : l = k := Subtype.ext (h1.trans h3.symm)
  obtain rfl : l' = k' := Subtype.ext (h2.trans h4.symm)
  have h5 := hl.eq hk hZ hη hβ
  have h6 := hl'.eq hk' hZ hη hβ'
  refine ⟨Subtype.ext (hp.trans (Eq.trans ?_ hp'.symm)),
    Subtype.ext (hq.trans (Eq.trans ?_ hq'.symm)), hi.eq hj⟩
  · rw [h5.1, h5.2]
  · rw [h6.1, h6.2]

/-- **The signs `E'` of pairs of paths** on the strip `Z` are signs of pairs of static ends, for all
bounds of the strip. -/
theorem AlignedField.IsStripSize.exists_forall_areEndNumbers
    {E' : LimitPath ((Q.datum v).besideLimit Z β fun l : N.StripLabel Ω s n₀ m => l.term Z) →
      LimitPath ((Q'.datum v).besideLimit Z β' fun l : N.StripLabel Ω s n₀ m => l.term Z) → ℤ}
    (hE : ∀ p q, E' p q * E' p q = 1) :
    ∃ S, ∀ (b : StripBounds) J K,
      N.AreEndNumbers Ω n₀ s m r { Z with toStripBounds := b } Q Q' v β β' J K E' S :=
  (exists_forall_units hE (C := ArePaths N Ω s n₀ r Q Q' v Z β β') fun h h' =>
    h.unique hZ hη hβ hβ' h').imp fun _ hS b _ _ l l' t t' a a' p p' i h0 hi hl hl' hp hp' _ =>
      hS l.1 l'.1.1 p p' i
        ⟨b, l, l', t, t', a, a', rfl, Prod.ext rfl h0, hi, hl, hl', hp, hp'⟩

end Numbers

omit [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- What holds for all bounds of the strip holds for all strips. -/
private theorem AlignedField.IsStripSize.forall_of_bounds
    {p : StripSize (E.genus + 1 - 1) → Prop} (hZ : N.IsStripSize s Z)
    (h : ∀ b, N.IsStripSize s { Z with toStripBounds := b } → p { Z with toStripBounds := b })
    (Z') (hZ' : N.IsStripSize s Z') : p Z' := by
  obtain ⟨b, rfl⟩ := hZ.exists_eq hZ'
  exact h b hZ'

omit [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The field `N` in the frame of a datum is unique. -/
private theorem eq_base {G₁ : ExactField (-o)} (h : G.form = N.form) (h₁ : G₁.form = N.form)
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (hf : e = fun k y => -G.frame k y)
    (hf₁ : e = fun k y => -G₁.frame k y) : G = G₁ :=
  ExactField.eq_of_form_eq (funext fun k => funext fun y =>
    neg_injective (congrFun (congrFun (hf.symm.trans hf₁) k) y)) (h.trans h₁.symm)

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem eq_of_isExchange {J K J' K'} {b : StripBounds} {G₁ G₁' : ExactField (-o)}
    (hG : G = G₁) (hG' : G' = G₁')
    (h : N.IsExchange s Z G G' C₀ (Q.datum v).massTerm (Q'.datum v).massTerm J K)
    (h' : N.IsExchange s { Z with toStripBounds := b } G₁ G₁' C₀ (Q.datum v).massTerm
      (Q'.datum v).massTerm J' K') : J = J' ∧ K = K' := by
  subst hG hG'
  exact h.eq h'

private theorem areEndNumbers_of_eq {β : (Q.datum v).ZeroTerm} {β' : (Q'.datum v).ZeroTerm}
    {J K J' K' E'} {S : StopEnd E × ℤ → StopEnd E → ℤˣ}
    (h : N.AreEndNumbers Ω n₀ s m r Z Q Q' v β β' J K E' S) (hJ : J = J') (hK : K = K') :
    N.AreEndNumbers Ω n₀ s m r Z Q Q' v β β' J' K' E' S := by
  subst hJ hK
  exact h

private theorem arePairSigns_of_eq {H₁ H₂ 𝓛 𝓜 : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] {σ : ℝ}
    {hσ : σ * σ = 1} {R : PathOperator H₁} {R' : PathOperator H₂} {J K J' K'}
    {β : 𝓛 → H₁ →L[ℝ] H₁} {β' : 𝓜 → H₂ →L[ℝ] H₂} {τ₀ τ₀' τ E'}
    (h : FurtherProofs.InstantonKnot.ArePairSigns hσ R R' J K β β' τ₀ τ₀' τ E') (hJ : J = J')
    (hK : K = K') :
    FurtherProofs.InstantonKnot.ArePairSigns hσ R R' J' K' β β' τ₀ τ₀' τ E' := by
  subst hJ hK
  exact h

section Exists

variable {ρ : (Q.datum v).Limit → (Q.datum v).Limit → BorderFunction (Q.datum v).spinc.pairs.jets
    (Lp PairSpace 2 (Q.datum v).metric.cylinder.volume)}
  {ρ' : (Q'.datum v).Limit → (Q'.datum v).Limit → BorderFunction (Q'.datum v).spinc.pairs.jets
    (Lp PairSpace 2 (Q'.datum v).metric.cylinder.volume)}
  (hρ : (Q.datum v).IsLimitLine ρ) (hρ' : (Q'.datum v).IsLimitLine ρ')
  (hS : ∀ Z, N.IsStripSize s Z → ∃ σ, N.AreStripSigns Ω s n₀ Q.direction Z σ)
include hS

omit [ConnectedSpace Y] in
/-- The signs chosen for a strip are signs for it. -/
theorem areStripSigns_stripSigns (hZ : N.IsStripSize s Z) :
    N.AreStripSigns Ω s n₀ Q.direction Z (N.stripSigns Ω s n₀ Q.direction Z) :=
  Classical.epsilon_spec (hS Z hZ)

/-- The signs chosen for static ends beside a strip are signs for them. -/
theorem areEndSigns_endSigns (hZ : N.IsStripSize s Z) {Q' : DataPath Y V} {ρ'}
    (hρ' : (Q'.datum v).IsLimitLine ρ') :
    (Q'.datum v).AreEndSigns (Q'.datum v).massTerm ρ' Z.green
      (fun l : N.StripLabel Ω s n₀ Q.direction => l.term Z) (N.stripSigns Ω s n₀ Q.direction Z)
        (N.endSigns Ω s n₀ Q.direction Z (Q'.datum v) ρ') :=
  Classical.epsilon_spec (hρ'.exists_areEndSigns_of_isGreenLine (Q'.isInvertible_massTerm v)
    (areStripSigns_stripSigns hS hZ).isGreenLine)

include hρ hρ'

/-- **From one strip to all of them**: signs of pairs of static ends on one strip, for all of its
bounds. -/
theorem AlignedField.areStopSigns_of_forall {J K τ E'} {S : StopEnd E × ℤ → StopEnd E → ℤˣ}
    (hZ : N.IsStripSize s Z) (hG : G.form = N.form) (hG' : G'.form = N.form)
    (hQ : Q.frame v = fun k y => -G.frame k y) (hQ' : Q'.frame v = fun k y => -G'.frame k y)
    (hJ : N.IsExchange s Z G G' C₀ (Q.datum v).massTerm (Q'.datum v).massTerm J K)
    (hE : FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ))
      ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
      ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm) J K
      ((Q.datum v).besideLimit Z (Q.datum v).massTerm fun l => l.term Z)
      ((Q'.datum v).besideLimit Z (Q'.datum v).massTerm fun l => l.term Z)
      (N.endSigns Ω s n₀ Q.direction Z (Q.datum v) ρ)
      (N.endSigns Ω s n₀ Q.direction Z (Q'.datum v) ρ') τ E')
    (h : ∀ b, N.AreEndNumbers Ω n₀ s Q.direction r { Z with toStripBounds := b } Q Q' v
      (Q.datum v).massTerm (Q'.datum v).massTerm J K E' S) :
    N.AreStopSigns Ω n₀ s r Q Q' v ρ ρ' C₀ S :=
  hZ.forall_of_bounds fun b hZ' => ⟨areStripSigns_stripSigns hS hZ', areEndSigns_endSigns hS hZ' hρ,
    areEndSigns_endSigns hS hZ' hρ', fun _ _ hG₁ hG₁' hQ₁ hQ₁' _ _ hJ' =>
      have h1 := eq_of_isExchange (eq_base hG hG₁ hQ hQ₁) (eq_base hG' hG₁' hQ' hQ₁') hJ hJ'
      ⟨τ, E', arePairSigns_of_eq hE h1.1 h1.2, areEndNumbers_of_eq (h b) h1.1 h1.2⟩⟩

/-- **Signs of all pairs of static ends exist**, if there are signs on the strip. -/
theorem AlignedField.exists_areStopSigns
    (hη : ∀ Z, N.IsStripSize s Z → ∃ η, IsEdgeCutoff Z.p₁ Z.q η) :
    ∃ S, N.AreStopSigns Ω n₀ s r Q Q' v ρ ρ' C₀ S := by
  by_cases h0 : ∃ (Z : _) (G G' : ExactField (-o)) (J : _) (K : _), N.IsStripSize s Z ∧
    G.form = N.form ∧ G'.form = N.form ∧ (Q.frame v = fun k y => -G.frame k y) ∧
      (Q'.frame v = fun k y => -G'.frame k y) ∧
        N.IsExchange s Z G G' C₀ (Q.datum v).massTerm (Q'.datum v).massTerm J K
  · obtain ⟨Z, G, G', J, K, hZ, hG, hG', hQ, hQ', hJ⟩ := h0
    obtain ⟨τ, E', hE⟩ := IsGreenLine.exists_arePairSigns
      (areEndSigns_endSigns hS hZ hρ).isGreenLine (areEndSigns_endSigns hS hZ hρ').isGreenLine
        hJ.isComplexFor
    obtain ⟨S, h1⟩ := hZ.exists_forall_areEndNumbers (r := r) (hη Z hZ) (Q.isInvertible_massTerm v)
      (Q'.isInvertible_massTerm v) hE.mul_self
    exact ⟨S, areStopSigns_of_forall hρ hρ' hS hZ hG hG' hQ hQ' hJ hE fun b => h1 b J K⟩
  · exact ⟨1, fun Z hZ => ⟨areStripSigns_stripSigns hS hZ, areEndSigns_endSigns hS hZ hρ,
      areEndSigns_endSigns hS hZ hρ', fun G G' hG hG' hQ hQ' J K hJ =>
        (h0 ⟨Z, G, G', J, K, hZ, hG, hG', hQ, hQ', hJ⟩).elim⟩⟩

end Exists

end SeibergWitten.HeegaardPlug
