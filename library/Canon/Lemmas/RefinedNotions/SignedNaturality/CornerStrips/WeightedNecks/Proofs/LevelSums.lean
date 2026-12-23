/-
The weights of the triangles with a long neck add up to those of the pairs they are near.
-/
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.WeightedLeibniz
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.WeightedNecks.NearModels
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.WeightedNecks.Proofs.Pairs

/-!
# Weighted triangles with a long neck

Weight the triangles of `F`, the strips of `S` and the triangles with a long neck in a ring, so that
a triangle near a pair has the product of the weights of the pair: its sign, say.  Then the weighted
numbers of the triangles with a long neck of each multiplicity are the convolution of those of the
triangles of `F` with those of the strips of `S`.

## Main results

* `RefinedNotions.eventually_exists_equiv_neckModels`: a triangle near each pair.
* `RefinedNotions.eventually_triangleWeightCount_eq`: the weighted numbers.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.TriangleLevels (triangleWeightCount)
open FloerAnalysis.GLUB (IsSplicedAt stripCurve)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {Jij Jjl J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T₀ T' : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set (D.Generator i j)} {B : Set (D.Generator j l)}
  {C : Set (D.Generator i l)} {M : ℕ}

variable (H : Δ.NeckInputs p Jij Jjl J J' F T₀ S T' A B C M)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {q : D.Surface} (hq : q ∉ ⋃ c, familySet D.curve c)

variable {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {n : ℤ}

/-- A long neck between the triangle and the strip of a pair. -/
abbrev NeckModels.IsNear {W : Type*} [MetricSpace W] (e : SymmetricProductSpace D.Surface D.d → W)
    (t : NeckModels F S C q x y v n) (ε T : ℝ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop :=
  IsSplicedAt (stripCurve e t.maps.1) (stripCurve e t.maps.2) ε 0 (2 * T) (stripCurve e u)

include H hij hjl hil hq in
/-- **A triangle near each pair.**  For long necks the triangles of one multiplicity correspond to
the pairs whose multiplicities add up to it, with what holds near each pair. -/
theorem eventually_exists_equiv_neckModels [Subsingleton (Fin D.k)] (m₀ : Fin D.k) (hp : 2 < p)
    (hp' : p ≠ ⊤) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (hx : x ∈ A) (hy : y ∈ B) (hv : v ∈ C)
    (hM : ∀ ψ ∈ levelClasses Δ q x y v n, ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k →
      k ≤ (M : ℤ))
    {P : NeckModels F S C q x y v n → ∀ T, {a : MultiTriangles (insertTop T F fun s t => S t s)
      x y v // IsTriangleMultiplicity q a.1.1 n} → Prop}
    (law : ∀ t, ∃ δ > 0, ∀ᶠ T in atTop, ∀ a,
      a.1.1.1 = spliceThird t.2.2.1.1.1.1 t.2.2.2.1.1.1 → t.IsNear e δ T a.1.2.1 → P t T a) :
    ∀ᶠ T in atTop, ∃ E : NeckModels F S C q x y v n ≃
      {a : MultiTriangles (insertTop T F fun s t => S t s) x y v //
        IsTriangleMultiplicity q a.1.1 n}, ∀ t, P t T (E t) := by
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  have hmaps := NeckModels.maps_mem H hij hjl hil hq (x := x) (y := y) (v := v) (n := n)
  have hinj := NeckModels.maps_injective H hq (x := x) (y := y) (v := v) (n := n)
  have := NeckModels.finite H hij hjl hil hq hx hy hv hM
  have hL := Δ.isStripFamily_of_isPathJoining hil H.joining H.path_strip
  have hmem : ∀ᶠ T in atTop, ∀ a : {a : MultiTriangles (insertTop T F fun s t => S t s)
      x y v // IsTriangleMultiplicity q a.1.1 n}, a.1.1.1 ∈ levelClasses Δ q x y v n := by
    filter_upwards [eventually_gt_atTop T₀, eventually_gt_atTop T'] with T h h' a
    exact ⟨a.1.1.2, a.2, fun z hz k hk => (Δ.multiplicity_nonneg_of_triangle
      (H.family.insertTop hL H.one_le h h') a.1.2.2 (Δ.marked_finite_and_off.2 z hz) hk).1⟩
  refine eventually_exists_equiv_of_near (ι := NeckModels F S C q x y v n)
    (near := fun t ε T a => t.IsNear e ε T a.1.2.1) (fun t T a ε ε' hε hle h => ?_) (fun t => ?_)
    (fun ε hε => ?_) (fun t t' hne => ?_) fun t => ?_
  · exact h.mono hε hle
  · obtain ⟨δ, hδ, h⟩ := H.exists_triangle_near hij hjl hil hp hp' hemb hx hy hv hM (hmaps t)
    refine ⟨δ, hδ, fun ε hε => ?_⟩
    filter_upwards [h ε hε, hmem] with T ⟨a, ⟨ψ, hψ, ha⟩, _, hs, huniq⟩ hmem
    refine ⟨⟨⟨⟨ψ, hψ.1⟩, a, ha⟩, hψ.2.1⟩, hs, fun b hbs => Subtype.ext (eq_of_heq
      (Sigma.mk.inj_iff.1 (MultiTriangles.ext ?_)).2)⟩
    exact huniq b.1.2.1 ⟨_, hmem b, b.1.2.2⟩ hbs
  · filter_upwards [H.eventually_exists_neckPair hij hjl hil m₀ he hx hy hv hε, hmem]
      with T hT hmem a
    obtain ⟨r, ⟨v', c, φ, hc, hφ, hU, hw, h⟩, hr⟩ :=
      hT a.1.1.1 ⟨0, le_rfl, a.1.1.2⟩ (hM _ (hmem a)) _ a.1.2.2
    obtain ⟨t, rfl⟩ := NeckModels.exists_maps_eq H hil hq hv
      ⟨v', c, φ, hc, hφ, hU, hw, (mem_singleton_iff.1 h).symm ▸ hmem a⟩
    exact ⟨t, hr⟩
  · have hcurve : ∀ {a b : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
        stripCurve e a = stripCurve e b → a = b := fun h =>
      GLUB.eq_of_forall_stripPointIn fun s t => hemb.injective (congrFun (congrFun h s) t)
    obtain ⟨ε, hε, h⟩ := exists_not_isSplicedAt (f₁ := stripCurve e t.maps.1)
      (f₂ := stripCurve e t.maps.2) (g₁ := stripCurve e t'.maps.1) (g₂ := stripCurve e t'.maps.2)
      fun h₁ h₂ => hne (hinj (Prod.ext (hcurve h₁) (hcurve h₂)))
    exact ⟨ε, hε, h.mono fun T hT a => hT _⟩
  · obtain ⟨δ, hδ, h⟩ := law t
    obtain ⟨hUW, hU, -⟩ := id t.2.2.1.1.2.2
    obtain ⟨hwW, hw, -⟩ := (Continuation.mem_discs_iff H.joining).1 t.2.2.2.1.2.2
    obtain ⟨ε, hε, hclass⟩ := D.exists_class_eq_of_isSplicedAt hemb hUW hwW
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    filter_upwards [h, hclass] with T h hclass a ha
    obtain ⟨haW, ha', -⟩ := id a.1.2.2
    refine h a ?_ (ha.mono (lt_min hδ hε) (min_le_left _ _))
    rw [← ha', ← hU, ← hw]
    exact hclass _ haW (ha.mono (lt_min hδ hε) (min_le_right _ _))

include H hij hjl hil hq in
/-- **The weighted numbers of triangles with a long neck.**  When a triangle near a pair has the
product of the weights of the pair, the weighted numbers of the triangles of each multiplicity up to
a bound are the convolution of those of the triangles and those of the strips. -/
theorem eventually_triangleWeightCount_eq [Subsingleton (Fin D.k)] (m₀ : Fin D.k) (hp : 2 < p)
    (hp' : p ≠ ⊤) {b : ℤ}
    (hM : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ≤ b, IsTriangleMultiplicity q ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {R : Type*} [CommRing R]
    {wF : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l),
      MultiTriangles F x y v → R}
    {wS : ∀ v' v : D.Generator i l, MultiStrips S v' v → R}
    {wT : ∀ (T : ℝ) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l),
      MultiTriangles (insertTop T F fun s t => S t s) x y v → R}
    (law : ∀ x ∈ A, ∀ y ∈ B, ∀ v' ∈ C, ∀ v ∈ C, ∀ (t : MultiTriangles F x y v')
      (s : MultiStrips S v' v),
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z t.1.1 k → k ≤ (M : ℤ)) →
      (∀ z ∈ Δ.marked, ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
        (range ∘ D.curve l) z s.1.1 k → k ≤ (M : ℤ)) →
      ∃ δ > 0, ∀ᶠ T in atTop, ∀ a : MultiTriangles (insertTop T F fun s t => S t s) x y v,
        a.1.1 = spliceThird t.1.1 s.1.1 →
        IsSplicedAt (stripCurve e t.2.1) (stripCurve e s.2.1) δ 0 (2 * T) (stripCurve e a.2.1) →
          wT T x y v a = wF x y v' t * wS v' v s) :
    ∀ᶠ T in atTop, ∀ (x : A) (y : B) (v : C), ∀ n ≤ b,
      triangleWeightCount (wT T) q x.1 y.1 v.1 n =
        FlavourLevels.convolve (fun (x : A) (v : C) => triangleWeightCount wF q x.1 y.1 v.1)
          (fun v' v : C => DiscLevels.weightCount (fun _ _ s : _ => s.1.1) wS q v'.1 v.1)
          x v n := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hL := Δ.isStripFamily_of_isPathJoining hil H.joining H.path_strip
  have key : ∀ (x : A) (y : B) (v : C) (n : Icc 0 b), Finite (NeckModels F S C q x.1 y.1 v.1 n.1) ∧
      ∀ᶠ T in atTop, ∃ E : NeckModels F S C q x.1 y.1 v.1 n.1 ≃
        {a : MultiTriangles (insertTop T F fun s t => S t s) x.1 y.1 v.1 //
          IsTriangleMultiplicity q a.1.1 n.1},
        ∀ t, wT T x y v (E t).1 = wF x y t.1 t.2.2.1.1 * wS t.1 v t.2.2.2.1 := by
    intro x y v n
    have hM' : ∀ ψ ∈ levelClasses Δ q x.1 y.1 v.1 n.1, ∀ z ∈ Δ.marked, ∀ k,
        IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ) := fun ψ hψ =>
      hM x x.2 y y.2 v v.2 ψ hψ.1 ⟨n, n.2.2, hψ.2.1⟩ hψ.2.2
    refine ⟨NeckModels.finite H hij hjl hil hq x.2 y.2 v.2 hM', eventually_exists_equiv_neckModels H
      hij hjl hil hq m₀ hp hp' he x.2 y.2 v.2 hM' (P := fun t T a => wT T x y v a.1 =
        wF x y t.1 t.2.2.1.1 * wS t.1 v t.2.2.2.1) fun t => ?_⟩
    have hb := t.multiplicity_le H hij hjl hil hq hM'
    obtain ⟨δ, hδ, h⟩ := law x x.2 y y.2 t.1 t.1.2 v v.2 t.2.2.1.1 t.2.2.2.1 hb.1 hb.2
    exact ⟨δ, hδ, h.mono fun T h a => h a.1⟩
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun v =>
    eventually_all.2 fun n => (key x y v n).2, eventually_gt_atTop T₀, eventually_gt_atTop T']
    with T hT hTT₀ hTT' x y v n hn
  rcases lt_or_ge n 0 with h0 | h0
  · have : IsEmpty (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) q
        (insertTop T F fun s t => S t s) x.1 y.1 v.1 n) := ⟨fun a => h0.not_ge
      (Δ.multiplicity_nonneg_of_triangle (H.family.insertTop hL H.one_le hTT₀ hTT') a.1.2.2 hq
        a.2).1⟩
    simp only [FlavourLevels.convolve, Finset.Icc_eq_empty h0.not_ge, Finset.sum_empty, finsum_zero]
    exact finsum_of_isEmpty _
  · obtain ⟨E, hE⟩ := hT x y v ⟨n, h0, hn⟩
    have := (key x y v ⟨n, h0, hn⟩).1
    rw [triangleWeightCount, ← finsum_comp_equiv E, finsum_congr hE]
    exact finsum_sorted_eq_convolve (X := MultiTriangles F x.1 y.1)
      (Y := fun v' => MultiStrips S v' v.1) (P := fun _ t => IsTriangleMultiplicity q t.1.1)
      (Q := fun _ s => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve l) q s.1.1)
      (wF x.1 y.1) (fun v' => wS v' v.1) x v

end RefinedNotions
