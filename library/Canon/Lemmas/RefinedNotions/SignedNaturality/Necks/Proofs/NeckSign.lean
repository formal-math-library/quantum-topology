/-
The signs of the triangles of a long neck.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.RigidSign
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.ProductTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.TorusFactor
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.TriangleRegular

/-!
# Signs over a long neck

A triangle of a long neck that is the pair of a rigid triangle of the surface and the triangle of
the torus has the sign of the first, up to one sign and the signs of the three corners.

## Main results

* `RefinedNotions.SignedNecks.absoluteRule_triangle_eq`: the absolute sign in a representative.
* `RefinedNotions.SignedNecks.exists_absoluteRule_pair`: the signs of pairs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Stab FarFloer.Signs FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open FloerAnalysis.Degeneration (Gen)
open FloerAnalysis.Orientation (IsGeneric IsTamedPath gaugePotential shiftEnd shiftEnd_zero)
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleLinearization triangleStrip cornerPoint
  triangleOperator triangleSections triangleTargets triangleForms)
open FloerTheory.BorderedUniqueness (productChart)
open FloerTheory.TorusTwist (pointDiffeo)
open Supplements.ContactIndependence (withAngle)
open FurtherTheory.FloerNaturality (injective_three)
open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace RefinedNotions.SignedNecks

section Values

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {L L' L'' U U' U'' : Set (Fin d → Circle → S)}

/-- **The absolute sign of a rigid triangle** in a representative and any rigid frames. -/
theorem absoluteRule_triangle_eq (h : AreCrossing ![a, b, c])
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) (A : RigidFrame a L U)
    (B : RigidFrame b L' U') (C : RigidFrame c L'' U'') (hUb : b ∈ U) (hUc : c ∈ U) (hLa : a ∈ L')
    (hUc' : c ∈ U') (hLa' : a ∈ L'') (hLb : b ∈ L'')
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K)
    {x : Gen a b} {y : Gen b c} {v : Gen a c} (t : Weighted.Triangle a b c K x y v)
    {r : StripRep d (SymmetricProductSpace S d)} (hr : IsOverTriangle r K t.1.1)
    (hm : ∀ p ∈ triangleStrip, r.map p = diskExtension t.2.1 (stripPoint p))
    (hl : IsTriangleLinearization r K) {β : StripBorder d} (h0 : β.m = 0) (h0' : β.n = 0)
    (hβ : β.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    (absoluteRule S d).triangle t =
      triangleOrientationSign (triangleSigns d) (A.field.triple B.field C.field (h.isSmoothFamily 0)
        (h.isSmoothFamily 1) (h.isSmoothFamily 2) (h.crosses 0 1 (by decide))
        (h.crosses 1 2 (by decide)) (h.crosses 0 2 (by decide)) hUb hUc hLa hUc' hLa' hLb)
        x.1 y.1 v.1 K r β := by
  have hex : AreCrossing ![a, b, c] ∧
      ∃ J, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J := ⟨h, J, hJ⟩
  refine (dif_pos hex).trans (((triangleOrientation hex.1 hex.2.choose_spec _ _).triangleSign_eq
    ⟨hK, t.2.2, r, β, hr, hm, hl, h0, h0', hβ, rfl⟩).trans ?_)
  exact sign_triangleOrientation hex.1 hex.2.choose_spec _ _ A B C hUb hUc hLa hUc' hLa' hLb hr hK β

end Values

/-- **The absolute signs of split triangles**: the triangle of the joined families has the sign of
that of the first ones, up to the factor of the second. -/
theorem AreJoined.absoluteRule_triangle_split {S E S' : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [TopologicalSpace E] [ChartedSpace ℂ E]
    [RiemannSurface E] [Nonempty E] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {d n : ℕ} {Φ : SymmetricProductSpace S d × SymmetricProductSpace E 1 →
      SymmetricProductSpace S' (d + 1)} {e : S → S'} {e₂ : E → S'} {C : Fin n → Fin d → Circle → S}
    {δ : Fin n → Fin 1 → Circle → E} {C' : Fin n → Fin (d + 1) → Circle → S'}
    (h : AreJoined e e₂ Φ C δ C') {i j l : Fin n} (hij : i < j) (hjl : j < l)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsTamedPath (torus (range ∘ C i)) (torus (range ∘ C j)) J)
    {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}
    (hJ' : IsTamedPath (torus (range ∘ C' i)) (torus (range ∘ C' j)) J')
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsTamedTriangleFamily (torus (range ∘ C i)) (torus (range ∘ C j)) (torus (range ∘ C l)) K)
    {K₂ : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace E 1)} (hI : IsComplexFamily K₂)
    (hK₂ : IsTamedTriangleFamily (torus (range ∘ δ i)) (torus (range ∘ δ j)) (torus (range ∘ δ l))
      K₂)
    {K' : EndomorphismFamily 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}
    (hK' : IsTamedTriangleFamily (torus (range ∘ C' i)) (torus (range ∘ C' j))
      (torus (range ∘ C' l)) K')
    {x : Gen (C i) (C j)} {y : Gen (C j) (C l)} {v : Gen (C i) (C l)}
    {x₂ y₂ v₂ : SymmetricProductSpace E 1} {x' : Gen (C' i) (C' j)} {y' : Gen (C' j) (C' l)}
    {v' : Gen (C' i) (C' l)} (hx : x'.1 = Φ (x.1, x₂)) (hy : y'.1 = Φ (y.1, y₂))
    (hv : v'.1 = Φ (v.1, v₂)) (t : Weighted.Triangle (C i) (C j) (C l) K x y v)
    {ψ₂ : TriangleClass (torus (range ∘ δ i)) (torus (range ∘ δ j)) (torus (range ∘ δ l)) x₂ y₂ v₂}
    (t' : Weighted.Triangle (C' i) (C' j) (C' l) K' x' y' v')
    {r : StripRep d (SymmetricProductSpace S d)} (hr : IsOverTriangle r K t.1.1)
    (hm : ∀ p ∈ triangleStrip, r.map p = diskExtension t.2.1 (stripPoint p))
    (hl : IsTriangleLinearization r K) {r₂ : StripRep 1 (SymmetricProductSpace E 1)}
    (hr₂ : IsOverTriangle r₂ K₂ ψ₂) {r' : StripRep (d + 1) (SymmetricProductSpace S' (d + 1))}
    (hr' : IsOverTriangle r' K' t'.1.1)
    (hm' : ∀ p ∈ triangleStrip, r'.map p = diskExtension t'.2.1 (stripPoint p))
    (hl' : IsTriangleLinearization r' K')
    (hs : IsSplitTriangle (lastSplitting d) Φ r K r₂ r' K')
    {O : Set (SymmetricProductSpace S d × SymmetricProductSpace E 1)} (hO : IsOpen O)
    (hΦ : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Φ O)
    (hxO : (x.1, x₂) ∈ O) (hyO : (y.1, y₂) ∈ O) (hvO : (v.1, v₂) ∈ O)
    {G₂ : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hG₂ : IsTriangleGauge (h.new.triple hij hjl) r₂ x₂ y₂ v₂ 0 G₂)
    (hb₂ : BijOn (triangleOperator r₂ K₂) (triangleSections 1) (triangleTargets 1))
    (hb : BijOn (triangleOperator r K) (triangleSections d) (triangleTargets d))
    {ν : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℤ}
    (hν : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ S g,
      IsTrianglePotential a b c S → IsTriangleFraming g S →
        triangleSigns (d + 1) (withAngle ((crossingFrame (δ i) (δ j) x₂).1 0) a)
            (withAngle ((crossingFrame (δ j) (δ l) y₂).1 0) b)
            (withAngle ((crossingFrame (δ i) (δ l) v₂).1 0) c)
            (joinPotential S (gaugePotential r₂ G₂)) (liftBorder (lastSplitting d) g) =
          ν a b c * triangleSigns d a b c S g)
    (hνk : ∀ a b c k, IsGeneric c → ν a b (shiftEnd k c) = ν a b c) :
    (absoluteRule S' (d + 1)).triangle t' =
      ν (crossingFrame (C i) (C j) x.1).1 (crossingFrame (C j) (C l) y.1).1
        (crossingFrame (C i) (C l) v.1).1 * (absoluteRule S d).triangle t := by
  obtain ⟨x', mx'⟩ := x'
  obtain ⟨y', my'⟩ := y'
  obtain ⟨v', mv'⟩ := v'
  obtain rfl : x' = Φ (x.1, x₂) := hx
  obtain rfl : y' = Φ (y.1, y₂) := hy
  obtain rfl : v' = Φ (v.1, v₂) := hv
  obtain ⟨mx, my, mv⟩ := mem_inter_of_isOverTriangle hr₂
  have hf := isFraming_of_bijOn hb
  have key := triangleOrientationSign_split (sgn := triangleSigns d) (sgn' := triangleSigns (d + 1))
    hs hr hr₂ hr' hI hK hK₂ hK' (h.old.extendsLocally_triple hij hjl)
    (CrossingField.extendsLocally_triple _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (h.isSplitFrame hij hjl) hO hΦ hxO hyO hvO (h.crossingFrame_apply x.2 mx).1
    (h.crossingFrame_apply y.2 my).1
    ((h.crossingFrame_apply v.2 mv).1.trans (by rw [shiftEnd_zero]; rfl)) hG₂ hb₂
    (isTriangleSignSystem_triangleSigns _).isModelSign
    (isTriangleSignSystem_triangleSigns _).isModelSign
    (fun a b c ha hb hc S g hS hg => by
      rw [shiftEnd_zero]
      exact hν a b c ha hb hc S g hS hg) hνk hf
  have E₀ := absoluteRule_triangle_eq (h.old.three hij hjl) hJ (h.old.frame i) (h.old.frame j)
    (h.old.frame l) ⟨j, hij, rfl⟩ ⟨l, hij.trans hjl, rfl⟩ ⟨i, hij, rfl⟩ ⟨l, hjl, rfl⟩
    ⟨i, hij.trans hjl, rfl⟩ ⟨j, hjl, rfl⟩ hK t hr hm hl rfl rfl hf
  have E₁ := absoluteRule_triangle_eq (h.joined.three hij hjl) hJ' (h.frame i) (h.frame j)
    (h.frame l) ⟨j, hij, rfl⟩ ⟨l, hij.trans hjl, rfl⟩ ⟨i, hij, rfl⟩ ⟨l, hjl, rfl⟩
    ⟨i, hij.trans hjl, rfl⟩ ⟨j, hjl, rfl⟩ hK' t' hr' hm' hl' rfl rfl
    (isFraming_liftBorder_triangle _ hb₂ (fun p hp => hs.frameStructure_eq hr hr₂ hr' hI hp)
      hs.potential hf)
  exact E₁.trans (key.trans (congrArg _ E₀.symm))

/-- The points of the strip near its ends and those near the third vertex are near the vertices. -/
theorem exists_forall_stripPoint_mem {W : Set ℂ} (hW : IsOpen W) (hx : -Complex.I ∈ W)
    (hy : (-1 : ℂ) ∈ W) (hv : Complex.I ∈ W) :
    ∃ T : ℝ, 0 < T ∧ ∀ q ∈ strip, (T ≤ |q.2| → stripPoint q ∈ W) ∧
      (q.2 ≤ -T → stripPoint (cornerPoint q) ∈ W) := by
  obtain ⟨R₁, h₁⟩ := StripDisc.exists_forall_stripMap_mem_bot (hW.mem_nhds hx)
  obtain ⟨R₂, h₂⟩ := StripDisc.exists_forall_stripMap_mem_top (hW.mem_nhds hv)
  have hden : (1 : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hc : ContinuousAt HeegaardFloer.stripPoint (0 : ℝ × ℝ) := by
    unfold HeegaardFloer.stripPoint
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using hden
  have h0 : HeegaardFloer.stripPoint 0 = -1 := by
    simp only [HeegaardFloer.stripPoint, Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero,
      mul_zero, add_zero, Complex.exp_zero]
    rw [div_eq_iff hden]
    linear_combination Complex.I_mul_I
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (hW.mem_nhds (h0 ▸ hy)))
  obtain ⟨R₃, h₃⟩ := FarFloer.ContactIndependence.exists_forall_norm_cornerPoint_lt hε
  refine ⟨max (max R₁ R₂) (max R₃ 1), lt_max_of_lt_right (lt_max_of_lt_right one_pos),
    fun q hq => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have hq₁ : R₁ ≤ |q.2| := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have hq₂ : R₂ ≤ |q.2| := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    rw [FloerAnalysis.Orientation.stripPoint_eq_stripMap]
    rcases abs_cases q.2 with ⟨e, -⟩ | ⟨e, -⟩
    · exact h₂ _ (by simpa using hq.1) (by simpa using e ▸ hq₂)
    · exact h₁ _ (by simpa using hq.1) (by simpa using e ▸ hq₁)
  · refine hs ?_
    rw [mem_ball_zero_iff]
    exact h₃ q (ht.trans (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))))

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)

section Split

variable {F : OpenPartialHomeomorph
    (SymmetricProductSpace D.Surface D.d × SymmetricProductSpace AngleTorus 1)
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hval : ∀ q, F q = Θ (sumTuple q.1 (pointDiffeo q.2)))
include h hval

/-- At a tuple of the surface the map of a long neck has a complex linear derivative, or the
structures of families of the neck are `i`. -/
theorem isComplexAt_or {e : C(closedBall (0 : ℂ) 1, AngleTorus)} {G : D.FamilyOn}
    {G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
    (hG : IsNeckFamily S C O t χ c hc hdis β Δ' Θ e G G') {z : ℂ} (hz : z ∈ puncturedTriangle)
    (x : SymmetricProductSpace D.Surface D.d) {p : SymmetricProductSpace AngleTorus 1}
    (hp : pointDiffeo p ∈ crossNbhd 1) :
    IsComplexAt D.d (D.d + 1) F (x, p) ∨
      Scaling.modelMap (G z x) = Scaling.mulI (Fin D.d → ℂ) := by
  by_cases hx : x ∈ outerTuples S.coord (t ^ 5)
  · exact Or.inl (isComplexAt_outer h hval hx hp).2
  · obtain ⟨a, ha, w, hw, rfl⟩ : ∃ a ∈ points x,
        a ∈ (S.coord.coord 0).symm '' closedBall 0 (2 * t ^ 5) := by
      by_contra! h'
      exact hx h'
    exact Or.inr (ContinuousLinearMap.ext ((hG.isNearlySymmetric z hz).2.1 0 ⟨le_rfl, zero_le_one⟩ x
      (S.mem_nearDiagonal x ⟨_, ha, (S.coord.coord 0).map_target (S.target ▸
        closedBall_subset_ball h.two_mul_lt hw)⟩)))

/-- **Along a triangle** of the surface and a map to the torus the derivative is complex linear on
the edges and near the vertices. -/
theorem isComplexAt_edges {i j l : Fin 3} {x y v : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hw : ∀ z, pointDiffeo (w z) ∈ crossNbhd 1) :
    (∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 →
      IsComplexAt D.d (D.d + 1) F (stripForm u p, stripForm w p)) ∧
    ∃ R : ℝ, ∀ q ∈ strip, (R ≤ |q.2| →
        IsComplexAt D.d (D.d + 1) F (stripForm u q, stripForm w q)) ∧
      (q.2 ≤ -R → IsComplexAt D.d (D.d + 1) F
        (stripForm u (cornerPoint q), stripForm w (cornerPoint q))) := by
  have hball (p : ℝ × ℝ) (hp : p ∈ strip) :
      HeegaardFloer.stripMap (p.1 + p.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
    StripDisc.stripMap_mem_closedBall (by simpa using hp.1)
  have key (p : ℝ × ℝ) (hp : p ∈ strip) (hx : stripForm u p ∈ outerTuples S.coord (t ^ 5)) :
      IsComplexAt D.d (D.d + 1) F (stripForm u p, stripForm w p) := by
    refine (isComplexAt_outer h hval hx ?_).2
    rw [stripForm, StripDisc.diskExtension_apply (hball p hp)]
    exact hw _
  have htor {q : SymmetricProductSpace D.Surface D.d} (i : Fin 3)
      (hq : q ∈ torus (range ∘ D.curve i)) : q ∈ outerTuples S.coord (t ^ 5) :=
    S.mem_outerTuples_of_mem_torus h.two_mul_lt hq
  refine ⟨fun p hp h01 => key p hp.1 ?_, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, p ∈ openEdge k := by
      rcases h01 with h0 | h1
      · rcases lt_trichotomy p.2 0 with h' | h' | h'
        · exact ⟨1, h0, h'⟩
        · exact absurd (Prod.ext h0 h') hp.2
        · exact ⟨2, h0, h'⟩
      · exact ⟨0, h1, mem_univ _⟩
    have hm := stripForm_mem_openEdge hW k hk
    fin_cases k
    exacts [htor i hm, htor j hm, htor l hm]
  · obtain ⟨W, hWo, hWe⟩ := isOpen_induced_iff.1
      ((isOpen_outerTuples S.target h.two_mul_lt).preimage u.continuous)
    have hmem (z : closedBall (0 : ℂ) 1) : (z : ℂ) ∈ W ↔ u z ∈ outerTuples S.coord (t ^ 5) :=
      Set.ext_iff.1 hWe z
    obtain ⟨mx, my, mv⟩ := hW.vertices_mem_inter
    have ex := hW.1 ⟨-Complex.I, by simp⟩ rfl
    have ey := hW.2.1 ⟨-1, by simp⟩ rfl
    have ev := hW.2.2.1 ⟨Complex.I, by simp⟩ rfl
    obtain ⟨R, hR, hend⟩ := exists_forall_stripPoint_mem hWo
      ((hmem _).2 (ex.symm ▸ htor i mx.1)) ((hmem _).2 (ey.symm ▸ htor j my.1))
      ((hmem _).2 (ev.symm ▸ htor i mv.1))
    have hstep (p : ℝ × ℝ) (hp : p ∈ strip) (hpW : HeegaardFloer.stripPoint p ∈ W) :
        IsComplexAt D.d (D.d + 1) F (stripForm u p, stripForm w p) := by
      refine key p hp ?_
      rw [stripForm, StripDisc.diskExtension_apply (hball p hp), ← hmem]
      rwa [FloerAnalysis.Orientation.stripPoint_eq_stripMap] at hpW
    exact ⟨R, fun q hq => ⟨fun ht => hstep q hq ((hend q hq).1 ht), fun ht =>
      hstep _ (cornerPoint_mem hq (ht.trans_lt (neg_neg_of_pos hR))).1.1 ((hend q hq).2 ht)⟩⟩

end Split

include h

/-- **The signs of pairs**, for families of a long neck and any order of the tori: a triangle that
is the pair of a regular rigid triangle of the surface and one of the torus has the sign of the
first, up to one sign and the signs of the three corners. -/
theorem exists_absoluteRule_pair [NeZero D.d] [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hT : ∀ i, range (T.circle i) ⊆ crossNbhd 1) (hρ : ρ < 2 * T.radius) {i j l : Fin 3}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p q s : AngleTorus}
    {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hw : ∀ z, w z = pointDiffeo.symm (e z)) (hfac : IsTorusFactor T i j l (pointDiffeo.symm p)
      (pointDiffeo.symm q) (pointDiffeo.symm s) w) :
    ∃ κ : ℤˣ, ∀ {G : D.FamilyOn} {G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn},
      IsNeckFamily S C O t χ c hc hdis β Δ' Θ e G G' →
      ∀ {P : Fin 3 → D.PathOn}
        {P' : Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn} {τ τ' : ℝ},
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k)) →
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ'.nearDiagonal Δ'.metric (P' k)) →
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) τ G →
      IsTriangleFamily (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l) Δ'.marked Δ'.nearDiagonal
        Δ'.metric (P' 0) (P' 1) (P' 2) τ' G' →
      ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
        (x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j)
        (y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator j l)
        (v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i l),
      x'.1 = Θ (sumTuple x.1 p) → y'.1 = Θ (sumTuple y.1 q) → v'.1 = Θ (sumTuple v.1 s) →
      ∀ (t₀ : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) G x y v)
        (t' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve l) G' x' y' v'),
        IsRegularTriangle 3 G (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 t₀.2.1 → IsPairDisc Θ t₀.2.1 e t'.2.1 →
          (absoluteRule _ _).triangle t' =
            κ * factorSign D.d (pointDiffeo.symm p) (pointDiffeo.symm q) (pointDiffeo.symm s)
                (circleTriple T hij hjl hil) (crossingFrame (D.curve i) (D.curve j) x.1).1
                (crossingFrame (D.curve j) (D.curve l) y.1).1
                (crossingFrame (D.curve i) (D.curve l) v.1).1 *
              (absoluteRule _ _).triangle t₀ := by
  obtain ⟨ψ₂, κ, hw₂, hμ₂, hκ⟩ := exists_torusFactor hij hjl hil D.d hfac
  refine ⟨κ, ?_⟩
  rintro G G' hN P P' τ τ' hP hP' hG hG' x y v ⟨x', mx'⟩ ⟨y', my'⟩ ⟨v', mv'⟩ hx' hy' hv' t₀ t' hreg
    hpair
  obtain ⟨F, hsrc, hval, hF, hF', hJF⟩ := exists_pairChart h.contMDiffOn h.contMDiffOn_symm
  have eF (z : SymmetricProductSpace D.Surface D.d) (a : AngleTorus) :
      F (z, pointDiffeo.symm a) = Θ (sumTuple z a) := by rw [hval, pointDiffeo.apply_symm_apply]
  obtain rfl : x' = F (x.1, pointDiffeo.symm p) := hx'.trans (eF _ _).symm
  obtain rfl : y' = F (y.1, pointDiffeo.symm q) := hy'.trans (eF _ _).symm
  obtain rfl : v' = F (v.1, pointDiffeo.symm s) := hv'.trans (eF _ _).symm
  -- chart families along the two triangles and their product
  set T₁ := torusMultiDiagram (by norm_num) T.isTorusSystem
  obtain ⟨Δ₁⟩ := T₁.nonempty_multiAnalyticData
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    compactSpace_symmetricProduct (D.pair 0 1 (by decide))
  have : SecondCountableTopology (SymmetricProductSpace D.Surface D.d) :=
    secondCountableTopology_symmetricProduct (D.pair 0 1 (by decide))
  have : CompactSpace (SymmetricProductSpace AngleTorus 1) :=
    compactSpace_symmetricProduct (T₁.pair 0 1 (by decide))
  have : SecondCountableTopology (SymmetricProductSpace AngleTorus 1) :=
    secondCountableTopology_symmetricProduct (T₁.pair 0 1 (by decide))
  obtain ⟨U, hU, huU, hUF, hJU⟩ := h.exists_product hsrc hpair hρ hN hw hJF
  have htorus := fun i q (hq : q ∈ F.source) => h.apply_pair_mem_torus_iff hsrc hval i hq
  obtain ⟨ρ', ΦA, ΨA, VA, WA, RA, ΦB, ΨB, VB, WB, RB, Ψ, V', W', R', hA, hB, hC, hmem,
    ⟨ξ₁, hξ₁, hz₁⟩, ξ₂, hξ₂, hz₂⟩ := exists_productTriangleCharts (p := 3) (by norm_num)
      ENNReal.ofNat_ne_top hF hF' (htorus i) (htorus j) (htorus l) hreg hfac.isRegularTriangle hU
        huU hUF
  obtain ⟨T₁', T₂', hT₁, hT₂, hTT⟩ := exists_productSections (p := 3) D.d 1 isSpaced_zero
  obtain ⟨ξ, rfl, rfl⟩ := hTT ξ₁ ξ₂
  have hu' (z : closedBall (0 : ℂ) 1) : t'.2.1 z = F (t₀.2.1 z, w z) :=
    (hpair.apply z).trans (by rw [hw, eF])
  have hξ := isTriangleSection_productChart hA.radius_pos hu'
    ((funext (hT₁ ξ).2 : Punctured.rep (T₁' ξ) = _) ▸ hξ₁)
    ((funext (hT₂ ξ).2 : Punctured.rep (T₂' ξ) = _) ▸ hξ₂)
  -- representatives
  obtain ⟨-, hr₁, hl₁, hb₁⟩ := isOverTriangle_of_moduli Δ hij hjl hil (hP 0) (hP 1) (hP 2) hG t₀.2.2
    hA (by norm_num) ENNReal.ofNat_ne_top hξ₁
  have hcs := Δ₁.isNearlySymmetricPathFor_complexStructurePath
  have hK₂ := Δ₁.isTriangleFamily_complexStructure i j l
  obtain ⟨hW₂, -, -⟩ := id hw₂
  obtain ⟨-, hr₂, hl₂, hb₂⟩ := isOverTriangle_of_moduli Δ₁ hij hjl hil hcs hcs hcs hK₂
    (x := ⟨_, hW₂.vertices_mem_inter.1⟩) (y := ⟨_, hW₂.vertices_mem_inter.2.1⟩)
    (v := ⟨_, hW₂.vertices_mem_inter.2.2⟩) hw₂ hB (by norm_num) ENNReal.ofNat_ne_top hξ₂
  obtain ⟨g', hr', hl', -⟩ := isOverTriangle_of_moduli Δ' hij hjl hil (hP' 0) (hP' 1) (hP' 2) hG'
    t'.2.2 hC (by norm_num) ENNReal.ofNat_ne_top hξ
  -- the pair is split
  have hI : IsComplexFamily (fun _ => complexStructure (d := 1)
      (SymmetricProductSpace AngleTorus 1)) := fun _ _ _ _ => rfl
  obtain ⟨_, hcA⟩ := hasFamilyCoefficients Δ hij hjl hG _ _ _ _ _ _ _ _ _ hA
  obtain ⟨_, hcB⟩ := hasFamilyCoefficients Δ₁ hij hjl hK₂ _ _ _ _ _ _ _ _ _ hB
  have e₁ : Punctured.rep (T₁' ξ) = fun a => (lastSplitting D.d).fst (Punctured.rep ξ a) :=
    funext (hT₁ ξ).2
  have e₂ : Punctured.rep (T₂' ξ) = fun a => (lastSplitting D.d).snd (Punctured.rep ξ a) :=
    funext fun a => ((hT₂ ξ).2 a).trans (rightVec_eq_snd _)
  have hpA (a : ℝ × ℝ) (ha : a ∈ triangleStrip) :
      ΦA (a, (lastSplitting D.d).fst (Punctured.rep ξ a)) = stripForm t₀.2.1 a :=
    ((hξ₁.2 a ha).trans (by rw [e₁])).symm
  have hpB (a : ℝ × ℝ) (ha : a ∈ triangleStrip) :
      ΦB (a, (lastSplitting D.d).snd (Punctured.rep ξ a)) = stripForm w a :=
    ((hξ₂.2 a ha).trans (by rw [e₂])).symm
  have hcross (z : closedBall (0 : ℂ) 1) : pointDiffeo (w z) ∈ crossNbhd 1 := by
    rw [hw, pointDiffeo.apply_symm_apply]
    exact h.mem_crossNbhd (hpair.mem_source z)
  obtain ⟨hW, -, -⟩ := id t₀.2.2
  obtain ⟨hedge, R, hR⟩ := isComplexAt_edges h hval hW hcross
  let L : EndomorphismFamily 𝓘(ℝ, Fin (D.d + 1) → ℂ)
    (SymmetricProductSpace (ModelSurface c) (D.d + 1)) := G'
  have hs : IsSplitTriangle (lastSplitting D.d) F (triangleRep ΦA G (Punctured.rep (T₁' ξ))) G
      (triangleRep ΦB (fun _ => complexStructure _) (Punctured.rep (T₂' ξ)))
      (triangleRep (productChart F ΦA ΦB) L (Punctured.rep ξ)) L := by
    rw [e₁, e₂]
    refine isSplitTriangle_productChart hF hF' hA hB hC hI hUF hJU hmem hcA hcB g'.1.2.1
      (fun a ha => ?_) (fun a ha => ?_) (fun a ha h01 => ?_)
      ⟨max R 1, fun a ha => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · obtain ⟨r, hr, hle⟩ := hξ.1
      exact mem_ball_zero_iff.2 ((hle a ha).trans_lt hr)
    · have hz := trianglePoint_mem ha
      refine isComplexAt_or h hval hN (z := stripPoint a)
        (by rwa [FloerAnalysis.Orientation.stripPoint_eq_stripMap]) _ ?_
      rw [hpB a ha, show stripForm w a = w ⟨_, hz.1⟩ from StripDisc.diskExtension_apply hz.1]
      exact hcross _
    · rw [hpA a ha, hpB a ha]
      exact hedge a ha h01
    · have ha' : a ∈ triangleStrip := ⟨ha, fun h0 => by
        rw [h0] at h'
        simp at h'
        linarith [h'.2]⟩
      rw [hpA a ha', hpB a ha']
      exact (hR a ha).1 ((le_max_left _ _).trans h')
    · have ha' :=
        (cornerPoint_mem ha (h'.trans_lt (neg_neg_of_pos (lt_max_of_lt_right one_pos)))).1
      rw [hpA _ ha', hpB _ ha']
      exact (hR a ha).2 (h'.trans (neg_le_neg (le_max_left _ _)))
  -- the signs
  have hC₀ := areCrossing_curve D
  have hC₂ := areCrossing_curve T₁
  have hN' := areJoined_neck_comp h hval hT (injective_three hij hjl hil)
  obtain ⟨G₂, hG₂, hν⟩ := hκ _ hr₂ hl₂ fun a ha => map_triangleRep hξ₂ ha
  have hm' := fun a (ha : a ∈ triangleStrip) => map_triangleRep (K := L) hξ ha
  obtain ⟨mx, my, mv⟩ := hW₂.vertices_mem_inter
  have hsx {z : SymmetricProductSpace D.Surface D.d} {a : AngleTorus} {i : Fin 3}
      (hz : z ∈ torus (range ∘ D.curve i))
      (ha : pointDiffeo.symm a ∈ torus (range ∘ fun _ : Fin 1 => T.circle i)) :
      (z, pointDiffeo.symm a) ∈ F.source := by
    have ha' := mem_torus_iff_pointDiffeo.1 ha
    rw [pointDiffeo.apply_symm_apply] at ha'
    refine (hsrc _).2 ?_
    rw [pointDiffeo.apply_symm_apply]
    exact (h.apply_of_mem_torus hz (hT i ha')).1
  refine (hN'.absoluteRule_triangle_split (i := 0) (j := 1) (l := 2) (by decide) (by decide)
    (isTamedPath_of_isPath (A := Δ.pairData i j hij) (hP 0))
    (isTamedPath_of_isPath (A := Δ'.pairData i j hij) (hP' 0))
    (isTamedTriangleFamily_of_isTriangleFamily (hC₀.isSmoothFamily i).1 (hC₀.isSmoothFamily j).1
      (hC₀.isSmoothFamily l).1 (hC₀.isSmoothFamily i).2 (hC₀.isSmoothFamily j).2
      (hC₀.isSmoothFamily l).2 hG) hI
    (isTamedTriangleFamily_of_isTriangleFamily (hC₂.isSmoothFamily i).1 (hC₂.isSmoothFamily j).1
      (hC₂.isSmoothFamily l).1 (hC₂.isSmoothFamily i).2 (hC₂.isSmoothFamily j).2
      (hC₂.isSmoothFamily l).2 hK₂)
    (isTamedTriangleFamily_of_isTriangleFamily (hN'.joined.isSmoothFamily 0).1
      (hN'.joined.isSmoothFamily 1).1 (hN'.joined.isSmoothFamily 2).1
      (hN'.joined.isSmoothFamily 0).2 (hN'.joined.isSmoothFamily 1).2
      (hN'.joined.isSmoothFamily 2).2 hG')
    rfl rfl rfl t₀ t' hr₁ (fun a ha => map_triangleRep hξ₁ ha) hl₁ hr₂ hr'
    hm' hl' hs F.open_source hF (hsx x.2.1 mx.1) (hsx y.2.1 my.1) (hsx v.2.1 mv.1) hG₂
    (hb₂ hμ₂ hz₂) (hb₁ t₀.1.2 hz₁)
    (ν := fun a b c => ((κ * factorSign D.d (pointDiffeo.symm p) (pointDiffeo.symm q)
      (pointDiffeo.symm s) (circleTriple T hij hjl hil) a b c : ℤˣ) : ℤ))
    (fun a b c ha hb hc S g hS hg => (hν a b c ha hb hc S g hS hg).trans (by push_cast; rfl))
    fun a b c k hc => by rw [factorSign_shiftEnd mv a b hc k]).trans (by push_cast; rfl)

end RefinedNotions.SignedNecks

end
