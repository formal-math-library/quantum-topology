/-
Regular families near a long neck with the vertices permuted.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.RegularNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.TurnedPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReversedNecks

/-!
# Regular families near a long neck in the cyclic orders

For regular paths near those of a long neck, or the reversed ones, there are regular families for
the three families of circles in the cyclic orders as well.  Up to one sign and those of the corners
they have the signed numbers of triangles of a regular family of the surface in the same order.

## Main results

* `RefinedNotions.SignedNaturality.exists_unit_eventually_exists_isRegularFamily_turned`: **the
  families in the order that begins with the third family**.
* `RefinedNotions.SignedNaturality.exists_unit_eventually_exists_isRegularFamily_turned_twice`: **those
  in the order that begins with the second family**.
-/

open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open RefinedNotions.SignedNecks
open FloerTheory.TorusTwist (pointDiffeo)
open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))} {N : ℕ}

/-- **Classes of index zero at selected generators** have bounded multiplicities when none is
negative. -/
theorem multiplicity_le_of_hasLowTriangleBound (Δ : MultiAnalyticData D)
    (hN : HasLowTriangleBound D V N) {g : D.Generator 0 1 × D.Generator 1 2 × D.Generator 0 2}
    (hg : g ∈ V 0 1 ×ˢ V 1 2 ×ˢ V 0 2) {ψ : D.TriClass g.1 g.2.1 g.2.2}
    (hψ : IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) ψ 0)
    (h0 : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) {z : D.Surface}
    (hz : z ∈ Δ.marked) {k : ℤ} (hk : IsTriangleMultiplicity z ψ k) : k ≤ (N : ℤ) := by
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  have hoff {a : D.Surface} (ha : a ∈ Δ.marked) := D.notMem_circle (Δ.marked_finite_and_off.2 a ha)
  rw [isTriangleMultiplicity_unique (fun k => ⟨hoff hz 0 k, hoff hz 1 k, hoff hz 2 k⟩) hk
    (hf z (hoff hz 0) (hoff hz 1) (hoff hz 2)), ← add_zero (f z)]
  refine hN _ hg.1 _ hg.2.1 _ hg.2.2 ψ f 0 0 hf hψ (by simp) (fun a ha => ?_) z
    (Δ.marked_finite_and_off.2 z hz)
  obtain ⟨w, hw, hwa⟩ := Δ.meetsEveryRegion a ha
  rw [add_zero, ← eq_of_mem_connectedComponentIn hf hwa]
  exact h0 w hw _ (hf w (hoff hw 0) (hoff hw 1) (hoff hw 2))

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hs : HasSplitTriangles S hc hdis K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.IsThinTriple) (hk : D.k = 1) (hρ : ρ < 2 * T.radius)
  (hN : HasLowTriangleBound D V N)
  (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
  [Fact (1 ≤ (3 : ℝ≥0∞))] {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
  (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2))

include h hs hT hk hρ

/-- **The signed numbers of triangles of a long neck** when the signs of its rigid pairs with the
triangle `e` of the torus are multiplied. -/
theorem mul_triangles_eq_of_pairs {W : C(D.Surface, Circle)}
    {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)}
    (hW : ∀ x ∈ circleUnion D, W' (oldMap c x) = W x)
    (hW' : ∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1)
    {A : Set (Fin D.d → Circle → D.Surface)}
    {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
      (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)}
    (hA : ∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A')
    {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (he : T.triangles (AngleTorus.proj (-(π / 2 : ℝ))) q r = {e}) {x : D.Generator 0 1}
    (hx : x ∈ V 0 1) {y : D.Generator 1 2} (hy : y ∈ V 1 2) {v : D.Generator 0 2} (hv : v ∈ V 0 2)
    {a a' k : ℤˣ} (hsign : ∀ (s : Weighted.Triangle (D.curve 0) (D.curve 1) (D.curve 2) K x y v)
      (s' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) K'
        (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
        (overGenerator hc hdis T.isTorusSystem y hq) (overGenerator hc hdis T.isTorusSystem v hr)),
      IsRigidPair S C O t χ c hc hdis β Δ' Θ e s s' →
        a' * (absoluteRule _ _).triangle s' = k * (a * (absoluteRule _ _).triangle s))
    (m : Fin D.k) :
    a' * ((absoluteRule _ _).twist (classTwist W' A')).triangles
        (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m K'
        (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
        (overGenerator hc hdis T.isTorusSystem y hq) (overGenerator hc hdis T.isTorusSystem v hr) =
      k * (a * ((absoluteRule _ _).twist (classTwist W A)).triangles m K x y v) := by
  have hi := (hT.triangles_eq hq hr).2
  have hem : e ∈ T.triangles _ q r := he ▸ mem_singleton e
  obtain ⟨hreg, τ, hτ, hK⟩ := S.regular_family
  obtain ⟨τ', hτ', hK'⟩ := h.family
  have hunit (z z' : ℤ) : (a' : ℤ) * z' = k * (a * z) ↔ z' = ↑(a' * k * a) * z := by
    rcases Int.units_eq_one_or a' with rfl | rfl <;> simp [mul_assoc, neg_eq_iff_eq_neg]
  refine (hunit _ _).2 (triangles_eq_mul_of_pairs h hs hT.hasOldTriangles hk hρ.le
    hT.range_circle_subset hx hy hv hT.crossing_mem hq hr hi he (fun s s' hss =>
      twist_triangle_eq_of_pair h hW hW' hA hss ((hunit _ _).1 (hsign s s' ?_))) m)
  exact ⟨h.isNeckFamily ⟨⟨_, q, r, hi.le, hem.1⟩, hem.2⟩,
    ⟨![J 0 1, J 1 2, J 0 2], fun k => by
      fin_cases k <;> exact (S.regular_path _ _ (by decide)).path, τ, hτ, hK⟩,
    ⟨![J' 0 1, J' 1 2, J' 0 2], fun k => by fin_cases k <;> exact h.path _ _ (by decide), τ', hτ',
      hK'⟩, hreg _ _ _ s.1.1 s.2.1 s.2.2, h.isRegularTriangle_of_mem_flatCorners hs
      hT.hasRegularTriangles hT.range_circle_subset hT.hasOldTriangles hk hρ
      ⟨x, hx, y, hy, v, hv, _, q, r, hT.crossing_mem, hq, hr, hi, rfl⟩ s'.1.2 s'.2.2, hss⟩

include hd hN hV

/-- **Regular families near a long neck in the order that begins with the third family**, for
regular paths near the reversed ones of the neck at this family. -/
theorem exists_unit_eventually_exists_isRegularFamily_turned :
    ∃ (κ : ℤˣ) (G : D.FamilyOn), Δ.IsRegularFamily 3 (trianglePaths 2 1 (fun s => J 0 2 (1 - s))
      (J 0 1) fun s => J 1 2 (1 - s)) 2 0 1 G ∧ ∀ (W : C(D.Surface, Circle))
      (W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle))
      (A : Set (Fin D.d → Circle → D.Surface))
      (A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
        (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)),
      (∀ x ∈ circleUnion D, W' (oldMap c x) = W x) →
      (∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1) →
      (∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A') →
      ∀ F : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn → Prop,
      (∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1),
        Δ'.IsRegularPath 3 0 1 (by decide) P → F P) →
      ∀ᶠ P in nearPaths Δ' (i := 2) (j := 0) (by decide) (fun s => J' 0 2 (1 - s)) ×ˢ
          nearPaths Δ' (i := 2) (j := 1) (by decide) (fun s => J' 1 2 (1 - s)),
        Δ'.IsRegularPath 3 2 0 (by decide) P.1 → Δ'.IsRegularPath 3 2 1 (by decide) P.2 →
        ∃ P₀ L, Δ'.IsRegularPath 3 0 1 (by decide) P₀ ∧ F P₀ ∧
          Δ'.IsRegularFamily 3 (trianglePaths 2 1 P.1 P₀ P.2) 2 0 1 L ∧
          ∀ x ∈ V 0 1, ∀ y ∈ V 1 2, ∀ v ∈ V 0 2, ∀ m : Fin D.k,
            ((absoluteRule _ _).twist (classTwist W' A')).triangles
                (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L
                (overGenerator hc hdis T.isTorusSystem (swapGenerator v) hr.symm)
                (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
                (overGenerator hc hdis T.isTorusSystem (swapGenerator y) hq.symm) =
              κ * (neckSign T r (swapGenerator v) *
                (neckSign T (AngleTorus.proj (-(π / 2 : ℝ))) x *
                  paritySign (crossAngle T 2 0 r) (crossingFrame (D.curve 0) (D.curve 1) x.1).1) *
                neckSign T q (swapGenerator y)) *
                ((absoluteRule _ _).twist (classTwist W A)).triangles m G (swapGenerator v) x
                  (swapGenerator y) := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Subsingleton (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).k) :=
    (congrArg (fun k => Subsingleton (Fin k)) hk).mpr inferInstance
  have m₀ : Fin D.k := Fin.cast hk.symm 0
  obtain ⟨e, he⟩ := ncard_eq_one.1 (hT.triangles_eq hq hr).1
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨ε, ε', hε⟩ := exists_areTurnSigns Δ (areCrossing_curve_triple h01 h12 h02)
    (areCrossing_curve_triple h02.symm h01 h12.symm) h01 h12 h02
  obtain ⟨η, η', hη⟩ := exists_areTurnSigns Δ' (areCrossing_curve_triple h01 h12 h02)
    (areCrossing_curve_triple h02.symm h01 h12.symm) h01 h12 h02
  obtain ⟨κ, hκ⟩ := exists_isRigidPair_sign_turn h hρ hT.range_circle_subset h01 h12 h02
    hT.crossing_mem hq hr
    (w := ⟨fun z => pointDiffeo.symm (e z), pointDiffeo.symm.continuous.comp e.continuous⟩)
    (fun _ => rfl) (isTorusFactor hT (he ▸ mem_singleton e) fun _ => rfl) hε hη
  obtain ⟨G, hG, hcount⟩ := hε.exists_isRegularFamily Δ h01 h12 h02 m₀ (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top (S.regular_path 0 1 (by decide)).path (S.regular_path 1 2 (by decide)).path
    (S.regular_path 0 2 (by decide)).path
    (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top (S.regular_path 0 1 (by decide)))
    (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top (S.regular_path 1 2 (by decide)))
    (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top (S.regular_path 0 2 (by decide)))
    (E := V 0 1 ×ˢ V 1 2 ×ˢ V 0 2) (fun _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩)
    (fun c hc ψ hψ _ h0 z hz k hk => multiplicity_le_of_hasLowTriangleBound Δ hN hc hψ h0 hz hk)
    S.regular_family
  refine ⟨κ, G, hG, fun W W' A A' hW hW' hA F hF => ?_⟩
  have hrev := (tendsto_fst (f := nearPaths Δ' h01 (J' 0 1))
    (g := nearPaths Δ' h02.symm (fun s => J' 0 2 (1 - s)) ×ˢ
      nearPaths Δ' h12.symm fun s => J' 1 2 (1 - s))).prodMk
    (((tendsto_reverse_nearPaths Δ' h12 (J' 1 2)).comp (tendsto_snd.comp tendsto_snd)).prodMk
      ((tendsto_reverse_nearPaths Δ' h02 (J' 0 2)).comp (tendsto_fst.comp tendsto_snd)))
  obtain ⟨P₀, hP₀, hF₀, hnear⟩ := ((frequently_isRegularPath Δ' h01
    (h.path 0 1 (by decide))).and_eventually (hF.and (hrev.eventually
      (eventually_exists_triangles_eq h hs hd hT.hasSimpleDiscs hT.hasRegularTriangles
        hT.range_circle_subset hT.hasOldTriangles hT.hasOldDiscs hk hρ hN hT.neg_one_le_discIndex hV
        (classTwist W' A'))).curry)).exists
  filter_upwards [hnear] with P hP hP₁ hP₂
  have h₁ := isNearlySymmetricPathFor_reverse Δ' hP₁.path
  have h₂ := isNearlySymmetricPathFor_reverse Δ' hP₂.path
  obtain ⟨L', hL', hcount'⟩ := hP _ (holdsForGenericTriangleFamily_isRegularFamily (p := 3)
    (J := trianglePaths 0 2 P₀ (fun s => P.2 (1 - s)) fun s => P.1 (1 - s)) h01 h12 h02
    (by norm_num) ENNReal.ofNat_ne_top hP₀.path h₂ h₁)
  obtain ⟨L, hL, hturn⟩ := hη.exists_isRegularFamily Δ' h01 h12 h02 m₀ (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top hP₀.path h₂ h₁
    (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top hP₀)
    (hasPositiveIndexOn_reverse h12.symm
      (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top hP₂))
    (hasPositiveIndexOn_reverse h02.symm
      (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top hP₁))
    (E := flatCorners V c hc hdis T) (fun _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩)
    (fun c hc ψ hψ _ h0 z hz k hk' => MarkedCircles.HasOldTriangles.multiplicity_le
      hT.hasOldTriangles hk Δ hN Δ' hc hψ h0 hz hk')
    hL'
  refine ⟨P₀, L, hP₀, hF₀ hP₀, ?_, fun x hx y hy v hv m => ?_⟩
  · simpa [MultiAnalyticData.IsRegularFamily, trianglePaths, turnPaths] using hL
  · obtain rfl : m = m₀ := Subsingleton.elim _ _
    have hc : (_, _, _) ∈ flatCorners V c hc hdis T := ⟨x, hx, y, hy, v, hv, _, q, r,
      hT.crossing_mem, hq, hr, (hT.triangles_eq hq hr).2, rfl⟩
    have h₁ := hturn W' A' _ hc
    have h₂ := hcount' _ hc m
    have h₃ := mul_triangles_eq_of_pairs h hs hT hk hρ hq hr hW hW' hA he hx hy hv
      (a := ε v.1 * ε' y.1) (fun s s' hss => hκ hss) m
    exact h₁.trans ((congrArg _ h₂).trans (h₃.trans
      (congrArg _ (hcount W A (x, y, v) ⟨hx, hy, hv⟩).symm)))

/-- **Regular families near a long neck in the order that begins with the second family**, for
regular paths near the second one of the neck and the reversed first one. -/
theorem exists_unit_eventually_exists_isRegularFamily_turned_twice :
    ∃ (κ : ℤˣ) (G : D.FamilyOn), Δ.IsRegularFamily 3 (trianglePaths 1 0 (J 1 2)
      (fun s => J 0 2 (1 - s)) fun s => J 0 1 (1 - s)) 1 2 0 G ∧ ∀ (W : C(D.Surface, Circle))
      (W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle))
      (A : Set (Fin D.d → Circle → D.Surface))
      (A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
        (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)),
      (∀ x ∈ circleUnion D, W' (oldMap c x) = W x) →
      (∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1) →
      (∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A') →
      ∀ F : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn → Prop,
      (∀ᶠ P in nearPaths Δ' (i := 2) (j := 0) (by decide) (fun s => J' 0 2 (1 - s)),
        Δ'.IsRegularPath 3 2 0 (by decide) P → F P) →
      ∀ᶠ P in nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
          nearPaths Δ' (i := 1) (j := 0) (by decide) (fun s => J' 0 1 (1 - s)),
        Δ'.IsRegularPath 3 1 2 (by decide) P.1 → Δ'.IsRegularPath 3 1 0 (by decide) P.2 →
        ∃ P₀ L, Δ'.IsRegularPath 3 2 0 (by decide) P₀ ∧ F P₀ ∧
          Δ'.IsRegularFamily 3 (trianglePaths 1 0 P.1 P₀ P.2) 1 2 0 L ∧
          ∀ x ∈ V 0 1, ∀ y ∈ V 1 2, ∀ v ∈ V 0 2, ∀ m : Fin D.k,
            ((absoluteRule _ _).twist (classTwist W' A')).triangles
                (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L
                (overGenerator hc hdis T.isTorusSystem y hq)
                (overGenerator hc hdis T.isTorusSystem (swapGenerator v) hr.symm)
                (overGenerator hc hdis T.isTorusSystem (swapGenerator x) hT.crossing_mem.symm) =
              κ * (neckSign T q y *
                (neckSign T r (swapGenerator v) * paritySign (crossAngle T 1 2 q)
                  (crossingFrame (D.curve 2) (D.curve 0) (swapGenerator v).1).1) *
                neckSign T (AngleTorus.proj (-(π / 2 : ℝ))) (swapGenerator x)) *
                ((absoluteRule _ _).twist (classTwist W A)).triangles m G y (swapGenerator v)
                  (swapGenerator x) := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Subsingleton (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).k) :=
    (congrArg (fun k => Subsingleton (Fin k)) hk).mpr inferInstance
  have m₀ : Fin D.k := Fin.cast hk.symm 0
  obtain ⟨e, he⟩ := ncard_eq_one.1 (hT.triangles_eq hq hr).1
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨ε, ε', hε⟩ := exists_areTurnSigns Δ (areCrossing_curve_triple h01 h12 h02)
    (areCrossing_curve_triple h02.symm h01 h12.symm) h01 h12 h02
  obtain ⟨δ, δ', hδ⟩ := exists_areTurnSigns Δ (areCrossing_curve_triple h02.symm h01 h12.symm)
    (areCrossing_curve_triple h12 h02.symm h01.symm) h02.symm h01 h12.symm
  obtain ⟨η, η', hη⟩ := exists_areTurnSigns Δ' (areCrossing_curve_triple h01 h12 h02)
    (areCrossing_curve_triple h02.symm h01 h12.symm) h01 h12 h02
  obtain ⟨ζ, ζ', hζ⟩ := exists_areTurnSigns Δ' (areCrossing_curve_triple h02.symm h01 h12.symm)
    (areCrossing_curve_triple h12 h02.symm h01.symm) h02.symm h01 h12.symm
  obtain ⟨κ, hκ⟩ := exists_isRigidPair_sign_turn_twice h hρ hT.range_circle_subset h01 h12 h02
    hT.crossing_mem hq hr
    (w := ⟨fun z => pointDiffeo.symm (e z), pointDiffeo.symm.continuous.comp e.continuous⟩)
    (fun _ => rfl) (isTorusFactor hT (he ▸ mem_singleton e) fun _ => rfl) hε hη hδ hζ
  obtain ⟨G, hG, hcount⟩ := hε.exists_isRegularFamily_twice Δ h01 h12 h02 m₀ (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top (S.regular_path 0 1 (by decide)).path (S.regular_path 1 2 (by decide)).path
    (S.regular_path 0 2 (by decide)).path
    (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top (S.regular_path 0 1 (by decide)))
    (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top (S.regular_path 1 2 (by decide)))
    (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top (S.regular_path 0 2 (by decide)))
    (E := V 0 1 ×ˢ V 1 2 ×ˢ V 0 2) (fun _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩)
    (fun c hc ψ hψ _ h0 z hz k hk => multiplicity_le_of_hasLowTriangleBound Δ hN hc hψ h0 hz hk)
    S.regular_family hδ
  refine ⟨κ, G, by simpa [MultiAnalyticData.IsRegularFamily, trianglePaths, turnPaths] using hG,
    fun W W' A A' hW hW' hA F hF => ?_⟩
  have hrev := ((tendsto_reverse_nearPaths Δ' h01 (J' 0 1)).comp (tendsto_snd.comp (tendsto_snd
    (f := nearPaths Δ' h02.symm fun s => J' 0 2 (1 - s)) (g := nearPaths Δ' h12 (J' 1 2) ×ˢ
      nearPaths Δ' h01.symm fun s => J' 0 1 (1 - s))))).prodMk
    ((tendsto_fst.comp tendsto_snd).prodMk ((tendsto_reverse_nearPaths Δ' h02 (J' 0 2)).comp
      tendsto_fst))
  obtain ⟨P₀, hP₀, hF₀, hnear⟩ := ((frequently_isRegularPath Δ' h02.symm
    (isNearlySymmetricPathFor_reverse Δ' (h.path 0 2 (by decide)))).and_eventually (hF.and
      (hrev.eventually (eventually_exists_triangles_eq h hs hd hT.hasSimpleDiscs
        hT.hasRegularTriangles hT.range_circle_subset hT.hasOldTriangles hT.hasOldDiscs hk hρ hN
        hT.neg_one_le_discIndex hV (classTwist W' A'))).curry)).exists
  filter_upwards [hnear] with P hP hP₁ hP₂
  have h₁ := isNearlySymmetricPathFor_reverse Δ' hP₀.path
  have h₂ := isNearlySymmetricPathFor_reverse Δ' hP₂.path
  obtain ⟨L', hL', hcount'⟩ := hP _ (holdsForGenericTriangleFamily_isRegularFamily (p := 3)
    (J := trianglePaths 0 2 (fun s => P.2 (1 - s)) P.1 fun s => P₀ (1 - s)) h01 h12 h02
    (by norm_num) ENNReal.ofNat_ne_top h₂ hP₁.path h₁)
  obtain ⟨L, hL, hturn⟩ := hη.exists_isRegularFamily_twice Δ' h01 h12 h02 m₀ (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top h₂ hP₁.path h₁
    (hasPositiveIndexOn_reverse h01.symm
      (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top hP₂))
    (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top hP₁)
    (hasPositiveIndexOn_reverse h02.symm
      (hasPositiveIndexOn_univ (by norm_num) ENNReal.ofNat_ne_top hP₀))
    (E := flatCorners V c hc hdis T) (fun _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩)
    (fun c hc ψ hψ _ h0 z hz k hk' => MarkedCircles.HasOldTriangles.multiplicity_le
      hT.hasOldTriangles hk Δ hN Δ' hc hψ h0 hz hk') hL' hζ
  refine ⟨P₀, L, hP₀, hF₀ hP₀, ?_, fun x hx y hy v hv m => ?_⟩
  · simpa [MultiAnalyticData.IsRegularFamily, trianglePaths, turnPaths] using hL
  · obtain rfl : m = m₀ := Subsingleton.elim _ _
    have hc : (_, _, _) ∈ flatCorners V c hc hdis T := ⟨x, hx, y, hy, v, hv, _, q, r,
      hT.crossing_mem, hq, hr, (hT.triangles_eq hq hr).2, rfl⟩
    have h₁ := hturn W' A' _ hc
    have h₂ := hcount' _ hc m
    have h₃ := mul_triangles_eq_of_pairs h hs hT hk hρ hq hr hW hW' hA he hx hy hv
      (a := δ y.1 * δ' x.1 * (ε v.1 * ε' y.1)) (fun s s' hss => hκ hss) m
    exact h₁.trans ((congrArg _ h₂).trans (h₃.trans
      (congrArg _ (hcount W A (x, y, v) ⟨hx, hy, hv⟩).symm)))

end RefinedNotions.SignedNaturality
