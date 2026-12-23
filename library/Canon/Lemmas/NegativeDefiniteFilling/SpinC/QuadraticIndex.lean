/-
The index of the classes of triangles of a pointed triple is quadratic along translates.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.SectionShift
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.SelfIncidenceShift
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TransverseTriple
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TriangleFieldWinding

/-!
# The quadratic index

On a pointed triple the number `μ - 2 n_z` of a translate of a class of triangles by a triply
periodic domain exceeds that of the class by a value additive in the domain plus its square.  The
index is the winding of the self-incidence along a transverse field plus that of the field, with
counts at the vertices that the translate keeps.  The first changes by the values at points near
the first vertex, a linear function of the jumps and the square, the second by a quarter of the
values at the zeros of a quartic section and a linear function of the jumps; the multiples of the
surface cancel against those in `2 n_z`, as the zeros number four times the Euler characteristic.

## Main results

* `FloerAnalysis.exists_triangle_data`: the invariants of one triangle.
* `FloerAnalysis.IsPointedTriple.hasQuadraticIndex`: the index is quadratic.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  SymmetricProductSpace

noncomputable section

namespace FloerAnalysis

open IND TransverseField

section Data

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {V : S → ℂ}

/-- A triangle has windings off the circles that are the multiplicities of its class, and an index
made of the windings of its self-incidence and of the field and of the counts at its vertices. -/
theorem exists_triangle_data (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c) (hV : IsContinuousField V)
    (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0)
    (hVc : ∀ k t, (conj (velocity (c k) t) * V (c k t)).im ≠ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {px py pv : Fin d → S} (hpx : mk px = x) (hpy : mk py = y) (hpv : mk pv = v) :
    ∃ (n : S → ℤ) (μ : ℤ) (FR FH : ℂ → ℂ) (sH : Chart S → ℂ → ℂ) (nR nH : ℤ),
      (∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
        HasWindingAt w u (n w)) ∧
      (∀ p ∈ offTriple a b c, ∀ m, IsTriangleMultiplicity p
        (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
          (torus (range ∘ c)) x y v) m → m = n p) ∧
      (∀ m, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c)
        (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
          (torus (range ∘ c)) x y v) m → m = μ) ∧
      IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
        (fun φ z => selfIncidence V φ.1 (diskExtension u z)) FR ∧ HasWinding FR nR ∧
      (∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
        ContinuousWithinAt (sH φ) (closedBall 0 1) e ∧ sH φ e ≠ 0) ∧
      (∀ φ ψ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
        e ∈ pointsIn (diskExtension u) ψ → sH φ e = sH ψ e *
          pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u e)) ∧
      (∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
        FH e = sH φ e * fieldProd V φ.1 (diskExtension u e)) ∧ HasWinding FH nH ∧
      μ = nR + nH + ∑ k, Index.turnTerm a c V (pv k) - ∑ k, Index.turnTerm a b V (px k) -
        ∑ k, Index.turnTerm b c V (py k) := by
  classical
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨μ, hμ, -⟩ := Polygon.exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac (ContinuousMap.HomotopicWith.refl u hu)
  obtain ⟨FR, FH, sH, nR, nH, hFR, hnR, hH, hHg, hFH, hnH, e⟩ :=
    exists_triangle_windings ha hb hc hab hbc hac hV hVa hVb hVc hu hμ hpx hpy hpv
  have hsets : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      (∀ k, w ∉ range (a k)) ∧ (∀ k, w ∉ range (b k)) ∧ ∀ k, w ∉ range (c k) :=
    fun w h₁ h₂ h₃ => ⟨fun k ⟨t, h⟩ => h₁ k t h, fun k ⟨t, h⟩ => h₂ k t h,
      fun k ⟨t, h⟩ => h₃ k t h⟩
  set n : S → ℤ := fun w => if h : ∃ m, HasWindingAt w u m then h.choose else 0 with hn
  have hnw : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      HasWindingAt w u (n w) := fun w h₁ h₂ h₃ => by
    obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ c) h₁ h₂ h₃ (Quot.mk _ ⟨u, hu⟩)
    have hex : ∃ m, HasWindingAt w u m :=
      ⟨m, (isTriangleMultiplicity_mk_iff h₁ h₂ h₃ hu).1 hm⟩
    simp only [hn, dif_pos hex]
    exact hex.choose_spec
  refine ⟨n, μ, FR, FH, sH, nR, nH, fun w h₁ h₂ h₃ => ?_, fun p hp m hm => ?_, fun m hm => ?_,
    hFR, hnR, hH, hHg, hFH, hnH, e⟩
  · obtain ⟨g₁, g₂, g₃⟩ := hsets w h₁ h₂ h₃
    exact hnw w g₁ g₂ g₃
  · simp only [offTriple, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists] at hp
    exact ((isTriangleMultiplicity_mk_iff (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      hp.1.1 hp.1.2 hp.2 hu).1 hm).unique SymmetricProductSpace.isQuotientMap_mk.surjective
        (hnw p hp.1.1 hp.1.2 hp.2)
  · exact (Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac
      (Quot.mk _ ⟨u, hu⟩)).unique hm ⟨u, hu, rfl, hμ⟩

end Data

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {z : S}

/-- **The index is quadratic along translates** in a pointed triple of genus at least two. -/
theorem IsPointedTriple.hasQuadraticIndex (hd : 2 ≤ d) (h : IsPointedTriple a b c z) :
    HasQuadraticIndex a b c z x y v := by
  classical
  have hcompact : CompactSpace S := h.1.compactSpace
  have hconn : ConnectedSpace S := h.1.connectedSpace
  have ha : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1
  have hc : IsCurveFamily c :=
    Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1
  have hcross : ∀ {g g' : Fin d → Circle → S}, IsTransversePair g g' → Crosses g g' :=
    fun hg i j s t e h0 => hg i j s t e (by simp [crossingSign, h0])
  have hab := hcross h.2.2.2.2.1
  have hac := hcross h.2.2.2.2.2.1
  have hbc := hcross h.2.2.2.2.2.2.1
  have htriple : ∀ i j k r s t, a i r = b j s → b j s ≠ c k t := fun i j k r s t e e' =>
    (Set.ext_iff.1 h.2.2.2.2.2.2.2 (b j s)).1 ⟨⟨mem_iUnion.2 ⟨i, r, e⟩,
      mem_iUnion.2 ⟨j, s, rfl⟩⟩, mem_iUnion.2 ⟨k, t, e'.symm⟩⟩
  have hz : z ∈ offTriple a b c := by
    rintro ((hz | hz) | hz)
    exacts [h.2.1.2.2.2 hz, h.2.2.1.2.2.2 hz, h.2.2.2.1.2.2.2 hz]
  have hz' : (∀ k, z ∉ range (a k)) ∧ (∀ k, z ∉ range (b k)) ∧ ∀ k, z ∉ range (c k) := by
    simpa [offTriple, Manifold3.circleSet, not_or, and_assoc] using hz
  refine ⟨fun ψ P hP => h.exists_isTranslatedBy hd ψ hP, fun ψ => ?_, fun ψ => ?_⟩
  · obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ
    obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ c) hz'.1 hz'.2.1 hz'.2.2 ψ
    exact ⟨_, μ, m, hμ, hm, rfl⟩
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  -- the field, the push and the section
  by_contra hG
  obtain ⟨V, hV, hPa, hPb, hPc⟩ := exists_transverse_triple ha hb hc hab hbc hac htriple
    (sa := fun _ => 1) (sb := fun _ => 1) (sc := fun _ => 1) (fun _ => one_ne_zero)
    (fun _ => one_ne_zero) fun _ => one_ne_zero
  have him : ∀ {e : Fin d → Circle → S}, PointsTo e (fun _ => 1) V →
      ∀ k t, (conj (velocity (e k) t) * V (e k t)).im ≠ 0 := fun hP k t => by
    have := hP k t
    simp only [one_mul] at this
    exact this.ne'
  obtain ⟨Φ, hΦ⟩ := exists_push_of_hasCompactSupport hV (HasCompactSupport.of_compactSpace V)
  set C : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) with hCdef
  have hCoff : ∀ p, p ∉ C → p ∈ offTriple a b c := fun p hp hp' =>
    hp (hp'.elim (fun h' => h'.elim Or.inl fun h'' => Or.inr (Or.inl h''))
      fun h' => Or.inr (Or.inr h'))
  have hCd : Dense Cᶜ := by
    have hopen : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsOpen (⋃ k, range (e k))ᶜ :=
      fun he => isOpen_offFamily he
    rw [hCdef, compl_union, compl_union]
    exact (dense_compl_iUnion_range ha).inter_of_isOpen_left
      ((dense_compl_iUnion_range hb).inter_of_isOpen_left (dense_compl_iUnion_range hc)
        (hopen hb)) (hopen ha)
  obtain ⟨σ, Z, sgn, hσ, hzero, hsgn, hZC, hsum⟩ := exists_quarticSection_off hCd
  have hsum' : ∑ q ∈ Z, sgn q = 4 * (2 - 2 * (d : ℤ)) := by
    rw [hsum, h.1.eulerCharacteristic_eq_of_punctured]
    simp
  -- the small time
  obtain ⟨px, hpx⟩ := mk_surjective x
  obtain ⟨py, hpy⟩ := mk_surjective y
  obtain ⟨pv, hpv⟩ := mk_surjective v
  set W : Set S := range px ∪ range py ∪ range pv ∪ range fun l => a l 1 with hW
  have hWf : W.Finite :=
    (((finite_range px).union (finite_range py)).union (finite_range pv)).union (finite_range _)
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_isSmallTime hΦ ha hb hc hPa hPb hPc hWf
  obtain ⟨ε₁, hε₁, hca⟩ := exists_hasPushedCrossings hΦ hc ha (MOV.crosses_symm hac)
  obtain ⟨ε₂, hε₂, hba⟩ := exists_hasPushedCrossings hΦ hb ha (MOV.crosses_symm hab)
  obtain ⟨ε₃, hε₃, hbc'⟩ := exists_hasPushedCrossings hΦ hb hc hbc
  set s := min (min ε₀ ε₁) (min ε₂ ε₃) / 2 with hs_def
  have hs0 : 0 < s := by
    have : 0 < min (min ε₀ ε₁) (min ε₂ ε₃) := lt_min (lt_min hε₀ hε₁) (lt_min hε₂ hε₃)
    positivity
  have hslt : |s| < min (min ε₀ ε₁) (min ε₂ ε₃) := by
    rw [abs_of_pos hs0]; linarith
  simp only [lt_min_iff] at hslt
  have hs := hsmall s hs0.ne' hslt.1.1
  have hxW : ∀ p ∈ points x, p ∈ W := fun p hp => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hpx ▸ hp)
    exact Or.inl (Or.inl (Or.inl (mem_range_self k)))
  have hyW : ∀ p ∈ points y, p ∈ W := fun p hp => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hpy ▸ hp)
    exact Or.inl (Or.inl (Or.inr (mem_range_self k)))
  have hvW : ∀ p ∈ points v, p ∈ W := fun p hp => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hpv ▸ hp)
    exact Or.inl (Or.inr (mem_range_self k))
  have hpush : ∀ t, t = s ∨ t = -s → ∀ k, Φ t (px k) ∈ offTriple a b c := by
    intro t ht k
    refine hCoff _ fun hC => ?_
    have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> simp [hs0.ne']
    have hts : |t| ≤ |s| := by rcases ht with rfl | rfl <;> simp
    exact hs.points.symm.ne hΦ.apply_zero ht0 hts hC
      (hxW _ (hpx ▸ mem_points_mk.2 ⟨k, rfl⟩)) rfl
  have hZoff : ∀ q ∈ Z, q ∈ offTriple a b c := fun q hq => hCoff q (hZC q hq)
  -- the triangle
  obtain ⟨n, μ, FR, FH, sH, nR, nH, hn, hnm, hμ, hFR, hnR, hH, hHg, hFH, hnH, eμ⟩ :=
    exists_triangle_data ha hb hc hab hbc hac hV (him hPa) (him hPb) (him hPc) hu hpx hpy hpv
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu
  obtain ⟨va, hva⟩ := exists_isBoundaryLift ha (hedge 0 (by omega))
  obtain ⟨vc, hvc⟩ := exists_isBoundaryLift hc (hedge 1 (by omega))
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift hb (hedge 2 (by omega))
  obtain ⟨αa, αb, αc, hα⟩ := exists_selfIncidence_shift hΦ ha hb hc hPa.ne_zero hPb.ne_zero
    hPc.ne_zero hu hs hxW hyW hvW (fun l => Or.inr (mem_range_self l)) (hca s hslt.1.2)
    (hba s hslt.2.1) (hbc' s hslt.2.2) hpx hva hvc hvb hn hFR hnR
  obtain ⟨βa, βb, βc, hβ⟩ := exists_field_shift (x := x) (y := y) (v := v) ha hb hc hV hPa.ne_zero
    hPb.ne_zero hPc.ne_zero hσ hzero hsgn hZC va vc vb
  refine hG ?_
  set ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v :=
    Quot.mk _ ⟨u, hu⟩
  set F₀ := μ - 2 * n z
  -- what a translate changes
  have key : ∀ (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x y v) (P : S → ℤ) (q F F' : ℤ) (ja jb jc : Fin d → ℤ),
      HasPeriodicBoundary a b c z P ja jb jc → IsTranslatedBy ψ ψ' P →
      HasIntersectionPairing a b c z P P q → HasShiftedIndex z ψ F → HasShiftedIndex z ψ' F' →
      (∀ ja' jb' jc', HasPeriodicBoundary a b c z P ja' jb' jc' →
        ja' = ja ∧ jb' = jb ∧ jc' = jc) ∧
      (∀ P' ja' jb' jc', HasPeriodicBoundary a b c z P' ja' jb' jc' →
        EqOn P P' (offTriple a b c) → ja' = ja ∧ jb' = jb ∧ jc' = jc) ∧
      ((4 * (F' - F - q) : ℤ) : ℂ) * (2 * π * Complex.I) =
        ((4 * ∑ k, P (Φ s (px k)) + 4 * ∑ k, P (Φ (-s) (px k)) + ∑ p ∈ Z, sgn p * P p : ℤ) : ℂ) *
          (2 * π * Complex.I) +
        (∑ k, (ja k : ℂ) * (4 * αa k + βa k) + ∑ k, (jb k : ℂ) * (4 * αb k + βb k) +
          ∑ k, (jc k : ℂ) * (4 * αc k + βc k)) := by
    intro ψ' P q F F' ja jb jc hP htr hq hF hF'
    obtain ⟨⟨u', hu'⟩, rfl⟩ := Quot.exists_rep ψ'
    obtain ⟨n', μ', FR', FH', sH', nR', nH', hn', hnm', hμ', hFR', hnR', hH', hHg', hFH', hnH',
      eμ'⟩ := exists_triangle_data ha hb hc hab hbc hac hV (him hPa) (him hPb) (him hPc) hu'
        hpx hpy hpv
    obtain ⟨k₀, hk⟩ := htr
    have hff : ∀ p ∈ offTriple a b c, n' p = n p + P p + k₀ := fun p hp => by
      obtain ⟨m, hm, hm'⟩ := hk p hp
      rw [← hnm p hp m hm]
      exact (hnm' p hp _ hm').symm
    obtain ⟨va', vc', vb', ma, mb, mc, H⟩ := exists_hasTurnedLifts ha hb hc hu hu' hva hvc hvb
    obtain ⟨rfl, rfl, rfl⟩ := H.eq_jumps ha hb hc hab hbc hac hn hn' hP hff
    have huniq : ∀ P' ja' jb' jc', HasPeriodicBoundary a b c z P' ja' jb' jc' →
        EqOn P P' (offTriple a b c) → ja' = ma ∧ jb' = mb ∧ jc' = mc := by
      intro P' ja' jb' jc' hP' he
      obtain ⟨rfl, rfl, rfl⟩ := H.eq_jumps ha hb hc hab hbc hac hn hn' hP' (k₀ := k₀)
        fun p hp => by rw [hff p hp, he hp]
      exact ⟨rfl, rfl, rfl⟩
    refine ⟨fun ja' jb' jc' hP' => huniq P ja' jb' jc' hP' fun _ _ => rfl, huniq, ?_⟩
    obtain ⟨ja₁, jb₁, jc₁, ja₂, jb₂, jc₂, h₁, h₂, rfl⟩ := hq
    obtain ⟨-, ej₁, -⟩ := huniq P _ _ _ h₁ fun _ _ => rfl
    obtain ⟨-, -, ej₂⟩ := huniq P _ _ _ h₂ fun _ _ => rfl
    rw [ej₁, ej₂]
    have hF₀ : F = μ - 2 * n z := by
      obtain ⟨μ₁, m₁, g₁, g₂, rfl⟩ := hF
      rw [hμ μ₁ g₁, hnm z hz m₁ g₂]
    have hF₁ : F' = μ' - 2 * n' z := by
      obtain ⟨μ₁, m₁, g₁, g₂, rfl⟩ := hF'
      rw [hμ' μ₁ g₁, hnm' z hz m₁ g₂]
    have eα := hα u' hu' va' vc' vb' ma mb mc H n' hn' FR' nR' hFR' hnR'
    have eβ := hβ u u' hu hu' va' vc' vb' ma mb mc H n n' (fun p hp => by
      have := hZoff p hp
      simp only [offTriple, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
        not_exists] at this
      exact ⟨hn p (fun k t e => this.1.1 k ⟨t, e⟩) (fun k t e => this.1.2 k ⟨t, e⟩)
          fun k t e => this.2 k ⟨t, e⟩,
        hn' p (fun k t e => this.1.1 k ⟨t, e⟩) (fun k t e => this.1.2 k ⟨t, e⟩)
          fun k t e => this.2 k ⟨t, e⟩⟩)
      FH FH' sH sH' nH nH' hH hHg hFH hnH hH' hHg' hFH' hnH'
    -- the changes at the chosen points
    have s₁ : ∑ k, (n' (Φ s (px k)) - n (Φ s (px k))) = ∑ k, P (Φ s (px k)) + d * k₀ := by
      rw [show (d : ℤ) * k₀ = ∑ _k : Fin d, k₀ by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hff _ (hpush s (Or.inl rfl) k)]; ring
    have s₂ : ∑ k, (n' (Φ (-s) (px k)) - n (Φ (-s) (px k))) =
        ∑ k, P (Φ (-s) (px k)) + d * k₀ := by
      rw [show (d : ℤ) * k₀ = ∑ _k : Fin d, k₀ by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hff _ (hpush (-s) (Or.inr rfl) k)]; ring
    have s₃ : ∑ p ∈ Z, sgn p * (n' p - n p) =
        ∑ p ∈ Z, sgn p * P p + 4 * (2 - 2 * (d : ℤ)) * k₀ := by
      rw [← hsum', Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp => by rw [hff p (hZoff p hp)]; ring
    rw [s₁, s₂] at eα
    rw [s₃] at eβ
    have hzP : n' z = n z + k₀ := by rw [hff z hz, hP.2.1, add_zero]
    have hdiff : F' - F = nR' - nR + (nH' - nH) - 2 * k₀ := by
      rw [hF₀, hF₁, eμ, eμ', hzP]; ring
    rw [hdiff]
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (4 : ℂ), ← Finset.mul_sum]
    push_cast at eα eβ ⊢
    linear_combination (4 : ℂ) * eα + eβ
  -- the additive value
  set Val : (S → ℤ) → ℤ → Prop := fun P l => ∃ ψ' q F', IsTranslatedBy ψ ψ' P ∧
    HasIntersectionPairing a b c z P P q ∧ HasShiftedIndex z ψ' F' ∧ l = F' - F₀ - q with hVal
  have hF₀ : HasShiftedIndex z ψ F₀ := by
    obtain ⟨μ₁, hμ₁, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ
    obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ c) hz'.1 hz'.2.1 hz'.2.2 ψ
    exact ⟨μ₁, m, hμ₁, hm, by rw [hμ μ₁ hμ₁, hnm z hz m hm]⟩
  set Λ : (S → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun P ja jb jc =>
    ((4 * ∑ k, P (Φ s (px k)) + 4 * ∑ k, P (Φ (-s) (px k)) + ∑ p ∈ Z, sgn p * P p : ℤ) : ℂ) *
      (2 * π * Complex.I) +
    (∑ k, (ja k : ℂ) * (4 * αa k + βa k) + ∑ k, (jb k : ℂ) * (4 * αb k + βb k) +
      ∑ k, (jc k : ℂ) * (4 * αc k + βc k)) with hΛ
  have hval : ∀ P ja jb jc l, HasPeriodicBoundary a b c z P ja jb jc → Val P l →
      ((4 * l : ℤ) : ℂ) * (2 * π * Complex.I) = Λ P ja jb jc := by
    rintro P ja jb jc l hP ⟨ψ', q, F', ht, hq, hF', rfl⟩
    exact (key ψ' P q F₀ F' ja jb jc hP ht hq hF₀ hF').2.2
  have hex : ∀ P, IsTriplyPeriodicDomain a b c z P → ∃ l, Val P l := fun P hP => by
    obtain ⟨ψ', ht⟩ := h.exists_isTranslatedBy hd ψ hP
    obtain ⟨q, hq⟩ := hP.exists_intersectionPairing hP
    obtain ⟨μ₁, hμ₁, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ'
    obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ c) hz'.1 hz'.2.1 hz'.2.2 ψ'
    exact ⟨_, ψ', q, _, ht, hq, ⟨μ₁, m, hμ₁, hm, rfl⟩, rfl⟩
  set L : (S → ℤ) → ℤ := fun P => if hl : ∃ l, Val P l then hl.choose else 0 with hL
  have hLval : ∀ P, IsTriplyPeriodicDomain a b c z P → Val P (L P) := fun P hP => by
    simp only [hL, dif_pos (hex P hP)]
    exact (hex P hP).choose_spec
  have hcancel : ∀ {l l' : ℤ}, ((4 * l : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((4 * l' : ℤ) : ℂ) * (2 * π * Complex.I) → l = l' := fun e => by
    have := Int.cast_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero e)
    omega
  refine ⟨L, fun P P' hP hP' => hcancel ?_, fun P P' hP hP' he => hcancel ?_,
    fun ψ' P q F F' hP ht hq hF hF' => ?_⟩
  · obtain ⟨ja, jb, jc, hb₁⟩ := id hP
    obtain ⟨ja', jb', jc', hb₂⟩ := id hP'
    have hb₃ : HasPeriodicBoundary a b c z (P + P') (ja + ja') (jb + jb') (jc + jc') := by
      simpa using hb₁.combination 1 1 hb₂
    rw [hval _ _ _ _ _ hb₃ (hLval _ (hP.add hP'))]
    have e₁ := hval _ _ _ _ _ hb₁ (hLval _ hP)
    have e₂ := hval _ _ _ _ _ hb₂ (hLval _ hP')
    simp only [hΛ, Pi.add_apply, Finset.sum_add_distrib, mul_add] at e₁ e₂ ⊢
    push_cast at e₁ e₂ ⊢
    simp only [add_mul, Finset.sum_add_distrib]
    linear_combination -e₁ - e₂
  · obtain ⟨ja, jb, jc, hb₁⟩ := id hP
    obtain ⟨ja', jb', jc', hb₂⟩ := id hP'
    obtain ⟨ψ', q, F', ht, hq, hF', -⟩ := hLval P hP
    obtain ⟨rfl, rfl, rfl⟩ := (key ψ' P q F₀ F' ja jb jc hb₁ ht hq hF₀ hF').2.1 P' _ _ _ hb₂ he
    rw [hval _ _ _ _ _ hb₁ (hLval _ hP), hval _ _ _ _ _ hb₂ (hLval _ hP'), hΛ]
    simp only [Finset.sum_congr rfl fun k _ => he (hpush s (Or.inl rfl) k),
      Finset.sum_congr rfl fun k _ => he (hpush (-s) (Or.inr rfl) k),
      Finset.sum_congr rfl fun p hp => congrArg (sgn p * ·) (he (hZoff p hp))]
  · obtain ⟨ja, jb, jc, hb₁⟩ := id hP
    have e₁ := (key ψ' P q F F' ja jb jc hb₁ ht hq hF hF').2.2
    have e₂ := hval _ _ _ _ _ hb₁ (hLval _ hP)
    have := hcancel (l := F' - F - q) (l' := L P) (e₁.trans e₂.symm)
    linarith

end FloerAnalysis

end
