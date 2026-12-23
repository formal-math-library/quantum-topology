/-
A small translate of a family of circles, against a further family, for the flavour hat.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.FlatTorus.Proofs.TorusLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.TranslateTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.SideSetting

/-!
# Small translates and antichains

Where the domains of discs form an antichain, the domain of a loop that is at least half its index,
with equality at the basepoint, is constant.  A periodic domain of a family of circles and a small
translate of it vanishes off their bands, and points there see all regions of a further family with
either.  So these antichains are guards against periodic domains of the translate.

## Main results

* `RefinedNotions.SignedNaturality.eq_of_hasDomainAntichain`: loops.
* `RefinedNotions.SignedNaturality.eq_zero_of_isWaveTranslate`: periodic domains.
* `RefinedNotions.SignedNaturality.isHalfSetting_of_isWaveTranslate`: a family, a small translate and
  a further family.
* `RefinedNotions.SignedNaturality.matchesAlong_of_isWaveTranslate`,
  `RefinedNotions.SignedNaturality.matchesAlong_swap_of_isWaveTranslate`: sets of generators match
  along all points of the translate.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (HasDomainAntichain IsClassClosed)
open FloerAnalysis.Isotopy (IsBandFamily topPoint)

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Antichains and loops.**  The domain of a loop of index `2 m` that is at least `m`, and equal
to `m` at the basepoint, is constant. -/
theorem eq_of_hasDomainAntichain {D : PointedDiagram} (hk : D.k = 1) {S : Set D.Generator}
    (hS : HasDomainAntichain D S) {x : D.Generator} (hx : x ∈ S)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1} {m : ℤ}
    {g : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ (2 * m))
    (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g) (hw : ∀ a, g (D.w a) = m)
    (hle : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), m ≤ g p) :
    ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g p = m := by
  obtain hd | hd := (Nat.succ_le_of_lt D.d_pos).eq_or_lt
  · have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
    exact eq_of_isMaslovIndex_torus hd.symm hg hμ hle
  · obtain ⟨ψ, hψ⟩ := PointedDiagram.exists_isDomain_const hd x m
    obtain ⟨μ, hμψ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses ψ
    obtain ⟨φ₀, h₀, hm₀⟩ := FloerTheory.TriangleEdges.exists_trivial_loop D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses x.2
    obtain ⟨g₀, hg₀⟩ := exists_isDomain φ₀
    have := D.isMaslovIndex_eq_add h₀ hμψ hg₀ hψ (n := m) fun q hq => by
      have hq' : (∀ k, q ∉ range (D.lower k)) ∧ ∀ k, q ∉ range (D.upper k) := by
        simpa [offCurves, curveUnion] using hq
      rw [← (hg₀ q hq 0).1 (hm₀ q hq'.1 hq'.2), zero_add]
    obtain rfl : μ = 2 * m := by rw [this, hk]; push_cast; ring
    exact fun p hp => (hS x hx x hx ψ φ _ g _ hμψ hμ hψ hg (fun a => (hw a).symm) hle p hp).symm

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- Near a point off their circles a periodic domain of two families has its value there off all
circles. -/
theorem exists_eq_of_blockDomains {P s : D.Surface → ℤ} (hP : P ∈ blockDomains D {j, l})
    {q : D.Surface} (hj : q ∉ circleSet (D.curve j)) (hl : q ∉ circleSet (D.curve l))
    (hs : ∀ᶠ r in 𝓝 q, s r = s q) : ∃ r ∉ ⋃ a, familySet D.curve a, s r = s q ∧ P r = P q := by
  obtain ⟨r, hr, h⟩ := ((mem_closure_iff_frequently.1 (D.dense_compl_curves q)).and_eventually
    (hs.and (DomainBoundary.eventually_eq_of_regions
      (DomainBoundary.isClosed_curves (D.isCurveFamily_curve j))
      (DomainBoundary.isClosed_curves (D.isCurveFamily_curve l))
      (DomainBoundary.eq_on_regions_of_isPeriodicDomain (isPeriodicDomain_of_blockDomains hP))
      fun h => h.elim hj hl))).exists
  exact ⟨r, hr, h⟩

variable {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ} (H : IsWaveTranslate D G v v' i j l)
  (hjl : j ≠ l)
include H hjl

/-- **Periodic domains of small translates** vanish off their bands. -/
theorem eq_zero_of_isWaveTranslate {Q : Set D.Surface} (hw : range D.w ⊆ Q) (hG : IsBandFamily Q G)
    {P : D.Surface → ℤ} (hP : P ∈ blockDomains D {j, l}) {p : D.Surface} (hp : p ∈ Q) :
    p ∉ circleSet (D.curve j) ∪ circleSet (D.curve l) ∧ P p = 0 := by
  obtain ⟨G', hG', hpos, h0, h1, -⟩ := hG.exists_waveBands H.lt_one H.lt_one' H.ne
  have hB : Isotopy.IsBandPair (D.pair j l hjl) G' :=
    ⟨⟨hG'.isBand, hG'.eq_of_apply_eq, fun a q hq hq' => hG'.notMem a q hq (hw hq')⟩, hpos,
      fun a => (congrArg range (congrFun H.curve_eq a)).trans (h0 a).symm,
      fun a => (congrArg range (congrFun H.curve_eq' a)).trans (h1 a).symm⟩
  obtain ⟨hoff, m, hm⟩ := hB.exists_w_mem_component (x := p)
    fun a q hq e => hG'.notMem a q (hq.trans (by norm_num)) (e ▸ hp)
  have hP' := isPeriodicDomain_of_blockDomains hP
  exact ⟨hoff, (DomainBoundary.eq_on_regions_of_isPeriodicDomain hP' p hoff _ hm).symm.trans
    (hP'.2.1 _ (mem_range_self m))⟩

/-- A family of circles and a small translate of it are a side. -/
theorem isSide_of_isWaveTranslate (m : Fin D.k) : IsSide D m {j, l} where
  joined := by
    obtain ⟨Q, -, hw, hG, -⟩ := H.marks
    have hiso := Isotopy.isSmoothCircleIsotopy_mono (hG.isSmoothCircleIsotopy_bandCurve H.lt_one
      H.lt_one') (singleton_subset_iff.2 (hw (mem_range_self m)))
    rw [← H.curve_eq, ← H.curve_eq'] at hiso
    rintro a (rfl | rfl) b (rfl | rfl)
    exacts [.refl, .single (.inl hiso), .single (.inl (MOV.isSmoothCircleIsotopy_symm hiso)), .refl]
  eq_zero P hP hpos p hp := isAdmissible_of_isWaveTranslate hjl H P
    (isPeriodicDomain_of_blockDomains hP) (fun q hq => by
      obtain ⟨r, hr, -, e⟩ := exists_eq_of_blockDomains hP (fun h => hq.2 (.inl h))
        (fun h => hq.2 (.inr h)) (s := 0) (.of_forall fun _ => rfl)
      exact e ▸ hpos r hr) p
    ⟨trivial, fun h => hp (h.elim (fun h => mem_iUnion.2 ⟨j, h⟩) fun h => mem_iUnion.2 ⟨l, h⟩)⟩

variable (hk : D.k = 1)
include hk

/-- **Antichains are guards** against periodic domains of a small translate. -/
theorem hasBlockGuard_of_isWaveTranslate (hij : i ≠ j) {S : Set (D.Generator i j)}
    (hS : HasDomainAntichain (D.pair i j hij) S) : HasBlockGuard D {j, l} (range D.w) S := by
  intro x hx φ m g P hP hμ hg hgW hle
  obtain ⟨Q, -, hw, hG, hoff, hQ, -⟩ := H.marks
  have h0 := fun {q} hq => eq_zero_of_isWaveTranslate H hjl hw hG hP (p := q) hq
  have hgm := eq_of_hasDomainAntichain (D := D.pair i j hij) hk hS hx hμ hg (fun a => by
    have := hgW _ (mem_range_self a)
    rwa [(h0 (hw (mem_range_self a))).2, add_zero] at this) fun p hp => by
      obtain ⟨q, hq, e⟩ := exists_mem_eq_of_meetsEveryRegion (D := D.pair i j hij) hQ hg hp
      obtain ⟨r, hr, hgr, hPr⟩ := exists_eq_of_blockDomains hP (fun h => (h0 hq).1 (.inl h))
        (fun h => (h0 hq).1 (.inr h)) (hg.eventually_eq (D.isCurveFamily_curve i)
          (D.isCurveFamily_curve j) fun h => h.elim (hoff q hq) fun h =>
            (h0 hq).1 (.inl h))
      have := hle r hr
      rwa [hgr, hPr, (h0 hq).2, add_zero, e] at this
  have hg' : ∀ p ∉ ⋃ a, familySet D.curve a, g p = m := fun p hp => hgm p fun h =>
    hp (h.elim (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩)
  have hP0 := (isSide_of_isWaveTranslate H hjl ⟨0, hk ▸ one_pos⟩).eq_zero P hP fun p hp => by
    have := hle p hp
    rw [hg' p hp] at this
    omega
  exact fun p hp => by rw [hg' p hp, hP0 p hp, add_zero]

/-- **A family, a small translate and a further family** with antichains of domains. -/
theorem isHalfSetting_of_isWaveTranslate (hij : i ≠ j) (hil : i ≠ l) (m : Fin D.k)
    {S : ∀ b, Set (D.Generator i b)} (hj : IsDiscSetting (D.pair i j hij) .hat (S j))
    (hl : IsDiscSetting (D.pair i l hil) .hat (S l)) : IsHalfSetting D m .hat i {j, l} S where
  one := hk
  ne := by rintro b (rfl | rfl) <;> assumption
  side := isSide_of_isWaveTranslate H hjl m
  closed := by
    rintro b (rfl | rfl) _
    exacts [hj.closed, hl.closed]
  guard := by
    rintro b (rfl | rfl)
    · exact hasBlockGuard_of_isWaveTranslate H hjl hk hij hj.antichain
    · exact pair_comm j b ▸ hasBlockGuard_of_isWaveTranslate H.swap hjl.symm hk hil hl.antichain
  strong h := absurd (show (-1 : ℤ) = 0 from h) (by norm_num)

/-- **The points of a small translate** are joined, and one of them is the top. -/
theorem exists_top_of_isWaveTranslate : ∃ θ : D.Generator j l,
    θ.1 = SymmetricProductSpace.mk (topPoint G v v') ∧
      ∀ y y' : D.Generator j l, Nonempty (D.DiscClass y y') := by
  obtain ⟨Q, -, hw, hG, -⟩ := H.marks
  obtain ⟨gr, θ, hθ, hgr, -⟩ := exists_top_of_lower_upper (E := D.pair j l hjl) hk
    ⟨hG.isBand, hG.eq_of_apply_eq, fun a p hp hp' => hG.notMem a p hp (hw hp')⟩ H.lt_one H.lt_one'
    H.ne H.curve_eq H.curve_eq'
  exact ⟨θ, hθ, fun y y' => have ⟨φ, _⟩ := (hgr y y' _).2 rfl; ⟨φ⟩⟩

/-- Sets of generators that match along one point of a small translate match along all. -/
theorem matchesAlong_of_isWaveTranslate {S : Set (D.Generator i j)} {S' : Set (D.Generator i l)}
    {θ : D.Generator j l} (h : MatchesAlong θ S S') (y : D.Generator j l) : MatchesAlong y S S' :=
  have ⟨_, _, hj⟩ := exists_top_of_isWaveTranslate H hjl hk
  fun x v ⟨ψ⟩ => h x v ⟨spliceSecond (hj θ y).some ψ⟩

/-- **Matches in the other order** along all points of a small translate. -/
theorem matchesAlong_swap_of_isWaveTranslate (hij : i ≠ j) (hil : i ≠ l) {S : Set (D.Generator i j)}
    {S' : Set (D.Generator i l)} (hS : IsClassClosed (D.pair i j hij) S) {θ : D.Generator j l}
    (h : MatchesAlong θ S S') (y : D.Generator l j) : MatchesAlong y S' S :=
  have ⟨_, hθ, _⟩ := exists_top_of_isWaveTranslate H hjl hk
  have ⟨_, hθ', _⟩ := exists_top_of_isWaveTranslate H.swap hjl.symm hk
  matchesAlong_of_isWaveTranslate H.swap hjl.symm hk (H.matchesAlong_swap hij hjl hil hθ hθ' hS
    (matchesAlong_of_isWaveTranslate H hjl hk h _)) y

end RefinedNotions.SignedNaturality
