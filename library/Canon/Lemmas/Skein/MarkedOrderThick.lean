/-
The order in which two bands arrive over one marked point of the thickened half-plane, taken as a
marked manifold of dimension three, and the absence of skein relations outside dimension two.
-/
import Canon.Skein.MarkedLinkMonoid
import Canon.Lemmas.Skein.MarkedOrder

/-!
# The order of two bands over one marked point of the thickened half-plane

The thickened half-plane `F = EuclideanHalfSpace 2 × ℝ` is a marked manifold of dimension three
with the three marked points of `Skein.thickMarkedThree`.  The bands `Skein.thickBand` of scales
`1` and `3/2` end over the same marked point, the order in which two bands arrive there is an
invariant of isotopy, and the two stacks of these bands differ in it.

* `Skein.ArrivesBelowAt b₁ b₂ b₃ L`: in the set `L`, the piece joining `b₂` to `b₁` arrives over
  `b₁` below the piece joining `b₃` to `b₁`.
* `Skein.MarkedLinkClass.arrivesBelowAt_iff_of_mk_eq`: this is an invariant of the isotopy class
  of a link of a marked manifold whose marked points are finitely many boundary points.
* `Skein.markedSkeinRelators_eq_empty_of_finrank_ne`: in a dimension other than two there are no
  skein relations.
* `Skein.MarkedLinkClass.mk_stack_ne_of_thickBand`: the two stacks of the bands have different
  isotopy classes.
-/

open scoped Manifold ContDiff
open Set Module

namespace Skein

open HalfPlaneBand

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- In the subset `L` of `F × ℝ`, the piece which joins the point `b₂` to the point `b₁` arrives
over `b₁` below the piece which joins `b₃` to `b₁`: there are heights `z₁ < z₂` such that a
connected subset of `L` contains `(b₁, z₁)` and a point over `b₂`, and a connected subset of `L`
contains `(b₁, z₂)` and a point over `b₃`. -/
def ArrivesBelowAt (b₁ b₂ b₃ : F) (L : Set (F × ℝ)) : Prop :=
  ∃ z₁ z₂ : ℝ, z₁ < z₂ ∧
    (∃ S ⊆ L, IsPreconnected S ∧ (b₁, z₁) ∈ S ∧ ∃ q ∈ S, q.1 = b₂) ∧
    ∃ S ⊆ L, IsPreconnected S ∧ (b₁, z₂) ∈ S ∧ ∃ q ∈ S, q.1 = b₃

/-- The order in which two pieces arrive over the marked point `b₁` does not change along a
deformation through systems of bands with horizontal ends, each end having exactly one point
over the finite set `B` of marked points, when the points over `B` are boundary points. -/
theorem arrivesBelowAt_of_deformation [T2Space F] {B : Set F} (hB : B.Finite) {b₁ b₂ b₃ : F}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B) (h₂ : b₂ ≠ b₁) (h₃ : b₃ ≠ b₁)
    (hbd : ∀ b ∈ B, ∀ z : ℝ, ((b, z) : F × ℝ) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ))
    {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → F × ℝ} {a : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hsys : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (c u) (a u))
    (hhor : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 →
      p.1 = 0 ∨ p.1 = 1 → (a u j p).2 = (a u j q).2)
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (a u j p).1 ∈ B)
    (h : ArrivesBelowAt b₁ b₂ b₃ (bandSystemSet (c 0) (a 0))) :
    ArrivesBelowAt b₁ b₂ b₃ (bandSystemSet (c 1) (a 1)) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htI : ∀ {t : ℝ}, t = 0 ∨ t = 1 → t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> norm_num
  have hsub : ∀ {t : ℝ}, t = 0 ∨ t = 1 → 1 - t ∈ ({0, 1} : Set ℝ) := by
    rintro t (rfl | rfl) <;> norm_num
  have hcontF : ∀ j, ContinuousOn (fun x : ℝ × ℝ × ℝ => (a x.1 j x.2).1) (univ ×ˢ bandRect) :=
    fun j => continuous_fst.comp_continuousOn (hsm.2 j).continuousOn
  -- the end of a rectangle at time `0` under a piece of the set, and its other end
  have key : ∀ (z : ℝ) (y : F), y ∈ B → y ≠ b₁ →
      (∃ S ⊆ bandSystemSet (c 0) (a 0), IsPreconnected S ∧ (b₁, z) ∈ S ∧ ∃ q ∈ S, q.1 = y) →
      ∃ j, ∃ t, (t = 0 ∨ t = 1) ∧ (∃ p ∈ bandRect, p.1 = t ∧ a 0 j p = (b₁, z)) ∧
        ∃ p₂ ∈ bandRect, p₂.1 = 1 - t ∧ (a 0 j p₂).1 = y := by
    rintro z y hy hy1 ⟨S, hS, hSc, hz, q, hq, hqb⟩
    obtain ⟨j, p, hp, hpe, hpq⟩ := exists_end_of_mem_boundary (hsys 0 h01) (hS hz)
      (hbd b₁ hb₁ z)
    have hSj := subset_arc_of_isPreconnected (hsys 0 h01) hSc hS hz ⟨p, hp, hpq⟩
    obtain ⟨p₂, hp₂, rfl⟩ := hSj hq
    have hp₂e : p₂.1 = 0 ∨ p₂.1 = 1 := by
      refine ((hsys 0 h01).2.2.2.2.1 j p₂ hp₂).1 ?_
      have hmem := hbd y hy (a 0 j p₂).2
      rwa [← hqb] at hmem
    refine ⟨j, p.1, hpe, ⟨p, hp, rfl, hpq⟩, p₂, hp₂, ?_, hqb⟩
    have hne : p₂.1 ≠ p.1 := by
      intro e
      have hu := (hend 0 h01 j p.1 hpe).unique ⟨hp, rfl, by rw [hpq]; exact hb₁⟩
        ⟨hp₂, e, by rw [hqb]; exact hy⟩
      rw [← hu, hpq] at hqb
      exact hy1 hqb.symm
    rcases hpe with e | e <;> rcases hp₂e with e' | e'
    · exact absurd (e'.trans e.symm) hne
    · rw [e', e]
      norm_num
    · rw [e', e]
      norm_num
    · exact absurd (e'.trans e.symm) hne
  obtain ⟨z₁, z₂, hlt, hS₁, hS₂⟩ := h
  obtain ⟨j, t, ht, ⟨p, hp, hpt, hpq⟩, p₂, hp₂, hp₂t, hp₂b⟩ := key z₁ b₂ hb₂ h₂ hS₁
  obtain ⟨j', t', ht', ⟨p', hp', hpt', hpq'⟩, p₂', hp₂', hp₂t', hp₂b'⟩ := key z₂ b₃ hb₃ h₃ hS₂
  have hbase : (a 0 j (t, 1 / 2)).2 = z₁ := by
    rw [← hhor 0 h01 j p hp (t, 1 / 2) (mk_half_mem_bandRect (htI ht)) hpt (by rw [hpt]; exact ht),
      hpq]
  have hbase' : (a 0 j' (t', 1 / 2)).2 = z₂ := by
    rw [← hhor 0 h01 j' p' hp' (t', 1 / 2) (mk_half_mem_bandRect (htI ht')) hpt'
      (by rw [hpt']; exact ht'), hpq']
  have hne : j ≠ j' ∨ t ≠ t' := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨rfl, rfl⟩ := hcon
    exact hlt.ne (hbase.symm.trans hbase')
  have hlt1 := end_height_lt_of_deformation hB hsm hsys hhor hend hb₁ ht ht' hne
    ⟨p, hp, hpt, by rw [hpq]⟩ ⟨p', hp', hpt', by rw [hpq']⟩ (by rw [hbase, hbase']; exact hlt)
  -- the witnesses at time `1`
  have wit : ∀ (j : Fin m) (t : ℝ) (y : F), (t = 0 ∨ t = 1) → y ∈ B →
      (∃ p ∈ bandRect, p.1 = t ∧ (a 0 j p).1 = b₁) →
      (∃ p₂ ∈ bandRect, p₂.1 = 1 - t ∧ (a 0 j p₂).1 = y) →
      ∃ S ⊆ bandSystemSet (c 1) (a 1), IsPreconnected S ∧
        (b₁, (a 1 j (t, 1 / 2)).2) ∈ S ∧ ∃ q ∈ S, q.1 = y := by
    intro j t y ht hy h1 h2
    obtain ⟨q, hq, hqt, hqb⟩ := exists_end_over_of_deformation hB (hcontF j)
      (fun v hv => hend v hv j t ht) hb₁ h01 h1 h11
    obtain ⟨q₂, hq₂, -, hq₂b⟩ := exists_end_over_of_deformation hB (hcontF j)
      (fun v hv => hend v hv j (1 - t) (hsub ht)) hy h01 h2 h11
    refine ⟨a 1 j '' bandRect, ?_, convex_bandRect.isPreconnected.image _
      ((hsys 1 h11).2.1 j).continuousOn, ⟨q, hq, Prod.ext hqb ?_⟩, _, ⟨q₂, hq₂, rfl⟩, hq₂b⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact arc_mem_bandSystemSet _ _ j hr
    · exact hhor 1 h11 j q hq (t, 1 / 2) (mk_half_mem_bandRect (htI ht)) hqt
        (by rw [hqt]; exact ht)
  exact ⟨_, _, hlt1, wit j t _ ht hb₂ ⟨p, hp, hpt, by rw [hpq]⟩ ⟨p₂, hp₂, hp₂t, hp₂b⟩,
    wit j' t' _ ht' hb₃ ⟨p', hp', hpt', by rw [hpq']⟩ ⟨p₂', hp₂', hp₂t', hp₂b'⟩⟩

/-- Isotopic links of a marked manifold whose marked points are finitely many boundary points
have their pieces arriving over a marked point in the same order. -/
theorem MarkedLink.IsotopicB.arrivesBelowAt_iff [T2Space F] {B : Set F} (hB : B.Finite)
    {b₁ b₂ b₃ : F} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B) (h₂ : b₂ ≠ b₁) (h₃ : b₃ ≠ b₁)
    (hbd : ∀ b ∈ B, ∀ z : ℝ, ((b, z) : F × ℝ) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ))
    {L L' : MarkedLink I B} (h : L.IsotopicB L') :
    ArrivesBelowAt b₁ b₂ b₃ L.1 ↔ ArrivesBelowAt b₁ b₂ b₃ L'.1 := by
  obtain ⟨n, m, c, a, hsm, hu, h0, h1⟩ := h
  rw [h0, h1]
  refine ⟨arrivesBelowAt_of_deformation hB hb₁ hb₂ hb₃ h₂ h₃ hbd hsm (fun u hu' => (hu u hu').1)
    (fun u hu' => (hu u hu').2.1) fun u hu' => (hu u hu').2.2.1, fun h => ?_⟩
  have hrev : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h' := arrivesBelowAt_of_deformation hB hb₁ hb₂ hb₃ h₂ h₃ hbd
    (c := fun u => c (1 - u)) (a := fun u => a (1 - u))
    (isSmoothBandDeformation_reverse hsm) (fun u hu' => (hu _ (hrev u hu')).1)
    (fun u hu' => (hu _ (hrev u hu')).2.1) (fun u hu' => (hu _ (hrev u hu')).2.2.1)
    (by simpa only [sub_zero] using h)
  simpa only [sub_self] using h'

/-- Links of a marked manifold with the same isotopy class have their pieces arriving over a
marked point in the same order, when the marked points are finitely many boundary points. -/
theorem MarkedLinkClass.arrivesBelowAt_iff_of_mk_eq [T2Space F] {B : Set F} (hB : B.Finite)
    {b₁ b₂ b₃ : F} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B) (h₂ : b₂ ≠ b₁) (h₃ : b₃ ≠ b₁)
    (hbd : ∀ b ∈ B, ∀ z : ℝ, ((b, z) : F × ℝ) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ))
    {L L' : MarkedLink I B} (h : MarkedLinkClass.mk L = MarkedLinkClass.mk L') :
    ArrivesBelowAt b₁ b₂ b₃ L.1 ↔ ArrivesBelowAt b₁ b₂ b₃ L'.1 :=
  iff_of_eq (congrArg (Quot.lift (fun x : MarkedLink I B => ArrivesBelowAt b₁ b₂ b₃ x.1)
    fun _ _ hxy => propext (hxy.arrivesBelowAt_iff hB hb₁ hb₂ hb₃ h₂ h₃ hbd)) h)

end Order

section Free

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {B : Set F}

/-- If the dimension of `F` is not two, there is no skein relation between the links of the
marked manifold `(F, B)`: the thickening `F × ℝ` has no oriented coordinate ball, its dimension
not being three. -/
theorem markedSkeinRelators_eq_empty_of_finrank_ne (h : finrank ℝ E ≠ 2)
    (o : Manifold.Orientation I F) (B : Set F) (R : Type*) [CommRing R] (A : Rˣ) :
    markedSkeinRelators o B R A = ∅ := by
  have hball : ∀ φ : EuclideanSpace ℝ (Fin 3) → F × ℝ,
      ¬IsOrientedBall (thickenedOrientation o) φ := by
    rintro φ ⟨-, hφ, -⟩
    obtain ⟨T, -, -⟩ := hφ 0
    have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (E × ℝ) := T.finrank_eq
    rw [finrank_euclideanSpace_fin, finrank_prod, finrank_self] at h1
    omega
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro x (⟨Lp, L0, Li, ⟨φ, hφ, -⟩, -⟩ | ⟨L, L', ⟨φ, hφ, -⟩, -⟩)
  · exact hball φ hφ
  · exact hball φ hφ

end Free

section Thick

/-- The three marked points of the thickened half-plane, taken as a manifold of dimension three
with boundary: the points `((0, -3/4), 0)`, `((0, -3/2), 0)` and `((0, 1), 0)`, at height `0`
over the three marked points of the half-plane. -/
noncomputable def thickMarkedThree : Set (EuclideanHalfSpace 2 × ℝ) :=
  markedThree ×ˢ {0}

/-- The band of scale `lam` at height `z` in the thickening of the thickened half-plane: it lies
over the semicircular band of scale `lam` and height `0` of the thickened half-plane, at the
constant height `z`. -/
noncomputable def thickBand (lam z : ℝ) : ℝ × ℝ → (EuclideanHalfSpace 2 × ℝ) × ℝ :=
  fun p => (arcBand lam (fun _ => 0) p, z)

/-- The three marked points of the thickened half-plane are finitely many. -/
theorem finite_thickMarkedThree : thickMarkedThree.Finite :=
  finite_markedThree.prod (finite_singleton 0)

/-- The points over the three marked points of the thickened half-plane are boundary points of
its thickening. -/
theorem mem_boundary_of_mem_thickMarkedThree {b : EuclideanHalfSpace 2 × ℝ}
    (hb : b ∈ thickMarkedThree) (z : ℝ) :
    ((b, z) : (EuclideanHalfSpace 2 × ℝ) × ℝ) ∈
      (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((EuclideanHalfSpace 2 × ℝ) × ℝ) := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  refine ⟨?_, mem_univ _⟩
  rcases hb.1 with e | e | e
  · exact mem_boundary_of_fst_eq e
  · exact mem_boundary_of_fst_eq e
  · exact mem_boundary_of_fst_eq e

/-- The band of a positive scale is an embedded rectangle meeting the boundary in its two
ends. -/
theorem isBandSystem_thickBand {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    IsBandSystem (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → (EuclideanHalfSpace 2 × ℝ) × ℝ)
      (fun _ : Fin 1 => thickBand lam z) := by
  have hsys := isBandSystem_arcBand hlam (ζ := fun _ => (0 : ℝ)) contDiffOn_const
  have hsm := contMDiffOn_arcBand hlam (ζ := fun _ => (0 : ℝ)) contDiffOn_const
  refine isBandSystem_single (hsm.prodMk contMDiffOn_const) (fun p hp => ?_)
    (fun p hp q hq h => ?_) (fun p hp => ?_)
  · have hd : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (thickBand lam z)
        bandRect p =
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (arcBand lam fun _ => 0) bandRect p).prod
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ × ℝ => z) bandRect p) :=
      mfderivWithin_prodMk ((hsm p hp).mdifferentiableWithinAt (by simp))
        mdifferentiableWithinAt_const (uniqueMDiffOn_bandRect p hp)
    rw [hd]
    intro v w hvw
    exact hsys.2.2.1 0 p hp (congrArg Prod.fst hvw)
  · exact (hsys.2.2.2.1 0 0 p hp q hq (congrArg Prod.fst h)).2
  · rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => (hsys.2.2.2.2.1 0 p hp).1 h.1,
      fun h => ⟨(hsys.2.2.2.2.1 0 p hp).2 h, mem_univ _⟩⟩

/-- The band of scale `lam` is a link of the thickened half-plane with the three marked points,
when each end of the semicircular band of scale `lam` has exactly one point over the three
marked points of the half-plane. -/
theorem isMarkedLink_thickBand {lam : ℝ} (hlam : 0 < lam) (z : ℝ)
    (hend : ∀ t ∈ ({0, 1} : Set ℝ),
      ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (arcBand lam (fun _ => 0) p).1 ∈ markedThree) :
    IsMarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree (thickBand lam z '' bandRect) := by
  have hsys := isBandSystem_thickBand hlam z
  refine ⟨0, 1, Fin.elim0, fun _ => thickBand lam z, ⟨hsys, fun _ _ _ _ _ _ _ => rfl,
    fun _ t ht => ?_, fun _ => ?_⟩, (bandSystemSet_single _).symm⟩
  · obtain ⟨p, hp, huniq⟩ := hend t ht
    exact ⟨p, ⟨hp.1, hp.2.1, hp.2.2, rfl⟩, fun q hq => huniq q ⟨hq.1, hq.2.1, hq.2.2.1⟩⟩
  · refine ⟨fun _ _ => thickBand lam z, isSmoothBandDeformation_const (fun i => i.elim0)
      (fun _ => hsys.2.1 0), fun _ _ => hsys, fun _ _ _ _ _ => rfl, fun _ _ => rfl,
      fun p hp => ?_⟩
    exact (isBandSystem_arcBand hlam (ζ := fun _ => (0 : ℝ)) contDiffOn_const).2.2.1 0 p hp

/-- For the bands of scales `1` and `3/2` at the heights `h` and `k`, the first arrives over
the marked point `((0, 1), 0)` below the second exactly when `h < k`. -/
theorem arrivesBelowAt_two_thickBand_iff {h k : ℝ} :
    ArrivesBelowAt ((pt 0 1, (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) (pt 0 (-(3 / 4)), 0)
        (pt 0 (-(3 / 2)), 0) (thickBand 1 h '' bandRect ∪ thickBand (3 / 2) k '' bandRect) ↔
      h < k := by
  have := t2Space_euclideanHalfSpace 2
  have hheights : ∀ q ∈ thickBand 1 h '' bandRect ∪ thickBand (3 / 2) k '' bandRect,
      q.2 = h ∨ q.2 = k := by
    rintro _ (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hconn : ∀ {lam : ℝ}, 0 < lam → ∀ z : ℝ, IsPreconnected (thickBand lam z '' bandRect) :=
    fun hlam z => convex_bandRect.isPreconnected.image _
      ((isBandSystem_thickBand hlam z).2.1 0).continuousOn
  constructor
  · rintro ⟨z₁, z₂, hlt, ⟨S, hS, hSc, hz₁, q, hq, hqb⟩, S', hS', hSc', hz₂, q', hq', hqb'⟩
    have e1 : z₁ = h := by
      have := snd_eq_of_isPreconnected hSc (fun r hr => hheights r (hS hr)) hz₁ hq
      rw [show z₁ = q.2 from this]
      rcases hS hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rfl
      · exact absurd (congrArg Prod.fst hqb) (arcBand_three_halves_fst_ne _ hp)
    have e2 : z₂ = k := by
      have := snd_eq_of_isPreconnected hSc' (fun r hr => hheights r (hS' hr)) hz₂ hq'
      rw [show z₂ = q'.2 from this]
      rcases hS' hq' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact absurd (congrArg Prod.fst hqb') (arcBand_one_fst_ne _ hp)
      · rfl
    rw [← e1, ← e2]
    exact hlt
  · intro hlt
    refine ⟨h, k, hlt, ⟨_, subset_union_left, hconn one_pos h, ?_, ?_⟩,
      _, subset_union_right, hconn (by norm_num) k, ?_, ?_⟩
    · exact ⟨(1, 1 / 2), mk_half_mem_bandRect ⟨zero_le_one, le_rfl⟩,
        Prod.ext (Prod.ext (arcBand_one_fst_half _) rfl) rfl⟩
    · refine ⟨_, ⟨(0, -(1 / 2)), ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩, rfl⟩, ?_⟩
      refine Prod.ext ?_ rfl
      show (arcBand 1 (fun _ => 0) (0, -(1 / 2))).1 = pt 0 (-(3 / 4))
      rw [arcBand_zero_fst, rho_neg_half, one_mul]
    · exact ⟨(1, -(5 / 6)), ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩,
        Prod.ext (Prod.ext (arcBand_three_halves_fst _) rfl) rfl⟩
    · refine ⟨_, ⟨(0, 1 / 2), mk_half_mem_bandRect ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      refine Prod.ext ?_ rfl
      show (arcBand (3 / 2) (fun _ => 0) (0, 1 / 2)).1 = pt 0 (-(3 / 2))
      rw [arcBand_zero_fst, rho_half, mul_one]

/-- For the bands `L₁` and `L₂` of scales `1` and `3/2`, which end over the same marked point
`((0, 1), 0)`: in the stack of `L₂` on top of `L₁` the band `L₁` arrives over that point below
the band `L₂`, and in the stack of `L₁` on top of `L₂` it does not. -/
theorem arrivesBelowAt_stack_of_thickBand {z₁ z₂ : ℝ}
    (L₁ L₂ : MarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree)
    (h₁ : L₁.1 = thickBand 1 z₁ '' bandRect) (h₂ : L₂.1 = thickBand (3 / 2) z₂ '' bandRect) :
    ArrivesBelowAt ((pt 0 1, (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) (pt 0 (-(3 / 4)), 0)
        (pt 0 (-(3 / 2)), 0) (L₁.stack L₂).1 ∧
      ¬ArrivesBelowAt ((pt 0 1, (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) (pt 0 (-(3 / 4)), 0)
        (pt 0 (-(3 / 2)), 0) (L₂.stack L₁).1 := by
  have e12 : (L₂.stack L₁).1 = thickBand 1 (Real.exp z₁) '' bandRect ∪
      thickBand (3 / 2) (-Real.exp (-z₂)) '' bandRect := by
    show Prod.map id Height.up '' L₁.1 ∪ Prod.map id Height.down '' L₂.1 = _
    rw [h₁, h₂, image_image, image_image]
    rfl
  have e21 : (L₁.stack L₂).1 = thickBand 1 (-Real.exp (-z₁)) '' bandRect ∪
      thickBand (3 / 2) (Real.exp z₂) '' bandRect := by
    show Prod.map id Height.up '' L₂.1 ∪ Prod.map id Height.down '' L₁.1 = _
    rw [h₁, h₂, image_image, image_image, union_comm]
    rfl
  have h1 := Real.exp_pos z₁
  have h2 := Real.exp_pos (-z₂)
  have h3 := Real.exp_pos (-z₁)
  have h4 := Real.exp_pos z₂
  rw [e12, e21, arrivesBelowAt_two_thickBand_iff, arrivesBelowAt_two_thickBand_iff]
  exact ⟨by linarith, by linarith⟩

/-- Links of the thickened half-plane with its three marked points which have the same isotopy
class have their pieces arriving over the marked point `((0, 1), 0)` in the same order. -/
theorem MarkedLinkClass.arrivesBelowAt_thick_iff_of_mk_eq
    {L L' : MarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree}
    (h : MarkedLinkClass.mk L = MarkedLinkClass.mk L') :
    ArrivesBelowAt ((pt 0 1, (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) (pt 0 (-(3 / 4)), 0)
        (pt 0 (-(3 / 2)), 0) L.1 ↔
      ArrivesBelowAt ((pt 0 1, (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) (pt 0 (-(3 / 4)), 0)
        (pt 0 (-(3 / 2)), 0) L'.1 := by
  have := t2Space_euclideanHalfSpace 2
  exact MarkedLinkClass.arrivesBelowAt_iff_of_mk_eq finite_thickMarkedThree
    (b₁ := (pt 0 1, (0 : ℝ))) (b₂ := (pt 0 (-(3 / 4)), 0)) (b₃ := (pt 0 (-(3 / 2)), 0))
    ⟨Or.inr (Or.inr rfl), rfl⟩ ⟨Or.inl rfl, rfl⟩ ⟨Or.inr (Or.inl rfl), rfl⟩
    (fun e => by
      have := pt_zero_eq_iff.1 (congrArg Prod.fst e)
      norm_num at this)
    (fun e => by
      have := pt_zero_eq_iff.1 (congrArg Prod.fst e)
      norm_num at this)
    (fun b hb z => mem_boundary_of_mem_thickMarkedThree hb z) h

/-- The classes of the bands of scales `1` and `3/2`, which end over the same marked point
`((0, 1), 0)`, do not commute: the two stacks have different isotopy classes. -/
theorem MarkedLinkClass.mk_stack_ne_of_thickBand {z₁ z₂ : ℝ}
    (L₁ L₂ : MarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree)
    (h₁ : L₁.1 = thickBand 1 z₁ '' bandRect) (h₂ : L₂.1 = thickBand (3 / 2) z₂ '' bandRect) :
    MarkedLinkClass.mk (L₁.stack L₂) ≠ MarkedLinkClass.mk (L₂.stack L₁) := fun heq =>
  (arrivesBelowAt_stack_of_thickBand L₁ L₂ h₁ h₂).2
    ((MarkedLinkClass.arrivesBelowAt_thick_iff_of_mk_eq heq).1
      (arrivesBelowAt_stack_of_thickBand L₁ L₂ h₁ h₂).1)

/-- The thickened half-plane has dimension three, not two. -/
theorem finrank_thick_ne_two : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) ≠ 2 := by
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self]
  norm_num

end Thick

end Skein
