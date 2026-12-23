/-
Spheres from capped tori in general position.
-/
import Canon.Lemmas.DiscEmbedding.GeneralData
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordDiscCount

/-!
# Dual spheres from capped tori

A finite family of capped tori meeting one another only over interior points of their caps,
transversely and without triple points in one of them, and meeting a family of discs only there
and each disc once at the point over `(1, 1)` of the torus of its index, gives framed immersed
spheres dual to the discs, with vanishing intersection and self-intersection numbers.

## Main definitions

* `SimplyConnectedFour.IsCliffordSystem`: the capped tori.

## Main results

* `SimplyConnectedFour.hasIntersectionNumber_core_self`: a sphere against its own pushoffs.
* `SimplyConnectedFour.hasIntersectionNumber_of_transverse`: a map transverse to a core.
* `SimplyConnectedFour.IsCliffordSystem.exists_spheres`: the spheres.
-/

open Set Function Filter Topology Metric Module Manifold
open DiscEmbedding (contMDiff_toFun exists_injOn finsum_mem_offDiag eventually_forall_meeting)
open HandleCalculus.Wall (squash norm_squash_lt)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

attribute [local instance] Manifold.HalfSpace.SphereModel.fact_finrank

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-! ### Pushoffs -/

omit [T2Space M] in
/-- A nearby pushoff does not meet the core near the diagonal. -/
theorem exists_nhds_diagonal_core (g : FramedImmersedSphere M) :
    ∃ V : Set (S2 × S2), IsOpen V ∧ (∀ x, (x, x) ∈ V) ∧
      ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ p ∈ V, g.core p.1 = g.pushoff v p.2 → v = 0 := by
  set D : Set ((S2 × S2) × EuclideanSpace ℝ (Fin 2)) :=
    interior {z | g.core z.1.1 = g.pushoff z.2 z.1.2 → z.2 = 0}
  have hsub : diagonal S2 ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ D := by
    rintro ⟨⟨x, y⟩, v⟩ ⟨rfl : x = y, rfl : v = 0⟩
    obtain ⟨W, hW, hinj⟩ := exists_injOn g (x, 0)
    have h1 : ∀ᶠ z : (S2 × S2) × EuclideanSpace ℝ (Fin 2) in 𝓝 ((x, x), 0),
        (z.1.1, (0 : EuclideanSpace ℝ (Fin 2))) ∈ W ∧ (z.1.2, z.2) ∈ W :=
      ((continuous_fst.fst.prodMk continuous_const).continuousAt.eventually_mem hW).and
        ((continuous_fst.snd.prodMk continuous_snd).continuousAt.eventually_mem hW)
    exact mem_interior_iff_mem_nhds.2
      (h1.mono fun z hz he => (Prod.mk.inj (hinj hz.1 hz.2 he)).2.symm)
  obtain ⟨V, W, hV, hW, hdV, hW0, hVW⟩ :=
    generalized_tube_lemma isCompact_diagonal isCompact_singleton isOpen_interior hsub
  exact ⟨V, hV, fun x => hdV rfl, mem_of_superset (hW.mem_nhds (hW0 rfl))
    fun v hv p hp he => interior_subset (hVW (⟨hp, hv⟩ : (p, v) ∈ V ×ˢ W)) he⟩

/-- **A sphere against its own pushoffs** has number zero when the signs over ordered double
points add up to zero. -/
theorem hasIntersectionNumber_core_self (g : FramedImmersedSphere M)
    (o : Manifold.Orientation (𝓡∂ 4) M)
    (h0 : ∑ᶠ p ∈ {p : S2 × S2 | p.1 ≠ p.2},
      intersectionSign (sphereOrientation 2) (sphereOrientation 2) o g.core g.core p.1 p.2 = 0) :
    g.HasIntersectionNumber o (sphereOrientation 2) g.core 0 := by
  obtain ⟨V, hV, hdV, hVv⟩ := exists_nhds_diagonal_core g
  set O : Set (S2 × S2) := {p | p.1 ≠ p.2}
  have hO : IsOpen O := isOpen_ne_fun continuous_fst continuous_snd
  have hVc : IsCompact Vᶜ := hV.isClosed_compl.isCompact
  have hVO : Vᶜ ⊆ O := fun p hp he => hp (by rcases p with ⟨x, y⟩; exact (show x = y from he) ▸ hdV x)
  obtain ⟨W, hW, hdW, hWv⟩ := DiscEmbedding.exists_nhds_diagonal g
  have hmeet : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ p ∈ O,
      g.core p.1 = g.toFun (p.2, v) → p ∈ Vᶜ ∪ Wᶜ := by
    filter_upwards [hVv, hWv] with v hv hw p hp he
    by_contra hc
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hc
    obtain rfl := hv p hc.1 he
    exact hp (hw p hc.2 he)
  have hper := eventually_forall_meeting (sphereOrientation 2) (sphereOrientation 2) o
    (F := fun z : S2 × EuclideanSpace ℝ (Fin 2) => g.core z.1) (G := g.toFun)
    ((DiscEmbedding.contMDiff_pushoff g 0).comp contMDiff_fst) (contMDiff_toFun g) (by simp)
    (O := O) (K := Vᶜ ∪ Wᶜ) hO (hVc.union hW.isClosed_compl.isCompact)
    (union_subset hVO fun p hp he => hp (by
      rcases p with ⟨x, y⟩; exact (show x = y from he) ▸ hdW x))
    hmeet (fun p hp he => g.doublePoints.2 p.1 trivial p.2 trivial hp he)
  rw [FramedImmersedSphere.HasIntersectionNumber]
  filter_upwards [nhdsWithin_le_nhds hper, nhdsWithin_le_nhds hVv, self_mem_nhdsWithin]
    with v hv hvV (hv0 : v ≠ 0)
  have hne : ∀ x y, g.core x = g.pushoff v y → x ≠ y := fun x y he hxy =>
    hv0 (hvV (x, y) (hxy ▸ hdV x) he)
  refine ⟨fun x y he => hv.2.1 (x, y) (hne x y he) he, ?_⟩
  unfold intersectionNumber
  rw [← finsum_mem_univ, ← finsum_mem_inter_support]
  refine Eq.trans ?_ (hv.2.2.trans h0)
  rw [← finsum_mem_inter_support _ O]
  refine finsum_mem_congr (Set.ext fun p => ⟨fun hp => ⟨?_, hp.2⟩, fun hp => ⟨trivial, hp.2⟩⟩)
    fun _ _ => rfl
  exact hne p.1 p.2 (by
    by_contra he
    exact hp.2 (intersectionSign_of_ne he))

/-- **A map transverse to a core** has the core's number with the pushoffs, when its meetings
with nearby pushoffs stay in a compact part. -/
theorem hasIntersectionNumber_of_transverse {A : Type*} [TopologicalSpace A] [T2Space A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A] [IsManifold (𝓡 2) 1 A] {f : A → M}
    (hf : ContMDiff (𝓡 2) (𝓡∂ 4) 1 f) (g : FramedImmersedSphere M)
    (o : Manifold.Orientation (𝓡∂ 4) M) (oA : Manifold.Orientation (𝓡 2) A) {KA : Set A}
    (hKA : IsCompact KA) (hK : ∀ a p, f a = g.toFun p → a ∈ KA)
    (ht : Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) f g.core) {k : ℤ}
    (hk : intersectionNumber oA (sphereOrientation 2) o f g.core = k) :
    g.HasIntersectionNumber o oA f k := by
  have hper := eventually_forall_meeting oA (sphereOrientation 2) o
    (F := fun z : A × EuclideanSpace ℝ (Fin 2) => f z.1) (G := g.toFun)
    (hf.comp contMDiff_fst) (contMDiff_toFun g) (by simp)
    (w₀ := (0 : EuclideanSpace ℝ (Fin 2))) (O := univ) (K := KA ×ˢ univ)
    isOpen_univ (hKA.prod isCompact_univ) (subset_univ _)
    (Eventually.of_forall fun v p _ he => ⟨hK p.1 (p.2, v) he, trivial⟩)
    (fun p _ he => ht p.1 p.2 he)
  rw [FramedImmersedSphere.HasIntersectionNumber]
  filter_upwards [nhdsWithin_le_nhds hper] with v hv
  refine ⟨fun x y he => hv.2.1 (x, y) trivial he, ?_⟩
  have h := hv.2.2
  simp only [mem_univ, finsum_true] at h
  exact h.trans hk

/-! ### The system -/

variable {κ : Type*} {f : κ → EuclideanSpace ℝ (Fin 2) → M} {Γ : κ → ℂ × ℂ → M}

/-- Capped tori in general position, with their discs. -/
structure IsCliffordSystem (f : κ → EuclideanSpace ℝ (Fin 2) → M) (Γ : κ → ℂ × ℂ → M) : Prop where
  isLocalDiffeomorphAt : ∀ k, ∀ w ∈ cappedTorus,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Γ k) w
  meeting : ∀ k l, ∀ w ∈ cappedTorus, ∀ w' ∈ cappedTorus, Γ k w = Γ l w' →
    (k = l ∧ w = w') ∨ (w.1 = -1 ∧ ‖w.2‖ < 1) ∧ w'.1 = -1 ∧ ‖w'.2‖ < 1
  transverse : ∀ k l z z', (k = l → z ≠ z') → capMap (Γ k) z = capMap (Γ l) z' →
    Surjective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) (capMap (Γ k)) (capMap (Γ l)) z z')
  not_triple : ∀ k a b c, a ≠ b → a ≠ c → b ≠ c → capMap (Γ k) a = capMap (Γ k) c →
    capMap (Γ k) b ≠ capMap (Γ k) c
  smooth_disc : ∀ l, ContMDiff (𝓡 2) (𝓡∂ 4) 1 (f l)
  disc_meeting : ∀ k l a, ∀ w ∈ cappedTorus, f l a = Γ k w → w = (1, 1) ∨ w.1 = -1 ∧ ‖w.2‖ < 1
  transverse_cap : ∀ k l a z, f l a = capMap (Γ k) z →
    Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) (f l) (capMap (Γ k)) a z)
  transverse_east : ∀ k l a, f l a = eastMap (Γ k) 0 →
    Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) (f l) (eastMap (Γ k)) a 0)

namespace IsCliffordSystem

variable (h : IsCliffordSystem f Γ)

include h

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- A map of the system is smooth near the capped torus. -/
theorem eventually_smooth (k : κ) : ∀ w ∈ cappedTorus,
    ∀ᶠ v in 𝓝 w, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 (Γ k) v := fun w hw => by
  obtain ⟨φ, hwφ, hφ⟩ := h.isLocalDiffeomorphAt k w hw
  filter_upwards [φ.open_source.mem_nhds hwφ] with v hv
  exact ((show IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Γ k) v from
    ⟨φ, hv, hφ⟩).contMDiffAt).of_le (by simp)

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- The excused pairs of one capped torus. -/
theorem exists_excused (k : κ) :
    ∃ E : Set ((ℂ × ℂ) × (ℂ × ℂ)), IsOpen E ∧ (∀ w ∈ cappedTorus, (w, w) ∈ E) ∧
      ∀ p ∈ E, Γ k p.1 = Γ k p.2 → p.1 = p.2 := by
  refine ⟨interior {p | Γ k p.1 = Γ k p.2 → p.1 = p.2}, isOpen_interior, fun w hw => ?_,
    fun p hp => (interior_subset hp :)⟩
  obtain ⟨φ, hwφ, hφ⟩ := h.isLocalDiffeomorphAt k w hw
  refine mem_interior_iff_mem_nhds.2 (mem_of_superset
    (prod_mem_nhds (φ.open_source.mem_nhds hwφ) (φ.open_source.mem_nhds hwφ)) fun p hp he => ?_)
  exact φ.toPartialEquiv.injOn hp.1 hp.2 ((hφ hp.1).symm.trans (he.trans (hφ hp.2)))

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- A capped torus against itself. -/
theorem exists_capMeetings_self (k : κ) :
    ∃ E, E.Nonempty ∧ CapMeetings (Γ k) (Γ k) E := by
  obtain ⟨E, hE, hd, heq⟩ := h.exists_excused k
  have h1 : ((-1 : ℂ), (0 : ℂ)) ∈ cappedTorus := Or.inr ⟨rfl, mem_closedBall_self zero_le_one⟩
  refine ⟨E, ⟨_, hd _ h1⟩, ⟨h.eventually_smooth k, h.eventually_smooth k, hE, heq, fun _ => hd,
    fun w hw w' hw' he => ?_, fun z z' hne he => h.transverse k k z z' (fun _ => hne ⟨_, hd _ h1⟩) he⟩⟩
  rcases h.meeting k k w hw w' hw' he with ⟨-, rfl⟩ | hc
  exacts [Or.inl (hd w hw), Or.inr hc]

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- Two capped tori. -/
theorem capMeetings {k l : κ} (hkl : k ≠ l) : CapMeetings (Γ k) (Γ l) ∅ where
  smooth := h.eventually_smooth k
  smooth' := h.eventually_smooth l
  isOpen := isOpen_empty
  eq_of_mem := fun _ hp => hp.elim
  diagonal := fun he => absurd he not_nonempty_empty
  meeting := fun w hw w' hw' he =>
    Or.inr ((h.meeting k l w hw w' hw' he).resolve_left fun hh => hkl hh.1)
  transverse := fun z z' _ he => h.transverse k l z z' (fun e => absurd e hkl) he

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- No three points of the folded sphere have one image. -/
theorem eventually_encard_le (k : κ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q, (univ ∩ (fun x : S2 => Γ k (foldCore t x)) ⁻¹' {q}).encard ≤ 2 := by
  obtain ⟨E, hE, hd, heq⟩ := h.exists_excused k
  set B : Set ((ℂ × ℂ) × (ℂ × ℂ) × (ℂ × ℂ)) := interior {p | Γ k p.1 = Γ k p.2.2 →
    Γ k p.2.1 = Γ k p.2.2 → p.1 = p.2.1 ∨ p.1 = p.2.2 ∨ p.2.1 = p.2.2}
  have hsub : cappedTorus ×ˢ (cappedTorus ×ˢ cappedTorus) ⊆ B := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    by_cases hab : a = b
    · subst hab
      have hp : Continuous fun p : (ℂ × ℂ) × (ℂ × ℂ) × (ℂ × ℂ) => (p.1, p.2.1) := by fun_prop
      exact mem_of_superset (hp.continuousAt.preimage_mem_nhds (hE.mem_nhds (hd a ha)))
        fun p hp h1 h2 => Or.inl (heq _ hp (h1.trans h2.symm))
    by_cases hac : a = c
    · subst hac
      have hp : Continuous fun p : (ℂ × ℂ) × (ℂ × ℂ) × (ℂ × ℂ) => (p.1, p.2.2) := by fun_prop
      exact mem_of_superset (hp.continuousAt.preimage_mem_nhds (hE.mem_nhds (hd a ha)))
        fun p hp h1 _ => Or.inr (Or.inl (heq _ hp h1))
    by_cases hbc : b = c
    · subst hbc
      have hp : Continuous fun p : (ℂ × ℂ) × (ℂ × ℂ) × (ℂ × ℂ) => (p.2.1, p.2.2) := by fun_prop
      exact mem_of_superset (hp.continuousAt.preimage_mem_nhds (hE.mem_nhds (hd b hb)))
        fun p hp _ h2 => Or.inr (Or.inr (heq _ hp h2))
    have hno : ¬(Γ k a = Γ k c ∧ Γ k b = Γ k c) := by
      rintro ⟨h1, h2⟩
      obtain ⟨⟨ea, na⟩, ec, nc⟩ :=
        (h.meeting k k a ha c hc h1).resolve_left fun hh => hac hh.2
      obtain ⟨⟨eb, nb⟩, -⟩ := (h.meeting k k b hb c hc h2).resolve_left fun hh => hbc hh.2
      obtain ⟨za, rfl⟩ := exists_capPoint_eq ea na
      obtain ⟨zb, rfl⟩ := exists_capPoint_eq eb nb
      obtain ⟨zc, rfl⟩ := exists_capPoint_eq ec nc
      exact h.not_triple k za zb zc (fun e => hab (by rw [e])) (fun e => hac (by rw [e]))
        (fun e => hbc (by rw [e])) h1 h2
    have hcont : ∀ w ∈ cappedTorus, ContinuousAt (Γ k) w := fun w hw =>
      (h.isLocalDiffeomorphAt k w hw).contMDiffAt.continuousAt
    have hc' : ContinuousAt (fun p : (ℂ × ℂ) × (ℂ × ℂ) × (ℂ × ℂ) =>
        ((Γ k p.1, Γ k p.2.2), Γ k p.2.1, Γ k p.2.2)) (a, b, c) := by
      have h3 : ContinuousAt (fun p : (ℂ × ℂ) × (ℂ × ℂ) × (ℂ × ℂ) => Γ k p.2.2) (a, b, c) :=
        (hcont c hc).comp' (by fun_prop)
      exact (((hcont a ha).comp' continuousAt_fst).prodMk h3).prodMk
        (((hcont b hb).comp' (by fun_prop)).prodMk h3)
    exact mem_of_superset (hc'.preimage_mem_nhds
      ((((isClosed_diagonal (X := M)).prod isClosed_diagonal)).isOpen_compl.mem_nhds
        fun hh => hno ⟨hh.1, hh.2⟩)) fun p hp h1 h2 => absurd ⟨h1, h2⟩ hp
  obtain ⟨V₁, V₂, hV₁, hV₂, hK₁, hK₂, hVB⟩ := generalized_tube_lemma isCompact_cappedTorus
    (isCompact_cappedTorus.prod isCompact_cappedTorus) isOpen_interior hsub
  obtain ⟨V₃, V₄, hV₃, hV₄, hK₃, hK₄, hVB'⟩ :=
    generalized_tube_lemma isCompact_cappedTorus isCompact_cappedTorus hV₂ hK₂
  filter_upwards [eventually_foldCore_mem ((hV₁.inter hV₃).inter hV₄)
    (subset_inter (subset_inter hK₁ hK₃) hK₄), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with t ht (ht0 : 0 < t) (ht1 : t < 1) q
  by_contra hle
  obtain ⟨s, hs, hcard⟩ := exists_subset_encard_eq (k := 3)
    (Order.add_one_le_of_lt (not_le.1 hle) : (3 : ℕ∞) ≤ _)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := encard_eq_three.1 hcard
  have hx : Γ k (foldCore t x) = q := (hs (mem_insert _ _)).2
  have hy : Γ k (foldCore t y) = q := (hs (mem_insert_of_mem _ (mem_insert _ _))).2
  have hz : Γ k (foldCore t z) = q := (hs (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))).2
  have hp : (foldCore t x, foldCore t y, foldCore t z) ∈ B := hVB ⟨(ht x).1.1,
    hVB' (⟨(ht y).1.2, (ht z).2⟩ : (foldCore t y, foldCore t z) ∈ V₃ ×ˢ V₄)⟩
  have hinj := injective_foldCore ht0 ht1
  rcases interior_subset hp (hx.trans hz.symm) (hy.trans hz.symm) with e | e | e
  exacts [hxy (hinj e), hxz (hinj e), hyz (hinj e)]

/-- **Spheres from the system.** -/
theorem exists_spheres [Finite κ] (hint : ∀ m : M, (𝓡∂ 4).IsInteriorPoint m)
    (o : Manifold.Orientation (𝓡∂ 4) M) {C : Set M} (hC : ∀ k, MapsTo (Γ k) cappedTorus (interior C))
    (hproper : ∀ l, IsCompact (f l ⁻¹' C)) (n : κ → κ → ℤ)
    (hn : ∀ k l, ∀ oT : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ,
      oT.Preserves (sphereOrientation 2) eastPoint →
      ∑ᶠ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ eastDomain,
        intersectionSign (Manifold.Orientation.euclidean 2) oT o (f k) (eastMap (Γ l)) p.1 p.2 =
        n k l) :
    ∃ g : κ → FramedImmersedSphere M, (∀ k p, (g k).toFun p ∈ C) ∧
      (∀ k l, (g l).HasIntersectionNumber o (Manifold.Orientation.euclidean 2) (f k) (n k l)) ∧
      (∀ k l, (g l).HasIntersectionNumber o (sphereOrientation 2) (g k).core 0) ∧
      ∀ k, selfIntersectionNumber (sphereOrientation 2) o (g k).core = 0 := by
  classical
  obtain ⟨oT, hoT⟩ := exists_preserves_eastPoint
  choose E hEne hEm using h.exists_capMeetings_self
  have hdisc : ∀ k l, DiscMeetings (f k) (Γ l) := fun k l =>
    ⟨h.smooth_disc k, h.eventually_smooth l, ⟨f k ⁻¹' C, hproper k, fun w hw =>
      mem_of_superset ((h.isLocalDiffeomorphAt l w hw).contMDiffAt.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (hC l hw))) fun v hv a he =>
          interior_subset (s := C) (show f k a ∈ interior C from he ▸ hv)⟩,
      h.disc_meeting l k, h.transverse_cap l k, h.transverse_east l k⟩
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => pow_pos hs 2⟩
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∀ k, _) ∧ (∀ kl : {p : κ × κ // p.1 ≠ p.2}, _) ∧
      (∀ kl : κ × κ, _) ∧ ∀ k, _ :=
    (eventually_all.2 fun k => eventually_foldCore_meetings (hEm k) o).and
      ((eventually_all.2 fun kl : {p : κ × κ // p.1 ≠ p.2} =>
        eventually_foldCore_meetings (h.capMeetings kl.2) o).and
      ((eventually_all.2 fun kl : κ × κ =>
        eventually_disc_meetings (hdisc kl.1 kl.2) (Manifold.Orientation.euclidean 2) hoT o).and
      (eventually_all.2 fun k => (hsq.eventually
        ((h.eventually_encard_le k).and (eventually_exists_foldedSphere
          (h.isLocalDiffeomorphAt k) hint isOpen_interior (hC k)))))))
  obtain ⟨s, hself, hcross, hf, hg⟩ := hev.exists
  have hdp : ∀ k, HasTransverseDoublePointsOn (𝓡 2) (fun x : S2 => Γ k (foldCore (s ^ 2) x)) univ :=
    fun k => ⟨(hg k).1, fun x _ y _ hne he => (hself k).2.1 (x, y) (fun _ => hne) he⟩
  choose g hgc hgC using fun k => (hg k).2 (hdp k)
  have hset : ∀ k, countedPairs (α := S2) (E k) = {p : S2 × S2 | p.1 ≠ p.2} := fun k => by
    simp [countedPairs, hEne k]
  have h0 : ∀ k, ∑ᶠ p ∈ {p : S2 × S2 | p.1 ≠ p.2}, intersectionSign (sphereOrientation 2)
      (sphereOrientation 2) o (g k).core (g k).core p.1 p.2 = 0 := fun k => by
    rw [hgc k, ← hset k]
    exact (hself k).2.2
  refine ⟨g, fun k p => interior_subset (hgC k (mem_range_self p)), fun k l => ?_, fun k l => ?_,
    fun k => ?_⟩
  · refine hasIntersectionNumber_of_transverse (h.smooth_disc k) (g l) o _ (hproper k)
      (fun a p he => show f k a ∈ C from he ▸ interior_subset (hgC l (mem_range_self p))) ?_ ?_
    · rw [hgc l]
      exact (hf (k, l)).1
    · rw [hgc l, (hf (k, l)).2.2, hn k l oT hoT]
  · by_cases hkl : k = l
    · subst hkl
      exact hasIntersectionNumber_core_self (g k) o (h0 k)
    · obtain ⟨-, ht, hs⟩ := hcross ⟨(k, l), hkl⟩
      refine hasIntersectionNumber_of_transverse (f := (g k).core)
        (DiscEmbedding.contMDiff_pushoff (g k) 0) (g l) o _
        isCompact_univ (fun _ _ _ => trivial) ?_ ?_
      · rw [hgc l, hgc k]
        exact fun a b he => ht (a, b) (fun he' => absurd he' not_nonempty_empty) he
      · rw [hgc l, hgc k, intersectionNumber, ← finsum_mem_univ]
        convert hs using 2
        simp [countedPairs]
  · unfold selfIntersectionNumber
    rw [finsum_mem_offDiag, h0 k, Int.zero_ediv]

end IsCliffordSystem

end SimplyConnectedFour
