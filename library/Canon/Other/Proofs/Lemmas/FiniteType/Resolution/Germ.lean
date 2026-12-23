import Canon.Other.Proofs.Lemmas.FiniteType.ImmersionDeformation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Germs of resolving families

What a resolving family says near the time `0` of the singular link: its members at small positive
times are links, all of one class, whose branches at each double point are separated at first
order to the side of the sign. Also some algebra of positive frames of a three-dimensional space.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Module

namespace Canon

section Frame

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {o : Orientation ℝ E (Fin (finrank ℝ E))} {h : finrank ℝ E = 3} {u v w w' : E}

/-- The third vectors that complete two vectors to a positive frame are those on which one linear
functional is positive; when the two are exchanged the functional changes its sign. -/
theorem exists_frame_functional (o : Orientation ℝ E (Fin (finrank ℝ E))) (h : finrank ℝ E = 3) :
    ∃ g : E [⋀^Fin 3]→ₗ[ℝ] ℝ, g ≠ 0 ∧
      ∀ u v w, IsPositiveFrame o (![u, v, w] ∘ Fin.cast h) ↔ 0 < g ![u, v, w] := by
  induction o using Module.Ray.ind with | h f hf => ?_
  refine ⟨f.domDomCongr (finCongr h), fun h0 => hf ?_, fun u v w => ?_⟩
  · ext x
    have := congrArg (fun g => g (x ∘ Fin.cast h.symm)) h0
    exact this
  · rw [isPositiveFrame_rayOfNeZero]
    rfl

/-- A value of a form is linear in the third vector. -/
theorem alternating_three_combo (g : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (u v w w' : E) (r s : ℝ) :
    g ![u, v, r • w + s • w'] = r * g ![u, v, w] + s * g ![u, v, w'] := by
  have e : ∀ x : E, Function.update ![u, v, 0] 2 x = ![u, v, x] := fun x => by
    ext i
    fin_cases i <;> simp
  rw [← e (r • w + s • w'), g.map_update_add, g.map_update_smul, g.map_update_smul, e, e]
  rfl

/-- Convex combinations of third vectors of positive frames are third vectors of positive
frames. -/
theorem IsPositiveFrame.combo {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hw : IsPositiveFrame o (![u, v, w] ∘ Fin.cast h))
    (hw' : IsPositiveFrame o (![u, v, w'] ∘ Fin.cast h)) :
    IsPositiveFrame o (![u, v, (1 - r) • w + r • w'] ∘ Fin.cast h) := by
  obtain ⟨g, -, hg⟩ := exists_frame_functional o h
  rw [hg] at hw hw' ⊢
  rw [alternating_three_combo]
  rcases hr.1.eq_or_lt with rfl | hr0
  · simpa using hw
  · nlinarith [mul_pos hr0 hw', mul_nonneg (sub_nonneg.2 hr.2) hw.le]

/-- A positive multiple of the third vector keeps a frame positive. -/
theorem IsPositiveFrame.smul_third {r : ℝ} (hr : 0 < r)
    (hw : IsPositiveFrame o (![u, v, w] ∘ Fin.cast h)) :
    IsPositiveFrame o (![u, v, r • w] ∘ Fin.cast h) := by
  obtain ⟨g, -, hg⟩ := exists_frame_functional o h
  rw [hg] at hw ⊢
  have := alternating_three_combo g u v w w r 0
  rw [zero_smul, add_zero, zero_mul, add_zero] at this
  rw [this]
  exact mul_pos hr hw

/-- Exchanging the first two vectors and negating the third keeps a frame positive. -/
theorem IsPositiveFrame.swap_neg (hw : IsPositiveFrame o (![u, v, w] ∘ Fin.cast h)) :
    IsPositiveFrame o (![v, u, -w] ∘ Fin.cast h) := by
  obtain ⟨g, -, hg⟩ := exists_frame_functional o h
  rw [hg] at hw ⊢
  have h1 : g ![v, u, -w] = -g ![u, v, -w] := by
    rw [← g.map_swap (v := ![u, v, -w]) (show (0 : Fin 3) ≠ 1 by decide)]
    congr 1
    ext i
    fin_cases i <;> rfl
  have h2 := alternating_three_combo g u v w w (-1) 0
  rw [zero_smul, add_zero, zero_mul, add_zero, neg_one_smul] at h2
  rw [h1, h2]
  linarith

/-- The vectors of a positive frame are independent. -/
theorem IsPositiveFrame.linearIndependent_three
    (hw : IsPositiveFrame o (![u, v, w] ∘ Fin.cast h)) : LinearIndependent ℝ ![u, v, w] := by
  obtain ⟨g, -, hg⟩ := exists_frame_functional o h
  rw [hg] at hw
  by_contra hdep
  rw [g.map_linearDependent _ hdep] at hw
  exact lt_irrefl _ hw

end Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}

/-- A proper immersion that passes through no point twice is a link. -/
theorem isProperLinkFamily_of_forall_isSame {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}
    (h : IsProperImmersionFamily J circle arc)
    (hinj : ∀ p q : ComponentParam c a, p.IsValid → q.IsValid →
      p.point circle arc = q.point circle arc → p.IsSame q) :
    IsProperLinkFamily J circle arc where
  toIsProperImmersionFamily := h
  circle_injective i j s t hst := by
    obtain ⟨hij, hk⟩ := hinj (Sum.inl i, s) (Sum.inl j, t) trivial trivial hst
    exact ⟨Sum.inl_injective hij, hk⟩
  arc_injective i j s hs t ht hst := by
    obtain ⟨hij, hk⟩ := hinj (Sum.inr i, s) (Sum.inr j, t) hs ht hst
    exact ⟨Sum.inr_injective hij, hk.symm⟩
  disjoint i j s t ht hst := Sum.inl_ne_inr (hinj (Sum.inl i, s) (Sum.inr j, t) trivial ht hst).1

/-- Links with the same points at the same parameters have one class. -/
theorem ProperLink.type_congr {L L' : ProperLink J M c a} (hc : ∀ i t, L.circle i t = L'.circle i t)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.arc i t = L'.arc i t) : L.type = L'.type :=
  Quot.sound (.rel _ _ ⟨fun i q => L.circle i q.2, fun i q => L.arc i q.2,
    fun i => (L.isProperLinkFamily.circle_smooth i).comp contDiff_snd.contMDiff,
    fun i => (L.isProperLinkFamily.arc_smooth i).comp contDiff_snd.contMDiff.contMDiffOn
      fun _ hq => hq.2,
    fun _ => L.isProperLinkFamily, fun _ _ => ⟨rfl, rfl⟩, fun i t => ⟨rfl, hc i t⟩,
    fun i t ht => ⟨rfl, ha i t ht⟩⟩)

/-- A smooth family of links on `[0, 1]` that keeps the ends of the arcs joins links of one
class. -/
theorem ProperLink.type_eq_of_family {U : Fin c ⊕ Fin a → Set (ℝ × ℝ)}
    {F : Fin c ⊕ Fin a → ℝ × ℝ → M}
    (hmem : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ componentDomain k, (u, t) ∈ U k)
    (hF : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (F k) (U k ∩ univ ×ˢ componentDomain k))
    (hlink : ∀ u ∈ Icc (0 : ℝ) 1, IsProperLinkFamily J (fun i t => F (Sum.inl i) (u, t))
      fun i t => F (Sum.inr i) (u, t))
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ ({0, 1} : Set ℝ),
      F (Sum.inr i) (u, t) = F (Sum.inr i) (0, t))
    {L L' : ProperLink J M c a} (hc : ∀ i t, L.circle i t = F (Sum.inl i) (0, t))
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.arc i t = F (Sum.inr i) (0, t))
    (hc' : ∀ i t, L'.circle i t = F (Sum.inl i) (1, t))
    (ha' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L'.arc i t = F (Sum.inr i) (1, t)) :
    L.type = L'.type := by
  set σ := Real.smoothTransition
  have hI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hs : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun q : ℝ × ℝ => F k (σ q.1, q.2))
      (univ ×ˢ componentDomain k) := fun k =>
    (hF k).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      contDiff_snd).contMDiff.contMDiffOn
      fun q hq => ⟨hmem k _ (hI q.1) _ hq.2, mem_univ _, hq.2⟩
  refine Quot.sound (.rel _ _ ⟨fun i q => F (Sum.inl i) (σ q.1, q.2),
    fun i q => F (Sum.inr i) (σ q.1, q.2),
    fun i => contMDiffOn_univ.1 (by simpa using hs (Sum.inl i)),
    fun i => hs (Sum.inr i), fun u => hlink _ (hI u), fun i u => ⟨?_, ?_⟩, fun i t => ⟨?_, ?_⟩,
    fun i t ht => ⟨?_, ?_⟩⟩)
  · exact (hend _ (hI u) i 0 (by simp)).trans (ha i 0 (by simp)).symm
  · exact (hend _ (hI u) i 1 (by simp)).trans (ha i 1 (by simp)).symm
  · simp only [σ, Real.smoothTransition.zero, hc]
  · simp only [σ, Real.smoothTransition.one, hc']
  · simp only [σ, Real.smoothTransition.zero, ha i t ht]
  · simp only [σ, Real.smoothTransition.one, ha' i t ht]

namespace SingularProperLink

variable (S : SingularProperLink J M c a) (o : ManifoldOrientation J M)
  (ε : S.doublePoints → ℤˣ)

/-- A germ of a resolving family for the signs `ε`: a deformation of `S` for times in `[0, δ]`
whose members at positive times are links, and which at each double point separates the branches
at first order to the side of the sign. -/
structure IsResolvingGerm (δ : ℝ) (U : Fin c ⊕ Fin a → Set (ℝ × ℝ))
    (F : Fin c ⊕ Fin a → ℝ × ℝ → M) : Prop where
  pos : 0 < δ
  isDeformation : IsImmersionDeformation J S.circle S.arc U (Icc 0 δ) 0 F
  isProperLinkFamily : ∀ u ∈ Ioc 0 δ, IsProperLinkFamily J (fun i t => F (Sum.inl i) (u, t))
    fun i t => F (Sum.inr i) (u, t)
  positive : ∀ (x : S.doublePoints) (p q : ComponentParam c a), p.IsValid → q.IsValid →
    p.point S.circle S.arc = x → q.point S.circle S.arc = x → ¬p.IsSame q →
      ∃ h : finrank ℝ E = 3, IsPositiveFrame (if ε x = 1 then o.orient x else -o.orient x)
        (![p.velocity J S.circle S.arc, q.velocity J S.circle S.arc,
          velocityWithin J (fun u : ℝ => F p.1 (u, p.2)) univ 0 -
            velocityWithin J (fun u : ℝ => F q.1 (u, q.2)) univ 0] ∘ Fin.cast h)

variable {S o ε} {δ : ℝ} {U : Fin c ⊕ Fin a → Set (ℝ × ℝ)} {F : Fin c ⊕ Fin a → ℝ × ℝ → M}

/-- The member of a germ at a positive time. -/
def IsResolvingGerm.link (h : S.IsResolvingGerm o ε δ U F) {u : ℝ} (hu : u ∈ Ioc 0 δ) :
    ProperLink J M c a :=
  ⟨_, _, h.isProperLinkFamily u hu⟩

/-- All members of a germ at positive times have one class. -/
theorem IsResolvingGerm.type_link (h : S.IsResolvingGerm o ε δ U F) {u u' : ℝ}
    (hu : u ∈ Ioc 0 δ) (hu' : u' ∈ Ioc 0 δ) : (h.link hu).type = (h.link hu').type := by
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * u + s * u' ∈ Ioc 0 δ := fun s hs =>
    convex_Ioc 0 δ hu hu' (sub_nonneg.2 hs.2) hs.1 (by ring)
  refine ProperLink.type_eq_of_family
    (U := fun k => (fun q : ℝ × ℝ => ((1 - q.1) * u + q.1 * u', q.2)) ⁻¹' U k)
    (F := fun k q => F k ((1 - q.1) * u + q.1 * u', q.2)) ?_ ?_ (fun s hs => ?_)
    (fun s hs i t ht => ?_) (fun i t => ?_) (fun i t _ => ?_) (fun i t => ?_) (fun i t _ => ?_)
  · exact fun k s hs t ht => h.isDeformation.subset k _ (Ioc_subset_Icc_self (hI s hs)) t ht
  · exact fun k => (h.isDeformation.smooth k).comp
      (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun q hq => ⟨hq.1, mem_univ _, hq.2.2⟩
  · exact h.isProperLinkFamily _ (hI s hs)
  · rw [h.isDeformation.ends _ (Ioc_subset_Icc_self (hI s hs)) i t ht,
      h.isDeformation.ends _ (Ioc_subset_Icc_self (hI 0 (by simp))) i t ht]
  all_goals simp [IsResolvingGerm.link]

/-- A resolving family is a germ. -/
theorem IsResolvingFamily.isResolvingGerm {Φ : Fin c → ℝ × ℝ → M} {Ψ : Fin a → ℝ × ℝ → M}
    (h : S.IsResolvingFamily o ε Φ Ψ) :
    S.IsResolvingGerm o ε 1 (fun _ => univ) (Sum.elim Φ Ψ) := by
  obtain ⟨hΦ, hΨ, h0, h0', hend, hlink, hpos⟩ := h
  have hcentre : ∀ p : ComponentParam c a, p.IsValid →
      Sum.elim Φ Ψ p.1 (0, p.2) = p.point S.circle S.arc := by
    rintro ⟨i | i, t⟩ hp
    · exact h0 i t
    · exact h0' i t hp
  refine ⟨one_pos, ⟨fun _ => isOpen_univ, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    ?_, fun i u hu => ?_, hcentre, fun u hu p hp => ?_, fun u hu i t ht => ?_⟩,
    fun u hu => hlink u hu, fun x p q hp hq ep eq hne => ?_⟩
  · rintro (i | i)
    · exact (hΦ i).contMDiffOn
    · exact (hΨ i).mono fun q hq => hq.2
  · rcases hu.1.eq_or_lt with rfl | hu0
    · exact fun t => (h0 i (t + 1)).trans
        ((S.isProperImmersionFamily.circle_periodic i t).trans (h0 i t).symm)
    · exact (hlink u ⟨hu0, hu.2⟩).circle_periodic i
  · rcases hu.1.eq_or_lt with rfl | hu0
    · rw [hcentre p hp]
    · obtain ⟨i | i, t⟩ := p
      · exact iff_of_false
          ((J.isInteriorPoint_iff_not_isBoundaryPoint _).1
            ((hlink u ⟨hu0, hu.2⟩).circle_interior i t))
          ((J.isInteriorPoint_iff_not_isBoundaryPoint _).1
            (S.isProperImmersionFamily.circle_interior i t))
      · exact ((hlink u ⟨hu0, hu.2⟩).arc_boundary i t hp).trans
          (S.isProperImmersionFamily.arc_boundary i t hp).symm
  · rcases ht with rfl | rfl
    · exact (hend i u hu).1
    · exact (hend i u hu).2
  · obtain ⟨hd, hf⟩ := hpos x p q hp hq ep eq hne
    refine ⟨hd, ?_⟩
    simp only [velocityWithin_univ]
    exact hf

/-- The class of a resolution is that of the members of some germ. -/
theorem IsResolution.exists_germ {K : ProperLinkType J M c a} (h : S.IsResolution o ε K) :
    ∃ (δ : ℝ) (U : Fin c ⊕ Fin a → Set (ℝ × ℝ)) (F : Fin c ⊕ Fin a → ℝ × ℝ → M)
      (hg : S.IsResolvingGerm o ε δ U F),
      ∀ u (hu : u ∈ Ioc 0 δ), (hg.link hu).type = K := by
  obtain ⟨Φ, Ψ, hf, L, hL, hL', rfl⟩ := h
  refine ⟨1, _, _, hf.isResolvingGerm, fun u hu => ?_⟩
  rw [hf.isResolvingGerm.type_link hu (u' := 1) (by simp)]
  exact ProperLink.type_congr (fun i t => (hL i t).symm) fun i t ht => (hL' i t ht).symm

end SingularProperLink

end Canon
