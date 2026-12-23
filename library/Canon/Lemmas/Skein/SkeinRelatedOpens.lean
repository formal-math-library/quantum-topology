/-
Framed links in open subsets of a space, and Kauffman skein related links in open subsets of `ℝ³`.
-/
import Canon.Lemmas.Skein.SkeinRelatedBall

/-!
# Kauffman skein related links in open subsets

A framed link of a space `M` whose ribbon lies in an open subset `U` is a framed link of `U`, and
a triple of `ℝ³` consisting of a crossing and its two smoothings in a ball is such a triple in
every open subset of `ℝ³` which contains the ball and the three links.  The open subset is an
oriented 3-manifold with the charts that it inherits from `ℝ³`.  An example is the open slab
`ℝ × (-2, 2) × ℝ`, the interior of the thickened plane `ℝ × [-2, 2] × ℝ`, which contains the
honest triple of `Canon.Skein.HonestTriple`.

## Main definitions

* `Canon.Skein.FramedLink.toOpens`: a framed link with ribbon in an open subset, as a framed link
  of the open subset.
* `KauffmanSkein.IsSkeinRelated.slab`: the open slab `ℝ × (-2, 2) × ℝ`.

## Main statements

* `Canon.Skein.FramedLink.exists_tame_subset`: a framed link with ribbon in an open set has a
  thickening in the open set.
* `KauffmanSkein.IsSkeinRelated.IsTripleAt.exists_toOpens`,
  `KauffmanSkein.IsSkeinRelated.toOpens_of_isTripleAt`: triples of `ℝ³` in open subsets.
* `KauffmanSkein.isSkeinRelated_honest_slab`: the honest triple is Kauffman skein related in the
  slab.
-/

open Set Topology Filter unitInterval

namespace Canon.Skein

variable {M : Type*} [TopologicalSpace M]

/-- A framed link whose ribbon lies in an open set has a thickening whose image lies in the open
set: a given thickening is shrunk in the direction normal to the ribbon. -/
theorem FramedLink.exists_tame_subset (L : FramedLink M ∅) {U : Set M} (hU : IsOpen U)
    (hL : L.ribbon ⊆ U) :
    ∃ T : C(Fin L.n × Circle × I × TrackInterval, M), IsEmbedding T ∧ range T ⊆ U ∧
      ∀ x (u : TrackInterval), (u : ℝ) = 0 → T (x.1, x.2.1, x.2.2, u) = L.toFun x := by
  obtain ⟨T, hT, hT0⟩ := L.tame
  have hf : Continuous fun p : Fin L.n × Circle × I × TrackInterval => |(p.2.2.2 : ℝ)| := by
    fun_prop
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ p : Fin L.n × Circle × I × TrackInterval, |(p.2.2.2 : ℝ)| ≤ ε → T p ∈ U := by
    have hC : IsCompact (T ⁻¹' Uᶜ) := (hU.isClosed_compl.preimage T.continuous).isCompact
    rcases (T ⁻¹' Uᶜ).eq_empty_or_nonempty with hne | hne
    · refine ⟨1, one_pos, le_rfl, fun p _ => ?_⟩
      by_contra hp
      exact (hne ▸ (show p ∈ T ⁻¹' Uᶜ from hp) : p ∈ (∅ : Set _))
    · obtain ⟨p₀, hp₀, hmin⟩ := hC.exists_isMinOn hne hf.continuousOn
      have hpos : 0 < |(p₀.2.2.2 : ℝ)| := by
        refine abs_pos.2 fun h0 => hp₀ (hL ?_)
        have := hT0 (p₀.1, p₀.2.1, p₀.2.2.1) p₀.2.2.2 h0
        exact ⟨(p₀.1, p₀.2.1, p₀.2.2.1), this.symm⟩
      refine ⟨min 1 (|(p₀.2.2.2 : ℝ)| / 2), lt_min one_pos (half_pos hpos), min_le_left _ _,
        fun p hp => ?_⟩
      by_contra hpU
      have h1 : |(p₀.2.2.2 : ℝ)| ≤ |(p.2.2.2 : ℝ)| := hmin (show p ∈ T ⁻¹' Uᶜ from hpU)
      have h2 := hp.trans (min_le_right _ _)
      linarith
  have hmem : ∀ u : TrackInterval, ε * (u : ℝ) ∈ TrackInterval := fun u => by
    have hu := u.2
    simp only [TrackInterval, mem_Icc] at hu ⊢
    constructor <;> nlinarith [hu.1, hu.2]
  let s : C(Fin L.n × Circle × I × TrackInterval, Fin L.n × Circle × I × TrackInterval) :=
    ⟨fun p => (p.1, p.2.1, p.2.2.1, ⟨ε * (p.2.2.2 : ℝ), hmem p.2.2.2⟩), by fun_prop⟩
  have hs : Function.Injective s := by
    rintro ⟨i, w, t, u⟩ ⟨i', w', t', u'⟩ h
    simp only [s, ContinuousMap.coe_mk, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    have : (u : ℝ) = u' := mul_left_cancel₀ hε0.ne' h
    rw [Subtype.ext this]
  refine ⟨T.comp s, hT.comp (s.continuous.isClosedEmbedding hs).isEmbedding, ?_, fun x u hu => ?_⟩
  · rintro _ ⟨p, rfl⟩
    refine hε (s p) ?_
    have hu := p.2.2.2.2
    simp only [TrackInterval, mem_Icc] at hu
    show |ε * (p.2.2.2 : ℝ)| ≤ ε
    rw [abs_mul, abs_of_pos hε0]
    exact mul_le_of_le_one_right hε0.le (abs_le.2 hu)
  · exact hT0 x ⟨ε * (u : ℝ), hmem u⟩ (by simp [hu])

/-- A framed link of `M` whose ribbon lies in the open subset `U`, as a framed link of `U`. -/
noncomputable def FramedLink.toOpens (L : FramedLink M ∅) (U : TopologicalSpace.Opens M)
    (hL : L.ribbon ⊆ U) : FramedLink U ∅ where
  n := L.n
  toFun := ⟨fun x => ⟨L.toFun x, hL (mem_range_self x)⟩, L.toFun.continuous.subtype_mk _⟩
  isEmbedding := IsEmbedding.of_comp (L.toFun.continuous.subtype_mk _) continuous_subtype_val
    L.isEmbedding
  notMem _ := notMem_empty _
  tame := by
    obtain ⟨T, hT, hTU, hT0⟩ := L.exists_tame_subset U.isOpen hL
    exact ⟨⟨fun p => ⟨T p, hTU (mem_range_self p)⟩, T.continuous.subtype_mk _⟩,
      IsEmbedding.of_comp (T.continuous.subtype_mk _) continuous_subtype_val hT,
      fun x u hu => Subtype.ext (hT0 x u hu)⟩

/-- The ribbon of a framed link seen in an open subset is the part of the open subset on the
ribbon. -/
theorem FramedLink.ribbon_toOpens (L : FramedLink M ∅) (U : TopologicalSpace.Opens M)
    (hL : L.ribbon ⊆ U) : (L.toOpens U hL).ribbon = Subtype.val ⁻¹' L.ribbon := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

/-- A framed link seen in an open subset has as many components as the link. -/
theorem FramedLink.n_toOpens (L : FramedLink M ∅) (U : TopologicalSpace.Opens M)
    (hL : L.ribbon ⊆ U) : (L.toOpens U hL).n = L.n :=
  rfl

end Canon.Skein

namespace KauffmanSkein

namespace IsSkeinRelated

open Canon.Skein Canon.Skein.HonestPort

/-- A crossing and its two smoothings in a ball of `ℝ³` are a crossing and its two smoothings in
every open subset of `ℝ³` which contains the ball and the three links: the parametrisation of the
ball is corestricted to the open subset, with its values on the cube. -/
theorem IsTripleAt.exists_toOpens {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K K₀ Kinf : FramedLink (ℝ × ℝ × ℝ) ∅}
    (h : IsTripleAt φ K K₀ Kinf) (U : TopologicalSpace.Opens (ℝ × ℝ × ℝ))
    (hφ : φ '' Icc (-1) 1 ⊆ U) (hK : K.ribbon ⊆ U) (hK₀ : K₀.ribbon ⊆ U)
    (hKinf : Kinf.ribbon ⊆ U) :
    ∃ φ' : ℝ × ℝ × ℝ → U, (∀ p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, (φ' p : ℝ × ℝ × ℝ) = φ p) ∧
      IsTripleAt φ' (K.toOpens U hK) (K₀.toOpens U hK₀) (Kinf.toOpens U hKinf) := by
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> norm_num
  classical
  let φ' : ℝ × ℝ × ℝ → U := fun p =>
    if hp : φ p ∈ U then ⟨φ p, hp⟩ else ⟨φ 0, hφ (mem_image_of_mem φ h0)⟩
  have hval : ∀ p, φ p ∈ U → (φ' p : ℝ × ℝ × ℝ) = φ p := fun p hp => by
    simp only [φ', dif_pos hp]
  have hcube : ∀ p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, (φ' p : ℝ × ℝ × ℝ) = φ p := fun p hp =>
    hval p (hφ (mem_image_of_mem φ hp))
  have himage : ∀ q : U, q ∈ φ' '' Icc (-1) 1 ↔ (q : ℝ × ℝ × ℝ) ∈ φ '' Icc (-1) 1 := by
    intro q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hcube p hp).symm⟩
    · rintro ⟨p, hp, hpq⟩
      exact ⟨p, hp, Subtype.ext ((hcube p hp).trans hpq)⟩
  have hdiff : ∀ (L : FramedLink (ℝ × ℝ × ℝ) ∅) (hL : L.ribbon ⊆ U),
      (L.toOpens U hL).ribbon \ φ' '' Icc (-1) 1 =
        Subtype.val ⁻¹' (L.ribbon \ φ '' Icc (-1) 1) := by
    intro L hL
    ext q
    rw [FramedLink.ribbon_toOpens, Set.mem_sdiff, himage q]
    rfl
  have hpre : ∀ (L : FramedLink (ℝ × ℝ × ℝ) ∅) (hL : L.ribbon ⊆ U),
      Icc (-1) 1 ∩ φ' ⁻¹' (L.toOpens U hL).ribbon = Icc (-1) 1 ∩ φ ⁻¹' L.ribbon := by
    intro L hL
    ext p
    simp only [mem_inter_iff, mem_preimage, FramedLink.ribbon_toOpens]
    exact and_congr_right fun hp => by rw [hcube p hp]
  obtain ⟨hball, h1, h2, h3, h4, h5, β, hβ, h6, h7, h8⟩ := h
  rw [isOrientedBall_iff] at hball
  have hmem : ∀ p : StandardBall, ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)) ∈
      Icc (-1 : ℝ × ℝ × ℝ) 1 := fun p =>
    ⟨⟨p.1.2.1, p.2.1.2.1, p.2.2.2.1⟩, ⟨p.1.2.2, p.2.1.2.2, p.2.2.2.2⟩⟩
  have hβU : ∀ p, β p ∈ U := fun p => hβ p ▸ hφ (mem_image_of_mem φ (hmem p))
  let β' : C(StandardBall, U) := ⟨fun p => ⟨β p, hβU p⟩, β.continuous.subtype_mk _⟩
  refine ⟨φ', hcube, ?_, ?_, ?_, ?_, ?_, ?_, β',
    fun p => Subtype.ext ((hβ p).trans (hcube _ (hmem p)).symm),
    (ComplementaryLemmas.fibreClause_iff_of_injective Subtype.val_injective (K.toOpens U hK)
      (fun _ => rfl) (β := β') fun _ => rfl).1 h6,
    (ComplementaryLemmas.fibreClause_iff_of_injective Subtype.val_injective (K₀.toOpens U hK₀)
      (fun _ => rfl) (β := β') fun _ => rfl).1 h7,
    (ComplementaryLemmas.fibreClause_iff_of_injective Subtype.val_injective (Kinf.toOpens U hKinf)
      (fun _ => rfl) (β := β') fun _ => rfl).1 h8⟩
  · rw [isOrientedBall_iff_chartAt]
    have hcont : Continuous ((Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict φ') := by
      have : (Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict φ' = fun p =>
          ⟨(Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict φ p, hφ (mem_image_of_mem φ p.2)⟩ :=
        funext fun p => Subtype.ext (hcube p p.2)
      rw [this]
      exact hball.1.continuous.subtype_mk _
    refine ⟨IsEmbedding.of_comp hcont continuous_subtype_val ?_, fun p hp => ?_⟩
    · have : Subtype.val ∘ (Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict φ' =
          (Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict φ := funext fun p => hcube p p.2
      rw [this]
      exact hball.1
    · refine (hball.2 p hp).congr ?_
      have hpU : φ p ∈ U := hφ (mem_image_of_mem φ (interior_subset hp))
      have hφc : ContinuousAt φ p := continuousAt_of_isEmbedding_domRestrict hball.1 hp
      filter_upwards [hφc (U.isOpen.mem_nhds hpU)] with q hq
      exact (hval q hq).symm
  · rw [hdiff, hdiff, h1]
  · rw [hdiff, hdiff, h2]
  · rw [hpre, h3]
  · rw [hpre, h4]
  · rw [hpre, h5]

/-- A crossing and its two smoothings in a ball of `ℝ³` are Kauffman skein related in every open
subset of `ℝ³` which contains the ball and the three links. -/
theorem toOpens_of_isTripleAt {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K K₀ Kinf : FramedLink (ℝ × ℝ × ℝ) ∅}
    (h : IsTripleAt φ K K₀ Kinf) (U : TopologicalSpace.Opens (ℝ × ℝ × ℝ))
    (hφ : φ '' Icc (-1) 1 ⊆ U) (hK : K.ribbon ⊆ U) (hK₀ : K₀.ribbon ⊆ U)
    (hKinf : Kinf.ribbon ⊆ U) :
    IsSkeinRelated (M := U) (K.toOpens U hK) (K₀.toOpens U hK₀) (Kinf.toOpens U hKinf) := by
  obtain ⟨φ', -, h'⟩ := h.exists_toOpens U hφ hK hK₀ hKinf
  exact ⟨_, _, _, AmbientIsotopic.refl _, AmbientIsotopic.refl _, AmbientIsotopic.refl _, φ', h'⟩

/-- The open slab `ℝ × (-2, 2) × ℝ` of `ℝ³`: the interior of the thickened plane
`ℝ × [-2, 2] × ℝ`. -/
def slab : TopologicalSpace.Opens (ℝ × ℝ × ℝ) :=
  ⟨{q | |q.2.1| < 2}, isOpen_lt (by fun_prop) continuous_const⟩

/-- A point lies in the slab when its second coordinate is less than `2` in absolute value. -/
theorem mem_slab_iff {q : ℝ × ℝ × ℝ} : q ∈ slab ↔ |q.2.1| < 2 :=
  Iff.rfl

/-- The cube `[-1, 1]³` lies in the slab. -/
theorem cube_subset_slab : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ slab := fun q hq =>
  lt_of_le_of_lt (abs_le.2 ⟨hq.1.2.1, hq.2.2.1⟩) (by norm_num)

/-- The three honest links lie in the slab. -/
theorem ribbon_subset_slab :
    LxFull.ribbon ⊆ slab ∧ La.ribbon ⊆ slab ∧ Lb.ribbon ⊆ slab := by
  have key : ∀ L : FramedLink (ℝ × ℝ × ℝ) ∅,
      L.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 = Lb.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 →
        L.ribbon ⊆ slab := by
    intro L hL q hq
    by_cases hc : q ∈ Icc (-1 : ℝ × ℝ × ℝ) 1
    · exact cube_subset_slab hc
    · have h1 : q ∈ Lb.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 := hL ▸ (⟨hq, hc⟩ : q ∈ L.ribbon \ _)
      exact lt_of_le_of_lt (abs_le_of_mem_ribbon_diff_cube h1) (by norm_num)
  exact ⟨key _ ribbon_diff_cube_eq.2,
    key _ (ribbon_diff_cube_eq.1.symm.trans ribbon_diff_cube_eq.2), key _ rfl⟩

end IsSkeinRelated

open Canon.Skein Canon.Skein.HonestPort IsSkeinRelated in
/-- The honest crossing link and its two smoothings are Kauffman skein related in the open slab
`ℝ × (-2, 2) × ℝ`, an oriented 3-manifold with the charts inherited from `ℝ³`. -/
theorem isSkeinRelated_honest_slab :
    IsSkeinRelated (M := slab) (LxFull.toOpens slab ribbon_subset_slab.1)
      (La.toOpens slab ribbon_subset_slab.2.1) (Lb.toOpens slab ribbon_subset_slab.2.2) := by
  refine toOpens_of_isTripleAt isTripleAt_honest slab ?_ _ _ _
  rw [image_id]
  exact cube_subset_slab

end KauffmanSkein
