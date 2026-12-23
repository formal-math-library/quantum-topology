/-
The two sides of a sphere in a ball or in a punctured projective space.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.BallChart
import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Lemmas.Manifold3.EquivariantSphere.Descent
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Cap
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.Cap
import Canon.Lemmas.Topology.InvolutionCover

/-!
# Cores of caps

Let `U` be an open ball or projective space without a point, and `K` a compact subset of `U` whose
boundary is a sphere with a collar. Then `K` is a closed ball or projective space less an open ball:
in three-space and in projective space the sphere bounds a ball by Alexander's theorem.

* `Published3.Links.CapCore.isBallWith_of_threeSpace`: the case of an open ball.
* `Published3.Links.CapCore.isBallWith_or_isPuncturedWith_of_projectiveSpace`: the case of
  projective space without a point.
-/

open Set Metric Topology
open Riemannian.Coord (Space)
open scoped Manifold

noncomputable section

namespace Published3.Links.CapCore

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
  {U K K' : Set X} {c : sphere (0 : Space 3) 1 × ℝ → X}

/-- A compact open subset of a connected set that is not compact is empty. -/
theorem eq_empty_of_isCompact (hU : IsPreconnected U) (hUc : ¬ IsCompact U) (h : K ⊆ U)
    (hK : IsCompact K) (ho : IsOpen K) : K = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  exact hUc ((hU.subset_isClopen ⟨hK.isClosed, ho⟩ ⟨x, h hx, hx⟩).antisymm h ▸ hK)

/-- The part of a set outside another one is open and compact if both have the same collar. -/
private theorem subset_of_collar (hU : IsPreconnected U) (hUc : ¬ IsCompact U)
    (hc : IsOpenEmbedding c) (hK : IsCompact K) (hKU : K ⊆ U)
    (hKo : IsOpen (K \ range fun s => c (s, 0))) (hcK : ∀ q, c q ∈ K ↔ q.2 ≤ 0)
    (hK' : IsCompact K') (hKo' : IsOpen (K' \ range fun s => c (s, 0)))
    (hcK' : ∀ q, c q ∈ K' ↔ q.2 ≤ 0) : K ⊆ K' := by
  have hm : (range fun s => c (s, 0)) ⊆ K' := by
    rintro _ ⟨s, rfl⟩
    exact (hcK' _).2 le_rfl
  have h1 : K \ K' = (K \ range fun s => c (s, 0)) ∩ K'ᶜ := by
    ext x
    exact ⟨fun h => ⟨⟨h.1, fun h' => h.2 (hm h')⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have h2 : K \ K' = K \ ((K' \ range fun s => c (s, 0)) ∪ range c) := by
    ext x
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun h' => h.2 ?_⟩⟩
    · rintro (h' | ⟨q, rfl⟩)
      · exact h.2 h'.1
      · exact h.2 ((hcK' q).2 ((hcK q).1 h.1))
    · by_cases hx : x ∈ range fun s => c (s, 0)
      · obtain ⟨s, rfl⟩ := hx
        exact Or.inr (mem_range_self _)
      · exact Or.inl ⟨h', hx⟩
  refine sdiff_eq_empty.1 (eq_empty_of_isCompact hU hUc (sdiff_subset.trans hKU) ?_ ?_)
  · exact h2 ▸ hK.diff (hKo'.union hc.isOpen_range)
  · exact h1 ▸ hKo.inter hK'.isClosed.isOpen_compl

/-- Two compact subsets of a connected set that is not compact are equal if they have the same
sphere as their boundary. -/
theorem eq_of_collar (hU : IsPreconnected U) (hUc : ¬ IsCompact U) (hc : IsOpenEmbedding c)
    (hK : IsCompact K) (hKU : K ⊆ U) (hKo : IsOpen (K \ range fun s => c (s, 0)))
    (hcK : ∀ q, c q ∈ K ↔ q.2 ≤ 0)
    (hK' : IsCompact K') (hKU' : K' ⊆ U) (hKo' : IsOpen (K' \ range fun s => c (s, 0)))
    (hm : (range fun s => c (s, 0)) ⊂ K') : K = K' := by
  have hmid {q : sphere (0 : Space 3) 1 × ℝ} : c q ∈ (range fun s => c (s, 0)) ↔ q.2 = 0 := by
    refine ⟨fun ⟨s, hs⟩ => (congrArg Prod.snd (hc.injective hs)).symm, fun h => ⟨q.1, ?_⟩⟩
    rw [← h]
  -- each open half of the collar lies in the second set or outside it
  have hside (T : Set ℝ) (hT : IsPreconnected T) (h0 : (0 : ℝ) ∉ T) :
      c '' (univ ×ˢ T) ⊆ K' ∨ c '' (univ ×ˢ T) ⊆ K'ᶜ := by
    have : PreconnectedSpace (sphere (0 : Space 3) 1) := Subtype.preconnectedSpace <|
      isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1
    refine (((isPreconnected_univ.prod hT).image c hc.continuous.continuousOn).subset_or_subset
      hKo' hK'.isClosed.isOpen_compl (disjoint_left.2 fun _ h h' => h' h.1) ?_).imp_left
        fun h => h.trans sdiff_subset
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    by_cases h : c q ∈ K'
    · exact Or.inl ⟨h, fun h' => h0 (hmid.1 h' ▸ hq)⟩
    · exact Or.inr h
  have hpos := hside (Ioi 0) isPreconnected_Ioi self_notMem_Ioi
  have hneg := hside (Iio 0) isPreconnected_Iio self_notMem_Iio
  have hin {q : sphere (0 : Space 3) 1 × ℝ} (h : q.2 = 0) : c q ∈ K' := hm.subset (hmid.2 h)
  have hne : K'.Nonempty := (nonempty_of_ssubset hm).mono sdiff_subset
  -- a set that contains the whole collar is open
  have hopen {L : Set X} (hL : L ⊆ U) (hLc : IsCompact L)
      (hLo : IsOpen (L \ range fun s => c (s, 0))) (h : range c ⊆ L) : L = ∅ := by
    refine eq_empty_of_isCompact hU hUc hL hLc ?_
    rw [show L = (L \ range fun s => c (s, 0)) ∪ range c from subset_antisymm (fun x hx => by
      by_cases h' : x ∈ range fun s => c (s, 0)
      · exact Or.inr (range_subset_iff.2 (fun s => mem_range_self _) h')
      · exact Or.inl ⟨hx, h'⟩) (union_subset sdiff_subset h)]
    exact hLo.union hc.isOpen_range
  rcases hpos with hp | hp <;> rcases hneg with hn | hn
  · refine absurd (hopen hKU' hK' hKo' ?_) hne.ne_empty
    rintro _ ⟨q, rfl⟩
    rcases lt_trichotomy q.2 0 with h | h | h
    exacts [hn ⟨q, ⟨trivial, h⟩, rfl⟩, hin h, hp ⟨q, ⟨trivial, h⟩, rfl⟩]
  · refine absurd (hopen (union_subset hKU hKU') (hK.union hK') ?_ ?_) (hne.inr).ne_empty
    · rw [union_sdiff_distrib]
      exact hKo.union hKo'
    · rintro _ ⟨q, rfl⟩
      rcases le_or_gt q.2 0 with h | h
      exacts [Or.inl ((hcK q).2 h), Or.inr (hp ⟨q, ⟨trivial, h⟩, rfl⟩)]
  · have hcK' (q) : c q ∈ K' ↔ q.2 ≤ 0 := by
      refine ⟨fun h => not_lt.1 fun h' => hp ⟨q, ⟨trivial, h'⟩, rfl⟩ h, fun h => ?_⟩
      exact h.lt_or_eq.elim (fun h => hn ⟨q, ⟨trivial, h⟩, rfl⟩) hin
    exact (subset_of_collar hU hUc hc hK hKU hKo hcK hK' hKo' hcK').antisymm
      (subset_of_collar hU hUc hc hK' hKU' hKo' hcK' hK hKo hcK)
  · have h : K' \ (range fun s => c (s, 0)) = K' \ range c := by
      refine subset_antisymm ?_ (sdiff_subset_sdiff_right (range_subset_iff.2 fun s =>
        mem_range_self _))
      rintro x ⟨hx, hxm⟩
      refine ⟨hx, ?_⟩
      rintro ⟨q, rfl⟩
      rcases lt_trichotomy q.2 0 with h | h | h
      exacts [hn ⟨q, ⟨trivial, h⟩, rfl⟩ hx, hxm (hmid.2 h), hp ⟨q, ⟨trivial, h⟩, rfl⟩ hx]
    exact absurd (eq_empty_of_isCompact hU hUc (sdiff_subset.trans hKU')
      (h ▸ hK'.diff hc.isOpen_range) hKo') (nonempty_of_ssubset hm).ne_empty

omit [T2Space X] in
/-- If the boundary of a set that is the closure of its interior is a sphere with a collar, then one
side of the collar lies in the set and the other one outside. -/
theorem mem_iff_of_frontier_eq (hc : IsOpenEmbedding c) (hKc : closure (interior K) = K)
    (hfr : frontier K = range fun s => c (s, 0)) :
    (∀ q, c q ∈ K ↔ q.2 ≤ 0) ∨ ∀ q, c q ∈ K ↔ 0 ≤ q.2 := by
  have hK : IsClosed K := hKc ▸ isClosed_closure
  have hmid {q : sphere (0 : Space 3) 1 × ℝ} : c q ∈ frontier K ↔ q.2 = 0 := by
    rw [hfr]
    refine ⟨fun ⟨s, hs⟩ => (congrArg Prod.snd (hc.injective hs)).symm, fun h => ⟨q.1, ?_⟩⟩
    rw [← h]
  have hin {q : sphere (0 : Space 3) 1 × ℝ} (h : q.2 = 0) : c q ∈ K :=
    hK.frontier_subset (hmid.2 h)
  have hside (T : Set ℝ) (hT : IsPreconnected T) (h0 : (0 : ℝ) ∉ T) :
      (∀ q : sphere (0 : Space 3) 1 × ℝ, q.2 ∈ T → c q ∈ interior K) ∨
        ∀ q : sphere (0 : Space 3) 1 × ℝ, q.2 ∈ T → c q ∉ K := by
    have : PreconnectedSpace (sphere (0 : Space 3) 1) := Subtype.preconnectedSpace <|
      isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1
    have := ((isPreconnected_univ.prod hT).image c hc.continuous.continuousOn).subset_or_subset
      isOpen_interior hK.isOpen_compl (disjoint_left.2 fun _ h h' => h' (interior_subset h)) (by
        rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
        by_contra h
        rw [mem_union, not_or, mem_compl_iff, not_not] at h
        exact h0 (hmid.1 ⟨subset_closure h.2, h.1⟩ ▸ hq))
    exact this.imp (fun h q hq => h ⟨q, ⟨trivial, hq⟩, rfl⟩) fun h q hq => h ⟨q, ⟨trivial, hq⟩, rfl⟩
  obtain ⟨v, hv⟩ := exists_norm_eq (Space 3) (zero_le_one (α := ℝ))
  let q₀ : sphere (0 : Space 3) 1 × ℝ := (⟨v, mem_sphere_zero_iff_norm.2 hv⟩, 0)
  have hq₀ : c q₀ ∈ frontier K := hmid.2 rfl
  rcases hside (Ioi 0) isPreconnected_Ioi self_notMem_Ioi with hp | hp <;>
    rcases hside (Iio 0) isPreconnected_Iio self_notMem_Iio with hn | hn
  · refine absurd (interior_maximal ?_ hc.isOpen_range ⟨q₀, rfl⟩) hq₀.2
    rintro _ ⟨q, rfl⟩
    rcases lt_trichotomy q.2 0 with h | h | h
    exacts [interior_subset (hn q h), hin h, interior_subset (hp q h)]
  · refine Or.inr fun q => ⟨fun h => not_lt.1 fun h' => hn q h' h, fun h => ?_⟩
    exact h.lt_or_eq.elim (fun h => interior_subset (hp q h)) fun h => hin h.symm
  · refine Or.inl fun q => ⟨fun h => not_lt.1 fun h' => hp q h' h, fun h => ?_⟩
    exact h.lt_or_eq.elim (fun h => interior_subset (hn q h)) hin
  · have h1 : c q₀ ∈ closure (interior K) := hKc.symm ▸ hin rfl
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := mem_closure_iff.1 h1 _ hc.isOpen_range ⟨q₀, rfl⟩
    rcases lt_trichotomy q.2 0 with h | h | h
    exacts [absurd (interior_subset hq) (hn q h), absurd hq (hmid.2 h).2,
      absurd (interior_subset hq) (hp q h)]

/-- Projective three-space is irreducible: every sphere with a collar bounds a ball. -/
theorem isIrreducible_realProjectiveSpace : Manifold3.IsIrreducible (FinRealProjectiveSpace 3) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    Subtype.preconnectedSpace <|
      isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1
  refine Manifold3.isIrreducible_of_regular_covering (p := FinRealProjectiveSpace.proj 3)
    (isCoveringMap_of_involution (FinRealProjectiveSpace.continuous_proj 3)
      (FinRealProjectiveSpace.surjective_proj 3) continuous_neg neg_involutive
      (fun x => (ne_neg_of_mem_unit_sphere ℝ x).symm) fun a b => by
        rw [eq_comm, FinRealProjectiveSpace.proj_eq_proj_iff])
    (FinRealProjectiveSpace.surjective_proj 3) (fun a b hab => ?_)
    fun c hc => Manifold3.exists_ball_of_bicollar_sphere hc
  rcases FinRealProjectiveSpace.proj_eq_proj_iff.1 hab with rfl | rfl
  · exact ⟨.refl _, rfl, rfl⟩
  · exact ⟨.neg _, funext fun x => FinRealProjectiveSpace.proj_eq_proj_iff.2 (Or.inr rfl),
      neg_neg b⟩

omit [T2Space X] in
/-- An open embedding maps a space that is not compact onto a set that is not compact. -/
private theorem not_isCompact_range [NoncompactSpace Y] {ψ : Y → X} (hψ : IsOpenEmbedding ψ) :
    ¬ IsCompact (range ψ) := fun h =>
  noncompact_univ Y (hψ.isInducing.isCompact_iff.2 (by rwa [image_univ]))

/-- A compact set whose boundary is the boundary of a ball is that ball. -/
theorem isBallWith_of_ball [PreconnectedSpace Y] [NoncompactSpace Y] {ψ : Y → X}
    (hψ : IsOpenEmbedding ψ) (hc : IsOpenEmbedding c) (hK : IsCompact K) (hKU : K ⊆ range ψ)
    (hKo : IsOpen (K \ range fun s => c (s, 0))) (hcK : ∀ q, c q ∈ K ↔ q.2 ≤ 0)
    {f : closedBall (0 : Space 3) 1 → Y} (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : Space 3)‖ < 1}))
    (hfs : ψ '' (f '' {x | ‖(x : Space 3)‖ = 1}) = range fun s => c (s, 0)) :
    NecksCaps.IsBallWith (Space 3) K (range fun s => c (s, 0)) := by
  have : CompactSpace (closedBall (0 : Space 3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hb : IsEmbedding (ψ ∘ f) := hψ.isEmbedding.comp hf
  have hint : range (ψ ∘ f) \ (range fun s => c (s, 0)) =
      ψ '' (f '' {x | ‖(x : Space 3)‖ < 1}) := by
    rw [← hfs, ← image_comp, ← image_comp, ← image_univ, ← Set.image_sdiff hb.injective]
    refine congrArg _ (ext fun x => ?_)
    exact ⟨fun h => (mem_closedBall_zero_iff.1 x.2).lt_of_ne h.2, fun h => ⟨trivial, h.ne⟩⟩
  have hrim : (range fun s => c (s, 0)) ⊆ range (ψ ∘ f) := by
    rw [← hfs, ← image_comp]
    exact image_subset_range _ _
  obtain rfl : K = range (ψ ∘ f) := eq_of_collar (isPreconnected_range hψ.continuous)
    (not_isCompact_range hψ) hc hK hKU hKo hcK (isCompact_range hb.continuous)
    (range_comp_subset_range _ _) (hint ▸ hψ.isOpenMap _ hfo)
    (hrim.ssubset_of_not_subset fun h => by
      have h0 := hint.superset ⟨_, ⟨⟨0, mem_closedBall_self zero_le_one⟩, by simp, rfl⟩, rfl⟩
      exact h0.2 (h h0.1))
  refine ⟨ψ ∘ f, hb, rfl, ?_⟩
  rw [← hfs, ← image_comp]
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨⟨θ, sphere_subset_closedBall θ.2⟩, mem_sphere_zero_iff_norm.1 θ.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, mem_sphere_zero_iff_norm.2 hy⟩, rfl⟩

omit [T2Space X] in
/-- A sphere with a collar in an open subset, seen in a model of this subset. -/
private theorem exists_collar {ψ : Y → X} (hψ : IsOpenEmbedding ψ) (hc : IsOpenEmbedding c)
    (h : ∀ s, c (s, 0) ∈ range ψ) : ∃ d : sphere (0 : Space 3) 1 × ℝ → Y,
      IsOpenEmbedding d ∧ ψ '' (range fun s => d (s, 0)) = range fun s => c (s, 0) := by
  obtain ⟨c', hc', hc'U, hc'0⟩ := NecksCaps.exists_thin_collar hc hψ.isOpen_range h
  choose d hd using fun q => hc'U (mem_range_self q)
  refine ⟨d, IsOpenEmbedding.of_comp d hψ (by rwa [show ψ ∘ d = c' from funext hd]), ?_⟩
  rw [← range_comp]
  exact congrArg range (funext fun s => (hd _).trans (hc'0 s))

/-- In three-space a sphere with a collar cuts off a ball. -/
theorem isBallWith_of_threeSpace {ψ : Space 3 → X} (hψ : IsOpenEmbedding ψ)
    (hc : IsOpenEmbedding c) (hK : IsCompact K) (hKU : K ⊆ range ψ)
    (hKo : IsOpen (K \ range fun s => c (s, 0))) (hcK : ∀ q, c q ∈ K ↔ q.2 ≤ 0) :
    NecksCaps.IsBallWith (Space 3) K (range fun s => c (s, 0)) := by
  obtain ⟨d, hd, hdc⟩ := exists_collar hψ hc fun s => hKU ((hcK _).2 le_rfl)
  obtain ⟨f, hf, hfo, hfs⟩ := Manifold3.exists_ball_of_bicollar_euclidean hd
  exact isBallWith_of_ball hψ hc hK hKU hKo hcK hf hfo (hfs ▸ hdc)

/-- Projective space without a point is connected and not compact. -/
private theorem preconnectedSpace_and_noncompactSpace (p : FinRealProjectiveSpace 3) :
    PreconnectedSpace ({p}ᶜ : Set (FinRealProjectiveSpace 3)) ∧
      NoncompactSpace ({p}ᶜ : Set (FinRealProjectiveSpace 3)) := by
  have hr : 1 < Module.rank ℝ (Space 3) := by rw [← Module.finrank_eq_rank]; simp
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    Subtype.preconnectedSpace <|
      isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1
  constructor
  · refine Subtype.preconnectedSpace ?_
    rw [compl_eq_univ_sdiff]
    refine Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, Space 3)) hr isOpen_univ ?_
      (fun x _ => BoundarylessManifold.isInteriorPoint) (finite_singleton p)
    exact (FinRealProjectiveSpace.surjective_proj 3).range_eq ▸
      isPreconnected_range (FinRealProjectiveSpace.continuous_proj 3)
  · refine ⟨fun h => ?_⟩
    have ho : IsOpen {p} := isClosed_compl_iff.1 (isCompact_iff_isCompact_univ.2 h).isClosed
    have he := (chartAt (Space 3) p).isOpen_image_of_subset_source ho
      (singleton_subset_iff.2 (mem_chart_source _ p))
    rw [image_singleton] at he
    exact not_isOpen_singleton _ he

/-- In projective space without a point a sphere with a collar cuts off a ball or projective space
without a ball. -/
theorem isBallWith_or_isPuncturedWith_of_projectiveSpace {p : FinRealProjectiveSpace 3}
    {ψ : ({p}ᶜ : Set (FinRealProjectiveSpace 3)) → X} (hψ : IsOpenEmbedding ψ)
    (hc : IsOpenEmbedding c) (hK : IsCompact K) (hKU : K ⊆ range ψ)
    (hKo : IsOpen (K \ range fun s => c (s, 0))) (hcK : ∀ q, c q ∈ K ↔ q.2 ≤ 0) :
    NecksCaps.IsBallWith (Space 3) K (range fun s => c (s, 0)) ∨
      NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) K
        (range fun s => c (s, 0)) := by
  obtain ⟨_, _⟩ := preconnectedSpace_and_noncompactSpace p
  obtain ⟨d, hd, hdc⟩ := exists_collar hψ hc fun s => hKU ((hcK _).2 le_rfl)
  have hv : IsOpenEmbedding (Subtype.val : ({p}ᶜ : Set (FinRealProjectiveSpace 3)) → _) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  obtain ⟨f, hf, hfo, hfs⟩ := isIrreducible_realProjectiveSpace _ (hv.comp hd)
  by_cases hp : p ∈ range f
  · right
    -- a side of the collar outside the ball
    obtain ⟨D, hD, hDm, hside⟩ : ∃ D : sphere (0 : Space 3) 1 × ℝ → FinRealProjectiveSpace 3,
        IsOpenEmbedding D ∧ (range fun s => D (s, 0)) = Subtype.val '' (range fun s => d (s, 0)) ∧
          ∀ x t, 0 < t → D (x, t) ∉ range f := by
      rcases KneserMilnor.exists_side_disjoint (hv.comp hd) hf hfo hfs with h | h
      · exact ⟨_, hv.comp hd, range_comp _ _, h⟩
      · refine ⟨fun q => d (q.1, -q.2), (hv.comp hd).comp
          (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding), ?_,
          fun x t ht => h x _ (neg_neg_of_pos ht)⟩
        simp only [neg_zero]
        exact range_comp _ _
    have hfs' : f '' {x | ‖(x : Space 3)‖ = 1} = range fun s => D (s, 0) :=
      hfs.trans ((range_comp _ _).trans hDm.symm)
    obtain ⟨i, hi, hi1, hi2, -⟩ := KneserMilnor.exists_ballChart hD hf hfo hfs' hside
    have hpm : p ∉ i '' sphere 0 1 := by
      rw [hi2, hDm]
      rintro ⟨x, -, hx⟩
      exact x.2 hx
    have hpb : p ∈ i '' ball 0 1 := by
      obtain ⟨x, hx, rfl⟩ := hi1.superset hp
      exact ⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).lt_of_ne fun h =>
        hpm ⟨x, mem_sphere_zero_iff_norm.2 h, rfl⟩), rfl⟩
    have hW : (i '' ball 0 1)ᶜ ⊆ {p}ᶜ := compl_subset_compl.2 (singleton_subset_iff.2 hpb)
    let g : ((i '' ball 0 1)ᶜ : Set (FinRealProjectiveSpace 3)) → X := fun q => ψ (inclusion hW q)
    have hg : IsEmbedding g := hψ.isEmbedding.comp (IsEmbedding.inclusion hW)
    have : CompactSpace ((i '' ball 0 1)ᶜ : Set (FinRealProjectiveSpace 3)) :=
      isCompact_iff_compactSpace.1 (hi.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
    -- the parts of the punctured space that correspond to the core and to its boundary
    have hrg : range g = ψ '' {y | (y : FinRealProjectiveSpace 3) ∉ i '' ball 0 1} := by
      ext x
      exact ⟨fun ⟨q, h⟩ => ⟨inclusion hW q, q.2, h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩
    have hm : (range fun s => c (s, 0)) =
        ψ '' {y | (y : FinRealProjectiveSpace 3) ∈ i '' sphere 0 1} := by
      rw [← hdc, hi2, hDm]
      refine congrArg _ (ext fun y => ?_)
      exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, h⟩ => Subtype.ext h ▸ hz⟩
    have hsb {x} (hx : x ∈ i '' sphere 0 1) : x ∉ i '' ball 0 1 := by
      obtain ⟨y, hy, rfl⟩ := hx
      rintro ⟨z, hz, h⟩
      rw [hi.injective h] at hz
      exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hy)
    have hgm : g '' {q | (q : FinRealProjectiveSpace 3) ∈ i '' sphere 0 1} =
        range fun s => c (s, 0) := by
      rw [hm]
      ext x
      exact ⟨fun ⟨q, hq, h⟩ => ⟨inclusion hW q, hq, h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hsb hy⟩, hy, h⟩⟩
    have hint : range g \ (range fun s => c (s, 0)) =
        ψ '' (Subtype.val ⁻¹' (i '' closedBall 0 1)ᶜ) := by
      rw [hrg, hm, ← Set.image_sdiff hψ.injective]
      refine congrArg _ (ext fun y => ?_)
      rw [← ball_union_sphere, image_union]
      exact ⟨fun h h' => h'.elim h.1 h.2,
        fun h => ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩⟩
    have hne : ¬ range g ⊆ range fun s => c (s, 0) := fun h => by
      obtain ⟨v, hv⟩ := exists_norm_eq (Space 3) (zero_le_two (α := ℝ))
      have hv' : i v ∉ i '' closedBall 0 1 := by
        rintro ⟨w, hw, h⟩
        rw [hi.injective h, mem_closedBall_zero_iff, hv] at hw
        norm_num at hw
      have h0 := hint.superset ⟨⟨i v, fun h => hv' (h ▸ hi1.superset hp)⟩, hv', rfl⟩
      exact h0.2 (h h0.1)
    obtain rfl : K = range g := eq_of_collar (isPreconnected_range hψ.continuous)
      (not_isCompact_range hψ) hc hK hKU hKo hcK (isCompact_range hg.continuous)
      (range_comp_subset_range _ _) (hint ▸ hψ.isOpenMap _ (((isCompact_closedBall _ _).image
        hi.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val))
      ((hgm ▸ image_subset_range _ _).ssubset_of_not_subset hne)
    exact ⟨i, g, hi, hg, rfl, hgm⟩
  · left
    let f' : closedBall (0 : Space 3) 1 → ({p}ᶜ : Set (FinRealProjectiveSpace 3)) :=
      fun x => ⟨f x, fun h => hp ⟨x, h⟩⟩
    have himg (S : Set (closedBall (0 : Space 3) 1)) : f' '' S = Subtype.val ⁻¹' (f '' S) := by
      ext x
      exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, congrArg Subtype.val h⟩, fun ⟨y, hy, h⟩ =>
        ⟨y, hy, Subtype.ext h⟩⟩
    refine isBallWith_of_ball hψ hc hK hKU hKo hcK (f := f')
      (hf.codRestrict {p}ᶜ fun x h => hp ⟨x, h⟩)
      (himg _ ▸ hfo.preimage continuous_subtype_val) ?_
    rw [himg, hfs, ← hdc]
    refine congrArg _ (ext fun x => ?_)
    exact ⟨fun ⟨y, h⟩ => ⟨y, Subtype.ext h⟩, fun ⟨y, h⟩ => ⟨y, congrArg Subtype.val h⟩⟩

end Published3.Links.CapCore
