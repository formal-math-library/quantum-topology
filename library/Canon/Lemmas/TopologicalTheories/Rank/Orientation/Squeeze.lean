/-
Squeezing a collar of an embedded piece.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Squeezing the collar of a piece

For a closed piece with a collared boundary that is open on the interior, a deformation of the
ambient space that fixes everything off the interior of the piece carries everything off a
compact part of that interior out of it.

## Main results

* `FarTopology.Rank.exists_squeeze`.
-/

open Set Topology Function TopManifold
open scoped unitInterval

noncomputable section

namespace FarTopology.Rank

/-- An open set of heights below one gives an open set of a collar. -/
theorem isOpen_image_collar {Q P : Type} [TopologicalSpace Q] [TopologicalSpace P]
    {k : C(Q × I, P)} (hk : IsClosedEmbedding k) (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1}))
    {O : Set (Q × I)} (hO : IsOpen O) (hO1 : ∀ p ∈ O, (p.2 : ℝ) < 1) : IsOpen (k '' O) := by
  have h : k '' O = (k '' {p | (p.2 : ℝ) < 1}) \ k '' Oᶜ := by
    rw [← image_sdiff hk.injective]
    congr 1
    ext p
    exact ⟨fun h => ⟨hO1 p h, fun h' => h' h⟩, fun h => not_not.1 h.2⟩
  rw [h]
  exact hop.sdiff (hk.isClosedMap _ hO.isClosed_compl)

/-- The height after squeezing the lower part of the collar by time `t`. -/
def squeezeHeight (t u : I) : I :=
  Set.projIcc 0 1 zero_le_one (((u : ℝ) - t / 2) / (1 - t / 2))

/-- The denominator of the squeeze is positive. -/
theorem one_sub_half_pos (t : I) : 0 < 1 - (t : ℝ) / 2 := by linarith [t.2.2]

/-- The squeeze is continuous. -/
theorem continuous_squeezeHeight : Continuous fun p : I × I => squeezeHeight p.1 p.2 :=
  continuous_projIcc.comp (Continuous.div (by fun_prop) (by fun_prop)
    fun p => (one_sub_half_pos p.1).ne')

/-- The squeeze starts at the identity. -/
theorem squeezeHeight_zero_left (u : I) : squeezeHeight 0 u = u := by
  simp [squeezeHeight]

/-- The squeeze keeps the bottom and the top. -/
theorem squeezeHeight_zero_right (t : I) : squeezeHeight t 0 = 0 := by
  refine Set.projIcc_of_le_left _ ?_
  refine div_nonpos_of_nonpos_of_nonneg ?_ (one_sub_half_pos t).le
  rw [Set.Icc.coe_zero]
  linarith [t.2.1]

/-- The squeeze keeps the top. -/
theorem squeezeHeight_one_right (t : I) : squeezeHeight t 1 = 1 := by
  rw [squeezeHeight, Set.Icc.coe_one, div_self (one_sub_half_pos t).ne']
  exact Set.projIcc_right _

/-- At the end the lower half is squeezed to the bottom. -/
theorem squeezeHeight_one_left {u : I} (h : (u : ℝ) ≤ 1 / 2) : squeezeHeight 1 u = 0 := by
  refine Set.projIcc_of_le_left _ ?_
  refine div_nonpos_of_nonpos_of_nonneg ?_ (one_sub_half_pos 1).le
  simp only [Set.Icc.coe_one]
  linarith

/-- A function that follows `f` on the range of a closed embedding and is the second argument
off it is continuous on the union of the range and a closed set on which it is the second
argument. -/
theorem continuous_extend_snd {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {k : A → X} (hk : IsClosedEmbedding k) {f : I × A → X} (hf : Continuous f) {B : Set X}
    (hB : IsClosed B) (hcov : range k ∪ B = univ)
    (hagree : ∀ t a, k a ∈ B → f (t, a) = k a) :
    Continuous (extend (Prod.map id k) f (Prod.snd : I × X → X)) := by
  have hinj : Injective (Prod.map (id : I → I) k) := injective_id.prodMap hk.injective
  have hK : IsClosedEmbedding (Prod.map (id : I → I) k) :=
    ⟨IsEmbedding.id.prodMap hk.isEmbedding, by
      rw [range_prodMap, range_id]; exact isClosed_univ.prod hk.isClosed_range⟩
  rw [← continuousOn_univ]
  rw [show (univ : Set (I × X)) = range (Prod.map id k) ∪ Prod.snd ⁻¹' B from
    (eq_univ_of_forall fun p : I × X => (hcov.symm.subset (mem_univ p.2)).imp
      (fun ⟨a, ha⟩ => ⟨(p.1, a), Prod.ext rfl ha⟩) id).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hK.isClosed_range (hB.preimage continuous_snd)
  · rw [continuousOn_iff_continuous_domRestrict,
      ← (hK.isEmbedding.toHomeomorph).comp_continuous_iff']
    exact hf.congr fun p => (hinj.extend_apply f _ p).symm
  · refine continuous_snd.continuousOn.congr fun p hp => ?_
    by_cases hm : ∃ q, Prod.map id k q = p
    · obtain ⟨⟨t, a⟩, rfl⟩ := hm
      rw [hinj.extend_apply]
      exact hagree t a hp
    · exact extend_apply' _ _ _ hm

/-- **Squeezing a piece.** -/
theorem exists_squeeze {P W : Type} [TopologicalSpace P] [TopologicalSpace W] [CompactSpace P]
    (hP : IsTopologicalManifold 4 P) {e : C(P, W)} (he : IsClosedEmbedding e)
    (ho : IsOpenEmbedding ((boundary 4 P)ᶜ.domRestrict e)) :
    ∃ (H : C(I × W, W)) (K : Set W), IsCompact K ∧ K ⊆ e '' (boundary 4 P)ᶜ ∧
      (∀ x, H (0, x) = x) ∧ (∀ t, ∀ x ∈ (e '' (boundary 4 P)ᶜ)ᶜ, H (t, x) = x) ∧
      ∀ x ∈ Kᶜ, H (1, x) ∈ (e '' (boundary 4 P)ᶜ)ᶜ := by
  obtain ⟨k, hk, hk0, hkb, hko⟩ := exists_boundaryCollar hP
  set U := e '' (boundary 4 P)ᶜ with hUdef
  have hU : IsOpen U := by
    have := ho.isOpen_range
    rwa [Set.range_domRestrict] at this
  have hbU : ∀ {p}, p ∈ boundary 4 P → e p ∉ U := fun hp ⟨q, hq, hqp⟩ =>
    hq (he.injective hqp ▸ hp)
  -- the complement of the open collar off the boundary
  set B : Set W := (e '' (k '' {q | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1}))ᶜ with hBdef
  have hB : IsClosed B := by
    refine IsOpen.isClosed_compl ?_
    have h1 : IsOpen (k '' {q | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1}) := by
      have e1 : k '' {q | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1} =
          k '' {q | (q.2 : ℝ) < 1} ∩ (k '' {q | (q.2 : ℝ) ≤ 0})ᶜ := by
        ext p
        constructor
        · rintro ⟨q, ⟨h0, h1⟩, rfl⟩
          exact ⟨⟨q, h1, rfl⟩, fun ⟨q', hq', h⟩ => absurd (hk.injective h ▸ hq' : (q.2 : ℝ) ≤ 0)
            (not_le.2 h0)⟩
        · rintro ⟨⟨q, h1, rfl⟩, h⟩
          exact ⟨q, ⟨not_le.1 fun h0 => h ⟨q, h0, rfl⟩, h1⟩, rfl⟩
      rw [e1]
      exact hko.inter (hk.isClosedMap _ (isClosed_le (by fun_prop) continuous_const)).isOpen_compl
    have hs : k '' {q | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1} ⊆ (boundary 4 P)ᶜ := by
      rintro _ ⟨q, ⟨h0, -⟩, rfl⟩ hq
      rw [hkb q.1 q.2 hq] at h0
      exact lt_irrefl _ h0
    have := ho.isOpenMap _ (h1.preimage continuous_subtype_val)
    rwa [show ((boundary 4 P)ᶜ.domRestrict e) ''
        (Subtype.val ⁻¹' (k '' {q | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1})) =
        e '' (k '' {q | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1}) from Set.ext fun x =>
          ⟨fun ⟨p, hp, hx⟩ => ⟨p, hp, hx⟩, fun ⟨p, hp, hx⟩ => ⟨⟨p, hs hp⟩, hp, hx⟩⟩] at this
  have hcov' : range (fun q => e (k q)) ∪ B = univ :=
    eq_univ_of_forall fun x => by
      by_cases hx : x ∈ B
      · exact Or.inr hx
      · obtain ⟨_, ⟨q, -, rfl⟩, rfl⟩ := not_not.1 hx
        exact Or.inl ⟨q, rfl⟩
  have hek : IsClosedEmbedding fun q => e (k q) := he.comp hk
  let f : I × (boundary 4 P × I) → W := fun p => e (k (p.2.1, squeezeHeight p.1 p.2.2))
  have hf : Continuous f := e.continuous.comp (k.continuous.comp ((by fun_prop :
    Continuous fun p : I × (boundary 4 P × I) => p.2.1).prodMk
      (continuous_squeezeHeight.comp (by fun_prop :
        Continuous fun p : I × (boundary 4 P × I) => (p.1, p.2.2)))))
  have hagree : ∀ t a, e (k a) ∈ B → f (t, a) = e (k a) := by
    rintro t ⟨y, u⟩ ha
    show e (k (y, squeezeHeight t u)) = _
    rcases eq_or_lt_of_le u.2.1 with h0 | h0
    · obtain rfl : u = 0 := Subtype.ext h0.symm
      rw [squeezeHeight_zero_right]
    rcases eq_or_lt_of_le u.2.2 with h1 | h1
    · obtain rfl : u = 1 := Subtype.ext h1
      rw [squeezeHeight_one_right]
    exact absurd ⟨_, ⟨(y, u), ⟨h0, h1⟩, rfl⟩, rfl⟩ ha
  let H : C(I × W, W) := ⟨_, continuous_extend_snd hek hf hB hcov' hagree⟩
  have hinj : Injective (Prod.map (id : I → I) fun q => e (k q)) :=
    injective_id.prodMap hek.injective
  have hHk : ∀ t q, H (t, e (k q)) = e (k (q.1, squeezeHeight t q.2)) := fun t q =>
    hinj.extend_apply f _ (t, q)
  have hHoff : ∀ t x, x ∉ range (fun q => e (k q)) → H (t, x) = x := fun t x hx =>
    extend_apply' (f := Prod.map (id : I → I) fun q => e (k q)) f _ (t, x)
      fun ⟨q, hq⟩ => hx ⟨q.2, congrArg Prod.snd hq⟩
  refine ⟨H, e '' (k '' {q | (q.2 : ℝ) < 1 / 2})ᶜ, ?_, ?_, fun x => ?_, fun t x hx => ?_,
    fun x hx => ?_⟩
  · refine (IsClosed.isCompact ?_).image e.continuous
    refine IsOpen.isClosed_compl ?_
    have e1 : k '' {q | (q.2 : ℝ) < 1 / 2} =
        k '' {q | (q.2 : ℝ) < 1} ∩ (k '' {q | 1 / 2 ≤ (q.2 : ℝ)})ᶜ := by
      ext p
      constructor
      · rintro ⟨q, h1 : (q.2 : ℝ) < 1 / 2, rfl⟩
        exact ⟨⟨q, show (q.2 : ℝ) < 1 by linarith, rfl⟩,
          fun ⟨q', hq', h⟩ => absurd (hk.injective h ▸ hq' : 1 / 2 ≤ (q.2 : ℝ)) (not_le.2 h1)⟩
      · rintro ⟨⟨q, -, rfl⟩, h⟩
        exact ⟨q, show (q.2 : ℝ) < 1 / 2 from not_le.1 fun h0 => h ⟨q, h0, rfl⟩, rfl⟩
    rw [e1]
    exact hko.inter (hk.isClosedMap _ (isClosed_le continuous_const (by fun_prop))).isOpen_compl
  · refine image_mono (compl_subset_compl.2 fun p hp => ⟨(⟨p, hp⟩, 0), ?_, hk0 _⟩)
    show ((0 : I) : ℝ) < 1 / 2
    simp
  · by_cases hm : x ∈ range (fun q => e (k q))
    · obtain ⟨q, rfl⟩ := hm
      rw [hHk, squeezeHeight_zero_left]
    · exact hHoff 0 x hm
  · by_cases hm : x ∈ range (fun q => e (k q))
    · obtain ⟨⟨y, u⟩, rfl⟩ := hm
      rw [hHk]
      have hb : k (y, u) ∈ boundary 4 P := not_not.1 fun h => hx ⟨_, h, rfl⟩
      rw [hkb y u hb, squeezeHeight_zero_right]
    · exact hHoff t x hm
  · by_cases hm : x ∈ range (fun q => e (k q))
    · obtain ⟨⟨y, u⟩, rfl⟩ := hm
      have hu : (u : ℝ) ≤ 1 / 2 := le_of_lt (not_le.1 fun h => hx ⟨_, fun ⟨q', hq', h'⟩ => by
        obtain rfl := hk.injective h'
        exact not_lt.2 h hq', rfl⟩)
      rw [hHk, squeezeHeight_one_left hu, hk0]
      exact hbU y.2
    · rw [hHoff 1 x hm]
      rintro ⟨p, hp, rfl⟩
      refine hx ⟨p, fun ⟨q, _, hq⟩ => hm ⟨q, congrArg e hq⟩, rfl⟩

end FarTopology.Rank

end
