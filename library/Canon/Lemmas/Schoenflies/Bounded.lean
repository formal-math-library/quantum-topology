/-
The generalized Schoenflies theorem: a bicollared sphere in a normed space bounds a ball.
-/
import Canon.Lemmas.Schoenflies.Inversion
import Canon.Lemmas.Schoenflies.Sides
import Canon.Lemmas.Schoenflies.Unbounded

/-!
# A bicollared sphere bounds a ball

Let `E` be a real normed space of dimension at least two with compact closed balls, `S` its unit
sphere, and `c : S × ℝ → E` an open embedding, a bicollar of the sphere `c (S × 0)`.  The
generalized Schoenflies theorem (M. Brown, 1960; B. Mazur, 1959; M. Morse, 1960) says that
`c (S × 0)` bounds a ball: it is the image of the unit sphere under an embedding of the closed
unit ball.

The collar has two sides (`Schoenflies.exists_sides`), one of them bounded.  The unbounded side
is an embedded exterior of the unit ball (`Schoenflies.exists_isClosedEmbedding_of_unbounded_side`).
An inversion about a point of the bounded side off the collar exchanges the two sides, and
inverting the embedded exterior of the new unbounded side gives the ball
(`Schoenflies.exists_ball_of_exterior`).

## Main results

* `Schoenflies.image_norm_gt_eq`: the image of the open exterior under the embedding of the
  unbounded side.
* `Schoenflies.exists_ball_of_bounded_side`: the bounded side of a bicollared sphere, with the
  adjacent half of the band, is a closed ball with open interior.
* `Schoenflies.exists_ball_of_bicollar`: a bicollared sphere bounds a ball.
-/

open Set Metric Topology Filter

namespace Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reversing the direction of a collar gives a collar. -/
theorem isOpenEmbedding_flip {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]
    {c : S × ℝ → M} (hc : IsOpenEmbedding c) :
    IsOpenEmbedding fun q : S × ℝ => c (q.1, -q.2) :=
  hc.comp ((Homeomorph.refl S).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding

omit [NormedSpace ℝ E] in
/-- The image of the open exterior of the unit ball under an embedding of the unbounded side.
If the sides `A` and `B` of a collar `c` are disjoint and cover the complement of the band
`c (S × (-1, 1))`, and `e` is an injective map of the exterior `{z | 1 ≤ ‖z‖}` onto
`B ∪ c (S × [0, 1])` which is `c (·, 0)` on the unit sphere, then the image of `{z | 1 < ‖z‖}` is
the complement of `A ∪ c (S × [-1, 0])`. -/
theorem image_norm_gt_eq {c : sphere (0 : E) 1 × ℝ → E} (hc : Function.Injective c)
    {A B : Set E} (hAB : Disjoint A B)
    (hcover : A ∪ B = (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)
    (hcA : c '' (univ ×ˢ Iic (-1 : ℝ)) ⊆ A) (hcB : c '' (univ ×ˢ Ici (1 : ℝ)) ⊆ B)
    {e : {z : E // 1 ≤ ‖z‖} → E} (he : Function.Injective e)
    (hrange : range e = B ∪ c '' (univ ×ˢ Icc (0 : ℝ) 1))
    (hsph : ∀ (z : E) (hz : ‖z‖ = 1),
      e ⟨z, hz.ge⟩ = c (⟨z, mem_sphere_zero_iff_norm.2 hz⟩, 0)) :
    e '' {z | 1 < ‖(z : E)‖} = (A ∪ c '' (univ ×ˢ Icc (-1 : ℝ) 0))ᶜ := by
  have hAband : ∀ x ∈ A, x ∉ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) := fun x hx => by
    have : x ∈ A ∪ B := Or.inl hx
    rwa [hcover] at this
  have hBband : ∀ x ∈ B, x ∉ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) := fun x hx => by
    have : x ∈ A ∪ B := Or.inr hx
    rwa [hcover] at this
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩ hx
    have hz1 : 1 < ‖(z : E)‖ := hz
    have hmem : e z ∈ B ∪ c '' (univ ×ˢ Icc (0 : ℝ) 1) := hrange ▸ mem_range_self z
    rcases hmem with hzB | ⟨q, ⟨-, hq⟩, hqz⟩
    · rcases hx with hxA | ⟨q', ⟨-, hq'⟩, hq'z⟩
      · exact Set.disjoint_left.mp hAB hxA hzB
      · rcases eq_or_lt_of_le hq'.1 with h1 | h1
        · have hA' : c q' ∈ A := hcA ⟨q', ⟨mem_univ _, h1.ge⟩, rfl⟩
          rw [hq'z] at hA'
          exact Set.disjoint_left.mp hAB hA' hzB
        · exact hBband _ hzB ⟨q', ⟨mem_univ _, ⟨h1, lt_of_le_of_lt hq'.2 zero_lt_one⟩⟩, hq'z⟩
    · rcases hx with hxA | ⟨q', ⟨-, hq'⟩, hq'z⟩
      · rcases eq_or_lt_of_le hq.2 with h1 | h1
        · have hB' : c q ∈ B := hcB ⟨q, ⟨mem_univ _, h1.ge⟩, rfl⟩
          rw [hqz] at hB'
          exact Set.disjoint_left.mp hAB hxA hB'
        · exact hAband _ hxA
            ⟨q, ⟨mem_univ _, ⟨lt_of_lt_of_le (by norm_num) hq.1, h1⟩⟩, hqz⟩
      · have hqq : q = q' := hc (hqz.trans hq'z.symm)
        have h0 : q.2 = 0 := le_antisymm (hqq ▸ hq'.2) hq.1
        have hs : ‖(q.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.1 q.1.2
        have hzq : e z = e ⟨q.1, hs.ge⟩ := by
          rw [hsph q.1 hs, ← hqz]
          exact congrArg c (Prod.ext rfl h0)
        have hzs : (z : E) = q.1 := congrArg Subtype.val (he hzq)
        rw [hzs, hs] at hz1
        exact lt_irrefl _ hz1
  · intro hx
    have hxA : x ∉ A := fun h => hx (Or.inl h)
    have hxc : x ∉ c '' (univ ×ˢ Icc (-1 : ℝ) 0) := fun h => hx (Or.inr h)
    have hxr : x ∈ range e := by
      rw [hrange]
      by_cases hxb : x ∈ c '' (univ ×ˢ Ioo (-1 : ℝ) 1)
      · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hxb
        refine Or.inr ⟨q, ⟨mem_univ _, ⟨?_, hq.2.le⟩⟩, rfl⟩
        by_contra hneg
        exact hxc ⟨q, ⟨mem_univ _, ⟨hq.1.le, (not_le.mp hneg).le⟩⟩, rfl⟩
      · have : x ∈ A ∪ B := by
          rw [hcover]
          exact hxb
        exact Or.inl (this.resolve_left hxA)
    obtain ⟨z, rfl⟩ := hxr
    refine ⟨z, ?_, rfl⟩
    change 1 < ‖(z : E)‖
    refine lt_of_le_of_ne z.2 fun h1 => hxc ?_
    exact ⟨(⟨z, mem_sphere_zero_iff_norm.2 h1.symm⟩, 0), ⟨mem_univ _, ⟨by norm_num, le_rfl⟩⟩,
      (hsph z h1.symm).symm⟩

/-- The bounded side of a bicollared sphere is a ball.  Let `c` be an open embedding of `S × ℝ`,
`S` the unit sphere, whose complement of the band `c (S × (-1, 1))` is the union of the disjoint
closed sets `A ⊇ c (S × (-∞, -1])` and `B ⊇ c (S × [1, ∞))`, with `A` bounded.  Then `c (S × 0)`
is the image of the unit sphere under an embedding of the closed unit ball which maps the open
ball onto an open set. -/
theorem exists_ball_of_bounded_side [ProperSpace E] [Nontrivial E]
    {c : sphere (0 : E) 1 × ℝ → E} (hc : IsOpenEmbedding c) {A B : Set E}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hcover : A ∪ B = (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)
    (hcA : c '' (univ ×ˢ Iic (-1 : ℝ)) ⊆ A) (hcB : c '' (univ ×ˢ Ici (1 : ℝ)) ⊆ B)
    (hbdd : Bornology.IsBounded A) :
    ∃ f : closedBall (0 : E) 1 → E, IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧
      f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0) := by
  have hAband : ∀ x ∈ A, x ∉ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) := fun x hx => by
    have : x ∈ A ∪ B := Or.inl hx
    rwa [hcover] at this
  have hBband : ∀ x ∈ B, x ∉ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) := fun x hx => by
    have : x ∈ A ∪ B := Or.inr hx
    rwa [hcover] at this
  have hcov : ∀ x, x ∉ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) → x ∈ A ∨ x ∈ B := fun x hx => by
    have : x ∈ A ∪ B := by
      rw [hcover]
      exact hx
    exact this
  -- a point of the bounded side off the collar
  obtain ⟨p, hpA, hpc⟩ : ∃ p ∈ A, p ∉ range c := by
    by_contra hcon
    have hsub : A ⊆ c '' (univ ×ˢ Iic (-1 : ℝ)) := by
      intro x hx
      obtain ⟨q, rfl⟩ : x ∈ range c := by
        by_contra h
        exact hcon ⟨x, hx, h⟩
      refine ⟨q, ⟨mem_univ _, ?_⟩, rfl⟩
      by_contra hq
      rcases lt_or_ge q.2 1 with h1 | h1
      · exact hAband _ hx ⟨q, ⟨mem_univ _, ⟨not_le.mp hq, h1⟩⟩, rfl⟩
      · exact Set.disjoint_left.mp hAB hx (hcB ⟨q, ⟨mem_univ _, h1⟩, rfl⟩)
    have hAc : IsCompact A := Metric.isCompact_of_isClosed_isBounded hA hbdd
    rw [Subset.antisymm hsub hcA] at hAc
    have h2 : IsCompact (univ ×ˢ Iic (-1 : ℝ) : Set (sphere (0 : E) 1 × ℝ)) :=
      hc.isEmbedding.isInducing.isCompact_iff.mpr hAc
    have h3 := (h2.image continuous_snd).bddBelow
    obtain ⟨s₀⟩ : Nonempty (sphere (0 : E) 1) :=
      (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    refine not_bddBelow_Iic (-1 : ℝ) (h3.mono ?_)
    intro t ht
    exact ⟨(s₀, t), ⟨mem_univ _, ht⟩, rfl⟩
  have hcp : ∀ q, c q ≠ p := fun q h => hpc ⟨q, h⟩
  have hpB : p ∉ B := fun h => Set.disjoint_left.mp hAB hpA h
  have hJ : Function.Involutive (unitInversion p) := unitInversion_involutive p
  -- the inverted collar
  have hc' : IsOpenEmbedding fun q : sphere (0 : E) 1 × ℝ => unitInversion p (c (q.1, -q.2)) := by
    have hflip := isOpenEmbedding_flip hc
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (continuousOn_unitInversion p).comp_continuous hflip.continuous fun q => hcp _
    · exact hJ.injective.comp hflip.injective
    · intro U hU
      have : (fun q : sphere (0 : E) 1 × ℝ => unitInversion p (c (q.1, -q.2))) '' U =
          unitInversion p ⁻¹' ((fun q : sphere (0 : E) 1 × ℝ => c (q.1, -q.2)) '' U) := by
        rw [← image_eq_preimage_of_inverse hJ hJ, ← image_comp]
        rfl
      rw [this]
      refine isOpen_preimage_unitInversion (hflip.isOpenMap _ hU) ?_
      rintro ⟨q, -, hq⟩
      exact hcp _ hq
  -- the sides of the inverted collar
  have hA' : IsClosed (insert p (unitInversion p ⁻¹' B)) := by
    rw [← isOpen_compl_iff]
    have : (insert p (unitInversion p ⁻¹' B))ᶜ = {p}ᶜ ∩ unitInversion p ⁻¹' Bᶜ := by
      ext y
      simp only [mem_compl_iff, mem_insert_iff, mem_preimage, mem_inter_iff, mem_singleton_iff,
        not_or]
    rw [this]
    exact (continuousOn_unitInversion p).isOpen_inter_preimage isOpen_compl_singleton
      hB.isOpen_compl
  have hB' : IsClosed (unitInversion p ⁻¹' A \ {p}) := by
    rw [← isOpen_compl_iff]
    have : (unitInversion p ⁻¹' A \ {p})ᶜ = insert p (unitInversion p ⁻¹' Aᶜ) := by
      ext y
      constructor
      · intro h
        by_cases hyp : y = p
        · exact Or.inl hyp
        · exact Or.inr fun hyA => h ⟨hyA, hyp⟩
      · rintro (h | h) ⟨h1, h2⟩
        · exact h2 h
        · exact h h1
    rw [this]
    exact isOpen_insert_preimage_unitInversion hA.isOpen_compl (by rwa [compl_compl])
  have hAB' : Disjoint (insert p (unitInversion p ⁻¹' B)) (unitInversion p ⁻¹' A \ {p}) := by
    rw [Set.disjoint_left]
    rintro y (rfl | hy) ⟨hy2, hy3⟩
    · exact hy3 rfl
    · exact Set.disjoint_left.mp hAB hy2 hy
  have hband' : (fun q : sphere (0 : E) 1 × ℝ => unitInversion p (c (q.1, -q.2))) ''
      (univ ×ˢ Ioo (-1 : ℝ) 1) = unitInversion p ⁻¹' (c '' (univ ×ˢ Ioo (-1 : ℝ) 1)) := by
    ext y
    constructor
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      rw [mem_preimage, hJ]
      exact ⟨(s, -t), ⟨mem_univ _, ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, hty⟩
      refine ⟨(s, -t), ⟨mem_univ _, ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩⟩, ?_⟩
      change unitInversion p (c (s, - -t)) = y
      rw [neg_neg, hty, hJ]
  have hcover' : insert p (unitInversion p ⁻¹' B) ∪ (unitInversion p ⁻¹' A \ {p}) =
      ((fun q : sphere (0 : E) 1 × ℝ => unitInversion p (c (q.1, -q.2))) ''
        (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := by
    rw [hband']
    ext y
    constructor
    · rintro ((rfl | hy) | ⟨hy, -⟩)
      · rw [mem_compl_iff, mem_preimage, unitInversion_center]
        exact hAband _ hpA
      · exact hBband _ hy
      · exact hAband _ hy
    · intro hy
      rcases hcov _ hy with h | h
      · by_cases hyp : y = p
        · exact Or.inl (Or.inl hyp)
        · exact Or.inr ⟨h, hyp⟩
      · exact Or.inl (Or.inr h)
  have hcA' : (fun q : sphere (0 : E) 1 × ℝ => unitInversion p (c (q.1, -q.2))) ''
      (univ ×ˢ Iic (-1 : ℝ)) ⊆ insert p (unitInversion p ⁻¹' B) := by
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine mem_insert_of_mem _ ?_
    rw [mem_preimage, hJ]
    exact hcB ⟨(s, -t), ⟨mem_univ _, show (1 : ℝ) ≤ -t from le_neg.mp ht⟩, rfl⟩
  have hcB' : (fun q : sphere (0 : E) 1 × ℝ => unitInversion p (c (q.1, -q.2))) ''
      (univ ×ˢ Ici (1 : ℝ)) ⊆ unitInversion p ⁻¹' A \ {p} := by
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨?_, fun h => hcp _ (unitInversion_eq_center_iff.mp h)⟩
    rw [mem_preimage, hJ]
    exact hcA ⟨(s, -t), ⟨mem_univ _, show -t ≤ (-1 : ℝ) from neg_le_neg ht⟩, rfl⟩
  have hbdd' : Bornology.IsBounded (insert p (unitInversion p ⁻¹' B)) := by
    obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hB.isOpen_compl p hpB
    refine (isBounded_closedBall (x := p) (r := r⁻¹)).subset ?_
    rintro y (rfl | hy)
    · exact mem_closedBall_self (inv_nonneg.mpr hr.le)
    · rw [mem_closedBall, dist_eq_norm]
      have h1 : r ≤ ‖y - p‖⁻¹ := by
        rw [← norm_unitInversion_sub, ← dist_eq_norm]
        by_contra hlt
        exact hrB (mem_ball.mpr (not_le.mp hlt)) hy
      have hpos : 0 < ‖y - p‖ := inv_pos.mp (hr.trans_le h1)
      exact (le_inv_comm₀ hr hpos).mp h1
  -- the exterior embedding of the new unbounded side
  obtain ⟨e, he, hrange, hsph⟩ :=
    exists_isClosedEmbedding_of_unbounded_side hc' hA' hB' hAB' hcover' hcA' hcB' hbdd'
  have hpe : p ∉ range e := by
    rw [hrange]
    rintro (h | ⟨q, -, hq⟩)
    · exact h.2 rfl
    · exact hcp _ (unitInversion_eq_center_iff.mp hq)
  have himg := image_norm_gt_eq hc'.injective hAB' hcover' hcA' hcB' he.injective hrange hsph
  have hcomp : IsCompact ((fun q : sphere (0 : E) 1 × ℝ => unitInversion p (c (q.1, -q.2))) ''
      (univ ×ˢ Icc (-1 : ℝ) 0)) := (isCompact_univ.prod isCompact_Icc).image hc'.continuous
  obtain ⟨f, hf, hfo, hfs⟩ := exists_ball_of_exterior he hpe
    (by rw [himg]; exact (hA'.union hcomp.isClosed).isOpen_compl)
    (by rw [himg, compl_compl]; exact hbdd'.union hcomp.isBounded)
  refine ⟨f, hf, hfo, ?_⟩
  have hval : ∀ (z : E) (hz : ‖z‖ = 1),
      f ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ = c (⟨z, mem_sphere_zero_iff_norm.2 hz⟩, 0) := by
    intro z hz
    rw [hfs z hz, hsph z hz, hJ, neg_zero]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, mem_sphere_zero_iff_norm.2 hy⟩, (hval y hy).symm⟩
  · rintro ⟨s, rfl⟩
    have hs : ‖(s : E)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    exact ⟨⟨s, mem_closedBall_zero_iff.2 hs.le⟩, hs, hval s hs⟩

/-- **The generalized Schoenflies theorem.**  In a real normed space of dimension at least two
with compact closed balls, a bicollared sphere bounds a ball: if `c` is an open embedding of
`S × ℝ`, `S` the unit sphere, then `c (S × 0)` is the image of the unit sphere under an embedding
of the closed unit ball which maps the open ball onto an open set. -/
theorem exists_ball_of_bicollar [ProperSpace E] (h : 1 < Module.rank ℝ E)
    {c : sphere (0 : E) 1 × ℝ → E} (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : E) 1 → E, IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧
      f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0) := by
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans h)
  obtain ⟨A, B, hA, hB, hAB, hcover, hcA, hcB, hbdd | hbdd⟩ := exists_sides h hc
  · exact exists_ball_of_bounded_side hc hA hB hAB hcover hcA hcB hbdd
  · have hband : (fun q : sphere (0 : E) 1 × ℝ => c (q.1, -q.2)) '' (univ ×ˢ Ioo (-1 : ℝ) 1) =
        c '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
      ext y
      constructor
      · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
        exact ⟨(s, -t), ⟨mem_univ _, ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩⟩, rfl⟩
      · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
        exact ⟨(s, -t), ⟨mem_univ _, ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩⟩,
          congrArg c (Prod.ext rfl (neg_neg t))⟩
    obtain ⟨f, hf, hfo, hfs⟩ := exists_ball_of_bounded_side (isOpenEmbedding_flip hc) hB hA
      hAB.symm (by rw [union_comm, hcover, hband])
      (by
        rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
        exact hcB ⟨(s, -t), ⟨mem_univ _, show (1 : ℝ) ≤ -t from le_neg.mp ht⟩, rfl⟩)
      (by
        rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
        exact hcA ⟨(s, -t), ⟨mem_univ _, show -t ≤ (-1 : ℝ) from neg_le_neg ht⟩, rfl⟩) hbdd
    refine ⟨f, hf, hfo, ?_⟩
    rw [hfs]
    congr 1
    funext s
    rw [neg_zero]

end Schoenflies
