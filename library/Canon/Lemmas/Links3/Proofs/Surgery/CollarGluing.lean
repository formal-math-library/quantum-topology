/-
Gluing open three-manifolds along collars, compared with unions along the boundary.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Links3.Proofs.Surgery.OpenPiece
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarGluing

/-!
# Unions along the boundary and gluings of open collars

`Canon.IsGluedAlong` glues two open three-manifolds along open collars, with one of the collars
turned round.  `BordismB.SigmaManifold.IsUnionAlong` glues two compact manifolds along their common
boundary.  They agree when the open manifolds are the interiors of the compact ones.

## Main results

* `Published3.Links.isGluedAlong_iff_exists_isUnionAlong`: the two notions agree.

Every compact manifold with a collar has such an interior
(`Published3.Links.exists_isOpenPiece`), and the open collar is one in the sense of
`Canon.IsGluedAlong` (`Published3.Links.IsOpenPiece.isCollar_open`).
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB Manifold

noncomputable section

namespace Published3.Links

section Sets

variable {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) P]
  [IsManifold (𝓡 (m + 1)) ∞ P]
  {o : Manifold.Orientation (𝓡 (m + 1)) P} {ι : P → A.carrier} {C : S.carrier × ℝ → P}

/-- A point is in the collar or in the interior off the open collar. -/
theorem IsOpenPiece.mem_range_or (h : IsOpenPiece A a o ι C) (x : A.carrier) :
    (∃ q, a q = x) ∨ ∃ y ∉ range C, ι y = x := by
  by_cases hx : x ∈ range a
  · exact .inl hx
  · have hi : x ∈ range ι := by
      rw [h.range_eq, ← ModelWithCorners.compl_boundary, ← A.isBoundary_boundaryMap.2.2.1]
      rintro ⟨p, rfl⟩
      exact hx ⟨_, h.isCollar.2.2 p⟩
    obtain ⟨y, rfl⟩ := hi
    exact .inr ⟨y, fun ⟨q, hq⟩ => hx ⟨_, hq ▸ (h.collar_eq q.1 q.2).symm⟩, rfl⟩

variable {X : ClosedOrientedManifold (m + 1)} {i : A.carrier → X.carrier}
  {j : B.carrier → X.carrier}

/-- The two-sided collar of a union is a local diffeomorphism. -/
theorem isLocalDiffeomorph_unionBicollar (h : A.IsUnionAlong B a b X i j) :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞
      (SigmaManifold.unionBicollar a b i j) := fun ⟨s, p⟩ => by
  obtain ⟨ha, hb, hi, hj, -, -, -, -, hio, hjo, h0⟩ := h
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_prod_halfLineMk_sub (a := 0) hs) (IsLocalDiffeomorphAt.comp _ _
        (ha.1 _) (IsOpenPiece.isLocalDiffeomorphAt_of_preserves hi hio
          (mem_interior_of_isCollar ha (by simpa using hs) p)))) ?_
    filter_upwards [(continuous_fst.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show (s, p) ∈ Prod.fst ⁻¹' Iio (0 : ℝ) from hs)] with q hq
    rw [SigmaManifold.unionBicollar, if_pos (le_of_lt hq)]
    simp
  · exact h0 p
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_prod_halfLineMk_add (a := 0) (by simpa using hs))
        (IsLocalDiffeomorphAt.comp _ _ (hb.1 _) (IsOpenPiece.isLocalDiffeomorphAt_of_preserves hj
          hjo (mem_interior_of_isCollar hb (by simpa using hs) p)))) ?_
    filter_upwards [(continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show (s, p) ∈ Prod.fst ⁻¹' Ioi (0 : ℝ) from hs)] with q hq
    rw [SigmaManifold.unionBicollar, if_neg (not_le.2 hq)]
    simp

/-- The two sides of a union meet only at the start of the collars. -/
theorem apply_ne_of_pos (h : A.IsUnionAlong B a b X i j) {s : ℝ} (hs : 0 < s) (x : A.carrier)
    (p : S.carrier) : i x ≠ j (b (halfLineMk s, p)) := fun e => by
  obtain ⟨q, -, hq⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 e
  have h' := mem_interior_of_isCollar h.2.1 hs p
  rw [hq, ← ModelWithCorners.compl_boundary, ← B.isBoundary_boundaryMap.2.2.1] at h'
  exact h' (mem_range_self q)

/-- A point of the half line is determined by its coordinate. -/
theorem eq_of_halfLineMk_eq {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : halfLineMk s = halfLineMk s') : s = s' := by
  rw [← halfLineCoord_mk_of_nonneg hs, h, halfLineCoord_mk_of_nonneg hs']

/-- The two-sided collar of a union is injective. -/
theorem injective_unionBicollar (h : A.IsUnionAlong B a b X i j) :
    Injective (SigmaManifold.unionBicollar a b i j) := by
  rintro ⟨s, p⟩ ⟨s', p'⟩ e
  simp only [SigmaManifold.unionBicollar] at e
  split_ifs at e with h1 h2 h2
  · obtain ⟨e', rfl⟩ := Prod.mk.inj (h.1.2.1 (h.2.2.2.2.1 e))
    rw [neg_injective (eq_of_halfLineMk_eq (neg_nonneg.2 h1) (neg_nonneg.2 h2) e')]
  · exact absurd e (apply_ne_of_pos h (not_le.1 h2) _ _)
  · exact absurd e.symm (apply_ne_of_pos h (not_le.1 h1) _ _)
  · obtain ⟨e', rfl⟩ := Prod.mk.inj (h.2.1.2.1 (h.2.2.2.2.2.1 e))
    rw [eq_of_halfLineMk_eq (not_le.1 h1).le (not_le.1 h2).le e']

end Sets

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier}
  {P Q : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q]
  [IsManifold (𝓡 3) ∞ Q]
  {oP : Manifold.Orientation (𝓡 3) P} {oQ : Manifold.Orientation (𝓡 3) Q}
  {ι : P → A.carrier} {κ : Q → B.carrier} {CA : S.carrier × ℝ → P} {CB : S.carrier × ℝ → Q}
  {X : ClosedOrientedManifold 3}

/-- The open collar of an interior is closed towards its positive end. -/
theorem IsOpenPiece.isCollar_open (h : IsOpenPiece A a oP ι CA) : Canon.IsCollar CA where
  isLocalDiffeomorph := h.isLocalDiffeomorph_collar
  injective := h.injective_collar
  isClosed_ends c := by
    have e : CA '' (univ ×ˢ Ici c) = ι ⁻¹' (a '' {q | halfLineCoord q.1 ≤ Real.exp (-c)}) := by
      ext y
      constructor
      · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
        refine ⟨_, ?_, (h.collar_eq p t).symm⟩
        change halfLineCoord (halfLineMk (Real.exp (-t))) ≤ _
        rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (neg_le_neg ht)
      · rintro ⟨q, hq, e⟩
        obtain ⟨p, t, rfl⟩ := h.exists_of_mem_range ⟨q, e⟩
        rw [h.collar_eq] at e
        have hq : halfLineCoord q.1 ≤ Real.exp (-c) := hq
        rw [h.isCollar.2.1 e, halfLineCoord_mk_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp,
          neg_le_neg_iff] at hq
        exact ⟨(p, t), ⟨trivial, hq⟩, rfl⟩
    rw [e]
    exact (isClosed_image_halfLineCoord_le h.isCollar.1.contMDiff.continuous _).preimage
      h.isLocalDiffeomorph.contMDiff.continuous

/-- Turning the line of a two-sided collar. -/
theorem isLocalDiffeomorph_turn {β : ℝ × S.carrier → X.carrier}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 2)) (𝓡 3) ∞ β) :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 2)) (𝓡 3) ∞ fun q : ℝ × S.carrier => β (-q.1, q.2) := fun q =>
  IsLocalDiffeomorphAt.comp _ _ (((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.prodCongr
    (Diffeomorph.refl (𝓡 2) S.carrier ∞)).isLocalDiffeomorph q) (hβ _)

/-- The union of two manifolds along their boundary is glued from the interiors. -/
theorem isGluedAlong_of_isUnionAlong (hA : IsOpenPiece A a oP ι CA) (hB : IsOpenPiece B b oQ κ CB)
    {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j) :
    Canon.IsGluedAlong X.toOther oP.toOther (-oQ.toOther) CA CB id := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_odd_diffeomorph_eq_exp
  have hβ := isLocalDiffeomorph_unionBicollar h
  have hβi := injective_unionBicollar h
  have hne := fun {s : ℝ} (hs : 0 < s) => apply_ne_of_pos h hs
  set β := SigmaManifold.unionBicollar a b i j with hβd
  obtain ⟨ha, hb, hi, hj, hii, hji, hcov, heq, hio, hjo, -⟩ := h
  have hia : ∀ q, i (a q) = β (-halfLineCoord q.1, q.2) := fun q => by
    rw [hβd, SigmaManifold.unionBicollar, if_pos (neg_nonpos.2 (halfLineCoord_nonneg _)), neg_neg,
      halfLineMk_coord]
  have hjb : ∀ q, j (b q) = β (halfLineCoord q.1, q.2) := fun q => by
    rw [hβd, SigmaManifold.unionBicollar]
    split_ifs with hq
    · have h0 := hq.antisymm (halfLineCoord_nonneg _)
      rw [show q = (halfLineMk 0, q.2) from Prod.ext (by rw [← h0, halfLineMk_coord]) rfl]
      exact ((heq _ _).2 ⟨q.2, by rw [halfLineCoord_mk_of_nonneg le_rfl, neg_zero, ha.2.2],
        hb.2.2 _⟩).symm
    · rw [halfLineMk_coord]
  obtain ⟨jA, hAl, hAo, hAC, hAι⟩ := hA.exists_open hφ hφ' hβ hi hio hia
  obtain ⟨jB, hBl, hBo, hBC, hBκ⟩ := hB.exists_open hφ hφ' (isLocalDiffeomorph_turn hβ) hj hjo
    fun q => by rw [hjb, neg_neg]
  have hAβ : ∀ y ∉ range CA, ∀ q, i (ι y) ≠ β q := fun y hy q e => by
    rw [hβd, SigmaManifold.unionBicollar] at e
    split_ifs at e with hq
    · obtain ⟨p, t, rfl⟩ := hA.exists_of_mem_range ⟨_, (hii e).symm⟩
      exact hy ⟨_, rfl⟩
    · exact hne (not_le.1 hq) _ _ e
  have hBβ : ∀ y ∉ range CB, ∀ q, j (κ y) ≠ β q := fun y hy q e => by
    rw [hβd, SigmaManifold.unionBicollar] at e
    split_ifs at e with hq
    · obtain ⟨p, -, hp⟩ := (heq _ _).1 e.symm
      exact hB.notMem_boundary y p hp
    · obtain ⟨p, t, rfl⟩ := hB.exists_of_mem_range ⟨_, (hji e).symm⟩
      exact hy ⟨_, rfl⟩
  have hmeet : ∀ y y', i (ι y) ≠ j (κ y') := fun y y' e => by
    obtain ⟨p, hp, -⟩ := (heq _ _).1 e
    exact hA.notMem_boundary y p hp
  refine ⟨jA, jB, hAl, hBl, fun y y' e => ?_, fun y y' e => ?_,
    (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hAo,
    (Manifold.Orientation.preserves_toOther_iff (-oQ) _ _).2 fun y => ?_, ?_, fun y y' => ?_⟩
  · by_cases hy : y ∈ range CA <;> by_cases hy' : y' ∈ range CA
    · obtain ⟨⟨⟨p, t⟩, rfl⟩, ⟨p', t'⟩, rfl⟩ := And.intro hy hy'
      rw [hAC, hAC] at e
      obtain ⟨e', rfl⟩ := Prod.mk.inj (hβi e)
      rw [φ.injective e']
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy
      rw [hAC, hAι _ hy'] at e
      exact absurd e.symm (hAβ _ hy' _)
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy'
      rw [hAC, hAι _ hy] at e
      exact absurd e (hAβ _ hy _)
    · rw [hAι _ hy, hAι _ hy'] at e
      exact hA.injective (hii e)
  · by_cases hy : y ∈ range CB <;> by_cases hy' : y' ∈ range CB
    · obtain ⟨⟨⟨p, t⟩, rfl⟩, ⟨p', t'⟩, rfl⟩ := And.intro hy hy'
      rw [hBC, hBC] at e
      obtain ⟨e', rfl⟩ := Prod.mk.inj (hβi e)
      rw [φ.injective (neg_injective e')]
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy
      rw [hBC, hBκ _ hy'] at e
      exact absurd e.symm (hBβ _ hy' _)
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy'
      rw [hBC, hBκ _ hy] at e
      exact absurd e (hBβ _ hy _)
    · rw [hBκ _ hy, hBκ _ hy'] at e
      exact hB.injective (hji e)
  · have h := Orientation.preservesAt_neg_neg_iff.2 (hBo y)
    rwa [Orientation.neg_neg] at h
  · refine eq_univ_of_forall fun x => (hcov.symm.subset (mem_univ x)).imp ?_ ?_
    · rintro ⟨z, rfl⟩
      rcases hA.mem_range_or z with ⟨q, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨CA (q.2, φ.symm (-halfLineCoord q.1)), by rw [hAC, φ.apply_symm_apply, hia]⟩
      · exact ⟨y, hAι y hy⟩
    · rintro ⟨z, rfl⟩
      rcases hB.mem_range_or z with ⟨q, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨CB (q.2, φ.symm (-halfLineCoord q.1)), by
          rw [hBC, φ.apply_symm_apply, hjb, neg_neg]⟩
      · exact ⟨y, hBκ y hy⟩
  · constructor
    · intro e
      by_cases hy : y ∈ range CA <;> by_cases hy' : y' ∈ range CB
      · obtain ⟨⟨⟨p, t⟩, rfl⟩, ⟨p', t'⟩, rfl⟩ := And.intro hy hy'
        rw [hAC, hBC, ← hφ] at e
        obtain ⟨e', rfl⟩ := Prod.mk.inj (hβi e)
        exact ⟨p, t', rfl, by rw [φ.injective e', id]⟩
      · obtain ⟨⟨p, t⟩, rfl⟩ := hy
        rw [hAC, hBκ _ hy'] at e
        exact absurd e.symm (hBβ _ hy' _)
      · obtain ⟨⟨p, t⟩, rfl⟩ := hy'
        rw [hBC, hAι _ hy] at e
        exact absurd e (hAβ _ hy _)
      · rw [hAι _ hy, hBκ _ hy'] at e
        exact absurd e (hmeet _ _)
    · rintro ⟨p, t, rfl, rfl⟩
      rw [hAC, hBC, hφ, id]

/-- A manifold glued from the interiors is the union of the two manifolds along their boundary. -/
theorem exists_isUnionAlong_of_isGluedAlong (hA : IsOpenPiece A a oP ι CA)
    (hB : IsOpenPiece B b oQ κ CB)
    (h : Canon.IsGluedAlong X.toOther oP.toOther (-oQ.toOther) CA CB id) :
    ∃ (i : A.carrier → X.carrier) (j : B.carrier → X.carrier), A.IsUnionAlong B a b X i j := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_odd_diffeomorph_eq_exp
  obtain ⟨jA, jB, hAl, hBl, hAi, hBi, hAo, hBo, hcov, heq⟩ := h
  let β : ℝ × S.carrier → X.carrier := fun q => jA (CA (q.2, φ.symm q.1))
  have hβ : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 2)) (𝓡 3) ∞ β := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (((φ.symm.prodCongr (Diffeomorph.refl (𝓡 2) S.carrier ∞)).trans
      (Diffeomorph.prodComm 𝓘(ℝ) (𝓡 2) ℝ S.carrier ∞)).isLocalDiffeomorph q)
        (IsLocalDiffeomorphAt.comp _ _ (hA.isLocalDiffeomorph_collar _) (hAl _))
  have hβi : Injective β := fun q q' e => by
    obtain ⟨h2, h1⟩ := Prod.mk.inj (hA.injective_collar (hAi e))
    exact Prod.ext (φ.symm.injective h1) h2
  have hAC : ∀ p t, jA (CA (p, t)) = β (φ t, p) := fun p t => by
    simp only [β, φ.symm_apply_apply]
  have hBC : ∀ p t, jB (CB (p, t)) = β (-φ t, p) := fun p t => by
    rw [← hφ, ← hAC]
    exact ((heq _ _).2 ⟨p, t, rfl, rfl⟩).symm
  have hBo' : oQ.Preserves (-X.orientation) jB := fun y => by
    have h := Orientation.preservesAt_neg_neg_iff.2
      ((Manifold.Orientation.preserves_toOther_iff (-oQ) _ _).1 hBo y)
    rwa [Orientation.neg_neg] at h
  obtain ⟨i, hi, hio, hia, hiι⟩ := hA.exists_closed hφ hφ' hβ hAl
    ((Manifold.Orientation.preserves_toOther_iff _ _ _).1 hAo) hAC
  obtain ⟨j, hj, hjo, hjb, hjκ⟩ := hB.exists_closed hφ hφ' (isLocalDiffeomorph_turn hβ) hBl hBo' hBC
  simp only [neg_neg] at hjb
  have hu : SigmaManifold.unionBicollar a b i j = β := funext fun ⟨s, p⟩ => by
    rw [SigmaManifold.unionBicollar]
    split_ifs with hs
    · rw [hia, halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs), neg_neg]
    · rw [hjb, halfLineCoord_mk_of_nonneg (not_le.1 hs).le]
  have hAβ : ∀ y ∉ range CA, ∀ q, jA y ≠ β q := fun y hy q e => hy ⟨_, (hAi e).symm⟩
  have hBβ : ∀ y ∉ range CB, ∀ q, jB y ≠ β q := fun y hy q e => by
    obtain ⟨p, t, rfl, -⟩ := (heq _ _).1 e.symm
    exact hy ⟨_, rfl⟩
  have hmeet : ∀ y ∉ range CA, ∀ y', jA y ≠ jB y' := fun y hy y' e => by
    obtain ⟨p, t, -, rfl⟩ := (heq _ _).1 e
    exact hy ⟨_, rfl⟩
  refine ⟨i, j, hA.isCollar, hB.isCollar, hi, hj, fun x x' e => ?_, fun x x' e => ?_, ?_,
    fun x x' => ?_, hio, hjo, fun p => hu ▸ hβ _⟩
  · rcases hA.mem_range_or x with ⟨q, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases hA.mem_range_or x' with ⟨q', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [hia, hia] at e
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hβi e)
      rw [show q = q' from Prod.ext (halfLine_ext (neg_injective h1)) h2]
    · rw [hia, hiι _ hy'] at e
      exact absurd e.symm (hAβ _ hy' _)
    · rw [hia, hiι _ hy] at e
      exact absurd e (hAβ _ hy _)
    · rw [hiι _ hy, hiι _ hy'] at e
      rw [hAi e]
  · rcases hB.mem_range_or x with ⟨q, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases hB.mem_range_or x' with ⟨q', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [hjb, hjb] at e
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hβi e)
      rw [show q = q' from Prod.ext (halfLine_ext h1) h2]
    · rw [hjb, hjκ _ hy'] at e
      exact absurd e.symm (hBβ _ hy' _)
    · rw [hjb, hjκ _ hy] at e
      exact absurd e (hBβ _ hy _)
    · rw [hjκ _ hy, hjκ _ hy'] at e
      rw [hBi e]
  · have hβr : ∀ q, β q ∈ range i ∪ range j := fun ⟨s, p⟩ => by
      rw [← hu, SigmaManifold.unionBicollar]
      split_ifs
      exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
    refine eq_univ_of_forall fun x => ?_
    rcases hcov.symm.subset (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · by_cases hy : y ∈ range CA
      · obtain ⟨⟨p, t⟩, rfl⟩ := hy
        exact hAC p t ▸ hβr _
      · exact .inl ⟨_, hiι y hy⟩
    · by_cases hy : y ∈ range CB
      · obtain ⟨⟨p, t⟩, rfl⟩ := hy
        exact hBC p t ▸ hβr _
      · exact .inr ⟨_, hjκ y hy⟩
  · constructor
    · intro e
      rcases hA.mem_range_or x with ⟨q, rfl⟩ | ⟨y, hy, rfl⟩ <;>
        rcases hB.mem_range_or x' with ⟨q', rfl⟩ | ⟨y', hy', rfl⟩
      · rw [hia, hjb] at e
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hβi e)
        have h0 := halfLineCoord_nonneg q.1
        have h0' := halfLineCoord_nonneg q'.1
        refine ⟨q.2, ?_, ?_⟩
        · rw [← hA.isCollar.2.2, ← show halfLineCoord q.1 = 0 by linarith, halfLineMk_coord]
        · rw [← hB.isCollar.2.2, ← show halfLineCoord q'.1 = 0 by linarith, halfLineMk_coord, h2]
      · rw [hia, hjκ _ hy'] at e
        exact absurd e.symm (hBβ _ hy' _)
      · rw [hjb, hiι _ hy] at e
        exact absurd e (hAβ _ hy _)
      · rw [hiι _ hy, hjκ _ hy'] at e
        exact absurd e (hmeet _ hy _)
    · rintro ⟨p, rfl, rfl⟩
      rw [← hA.isCollar.2.2, ← hB.isCollar.2.2, hia, hjb, halfLineCoord_mk_of_nonneg le_rfl,
        neg_zero]

/-- Parametrising the second collar by another diffeomorphism turns any gluing map into the
identity. -/
theorem isGluedAlong_iff_id {M : Canon.ClosedOrientedManifold 3} {F : Type}
    {oA : Canon.ManifoldOrientation (𝓡 3) P} {oB : Canon.ManifoldOrientation (𝓡 3) Q}
    {CA : F × ℝ → P} {CB : F × ℝ → Q} (φ : F ≃ F) :
    Canon.IsGluedAlong M oA oB CA CB φ ↔
      Canon.IsGluedAlong M oA oB CA (fun q => CB (φ.symm q.1, q.2)) id := by
  refine exists_congr fun jA => exists_congr fun jB => ?_
  have h : ∀ x y, (∃ p t, y = CB (p, t) ∧ x = CA (φ p, -t)) ↔
      ∃ p t, y = CB (φ.symm p, t) ∧ x = CA (id p, -t) := fun x y =>
    ⟨fun ⟨p, t, h⟩ => ⟨φ p, t, by simpa using h⟩, fun ⟨p, t, h⟩ => ⟨φ.symm p, t, by simpa using h⟩⟩
  exact ⟨fun g => { g with eq_iff := fun x y => (g.eq_iff x y).trans (h x y) },
    fun g => { g with eq_iff := fun x y => (g.eq_iff x y).trans (h x y).symm }⟩

/-- **Gluing open three-manifolds along collars is the union along the boundary**: let `P` and `Q`
be the interiors of `A` and `B`, with the collars of `A` and `B` as open collars, the second one
parametrised by `φ`.  A closed manifold is glued from `P` and the reverse of `Q` by `φ` if and
only if it is the union of `A` and the reverse of `B` along `S`. -/
theorem isGluedAlong_iff_exists_isUnionAlong (φ : S.carrier ≃ S.carrier)
    (hA : IsOpenPiece A a oP ι CA) (hB : IsOpenPiece B b oQ κ fun q => CB (φ.symm q.1, q.2)) :
    Canon.IsGluedAlong X.toOther oP.toOther (-oQ.toOther) CA CB φ ↔
      ∃ (i : A.carrier → X.carrier) (j : B.carrier → X.carrier), A.IsUnionAlong B a b X i j :=
  (isGluedAlong_iff_id φ).trans ⟨exists_isUnionAlong_of_isGluedAlong hA hB,
    fun ⟨_, _, h⟩ => isGluedAlong_of_isUnionAlong hA hB h⟩

end Published3.Links
