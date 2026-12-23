/-
The end of a rectangle of a relative framed link, replaced by a collar in every link with the
same end.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Blend
import Canon.Lemmas.Skein.Relative.EndNormal.Family
import Canon.Lemmas.Skein.Relative.EndNormal.Junction
import Canon.Lemmas.Skein.Relative.EndNormalForm
import Canon.Lemmas.Skein.Relative.ReplaceEnd

/-!
# Surgery on the end of a rectangle

Let the rectangle `j` of a parametrised relative framed link start, read from its end `e`, on
the framed point `ξ i`, and let a collar of a piece of this framed point be given.  The blend
of the end into the collar (`Skein.exists_collar_blend`) can be made inside any neighbourhood
`V` of the framed point, and it is then a surgery which applies to every link with the same
end: the old end zone `Z` is taken out and the new zone `Y`, which is the collar near the
framed point, is put in (`Skein.IsRelLinkParam.exists_endSurgery`).  Each such link is joined to
the result of the surgery by a family of relative framed links, by the replacement of the end
of a rectangle (`Skein.IsRelLinkParam.isRelFamily_update_replaceEnd`).

## Main results

* `Skein.IsRelLinkParam.exists_endZone_blend`: the blend of an end into a collar, in the
  coordinates of the end, moving only points of a given small open set.
* `Skein.exists_depth_forall_mem_of_isOpen`: the part of small depth of a rectangle lies in a
  neighbourhood of its side of depth `0`.
* `Skein.IsRelLinkParam.exists_endSurgery`: the surgery, for all links with the same end.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **The blend of an end, in the coordinates of the end.**  Let `(b, a)` parametrise a relative
framed link whose rectangle `j`, read from its end `e`, starts on the framed point `ξ i`, and let
`G` be a collar of the piece `[c, 1]` of `ξ i`.  Let `U` be an open set which contains the
framed point and meets the rectangle `j` only at the depths at most `η` from the end.  Then
there is a smooth family `X v` of maps of the zone `[0, η] × [-1, 1]`, beginning with the end of
the rectangle, all equal to it at the depths `s ≥ η / 2`, all embedded with the same end line,
which move points only inside `U`, meet the link only in the old zone, and end with a map which
is the collar over `[c₁, 1]` to some depth `ε`. -/
theorem IsRelLinkParam.exists_endZone_blend (hξ : IsFramedPoints I univ ξ) {i : Fin k} {x₀ : W}
    {c c₁ : ℝ} {G : ℝ × ℝ → E} (hG : IsChartCollar I ξ i x₀ c 1 G)
    (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1)
    (hp : IsRelLinkParam I univ ξ b a) {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t)
    {U : Set W} (hU : IsOpen U) (hUξ : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ U)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hUη : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, endGerm (a j) e q ∈ U → q.1 ≤ η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∃ X : ℝ → ℝ × ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => X q.1 q.2)
        (univ ×ˢ (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ v, ∀ q ∈ Icc (η / 2) η ×ˢ Icc (-1 : ℝ) 1, X v q = endGerm (a j) e q) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, X v (0, t) = ξ i t) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (X v) (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1) q)) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, InjOn (X v) (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1,
        (X v q ∈ regionBoundary I (univ : Set W) ↔ q.1 = 0)) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1,
        X v q ≠ endGerm (a j) e q → X v q ∈ U ∧ endGerm (a j) e q ∈ U) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1,
        X v q ∈ bandSet b ∪ arcSet a →
          X v q ∈ endGerm (a j) e '' (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, X 0 q = endGerm (a j) e q) ∧
      ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc c₁ 1, X 1 (s, t) = collarMap I x₀ G (s, t) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsub : Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    rect_subset_of_le hη1.le
  obtain ⟨ε, hε, hεη, A, h1, h2, h3, h4, h5, -, -, h8⟩ := exists_collar_blend hG hcc
    (Or.inr ⟨rfl, rfl⟩) hU (fun t ht => hUξ t ⟨hG.le_left.trans ht.1, ht.2⟩)
    hp.isRelFamily_const (j := j) (e := e) (fun _ _ => hje) (half_pos hη)
  -- the members of the blend at the time `0` of the constant family
  have hlink : ∀ v ∈ Icc (0 : ℝ) 1, IsRelLinkParam I univ ξ b (Function.update a j (A v 0)) :=
    fun v hv => h2 v hv 0 h01
  have hfam : IsRelFamily I univ ξ (fun _ : ℝ => b) fun v => Function.update a j (A v 0) :=
    hp.isRelFamily_const.update_of_contMDiffOn j h1 contDiff_id contDiff_const hlink
  have hA0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A 0 0 q = a j q := h3 0
  have hXa : ∀ v q, endGerm (A v 0) e q = A v 0 (endFlip e q) := fun v q => endGerm_apply _ _ _
  have hga : ∀ q, endGerm (a j) e q = a j (endFlip e q) := fun q => endGerm_apply _ _ _
  have hmoved : ∀ v ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1,
      endGerm (A v 0) e q ≠ endGerm (a j) e q →
        endGerm (A v 0) e q ∈ U ∧ endGerm (a j) e q ∈ U := by
    intro v hv q hq hne
    rw [hXa, hga] at hne ⊢
    exact h4 v hv 0 h01 _ (endFlip_mem (hsub hq)) hne
  refine ⟨ε, hε, hεη.trans (half_le_self hη.le), fun v => endGerm (A v 0) e, ?_, ?_, ?_, ?_, ?_,
    ?_, hmoved, ?_, ?_, ?_⟩
  · have hslice : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 0 q.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
      have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1, (0 : ℝ), q.2) : ℝ × ℝ × ℝ × ℝ) :=
        contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
      exact h1.comp hρ.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, mem_univ _, hq.2⟩
    exact (contMDiffOn_endGerm_family (a := fun v => A v 0) e hslice).mono
      (prod_mono Subset.rfl hsub)
  · exact fun v q hq => h8 v 0 q hq.1.1
  · intro v hv t ht
    have h0 := hfam.endGerm_zero_eq hξ h01 hv (j := j) (e := e) (i := i) (fun t ht => by
      rw [Function.update_self, hXa, hA0 _ (endFlip_mem ⟨h01, ht⟩), ← hga]
      exact hje t ht) t ht
    rwa [Function.update_self] at h0
  · intro v hv q hq
    have h0 := (hlink v hv).injective_mfderivWithin_endGerm j e (hsub hq)
    have hsm := (hlink v hv).contMDiffOn_endGerm j e
    rw [Function.update_self] at h0 hsm
    exact KRel.injective_mfderivWithin_of_subset hsub
      (((uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc (by norm_num))) q hq) hsm (hsub hq) h0
  · intro v hv
    have h0 := (hlink v hv).injOn_endGerm j e
    rw [Function.update_self] at h0
    exact h0.mono hsub
  · intro v hv q hq
    have h0 := (hlink v hv).endGerm_mem_regionBoundary_iff j e (hsub hq)
    rw [Function.update_self] at h0
    rw [h0]
    exact ⟨fun h => h.resolve_right (by linarith [hq.1.2]), Or.inl⟩
  · intro v hv q hq hx
    by_cases hne : endGerm (A v 0) e q = endGerm (a j) e q
    · exact ⟨q, hq, hne.symm⟩
    · have hxU := (hmoved v hv q hq hne).1
      rcases hx with ⟨i', s, t, ht, hb⟩ | hx
      · have h0 := (hlink v hv).band_ne_endGerm i' j e s t ht (hsub hq)
        rw [Function.update_self] at h0
        exact absurd hb h0
      · obtain ⟨j', p, hp', hap⟩ := exists_of_mem_arcSet hx
        by_cases hj : j' = j
        · subst hj
          have hpU : endGerm (a j') e (endFlip e p) ∈ U := by
            rw [hga, endFlip_endFlip, hap]
            exact hxU
          refine ⟨endFlip e p, ⟨⟨(endFlip_mem hp').1.1, hUη _ (endFlip_mem hp') hpU⟩,
            (endFlip_mem hp').2⟩, ?_⟩
          rw [hga, endFlip_endFlip, hap]
        · have h0 := (hlink v hv).arc_ne_endGerm hj e hp' (hsub hq)
          rw [Function.update_self, Function.update_of_ne hj] at h0
          exact absurd hap h0
  · intro q hq
    change endGerm (A 0 0) e q = endGerm (a j) e q
    rw [hXa, hA0 _ (endFlip_mem (hsub hq)), ← hga]
  · exact h5 0 h01

omit [ChartedSpace H W] [T2Space W] in
/-- A continuous map of the rectangle `[0, 1] × [-1, 1]` which sends the side of depth `0` into
an open set sends the part of the rectangle of small depth into it. -/
theorem exists_depth_forall_mem_of_isOpen {g : ℝ × ℝ → W}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) {V : Set W} (hV : IsOpen V)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, g (0, t) ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q ∈ Icc (0 : ℝ) δ ×ˢ Icc (-1 : ℝ) 1, g q ∈ V := by
  have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ g ⁻¹' Vᶜ) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hg.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hV.isClosed_compl)
      inter_subset_left
  obtain ⟨ε, hε, hle⟩ := hK.exists_forall_le' (f := fun q : ℝ × ℝ => q.1)
    continuous_fst.continuousOn (a := 0) (by
      rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hq⟩
      rcases hs.1.eq_or_lt with h | h
      · exact absurd (h0 t ht) (h ▸ hq)
      · exact h)
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, fun q hq => ?_⟩
  by_contra hqV
  have h1 := hle q ⟨⟨⟨hq.1.1, hq.1.2.trans (min_le_right _ _)⟩, hq.2⟩, hqV⟩
  have h2 : q.1 ≤ ε / 2 := hq.1.2.trans (min_le_left _ _)
  change ε ≤ q.1 at h1
  linarith

/-- **Surgery on an end.**  Let `(b, a)` parametrise a relative framed link whose rectangle `j`,
read from its end `e`, starts on the framed point `ξ i`; let `G` be a collar of the piece
`[c, 1]` of `ξ i`, let `V` be an open set which contains the framed point, and `η₁ > 0`.  Then
there are a depth `η < η₁`, a depth `ε > 0` and two subsets `Z` and `Y` of `V` as follows.  Let
`(b', a')` parametrise any relative framed link whose rectangle `j'`, read from its end `e'`, is
the rectangle `a j` read from the end `e` to the depth `η`, and whose points in `V` lie on the
first link.  Then the rectangle `a' j'` is the first member of a family `R v` of rectangles,
all equal to it beyond the depth `η` and with the same end line, such that the bands `b'` and
the rectangles `a'` with `R v` in the place of `a' j'` are a family of relative framed links;
the last of these links is the link with `Z` taken out and `Y` put in, it is collared at its
end on `ξ i` over `[c₁, 1]` to the depth `ε`, and the points of the rectangle outside `V` are
not moved. -/
theorem IsRelLinkParam.exists_endSurgery (hξ : IsFramedPoints I univ ξ) {i : Fin k} {x₀ : W}
    {c c₁ : ℝ} {G : ℝ × ℝ → E} (hG : IsChartCollar I ξ i x₀ c 1 G)
    (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1)
    (hp : IsRelLinkParam I univ ξ b a) {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t)
    {V : Set W} (hV : IsOpen V) (hVξ : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ V) {η₁ : ℝ}
    (hη₁ : 0 < η₁) :
    ∃ η ε : ℝ, 0 < η ∧ η < η₁ ∧ 0 < ε ∧ ∃ Z Y : Set W, Z ⊆ V ∧ Y ⊆ V ∧
      ∀ {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} {j' : Fin m'}
        {e' : Bool}, IsRelLinkParam I univ ξ b' a' →
        (∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, endGerm (a' j') e' q = endGerm (a j) e q) →
        (bandSet b' ∪ arcSet a') ∩ V ⊆ bandSet b ∪ arcSet a →
        ∃ R : ℝ → ℝ × ℝ → W,
          IsRelFamily I univ ξ (fun _ => b') (fun v => Function.update a' j' (R v)) ∧
          (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, R 0 q = a' j' q) ∧
          (∀ v, ∀ q : ℝ × ℝ, η < q.1 → endGerm (R v) e' q = endGerm (a' j') e' q) ∧
          (∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (R v) e' (0, t) = ξ i t) ∧
          bandSet b' ∪ arcSet (Function.update a' j' (R 1)) =
            ((bandSet b' ∪ arcSet a') \ Z) ∪ Y ∧
          IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a' j' (R 1)) j' e' ∧
          ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' j' q ∉ V → R 1 q = a' j' q := by
  have hgc : ContinuousOn (endGerm (a j) e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (hp.contMDiffOn_endGerm j e).continuousOn
  have hginj := hp.injOn_endGerm j e
  -- a depth to which the end of the rectangle stays in `V`
  obtain ⟨η₂, hη₂, hη₂1, hη₂V⟩ := exists_depth_forall_mem_of_isOpen hgc hV
    fun t ht => (hje t ht).symm ▸ hVξ t ht
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min η₁ η₂ / 2 := ⟨_, rfl⟩
  have hmin : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have hη : 0 < η := by rw [hηdef]; exact half_pos hmin
  have hηη₁ : η < η₁ := by
    rw [hηdef]
    linarith [min_le_left η₁ η₂]
  have hηη₂ : η < η₂ := by
    rw [hηdef]
    linarith [min_le_right η₁ η₂]
  have hη1 : η < 1 := hηη₂.trans_le hη₂1
  have hsub : Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    rect_subset_of_le hη1.le
  -- a neighbourhood of the framed point which meets the link only near the end
  obtain ⟨R₀, hR₀c, hR₀d, -⟩ := hp.exists_isClosed_rest j
  have hfar : IsCompact (endGerm (a j) e '' (Icc (η / 2) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hgc.mono (prod_mono (Icc_subset_Icc_left (half_pos hη).le) Subset.rfl))
  obtain ⟨U, hUdef⟩ : ∃ U : Set W,
      U = V ∩ (R₀ ∪ endGerm (a j) e '' (Icc (η / 2) 1 ×ˢ Icc (-1 : ℝ) 1))ᶜ := ⟨_, rfl⟩
  have hU : IsOpen U := hUdef ▸ hV.inter (hR₀c.union hfar.isClosed).isOpen_compl
  have hUV : U ⊆ V := hUdef ▸ inter_subset_left
  have hUξ : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ U := by
    intro t ht
    have hmem : ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨le_rfl, zero_le_one⟩, ht⟩
    rw [hUdef]
    refine ⟨hVξ t ht, ?_⟩
    rintro (hR | ⟨q, hq, hqe⟩)
    · exact Set.disjoint_left.1 hR₀d ⟨endFlip e (0, t), endFlip_mem hmem,
        (endGerm_apply (a j) e (0, t)).symm.trans (hje t ht)⟩ hR
    · have h1 := hginj ⟨⟨(half_pos hη).le.trans hq.1.1, hq.1.2⟩, hq.2⟩ hmem
        (hqe.trans (hje t ht).symm)
      have h2 : q.1 = 0 := congrArg Prod.fst h1
      linarith [hq.1.1, half_pos hη]
  have hUη : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, endGerm (a j) e q ∈ U → q.1 ≤ η := by
    intro q hq hqU
    by_contra hlt
    rw [hUdef] at hqU
    exact hqU.2 (Or.inr ⟨q, ⟨⟨by linarith, hq.1.2⟩, hq.2⟩, rfl⟩)
  obtain ⟨ε, hε, hεη, X, hX1, hX2, hX3, hX4, hX5, hX6, hX7, hX8, hX9, hX10⟩ :=
    hp.exists_endZone_blend hξ hG hcc hje hU hUξ hη hη1 hUη
  refine ⟨η, ε, hη, hηη₁, hε, endGerm (a j) e '' (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1),
    X 1 '' (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1), ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hη₂V q ⟨⟨hq.1.1, hq.1.2.trans hηη₂.le⟩, hq.2⟩
  · rintro _ ⟨q, hq, rfl⟩
    by_cases hne : X 1 q = endGerm (a j) e q
    · rw [hne]
      exact hη₂V q ⟨⟨hq.1.1, hq.1.2.trans hηη₂.le⟩, hq.2⟩
    · exact hUV (hX7 1 ⟨zero_le_one, le_rfl⟩ q hq hne).1
  · intro n' m' b' a' j' e' hp' hgerm hLV
    have h0η : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1 :=
      fun t ht => ⟨⟨le_rfl, hη.le⟩, ht⟩
    have hfam := hp'.isRelFamily_update_replaceEnd j' e' (half_lt_self hη) hη1
      hX1 (fun v q hq => by
        rw [hX2 v q hq]
        exact (hgerm q ⟨⟨(half_pos hη).le.trans hq.1.1, hq.1.2⟩, hq.2⟩).symm)
      (fun v hv t ht => by rw [hX3 v hv t ht, hgerm _ (h0η t ht), hje t ht])
      hX4 hX5 (fun v hv q hq => ⟨mem_univ _, hX6 v hv q hq⟩)
      (fun v hv q hq hx => by
        by_cases hne : X v q = endGerm (a j) e q
        · exact ⟨q, hq, (hgerm q hq).trans hne.symm⟩
        · obtain ⟨q', hq', hqe⟩ := hX8 v hv q hq
            (hLV ⟨hx, hUV (hX7 v hv q hq hne).1⟩)
          exact ⟨q', hq', (hgerm q' hq').trans hqe⟩)
    have hR1 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (endFlip e' q).1 ≤ η →
        endFlip e' q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1 :=
      fun q hq hle => ⟨⟨(endFlip_mem hq).1.1, hle⟩, (endFlip_mem hq).2⟩
    refine ⟨fun v => replaceEnd (a' j') e' η (X v), hfam, fun q hq => ?_,
      fun v q hq => endGerm_replaceEnd_of_lt _ _ _ hq, fun v hv t ht => ?_, ?_, ⟨fun t ht => ?_,
        fun s hs t ht => ?_⟩, fun q hq hqV => ?_⟩
    · change (if (endFlip e' q).1 ≤ η then X 0 (endFlip e' q) else a' j' q) = a' j' q
      split_ifs with hle
      · rw [hX9 _ (hR1 q hq hle), ← hgerm _ (hR1 q hq hle), endGerm_apply, endFlip_endFlip]
      · rfl
    · rw [endGerm_replaceEnd_of_le _ _ _ (by exact hη.le), hX3 v hv t ht]
    · rw [hp'.bandSet_union_arcSet_update_replaceEnd j' e' hη1.le (X 1)]
      congr 2
      exact image_congr fun q hq => hgerm q hq
    · rw [Function.update_self, endGerm_replaceEnd_of_le _ _ _ (by exact hη.le),
        hX3 1 ⟨zero_le_one, le_rfl⟩ t ht]
    · rw [Function.update_self, endGerm_replaceEnd_of_le _ _ _ (by exact hs.2.trans hεη)]
      exact hX10 s hs t ht
    · change (if (endFlip e' q).1 ≤ η then X 1 (endFlip e' q) else a' j' q) = a' j' q
      split_ifs with hle
      · have hq' : a' j' q = endGerm (a j) e (endFlip e' q) := by
          rw [← hgerm _ (hR1 q hq hle), endGerm_apply, endFlip_endFlip]
        by_contra hne
        rw [hq'] at hne hqV
        exact hqV (hUV (hX7 1 ⟨zero_le_one, le_rfl⟩ _ (hR1 q hq hle) hne).2)
      · rfl

end Skein
