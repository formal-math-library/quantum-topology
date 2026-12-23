/-
Framed links of an open subset which split from the thin bands of a family of bands.
-/
import Canon.Lemmas.Skein.LinkingSign.Class
import Canon.Lemmas.Skein.LinkingSign.Spectator0

/-!
# Framed links which split from thin bands

Let `Q` be a sign of the framed links of a connected manifold `M`, `c` a family of bands of `M`
and `K` a framed link of an open subset `U` of `M`.

* `Skein.SplitsThin Q x c K`: the image of `K` in `M` is null-homologous modulo two, and for
  every small enough width `w` the sign of the union of the image of `K` with the bands of `c`
  made thinner by the factor `w` is the product of the signs of the two.
* `Skein.splitsThin_empty`: the empty link splits from the thin bands of every family, if its
  sign is `1`.
* `Skein.SplitsThin.eq_mul`: for a sign which is invariant under isotopy of links that are
  null-homologous modulo two and a family `c` that is null-homologous modulo two, a link
  which splits from the thin bands of `c` and misses the bands of `c` splits from `c`: the
  sign of the union is the product of the signs.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [ConnectedSpace M] {n : ℕ}

/- As in `Canon.Lemmas.Skein.LinkingSign.Class`: the priority of these instances is lowered so
that `Disjoint (L : Set M) L'` elaborates as in the file of statements. -/
attribute [local instance 10] CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot

/-- The framed link `K` of the open subset `U` of `M` **splits from the thin bands** of the
family `c` of bands of `M`, for the sign `Q` of framed links of `M`: the image of `K` in `M` has
the class `1` modulo two and, for every small enough width `w`, the sign of the framed link
which consists of the image of `K` and the bands of `c` made thinner by the factor `w` is the
product of the sign of the image of `K` and the sign of the thinner bands. -/
def SplitsThin (Q : FramedLink I M → ℤˣ) (x : M) (c : Fin n → ℝ × ℝ → M) {U : Opens M}
    (K : FramedLink I U) : Prop :=
  ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ K₁ K₂ T : FramedLink I M,
    (K₁ : Set M) = Subtype.val '' (K : Set U) → (T : Set M) = bandSet (thinBand w c) →
    (K₂ : Set M) = Subtype.val '' (K : Set U) ∪ bandSet (thinBand w c) →
    K₁.modTwoClass x = 1 ∧ Q K₂ = Q K₁ * Q T

/-- The empty link splits from the thin bands of every family of bands, for a sign which is `1`
on the empty link. -/
theorem splitsThin_empty {Q : FramedLink I M → ℤˣ} (hQ : Q ∅ = 1) (x : M)
    (c : Fin n → ℝ × ℝ → M) (U : Opens M) : SplitsThin Q x c (∅ : FramedLink I U) := by
  refine ⟨1, one_pos, fun w _ _ K₁ K₂ T hK₁ hT hK₂ => ?_⟩
  have h0 : Subtype.val '' ((∅ : FramedLink I U) : Set U) = (∅ : Set M) := by
    rw [show ((∅ : FramedLink I U) : Set U) = ∅ from rfl, image_empty]
  rw [h0] at hK₁ hK₂
  obtain rfl : K₁ = ∅ := FramedLink.ext hK₁
  obtain rfl : K₂ = T := FramedLink.ext (by rw [hK₂, empty_union, hT])
  exact ⟨FramedLink.modTwoClass_empty x, by rw [hQ, one_mul]⟩

/-- **A link which splits from the thin bands of a family and misses its bands splits from the
family.**  Let the sign `Q` be invariant under isotopy of framed links of class `1` modulo two
and let the framed links swept out by the family of bands `c` have the class `1`.  If the framed
link `K` of the open subset `U` splits from the thin bands of `c` and its image `K₁` in `M`
misses the bands of `c`, then the sign of the union of `K₁` with the link `L'` swept out by `c`
is the product of the signs of `K₁` and of `L'`. -/
theorem SplitsThin.eq_mul {Q : FramedLink I M → ℤˣ} {x : M}
    (hQ_iso : ∀ L L' : FramedLink I M, L.IsotopicB L' → L.modTwoClass x = 1 → Q L = Q L')
    {c : Fin n → ℝ × ℝ → M} (hc : IsBandFamily I c)
    (hcnull : ∀ T : FramedLink I M, (T : Set M) = bandSet c → T.modTwoClass x = 1)
    {U : Opens M} {K : FramedLink I U} (h : SplitsThin Q x c K) {K₁ L' L'' : FramedLink I M}
    (hK₁ : (K₁ : Set M) = Subtype.val '' (K : Set U)) (hL' : (L' : Set M) = bandSet c)
    (hd : Disjoint (K₁ : Set M) L') (hL'' : (L'' : Set M) = (K₁ : Set M) ∪ L') :
    Q L'' = Q K₁ * Q L' := by
  obtain ⟨w₀, hw₀, hsplit⟩ := h
  set w : ℝ := min w₀ 1 with hw
  have hw0 : 0 < w := lt_min hw₀ one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  have hd1 : Disjoint (K₁ : Set M) (bandSet (thinBand 1 c)) := by
    rw [thinBand_one, ← hL']
    exact hd
  -- the thinner bands
  let T : FramedLink I M := ⟨bandSet (thinBand w c), n, thinBand w c, hc.thinBand hw0 hw1, rfl⟩
  have hT : (T : Set M) = bandSet (thinBand w c) := rfl
  have hLT : L'.IsotopicB T := (FramedLink.bandIsotopic_thinBand hc hw0 hw1 hL' hT).isotopic
  have hclT : T.modTwoClass x = 1 := by
    rw [← FramedLink.modTwoClass_eq_of_isotopic hLT x]
    exact hcnull L' hL'
  have hsub : bandSet (thinBand w c) ⊆ bandSet c := by
    rintro _ ⟨i, s, t, ht, rfl⟩
    rw [thinBand_apply]
    refine ⟨i, s, w * t, ?_, rfl⟩
    rw [abs_mul, abs_of_pos hw0]
    exact mul_le_one₀ hw1 (abs_nonneg t) ht
  have hdT : Disjoint (K₁ : Set M) (T : Set M) := by
    rw [hT]
    exact (hL' ▸ hd).mono_right hsub
  -- the union with the thinner bands
  obtain ⟨k, b, hb, hKb⟩ := K₁.exists_bands
  have hKb' : (K₁ : Set M) = bandSet b := hKb
  let K₂ : FramedLink I M := ⟨(K₁ : Set M) ∪ bandSet (thinBand w c), k + n,
    Fin.append b (thinBand w c),
    hb.append (hc.thinBand hw0 hw1) (by rw [← hKb', ← hT]; exact hdT),
    by rw [bandSet_append, hKb']⟩
  have hK₂ : (K₂ : Set M) = (K₁ : Set M) ∪ bandSet (thinBand w c) := rfl
  obtain ⟨hcl, hQ⟩ := hsplit w hw0 (min_le_left _ _) K₁ K₂ T hK₁ hT (by rw [hK₂, hK₁])
  have hcl₂ : K₂.modTwoClass x = 1 := by
    rw [FramedLink.modTwoClass_union hdT (by rw [hK₂, hT]) x, hcl, hclT, one_mul]
  have hiso : K₂.IsotopicB L'' :=
    FramedLink.isotopicB_union_thinBand hc hw0 hw1 le_rfl hd1 hK₂
      (by rw [hL'', thinBand_one, hL'])
  rw [← hQ_iso K₂ L'' hiso hcl₂, hQ, hQ_iso L' T hLT (hcnull L' hL')]

end Skein
