/-
The walk of the cocore of the dent past a relative framed link: general position.
-/
import Canon.Lemmas.Skein.Relative.CocoreSlide.Defs
import Canon.Lemmas.Skein.Relative.CocorePush.Equiv
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Canon.Lemmas.Skein.Relative.RayTransverse

/-!
# General position of a link between two cocores

Let `D` be a smooth embedding of the plane in a surface `F`.  A relative framed link of the
dented thickened surface which misses the cocores over two points `w₁`, `w₂` of the open unit
disc is isotopic, in the complement of these two cocores, to a link past which the cocore walks
from `w₁` to `w₂` in finitely many steps (`Skein.Dent.IsCocoreStep`).

The link is first seen from a point `w''` near `w₂` from which the segment to `w₁` meets the
shadows of its centre lines finitely often and across (`exists_transverse_segment_of_disjoint`),
while the cocores over the segment from `w''` to `w₂` miss the link.  It is then put in general
position over the segment from `w₁` to `w''` and narrowed, by isotopies that avoid the cocore
over `w₁` and the cocores over the segment from `w''` to `w₂`; the last step of the walk is
this free segment.

## Main results

* `Skein.Dent.exists_reflTransGen_isCocoreStep_of`: the statement above, from the general
  position of a parametrised link over a segment and the walk past a link in general position.
-/

open Set Function Skein.KRel
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace Dent

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {D : EuclideanSpace ℝ (Fin 2) → F}

omit [ChartedSpace H' F] in
/-- The cocores over the points of a segment of the plane form a closed set. -/
theorem isClosed_image_segment_prod [T2Space F] (hD : Continuous D)
    (w w' : EuclideanSpace ℝ (Fin 2)) :
    IsClosed ((D '' segment ℝ w w') ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}) := by
  have hseg : IsCompact (segment ℝ w w') := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  exact ((hseg.image hD).isClosed).prod (isClosed_le continuous_const continuous_subtype_val)

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- A subset of the dented thickened surface which misses the cocore over a point of the open
unit disc has no point over this point of the disc. -/
theorem fst_ne_of_disjoint_cocore {L : Set (F × unitInterval)} (hL : L ⊆ dented D)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hd : Disjoint L (cocore D q)) {x : F × unitInterval} (hx : x ∈ L) : x.1 ≠ D q := by
  intro heq
  refine disjoint_left.1 hd hx ⟨heq, (mem_dent_iff.1 (hL hx)).resolve_left (not_not.2 ?_)⟩
  rw [heq]
  exact mem_image_of_mem D hq

/-- **General position, from its two halves.**  Suppose that every parametrised relative framed
link of the dented thickened surface whose centre lines pass over a segment finitely often and
across can be put in general position over the segment by an isotopy in the complement of any
closed set which it misses, and that the cocore walks in finitely many steps past a narrowing of
every parametrised link in general position over a segment.  Then a relative framed link which
misses the cocores over `D w₁` and `D w₂` is isotopic, in the complement of these two cocores,
to a link past which, with the centre lines of some parametrisation, the cocore walks from `w₁`
to `w₂` in finitely many steps. -/
theorem exists_reflTransGen_isCocoreStep_of [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (hw₁ : w₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw₂ : w₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {k : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {K : Set (F × unitInterval)}
    (hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D \ (cocore D w₁ ∪ cocore D w₂)) ξ K)
    (hgeneric : ∀ C₀ : Set (F × unitInterval), IsClosed C₀ → ∀ (n m : ℕ)
      (b : Fin n → ℝ × ℝ → F × unitInterval) (a : Fin m → ℝ × ℝ → F × unitInterval),
      IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D \ C₀) ξ b a →
      ∀ w w' : EuclideanSpace ℝ (Fin 2), w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → w ≠ w' →
      (∀ i s, (b i (s, 0)).1 ≠ D w ∧ (b i (s, 0)).1 ≠ D w') →
      (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ≠ D w ∧ (a j (s, 0)).1 ≠ D w') →
      (∀ i, {s | s ∈ Icc (0 : ℝ) 1 ∧ (b i (s, 0)).1 ∈ D '' segment ℝ w w'}.Finite) →
      (∀ j, {s | s ∈ Icc (0 : ℝ) 1 ∧ (a j (s, 0)).1 ∈ D '' segment ℝ w w'}.Finite) →
      (∀ i s, (b i (s, 0)).1 ∈ D '' segment ℝ w w' → ∀ x : ℝ,
        deriv (fun s => invFun D (b i (s, 0)).1) s ≠ x • (w' - w)) →
      (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ∈ D '' segment ℝ w w' →
        s ∈ Ioo (0 : ℝ) 1 ∧
          ∀ x : ℝ, deriv (fun s => invFun D (a j (s, 0)).1) s ≠ x • (w' - w)) →
      ∃ (b₁ : Fin n → ℝ × ℝ → F × unitInterval) (a₁ : Fin m → ℝ × ℝ → F × unitInterval),
        IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D \ C₀) ξ b₁ a₁ ∧
        Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ C₀) ξ (bandSet b ∪ arcSet a)
          (bandSet b₁ ∪ arcSet a₁) ∧
        (∀ i s, (b₁ i (s, 0)).1 ≠ D w ∧ (b₁ i (s, 0)).1 ≠ D w') ∧
        (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a₁ j (s, 0)).1 ≠ D w ∧ (a₁ j (s, 0)).1 ≠ D w') ∧
        IsWallGeneric D b₁ a₁ w w')
    (hwalk : ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → F × unitInterval)
      (a : Fin m → ℝ × ℝ → F × unitInterval),
      IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a →
      ∀ w w' : EuclideanSpace ℝ (Fin 2), w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      (∀ i s, (b i (s, 0)).1 ≠ D w ∧ (b i (s, 0)).1 ≠ D w') →
      (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ≠ D w ∧ (a j (s, 0)).1 ≠ D w') →
      IsWallGeneric D b a w w' →
      ∃ (c₁ : ℝ) (v₁ : ℝ → ℝ), IsTaper c₁ v₁ ∧
        Relation.ReflTransGen (IsCocoreStep D (narrowSet c₁ v₁ b a) (relCoreSet b a)) w w') :
    ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → F × unitInterval)
      (a : Fin m → ℝ × ℝ → F × unitInterval),
      IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a ∧
      Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1))
        (dented D \ (cocore D w₁ ∪ cocore D w₂)) ξ) K (bandSet b ∪ arcSet a) ∧
      Relation.ReflTransGen (IsCocoreStep D (bandSet b ∪ arcSet a) (relCoreSet b a)) w₁ w₂ := by
  by_cases hne : w₁ = w₂
  · subst hne
    obtain ⟨n, m, b, a, hp, rfl⟩ := hK
    exact ⟨n, m, b, a, ((isRelLinkParam_diff_iff ((CocorePush.isClosed_cocore D w₁).union
      (CocorePush.isClosed_cocore D w₁))).1 hp).1, Relation.EqvGen.refl _,
      Relation.ReflTransGen.refl⟩
  have hDc : Continuous D := hD.contMDiff.continuous
  have hcl : IsClosed (cocore D w₁ ∪ cocore D w₂) :=
    (CocorePush.isClosed_cocore D w₁).union (CocorePush.isClosed_cocore D w₂)
  obtain ⟨n, m, b, a, hp, rfl⟩ := hK
  obtain ⟨hpd, hdis⟩ := (isRelLinkParam_diff_iff hcl).1 hp
  have hdw₁ : Disjoint (bandSet b ∪ arcSet a) (cocore D w₁) :=
    hdis.mono_right subset_union_left
  have hdw₂ : Disjoint (bandSet b ∪ arcSet a) (cocore D w₂) :=
    hdis.mono_right subset_union_right
  -- a point `w''` near `w₂` from which the link is seen finitely often and across
  obtain ⟨w'', hw'', hne'', hfree, hfb, hfa, htb, hta⟩ :=
    exists_transverse_segment_of_disjoint hJ hD (N := dented D) subset_rfl
      (fun i t ht => by linarith [(hc i t ht).2]) hpd hw₁ hw₂ hne hdw₁ hdw₂
  -- the closed set which the isotopies avoid
  set C₀ : Set (F × unitInterval) :=
    cocore D w₁ ∪ (D '' segment ℝ w'' w₂) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)} with hC₀def
  have hC₀ : IsClosed C₀ :=
    (CocorePush.isClosed_cocore D w₁).union (isClosed_image_segment_prod hDc w'' w₂)
  have hsegC : ∀ q ∈ segment ℝ w'' w₂, cocore D q ⊆ C₀ := fun q hq x hx =>
    Or.inr ⟨⟨q, hq, hx.1.symm⟩, hx.2⟩
  have hsubC : cocore D w₁ ∪ cocore D w₂ ⊆ C₀ :=
    union_subset subset_union_left (hsegC w₂ (right_mem_segment ℝ w'' w₂))
  have hdC₀ : Disjoint (bandSet b ∪ arcSet a) C₀ := by
    rw [disjoint_union_right]
    refine ⟨hdw₁, disjoint_left.2 fun x hx hxC => ?_⟩
    obtain ⟨⟨q, hq, hqx⟩, ht⟩ := hxC
    exact disjoint_left.1 (hfree q hq) hx ⟨hqx.symm, ht⟩
  have hp₀ : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D \ C₀) ξ b a :=
    (isRelLinkParam_diff_iff hC₀).2 ⟨hpd, hdC₀⟩
  -- the shadows of the centre lines avoid `D w₁` and `D w''`
  have hdw'' : Disjoint (bandSet b ∪ arcSet a) (cocore D w'') :=
    hfree w'' (left_mem_segment ℝ w'' w₂)
  have hbw : ∀ i s, (b i (s, 0)).1 ≠ D w₁ ∧ (b i (s, 0)).1 ≠ D w'' := fun i s =>
    have hx : b i (s, 0) ∈ bandSet b ∪ arcSet a := Or.inl ⟨i, s, 0, by simp, rfl⟩
    ⟨fst_ne_of_disjoint_cocore hpd.subset hw₁ hdw₁ hx,
      fst_ne_of_disjoint_cocore hpd.subset hw'' hdw'' hx⟩
  have haw : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ≠ D w₁ ∧ (a j (s, 0)).1 ≠ D w'' :=
    fun j s hs =>
      have hx : a j (s, 0) ∈ bandSet b ∪ arcSet a :=
        Or.inr ⟨j, s, 0, hs.1, hs.2, by simp, rfl⟩
      ⟨fst_ne_of_disjoint_cocore hpd.subset hw₁ hdw₁ hx,
        fst_ne_of_disjoint_cocore hpd.subset hw'' hdw'' hx⟩
  -- general position over the segment from `w₁` to `w''`
  obtain ⟨b₁, a₁, hp₁, hiso₁, hbw₁, haw₁, hgen⟩ :=
    hgeneric C₀ hC₀ n m b a hp₀ w₁ w'' hw₁ hw'' (Ne.symm hne'') hbw haw hfb hfa htb hta
  obtain ⟨hp₁d, hd₁⟩ := (isRelLinkParam_diff_iff hC₀).1 hp₁
  -- the walk past a narrowing
  obtain ⟨c₁, v₁, htaper, hsteps⟩ := hwalk n m b₁ a₁ hp₁d w₁ w'' hw₁ hw'' hbw₁ haw₁ hgen
  have hdn : Disjoint (narrowSet c₁ v₁ b₁ a₁) C₀ := hd₁.mono_left (narrowSet_subset htaper)
  have hnar : Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ C₀) ξ (bandSet b₁ ∪ arcSet a₁)
      (narrowSet c₁ v₁ b₁ a₁) := by
    have h1 := hp₁d.relBandIsotopic_narrowSet isTaper_one htaper hC₀
      (by rw [narrowSet_one]; exact hd₁) hdn
    rwa [narrowSet_one] at h1
  refine ⟨n, m, thinBand c₁ b₁, narrowArc (fun _ => v₁) a₁, hp₁d.narrow_of_isTaper htaper,
    ?_, ?_⟩
  · exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (hiso₁.diff_mono hC₀ hcl hsubC))
      (Relation.EqvGen.rel _ _ (hnar.diff_mono hC₀ hcl hsubC))
  · -- the last step: the free segment from `w''` to `w₂`
    rw [relCoreSet_narrow]
    exact hsteps.tail ⟨hw'', hw₂, Or.inl ⟨segment ℝ w'' w₂,
      (convex_segment w'' w₂).isPreconnected, left_mem_segment ℝ w'' w₂,
      right_mem_segment ℝ w'' w₂, (convex_ball 0 1).segment_subset hw'' hw₂,
      fun q hq => hdn.mono_right (hsegC q hq)⟩⟩

end Dent

end Skein
