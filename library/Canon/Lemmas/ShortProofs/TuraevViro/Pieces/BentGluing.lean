/-
A bent composite of three bordisms is a gluing of the bent middle one and the outer two.
-/
import Canon.Bordism.Bend
import Canon.Bordism.DisjointUnion
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BentDiffeo

/-!
# Bent composites

Let `F` from `b` to `c` be preceded by `R` from `a` to `b` and followed by `L` from `c` to `d`.
The composite, with its incoming end bent, is obtained from the bent `F` by gluing on the disjoint
union of `L` and of `R` read backwards, a bordism from `c ⊔ b̄` to `d ⊔ ā`; the maps of the pieces
are those of the composite.

## Main results

* `isGluing_bendIn_whisker`, `isGluing_bendIn_whisker'`: the statement for gluings, in the two
  bracketings.
* `isGluing_bendIn_glue`, `isGluing_bendIn_glue'`: the statement for the chosen gluings.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open BordismB

variable {m : ℕ} {a b c d : ClosedOrientedManifold m}
  {R : BordismB a b} {F : BordismB b c} {L : BordismB c d}

/-- The reflection of the line, times a manifold, is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_negFst (N : ClosedOrientedManifold m) (p : ℝ × N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map Neg.neg id) p :=
  ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.prodCongr
    (Diffeomorph.refl (𝓡 m) N.carrier ∞)).isLocalDiffeomorph p

/-- The bicollar of a seam, in the opposite direction. -/
theorem bicollar_flip {Y : Type*} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {j₁ : W₁.carrier → Y} {j₂ : W₂.carrier → Y}
    (hseam : ∀ y : N.carrier, j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      j₂ (W₂.inCollar (Manifold.halfLineMk 0, y))) (s : ℝ) (y : N.carrier) :
    bicollar W₁ W₂ j₁ j₂ (-s, y) =
      if s ≤ 0 then j₂ (W₂.inCollar (Manifold.halfLineMk (-s), y))
      else j₁ (W₁.outCollar (Manifold.halfLineMk s, y)) := by
  unfold bicollar
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [if_neg (by simpa using hs), if_pos hs.le]
  · simpa using hseam y
  · rw [if_pos (by simpa using hs.le), if_neg (not_le.2 hs), neg_neg]

/-- **A bent composite as a gluing.**  If `A` is a gluing of `R` and `F` and `X` one of `A` and
`L`, then `X` bent is a gluing of `F` bent and the disjoint union of `L` and `R` read
backwards. -/
theorem isGluing_bendIn_whisker {A : BordismB a c} {X : BordismB a d} {r : R.carrier → A.carrier}
    {f : F.carrier → A.carrier} {j : A.carrier → X.carrier} {l : L.carrier → X.carrier}
    (hA : IsGluing R F A r f) (hX : IsGluing A L X j l) :
    IsGluing F.bendIn (L.sum R.mate) X.bendIn (j ∘ f) (Sum.elim l (j ∘ r)) := by
  have hF : ∀ w, w ∉ F.bendIn.outCollar '' {p | p.1.1 0 = 0} →
      w ∉ F.inCollar '' {p | p.1.1 0 = 0} ∧ w ∉ F.outCollar '' {p | p.1.1 0 = 0} := by
    refine fun w hw => ⟨?_, ?_⟩ <;> rintro ⟨⟨t, y⟩, ht, rfl⟩
    exacts [hw ⟨(t, Sum.inr y), ht, rfl⟩, hw ⟨(t, Sum.inl y), ht, rfl⟩]
  have hL : ∀ v, (Sum.inl v : L.carrier ⊕ R.carrier) ∉
      (L.sum R.mate).inCollar '' {p | p.1.1 0 = 0} → v ∉ L.inCollar '' {p | p.1.1 0 = 0} := by
    rintro v hv ⟨⟨t, y⟩, ht, rfl⟩
    exact hv ⟨(t, Sum.inl y), ht, rfl⟩
  have hR : ∀ v, (Sum.inr v : L.carrier ⊕ R.carrier) ∉
      (L.sum R.mate).inCollar '' {p | p.1.1 0 = 0} → v ∉ R.outCollar '' {p | p.1.1 0 = 0} := by
    rintro v hv ⟨⟨t, y⟩, ht, rfl⟩
    exact hv ⟨(t, Sum.inr y), ht, rfl⟩
  have hf : ∀ w, w ∉ F.outCollar '' {p | p.1.1 0 = 0} → f w ∉ A.outCollar '' {p | p.1.1 0 = 0} :=
    fun w hw h => hw ((hA.right_mem_outSeam_iff w).1 h)
  have hne : ∀ v w, l v ≠ j (r w) := fun v w h => by
    obtain ⟨y, hy, -⟩ := (hX.eq_iff _ _).1 h.symm
    exact hA.left_not_mem_outSeam w ((mem_image_collar_zero_iff _ _).2 ⟨y, hy⟩)
  refine IsGluing.mk (hX.continuous_left.comp hA.continuous_right)
    (hX.continuous_right.sumElim (hX.continuous_left.comp hA.continuous_left))
    (hX.injective_left.comp hA.injective_right)
    (hX.injective_right.sumElim (hX.injective_left.comp hA.injective_left) hne)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ?_
  · refine eq_univ_of_forall fun x => ?_
    rcases (hX.range_union.symm ▸ mem_univ x : x ∈ range j ∪ range l) with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · rcases (hA.range_union.symm ▸ mem_univ u : u ∈ range r ∪ range f) with ⟨v, rfl⟩ | ⟨w, rfl⟩
      exacts [Or.inr ⟨Sum.inr v, rfl⟩, Or.inl ⟨w, rfl⟩]
    · exact Or.inr ⟨Sum.inl v, rfl⟩
  · rintro w (v | v)
    · refine (hX.eq_iff (f w) v).trans ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Sum.inl y, hA.injective_right (hy.trans (hA.outCollar_zero y).symm), rfl⟩
      · rintro ⟨y | y, rfl, h⟩
        · exact ⟨y, hA.outCollar_zero y, Sum.inl_injective h⟩
        · exact absurd h Sum.inl_ne_inr
    · constructor
      · intro h
        obtain ⟨y, rfl, rfl⟩ := (hA.eq_iff v w).1 (hX.injective_left h).symm
        exact ⟨Sum.inr y, rfl, rfl⟩
      · rintro ⟨y | y, rfl, h⟩
        · exact absurd h Sum.inr_ne_inl
        · obtain rfl := Sum.inr_injective h
          exact (congrArg j (hA.seam y)).symm
  · intro w hw
    exact (hA.isLocalDiffeomorphAt_right w (hF w hw).1).comp _ _
      (hX.isLocalDiffeomorphAt_left _ (hf w (hF w hw).2))
  · intro w hw
    exact (hX.preservesAt_left _ (hf w (hF w hw).2)).comp (hA.preservesAt_right w (hF w hw).1)
      ((hX.isLocalDiffeomorphAt_left _ (hf w (hF w hw).2)).mdifferentiableAt (by simp))
      ((hA.isLocalDiffeomorphAt_right w (hF w hw).1).mdifferentiableAt (by simp))
  · rintro (v | v) hv
    · exact isLocalDiffeomorphAt_comp_inl_iff.1 (hX.isLocalDiffeomorphAt_right v (hL v hv))
    · exact isLocalDiffeomorphAt_comp_inr_iff.1 ((hA.isLocalDiffeomorphAt_left v (hR v hv)).comp
        _ _ (hX.isLocalDiffeomorphAt_left _ (hA.left_not_mem_outSeam v)))
  · rintro (v | v) hv
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
        (hX.preservesAt_right v (hL v hv))
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
        ((hX.preservesAt_left _ (hA.left_not_mem_outSeam v)).comp
          (hA.preservesAt_left v (hR v hv))
          ((hX.isLocalDiffeomorphAt_left _ (hA.left_not_mem_outSeam v)).mdifferentiableAt (by simp))
          ((hA.isLocalDiffeomorphAt_left v (hR v hv)).mdifferentiableAt (by simp)))
  · have e : bicollar F.bendIn (L.sum R.mate) (j ∘ f) (Sum.elim l (j ∘ r)) =
        Manifold.elimCollar (bicollar F L (j ∘ f) l)
          ((j ∘ bicollar R F r f) ∘ Prod.map Neg.neg id) := by
      funext p
      obtain ⟨s, y | y⟩ := p
      · change _ = bicollar F L (j ∘ f) l (s, y)
        unfold bicollar
        split_ifs <;> rfl
      · change _ = j (bicollar R F r f (-s, y))
        refine Eq.trans ?_ (congrArg j (bicollar_flip hA.seam s y)).symm
        unfold bicollar
        split_ifs <;> rfl
    suffices key : ∀ y : c.carrier ⊕ b.carrier,
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
          (Manifold.elimCollar (bicollar F L (j ∘ f) l)
            ((j ∘ bicollar R F r f) ∘ Prod.map Neg.neg id)) (0, y) from fun y =>
      (congrArg (fun g => IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ g (0, y))
        e).mpr (key y)
    rintro (y | y)
    · refine Manifold.isLocalDiffeomorphAt_elimCollar_inl
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (hX.isLocalDiffeomorphAt_bicollar y) ?_)
      obtain ⟨ε, hε, h⟩ := hA.exists_outCollar
      have hev : ∀ᶠ p : ℝ × c.carrier in 𝓝 ((0 : ℝ), y), -ε < p.1 :=
        continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith))
      filter_upwards [hev] with p hp
      unfold bicollar
      split_ifs with hle
      · exact congrArg j (h (Manifold.halfLineMk (-p.1), p.2)
          (by rw [Manifold.halfLineMk_val_zero]; exact max_lt (by linarith) hε)).symm
      · rfl
    · have hp : Prod.map Neg.neg id ((0 : ℝ), y) = ((0 : ℝ), y) := by simp
      have hbi := hA.isLocalDiffeomorphAt_bicollar y
      have hj : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j
          (bicollar R F r f ((0 : ℝ), y)) :=
        (hA.bicollar_zero y).symm ▸ hX.isLocalDiffeomorphAt_left _ (hA.left_not_mem_outSeam _)
      exact Manifold.isLocalDiffeomorphAt_elimCollar_inr
        (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier (isLocalDiffeomorphAt_negFst b (0, y))
          (hp.symm ▸ IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier hbi hj))
  · obtain ⟨ε, hε, h⟩ := hX.exists_outCollar
    obtain ⟨δ, hδ, h'⟩ := hX.exists_inCollar
    obtain ⟨δ', hδ', h''⟩ := hA.exists_inCollar
    refine ⟨min ε (min δ δ'), lt_min hε (lt_min hδ hδ'), ?_⟩
    rintro ⟨t, y | y⟩ ht
    · exact h (t, y) (lt_of_lt_of_le ht (min_le_left _ _))
    · exact (congrArg j (h'' (t, y) (lt_of_lt_of_le ht
        (le_trans (min_le_right _ _) (min_le_right _ _))))).trans
        (h' (t, y) (lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))))

/-- The bent composite of `R`, `F` and `L`, for the chosen gluings. -/
theorem isGluing_bendIn_glue (R : BordismB a b) (F : BordismB b c) (L : BordismB c d) :
    IsGluing F.bendIn (L.sum R.mate) (glue (glue R F) L).bendIn
      (glueL (glue R F) L ∘ glueR R F)
      (Sum.elim (glueR (glue R F) L) (glueL (glue R F) L ∘ glueL R F)) :=
  isGluing_bendIn_whisker (isGluing_glueL_glueR R F) (isGluing_glueL_glueR _ L)

/-- **A bent composite as a gluing, the other bracketing.**  If `B` is a gluing of `F` and `L` and
`X` one of `R` and `B`, then `X` bent is a gluing of `F` bent and the disjoint union of `L` and `R`
read backwards. -/
theorem isGluing_bendIn_whisker' {B : BordismB b d} {X : BordismB a d} {f : F.carrier → B.carrier}
    {l : L.carrier → B.carrier} {r : R.carrier → X.carrier} {j : B.carrier → X.carrier}
    (hB : IsGluing F L B f l) (hX : IsGluing R B X r j) :
    IsGluing F.bendIn (L.sum R.mate) X.bendIn (j ∘ f) (Sum.elim (j ∘ l) r) := by
  have hA := isGluing_glueL_glueR R F
  have hZ := isGluing_glueL_glueR (glue R F) L
  obtain ⟨ψ, hψ, hψ'⟩ := (hA.assoc hB hZ).exists_collarDiffeo hX (CollarDiffeo.refl R)
    (CollarDiffeo.refl B)
  have h := (isGluing_bendIn_whisker hA hZ).of_equiv_target (bendInDiffeo ψ).toDiffeomorph
    (bendInDiffeo ψ).preserves (bendInDiffeo ψ).inCollar (bendInDiffeo ψ).outCollar
  have hd := IsGluing.assoc_compat hA hZ
  have e₁ : (bendInDiffeo ψ).toDiffeomorph ∘ glueL (glue R F) L ∘ glueR R F = j ∘ f :=
    funext fun w => (congrArg ψ (hB.desc_left _ _ w).symm).trans (hψ' (f w))
  have e₂ : (bendInDiffeo ψ).toDiffeomorph ∘
      Sum.elim (glueR (glue R F) L) (glueL (glue R F) L ∘ glueL R F) = Sum.elim (j ∘ l) r := by
    funext w
    rcases w with v | v
    · exact (congrArg ψ (hB.desc_right hd v).symm).trans (hψ' (l v))
    · exact hψ v
  exact (congrArg₂ (IsGluing F.bendIn (L.sum R.mate) X.bendIn) e₁ e₂).mp h

/-- The bent composite of `R`, `F` and `L`, bracketed to the right, for the chosen gluings. -/
theorem isGluing_bendIn_glue' (R : BordismB a b) (F : BordismB b c) (L : BordismB c d) :
    IsGluing F.bendIn (L.sum R.mate) (glue R (glue F L)).bendIn
      (glueR R (glue F L) ∘ glueL F L)
      (Sum.elim (glueR R (glue F L) ∘ glueR F L) (glueL R (glue F L))) :=
  isGluing_bendIn_whisker' (isGluing_glueL_glueR F L) (isGluing_glueL_glueR R _)

end ShortProofs.TuraevViroExtended.Pieces
