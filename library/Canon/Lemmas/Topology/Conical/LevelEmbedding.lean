/-
Isotopies of the parts of a collared singular manifold over isotopic sets of levels.
-/
import Canon.Lemmas.Topology.Conical.Conjugation
import Canon.Lemmas.Topology.Conical.LevelIsotopy

/-!
# Parts over isotopic sets of levels

Let `U ⊆ U'` be an isotopy equivalence of disc-like open subsets of `[-1, 1]` and `f` the level
function of a collar of `Y`.  An embedding with image `f ⁻¹' U` that factors through one with image
`f ⁻¹' U'` does so by an embedding with an inverse up to isotopy.

## Main results

* `Topology.IsLevelCylinder.continuousOn_levelMove`: the move along levels is continuous.
* `Topology.IsLevelCylinder.exists_isotopyInverse`: the inverse up to isotopy.
-/

open Set Filter FactorizationHomology
open scoped Topology

noncomputable section

namespace Topology

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- Families of changes of levels pull back along smooth maps of the parameters. -/
theorem IsLevelMap.pullback {L : E × ℝ → ℝ} {D : Set (E × ℝ)} (hL : IsLevelMap L D) {A : E' → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    IsLevelMap (fun z => L (A z.1, z.2)) ((fun z => (A z.1, z.2)) ⁻¹' D) where
  isOpen := hL.isOpen.preimage ((hA.continuous.comp continuous_fst).prodMk continuous_snd)
  contDiffOn := hL.contDiffOn.comp ((hA.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hz => hz
  mem_Ioo _ hz hI := hL.mem_Ioo _ hz hI
  fixed z hz hI := (((hA.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
    (x := z)).eventually (hL.fixed _ hz hI)

namespace IsLevelCylinder

variable {X Y W W' : ConicallySmoothStratifiedSpace} {φ : ℝ × X.carrier → Y.carrier}
  {f : Y.carrier → ℝ} {ψ : ℝ ≃o Ioo (-1 : ℝ) 1} (hφ : IsLevelCylinder φ f ψ)

include hφ

/-- The move along levels is continuous where it is defined. -/
theorem continuousOn_levelMove {L : E × ℝ → ℝ} {D : Set (E × ℝ)} (hL : IsLevelMap L D) :
    ContinuousOn (levelMove φ f ψ L) {z | (z.1, f z.2) ∈ D} := by
  rintro ⟨e, y⟩ hz
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hy : f y ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨⟨t, x⟩, rfl⟩ := hφ.range_eq.symm.subset hy
    refine ((IsOpenEmbedding.id.prodMap hφ.cylinder.1).continuousAt_iff
      (x := (e, (t, x)))).1 ?_
    have heq : (levelMove φ f ψ L ∘ Prod.map id φ) =
        fun a : E × ℝ × X.carrier => φ (levelInv ψ (L (a.1, ψ a.2.1)), a.2.2) :=
      funext fun a => hφ.levelMove_apply L a.1 a.2.1 a.2.2
    rw [heq]
    have hm : (e, (ψ t : ℝ)) ∈ D := hφ.level t x ▸ hz
    have h₀ : ContinuousAt (fun a : E × ℝ × X.carrier => (a.1, (ψ a.2.1 : ℝ))) (e, t, x) :=
      (continuous_fst.prodMk (hφ.contDiff.continuous.comp continuous_snd.fst)).continuousAt
    have h₁ : ContinuousAt (fun a : E × ℝ × X.carrier => L (a.1, ψ a.2.1)) (e, t, x) :=
      ContinuousAt.comp (g := L) (hL.contDiffOn.continuousOn.continuousAt
        (hL.isOpen.mem_nhds hm)) h₀
    have h₂ : ContinuousAt (fun a : E × ℝ × X.carrier => levelInv ψ (L (a.1, ψ a.2.1))) (e, t, x) :=
      ContinuousAt.comp (g := levelInv ψ) (hφ.contDiffOn_levelInv.continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds (hL.mem_Ioo _ hm (ψ t).2))) h₁
    exact hφ.cylinder.1.continuous.continuousAt.comp (h₂.prodMk continuous_snd.snd.continuousAt)
  · refine continuousAt_snd.congr ?_
    have h : ∀ᶠ w in 𝓝 (e, y), L (w.1, f w.2) = f w.2 :=
      ((continuous_fst.prodMk (hφ.continuous.comp continuous_snd)).continuousAt
        (x := (e, y))).eventually (hL.fixed _ hz hy)
    filter_upwards [h] with w hw
    by_cases hw' : f w.2 ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨⟨t, x⟩, hx⟩ := hφ.range_eq.symm.subset hw'
      obtain ⟨a, b⟩ := w
      subst hx
      rw [hφ.levelMove_apply, ← hφ.level t x, hw, hφ.level, levelInv_apply]
    · exact (hφ.levelMove_of_notMem L w.1 hw').symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A change of levels that fixes the level of a point fixes the point. -/
theorem levelMove_eq_self (L : E × ℝ → ℝ) (e : E) {y : Y.carrier} (h : L (e, f y) = f y) :
    levelMove φ f ψ L (e, y) = y := by
  by_cases hy : f y ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨⟨t, x⟩, rfl⟩ := hφ.range_eq.symm.subset hy
    rw [hφ.level] at h
    rw [hφ.levelMove_apply, h, levelInv_apply]
  · exact hφ.levelMove_of_notMem L e hy

/-- An embedding onto the part over `U` that factors through one onto the part over `U'`, for an
isotopy equivalence `U ⊆ U'`, does so by an embedding with an inverse up to isotopy. -/
theorem exists_isotopyInverse (hf : ∀ y, f y ∈ Icc (-1 : ℝ) 1) {U U' : Set ℝ}
    (hU : IntervalOp.IsIsotopyEquivalence (Icc (-1 : ℝ) 1) U U') {j : W.carrier → Y.carrier}
    {j' : W'.carrier → Y.carrier} {g : W.carrier → W'.carrier}
    (hj : IsOpenEmbeddingFamily (Fin 0 → ℝ) fun z : (Fin 0 → ℝ) × W.carrier => j z.2)
    (hj' : IsOpenEmbeddingFamily (Fin 0 → ℝ) fun z : (Fin 0 → ℝ) × W'.carrier => j' z.2)
    (hcomm : ∀ x, j' (g x) = j x) (hr : range j = f ⁻¹' U) (hr' : range j' = f ⁻¹' U') :
    ∃ (k : W'.carrier → W.carrier) (H : (Fin 1 → ℝ) × W.carrier → W.carrier)
      (H' : (Fin 1 → ℝ) × W'.carrier → W'.carrier),
      IsOpenEmbeddingFamily (Fin 0 → ℝ) (fun z : (Fin 0 → ℝ) × W'.carrier => k z.2) ∧
        IsOpenEmbeddingFamily (Fin 1 → ℝ) H ∧ IsOpenEmbeddingFamily (Fin 1 → ℝ) H' ∧
        (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = k (g x)) ∧
        (∀ x, H' (0, x) = x) ∧ ∀ x, H' (1, x) = g (k x) := by
  obtain ⟨O, L, L', D', hO, hOU, hL, hL', hi, hi', hUU, hone, hzero⟩ := exists_levelIsotopy hU
  have hmem : ∀ {s : ℝ}, s ∈ U' → s ∈ O := fun hs => (hOU.symm.subset hs).1
  have hmem' : ∀ {y}, f y ∈ O → f y ∈ U' := fun {y} hy => hOU.subset ⟨hy, hf y⟩
  -- the family of moves that a smooth family of times gives, between parts with the given images
  have move : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) A →
      ∀ {V V' : ConicallySmoothStratifiedSpace} (i : V.carrier → Y.carrier)
        (i' : V'.carrier → Y.carrier) (T T' : Set ℝ),
        IsOpenEmbeddingFamily E (fun z : E × V.carrier => i z.2) →
        IsOpenEmbeddingFamily E (fun z : E × V'.carrier => i' z.2) →
        range i = f ⁻¹' T → range i' = f ⁻¹' T' → T ⊆ U' → (∀ e, ∀ s ∈ T, L (A e, s) ∈ T') →
        ∃ F, IsOpenEmbeddingFamily E F ∧
          ∀ z, i' (F z) = levelMove φ f ψ L (A z.1, i z.2) := by
    intro E _ _ A hA V V' i i' T T' hi₁ hi₂ hT hT' hTU hLT
    have hT₁ : ∀ x, f (i x) ∈ T := fun x => hT.subset (mem_range_self x)
    have hlevel : ∀ (e : E) x, f (levelMove φ f ψ (fun w => L (A w.1, w.2)) (e, i x)) =
        L (A e, f (i x)) := fun e x =>
      hφ.level_levelMove (hL.pullback hA) e (hmem (hTU (hT₁ x)))
    obtain ⟨F, hF, hFeq⟩ := hi₁.exists_conj hi₂
      (S := {z | (z.1, f z.2) ∈ (fun w : E × ℝ => (A w.1, w.2)) ⁻¹' {z | z.2 ∈ O}})
      (D := {z | (z.1, f z.2) ∈ (fun w : E × ℝ => (A w.1, w.2)) ⁻¹' D'})
      (F := levelMove φ f ψ fun w => L (A w.1, w.2))
      (G := levelMove φ f ψ fun w => L' (A w.1, w.2))
      ((hL'.pullback hA).isOpen.preimage
        (continuous_fst.prodMk (hφ.continuous.comp continuous_snd)))
      (hφ.isConicallySmoothFamilyOn_levelMove (hL.pullback hA))
      (hφ.continuousOn_levelMove (hL.pullback hA))
      (hφ.isConicallySmoothFamilyOn_levelMove (hL'.pullback hA))
      (hφ.continuousOn_levelMove (hL'.pullback hA))
      (fun z => hmem (hTU (hT₁ z.2)))
      (fun z => by
        simp only [mem_ofPred_eq, mem_preimage, hlevel]
        exact (hi _ _ (hTU (hT₁ z.2))).2.1)
      (fun z => by
        obtain ⟨x, hx⟩ := hT'.symm.subset
          (show levelMove φ f ψ (fun w => L (A w.1, w.2)) (z.1, i z.2) ∈ f ⁻¹' T' by
            rw [mem_preimage, hlevel]
            exact hLT _ _ (hT₁ z.2))
        exact ⟨(z.1, x), Prod.ext rfl hx⟩)
      (fun z => hφ.levelMove_levelMove (hL.pullback hA) _ (hmem (hTU (hT₁ z.2)))
        (hi _ _ (hTU (hT₁ z.2))).2.2)
      (fun w hw _ => hφ.levelMove_levelMove (hL'.pullback hA) _ hw (hi' _ _ hw (hf _)).2)
      (fun w _ => hφ.strat_levelMove _ w)
    refine ⟨F, hF, fun z => (hFeq z).trans ?_⟩
    rfl
  obtain ⟨k, hk, hkeq⟩ := move (E := Fin 0 → ℝ) (fun _ => 1) contDiff_const j' j U' U hj' hj hr'
    hr subset_rfl fun _ s hs => hone s hs
  obtain ⟨H, hH, hHeq⟩ := move (E := Fin 1 → ℝ) (fun e => e 0) (contDiff_apply ℝ ℝ 0) j j U U
    (hj.pullback (contDiff_const (c := 0))) (hj.pullback (contDiff_const (c := 0))) hr hr
    hU.subset fun e s hs => hUU _ s hs
  obtain ⟨H', hH', hH'eq⟩ := move (E := Fin 1 → ℝ) (fun e => e 0) (contDiff_apply ℝ ℝ 0) j' j'
    U' U' (hj'.pullback (contDiff_const (c := 0))) (hj'.pullback (contDiff_const (c := 0))) hr' hr'
    subset_rfl fun e s hs => (hi _ s hs).1
  have hinj : Function.Injective j := fun a b h =>
    congrArg Prod.snd (hj.1.injective (a₁ := (0, a)) (a₂ := (0, b)) (Prod.ext rfl h))
  have hinj' : Function.Injective j' := fun a b h =>
    congrArg Prod.snd (hj'.1.injective (a₁ := (0, a)) (a₂ := (0, b)) (Prod.ext rfl h))
  have hks : (fun z : (Fin 0 → ℝ) × W'.carrier => k (0, z.2)) = k := funext fun z =>
    congrArg k (Prod.ext (Subsingleton.elim _ _) rfl)
  refine ⟨fun x => k (0, x), H, H', hks.symm ▸ hk, hH, hH', fun x => hinj ?_, fun x => hinj ?_,
    fun x => hinj' ?_, fun x => hinj' ?_⟩
  · rw [hHeq]
    exact hφ.levelMove_eq_self L _ (hzero _ (hU.subset (hr.subset (mem_range_self x))))
  · rw [hHeq, hkeq, hcomm]
    rfl
  · rw [hH'eq]
    exact hφ.levelMove_eq_self L _ (hzero _ (hr'.subset (mem_range_self x)))
  · rw [hH'eq, hcomm, hkeq]
    rfl

end IsLevelCylinder

end Topology

end
