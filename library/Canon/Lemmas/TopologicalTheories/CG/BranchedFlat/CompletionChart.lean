/-
Charts of a completed covering at its branch set.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedCompletion
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.PuncturedModel

/-!
# Charts at the branch set

Let `p` be a covering with `n` sheets of the complement of `Z` and `ι` a tube of `Z`, an open
embedding of the product of a contractible space `A` with a disc that meets `Z` in the middle.
If the preimage of the punctured tube is connected, the completion of `p` over the tube is the
product of `A` with a disc, with projection `(a, ξ) ↦ ι (a, ξ ^ n)`.

## Main definitions

* `FarTopology.CG.rootDisc r n`: the points with `n`-th power in the disc of radius `r`.
* `FarTopology.CG.rootPoint`: the point of the tube under a point of the root chart.

## Main results

* `FarTopology.CG.exists_completionChart`: the chart.
-/

open Set Metric Topology Function CassonGordon

noncomputable section

namespace FarTopology.CG

/-- The complex numbers with `n`-th power in the disc of radius `r`. -/
def rootDisc (r : ℝ) (n : ℕ) : Set ℂ :=
  (fun w : ℂ => w ^ n) ⁻¹' ball 0 r

variable {A : Type} [TopologicalSpace A]

/-- The point of the tube under a point of the root chart. -/
def rootPoint (r : ℝ) (n : ℕ) (y : A × ↥(rootDisc r n)) : A × ↥(ball (0 : ℂ) r) :=
  (y.1, ⟨(y.2 : ℂ) ^ n, y.2.2⟩)

/-- The point under a point of the root chart depends continuously on it. -/
theorem continuous_rootPoint (r : ℝ) (n : ℕ) : Continuous (rootPoint (A := A) r n) := by
  unfold rootPoint
  fun_prop

omit [TopologicalSpace A] in
/-- A point of the root chart lies over the centre exactly at the root zero. -/
theorem snd_rootPoint_eq_zero_iff {r : ℝ} {n : ℕ} (hn : 0 < n) (y : A × ↥(rootDisc r n)) :
    ((rootPoint r n y).2 : ℂ) = 0 ↔ (y.2 : ℂ) = 0 :=
  pow_eq_zero_iff hn.ne'

variable [ContractibleSpace A] [LocallyPathConnectedSpace A] {X : Type} [TopologicalSpace X]
  {Z : Set X} {E : Type} [TopologicalSpace E] {p : E → ↥Zᶜ} {n : ℕ} {r : ℝ}

/-- **The chart at the branch set.**  Over a tube with connected preimage of its punctured part
the completion is the root chart, and this is the whole preimage of the tube. -/
theorem exists_completionChart (hp : IsCoveringMap p) (hn : 0 < n)
    (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) (hr : 0 < r) {ι : A × ↥(ball (0 : ℂ) r) → X}
    (hι : IsOpenEmbedding ι) (hZ : ∀ y, ι y ∈ Z ↔ (y.2 : ℂ) = 0)
    (hconn : IsPathConnected (p ⁻¹' (Subtype.val ⁻¹' range ι))) :
    ∃ g : A × ↥(rootDisc r n) → Completion p, IsOpenEmbedding g ∧
      (∀ y, Completion.proj (g y) = ι (rootPoint r n y)) ∧
      range g = Completion.proj ⁻¹' range ι := by
  classical
  -- the punctured tube
  let j : A × ↥(ball (0 : ℂ) r \ {0}) → ↥Zᶜ := fun y =>
    ⟨ι (y.1, ⟨y.2, y.2.2.1⟩), fun h => y.2.2.2 ((hZ _).1 h)⟩
  have hjι : IsOpenEmbedding fun y : A × ↥(ball (0 : ℂ) r \ {0}) => ι (y.1, ⟨y.2, y.2.2.1⟩) :=
    hι.comp (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.of_comp
      (fun v : ↥(ball (0 : ℂ) r \ {0}) => (⟨v, v.2.1⟩ : ↥(ball (0 : ℂ) r)))
      isOpen_ball.isOpenEmbedding_subtypeVal
      (isOpen_ball.sdiff isClosed_singleton).isOpenEmbedding_subtypeVal))
  have hje : IsEmbedding j :=
    IsEmbedding.of_comp (hjι.continuous.subtype_mk _) continuous_subtype_val hjι.isEmbedding
  have hjr : range j = Subtype.val ⁻¹' range ι := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨⟨a, v⟩, hy⟩
      have hv : (v : ℂ) ≠ 0 := fun h => x.2 (hy ▸ (hZ _).2 h)
      exact ⟨(a, ⟨v, v.2, hv⟩), Subtype.ext hy⟩
  let θ : A × ↥(ball (0 : ℂ) r \ {0}) ≃ₜ ↥(range j) := hje.toHomeomorph
  have : PathConnectedSpace ↥(p ⁻¹' range j) :=
    isPathConnected_iff_pathConnectedSpace.1 (hjr ▸ hconn)
  obtain ⟨φ, hφ⟩ := exists_homeomorph_rootModel hr hn
    ((hp.restrictPreimage (range j)).homeomorph_comp θ.symm) fun y => by
      refine Eq.trans (Nat.card_congr ?_) (hcard (j y))
      exact
        { toFun := fun a => ⟨a.1.1, by
            have h := congrArg (fun z => ((θ z : ↥(range j)) : ↥Zᶜ))
              (show θ.symm ((range j).restrictPreimage p a.1) = y from a.2)
            simpa [θ] using h⟩
          invFun := fun a => ⟨⟨a.1, by
            rw [mem_preimage, show p a.1 = j y from a.2]; exact ⟨y, rfl⟩⟩,
            θ.injective ((θ.apply_symm_apply _).trans (Subtype.ext a.2))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  let ψ : A × ↥(rootPunctured r n) → E := fun y => (φ y).1
  have hψe : IsOpenEmbedding ψ := by
    refine ((IsOpen.preimage hp.continuous ?_).isOpenEmbedding_subtypeVal).comp φ.isOpenEmbedding
    rw [hjr]
    exact hι.isOpen_range.preimage continuous_subtype_val
  have hψ : ∀ y, (p (ψ y) : X) = ι (y.1, ⟨(y.2 : ℂ) ^ n, y.2.2.1⟩) := fun y => by
    have h := congrArg θ (hφ y)
    simp only [comp_apply, Homeomorph.apply_symm_apply] at h
    exact congrArg (fun z : ↥(range j) => ((z : ↥Zᶜ) : X)) h
  -- off the middle
  let o : A × ↥(rootPunctured r n) → A × ↥(rootDisc r n) := fun y => (y.1, ⟨y.2, y.2.2.1⟩)
  have hoe : IsOpenEmbedding o :=
    IsOpenEmbedding.id.prodMap (IsOpenEmbedding.of_comp
      (fun v : ↥(rootPunctured r n) => (⟨v, v.2.1⟩ : ↥(rootDisc r n)))
      ((isOpen_ball.preimage (continuous_pow n)).isOpenEmbedding_subtypeVal)
      ((isOpen_ball.sdiff isClosed_singleton).preimage
        (continuous_pow n)).isOpenEmbedding_subtypeVal)
  have ho0 : ∀ y, ((o y).2 : ℂ) ≠ 0 := fun y h => y.2.2.2 (by
    show (y.2 : ℂ) ^ n = 0
    rw [show (y.2 : ℂ) = 0 from h, zero_pow hn.ne'])
  let g : A × ↥(rootDisc r n) → Completion p := fun y =>
    if h : (y.2 : ℂ) = 0 then Completion.ofBranch ⟨ι (rootPoint r n y),
      (hZ _).2 ((snd_rootPoint_eq_zero_iff hn y).2 h)⟩
    else Completion.ofCover (ψ (y.1, ⟨y.2, y.2.2, pow_ne_zero n h⟩))
  have hgo : ∀ y, g (o y) = Completion.ofCover (ψ y) := fun y => dif_neg (ho0 y)
  have hcase : ∀ y : A × ↥(rootDisc r n), (y.2 : ℂ) = 0 ∨ ∃ y', o y' = y := fun y =>
    (em _).imp id fun h => ⟨(y.1, ⟨y.2, y.2.2, pow_ne_zero n h⟩), rfl⟩
  have hproj : ∀ y, Completion.proj (g y) = ι (rootPoint r n y) := fun y => by
    rcases hcase y with h | ⟨y', rfl⟩
    · rw [show g y = _ from dif_pos h, Completion.proj_ofBranch]
    · rw [hgo, Completion.proj_ofCover, hψ]
      rfl
  -- every point over the tube comes from the chart
  have hsurj : ∀ u : Completion p, ∀ y, ι y = Completion.proj u →
      ∃ y', g y' = u ∧ rootPoint r n y' = y := by
    rintro u ⟨a, v⟩ huv
    by_cases hv : (v : ℂ) = 0
    · have h0 : (0 : ℂ) ∈ rootDisc r n := by
        show (0 : ℂ) ^ n ∈ ball 0 r
        rw [zero_pow hn.ne']
        exact mem_ball_self hr
      have hy : rootPoint r n (a, ⟨0, h0⟩) = (a, v) :=
        Prod.ext rfl (Subtype.ext (show (0 : ℂ) ^ n = _ by rw [zero_pow hn.ne', hv]))
      refine ⟨(a, ⟨0, h0⟩), ?_, hy⟩
      rw [show g (a, ⟨0, h0⟩) = _ from dif_pos rfl,
        Completion.eq_ofBranch_of_proj_mem (u := u) (huv ▸ (hZ _).2 hv)]
      exact congrArg Completion.ofBranch (Subtype.ext ((congrArg ι hy).trans huv))
    · obtain ⟨b, rfl⟩ := Completion.exists_ofCover_of_proj_notMem (u := u)
        fun h => hv ((hZ _).1 (huv.symm ▸ h))
      obtain ⟨y', hy'⟩ := φ.surjective ⟨b, hjr ▸ ⟨(a, v), huv⟩⟩
      have hb : ψ y' = b := congrArg Subtype.val hy'
      refine ⟨o y', by rw [hgo, hb], hι.injective ?_⟩
      rw [huv, Completion.proj_ofCover, ← hb, hψ]
      rfl
  have hinj : Injective g := fun y y' h => by
    have hy := hι.injective (((hproj y).symm.trans (congrArg Completion.proj h)).trans (hproj y'))
    have h1 : y.1 = y'.1 := congrArg (fun z : A × ↥(ball (0 : ℂ) r) => z.1) hy
    rcases hcase y with h0 | ⟨z, rfl⟩
    · refine Prod.ext h1 (Subtype.ext (h0.trans ?_))
      refine ((snd_rootPoint_eq_zero_iff hn y').1 ?_).symm
      rw [← hy]
      exact (snd_rootPoint_eq_zero_iff hn y).2 h0
    · rcases hcase y' with h0 | ⟨z', rfl⟩
      · rw [hgo, show g y' = _ from dif_pos h0] at h
        exact absurd h Sum.inl_ne_inr
      · rw [hgo, hgo] at h
        rw [hψe.injective (Completion.ofCover_injective h)]
  refine ⟨g, Completion.isOpenEmbedding_of_cover hinj ?_ (fun W hW => ?_) (fun O hO => ?_)
    (fun y hy O hO hyO => ?_), hproj, ?_⟩
  · exact (hι.continuous.comp (continuous_rootPoint r n)).congr fun y => (hproj y).symm
  · have h : g ⁻¹' (Completion.ofCover '' W) = o '' (ψ ⁻¹' W) := by
      ext y
      constructor
      · rintro ⟨b, hb, hby⟩
        rcases hcase y with h | ⟨z, rfl⟩
        · rw [show g y = _ from dif_pos h] at hby
          exact absurd hby Sum.inl_ne_inr
        · rw [hgo] at hby
          exact ⟨z, show ψ z ∈ W from Completion.ofCover_injective hby ▸ hb, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨ψ z, hz, (hgo z).symm⟩
    rw [h]
    exact hoe.isOpenMap _ (hW.preimage hψe.continuous)
  · have h : g '' O ∩ range Completion.ofCover = Completion.ofCover '' (ψ '' (o ⁻¹' O)) := by
      ext u
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, b, hb⟩
        rcases hcase y with h | ⟨z, rfl⟩
        · rw [show g y = _ from dif_pos h] at hb
          exact absurd hb Sum.inl_ne_inr
        · exact ⟨ψ z, ⟨z, hy, rfl⟩, (hgo z).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨⟨o z, hz, hgo z⟩, ψ z, rfl⟩
    rw [h]
    exact Completion.isOpen_image_ofCover (hψe.isOpenMap _ (hO.preimage hoe.continuous))
  · -- small neighbourhoods of a middle point
    rw [hproj, hZ, snd_rootPoint_eq_zero_iff hn] at hy
    obtain ⟨S, T, hS, hT, hyS, hyT, hST⟩ := isOpen_prod_iff.1 hO y.1 y.2 hyO
    obtain ⟨T', hT', rfl⟩ := isOpen_induced_iff.1 hT
    obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 hT' 0 (by rw [← hy]; exact hyT)
    refine ⟨ι '' (S ×ˢ {v : ↥(ball (0 : ℂ) r) | ‖(v : ℂ)‖ < ε ^ n}), ?_, ?_⟩
    · rw [hproj]
      refine (hι.isOpenMap _ (hS.prod (isOpen_lt (by fun_prop) continuous_const))).mem_nhds
        (mem_image_of_mem _ ⟨hyS, ?_⟩)
      show ‖(y.2 : ℂ) ^ n‖ < ε ^ n
      rw [hy, zero_pow hn.ne', norm_zero]
      positivity
    · rintro u ⟨z, ⟨hz1, hz2⟩, hzu⟩
      obtain ⟨y', hy', rfl⟩ := hsurj u z hzu
      refine ⟨y', hST ⟨hz1, hεT (mem_ball_zero_iff.2 ?_)⟩, hy'⟩
      exact lt_of_pow_lt_pow_left₀ n hε.le (by simpa [rootPoint, norm_pow] using hz2)
  · refine subset_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨_, (hproj y).symm⟩
    · obtain ⟨y, hy⟩ := hu
      obtain ⟨y', hy', -⟩ := hsurj u y hy
      exact ⟨y', hy'⟩

end FarTopology.CG
