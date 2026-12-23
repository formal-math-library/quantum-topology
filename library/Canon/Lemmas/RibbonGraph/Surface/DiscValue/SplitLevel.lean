/-
The straightening of a regular level whose crossings lie in two disjoint closed sets, for the
value of the skein category of a disc in Cooke, Excision of skein categories and factorisation
homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.RegularStable

/-!
# Straightening a split level

Near a regular level the points of a diagram may lie in two disjoint closed sets. After the
straightening of the level each of the vertical segments near it comes from one of the two sets,
as a segment is connected, so the part from one set consists of the vertical segments over a
boundary.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_straightening_split`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

/-- A regular level near which the points of a diagram lie in two disjoint closed sets is
straightened by a horizontal motion which carries the part in the first set to the vertical
segments over a boundary. -/
theorem SurfaceDiagram.exists_straightening_split {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] {U : Opens M}
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (R : SurfaceDiagram U A B) {h e : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) 1) (he : 0 < e) (hreg : R.IsRegularLevel h) (O : Opens M)
    (hO : ∀ x ∈ R.support, x.2 = h → x.1 ∈ O) {K₁ K₂ : Set (M × ℝ)} (h₁ : IsClosed K₁)
    (h₂ : IsClosed K₂) (hd : Disjoint K₁ K₂)
    (hcov : ∀ x ∈ R.support, |x.2 - h| ≤ e → x ∈ K₁ ∪ K₂) :
    ∃ (G : ℝ → M × ℝ → M × ℝ) (K : Set (M × ℝ)) (Q : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (δ : ℝ),
      IsHorizontalMotion G K ∧ K ⊆ (O : Set M) ×ˢ Ioo (h - e) (h + e) ∧
      K ⊆ (U : Set M) ×ˢ Ioo (0 : ℝ) 1 ∧ δ ∈ Ioo (0 : ℝ) e ∧
      ∀ z, |z.1.2 - h| ≤ δ → (z ∈ (Q.segments (Icc 0 1)).1 ↔
        ∃ z₀ ∈ R.figure.1, z₀.1 ∈ K₁ ∧ (G 1 z₀.1, spaceMapDeriv (G 1) z₀.1 z₀.2.1,
          spaceMapDeriv (G 1) z₀.1 z₀.2.2.1, z₀.2.2.2) = z) := by
  obtain ⟨G, K, hG, hK, hKU, -, E, hE, hcut⟩ := R.exists_straightening_finset {h}
    (fun l hl => by rwa [Finset.mem_singleton.1 hl])
    (fun l hl => by rwa [Finset.mem_singleton.1 hl]) he
    (fun l hl l' hl' hne => absurd ((Finset.mem_singleton.1 hl).trans
      (Finset.mem_singleton.1 hl').symm) hne) (fun _ => O)
    fun l hl x hx hxl => hO x hx (hxl.trans (Finset.mem_singleton.1 hl))
  simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, forall_eq] at hK hcut
  obtain ⟨X, δ₀, hδ₀, hX, -⟩ := hcut
  obtain ⟨δ, hδ, hδ₀', hδe, hδh, hδh'⟩ :
      ∃ δ > (0 : ℝ), δ ≤ δ₀ ∧ δ < e ∧ δ ≤ h ∧ δ ≤ 1 - h :=
    ⟨min (min δ₀ (e / 2)) (min h (1 - h)),
      lt_min (lt_min hδ₀ (half_pos he)) (lt_min hh.1 (sub_pos.2 hh.2)),
      (min_le_left _ _).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self he),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- over each point of the section the segment comes from one of the two sets
  have key : ∀ a ∈ X.pts,
      (∀ x ∈ R.support, |x.2 - h| ≤ δ → (G 1 x).1 = a.1.proj → x ∈ K₁) ∨
      (∀ x ∈ R.support, |x.2 - h| ≤ δ → (G 1 x).1 = a.1.proj → x ∈ K₂) := by
    intro a ha
    set S : Set (M × ℝ) → Set ℝ := fun L => Prod.snd ''
      ((R.support ∩ L) ∩ ((fun x => (G 1 x).1) ⁻¹' {a.1.proj} ∩ {x | |x.2 - h| ≤ δ})) with hS
    have hSc : ∀ L, IsClosed L → IsClosed (S L) := fun L hL => by
      refine (((R.isCompact_support.inter_right hL).inter_right ?_).image continuous_snd).isClosed
      exact (isClosed_singleton.preimage
        (continuous_fst.comp (hG.contMDiff_apply 1).continuous)).inter
          (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const)
    have hback : ∀ x y : M × ℝ, (G 1 x).1 = a.1.proj → (G 1 y).1 = a.1.proj → x.2 = y.2 →
        x = y := fun x y hx hy e' =>
      hG.injective 1 (Prod.ext (hx.trans hy.symm) (by rw [hG.snd_eq, hG.snd_eq, e']))
    have hI : Icc (h - δ) (h + δ) ⊆ S K₁ ∪ S K₂ := by
      intro t ht
      have ht' : |t - h| ≤ δ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      set z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
        ((a.1.proj, t), (0, 0, 1 * outward a.2.2),
          (1 * (a.1.snd : ℝ × ℝ).1, 1 * (a.1.snd : ℝ × ℝ).2, (0 : ℝ)), a.2.1) with hz
      have hz' : z ∈ E.figure.1 := (hX z (ht'.trans hδ₀')).2
        ⟨a, ha, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
      rw [hE] at hz'
      obtain ⟨z₀, hz₀, e₀⟩ := hz'
      have e₁ : G 1 z₀.1 = (a.1.proj, t) := congrArg Prod.fst e₀
      have e₂ : z₀.1.2 = t := (hG.snd_eq 1 z₀.1).symm.trans (congrArg Prod.snd e₁)
      have hs : z₀.1 ∈ R.support := R.fst_mem_support_of_mem_figure hz₀
      rcases hcov _ hs (by rw [e₂]; exact ht'.trans hδe.le) with hm | hm
      · exact Or.inl ⟨_, ⟨⟨hs, hm⟩, congrArg Prod.fst e₁, by rw [mem_ofPred_eq, e₂]; exact ht'⟩,
          e₂⟩
      · exact Or.inr ⟨_, ⟨⟨hs, hm⟩, congrArg Prod.fst e₁, by rw [mem_ofPred_eq, e₂]; exact ht'⟩,
          e₂⟩
    have hdis : Icc (h - δ) (h + δ) ∩ (S K₁ ∩ S K₂) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro t ⟨-, ⟨x, ⟨⟨-, hx⟩, hxa, -⟩, rfl⟩, ⟨y, ⟨⟨-, hy⟩, hya, -⟩, hyt⟩⟩
      exact disjoint_left.1 hd hx (hback x y hxa hya hyt.symm ▸ hy)
    have hone : ∀ L, Icc (h - δ) (h + δ) ⊆ S L →
        ∀ x ∈ R.support, |x.2 - h| ≤ δ → (G 1 x).1 = a.1.proj → x ∈ L := by
      intro L hL x _ hxh hxa
      obtain ⟨hl, hr⟩ := abs_le.1 hxh
      obtain ⟨y, ⟨⟨-, hy⟩, hya, -⟩, hyt⟩ :=
        hL (show x.2 ∈ Icc (h - δ) (h + δ) from ⟨by linarith, by linarith⟩)
      exact hback y x hya hxa hyt ▸ hy
    exact (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Icc _ _ (hSc _ h₁)
      (hSc _ h₂) hI hdis).imp (hone _) (hone _)
  -- the points of the section whose segments come from the first set
  let Q : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C :=
    { pts := {a ∈ X.pts |
        ∀ x ∈ R.support, |x.2 - h| ≤ δ → (G 1 x).1 = a.1.proj → x ∈ K₁}
      finite := X.finite.subset (sep_subset _ _)
      mem_surface := fun a ha => X.mem_surface a ha.1
      framing_ne_zero := fun a ha => X.framing_ne_zero a ha.1
      position_injective := fun a ha b hb => X.position_injective a ha.1 b hb.1 }
  refine ⟨G, K, Q, δ, hG, hK.trans (prod_mono inter_subset_left Subset.rfl), hKU, ⟨hδ, hδe⟩,
    fun z hz => ⟨?_, ?_⟩⟩
  · rintro ⟨a, ⟨ha, hP⟩, hz'⟩
    have hz'' : z ∈ E.figure.1 := (hX z (hz.trans hδ₀')).2 ⟨a, ha, hz'⟩
    rw [hE] at hz''
    obtain ⟨z₀, hz₀, e₀⟩ := hz''
    have e₁ : G 1 z₀.1 = z.1 := congrArg Prod.fst e₀
    refine ⟨z₀, hz₀, hP _ (R.fst_mem_support_of_mem_figure hz₀) ?_ ?_, e₀⟩
    · rw [← hG.snd_eq 1 z₀.1, e₁]
      exact hz
    · obtain ⟨t, -, x, -, y, -, w, rfl⟩ := hz'
      exact congrArg Prod.fst e₁
  · rintro ⟨z₀, hz₀, hK₁, rfl⟩
    have hz' := (hX _ (hz.trans hδ₀')).1 (by rw [hE]; exact ⟨z₀, hz₀, rfl⟩)
    obtain ⟨a, ha, hza⟩ := hz'
    have hs : z₀.1 ∈ R.support := R.fst_mem_support_of_mem_figure hz₀
    have hh' : |z₀.1.2 - h| ≤ δ := by
      rw [← hG.snd_eq 1 z₀.1]
      exact hz
    have hp : (G 1 z₀.1).1 = a.1.proj := by
      obtain ⟨t, -, x, -, y, -, w, e'⟩ := hza
      exact congrArg (fun q => q.1.1) e'
    exact ⟨a, ⟨ha, (key a ha).resolve_right fun hP =>
      disjoint_left.1 hd hK₁ (hP _ hs hh' hp)⟩, hza⟩

end RibbonGraphB

end
