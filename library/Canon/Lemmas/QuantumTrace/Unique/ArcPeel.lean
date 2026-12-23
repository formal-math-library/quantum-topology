/-
Peeling the top arc off an arc system of a triangulated surface: an arc whose band lies above
the bands of all the other arcs is a factor of the class of the system.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem
import Canon.Lemmas.Skein.TangleUnstack
import Canon.Lemmas.Skein.TangleAlgebra
import Canon.Lemmas.Skein.TangleDisjointSum

/-!
# Peeling the top arc off an arc system

The arcs of an arc system other than the last one, and the last one alone, are again arc
systems, and admissible heights stay admissible for them.  If the band of the last arc lies
above the bands of all the others, the class of the system in the coarse stated skein algebra is
the product of the class of the last arc and the class of the others: a change of heights moves
the last band to the positive heights and the others to the negative heights, as in a stack.

## Main statements

* `Skein.Height.exists_contDiff_down_up`: a change of heights, smooth with positive derivative,
  which is `Skein.Height.down` up to a level and `Skein.Height.up` from a higher level on.
* `Skein.StatedTangle.isotopicB_of_heightChange`: a stated tangle is isotopic to its image
  under a change of heights.
* `Skein.IsArcSystem.castSucc`, `Skein.IsArcParam.castSucc`: the restrictions of an arc system
  and of admissible heights to the arcs other than the last one and to the last one.
* `Skein.IsQuantumTrace.mk_arcSystemTangle_eq_mul`: peeling the top arc.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section

namespace Skein

namespace Height

/-- Between two levels `a < b` there is a change of heights, smooth with positive derivative,
which is `down` up to the level `a` and `up` from the level `b` on. -/
theorem exists_contDiff_down_up {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, t ≤ a → ψ t = down t) ∧
      ∀ t, b ≤ t → ψ t = up t := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hw : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - a) / (b - a)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hmono : Monotone fun t : ℝ => Real.smoothTransition ((t - a) / (b - a)) :=
    Real.smoothTransition.monotone.comp fun s t h =>
      div_le_div_of_nonneg_right (sub_le_sub_right h a) hba.le
  refine ⟨fun t => (1 - Real.smoothTransition ((t - a) / (b - a))) * down t +
    Real.smoothTransition ((t - a) / (b - a)) * up t, ?_, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact ((contDiff_const.sub hw).mul contDiff_down).add (hw.mul contDiff_up)
  · obtain ⟨d, hdw, hd⟩ : ∃ d, HasDerivAt
        (fun t : ℝ => Real.smoothTransition ((t - a) / (b - a))) d t ∧ 0 ≤ d :=
      ⟨_, (hw.differentiable (by simp) t).hasDerivAt, hmono.deriv_nonneg⟩
    have h : HasDerivAt (fun t => (1 - Real.smoothTransition ((t - a) / (b - a))) * down t +
        Real.smoothTransition ((t - a) / (b - a)) * up t)
        ((0 - d) * down t + (1 - Real.smoothTransition ((t - a) / (b - a))) * Real.exp (-t) +
          (d * up t + Real.smoothTransition ((t - a) / (b - a)) * Real.exp t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub hdw).mul (hasDerivAt_down t)).add
        (hdw.mul (hasDerivAt_up t))
    rw [h.deriv]
    have h0 : 0 ≤ Real.smoothTransition ((t - a) / (b - a)) := Real.smoothTransition.nonneg _
    have h1 : Real.smoothTransition ((t - a) / (b - a)) ≤ 1 := Real.smoothTransition.le_one _
    have hup : 0 < Real.exp t := Real.exp_pos t
    have hdn : 0 < Real.exp (-t) := Real.exp_pos _
    have e1 := mul_nonneg hd hdn.le
    have e2 := mul_nonneg hd hup.le
    have e3 := mul_nonneg (sub_nonneg.2 h1) hdn.le
    have e4 := mul_nonneg h0 hup.le
    simp only [up, down]
    rcases h0.eq_or_lt with e | hpos
    · rw [← e] at e3 ⊢
      nlinarith
    · have e5 := mul_pos hpos hup
      nlinarith
  · have h0 : Real.smoothTransition ((t - a) / (b - a)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
    simp [h0]
  · have h1 : Real.smoothTransition ((t - a) / (b - a)) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hba).2 (by linarith))
    simp [h1]

end Height

section HeightChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*}

/-- Moving a stated boundary tangle along a change of heights, smooth with positive derivative,
gives an isotopic tangle: the deformation moves the heights gradually. -/
theorem StatedTangle.isotopicB_of_heightChange {T U : StatedTangle I X L} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t)
    (hU : U.1 = (Prod.map (id : S → S) h '' T.1.1,
      fun l => Prod.map (id : S → S) h '' T.1.2 l)) : T.IsotopicB U := by
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  refine TangleStack.isotopic_push T T U
    (Hf := fun u t => (1 - Real.smoothTransition u) * t + Real.smoothTransition u * h t)
    ?_ (fun u t => ?_) ?_ ?_
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h1).mul contDiff_snd).add (h1.mul (hh.comp contDiff_snd))
  · have h1 : HasDerivAt (fun t : ℝ => (1 - Real.smoothTransition u) * t)
        ((1 - Real.smoothTransition u) * 1) t := (hasDerivAt_id t).const_mul _
    have h2 : HasDerivAt (fun t : ℝ => Real.smoothTransition u * h t)
        (Real.smoothTransition u * deriv h t) t := (hdiff t).hasDerivAt.const_mul _
    have h3 : HasDerivAt (fun t : ℝ => (1 - Real.smoothTransition u) * t +
        Real.smoothTransition u * h t) _ t := h1.add h2
    rw [h3.deriv, mul_one]
    have h0 := Real.smoothTransition.nonneg u
    have h1' := Real.smoothTransition.le_one u
    rcases h0.eq_or_lt with e | hpos
    · rw [← e]
      norm_num
    · have := mul_pos hpos (hd t)
      linarith
  · simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    refine Prod.ext ?_ (funext fun l => ?_)
    · exact (image_id _).symm.trans (by rw [← Prod.map_id]; rfl)
    · exact (image_id _).symm.trans (by rw [← Prod.map_id]; rfl)
  · simp only [Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add]
    exact hU

end HeightChange

section Split

variable {M : Type*} {L : Type*} {m : ℕ}

/-- The points of the bands of a system without closed components. -/
theorem bandSystemSet_elim0 (a : Fin m → ℝ × ℝ → M) :
    bandSystemSet (fun i : Fin 0 => i.elim0) a = arcBandSet a := by
  ext p
  constructor
  · rintro (⟨i, -⟩ | hp)
    · exact i.elim0
    · exact hp
  · exact fun hp => Or.inr hp

/-- The rectangles of a family are the last one and the others. -/
theorem arcBandSet_succ (a : Fin (m + 1) → ℝ × ℝ → M) :
    arcBandSet a = arcBandSet (fun _ : Fin 1 => a (Fin.last m)) ∪
      arcBandSet fun j : Fin m => a j.castSucc := by
  ext p
  simp only [arcBandSet, mem_union, mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.lastCases with
    | last => exact Or.inl ⟨0, hj⟩
    | cast j => exact Or.inr ⟨j, hj⟩
  · rintro (⟨-, hj⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.last m, hj⟩
    · exact ⟨j.castSucc, hj⟩

/-- The ends of a family of rectangles with a given label are those of the last one and those
of the others. -/
theorem bandEnds_succ (a : Fin (m + 1) → ℝ × ℝ → M) (σ : Fin (m + 1) → Bool → L) (l : L) :
    bandEnds a σ l = bandEnds (fun _ : Fin 1 => a (Fin.last m)) (fun _ => σ (Fin.last m)) l ∪
      bandEnds (fun j : Fin m => a j.castSucc) (fun j => σ j.castSucc) l := by
  ext p
  simp only [bandEnds, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨j, s, hs, hj⟩
    induction j using Fin.lastCases with
    | last => exact Or.inl ⟨0, s, hs, hj⟩
    | cast j => exact Or.inr ⟨j, s, hs, hj⟩
  · rintro (⟨-, s, hs, hj⟩ | ⟨j, s, hs, hj⟩)
    · exact ⟨Fin.last m, s, hs, hj⟩
    · exact ⟨j.castSucc, s, hs, hj⟩

/-- The ends of a family of rectangles are points of the rectangles. -/
theorem bandEnds_subset_arcBandSet (a : Fin m → ℝ × ℝ → M) (σ : Fin m → Bool → L) (l : L) :
    bandEnds a σ l ⊆ arcBandSet a := by
  rintro p ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · exact mem_iUnion.2 ⟨j, _, ⟨⟨le_rfl, zero_le_one⟩, hs⟩, rfl⟩
  · exact mem_iUnion.2 ⟨j, _, ⟨⟨zero_le_one, le_rfl⟩, hs⟩, rfl⟩

end Split

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {m : ℕ}

/-- The system of the arcs of an arc system other than the last one, and the last one alone, are
arc systems. -/
theorem IsArcSystem.castSucc {lam : Surface.IdealTriangulation S F E} {f : Fin (m + 1) → F}
    {x : Fin (m + 1) → ℝ → Fin 3 → ℝ} (hx : IsArcSystem lam f x) :
    IsArcSystem lam (fun j : Fin m => f j.castSucc) (fun j : Fin m => x j.castSucc) ∧
      IsArcSystem lam (fun _ : Fin 1 => f (Fin.last m)) (fun _ : Fin 1 => x (Fin.last m)) :=
  ⟨⟨fun j => hx.isFaceArc j.castSucc,
      fun j j' hf τ hτ τ' hτ' h =>
        Fin.castSucc_injective m (hx.disjoint j.castSucc j'.castSucc hf τ hτ τ' hτ' h),
      fun j b => hx.collar j.castSucc b⟩,
    ⟨fun _ => hx.isFaceArc (Fin.last m), fun j j' _ _ _ _ _ _ => Subsingleton.elim j j',
      fun _ b => hx.collar (Fin.last m) b⟩⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Admissible heights stay admissible for the system without its last arc and for the last arc
alone. -/
theorem IsArcParam.castSucc {lam : Surface.IdealTriangulation S F E} {f : Fin (m + 1) → F}
    {x : Fin (m + 1) → ℝ → Fin 3 → ℝ} {η : Fin (m + 1) → ℝ → ℝ} {r : ℝ}
    (hη : IsArcParam lam f x η r) :
    IsArcParam lam (fun j : Fin m => f j.castSucc) (fun j : Fin m => x j.castSucc)
        (fun j : Fin m => η j.castSucc) r ∧
      IsArcParam lam (fun _ : Fin 1 => f (Fin.last m)) (fun _ : Fin 1 => x (Fin.last m))
        (fun _ : Fin 1 => η (Fin.last m)) r := by
  have h0 : (fun l : Fin 0 => (fun i : Fin 0 => i.elim0) l) =
      fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ) := rfl
  refine ⟨⟨fun j => hη.1 j.castSucc, hη.2.1, ?_⟩, ⟨fun _ => hη.1 (Fin.last m), hη.2.1, ?_⟩⟩
  · exact hη.2.2.reindex (e := id) Function.injective_id (Fin.castSucc_injective m)
  · exact hη.2.2.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => Fin.last m)
      fun j j' _ => Subsingleton.elim j j'

end Skein

namespace Skein.IsQuantumTrace

variable {R : Type*} [CommRing R]
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {m : ℕ}

/-- **Peeling the top arc.**  If the band of the last arc lies above the bands of all the other
arcs, the class of the arc system is the product of the class of the last arc and the class of
the others (the first factor of a product is above). -/
theorem mk_arcSystemTangle_eq_mul (A : Rˣ) {f : Fin (m + 1) → F}
    {x : Fin (m + 1) → ℝ → Fin 3 → ℝ} {η : Fin (m + 1) → ℝ → ℝ} {r : ℝ}
    (hη : IsArcParam lam f x η r)
    (htop : ∀ j : Fin m, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j.castSucc τ + r < η (Fin.last m) τ' - r) (σ : Fin (m + 1) → Bool → ℤˣ) :
    CoarseStatedSkein.mk o R A (arcSystemTangle hη σ) =
      CoarseStatedSkein.mk o R A (arcSystemTangle hη.castSucc.2 fun _ => σ (Fin.last m)) *
        CoarseStatedSkein.mk o R A (arcSystemTangle hη.castSucc.1 fun j => σ j.castSucc) := by
  have hr : 0 < r := hη.2.1
  have hcont : ∀ j, ContinuousOn (η j) (Icc 0 1) := fun j => (hη.1 j).continuous.continuousOn
  -- a level under the last band and a level over the others
  obtain ⟨τ₁, hτ₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hcont (Fin.last m))
  have hmax : ∀ j : Fin m, ∃ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j.castSucc τ' ≤ η j.castSucc τ := fun j => by
    obtain ⟨τ, hτ, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (hcont j.castSucc)
    exact ⟨τ, hτ, fun τ' hτ' => isMaxOn_iff.1 h τ' hτ'⟩
  choose τ₀ hτ₀ hτ₀max using hmax
  obtain ⟨a, hab, ha⟩ : ∃ a, a < η (Fin.last m) τ₁ - r ∧
      ∀ j : Fin m, η j.castSucc (τ₀ j) + r ≤ a := by
    rcases isEmpty_or_nonempty (Fin m) with he | hne
    · exact ⟨η (Fin.last m) τ₁ - r - 1, by linarith, fun j => (he.false j).elim⟩
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ
        (fun j : Fin m => η j.castSucc (τ₀ j) + r) Finset.univ_nonempty
      exact ⟨_, htop j₀ _ (hτ₀ j₀) τ₁ hτ₁, fun j => hj₀ j (Finset.mem_univ j)⟩
  obtain ⟨ψ, hψ, hdψ, hψdown, hψup⟩ := Height.exists_contDiff_down_up hab
  -- the heights of the points of the last band and of the other bands
  have hhigh : ∀ p ∈ arcBandSet (fun _ : Fin 1 => arcBands lam f x η r (Fin.last m)),
      η (Fin.last m) τ₁ - r ≤ p.2 := by
    intro p hp
    obtain ⟨-, q, hq, rfl⟩ := mem_iUnion.1 hp
    have h1 : η (Fin.last m) τ₁ ≤ η (Fin.last m) q.1 := isMinOn_iff.1 hmin q.1 hq.1
    have h2 : -r ≤ r * q.2 := by nlinarith [hq.2.1]
    change η (Fin.last m) τ₁ - r ≤ η (Fin.last m) q.1 + r * q.2
    linarith
  have hlow : ∀ p ∈ arcBandSet (fun j : Fin m => arcBands lam f x η r j.castSucc), p.2 ≤ a := by
    intro p hp
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    have h1 : η j.castSucc q.1 ≤ η j.castSucc (τ₀ j) := hτ₀max j q.1 hq.1
    have h2 : r * q.2 ≤ r := by nlinarith [hq.2.2]
    change η j.castSucc q.1 + r * q.2 ≤ a
    linarith [ha j]
  have hup : ∀ A' ⊆ arcBandSet (fun _ : Fin 1 => arcBands lam f x η r (Fin.last m)),
      Prod.map (id : S → S) ψ '' A' = Prod.map (id : S → S) Height.up '' A' := fun A' hA' =>
    image_congr fun p hp => Prod.ext rfl (hψup p.2 (hhigh p (hA' hp)))
  have hdown : ∀ A' ⊆ arcBandSet (fun j : Fin m => arcBands lam f x η r j.castSucc),
      Prod.map (id : S → S) ψ '' A' = Prod.map (id : S → S) Height.down '' A' := fun A' hA' =>
    image_congr fun p hp => Prod.ext rfl (hψdown p.2 (hlow p (hA' hp)))
  have key : (arcSystemTangle hη σ).IsotopicB
      ((arcSystemTangle hη.castSucc.2 fun _ => σ (Fin.last m)).stack
        (arcSystemTangle hη.castSucc.1 fun j => σ j.castSucc)) := by
    refine StatedTangle.isotopicB_of_heightChange hψ hdψ (Prod.ext ?_ (funext fun l => ?_))
    · change Prod.map id Height.up '' bandSystemSet _ _ ∪
        Prod.map id Height.down '' bandSystemSet _ _ = Prod.map id ψ '' bandSystemSet _ _
      rw [bandSystemSet_elim0, bandSystemSet_elim0, bandSystemSet_elim0,
        arcBandSet_succ (arcBands lam f x η r), image_union, hup _ subset_rfl,
        hdown _ subset_rfl]
      rfl
    · change Prod.map id Height.up '' bandEnds _ _ l ∪
        Prod.map id Height.down '' bandEnds _ _ l = Prod.map id ψ '' bandEnds _ _ l
      rw [bandEnds_succ (arcBands lam f x η r), image_union,
        hup _ (bandEnds_subset_arcBandSet _ _ l), hdown _ (bandEnds_subset_arcBandSet _ _ l)]
      rfl
  rw [TangleSkein.mk_mul_mk]
  exact TangleSkein.mk_eq_of_isotopicB o _ _ R A key

end Skein.IsQuantumTrace
