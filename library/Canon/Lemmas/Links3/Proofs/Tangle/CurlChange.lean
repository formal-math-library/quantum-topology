/-
Curls added to parametrised tangles, and the first Reidemeister move.
-/
import Canon.Lemmas.Links3.Tangle.SelfCrossing
import Canon.Lemmas.Tangle.LocalChangeWindows
import Canon.Lemmas.Tangle.MoveIsotopy

/-!
# Curls in windows and the curl move

`TangleB.IsCurlChange` compares two parametrised tangles that are the same curves outside a window
of parameters, in which the second has one double point more.  `TangleB.IsCurlMove` compares the
images of two tangles that agree outside a rectangle of the plane.  The two relations are linked
as follows.

* `Published3.Links.CurlChange.FillsRect`: the window is the part of the tangle over a rectangle.
* `Published3.Links.CurlChange.isCurlMove_iff_exists_isCurlChange`: two tangles are related by a
  curl move exactly when their images have parametrisations that differ by a curl in a window
  that fills a rectangle.

In one direction the window is read as a strand across the rectangle.  In the other the strand of
the second tangle is inserted in the first along a smooth change of parameter
(`TangleB.exists_windowSurgery`).
-/

open Set Filter TangleB
open scoped ContDiff Topology

namespace Published3.Links.CurlChange

variable {k l : ℕ}

/-- The two tangles lie in one box and have the same image: they are the same unoriented tangle. -/
def SameImage (S T : TangleB k l) : Prop :=
  S.width = T.width ∧ S.height = T.height ∧ S.carrier = T.carrier

/-- Over the rectangle with corners `a` and `b` lies just the window `[lo, hi]` of the component
`x` of the tangle: the ends of the window lie over the boundary of the rectangle, its other points
over the interior, and no other point of the tangle lies over the rectangle. -/
structure FillsRect (S : TangleB k l) (a b : ℝ × ℝ) (x : Fin k ⊕ Fin l) (lo hi : ℝ) : Prop where
  /-- The inner points of the window lie over the open rectangle. -/
  inner : ∀ σ ∈ Ioo lo hi, proj (S.curve x σ) ∈ openRect a b
  /-- The first end of the window lies over the boundary. -/
  lo_mem : proj (S.curve x lo) ∈ rect a b \ openRect a b
  /-- The second end of the window lies over the boundary. -/
  hi_mem : proj (S.curve x hi) ∈ rect a b \ openRect a b
  /-- The points over the rectangle are those of the window. -/
  carrier_inter : S.carrier ∩ proj ⁻¹' rect a b = S.curve x '' Icc lo hi

/-- The window `[lo, hi]` of the component `x` fills a rectangle inside the box for both tangles,
and the crossing of the second tangle at the parameter `τ` is positive or negative as prescribed.
That there is a crossing is not a part of this, but of `TangleB.IsCurlChange`. -/
structure IsCurlRect (positive : Bool) (S S' : TangleB k l) (a b : ℝ × ℝ) (x : Fin k ⊕ Fin l)
    (lo hi τ : ℝ) : Prop where
  /-- The rectangle lies inside the box. -/
  rect_subset : rect a b ⊆ Ioo 0 S.width ×ˢ Ioo 0 S.height
  /-- The window of the first tangle fills the rectangle. -/
  left : FillsRect S a b x lo hi
  /-- So does that of the second. -/
  right : FillsRect S' a b x lo hi
  /-- The sign of the crossing. -/
  sign : S'.IsPositiveCrossing (proj (S'.curve x τ)) ↔ positive = true

/-- A point of a component of a tangle at an admitted parameter. -/
theorem curve_mem_carrier (T : TangleB k l) {y : Fin k ⊕ Fin l} {τ : ℝ}
    (hτ : τ ∈ familyDomain y) : T.curve y τ ∈ T.carrier := by
  rcases y with i | j
  · exact Or.inl (mem_iUnion.2 ⟨i, τ, hτ, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, τ, rfl⟩)

/-- Every point of a tangle is a point of a component at an admitted parameter. -/
theorem exists_curve_eq {T : TangleB k l} {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    ∃ y, ∃ τ ∈ familyDomain y, T.curve y τ = p := by
  rcases hp with h | h
  · obtain ⟨i, τ, hτ, e⟩ := mem_iUnion.1 h
    exact ⟨Sum.inl i, τ, hτ, e⟩
  · obtain ⟨j, τ, e⟩ := mem_iUnion.1 h
    exact ⟨Sum.inr j, τ, mem_univ τ, e⟩

/-- The parameters of a window of a local change are determined by their points. -/
theorem injOn_window (T : TangleB k l) {x : Fin k ⊕ Fin l} {lo hi : ℝ}
    (hmem : Sum.elim (fun _ => 0 < lo ∧ hi < 1) (fun _ => hi - lo < 1) x) :
    InjOn (T.curve x) (Icc lo hi) := by
  intro σ hσ τ hτ h
  rcases x with i | j
  · obtain ⟨h0, h1⟩ : 0 < lo ∧ hi < 1 := hmem
    exact (T.arc_injective i i σ ⟨h0.le.trans hσ.1, hσ.2.trans h1.le⟩ τ
      ⟨h0.le.trans hτ.1, hτ.2.trans h1.le⟩ h).2
  · have hlen : hi - lo < 1 := hmem
    obtain ⟨-, n, hn⟩ := T.circle_eq_imp h
    have h1 : (-1 : ℝ) < n := by rw [← hn]; linarith [hσ.1, hτ.2]
    have h2 : (n : ℝ) < 1 := by rw [← hn]; linarith [hσ.2, hτ.1]
    have h3 : -1 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    rw [show n = 0 by omega, Int.cast_zero] at hn
    linarith

/-- The windows of a local change consist of admitted parameters. -/
theorem Icc_subset_familyDomain {x : Fin k ⊕ Fin l} {lo hi : ℝ}
    (hmem : Sum.elim (fun _ => 0 < lo ∧ hi < 1) (fun _ => hi - lo < 1) x) :
    Icc lo hi ⊆ familyDomain x := by
  intro σ hσ
  rcases x with i | j
  · obtain ⟨h0, h1⟩ : 0 < lo ∧ hi < 1 := hmem
    exact ⟨h0.le.trans hσ.1, hσ.2.trans h1.le⟩
  · exact mem_univ σ

/-- The ends of a window do not lie in the open window. -/
theorem not_inWindow_end {x : Fin k ⊕ Fin l} {lo hi : ℝ}
    (hmem : Sum.elim (fun _ => 0 < lo ∧ hi < 1) (fun _ => hi - lo < 1) x) {τ : ℝ}
    (hτ : τ = lo ∨ τ = hi) : ¬ InWindow x lo hi τ := by
  rintro ⟨σ, hσ, h⟩
  rcases x with i | j
  · obtain rfl : σ = τ := h
    rcases hτ with rfl | rfl
    exacts [lt_irrefl _ hσ.1, lt_irrefl _ hσ.2]
  · have hlen : hi - lo < 1 := hmem
    obtain ⟨n, hn⟩ : ∃ n : ℤ, σ - τ = n := h
    have h1 : (-1 : ℝ) < n := by
      rw [← hn]; rcases hτ with rfl | rfl <;> linarith [hσ.1, hσ.2]
    have h2 : (n : ℝ) < 1 := by
      rw [← hn]; rcases hτ with rfl | rfl <;> linarith [hσ.1, hσ.2]
    have h3 : -1 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    rw [show n = 0 by omega, Int.cast_zero] at hn
    rcases hτ with rfl | rfl
    · linarith [hσ.1]
    · linarith [hσ.2]

variable {S S' : TangleB k l} {x : Fin k ⊕ Fin l} {lo hi τ₁ τ₂ : ℝ} {a b : ℝ × ℝ}

/-- Outside an open rectangle that the windows of two tangles fill, a local change does nothing. -/
theorem carrier_diff_subset (h : IsLocalChange S S' (fun _ : Fin 1 => x) (fun _ => lo) fun _ => hi)
    (hS : FillsRect S a b x lo hi) :
    S.carrier \ proj ⁻¹' openRect a b ⊆ S'.carrier \ proj ⁻¹' openRect a b := by
  rintro p ⟨hp, hpr⟩
  obtain ⟨y, τ, hτ, rfl⟩ := exists_curve_eq hp
  have e : S'.curve y τ = S.curve y τ := by
    refine h.curve_eq y τ hτ fun _ hy => ?_
    subst hy
    rintro ⟨σ, hσ, hst⟩
    exact hpr ((S.curve_eq_of_sameParam hst) ▸ hS.inner σ hσ)
  exact ⟨e ▸ curve_mem_carrier S' hτ, hpr⟩

/-- The window of a tangle that fills a rectangle is a strand across it. -/
theorem isStrandIn (hlt : lo < hi)
    (hmem : Sum.elim (fun _ => 0 < lo ∧ hi < 1) (fun _ => hi - lo < 1) x)
    (hS : FillsRect S a b x lo hi) :
    IsStrandIn a b fun t => S.curve x (lo + t * (hi - lo)) := by
  have hpos : 0 < hi - lo := sub_pos.2 hlt
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, lo + t * (hi - lo) ∈ Icc lo hi := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨?_, fun s hs t ht h => ?_, fun t ht => ?_, ?_, ?_⟩
  · have hc : Continuous (S.curve x) := (S.comp_contDiff x).continuous
    exact (hc.comp (by fun_prop)).continuousOn
  · have := injOn_window S hmem (hmaps s hs) (hmaps t ht) h
    exact mul_right_cancel₀ hpos.ne' (add_left_cancel this)
  · exact hS.inner _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · simpa using hS.lo_mem
  · simpa using hS.hi_mem

/-- The points of the strand of a window. -/
theorem image_strand (hlt : lo < hi) :
    (fun t => S.curve x (lo + t * (hi - lo))) '' Icc 0 1 = S.curve x '' Icc lo hi := by
  have hpos : 0 < hi - lo := sub_pos.2 hlt
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨(σ - lo) / (hi - lo), ⟨div_nonneg (sub_nonneg.2 hσ.1) hpos.le,
      (div_le_one hpos).2 (by linarith [hσ.2])⟩, ?_⟩
    show S.curve x (lo + (σ - lo) / (hi - lo) * (hi - lo)) = _
    rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]

/-- **A curl in a window that fills a rectangle** is a curl in the sense of the first Reidemeister
move. -/
theorem addsCurl_of_isCurlChange {positive : Bool} (h : IsCurlChange S S' x lo hi τ₁ τ₂)
    (hab : rect a b ⊆ Ioo 0 S.width ×ˢ Ioo 0 S.height) (hS : FillsRect S a b x lo hi)
    (hS' : FillsRect S' a b x lo hi)
    (hsign : S'.IsPositiveCrossing (proj (S'.curve x τ₁)) ↔ positive = true) :
    AddsCurl positive S S' := by
  have hlt : lo < hi := h.base.lt 0
  have hmem : Sum.elim (fun _ => 0 < lo ∧ hi < 1) (fun _ => hi - lo < 1) x := h.base.mem 0
  have hend : ∀ τ, τ = lo ∨ τ = hi → S'.curve x τ = S.curve x τ := fun τ hτ =>
    h.base.curve_eq x τ (Icc_subset_familyDomain hmem (by
      rcases hτ with rfl | rfl
      exacts [left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le])) fun _ _ => not_inWindow_end hmem hτ
  have h₁ : τ₁ ∈ Icc lo hi := ⟨h.lo_lt.le, (h.lt.trans h.lt_hi).le⟩
  have h₂ : τ₂ ∈ Icc lo hi := ⟨(h.lo_lt.trans h.lt).le, h.lt_hi.le⟩
  refine ⟨a, b, ⟨h.base.width_eq.symm, h.base.height_eq.symm, h.base.generic, h.base.generic', hab,
      ⟨_, hS.inner ((lo + hi) / 2) ⟨by linarith, by linarith⟩⟩,
      (carrier_diff_subset h.base hS).antisymm (carrier_diff_subset h.base.symm hS')⟩,
    fun t => S.curve x (lo + t * (hi - lo)), fun t => S'.curve x (lo + t * (hi - lo)),
    isStrandIn hlt hmem hS, isStrandIn hlt hmem hS', ?_, ?_, ?_, ?_, ?_,
    proj (S'.curve x τ₁), ?_, hsign⟩
  · simpa using (hend lo (Or.inl rfl)).symm
  · simpa using (hend hi (Or.inr rfl)).symm
  · rw [image_strand hlt, hS.carrier_inter]
  · rw [image_strand hlt, hS'.carrier_inter]
  · rw [Set.disjoint_left]
    rintro c ⟨p, hp, q, hq, hne, hpc, hqc⟩ hc
    obtain ⟨σ, hσ, rfl⟩ := hS.carrier_inter.subset ⟨hp, by rwa [mem_preimage, hpc]⟩
    obtain ⟨τ, hτ, rfl⟩ := hS.carrier_inter.subset ⟨hq, by rwa [mem_preimage, hqc]⟩
    exact hne (congrArg _ (h.injOn hσ hτ (hpc.trans hqc.symm)))
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, ?_⟩)
    · rintro c ⟨⟨p, hp, q, hq, hne, hpc, hqc⟩, hc⟩
      obtain ⟨σ, hσ, rfl⟩ := hS'.carrier_inter.subset ⟨hp, by rwa [mem_preimage, hpc]⟩
      obtain ⟨τ, hτ, rfl⟩ := hS'.carrier_inter.subset ⟨hq, by rwa [mem_preimage, hqc]⟩
      rcases lt_trichotomy σ τ with hlt' | heq | hlt'
      · rw [← hpc, (h.unique σ hσ τ hτ hlt' (hpc.trans hqc.symm)).1]
        rfl
      · exact absurd (congrArg _ heq) hne
      · rw [← hqc, (h.unique τ hτ σ hσ hlt' (hqc.trans hpc.symm)).1]
        rfl
    · exact ⟨_, curve_mem_carrier S' (Icc_subset_familyDomain hmem h₁), _,
        curve_mem_carrier S' (Icc_subset_familyDomain hmem h₂),
        fun e => h.lt.ne (injOn_window S' hmem h₁ h₂ e), rfl, h.proj_eq.symm⟩
    · exact (hS'.carrier_inter.superset ⟨τ₁, h₁, rfl⟩).2

/-! ### Windows of a curl move -/

/-- On a piece of a tangle with at most one crossing over a rectangle at most one pair of
parameters gives points over one point of the plane. -/
theorem pair_unique {T : TangleB k l} (hG : T.HasGenericProjection) {α : ℝ → ℝ × ℝ × ℝ}
    {D : Set ℝ} (hα : InjOn α D) (hT : MapsTo α D (T.carrier ∩ proj ⁻¹' rect a b))
    (hc : (T.crossings ∩ rect a b).Subsingleton) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ D) (hu₂ : u₂ ∈ D)
    (hlt : u₁ < u₂) (hp : proj (α u₁) = proj (α u₂)) :
    ∀ s ∈ D, ∀ s' ∈ D, s < s' → proj (α s) = proj (α s') → s = u₁ ∧ s' = u₂ := by
  have hcross : ∀ s ∈ D, ∀ s' ∈ D, s < s' → proj (α s) = proj (α s') →
      proj (α s) ∈ T.crossings ∩ rect a b := fun s hs s' hs' hlt h =>
    ⟨⟨α s, (hT hs).1, α s', (hT hs').1, fun e => hlt.ne (hα hs hs' e), rfl, h.symm⟩, (hT hs).2⟩
  intro s hs s' hs' hss hpr
  have hsx : proj (α s) = proj (α u₁) :=
    hc (hcross s hs s' hs' hss hpr) (hcross u₁ hu₁ u₂ hu₂ hlt hp)
  have key : ∀ t ∈ D, proj (α t) = proj (α u₁) → t = u₁ ∨ t = u₂ := by
    intro t ht htx
    rcases hG.2.2 (α t) (hT ht).1 (α u₁) (hT hu₁).1 (α u₂) (hT hu₂).1 htx hp with h | h | h
    · exact Or.inl (hα ht hu₁ h)
    · exact absurd (hα hu₁ hu₂ h) hlt.ne
    · exact Or.inr (hα ht hu₂ h)
  rcases key s hs hsx with rfl | rfl <;> rcases key s' hs' (hpr ▸ hsx) with rfl | rfl
  · exact absurd hss (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd hss (not_lt.2 hlt.le)
  · exact absurd hss (lt_irrefl _)

/-- The one strand of a tangle over a rectangle, with at most one crossing, is a window of a
component, if the closed components do not start over the rectangle. -/
theorem exists_window {T : TangleB k l} (hG : T.HasGenericProjection)
    (hab : rect a b ⊆ Ioo 0 T.width ×ˢ Ioo 0 T.height) {α : ℝ → ℝ × ℝ × ℝ}
    (hα : IsStrandIn a b α) (hT : T.carrier ∩ proj ⁻¹' rect a b = α '' Icc 0 1)
    (hc : (T.crossings ∩ rect a b).Subsingleton) (hb : ∀ i, proj (T.circle i 0) ∉ rect a b) :
    ∃ (x : Fin k ⊕ Fin l) (lo hi : ℝ),
      IsWindowing T (rect a b) (fun _ : Fin 1 => x) (fun _ => lo) (fun _ => hi) ∧
        ((T.comp x lo = α 0 ∧ T.comp x hi = α 1) ∨ (T.comp x lo = α 1 ∧ T.comp x hi = α 0)) := by
  obtain ⟨ε, hε, hord⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      proj (α s) = proj (α s') → α s ≠ α s' → ((α s).2.1 < (α s').2.1 ↔ ε * s < ε * s') := by
    by_cases h : ∃ u₁ ∈ Icc (0 : ℝ) 1, ∃ u₂ ∈ Icc (0 : ℝ) 1, u₁ < u₂ ∧ proj (α u₁) = proj (α u₂)
    · obtain ⟨u₁, hu₁, u₂, hu₂, hlt, hp⟩ := h
      have hpair := pair_unique hG hα.2.1 (fun s hs => hT.superset (mem_image_of_mem α hs)) hc
        hu₁ hu₂ hlt hp
      have hdepth : (α u₁).2.1 ≠ (α u₂).2.1 := fun h =>
        hlt.ne (hα.2.1 hu₁ hu₂ (eq_of_proj_eq_of_depth_eq hp h))
      refine ⟨if (α u₁).2.1 < (α u₂).2.1 then 1 else -1, by split_ifs <;> simp,
        fun s hs s' hs' hpr hne => ?_⟩
      rcases lt_trichotomy s s' with hss | rfl | hss
      · obtain ⟨rfl, rfl⟩ := hpair s hs s' hs' hss hpr
        split_ifs with hd
        · simpa [hd] using hlt
        · simp only [hd, false_iff, not_lt]
          linarith
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := hpair s' hs' s hs hss hpr.symm
        split_ifs with hd
        · simp only [one_mul, not_lt.2 hd.le, not_lt.2 hlt.le]
        · have hd' : (α s).2.1 < (α s').2.1 := lt_of_le_of_ne (not_lt.1 hd) (Ne.symm hdepth)
          simp only [hd', true_iff]
          linarith
    · refine ⟨1, Or.inl rfl, fun s hs s' hs' hpr hne => ?_⟩
      rcases lt_trichotomy s s' with hss | rfl | hss
      · exact absurd ⟨s, hs, s', hs', hss, hpr⟩ h
      · exact absurd rfl hne
      · exact absurd ⟨s', hs', s, hs, hss, hpr.symm⟩ h
  obtain ⟨κ, t₀, t₁, e, hW, hends, -⟩ := exists_isWindowing (k := 1) hab (α := fun _ => α)
    (fun _ => hα.1) (fun _ => hα.2.1) (by rw [hT, iUnion_const])
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hb (fun _ => 0) (fun _ => ε) (fun _ => hε)
    (fun i j s hs s' hs' hpr hne => by
      rw [hord s hs s' hs' hpr hne]
      simp [Subsingleton.elim i j])
  have hκ : (fun _ : Fin 1 => κ 0) = κ := funext fun j => congrArg κ (Subsingleton.elim _ _)
  have ht₀ : (fun _ : Fin 1 => t₀ 0) = t₀ := funext fun j => congrArg t₀ (Subsingleton.elim _ _)
  have ht₁ : (fun _ : Fin 1 => t₁ 0) = t₁ := funext fun j => congrArg t₁ (Subsingleton.elim _ _)
  refine ⟨κ 0, t₀ 0, t₁ 0, ?_, (hends 0).imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩⟩
  rwa [hκ, ht₀, ht₁]

/-- The window of a tangle that consists of one strand over a rectangle fills the rectangle. -/
theorem fillsRect_of_isWindowing {T : TangleB k l} {α : ℝ → ℝ × ℝ × ℝ} (hα : IsStrandIn a b α)
    (hT : T.carrier ∩ proj ⁻¹' rect a b = α '' Icc 0 1)
    (hW : IsWindowing T (rect a b) (fun _ : Fin 1 => x) (fun _ => lo) fun _ => hi)
    (hends : (T.comp x lo = α 0 ∧ T.comp x hi = α 1) ∨ (T.comp x lo = α 1 ∧ T.comp x hi = α 0)) :
    FillsRect T a b x lo hi := by
  have hsub : Icc lo hi ⊆ Ioo 0 1 := hW.Icc_subset 0
  have hlt : lo < hi := hW.lt 0
  refine ⟨fun σ hσ => ?_, ?_, ?_, ?_⟩
  · have hσ' := Ioo_subset_Icc_self hσ
    obtain ⟨t, ht, e⟩ := hT.subset ⟨T.mem_carrier_iff_comp.2
      ⟨x, σ, Ioo_subset_Icc_self (hsub hσ'), rfl⟩, hW.proj_mem 0 hσ'⟩
    have hne : ∀ τ, τ = lo ∨ τ = hi → T.comp x τ ≠ T.comp x σ := by
      intro τ hτ h
      have hτ' : τ ∈ Icc lo hi := by
        rcases hτ with rfl | rfl
        exacts [left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]
      have := (T.comp_injective (hsub hτ') (Ioo_subset_Icc_self (hsub hσ')) h).2
      rcases hτ with rfl | rfl
      exacts [hσ.1.ne this, hσ.2.ne' this]
    have h0 : t ≠ 0 := by
      rintro rfl
      rcases hends with h | h
      exacts [hne lo (Or.inl rfl) (h.1.trans e), hne hi (Or.inr rfl) (h.2.trans e)]
    have h1 : t ≠ 1 := by
      rintro rfl
      rcases hends with h | h
      exacts [hne hi (Or.inr rfl) (h.2.trans e), hne lo (Or.inl rfl) (h.1.trans e)]
    change proj (T.comp x σ) ∈ openRect a b
    exact e ▸ hα.2.2.1 t ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩
  · change proj (T.comp x lo) ∈ rect a b \ openRect a b
    rcases hends with h | h
    exacts [h.1 ▸ hα.2.2.2.1, h.1 ▸ hα.2.2.2.2]
  · change proj (T.comp x hi) ∈ rect a b \ openRect a b
    rcases hends with h | h
    exacts [h.2 ▸ hα.2.2.2.2, h.2 ▸ hα.2.2.2.1]
  · ext p
    constructor
    · rintro ⟨hp, hpr⟩
      obtain ⟨κ, t, ht, rfl⟩ := T.mem_carrier_iff_comp.1 hp
      obtain ⟨-, rfl, h⟩ := (hW.mem_iff κ t ht).1 hpr
      exact ⟨t, h, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨T.mem_carrier_iff_comp.2 ⟨x, σ, Ioo_subset_Icc_self (hsub hσ), rfl⟩,
        hW.proj_mem 0 hσ⟩

/-- Every admitted parameter of a component gives the same point as a parameter of `[0, 1]`. -/
theorem exists_sameParam (y : Fin k ⊕ Fin l) {τ : ℝ} (hτ : τ ∈ familyDomain y) :
    ∃ t ∈ Icc (0 : ℝ) 1, SameParam y t τ := by
  rcases y with i | j
  · exact ⟨τ, hτ, rfl⟩
  · refine ⟨Int.fract τ, ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩, -⌊τ⌋, ?_⟩
    rw [Int.fract]
    push_cast
    ring

/-- **Two tangles with one window over a rectangle**, which are the same parametrised curves
outside the window and at its ends, differ by a local change in the window, if the first has no
crossing over the rectangle. -/
theorem isLocalChange_of_isWindowing {S S' : TangleB k l} (hw : S'.width = S.width)
    (hh : S'.height = S.height) (hG : S.HasGenericProjection) (hG' : S'.HasGenericProjection)
    (hW : IsWindowing S (rect a b) (fun _ : Fin 1 => x) (fun _ => lo) fun _ => hi)
    (hW' : IsWindowing S' (rect a b) (fun _ : Fin 1 => x) (fun _ => lo) fun _ => hi)
    (hS : FillsRect S a b x lo hi) (hS' : FillsRect S' a b x lo hi)
    (hcr : Disjoint S.crossings (rect a b))
    (hoff : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, (y = x → t ∉ Ioo lo hi) → S'.comp y t = S.comp y t) :
    IsLocalChange S S' (fun _ : Fin 1 => x) (fun _ => lo) fun _ => hi := by
  have hsub : Icc lo hi ⊆ Ioo 0 1 := hW.Icc_subset 0
  have hcar : ∀ R : TangleB k l,
      IsWindowing R (rect a b) (fun _ : Fin 1 => x) (fun _ => lo) (fun _ => hi) →
      ∀ y, ∀ τ ∈ familyDomain y, proj (R.curve y τ) ∈ rect a b →
        ∃ _ : Fin 1, x = y ∧ ∃ σ ∈ Icc lo hi, SameParam y σ τ := by
    intro R hR y τ hτ h
    obtain ⟨t, ht, hst⟩ := exists_sameParam y hτ
    rw [← R.curve_eq_of_sameParam hst] at h
    obtain ⟨-, rfl, h'⟩ := (hR.mem_iff y t ht).1 h
    exact ⟨0, rfl, t, h', hst⟩
  refine isLocalChange_of_windows (D := rect a b) (U := openRect a b)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hw hh hG hG' hW.lt (fun _ => ?_)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (hcar S hW) (hcar S' hW')
    (fun _ => hS.inner) (fun _ => hS'.inner) (fun _ => hS.lo_mem) (fun _ => hS.hi_mem) ?_ ?_
  · rcases x with i | j
    · exact ⟨hW.pos 0, hW.lt_one 0⟩
    · have h0 : 0 < lo := hW.pos 0
      have h1 : hi < 1 := hW.lt_one 0
      show hi - lo < 1
      linarith
  · intro y τ hτ h
    obtain ⟨t, ht, hst⟩ := exists_sameParam y hτ
    rw [← S.curve_eq_of_sameParam hst, ← S'.curve_eq_of_sameParam hst]
    rw [← S.curve_eq_of_sameParam hst] at h
    exact hoff y t ht fun hy ht' => h (by subst hy; exact hS.inner t ht')
  · intro _ _ σ σ' hσ hσ' hne hpr
    have hmem : ∀ τ, τ = lo ∨ τ = hi → S.curve x τ ∈ S.carrier ∩ proj ⁻¹' rect a b := by
      intro τ hτ
      rw [hS.carrier_inter]
      refine mem_image_of_mem _ ?_
      have hlt : lo < hi := hW.lt 0
      rcases hτ with rfl | rfl
      exacts [left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]
    exact hne (eq_of_proj_eq_of_disjoint_crossings hcr (hmem σ hσ).1 (hmem σ' hσ').1
      (hmem σ hσ).2 hpr)

/-- The closed components of a tangle can be parametrised so that they do not start over a
rectangle over which the tangle consists of one strand. -/
theorem exists_circle_notMem {T : TangleB k l} (hG : T.HasGenericProjection)
    {α : ℝ → ℝ × ℝ × ℝ} (hα : IsStrandIn a b α)
    (hT : T.carrier ∩ proj ⁻¹' rect a b = α '' Icc 0 1) :
    ∃ T₀ : TangleB k l, SameImage T₀ T ∧ T₀.HasGenericProjection ∧
      ∀ i, proj (T₀.circle i 0) ∉ rect a b := by
  have hτ : ∀ i : Fin l, ∃ τ, ∀ _ : Fin 1, T.circle i τ ∉ α '' Icc 0 1 := fun i =>
    exists_notMem_iUnion_image (T.circle_contDiff i).continuous (T.circle_periodic i)
      (fun t ht t' ht' h => (T.circle_injective i i t ht t' ht' h).2) (fun _ => hα.1)
      (fun _ => hα.2.1) fun i j hij => absurd (Subsingleton.elim i j) hij
  choose τ hτ using hτ
  obtain ⟨T₀, -, hw, hh, hc, hcar, hG₀⟩ := exists_shift_generic T hG τ
  refine ⟨T₀, ⟨hw, hh, hcar⟩, hG₀, fun i h => hτ i 0 (hT.subset ⟨?_, ?_⟩)⟩
  · exact Or.inr (mem_iUnion.2 ⟨i, mem_range_self _⟩)
  · rw [← hc i]
    exact h

/-- **The two tangles of a curl move have parametrisations that differ by a curl in a window**, and
the window fills the rectangle of the move. -/
theorem exists_isCurlChange_of_addsCurl {positive : Bool} {T T' : TangleB k l}
    (h : AddsCurl positive T T') :
    ∃ (S S' : TangleB k l) (a b : ℝ × ℝ) (x : Fin k ⊕ Fin l) (lo hi τ₁ τ₂ : ℝ),
      IsCurlChange S S' x lo hi τ₁ τ₂ ∧ IsCurlRect positive S S' a b x lo hi τ₁ ∧
        SameImage S T ∧ SameImage S' T' := by
  obtain ⟨p, q, ⟨hw, hh, hG, hG', hrect, -, hout⟩, α, α', hα, hα', h0, h1, hT, hT', hcr, c, hc,
    hsign⟩ := h
  obtain ⟨S, ⟨hSw, hSh, hSc⟩, hSG, hSb⟩ := exists_circle_notMem hG hα hT
  obtain ⟨R, ⟨hRw, hRh, hRc⟩, hRG, hRb⟩ := exists_circle_notMem hG' hα' hT'
  have hcrS : S.crossings = T.crossings := by simp only [crossings, hSc]
  have hcrR : R.crossings = T'.crossings := by simp only [crossings, hRc]
  have hrectS : rect p q ⊆ Ioo 0 S.width ×ˢ Ioo 0 S.height := by rwa [hSw, hSh]
  have hrectR : rect p q ⊆ Ioo 0 R.width ×ˢ Ioo 0 R.height := by rwa [hRw, hRh, ← hw, ← hh]
  have hcS : S.crossings ∩ rect p q = ∅ := by rw [hcrS]; exact hcr.inter_eq
  obtain ⟨x, lo, hi, hW, hends⟩ := exists_window hSG hrectS hα (hSc ▸ hT)
    (by rw [hcS]; exact subsingleton_empty) hSb
  obtain ⟨y, lo', hi', hW', hends'⟩ := exists_window hRG hrectR hα' (hRc ▸ hT')
    (by rw [hcrR, hc]; exact subsingleton_singleton) hRb
  -- the two tangles have the same image off the closed rectangle
  have hout' : S.carrier \ proj ⁻¹' rect p q = R.carrier \ proj ⁻¹' rect p q := by
    have hsub : proj ⁻¹' openRect p q ⊆ proj ⁻¹' rect p q :=
      preimage_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have h : ∀ A : Set (ℝ × ℝ × ℝ), A \ proj ⁻¹' rect p q =
        (A \ proj ⁻¹' openRect p q) \ proj ⁻¹' rect p q := fun A => by
      rw [sdiff_sdiff_left, sup_eq_right.2 hsub]
    rw [hSc, hRc, h, hout, ← h]
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Icc lo hi →
      S.comp x t ∈ R.carrier ∧ S.comp x t ∉ R.comp y '' Icc lo' hi' := by
    intro t ht htl
    have h2 : S.comp x t ∈ R.carrier \ proj ⁻¹' rect p q := by
      rw [← hout']
      exact ⟨S.mem_carrier_iff_comp.2 ⟨x, t, Ioo_subset_Icc_self ht, rfl⟩,
        hW.proj_notMem (Ioo_subset_Icc_self ht) fun _ _ => htl⟩
    refine ⟨h2.1, ?_⟩
    rintro ⟨s, hs, hs'⟩
    exact h2.2 (hs' ▸ hW'.proj_mem 0 hs)
  have hl : ∀ᶠ t in 𝓝[<] lo, S.comp x t ∈ R.carrier ∧ S.comp x t ∉ R.comp y '' Icc lo' hi' := by
    filter_upwards [hW.eventually_left 0] with t ht using key t ht.1 (ht.2 0 rfl)
  have hr : ∀ᶠ t in 𝓝[>] hi, S.comp x t ∈ R.carrier ∧ S.comp x t ∉ R.comp y '' Icc lo' hi' := by
    filter_upwards [hW.eventually_right 0] with t ht using key t ht.1 (ht.2 0 rfl)
  -- a change of parameter between the two windows
  obtain ⟨φ, hφ, hφ', hφl, hφr⟩ : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (((∀ t, 0 < deriv φ t) ∧ φ lo = lo' ∧ φ hi = hi') ∨
        ((∀ t, deriv φ t < 0) ∧ φ lo = hi' ∧ φ hi = lo')) ∧
      (∀ᶠ t in 𝓝[≤] lo, R.comp y (φ t) = S.comp x t) ∧
      ∀ᶠ t in 𝓝[≥] hi, R.comp y (φ t) = S.comp x t := by
    have hpos := exists_gluing_pos (hW.pos 0) (hW.lt 0) (hW.lt_one 0) (hW'.pos 0) (hW'.lt 0)
      (hW'.lt_one 0) hl hr
    have hneg := exists_gluing_neg (hW.pos 0) (hW.lt 0) (hW.lt_one 0) (hW'.pos 0) (hW'.lt 0)
      (hW'.lt_one 0) hl hr
    rcases hends with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hends' with ⟨b0, b1⟩ | ⟨b0, b1⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hpos (by rw [a0, b0, h0]) (by rw [a1, b1, h1])
      exact ⟨φ, c1, Or.inl ⟨c2, c3, c4⟩, c5⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hneg (by rw [a0, b1, h0]) (by rw [a1, b0, h1])
      exact ⟨φ, c1, Or.inr ⟨c2, c3, c4⟩, c5⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hneg (by rw [a0, b1, h1]) (by rw [a1, b0, h0])
      exact ⟨φ, c1, Or.inr ⟨c2, c3, c4⟩, c5⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hpos (by rw [a0, b0, h1]) (by rw [a1, b1, h0])
      exact ⟨φ, c1, Or.inl ⟨c2, c3, c4⟩, c5⟩
  have hSRw : S.width = R.width := by rw [hSw, hRw, hw]
  have hSRh : S.height = R.height := by rw [hSh, hRh, hh]
  obtain ⟨S', hSw', hSh', hSc', hon, hoff⟩ := exists_windowSurgery hSRw hSRh hW hW' hout'
    (φ := fun _ => φ) (fun _ => hφ) (fun _ => hφ') (fun _ => hφl) fun _ => hφr
  have hlt : lo < hi := hW.lt 0
  have hSG' : S'.HasGenericProjection :=
    hasGenericProjection_of_carrier_eq (hSRw ▸ hSw'.symm) (hSRh ▸ hSh'.symm) hSc'.symm hRG
  have hon' : ∀ t ∈ Icc lo hi, S'.comp x t = R.comp y (φ t) := fun t ht =>
    (hon 0 t ht).self_of_nhds
  have hlo : S'.comp x lo = S.comp x lo :=
    (hon' lo (left_mem_Icc.2 hlt.le)).trans (hφl.self_of_nhdsWithin self_mem_Iic)
  have hhi : S'.comp x hi = S.comp x hi :=
    (hon' hi (right_mem_Icc.2 hlt.le)).trans (hφr.self_of_nhdsWithin self_mem_Ici)
  -- the window of the new tangle
  have hWS' : IsWindowing S' (rect p q) (fun _ : Fin 1 => x) (fun _ => lo) fun _ => hi := by
    refine ⟨hW.pos, hW.lt, hW.lt_one, fun z t ht => ⟨fun h => ?_, ?_⟩, hW.disjoint⟩
    · by_contra hn
      have hn' : ∀ _ : Fin 1, z = x → t ∉ Icc lo hi := fun j hz ht' => hn ⟨j, hz, ht'⟩
      rw [hoff z t ht hn'] at h
      exact hW.proj_notMem ht hn' h
    · rintro ⟨-, rfl, ht'⟩
      rw [hon' t ht']
      exact hW'.proj_mem 0 ((injective_and_surjOn_of_deriv hφ hlt.le hφ').2.1 ht')
  have hFS : FillsRect S p q x lo hi := fillsRect_of_isWindowing hα (hSc ▸ hT) hW hends
  have hFS' : FillsRect S' p q x lo hi :=
    fillsRect_of_isWindowing hα' (hSc' ▸ hRc ▸ hT') hWS' (by rwa [hlo, hhi, ← h0, ← h1])
  have hbase : IsLocalChange S S' (fun _ : Fin 1 => x) (fun _ => lo) fun _ => hi := by
    refine isLocalChange_of_isWindowing hSw' hSh' hSG hSG' hW hWS' hFS hFS' (hcrS ▸ hcr)
      fun z t ht hz => ?_
    by_cases h : z = x ∧ t ∈ Icc lo hi
    · obtain ⟨rfl, ht'⟩ := h
      rcases eq_or_lt_of_le ht'.1 with rfl | h1
      · exact hlo
      · rcases eq_or_lt_of_le ht'.2 with rfl | h2
        · exact hhi
        · exact absurd ⟨h1, h2⟩ (hz rfl)
    · exact hoff z t ht fun _ hz' ht' => h ⟨hz', ht'⟩
  -- no double point of the first tangle, one of the second
  have hinj : InjOn (fun τ => proj (S.curve x τ)) (Icc lo hi) := fun σ hσ τ hτ h => by
    have hσ' := hFS.carrier_inter.superset ⟨σ, hσ, rfl⟩
    exact injOn_window S (hbase.mem 0) hσ hτ (eq_of_proj_eq_of_disjoint_crossings (hcrS ▸ hcr)
      hσ'.1 (hFS.carrier_inter.superset ⟨τ, hτ, rfl⟩).1 hσ'.2 h)
  have hcS' : S'.crossings ∩ rect p q = {c} := by
    rw [← hc, ← hcrR]
    simp only [crossings, hSc']
  obtain ⟨τ₁, h₁, τ₂, h₂, hlt', hp₁, hp₂⟩ : ∃ τ₁ ∈ Icc lo hi, ∃ τ₂ ∈ Icc lo hi, τ₁ < τ₂ ∧
      proj (S'.curve x τ₁) = c ∧ proj (S'.curve x τ₂) = c := by
    obtain ⟨⟨u, hu, v, hv, hne, hpu, hpv⟩, hcr'⟩ : c ∈ S'.crossings ∩ rect p q := by
      rw [hcS']
      exact mem_singleton c
    obtain ⟨σ, hσ, rfl⟩ := hFS'.carrier_inter.subset ⟨hu, by rwa [mem_preimage, hpu]⟩
    obtain ⟨τ, hτ, rfl⟩ := hFS'.carrier_inter.subset ⟨hv, by rwa [mem_preimage, hpv]⟩
    rcases lt_trichotomy σ τ with h | rfl | h
    · exact ⟨σ, hσ, τ, hτ, h, hpu, hpv⟩
    · exact absurd rfl hne
    · exact ⟨τ, hτ, σ, hσ, h, hpv, hpu⟩
  have hne : proj (S'.curve x lo) ≠ proj (S'.curve x hi) := by
    change proj (S'.comp x lo) ≠ proj (S'.comp x hi)
    rw [hlo, hhi]
    exact fun h => hlt.ne (hinj (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) h)
  have hp : proj (S'.curve x τ₁) = proj (S'.curve x τ₂) := hp₁.trans hp₂.symm
  have hlo₁ : lo < τ₁ := by
    refine lt_of_le_of_ne h₁.1 ?_
    rintro rfl
    rcases eq_or_lt_of_le h₂.2 with rfl | h
    · exact hne hp
    · exact hFS'.lo_mem.2 (hp ▸ hFS'.inner τ₂ ⟨hlt', h⟩)
  have hhi₂ : τ₂ < hi := by
    refine lt_of_le_of_ne h₂.2 ?_
    rintro rfl
    exact hFS'.hi_mem.2 (hp ▸ hFS'.inner τ₁ ⟨hlo₁, hlt'⟩)
  refine ⟨S, S', p, q, x, lo, hi, τ₁, τ₂, ⟨hbase, hinj, hlo₁, hlt', hhi₂, hp,
      pair_unique hSG' (injOn_window S' (hbase.mem 0))
        (fun σ hσ => hFS'.carrier_inter.superset ⟨σ, hσ, rfl⟩) (hcS' ▸ subsingleton_singleton)
        h₁ h₂ hlt' hp⟩, ⟨hrectS, hFS, hFS', ?_⟩, ⟨hSw, hSh, hSc⟩, hSw'.trans (hSRw.trans hRw),
    hSh'.trans (hSRh.trans hRh), hSc'.trans hRc⟩
  rw [hp₁, ← hsign, isPositiveCrossing_of_carrier_eq (hSw'.trans (hSRw.trans hRw))
    (hSh'.trans (hSRh.trans hRh)) (hSc'.trans hRc) (isPreconnected_Icc.image α' hα'.1)
    (by rw [← hT', hSc', hRc]; exact inter_subset_left) fun u hu hpu => ?_]
  rw [← hT']
  refine ⟨hRc ▸ hSc' ▸ hu, ?_⟩
  rw [mem_preimage, hpu]
  have : c ∈ T'.crossings ∩ rect p q := hc ▸ mem_singleton c
  exact this.2

/-- Whether one tangle is another one with a curl depends only on the images of the two tangles. -/
theorem addsCurl_congr {positive : Bool} {T T' : TangleB k l} (hT : SameImage S T)
    (hT' : SameImage S' T') (h : AddsCurl positive S S') : AddsCurl positive T T' := by
  obtain ⟨hw, hh, hc⟩ := hT
  obtain ⟨hw', hh', hc'⟩ := hT'
  obtain ⟨a, b, ⟨h1, h2, hG, hG', hab, hne, hout⟩, α, α', hα, hα', h0, h1', hS, hS', hcr, c, hx,
    hsign⟩ := h
  refine ⟨a, b, ⟨by rw [← hw, ← hw', h1], by rw [← hh, ← hh', h2],
    hasGenericProjection_of_carrier_eq hw hh hc hG,
    hasGenericProjection_of_carrier_eq hw' hh' hc' hG', by rwa [← hw, ← hh], hne,
    by rwa [← hc, ← hc']⟩, α, α', hα, hα', h0, h1', hc ▸ hS, hc' ▸ hS', ?_, c, ?_, ?_⟩
  · rwa [crossings, ← hc]
  · rwa [crossings, ← hc']
  · rw [← hsign, isPositiveCrossing_of_carrier_eq hw' hh' hc' (isPreconnected_Icc.image α' hα'.1)
      (hS' ▸ inter_subset_left) fun p hp hpx => ?_]
    have h : c ∈ S'.crossings ∩ rect a b := hx ▸ mem_singleton c
    exact hS'.subset ⟨hp, by rw [mem_preimage, hpx]; exact h.2⟩

/-- **The first Reidemeister move and curls in windows.**  Two tangles are related by a curl move
exactly when their images, in one order or the other, have parametrisations of which the second is
the first with a curl, in a window that fills a rectangle, the crossing of the curl having the
prescribed sign. -/
theorem isCurlMove_iff_exists_isCurlChange {positive : Bool} {T T' : TangleB k l} :
    IsCurlMove positive T T' ↔ ∃ (S S' : TangleB k l) (a b : ℝ × ℝ) (x : Fin k ⊕ Fin l)
      (lo hi τ₁ τ₂ : ℝ), IsCurlChange S S' x lo hi τ₁ τ₂ ∧
        IsCurlRect positive S S' a b x lo hi τ₁ ∧
          (SameImage S T ∧ SameImage S' T' ∨ SameImage S T' ∧ SameImage S' T) := by
  constructor
  · rintro (h | h)
    · obtain ⟨S, S', a, b, x, lo, hi, τ₁, τ₂, h, hr, hS⟩ := exists_isCurlChange_of_addsCurl h
      exact ⟨S, S', a, b, x, lo, hi, τ₁, τ₂, h, hr, Or.inl hS⟩
    · obtain ⟨S, S', a, b, x, lo, hi, τ₁, τ₂, h, hr, hS⟩ := exists_isCurlChange_of_addsCurl h
      exact ⟨S, S', a, b, x, lo, hi, τ₁, τ₂, h, hr, Or.inr hS⟩
  · rintro ⟨S, S', a, b, x, lo, hi, τ₁, τ₂, h, ⟨hab, hS, hS', hs⟩, ⟨hT, hT'⟩ | ⟨hT, hT'⟩⟩
    · exact Or.inl (addsCurl_congr hT hT' (addsCurl_of_isCurlChange h hab hS hS' hs))
    · exact Or.inr (addsCurl_congr hT hT' (addsCurl_of_isCurlChange h hab hS hS' hs))

end Published3.Links.CurlChange
