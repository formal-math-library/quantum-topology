/-
An annulus cut along circles round its hole is a family of annuli.
-/
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.InnermostCurve
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.AnnulusCut

/-!
# Annuli cut along circles

Disjoint circles round the hole of an annulus are nested, as are the rims with them.  The annulus
theorem identifies the region between two successive ones with a standard annulus.

## Main results

* `Manifold3.Hyperbolisation.exists_nested_order`: disjoint curves round a point are nested.
* `Manifold3.Hyperbolisation.exists_circles_model`: the model.

This file contains auxiliary lemmas only.
-/

open Set Metric Function Topology
open Jordan (inside outside cell IsJordanCurve)
open Canon (continuousOn_invFunOn)

noncomputable section

namespace Manifold3.Hyperbolisation

/-- **Disjoint curves round a point are nested.** -/
theorem exists_nested_order {ι : Type} [Fintype ι] {J : ι → Set ℂ}
    (hJ : ∀ i, IsJordanCurve (J i)) (h0 : ∀ i, (0 : ℂ) ∈ inside (J i))
    (hd : Pairwise fun i j => Disjoint (J i) (J j)) {n : ℕ} (hn : Fintype.card ι = n) :
    ∃ ord : Fin n ≃ ι, ∀ j k, j < k → cell (J (ord j)) ⊆ inside (J (ord k)) := by
  classical
  have hnest : ∀ i j, i ≠ j → J i ⊆ inside (J j) → cell (J i) ⊆ inside (J j) := fun i j hij h => by
    obtain ⟨x, hx⟩ := (hJ i).nonempty
    exact (hJ j).cell_subset_inside_of_mem (hJ i) (hd hij) hx (Or.inl (h hx))
  have htot : ∀ i j, i ≠ j → J i ⊆ inside (J j) ∨ J j ⊆ inside (J i) := fun i j hij => by
    rcases Jordan.subset_inside_or_subset_outside (hJ i).isPreconnected (hd hij) with h | h
    · exact Or.inl h
    rcases Jordan.subset_inside_or_subset_outside (hJ j).isPreconnected (hd hij.symm) with h' | h'
    · exact Or.inr h'
    exact absurd ((hJ i).cell_subset_outside h h' (Or.inl (h0 i)))
      (disjoint_left.1 (Jordan.disjoint_inside_outside _) (h0 j))
  have hirr : ∀ i, ¬ J i ⊆ inside (J i) := fun i h => by
    obtain ⟨x, hx⟩ := (hJ i).nonempty
    exact (h hx).1 hx
  have htrans : ∀ i j k, J i ⊆ inside (J j) → J j ⊆ inside (J k) → J i ⊆ inside (J k) := by
    intro i j k hij hjk
    rcases eq_or_ne j k with rfl | hne
    · exact hij
    · exact hij.trans ((Jordan.inside_subset_cell _).trans (hnest j k hne hjk))
  set rank : ι → ℕ := fun i => (Finset.univ.filter fun k => J k ⊆ inside (J i)).card
  have hrank : ∀ i j, J i ⊆ inside (J j) → rank i < rank j := fun i j h => by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun k hk => ?_, fun he => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact htrans k i j hk h
    · have hi : i ∈ Finset.univ.filter fun k => J k ⊆ inside (J j) := by simpa using h
      rw [← he] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hirr i hi
  have hinj : Injective rank := fun i j h => by
    by_contra hij
    rcases htot i j hij with h' | h'
    exacts [(hrank i j h').ne h, (hrank j i h').ne h.symm]
  let _ : LinearOrder ι := LinearOrder.lift' rank hinj
  obtain ⟨ord⟩ : Nonempty (Fin n ≃o ι) := ⟨monoEquivOfFin ι hn⟩
  refine ⟨ord.toEquiv, fun j k hjk => hnest _ _ (ord.strictMono hjk).ne ?_⟩
  refine (htot _ _ (ord.strictMono hjk).ne).resolve_right fun h => ?_
  exact lt_asymm (hrank _ _ h) (show rank (ord j) < rank (ord k) from ord.strictMono hjk)

/-- The region between two curves. -/
private def between (J J' : Set ℂ) : Set ℂ := cell J' \ inside J

/-- The circle of a radius. -/
private def roundCircle (r : ℝ) : C(Circle, ℂ) where
  toFun u := (r : ℂ) * u
  continuous_toFun := by fun_prop

/-- **The model of an annulus cut along circles round its hole.** -/
theorem exists_circles_model {ι : Type} [Finite ι] {γ : ι → C(Circle, roundAnnulus)}
    (hinj : ∀ i, Injective (γ i)) (hin : ∀ i u, 1 < ‖(γ i u : ℂ)‖ ∧ ‖(γ i u : ℂ)‖ < 2)
    (h0 : ∀ i, (0 : ℂ) ∈ inside (range fun u => (γ i u : ℂ)))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    ∃ (n : ℕ) (f : (Σ _ : Fin n, Circle × Icc (-1 : ℝ) 1) → roundAnnulus),
      IsCutMap f (⋃ i, range (γ i)) ∧
      (∀ z, (‖(f z : ℂ)‖ = 1 ∨ ‖(f z : ℂ)‖ = 2 ∨ f z ∈ ⋃ i, range (γ i)) ↔
        |(z.2.2 : ℝ)| = 1) ∧
      ∀ k, (∀ u, (f ⟨k, u, ⟨-1, by norm_num⟩⟩ : ℂ) = u) ∨
        ∃ i, ∀ u, f ⟨k, u, ⟨-1, by norm_num⟩⟩ = γ i u := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let Γ : Option (Option ι) → C(Circle, ℂ) := fun k =>
    k.elim (roundCircle 1) fun k => k.elim (roundCircle 2) fun i =>
      ⟨fun u => (γ i u : ℂ), continuous_subtype_val.comp (γ i).continuous⟩
  have hΓi : ∀ k, Injective (Γ k) := by
    rintro (_ | _ | i) u v h
    · exact Circle.coe_injective (by simpa [Γ, roundCircle] using h)
    · exact Circle.coe_injective (by simpa [Γ, roundCircle] using h)
    · exact hinj i (Subtype.ext h)
  have hJ : ∀ k, IsJordanCurve (range (Γ k)) := fun k => ⟨_, (Γ k).continuous, hΓi k, rfl⟩
  have hS : ∀ r : ℝ, 0 < r → range (roundCircle r) = sphere (0 : ℂ) r := fun r hr =>
    Jordan.range_ofReal_mul_circle hr
  have hS₁ : range (Γ none) = sphere (0 : ℂ) 1 := hS 1 one_pos
  have hS₂ : range (Γ (some none)) = sphere (0 : ℂ) 2 := hS 2 two_pos
  have hzero : ∀ k, (0 : ℂ) ∈ inside (range (Γ k)) := by
    rintro (_ | _ | i)
    · rw [hS₁, Jordan.inside_sphere one_pos]; exact mem_ball_self one_pos
    · rw [hS₂, Jordan.inside_sphere two_pos]; exact mem_ball_self two_pos
    · exact h0 i
  have hmid : ∀ i z, z ∈ range (Γ (some (some i))) → 1 < ‖z‖ ∧ ‖z‖ < 2 := by
    rintro i _ ⟨u, rfl⟩; exact hin i u
  have hdis : Pairwise fun j k => Disjoint (range (Γ j)) (range (Γ k)) := by
    rintro (_ | _ | i) (_ | _ | j) hne <;> rw [disjoint_left] <;> intro z hz hz'
    · exact hne rfl
    · rw [hS₁, mem_sphere_zero_iff_norm] at hz
      rw [hS₂, mem_sphere_zero_iff_norm] at hz'
      linarith
    · rw [hS₁, mem_sphere_zero_iff_norm] at hz
      linarith [(hmid j z hz').1]
    · rw [hS₂, mem_sphere_zero_iff_norm] at hz
      rw [hS₁, mem_sphere_zero_iff_norm] at hz'
      linarith
    · exact hne rfl
    · rw [hS₂, mem_sphere_zero_iff_norm] at hz
      linarith [(hmid j z hz').2]
    · rw [hS₁, mem_sphere_zero_iff_norm] at hz'
      linarith [(hmid i z hz).1]
    · rw [hS₂, mem_sphere_zero_iff_norm] at hz'
      linarith [(hmid i z hz).2]
    · obtain ⟨u, rfl⟩ := hz
      obtain ⟨v, hv⟩ := hz'
      exact disjoint_left.1 (hd fun e => hne (by rw [e])) (mem_range_self u)
        ⟨v, Subtype.ext hv⟩
  set n := Fintype.card ι
  obtain ⟨ord, hord⟩ := exists_nested_order hJ hzero hdis (n := n + 2) (by simp [n])
  set D : Fin (n + 2) → Set ℂ := fun k => range (Γ (ord k))
  have hDd : ∀ j k, j < k → Disjoint (D j) (D k) := fun j k h => hdis (ord.injective.ne h.ne)
  -- the rims come first and last
  have hfirst : ord 0 = none := by
    by_contra hne
    obtain ⟨k, hk⟩ := ord.surjective none
    have hk0 : (0 : Fin (n + 2)) < k := Fin.pos_iff_ne_zero.2 fun e => hne (e ▸ hk)
    have hsub := (Jordan.subset_cell _).trans (hord 0 k hk0)
    rw [hk, hS₁, Jordan.inside_sphere one_pos] at hsub
    obtain ⟨x, hx⟩ := (hJ (ord 0)).nonempty
    have hx1 := mem_ball_zero_iff.1 (hsub hx)
    rcases e : ord 0 with _ | _ | i
    · exact hne e
    · rw [e, hS₂, mem_sphere_zero_iff_norm] at hx; linarith
    · rw [e] at hx; linarith [(hmid i x hx).1]
  have hlast : ord (Fin.last _) = some none := by
    by_contra hne
    obtain ⟨k, hk⟩ := ord.surjective (some none)
    have hkl : k < Fin.last _ := Fin.lt_last_iff_ne_last.2 fun e => hne (e ▸ hk)
    have hsub := hord k _ hkl
    rw [hk] at hsub
    rcases e : ord (Fin.last (n + 1)) with _ | _ | i
    · rw [e, hS₁, Jordan.inside_sphere one_pos] at hsub
      have := hsub (Jordan.subset_cell _ (hS₂.ge (show (2 : ℂ) ∈ sphere (0 : ℂ) 2 by simp)))
      rw [mem_ball_zero_iff, Complex.norm_ofNat] at this
      norm_num at this
    · exact hne e
    · obtain ⟨x, hx⟩ := (hJ (some (some i))).nonempty
      have h2 : x ∈ inside (range (Γ (some none))) := by
        rw [hS₂, Jordan.inside_sphere two_pos, mem_ball_zero_iff]
        exact (hmid i x hx).2
      rw [e] at hsub
      exact (hsub (Or.inl h2)).1 hx
  have hD0 : D 0 = sphere (0 : ℂ) 1 := by simp only [D, hfirst, hS₁]
  have hDl : D (Fin.last _) = sphere (0 : ℂ) 2 := by simp only [D, hlast, hS₂]
  have hle : ∀ j k, j ≤ k → cell (D j) ⊆ cell (D k) := fun j k h => by
    rcases h.eq_or_lt with rfl | h
    exacts [Subset.rfl, (hord j k h).trans (Jordan.inside_subset_cell _)]
  have hDE : ∀ k c : Fin (n + 2), ∀ z ∈ D c, z ∈ cell (D k) → c ≤ k := fun k c z hz hk =>
    not_lt.1 fun h => (hord k c h hk).1 hz
  -- the regions
  let E : Fin (n + 1) → Set ℂ := fun k => between (D k.castSucc) (D k.succ)
  have hEA : ∀ k, E k ⊆ roundAnnulus := fun k z hz => by
    have h2 := hle k.succ (Fin.last _) (Fin.le_last _) hz.1
    rw [hDl, cell, Jordan.inside_sphere two_pos, ball_union_sphere] at h2
    refine ⟨h2, fun h1 => hz.2 ?_⟩
    have hb : z ∈ inside (D 0) := by rwa [hD0, Jordan.inside_sphere one_pos]
    rcases (Fin.zero_le k.castSucc).eq_or_lt with h | h
    · rwa [← h]
    · exact hord 0 _ h (Or.inl hb)
  have hED : ∀ k c, ∀ z ∈ E k, z ∈ D c → c = k.castSucc ∨ c = k.succ := fun k c z hz hc => by
    rcases lt_or_ge c k.castSucc with h | h
    · exact absurd (hord c _ h (Or.inr hc)) hz.2
    have h' := hDE k.succ c z hc hz.1
    simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h h' ⊢
    omega
  have hEE : ∀ j k, j < k → ∀ z ∈ E j, z ∈ E k → (j : ℕ) + 1 = k ∧ z ∈ D k.castSucc := by
    intro j k hjk z hj hk
    rcases (Fin.succ_le_castSucc_iff.2 hjk).eq_or_lt with h | h
    · refine ⟨by simpa [Fin.ext_iff] using h, ?_⟩
      exact (h ▸ hj.1 : z ∈ cell (D k.castSucc)).resolve_left hk.2
    · exact absurd (hord _ _ h hj.1) hk.2
  choose G hGc hGi hGim hG0 hG1 using fun k : Fin (n + 1) =>
    Jordan.exists_annulus_map_nested (Γ (ord k.castSucc)).continuous (hΓi _) (hzero _)
      (hJ (ord k.succ)) ((Jordan.subset_cell _).trans (hord _ _ Fin.castSucc_lt_succ))
  have hEc : ∀ k, IsCompact (E k) := fun k =>
    (hJ _).isCompact_cell.diff (Jordan.isOpen_inside (hJ _).isCompact.isClosed)
  let H : Fin (n + 1) → Circle × ℝ → ℂ := fun k => invFunOn (G k) (E k)
  let π' : Circle × Icc (-1 : ℝ) 1 → Circle × ℝ := fun x => (x.1, ((x.2 : ℝ) + 1) / 2)
  have hπ : ∀ k x, π' x ∈ G k '' E k := fun k x => (hGim k).ge
    ⟨trivial, by simp only [π']; linarith [x.2.2.1], by simp only [π']; linarith [x.2.2.2]⟩
  let f : (Σ _ : Fin (n + 1), Circle × Icc (-1 : ℝ) 1) → roundAnnulus := fun z =>
    ⟨H z.1 (π' z.2), hEA _ (invFunOn_mem (hπ _ _))⟩
  have hfE : ∀ k x, (f ⟨k, x⟩ : ℂ) ∈ E k ∧ G k (f ⟨k, x⟩) = π' x := fun k x =>
    ⟨invFunOn_mem (hπ k x), invFunOn_eq (hπ k x)⟩
  have honto : ∀ k, ∀ z ∈ E k, ∃ x, (f ⟨k, x⟩ : ℂ) = z := fun k z hz => by
    obtain ⟨-, h1, h2⟩ := (hGim k).le (mem_image_of_mem _ hz)
    refine ⟨((G k z).1, ⟨2 * (G k z).2 - 1, by linarith, by linarith⟩), hGi k (hfE k _).1 hz ?_⟩
    rw [(hfE k _).2]
    exact Prod.ext rfl (show (2 * (G k z).2 - 1 + 1) / 2 = _ by ring)
  have hsame : ∀ k x y, f ⟨k, x⟩ = f ⟨k, y⟩ → x = y := fun k x y h => by
    have := (hfE k x).2.symm.trans ((congrArg (fun z : roundAnnulus => G k z) h).trans (hfE k y).2)
    simp only [π', Prod.mk.injEq] at this
    exact Prod.ext this.1 (Subtype.ext (by linarith [this.2]))
  have hends : ∀ k x, ((f ⟨k, x⟩ : ℂ) ∈ D k.castSucc ∨ (f ⟨k, x⟩ : ℂ) ∈ D k.succ) ↔
      |(x.2 : ℝ)| = 1 := fun k x => by
    obtain ⟨hE, hG⟩ := hfE k x
    have hsub₀ : D k.castSucc ⊆ E k := fun z hz =>
      ⟨Or.inl (hord _ _ Fin.castSucc_lt_succ (Or.inr hz)), fun h => h.1 hz⟩
    have hsub₁ : D k.succ ⊆ E k := fun z hz => ⟨Or.inr hz, fun h =>
      (hord _ _ Fin.castSucc_lt_succ (Or.inl h)).1 hz⟩
    rw [abs_eq zero_le_one, or_comm]
    refine or_congr ?_ ?_
    · rw [← (hGi k).mem_image_iff hsub₁ hE, hG, hG1]
      exact ⟨fun h => by have := h.2; simp only [π', mem_singleton_iff] at this; linarith,
        fun h => ⟨trivial, by simp [π', h]⟩⟩
    · rw [← (hGi k).mem_image_iff hsub₀ hE, hG]
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, he⟩
        rw [hG0] at he
        have := congrArg Prod.snd he
        simp only [π'] at this
        linarith
      · intro h
        exact ⟨_, ⟨x.1, rfl⟩, (hG0 k x.1).trans (by simp [π', h])⟩
  have hR : ∀ z : roundAnnulus, z ∈ ⋃ i, range (γ i) ↔
      ∃ c, c ≠ 0 ∧ c ≠ Fin.last _ ∧ (z : ℂ) ∈ D c := fun z => by
    constructor
    · intro hz
      obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨c, hc⟩ := ord.surjective (some (some i))
      exact ⟨c, fun e => by simp [e, hfirst] at hc, fun e => by simp [e, hlast] at hc,
        u, by rw [hc]; rfl⟩
    · rintro ⟨c, h0', hl, u, hu⟩
      rcases e : ord c with _ | _ | i
      · exact absurd (ord.injective (e.trans hfirst.symm)) h0'
      · exact absurd (ord.injective (e.trans hlast.symm)) hl
      · rw [e] at hu
        exact mem_iUnion.2 ⟨i, u, Subtype.ext hu⟩
  have hlow : ∀ k u, (f ⟨k, u, ⟨-1, by norm_num⟩⟩ : ℂ) = Γ (ord k.castSucc) u := fun k u => by
    have hmem : Γ (ord k.castSucc) u ∈ E k :=
      ⟨Or.inl (hord _ _ Fin.castSucc_lt_succ (Or.inr (mem_range_self u))),
        fun h => h.1 (mem_range_self u)⟩
    refine hGi k (hfE k _).1 hmem ?_
    rw [(hfE k _).2, hG0]
    simp [π']
  refine ⟨n + 1, f, ⟨?_, fun r => ?_, fun z hz w hw h => ?_, fun r hr => ?_⟩, fun z => ?_,
    fun k => ?_⟩
  · refine continuous_sigma fun k => Continuous.subtype_mk ?_ _
    have hc : ContinuousOn (H k) (G k '' E k) := continuousOn_invFunOn (hEc k) (hGc k) (hGi k)
    exact hc.comp_continuous (show Continuous π' by fun_prop) (hπ k)
  · have hne : (Finset.univ.filter fun k => (r : ℂ) ∈ cell (D k)).Nonempty :=
      ⟨Fin.last _, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [hDl, cell, Jordan.inside_sphere two_pos, ball_union_sphere]; exact r.2.1⟩⟩
    set c := Finset.min' _ hne
    have hc : (r : ℂ) ∈ cell (D c) := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    obtain ⟨k, hk⟩ : ∃ k, (r : ℂ) ∈ E k := by
      induction hc0 : c using Fin.cases with
      | zero =>
        rw [hc0, cell] at hc
        have h1 : (r : ℂ) ∈ D 0 := hc.resolve_left fun h => r.2.2 (by
          rwa [hD0, Jordan.inside_sphere one_pos] at h)
        exact ⟨0, Or.inl (hord _ _ Fin.castSucc_lt_succ (Or.inr h1)), fun h => h.1 h1⟩
      | succ j =>
        refine ⟨j, hc0 ▸ hc, fun h => ?_⟩
        have hmem : j.castSucc ∈ Finset.univ.filter fun k => (r : ℂ) ∈ cell (D k) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl h⟩
        have hmin : c ≤ j.castSucc := Finset.min'_le _ _ hmem
        rw [hc0] at hmin
        exact absurd hmin (not_le.2 Fin.castSucc_lt_succ)
    obtain ⟨x, hx⟩ := honto k r hk
    exact ⟨⟨k, x⟩, Subtype.ext hx⟩
  · obtain ⟨j, x⟩ := z
    obtain ⟨k, y⟩ := w
    wlog hjk : j ≤ k generalizing j k x y with H
    · exact (H k y hw j x hz h.symm (le_of_not_ge hjk)).symm
    rcases hjk.eq_or_lt with rfl | hlt
    · rw [hsame j x y h]
    · obtain ⟨hs, hm⟩ := hEE j k hlt _ (hfE j x).1 (h ▸ (hfE k y).1)
      refine absurd ((hR _).2 ⟨k.castSucc, ?_, Fin.castSucc_ne_last k, hm⟩) hz
      exact Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
  · obtain ⟨c, hc0, hcl, hc⟩ := (hR r).1 hr
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hc0
    obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), k.castSucc = i.succ :=
      ⟨i.succ.castPred hcl, Fin.castSucc_castPred _ _⟩
    have hik : (i : ℕ) + 1 = k := by
      have := congrArg Fin.val hk
      simp only [Fin.val_succ, Fin.val_castSucc] at this
      omega
    have hri : (r : ℂ) ∈ E i :=
      ⟨Or.inr hc, fun h => (hord _ _ Fin.castSucc_lt_succ (Or.inl h)).1 hc⟩
    have hrk : (r : ℂ) ∈ E k :=
      ⟨Or.inl (hord _ _ (hk ▸ Fin.castSucc_lt_succ (i := k)) (Or.inr hc)),
        fun h => h.1 (hk.symm ▸ hc)⟩
    obtain ⟨x₀, hx₀⟩ := honto i r hri
    obtain ⟨x₁, hx₁⟩ := honto k r hrk
    refine ⟨⟨i, x₀⟩, ⟨k, x₁⟩, fun h => ?_, Subset.antisymm (fun w hw => ?_) ?_⟩
    · have := congrArg (fun s : Σ _ : Fin (n + 1), Circle × Icc (-1 : ℝ) 1 => (s.1 : ℕ)) h
      simp only at this
      omega
    · obtain ⟨j, y⟩ := w
      have hj : (r : ℂ) ∈ E j := hw ▸ (hfE j y).1
      rcases hED j i.succ r hj hc with h | h
      · obtain rfl : j = k := Fin.castSucc_injective _ (h.symm.trans hk.symm)
        exact Or.inr (by rw [hsame _ y x₁ (hw.trans (Subtype.ext hx₁).symm)]; rfl)
      · obtain rfl : j = i := Fin.succ_injective _ h.symm
        exact Or.inl (by rw [hsame _ y x₀ (hw.trans (Subtype.ext hx₀).symm)])
    · rintro w (rfl | rfl)
      exacts [Subtype.ext hx₀, Subtype.ext hx₁]
  · obtain ⟨k, x⟩ := z
    rw [← hends k x, hR]
    obtain ⟨hE, -⟩ := hfE k x
    constructor
    · rintro (h | h | ⟨c, -, -, h⟩)
      · exact (hED k 0 _ hE (by rw [hD0, mem_sphere_zero_iff_norm]; exact h)).elim
          (fun e => Or.inl (by rw [← e, hD0, mem_sphere_zero_iff_norm]; exact h))
          fun e => Or.inr (by rw [← e, hD0, mem_sphere_zero_iff_norm]; exact h)
      · exact (hED k (Fin.last _) _ hE (by rw [hDl, mem_sphere_zero_iff_norm]; exact h)).elim
          (fun e => Or.inl (by rw [← e, hDl, mem_sphere_zero_iff_norm]; exact h))
          fun e => Or.inr (by rw [← e, hDl, mem_sphere_zero_iff_norm]; exact h)
      · rcases hED k c _ hE h with rfl | rfl
        exacts [Or.inl h, Or.inr h]
    · have hany : ∀ c, (f ⟨k, x⟩ : ℂ) ∈ D c → ‖(f ⟨k, x⟩ : ℂ)‖ = 1 ∨ ‖(f ⟨k, x⟩ : ℂ)‖ = 2 ∨
          ∃ c, c ≠ 0 ∧ c ≠ Fin.last _ ∧ (f ⟨k, x⟩ : ℂ) ∈ D c := fun c hc => by
        rcases eq_or_ne c 0 with rfl | h₁
        · exact Or.inl (mem_sphere_zero_iff_norm.1 (hD0.le hc))
        rcases eq_or_ne c (Fin.last _) with rfl | h₂
        · exact Or.inr (Or.inl (mem_sphere_zero_iff_norm.1 (hDl.le hc)))
        exact Or.inr (Or.inr ⟨c, h₁, h₂, hc⟩)
      rintro (h | h)
      exacts [hany _ h, hany _ h]
  · rcases e : ord k.castSucc with _ | _ | i
    · exact Or.inl fun u => by rw [hlow, e]; simp [Γ, roundCircle]
    · exact absurd (ord.injective (e.trans hlast.symm)) (Fin.castSucc_ne_last k)
    · exact Or.inr ⟨i, fun u => Subtype.ext (by rw [hlow, e]; rfl)⟩

end Manifold3.Hyperbolisation
