import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Straightening

/-!
# Disjoint essential circles in the cylinder are levels

Finitely many disjoint embedded circles in a band of the cylinder, none of them null-homotopic,
are the images of levels under one shear of the band: a shear makes one of them a level, and the
others are on the two sides of it.

## Main results

* `Canon.exists_isBandShear_levels`
* `Canon.exists_strictMono_levels`
-/

noncomputable section

open Set Function Topology

namespace Canon

/-- **Levels**: disjoint essential circles in a band of the cylinder are images of levels under a
shear of the band. -/
theorem exists_isBandShear_levels {ι : Type*} {lo hi : ℝ} (hlh : lo < hi) (s : Finset ι)
    (J : ι → C(Circle, Circle × ℝ)) (hi' : ∀ i ∈ s, Injective (J i))
    (hJ : ∀ i ∈ s, ∀ u, (J i u).2 ∈ Ioo lo hi) (hn : ∀ i ∈ s, ¬ (J i).Nullhomotopic)
    (hd : (s : Set ι).Pairwise fun i j => Disjoint (range (J i)) (range (J j))) :
    ∃ g : Circle × ℝ ≃ₜ Circle × ℝ, IsBandShear lo hi g ∧
      ∃ c : ι → ℝ, ∀ i ∈ s, c i ∈ Ioo lo hi ∧ g '' (univ ×ˢ {c i}) = range (J i) := by
  classical
  induction s using Finset.strongInduction generalizing lo hi J with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact ⟨Homeomorph.refl _, .refl lo hi, fun _ => 0, by simp⟩
  obtain ⟨m, hm, g₀, hg₀, hgJ⟩ :=
    exists_isBandShear_image_level hlh (J i₀) (hi' i₀ hi₀) (hJ i₀ hi₀) (hn i₀ hi₀)
  let J' : ι → C(Circle, Circle × ℝ) := fun i =>
    (g₀.symm : C(Circle × ℝ, Circle × ℝ)).comp (J i)
  have hJ'r : ∀ i, g₀ '' range (J' i) = range (J i) := fun i => by
    rw [← range_comp]
    exact congrArg range (funext fun u => g₀.apply_symm_apply _)
  have hJ'm : ∀ i ∈ s, ∀ u, (J' i u).2 ∈ Ioo lo hi := fun i hi u => by
    rw [← hg₀.snd_mem_Ioo_iff]
    simpa [J'] using hJ i hi u
  have hJ'n : ∀ i ∈ s, ¬ (J' i).Nullhomotopic := fun i hi h => hn i hi (by
    have := h.comp_right (g₀ : C(Circle × ℝ, Circle × ℝ))
    convert this using 1
    ext u <;> simp [J'])
  -- the other circles miss the level, so each is on one side of it
  set L := (s.erase i₀).filter fun i => ∀ u, (J' i u).2 < m with hL
  set U := (s.erase i₀).filter fun i => ∀ u, m < (J' i u).2 with hU
  have hLU : ∀ i ∈ s, i ≠ i₀ → i ∈ L ∨ i ∈ U := fun i hi hne => by
    have hm' : m ∉ range fun u => (J' i u).2 := fun ⟨u, hu⟩ =>
      disjoint_left.1 (hd hi hi₀ hne) (mem_range_self u)
        (hgJ ▸ ⟨J' i u, ⟨trivial, hu⟩, g₀.apply_symm_apply _⟩)
    rcases forall_lt_or_forall_gt_of_isPreconnected
      (isPreconnected_range (by fun_prop : Continuous fun u => (J' i u).2)) hm' with h | h
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hi⟩,
        fun u => h _ (mem_range_self u)⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hi⟩,
        fun u => h _ (mem_range_self u)⟩)
  have hLs : L ⊂ s := (Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset hi₀)
  have hUs : U ⊂ s := (Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset hi₀)
  have hd' : ∀ T : Finset ι, T ⊆ s →
      (T : Set ι).Pairwise fun i j => Disjoint (range (J' i)) (range (J' j)) :=
    fun T hT i hi j hj hij => (disjoint_image_iff g₀.injective).1 (by
      rw [hJ'r, hJ'r]
      exact hd (hT hi) (hT hj) hij)
  obtain ⟨gL, hgL, cL, hcL⟩ := ih L hLs hm.1 J' (fun i hi => g₀.symm.injective.comp
      (hi' i (hLs.subset hi))) (fun i hi u => ⟨(hJ'm i (hLs.subset hi) u).1,
      (Finset.mem_filter.1 hi).2 u⟩) (fun i hi => hJ'n i (hLs.subset hi)) (hd' L hLs.subset)
  obtain ⟨gU, hgU, cU, hcU⟩ := ih U hUs hm.2 J' (fun i hi => g₀.symm.injective.comp
      (hi' i (hUs.subset hi))) (fun i hi u => ⟨(Finset.mem_filter.1 hi).2 u,
      (hJ'm i (hUs.subset hi) u).2⟩) (fun i hi => hJ'n i (hUs.subset hi)) (hd' U hUs.subset)
  refine ⟨(gL.trans gU).trans g₀,
    ((hgL.mono le_rfl hm.2.le).trans (hgU.mono hm.1.le le_rfl)).trans hg₀,
    fun i => if i = i₀ then m else if i ∈ L then cL i else cU i, fun i hi => ?_⟩
  rw [show ⇑((gL.trans gU).trans g₀) = g₀ ∘ gU ∘ gL from rfl, image_comp, image_comp]
  beta_reduce
  split_ifs with h h'
  · subst h
    rw [hgL.image_level_of_ge le_rfl, hgU.image_level_of_le le_rfl, hgJ]
    exact ⟨hm, rfl⟩
  · refine ⟨⟨(hcL i h').1.1, (hcL i h').1.2.trans hm.2⟩, ?_⟩
    rw [(hcL i h').2, show gU '' range (J' i) = range (J' i) from
      (image_congr fun x hx => ?_).trans (image_id' _), hJ'r]
    obtain ⟨u, rfl⟩ := hx
    exact hgU.apply_of_le _ ((Finset.mem_filter.1 h').2 u).le
  · obtain hU' : i ∈ U := (hLU i hi h).resolve_left h'
    refine ⟨⟨hm.1.trans (hcU i hU').1.1, (hcU i hU').1.2⟩, ?_⟩
    rw [hgL.image_level_of_ge (hcU i hU').1.1.le, (hcU i hU').2, hJ'r]

/-- Finitely many increasing levels inside an interval are the values at `1, 2, …` of an
increasing homeomorphism of the line onto the interval. -/
theorem exists_strictMono_levels {l u : ℝ} (hlu : l < u) :
    ∀ {n : ℕ} (h : Fin n → ℝ), StrictMono h →
    (∀ i, h i ∈ Ioo l u) → ∃ μ : ℝ → ℝ, Continuous μ ∧ StrictMono μ ∧ range μ = Ioo l u ∧
      ∀ i : Fin n, μ ((i : ℕ) + 1) = h i
  | 0, _, _, _ => by
    let A : ℝ → ℝ := fun s => (u - l) / 2 * s + (u + l) / 2
    have hd : 0 < (u - l) / 2 := by linarith
    refine ⟨fun t => A (orderIsoIooNegOneOne ℝ t), (by fun_prop : Continuous A).comp
      (continuous_subtype_val.comp (orderIsoIooNegOneOne ℝ).continuous),
      fun s t hst => ?_, ?_, fun i => i.elim0⟩
    · exact add_lt_add_left (mul_lt_mul_of_pos_left
        (Subtype.coe_lt_coe.2 ((orderIsoIooNegOneOne ℝ).strictMono hst)) hd) _
    · rw [show (fun t => A (orderIsoIooNegOneOne ℝ t)) =
        A ∘ Subtype.val ∘ orderIsoIooNegOneOne ℝ from rfl, range_comp, range_comp,
        (orderIsoIooNegOneOne ℝ).surjective.range_eq, image_univ, Subtype.range_coe]
      simp only [A]
      rw [image_affine_Ioo hd]
      congr 1 <;> ring
  | n + 1, h, hm, hh => by
    obtain ⟨μ, hμc, hμm, hμr, hμi⟩ := exists_strictMono_levels hlu (h ∘ Fin.castSucc)
      (hm.comp Fin.strictMono_castSucc) fun i => hh _
    -- the last value is moved above the one before it
    obtain ⟨lo, hlo, hloμ, hlow⟩ : ∃ lo, lo < h (Fin.last n) ∧ lo < μ (n + 1) ∧
        l ≤ lo ∧ ∀ i : Fin n, h i.castSucc ≤ lo := by
      rcases n with _ | n
      · exact ⟨l, (hh _).1, (hμr.subset (mem_range_self _)).1, le_rfl, fun i => i.elim0⟩
      · refine ⟨h (Fin.last n).castSucc, hm (Fin.castSucc_lt_last _), ?_, (hh _).1.le,
          fun i => hm.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩
        rw [← comp_apply (f := h) (g := Fin.castSucc), ← hμi]
        exact hμm (by simp)
    obtain ⟨f, hf, hfo, hfa, -⟩ := exists_levelShift (lo := lo) (hi := u)
      (a := μ (n + 1)) (b := h (Fin.last n))
      ⟨hloμ, (hμr.subset (mem_range_self _)).2⟩ ⟨hlo, (hh _).2⟩
    have hfl : f l = l := hfo l fun h' => h'.1.not_ge hlow.1
    have hfu : f u = u := hfo u fun h' => h'.2.false
    refine ⟨f ∘ μ, f.continuous.comp hμc, hf.comp hμm, ?_, Fin.lastCases ?_ fun i => ?_⟩
    · rw [range_comp, hμr]
      conv_rhs => rw [← hfl, ← hfu]
      exact (hf.orderIsoOfSurjective f f.surjective).image_Ioo l u
    · rw [comp_apply, Fin.val_last, hfa _ ⟨hloμ.le, le_rfl⟩,
        div_self (sub_pos.2 hloμ).ne']
      ring
    · rw [comp_apply, Fin.val_castSucc, hμi, comp_apply, hfo _ fun h' => h'.1.not_ge (hlow.2 i)]

end Canon

end
