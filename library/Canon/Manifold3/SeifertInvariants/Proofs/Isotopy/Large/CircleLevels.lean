import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.CircleLevels.Torus

/-!
# Circles on a collared annulus or torus moved to levels

An isotopy of a space that keeps all but a compact part in place is realised on a sheet with an
open collar by an isotopy of the ambient space that is supported in the collar and keeps the
sheets of the collar. So disjoint essential circles on a collared annulus or torus are moved to
levels by an isotopy supported there.

## Main results

* `Manifold3.SeifertIsotopy.exists_isIsotopicToIdRel_collar`
* `Manifold3.SeifertIsotopy.exists_collar_annulus_levels`
* `Manifold3.SeifertIsotopy.exists_collar_torus_levels`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- An isotopy of a collared sheet that keeps all but a compact part in place extends to an
isotopy supported in the collar that keeps each sheet of the collar. -/
theorem exists_isIsotopicToIdRel_collar {X : Type*} [TopologicalSpace X] {A D : Set X}
    {φ : X ≃ₜ X} (hφ : Canon.IsIsotopicToIdRel A φ) (hD : IsCompact D) (hDA : Dᶜ ⊆ A)
    {e : X × ℝ → Y} (he : IsOpenEmbedding e) :
    ∃ T : Y ≃ₜ Y, Canon.IsIsotopicToIdRel (e '' (Aᶜ ×ˢ Ioo (-1 : ℝ) 1))ᶜ T ∧
      (∀ x, T (e (x, 0)) = e (φ x, 0)) ∧ ∀ x r, ∃ x', T (e (x, r)) = e (x', r) := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := hφ
  have hFs : ∀ p, (F.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← F.apply_symm_apply p, hF]
  let β : ℝ → I := fun r => projIcc 0 1 zero_le_one (1 - |r|)
  have hβ : Continuous β := continuous_projIcc.comp (by fun_prop)
  have hβ0 : ∀ r, r ∉ Ioo (-1 : ℝ) 1 → β r = 0 := fun r hr =>
    projIcc_of_le_left _ (sub_nonpos.2 (not_lt.1 fun h => hr (abs_lt.1 h)))
  have hmul : Continuous fun p : I × ℝ => p.1 * β p.2 :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (hβ.comp continuous_snd))) _
  have hpair : ∀ r x, (r, (F (r, x)).2) = F (r, x) := fun r x => Prod.ext (hF (r, x)).symm rfl
  have hpair' : ∀ r x, (r, (F.symm (r, x)).2) = F.symm (r, x) := fun r x =>
    Prod.ext (hFs (r, x)).symm rfl
  let G : I × (X × ℝ) ≃ₜ I × (X × ℝ) :=
    { toFun := fun p => (p.1, ((F (p.1 * β p.2.2, p.2.1)).2, p.2.2))
      invFun := fun p => (p.1, ((F.symm (p.1 * β p.2.2, p.2.1)).2, p.2.2))
      left_inv := fun p => by simp only [hpair, F.symm_apply_apply]
      right_inv := fun p => by simp only [hpair', F.apply_symm_apply]
      continuous_toFun := continuous_fst.prodMk ((continuous_snd.comp (F.continuous.comp
        ((hmul.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
          (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk ((continuous_snd.comp (F.symm.continuous.comp
        ((hmul.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
          (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd)) }
  let ψ : X × ℝ ≃ₜ X × ℝ :=
    { toFun := fun x => ((F (β x.2, x.1)).2, x.2)
      invFun := fun x => ((F.symm (β x.2, x.1)).2, x.2)
      left_inv := fun x => by simp only [hpair, F.symm_apply_apply]
      right_inv := fun x => by simp only [hpair', F.apply_symm_apply] }
  have hψ : Canon.IsIsotopicToIdRel (Aᶜ ×ˢ Ioo (-1 : ℝ) 1)ᶜ ψ := by
    refine ⟨G, fun p => rfl, fun x => ?_, fun x => ?_, fun s x hx => ?_⟩
    · show ((0 : I), ((F (0 * β x.2, x.1)).2, x.2)) = _
      rw [zero_mul, hF0]
    · show ((1 : I), ((F (1 * β x.2, x.1)).2, x.2)) = _
      rw [one_mul]
      rfl
    · show (s, ((F (s * β x.2, x.1)).2, x.2)) = _
      rcases em (x.1 ∈ A) with hA | hA
      · rw [hFA _ _ hA]
      · rw [hβ0 _ fun h => hx ⟨hA, h⟩, mul_zero, hF0]
  have hsub : (D ×ˢ Icc (-1 : ℝ) 1)ᶜ ⊆ (Aᶜ ×ˢ Ioo (-1 : ℝ) 1)ᶜ :=
    compl_subset_compl.2 (prod_mono (compl_subset_comm.1 hDA) Ioo_subset_Icc_self)
  obtain ⟨T, hT, hTe, -⟩ := hψ.exists_extend he (hD.prod isCompact_Icc) hsub
  refine ⟨T, hT.mono fun y hy => ?_, fun x => ?_, fun x r => ⟨_, hTe (x, r)⟩⟩
  · by_cases h : y ∈ range e
    · obtain ⟨x, rfl⟩ := h
      exact Or.inr (mem_image_of_mem e fun hx => hy (mem_image_of_mem e hx))
    · exact Or.inl fun hx => h (image_subset_range e _ hx)
  · rw [hTe]
    show e ((F (β 0, x)).2, 0) = _
    rw [show β 0 = 1 from projIcc_of_right_le _ (by simp), hF1]

omit [T2Space Y] in
/-- A homeomorphism that keeps the middle sheet of a collar moves the images there as the map of
the sheet does. -/
private theorem image_sheet {X : Type*} [TopologicalSpace X] {φ : X ≃ₜ X} {e : X × ℝ → Y}
    {T : Y ≃ₜ Y} (hT : ∀ x, T (e (x, 0)) = e (φ x, 0)) (C : Set X) :
    T '' (e '' (C ×ˢ {0})) = e '' ((φ '' C) ×ˢ {0}) := by
  simp only [prod_singleton, image_image, hT]

/-- Disjoint essential circles on a collared annulus are moved to levels by an isotopy supported
over the open annulus that keeps the sheets of the collar. -/
theorem exists_collar_annulus_levels {ι : Type*} {lo hi : ℝ} (hlh : lo < hi) (s : Finset ι)
    (J : ι → C(Circle, Circle × ℝ)) (hinj : ∀ i ∈ s, Injective (J i))
    (hJ : ∀ i ∈ s, ∀ u, (J i u).2 ∈ Ioo lo hi) (hn : ∀ i ∈ s, ¬ (J i).Nullhomotopic)
    (hd : (s : Set ι).Pairwise fun i j => Disjoint (range (J i)) (range (J j)))
    {e : (Circle × ℝ) × ℝ → Y} (he : IsOpenEmbedding e) :
    ∃ T : Y ≃ₜ Y, Canon.IsIsotopicToIdRel
        (e '' ((univ ×ˢ Ioo lo hi) ×ˢ Ioo (-1 : ℝ) 1))ᶜ T ∧
      (∀ x r, ∃ x', T (e (x, r)) = e (x', r)) ∧ ∃ c : ι → ℝ, ∀ i ∈ s, c i ∈ Ioo lo hi ∧
        T '' (e '' (range (J i) ×ˢ {0})) = e '' ((univ ×ˢ {c i}) ×ˢ {0}) := by
  obtain ⟨φ, hφ, c, hc⟩ := exists_isIsotopicToIdRel_levels hlh s J hinj hJ hn hd
  obtain ⟨T, hT, hT0, hTr⟩ := exists_isIsotopicToIdRel_collar hφ
    (D := univ ×ˢ Icc lo hi) (isCompact_univ.prod isCompact_Icc)
    (compl_subset_compl.2 (prod_mono Subset.rfl Ioo_subset_Icc_self)) he
  rw [compl_compl] at hT
  exact ⟨T, hT, hTr, c, fun i hi' =>
    ⟨(hc i hi').1, by rw [image_sheet hT0, (hc i hi').2]⟩⟩

/-- Disjoint essential circles on a collared torus, with null-homotopic second coordinate, are
moved to levels by an isotopy supported in the collar that keeps its sheets. -/
theorem exists_collar_torus_levels {ι : Type*} (s : Finset ι)
    (J : ι → C(Circle, Circle × Circle)) (hinj : ∀ i ∈ s, Injective (J i))
    (hn : ∀ i ∈ s, ¬ (J i).Nullhomotopic)
    (hs : ∀ i ∈ s, (ContinuousMap.snd.comp (J i)).Nullhomotopic)
    (hd : (s : Set ι).Pairwise fun i j => Disjoint (range (J i)) (range (J j)))
    {e : (Circle × Circle) × ℝ → Y} (he : IsOpenEmbedding e) :
    ∃ T : Y ≃ₜ Y, Canon.IsIsotopicToIdRel (e '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ T ∧
      (∀ x r, ∃ x', T (e (x, r)) = e (x', r)) ∧ ∃ c : ι → Circle, ∀ i ∈ s,
        T '' (e '' (range (J i) ×ˢ {0})) = e '' ((univ ×ˢ {c i}) ×ˢ {0}) := by
  obtain ⟨φ, hφ, c, hc⟩ := exists_isIsotopic_torus_levels s J hinj hn hs hd
  obtain ⟨T, hT, hT0, hTr⟩ :=
    exists_isIsotopicToIdRel_collar hφ isCompact_univ (by simp) he
  rw [compl_empty] at hT
  exact ⟨T, hT, hTr, c, fun i hi => by rw [image_sheet hT0, hc i hi]⟩

end Manifold3.SeifertIsotopy
