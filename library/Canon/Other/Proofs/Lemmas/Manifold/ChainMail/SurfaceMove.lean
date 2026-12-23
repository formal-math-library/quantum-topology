import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Shift
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Shear
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Topology.UnitInterval

/-!
# Moves inside a level surface and their extension to the space

An isotopy of a cylinder embedded in a space extends by the identity if it moves only the open
part, such isotopies in disjoint cylinders combine, and an isotopy of a level surface, run less
and less far at the neighbouring heights, gives a homeomorphism of the space that keeps the
height.

## Main results

* `Canon.exists_family_extension`: extending an isotopy from an embedded cylinder;
* `Canon.exists_family_disjoint`: combining isotopies of disjoint supports;
* `Canon.ChainMail.exists_heightFamily`: the move of the space following one of a level surface.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace Canon

section Family

variable {X : Type*} [TopologicalSpace X]

/-- An isotopy moves the points of a set inside it when it fixes all others. -/
theorem family_mem_of_fixed {G : I × X ≃ₜ I × X} {U : Set X}
    (hU : ∀ p : I × X, p.2 ∉ U → G p = p) {p : I × X} (hp : p.2 ∈ U) : (G p).2 ∈ U := by
  by_contra h
  have := hU (G p) h
  exact h (by rw [G.injective this]; exact hp)

/-- An isotopy of a cylinder extends from an embedded copy by the identity. -/
theorem exists_family_extension [T2Space X] {ψ : C(Circle × ℝ, X)} {a b : ℝ}
    (hinj : InjOn ψ (cylinderBand a b)) (hopen : IsOpen (ψ '' (univ ×ˢ Ioo a b)))
    (Φ : I × (Circle × ℝ) ≃ₜ I × (Circle × ℝ)) (hfst : ∀ p, (Φ p).1 = p.1)
    (h0 : ∀ x, Φ (0, x) = (0, x)) (hout : ∀ p, p.2.2 ∉ Ioo a b → Φ p = p) :
    ∃ G : I × X ≃ₜ I × X, (∀ p, (G p).1 = p.1) ∧ (∀ x, G (0, x) = (0, x)) ∧
      (∀ p : I × X, p.2 ∉ ψ '' (univ ×ˢ Ioo a b) → G p = p) ∧
      ∀ t, ∀ y ∈ cylinderBand a b, G (t, ψ y) = (t, ψ (Φ (t, y)).2) := by
  classical
  set B := cylinderBand a b with hB
  set U := ψ '' (univ ×ˢ Ioo a b) with hU
  let F : (I × (Circle × ℝ) → I × (Circle × ℝ)) → I × X → I × X := fun Φ p =>
    if p.2 ∈ ψ '' B then (p.1, ψ (Φ (p.1, invFunOn ψ B p.2)).2) else p
  have hFψ : ∀ Φ t, ∀ y ∈ B, F Φ (t, ψ y) = (t, ψ (Φ (t, y)).2) := fun Φ t y hy => by
    simp only [F]
    rw [if_pos (mem_image_of_mem ψ hy), hinj.leftInvOn_invFunOn hy]
  have hfix : ∀ Φ : I × (Circle × ℝ) → I × (Circle × ℝ), (∀ p, p.2.2 ∉ Ioo a b → Φ p = p) →
      ∀ p : I × X, p.2 ∉ U → F Φ p = p := fun Φ hΦ p hp => by
    by_cases h : p.2 ∈ ψ '' B
    · obtain ⟨y, hy, he⟩ := h
      obtain ⟨t, x⟩ := p
      subst he
      rw [hFψ Φ t y hy, hΦ (t, y) fun h => hp (mem_image_of_mem ψ ⟨mem_univ _, h⟩)]
    · exact if_neg h
  have hcont : ∀ Φ : I × (Circle × ℝ) ≃ₜ I × (Circle × ℝ),
      (∀ p, p.2.2 ∉ Ioo a b → Φ p = p) → Continuous (F Φ) := fun Φ hΦ => by
    have hBc : IsCompact B := isCompact_cylinderBand a b
    have h1 : ContinuousOn (F Φ) (univ ×ˢ (ψ '' B)) := by
      refine ContinuousOn.congr (f := fun p => (p.1, ψ (Φ (p.1, invFunOn ψ B p.2)).2))
        (continuous_fst.continuousOn.prodMk ((ψ.continuous.comp
          (continuous_snd.comp Φ.continuous)).comp_continuousOn
          (continuous_fst.continuousOn.prodMk
            ((continuousOn_invFunOn hBc ψ.continuous.continuousOn hinj).comp
              continuous_snd.continuousOn fun p hp => hp.2)))) fun p hp => if_pos hp.2
    have h2 : ContinuousOn (F Φ) (univ ×ˢ Uᶜ) :=
      continuousOn_id.congr fun p hp => hfix Φ hΦ p hp.2
    rw [← continuousOn_univ]
    refine (h1.union_of_isClosed h2 (isClosed_univ.prod (hBc.image ψ.continuous).isClosed)
      (isClosed_univ.prod hopen.isClosed_compl)).mono fun p _ => ?_
    by_cases h : p.2 ∈ U
    · exact Or.inl ⟨mem_univ _, image_mono (prod_mono le_rfl Ioo_subset_Icc_self) h⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have hsymm : ∀ p, p.2.2 ∉ Ioo a b → Φ.symm p = p := fun p hp =>
    Φ.symm_apply_eq.2 (hout p hp).symm
  have hmaps : ∀ Φ : I × (Circle × ℝ) ≃ₜ I × (Circle × ℝ),
      (∀ p, p.2.2 ∉ Ioo a b → Φ p = p) → ∀ t, ∀ y ∈ B, (Φ (t, y)).2 ∈ B := fun Φ hΦ t y hy => by
    by_contra h
    have h' := hΦ (Φ (t, y)) fun h' => h ⟨mem_univ _, Ioo_subset_Icc_self h'⟩
    exact h (by rw [Φ.injective h']; exact hy)
  have hsfst : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← Φ.apply_symm_apply p, hfst]
  have hinv : ∀ Φ Ψ : I × (Circle × ℝ) ≃ₜ I × (Circle × ℝ),
      (∀ p, p.2.2 ∉ Ioo a b → Φ p = p) → (∀ p, (Φ p).1 = p.1) →
      (∀ p, p.2.2 ∉ Ioo a b → Ψ p = p) → (∀ q, Ψ (Φ q) = q) → ∀ p, F Ψ (F Φ p) = p := by
    intro Φ Ψ hΦ hΦf hΨ hΨΦ ⟨t, x⟩
    by_cases h : x ∈ ψ '' B
    · obtain ⟨y, hy, rfl⟩ := h
      rw [hFψ Φ t y hy, hFψ Ψ t _ (hmaps Φ hΦ t y hy),
        show ((t, (Φ (t, y)).2) : I × (Circle × ℝ)) = Φ (t, y) from Prod.ext (hΦf (t, y)).symm rfl,
        hΨΦ]
    · have hp : x ∉ U := fun h' => h (image_mono (prod_mono le_rfl Ioo_subset_Icc_self) h')
      rw [hfix Φ hΦ _ hp, hfix Ψ hΨ _ hp]
  let G : I × X ≃ₜ I × X :=
    { toFun := F Φ
      invFun := F Φ.symm
      left_inv := hinv Φ Φ.symm hout hfst hsymm Φ.symm_apply_apply
      right_inv := hinv Φ.symm Φ hsymm hsfst hout Φ.apply_symm_apply
      continuous_toFun := hcont Φ hout
      continuous_invFun := hcont Φ.symm hsymm }
  refine ⟨G, fun p => ?_, fun x => ?_, hfix Φ hout, fun t y hy => hFψ Φ t y hy⟩
  · show (F Φ p).1 = _
    simp only [F]; split_ifs <;> rfl
  · show F Φ (0, x) = _
    by_cases h : x ∈ ψ '' B
    · obtain ⟨y, hy, rfl⟩ := h
      rw [hFψ Φ 0 y hy, h0]
    · exact if_neg h

/-- Isotopies moving disjoint sets combine to one isotopy. -/
theorem exists_family_disjoint {ι : Type*} (s : Finset ι) (U : ι → Set X)
    (G : ι → I × X ≃ₜ I × X) (hfst : ∀ i ∈ s, ∀ p, (G i p).1 = p.1)
    (h0 : ∀ i ∈ s, ∀ x, G i (0, x) = (0, x)) (hout : ∀ i ∈ s, ∀ p : I × X, p.2 ∉ U i → G i p = p)
    (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ x, x ∈ U i → x ∈ U j → i = j) :
    ∃ H : I × X ≃ₜ I × X, (∀ p, (H p).1 = p.1) ∧ (∀ x, H (0, x) = (0, x)) ∧
      (∀ p : I × X, (∀ i ∈ s, p.2 ∉ U i) → H p = p) ∧
      ∀ i ∈ s, ∀ p : I × X, p.2 ∈ U i → H p = G i p := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨H, hHf, hH0, hHout, hHin⟩ := ih (fun i hi => hfst i (Finset.mem_insert_of_mem hi))
      (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hout i (Finset.mem_insert_of_mem hi))
      fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hga := Finset.mem_insert_self a s
    refine ⟨(G a).trans H, fun p => ?_, fun x => ?_, fun p hp => ?_, fun i hi p hp => ?_⟩
    · rw [Homeomorph.trans_apply, hHf, hfst a hga]
    · rw [Homeomorph.trans_apply, h0 a hga, hH0]
    · rw [Homeomorph.trans_apply, hout a hga p (hp a hga),
        hHout p fun i hi => hp i (Finset.mem_insert_of_mem hi)]
    · rw [Homeomorph.trans_apply]
      rcases eq_or_ne i a with rfl | hne
      · refine hHout _ fun j hj hj' => ?_
        have := hd i hga j (Finset.mem_insert_of_mem hj) _
          (family_mem_of_fixed (hout i hga) hp) hj'
        exact ha (this ▸ hj)
      · rw [hout a hga p fun h => hne (hd i hi a hga _ hp h)]
        exact hHin i (Finset.mem_of_mem_insert_of_ne hi hne) p hp

end Family

namespace ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- Below one, a level surface is where the height takes its value. -/
theorem mem_levelSet_iff_height [Nontrivial V] {r : ℝ} (hr : r < 1) {x : Space T} :
    x ∈ levelSet T r ↔ height x = r := by
  rw [levelSet, mem_inter_iff, mem_lowSet_iff_cutHeight hr, mem_highSet_iff_cutHeight hr.le]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- An isotopy of a level surface extends to a homeomorphism of the space that keeps the height
and fixes the points whose height is at least `η` away. -/
theorem exists_heightFamily [Nontrivial V] {r η : ℝ} (hη : 0 < η) (hr : η < r) (hr1 : r + η < 1)
    (G : I × levelSet T r ≃ₜ I × levelSet T r) (hfst : ∀ p, (G p).1 = p.1)
    (h0 : ∀ x, G (0, x) = (0, x)) :
    ∃ Θ : Space T ≃ₜ Space T, (∀ x, height (Θ x) = height x) ∧
      (∀ x, η ≤ |height x - r| → Θ x = x) ∧
      ∀ x : levelSet T r, Θ x.1 = (G (1, x)).2.1 := by
  classical
  set S := slab T (r - η) (r + η) with hS
  have hr0 : 0 < r := hη.trans hr
  have hr1' : r < 1 := by linarith
  have hpos : ∀ {x}, x ∈ S → 0 < height x ∧ height x < 1 := fun {x} hx =>
    ⟨(sub_pos.2 hr).trans_le hx.1, hx.2.trans_lt hr1⟩
  let w : Space T → I := fun x => projIcc 0 1 zero_le_one (1 - |height x - r| / η)
  have hproj : ∀ x ∈ S, levelShift (fun _ => r) x ∈ levelSet T r := fun x hx =>
    (mem_levelSet_iff_height hr1').2
      (height_levelShift (hpos hx).1 (hpos hx).2 hr0.le hr1'.le)
  have hin : ∀ {h : ℝ}, 0 < h → h < 1 → ∀ z : levelSet T r,
      height (levelShift (fun _ => h) z.1) = h ∧
        levelShift (fun _ => r) (levelShift (fun _ => h) z.1) = z.1 := fun {h} h₀ h₁ z => by
    have hz := (mem_levelSet_iff_height hr1').1 z.2
    exact ⟨height_levelShift (hz.symm ▸ hr0) (hz.symm ▸ hr1') h₀.le h₁.le,
      levelShift_levelShift (hz.symm ▸ hr0) (hz.symm ▸ hr1') h₀ h₁ hz.symm⟩
  have hback : ∀ x ∈ S, levelShift (fun _ => height x) (levelShift (fun _ => r) x) = x :=
    fun x hx => levelShift_levelShift (hpos hx).1 (hpos hx).2 hr0 hr1' rfl
  let F : (I × levelSet T r → I × levelSet T r) → Space T → Space T := fun G x =>
    if hx : x ∈ S then
      levelShift (fun _ => height x) (G (w x, ⟨_, hproj x hx⟩)).2.1
    else x
  have hFS : ∀ G x (hx : x ∈ S),
      F G x = levelShift (fun _ => height x) (G (w x, ⟨_, hproj x hx⟩)).2.1 :=
    fun G x hx => dif_pos hx
  have hw0 : ∀ x, η ≤ |height x - r| → w x = 0 := fun x hx =>
    projIcc_of_le_left _ (by linarith [(one_le_div hη).2 hx])
  have hfar : ∀ G : I × levelSet T r → I × levelSet T r, (∀ z, G (0, z) = (0, z)) →
      ∀ x, η ≤ |height x - r| → F G x = x := fun G hG x hx => by
    by_cases h : x ∈ S
    · rw [hFS G x h, hw0 x hx, hG, hback x h]
    · exact dif_neg h
  have hcont : ∀ G : I × levelSet T r ≃ₜ I × levelSet T r, (∀ z, G (0, z) = (0, z)) →
      Continuous (F G) := fun G hG => by
    have hw : Continuous w :=
      continuous_projIcc.comp (continuous_const.sub
        ((continuous_height.sub continuous_const).abs.div_const _))
    have hr' : ContinuousOn (levelShift (fun _ => r) : Space T → Space T) S :=
      continuousOn_levelShift (sub_pos.2 hr) hr1 continuousOn_const fun _ _ => ⟨hr0.le, hr1'.le⟩
    let q : S → levelSet T r := fun x => (G (w x.1, ⟨_, hproj x.1 x.2⟩)).2
    have hq : Continuous q := continuous_snd.comp (G.continuous.comp
      ((hw.comp continuous_subtype_val).prodMk (hr'.domRestrict.subtype_mk _)))
    have h1 : ContinuousOn (F G) S := by
      refine continuousOn_iff_continuous_domRestrict.2
        (Topology.IsInducing.subtypeVal.continuous_iff.2 ?_)
      have e : (Subtype.val ∘ S.domRestrict (F G) : S → V → ℝ) = fun x => scaleParts 3
          (height x.1 / r) ((1 - height x.1) / (1 - r)) (q x).1.1 := funext fun x => by
        obtain ⟨h₀, h₁⟩ := hpos x.2
        have hz := (mem_levelSet_iff_height hr1').1 (q x).2
        simp only [comp_apply, domRestrict_apply, hFS G x.1 x.2]
        rw [levelShift_val (hz.symm ▸ hr0) (hz.symm ▸ hr1') h₀.le h₁.le, hz]
      rw [e]
      have hh : Continuous fun x : S => height x.1 := continuous_height.comp continuous_subtype_val
      have hv : Continuous fun x : S => (q x).1 := continuous_subtype_val.comp hq
      have hk : Continuous fun x : S => kth 3 (q x).1.1 :=
        continuous_kth.comp (continuous_subtype_val.comp hv)
      exact continuous_pi fun v => ((hh.div_const r).mul ((((continuous_coord v).comp hv).sub
        hk).max continuous_const)).add (((continuous_const.sub hh).div_const _).mul
          (((continuous_coord v).comp hv).min hk))
    have h2 : ContinuousOn (F G) {x | η ≤ |height x - r|} :=
      continuousOn_id.congr fun x hx => hfar G hG x hx
    rw [← continuousOn_univ]
    refine (h1.union_of_isClosed h2 (isCompact_slab _ _).isClosed (isClosed_le continuous_const
      (continuous_height.sub continuous_const).abs)).mono fun x _ => ?_
    rcases le_total η |height x - r| with h | h
    · exact Or.inr h
    · obtain ⟨h₁, h₂⟩ := abs_le.1 h
      exact Or.inl ⟨by linarith, by linarith⟩
  have hheight : ∀ G : I × levelSet T r → I × levelSet T r, ∀ x, height (F G x) = height x :=
    fun G x => by
      by_cases h : x ∈ S
      · rw [hFS G x h]; exact (hin (hpos h).1 (hpos h).2 _).1
      · rw [show F G x = x from dif_neg h]
  have hinv : ∀ G H : I × levelSet T r → I × levelSet T r, (∀ p, (G p).1 = p.1) →
      (∀ p, H (G p) = p) → ∀ x, F H (F G x) = x := fun G H hG hHG x => by
    by_cases h : x ∈ S
    · have hy : F G x ∈ S := by
        constructor <;> rw [hheight]
        exacts [h.1, h.2]
      have hp : (⟨_, hproj _ hy⟩ : levelSet T r) = (G (w x, ⟨_, hproj x h⟩)).2 := Subtype.ext (by
        show levelShift (fun _ => r) (F G x) = _
        rw [hFS G x h]
        exact (hin (hpos h).1 (hpos h).2 _).2)
      have hwy : w (F G x) = w x := by simp only [w, hheight]
      rw [hFS H _ hy, hwy, hp, hheight,
        show ((w x, (G (w x, ⟨_, hproj x h⟩)).2) : I × levelSet T r) = G (w x, ⟨_, hproj x h⟩)
          from Prod.ext (hG (w x, ⟨_, hproj x h⟩)).symm rfl, hHG]
      exact hback x h
    · rw [show F G x = x from dif_neg h, show F H x = x from dif_neg h]
  have hsfst : ∀ p, (G.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← G.apply_symm_apply p, hfst]
  have hs0 : ∀ z, G.symm (0, z) = (0, z) := fun z => G.symm_apply_eq.2 (h0 z).symm
  let Θ : Space T ≃ₜ Space T :=
    { toFun := F G
      invFun := F G.symm
      left_inv := hinv G G.symm hfst G.symm_apply_apply
      right_inv := hinv G.symm G hsfst G.apply_symm_apply
      continuous_toFun := hcont G h0
      continuous_invFun := hcont G.symm hs0 }
  refine ⟨Θ, hheight G, hfar G h0, fun x => ?_⟩
  have hx := (mem_levelSet_iff_height hr1').1 x.2
  have hxS : x.1 ∈ S := ⟨by linarith, by linarith⟩
  show F G x.1 = _
  have hw1 : w x.1 = 1 := projIcc_of_right_le _ (by rw [hx, sub_self, abs_zero, zero_div, sub_zero])
  have hp : (⟨_, hproj x.1 hxS⟩ : levelSet T r) = x :=
    Subtype.ext (levelShift_eq_self (φ := fun _ => r) (hx.symm ▸ hr0) (hx.symm ▸ hr1') hx.symm)
  rw [hFS G x.1 hxS, hw1, hp]
  have hq := (mem_levelSet_iff_height hr1').1 (G (1, x)).2.2
  exact levelShift_eq_self (hq.symm ▸ hr0) (hq.symm ▸ hr1') (by rw [hx, hq])

end ChainMail

end Canon

end
