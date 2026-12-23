/-
Stacking of generalized framed links is compatible with isotopy, associative and unital.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.TangleStack

/-!
# Stacking generalized framed links up to isotopy

Generalized framed links are moved by families of height changes, so stacking them respects
isotopy, is associative up to isotopy and has the empty link as a two-sided unit up to isotopy.
The isotopy classes thus form a monoid.

## Main results

* `Skein.RogerYang.Link.isotopicB_layers`: isotopies of two links combine in layers.
* `Skein.RogerYang.Link.stack_assoc_isotopicB`, `stack_empty_isotopicB`, `empty_stack_isotopicB`.
* `Skein.RogerYang.LinkClass.monoid`: the monoid of isotopy classes under stacking.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

open TangleStack

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar}

/-- A parametrised generalized framed link, repeated for every time, is a smooth deformation. -/
theorem IsLinkParam.isSmoothBandDeformation_const {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) :
    IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ => c) (fun _ => a) :=
  ⟨fun i => (h.1.1 i).comp contDiff_snd.contMDiff,
    fun j => (h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2⟩

/-- Two smooth deformations of parametrised links, pushed along two families of height changes
whose members at a common time have no common value, form one smooth deformation of parametrised
links. -/
theorem linkParam_layers_deformation {n₁ m₁ n₂ m₂ : ℕ}
    {c₁ : ℝ → Fin n₁ → ℝ × ℝ → Sbar × ℝ} {a₁ : ℝ → Fin m₁ → ℝ × ℝ → Sbar × ℝ}
    {c₂ : ℝ → Fin n₂ → ℝ × ℝ → Sbar × ℝ} {a₂ : ℝ → Fin m₂ → ℝ × ℝ → Sbar × ℝ}
    (hs₁ : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c₁ a₁)
    (ht₁ : ∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (c₁ u) (a₁ u))
    (hs₂ : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c₂ a₂)
    (ht₂ : ∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (c₂ u) (a₂ u)) {H₁ H₂ : ℝ → ℝ → ℝ}
    (hH₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₁ q.1 q.2) (hd₁ : ∀ u t, 0 < deriv (H₁ u) t)
    (hH₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₂ q.1 q.2) (hd₂ : ∀ u t, 0 < deriv (H₂ u) t)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet (c₁ u) (a₁ u),
      ∀ q ∈ bandSystemSet (c₂ u) (a₂ u), H₁ u p.2 ≠ H₂ u q.2) :
    IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun u => Fin.append (fun i => Prod.map id (H₁ u) ∘ c₁ u i)
          (fun i => Prod.map id (H₂ u) ∘ c₂ u i))
        (fun u => Fin.append (fun j => Prod.map id (H₁ u) ∘ a₁ u j)
          (fun j => Prod.map id (H₂ u) ∘ a₂ u j)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V
        (Fin.append (fun i => Prod.map id (H₁ u) ∘ c₁ u i) (fun i => Prod.map id (H₂ u) ∘ c₂ u i))
        (Fin.append (fun j => Prod.map id (H₁ u) ∘ a₁ u j)
          (fun j => Prod.map id (H₂ u) ∘ a₂ u j)) := by
  have hsm : ∀ {Hf : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : ℝ × ℝ => Hf q.1 q.2) →
      ∀ u, ContDiff ℝ ∞ (Hf u) := fun hH u => hH.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨isSmoothBandDeformation_append (isSmoothBandDeformation_push hs₁ hH₁)
    (isSmoothBandDeformation_push hs₂ hH₂), fun u hu => ?_⟩
  refine ((ht₁ u hu).prodMap_id (hsm hH₁ u) (hd₁ u)).append
    ((ht₂ u hu).prodMap_id (hsm hH₂ u) (hd₂ u)) ?_
  rw [bandSystemSet_comp, bandSystemSet_comp, disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  exact hsep u hu p hp q hq (congrArg Prod.snd he).symm

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

namespace Link

/-- A generalized framed link is isotopic to itself. -/
theorem isotopicB_refl (L : Link V) : L.IsotopicB L := by
  obtain ⟨n, m, c, a, h, e⟩ := L.2
  exact ⟨n, m, fun _ => c, fun _ => a, h.isSmoothBandDeformation_const, fun _ _ => h, e, e⟩

/-- Isotopies of two links combine to an isotopy of their unions in layers. -/
theorem isotopicB_layers {T₁ T₁' T₂ T₂' : Link V} (h₁ : T₁.IsotopicB T₁')
    (h₂ : T₂.IsotopicB T₂') {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hd₁ : ∀ t, 0 < deriv g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hd₂ : ∀ t, 0 < deriv g₂ t) (hsep : ∀ s t, g₁ s ≠ g₂ t)
    (U U' : Link V) (hU : U.1 = Prod.map id g₁ '' T₁.1 ∪ Prod.map id g₂ '' T₂.1)
    (hU' : U'.1 = Prod.map id g₁ '' T₁'.1 ∪ Prod.map id g₂ '' T₂'.1) : U.IsotopicB U' := by
  obtain ⟨n₁, m₁, c₁, a₁, hs₁, ht₁, e₁, e₁'⟩ := h₁
  obtain ⟨n₂, m₂, c₂, a₂, hs₂, ht₂, e₂, e₂'⟩ := h₂
  have hc₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => g₁ q.2 := hg₁.comp contDiff_snd
  have hc₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => g₂ q.2 := hg₂.comp contDiff_snd
  obtain ⟨hs, ht⟩ := linkParam_layers_deformation (H₁ := fun _ => g₁) (H₂ := fun _ => g₂) hs₁ ht₁
    hs₂ ht₂ hc₁ (fun _ => hd₁) hc₂ (fun _ => hd₂) fun _ _ p _ q _ => hsep p.2 q.2
  refine ⟨n₁ + n₂, m₁ + m₂, _, _, hs, ht, ?_, ?_⟩
  · rw [hU, e₁, e₂]
    simp only [bandSystemSet_append, bandSystemSet_comp]
  · rw [hU', e₁', e₂']
    simp only [bandSystemSet_append, bandSystemSet_comp]

/-- A link moved along a jointly smooth family of height changes with positive derivatives is an
isotopy between its images at the times `0` and `1`. -/
theorem isotopicB_push (T U U' : Link V) {Hf : ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => Hf q.1 q.2) (hd : ∀ u t, 0 < deriv (Hf u) t)
    (hU : U.1 = Prod.map id (Hf 0) '' T.1) (hU' : U'.1 = Prod.map id (Hf 1) '' T.1) :
    U.IsotopicB U' := by
  obtain ⟨n, m, c, a, h, e⟩ := T.2
  have hsm : ∀ u, ContDiff ℝ ∞ (Hf u) := fun u => hH.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨n, m, fun u i => Prod.map id (Hf u) ∘ c i, fun u j => Prod.map id (Hf u) ∘ a j,
    isSmoothBandDeformation_push h.isSmoothBandDeformation_const hH,
    fun u _ => h.prodMap_id (hsm u) (hd u), ?_, ?_⟩
  · rw [hU, e, bandSystemSet_comp]
  · rw [hU', e, bandSystemSet_comp]

/-- Isotopic links have isotopic stacks above a given link. -/
theorem stack_isotopicB_left {T₁ T₁' : Link V} (T₂ : Link V) (h : T₁.IsotopicB T₁') :
    (T₁.stack T₂).IsotopicB (T₁'.stack T₂) :=
  isotopicB_layers h (isotopicB_refl T₂) Height.contDiff_up Height.deriv_up_pos
    Height.contDiff_down Height.deriv_down_pos Height.up_ne_down _ _ rfl rfl

/-- Isotopic links have isotopic stacks below a given link. -/
theorem stack_isotopicB_right (T₁ : Link V) {T₂ T₂' : Link V} (h : T₂.IsotopicB T₂') :
    (T₁.stack T₂).IsotopicB (T₁.stack T₂') :=
  isotopicB_layers (isotopicB_refl T₁) h Height.contDiff_up Height.deriv_up_pos
    Height.contDiff_down Height.deriv_down_pos Height.up_ne_down _ _ rfl rfl

/-- Stacking generalized framed links is associative up to isotopy. -/
theorem stack_assoc_isotopicB (T₁ T₂ T₃ : Link V) :
    ((T₁.stack T₂).stack T₃).IsotopicB (T₁.stack (T₂.stack T₃)) := by
  obtain ⟨n₁, m₁, c₁, a₁, ht₁, hB₁⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, ht₂, hB₂⟩ := T₂.2
  obtain ⟨n₃, m₃, c₃, a₃, ht₃, hB₃⟩ := T₃.2
  obtain ⟨hs₂₃, ht₂₃⟩ := linkParam_layers_deformation (H₁ := Height.assocMid)
    (H₂ := Height.assocBot) ht₂.isSmoothBandDeformation_const (fun _ _ => ht₂)
    ht₃.isSmoothBandDeformation_const (fun _ _ => ht₃) Height.contDiff_assocMid
    Height.deriv_assocMid_pos Height.contDiff_assocBot Height.deriv_assocBot_pos
    fun u _ p _ q _ => Height.assocMid_ne_assocBot u p.2 q.2
  obtain ⟨hs, ht⟩ := linkParam_layers_deformation (H₁ := Height.assocTop) (H₂ := fun _ => id)
    ht₁.isSmoothBandDeformation_const (fun _ _ => ht₁) hs₂₃ ht₂₃ Height.contDiff_assocTop
    Height.deriv_assocTop_pos contDiff_snd (fun _ => Height.deriv_id_pos) (by
      intro u _ p _ q hq
      rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp] at hq
      rcases hq with ⟨q', _, rfl⟩ | ⟨q', _, rfl⟩
      · exact Height.assocTop_ne_assocMid u p.2 q'.2
      · exact Height.assocTop_ne_assocBot u p.2 q'.2)
  have e0t : Height.assocTop 0 = Height.up ∘ Height.up := funext Height.assocTop_zero
  have e0m : Height.assocMid 0 = Height.up ∘ Height.down := funext Height.assocMid_zero
  have e0b : Height.assocBot 0 = Height.down := funext Height.assocBot_zero
  have e1t : Height.assocTop 1 = Height.up := funext Height.assocTop_one
  have e1m : Height.assocMid 1 = Height.down ∘ Height.up := funext Height.assocMid_one
  have e1b : Height.assocBot 1 = Height.down ∘ Height.down := funext Height.assocBot_one
  have hcomp : ∀ f g : ℝ → ℝ, Prod.map (id : Sbar → Sbar) (f ∘ g) =
      Prod.map (id : Sbar → Sbar) f ∘ Prod.map (id : Sbar → Sbar) g := fun f g => by
    rw [Prod.map_comp_map, Function.id_comp]
  refine ⟨n₁ + (n₂ + n₃), m₁ + (m₂ + m₃), _, _, hs, ht, ?_, ?_⟩
  · simp only [stack, hB₁, hB₂, hB₃, bandSystemSet_append, bandSystemSet_comp, e0t, e0m, e0b,
      hcomp, image_comp, image_union, Prod.map_id, image_id, union_assoc]
  · simp only [stack, hB₁, hB₂, hB₃, bandSystemSet_append, bandSystemSet_comp, e1t, e1m, e1b,
      hcomp, image_comp, image_union, Prod.map_id, image_id]

/-- A link stacked above the empty link is isotopic to itself. -/
theorem stack_empty_isotopicB (T : Link V) : (T.stack (Link.empty V)).IsotopicB T := by
  refine isotopicB_push T _ _ Height.contDiff_unitUp Height.deriv_unitUp_pos ?_ ?_
  · have e : Height.unitUp 0 = Height.up := funext Height.unitUp_zero
    rw [e]
    simp [stack, empty]
  · have e : Height.unitUp 1 = id := funext Height.unitUp_one
    rw [e]
    simp

/-- A link stacked below the empty link is isotopic to itself. -/
theorem empty_stack_isotopicB (T : Link V) : ((Link.empty V).stack T).IsotopicB T := by
  refine isotopicB_push T _ _ Height.contDiff_unitDown Height.deriv_unitDown_pos ?_ ?_
  · have e : Height.unitDown 0 = Height.down := funext Height.unitDown_zero
    rw [e]
    simp [stack, empty]
  · have e : Height.unitDown 1 = id := funext Height.unitDown_one
    rw [e]
    simp

end Link

/-- The monoid of isotopy classes of generalized framed links: the product is induced by stacking
and the unit is the class of the empty link. -/
@[reducible] def LinkClass.monoid : Monoid (LinkClass V) where
  mul := Quot.map₂ Link.stack (fun T₁ _ _ h => Link.stack_isotopicB_right T₁ h)
    (fun _ _ T₂ h => Link.stack_isotopicB_left T₂ h)
  one := Quot.mk _ (Link.empty V)
  mul_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact Quot.sound (Link.stack_assoc_isotopicB a b c)
  one_mul a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (Link.empty_stack_isotopicB a)
  mul_one a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (Link.stack_empty_isotopicB a)

end Skein.RogerYang
