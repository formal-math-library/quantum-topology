import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Split
import Mathlib.Algebra.Order.Field.Basic

/-!
# Straightening bands in the cylinder

Disjoint essential bands inside `S¹ × (0, 1)` are carried to round bands at prescribed levels by
an isotopy that moves nothing outside: a shear `g` of the lower half band puts all of them there,
and the family `τ_c g τ_{-c} g⁻¹`, with `τ_c` the vertical translations, joins the identity to a
map that undoes `g` on that half.

## Main results

* `Canon.exists_straighten_bands`: a shear straightening the bands.
* `Canon.exists_straightening_family`: the isotopy.
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval

namespace Canon

/-- An injective continuous image of an open set of the cylinder in the cylinder is open. -/
theorem isOpen_image_cylinder {U : Set (Circle × ℝ)} (hU : IsOpen U)
    {f : Circle × ℝ → Circle × ℝ} (hf : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  let Pi : ℂ → Circle × ℝ := fun z => (circleDir z, Real.log ‖z‖)
  have hPP : ∀ x, Pi (expPolarPoint x) = x := fun x =>
    Prod.ext (circleDir_expPolarPoint x) (by simp [Pi, norm_expPolarPoint])
  have hne : ∀ z ∈ expPolarPoint '' U, z ≠ 0 := by
    rintro _ ⟨x, -, rfl⟩ h
    exact (Real.exp_pos x.2).ne' (by rw [← norm_expPolarPoint, h,
      norm_zero])
  have hPi : ContinuousOn Pi (expPolarPoint '' U) :=
    (continuousOn_circleDir.mono hne).prodMk
      (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (hne z hz))
  have hm : MapsTo Pi (expPolarPoint '' U) U := by rintro _ ⟨x, hx, rfl⟩; rwa [hPP]
  have h := isOpen_image_of_continuousOn_injOn
    (isOpenEmbedding_expPolarPoint.isOpenMap U hU)
    (f := expPolarPoint ∘ f ∘ Pi)
    (isOpenEmbedding_expPolarPoint.continuous.comp_continuousOn (hf.comp hPi hm))
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
      simp only [comp_apply, hPP] at he
      rw [hi hx hy (isOpenEmbedding_expPolarPoint.injective he)])
  have he : (expPolarPoint ∘ f ∘ Pi) '' (expPolarPoint '' U) = expPolarPoint '' (f '' U) := by
    rw [image_image, image_image]
    exact image_congr fun x _ => by simp [hPP]
  rw [he] at h
  have := h.preimage isOpenEmbedding_expPolarPoint.continuous
  rwa [preimage_image_eq _ isOpenEmbedding_expPolarPoint.injective] at this

/-- The circle at one level of the cylinder. -/
def circleAtLevel (t : ℝ) : C(Circle, Circle × ℝ) := ⟨fun u => (u, t), by fun_prop⟩

@[simp] lemma circleAtLevel_apply (t : ℝ) (u : Circle) : circleAtLevel t u = (u, t) := rfl

lemma range_circleAtLevel (t : ℝ) :
    range (circleAtLevel t) = (univ : Set Circle) ×ˢ ({t} : Set ℝ) := by
  ext ⟨u, s⟩; simp [circleAtLevel, eq_comm]

/-- An embedded band in the open band of the cylinder whose core circle is not null-homotopic. -/
structure IsEssentialBand (lo hi : ℝ) (E : C(Circle × ℝ, Circle × ℝ)) : Prop where
  injOn : InjOn E (cylinderBand (-1) 1)
  snd_mem : ∀ x ∈ cylinderBand (-1) 1, (E x).2 ∈ Ioo lo hi
  not_nullhomotopic : ¬ (E.comp (circleAtLevel 0)).Nullhomotopic

namespace IsEssentialBand

variable {lo hi lo' hi' : ℝ} {E : C(Circle × ℝ, Circle × ℝ)}

lemma not_nullhomotopic_level (hE : IsEssentialBand lo hi E) (t : ℝ) :
    ¬ (E.comp (circleAtLevel t)).Nullhomotopic := by
  rintro ⟨y, hy⟩
  refine hE.not_nullhomotopic ⟨y, ContinuousMap.Homotopic.trans ?_ hy⟩
  refine ⟨⟨⟨fun p => E (p.2, (p.1 : ℝ) * t), by fun_prop⟩, fun u => ?_, fun u => ?_⟩⟩ <;> simp

lemma injective_level (hE : IsEssentialBand lo hi E) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    Injective (E.comp (circleAtLevel t)) := fun u v h =>
  congrArg Prod.fst (hE.injOn (mem_cylinderBand.2 ht) (mem_cylinderBand.2 ht)
    (x₁ := (u, t)) (x₂ := (v, t)) h)

lemma comp_homeomorph (hE : IsEssentialBand lo hi E) (g : Circle × ℝ ≃ₜ Circle × ℝ)
    (hg : ∀ x ∈ cylinderBand (-1) 1, (g (E x)).2 ∈ Ioo lo' hi') :
    IsEssentialBand lo' hi' ((g : C(Circle × ℝ, Circle × ℝ)).comp E) where
  injOn x hx y hy h := hE.injOn hx hy (g.injective h)
  snd_mem := hg
  not_nullhomotopic hn := hE.not_nullhomotopic (by
    have := hn.comp_right (g.symm : C(Circle × ℝ, Circle × ℝ))
    convert this using 1
    ext u <;> simp)

end IsEssentialBand

lemma IsBandShear.image_level_of_le {lo hi c : ℝ} {g : Circle × ℝ ≃ₜ Circle × ℝ}
    (hg : IsBandShear lo hi g) (hc : c ≤ lo) :
    g '' (univ ×ˢ {c}) = (univ : Set Circle) ×ˢ ({c} : Set ℝ) := by
  have hfix : ∀ x ∈ (univ : Set Circle) ×ˢ ({c} : Set ℝ), g x = x := fun x hx =>
    hg.apply_of_le x ((le_of_eq hx.2).trans hc)
  rw [image_congr hfix, image_id']

lemma IsBandShear.image_level_of_ge {lo hi c : ℝ} {g : Circle × ℝ ≃ₜ Circle × ℝ}
    (hg : IsBandShear lo hi g) (hc : hi ≤ c) :
    g '' (univ ×ˢ {c}) = (univ : Set Circle) ×ˢ ({c} : Set ℝ) := by
  obtain ⟨Q, hQ⟩ := hg.exists_top
  rw [← range_circleAtLevel, ← range_comp, show g ∘ circleAtLevel c = circleAtLevel c ∘ Q from
    funext fun u => hQ (u, c) hc, Q.surjective.range_comp]

/-- Preconnected sets of levels on neither side of a value. -/
lemma forall_lt_or_forall_gt_of_isPreconnected {S : Set ℝ} (hS : IsPreconnected S) {a : ℝ}
    (ha : a ∉ S) : (∀ x ∈ S, x < a) ∨ ∀ x ∈ S, a < x := by
  by_contra! h
  obtain ⟨⟨x, hx, hxa⟩, y, hy, hya⟩ := h
  exact ha (hS.Icc_subset hy hx ⟨hya, hxa⟩)

/-- An essential band has its two edges at two levels, after a shear. -/
theorem exists_isBandShear_image_levels {lo hi : ℝ} (hlh : lo < hi)
    {E : C(Circle × ℝ, Circle × ℝ)} (hE : IsEssentialBand lo hi E) :
    ∃ h : Circle × ℝ ≃ₜ Circle × ℝ, IsBandShear lo hi h ∧
      ∃ a b η : ℝ, lo < a ∧ a < b ∧ b < hi ∧ (η = 1 ∨ η = -1) ∧
        h '' (univ ×ˢ {a}) = range (E.comp (circleAtLevel (-η))) ∧
        h '' (univ ×ˢ {b}) = range (E.comp (circleAtLevel η)) := by
  have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨m, hm, g, hg, hgJ⟩ := exists_isBandShear_image_level hlh (E.comp (circleAtLevel (-1)))
    (hE.injective_level h1) (fun u => hE.snd_mem _ (mem_cylinderBand.2 h1))
    (hE.not_nullhomotopic_level _)
  set S : Set ℝ := (fun x => (g.symm (E x)).2) '' (univ ×ˢ Ioc (-1 : ℝ) 1) with hS
  have hSp : IsPreconnected S :=
    (isPreconnected_univ.prod isPreconnected_Ioc).image _ (by fun_prop : Continuous _).continuousOn
  have hmS : m ∉ S := by
    rintro ⟨⟨u, t⟩, ⟨-, ht⟩, hx⟩
    obtain ⟨v, hv⟩ : E (u, t) ∈ range (E.comp (circleAtLevel (-1))) :=
      hgJ ▸ ⟨g.symm (E (u, t)), ⟨trivial, hx⟩, g.apply_symm_apply _⟩
    exact ht.1.ne (congrArg Prod.snd (hE.injOn (mem_cylinderBand.2 h1)
      (mem_cylinderBand.2 ⟨ht.1.le, ht.2⟩) (x₁ := (v, -1)) (x₂ := (u, t)) hv))
  let J : C(Circle, Circle × ℝ) :=
    (g.symm : C(Circle × ℝ, Circle × ℝ)).comp (E.comp (circleAtLevel 1))
  have hJi : Injective J := g.symm.injective.comp (hE.injective_level ⟨by norm_num, le_rfl⟩)
  have hJn : ¬ J.Nullhomotopic := fun hn => hE.not_nullhomotopic_level 1 (by
    have := hn.comp_right (g : C(Circle × ℝ, Circle × ℝ))
    convert this using 1
    ext u <;> simp [J])
  have hJm : ∀ u, (J u).2 ∈ Ioo lo hi := fun u => by
    rw [← hg.snd_mem_Ioo_iff]
    simpa [J] using hE.snd_mem (u, 1) (mem_cylinderBand.2 ⟨by norm_num, le_rfl⟩)
  have hJS : ∀ u, (J u).2 ∈ S := fun u => ⟨(u, 1), ⟨trivial, by norm_num⟩, rfl⟩
  have hJr : g '' range J = range (E.comp (circleAtLevel 1)) := by
    rw [← range_comp]
    exact congrArg range (funext fun u => g.apply_symm_apply _)
  rcases forall_lt_or_forall_gt_of_isPreconnected hSp hmS with hside | hside
  · obtain ⟨m', hm', g', hg', hgJ'⟩ := exists_isBandShear_image_level hm.1 J hJi
      (fun u => ⟨(hJm u).1, hside _ (hJS u)⟩) hJn
    refine ⟨g'.trans g, (hg'.mono le_rfl hm.2.le).trans hg, m', m, -1, hm'.1, hm'.2, hm.2,
      Or.inr rfl, ?_, ?_⟩
    · rw [show ⇑(g'.trans g) = g ∘ g' from rfl, image_comp, hgJ', hJr, neg_neg]
    · rw [show ⇑(g'.trans g) = g ∘ g' from rfl, image_comp, hg'.image_level_of_ge le_rfl, hgJ]
  · obtain ⟨m', hm', g', hg', hgJ'⟩ := exists_isBandShear_image_level hm.2 J hJi
      (fun u => ⟨hside _ (hJS u), (hJm u).2⟩) hJn
    refine ⟨g'.trans g, (hg'.mono hm.1.le le_rfl).trans hg, m, m', 1, hm.1, hm'.1, hm'.2,
      Or.inl rfl, ?_, ?_⟩
    · rw [show ⇑(g'.trans g) = g ∘ g' from rfl, image_comp, hg'.image_level_of_le le_rfl, hgJ]
    · rw [show ⇑(g'.trans g) = g ∘ g' from rfl, image_comp, hgJ', hJr]

/-- An essential band is round after a shear. -/
theorem exists_straighten_band {lo hi : ℝ} (hlh : lo < hi) {E : C(Circle × ℝ, Circle × ℝ)}
    (hE : IsEssentialBand lo hi E) :
    ∃ g : Circle × ℝ ≃ₜ Circle × ℝ, IsBandShear lo hi g ∧
      ∃ p q η : ℝ, lo < p ∧ p < q ∧ q < hi ∧ (η = 1 ∨ η = -1) ∧
        ∃ θ : Circle ≃ₜ Circle, ∀ u, ∀ t ∈ Icc (-1 : ℝ) 1,
          E (θ u, t) = g (u, (p + q) / 2 + η * t * ((q - p) / 2)) := by
  obtain ⟨h, hh, a, b, η, hla, hab, hbh, hη, hA, hB⟩ := exists_isBandShear_image_levels hlh hE
  have hflip : ∀ t ∈ Icc (-1 : ℝ) 1, η * t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    rcases hη with rfl | rfl
    · rwa [one_mul]
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  let E' : Circle × ℝ → Circle × ℝ := fun x => h.symm (E (x.1, η * x.2))
  have hc : Continuous E' := by fun_prop
  have hi' : InjOn E' (cylinderBand (-1) 1) := fun x hx y hy hxy => by
    have := hE.injOn (mem_cylinderBand.2 (hflip _ (mem_cylinderBand.1 hx)))
      (mem_cylinderBand.2 (hflip _ (mem_cylinderBand.1 hy))) (x₁ := (x.1, η * x.2))
      (x₂ := (y.1, η * y.2)) (h.symm.injective hxy)
    exact Prod.ext (congrArg Prod.fst this :) (mul_left_cancel₀ hη0 (congrArg Prod.snd this :))
  have hedge : ∀ (t c : ℝ), h '' (univ ×ˢ {c}) = range (E.comp (circleAtLevel (η * t))) →
      range (fun u => E' (u, t)) = (univ : Set Circle) ×ˢ ({c} : Set ℝ) := fun t c hct => by
    rw [show range (fun u => E' (u, t)) = h.symm '' range (E.comp (circleAtLevel (η * t))) from
      range_comp h.symm (E.comp (circleAtLevel (η * t))), ← hct, ← image_comp, h.symm_comp_self,
      image_id]
  have ha' := hedge (-1) a (by rwa [mul_neg_one])
  have hb' := hedge 1 b (by rwa [mul_one])
  have hlev : ∀ u, (E' (u, -1)).2 = a ∧ (E' (u, 1)).2 = b := fun u =>
    ⟨((ha' ▸ mem_range_self u : E' (u, -1) ∈ (univ : Set Circle) ×ˢ ({a} : Set ℝ))).2,
      ((hb' ▸ mem_range_self u : E' (u, 1) ∈ (univ : Set Circle) ×ˢ ({b} : Set ℝ))).2⟩
  -- the open band fills the open gap
  set O : Set (Circle × ℝ) := univ ×ˢ Ioo (-1 : ℝ) 1 with hO
  have hOsub : O ⊆ cylinderBand (-1) 1 := prod_mono Subset.rfl Ioo_subset_Icc_self
  have hOlev : ∀ x ∈ O, ∀ t : ℝ, (t = -1 ∨ t = 1) → ∀ u, E' x ≠ E' (u, t) :=
      fun x hx t ht u he => by
    have ht' : (u, t) ∈ cylinderBand (-1) 1 :=
      mem_cylinderBand.2 (by rcases ht with rfl | rfl <;> norm_num)
    have := congrArg Prod.snd (hi' (hOsub hx) ht' he)
    have hx2 : x.2 ∈ Ioo (-1 : ℝ) 1 := hx.2
    rcases ht with rfl | rfl <;> simp only at this <;> linarith [hx2.1, hx2.2]
  have hSp : IsPreconnected ((fun x => (E' x).2) '' O) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _ (by fun_prop : Continuous _).continuousOn
  have hnot : a ∉ (fun x => (E' x).2) '' O ∧ b ∉ (fun x => (E' x).2) '' O := by
    constructor <;> rintro ⟨x, hx, hxe⟩
    · obtain ⟨u, hu⟩ : E' x ∈ range fun u => E' (u, -1) := ha'.symm ▸ ⟨trivial, hxe⟩
      exact hOlev x hx _ (Or.inl rfl) u hu.symm
    · obtain ⟨u, hu⟩ : E' x ∈ range fun u => E' (u, 1) := hb'.symm ▸ ⟨trivial, hxe⟩
      exact hOlev x hx _ (Or.inr rfl) u hu.symm
  have hclO : closure O = cylinderBand (-1) 1 := by
    rw [hO, closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]; rfl
  have hside : ∀ {C : Set ℝ}, IsClosed C → (∀ x ∈ O, (E' x).2 ∈ C) → a ∈ C ∧ b ∈ C := by
    intro C hC h'
    have hall : ∀ x ∈ closure O, (E' x).2 ∈ C := fun x hx =>
      (hC.preimage (continuous_snd.comp hc)).closure_subset_iff.2 h' hx
    rw [hclO] at hall
    exact ⟨(hlev 1).1 ▸ hall _ (mem_cylinderBand.2 (by norm_num)),
      (hlev 1).2 ▸ hall _ (mem_cylinderBand.2 (by norm_num))⟩
  have hOmid : ∀ x ∈ O, (E' x).2 ∈ Ioo a b := by
    rcases forall_lt_or_forall_gt_of_isPreconnected hSp hnot.1 with h' | h'
    · exact absurd (hside isClosed_Iic fun x hx => (h' _ (mem_image_of_mem _ hx)).le).2 hab.not_ge
    rcases forall_lt_or_forall_gt_of_isPreconnected hSp hnot.2 with h'' | h''
    · exact fun x hx => ⟨h' _ (mem_image_of_mem _ hx), h'' _ (mem_image_of_mem _ hx)⟩
    · exact absurd (hside isClosed_Ici fun x hx => (h'' _ (mem_image_of_mem _ hx)).le).1 hab.not_ge
  have hfill : (univ : Set Circle) ×ˢ Ioo a b ⊆ E' '' O := by
    refine (isPreconnected_univ.prod isPreconnected_Ioo).subset_left_of_subset_union
      (isOpen_image_cylinder (isOpen_univ.prod isOpen_Ioo) hc.continuousOn (hi'.mono hOsub))
      ((isCompact_cylinderBand (-1) 1).image hc).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono hOsub)) (fun y hy => ?_)
      ⟨E' (1, 0), ⟨trivial, hOmid _ ⟨trivial, by norm_num⟩⟩,
        mem_image_of_mem _ ⟨trivial, by norm_num⟩⟩
    refine (em (y ∈ E' '' cylinderBand (-1) 1)).imp ?_ id
    rintro ⟨⟨u, t⟩, ht, rfl⟩
    obtain ⟨ht₁, ht₂⟩ := mem_cylinderBand.1 ht
    have hy2 : (E' (u, t)).2 ∈ Ioo a b := hy.2
    refine mem_image_of_mem _ ⟨trivial, ht₁.lt_of_ne ?_, ht₂.lt_of_ne ?_⟩ <;> intro he
    · rw [show t = -1 from he.symm, (hlev u).1] at hy2; exact hy2.1.false
    · rw [show t = 1 from he, (hlev u).2] at hy2; exact hy2.2.false
  -- parametrise the gap
  let q₀ : Circle → Circle := fun u => (E' (u, -1)).1
  have hq₀ : ∀ u, E' (u, -1) = (q₀ u, a) := fun u => Prod.ext rfl (hlev u).1
  have hq₀b : Bijective q₀ := by
    refine ⟨fun u v huv => congrArg Prod.fst (hi' (mem_cylinderBand.2 (by norm_num))
      (mem_cylinderBand.2 (by norm_num)) (x₁ := (u, -1)) (x₂ := (v, -1))
      (by rw [hq₀, hq₀, huv])), fun v => ?_⟩
    obtain ⟨u, hu⟩ : (v, a) ∈ range fun u => E' (u, -1) := ha'.symm ▸ ⟨trivial, rfl⟩
    exact ⟨u, congrArg Prod.fst hu⟩
  have hq₀c : Continuous q₀ := by fun_prop
  let θ : Circle ≃ₜ Circle :=
    (hq₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q₀ hq₀b)).symm
  have hθ : ∀ u, E' (θ u, -1) = (u, a) := fun u => by
    rw [hq₀]
    exact Prod.ext (θ.symm_apply_apply u) rfl
  have hba : (0 : ℝ) < (b - a) / 2 := by linarith
  let F : Circle × ℝ → Circle × ℝ := fun x => E' (θ x.1, (x.2 - (a + b) / 2) / ((b - a) / 2))
  have hpar : ∀ x ∈ cylinderBand a b,
      (x.2 - (a + b) / 2) / ((b - a) / 2) ∈ Icc (-1 : ℝ) 1 := fun x hx => by
    obtain ⟨h₁, h₂⟩ := mem_cylinderBand.1 hx
    constructor
    · rw [le_div_iff₀ hba]; linarith
    · rw [div_le_iff₀ hba]; linarith
  obtain ⟨φ, hφ, hφF⟩ : ∃ φ, IsBandShear a b φ ∧ EqOn φ F (cylinderBand a b) := by
    refine exists_isBandShear_of_image_eq hab (by fun_prop : Continuous F).continuousOn
      (fun x hx y hy hxy => ?_) (Subset.antisymm ?_ fun y hy => ?_) (fun u => ?_) fun u => ?_
    · have := hi' (mem_cylinderBand.2 (hpar x hx)) (mem_cylinderBand.2 (hpar y hy))
        (x₁ := (θ x.1, (x.2 - (a + b) / 2) / ((b - a) / 2)))
        (x₂ := (θ y.1, (y.2 - (a + b) / 2) / ((b - a) / 2))) hxy
      refine Prod.ext (θ.injective (congrArg Prod.fst this :)) ?_
      have h2 : (x.2 - (a + b) / 2) / ((b - a) / 2) = (y.2 - (a + b) / 2) / ((b - a) / 2) :=
        congrArg Prod.snd this
      linarith [(div_left_inj' hba.ne').1 h2]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h₁, h₂⟩ := hpar x hx
      rcases h₁.eq_or_lt with h' | h'
      · exact mem_cylinderBand.2 (by simp only [F, ← h', (hlev _).1]; exact ⟨le_rfl, hab.le⟩)
      rcases h₂.eq_or_lt with h'' | h''
      · exact mem_cylinderBand.2 (by simp only [F, h'', (hlev _).2]; exact ⟨hab.le, le_rfl⟩)
      · exact mem_cylinderBand.2 ((hOmid _ ⟨trivial, h', h''⟩).imp le_of_lt le_of_lt)
    · obtain ⟨x, hx, rfl⟩ : y ∈ E' '' cylinderBand (-1) 1 := by
        obtain ⟨h₁, h₂⟩ := mem_cylinderBand.1 hy
        rcases h₁.eq_or_lt with h' | h'
        · obtain ⟨u, hu⟩ : y ∈ range fun u => E' (u, -1) := ha'.symm ▸ ⟨trivial, h'.symm⟩
          exact ⟨(u, -1), mem_cylinderBand.2 (by norm_num), hu⟩
        rcases h₂.eq_or_lt with h'' | h''
        · obtain ⟨u, hu⟩ : y ∈ range fun u => E' (u, 1) := hb'.symm ▸ ⟨trivial, h''⟩
          exact ⟨(u, 1), mem_cylinderBand.2 (by norm_num), hu⟩
        · exact image_mono hOsub (hfill ⟨trivial, h', h''⟩)
      obtain ⟨h₁, h₂⟩ := mem_cylinderBand.1 hx
      refine ⟨(θ.symm x.1, (a + b) / 2 + x.2 * ((b - a) / 2)),
        mem_cylinderBand.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
      simp only [F, θ.apply_symm_apply]
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hba.ne']
    · simp only [F]
      rw [show (a - (a + b) / 2) / ((b - a) / 2) = -1 by
        rw [div_eq_iff hba.ne']; ring, hθ]
    · simp only [F]
      rw [show (b - (a + b) / 2) / ((b - a) / 2) = 1 by
        rw [div_eq_iff hba.ne']; ring, (hlev _).2]
  refine ⟨φ.trans h, (hφ.mono hla.le hbh.le).trans hh, a, b, η, hla, hab, hbh, hη, θ,
    fun u t ht => ?_⟩
  have hst := hflip t ht
  rw [Homeomorph.trans_apply, hφF (mem_cylinderBand.2
    ⟨by nlinarith [hst.1], by nlinarith [hst.2]⟩ :
      (u, (a + b) / 2 + η * t * ((b - a) / 2)) ∈ cylinderBand a b)]
  simp only [F, E', add_sub_cancel_left, mul_div_cancel_right₀ _ hba.ne', h.apply_symm_apply]
  rcases hη with rfl | rfl <;> simp

/-- **Straightening**: disjoint essential bands in a band of the cylinder are carried by a shear of
it to round bands at prescribed levels. -/
theorem exists_straighten_bands {ι : Type*} (k : ℕ) : ∀ {lo hi : ℝ}, lo < hi → ∀ (s : Finset ι),
    s.card = k → ∀ (E : ι → C(Circle × ℝ, Circle × ℝ)), (∀ i ∈ s, IsEssentialBand lo hi (E i)) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (E i '' cylinderBand (-1) 1) (E j '' cylinderBand (-1) 1)) →
    ∀ (c : ℕ → ℝ) (w : ℝ), 0 < w → (∀ j < k, lo < c j - w ∧ c j + w < hi) →
    (∀ i j, i < j → j < k → c i + w < c j - w) →
    ∃ g : Circle × ℝ ≃ₜ Circle × ℝ, IsBandShear lo hi g ∧
      ∃ (π : ι → ℕ) (η : ι → ℝ) (θ : ι → Circle ≃ₜ Circle), InjOn π s ∧ ∀ i ∈ s,
        π i < k ∧ (η i = 1 ∨ η i = -1) ∧ ∀ u, ∀ t ∈ Icc (-1 : ℝ) 1,
          E i (θ i u, t) = g (u, c (π i) + η i * w * t) := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro lo hi hlh s hk E hE hd c w hw hc hcc
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact ⟨Homeomorph.refl _, .refl lo hi, fun _ => 0, fun _ => 1, fun _ => Homeomorph.refl _,
      by simp, by simp⟩
  obtain ⟨g₀, hg₀, p, q, η₀, hp, hpq, hq, hη₀, θ₀, hθ₀⟩ := exists_straighten_band hlh (hE i₀ hi₀)
  set r := s.erase i₀ with hr
  have hrs : ∀ i ∈ r, i ∈ s ∧ i ≠ i₀ := fun i hi =>
    ⟨Finset.mem_of_mem_erase hi, Finset.ne_of_mem_erase hi⟩
  let lev : ι → Set ℝ := fun i => (fun x => (g₀.symm (E i x)).2) '' cylinderBand (-1) 1
  have havoid : ∀ i ∈ r, Disjoint (lev i) (Icc p q) := fun i hi => by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hm
    refine disjoint_left.1 (hd i (hrs i hi).1 i₀ hi₀ (hrs i hi).2) (mem_image_of_mem _ hx) ?_
    set y := g₀.symm (E i x) with hy
    set t := η₀ * ((y.2 - (p + q) / 2) / ((q - p) / 2)) with ht
    have hpq' : (0 : ℝ) < (q - p) / 2 := by linarith
    have h₁ : -1 ≤ (y.2 - (p + q) / 2) / ((q - p) / 2) := by
      rw [le_div_iff₀ hpq']; linarith [hm.1]
    have h₂ : (y.2 - (p + q) / 2) / ((q - p) / 2) ≤ 1 := by
      rw [div_le_iff₀ hpq']; linarith [hm.2]
    have ht' : t ∈ Icc (-1 : ℝ) 1 := by
      rcases hη₀ with h' | h' <;> rw [ht, h'] <;> constructor <;> linarith
    refine ⟨(θ₀ y.1, t), mem_cylinderBand.2 ht', ?_⟩
    rw [hθ₀ _ t ht', show (p + q) / 2 + η₀ * t * ((q - p) / 2) = y.2 by
      rw [ht, ← mul_assoc, show η₀ * η₀ = 1 by rcases hη₀ with h' | h' <;> rw [h'] <;> norm_num,
        one_mul, div_mul_cancel₀ _ hpq'.ne']
      ring, Prod.mk.eta, hy,
      g₀.apply_symm_apply]
  have hlevp : ∀ i, IsPreconnected (lev i) := fun i =>
    (isPreconnected_univ.prod isPreconnected_Icc).image _ (by fun_prop : Continuous _).continuousOn
  let low : ι → Prop := fun i => ∀ x ∈ lev i, x < p
  have hhigh : ∀ i ∈ r, ¬ low i → ∀ x ∈ lev i, q < x := fun i hi hl => by
    have hn : ∀ z ∈ Icc p q, z ∉ lev i := fun z hz h => disjoint_left.1 (havoid i hi) h hz
    rcases forall_lt_or_forall_gt_of_isPreconnected (hlevp i) (hn p ⟨le_rfl, hpq.le⟩) with h | h
    · exact absurd h hl
    rcases forall_lt_or_forall_gt_of_isPreconnected (hlevp i) (hn q ⟨hpq.le, le_rfl⟩) with h' | h'
    · exact fun x hx => absurd hx (hn x ⟨(h x hx).le, (h' x hx).le⟩)
    · exact h'
  set L := r.filter low with hL
  set U := r.filter fun i => ¬ low i with hU
  set kL := L.card with hkL
  have hcard : kL + U.card + 1 = k := by
    rw [hkL, hL, hU, Finset.card_filter_add_card_filter_not, hr, Finset.card_erase_add_one hi₀, hk]
  have hkLk : kL < k := by omega
  set p' := c kL - w with hp'
  set q' := c kL + w with hq'
  obtain ⟨hlp, hqh⟩ : lo < p' ∧ q' < hi := hc kL hkLk
  have hpq' : p' < q' := by rw [hp', hq']; linarith
  obtain ⟨m, hm, hmo, hmaff⟩ := exists_levelIntervalMove hp hpq hq hlp hpq' hqh
  set H : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr m with hH
  have hmo' : ∀ z, z ∉ Ioo lo hi → m.symm z = z := fun z hz => m.symm_apply_eq.2 (hmo z hz).symm
  have hmp : m p = p' := by
    have := hmaff (-1) (by norm_num)
    rw [show (p + q) / 2 + -1 * ((q - p) / 2) = p by ring] at this
    rw [this]; ring
  have hmq : m q = q' := by
    have := hmaff 1 (by norm_num)
    rw [show (p + q) / 2 + 1 * ((q - p) / 2) = q by ring] at this
    rw [this]; ring
  set g₁ := H.symm.trans g₀ with hg₁def
  have hg₁ : IsBandShear lo hi g₁ := (isBandShear_levelChange hmo').trans hg₀
  let E' : ι → C(Circle × ℝ, Circle × ℝ) := fun i =>
    (g₁.symm : C(Circle × ℝ, Circle × ℝ)).comp (E i)
  have hlev' : ∀ i x, (E' i x).2 = m (g₀.symm (E i x)).2 := fun i x => rfl
  have hE' : ∀ i ∈ s, ∀ x ∈ cylinderBand (-1) 1, (E' i x).2 ∈ Ioo lo hi := fun i hi x hx => by
    rw [← hg₁.snd_mem_Ioo_iff]
    simpa [E'] using (hE i hi).snd_mem x hx
  have hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (E' i '' cylinderBand (-1) 1) (E' j '' cylinderBand (-1) 1) :=
    fun i hi j hj hij => by
    simp only [E', ContinuousMap.coe_comp, image_comp]
    exact (disjoint_image_iff g₁.symm.injective).2 (hd i hi j hj hij)
  have hLs : ∀ i ∈ L, i ∈ s := fun i hi => (hrs i (Finset.mem_filter.1 hi).1).1
  have hUs : ∀ i ∈ U, i ∈ s := fun i hi => (hrs i (Finset.mem_filter.1 hi).1).1
  obtain ⟨gL, hgL, πL, ηL, θL, hπL, hsL⟩ := ih kL hkLk hlp L rfl E'
    (fun i hi => (hE i (hLs i hi)).comp_homeomorph g₁.symm fun x hx => by
      refine ⟨(hE' i (hLs i hi) x hx).1, ?_⟩
      show (E' i x).2 < p'
      rw [hlev', ← hmp]
      exact hm ((Finset.mem_filter.1 hi).2 _ ⟨x, hx, rfl⟩))
    (fun i hi j hj => hdis i (hLs i hi) j (hLs j hj)) c w hw
    (fun j hj => ⟨(hc j (hj.trans hkLk)).1, hcc j kL hj hkLk⟩)
    (fun i j hij hj => hcc i j hij (hj.trans hkLk))
  obtain ⟨gU, hgU, πU, ηU, θU, hπU, hsU⟩ := ih U.card (by omega) hqh U rfl E'
    (fun i hi => (hE i (hUs i hi)).comp_homeomorph g₁.symm fun x hx => by
      refine ⟨?_, (hE' i (hUs i hi) x hx).2⟩
      show q' < (E' i x).2
      rw [hlev', ← hmq]
      exact hm (hhigh i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2 _ ⟨x, hx, rfl⟩))
    (fun i hi j hj => hdis i (hUs i hi) j (hUs j hj)) (fun j => c (kL + 1 + j)) w hw
    (fun j hj => ⟨hcc kL _ (by omega) (by omega), (hc _ (by omega)).2⟩)
    (fun i j hij hj => hcc _ _ (by omega) (by omega))
  obtain ⟨Q, hQ⟩ := hgL.exists_top
  have hg₁' : ∀ x, g₀ x = g₁ (H x) := fun x => by simp [g₁]
  refine ⟨(gL.trans gU).trans g₁,
    ((hgL.mono le_rfl (hpq'.trans hqh).le).trans (hgU.mono (hlp.trans hpq').le le_rfl)).trans hg₁,
    fun i => if i = i₀ then kL else if i ∈ L then πL i else kL + 1 + πU i,
    fun i => if i = i₀ then η₀ else if i ∈ L then ηL i else ηU i,
    fun i => if i = i₀ then Q.trans θ₀ else if i ∈ L then θL i else Q.trans (θU i), ?_, ?_⟩
  · intro i hi j hj hij
    have hcls : ∀ i ∈ s, i ≠ i₀ → i ∉ L → i ∈ U := fun i hi h₁ h₂ => by
      have : i ∈ r := Finset.mem_erase.2 ⟨h₁, hi⟩
      exact Finset.mem_filter.2 ⟨this, fun h => h₂ (Finset.mem_filter.2 ⟨this, h⟩)⟩
    simp only at hij
    split_ifs at hij with h₁ h₂ h₃ h₄ h₅ h₆ h₇
    all_goals first
      | exact h₁.trans h₂.symm
      | exact hπL ‹_› ‹_› hij
      | exact hπU (hcls i hi ‹_› ‹_›) (hcls j hj ‹_› ‹_›) (Nat.add_left_cancel hij)
      | (exfalso; first
          | (have := (hsL i ‹_›).1; omega)
          | (have := (hsL j ‹_›).1; omega)
          | omega)
  intro i hi
  by_cases h₁ : i = i₀
  · subst h₁
    simp only [if_pos]
    refine ⟨hkLk, hη₀, fun u t ht => ?_⟩
    have hst : η₀ * t ∈ Icc (-1 : ℝ) 1 := by
      rcases hη₀ with rfl | rfl
      · rwa [one_mul]
      · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hl : p' ≤ c kL + η₀ * w * t ∧ c kL + η₀ * w * t ≤ q' := by
      constructor <;> nlinarith [hst.1, hst.2]
    show E i (θ₀ (Q u), t) = g₁ (gU (gL (u, c kL + η₀ * w * t)))
    rw [hθ₀ _ t ht,
      hQ (u, c kL + η₀ * w * t) hl.1, hgU.apply_of_le (Q u, c kL + η₀ * w * t) hl.2, hg₁']
    refine congrArg g₁ (Prod.ext rfl ?_)
    show m ((p + q) / 2 + η₀ * t * ((q - p) / 2)) = _
    rw [hmaff _ hst, hp', hq']
    ring
  simp only [if_neg h₁]
  have hg₁E : ∀ x, g₁ (E' i x) = E i x := fun x => g₁.apply_symm_apply _
  by_cases h₂ : i ∈ L
  · simp only [if_pos h₂]
    obtain ⟨hπ, hη, hfac⟩ := hsL i h₂
    refine ⟨hπ.trans hkLk, hη, fun u t ht => ?_⟩
    have hlow : (E' i (θL i u, t)).2 ≤ q' := by
      refine (le_of_lt ?_).trans hpq'.le
      rw [hlev', ← hmp]
      exact hm ((Finset.mem_filter.1 h₂).2 _ ⟨(θL i u, t), mem_cylinderBand.2 ⟨ht.1, ht.2⟩, rfl⟩)
    show E i (θL i u, t) = g₁ (gU (gL (u, c (πL i) + ηL i * w * t)))
    rw [← hfac u t ht, hgU.apply_of_le _ hlow, hg₁E]
  · have hir : i ∈ r := Finset.mem_erase.2 ⟨h₁, hi⟩
    have hiU : i ∈ U := Finset.mem_filter.2 ⟨hir, fun h => h₂ (Finset.mem_filter.2 ⟨hir, h⟩)⟩
    simp only [if_neg h₂]
    obtain ⟨hπ, hη, hfac⟩ := hsU i hiU
    refine ⟨by omega, hη, fun u t ht => ?_⟩
    have hlv : p' ≤ c (kL + 1 + πU i) + ηU i * w * t := by
      have hst : -1 ≤ ηU i * t := by rcases hη with h | h <;> rw [h] <;> linarith [ht.1, ht.2]
      have := hcc kL (kL + 1 + πU i) (by omega) (by omega)
      nlinarith
    show E i (θU i (Q u), t) = g₁ (gU (gL (u, c (kL + 1 + πU i) + ηU i * w * t)))
    rw [hQ (u, _) hlv, ← hfac (Q u) t ht, hg₁E]

/-- The vertical translation of the cylinder. -/
def cylinderShift (δ : ℝ) (x : Circle × ℝ) : Circle × ℝ := (x.1, x.2 + δ)

/-- **Straightening isotopy**: disjoint essential bands inside `S¹ × (0, 1)` are moved to round
bands at prescribed levels by an isotopy that is fixed outside that band. -/
theorem exists_straightening_family {ι : Type*} [Fintype ι] (E : ι → C(Circle × ℝ, Circle × ℝ))
    (hE : ∀ i, IsEssentialBand 0 1 (E i))
    (hd : Pairwise fun i j => Disjoint (E i '' cylinderBand (-1) 1) (E j '' cylinderBand (-1) 1))
    (c : ℕ → ℝ) (w : ℝ) (hw : 0 < w)
    (hc : ∀ j < Fintype.card ι, 0 < c j - w ∧ c j + w < 1)
    (hcc : ∀ i j, i < j → j < Fintype.card ι → c i + w < c j - w) :
    ∃ Φ : I × (Circle × ℝ) ≃ₜ I × (Circle × ℝ), (∀ p, (Φ p).1 = p.1) ∧
      (∀ x, Φ (0, x) = (0, x)) ∧ (∀ p, p.2.2 ∉ Ioo (0 : ℝ) 1 → Φ p = p) ∧
      ∃ (π : ι → ℕ) (η : ι → ℝ) (θ : ι → Circle ≃ₜ Circle), Injective π ∧ ∀ i,
        π i < Fintype.card ι ∧ (η i = 1 ∨ η i = -1) ∧ ∀ u, ∀ t ∈ Icc (-1 : ℝ) 1,
          Φ (1, E i (θ i u, t)) = (1, (u, c (π i) + η i * w * t)) := by
  classical
  set S : Set ℝ := insert (1 / 2) ((⋃ i, (fun x => (E i x).2) '' cylinderBand (-1) 1) ∪
    (fun j => c j + w) '' Iio (Fintype.card ι)) with hS
  have hSc : IsCompact S := ((isCompact_iUnion fun i =>
    (isCompact_cylinderBand (-1) 1).image (by fun_prop)).union
      ((finite_Iio _).image _).isCompact).insert _
  obtain ⟨b₀, hb₀S, hb₀⟩ := hSc.exists_isGreatest ⟨_, mem_insert _ _⟩
  have hb₀1 : b₀ < 1 := by
    simp only [hS, mem_insert_iff, mem_union, mem_iUnion, mem_image] at hb₀S
    rcases hb₀S with rfl | ⟨i, x, hx, rfl⟩ | ⟨j, hj, rfl⟩
    exacts [by norm_num, ((hE i).snd_mem x hx).2, (hc j hj).2]
  obtain ⟨b, hb, hb1⟩ := exists_between hb₀1
  have hb0 : (1 : ℝ) / 2 < b := (hb₀ (mem_insert _ _)).trans_lt hb
  obtain ⟨f, hf, hfo, hfl, -⟩ := exists_levelShift (a := b) (b := 1 / 2) (lo := 0) (hi := 1)
    ⟨by linarith, hb1⟩ ⟨by norm_num, by norm_num⟩
  have hflin : ∀ z ∈ Icc 0 b, f z = z / (2 * b) := fun z hz => by
    have hbne : b ≠ 0 := (lt_trans (by norm_num) hb0).ne'
    rw [hfl z hz]
    field_simp
    ring
  set H : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr f with hH
  have hhalf : ∀ z ∈ Ioo 0 b, f z ∈ Ioo (0 : ℝ) (1 / 2) := fun z hz => by
    rw [hflin z ⟨hz.1.le, hz.2.le⟩]
    refine ⟨div_pos hz.1 (by linarith), ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    linarith [hz.2]
  have hEb : ∀ i, ∀ x ∈ cylinderBand (-1) 1, (E i x).2 < b := fun i x hx =>
    (hb₀ (Or.inr (Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ hx⟩)))).trans_lt hb
  have hcb : ∀ j < Fintype.card ι, c j + w < b := fun j hj =>
    (hb₀ (Or.inr (Or.inr (mem_image_of_mem _ hj)))).trans_lt hb
  obtain ⟨g, hg, π, η, θ, hπ, hs⟩ := exists_straighten_bands (Fintype.card ι)
    (lo := (0 : ℝ)) (hi := 1 / 2) (by norm_num) Finset.univ rfl
    (fun i => (H : C(Circle × ℝ, Circle × ℝ)).comp (E i))
    (fun i _ => (hE i).comp_homeomorph H fun x hx =>
      hhalf _ ⟨((hE i).snd_mem x hx).1, hEb i x hx⟩)
    (fun i _ j _ hij => by
      simp only [ContinuousMap.coe_comp, image_comp]
      exact (disjoint_image_iff H.injective).2 (hd hij))
    (fun j => c j / (2 * b)) (w / (2 * b)) (div_pos hw (by linarith))
    (fun j hj => by
      rw [← sub_div, ← add_div]
      exact ⟨div_pos (hc j hj).1 (by linarith),
        by rw [div_lt_iff₀ (by linarith)]; linarith [hcb j hj]⟩)
    (fun i j hij hj => by
      rw [← sub_div, ← add_div]
      exact div_lt_div_of_pos_right (hcc i j hij hj) (by linarith))
  obtain ⟨Q, hQ⟩ := hg.exists_top
  let Φ : I × (Circle × ℝ) ≃ₜ I × (Circle × ℝ) :=
    { toFun := fun p => (p.1, H.symm (cylinderShift ((p.1 : ℝ) / 2)
        (g (cylinderShift (-((p.1 : ℝ) / 2)) (g.symm (H p.2))))))
      invFun := fun p => (p.1, H.symm (g (cylinderShift ((p.1 : ℝ) / 2)
        (g.symm (cylinderShift (-((p.1 : ℝ) / 2)) (H p.2))))))
      left_inv := fun p => by simp [cylinderShift]
      right_inv := fun p => by simp [cylinderShift]
      continuous_toFun := by unfold cylinderShift; fun_prop
      continuous_invFun := by unfold cylinderShift; fun_prop }
  refine ⟨Φ, fun p => rfl, fun x => ?_, fun p hp => ?_, π, η, θ,
    fun i j h => hπ (Finset.mem_univ i) (Finset.mem_univ j) h, fun i => ?_⟩
  · show ((0 : I), _) = _
    simp [cylinderShift]
  · obtain ⟨τ, x⟩ := p
    show (τ, _) = _
    have hHx : H x = x := Prod.ext rfl (hfo _ hp)
    have hHx' : H.symm x = x := H.symm_apply_eq.2 hHx.symm
    simp only [hHx]
    have hτ₀ : (0 : ℝ) ≤ (τ : ℝ) := τ.2.1
    have hτ₁ : (τ : ℝ) ≤ 1 := τ.2.2
    rcases (em (x.2 ≤ 0)) with h | h
    · rw [g.symm_apply_eq.2 (hg.apply_of_le x h).symm,
        hg.apply_of_le _ (show x.2 + -((τ : ℝ) / 2) ≤ 0 by linarith)]
      simp [cylinderShift, hHx']
    · have h' : 1 ≤ x.2 := not_lt.1 fun h' => hp ⟨not_le.1 h, h'⟩
      have hgs : g.symm x = (Q.symm x.1, x.2) := g.symm_apply_eq.2 (by
        rw [hQ (Q.symm x.1, x.2) (by linarith : (1 : ℝ) / 2 ≤ x.2), Q.apply_symm_apply])
      rw [hgs, hQ (cylinderShift _ (Q.symm x.1, x.2))
        (show (1 : ℝ) / 2 ≤ x.2 + -((τ : ℝ) / 2) by linarith)]
      simp [cylinderShift, hHx']
  obtain ⟨hπi, hη, hfac⟩ := hs i (Finset.mem_univ i)
  refine ⟨hπi, hη, fun u t ht => ?_⟩
  show ((1 : I), _) = _
  have hl : c (π i) - w ≤ c (π i) + η i * w * t ∧ c (π i) + η i * w * t ≤ c (π i) + w := by
    rcases hη with h | h <;> rw [h] <;> constructor <;> nlinarith [ht.1, ht.2]
  have hmemb : c (π i) + η i * w * t ∈ Icc 0 b :=
    ⟨by linarith [(hc _ hπi).1], by linarith [hcb _ hπi]⟩
  have hHy : H (u, c (π i) + η i * w * t) =
      (u, c (π i) / (2 * b) + η i * (w / (2 * b)) * t) :=
    Prod.ext rfl (by
      show f (c (π i) + η i * w * t) = _
      rw [hflin _ hmemb]
      field_simp)
  have hHE : g.symm (H (E i (θ i u, t))) = H (u, c (π i) + η i * w * t) := by
    rw [hHy]
    exact g.symm_apply_eq.2 (hfac u t ht)
  refine Prod.ext rfl ?_
  show H.symm _ = _
  rw [hHE, hg.apply_of_le (cylinderShift (-(((1 : I) : ℝ) / 2))
    (H (u, c (π i) + η i * w * t))) (show f (c (π i) + η i * w * t) + -(((1 : I) : ℝ) / 2) ≤ 0 by
    rw [hflin _ hmemb, Set.Icc.coe_one, ← sub_eq_add_neg, sub_nonpos, div_le_iff₀ (by linarith)]
    linarith [hmemb.2])]
  simp [cylinderShift]

end Canon

end
