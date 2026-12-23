import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.BentCylinders
import Canon.Lemmas.StatementNotions.PLBlobCategory.WholeCollar
import Canon.Lemmas.StatementNotions.PLCollar.Proofs.EveryPart

/-!
# Bicollars

Every part of the boundary of a compact piecewise-linear manifold has a collar.  So the image of the
seam of a gluing has a bicollar in the glued manifold, and homeomorphisms of the interval move the
seam along it.

## Main results

* `PLBlob.exists_homeo_extension`: homeomorphisms of embedded manifolds extend by the identity.
* `PLBlob.BoundaryPart.exists_homeo_collar`, `PLBlob.BoundaryPart.exists_collar`: external and
  internal collars on parts of the boundary.
* `PLBlob.Gluing.exists_bicollar`: bicollars of seams.
-/

open Set CategoryTheory PLTopology

namespace PLBlob

variable {k : ℕ}

/-- **Extension by the identity.**  A homeomorphism of an embedded manifold extends to the whole
manifold if it fixes the points in the closure of the complement. -/
theorem exists_homeo_extension {l : ℕ} {P : Manifold l} {M : Manifold k} {i : P → M} (hi : IsPL i)
    (hinj : Function.Injective i) (e : P.Homeo P) (he : ∀ y, i y ∈ closure (range i)ᶜ → e y = y) :
    ∃ E : M.Homeo M, (∀ y, E (i y) = i (e y)) ∧ ∀ w ∉ range i, E w = w := by
  let E (f : P → P) : M → M := Function.extend i (i ∘ f) id
  have h1 (f y) : E f (i y) = i (f y) := hinj.extend_apply _ _ y
  have h2 (f) (w) (hw : w ∉ range i) : E f w = w := Function.extend_apply' _ _ w hw
  have hPL : IsPL (E e) := by
    obtain ⟨φ, hφ⟩ := exists_plHomeo_range hi hinj
    refine isPL_of_isClosed_union (A := Subtype.val '' range i)
      (B := Subtype.val '' closure (range i)ᶜ)
      ((isCompact_range hi.continuous).image continuous_subtype_val).isClosed
      (isClosed_closure.isCompact.image continuous_subtype_val).isClosed
      (Subtype.coe_image_subset _ _) (Subtype.coe_image_subset _ _) (fun w hw => ?_)
      ((isPL_iff_val fun w => ?_).1 (hi.comp (e.isPL.comp φ.symm.isPL)))
      ((isPL_iff_val fun w => ?_).1 (isPL_inclusion (Subtype.coe_image_subset _ _)))
    · by_cases h : (⟨w, hw⟩ : M) ∈ range i
      · exact .inl ⟨_, h, rfl⟩
      · exact .inr ⟨_, subset_closure h, rfl⟩
    · obtain ⟨y, rfl⟩ := EquivLike.surjective φ w
      have : inclusion (Subtype.coe_image_subset _ _) (φ y) = i y := Subtype.ext (hφ y)
      simp [this, h1]
    · obtain ⟨_, w, hw, rfl⟩ := w
      have h : E e w = w := by
        by_cases h : w ∈ range i
        · obtain ⟨y, rfl⟩ := h
          rw [h1, he y hw]
        · exact h2 e w h
      exact congrArg Subtype.val h.symm
  have hb : Function.Bijective (E e) := by
    refine Function.bijective_iff_has_inverse.2 ⟨E e.symm, fun w => ?_, fun w => ?_⟩
    all_goals
      by_cases hw : w ∈ range i
      · obtain ⟨y, rfl⟩ := hw
        simp [h1]
      · simp [h2, hw]
  obtain ⟨F, hF⟩ := exists_homeo_of_bijective hPL hb
  exact ⟨F, fun y => hF ▸ h1 e y, fun w hw => hF ▸ h2 e w hw⟩

/-- Homeomorphisms of the interval slide the points of an embedded cylinder. -/
theorem exists_homeo_slide {l : ℕ} {Y : Manifold k} {W : Manifold l} {J : OneBall}
    {c : Y.cylinder J → W} (hc : IsPL c) (hinj : Function.Injective c)
    (ho : IsOpen (c '' {q | (Y.cylinderHeight J q).1 ∈ Ioo J.1.fst J.1.snd})) (f : J ⟶ J) :
    ∃ e : W.Homeo W, (∀ q, e (c q) = c (Y.cylinderHomeo f q)) ∧ ∀ w ∉ range c, e w = w := by
  refine exists_homeo_extension hc hinj (Y.cylinderHomeo f) fun q hq => ?_
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (Y.cylinderHeight J q).2 with h | h | h
  · have h' : Y.cylinderStart J (Y.cylinderProj J q) = q :=
      Manifold.cylinder_ext (Subtype.ext h.symm) rfl
    exact h' ▸ congrFun (Y.cylinderHomeo_comp_start f) _
  · have h' : Y.cylinderEnd J (Y.cylinderProj J q) = q :=
      Manifold.cylinder_ext (Subtype.ext h.symm) rfl
    exact h' ▸ congrFun (Y.cylinderHomeo_comp_end f) _
  · exact (closure_minimal (compl_subset_compl.2 (image_subset_range c _)) ho.isClosed_compl hq
      ⟨q, h, rfl⟩).elim

/-- **A manifold is homeomorphic to the manifold with an external collar on a part of its
boundary.** -/
theorem BoundaryPart.exists_homeo_collar {M : Manifold (k + 1)} {Y : Manifold k}
    (p : BoundaryPart M Y) : ∃ e : M.Homeo (p.collar .unit 0 (.inl rfl)), ∀ y,
      e (M.incl (p.incl y)) = p.collarCylinder .unit (.inl rfl) (Y.cylinderEnd .unit y) := by
  -- `M` is covered by the cylinder on the rest of the boundary and `M` with a collar on `Y`
  obtain ⟨e₀, he₀⟩ := exists_homeo_withCollar M .unit
  obtain ⟨T, ρ, hρ, hρi, hρr⟩ := p.rest.exists_side_union .unit
    (m := ⟨_, left_mem_Icc.2 OneBall.unit.2.le⟩) (.inl rfl)
  obtain ⟨a', a, ha, h₁⟩ := p.exists_isCover_toWhole .unit hρ hρi hρr
  obtain ⟨s, hs, h₂⟩ := p.flip.exists_isCover_base (.mk one_lt_two)
  obtain ⟨b, b', hb, hb', h₃⟩ := p.rest.exists_isCover_cylinder zero_lt_one one_lt_two
  obtain rfl : b' = s := (Manifold.incl_injective _).comp_left (hb'.trans hs.symm)
  have h₄ := (h₁.homeo_comp e₀).symm
  obtain ⟨ε, hε, hε'⟩ := p.rest.exists_homeo_cylinder_two
  have hεa (y : T) : ε (p.rest.cylinderIncl (OneBall.subset_left zero_lt_one one_lt_two)
      (Manifold.incl _ (a y))) = Manifold.incl _ (a y) := by
    rw [← Function.comp_apply (f := Manifold.incl _), ha]
    rcases hρr.subset ⟨y, rfl⟩ with ⟨x, hx⟩ | ⟨q, hq⟩
    · exact hx ▸ hε x
    · exact hε' _ (hq ▸ p.rest.bdryIncl_mem_rim (p.rest.bdry.cylinderProj .unit q))
  obtain ⟨κ, c, -, -, hc, hκ⟩ := h₄.exists_assoc h₂ h₃
    (fun y => (he₀ _).symm.trans (congrArg (e₀ ∘ p.restCylinder .unit) (congrFun hb y).symm))
    fun y => ⟨Manifold.Homeo.boundary ε.symm (a y), ε.symm_apply_eq.2 (hεa y).symm⟩
  have hca : (Manifold.Homeo.boundary ε.symm).symm ∘ c = a := funext fun y =>
    Manifold.incl_injective _ ((congrArg ε (congrFun hc y)).trans (hεa y))
  obtain ⟨f, -, hf⟩ := h₄.exists_homeo_comp_eq (hca ▸ hκ.comp_homeo ε.symm)
  obtain ⟨t⟩ := OneBall.nonempty_hom (.mk one_lt_two) .unit
  obtain ⟨φ, -, hφ, -⟩ := p.exists_homeo_flip
  refine ⟨(f.trans (p.flip.rightHomeo t)).trans φ, fun y => .trans (congrArg φ ?_) (hφ y)⟩
  have h : f (M.incl (p.incl y)) = p.flip.base (.mk one_lt_two) (.inl rfl) (M.incl (p.incl y)) := by
    have h₀ : e₀ (p.toWhole .unit (p.collarCylinder .unit (.inl rfl) (Y.cylinderEnd .unit y))) =
        M.incl (p.incl y) := he₀ (p.incl y)
    exact h₀ ▸ congrFun hf (p.collarCylinder .unit (.inl rfl) (Y.cylinderEnd .unit y))
  exact (congrArg (p.flip.rightHomeo t) h).trans
    (Subtype.ext (heightHomeo_cons t.1 (OneBall.map_first t) (M.incl (p.incl y)).1))

/-- Every part of the boundary of a manifold has a collar in the manifold. -/
theorem BoundaryPart.exists_collar {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y) :
    ∃ b : Y.cylinder .unit → M, IsPL b ∧ Function.Injective b ∧
      (∀ y, b (Y.cylinderEnd .unit y) = M.incl (p.incl y)) ∧
        IsOpen (b '' {q | 0 < (Y.cylinderHeight .unit q).1}) := by
  obtain ⟨e, he⟩ := p.exists_homeo_collar
  refine ⟨e.symm ∘ p.collarCylinder .unit (.inl rfl), e.symm.isPL.comp (p.isPL_collarCylinder _ _),
    (EquivLike.injective e.symm).comp (p.collarCylinder_injective _ _),
    fun y => e.symm_apply_eq.2 (he y).symm, ?_⟩
  have h : p.collarCylinder .unit (.inl rfl) '' {q | 0 < (Y.cylinderHeight .unit q).1} =
      {x | 0 < (p.collarHeight x).1} := by
    ext x
    refine ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hx => ?_⟩
    obtain ⟨q, hq, h, -⟩ := p.exists_collarCylinder_eq (x.2.resolve_left fun h => hx.ne' h.1).2
    exact ⟨q, hx.trans_eq (congrArg Subtype.val h).symm, hq⟩
  exact (image_comp e.symm _ _).symm ▸ h ▸ e.symm.toHomeomorph.isOpenMap _ (isOpen_lt
    continuous_const ((continuous_apply (0 : Fin (M.ambientDim + 1))).comp continuous_subtype_val))

namespace Gluing

variable {X W : Manifold (k + 1)} (g : Gluing X W)

/-- The two copies of the seam have disjoint collars. -/
theorem exists_collars : ∃ a b : g.seam.cylinder .unit → X, IsPL a ∧ IsPL b ∧
    Function.Injective a ∧ Function.Injective b ∧ (∀ q r, a q ≠ b r) ∧
      (∀ y, a (g.seam.cylinderEnd .unit y) = X.incl (g.fst y)) ∧
      (∀ y, b (g.seam.cylinderEnd .unit y) = X.incl (g.snd y)) ∧
        IsOpen (a '' {q | 0 < (g.seam.cylinderHeight .unit q).1} ∪
          b '' {q | 0 < (g.seam.cylinderHeight .unit q).1}) := by
  obtain ⟨Z, i, j, hij⟩ := exists_isSum g.seam g.seam
  obtain ⟨u, hu, hui, huj⟩ := IsSum.exists_desc hij g.isPL_fst g.isPL_snd
  have hu' : Function.Injective u := fun x y hxy => by
    have hne (y y') : g.fst y ≠ g.snd y' := fun h =>
      disjoint_left.1 g.disjoint_range ⟨y, rfl⟩ ⟨y', h.symm⟩
    rcases IsSum.exists_left_or_right hij x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases IsSum.exists_left_or_right hij y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
        simp only [hui, huj] at hxy
    exacts [congrArg i (g.fst_injective hxy), (hne _ _ hxy).elim, (hne _ _ hxy.symm).elim,
      congrArg j (g.snd_injective hxy)]
  obtain ⟨p, rfl, -⟩ := BoundaryPart.existsUnique_incl_eq hu hu'
  obtain ⟨c, hc, hci, hc1, hco⟩ := p.exists_collar
  let F (i : g.seam → Z) (q : g.seam.cylinder .unit) : Z.cylinder .unit :=
    Z.slice (g.seam.cylinderHeight _ q) (i (g.seam.cylinderProj _ q))
  have hF {i} (hi : IsPL i) : IsPL (F i) := isPL_cons (g.seam.isPL_cylinderHeight _)
    (hi.comp (g.seam.isPL_cylinderProj _)) fun _ => rfl
  have hFi {i} (hi : Function.Injective i) : Function.Injective (F i) := fun x y h =>
    Manifold.cylinder_ext (congrArg (Z.cylinderHeight _) h) (hi (congrArg (Z.cylinderProj _) h))
  refine ⟨c ∘ F i, c ∘ F j, hc.comp (hF hij.isPL_left), hc.comp (hF hij.isPL_right),
    hci.comp (hFi hij.injective_left), hci.comp (hFi hij.injective_right), fun q r h => ?_,
    fun y => ?_, fun y => ?_, ?_⟩
  · exact IsSum.left_ne_right hij _ _ (congrArg (Z.cylinderProj _) (hci h))
  · exact (hc1 (i y)).trans (congrArg X.incl (hui y))
  · exact (hc1 (j y)).trans (congrArg X.incl (huj y))
  · convert hco using 1
    ext x
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      exacts [⟨_, hq, rfl⟩, ⟨_, hq, rfl⟩]
    · rintro ⟨q, hq, rfl⟩
      exact (IsSum.exists_left_or_right hij (Z.cylinderProj _ q)).imp
        (fun ⟨y, hy⟩ => ⟨g.seam.slice (Z.cylinderHeight _ q) y, hq,
          congrArg c (Manifold.cylinder_ext rfl hy)⟩)
        fun ⟨y, hy⟩ => ⟨g.seam.slice (Z.cylinderHeight _ q) y, hq,
          congrArg c (Manifold.cylinder_ext rfl hy)⟩

/-- **Bicollars.**  The image of the seam of a gluing has a bicollar in the glued manifold, and
homeomorphisms of the interval slide the points of the bicollar. -/
theorem exists_bicollar : ∃ c : g.seam.cylinder (.mk two_pos) → W, IsPL c ∧ Function.Injective c ∧
      (∀ q, (g.seam.cylinderHeight _ q).1 = 1 →
        c q = g.proj (X.incl (g.fst (g.seam.cylinderProj _ q)))) ∧
      IsOpen (c '' {q | (g.seam.cylinderHeight _ q).1 ∈ Ioo 0 2}) ∧
      ∀ f : OneBall.mk two_pos ⟶ .mk two_pos, ∃ e : W.Homeo W,
        (∀ q, e (c q) = c (g.seam.cylinderHomeo f q)) ∧ ∀ w ∉ range c, e w = w := by
  obtain ⟨a, b, ha, hb, hai, hbi, hab, ha1, hb1, hab'⟩ := g.exists_collars
  have hba (q r) : b q ≠ a r := (hab r q).symm
  -- the second collar is turned round
  let t (r : (OneBall.mk one_lt_two).carrier) : OneBall.unit.carrier := ⟨2 - r.1,
    sub_nonneg.2 r.2.2, (sub_le_sub_left r.2.1 2).trans_eq (by norm_num : (2 : ℝ) - 1 = 1)⟩
  have ht : IsPL t :=
    isPL_of_affine (by fun_prop) (AffineMap.const ℝ ℝ 2 - AffineMap.id ℝ ℝ) fun _ => rfl
  let ρ (q : g.seam.cylinder (.mk one_lt_two)) : g.seam.cylinder .unit :=
    g.seam.slice (t (g.seam.cylinderHeight _ q)) (g.seam.cylinderProj _ q)
  have hρ : IsPL ρ := isPL_cons (ht.comp (g.seam.isPL_cylinderHeight _))
    (g.seam.isPL_cylinderProj _) fun _ => rfl
  have hρi : Function.Injective ρ := fun x y h => Manifold.cylinder_ext
    (Subtype.ext (sub_right_injective (congrArg (fun q => (g.seam.cylinderHeight _ q).1) h)))
      (congrArg (g.seam.cylinderProj .unit) h :)
  obtain ⟨s, s', hs, hs', h⟩ := g.seam.exists_isCover_cylinder zero_lt_one one_lt_two
  have hρs (y) : ρ (Manifold.incl _ (s' y)) = Manifold.incl _ (s y) := by
    refine (congrArg ρ (congrFun hs' y)).trans (.trans ?_ (congrFun hs y).symm)
    exact Manifold.cylinder_ext (Subtype.ext (by norm_num : (2 : ℝ) - 1 = 1)) rfl
  have key {q r} : g.proj (a q) = g.proj (b r) ↔
      ∃ y, q = Manifold.incl _ (s y) ∧ r = Manifold.incl _ (s y) := by
    have hs1 (y) : Manifold.incl _ (s y) = g.seam.cylinderEnd .unit y := congrFun hs y
    simp only [g.proj_eq_iff, ← ha1, ← hb1, hai.eq_iff, hbi.eq_iff, hab, hba, false_or, and_false,
      or_false, hs1]
  have hai' {q r} : g.proj (a q) = g.proj (a r) ↔ q = r := by
    simp only [g.proj_eq_iff, ← ha1, ← hb1, hai.eq_iff, hab, false_and, and_false,
      or_false, exists_false]
  have hbi' {q r} : g.proj (b q) = g.proj (b r) ↔ q = r := by
    simp only [g.proj_eq_iff, ← ha1, ← hb1, hbi.eq_iff, hba, false_and, and_false,
      or_false, exists_false]
  obtain ⟨c, hc, hc₁, hc₂⟩ := h.exists_desc (g.isPL_proj.comp ha)
    (g.isPL_proj.comp (hb.comp hρ)) fun y => key.2 ⟨y, rfl, hρs y⟩
  have hc' : Function.Injective c := fun x y hxy => by
    have hbac {x y} (h' : g.proj (a x) = g.proj (b (ρ y))) :
        g.seam.cylinderIncl (OneBall.subset_left zero_lt_one one_lt_two) x =
          g.seam.cylinderIncl (OneBall.subset_right zero_lt_one one_lt_two) y := by
      obtain ⟨z, rfl, hz⟩ := key.1 h'
      exact (h.eq_iff _ _).2 ⟨z, rfl, hρi (hz.trans (hρs z).symm)⟩
    rcases h.mem_or_mem x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases h.mem_or_mem y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
        simp only [hc₁, hc₂, Function.comp_apply] at hxy
    exacts [congrArg _ (hai'.1 hxy), hbac hxy, (hbac hxy.symm).symm, congrArg _ (hρi (hbi'.1 hxy))]
  have ho : IsOpen (c '' {q | (g.seam.cylinderHeight _ q).1 ∈ Ioo 0 2}) := by
    let O := a '' {q | 0 < (g.seam.cylinderHeight .unit q).1} ∪
      b '' {q | 0 < (g.seam.cylinderHeight .unit q).1}
    have h1 : c '' {q | (g.seam.cylinderHeight _ q).1 ∈ Ioo 0 2} = g.proj '' O := by
      ext w
      constructor
      · rintro ⟨q, hq, rfl⟩
        rcases h.mem_or_mem q with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨_, .inl ⟨q, hq.1, rfl⟩, (hc₁ q).symm⟩
        · exact ⟨_, .inr ⟨ρ q, sub_pos.2 hq.2, rfl⟩, (hc₂ q).symm⟩
      · rintro ⟨_, ⟨q, hq : 0 < (g.seam.cylinderHeight .unit q).1, rfl⟩ |
          ⟨q, hq : 0 < (g.seam.cylinderHeight .unit q).1, rfl⟩, rfl⟩
        all_goals have hq1 : (g.seam.cylinderHeight .unit q).1 ≤ 1 := q.2.1.2
        · refine ⟨_, ⟨?_, ?_⟩, hc₁ q⟩
          exacts [hq, hq1.trans_lt one_lt_two]
        · have hq2 : 1 ≤ 2 - (g.seam.cylinderHeight .unit q).1 := by linarith
          refine ⟨_, ⟨?_, ?_⟩, (hc₂ (g.seam.slice ⟨_, hq2, sub_le_self _ hq.le⟩
            (g.seam.cylinderProj _ q))).trans (congrArg (g.proj ∘ b) ?_)⟩
          exacts [one_pos.trans_le hq2, sub_lt_self _ hq,
            Manifold.cylinder_ext (Subtype.ext (sub_sub_cancel _ _)) rfl]
    have h2 : g.proj ⁻¹' (g.proj '' O) = O := by
      refine (subset_preimage_image _ _).antisymm' ?_
      rintro x ⟨y, hy, hx⟩
      obtain rfl | ⟨s, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (g.proj_eq_iff _ _).1 hx
      exacts [hy, .inr ⟨_, (one_pos : (0 : ℝ) < 1), hb1 s⟩,
        .inl ⟨_, (one_pos : (0 : ℝ) < 1), ha1 s⟩]
    rw [h1, ← (g.isPL_proj.continuous.isClosedMap.isQuotientMap g.isPL_proj.continuous
      g.proj_surjective).isOpen_preimage, h2]
    exact hab'
  refine ⟨c, hc, hc', fun q hq => ?_, ho, exists_homeo_slide hc hc' ho⟩
  have h1 : g.seam.cylinderIncl (OneBall.subset_left zero_lt_one one_lt_two)
      (g.seam.cylinderEnd .unit (g.seam.cylinderProj _ q)) = q :=
    Manifold.cylinder_ext (Subtype.ext hq.symm) rfl
  exact (congrArg c h1.symm).trans ((hc₁ _).trans (congrArg g.proj (ha1 _)))

end Gluing

end PLBlob
