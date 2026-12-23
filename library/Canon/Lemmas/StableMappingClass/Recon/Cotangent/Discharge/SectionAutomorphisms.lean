/-
Automorphisms of curves on the sections.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DiagonalSection
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionCommutes

/-!
# Automorphisms along sections

An automorphism of a curve with a sphere with three special points glued at a marked point fixes
that sphere pointwise, as it fixes its two marks, hence its branch.  So the automorphisms are
those of the curve without the sphere.

## Main results

* `StableMappingClass.Recon.natCard_automorphisms_eq_of_isNodalIso`: isomorphic curves have
  equally many automorphisms.
* `StableMappingClass.Recon.natCard_automorphisms_moduliSection`: so have a curve and its image
  under a section.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n m : ℕ}

/-- Isomorphic curves have equally many automorphisms. -/
theorem natCard_automorphisms_eq_of_isNodalIso {C D : StableNodalCurve g n}
    {e : RiemannSurface.Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e) :
    Nat.card (automorphisms C) = Nat.card (automorphisms D) := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv.permCongr fun σ => ⟨?_, ?_⟩)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, he.symm.trans (ha.trans he), rfl⟩
  · rintro ⟨a, ha, hσ⟩
    refine ⟨_, he.trans (ha.trans he.symm), ?_⟩
    ext x
    simp [biholTrans, biholSymm, hσ, Equiv.permCongr_apply]

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The automorphisms of a curve are those of a surface presenting it. -/
theorem natCard_automorphisms_eq_of_isPresented {C : StableNodalCurve g n} {P : Set (Sym2 X)}
    {p : Fin n → X} (h : IsPresented C P p) :
    Nat.card (automorphisms C) = Nat.card {σ : Equiv.Perm X //
      ∃ a : RiemannSurface.Biholomorph X X,
        (Sym2.map a.toEquiv '' P = P ∧ ∀ j, a.toEquiv (p j) = p j) ∧ a.toEquiv = σ} := by
  obtain ⟨e, he, hpe⟩ := h
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv.permCongr fun σ => ⟨?_, ?_⟩)).symm
  · rintro ⟨a, ⟨haP, hap⟩, rfl⟩
    refine ⟨biholTrans (biholSymm e) (biholTrans a e), ⟨?_, fun j => ?_⟩, rfl⟩
    · simp only [biholTrans, biholSymm, Equiv.coe_trans, ← he, ← image_comp, comp_def,
        Sym2.map_map, Equiv.symm_apply_apply]
      conv_rhs => rw [← haP, ← image_comp]
      simp only [comp_def, Sym2.map_map]
    · simp [biholTrans, biholSymm, hpe, hap]
  · rintro ⟨a, ⟨haP, hap⟩, hσ⟩
    refine ⟨biholTrans e (biholTrans a (biholSymm e)), ⟨?_, fun j => ?_⟩, ?_⟩
    · rw [← he] at haP
      refine (Sym2.map.injective e.toEquiv.injective).image_injective (Eq.trans ?_ haP)
      simp only [biholTrans, biholSymm, Equiv.coe_trans, ← image_comp, comp_def, Sym2.map_map,
        Equiv.apply_symm_apply]
    · have := hap j
      rw [hpe] at this
      simp [biholTrans, biholSymm, ← this]
    · ext x
      simp [biholTrans, biholSymm, hσ, Equiv.permCongr_apply]

omit [RiemannSurface X] in
/-- The inclusion of the left summand. -/
private theorem mdifferentiable_inl {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : X → X ⊕ Y) :=
  (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero

/-- **A curve and the curve with a sphere at a marked point have equally many automorphisms.** -/
theorem natCard_automorphisms_moduliSection {A : StableNodalCurve g (m + 1)}
    {D : StableNodalCurve g (m + 2)} {i : Fin (m + 1)} {q : StableNodalCurve.Moduli 0 3}
    (hD : .mk D = moduliSection g i q (.mk A)) :
    Nat.card (automorphisms D) = Nat.card (automorphisms A) := by
  obtain ⟨S, hS, hSc, hS0⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  obtain rfl := Subsingleton.elim q (.mk S)
  obtain ⟨D', hD', hP⟩ := exists_presented_moduliSection (isPresented_self A) (isPresented_self S) i
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 (hD.trans hD')
  rw [natCard_automorphisms_eq_of_isNodalIso he, natCard_automorphisms_eq_of_isPresented hP]
  set P : Set (Sym2 (A.carrier ⊕ S.carrier)) := Sym2.map Sum.inl '' A.nodePairs ∪
    Sym2.map Sum.inr '' S.nodePairs ∪ {s(Sum.inl (A.mark i), Sum.inr (S.mark 2))} with hPdef
  set p : Fin (m + 2) → A.carrier ⊕ S.carrier :=
    update (Fin.snoc (fun l => Sum.inl (A.mark l)) (Sum.inr (S.mark 1))) i.castSucc
      (Sum.inr (S.mark 0)) with hpdef
  have hp0 : p i.castSucc = Sum.inr (S.mark 0) := update_self ..
  have hp1 : p (Fin.last (m + 1)) = Sum.inr (S.mark 1) := by
    rw [hpdef, update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last]
  have hpl : ∀ l, l ≠ i → p l.castSucc = Sum.inl (A.mark l) := fun l hl => by
    rw [hpdef, update_of_ne ((Fin.castSucc_injective _).ne hl), Fin.snoc_castSucc]
  have hext : ∀ a : RiemannSurface.Biholomorph A.carrier A.carrier,
      ∃ b : RiemannSurface.Biholomorph (A.carrier ⊕ S.carrier) (A.carrier ⊕ S.carrier),
        ⇑b.toEquiv = Sum.map a.toEquiv id := fun a =>
    exists_biholomorph_of_bijective (f := Sum.map a.toEquiv id)
      (mdifferentiable_sumElim (mdifferentiable_inl.comp a.mdifferentiable_toFun)
        ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero))
      (.of_continuous_injective_isOpenMap
        (a.mdifferentiable_toFun.continuous.sumMap continuous_id)
        (Sum.map_injective.2 ⟨a.toEquiv.injective, injective_id⟩)
        ((biholHomeomorph a).isOpenMap.sumMap IsOpenMap.id))
      ⟨Sum.map_injective.2 ⟨a.toEquiv.injective, injective_id⟩,
        Sum.map_surjective.2 ⟨a.toEquiv.surjective, surjective_id⟩⟩
  let F : automorphisms A → {σ : Equiv.Perm (A.carrier ⊕ S.carrier) //
      ∃ a : RiemannSurface.Biholomorph (A.carrier ⊕ S.carrier) (A.carrier ⊕ S.carrier),
        (Sym2.map a.toEquiv '' P = P ∧ ∀ j, a.toEquiv (p j) = p j) ∧ a.toEquiv = σ} :=
    fun σ => ⟨Equiv.sumCongr σ.1 (Equiv.refl _), by
      obtain ⟨a, ha, hσ⟩ := σ.2
      obtain ⟨b, hb⟩ := hext a
      refine ⟨b, ⟨?_, fun j => ?_⟩, Equiv.ext fun x => ?_⟩
      · rw [hb, hPdef, hS, image_empty, union_empty, image_union, image_singleton, ← image_comp]
        simp only [comp_def, Sym2.map_map, Sym2.map_mk, Sum.map_inl, Sum.map_inr, id, ← ha.2 i]
        conv_rhs => rw [← ha.1, ← image_comp]
        simp only [comp_def, Sym2.map_map]
      · rw [hb]
        induction j using Fin.lastCases with
        | last => simp [hp1]
        | cast l =>
          rcases eq_or_ne l i with rfl | hl
          · simp [hp0]
          · simp [hpl l hl, ← ha.2 l]
      · rw [hb, ← hσ]
        rcases x with x | x <;> rfl⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨fun σ τ h => ?_, ?_⟩)).symm
  · refine Subtype.ext (Equiv.ext fun x => ?_)
    have := Equiv.congr_fun (congrArg Subtype.val h) (Sum.inl x)
    simpa [F] using this
  rintro ⟨σ, a, ⟨haP, hap⟩, rfl⟩
  have := S.compactSpace
  have hR : range (Sum.inr : S.carrier → A.carrier ⊕ S.carrier) =
      connectedComponent (Sum.inr (S.mark 0)) :=
    Subset.antisymm ((isPreconnected_range continuous_inr).subset_connectedComponent
      (mem_range_self _)) (IsClopen.connectedComponent_subset
        ⟨isClosed_range_inr, isOpen_range_inr⟩ (mem_range_self _))
  have hcomp : ∀ x, a.toEquiv x ∈ range (Sum.inr : S.carrier → A.carrier ⊕ S.carrier) ↔
      x ∈ range (Sum.inr : S.carrier → A.carrier ⊕ S.carrier) := fun x => by
    have h := (biholHomeomorph a).image_connectedComponentIn (mem_univ (Sum.inr (S.mark 0)))
    simp only [image_univ, (biholHomeomorph a).surjective.range_eq,
      connectedComponentIn_univ] at h
    rw [show (biholHomeomorph a) (Sum.inr (S.mark 0)) = Sum.inr (S.mark 0) by
      rw [← hp0]; exact hap _, ← hR] at h
    conv_lhs => rw [← h]
    exact (biholHomeomorph a).injective.mem_set_image
  have hl : ∀ x, ∃ y, a.toEquiv (Sum.inl x) = Sum.inl y := fun x => by
    rcases hy : a.toEquiv (Sum.inl x) with y | y
    · exact ⟨y, rfl⟩
    · obtain ⟨z, hz⟩ := (hcomp (Sum.inl x)).1 (hy ▸ mem_range_self y)
      cases hz
  have hr : ∀ x, ∃ y, a.toEquiv (Sum.inr x) = Sum.inr y := fun x =>
    ((hcomp _).2 (mem_range_self x)).imp fun _ h => h.symm
  choose α hα using hl
  choose β hβ using hr
  have hαb : Bijective α :=
    ⟨fun x y h => Sum.inl_injective (a.toEquiv.injective (by rw [hα, hα, h])),
    fun y => by
      obtain ⟨x | x, hx⟩ := a.toEquiv.surjective (Sum.inl y)
      · exact ⟨x, Sum.inl_injective ((hα x).symm.trans hx)⟩
      · exact absurd (hx.symm.trans (hβ x)) Sum.inl_ne_inr⟩
  have hβb : Bijective β :=
    ⟨fun x y h => Sum.inr_injective (a.toEquiv.injective (by rw [hβ, hβ, h])),
    fun y => by
      obtain ⟨x | x, hx⟩ := a.toEquiv.surjective (Sum.inr y)
      · exact absurd (hx.symm.trans (hα x)) Sum.inr_ne_inl
      · exact ⟨x, Sum.inr_injective ((hβ x).symm.trans hx)⟩⟩
  have hαd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) α := fun x => by
    have : Nonempty A.carrier := ⟨x⟩
    have hn : range (Sum.inl : A.carrier → A.carrier ⊕ S.carrier) ∈ 𝓝 (a.toEquiv (Sum.inl x)) :=
      isOpen_range_inl.mem_nhds ⟨α x, (hα x).symm⟩
    refine (((mdifferentiableOn_invFun mdifferentiable_inl IsOpenEmbedding.inl).mdifferentiableAt
      hn).comp x ((a.mdifferentiable_toFun.comp mdifferentiable_inl) x)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun z => by
      simp [comp_def, hα, leftInverse_invFun Sum.inl_injective _]
  have hβd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) β := fun x => by
    have : Nonempty S.carrier := ⟨x⟩
    have hn : range (Sum.inr : S.carrier → A.carrier ⊕ S.carrier) ∈ 𝓝 (a.toEquiv (Sum.inr x)) :=
      isOpen_range_inr.mem_nhds ⟨β x, (hβ x).symm⟩
    refine (((mdifferentiableOn_invFun ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero)
      IsOpenEmbedding.inr).mdifferentiableAt hn).comp x ((a.mdifferentiable_toFun.comp
        ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero)) x)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun z => by
      simp [comp_def, hβ, leftInverse_invFun Sum.inr_injective _]
  have : CompactSpace A.carrier := A.compactSpace
  obtain ⟨α', hα'⟩ := exists_biholomorph_of_bijective hαd
    (hαd.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective α hαb)).isOpenEmbedding hαb
  obtain ⟨β', hβ'⟩ := exists_biholomorph_of_bijective hβd
    (hβd.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective β hβb)).isOpenEmbedding hβb
  -- the sphere is fixed pointwise
  have h2 : β'.toEquiv (S.mark 2) = S.mark 2 := by
    have hmem : Sym2.map a.toEquiv s(Sum.inl (A.mark i), Sum.inr (S.mark 2)) ∈ P :=
      haP ▸ mem_image_of_mem _ (Or.inr rfl)
    rw [Sym2.map_mk, hβ, hPdef, hS, image_empty, union_empty] at hmem
    rcases hmem with ⟨z, -, hz⟩ | hmem
    · obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 (hz ▸ Sym2.mem_mk_right (a.toEquiv _) _)
      exact absurd hy Sum.inl_ne_inr
    · rw [hα] at hmem
      rcases Sym2.eq_iff.1 hmem with ⟨-, h⟩ | ⟨h, -⟩
      · rw [hβ']; exact Sum.inr_injective h
      · exact absurd h Sum.inl_ne_inr
  have h01 : ∀ (k : Fin 3) (j : Fin (m + 2)), p j = Sum.inr (S.mark k) →
      β'.toEquiv (S.mark k) = S.mark k := fun k j hj => by
    rw [hβ']
    exact Sum.inr_injective ((hβ _).symm.trans (by rw [← hj]; exact hap j))
  have hid : ∀ x, β x = x := fun x => by
    rw [← hβ']
    exact apply_eq_self_of_fixed_points (by rw [finrank_holomorphicOneForms, hS0]) β'
      (S.injective_mark.ne (show (0 : Fin 3) ≠ 1 by decide))
      (S.injective_mark.ne (show (0 : Fin 3) ≠ 2 by decide))
      (S.injective_mark.ne (show (1 : Fin 3) ≠ 2 by decide))
      (h01 0 _ hp0) (h01 1 _ hp1) h2 x
  have hαi : α (A.mark i) = A.mark i := by
    have hmem : Sym2.map a.toEquiv s(Sum.inl (A.mark i), Sum.inr (S.mark 2)) ∈ P :=
      haP ▸ mem_image_of_mem _ (Or.inr rfl)
    rw [Sym2.map_mk, hβ, hid, hα, hPdef, hS, image_empty, union_empty] at hmem
    rcases hmem with ⟨z, -, hz⟩ | hmem
    · obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 (hz ▸ Sym2.mem_mk_right (Sum.inl (α (A.mark i))) _)
      exact absurd hy Sum.inl_ne_inr
    · rcases Sym2.eq_iff.1 hmem with ⟨h, -⟩ | ⟨h, -⟩
      exacts [Sum.inl_injective h, absurd h Sum.inl_ne_inr]
  have hσ : ∀ x, a.toEquiv x = Sum.map α id x := by
    rintro (x | x)
    exacts [hα x, (hβ x).trans (congrArg Sum.inr (hid x))]
  refine ⟨⟨α'.toEquiv, α', ⟨?_, fun l => ?_⟩, rfl⟩, Subtype.ext (Equiv.ext fun x => ?_)⟩
  · refine (Sym2.map.injective (Sum.inl_injective (β := S.carrier))).image_injective ?_
    have hset : Sym2.map Sum.inl '' A.nodePairs = P \ {s(Sum.inl (A.mark i),
        Sum.inr (S.mark 2))} := by
      rw [hPdef, hS, image_empty, union_empty, union_sdiff_right, sdiff_singleton_eq_self]
      rintro ⟨z, -, hz⟩
      obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 (hz ▸ Sym2.mem_mk_right (Sum.inl (A.mark i)) _)
      exact absurd hy Sum.inl_ne_inr
    have hpt : Sym2.map a.toEquiv s(Sum.inl (A.mark i), Sum.inr (S.mark 2)) =
        s(Sum.inl (A.mark i), Sum.inr (S.mark 2)) := by
      rw [Sym2.map_mk, hα, hβ, hid, hαi]
    have hinv : Sym2.map a.toEquiv '' (P \ {s(Sum.inl (A.mark i), Sum.inr (S.mark 2))}) =
        P \ {s(Sum.inl (A.mark i), Sum.inr (S.mark 2))} := by
      rw [image_sdiff (Sym2.map.injective a.toEquiv.injective), haP, image_singleton, hpt]
    rw [← hset, ← image_comp] at hinv
    rw [← image_comp]
    refine Eq.trans ?_ hinv
    simp only [comp_def, Sym2.map_map, hσ, Sum.map_inl, hα']
  · rw [hα']
    rcases eq_or_ne l i with rfl | hl'
    · exact hαi.symm
    · exact (Sum.inl_injective ((hα _).symm.trans (by rw [← hpl l hl']; exact hap _))).symm
  · show Sum.map α'.toEquiv id x = a.toEquiv x
    rw [hσ, hα']

end StableMappingClass.Recon
