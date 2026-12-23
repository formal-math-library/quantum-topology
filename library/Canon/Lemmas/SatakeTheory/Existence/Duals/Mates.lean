import Canon.Lemmas.SatakeTheory.Existence.Duals.DroppedUnits
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Maps from joins and dual values

Let `J` be the join of a value after an object `N` over a colour of Hecke kind.  Then the maps from
`J` to `M` are the maps from `N` to the join of the dual value after `M`, naturally in `N` and `M`.
So maps from `J` are determined by a restriction, or extend from it, as soon as those from `N` do.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsMate`: corresponding maps.
* `SatakeTheory.OneLabelFunctor.existsUnique_isMate`,
  `SatakeTheory.OneLabelFunctor.existsUnique_isMate_right`: the correspondence is bijective.
* `SatakeTheory.OneLabelFunctor.IsMate.comp`, `SatakeTheory.OneLabelFunctor.IsMate.comp_left`: it is
  natural.
* `SatakeTheory.OneLabelFunctor.injOn_attach`, `SatakeTheory.OneLabelFunctor.surjOn_attach`: maps from
  `J` and their restrictions.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) (hP : HasTuples P)
  {c d : FactorisationColour.{w}} (hc : c.isHecke = true) (j : c.Label) {N M J L M' L' : 𝒳}
  {V V' : C}

/-- The map `h` from `N` to the join `L` of the dual value after `M` corresponds to the map `f` to
`M` from the join `J` of the value after `N`. -/
def IsMate [ExactPairing V V'] (i : F.add hP N V ⟶ J) (m : F.add hP M V' ⟶ L) (f : J ⟶ M)
    (h : N ⟶ L) : Prop :=
  ∃ (u : F.add hP N (𝟙_ C) ⟶ N) (a : F.add hP N (V ⊗ V') ⟶ L), F.IsDrop hP hc j u ∧
    F.convolve hP N V V' ≫ a = F.addMap hP (i ≫ f) (𝟙 V') ≫ m ∧
      u ≫ h = F.addMap hP (𝟙 N) (η_ V V') ≫ a

variable {F hP hc j} {hd : d.isHecke = true} {l : d.Label} {i : F.add hP N V ⟶ J}
  {m : F.add hP M V' ⟶ L} {m' : F.add hP M' V' ⟶ L'} {s : single c ⟶ single d} {ρ : M ⟶ M'}
  {ρ' : L ⟶ L'}

/-- The correspondence is natural in the target. -/
theorem IsMate.comp [ExactPairing V V'] {f : J ⟶ M} {h : N ⟶ L} (hf : F.IsMate hP hc j i m f h)
    (e : F.addMap hP ρ (𝟙 V') ≫ m' = m ≫ ρ') : F.IsMate hP hc j i m' (f ≫ ρ) (h ≫ ρ') := by
  obtain ⟨u, a, hu, ha, hh⟩ := hf
  refine ⟨u, a ≫ ρ', hu, ?_, by rw [reassoc_of% hh]⟩
  rw [reassoc_of% ha, ← e, ← addMap_comp_left_assoc, Category.assoc]

/-- The joins of values after an object have the restrictions that the object has. -/
theorem exists_restrict (hd : d.isHecke = true) (hρ : P.IsStronglyCocartesian s ρ)
    (hm : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m) :
    ∃ (l : d.Label) (L' : 𝒳) (m' : F.add hP M' V' ⟶ L') (ρ' : L ⟶ L'),
      Sends s (0 : Fin 1) j (0 : Fin 1) l ∧
      P.IsStronglyCocartesian (attachStep hd l (Equiv.swap 0 1)) m' ∧
      P.IsStronglyCocartesian s ρ' ∧ F.addMap hP ρ (𝟙 V') ≫ m' = m ≫ ρ' := by
  obtain ⟨a, ha, -⟩ := s.exists_eq_label (0 : Fin 1) hd 0
  obtain rfl := Subsingleton.elim (α := Fin 1) 0 a
  have hs : Sends s (0 : Fin 1) j (0 : Fin 1) (s.label (0 : Fin 1) (0 : Fin 1) ha j) := ⟨ha, rfl⟩
  obtain ⟨L', m', hm'⟩ := hP.hasImages
    (attachStep hd (s.label (0 : Fin 1) (0 : Fin 1) ha j) (Equiv.swap 0 1)) (F.add hP M' V')
      (F.obj_add hP (IsHomLift.codomain_eq P s ρ) V')
  have h := isStronglyCocartesian_comp (F.isStronglyCocartesian_addMap hP hρ V') hm' rfl
  obtain ⟨ρ', hρ', e⟩ := exists_fac hm h.toIsHomLift (attachStep_comp hs).symm
  exact ⟨_, L', m', ρ', hs, hm', isStronglyCocartesian_of_fac hm hρ' (e ▸ h)
    (attachStep_comp hs).symm, e.symm⟩

variable (hF : F.KeepsUnits hP)
include hF

section Mates

variable [ExactPairing V V']

/-- The correspondence is natural in the source. -/
theorem IsMate.comp_left {N' J' : 𝒳} {i' : F.add hP N' V ⟶ J'} (hN' : P.obj N' = single c)
    {f : J ⟶ M} {h : N ⟶ L} (hf : F.IsMate hP hc j i m f h) {g : N' ⟶ N}
    (hg : P.IsHomLift (𝟙 (single c)) g) {g' : J' ⟶ J} (e : F.addMap hP g (𝟙 V) ≫ i = i' ≫ g') :
    F.IsMate hP hc j i' m (g' ≫ f) (g ≫ h) := by
  obtain ⟨u, a, hu, ha, hh⟩ := hf
  obtain ⟨u', hu'⟩ := hF.exists_isDrop hc j hN'
  refine ⟨u', F.addMap hP g (𝟙 _) ≫ a, hu', ?_, ?_⟩
  · rw [← convolve_natural_left_assoc, ha, ← addMap_comp_left_assoc, reassoc_of% e]
  · rw [← reassoc_of% hu'.natural hF hu (r := 𝟙 (single c)) ⟨rfl, rfl⟩ hg, hh,
      addMap_exchange_assoc]

/-- The pairing of a value with its dual, after an object. -/
theorem exists_counit (hM : P.obj M = single d)
    (hm : P.IsStronglyCocartesian (attachStep hd l (Equiv.swap 0 1)) m) :
    ∃ (e : F.add hP L V ⟶ M) (v : F.add hP M (𝟙_ C) ⟶ M), F.IsDrop hP hd l v ∧
      P.IsHomLift (attachStep hd l (Equiv.swap 0 1)) e ∧
        F.addMap hP m (𝟙 V) ≫ e = F.convolve hP M V' V ≫ F.addMap hP (𝟙 M) (ε_ V V') ≫ v := by
  obtain ⟨v, hv⟩ := hF.exists_isDrop hd l hM
  obtain ⟨e, he, h⟩ := exists_fac (F.isStronglyCocartesian_addMap hP hm V)
    (isHomLift_comp (F.isStronglyCocartesian_convolve hP hM V' V).toIsHomLift
      (isHomLift_comp (F.isHomLift_addMap_id hP hM (ε_ V V')) hv.universal.toIsHomLift
        (Category.id_comp _).symm) rfl) mapStep_attachStep.symm
  exact ⟨e, v, hv, he, h⟩

variable (hN : P.obj N = single c)
  (hi : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i)
  (hs : Sends s (0 : Fin 1) j (0 : Fin 1) l)
  (hm : P.IsStronglyCocartesian (attachStep hd l (Equiv.swap 0 1)) m)
include hN hi hs hm

/-- **Every map from the join has one mate.** -/
theorem existsUnique_isMate {f : J ⟶ M} (hf : P.IsHomLift s f) :
    ∃! h : N ⟶ L, P.IsHomLift s h ∧ F.IsMate hP hc j i m f h := by
  obtain ⟨u, hu⟩ := hF.exists_isDrop hc j hN
  have hg : P.IsHomLift (convolveAdded (single c) ≫ attachStep hc j (Equiv.swap 0 1) ≫ s)
      (F.addMap hP (i ≫ f) (𝟙 V') ≫ m) := by
    rw [addMap_comp_left, Category.assoc, ← reassoc_of% mapStep_attachStep,
      attachStep_comp (hd := hd) hs]
    exact isHomLift_comp (F.isHomLift_addMap hP hi.toIsHomLift _)
      (isHomLift_comp (F.isHomLift_addMap hP hf _) hm.toIsHomLift rfl) rfl
  obtain ⟨a, ha, e⟩ := exists_fac (F.isStronglyCocartesian_convolve hP hN V V') hg rfl
  obtain ⟨h, hh, e'⟩ := exists_fac hu.universal
    (isHomLift_comp (F.isHomLift_addMap_id hP hN (η_ V V')) ha (Category.id_comp _).symm) rfl
  refine ⟨h, ⟨hh, u, a, hu, e, e'⟩, fun h₁ ⟨_, u₁, a₁, hu₁, e₁, e₁'⟩ => ?_⟩
  have huu := hu.natural hF hu₁ (r := 𝟙 (single c)) ⟨rfl, rfl⟩ (IsHomLift.id hN)
  rw [addMap_id, Category.id_comp, Category.comp_id] at huu
  have := epi_of_isStronglyCocartesian (isHecke_addStep fun _ => hc)
    (F.isStronglyCocartesian_convolve hP hN V V')
  have := epi_of_isStronglyCocartesian (fun _ => hc) hu.universal
  rw [← cancel_epi u, e', ← (cancel_epi _).1 (e₁.trans e.symm), ← e₁', huu]

omit hm in
/-- **A map comes from its mate** by the pairing of the value with its dual. -/
theorem IsMate.fac {f : J ⟶ M} (hf : P.IsHomLift s f) {h : N ⟶ L}
    (h' : F.IsMate hP hc j i m f h) {e : F.add hP L V ⟶ M} {v : F.add hP M (𝟙_ C) ⟶ M}
    (hv : F.IsDrop hP hd l v)
    (he : F.addMap hP m (𝟙 V) ≫ e = F.convolve hP M V' V ≫ F.addMap hP (𝟙 M) (ε_ V V') ≫ v) :
    F.addMap hP h (𝟙 V) ≫ e = i ≫ f := by
  obtain ⟨u, a, hu, ha, e'⟩ := h'
  obtain ⟨v', hv'⟩ := hF.exists_isDrop hc j (IsHomLift.domain_eq P s f)
  have h₁ := epi_of_isStronglyCocartesian (isHecke_addStep fun _ => hc)
    (F.isStronglyCocartesian_addMap hP hu.universal V)
  have h₂ := epi_of_isStronglyCocartesian (isHecke_addStep (isHecke_addStep fun _ => hc))
    (F.isStronglyCocartesian_addMap hP (F.isStronglyCocartesian_convolve hP hN V V') V)
  have key : F.addMap hP a (𝟙 V) ≫ e = F.convolve hP N (V ⊗ V') V ≫
      F.addMap hP (𝟙 N) ((α_ V V' V).hom ≫ V ◁ ε_ V V' ≫ (ρ_ V).hom) ≫ i ≫ f := by
    rw [← cancel_epi (F.addMap hP (F.convolve hP N V V') (𝟙 V)), ← addMap_comp_left_assoc, ha,
      addMap_comp_left_assoc, he, convolve_natural_left_assoc, ← addMap_exchange_assoc,
      addMap_comp_left_assoc, hv'.natural hF hv hs hf,
      reassoc_of% hv'.addMap_last hF hN hi.toIsHomLift, convolve_natural_right_assoc,
      addMap_comp_right_assoc, reassoc_of% F.convolve_assoc hP, addMap_comp_right_assoc]
  rw [← cancel_epi (F.addMap hP u (𝟙 V)), ← addMap_comp_left_assoc, e', addMap_comp_left_assoc, key,
    convolve_natural_middle_assoc, ← addMap_comp_right_assoc,
    reassoc_of% ExactPairing.evaluation_coevaluation V V', Iso.inv_hom_id, Category.comp_id,
    hu.addMap_comp (isHomLift_comp hi.toIsHomLift hf rfl)]

/-- **Every map from `N` is the mate of one map from the join.** -/
theorem existsUnique_isMate_right (hM : P.obj M = single d) {h : N ⟶ L} (hh : P.IsHomLift s h) :
    ∃! f : J ⟶ M, P.IsHomLift s f ∧ F.IsMate hP hc j i m f h := by
  have hL : P.obj L = single d := IsHomLift.codomain_eq P s h
  obtain ⟨e, v, hv, he, h₁⟩ := exists_counit hF hM hm (V := V)
  obtain ⟨f, hf, hif⟩ := exists_fac hi (isHomLift_comp (F.isHomLift_addMap hP hh (𝟙 V)) he rfl)
    (attachStep_comp hs).symm
  refine ⟨f, ⟨hf, ?_⟩, fun f' ⟨hf', h'⟩ => eq_of_fac hi hf' hf
    ((h'.fac hF hN hi hs hf' hv h₁).symm.trans hif.symm)⟩
  obtain ⟨u, hu⟩ := hF.exists_isDrop hc j hN
  obtain ⟨u', hu'⟩ := hF.exists_isDrop hd l hL
  obtain ⟨b, hb, eb⟩ := exists_fac (F.isStronglyCocartesian_convolve hP hL V V')
    (isHomLift_comp (F.isHomLift_addMap hP he (𝟙 V')) hm.toIsHomLift rfl) mapStep_attachStep
  refine ⟨u, F.addMap hP h (𝟙 _) ≫ b, hu, ?_, ?_⟩
  · rw [← convolve_natural_left_assoc, eb, hif, addMap_comp_left_assoc]
  · rw [addMap_exchange_assoc, ← hu.natural hF hu' hs hh]
    congr 1
    have h₂ := epi_of_isStronglyCocartesian (isHecke_addStep fun _ => hd)
      (F.isStronglyCocartesian_addMap hP hm (𝟙_ C))
    have h₃ := epi_of_isStronglyCocartesian (isHecke_addStep (isHecke_addStep fun _ => hd))
      (F.isStronglyCocartesian_convolve hP (F.obj_add hP hM V') V V')
    have key : F.addMap hP m (𝟙 (V ⊗ V')) ≫ b = F.convolve hP M V' (V ⊗ V') ≫
        F.addMap hP (𝟙 M) ((α_ V' V V').inv ≫ ε_ V V' ▷ V' ≫ (λ_ V').hom) ≫ m := by
      rw [← cancel_epi (F.convolve hP (F.add hP M V') V V'), ← convolve_natural_left_assoc, eb,
        ← addMap_comp_left_assoc, h₁, addMap_comp_left_assoc, addMap_comp_left_assoc,
        hv.addMap_comp (isHomLift_congr hm.toIsHomLift (Category.comp_id _).symm),
        convolve_natural_middle_assoc, ← reassoc_of% F.convolve_assoc hP M V' V V',
        ← addMap_comp_right_assoc, ← addMap_comp_right_assoc, Iso.hom_inv_id_assoc]
    rw [← cancel_epi (F.addMap hP m (𝟙 (𝟙_ C))), hu'.addMap_last hF hM hm.toIsHomLift,
      ← addMap_exchange_assoc, key, convolve_natural_right_assoc, ← addMap_comp_right_assoc,
      reassoc_of% ExactPairing.coevaluation_evaluation V V', Iso.inv_hom_id, Category.comp_id]

end Mates

variable (hd) [RightRigidCategory C] {i : F.add hP N V ⟶ J} {m : F.add hP M Vᘁ ⟶ L}
  (hN : P.obj N = single c) (hi : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i)
  (hm : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m)
  (hρ : P.IsStronglyCocartesian s ρ)
include hd hN hi hm hρ

/-- **Maps from the join of a value after `N` are determined by a restriction**, when maps from `N`
are. -/
theorem injOn_attach (H : ∀ {L' : 𝒳} {ρ' : L ⟶ L'}, P.IsStronglyCocartesian s ρ' →
      Set.InjOn (fun h : N ⟶ L => h ≫ ρ') {h | P.IsHomLift (𝟙 (single c)) h}) :
    Set.InjOn (fun f : J ⟶ M => f ≫ ρ) {f | P.IsHomLift (𝟙 (single c)) f} := by
  intro f hf f' hf' h
  have hid : Sends (𝟙 (single c)) (0 : Fin 1) j (0 : Fin 1) j := ⟨rfl, rfl⟩
  obtain ⟨l, L', m', ρ', hs, hm', hρ', e⟩ := exists_restrict hd hρ hm
  obtain ⟨a, ⟨ha, hfa⟩, -⟩ := existsUnique_isMate hF hN hi hid hm hf
  obtain ⟨a', ⟨ha', hfa'⟩, -⟩ := existsUnique_isMate hF hN hi hid hm hf'
  have hfρ : P.IsHomLift s (f ≫ ρ) := isHomLift_comp hf hρ.toIsHomLift (Category.id_comp _).symm
  obtain rfl : a = a' := H hρ' ha ha' ((existsUnique_isMate hF hN hi hs hm' hfρ).unique
    ⟨isHomLift_comp ha hρ'.toIsHomLift (Category.id_comp _).symm, hfa.comp e⟩
    ⟨isHomLift_comp ha' hρ'.toIsHomLift (Category.id_comp _).symm,
      (show f' ≫ ρ = f ≫ ρ from h.symm) ▸ hfa'.comp e⟩)
  exact (existsUnique_isMate_right hF hN hi hid hm (IsHomLift.domain_eq P s ρ) ha).unique ⟨hf, hfa⟩
    ⟨hf', hfa'⟩

/-- **Maps from the join of a value after `N` extend from a restriction**, when maps from `N` do. -/
theorem surjOn_attach (H : ∀ {L' : 𝒳} {ρ' : L ⟶ L'}, P.IsStronglyCocartesian s ρ' →
      Set.SurjOn (fun h : N ⟶ L => h ≫ ρ') {h | P.IsHomLift (𝟙 (single c)) h}
        {h | P.IsHomLift s h}) :
    Set.SurjOn (fun f : J ⟶ M => f ≫ ρ) {f | P.IsHomLift (𝟙 (single c)) f}
      {f | P.IsHomLift s f} := by
  intro g hg
  have hid : Sends (𝟙 (single c)) (0 : Fin 1) j (0 : Fin 1) j := ⟨rfl, rfl⟩
  obtain ⟨l, L', m', ρ', hs, hm', hρ', e⟩ := exists_restrict hd hρ hm
  obtain ⟨a, ⟨ha, hga⟩, -⟩ := existsUnique_isMate hF hN hi hs hm' hg
  obtain ⟨b, hb, rfl⟩ := H hρ' ha
  obtain ⟨f, ⟨hf, hfb⟩, -⟩ :=
    existsUnique_isMate_right hF hN hi hid hm (IsHomLift.domain_eq P s ρ) hb
  exact ⟨f, hf, (existsUnique_isMate_right hF hN hi hs hm' (IsHomLift.codomain_eq P s ρ) ha).unique
    ⟨isHomLift_comp hf hρ.toIsHomLift (Category.id_comp _).symm, hfb.comp e⟩ ⟨hg, hga⟩⟩

end SatakeTheory.OneLabelFunctor
