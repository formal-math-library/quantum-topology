import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedProducts

/-!
# Units joined to an object

Let the value at the unit, joined after an object over a colour of Hecke kind, give the object back,
naturally for the maps over that colour.  Then the unit can be dropped in one coherent way, which is
natural for all operations between colours.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.KeepsUnits`: the hypothesis.
* `SatakeTheory.OneLabelFunctor.IsDrop`: the coherent way to drop a unit.
* `SatakeTheory.OneLabelFunctor.IsDrop.natural`: it is natural.
* `SatakeTheory.OneLabelFunctor.IsDrop.addMap_comp`, `SatakeTheory.OneLabelFunctor.IsDrop.addMap_last`:
  units before and after another value.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) (hP : HasTuples P)

/-- Joining the value at the unit after an object over a colour of Hecke kind gives the object back,
naturally for the maps over the colour. -/
def KeepsUnits : Prop :=
  ∀ ⦃c : FactorisationColour.{w}⦄ (hc : c.isHecke = true) (j : c.Label),
    ∃ u : ∀ N : 𝒳, P.obj N = single c → (F.add hP N (𝟙_ C) ⟶ N),
      (∀ N hN, P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) (u N hN)) ∧
        ∀ N M hN hM (f : N ⟶ M), P.IsHomLift (𝟙 (single c)) f →
          F.addMap hP f (𝟙 (𝟙_ C)) ≫ u M hM = u N hN ≫ f

variable {c d : FactorisationColour.{w}} (hc : c.isHecke = true) (j : c.Label) {N M J : 𝒳}

/-- The coherent way to drop a unit: of two units the one or the other. -/
structure IsDrop (u : F.add hP N (𝟙_ C) ⟶ N) : Prop where
  universal : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) u
  fac : F.addMap hP u (𝟙 (𝟙_ C)) ≫ u =
    F.convolve hP N (𝟙_ C) (𝟙_ C) ≫ F.addMap hP (𝟙 N) (λ_ (𝟙_ C)).hom ≫ u

variable {F hP}

/-- A unit can be dropped. -/
theorem KeepsUnits.exists_isDrop (hF : F.KeepsUnits hP) (hN : P.obj N = single c) :
    ∃ u : F.add hP N (𝟙_ C) ⟶ N, F.IsDrop hP hc j u := by
  obtain ⟨u, hu, hn⟩ := hF hc j
  have h := hu N hN
  have hm := isStronglyCocartesian_comp (F.isStronglyCocartesian_addMap hP h (𝟙_ C)) h rfl
  have hw : P.IsStronglyCocartesian (convolveAdded (single c) ≫ attachStep hc j (Equiv.swap 0 1))
      (F.convolve hP N (𝟙_ C) (𝟙_ C) ≫ F.addMap hP (𝟙 N) (λ_ (𝟙_ C)).hom ≫ u N hN) :=
    isStronglyCocartesian_comp (F.isStronglyCocartesian_convolve hP hN _ _)
      (isStronglyCocartesian_comp (F.isStronglyCocartesian_addMap_iso hP hN _) h
        (Category.id_comp _).symm) rfl
  have he := (mapStep_attachStep (hc := hc) (j := j)).symm.trans (Category.comp_id _).symm
  obtain ⟨v, hv, e⟩ := exists_fac hm hw.toIsHomLift he
  refine ⟨u N hN ≫ v, isStronglyCocartesian_comp h
    (isStronglyCocartesian_of_fac hm hv (e ▸ hw) he) (Category.comp_id _).symm, ?_⟩
  rw [addMap_comp_left, Category.assoc, reassoc_of% hn N N hN hN v hv, reassoc_of% e]

variable {hc j} {hd : d.isHecke = true} {l : d.Label}

/-- Maps are determined by those with an added unit. -/
theorem KeepsUnits.eq_of_addMap_comp (hF : F.KeepsUnits hP) {i : F.add hP M (𝟙_ C) ⟶ J}
    (hi : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i) {A : 𝒳}
    {X : FactorisationOperad.{w}} {f : X ⟶ single c} {φ ψ : A ⟶ M} (hφ : P.IsHomLift f φ)
    (hψ : P.IsHomLift f ψ) (h : F.addMap hP φ (𝟙 _) ≫ i = F.addMap hP ψ (𝟙 _) ≫ i) : φ = ψ := by
  obtain ⟨u, hu, hn⟩ := hF hc j
  have hM : P.obj M = single c := IsHomLift.codomain_eq P f φ
  obtain ⟨w, hw, e⟩ := exists_fac hi (hu M hM).toIsHomLift (Category.comp_id _).symm
  obtain ⟨Y, p, hp⟩ := hP.hasImages f A (IsHomLift.domain_eq P f φ)
  have hY : P.obj Y = single c := IsHomLift.codomain_eq P f p
  obtain ⟨a, ha, rfl⟩ := exists_fac hp hφ (Category.comp_id _).symm
  obtain ⟨b, hb, rfl⟩ := exists_fac hp hψ (Category.comp_id _).symm
  have hpu := isStronglyCocartesian_comp (F.isStronglyCocartesian_addMap hP hp (𝟙_ C)) (hu Y hY) rfl
  have key : ∀ {a : Y ⟶ M}, P.IsHomLift (𝟙 (single c)) a →
      (F.addMap hP p (𝟙 _) ≫ u Y hY) ≫ a = (F.addMap hP (p ≫ a) (𝟙 _) ≫ i) ≫ w := fun {a} ha => by
    rw [Category.assoc, Category.assoc, e, ← hn Y M hY hM a ha, addMap_comp_left_assoc]
  rw [eq_of_fac hpu ha hb ((key ha).trans ((congrArg (· ≫ w) h).trans (key hb).symm))]

namespace IsDrop

/-- **A unit before another value.** -/
theorem addMap_comp {u : F.add hP N (𝟙_ C) ⟶ N} (hu : F.IsDrop hP hc j u) {V : C}
    {X : FactorisationOperad.{w}} {f : single c ⟶ X} {i : F.add hP N V ⟶ J}
    (hi : P.IsHomLift (attachStep hc j (Equiv.swap 0 1) ≫ f) i) :
    F.addMap hP u (𝟙 V) ≫ i = F.convolve hP N (𝟙_ C) V ≫ F.addMap hP (𝟙 N) (λ_ V).hom ≫ i := by
  have hκ := hu.universal
  have hN : P.obj N = single c := IsHomLift.codomain_eq P (attachStep hc j (Equiv.swap 0 1)) u
  have hm := F.isStronglyCocartesian_addMap hP hκ V
  have he : Epi (F.addMap hP (F.addMap hP u (𝟙 (𝟙_ C))) (𝟙 V)) :=
    epi_of_isStronglyCocartesian (isHecke_addStep (isHecke_addStep fun _ => hc))
      (F.isStronglyCocartesian_addMap hP (F.isStronglyCocartesian_addMap hP hκ (𝟙_ C)) V)
  obtain ⟨i', hi', e⟩ := exists_fac (F.isStronglyCocartesian_convolve hP hN (𝟙_ C) V)
    (isHomLift_comp hm.toIsHomLift hi rfl) (g := attachStep hc j (Equiv.swap 0 1) ≫ f) (by
      rw [← Category.assoc, mapStep_attachStep, Category.assoc])
  rw [← cancel_epi (F.addMap hP (F.addMap hP u (𝟙 (𝟙_ C))) (𝟙 V)), ← addMap_comp_left_assoc, hu.fac,
    addMap_comp_left_assoc, addMap_comp_left_assoc, ← e, convolve_natural_middle_assoc,
    convolve_natural_left_assoc, ← addMap_exchange_assoc, ← e, convolve_natural_right_assoc,
    ← reassoc_of% F.convolve_assoc hP N (𝟙_ C) (𝟙_ C) V, ← addMap_comp_right_assoc, triangle,
    unitors_equal]

variable (hF : F.KeepsUnits hP) {v : F.add hP M (𝟙_ C) ⟶ M}
include hF

/-- **Dropping a unit is natural** for the maps over operations that keep the label. -/
theorem natural {u : F.add hP N (𝟙_ C) ⟶ N} (hu : F.IsDrop hP hc j u) (hv : F.IsDrop hP hd l v)
    {r : single c ⟶ single d} (hr : Sends r (0 : Fin 1) j (0 : Fin 1) l) {f : N ⟶ M}
    (hf : P.IsHomLift r f) : F.addMap hP f (𝟙 _) ≫ v = u ≫ f := by
  have hκ := hu.universal.toIsHomLift
  have hf' : P.IsHomLift (attachStep hc j (Equiv.swap 0 1) ≫ r) (F.addMap hP f (𝟙 _) ≫ v) :=
    isHomLift_comp (F.isHomLift_addMap hP hf _) hv.universal.toIsHomLift (attachStep_comp hr)
  refine hF.eq_of_addMap_comp hv.universal hf' inferInstance ?_
  rw [addMap_comp_left_assoc, hv.fac, convolve_natural_left_assoc, ← addMap_exchange_assoc,
    addMap_comp_left_assoc, hu.addMap_comp hf']

/-- **A unit after another value.** -/
theorem addMap_last (hv : F.IsDrop hP hc j v) (hN : P.obj N = single c) {V : C}
    {i : F.add hP N V ⟶ M} (hi : P.IsHomLift (attachStep hc j (Equiv.swap 0 1)) i) :
    F.addMap hP i (𝟙 _) ≫ v = F.convolve hP N V (𝟙_ C) ≫ F.addMap hP (𝟙 N) (ρ_ V).hom ≫ i := by
  have h₁ := isHomLift_comp (F.isHomLift_addMap hP hi (𝟙 (𝟙_ C))) hv.universal.toIsHomLift rfl
  have h₂ := F.isStronglyCocartesian_convolve hP hN V (𝟙_ C)
  have h₃ : P.IsHomLift (attachStep hc j (Equiv.swap 0 1)) (F.addMap hP (𝟙 N) (ρ_ V).hom ≫ i) :=
    isHomLift_comp (F.isHomLift_addMap_id hP hN _) hi (Category.id_comp _).symm
  refine hF.eq_of_addMap_comp hv.universal h₁
    (isHomLift_comp h₂.toIsHomLift h₃ mapStep_attachStep) ?_
  obtain ⟨i', hi', e⟩ := exists_fac h₂ h₁ mapStep_attachStep
  rw [addMap_comp_left_assoc, hv.fac, convolve_natural_left_assoc, ← addMap_exchange_assoc, ← e,
    convolve_natural_right_assoc, ← reassoc_of% F.convolve_assoc hP N V (𝟙_ C) (𝟙_ C),
    ← addMap_comp_right_assoc, triangle, addMap_comp_left_assoc, addMap_comp_left_assoc, ← e,
    convolve_natural_middle_assoc]

end IsDrop

end SatakeTheory.OneLabelFunctor
