import Canon.Lemmas.SatakeTheory.Existence.Strata.Quotients

/-!
# The quotients of a lax section with given restrictions to strata

Let `J` be a lax section of triangulated categories with strata, whose maps over restrictions to
strata, and to some other objects, the separate ones, are split epimorphisms.  The quotients of its
objects that restrict on every stratum to the objects of `J` there form a lax section again, in one
way.  Its maps over restrictions to separate objects are isomorphisms.

## Main definitions and results

* `SatakeTheory.Stratification.isIso_of_strata`: isomorphisms are detected on strata.
* `SatakeTheory.Stratification.LaxSection.IsSplit`: the hypotheses on `J`.
* `SatakeTheory.Stratification.LaxSection.IsSplit.existsUnique_map`: the maps between the quotients.
* `SatakeTheory.Stratification.LaxSection.IsSplit.isIso_map`: those over restrictions.
* `SatakeTheory.Stratification.LaxSection.IsSplit.eq_zero`: there are no maps to negative shifts.
-/

universe v v' u u'

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.Stratification

variable {O : Type u} [Category.{v} O] {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {S : Stratification 𝒯} {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)}

/-- **Isomorphisms are detected on strata.** -/
theorem isIso_of_strata (S : Stratification 𝒯) {X : O} {A B : 𝒯 X} (φ : A ⟶ B)
    (hφ : ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
      IsIso ((S.transport r).map φ)) : IsIso φ := by
  obtain ⟨C, g, δ, hC⟩ := distinguished_cocone_triangle φ
  refine (Triangle.isZero₃_iff_isIso₁ _ hC).1 (S.isZero_of_strata C fun {U} r hr hU => ?_)
  obtain ⟨δ', h'⟩ := S.isExact r hr _ hC
  exact Triangle.isZero₃_of_isIso₁ _ h' (hφ r hr hU)

namespace LaxSection

/-- The quotient of an object whose maps to the strata are isomorphisms is the object. -/
theorem IsQuotient.isIso {J : S.LaxSection} {X : O} {K : 𝒯 X} {q : J.obj X ⟶ K}
    (hq : J.IsQuotient q) (hX : ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
      IsIso (J.map r)) : IsIso q :=
  S.isIso_of_strata q fun r hr hU => by
    have := hX r hr hU
    obtain ⟨θ, hθ⟩ := hq r hr hU
    rw [← Iso.eq_comp_inv] at hθ
    rw [hθ]
    infer_instance

/-- The maps of a lax section over restrictions to certain objects, among them the strata, are split
epimorphisms, and over strata in the open parts isomorphisms; every map to a stratum is a
restriction to one of these objects followed by a map. -/
structure IsSplit (J : S.LaxSection) (𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)) (𝒰 : ObjectProperty O) :
    Prop where
  source_obj (X : O) : 𝒥 X (J.obj X)
  source {X Y : O} (f : X ⟶ Y) : 𝒥 Y ((S.transport f).obj (J.obj X))
  target {X : O} {K : 𝒯 X} (q : J.obj X ⟶ K) (hq : J.IsQuotient q) : 𝒩 X K
  of_isStratum {U : O} (hU : S.IsStratum U) : 𝒰 U
  exists_factor {X U : O} (hU : S.IsStratum U) (f : X ⟶ U) :
    ∃ (Y : O) (x : X ⟶ Y) (g : Y ⟶ U), 𝒰 Y ∧ S.restriction x ∧ x ≫ g = f
  isSplitEpi {X U : O} (r : X ⟶ U) (hr : S.restriction r) (hU : 𝒰 U) : IsSplitEpi (J.map r)
  isIso {X U : O} (hX : 𝒰 X) (r : X ⟶ U) (hr : S.restriction r) (hU : S.IsStratum U) :
    IsIso (J.map r)
  closed_or_isIso {X U : O} (r : X ⟶ U) (hr : S.restriction r) (hU : S.IsStratum U) :
    (∃ e ∈ S.closed X, ∃ r' : e.1 ⟶ U, S.restriction r' ∧ e.2 ≫ r' = r) ∨ IsIso (J.map r)

namespace IsSplit

variable {J : S.LaxSection} {𝒰 : ObjectProperty O} (hJ : J.IsSplit 𝒥 𝒩 𝒰)

include hJ

/-- The quotients exist. -/
theorem exists_isQuotient (h : S.IsRigid 𝒥 𝒩) (X : O) :
    ∃ (K : 𝒯 X) (q : J.obj X ⟶ K), J.IsQuotient q :=
  h.exists_isQuotient J hJ.source_obj hJ.target
    (fun r hr hU => hJ.isSplitEpi r hr (hJ.of_isStratum hU)) hJ.closed_or_isIso X

/-- A separate object is its own quotient. -/
theorem isQuotient_id {U : O} (hU : 𝒰 U) : J.IsQuotient (𝟙 (J.obj U)) := fun r hr hr' =>
  have := hJ.isIso hU r hr hr'
  ⟨asIso (J.map r), by simp⟩

variable {X Y : O} {K : 𝒯 X} {q : J.obj X ⟶ K} (hq : J.IsQuotient q)

include hq

variable (h : S.IsRigid 𝒥 𝒩)

include h

/-- The restriction of a quotient to a separate object is the object of the lax section there. -/
theorem exists_iso {U : O} (x : X ⟶ U) (hx : S.restriction x) (hU : 𝒰 U) :
    ∃ κ : (S.transport x).obj K ≅ J.obj U, (S.transport x).map q ≫ κ.hom = J.map x := by
  have key : ∀ {V : O} (s : U ⟶ V), S.restriction s → S.IsStratum V →
      ∃ ψ : (S.transport s).obj ((S.transport x).obj K) ≅ (S.transport s).obj (J.obj U),
        (S.transport s).map ((S.transport x).map q) ≫ ψ.hom = (S.transport s).map (J.map x) ∧
          IsSplitEpi ((S.transport s).map ((S.transport x).map q)) := fun {V} s hs hV => by
    obtain ⟨i, hi⟩ := J.exists_comp x s
    have hxs := S.comp_mem _ _ hx hs
    obtain ⟨θ, hθ⟩ := hq (x ≫ s) hxs hV
    have := hJ.isIso hU s hs hV
    have hse := hJ.isSplitEpi (x ≫ s) hxs (hJ.of_isStratum hV)
    have hn := i.hom.naturality q
    dsimp only [Functor.comp_map] at hn
    refine ⟨i.app K ≪≫ θ ≪≫ (asIso (J.map s)).symm, ?_, ?_⟩
    · simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, asIso_inv]
      rw [reassoc_of% hn, reassoc_of% hθ, ← reassoc_of% hi, IsIso.hom_inv_id, Category.comp_id]
    · rw [← Iso.eq_comp_inv] at hθ
      rw [show (S.transport s).map ((S.transport x).map q) =
        i.hom.app _ ≫ (S.transport (x ≫ s)).map q ≫ i.inv.app _ by
          rw [← reassoc_of% hn, Iso.hom_inv_id_app]; exact (Category.comp_id _).symm, hθ]
      infer_instance
  obtain ⟨κ, hκ, -⟩ := h.existsUnique_factor (hJ.source x) (hJ.target _ (hJ.isQuotient_id hU))
    ((S.transport x).map q) (fun s hs hV => (key s hs hV).elim fun _ h => h.2) (J.map x)
    fun s hs hV => (key s hs hV).elim fun ψ h => ⟨ψ.hom, h.1⟩
  have : IsIso κ := S.isIso_of_strata κ fun {V} s hs hV => by
    obtain ⟨ψ, hψ, hse⟩ := key s hs hV
    rw [← (cancel_epi ((S.transport s).map ((S.transport x).map q))).1
      (hψ.trans ((congrArg (S.transport s).map hκ).symm.trans (Functor.map_comp _ _ _)))]
    infer_instance
  exact ⟨asIso κ, hκ⟩

/-- On every stratum, the maps of the lax section factor through the transports of quotients, which
are split epimorphisms. -/
theorem exists_factor_comp {U : O} (f : X ⟶ Y) (r : Y ⟶ U) (hU : S.IsStratum U) :
    IsSplitEpi ((S.transport r).map ((S.transport f).map q)) ∧
      ∃ ψ, (S.transport r).map ((S.transport f).map q) ≫ ψ =
        (S.transport r).map (J.map f) ≫ J.map r := by
  obtain ⟨Z, x, g, hZ, hx, hxg⟩ := hJ.exists_factor hU (f ≫ r)
  obtain ⟨κ, hκ⟩ := hJ.exists_iso hq h x hx hZ
  obtain ⟨i, hi⟩ := J.exists_comp f r
  obtain ⟨j, hj⟩ := J.exists_comp x g
  rw [hi]
  have hn := i.hom.naturality q
  dsimp only [Functor.comp_map] at hn
  generalize f ≫ r = fr at i hi hxg hn ⊢
  subst hxg
  have hm := j.hom.naturality q
  dsimp only [Functor.comp_map] at hm
  have hse := hJ.isSplitEpi x hx hZ
  rw [← Iso.eq_comp_inv] at hκ
  have e : (S.transport r).map ((S.transport f).map q) =
      (i.app _ ≪≫ (j.app _).symm).hom ≫ (S.transport g).map ((S.transport x).map q) ≫
        (j.app _ ≪≫ (i.app _).symm).hom := by
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
    rw [reassoc_of% hm, Iso.inv_hom_id_app_assoc, ← reassoc_of% hn, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  refine ⟨?_, i.hom.app K ≫ j.inv.app K ≫ (S.transport g).map κ.hom ≫ J.map g, ?_⟩
  · rw [e, hκ]
    infer_instance
  · rw [reassoc_of% hn]
    have hm' := j.inv.naturality q
    dsimp only [Functor.comp_map] at hm'
    rw [reassoc_of% hm', ← Functor.map_comp_assoc, hκ, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, hj, Iso.inv_hom_id_app_assoc]

/-- Maps out of the transport of a quotient. -/
theorem existsUnique_factor (f : X ⟶ Y) {N : 𝒯 Y} (hN : 𝒩 Y N)
    (φ : (S.transport f).obj (J.obj X) ⟶ N)
    (hφ : ∀ {U : O} (r : Y ⟶ U), S.restriction r → S.IsStratum U →
      ∃ ψ, (S.transport r).map ((S.transport f).map q) ≫ ψ = (S.transport r).map φ) :
    ∃! φ', (S.transport f).map q ≫ φ' = φ :=
  h.existsUnique_factor (hJ.source f) hN _
    (fun r _ hU => (hJ.exists_factor_comp hq h f r hU).1) φ hφ

/-- **There are no maps to negative shifts.** -/
theorem eq_zero (f : X ⟶ Y) {N : 𝒯 Y} (hN : 𝒩 Y N)
    (φ : (S.transport f).obj K ⟶ N⟦(-1 : ℤ)⟧) : φ = 0 := by
  have hF : S.IsRetractOnStrata 𝒥 ((S.transport f).obj (J.obj X)) :=
    ⟨_, hJ.source f, fun _ _ _ => ⟨Retract.refl _⟩⟩
  refine (hJ.existsUnique_factor hq h f (h.shift N hN) ((S.transport f).map q ≫ φ)
    fun {U} r hr hU => ⟨_, (Functor.map_comp _ _ _).symm⟩).unique rfl ?_
  exact comp_zero.trans
    (h.eq_zero_of_strata hF (h.shift N hN) _ (h.eq_zero_of_retract hF hN _)).symm

/-- **The maps between the quotients.** -/
theorem existsUnique_map {L : 𝒯 Y} {p : J.obj Y ⟶ L} (hp : J.IsQuotient p) (f : X ⟶ Y) :
    ∃! φ : (S.transport f).obj K ⟶ L, (S.transport f).map q ≫ φ = J.map f ≫ p :=
  hJ.existsUnique_factor hq h f (hJ.target p hp) _ fun {U} r hr hU => by
    obtain ⟨ψ, hψ⟩ := (hJ.exists_factor_comp hq h f r hU).2
    obtain ⟨θ, hθ⟩ := hp r hr hU
    exact ⟨ψ ≫ θ.inv, by rw [← Category.assoc, hψ, ← hθ]; simp⟩

/-- **The maps over restrictions to separate objects are isomorphisms.** -/
theorem isIso_map {L : 𝒯 Y} {p : J.obj Y ⟶ L} (hp : J.IsQuotient p) (x : X ⟶ Y)
    (hx : S.restriction x) (hY : 𝒰 Y) (φ : (S.transport x).obj K ⟶ L)
    (hφ : (S.transport x).map q ≫ φ = J.map x ≫ p) : IsIso φ := by
  obtain ⟨κ, hκ⟩ := hJ.exists_iso hq h x hx hY
  have := hp.isIso fun r => hJ.isIso hY r
  rw [(hJ.existsUnique_map hq h hp x).unique hφ (y₂ := κ.hom ≫ p) (by rw [reassoc_of% hκ])]
  infer_instance

end IsSplit

end LaxSection

end SatakeTheory.Stratification
