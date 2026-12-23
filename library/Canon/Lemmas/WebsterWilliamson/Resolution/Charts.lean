import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.InducedTopology
import Canon.Lemmas.WebsterWilliamson.Resolution.UniversalFamily
import Canon.Lemmas.WebsterWilliamson.Resolution.UnitLoci
import Canon.Lemmas.WeightDuality.SmoothCartesian

/-!
# Unimodular families on the schemes over a quotient stack

On the lisse-étale site of a quotient stack, the products of a representable presheaf with the
presheaves of families of matrices and of unimodular families are representable: a smooth algebra
over an object of the site gives an object. One of two functions with the sum one is locally
invertible. Hence `WebsterWilliamson.Resolution.isAcyclicBelow_unimodular` applies to the free
sheaves of modules on this site, if the functions are acyclic.

## Main results

* `WebsterWilliamson.QuotientStack.LisseEtale.isUnimodularClass`
* `WebsterWilliamson.QuotientStack.LisseEtale.isUnitLocal_functions`
-/

open CategoryTheory Opposite FunctorToTypes

noncomputable section

namespace CategoryTheory

universe v u

/-- Let a presheaf map to a representable one. It is representable, if all its elements come from
one of them by unique maps over the representable presheaf. -/
theorem exists_yoneda_iso_of_existsUnique {C : Type u} [Category.{v} C] {W Z : Cᵒᵖ ⥤ Type v}
    {p r : C} (e : yoneda.obj p ≅ Z) (π : W ⟶ Z) (b : r ⟶ p) (w : W.obj (op r))
    (hw : π.app (op r) w = e.hom.app (op r) b) (h : ∀ {q : C} (f : q ⟶ p) (x : W.obj (op q)),
      π.app (op q) x = e.hom.app (op q) f → ∃! g : q ⟶ r, g ≫ b = f ∧ W.map g.op w = x) :
    ∃ i : yoneda.obj r ≅ W, i.hom ≫ π = yoneda.map b ≫ e.hom := by
  have he {q : C} (g : q ⟶ r) : π.app (op q) (W.map g.op w) = e.hom.app (op q) (g ≫ b) :=
    congr($(π.naturality g.op) w).trans ((congrArg (Z.map g.op) hw).trans
      congr($(e.hom.naturality g.op) b).symm)
  have (q : Cᵒᵖ) : IsIso ((yonedaEquiv.symm w).app q) := by
    refine (isIso_iff_bijective _).2 ((Function.bijective_iff_existsUnique _).2 fun x ↦ ?_)
    obtain ⟨g, ⟨-, hg⟩, hg'⟩ := h (e.inv.app q (π.app q x)) x
      congr(($(e.inv_hom_id)).app q (π.app q x)).symm
    refine ⟨g, hg, fun g' h' ↦ hg' g' ⟨?_, h'⟩⟩
    have h₁ : e.hom.app q (g' ≫ b) = π.app q x := (he g').symm.trans (congrArg (π.app q) h')
    exact congr(($(e.hom_inv_id)).app q (g' ≫ b)).symm.trans (congrArg (e.inv.app q) h₁)
  have := NatIso.isIso_of_isIso_app (yonedaEquiv.symm w)
  exact ⟨asIso (yonedaEquiv.symm w), WebsterWilliamson.Resolution.hom_ext_apply fun _ g ↦ he g⟩

end CategoryTheory

namespace WebsterWilliamson.QuotientStack.LisseEtale

open Resolution

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

section OfSmooth

variable (p : LisseEtale S F) (B : Type) [CommRing B] [Algebra k B] [Algebra p.ring B]
  [IsScalarTower k p.ring B] [Algebra.Smooth p.ring B]

/-- A smooth algebra over an object of the site. -/
def ofSmooth : LisseEtale S F :=
  ⟨⟨.of k B, (IsScalarTower.toAlgHom k p.ring B).comp p.structureMap,
    mapPoint (IsScalarTower.toAlgHom k p.ring B) p.point⟩,
    .comp (RingHom.finiteType_algebraMap.2 inferInstance) p.finiteType,
    WeightDuality.isSmooth_mapPoint p.isSmooth _ (RingHom.smooth_algebraMap.2 inferInstance)⟩

/-- The map from a smooth algebra over an object of the site. -/
def ofSmoothMap : p.ofSmooth B ⟶ p :=
  .mk (p := p.ofSmooth B) (IsScalarTower.toAlgHom k p.ring B) rfl 1 (one_smul _ _)

variable {p B}

/-- Maps to a smooth scheme over an object of the site are given by the maps of functions. -/
theorem existsUnique_comp_ofSmoothMap {q : LisseEtale S F} (f : q ⟶ p) {ψ : B →+* q.ring}
    (hψ : ψ.comp (algebraMap p.ring B) = f.algHom.toRingHom) :
    ∃! g : q ⟶ p.ofSmooth B, g ≫ p.ofSmoothMap B = f ∧ g.algHom.toRingHom = ψ := by
  let ψ' : B →ₐ[k] q.ring := ⟨ψ, fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k p.ring B]
    exact congr($hψ _).trans (f.algHom.commutes c)⟩
  have h : ψ'.comp (IsScalarTower.toAlgHom k p.ring B) = f.algHom := AlgHom.ext fun c ↦ congr($hψ c)
  refine ⟨.mk (q := p.ofSmooth B) ψ' ?_ f.translation ?_, ⟨Hom.ext h ?_, rfl⟩, fun g ⟨hg, hg'⟩ ↦
    Hom.ext (AlgHom.ext fun b ↦ congr($hg' b)) ?_⟩
  · exact (AlgHom.comp_assoc ..).symm.trans ((congrArg (·.comp p.structureMap) h).trans
      f.comp_structureMap)
  · exact f.translation_smul.trans ((congrArg (mapPoint · p.point) h).symm.trans (mapPoint_comp ..))
  · exact (congrArg (· * f.translation) (map_one (mapGroup ψ'))).trans (one_mul _)
  · exact ((congrArg (· * g.translation) (map_one (mapGroup g.algHom))).trans
      (one_mul _)).symm.trans congr(($hg).translation)

variable {Z : (LisseEtale S F)ᵒᵖ ⥤ Type}

/-- The product of a representable presheaf with a functor of the functions is representable, if the
functor is. -/
theorem exists_yoneda_iso_prod (e : yoneda.obj p ≅ Z) {G : CommRingCat.{0} ⥤ Type}
    (u : G.obj (.of B)) (hu : ∀ {D : CommRingCat.{0}} (f : p.ring →+* D) (x : G.obj D),
      ∃! ψ : B →+* D, ψ.comp (algebraMap p.ring B) = f ∧ G.map (CommRingCat.ofHom ψ) u = x) :
    ∃ i : yoneda.obj (p.ofSmooth B) ≅ prod Z (functions S F ⋙ G),
      i.hom ≫ prod.fst = yoneda.map (p.ofSmoothMap B) ≫ e.hom := by
  refine exists_yoneda_iso_of_existsUnique (W := prod Z (functions S F ⋙ G)) e prod.fst
    (p.ofSmoothMap B) (e.hom.app (op (p.ofSmooth B)) (p.ofSmoothMap B), u) rfl
      fun {q} f ⟨z, x⟩ hz ↦ ?_
  obtain ⟨ψ, ⟨h₁, h₂⟩, h₃⟩ := hu f.algHom.toRingHom x
  obtain ⟨g, ⟨hg, hg'⟩, hg''⟩ := existsUnique_comp_ofSmoothMap f h₁
  refine ⟨g, ⟨hg, Prod.ext (congr($(e.hom.naturality g.op) (p.ofSmoothMap B)).symm.trans
    ((congrArg (e.hom.app (op q)) hg).trans hz.symm)) ?_⟩, fun g' ⟨h, h'⟩ ↦
      hg'' g' ⟨h, h₃ _ ⟨congr(($h).algHom.toRingHom), congr(($h').2)⟩⟩⟩
  exact (congrArg (fun ψ ↦ G.map (CommRingCat.ofHom ψ) u) hg').trans h₂

/-- The locus where a function is invertible is representable. -/
theorem nonempty_yoneda_iso_unitLocus (e : yoneda.obj p ≅ Z) (a : Z ⟶ functions S F ⋙ forget _)
    {c : p.ring} (hc : value a (e.hom.app (op p) (𝟙 p)) = c) :
    Nonempty (yoneda.obj (p.ofSmooth (Localization.Away c)) ≅ (unitLocus a).toFunctor) := by
  have he {q : LisseEtale S F} (f : q ⟶ p) :
      value a (e.hom.app (op q) f) = f.algHom c := by
    have h₁ : Z.map f.op (e.hom.app (op p) (𝟙 p)) = e.hom.app (op q) (f ≫ 𝟙 p) :=
      congr($(e.hom.naturality f.op) (𝟙 p)).symm
    rw [Category.comp_id] at h₁
    rw [← h₁, value_map, hc]
    rfl
  let b := p.ofSmoothMap (Localization.Away c)
  refine (exists_yoneda_iso_of_existsUnique (W := (unitLocus a).toFunctor) e (unitLocus a).ι b
    ⟨e.hom.app _ b, (congrArg IsUnit (he b)).mpr
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c)⟩ rfl
      fun {q} f ⟨z, x⟩ hz ↦ ?_).nonempty
  have hx : IsUnit (f.algHom.toRingHom c) := (congrArg IsUnit ((congrArg _ hz).trans (he f))).mp x
  have hl := IsLocalization.Away.lift_comp (S := Localization.Away c) c hx
  obtain ⟨g, ⟨hg, hg'⟩, hg''⟩ := existsUnique_comp_ofSmoothMap f hl
  refine ⟨g, ⟨hg, Subtype.ext (congr($(e.hom.naturality g.op) b).symm.trans
    ((congrArg (e.hom.app (op q)) hg).trans hz.symm))⟩, fun g' ⟨h, h'⟩ ↦
      hg'' g' ⟨h, IsLocalization.ringHom_ext (S := Localization.Away c) (.powers c)
        (congr(($h).algHom.toRingHom).trans hl.symm)⟩⟩

end OfSmooth

variable (S F) (n : Type) [Fintype n] [DecidableEq n]

/-- The class of the representable presheaves contains their products with families of matrices, and
the loci where functions are invertible. -/
theorem isUnimodularClass : IsUnimodularClass (functions S F) n
    fun Z ↦ ∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ Z) where
  prod_weightedMatrices M := fun ⟨p, ⟨e⟩⟩ ↦
    ⟨_, (exists_yoneda_iso_prod e (G := weightedMatrices n M) (universalMatrices n M p.ring)
      existsUnique_map_universalMatrices).nonempty⟩
  prod_unimodular M := fun ⟨p, ⟨e⟩⟩ ↦
    ⟨_, (exists_yoneda_iso_prod e (G := unimodular n M) (universalFamily n M p.ring)
      existsUnique_map_universalFamily).nonempty⟩
  unitLocus a := fun ⟨_, ⟨e⟩⟩ ↦ ⟨_, nonempty_yoneda_iso_unitLocus e a rfl⟩

/-- One of two functions with the sum one is locally invertible. -/
theorem isUnitLocal_functions (R : Type) [CommRing R] :
    IsUnitLocal (freeSheaf (lisseEtaleTopology S F) R) (functions S F) := by
  refine isUnitLocal_freeSheaf fun q (a b : q.ring) hab ↦ ?_
  let T : Sieve q :=
    { arrows _ f := IsUnit (f.algHom a) ∨ IsUnit (f.algHom b)
      downward_closed hf g := hf.imp (·.map g.algHom) (·.map g.algHom) }
  refine ⟨T, fun P ↦ ?_, fun _ _ hf ↦ hf⟩
  obtain ⟨c, hc, hcP⟩ : ∃ c, (IsUnit (algebraMap q.ring (Localization.Away c) a) ∨
      IsUnit (algebraMap q.ring (Localization.Away c) b)) ∧ c ∉ P.asIdeal := by
    by_cases ha : a ∈ P.asIdeal
    · exact ⟨b, .inr (IsLocalization.Away.algebraMap_isUnit b), fun hb ↦
        P.2.ne_top ((Ideal.eq_top_iff_one _).2 (hab ▸ add_mem ha hb))⟩
    · exact ⟨a, .inl (IsLocalization.Away.algebraMap_isUnit a), ha⟩
  have : Algebra.Etale q.ring (Localization.Away c) := .of_isLocalizationAway c
  exact ⟨_, q.ofEtaleMap (Localization.Away c), hc, isEtale_ofEtaleMap _ _,
    (PrimeSpectrum.localization_away_comap_range (Localization.Away c) c).ge hcP⟩

end WebsterWilliamson.QuotientStack.LisseEtale
