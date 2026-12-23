import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Canon.Lemmas.Topology.SectionSheaf.EtaleSpace

/-!
# Lifting a section near a compact set

A map of sheaves of modules that is bijective on the stalks at the points of a compact set `K` of a
Hausdorff space lifts every section of its target near `K`.

## Main results

* `TopCat.Sheaf.Microlocal.exists_section_of_bijective_stalk`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology Set TopCat.Presheaf.EtaleSpace

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {k : Type u} [Ring k] {M : TopCat.{u}} {A B : TopCat.Sheaf (ModuleCat.{u} k) M}

/-- The map of étale spaces induced by a map of sheaves. -/
def mapEtale (φ : A ⟶ B) (e : A.presheaf.EtaleSpace) : B.presheaf.EtaleSpace :=
  ⟨e.base, (moduleStalk k e.base).map φ e.germ⟩

/-- The map of étale spaces maps the germs of a section to the germs of its image. -/
theorem mapEtale_ofSection (φ : A ⟶ B) {U : Opens M} (t : A.presheaf.obj (op U)) (x : U) :
    mapEtale φ (ofSection t x) = ofSection (φ.hom.app (op U) t) x :=
  congrArg (TopCat.Presheaf.EtaleSpace.mk x.1)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x.1 x.2 φ.hom t)

/-- The map of étale spaces is continuous. -/
theorem continuous_mapEtale (φ : A ⟶ B) : Continuous (mapEtale φ) := by
  refine continuous_of_eventually (continuous_base _) fun e => ?_
  obtain ⟨U, t, ht⟩ := eventually_of_continuousAt (continuousAt_id (x := e))
  refine ⟨U, φ.hom.app (op U) t, ht.mono fun e' ⟨h, h'⟩ => ⟨h, ?_⟩⟩
  exact (congrArg (mapEtale φ) h').trans (mapEtale_ofSection φ t _)

/-- A section lifts near a compact set along a map that is bijective on the stalks there. -/
theorem exists_section_of_bijective_stalk [T2Space M] (φ : A ⟶ B) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∈ K, Function.Bijective ((moduleStalk k x).map φ)) (s : B.presheaf.obj (op ⊤)) :
    ∃ (V : Opens M) (t : A.presheaf.obj (op V)), K ⊆ V ∧ ∀ (x : M) (hx : x ∈ V),
      (moduleStalk k x).map φ (A.presheaf.germ V x hx t) =
        B.presheaf.germ ⊤ x (Opens.mem_top x) s := by
  let W : Set A.presheaf.EtaleSpace := {e | mapEtale φ e = ofSection s ⟨e.base, Opens.mem_top _⟩}
  have hW : IsOpen W := (isLocalHomeomorph_base B.presheaf).isLocallyInjective.isOpen_eqLocus
    (continuous_mapEtale φ)
    ((continuous_ofSection s).comp ((continuous_base A.presheaf).subtype_mk _)) rfl
  have h1 (x : K) : ∃ e ∈ W, e.base = x.1 := by
    obtain ⟨e, he⟩ := (h x x.2).2 (B.presheaf.germ ⊤ x.1 (Opens.mem_top _) s)
    exact ⟨⟨x, e⟩, congrArg (TopCat.Presheaf.EtaleSpace.mk x.1) he, rfl⟩
  have h2 {e e' : A.presheaf.EtaleSpace} (he : e ∈ W) (he' : e' ∈ W) (hK : e.base ∈ K)
      (hb : e.base = e'.base) : e = e' := by
    obtain ⟨x, a⟩ := e
    obtain ⟨y, a'⟩ := e'
    cases hb
    exact congrArg (TopCat.Presheaf.EtaleSpace.mk x) ((h x hK).1
      (eq_of_heq (TopCat.Presheaf.EtaleSpace.mk.inj (he.trans he'.symm)).2))
  choose g hgW hg using h1
  have hgc : Continuous g := by
    refine continuous_of_eventually (continuous_subtype_val.congr fun x => (hg x).symm) fun x => ?_
    obtain ⟨U, hU, t, ht⟩ := exists_ofSection_eq (g x)
    have hO : IsOpen (Subtype.val '' (ofSection t ⁻¹' W)) :=
      U.isOpenEmbedding'.isOpenMap _ (hW.preimage (continuous_ofSection t))
    have hx : x.1 ∈ Subtype.val '' (ofSection t ⁻¹' W) := by
      refine ⟨⟨(g x).base, hU⟩, ?_, hg x⟩
      rw [mem_preimage, ht]
      exact hgW x
    refine ⟨U, t, ?_⟩
    filter_upwards [(hO.preimage continuous_subtype_val).mem_nhds hx] with w ⟨y, hy, hyw⟩
    have hy' : y.1 = (g w).base := hyw.trans (hg w).symm
    have hwU : (g w).base ∈ U := hy' ▸ y.2
    obtain rfl : y = ⟨(g w).base, hwU⟩ := Subtype.ext hy'
    exact ⟨hwU, h2 (hgW w) hy ((hg w).symm ▸ w.2) rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨N, hN, hgN, hNb⟩ := InjOn.exists_isOpen_superset (f := base (F := A.presheaf))
    (s := range g) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      rw [hg, hg] at hxy
      rw [Subtype.ext hxy]) (isCompact_range hgc) (fun e _ => (continuous_base _).continuousAt)
    fun e _ => by
      obtain ⟨U, hU, he, h⟩ := (isLocalHomeomorph_base A.presheaf).isLocallyInjective e
      exact ⟨U, hU.mem_nhds he, h⟩
  let p : ↥(N ∩ W) → M := fun e => e.1.base
  have hp : IsOpenEmbedding p := ((isLocalHomeomorph_base A.presheaf).comp
    (hN.inter hW).isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      fun e e' h => Subtype.ext (hNb e.2.1 e'.2.1 h)
  let V : Opens M := ⟨range p, hp.isOpen_range⟩
  let e : ↥(N ∩ W) ≃ₜ V := hp.isEmbedding.toHomeomorph
  have he (x : V) : (e.symm x).1.base = x := Subtype.ext_iff.1 (e.apply_symm_apply x)
  obtain ⟨t, ht, -⟩ := existsUnique_section (continuous_subtype_val.comp e.symm.continuous) he
  refine ⟨V, t, fun x hx => ⟨⟨g ⟨x, hx⟩, hgN ⟨_, rfl⟩, hgW _⟩, hg ⟨x, hx⟩⟩, fun x hx => ?_⟩
  have h3 : ofSection t ⟨x, hx⟩ ∈ W := by
    rw [ht]
    exact (e.symm ⟨x, hx⟩).2.2
  exact eq_of_heq (TopCat.Presheaf.EtaleSpace.mk.inj h3).2

end TopCat.Sheaf.Microlocal
