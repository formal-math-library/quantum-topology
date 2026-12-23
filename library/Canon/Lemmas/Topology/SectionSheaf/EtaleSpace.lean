import Canon.Lemmas.Topology.SectionSheaf.LocallyConstant
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sections of a sheaf and its étale space

The étale space of a presheaf of modules is locally homeomorphic to the base. The sections of a
sheaf of modules over an open set are the continuous sections of its étale space.

## Main results

* `TopCat.Presheaf.EtaleSpace.isLocalHomeomorph_base`: the projection is a local homeomorphism.
* `TopCat.Sheaf.Microlocal.existsUnique_section`: a continuous section of the étale space of a
  sheaf comes from a unique section of the sheaf.
* `TopCat.Sheaf.Microlocal.IsLocallyConstantOn.isCoveringMapOn_base`: the étale space of a sheaf is
  a covering of an open set on which the sheaf is locally constant.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Topology Set Filter

noncomputable section

variable {k : Type u} [Ring k] {M : TopCat.{u}}

namespace TopCat.Presheaf.EtaleSpace

variable {F : Presheaf (ModuleCat.{u} k) M}

/-- The germ of a section at a point, as a point of the étale space. -/
def ofSection {U : Opens M} (t : F.obj (op U)) (x : U) : F.EtaleSpace :=
  ⟨x, F.germ U x x.2 t⟩

/-- Germs at one point agree as points of the étale space exactly when they agree in the stalk. -/
theorem ofSection_eq_iff {U V : Opens M} {s : F.obj (op U)} {t : F.obj (op V)} {x : M}
    (hU : x ∈ U) (hV : x ∈ V) :
    ofSection s ⟨x, hU⟩ = ofSection t ⟨x, hV⟩ ↔ F.germ U x hU s = F.germ V x hV t := by
  simp [ofSection]

/-- A restricted section has the same germs. -/
theorem ofSection_map {U V : Opens M} (i : V ⟶ U) (t : F.obj (op U)) (x : V) :
    ofSection (F.map i.op t) x = ofSection t ⟨x, i.le x.2⟩ := by
  simp [ofSection, F.germ_res_apply]

/-- A point of the étale space is the germ of a section. -/
theorem exists_ofSection_eq (e : F.EtaleSpace) :
    ∃ (U : Opens M) (h : e.base ∈ U) (t : F.obj (op U)), ofSection t ⟨e.base, h⟩ = e := by
  obtain ⟨U, h, t, ht⟩ := F.exists_germ_eq e.germ
  exact ⟨U, h, t, by rw [ofSection, ht]⟩

/-- The germs of a section form an open set of the étale space. -/
theorem isOpen_range_ofSection {U : Opens M} (t : F.obj (op U)) : IsOpen (range (ofSection t)) := by
  refine isOpen_generateFrom_of_mem ⟨U, t, ?_⟩
  ext ⟨y, e⟩
  refine ⟨fun ⟨h, he⟩ => ⟨⟨y, h⟩, congrArg (EtaleSpace.mk y) he.symm⟩, ?_⟩
  rintro ⟨x, hx⟩
  cases hx
  exact ⟨x.2, rfl⟩

/-- The germs of a section vary continuously. -/
theorem continuous_ofSection {U : Opens M} (t : F.obj (op U)) : Continuous (ofSection t) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, s, rfl⟩
  refine isOpen_iff_mem_nhds.2 ?_
  rintro x ⟨hV, hx⟩
  obtain ⟨W, hW, iU, iV, h⟩ := F.germ_eq _ x.2 hV _ _ hx
  filter_upwards [(W.isOpen.preimage continuous_subtype_val).mem_nhds hW] with y hy
  refine ⟨iV.le hy, ?_⟩
  change F.germ U y y.2 t = F.germ V y _ s
  rw [← F.germ_res_apply iU y hy, h, F.germ_res_apply]

/-- The germs of a section form an open embedding. -/
theorem isOpenEmbedding_ofSection {U : Opens M} (t : F.obj (op U)) :
    IsOpenEmbedding (ofSection t) := by
  refine .of_continuous_injective_isOpenMap (continuous_ofSection t)
    (fun x y h => Subtype.ext (congrArg EtaleSpace.base h)) fun W hW => ?_
  obtain ⟨W, hW', rfl⟩ := isOpen_induced_iff.1 hW
  let V : Opens M := ⟨W, ‹IsOpen W›⟩ ⊓ U
  convert isOpen_range_ofSection (F.map (homOfLE inf_le_right : V ⟶ U).op t) using 1
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx, x.2⟩, ofSection_map _ _ _⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, x.2.2⟩, x.2.1, (ofSection_map _ _ _).symm⟩

variable (F) in
/-- The étale space is locally homeomorphic to the base. -/
theorem isLocalHomeomorph_base : IsLocalHomeomorph (base (F := F)) := by
  refine isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 fun e _ => ?_
  obtain ⟨U, h, t, ht⟩ := exists_ofSection_eq e
  have h1 : IsLocalHomeomorph (base ∘ ofSection t) := U.isOpenEmbedding'.isLocalHomeomorph
  exact (h1.isLocalHomeomorphOn (s := univ)).of_comp_right
    (isOpenEmbedding_ofSection t).isLocalHomeomorph.isLocalHomeomorphOn e ⟨_, mem_univ _, ht⟩

/-- A map to the étale space that is locally the germ of a section is continuous. -/
theorem continuous_of_eventually {Z : Type*} [TopologicalSpace Z] {g : Z → F.EtaleSpace}
    (hg : Continuous fun z => (g z).base)
    (h : ∀ z, ∃ (U : Opens M) (t : F.obj (op U)),
      ∀ᶠ w in 𝓝 z, ∃ hw : (g w).base ∈ U, g w = ofSection t ⟨_, hw⟩) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨U, t, ht⟩ := h z
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) ht
  have h1 : Continuous fun w : {w | ∃ hw : (g w).base ∈ U, g w = ofSection t ⟨_, hw⟩} =>
      ofSection t ⟨(g w).base, w.2.1⟩ :=
    (continuous_ofSection t).comp ((hg.comp continuous_subtype_val).subtype_mk _)
  exact h1.congr fun w => w.2.2.symm

/-- A map to the étale space is locally the germ of a section. -/
theorem eventually_of_continuousAt {Z : Type*} [TopologicalSpace Z] {g : Z → F.EtaleSpace} {z : Z}
    (hg : ContinuousAt g z) : ∃ (U : Opens M) (t : F.obj (op U)),
      ∀ᶠ w in 𝓝 z, ∃ hw : (g w).base ∈ U, g w = ofSection t ⟨_, hw⟩ := by
  obtain ⟨U, hU, t, ht⟩ := exists_section_of_tendsto hg
  refine ⟨U, t, ht.mono fun w ⟨hw, h⟩ => ⟨hw, ?_⟩⟩
  rw [ofSection, ← h]

end TopCat.Presheaf.EtaleSpace

namespace TopCat.Sheaf.Microlocal

open TopCat.Presheaf.EtaleSpace

variable {A : TopCat.Sheaf (ModuleCat.{u} k) M}

/-- Sections of a sheaf with the same germs are equal. -/
theorem eq_of_ofSection_eq {U : Opens M} {s t : A.presheaf.obj (op U)}
    (h : ∀ x, ofSection s x = ofSection t x) : s = t :=
  TopCat.Presheaf.section_ext A _ _ _ fun x hx => (ofSection_eq_iff hx hx).1 (h ⟨x, hx⟩)

/-- A continuous section of the étale space of a sheaf comes from a unique section. -/
theorem existsUnique_section {U : Opens M} {g : U → A.presheaf.EtaleSpace} (hc : Continuous g)
    (hg : ∀ x, (g x).base = x) : ∃! t : A.presheaf.obj (op U), ∀ x, ofSection t x = g x := by
  have h : ∀ x : U, ∃ (V : Opens M) (i : V ⟶ U) (t : A.presheaf.obj (op V)), x.1 ∈ V ∧
      ∀ y : V, ofSection t y = g ⟨y, i.le y.2⟩ := by
    intro x
    obtain ⟨V, t, ht⟩ := eventually_of_continuousAt (hc.continuousAt (x := x))
    rw [eventually_nhds_iff] at ht
    obtain ⟨W, hW, hWo, hx⟩ := ht
    obtain ⟨W, hW', rfl⟩ := isOpen_induced_iff.1 hWo
    let W' : Opens M := ⟨W, ‹IsOpen W›⟩ ⊓ U
    have hV : W' ≤ V := fun y hy => by
      obtain ⟨h, -⟩ := hW ⟨y, hy.2⟩ hy.1
      rwa [hg] at h
    refine ⟨W', homOfLE inf_le_right, A.presheaf.map (homOfLE hV).op t, ⟨hx, x.2⟩, fun y => ?_⟩
    obtain ⟨h, h'⟩ := hW ⟨y, y.2.2⟩ y.2.1
    rw [ofSection_map, h']
    exact congrArg (ofSection t) (Subtype.ext (hg ⟨y, y.2.2⟩).symm)
  choose V i t hV ht using h
  obtain ⟨s, hs, -⟩ := A.existsUnique_gluing' V U i (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hV _⟩) t
    fun x y => eq_of_ofSection_eq fun z => by
      exact (ofSection_map _ _ _).trans (((ht x _).trans (ht y ⟨z, z.2.2⟩).symm).trans
        (ofSection_map _ _ _).symm)
  have hs' : ∀ x, ofSection s x = g x := fun x => by
    rw [← ht x ⟨x, hV x⟩, ← hs, ofSection_map]
  exact ⟨s, hs', fun s' h => eq_of_ofSection_eq fun x => by rw [h, hs']⟩

/-- The étale space of a sheaf is a covering of a set on which the sheaf is locally constant. -/
theorem IsLocallyConstantOn.isCoveringMapOn_base {X : Set M} (hA : IsLocallyConstantOn A X) :
    IsCoveringMapOn (base (F := A.presheaf)) X := by
  intro x hx
  obtain ⟨U, hxU, hU⟩ := hA x hx
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage
    (I := WithDiscreteTopology (ToType (A.presheaf.stalk x)))
    ⟨inferInstance, U, hxU, U.isOpen, U.isOpen.preimage (continuous_base _),
      homeomorph U hU x hxU, by simp⟩

/-- Two continuous maps from a connected space to the étale space of a locally constant sheaf with
the same projections are equal if they agree at a point. -/
theorem IsLocallyConstantOn.eq_of_base_eq {X : Set M} (hA : IsLocallyConstantOn A X) {Y : Type*}
    [TopologicalSpace Y] [PreconnectedSpace Y] {g g' : Y → A.presheaf.EtaleSpace}
    (hg : Continuous g) (hg' : Continuous g') (h : ∀ y, (g y).base = (g' y).base)
    (hX : ∀ y, (g y).base ∈ X) {y₀ : Y} (h₀ : g y₀ = g' y₀) (y : Y) : g y = g' y := by
  have hX' (y : Y) : (g' y).base ∈ X := h y ▸ hX y
  have h1 := hA.isCoveringMapOn_base.isCoveringMap_restrictPreimage.eq_of_comp_eq
    (hg.subtype_mk hX) (hg'.subtype_mk hX') (funext fun y => Subtype.ext (h y)) y₀
    (Subtype.ext h₀)
  exact congrArg Subtype.val (congrFun h1 y)

end TopCat.Sheaf.Microlocal
