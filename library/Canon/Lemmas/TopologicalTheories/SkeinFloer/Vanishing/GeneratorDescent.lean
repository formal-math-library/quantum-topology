/-
Every perverse sheaf of a pair has generating sections on the pieces.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.StalkGenerators
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Split.PiecewiseConstant
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FibreGermDescent

/-!
# Descent of the generators of vanishing cycles

Let a family of charts have an open set of critical points which lies over the intersection by an
open surjection with connected fibres. On it the cohomology sheaves of the perverse sheaf of the
pair are those of the vanishing cycles of the family, so the generators of the latter give germs
downstairs. These are locally germs of sections and so constant on the fibres, hence germs of one
global section, which generates on each piece. So the perverse sheaf is piecewise constant.

## Main results

* `FarTopology.SkeinFloer.exists_germ_eq_of_locally`: gluing a family of germs.
* `FarTopology.SkeinFloer.StalkGenerators.exists_pieceGenerators`: the sections.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

universe u

/-- A family of germs which is locally given by sections is the family of germs of one global
section. -/
theorem exists_germ_eq_of_locally {R : Type u} [Ring R] {X : TopCat.{u}}
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (a : ∀ x : X, F.presheaf.stalk x)
    (ha : ∀ x, ∃ (U : Opens X) (_ : x ∈ U) (s : F.presheaf.obj (op U)),
      ∀ y (hy : y ∈ U), F.presheaf.germ U y hy s = a y) :
    ∃ t : F.presheaf.obj (op ⊤), ∀ x, F.presheaf.germ ⊤ x (Opens.mem_top x) t = a x := by
  choose U hU s hs using ha
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf U s := fun x x' => by
    refine TopCat.Presheaf.section_ext F _ _ _ fun z hz => ?_
    rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply, hs x z hz.1, hs x' z hz.2]
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' U ⊤ (fun x => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨x, hU x⟩) s hcompat
  refine ⟨t, fun x => ?_⟩
  rw [← hs x x (hU x), ← ht x, F.presheaf.germ_res_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  {k : Type} [Field k] {ι : Type} {Z : ι → Opens L.intersection} {d : ι → ℤ}

/-- **Uniqueness:** over a family with an open set of critical points lying over the intersection
by an open surjection with connected fibres, generators of the vanishing cycles give every
perverse sheaf of the pair generating sections on the pieces. -/
theorem StalkGenerators.exists_pieceGenerators (G : StalkGenerators L k Z d)
    (hcover : ⨆ i, Z i = ⊤) (c : ChartFamily L) (S : Opens c.crit)
    (hsurj : ∀ x : L.intersection, ∃ z ∈ S, c.toIntersection z = x)
    (hopen : IsOpenMap fun z : S => c.toIntersection z.1)
    (hconn : ∀ x, IsPreconnected ((fun z : S => c.toIntersection z.1) ⁻¹' {x}))
    {K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair L k K) :
    ∃ s : ∀ j, (K.obj.homology j).presheaf.obj (op ⊤),
      ∀ j, IsPieceGenerator (degreePiece Z d j) (K.obj.homology j) (s j) := by
  obtain ⟨-, θ, -⟩ := hK
  suffices h : ∀ j, ∃ t : (K.obj.homology j).presheaf.obj (op ⊤),
      IsPieceGenerator (degreePiece Z d j) (K.obj.homology j) t from
    ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩
  intro j
  set F := K.obj.homology j with hF
  -- the cohomology sheaves upstairs
  let pb := TopCat.Sheaf.pullback (ModuleCat.{0} k) c.toIntersection
  let φ : pb.obj F ≅ (c.vanishingCycles k).homology j :=
    ((K.obj.sc j).mapHomologyIso pb).symm ≪≫
      ((DerivedCategory.homologyFunctorFactors _ j).app
        ((pb.mapHomologicalComplex _).obj K.obj)).symm ≪≫
      (DerivedCategory.homologyFunctor _ j).mapIso (θ c) ≪≫
      (DerivedCategory.homologyFunctorFactors _ j).app _
  -- the stalks at a critical point are those downstairs
  have hiso : ∀ z : c.crit,
      IsIso (pullbackStalkHom c.toIntersection F z ≫ (moduleStalk k z).map φ.hom) := fun z => by
    have := isIso_pullbackStalkHom c.toIntersection F z
    infer_instance
  have hbij : ∀ z : c.crit,
      Function.Bijective (pullbackStalkHom c.toIntersection F z ≫ (moduleStalk k z).map φ.hom) :=
    fun z => (ConcreteCategory.isIso_iff_bijective _).1 (hiso z)
  choose a ha using fun z : c.crit => (hbij z).2 (G.gen c z j)
  have hpiece : ∀ x : L.intersection, ∃ i, x ∈ Z i := fun x =>
    Opens.mem_iSup.1 (hcover ▸ Opens.mem_top x : x ∈ ⨆ i, Z i)
  have hzero : ∀ (z : c.crit) (i : ι), c.toIntersection z ∈ Z i → j ≠ d i →
      IsZero ((moduleStalk k (c.toIntersection z)).obj F) := fun z i hi hj =>
    (G.isZero c z i j hi hj).of_iso (have := hiso z; asIso
      (pullbackStalkHom c.toIntersection F z ≫ (moduleStalk k z).map φ.hom))
  -- near every point the germs are those of one section
  have hloc : ∀ z : c.crit, ∃ (W : Opens c.crit) (_ : z ∈ W) (U : Opens L.intersection)
      (s : F.presheaf.obj (op U)),
      ∀ z', z' ∈ W → ∃ h : c.toIntersection z' ∈ U,
        F.presheaf.germ U (c.toIntersection z') h s = a z' := by
    intro z
    obtain ⟨i, hi⟩ := hpiece (c.toIntersection z)
    by_cases hj : j = d i
    · subst hj
      obtain ⟨O, hzO, σ, hσ⟩ := G.exists_section c z i hi
      obtain ⟨U, hzU, s, hs⟩ := F.presheaf.exists_germ_eq (a z)
      have hpull : ∀ (z' : c.crit) (h : c.toIntersection z' ∈ U),
          ((c.vanishingCycles k).homology (d i)).presheaf.germ
              ((Opens.map c.toIntersection).obj U) z' h
              (φ.hom.hom.app _ (pullSectionOn c.toIntersection F U s)) =
            (pullbackStalkHom c.toIntersection F z' ≫ (moduleStalk k z').map φ.hom)
              (F.presheaf.germ U (c.toIntersection z') h s) := by
        intro z' h
        refine (moduleStalk_map_germ φ.hom ((Opens.map c.toIntersection).obj U) h _).symm.trans ?_
        exact congrArg ((moduleStalk k z').map φ.hom)
          (germ_pullSectionOn c.toIntersection F U s z' h)
      have heq : ((c.vanishingCycles k).homology (d i)).presheaf.germ
          ((Opens.map c.toIntersection).obj U) z hzU
          (φ.hom.hom.app _ (pullSectionOn c.toIntersection F U s)) =
          ((c.vanishingCycles k).homology (d i)).presheaf.germ O z hzO σ := by
        rw [hpull z hzU, hs, ha z, hσ z hzO hi]
      obtain ⟨W, hzW, h₁, h₂, hW⟩ := exists_open_germ_eq _ _ heq
      refine ⟨W ⊓ (Opens.map c.toIntersection).obj (Z i), ⟨hzW, hi⟩, U, s,
        fun z' hz' => ⟨h₁ hz'.1, (hbij z').1 ?_⟩⟩
      rw [← hpull z' (h₁ hz'.1), hW z' hz'.1, hσ z' (h₂ hz'.1) hz'.2, ha z']
    · refine ⟨(Opens.map c.toIntersection).obj (Z i), hi, Z i, 0, fun z' hz' => ⟨hz', ?_⟩⟩
      have : Subsingleton (F.presheaf.stalk (c.toIntersection z')) :=
        ModuleCat.subsingleton_of_isZero (hzero z' i hz' hj)
      exact Subsingleton.elim (α := F.presheaf.stalk (c.toIntersection z')) _ _
  -- descent along the open set
  let g : TopCat.of S ⟶ L.intersection :=
    TopCat.ofHom ⟨fun z => c.toIntersection z.1,
      c.toIntersection.hom.continuous.comp continuous_subtype_val⟩
  have hlocS : ∀ z : S, ∃ (W : Opens (TopCat.of S)) (_ : z ∈ W) (U : Opens L.intersection)
      (s : F.presheaf.obj (op U)),
      ∀ z', z' ∈ W → ∃ h : g z' ∈ U, F.presheaf.germ U (g z') h s = a z'.1 := by
    intro z
    obtain ⟨W, hW, U, s, hs⟩ := hloc z.1
    exact ⟨⟨Subtype.val ⁻¹' (W : Set c.crit), W.isOpen.preimage continuous_subtype_val⟩, hW, U, s,
      fun z' hz' => hs z'.1 hz'⟩
  have hconst : ∀ z z' : S, ∀ h : g z' = g z, h ▸ a z'.1 = a z.1 := fun z z' h =>
    fibreGerm_eq_of_connected g F (fun z : S => a z.1) hconn hlocS h
  choose σ hσS hσ using hsurj
  let b : ∀ x, F.presheaf.stalk x := fun x => hσ x ▸ a (σ x)
  have hb : ∀ z : S, b (g z) = a z.1 := fun z =>
    hconst z ⟨σ (g z), hσS (g z)⟩ (hσ (g z))
  obtain ⟨t, ht⟩ := exists_germ_eq_of_locally F b fun x => by
    obtain ⟨W, hW, U, s, hs⟩ := hlocS ⟨σ x, hσS x⟩
    obtain ⟨hU, -⟩ := hs _ hW
    let O : Opens L.intersection := ⟨g '' (W : Set S), hopen _ W.isOpen⟩
    refine ⟨O ⊓ U, ⟨⟨⟨σ x, hσS x⟩, hW, hσ x⟩, hσ x ▸ hU⟩,
      F.presheaf.map (homOfLE inf_le_right).op s, fun y hy => ?_⟩
    obtain ⟨⟨z, hz, rfl⟩, hyU⟩ := hy
    obtain ⟨hzU, hz'⟩ := hs z hz
    rw [hb z]
    exact (F.presheaf.germ_res_apply _ (g z) _ s).trans hz'
  refine ⟨t, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := hpiece x
    obtain ⟨z, -, rfl⟩ : ∃ z ∈ S, c.toIntersection z = x := ⟨σ x, hσS x, hσ x⟩
    exact hzero z i hi fun hj => hx (mem_degreePiece hj.symm hi)
  · obtain ⟨⟨i, hij⟩, hi⟩ := Opens.mem_iSup.1 hx
    obtain ⟨z, rfl⟩ : ∃ z : S, g z = x := ⟨⟨σ x, hσS x⟩, hσ x⟩
    subst hij
    rw [ht, hb z]
    have hgen := G.bijective c z.1 i hi
    have he : (fun r : k => r • G.gen c z.1 (d i)) =
        (pullbackStalkHom c.toIntersection F z.1 ≫ (moduleStalk k z.1).map φ.hom) ∘
          fun r : k => r • a z.1 := funext fun r => by
      rw [Function.comp_apply, map_smul, ha z.1]
    rw [he] at hgen
    exact ((hbij z.1).of_comp_iff' (fun r : k => r • a z.1)).1 hgen

end FarTopology.SkeinFloer

end
