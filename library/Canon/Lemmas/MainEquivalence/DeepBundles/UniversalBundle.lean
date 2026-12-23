import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.MainEquivalence.DeepBundles.EquivariantMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families

/-!
# The universal bundle with a given bundle for the quotient group

Let `P → M` be a retraction of affine groups, for instance a parabolic subgroup and its Levi
subgroup. The bundles for `P` whose bundle for `M` is a base change of a given family of bundles
have a universal member as soon as the twisted points of the family have one on the overlap of two
charts.

## Main definitions

* `MainEquivalence.groupMap`: the homomorphism of group schemes of a map of Hopf algebras.
* `MainEquivalence.IsRestrictionAlong`: the restriction of a map to an induced bundle to the charts.

## Main results

* `MainEquivalence.exists_isInitial_structuredArrow`: the universal bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open Opposite

namespace MainEquivalence

open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {r : L →ₐc[k] H}

variable (r) in
/-- The homomorphism of group schemes of a map of Hopf algebras. -/
abbrev groupMap : (Spec (.of H)).asOver (Spec (CommRingCat.of k)) ⟶
    (Spec (.of L)).asOver (Spec (CommRingCat.of k)) :=
  algHomEquivSpec (r : L →ₐ[k] H)

instance : IsMonHom (groupMap r) := BorelTorus.isMonHom_algHomEquivSpec r

variable [IsAffineHom ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  {F : BunPoint X ((Spec (.of L)).asOver (Spec (.of k)))}
  {b b' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (A : Restriction C F)
  (B : Restriction C b) (B' : Restriction C b')

/-- A map of families along a map of groups is the restriction of a map of bundles to the induced
bundle. -/
structure IsRestrictionAlong (m : F ⟶ (inducedFunctor X (groupMap r)).obj b)
    (κ : ChartFamily.MapAlong r ⟨F.algebra, A.family⟩ ⟨b.algebra, B.family⟩) : Prop where
  base : κ.base = m.map
  comm₀ : κ.map.hom₀.specMap ≫ A.map₀ =
    B.map₀ ≫ toInducedAlong (groupMap r) b.torsor ≫ m.torsor.hom
  comm₁ : κ.map.hom₁.specMap ≫ A.map₁ =
    B.map₁ ≫ toInducedAlong (groupMap r) b.torsor ≫ m.torsor.hom

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  [IsSmoothProjectiveCurve X.hom] in
variable (b) in
/-- A map of bundles to an induced bundle is equivariant along the map of groups. -/
theorem act_comp_hom (m : F ⟶ (inducedFunctor X (groupMap r)).obj b) :
    b.torsor.act ≫ toInducedAlong (groupMap r) b.torsor ≫ m.torsor.hom =
      lift (fst _ _ ≫ toInducedAlong (groupMap r) b.torsor ≫ m.torsor.hom)
        (snd _ _ ≫ groupMap r) ≫ F.torsor.act := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.torsor.hom)
    (act_toInducedAlong (groupMap r) b.torsor)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) m.torsor.act_hom).trans ((comp_lift_assoc _ _ _ _).trans ?_))))
  refine congrArg (· ≫ F.torsor.act) (congrArg₂ lift ?_ ?_)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.torsor.hom) (lift_fst _ _)).trans
      (Category.assoc _ _ _))
  · exact lift_snd _ _

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  [IsSmoothProjectiveCurve X.hom] in
variable (b) in
/-- A map of bundles to an induced bundle lies over the map of algebras. -/
theorem comp_hom_proj (m : F ⟶ (inducedFunctor X (groupMap r)).obj b) :
    (toInducedAlong (groupMap r) b.torsor ≫ m.torsor.hom) ≫ F.torsor.proj =
      b.torsor.proj ≫ (X ◁ algHomEquivSpec m.map.hom) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) m.torsor.isPullback.w).trans
    (toInducedAlong_proj_assoc (groupMap r) b.torsor _))

/-- Every map of bundles to an induced bundle restricts to the charts. -/
theorem exists_isRestrictionAlong (m : F ⟶ (inducedFunctor X (groupMap r)).obj b) :
    ∃ κ, IsRestrictionAlong A B m κ := by
  obtain ⟨κ, h₀, h₁⟩ := exists_familyHomAlong A.isRealisation B.isRealisation (comp_hom_proj b m)
    (act_comp_hom b m)
  exact ⟨⟨m.map, κ⟩, rfl, h₀, h₁⟩

/-- Every map of families along the map of groups is the restriction of a map of bundles. -/
theorem exists_isRestrictionAlong_of_mapAlong
    (κ : ChartFamily.MapAlong r ⟨F.algebra, A.family⟩ ⟨b.algebra, B.family⟩) :
    ∃ m, IsRestrictionAlong A B m κ := by
  obtain ⟨t, ht, ha, h₀, h₁⟩ :=
    exists_equivariant_of_familyHomAlong A.isRealisation B.isRealisation κ.map
  obtain ⟨θ, ⟨e₁, e₂, e₃⟩, -⟩ := SchemeTorsor.existsUnique_induced_desc (groupMap r)
    (toInducedAlong (groupMap r) b.torsor) (toInducedAlong_proj _ _) (act_toInducedAlong _ _)
    (F := F.torsor) t ht ha
  exact ⟨⟨κ.base, ⟨θ, SchemeTorsor.isPullback_of_equivariant θ e₂ e₃, e₃⟩⟩, rfl,
    h₀.symm.trans (congrArg (B.map₀ ≫ ·) e₁.symm), h₁.symm.trans (congrArg (B.map₁ ≫ ·) e₁.symm)⟩

variable {A B} {m m' : F ⟶ (inducedFunctor X (groupMap r)).obj b}
  {κ κ' : ChartFamily.MapAlong r ⟨F.algebra, A.family⟩ ⟨b.algebra, B.family⟩}

namespace IsRestrictionAlong

/-- The restriction is unique. -/
theorem right_unique (h : IsRestrictionAlong A B m κ) (h' : IsRestrictionAlong A B m κ') :
    κ = κ' := by
  have hb : κ.base = κ'.base := h.base.trans h'.base.symm
  refine ChartFamily.MapAlong.ext_of_eq hb
    (algHom_eq_of_isBaseChange A.isRealisation.isBaseChange₀ (fun a ↦ ?_)
      (h.comm₀.trans h'.comm₀.symm))
    (algHom_eq_of_isBaseChange A.isRealisation.isBaseChange₁ (fun a ↦ ?_)
      (h.comm₁.trans h'.comm₁.symm))
  · rw [κ.map.hom₀.map_algebraMap, κ'.map.hom₀.map_algebraMap, hb]
  · rw [κ.map.hom₁.map_algebraMap, κ'.map.hom₁.map_algebraMap, hb]

/-- A map of bundles is determined by its restriction. -/
theorem left_unique (h : IsRestrictionAlong A B m κ) (h' : IsRestrictionAlong A B m' κ) :
    m = m' := by
  have e : toInducedAlong (groupMap r) b.torsor ≫ m.torsor.hom =
      toInducedAlong (groupMap r) b.torsor ≫ m'.torsor.hom :=
    (B.isRealisation.isBaseChange₀.isOpenPair B.isRealisation.isBaseChange₁
      (C.isOpenPair_chart b.algebra)).hom_ext (h.comm₀.symm.trans h'.comm₀)
      (h.comm₁.symm.trans h'.comm₁)
  have hm : m.map = m'.map := h.base.symm.trans h'.base
  clear h h'
  obtain ⟨f, t⟩ := m
  obtain ⟨f', t'⟩ := m'
  obtain rfl : f = f' := hm
  exact BunPoint.Hom.ext rfl ((SchemeTorsor.existsUnique_induced_desc (groupMap r)
    (toInducedAlong (groupMap r) b.torsor) (toInducedAlong_proj _ _) (act_toInducedAlong _ _)
    (F := F.torsor) _ (comp_hom_proj b ⟨f, t⟩) (act_comp_hom b ⟨f, t⟩)).unique
      ⟨rfl, t.isPullback.w, t.act_hom⟩ ⟨e.symm, t'.isPullback.w, t'.act_hom⟩)

variable {B'}

/-- Restrictions compose with maps of bundles. -/
theorem comp (h : IsRestrictionAlong A B m κ) (g : b ⟶ b') :
    IsRestrictionAlong A B' (m ≫ (inducedFunctor X (groupMap r)).map g)
      (κ.comp ⟨g.map, B.hom B' g⟩) := by
  have e : toInducedAlong (groupMap r) b'.torsor ≫
      ((inducedFunctor X (groupMap r)).map g).torsor.hom =
        g.torsor.hom ≫ toInducedAlong (groupMap r) b.torsor :=
    toInducedAlong_inducedMapOver g.torsor
  obtain ⟨g₀, g₁⟩ := B.hom_spec B' g
  have key {Z Z' : Over (Spec (CommRingCat.of k))} {p : Z ⟶ b.torsor.tot} {p' : Z' ⟶ b'.torsor.tot}
      {q : Z' ⟶ Z} (hp : q ≫ p = p' ≫ g.torsor.hom) :
      q ≫ p ≫ toInducedAlong (groupMap r) b.torsor ≫ m.torsor.hom =
        p' ≫ toInducedAlong (groupMap r) b'.torsor ≫
          (m ≫ (inducedFunctor X (groupMap r)).map g).torsor.hom := by
    refine ((reassoc_of% hp) _).trans (congrArg (p' ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.torsor.hom) e.symm).trans
      (Category.assoc _ _ _))
  refine ⟨congrArg (· ≫ g.map) h.base, ?_, ?_⟩
  · exact (congrArg (· ≫ A.map₀) (algHomEquivSpec_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg ((B.hom B' g).hom₀.specMap ≫ ·) h.comm₀).trans (key g₀)))
  · exact (congrArg (· ≫ A.map₁) (algHomEquivSpec_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg ((B.hom B' g).hom₁.specMap ≫ ·) h.comm₁).trans (key g₁)))

end IsRestrictionAlong

variable {i : H →ₐc[k] L}

/-- **The universal bundle with a given bundle for the quotient group**, from a universal twisted
point over the overlap of two charts. -/
theorem exists_isInitial_structuredArrow (hir : ∀ x, i (r x) = x) (A : Restriction C F)
    {U : ChartFamily L C.toTwoChartCurve} (u : (⟨F.algebra, A.family⟩ : ChartFamily L _) ⟶ U)
    (s : twistedPoints i r U.family.P)
    (hs : ∀ (D : ChartFamily L C.toTwoChartCurve)
      (φ : (⟨F.algebra, A.family⟩ : ChartFamily L _) ⟶ D) (g : twistedPoints i r D.family.P),
      ∃! p : (U ⟶ D) × twistedPoints i r D.family.P₀ × twistedPoints i r D.family.P₁,
        u ≫ p.1 = φ ∧ mapTwisted D.family.ι₀ p.2.1 * mapTwisted p.1.map.homOverlap s =
          g * mapTwisted D.family.ι₁ p.2.2)
    (hsec : ∀ {S : Type u} [CommRing S] [Algebra k S] {E : AffineTorsor k H S}
      {V : AffineTorsor k L S} (h : HomAlong r (AlgHom.id k S) V E),
      ∃ σ : HomAlong i (AlgHom.id k S) E V, σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A) :
    ∃ (T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ (algSpec _).obj (op U.base)))
      (m : F ⟶ (inducedFunctor X (groupMap r)).obj ⟨U.base, T⟩)
      (B : Restriction C (⟨U.base, T⟩ : BunPoint X _))
      (σ₀ : HomAlong i (AlgHom.id k _) B.family.P₀ U.family.P₀)
      (σ₁ : HomAlong i (AlgHom.id k _) B.family.P₁ U.family.P₁), m.map = u.base ∧
      (σ₀.map B.family.ι₀ U.family.ι₀).move s = σ₁.map B.family.ι₁ U.family.ι₁ ∧
      Nonempty (Limits.IsInitial (StructuredArrow.mk m)) := by
  obtain ⟨E, κ, σ₀, σ₁, hb, hσ, hu⟩ := ChartFamily.exists_universal hir u s hs hsec
  obtain ⟨E', q₀, q₁, h⟩ := exists_isRealisation_torsor E
  let b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨U.base, E'⟩
  let B : Restriction C b := ⟨E, q₀, q₁, h⟩
  obtain ⟨m, hm⟩ := exists_isRestrictionAlong_of_mapAlong A B κ
  refine ⟨E', m, B, σ₀, σ₁, hm.base.symm.trans hb, hσ, ?_⟩
  have key (D : StructuredArrow F (inducedFunctor X (groupMap r))) :
      ∃! g : b ⟶ D.right, m ≫ (inducedFunctor X (groupMap r)).map g = D.hom := by
    let B' := SatakeTheory.CoarseFunctor.Presentation.restriction C D.right
    obtain ⟨κ', hκ'⟩ := exists_isRestrictionAlong A B' D.hom
    obtain ⟨f, hf, hf'⟩ := hu _ κ'
    obtain ⟨t, ht⟩ := B.exists_hom_eq B' f.map
    refine ⟨⟨f.base, t⟩, ?_, fun g hg ↦ ?_⟩
    · have h' := hm.comp (B' := B') ⟨f.base, t⟩
      rw [ht] at h'
      exact (hf ▸ h').left_unique hκ'
    · have h' := hf' ⟨g.map, B.hom B' g⟩ ((hm.comp (B' := B') g).right_unique (hg ▸ hκ'))
      obtain ⟨g, t'⟩ := g
      obtain rfl := h'
      exact B.eq_of_hom_eq B' ht.symm
  exact ⟨Limits.IsInitial.ofUniqueHom
    (fun D ↦ StructuredArrow.homMk (key D).exists.choose (key D).exists.choose_spec)
    fun D g ↦ StructuredArrow.ext _ _ ((key D).unique (StructuredArrow.w g)
      (key D).exists.choose_spec)⟩

end MainEquivalence
