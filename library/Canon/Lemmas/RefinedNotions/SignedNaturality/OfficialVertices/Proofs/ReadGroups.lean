/-
The Floer groups over the integers of a based manifold, in the objects of pairs of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.ZeroGroups
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnHoms

/-!
# Floer groups in the objects of pairs

When the Floer groups of vertices are the objects of their paths over their own surfaces, they are
parts of the objects of their pairs of handlebodies.  Isomorphisms that are changes of the path and
of the circles are then read as identities.

## Main definitions

* `RefinedNotions.SignedNaturality.OwnGroups.hom`: the group of a vertex in the object of its pair.

## Main results

* `RefinedNotions.SignedNaturality.OwnGroups.hom_comp_signHom`: diffeomorphisms of the based surface.
* `RefinedNotions.SignedNaturality.OwnGroups.comp_hom_of_isCarried`: changes of the path and of the
  circles.
-/

open CategoryTheory Set FloerAnalysis FurtherTheory.FloerNaturality HeegaardFloer Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso pairMap
open BasedSurface FarFloer.ContactIndependence StatementNotions
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}

/-- The Floer group of a vertex without generators is zero. -/
theorem isZero_officialGroup (hn : ¬(n.diagram.spinGenerators s).Nonempty)
    (o : n.diagram.Orientations) : Limits.IsZero (officialGroup n o) := by
  have : IsEmpty (n.diagram.spinGenerators s) :=
    isEmpty_coe_sort.2 (not_nonempty_iff_eq_empty.1 hn)
  have h : Subsingleton (n.diagram.spinGenerators s × Flavour.hat.levels →₀ ℤ) := inferInstance
  have : Subsingleton (integralGroup n o) := ⟨fun x y => Quotient.inductionOn₂' x y fun a b =>
    congrArg Quotient.mk'' (Subtype.ext (h.elim _ _))⟩
  exact SignedGroup.isZero_iff_subsingleton.2 this

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {T : SurfaceTheory .hat SignedGroup.{0}} (G : OwnGroups T s)
  {F : BasedSurface} {E : PointedDiagram} {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  (hk : E.k = 1) (he : F.IsReadOn (E.w m) e) {o : n.diagram.Orientations}
  {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
  {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {P : SignedPair F} (h : IsUnsignedPair s n.diagram d P) (h' : IsUnsignedPair s n'.diagram d' P)
  {κ : H1 E.Surface} (hκ : P.IsSignClass e κ) (v : PairVertex e m .hat P.chern)

namespace OwnGroups

/-- There is one morphism that is given by the path of the vertex. -/
theorem exists_hom : ∃ g : officialGroup n o ⟶ (T.on E m κ).complex v, ∀ hd hne {χ}
    (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ),
      (G.iso ho hd).hom ≫ h.ownHom T hk he hd hne hχ hκ v = g := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · obtain ⟨w, hw⟩ := h.exists_isReadVertex hk he hne
    have hd := genus_pos_of_diffeomorph (e := e) hk d
    obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
    have ha := (h.isSystemMap (hg := hd) hne hχ hk he hκ).agreeOn
    exact ⟨(G.iso ho hd).hom ≫ h.ownHom T hk he hd hne hχ hκ v, fun hd hne χ hχ₁ =>
      congrArg ((G.iso ho hd).hom ≫ ·) ((h.ownHom_eq T hk he hd hne hχ₁ hκ hw v (h₀ := ha)).trans
        (h.ownHom_eq T hk he hd hne hχ hκ hw v (h₀ := ha)).symm)⟩
  · exact ⟨(isZero_officialGroup hne o).to_ _, fun _ h => (hne h).elim⟩

/-- **The Floer group of a vertex** in the object of its pair of handlebodies. -/
def hom : officialGroup n o ⟶ (T.on E m κ).complex v :=
  (G.exists_hom hk he ho h hκ v).choose

/-- It is given by the path of the vertex. -/
theorem hom_eq (hd : 0 < n.diagram.genus + 1 - 1) (hne : (n.diagram.spinGenerators s).Nonempty)
    {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ) :
    (G.iso ho hd).hom ≫ h.ownHom T hk he hd hne hχ hκ v = G.hom hk he ho h hκ v :=
  (G.exists_hom hk he ho h hκ v).choose_spec hd hne hχ

/-- **The Floer group is a part** of the object of its pair. -/
theorem mono_hom : Mono (G.hom hk he ho h hκ v) := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · have hd := genus_pos_of_diffeomorph (e := e) hk d
    have hχ := (exists_isChernFunction_inclusion n.diagram s).choose_spec
    have := h.mono_ownHom T hk he hd hne hχ hκ v
    exact G.hom_eq hk he ho h hκ v hd hne hχ ▸ mono_comp _ _
  · exact ⟨fun _ _ _ => (isZero_officialGroup hne o).eq_of_tgt _ _⟩

/-- **Diffeomorphisms of the based surface** change the reading. -/
theorem hom_comp_signHom {g : Diffeo F F} {P' : SignedPair F} (hP : P.move g = P')
    {d₁ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd₁ : ∀ p, d₁ p = g (d p))
    (h₁ : IsUnsignedPair s n.diagram d₁ P') {κ' : H1 E.Surface} (hκ' : P'.IsSignClass e κ')
    (v' : PairVertex e m .hat P'.chern) :
    G.hom hk he ho h hκ v ≫ T.signHom hk hk he he hκ hκ' hP v v' =
      G.hom hk he ho h₁ hκ' v' := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · have hd := genus_pos_of_diffeomorph (e := e) hk d
    have hχ := (exists_isChernFunction_inclusion n.diagram s).choose_spec
    rw [← G.hom_eq hk he ho h hκ v hd hne hχ, ← G.hom_eq hk he ho h₁ hκ' v' hd hne hχ,
      Category.assoc, h.ownHom_comp_signHom T hk he hd hne hχ hκ hk he hP hd₁ h₁ hκ' v v']
  · exact (isZero_officialGroup hne o).eq_of_src _ _

/-- Two groups are read in the same way when this is so for vertices with generators. -/
theorem comp_hom_of_nonempty {e₀ : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (H : (n.diagram.spinGenerators s).Nonempty → (n'.diagram.spinGenerators s).Nonempty →
      officialHom e₀ ≫ G.hom hk he ho' h' hκ v = G.hom hk he ho h hκ v) :
    officialHom e₀ ≫ G.hom hk he ho' h' hκ v = G.hom hk he ho h hκ v := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · by_cases hne' : (n'.diagram.spinGenerators s).Nonempty
    · exact H hne hne'
    · exact ((isZero_officialGroup hne' o').of_iso
        (SignedGroup.mapIso e₀.toAddEquiv)).eq_of_src _ _
  · exact (isZero_officialGroup hne o).eq_of_src _ _

/-- **Steps whose isomorphisms are changes of the path and of the circles** are read as
identities. -/
theorem comp_hom_of_isCarried {e₀ : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}
    {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ) {u : SpinVertex .hat s hd χ}
    (hu : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') (d.trans d'.symm) u.path (ownPath n' hd'))
    (H : ∀ h₀, officialHom e₀ ≫ (G.iso ho' hd').hom = (G.iso ho hd).hom ≫
      ((T.on (AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) 0).vertexIso
        (isSidedClass_spinTuples hd hχ) (hasReferences_spinTuples hd hχ) (ownSpinVertex hd hχ)
        u).hom ≫ T.carry (0 : Fin 1) (0 : Fin 1) (κ := 0) (κ' := 0) hu h₀) :
    officialHom e₀ ≫ G.hom hk he ho' h' hκ v = G.hom hk he ho h hκ v := by
  refine G.comp_hom_of_nonempty hk he ho ho' h h' hκ v fun hne hne' => ?_
  obtain ⟨χ', hχ'⟩ := exists_isChernFunction_inclusion n'.diagram s
  have h₀ : AgreeOn (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') (d.trans d'.symm)
      (circleSpan u.lower ⊓ circleSpan u.upper) 0 0 := fun l _ => by
    rw [map_zero, map_zero, map_zero]
  rw [← G.hom_eq hk he ho h hκ v hd hne hχ, ← G.hom_eq hk he ho' h' hκ v hd' hne' hχ',
    ← Category.assoc, H h₀, Category.assoc, Category.assoc,
    h.comp_ownHom T hk he hd hne hχ hκ h' hne' hχ' hu v]

end OwnGroups

end RefinedNotions.SignedNaturality

end
