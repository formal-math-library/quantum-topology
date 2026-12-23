import Canon.ClassicalLanglands.Picard.Rigidified
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.ConnectionIso
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.Translation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.HorizontalMaps
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.RigidifiedSections

/-!
# Rigidified local systems of rank one are points of the moduli of lines with connection

A rigidification of a torsor on `X × T` along a point `x` of `X` is a point over the section
`T ⟶ X × T`.  If `(S, L, C)` classifies the line bundles with connection along `X`, trivial along
`x`, then the rigidified torsor with connection of `L` is terminal: to each rigidified torsor with
connection on `X × T` there is exactly one map `T ⟶ S` under which it has a map to it, and then
exactly one.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_rigidified_of_connection`: the torsor of a line.
* `AlgebraicGeometry.SchemeTorsor.exists_rigidifiedMap_of_horizontal`: maps of rigidified torsors.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_classifyingMap`: terminality.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  DerivedGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open _root_.AlgebraicGeometry.Scheme.Modules (pullbackPushforwardAdjunction)

variable {k : Type u} [Field k] {X S T : Over (Spec (CommRingCat.of k))}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
/-- Horizontality is unchanged by an isomorphism of the source carrying one connection to the
other. -/
theorem isHorizontal_iso_comp_iff {T' : Over (Spec (CommRingCat.of k))} {g : X ⊗ T' ⟶ X ⊗ T}
    {hg : g ≫ fst X T = fst X T'} {L N : (X ⊗ T).left.Modules} {N' : (X ⊗ T').left.Modules}
    {φ : N ⟶ (Scheme.Modules.pushforward g.left).obj N'} (ψ : L ≅ N)
    {C : ConnectionAlong (fst X T) (snd X T) L} {C₀ : ConnectionAlong (fst X T) (snd X T) N}
    {C' : ConnectionAlong (fst X T') (snd X T') N'}
    (h : ∀ (U : X.left.Opens) (V : (X ⊗ T).left.Opens)
      (h : V ≤ (fst X T).left ⁻¹ᵁ U) (θ : vectorFields X U) (s : Γ(L, V)),
      (ψ.hom.app V).hom (C.act h θ s) = C₀.act h θ ((ψ.hom.app V).hom s)) :
    IsHorizontal C C' g hg (ψ.hom ≫ φ) ↔ IsHorizontal C₀ C' g hg φ := by
  refine and_congr_right fun _ => ⟨fun hh U V hV θ s => ?_, fun hh U V hV θ s => ?_⟩
  · have hinv : (ψ.hom.app V).hom ((ψ.inv.app V).hom s) = s :=
      congrArg (fun q => (Scheme.Modules.Hom.app q V).hom s) ψ.inv_hom_id
    have e := hh U V hV θ ((ψ.inv.app V).hom s)
    change (φ.app V).hom ((ψ.hom.app V).hom _) =
      C'.act _ θ ((φ.app V).hom ((ψ.hom.app V).hom _)) at e
    rwa [h, hinv] at e
  · change (φ.app V).hom ((ψ.hom.app V).hom _) =
      C'.act _ θ ((φ.app V).hom ((ψ.hom.app V).hom _))
    rw [h]
    exact hh U V hV θ _

variable (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

/-- The section along a point is natural. -/
theorem sectionAlong_whiskerLeft (h : T ⟶ S) :
    sectionAlong x T ≫ X ◁ h = h ≫ sectionAlong x S := by
  ext1 <;> simp [sectionAlong]

variable [CharZero k] [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] [IsSeparated X.hom]

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
/-- **A line with connection trivial along the point gives a rigidified torsor with connection.** -/
theorem exists_rigidified_of_connection {N : (X ⊗ T).left.Modules} (hN : N.IsInvertible)
    (hx : Nonempty ((Scheme.Modules.pullback (sectionAlong x T).left).obj N ≅
      SheafOfModules.unit T.left.ringCatSheaf))
    (C : ConnectionAlong (fst X T) (snd X T) N) :
    ∃ (P : SchemeTorsor (multiplicativeGroup k) (X ⊗ T)) (c : P.ConnectionAlongFst)
      (C₀ : ConnectionAlong (fst X T) (snd X T) P.characterLine) (σ : T ⟶ P.tot)
      (ψ : N ≅ P.characterLine),
      σ ≫ P.proj = sectionAlong x T ∧ IsTransportConnection C₀ c.transport ∧
      ∀ (U : X.left.Opens) (V : (X ⊗ T).left.Opens) (h : V ≤ (fst X T).left ⁻¹ᵁ U)
        (θ : vectorFields X U) (s : Γ(N, V)),
        (ψ.hom.app V).hom (C.act h θ s) = C₀.act h θ ((ψ.hom.app V).hom s) := by
  obtain ⟨P, ⟨ψ⟩⟩ := exists_characterLine_iso hN
  obtain ⟨C₀, hC₀⟩ := exists_connectionAlong_of_iso ψ C
  obtain ⟨c, hc, -⟩ := existsUnique_connectionAlongFst C₀
  obtain ⟨e⟩ := hx
  obtain ⟨σ, hσ⟩ := (exists_point_iff_nonempty_iso_unit P (sectionAlong x T)).2
    ⟨(Scheme.Modules.pullback (sectionAlong x T).left).mapIso ψ ≪≫ e⟩
  refine ⟨P, c, C₀, σ, ψ.symm, hσ, hc, fun U V h θ s => ?_⟩
  have hinv : ∀ t : Γ(P.characterLine, V), (ψ.inv.app V).hom ((ψ.hom.app V).hom t) = t := fun t =>
    congrArg (fun q => (Scheme.Modules.Hom.app q V).hom t) ψ.hom_inv_id
  have hinv' : (ψ.hom.app V).hom ((ψ.inv.app V).hom s) = s :=
    congrArg (fun q => (Scheme.Modules.Hom.app q V).hom s) ψ.inv_hom_id
  have e := congrArg (ψ.inv.app V).hom (hC₀ U V h θ ((ψ.inv.app V).hom s))
  rw [hinv, hinv'] at e
  exact e.symm

variable {x} {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)}
  {Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ T)} {c : P.ConnectionAlongFst}
  {c' : Q.ConnectionAlongFst} {C₀ : ConnectionAlong (fst X S) (snd X S) P.characterLine}
  {C' : ConnectionAlong (fst X T) (snd X T) Q.characterLine} {σ : S ⟶ P.tot} {σ' : T ⟶ Q.tot}
  (hC₀ : IsTransportConnection C₀ c.transport) (hC' : IsTransportConnection C' c'.transport)
  (hσ : σ ≫ P.proj = sectionAlong x S) (hσ' : σ' ≫ Q.proj = sectionAlong x T) {h : T ⟶ S}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
include hC₀ hC' hσ hσ' in
/-- **A horizontal map of lines gives a map of rigidified torsors with connection**, after a
translation by a point of the base. -/
theorem exists_rigidifiedMap_of_horizontal
    (φ : P.characterLine ⟶ (Scheme.Modules.pushforward (X ◁ h).left).obj Q.characterLine)
    [IsIso (((pullbackPushforwardAdjunction (X ◁ h).left).homEquiv P.characterLine
      Q.characterLine).symm φ)]
    (hφ : IsHorizontal C₀ C' (X ◁ h) (whiskerLeft_fst X h) φ) :
    ∃ m : MapOver (X ◁ h) Q P,
      m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
        (whisker_exchange (firstFst X) h) c'.iso c.iso ∧ σ' ≫ m.hom = h ≫ σ := by
  obtain ⟨m₀, hm₀, -⟩ := existsUnique_mapOver_of_lineHom φ
  have hcomm := (commutes_iff_isHorizontal m₀ hC₀ hC').2 (hm₀.symm ▸ hφ)
  have hp : (σ' ≫ m₀.hom) ≫ P.proj = (h ≫ σ) ≫ P.proj := by
    rw [Category.assoc, m₀.isPullback.w, reassoc_of% hσ', Category.assoc, hσ,
      sectionAlong_whiskerLeft]
  obtain ⟨g, hg⟩ := exists_act_eq P hp
  obtain ⟨a, ha⟩ := exists_translation Q (snd X T ≫ g) (whiskerLeft_id X T)
  have w : X ◁ 𝟙 T ≫ X ◁ h = X ◁ h := by rw [← whiskerLeft_comp, Category.id_comp]
  refine ⟨a.compOver m₀ w, (commutes_translation g ha c').compOver hcomm w
    (by rw [← whiskerLeft_comp, Category.id_comp]) _ _, ?_⟩
  change σ' ≫ a.hom ≫ m₀.hom = _
  rw [ha, Category.assoc, m₀.act_hom, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc,
    lift_snd, Category.comp_id, reassoc_of% hσ']
  simpa [sectionAlong] using hg

variable {L : (X ⊗ S).left.Modules} {C : ConnectionAlong (fst X S) (snd X S) L}
  (ψ : L ≅ P.characterLine)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
include hC₀ hσ hσ' in
/-- **Terminality.** If every line with connection on `X × T` trivial along the point is the
pullback of `(L, C)` along exactly one map `T ⟶ S`, then a rigidified torsor with connection on
`X × T` has a map to that of `L` over exactly one map `T ⟶ S`. -/
theorem existsUnique_classifyingMap
    (hψ : ∀ (U : X.left.Opens) (V : (X ⊗ S).left.Opens) (h : V ≤ (fst X S).left ⁻¹ᵁ U)
      (θ : vectorFields X U) (s : Γ(L, V)),
      (ψ.hom.app V).hom (C.act h θ s) = C₀.act h θ ((ψ.hom.app V).hom s))
    (huniv : ∀ N : (X ⊗ T).left.Modules, N.IsInvertible →
      Nonempty ((Scheme.Modules.pullback (sectionAlong x T).left).obj N ≅
        SheafOfModules.unit T.left.ringCatSheaf) →
      ∀ C'' : ConnectionAlong (fst X T) (snd X T) N,
        ∃! h : T ⟶ S, ∃ χ : L ⟶ (Scheme.Modules.pushforward (X ◁ h).left).obj N,
          IsIso (((pullbackPushforwardAdjunction (X ◁ h).left).homEquiv _ _).symm χ) ∧
            IsHorizontal C C'' (X ◁ h) (whiskerLeft_fst X h) χ)
    (c' : Q.ConnectionAlongFst) :
    ∃! h : T ⟶ S, ∃ m : MapOver (X ◁ h) Q P,
      m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
        (whisker_exchange (firstFst X) h) c'.iso c.iso ∧ σ' ≫ m.hom = h ≫ σ := by
  obtain ⟨C', hC', -⟩ := existsUnique_connectionAlong c'
  obtain ⟨h₀, ⟨χ, hχ, hhor⟩, huniq⟩ := huniv _ (isInvertible_characterLine Q)
    ((exists_point_iff_nonempty_iso_unit Q (sectionAlong x T)).1 ⟨σ', hσ'⟩) C'
  refine ⟨h₀, ?_, fun h ⟨m, hm, _⟩ => huniq h
    ⟨ψ.hom ≫ bundleComparison m (FDComod.character k (1 : ℤ)), ?_,
      (isHorizontal_iso_comp_iff ψ hψ).2 ((commutes_iff_isHorizontal m hC₀ hC').1 hm)⟩⟩
  · have : IsIso (((pullbackPushforwardAdjunction (X ◁ h₀).left).homEquiv P.characterLine
        Q.characterLine).symm (ψ.inv ≫ χ)) := by
      rw [Adjunction.homEquiv_naturality_left_symm]
      infer_instance
    exact exists_rigidifiedMap_of_horizontal hC₀ hC' hσ hσ' (ψ.inv ≫ χ)
      ((isHorizontal_iso_comp_iff ψ hψ).1 (by rwa [ψ.hom_inv_id_assoc]))
  · have := isIso_adjoint_bundleComparison m
    rw [Adjunction.homEquiv_naturality_left_symm]
    infer_instance

omit [CharZero k] [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] [IsSeparated X.hom] in
include hσ' in
/-- **Maps of rigidified torsors are unique**, if the functions on `X × T` come from `T`. -/
theorem rigidifiedMap_eq (hfun : Function.Surjective ((snd X T).left.app ⊤))
    {f : X ⊗ T ⟶ X ⊗ S} {m m' : MapOver f Q P} (hm : σ' ≫ m.hom = σ' ≫ m'.hom) : m = m' :=
  mapOver_eq_of_section (q := snd X T) (by simp [sectionAlong]) hfun hσ' hm

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

end
