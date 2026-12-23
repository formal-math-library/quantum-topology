import Canon.Lemmas.LanglandsSpectral.LS.ConnectionTransport
import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.Lemmas.MainEquivalence.Isogeny.DiagonalThickening
import Canon.Lemmas.MainEquivalence.Isogeny.EtaleMaps
import Canon.Lemmas.MainEquivalence.Isogeny.TorsorMaps

/-!
# Connections lift along an isogeny

A torsor is étale over the one induced along an isogeny. A connection on the induced torsor
identifies its fibres at infinitesimally close points, so it identifies those of the torsor.

## Main results

* `SatakeTheory.MainEquivalence.exists_lift_torsorMapAlong`: maps of torsors lift along thickenings.
* `SatakeTheory.MainEquivalence.exists_isCompatible`: **connections lift.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
  LanglandsSpectral
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstFst firstSnd firstDiag)
open AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst (onDiagonal)
open _root_.MainEquivalence (mapAlong hom_mapAlong hom_mapAlong_assoc hom_ext_along)

namespace SatakeTheory.MainEquivalence

/-- A connection from the identification of the fibres at infinitesimally close points. -/
theorem exists_transport_hom_eq {B : Scheme.{u}} {G X S : Over B} [GrpObj G] [IsSeparated X.hom]
    {P : SchemeTorsor G (X ⊗ S)}
    (m : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P)
    (hm : (onDiagonal P).hom ≫ m.hom = 𝟙 _) :
    ∃ c : P.ConnectionAlongFst, c.transport.hom = m.hom := by
  obtain ⟨l, hl⟩ : ∃ l : MapOver (𝟙 _) (P.pullback (firstFst X ▷ S)) (P.pullback (firstSnd X ▷ S)),
      l.hom ≫ P.pullbackFst (firstSnd X ▷ S) = m.hom :=
    ⟨(MapOver.ofPullback P (firstSnd X ▷ S)).lift m (𝟙 _) (Category.id_comp _),
      MapOver.lift_hom_fst _ _ _ _⟩
  obtain ⟨e, he⟩ : ∃ e : P.pullback (firstFst X ▷ S) ⟶ P.pullback (firstSnd X ▷ S),
      e.hom = l.hom := ⟨⟨l.hom, l.isPullback.w.trans (Category.comp_id _), l.act_hom⟩, rfl⟩
  have h₁ : (onDiagonal P).hom =
      P.sectionLift (firstDiag X ▷ S) (firstFst X ▷ S) firstDiag_whisker_fst := by
    refine (P.isPullback_pullbackFst _).hom_ext ?_ ?_
    · exact (ConnectionAlongFst.onDiagonal_ofPullback P).trans (sectionLift_fst _ _ _ _).symm
    · exact (onDiagonal P).isPullback.w.trans (sectionLift_proj _ _ _ _).symm
  have h₂ : P.sectionLift (firstDiag X ▷ S) (firstFst X ▷ S) firstDiag_whisker_fst ≫ e.hom =
      P.sectionLift (firstDiag X ▷ S) (firstSnd X ▷ S) firstDiag_whisker_snd := by
    refine (P.isPullback_pullbackFst _).hom_ext ?_ ?_
    · rw [Category.assoc, he, hl, ← h₁, hm, sectionLift_fst]
    · rw [Category.assoc, e.hom_proj, sectionLift_proj, sectionLift_proj]
  have h₃ : P.IsIdOnSection (firstDiag X ▷ S) (firstSnd X ▷ S) (firstFst X ▷ S)
      firstDiag_whisker_snd firstDiag_whisker_fst (asIso e).symm := by
    rw [IsIdOnSection, ← h₂, Category.assoc, ← comp_hom, Iso.symm_hom, asIso_inv,
      IsIso.hom_inv_id, id_hom, Category.comp_id]
  refine ⟨⟨(asIso e).symm, h₃⟩, (connectionTransport_hom _).trans ?_⟩
  rw [← hl, ← he, Iso.symm_inv, asIso_hom]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H] {φ : H →ₐc[k] H'}

/-- **Maps of torsors lift along thickenings** like the maps of the torsors to which they map along
an étale homomorphism. -/
theorem exists_lift_torsorMapAlong [Etale (algHomEquivSpec (φ : H →ₐ[k] H')).left]
    {Y₀ Y Y' : Over (Spec (CommRingCat.of k))}
    {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    {Q' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y'}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
    {Q₀ : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y₀}
    (w : TorsorMapAlong φ P' P) (v : TorsorMapAlong φ Q' Q) {i : Y₀ ⟶ Y'}
    [IsClosedImmersion i.left] (hi : IsNilpotent i.left.ker) {f : Y' ⟶ Y} {f₀ : Y₀ ⟶ Y}
    (p : MapOver i Q₀ Q') (m₀ : MapOver f₀ Q₀ P') (n : MapOver f Q P)
    (hn : p.hom ≫ v.hom ≫ n.hom = m₀.hom ≫ w.hom) :
    ∃ m : MapOver f Q' P', p.hom ≫ m.hom = m₀.hom ∧ m.hom ≫ w.hom = v.hom ≫ n.hom := by
  let π := algHomEquivSpec (φ : H →ₐ[k] H')
  let t {Z : Over (Spec (CommRingCat.of k))}
      (E : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Z) :
      TorsorMapAlong φ E (inducedAlong π E) :=
    ⟨toInducedAlong π E, toInducedAlong_proj π E, act_toInducedAlong π E⟩
  let a := mapAlong w (t P') (MapOver.idMap P' rfl)
  let a' := mapAlong (t P') w (MapOver.idMap P' rfl)
  let b := mapAlong (t Q') v (MapOver.idMap Q' rfl)
  have ha : w.hom ≫ a.hom = toInducedAlong π P' := (hom_mapAlong _ _ _).trans (Category.id_comp _)
  have ha' : toInducedAlong π P' ≫ a'.hom = w.hom :=
    (hom_mapAlong (t P') w _).trans (Category.id_comp _)
  have hb : toInducedAlong π Q' ≫ b.hom = v.hom :=
    (hom_mapAlong (t Q') v _).trans (Category.id_comp _)
  have haa' : a.hom ≫ a'.hom = 𝟙 _ := hom_ext_along w (m := a.comp a') (n := MapOver.idMap P rfl)
    (((reassoc_of% ha) a'.hom).trans (ha'.trans (Category.comp_id _).symm))
  let n' := (b.compOver n (Category.id_comp f)).compOver a (Category.comp_id f)
  have hn' : n'.hom = b.hom ≫ n.hom ≫ a.hom := Category.assoc _ _ _
  obtain ⟨m, hm, hm'⟩ := exists_lift_inducedMapOver π hi p m₀ n'
    (hom_ext_along (t Q₀) (m := (inducedMapOver π p).comp n') (n := inducedMapOver π m₀) (by
      change toInducedAlong π Q₀ ≫ (inducedMapOver π p).hom ≫ n'.hom = toInducedAlong π Q₀ ≫ _
      rw [toInducedAlong_inducedMapOver_assoc, toInducedAlong_inducedMapOver, hn', reassoc_of% hb,
        reassoc_of% hn, ha]))
  refine ⟨m, hm, ?_⟩
  rw [← ha', ← toInducedAlong_inducedMapOver_assoc, hm', hn', Category.assoc, Category.assoc, haa',
    Category.comp_id, reassoc_of% hb]

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {T' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {T : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}

/-- **Connections lift** along étale homomorphisms. -/
theorem exists_isCompatible_of_etale [Etale (algHomEquivSpec (φ : H →ₐ[k] H')).left]
    (w : TorsorMapAlong φ T' T) (c : T.ConnectionAlongFst) :
    ∃ c' : T'.ConnectionAlongFst, w.IsCompatible c' c := by
  obtain ⟨_, hi⟩ := isNilpotent_ker_firstDiag X S
  have h : (onDiagonal T').hom ≫ (w.pullback (firstFst X ▷ S)).hom ≫ c.transport.hom = w.hom := by
    rw [reassoc_of% w.onDiagonal_comp, c.onDiagonal_transport, Category.comp_id]
  obtain ⟨m, hm, hm'⟩ := exists_lift_torsorMapAlong w (w.pullback (firstFst X ▷ S)) hi
    (onDiagonal T') (MapOver.idMap T' rfl) c.transport (h.trans (Category.id_comp _).symm)
  obtain ⟨c', hc'⟩ := exists_transport_hom_eq m hm
  exact ⟨c', (congrArg (· ≫ w.hom) hc').trans hm'⟩

/-- **Connections lift** along isogenies. -/
theorem exists_isCompatible [IsAlgClosed k] [CharZero k] {Λ Λ' : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
    {P' : Pinning k H' Λ'} {P : Pinning k H Λ} {f : Λ →+ Λ'} [ConnectedSpace (PrimeSpectrum H')]
    [ConnectedSpace (PrimeSpectrum H)] (hH' : IsReductive k H') (hH : IsReductive k H)
    (h : _root_.MainEquivalence.IsIsogeny P' P φ f) (w : TorsorMapAlong φ T' T)
    (c : T.ConnectionAlongFst) : ∃ c' : T'.ConnectionAlongFst, w.IsCompatible c' c :=
  have := (etale_isogenyHom hH' hH h).1
  exists_isCompatible_of_etale w c

end SatakeTheory.MainEquivalence

end
