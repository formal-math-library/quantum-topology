import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.HorizontalMaps
import Canon.Lemmas.MainEquivalence.Isogeny.LiftedConnections

/-!
# Connections on torsors of étale groups

A torsor of an étale group is étale, so its fibres at infinitesimally close points are the same.
Thus it has a connection, which every map of torsors preserves.

## Main results

* `AlgebraicGeometry.SchemeTorsor.nonempty_connection_of_etale`: connections exist.
* `AlgebraicGeometry.SchemeTorsor.commutes_of_etale`: maps preserve them.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)

namespace AlgebraicGeometry.SchemeTorsor

open ConnectionAlongFst (onDiagonal)

variable {B : Scheme.{u}} {G Y : Over B} [GrpObj G]

set_option backward.isDefEq.respectTransparency.types false in
/-- Torsors of étale groups are étale. -/
theorem etale_proj [Etale G.hom] (P : SchemeTorsor G Y) : Etale P.proj.left := by
  refine MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (P.isPullback.map (Over.forget B)).flip
    ⟨⟨P.surjective, P.flat⟩, P.locallyOfFinitePresentation⟩ ?_
  change Etale (fst P.tot G).left
  rw [Over.fst_left]
  exact MorphismProperty.pullback_fst _ _ inferInstance

/-- Maps to a torsor of an étale group that agree on a closed subscheme with nilpotent ideal. -/
theorem hom_ext_of_etale [Etale G.hom] {P : SchemeTorsor G Y} {Z₀ Z : Over B} {j : Z₀ ⟶ Z}
    [IsClosedImmersion j.left] (hj : IsNilpotent j.left.ker) {a b : Z ⟶ P.tot} (h : j ≫ a = j ≫ b)
    (h' : a ≫ P.proj = b ≫ P.proj) : a = b :=
  have := P.etale_proj
  Over.OverMorphism.ext
    (FormallyUnramified.hom_ext j.left hj P.proj.left congr(($h).left) congr(($h').left))

variable {X S T : Over B} [IsSeparated X.hom]

theorem isNilpotent_ker_onDiagonal (P : SchemeTorsor G (X ⊗ S)) :
    IsClosedImmersion (onDiagonal P).hom.left ∧ IsNilpotent (onDiagonal P).hom.left.ker := by
  obtain ⟨h, hi⟩ := isNilpotent_ker_firstDiag X S
  have hp : IsPullback (onDiagonal P).hom.left P.proj.left (P.pullback (firstFst X ▷ S)).proj.left
    (firstDiag X ▷ S).left := (onDiagonal P).isPullback.map (Over.forget B)
  exact ⟨MorphismProperty.of_isPullback hp.flip h, isNilpotent_ker_of_isPullback hp hi⟩

/-- **Torsors of étale groups have connections.** -/
theorem nonempty_connection_of_etale [Etale G.hom] [IsAffineHom G.hom]
    (P : SchemeTorsor G (X ⊗ S)) : Nonempty P.ConnectionAlongFst := by
  let Q := P.pullback (firstFst X ▷ S)
  let i := onDiagonal P
  obtain ⟨_, hi⟩ := isNilpotent_ker_onDiagonal P
  have := P.etale_proj
  have : IsAffineHom P.proj.left := P.isAffineHom_proj
  have h₀ : i.hom ≫ Q.proj ≫ firstSnd X ▷ S = P.proj := by
    have h := i.isPullback.w
    rw [reassoc_of% h, firstDiag_whisker_snd, Category.comp_id]
  obtain ⟨h, h₁, h₂⟩ := exists_lift_of_etale P.proj.left i.hom.left hi (g' := 𝟙 _)
    (g := (Q.proj ≫ firstSnd X ▷ S).left) (congr(($h₀).left).trans (Category.id_comp _).symm)
  let m : Q.tot ⟶ P.tot := Over.homMk h (by
    rw [← Over.w P.proj, reassoc_of% h₂]
    exact Over.w _)
  have hq : m ≫ P.proj = Q.proj ≫ firstSnd X ▷ S := Over.OverMorphism.ext h₂
  have hm : i.hom ≫ m = 𝟙 _ := Over.OverMorphism.ext h₁
  have ha : Q.act ≫ m = lift (fst _ _ ≫ m) (snd _ _) ≫ P.act := by
    let j := lift (fst P.tot G ≫ i.hom) (snd _ _)
    have hj : IsPullback j.left (fst P.tot G).left (fst Q.tot G).left i.hom.left :=
      (isPullback_map_fst i.hom G).map (Over.forget B)
    have : IsClosedImmersion j.left := MorphismProperty.of_isPullback hj.flip ‹_›
    refine hom_ext_of_etale (j := j) (isNilpotent_ker_of_isPullback hj hi) ?_ ?_
    · rw [← reassoc_of% i.act_hom, hm, Category.comp_id, comp_lift_assoc, lift_fst_assoc, lift_snd,
        Category.assoc, hm, Category.comp_id]
      simp
    · have hP := P.isPullback.w
      have hQ := Q.isPullback.w
      rw [Category.assoc, Category.assoc, hP, hq, reassoc_of% hQ, lift_fst_assoc, Category.assoc,
        hq]
  obtain ⟨c, -⟩ := SatakeTheory.MainEquivalence.exists_transport_hom_eq
    ⟨m, isPullback_of_equivariant m hq ha, ha⟩ hm
  exact ⟨c⟩

/-- **Maps of torsors of étale groups preserve connections.** -/
theorem commutes_of_etale [Etale G.hom] {P : SchemeTorsor G (X ⊗ S)} {Q : SchemeTorsor G (X ⊗ T)}
    {h : T ⟶ S} (m : MapOver (X ◁ h) Q P) (c : P.ConnectionAlongFst) (c' : Q.ConnectionAlongFst) :
    m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h) (whisker_exchange (firstFst X) h)
      c'.iso c.iso := by
  rw [commutes_iff_transport]
  obtain ⟨_, hi⟩ := isNilpotent_ker_onDiagonal Q
  have h₀ := m.isPullback.w
  refine hom_ext_of_etale hi ?_ ?_
  · have h₁ : (onDiagonal Q).hom ≫ (m.pulledBack (firstFst X ▷ T) (firstFst X ▷ S)
        (firstOver X ◁ h) (whisker_exchange (firstFst X) h)).hom = m.hom ≫ (onDiagonal P).hom := by
      refine (P.isPullback_pullbackFst (firstFst X ▷ S)).hom_ext ?_ ?_
      · have e : (onDiagonal P).hom ≫ P.pullbackFst _ = 𝟙 _ :=
          ConnectionAlongFst.onDiagonal_ofPullback P
        have e' : (onDiagonal Q).hom ≫ Q.pullbackFst _ = 𝟙 _ :=
          ConnectionAlongFst.onDiagonal_ofPullback Q
        rw [Category.assoc, Category.assoc, MapOver.pulledBack_fst, reassoc_of% e', e,
          Category.comp_id]
      · have e := (onDiagonal P).isPullback.w
        have e' := (onDiagonal Q).isPullback.w
        rw [Category.assoc, Category.assoc, MapOver.pulledBack_proj, reassoc_of% e', e,
          reassoc_of% h₀, whisker_exchange]
    rw [reassoc_of% h₁, c.onDiagonal_transport, Category.comp_id,
      reassoc_of% c'.onDiagonal_transport]
  · have h₁ := c.transport.isPullback.w
    have h₂ := c'.transport.isPullback.w
    rw [Category.assoc, Category.assoc, h₁, h₀, reassoc_of% h₂, MapOver.pulledBack_proj_assoc,
      whisker_exchange]

end AlgebraicGeometry.SchemeTorsor
