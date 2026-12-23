/-
Twists about the circle of a cut act trivially on the objects of a pair with signs that has this
circle on both sides.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.PairRights
import Canon.Lemmas.RefinedNotions.SignedNaturality.Twists.Proofs.TorusTwists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.TwistedSums

/-!
# Twists and births in a theory of surfaces

A pair of handlebodies with signs gets one more handle on both sides, over which the circle of a cut
bounds. A twist about this circle acts on the objects of the new pair as the identifications, so
births do not see it.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceTheory.pairHom_of_isTwist`: twists act as the
  identifications.
* `RefinedNotions.SignedNaturality.SurfaceTheory.rightHom_comp_pairHom_of_isTwist`: births absorb
  twists.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FurtherProofs.FloerNaturality hiding vertexIso pairMap rightHom
open BasedSurface
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.SurfaceTheory

variable {C : Type u} [Category.{v} C] {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))] (T : SurfaceTheory f C)
  {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {M N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {β : Diffeo F K.base} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
  (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))
  (hN : IsShrunkCoordinate N.coord M.coord (1 / 2)) {t : Diffeo F' F'} (ht : K.IsTwist t)
  {P : SignedPair F} (h : SignedPair.move t (.sum K (.move β P)) = .sum K (.move β P))
include hd hK hβ hN ht

/-- **Twists about the circle of a cut act trivially** on the objects of a pair that has this circle
on both sides. -/
theorem pairHom_of_isTwist
    (v v' : PairVertex (E := N.model hc) d' m f (SignedPair.sum K (.move β P)).chern) :
    T.pairHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' h v v' =
      (T.pairIso (D := N.model hc) hk hd' (.sum K (.move β P)) v v').hom := by
  have hw : E.w m ∉ (c.coord 0).source := fun h =>
    disjoint_left.1 N.disjoint ((hc.mem_source _).1 h).1 (.inr ⟨m, rfl⟩)
  obtain ⟨φ, hφ, g, hflat, hg, hfg⟩ := ht.exists_torusTwist hc.target hw hd' hK
  obtain ⟨s, rfl⟩ : ∃ s : Diffeo F' F', t = s.trans g := ⟨t.trans g.symm, Diffeo.ext fun x =>
    (g.toDiffeomorph.apply_symm_apply (t x)).symm⟩
  have hs : ∀ x, s (d' x) = d' (extendTorusDiffeomorph hφ hc.target x) := fun x =>
    g.toDiffeomorph.injective (hfg x)
  have hgP : ∀ P : SignedPair F', P.move g = P := signedPairs.move_of_isTrivial g hg
  have hsP : SignedPair.move s (.sum K (.move β P)) = .sum K (.move β P) :=
    (hgP _).symm.trans ((signedPairs.move_trans s g _).symm.trans h)
  obtain ⟨a, H, Δ, S, B, ha, hΔ, hS, hB, hset, hl, hu, hmem⟩ :=
    exists_isPairSetting_thin (hc := hc) hk hd hd' hK hβ hN P.chern
  have key : T.pairHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' hsP v v =
      (T.pairIso (D := N.model hc) hk hd' (.sum K (.move β P)) v v).hom :=
    T.carryHom_torusTwist (isSidedClass_isPairSetting (E := N.model hc) hk hd')
      (hasReferences_isPairSetting (E := N.model hc) hk hd') hφ hflat hk _
      (Diffeomorph.ext fun x => d'.injective ((apply_pairMotion (E := N.model hc) (e := d') s
        x).trans (hs x))) H ha hΔ hS hB hset hl hu hmem v v
  rw [← T.pairHom_comp (D := N.model hc) (E := N.model hc) (G := N.model hc) hk hk hk hd' hd' hd'
    hsP (hgP _) h v v v', key, T.pairHom_of_isTrivial (D := N.model hc) hk hd' hg (hgP _)]
  exact (T.on (N.model hc) m _).vertexIso_comp _ _ v v v'

/-- **Births absorb twists** about the circle of the cut. -/
theorem rightHom_comp_pairHom_of_isTwist {Q : SignedPair F'}
    (hQ : signedPairs.Exchange Q (.sum K (.move β P)))
    (v : PairVertex (E := N.model hc) d' m f Q.chern)
    (w : PairVertex (E := N.model hc) d' m f (SignedPair.sum K (.move β P)).chern) :
    T.rightHom (E := N.model hc) hk hd' hQ v w ≫
        T.pairHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' h w w =
      T.rightHom (E := N.model hc) hk hd' hQ v w :=
  (congrArg (T.rightHom (E := N.model hc) hk hd' hQ v w ≫ ·)
    ((T.pairHom_of_isTwist hk hd hd' hK hβ hN ht h w w).trans
      (congrArg Iso.hom ((T.on (N.model hc) m _).vertexIso_self _ _ w)))).trans (Category.comp_id _)

end RefinedNotions.SignedNaturality.SurfaceTheory
