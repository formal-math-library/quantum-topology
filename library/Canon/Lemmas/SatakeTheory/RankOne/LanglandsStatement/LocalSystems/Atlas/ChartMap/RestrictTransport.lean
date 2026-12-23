import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.TransportedRestrictions

/-!
# Transports and affine restrictions under maps of the curve

A map of torsors over `j × Spec R`, for `j : U ⟶ X`, that commutes with connections commutes with
the transports that extend them, and carries affine restrictions and their transported maps to
those of the torsor on `X`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.AffineRestriction.alongMap`: the restriction along a composite.

## Main results

* `DeRhamCrystal.Transport.map_baseMap`: the transports commute.
* `DeRhamCrystal.IsTransported.alongMap`: transported maps go to transported maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.AffineRestriction

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S : Type u} [CommRing S]
  [Algebra k S] {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'} {f : Y' ⟶ Y}
  {a : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y'}

/-- The comparison of the inverse images along a composite. -/
abbrev alongMapCompare (m : MapOver f Q P) (a : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y') :
    MapOver (𝟙 ((Spec (.of S)).asOver (Spec (.of k)))) (Q.pullback a) (P.pullback (a ≫ f)) :=
  (MapOver.ofPullback P (a ≫ f)).lift ((MapOver.ofPullback Q a).compOver m rfl) (𝟙 _)
    (Category.id_comp _)

/-- A restriction of a torsor is one of a torsor that receives it, along the composite. -/
def alongMap (m : MapOver f Q P) (r : AffineRestriction Q a) : AffineRestriction P (a ≫ f) :=
  have : IsIso (alongMapCompare m a).hom :=
    IsPullback.isIso_fst_of_isIso (alongMapCompare m a).isPullback inferInstance
  { torsor := r.torsor
    iso := (asIso (alongMapCompare m a).hom).symm ≪≫ r.iso
    isModel :=
      { isTorsor := r.isModel.isTorsor
        inv_proj := by
          refine Eq.trans ?_ r.isModel.inv_proj
          simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc]
          exact congrArg (r.iso.inv ≫ ·)
            ((alongMapCompare m a).isPullback.w.trans (Category.comp_id _))
        act_eq := by
          simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom]
          refine Eq.trans ?_ ((congrArg (· ≫ (alongMapCompare m a).hom) r.isModel.act_eq).trans
            (Category.assoc _ _ _))
          simp only [Category.assoc]
          refine congrArg (_ ≫ ·) ?_
          rw [(alongMapCompare m a).act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
            Category.assoc] } }

/-- Its point is the image of the point. -/
theorem alongMap_point (m : MapOver f Q P) (r : AffineRestriction Q a) :
    (r.alongMap m).point = r.point ≫ m.hom := by
  simp only [point, alongMap, Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc]
  exact congrArg (r.iso.inv ≫ ·)
    (MapOver.lift_hom_fst (MapOver.ofPullback P (a ≫ f)) _ (𝟙 _) (Category.id_comp _))

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.AffineRestriction

open AlgebraicGeometry
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open AlgebraicGeometry.SchemeTorsor (pointAlong pointAlong_proj pointAlong_mapOver)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)

namespace SatakeTheory.RankOne.DeRhamCrystal

open SatakeTheory.RankOne _root_.DeRhamCrystal

section BaseMap

variable {k : Type u} [CommRing k] {R : CommAlgCat.{u} k}
  {U X : Over (Spec (CommRingCat.of k))} {j : U ⟶ X}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {P : SchemeTorsor G (X ⊗ parameters R)} {Q : SchemeTorsor G (U ⊗ parameters R)}
  (m : SchemeTorsor.MapOver (j ▷ parameters R) Q P)

/-- Maps of the curve keep pairs close with constant parameter. -/
theorem IsParameterClose.comp_whiskerRight {T : Type u} [CommRing T] [Algebra k T]
    {a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ U ⊗ parameters R}
    (h : IsParameterClose T a b) (j : U ⟶ X) :
    IsParameterClose T (a ≫ j ▷ parameters R) (b ≫ j ▷ parameters R) := by
  refine ⟨?_, ?_⟩
  · simp only [Category.assoc, whiskerRight_fst]
    simpa only [Category.assoc] using h.1.comp_right j
  · simp only [Category.assoc, whiskerRight_snd]
    exact h.2

/-- Pairs over a map of torsors. -/
theorem IsParameterClose.map_baseMap {T : Type u} [CommRing T] [Algebra k T]
    {p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot} {b} (h : IsParameterClose T (p ≫ Q.proj) b) :
    IsParameterClose T ((p ≫ m.hom) ≫ P.proj) (b ≫ j ▷ parameters R) := by
  rw [Category.assoc, m.isPullback.w, ← Category.assoc]
  exact h.comp_whiskerRight j

/-- The transport pulled back along a map of torsors over a map of the curve. -/
def Transport.pullBaseMap (τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b) :
    Transport Q.proj (fun T _ _ a b => IsParameterClose T a b) where
  map p b h := m.isPullback.lift (τ.map (p ≫ m.hom) (b ≫ j ▷ parameters R) (h.map_baseMap m)) b
    (τ.map_proj _ _ _)
  map_proj p b h := IsPullback.lift_snd _ _ _ _
  comp_map φ p b h h' := by
    apply m.isPullback.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst,
        τ.comp_map φ _ _ _ (by
          have := h'.map_baseMap m
          simpa only [Category.assoc] using this)]
      exact τ.map_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
    · simp
  map_self p h := by
    apply m.isPullback.hom_ext
    · rw [IsPullback.lift_fst]
      refine (τ.map_congr rfl ?_ (h' := .refl _)).trans (τ.map_self _ _)
      rw [Category.assoc, Category.assoc, m.isPullback.w]
    · simp
  map_map p b b' h h' h'' := by
    apply m.isPullback.hom_ext
    · refine (IsPullback.lift_fst _ _ _ _).trans (Eq.trans ?_ (IsPullback.lift_fst _ _ _ _).symm)
      refine (τ.map_congr (IsPullback.lift_fst _ _ _ _) rfl (h' := ?_)).trans
        (τ.map_map _ _ _ _ _ _)
      rw [τ.map_proj]
      exact (h.map_baseMap m).symm.trans (h''.map_baseMap m)
    · simp

variable [IsSeparated U.hom] [IsSeparated X.hom] [Algebra ℚ k]
  [SmoothOfRelativeDimension 1 U.hom] [IsAffineHom G.hom]
  {C : P.ConnectionAlongFst} {D : Q.ConnectionAlongFst}
  {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
  {σ : Transport Q.proj fun T _ _ a b => IsParameterClose T a b}

/-- **A map over a map of the curve commuting with connections commutes with the transports.** -/
theorem Transport.map_baseMap (hτ : τ.ExtendsConnection C) (hσ : σ.ExtendsConnection D)
    {g : firstOver U ⊗ parameters R ⟶ firstOver X ⊗ parameters R}
    {w₂ : g ≫ firstSnd X ▷ parameters R = firstSnd U ▷ parameters R ≫ j ▷ parameters R}
    {w₁ : g ≫ firstFst X ▷ parameters R = firstFst U ▷ parameters R ≫ j ▷ parameters R}
    (hm : m.Commutes g w₂ w₁ D.iso C.iso)
    {T : Type u} [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot)
    (b) (h : IsParameterClose T (p ≫ Q.proj) b) (h') :
    τ.map (p ≫ m.hom) (b ≫ j ▷ parameters R) h' = σ.map p b h ≫ m.hom := by
  have hσ' : (τ.pullBaseMap m).ExtendsConnection D := fun {T} _ _ c q hq k => by
    apply m.isPullback.hom_ext
    · refine (IsPullback.lift_fst _ _ _ _).trans (Eq.trans ?_
        (pointAlong_mapOver C.iso m hm c q hq).symm)
      have e : (c ≫ firstFst U ▷ parameters R) ≫ j ▷ parameters R =
          (c ≫ g) ≫ firstFst X ▷ parameters R := by
        rw [Category.assoc, Category.assoc, w₁]
      exact (τ.map_congr rfl e (h' := e ▸ k.map_baseMap m)).trans (hτ _ _ _ _)
    · exact (IsPullback.lift_snd _ _ _ _).trans (pointAlong_proj D.iso c q hq).symm
  rw [Transport.eq_of_extendsConnection hσ hσ']
  exact (IsPullback.lift_fst m.isPullback _ _ _).symm

end BaseMap

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R R' : CommAlgCat.{u} k}
  {U X : Over (Spec (CommRingCat.of k))} {j : U ⟶ X}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R')}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (U ⊗ parameters R)}
  {Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (U ⊗ parameters R')}
  {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {a : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U ⊗ parameters R}
  {a' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ U ⊗ parameters R'}
  {g : parameters R' ⟶ parameters R}
  {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
  {σ : Transport Q.proj fun T _ _ a b => IsParameterClose T a b}
  {n : SchemeTorsor.MapOver (U ◁ g) Q' Q} {n₁ : SchemeTorsor.MapOver (X ◁ g) P' P}

/-- **Transported maps of restrictions are transported along the composites.** -/
theorem IsTransported.alongMap {t : SchemeTorsor.MapOver (j ▷ parameters R) Q P}
    {t' : SchemeTorsor.MapOver (j ▷ parameters R') Q' P'}
    (hσ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot) b (h : IsParameterClose T (p ≫ Q.proj) b)
      (h'), τ.map (p ≫ t.hom) (b ≫ j ▷ parameters R) h' = σ.map p b h ≫ t.hom)
    (ht : n.hom ≫ t.hom = t'.hom ≫ n₁.hom)
    {r : AffineRestriction Q a} {r' : AffineRestriction Q' a'} {ψ : S →ₐ[k] S'}
    (hc : IsParameterClose S' (a' ≫ U ◁ g) (algHomEquivSpec ψ ≫ a))
    {φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor} (hφ : IsTransported σ n r r' φ) :
    IsTransported τ n₁ (r.alongMap t) (r'.alongMap t') (ψ := ψ)
      ⟨φ.toAlgHom, φ.isEquivariant, φ.map_algebraMap⟩ := by
  intro h
  have h₁ := isParameterClose_point (m := n) hc r'
  refine (congrArg (algHomEquivSpec φ.toAlgHom ≫ ·) (r.alongMap_point t)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.hom) (hφ h₁)).trans
    (hσ _ _ h₁ (h₁.map_baseMap t)).symm)).trans (τ.map_congr ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (r'.point ≫ ·) ht).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ n₁.hom) (r'.alongMap_point t').symm)
  · simp only [Category.assoc]
    rfl

end SatakeTheory.RankOne.DeRhamCrystal

end
