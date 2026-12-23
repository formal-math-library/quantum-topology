import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ParameterNatural

/-!
# Equivariant transports with constant parameter are connections along the curve

An equivariant transport along pairs of points of `X × Spec R` close in `X` with equal parameter
identifies the inverse images along two maps that are so close, in particular those on the first
neighbourhood of the diagonal times `Spec R`.

## Main results

* `DeRhamCrystal.Transport.exists_pullbackIso_parameter`
* `DeRhamCrystal.Transport.exists_extendsConnection`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (pointAlong)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)

namespace SatakeTheory.RankOne.DeRhamCrystal

open SatakeTheory.RankOne _root_.DeRhamCrystal

variable {k : Type u} [CommRing k] {R : CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))} {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {P : SchemeTorsor G (X ⊗ parameters R)}
  {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
  (hτ : ∀ {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot)
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ G) (b) (h : IsParameterClose T (p ≫ P.proj) b)
    (h'), τ.map (lift p a ≫ P.act) b h' = lift (τ.map p b h) a ≫ P.act)

include hτ in
/-- An equivariant transport with constant parameter identifies the inverse images along maps
close with constant parameter, trivially on a common section. -/
theorem Transport.exists_pullbackIso_parameter {N : Over (Spec (CommRingCat.of k))}
    (a b : N ⟶ X ⊗ parameters R) (d : X ⊗ parameters R ⟶ N) (ha : d ≫ a = 𝟙 _) (hb : d ≫ b = 𝟙 _)
    (hab : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N), IsParameterClose T (w ≫ a) (w ≫ b)) :
    ∃ e : P.pullback a ≅ P.pullback b, P.IsIdOnSection d a b ha hb e ∧
      ∀ {T : Type u} [CommRing T] [Algebra k T] (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N)
        (p) (hp : p ≫ P.proj = c ≫ a) (h), τ.map p (c ≫ b) h = pointAlong e c p hp := by
  have hclose : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback a).tot),
      IsParameterClose T ((q ≫ P.pullbackFst a) ≫ P.proj) (q ≫ (P.pullback a).proj ≫ b) :=
    fun T _ _ q => by
      have h := hab T (q ≫ (P.pullback a).proj)
      rw [Category.assoc, Category.assoc] at h
      rwa [Category.assoc, SchemeTorsor.pullbackFst_proj]
  obtain ⟨m, hm⟩ := exists_hom_affinePoints (W := (P.pullback a).tot) (Z := P.tot)
    (fun T _ _ q => τ.map _ _ (hclose T q)) fun {T T'} _ _ _ _ φ q =>
      (τ.comp_map φ _ _ _ (by simpa using hclose T' (algHomEquivSpec φ ≫ q))).trans
        (τ.map_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
  have hproj : m ≫ P.proj = (P.pullback a).proj ≫ b :=
    hom_ext_affinePoints fun T _ _ q => by rw [← Category.assoc, hm, τ.map_proj]
  have hact : (P.pullback a).act ≫ m = lift (fst _ _ ≫ m) (snd _ _) ≫ P.act := by
    refine hom_ext_affinePoints fun T _ _ q => ?_
    rw [← Category.assoc q (P.pullback a).act, hm]
    have hq : (q ≫ (P.pullback a).act) ≫ P.pullbackFst a =
        lift ((q ≫ fst _ G) ≫ P.pullbackFst a) (q ≫ snd _ G) ≫ P.act := by
      rw [Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc, Category.assoc]
    have hb : (q ≫ (P.pullback a).act) ≫ (P.pullback a).proj ≫ b =
        (q ≫ fst _ G) ≫ (P.pullback a).proj ≫ b := by
      rw [Category.assoc, reassoc_of% (P.pullback a).act_proj, Category.assoc]
    have h₁ := hclose T (q ≫ fst _ G)
    refine (τ.map_congr hq hb (h' := ?_)).trans ((hτ _ _ _ h₁ _).trans ?_)
    · rw [Category.assoc, P.act_proj, lift_fst_assoc]
      exact h₁
    · rw [comp_lift_assoc, ← Category.assoc q (fst _ _) m, hm]
  let φ : P.pullback a ⟶ P.pullback b :=
    { hom := (P.isPullback_pullbackFst b).lift m (P.pullback a).proj hproj
      hom_proj := IsPullback.lift_snd _ _ _ _
      act_hom := by
        apply (P.isPullback_pullbackFst b).hom_ext
        · rw [Category.assoc, IsPullback.lift_fst, hact, Category.assoc,
            SchemeTorsor.act_pullbackFst, comp_lift_assoc]
          simp
        · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, (P.pullback b).act_proj]
          simp [(P.pullback a).act_proj] }
  have hφ : φ.hom ≫ P.pullbackFst b = m := IsPullback.lift_fst _ _ _ _
  refine ⟨asIso φ, ?_, fun {T} _ _ c p hp h => ?_⟩
  · change P.sectionLift d a ha ≫ φ.hom = _
    apply (P.isPullback_pullbackFst b).hom_ext
    · refine hom_ext_affinePoints fun T _ _ q => ?_
      rw [SchemeTorsor.sectionLift_fst, Category.comp_id, Category.assoc, hφ, ← Category.assoc q,
        hm]
      refine (τ.map_congr (p' := q) (b' := q ≫ P.proj) ?_ ?_ (h' := .refl _)).trans
        (τ.map_self _ _)
      · rw [Category.assoc, SchemeTorsor.sectionLift_fst, Category.comp_id]
      · rw [Category.assoc, SchemeTorsor.sectionLift_proj_assoc, hb, Category.comp_id]
    · rw [Category.assoc, φ.hom_proj, SchemeTorsor.sectionLift_proj,
        SchemeTorsor.sectionLift_proj]
  · change _ = (P.isPullback_pullbackFst a).lift p c hp ≫ φ.hom ≫ P.pullbackFst b
    rw [hφ, hm]
    refine τ.map_congr (IsPullback.lift_fst _ _ _ _).symm ?_
    rw [← Category.assoc, IsPullback.lift_snd]

include hτ in
/-- **An equivariant transport with constant parameter extends a connection along `X`.** -/
theorem Transport.exists_extendsConnection [IsSeparated X.hom] :
    ∃ C : P.ConnectionAlongFst, τ.ExtendsConnection C := by
  obtain ⟨e, he, hτe⟩ := Transport.exists_pullbackIso_parameter hτ (firstSnd X ▷ parameters R)
    (firstFst X ▷ parameters R) (firstDiag X ▷ parameters R) SchemeTorsor.firstDiag_whisker_snd
    SchemeTorsor.firstDiag_whisker_fst fun T _ _ w => IsParameterClose.of_firstOver w
  exact ⟨⟨e, he⟩, fun c p hp h => hτe c p hp h⟩

end SatakeTheory.RankOne.DeRhamCrystal

end
