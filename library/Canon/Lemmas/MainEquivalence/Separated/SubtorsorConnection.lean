/-
Connections on a torsor that restrict to a torsor of a subgroup.
-/
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ConnectionOfDerivation
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionTransport
import Canon.Lemmas.LanglandsSpectral.LS.SolutionConnection
import Canon.Lemmas.MainEquivalence.Separated.Subtorsor

/-!
# Connections that restrict to a subtorsor

A connection along a curve on a torsor restricts to a torsor of a subgroup inside it when it carries
points of the subtorsor to points of it.  On a chart with a coordinate it does so if its derivation
keeps the ideal of the subtorsor.

## Main definitions

* `MainEquivalence.IsHorizontalChart`: the condition on a chart.

## Main results

* `MainEquivalence.exists_connection_of_lift`: the restriction of a connection.
* `MainEquivalence.isHorizontalChart_of_derivation`: charts with a coordinate.
* `MainEquivalence.exists_reduction_of_charts`: a subscheme that is a horizontal reduction over
  charts is a horizontal reduction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstSnd firstFst)
open LanglandsSpectral (TorsorMapAlong exists_connection_comm exists_hom_comm exists_displaced
  pointAlong_pointAlong_symm pointAlong_symm_pointAlong)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace MainEquivalence

/-- A point carried along an identification depends only on the points. -/
theorem pointAlong_eq_of_eq {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y N T : Over B}
    {P : SchemeTorsor G Y} {q₁ q₂ : N ⟶ Y} (e : P.pullback q₂ ≅ P.pullback q₁) {c c' : T ⟶ N}
    {p p' : T ⟶ P.tot} {hp : p ≫ P.proj = c ≫ q₂} {hp' : p' ≫ P.proj = c' ≫ q₂} (hc : c = c')
    (h : p = p') : pointAlong e c p hp = pointAlong e c' p' hp' := by
  subst hc h
  rfl

/-- **A connection that carries points of a subtorsor to points of it restricts to it.** -/
theorem exists_connection_of_lift {S : Scheme.{u}} {G G' : Over S} [GrpObj G] [GrpObj G']
    {X Z : Over S} [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ Z)}
    {Q : SchemeTorsor G' (X ⊗ Z)} {j : Q.tot ⟶ P.tot} [Mono j] (hj : j ≫ P.proj = Q.proj)
    {φ : G' ⟶ G} (hact : Q.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ φ) ≫ P.act)
    (C : P.ConnectionAlongFst)
    (h : ∀ {T : Over S} (c : T ⟶ firstOver X ⊗ Z) (p : T ⟶ Q.tot)
      (hp : (p ≫ j) ≫ P.proj = c ≫ firstSnd X ▷ Z), ∃ w, w ≫ j = pointAlong C.iso c (p ≫ j) hp) :
    ∃ D : Q.ConnectionAlongFst, ∀ {T : Over S} (c : T ⟶ firstOver X ⊗ Z) (p : T ⟶ Q.tot)
      (hp : p ≫ Q.proj = c ≫ firstSnd X ▷ Z), pointAlong D.iso c p hp ≫ j =
        pointAlong C.iso c (p ≫ j) (by rw [Category.assoc, hj, hp]) := by
  obtain ⟨e, he⟩ : ∃ e : Q.pullback (firstSnd X ▷ Z) ≅ Q.pullback (firstFst X ▷ Z),
      ∀ {T : Over S} (c : T ⟶ firstOver X ⊗ Z) (p : T ⟶ Q.tot)
        (hp : p ≫ Q.proj = c ≫ firstSnd X ▷ Z), pointAlong e c p hp ≫ j =
          pointAlong C.iso c (p ≫ j) (by rw [Category.assoc, hj, hp]) := by
    obtain ⟨f, hf⟩ := exists_hom_comm hj hact C.iso h
    refine ⟨asIso f, fun c p hp => ?_⟩
    rw [pointAlong, asIso_hom, Category.assoc, Category.assoc, hf, comp_pointAlong]
    exact pointAlong_congr _ _ _ _ (IsPullback.lift_snd _ _ _ _)
      (by rw [IsPullback.lift_fst_assoc])
  refine exists_connection_comm hj hact C h fun c p hp => ?_
  have hq : p ≫ Q.proj = c ≫ firstFst X ▷ Z := by rw [← hp, Category.assoc, hj]
  refine ⟨pointAlong e.symm c p hq, ?_⟩
  have h1 := he c (pointAlong e.symm c p hq) (pointAlong_proj e.symm c p hq)
  rw [pointAlong_pointAlong_symm] at h1
  exact (pointAlong_symm_pointAlong C.iso c _ _).symm.trans
    (pointAlong_congr C.iso.symm _ _ _ rfl h1.symm)

/-- Over a chart a connection carries the points where an ideal vanishes to points of a
subscheme. -/
def IsHorizontalChart {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X W : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ W)} (C : P.ConnectionAlongFst)
    {Z : Over (Spec (CommRingCat.of k))} (j : Z ⟶ P.tot) {S : Type u} [CommRing S] [Algebra k S]
    {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ W} (r : AffineRestriction P b)
    (J : Ideal r.torsor.A) : Prop :=
  ∀ {B : Type u} [CommRing B] [Algebra k B] (F : r.torsor.A →ₐ[k] B), (∀ a ∈ J, F a = 0) →
    ∀ (c : (Spec (.of B)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ W)
      (hp : (algHomEquivSpec F ≫ r.point) ≫ P.proj = c ≫ firstSnd X ▷ W),
      ∃ w, w ≫ j = pointAlong C.iso c (algHomEquivSpec F ≫ r.point) hp

section Displaced

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {A : Type u} [CommRing A] [Algebra k A] {R : Type u} [CommRing R] [Algebra k R]
  {ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion ι.left]

/-- If one of two first order close points lies in a chart, so does the other. -/
theorem exists_algHom_firstFst {B : Type u} [CommRing B] [Algebra k B]
    {c : (Spec (.of B)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))} {u : R ⊗[k] A →ₐ[k] B}
    (hu : c ≫ firstSnd X ▷ _ = algHomEquivSpec u ≫ prodChart ι R) :
    ∃ v : R ⊗[k] A →ₐ[k] B, c ≫ firstFst X ▷ _ = algHomEquivSpec v ≫ prodChart ι R := by
  have h₁ := congrArg (· ≫ fst _ _) hu
  have h₂ := congrArg (· ≫ snd _ _) hu
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, prodChart_fst, prodChart_snd,
    ← algHomEquivSpec_comp] at h₁ h₂
  obtain ⟨g, hg⟩ := (isClose_firstOver (c ≫ fst _ _)).exists_comp_eq ι
    ⟨u.comp Algebra.TensorProduct.includeRight, by
      rw [algHomEquivSpec_comp, Category.assoc, Category.assoc, h₁]⟩
  let v : R ⊗[k] A →ₐ[k] B := Algebra.TensorProduct.lift
    (u.comp Algebra.TensorProduct.includeLeft) g fun _ _ => Commute.all _ _
  have hv₁ : v.comp Algebra.TensorProduct.includeRight = g := AlgHom.ext fun a => by simp [v]
  have hv₂ : v.comp Algebra.TensorProduct.includeLeft =
    u.comp Algebra.TensorProduct.includeLeft := AlgHom.ext fun a => by simp [v]
  refine ⟨v, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, whiskerRight_fst, Category.assoc, prodChart_fst,
      ← algHomEquivSpec_comp_assoc, hv₁, hg, Category.assoc]
  · rw [Category.assoc, whiskerRight_snd, Category.assoc, prodChart_snd, ← algHomEquivSpec_comp,
      hv₂, h₂]

variable [Algebra (Polynomial k) A] [IsScalarTower k (Polynomial k) A]
  [Algebra.FormallyEtale (Polynomial k) A] {D : Derivation k A A}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {C : P.ConnectionAlongFst}
  {r : AffineRestriction P (prodChart ι R)} {δ : Derivation k r.torsor.A r.torsor.A}
  {Z : Over (Spec (CommRingCat.of k))} {j : Z ⟶ P.tot} {J : Ideal r.torsor.A}

/-- **In a chart with a coordinate a connection carries points of a subscheme to points of it when
its derivation keeps the ideal.** -/
theorem isHorizontalChart_of_derivation
    (hD : D (algebraMap (Polynomial k) A Polynomial.X) = 1)
    (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ) (hd : C.HasDerivation r δ)
    (hJ : ∀ a ∈ J, δ a ∈ J)
    (hlift : ∀ {B : Type u} [CommRing B] [Algebra k B] (F : r.torsor.A →ₐ[k] B),
      (∀ a ∈ J, F a = 0) → ∃ w, w ≫ j = algHomEquivSpec F ≫ r.point) :
    IsHorizontalChart C j r J := fun {B} _ _ F hF c hp => by
  obtain ⟨v, hv⟩ := exists_algHom_firstFst
    (hp.symm.trans (ConnectionAlongFst.algHomEquivSpec_point_proj r F))
  obtain ⟨G, e, he, -, hG, hGv⟩ := exists_displaced hD hδ hp.symm hv
  rw [hd B F G e he hG c hp (by
    rw [ConnectionAlongFst.algHomEquivSpec_point_proj, hGv, hv])]
  exact hlift G fun a ha => by rw [hG, hF a ha, hF _ (hJ a ha), mul_zero, add_zero]

end Displaced

section Cover

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X W : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ W)} {C : P.ConnectionAlongFst}
  {Z : Over (Spec (CommRingCat.of k))} {j : Z ⟶ P.tot} [Mono j]
  (h : ∀ y : (X ⊗ W).left, ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
    (b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ W) (r : AffineRestriction P b)
    (J : Ideal r.torsor.A), (IsOpenImmersion b.left ∧ y ∈ Set.range b.left ∧
      IsReductionChart j π r J) ∧ IsHorizontalChart C j r J)

include h in
/-- A connection carries points of a subscheme to points of it when it does in charts. -/
theorem exists_lift_pointAlong_of_charts {T : Over (Spec (CommRingCat.of k))}
    (c : T ⟶ firstOver X ⊗ W) (p : T ⟶ Z) (hp : (p ≫ j) ≫ P.proj = c ≫ firstSnd X ▷ W) :
    ∃ w, w ≫ j = pointAlong C.iso c (p ≫ j) hp := by
  refine exists_lift_of_away j _ fun B _ _ x q => ?_
  obtain ⟨S, _, _, b, r, J, ⟨hb, hmem, hr⟩, hm⟩ := h ((x ≫ (p ≫ j) ≫ P.proj).left q)
  obtain ⟨t, ht, f, hf⟩ := DeRhamCrystal.exists_away b (x ≫ (p ≫ j) ≫ P.proj) q hmem
  let l : B →ₐ[k] Localization.Away t := IsScalarTower.toAlgHom k B (Localization.Away t)
  obtain ⟨F, hF, -⟩ := r.exists_algHom (algHomEquivSpec l ≫ x ≫ p ≫ j) f
    (by simpa only [Category.assoc] using hf.symm)
  obtain ⟨w, hw⟩ := hm F ((hr.exists_lift_iff F).1
    ⟨algHomEquivSpec l ≫ x ≫ p, by rw [hF]; simp only [Category.assoc]⟩)
    (algHomEquivSpec l ≫ x ≫ c) (by rw [hF]; simp only [Category.assoc, ← hp])
  refine ⟨t, ht, w, hw.trans ?_⟩
  rw [comp_pointAlong, comp_pointAlong]
  exact pointAlong_eq_of_eq _ rfl hF

include h in
/-- **A subscheme of a torsor with connection that is a horizontal reduction over charts is a
horizontal reduction.** -/
theorem exists_reduction_of_charts (hπ : Function.Surjective π) :
    ∃ (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ W)) (c' : Q.ConnectionAlongFst)
      (w : TorsorMapAlong π Q P), w.IsCompatible c' C := by
  have hcharts : ∀ y : (X ⊗ W).left, ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
      (b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ W) (r : AffineRestriction P b)
      (J : Ideal r.torsor.A), IsOpenImmersion b.left ∧ y ∈ Set.range b.left ∧
        IsReductionChart j π r J := fun y =>
    let ⟨S, i, i', b, r, J, h, _⟩ := h y
    ⟨S, i, i', b, r, J, h⟩
  let Q := reductionTorsor hcharts hπ
  let i : Q.tot ⟶ P.tot := j
  have : Mono i := ‹Mono j›
  obtain ⟨c', hc'⟩ := exists_connection_of_lift (j := i) rfl (reductionAction_comp hcharts) C
    fun c p hp => exists_lift_pointAlong_of_charts h c p hp
  exact ⟨Q, c', ⟨i, rfl, reductionAction_comp hcharts⟩,
    TorsorMapAlong.isCompatible_of_affinePointAlong _ fun _ _ _ a p hp => hc' a p hp⟩

end Cover

end MainEquivalence
