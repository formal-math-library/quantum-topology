import Canon.Lemmas.LanglandsSpectral.RK1.FormalSection.MovedAddition
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.FormalTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.FormalSection.Existence

/-!
# The formal section of a connection

Let `E` be a torsor on `A × V` with an addition, `A` an abelian variety, with commuting
derivatives of its line along an invariant frame of `A`, and take a tangent frame with the same
tangent vectors.  Moving the zero section along the frame is a first order section, so there is
exactly one formal section with these values; its transport along every multiple of a tangent
vector of the frame is the moving.

See more: Rothstein, *Sheaves with connection on abelian varieties*, §2.

## Main definitions

* `LanglandsSpectral.connectionFirstOrder`: the first order section of derivatives.
* `LanglandsSpectral.IsConnectionSection`: a formal section with these values.

## Main results

* `LanglandsSpectral.exists_connectionSection`: existence.
* `LanglandsSpectral.IsConnectionSection.isMovedPoint_transportPoint`: its transport moves.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open DerivedGeometry DeRhamCrystal AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj DualNumber

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))} [GrpObj A]

section EpsPoint

variable {T : Type u} [CommRing T] [Algebra k T]

/-- The point of the dual numbers given by an algebra map. -/
abbrev dualPoint (ψ : k[ε] →ₐ[k] T) :
    (Spec (.of T)).asOver (Spec (.of k)) ⟶ dualSpec k :=
  algHomEquivSpec ψ

/-- The pullback of `ε` along the point of an algebra map. -/
theorem epsSection_dualPoint (ψ : k[ε] →ₐ[k] T) :
    epsSection (dualPoint ψ) = (Scheme.ΓSpecIso (CommRingCat.of T)).inv (ψ ε) := by
  have e := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom ψ.toRingHom)) ε
  have hl : (dualPoint ψ).left = Spec.map (CommRingCat.ofHom ψ.toRingHom) := rfl
  simp only [epsSection, hl]
  exact e.symm

variable {F : InvariantFrame A} {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)}
  {a : FrameDerivative F E.characterLine} {i : Fin F.rank}

/-- Moving by zero does not move. -/
theorem isMovedPoint_self (ψ : k[ε] →ₐ[k] T) (hψ : ψ ε = 0)
    (g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot) :
    IsMovedPoint F a i (dualPoint ψ) g g := by
  refine ⟨?_, fun {U W} h h' s => ?_⟩
  · rw [tangentTranslate, show dualPoint ψ ≫ (F.tangent i).1 = 1 from
      specMap_comp_tangent_of_eps_eq_zero (F.tangent i) ψ hψ]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · rw [movedValue_apply, epsOn, epsSection_dualPoint, hψ, map_zero, map_zero,
      zero_mul, add_zero]

end EpsPoint

variable {B : Type u} [CommRing B] [Algebra k B] {χ : UnitChart A B} {F : InvariantFrame A}
  (G : TangentFrame χ F.rank) (hG : ∀ i, algHomEquivSpec (G.tangent i) ≫ χ.map = (F.tangent i).1)
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} (a : FrameDerivative F E.characterLine)
  {e₀ : V ⟶ E.tot} (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

include hG in
/-- The tangent vectors of the frames agree as points. -/
theorem point_eq_dualPoint (i : Fin F.rank) (T : Type u) [CommRing T] [Algebra k T] :
    (G.point T i).1 =
      dualPoint (dualNumberMap (Algebra.ofId k T)) ≫ (F.tangent i).1 := by
  rw [← hG]
  exact algHomEquivSpec_comp_assoc _ _ χ.map

include hG he₀ in
/-- **The first order section of commuting derivatives**: the zero section moved along the
frame. -/
def connectionFirstOrder : FirstOrderSection E e₀ G where
  map i {T} _ _ v := (existsUnique_movedPoint F a i (dualPoint (dualNumberMap (Algebra.ofId k T)))
    (constPoint v ≫ e₀)).choose
  map_proj i {T} _ _ v := by
    rw [(existsUnique_movedPoint F a i (dualPoint (dualNumberMap (Algebra.ofId k T)))
      (constPoint v ≫ e₀)).choose_spec.1.proj_snd_zero he₀, point_eq_dualPoint G hG]
  comp_map i {T T'} _ _ _ _ φ v := by
    have h := (existsUnique_movedPoint F a i (dualPoint (dualNumberMap (Algebra.ofId k T)))
      (constPoint v ≫ e₀)).choose_spec.1.comp (algHomEquivSpec (dualNumberMap φ))
    rw [← Category.assoc, comp_constPoint, ← algHomEquivSpec_comp,
      show (dualNumberMap φ).comp (dualNumberMap (Algebra.ofId k T)) =
        dualNumberMap (Algebra.ofId k T') from DualNumber.algHom_ext
          (TrivSqZeroExt.ext (by simp) (by simp))] at h
    exact h.unique (existsUnique_movedPoint F a i _ _).choose_spec.1
  fst_map i {T} _ _ v := by
    have h := (existsUnique_movedPoint F a i (dualPoint (dualNumberMap (Algebra.ofId k T)))
      (constPoint v ≫ e₀)).choose_spec.1.comp (algHomEquivSpec (TrivSqZeroExt.fstHom k T T))
    rw [← Category.assoc, fst_constPoint, ← algHomEquivSpec_comp] at h
    exact h.unique (isMovedPoint_self _ (by simp) _)

/-- Its values are moved zeros. -/
theorem isMovedPoint_connectionFirstOrder (i : Fin F.rank) {T : Type u} [CommRing T] [Algebra k T]
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) :
    IsMovedPoint F a i (dualPoint (dualNumberMap (Algebra.ofId k T))) (constPoint v ≫ e₀)
      ((connectionFirstOrder G hG a he₀).map i v) :=
  (existsUnique_movedPoint F a i _ _).choose_spec.1

variable {Φ : E.Addition e₀}

/-- A **connection section**: a formal section whose values at the tangent vectors are the zero
section moved by the derivatives. -/
def IsConnectionSection (S : Φ.FormalSection) : Prop :=
  ∀ (i : Fin F.rank) {T : Type u} [CommRing T] [Algebra k T]
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (h),
    IsMovedPoint F a i (dualPoint (dualNumberMap (Algebra.ofId k T))) (constPoint v ≫ e₀)
      (S.map (G.point T i).1 (constPoint v) h)

variable [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B]

variable (Φ) in
include hG he₀ in
/-- **Derivatives along an invariant frame give a formal section.** -/
theorem exists_connectionSection : ∃ S : Φ.FormalSection, IsConnectionSection G a S := by
  obtain ⟨S, hS⟩ := exists_formalSection (connectionFirstOrder G hG a he₀) Φ he₀
  exact ⟨S, fun i {T} _ _ v h => hS i v h ▸ isMovedPoint_connectionFirstOrder G hG a he₀ i v⟩

variable {G a}

omit [CharZero k] [IsNoetherianRing B] in
include hG he₀ in
/-- **The transport along a multiple of a tangent vector is the moving.** -/
theorem IsConnectionSection.isMovedPoint_transportPoint {S : Φ.FormalSection}
    (hS : IsConnectionSection G a S) (i : Fin F.rank) {T : Type u} [CommRing T] [Algebra k T]
    (ψ : k[ε] →ₐ[k] T) (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (h : IsCloseFst T (p ≫ E.proj)
      (tangentTranslate (dualPoint ψ) (F.tangent i) (p ≫ E.proj))) :
    IsMovedPoint F a i (dualPoint ψ) p (S.transportPoint p
      (tangentTranslate (dualPoint ψ) (F.tangent i) (p ≫ E.proj)) h) := by
  let ev : T[ε] →ₐ[k] T := DualNumber.lift ⟨(AlgHom.id k T, ψ ε), by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero], fun _ => Commute.all _ _⟩
  have hev : ev.comp (dualNumberMap (Algebra.ofId k T)) = ψ :=
    DualNumber.algHom_ext (by simp [ev, dualNumberMap])
  have hevinl : ev.comp (TrivSqZeroExt.inlAlgHom k T T) = AlgHom.id k T :=
    AlgHom.ext fun x => by simp [ev]
  let w := p ≫ E.proj ≫ snd A V
  have hw : algHomEquivSpec ev ≫ constPoint w = w := by
    rw [constPoint, ← algHomEquivSpec_comp_assoc, hevinl, algHomEquivSpec_id, Category.id_comp]
  have ht : algHomEquivSpec ev ≫ (G.point T i).1 = dualPoint ψ ≫ (F.tangent i).1 := by
    rw [point_eq_dualPoint G hG, ← algHomEquivSpec_comp_assoc, hev]
  have hq := (hS i w (isClose_closeUnit _)).comp (algHomEquivSpec ev)
  rw [← algHomEquivSpec_comp, hev, ← Category.assoc, hw] at hq
  obtain ⟨q, hp, -⟩ := existsUnique_movedPoint F a i (dualPoint ψ) p
  have hqp : p ≫ E.proj ≫ snd A V =
      (algHomEquivSpec ev ≫ S.map (G.point T i).1 (constPoint w) (isClose_closeUnit _)) ≫
        E.proj ≫ snd A V := by
    rw [Category.assoc, S.map_proj_snd, hw]
  have e := hp.eq_add Φ he₀ hq hqp
  suffices h' : S.transportPoint p (tangentTranslate (dualPoint ψ) (F.tangent i) (p ≫ E.proj)) h =
      q from h' ▸ hp
  rw [e, SchemeTorsor.Addition.FormalSection.transportPoint]
  refine Φ.add_congr rfl ((S.map_congr ?_ ?_ _ _).trans (S.comp_map ev _ _
    (isClose_closeUnit (G.point T i))).symm) _ _
  · rw [lift_fst, inv_mul_cancel_left, ht]
  · rw [lift_snd, hw, Category.assoc]

end SatakeTheory.RankOne.LanglandsSpectral

end
