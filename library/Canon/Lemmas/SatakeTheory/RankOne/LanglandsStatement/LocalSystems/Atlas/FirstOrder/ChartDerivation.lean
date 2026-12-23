import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Product
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.IsoTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Hecke.AffineRestriction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.ConnectionDerivation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ParameterTransport

/-!
# The derivation of a connection along a chart, with parameters

Let a torsor on `X × Spec R` with connection along `X` be described over the chart `R ⊗ A` of
`Spec A ⟶ X` by an affine torsor.  For a derivation `d` of `R ⊗ A` that kills `R` the points `a`
and `a + ε d a` are infinitesimally close with the same parameter, and the transport between them
is `a + ε δ a` for exactly one derivation `δ` of the torsor over `d`.  It commutes with the
coaction and is natural in the torsor.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.HasDerivation`

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.existsUnique_chartDerivation`
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.HasDerivation.map_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TrivSqZeroExt WithConv
open DeRhamCrystal
open scoped TensorProduct MonObj

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag
  firstOver_hom_ext)

section Close

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {A : Type u} [CommRing A] [Algebra k A] {R : Type u} [CommRing R] [Algebra k R]
  {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {T : Type u} [CommRing T] [Algebra k T]

/-- A point of the first neighbourhood with parameters is determined by its two points. -/
theorem firstOver_whiskerRight_hom_ext {S T : Over (Spec (CommRingCat.of k))}
    {c c' : T ⟶ firstOver X ⊗ S} (h₁ : c ≫ firstFst X ▷ S = c' ≫ firstFst X ▷ S)
    (h₂ : c ≫ firstSnd X ▷ S = c' ≫ firstSnd X ▷ S) : c = c' := by
  refine CartesianMonoidalCategory.hom_ext _ _ (firstOver_hom_ext ?_ ?_) ?_
  · simpa using congrArg (· ≫ SemiCartesianMonoidalCategory.fst X S) h₁
  · simpa using congrArg (· ≫ SemiCartesianMonoidalCategory.fst X S) h₂
  · simpa using congrArg (· ≫ SemiCartesianMonoidalCategory.snd X S) h₁

/-- First order close points of a chart with the same parameter form a point of the first
neighbourhood with parameters. -/
theorem exists_firstOver_prodChart {u v : R ⊗[k] A →ₐ[k] T}
    (hR : u.comp Algebra.TensorProduct.includeLeft = v.comp Algebra.TensorProduct.includeLeft)
    (hA : IsFirstOrderClose (u.comp Algebra.TensorProduct.includeRight)
      (v.comp Algebra.TensorProduct.includeRight)) :
    ∃ c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k)),
      c ≫ firstSnd X ▷ _ = algHomEquivSpec u ≫ prodChart j R ∧
        c ≫ firstFst X ▷ _ = algHomEquivSpec v ≫ prodChart j R := by
  obtain ⟨c, hc₁, hc₂⟩ := hA.exists_firstOver j
  refine ⟨CartesianMonoidalCategory.lift c (algHomEquivSpec
    (u.comp Algebra.TensorProduct.includeLeft)), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp [hc₂, algHomEquivSpec_comp]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [hc₁, algHomEquivSpec_comp]
    · simp [hR, algHomEquivSpec_comp]

end Close

/-- Transports along an identification commute with translation. -/
theorem SchemeTorsor.pointAlong_translate {B : Scheme.{u}} {G : Over B} [GrpObj G]
    {Y N T : Over B} {P : SchemeTorsor G Y} {q₂ q₁ : N ⟶ Y} (e : P.pullback q₂ ≅ P.pullback q₁)
    {c : T ⟶ N} {p p' q q' : T ⟶ P.tot} (g : T ⟶ G) (hp' : CartesianMonoidalCategory.lift p g ≫
      P.act = p')
    (hq' : CartesianMonoidalCategory.lift q g ≫ P.act = q') {hp : p ≫ P.proj = c ≫ q₂}
    {hp₂ : p' ≫ P.proj = c ≫ q₂}
    (h : SchemeTorsor.pointAlong e c p hp = q) : SchemeTorsor.pointAlong e c p' hp₂ = q' := by
  subst hp' hq' h
  exact SchemeTorsor.pointAlong_act e c p hp g

namespace SchemeTorsor

open _root_.AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {A : Type u} [CommRing A] [Algebra k A] {R : Type u} [CommRing R] [Algebra k R]
  {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

omit [IsSeparated X.hom] in
/-- Two maps out of an affine restriction agree if they agree on the base and give the same
points. -/
theorem AffineRestriction.algHom_ext {Y : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {S : Type u} [CommRing S]
    [Algebra k S] {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} (r : AffineRestriction Q b)
    {T : Type u} [CommRing T] [Algebra k T] {g g' : r.torsor.A →ₐ[k] T}
    (h₁ : algHomEquivSpec g ≫ r.point = algHomEquivSpec g' ≫ r.point)
    (h₂ : g.comp (IsScalarTower.toAlgHom k S r.torsor.A) =
      g'.comp (IsScalarTower.toAlgHom k S r.torsor.A)) : g = g' := by
  refine algHomEquivSpec_inv_injective (e := r.iso) ((Q.isPullback_pullbackFst b).hom_ext ?_ ?_)
  · simpa [AffineRestriction.point] using h₁
  · rw [Category.assoc, Category.assoc, r.isModel.inv_proj, ← algHomEquivSpec_comp,
      ← algHomEquivSpec_comp, h₂]

/-- A point of a torsor over an affine restriction is one of a map out of the algebra. -/
theorem AffineRestriction.exists_algHom {Y : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {S : Type u} [CommRing S]
    [Algebra k S] {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} (r : AffineRestriction Q b)
    {T : Type u} [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot)
    (u : S →ₐ[k] T) (hp : p ≫ Q.proj = algHomEquivSpec u ≫ b) :
    ∃ g : r.torsor.A →ₐ[k] T, algHomEquivSpec g ≫ r.point = p ∧
      g.comp (IsScalarTower.toAlgHom k S r.torsor.A) = u := by
  let w := (Q.isPullback_pullbackFst b).lift p (algHomEquivSpec u) hp
  let g : r.torsor.A →ₐ[k] T := algHomEquivSpec.symm (w ≫ r.iso.hom)
  have hg : algHomEquivSpec g ≫ r.iso.inv = w := by simp [g]
  refine ⟨g, ?_, algHomEquivSpec.injective ?_⟩
  · rw [AffineRestriction.point, ← Category.assoc, hg, IsPullback.lift_fst]
  · rw [algHomEquivSpec_comp, ← r.isModel.inv_proj, ← Category.assoc, hg, IsPullback.lift_snd]

omit [IsSeparated X.hom] in
/-- The action on the points of an affine restriction is that of the comodule algebra. -/
theorem AffineRestriction.lift_act {Y : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {S : Type u} [CommRing S]
    [Algebra k S] {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} (r : AffineRestriction Q b)
    {T : Type u} [CommRing T] [Algebra k T] (x : r.torsor.A →ₐ[k] T)
    (γ : WithConv (H →ₐ[k] T)) :
    CartesianMonoidalCategory.lift (algHomEquivSpec x ≫ r.point) (algHomEquivSpec γ.ofConv) ≫
      Q.act =
      algHomEquivSpec (r.torsor.isAlgebraCoaction.act x γ) ≫ r.point := by
  rw [AffineRestriction.point, ← Category.assoc (algHomEquivSpec (_ : r.torsor.A →ₐ[k] T)),
    ← Category.assoc (algHomEquivSpec (r.torsor.isAlgebraCoaction.act x γ)),
    ← r.isModel.lift_act x γ, Category.assoc (CartesianMonoidalCategory.lift _ _), act_pullbackFst,
      comp_lift_assoc]
  simp

namespace ConnectionAlongFst

variable (C : P.ConnectionAlongFst) (r : AffineRestriction P (prodChart j R))

/-- The connection transports `F` to `F + e (F ∘ δ)` for `e` of square zero. -/
def HasDerivation (δ : Derivation k r.torsor.A r.torsor.A) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra k T] (F G : r.torsor.A →ₐ[k] T) (e : T), e * e = 0 →
    (∀ a, G a = F a + e * F (δ a)) →
    ∀ (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶
        firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k)))
      (hp : (algHomEquivSpec F ≫ r.point) ≫ P.proj = c ≫ firstSnd X ▷ _),
      c ≫ firstFst X ▷ _ = (algHomEquivSpec G ≫ r.point) ≫ P.proj →
        pointAlong C.iso c _ hp = algHomEquivSpec G ≫ r.point

omit [IsSeparated X.hom] in
/-- A point of the restriction lies over the chart. -/
theorem algHomEquivSpec_point_proj {T : Type u} [CommRing T] [Algebra k T]
    (F : r.torsor.A →ₐ[k] T) :
    (algHomEquivSpec F ≫ r.point) ≫ P.proj =
      algHomEquivSpec (F.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A)) ≫
        prodChart j R := by
  rw [Category.assoc, r.point_proj, algHomEquivSpec_comp_assoc]

variable {C r}

/-- Transports are natural in the algebra of values. -/
theorem pointAlong_comp_eq {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (ψ : T →ₐ[k] T') {F G : r.torsor.A →ₐ[k] T}
    {c : (Spec (.of T)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    {hp : (algHomEquivSpec F ≫ r.point) ≫ P.proj = c ≫ firstSnd X ▷ _}
    (hc : c ≫ firstFst X ▷ _ = (algHomEquivSpec G ≫ r.point) ≫ P.proj)
    (hpa : pointAlong C.iso c _ hp = algHomEquivSpec G ≫ r.point)
    {c' : (Spec (.of T')).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (hp' : (algHomEquivSpec (ψ.comp F) ≫ r.point) ≫ P.proj = c' ≫ firstSnd X ▷ _)
    (hc' : c' ≫ firstFst X ▷ _ = (algHomEquivSpec (ψ.comp G) ≫ r.point) ≫ P.proj) :
    pointAlong C.iso c' _ hp' = algHomEquivSpec (ψ.comp G) ≫ r.point := by
  have hcc : algHomEquivSpec ψ ≫ c = c' := by
    refine firstOver_whiskerRight_hom_ext ?_ ?_
    · rw [hc', Category.assoc, hc, algHomEquivSpec_comp_assoc]
      simp only [Category.assoc]
    · rw [Category.assoc, ← hp, ← hp', algHomEquivSpec_comp_assoc]
      simp only [Category.assoc]
  refine (pointAlong_congr C.iso _ _ _ hcc.symm (algHomEquivSpec_comp_assoc ψ F r.point)).trans
    ((comp_pointAlong C.iso c _ hp (algHomEquivSpec ψ)).symm.trans ?_)
  rw [hpa, algHomEquivSpec_comp_assoc]

/-- Transports commute with the action. -/
theorem eq_act_of_pointAlong {T : Type u} [CommRing T] [Algebra k T]
    {F G G' : r.torsor.A →ₐ[k] T} (γ : WithConv (H →ₐ[k] T))
    {c : (Spec (.of T)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    {hp : (algHomEquivSpec F ≫ r.point) ≫ P.proj = c ≫ firstSnd X ▷ _}
    (hpa : pointAlong C.iso c _ hp = algHomEquivSpec G ≫ r.point)
    {hp' : (algHomEquivSpec (r.torsor.isAlgebraCoaction.act F γ) ≫ r.point) ≫ P.proj =
      c ≫ firstSnd X ▷ _}
    (hpa' : pointAlong C.iso c _ hp' = algHomEquivSpec G' ≫ r.point)
    (hb : G'.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) =
      G.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A)) :
    G' = r.torsor.isAlgebraCoaction.act G γ := by
  refine r.algHom_ext ?_ (hb.trans (AlgHom.ext fun b => ?_))
  · exact hpa'.symm.trans (pointAlong_translate C.iso (algHomEquivSpec γ.ofConv) (r.lift_act F γ)
      (r.lift_act G γ) hpa)
  · exact (r.torsor.isAlgebraCoaction.act_apply_of_mem_invariants _ γ
      (r.torsor.isTorsor.isInvariantOver b)).symm

/-- The transport of a point is unique. -/
theorem eq_of_pointAlong {T : Type u} [CommRing T] [Algebra k T]
    {F G G' : r.torsor.A →ₐ[k] T}
    {c : (Spec (.of T)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    {hp hp' : (algHomEquivSpec F ≫ r.point) ≫ P.proj = c ≫ firstSnd X ▷ _}
    (hpa : pointAlong C.iso c _ hp = algHomEquivSpec G ≫ r.point)
    (hpa' : pointAlong C.iso c _ hp' = algHomEquivSpec G' ≫ r.point)
    (hb : G'.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) =
      G.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A)) : G' = G :=
  r.algHom_ext (hpa'.symm.trans hpa) hb

variable {d : Derivation k (R ⊗[k] A) (R ⊗[k] A)} {δ : Derivation k r.torsor.A r.torsor.A}

/-- For a derivation `d` killing `R`, the points `u` and `u + e (u ∘ d)` with `e` of square zero
form a point of the first neighbourhood with parameters. -/
theorem exists_displacement (hdR : ∀ s : R, d (s ⊗ₜ 1) = 0) {T : Type u} [CommRing T]
    [Algebra k T] {u v : R ⊗[k] A →ₐ[k] T} {e : T} (he : e * e = 0)
    (hv : ∀ b, v b = u b + e * u (d b)) :
    ∃ c : (Spec (.of T)).asOver (Spec (.of k)) ⟶
        firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k)),
      c ≫ firstSnd X ▷ _ = algHomEquivSpec u ≫ prodChart j R ∧
        c ≫ firstFst X ▷ _ = algHomEquivSpec v ≫ prodChart j R :=
  exists_firstOver_prodChart
    (AlgHom.ext fun s => by simp [hv, hdR]) fun a b => by
      simp only [AlgHom.comp_apply, hv, add_sub_cancel_left, mul_mul_mul_comm, he, zero_mul]

/-- The transport of the universal displacement. -/
theorem exists_transport_dualNumber (hdR : ∀ s : R, d (s ⊗ₜ 1) = 0) :
    ∃ (g : r.torsor.A →ₐ[k] DualNumber r.torsor.A) (c : _)
      (hp : (algHomEquivSpec (inlAlgHom k r.torsor.A r.torsor.A) ≫ r.point) ≫ P.proj =
        c ≫ firstSnd X ▷ _),
      c ≫ firstFst X ▷ _ = (algHomEquivSpec g ≫ r.point) ≫ P.proj ∧
      pointAlong C.iso c _ hp = algHomEquivSpec g ≫ r.point ∧
      (∀ a, TrivSqZeroExt.fst (g a) = a) ∧
      ∀ b, g (algebraMap (R ⊗[k] A) r.torsor.A b) =
        inl (algebraMap _ r.torsor.A b) + inr (algebraMap _ r.torsor.A (d b)) := by
  let B := r.torsor.A
  let base₀ : R ⊗[k] A →ₐ[k] B := IsScalarTower.toAlgHom k (R ⊗[k] A) B
  obtain ⟨gd, hgd⟩ := d.exists_algHom_dualNumber
  let v₀ : R ⊗[k] A →ₐ[k] DualNumber B := (DualNumber.mapAlgHom base₀ 1).comp gd
  have hv₀ : ∀ b, v₀ b = inl (base₀ b) + inr (base₀ (d b)) := fun b => by
    ext <;> simp [v₀, hgd, -DualNumber.inr_eq_smul_eps]
  obtain ⟨c₀, hcu, hcv⟩ := exists_displacement (j := j) hdR
    (u := (inlAlgHom k B B).comp base₀) (v := v₀) (e := inr 1) (inr_mul_inr _ _ _) fun b => by
      rw [hv₀]; ext <;> simp [inlAlgHom, -DualNumber.inr_eq_smul_eps]
  have hp₀ := (algHomEquivSpec_point_proj r (inlAlgHom k B B)).trans hcu.symm
  obtain ⟨g, hgp, hgb⟩ := r.exists_algHom (pointAlong C.iso c₀ _ hp₀) v₀
    ((pointAlong_proj C.iso c₀ _ hp₀).trans hcv)
  have hgb' : ∀ b, g (algebraMap (R ⊗[k] A) B b) =
      inl (algebraMap _ B b) + inr (algebraMap _ B (d b)) := fun b =>
    (DFunLike.congr_fun hgb b).trans (hv₀ b)
  refine ⟨g, c₀, hp₀, ?_, hgp.symm, ?_, hgb'⟩
  · rw [algHomEquivSpec_point_proj, hgb, hcv]
  let red := fstHom k B B
  have hid : red.comp g = AlgHom.id k B := by
    refine r.algHom_ext ?_ (AlgHom.ext fun b => ?_)
    · rw [algHomEquivSpec_comp_assoc, hgp, comp_pointAlong,
        pointAlong_section C.iso _ _ _ C.iso_diag (a := algHomEquivSpec base₀ ≫ prodChart j R),
        ← algHomEquivSpec_comp_assoc]
      · congr 2
      refine firstOver_whiskerRight_hom_ext ?_ ?_
      · rw [Category.assoc, hcv, ← algHomEquivSpec_comp_assoc, Category.assoc,
          firstDiag_whisker_fst, Category.comp_id]
        exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun b => by simp [red, hv₀])
      · rw [Category.assoc, hcu, ← algHomEquivSpec_comp_assoc, Category.assoc,
          firstDiag_whisker_snd, Category.comp_id]
        exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun b => by simp [red, inlAlgHom])
    · simp [red, hgb', B, -DualNumber.inr_eq_smul_eps]
  exact DFunLike.congr_fun hid

/-- A derivation of the torsor is the derivation of the connection if it gives the transport of
the universal displacement. -/
theorem hasDerivation_of_dualNumber {g : r.torsor.A →ₐ[k] DualNumber r.torsor.A}
    (hg : ∀ a, g a = inl a + inr (δ a))
    {c₀ : (Spec (.of (DualNumber r.torsor.A))).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (hp₀ : (algHomEquivSpec (inlAlgHom k r.torsor.A r.torsor.A) ≫ r.point) ≫ P.proj =
        c₀ ≫ firstSnd X ▷ _)
    (hc₀ : c₀ ≫ firstFst X ▷ _ = (algHomEquivSpec g ≫ r.point) ≫ P.proj)
    (hpa : pointAlong C.iso c₀ _ hp₀ = algHomEquivSpec g ≫ r.point) :
    C.HasDerivation r δ := fun T _ _ F G e he hG c hp hc => by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : DualNumber r.torsor.A →ₐ[k] T, ∀ x, ψ x =
    F (TrivSqZeroExt.fst x) + F (TrivSqZeroExt.snd x) * e :=
    ⟨DualNumber.lift ⟨(F, e), he, fun _ => Commute.all _ _⟩, fun x => by
      simp [DualNumber.lift_apply_apply]⟩
  obtain rfl : ψ.comp g = G := AlgHom.ext fun a => by
    simp [hψ, hg, hG, mul_comm, -DualNumber.inr_eq_smul_eps]
  obtain rfl : ψ.comp (inlAlgHom k r.torsor.A r.torsor.A) = F := AlgHom.ext fun a => by
    simp [hψ, inlAlgHom]
  exact pointAlong_comp_eq ψ hc₀ hpa hp hc

/-- The point of the first neighbourhood under a transport, and the transport along it. -/
theorem HasDerivation.exists_pointAlong (hδ : C.HasDerivation r δ)
    (hdR : ∀ s : R, d (s ⊗ₜ 1) = 0)
    (hδd : ∀ b, δ (algebraMap (R ⊗[k] A) r.torsor.A b) = algebraMap _ r.torsor.A (d b))
    {T : Type u} [CommRing T] [Algebra k T] {F G : r.torsor.A →ₐ[k] T} {e : T} (he : e * e = 0)
    (hG : ∀ a, G a = F a + e * F (δ a)) :
    ∃ (c : _) (hp : (algHomEquivSpec F ≫ r.point) ≫ P.proj = c ≫ firstSnd X ▷ _),
      c ≫ firstFst X ▷ _ = (algHomEquivSpec G ≫ r.point) ≫ P.proj ∧
        pointAlong C.iso c _ hp = algHomEquivSpec G ≫ r.point := by
  obtain ⟨c, hcu, hcv⟩ := exists_displacement (j := j) hdR
    (u := F.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A))
    (v := G.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A)) he fun b => by
      simp [hG, hδd]
  have hp := (algHomEquivSpec_point_proj r F).trans hcu.symm
  have hc := hcv.trans (algHomEquivSpec_point_proj r G).symm
  exact ⟨c, hp, hc, hδ T F G e he hG c hp hc⟩

/-- The derivation of a connection on a chart commutes with the coaction. -/
theorem HasDerivation.isEquivariant (hδ : C.HasDerivation r δ)
    (hdR : ∀ s : R, d (s ⊗ₜ 1) = 0)
    (hδd : ∀ b, δ (algebraMap (R ⊗[k] A) r.torsor.A b) = algebraMap _ r.torsor.A (d b)) :
    r.torsor.coaction.IsEquivariant r.torsor.coaction δ.toLinearMap := by
  let B := r.torsor.A
  obtain ⟨g, hg⟩ := δ.exists_algHom_dualNumber
  let hρ := r.torsor.isAlgebraCoaction
  let Φl := DualNumber.mapAlgHom (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] H) 1
  let Φr := DualNumber.mapAlgHom hρ.algHom 1
  let γ : WithConv (H →ₐ[k] DualNumber (B ⊗[k] H)) := toConv
    ((inlAlgHom k (B ⊗[k] H) (B ⊗[k] H)).comp Algebra.TensorProduct.includeRight)
  have hinv : ∀ b, r.torsor.coaction.coact (algebraMap (R ⊗[k] A) B b) =
      algebraMap _ B b ⊗ₜ (1 : H) := fun b =>
    RightComodule.mem_invariants.mp (r.torsor.isTorsor.isInvariantOver b)
  -- the transport of the constant point, and of its translate
  let F₁ : B →ₐ[k] DualNumber (B ⊗[k] H) := Φl.comp (inlAlgHom k B B)
  let F₂ : B →ₐ[k] DualNumber (B ⊗[k] H) := Φr.comp (inlAlgHom k B B)
  have hF : hρ.act F₁ γ = F₂ := by
    refine AlgHom.ext fun b => ?_
    rw [RightComodule.IsAlgebraCoaction.act_apply, AlgHom.comp_apply]
    have hr : Φr (inlAlgHom k B B b) = inl (r.torsor.coaction.coact b) := by
      ext <;> simp [Φr, inlAlgHom]
    rw [hr]
    induction r.torsor.coaction.coact b using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq, inl_add]
    | tmul p q => ext <;> simp [F₁, Φl, γ, inlAlgHom]
  obtain ⟨c, hp, hc, hpa⟩ := hδ.exists_pointAlong hdR hδd (F := F₁) (G := Φl.comp g) (e := inr 1)
    (inr_mul_inr _ _ _) fun a => by
      ext <;> simp [F₁, Φl, hg, inlAlgHom, -DualNumber.inr_eq_smul_eps]
  have hbase : (Φr.comp g).comp (IsScalarTower.toAlgHom k (R ⊗[k] A) B) =
      (Φl.comp g).comp (IsScalarTower.toAlgHom k (R ⊗[k] A) B) := AlgHom.ext fun b => by
    ext <;> simp [B, Φl, Φr, hg, hδd, hinv, -DualNumber.inr_eq_smul_eps]
  have hp₂ : (algHomEquivSpec (hρ.act F₁ γ) ≫ r.point) ≫ P.proj = c ≫ firstSnd X ▷ _ := by
    rw [← r.lift_act, Category.assoc, P.act_proj, lift_fst_assoc, hp]
  have h₂ := hδ (DualNumber (B ⊗[k] H)) (hρ.act F₁ γ) (Φr.comp g) (inr 1) (inr_mul_inr _ _ _)
    (fun a => by rw [hF]; ext <;> simp [F₂, Φr, hg, inlAlgHom, -DualNumber.inr_eq_smul_eps]) c
    hp₂ (hc.trans ((algHomEquivSpec_point_proj r _).trans
      ((congrArg (algHomEquivSpec · ≫ prodChart j R) hbase.symm).trans
        (algHomEquivSpec_point_proj r _).symm)))
  have key : Φr.comp g = hρ.act (Φl.comp g) γ := eq_act_of_pointAlong γ hpa h₂ hbase
  refine LinearMap.ext fun a => ?_
  have h := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun key a)
  have hl : TrivSqZeroExt.snd ((Φr.comp g) a) = r.torsor.coaction.coact (δ a) := by
    simp [Φr, hg, -DualNumber.inr_eq_smul_eps]
  rw [hl, RightComodule.IsAlgebraCoaction.act_apply] at h
  show δ.toLinearMap.rTensor H (r.torsor.coaction.coact a) = r.torsor.coaction.coact (δ a)
  rw [h]
  induction r.torsor.coaction.coact a using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, snd_add, hp, hq]
  | tmul p q => simp [B, Φl, γ, hg, inlAlgHom, -DualNumber.inr_eq_smul_eps]

/-- **The derivation of a connection is natural** in the bundle, the parameters and the chart: for
a map of bundles commuting with the connections, given on the charts by `φ` over `φ₀`, and
derivations with `d' ∘ φ₀ = h (φ₀ ∘ d)` it is `δ' ∘ φ = h (φ ∘ δ)`. -/
theorem HasDerivation.map_eq {X' : Over (Spec (CommRingCat.of k))} [IsSeparated X'.hom]
    {A' : Type u} [CommRing A'] [Algebra k A'] {R' : Type u} [CommRing R'] [Algebra k R']
    {j' : (Spec (.of A')).asOver (Spec (.of k)) ⟶ X'}
    {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X' ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
    {C' : P'.ConnectionAlongFst} {r' : AffineRestriction P' (prodChart j' R')}
    {f : X' ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (m : MapOver f P' P)
    {g : firstOver X' ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    {w₂ : g ≫ firstSnd X ▷ _ = firstSnd X' ▷ _ ≫ f} {w₁ : g ≫ firstFst X ▷ _ = firstFst X' ▷ _ ≫ f}
    (hm : m.Commutes g w₂ w₁ C'.iso C.iso)
    (φ : r.torsor.A →ₐ[k] r'.torsor.A) (hφ : algHomEquivSpec φ ≫ r.point = r'.point ≫ m.hom)
    (φ₀ : R ⊗[k] A →ₐ[k] R' ⊗[k] A')
    (hφ₀ : ∀ b, φ (algebraMap (R ⊗[k] A) r.torsor.A b) = algebraMap _ r'.torsor.A (φ₀ b))
    (hδd : ∀ b, δ (algebraMap (R ⊗[k] A) r.torsor.A b) = algebraMap _ r.torsor.A (d b))
    {d' : Derivation k (R' ⊗[k] A') (R' ⊗[k] A')} (hd'R : ∀ s : R', d' (s ⊗ₜ 1) = 0)
    {δ' : Derivation k r'.torsor.A r'.torsor.A}
    (hδd' : ∀ b, δ' (algebraMap (R' ⊗[k] A') r'.torsor.A b) = algebraMap _ r'.torsor.A (d' b))
    (h : R' ⊗[k] A') (hd : ∀ b, d' (φ₀ b) = h * φ₀ (d b))
    (hδ : C.HasDerivation r δ) (hδ' : C'.HasDerivation r' δ') (a : r.torsor.A) :
    δ' (φ a) = algebraMap (R' ⊗[k] A') r'.torsor.A h * φ (δ a) := by
  obtain ⟨gδ, hgδ⟩ := δ.exists_algHom_dualNumber
  obtain ⟨gδ', hgδ'⟩ := δ'.exists_algHom_dualNumber
  let F' := inlAlgHom k r'.torsor.A r'.torsor.A
  let G : r.torsor.A →ₐ[k] DualNumber r'.torsor.A :=
    (DualNumber.mapAlgHom φ (algebraMap (R' ⊗[k] A') r'.torsor.A h)).comp gδ
  obtain ⟨c', hp', hc', hpa'⟩ := hδ'.exists_pointAlong hd'R hδd' (F := F') (G := gδ') (e := inr 1)
    (inr_mul_inr _ _ _) fun a => by
      rw [hgδ']; ext <;> simp [F', inlAlgHom, -DualNumber.inr_eq_smul_eps]
  have hmφ : ∀ (x : r'.torsor.A →ₐ[k] DualNumber r'.torsor.A),
      (algHomEquivSpec x ≫ r'.point) ≫ m.hom = algHomEquivSpec (x.comp φ) ≫ r.point := fun x => by
    rw [algHomEquivSpec_comp_assoc, hφ, Category.assoc]
  have hb : (gδ'.comp φ).comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) =
      G.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) := AlgHom.ext fun b => by
    ext <;> simp [G, hgδ, hgδ', hφ₀, hδd, hδd', hd, mul_comm, -DualNumber.inr_eq_smul_eps]
  have hG : gδ'.comp φ = G := by
    refine r.algHom_ext ?_ hb
    rw [← hmφ, ← hpa', pointAlong_mapOver C.iso m hm c' _ hp']
    refine (pointAlong_congr C.iso _ _ _ rfl (hmφ F')).trans ?_
    refine hδ _ (F'.comp φ) G (inr (algebraMap (R' ⊗[k] A') r'.torsor.A h)) (inr_mul_inr _ _ _)
      (fun a => by ext <;> simp [G, F', hgδ, inlAlgHom, mul_comm, -DualNumber.inr_eq_smul_eps])
      _ _ ?_
    rw [Category.assoc, w₁, reassoc_of% hc', algHomEquivSpec_point_proj r G, ← hb,
      ← algHomEquivSpec_point_proj r, ← hmφ]
    simp only [Category.assoc, m.isPullback.w]
  simpa [G, hgδ, hgδ', mul_comm, -DualNumber.inr_eq_smul_eps] using
    congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hG a)

/-- **The derivation of a connection on a chart.** -/
theorem existsUnique_chartDerivation (hdR : ∀ s : R, d (s ⊗ₜ 1) = 0) :
    ∃! δ : Derivation k r.torsor.A r.torsor.A,
      r.torsor.coaction.IsEquivariant r.torsor.coaction δ.toLinearMap ∧
        (∀ b, δ (algebraMap (R ⊗[k] A) r.torsor.A b) = algebraMap _ r.torsor.A (d b)) ∧
          C.HasDerivation r δ := by
  obtain ⟨g, c, hp, hc, hpa, hfst, hgb⟩ := exists_transport_dualNumber (C := C) (r := r) hdR
  obtain ⟨δ, ⟨hgδ, hδd⟩, -⟩ := d.exists_of_algHom_dualNumber g hfst hgb
  have hδ : C.HasDerivation r δ := hasDerivation_of_dualNumber hgδ hp hc hpa
  refine ⟨δ, ⟨hδ.isEquivariant hdR hδd, hδd, hδ⟩, fun δ' ⟨_, hδd', hδ'⟩ => ?_⟩
  obtain ⟨g', hg'⟩ := δ'.exists_algHom_dualNumber
  have hb : g'.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) =
      g.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) := AlgHom.ext fun b => by
    simp [hg', hgδ, hδd, hδd']
  obtain ⟨c', hp', hc', hpa'⟩ := hδ'.exists_pointAlong hdR hδd'
    (F := inlAlgHom k r.torsor.A r.torsor.A) (G := g') (e := inr 1) (inr_mul_inr _ _ _) fun a => by
      rw [hg']; ext <;> simp [inlAlgHom, -DualNumber.inr_eq_smul_eps]
  have hcc : c = c' := by
    refine firstOver_whiskerRight_hom_ext ?_ (hp.symm.trans hp')
    rw [hc, hc', algHomEquivSpec_point_proj, algHomEquivSpec_point_proj, hb]
  subst hcc
  have hgg : g' = g := eq_of_pointAlong hpa hpa' hb
  exact Derivation.ext fun a => by
    simpa [hg', hgδ, -DualNumber.inr_eq_smul_eps] using congrArg TrivSqZeroExt.snd
      (DFunLike.congr_fun hgg a)

end ConnectionAlongFst

end SchemeTorsor

end SatakeTheory.RankOne.AlgebraicGeometry

end
