import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.TransportedTorsors

/-!
# Trivialisations of restrictions and points of a torsor

A trivialisation of the restriction of a torsor to an affine scheme is the same as a point of the
torsor over it; translating the trivialisation by `g` moves the point by `g⁻¹`, and maps of
restrictions carry points as they carry trivialisations.

## Main definitions

* `LanglandsSpectral.trivialisationPoint`: the point.

## Main results

* `LanglandsSpectral.trivialisationPoint_translateLeft`.
* `LanglandsSpectral.exists_trivialisationPoint_eq`.
* `LanglandsSpectral.map_trivialisationPoint`: transports carry them to transports.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HopfAlgebra
  SatakeTheory.RankOne.HopfAlgebra WithConv
open AlgebraicGeometry
open scoped MonObj

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne
open _root_.HopfAlgebra.AffineTorsor SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

variable {k H S S' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing S] [Algebra k S]
  [CommRing S'] [Algebra k S'] {U : AffineTorsor k H S} {U' : AffineTorsor k H S'}

/-- Acting on a point of the group by the regular coaction is multiplication. -/
theorem act_regular (x : H →ₐ[k] S) (g : WithConv (H →ₐ[k] S)) :
    (isAlgebraCoaction_regular k H).act x g = (toConv x * g).ofConv := by
  refine AlgHom.ext fun h => ?_
  rw [RightComodule.IsAlgebraCoaction.act_apply, AlgHom.convMul_apply]
  change Algebra.TensorProduct.lift x g.ofConv _ (Coalgebra.comul h) = _
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul a b => simp

/-- The section of a trivialised torsor that the trivialisation carries to the identity. -/
def trivialSection (φ : Hom (Algebra.ofId k S) (unit k H) U) : U.A →ₐ[k] S :=
  (φ.existsUnique_algHom ((1 : WithConv (H →ₐ[k] S)).ofConv) (AlgHom.id k S) fun c =>
    ((1 : WithConv (H →ₐ[k] S)).ofConv.commutes c).trans
      ((AlgHom.id k S).commutes c).symm).exists.choose

/-- It carries the trivialisation to the identity. -/
theorem trivialSection_comp (φ : Hom (Algebra.ofId k S) (unit k H) U) :
    (trivialSection φ).comp φ.toAlgHom = (1 : WithConv (H →ₐ[k] S)).ofConv :=
  (φ.existsUnique_algHom ((1 : WithConv (H →ₐ[k] S)).ofConv) (AlgHom.id k S) fun c =>
    ((1 : WithConv (H →ₐ[k] S)).ofConv.commutes c).trans
      ((AlgHom.id k S).commutes c).symm).exists.choose_spec.1

/-- It is a section. -/
theorem trivialSection_algebraMap (φ : Hom (Algebra.ofId k S) (unit k H) U) (b : S) :
    trivialSection φ (algebraMap S U.A b) = b :=
  DFunLike.congr_fun (φ.existsUnique_algHom ((1 : WithConv (H →ₐ[k] S)).ofConv) (AlgHom.id k S)
    fun c => ((1 : WithConv (H →ₐ[k] S)).ofConv.commutes c).trans
      ((AlgHom.id k S).commutes c).symm).exists.choose_spec.2 b

/-- The section is the only one carrying the trivialisation to the identity. -/
theorem eq_trivialSection {φ : Hom (Algebra.ofId k S) (unit k H) U} {s : U.A →ₐ[k] S}
    (h : s.comp φ.toAlgHom = (1 : WithConv (H →ₐ[k] S)).ofConv)
    (hs : ∀ b, s (algebraMap S U.A b) = b) : s = trivialSection φ :=
  φ.algHom_ext (fun x => (DFunLike.congr_fun h x).trans
    (DFunLike.congr_fun (trivialSection_comp φ) x).symm)
    fun b => (hs b).trans (trivialSection_algebraMap φ b).symm

/-- Translation moves the section by the inverse. -/
theorem trivialSection_translateLeft (g : Points k H S)
    (φ : Hom (Algebra.ofId k S) (unit k H) U) :
    trivialSection (translateLeft g φ) =
      U.isAlgebraCoaction.act (trivialSection φ) ((g⁻¹ : Points k H S) : WithConv (H →ₐ[k] S)) := by
  let y : Points k H S := g⁻¹
  let x := U.isAlgebraCoaction.act (trivialSection φ) (y : WithConv (H →ₐ[k] S))
  have hx : ∀ b, x (algebraMap S U.A b) = b := fun b =>
    (RightComodule.IsAlgebraCoaction.act_algebraMap _ U.isTorsor.isInvariantOver _ _ b).trans
      (trivialSection_algebraMap φ b)
  have hφ : toConv (x.comp φ.toAlgHom) = (y : WithConv (H →ₐ[k] S)) := by
    rw [RightComodule.IsAlgebraCoaction.act_comp_of_isEquivariant (isAlgebraCoaction_regular k H)
      U.isAlgebraCoaction φ.isEquivariant, act_regular, trivialSection_comp, toConv_ofConv,
      toConv_ofConv, one_mul]
  refine (eq_trivialSection ?_ hx).symm
  have hb : pointsMap k H x (pointsMap k H U.baseMap g) = g := by
    rw [pointsMap_pointsMap_apply]
    exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => hx _))
  have hp : pointsMap k H x (homPoint φ) = y := by
    rw [pointsMap_ofAlgHom]
    exact Units.ext hφ
  have h : pointsMap k H x (homPoint (translateLeft g φ)) = 1 := by
    rw [homPoint_translateLeft, map_mul, hb, hp]
    exact mul_inv_cancel g
  rw [pointsMap_ofAlgHom] at h
  exact congrArg (fun u : Points k H S => (u : WithConv (H →ₐ[k] S)).ofConv) h

/-- A map of torsors carries sections as it carries trivialisations. -/
theorem trivialSection_mapTrivialisation {χ : S →ₐ[k] S'} (e : Hom χ U U')
    (φ : Hom (Algebra.ofId k S) (unit k H) U) :
    (trivialSection (e.mapTrivialisation φ)).comp e.toAlgHom = χ.comp (trivialSection φ) := by
  refine φ.algHom_ext (fun h => ?_) fun b => ?_
  · refine (DFunLike.congr_fun (trivialSection_comp (e.mapTrivialisation φ)) h).trans ?_
    refine Eq.trans ?_ (congrArg χ (DFunLike.congr_fun (trivialSection_comp φ) h)).symm
    simp [AlgHom.convOne_apply]
  · refine (congrArg (trivialSection (e.mapTrivialisation φ)) (e.map_algebraMap b)).trans ?_
    exact (trivialSection_algebraMap _ _).trans (congrArg χ (trivialSection_algebraMap φ b).symm)

end SatakeTheory.RankOne.LanglandsSpectral

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne
open SchemeTorsor SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor
  SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.AffineRestriction
open _root_.HopfAlgebra.AffineTorsor SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {S : Type u} [CommRing S] [Algebra k S] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} (r : AffineRestriction P j)

/-- The point of the torsor of a trivialisation of a restriction. -/
def trivialisationPoint (φ : AffineTorsor.Hom (Algebra.ofId k S) (unit k H) r.torsor) :
    (Spec (.of S)).asOver (Spec (.of k)) ⟶ P.tot :=
  algHomEquivSpec (trivialSection φ) ≫ r.point

/-- It lies over the base. -/
theorem trivialisationPoint_proj (φ : AffineTorsor.Hom (Algebra.ofId k S) (unit k H) r.torsor) :
    trivialisationPoint r φ ≫ P.proj = j := by
  rw [trivialisationPoint, Category.assoc, r.point_proj, ← algHomEquivSpec_comp_assoc]
  rw [show (trivialSection φ).comp (IsScalarTower.toAlgHom k S r.torsor.A) = AlgHom.id k S from
    AlgHom.ext (trivialSection_algebraMap φ), algHomEquivSpec_id, Category.id_comp]

/-- The point of the group of an element. -/
def groupPoint (g : Points k H S) :
    (Spec (.of S)).asOver (Spec (.of k)) ⟶ (Spec (.of H)).asOver (Spec (.of k)) :=
  algHomEquivSpec (g : WithConv (H →ₐ[k] S)).ofConv

/-- It is multiplicative. -/
theorem groupPoint_mul (g h : Points k H S) :
    groupPoint (g * h) = groupPoint g * groupPoint h :=
  algHomEquivSpec_mul _ _

/-- **Translation moves the point by the inverse.** -/
theorem trivialisationPoint_translateLeft (g : Points k H S)
    (φ : AffineTorsor.Hom (Algebra.ofId k S) (unit k H) r.torsor) :
    trivialisationPoint r (translateLeft g φ) =
      lift (trivialisationPoint r φ) (groupPoint g⁻¹) ≫ P.act := by
  rw [trivialisationPoint, trivialisationPoint, trivialSection_translateLeft, point,
    ← Category.assoc (algHomEquivSpec _) r.iso.inv, ← r.isModel.lift_act, Category.assoc,
    act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
  rfl

/-- **Every point over the base is that of a trivialisation.** -/
theorem exists_trivialisationPoint_eq (p : (Spec (.of S)).asOver (Spec (.of k)) ⟶ P.tot)
    (hp : p ≫ P.proj = j) : ∃ φ, trivialisationPoint r φ = p := by
  let w := (P.isPullback_pullbackFst j).lift p (𝟙 _) (by rw [hp, Category.id_comp])
  let s := algHomEquivSpec.symm (w ≫ r.iso.hom)
  have hsp : algHomEquivSpec s ≫ r.point = p := by
    rw [Equiv.apply_symm_apply, point, Category.assoc, Iso.hom_inv_id_assoc]
    exact IsPullback.lift_fst _ _ _ _
  have hs : ∀ b, s (algebraMap S r.torsor.A b) = b := by
    refine DFunLike.congr_fun (f := s.comp (IsScalarTower.toAlgHom k S r.torsor.A))
      (g := AlgHom.id k S) (algHomEquivSpec.injective ?_)
    rw [algHomEquivSpec_comp, ← r.isModel.inv_proj, Equiv.apply_symm_apply, Category.assoc,
      Iso.hom_inv_id_assoc, algHomEquivSpec_id]
    exact IsPullback.lift_snd _ _ _ _
  obtain ⟨φ, hφ⟩ := exists_hom_unit_of_section r.torsor { s with commutes' := hs }
  refine ⟨φ, ?_⟩
  have h := congrArg s.comp hφ
  rw [RightComodule.IsAlgebraCoaction.comp_act, AlgHom.comp_id] at h
  have hsx : s.comp (r.torsor.baseMap.comp s) = s := AlgHom.ext fun a => hs (s a)
  change r.torsor.isAlgebraCoaction.act (s.comp (r.torsor.baseMap.comp s)) _ = _ at h
  rw [hsx] at h
  have h₁ := (r.torsor.isTorsor.existsUnique_act_eq s s fun _ => rfl).unique h
    (RightComodule.IsAlgebraCoaction.act_one _ s)
  rw [trivialisationPoint, ← eq_trivialSection (φ := φ) ?_ hs, hsp]
  exact congrArg WithConv.ofConv h₁

/-- **Trivialisations with one point are equal.** -/
theorem trivialisationPoint_injective :
    Function.Injective (trivialisationPoint r) := by
  intro φ φ' h
  obtain ⟨g, rfl, -⟩ := existsUnique_translateLeft_eq φ φ'
  rw [trivialisationPoint_translateLeft] at h
  have e := (P.existsUnique_act _ _ rfl).unique h.symm (P.action.act_one_point _)
  rw [← algHomEquivSpec_one, groupPoint] at e
  have hg : (g⁻¹ : Points k H S) = 1 :=
    Units.ext (WithConv.ofConv_injective (algHomEquivSpec.injective e))
  rw [inv_eq_one.1 hg, translateLeft_one]

end SatakeTheory.RankOne.LanglandsSpectral

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne
open _root_.DeRhamCrystal SatakeTheory.RankOne.DeRhamCrystal
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {Rel : ∀ (T : Type u) [CommRing T] [Algebra k T],
    ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) → Prop}
  {τ : Transport P.proj Rel} {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S']
  [Algebra k S'] {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}
  {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y} {ψ : S →ₐ[k] S'}

/-- **A transport map carries the points of trivialisations to their transports.** -/
theorem map_trivialisationPoint
    (hRel : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] {a b}
      (χ : T →ₐ[k] T'), Rel T a b → Rel T' (algHomEquivSpec χ ≫ a) (algHomEquivSpec χ ≫ b))
    (hc : Rel S' j' (algHomEquivSpec ψ ≫ j)) {r : AffineRestriction P j}
    {r' : AffineRestriction P j'} {e : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor}
    (he : IsTransportHom τ r r' e)
    (φ : HopfAlgebra.AffineTorsor.Hom (Algebra.ofId k S) (HopfAlgebra.AffineTorsor.unit k H)
      r.torsor)
    (h : Rel S' (trivialisationPoint r' (e.mapTrivialisation φ) ≫ P.proj)
      (algHomEquivSpec ψ ≫ j)) :
    algHomEquivSpec ψ ≫ trivialisationPoint r φ =
      τ.map (trivialisationPoint r' (e.mapTrivialisation φ)) (algHomEquivSpec ψ ≫ j) h := by
  let s := trivialSection (e.mapTrivialisation φ)
  have h₁ := rel_point hRel hc r'
  have e₁ : algHomEquivSpec s ≫ algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫
      algHomEquivSpec ψ ≫ j = algHomEquivSpec ψ ≫ j := by
    rw [← algHomEquivSpec_comp_assoc,
      show s.comp (IsScalarTower.toAlgHom k S' r'.torsor.A) = AlgHom.id k S' from
        AlgHom.ext (trivialSection_algebraMap _),
      algHomEquivSpec_id, Category.id_comp]
  rw [trivialisationPoint, ← algHomEquivSpec_comp_assoc,
    ← trivialSection_mapTrivialisation e φ, algHomEquivSpec_comp_assoc,
    he h₁, τ.comp_map _ _ _ h₁ (by simpa only [Category.assoc] using hRel s h₁)]
  exact τ.map_congr rfl e₁

end SatakeTheory.RankOne.LanglandsSpectral

end
