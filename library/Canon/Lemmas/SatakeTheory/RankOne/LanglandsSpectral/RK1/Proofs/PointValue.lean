import Canon.ClassicalLanglands.Picard.Rigidified
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Proofs.TorsorEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors

/-!
# The value of a bundle with connection at a rational point

The classical point of a rational point `p` of a smooth curve `X` lifts to `p` itself, so the
torsor there of a bundle with connection over `R` is its fibre along `Spec R ⟶ X × Spec R`.  A
point of the bundle over this section is the same as a map to the torsor from the trivial one, and
maps of bundles carry the one to the other.

## Main definitions

* `LanglandsSpectral.rationalPoint p`: the classical point.
* `LanglandsSpectral.CarriesPoint`: a map from the trivial torsor carries the unit to a point.

## Main results

* `LanglandsSpectral.exists_trivialisation_of_point`, `LanglandsSpectral.exists_point`
* `LanglandsSpectral.carriesPoint_naturality`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal SatakeTheory.RankOne.LanglandsStatement
open HopfAlgebra SatakeTheory.RankOne.HopfAlgebra HopfAlgebra.AffineTorsor
  SatakeTheory.RankOne.HopfAlgebra.AffineTorsor WithConv
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The classical point of a rational point. -/
abbrev rationalPoint : ReductionPoint X :=
  ⟨⟨CommAlgCat.of k k, inferInstanceAs (Algebra.FiniteType k k)⟩, Over.mkIdTerminal.from _ ≫ p⟩

/-- The ground field is its own reduction. -/
instance isIso_toReduction_ground :
    IsIso ((CommAlgCat.toReduction k).app (CommAlgCat.of k k)) := by
  have h : Function.Bijective ((CommAlgCat.toReduction k).app (CommAlgCat.of k k)).hom :=
    ⟨fun a b hab => sub_eq_zero.1 (nilradical_eq_zero k ▸
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := nilradical k) a b).1 hab :
        a - b ∈ (0 : Ideal k)), Ideal.Quotient.mk_surjective⟩
  exact (CommAlgCat.isoMk (AlgEquiv.ofBijective _ h)).isIso_hom

/-- **The lift of the classical point is the rational point.** -/
theorem pointLift_rationalPoint :
    pointLift (rationalPoint p) = Over.mkIdTerminal.from _ ≫ p := by
  have : IsIso (ReductionPoint.reductionInclusion (CommAlgCat.of k k)) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map _))
  refine (cancel_epi (ReductionPoint.reductionInclusion (CommAlgCat.of k k))).1 ?_
  refine (reductionInclusion_pointLift (rationalPoint p)).trans ?_
  exact (congrArg (· ≫ p) (Over.mkIdTerminal.hom_ext _ _)).trans (Category.assoc _ _ _)

variable (R : CommAlgCat.{u} k)

/-- The map from the parameters to their tensor product with the ground field. -/
abbrev groundInclusion : R →ₐ[k] R ⊗[k] k :=
  Algebra.TensorProduct.includeLeft

/-- The lift with parameters is the section along the point. -/
theorem parameterLift_rationalPoint :
    parameterLift (rationalPoint p) R =
      algHomEquivSpec (groundInclusion R) ≫ sectionAlong p (parameters R) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [parameterLift, lift_fst, sectionAlong, Category.assoc, lift_fst, pointLift_rationalPoint,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ p) (Over.mkIdTerminal.hom_ext _ _)
  · rw [parameterLift, lift_snd, sectionAlong, Category.assoc, lift_snd, Category.comp_id]

/-- The lifts are natural in the parameters. -/
theorem parameterLift_rationalPoint_map {R' : CommAlgCat.{u} k} (g : R ⟶ R') :
    parameterLift (rationalPoint p) R' ≫ X ◁ algHomEquivSpec g.hom =
      algHomEquivSpec (Algebra.TensorProduct.map g.hom (AlgHom.id k k)) ≫
        parameterLift (rationalPoint p) R := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, whiskerLeft_fst, parameterLift, parameterLift]
    refine (lift_fst _ _).trans (Eq.symm ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_))
    rw [← algHomEquivSpec_comp_assoc, Algebra.TensorProduct.map_comp_includeRight,
      algHomEquivSpec_comp_assoc, algHomEquivSpec_id]
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  · rw [Category.assoc, Category.assoc, whiskerLeft_snd, parameterLift, parameterLift]
    refine (lift_snd_assoc _ _ _).trans (Eq.symm ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_))
    rw [← algHomEquivSpec_comp, Algebra.TensorProduct.map_comp_includeLeft, algHomEquivSpec_comp]

/-- The inclusion has an inverse. -/
theorem bijective_groundInclusion : Function.Bijective (groundInclusion R) := by
  refine ⟨Function.LeftInverse.injective (g := Algebra.TensorProduct.rid k k R)
    fun r => by simp [groundInclusion], fun x => ⟨Algebra.TensorProduct.rid k k R x, ?_⟩⟩
  exact (Algebra.TensorProduct.rid k k R).injective (by simp [groundInclusion])

/-- The spectrum of the inclusion is an isomorphism. -/
theorem isIso_groundInclusion : IsIso (algHomEquivSpec (groundInclusion R)) := by
  let e := AlgEquiv.ofBijective _ (bijective_groundInclusion R)
  exact ⟨algHomEquivSpec e.symm.toAlgHom,
    by rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
       exact congrArg _ (AlgHom.ext e.apply_symm_apply),
    by rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
       exact congrArg _ (AlgHom.ext e.symm_apply_apply)⟩

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- Maps out of a restriction agree when they agree on the base and at the point. -/
theorem restriction_algHom_ext {Y : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {S : Type u} [CommRing S] [Algebra k S] {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}
    (r : SchemeTorsor.AffineRestriction P j) {T : Type u} [CommRing T] [Algebra k T]
    {χ χ' : r.torsor.A →ₐ[k] T}
    (hb : χ.comp (IsScalarTower.toAlgHom k S r.torsor.A) =
      χ'.comp (IsScalarTower.toAlgHom k S r.torsor.A))
    (hp : algHomEquivSpec χ ≫ r.point = algHomEquivSpec χ' ≫ r.point) : χ = χ' := by
  refine algHomEquivSpec.injective ((cancel_mono r.iso.inv).1 ?_)
  refine (P.isPullback_pullbackFst j).hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans (hp.trans (Category.assoc _ _ _).symm)
  · rw [Category.assoc, Category.assoc, r.isModel.inv_proj, ← algHomEquivSpec_comp,
      ← algHomEquivSpec_comp, hb]

variable (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))

/-- The torsor of a bundle at the rational point. -/
abbrev rationalRestriction :=
  pointRestriction A (rationalPoint p)

/-- A map from the trivial torsor carries the unit to the point `σ`. -/
def CarriesPoint
    (e : Hom (groundInclusion A.toBunPoint.algebra) (AffineTorsor.trivial k H A.toBunPoint.algebra)
      (rationalRestriction p A).torsor)
    (σ : parameters A.toBunPoint.algebra ⟶ A.toBunPoint.torsor.tot) : Prop :=
  ∃ s : (rationalRestriction p A).torsor.A →ₐ[k] A.toBunPoint.algebra ⊗[k] k,
    (∀ b, s (algebraMap _ _ b) = b) ∧
      toConv (s.comp (e.toAlgHom.comp (trivialisation k H A.toBunPoint.algebra).toAlgHom)) =
        (1 : WithConv (H →ₐ[k] A.toBunPoint.algebra ⊗[k] k)) ∧
      algHomEquivSpec s ≫ (rationalRestriction p A).point =
        algHomEquivSpec (groundInclusion A.toBunPoint.algebra) ≫ σ

/-- **A point over the section gives a map from the trivial torsor.** -/
theorem exists_trivialisation_of_point
    {σ : parameters A.toBunPoint.algebra ⟶ A.toBunPoint.torsor.tot}
    (hσ : σ ≫ A.toBunPoint.torsor.proj = sectionAlong p (parameters A.toBunPoint.algebra)) :
    ∃ e, CarriesPoint p A e σ := by
  let r := rationalRestriction p A
  let B := pointValues (rationalPoint p) A.toBunPoint.algebra
  let ρ := algHomEquivSpec (groundInclusion A.toBunPoint.algebra)
  have hρ : (ρ ≫ σ) ≫ A.toBunPoint.torsor.proj =
      𝟙 _ ≫ parameterLift (rationalPoint p) A.toBunPoint.algebra := by
    rw [Category.assoc, hσ, Category.id_comp, parameterLift_rationalPoint]
    rfl
  let σ₀ := (A.toBunPoint.torsor.isPullback_pullbackFst _).lift (ρ ≫ σ) (𝟙 _) hρ
  obtain ⟨s, hs⟩ := algHomEquivSpec.surjective (σ₀ ≫ r.iso.hom)
  have hproj : algHomEquivSpec s ≫ algHomEquivSpec (IsScalarTower.toAlgHom k B r.torsor.A) =
      𝟙 _ := by
    rw [← r.isModel.inv_proj, hs, Category.assoc, Iso.hom_inv_id_assoc]
    exact IsPullback.lift_snd _ _ _ _
  have hsb : ∀ b, s (algebraMap B r.torsor.A b) = b := fun b =>
    DFunLike.congr_fun (algHomEquivSpec.injective
      ((algHomEquivSpec_comp _ _).trans (hproj.trans algHomEquivSpec_id.symm)) :
        s.comp (IsScalarTower.toAlgHom k B r.torsor.A) = AlgHom.id k B) b
  have hpt : algHomEquivSpec s ≫ r.point = ρ ≫ σ := by
    change algHomEquivSpec s ≫ r.iso.inv ≫ _ = _
    rw [hs, Category.assoc, Iso.hom_inv_id_assoc]
    exact IsPullback.lift_fst _ _ _ _
  obtain ⟨φ, hφ⟩ := exists_hom_unit_of_section r.torsor
    ({ s with commutes' := hsb } : r.torsor.A →ₐ[B] B)
  obtain ⟨e, he⟩ := exists_hom_trivial (groundInclusion A.toBunPoint.algebra) φ
  refine ⟨e, s, hsb, ?_, hpt⟩
  rw [show e.toAlgHom.comp (trivialisation k H A.toBunPoint.algebra).toAlgHom = φ.toAlgHom from
    congrArg AffineTorsor.Hom.toAlgHom he]
  have h := congrArg (fun z => toConv (s.comp z)) hφ
  simp only [AlgHom.comp_id, r.torsor.isAlgebraCoaction.comp_act] at h
  have hx : s.comp (r.torsor.baseMap.comp s) = s :=
    AlgHom.ext fun a => hsb (s a)
  exact (r.torsor.isTorsor.existsUnique_act_eq s s (fun _ => rfl)).unique
    (by
      refine Eq.trans ?_ (WithConv.toConv_injective h)
      exact (congrArg (r.torsor.isAlgebraCoaction.act · _) hx).symm)
    (r.torsor.isAlgebraCoaction.act_one s)

/-- **A map from the trivial torsor gives a point over the section.** -/
theorem exists_point
    (e : Hom (groundInclusion A.toBunPoint.algebra) (AffineTorsor.trivial k H A.toBunPoint.algebra)
      (rationalRestriction p A).torsor) :
    ∃ σ, σ ≫ A.toBunPoint.torsor.proj = sectionAlong p (parameters A.toBunPoint.algebra) ∧
      CarriesPoint p A e σ := by
  let r := rationalRestriction p A
  obtain ⟨s, ⟨hs, hsb⟩, -⟩ := (e.mapTrivialisation (trivialisation k H _)).existsUnique_algHom
    ((1 : WithConv (H →ₐ[k] A.toBunPoint.algebra ⊗[k] k)).ofConv) (AlgHom.id k _) fun c =>
      ((1 : WithConv (H →ₐ[k] A.toBunPoint.algebra ⊗[k] k)).ofConv.commutes c).trans
        ((AlgHom.id k (A.toBunPoint.algebra ⊗[k] k)).commutes c).symm
  have := isIso_groundInclusion A.toBunPoint.algebra
  let ρ := algHomEquivSpec (groundInclusion A.toBunPoint.algebra)
  refine ⟨inv ρ ≫ algHomEquivSpec s ≫ r.point, ?_, s, DFunLike.congr_fun hsb,
    WithConv.ofConv_injective hs, (IsIso.hom_inv_id_assoc ρ _).symm⟩
  refine ((Category.assoc _ _ _).trans (congrArg (inv ρ ≫ ·) ?_)).trans
    ((congrArg (inv ρ ≫ ·) (parameterLift_rationalPoint p _)).trans (IsIso.inv_hom_id_assoc ρ _))
  exact (Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec s ≫ ·) r.point_proj).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((algHomEquivSpec_comp _ _).symm.trans
      ((congrArg algHomEquivSpec hsb).trans algHomEquivSpec_id))).trans (Category.id_comp _))))

variable [CharZero k] {A} {A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- At the rational point the transported map of a map of bundles is that of the bundles. -/
theorem transportedMap_rationalPoint (m : A ⟶ A') :
    algHomEquivSpec (transportedMap m (𝟙 (rationalPoint p))).toAlgHom ≫
        (rationalRestriction p A).point =
      (rationalRestriction p A').point ≫ m.toBunHom.torsor.hom := by
  let r := rationalRestriction p A
  let r' := rationalRestriction p A'
  have hj := parameterLift_rationalPoint_map p _ m.toBunHom.map
  have h := isParameterClose_point
    (m := m.toBunHom.torsor) (isParameterClose_parameterLift _ _ (𝟙 (rationalPoint p))) r'
  refine (isTransported_transportedMap m (𝟙 (rationalPoint p)) h).trans ?_
  refine ((connectionTransport A).map_congr rfl ?_ (h' := .refl _)).trans
    ((connectionTransport A).map_self _ _)
  refine Eq.symm ?_
  refine ((Category.assoc _ _ _).trans
    (congrArg (r'.point ≫ ·) m.toBunHom.torsor.isPullback.w)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) r'.point_proj)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hj)

/-- **Maps of bundles carrying points carry the maps from the trivial torsors.** -/
theorem carriesPoint_naturality (m : A ⟶ A')
    {σ : parameters A.toBunPoint.algebra ⟶ A.toBunPoint.torsor.tot}
    {σ' : parameters A'.toBunPoint.algebra ⟶ A'.toBunPoint.torsor.tot}
    (hm : σ' ≫ m.toBunHom.torsor.hom =
      (algSpec (CommRingCat.of k)).map m.toBunHom.map.op ≫ σ)
    {e : Hom (groundInclusion A.toBunPoint.algebra) (AffineTorsor.trivial k H A.toBunPoint.algebra)
      (rationalRestriction p A).torsor}
    (he : CarriesPoint p A e σ)
    {e' : Hom (groundInclusion A'.toBunPoint.algebra)
       (AffineTorsor.trivial k H A'.toBunPoint.algebra)
      (rationalRestriction p A').torsor}
    (he' : CarriesPoint p A' e' σ') :
    (transportedMap m (𝟙 (rationalPoint p))).toAlgHom.comp e.toAlgHom =
      e'.toAlgHom.comp ((trivialTorsorsFunctor k H).map m.toBunHom.map).map.toAlgHom := by
  obtain ⟨s, hsb, hse, hsp⟩ := he
  obtain ⟨s', hsb', hse', hsp'⟩ := he'
  let r := rationalRestriction p A
  let r' := rationalRestriction p A'
  let φm := transportedMap m (𝟙 (rationalPoint p))
  let ψ := Algebra.TensorProduct.map m.toBunHom.map.hom
    (𝟙 (rationalPoint p) : rationalPoint p ⟶ rationalPoint p).1.hom.hom
  have hψ : ψ.comp (groundInclusion A.toBunPoint.algebra) =
      (groundInclusion A'.toBunPoint.algebra).comp m.toBunHom.map.hom :=
    Algebra.TensorProduct.map_comp_includeLeft _ _
  -- the sections correspond
  have hs : s'.comp φm.toAlgHom = ψ.comp s := by
    refine restriction_algHom_ext r (AlgHom.ext fun b => ?_) ?_
    · show s' (φm.toAlgHom (algebraMap _ _ b)) = ψ (s (algebraMap _ _ b))
      rw [φm.map_algebraMap, hsb', hsb]
    · refine (algHomEquivSpec_comp_assoc _ _ _).trans ((congrArg (algHomEquivSpec s' ≫ ·)
        (transportedMap_rationalPoint p m)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.toBunHom.torsor.hom) hsp')).trans
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hm)).trans (Eq.trans ?_
          ((algHomEquivSpec_comp_assoc _ _ _).trans
            (congrArg (algHomEquivSpec ψ ≫ ·) hsp)).symm))
      exact (algHomEquivSpec_comp_assoc _ _ _).symm.trans
        ((congrArg (algHomEquivSpec · ≫ σ) hψ.symm).trans (algHomEquivSpec_comp_assoc _ _ _))
  let g := (trivialTorsorsFunctor k H).map m.toBunHom.map
  let l : Hom ((groundInclusion A'.toBunPoint.algebra).comp m.toBunHom.map.hom)
      (AffineTorsor.trivial k H A.toBunPoint.algebra) r'.torsor :=
    φm.comp e fun b => DFunLike.congr_fun hψ.symm b
  let l' : Hom ((groundInclusion A'.toBunPoint.algebra).comp m.toBunHom.map.hom)
      (AffineTorsor.trivial k H A.toBunPoint.algebra) r'.torsor :=
    e'.comp g.map fun _ => rfl
  suffices h : l.mapTrivialisation (trivialisation k H _) =
      l'.mapTrivialisation (trivialisation k H _) from
    congrArg AffineTorsor.Hom.toAlgHom (hom_trivial_ext h)
  have hg : g.map.toAlgHom.comp (trivialisation k H A.toBunPoint.algebra).toAlgHom =
      (trivialisation k H A'.toBunPoint.algebra).toAlgHom := by
    refine (congrArg AffineTorsor.Hom.toAlgHom (classifyingTrivialMap_spec k H
      ((trivialPointsFunctor k H).map m.toBunHom.map))).trans ?_
    show (translateLeft (1 : Points k H _)⁻¹ _).toAlgHom = _
    rw [inv_one, translateLeft_one]
    rfl
  obtain ⟨γ, hγ, -⟩ := existsUnique_translateLeft_eq (l.mapTrivialisation (trivialisation k H _))
    (l'.mapTrivialisation (trivialisation k H _))
  have hsl : toConv (s'.comp (l.mapTrivialisation (trivialisation k H _)).toAlgHom) =
      (1 : WithConv (H →ₐ[k] A'.toBunPoint.algebra ⊗[k] k)) := by
    show toConv (s'.comp ((φm.toAlgHom.comp e.toAlgHom).comp _)) = _
    rw [AlgHom.comp_assoc, ← AlgHom.comp_assoc s', hs, AlgHom.comp_assoc]
    refine WithConv.ofConv_injective (AlgHom.ext fun x => ?_)
    refine (congrArg ψ (DFunLike.congr_fun (congrArg WithConv.ofConv hse) x)).trans ?_
    simp [AlgHom.convOne_apply]
    exact congrArg (fun z => z ⊗ₜ[k] (1 : k)) (AlgHom.commutes m.toBunHom.map.hom _)
  have hsl' : toConv (s'.comp (l'.mapTrivialisation (trivialisation k H _)).toAlgHom) =
      (1 : WithConv (H →ₐ[k] A'.toBunPoint.algebra ⊗[k] k)) := by
    show toConv (s'.comp (e'.toAlgHom.comp (g.map.toAlgHom.comp
      (trivialisation k H A.toBunPoint.algebra).toAlgHom))) = _
    rw [hg]
    exact hse'
  suffices hγ1 : γ = 1 by rw [← hγ, hγ1, translateLeft_one]
  have h1 := congrArg (fun z => HopfAlgebra.pointsMap k H s' (homPoint z)) hγ
  simp only [homPoint_translateLeft, map_mul] at h1
  have e₀ : ∀ z : Hom (Algebra.ofId k _) (unit k H) r'.torsor,
      toConv (s'.comp z.toAlgHom) = (1 : WithConv (H →ₐ[k] A'.toBunPoint.algebra ⊗[k] k)) →
        HopfAlgebra.pointsMap k H s' (homPoint z) = 1 := fun z hz => Units.ext hz
  rw [e₀ _ hsl, e₀ _ hsl', mul_one, pointsMap_pointsMap_apply,
    show s'.comp r'.torsor.baseMap = AlgHom.id k _ from AlgHom.ext hsb'] at h1
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x =>
    DFunLike.congr_fun (congrArg WithConv.ofConv (congrArg Units.val h1)) x))

end SatakeTheory.RankOne.LanglandsSpectral
