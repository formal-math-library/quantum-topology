import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcPoints
import Canon.Lemmas.SatakeTheory.CasselmanShalika.JetOrbits
import Canon.Lemmas.SatakeTheory.CasselmanShalika.LoopRestriction

/-!
# Coefficients at cocharacters that are not dominant

The lattices of the loops `t^(-l - κ) n t^l`, for arcs `n` in the unipotent radical, carry the
inverse image of a module that is invariant under jets, and a sum of residues is a function on them.
If `κ` is negative on a simple root, then multiplication by some arcs moves the function by one that
is not constant, but it moves the lattices by arcs.  So the cohomology of the inverse image, twisted
by the exponential of the function, vanishes.

## Main results

* `HopfAlgebra.BorelTorus.exists_isDeep_arcResidue_eq`: arcs with given residues.
* `SatakeTheory.OneLabel.exists_hom_ambientAction_eq`: arcs move lattices as their jets do.
* `SatakeTheory.isZero_coefficient_of_not_isDominant`: the cohomology vanishes.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands HopfAlgebra
  ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement Opposite TensorProduct
  PositiveGradedBialgebra
open SatakeTheory.OneLabel

namespace PositiveGradedBialgebra

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] {R : Type u}
  [CommRing R] [Algebra k R]

/-- Deep arcs remain arcs when they are moved by `t^(-l)`, also if `l` is not dominant. -/
theorem CharacterAction.coeff_eq_zero_of_isDeep (T : CharacterAction k H X) {l : X →+ ℤ}
    {m : Points k H (PowerSeries R)} (hm : IsDeep T.grading l m) (a : H) {i : ℤ} (hi : i < 0) :
    HahnSeries.coeff (pointHom (T.act (loopCharacter R (-l))
      (pointsMap k H (LaurentSeries.ofPowerSeriesAlgHom k R) m)) a) i = 0 := by
  rw [T.pointHom_act_apply, Finsupp.sum, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have h := HahnSeries.coeff_mul_single_add (r := (1 : R))
    (x := HahnSeries.ofPowerSeries ℤ R (pointHom m ((AddMonoidAlgebra.coeff (T.coaction a)) x)))
    (a := i + l x) (b := -l x)
  rw [mul_one, add_neg_cancel_right, PowerSeries.coeff_coe] at h
  refine h.trans ?_
  split_ifs with h₁
  · rfl
  · exact PowerSeries.X_pow_dvd_iff.1 (hm x _ (T.coeff_coaction_mem a x)) _ (by omega)

end PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)

include hH in
/-- A cocharacter that is not dominant is negative on a simple root. -/
theorem exists_simpleRoots_lt_zero {κ : X →+ ℤ} (hκ : ¬P.IsDominant κ) :
    ∃ α ∈ P.simpleRoots, κ α < 0 := by
  classical
  have := hH.1
  obtain ⟨deg, -, hdeg, -⟩ := P.exists_isPositiveGrading_height hH
  simp only [IsDominant, not_forall, not_le] at hκ
  obtain ⟨β, hβ, hκβ⟩ := hκ
  induction hn : (deg β).toNat using Nat.strong_induction_on generalizing β with
  | _ n ih =>
    subst hn
    by_contra! h
    have key {y z : X} (hy : y ∈ P.positiveRoots) (hz : z ∈ P.positiveRoots) (e : y + z = β) :
        0 ≤ κ y := by
      by_contra! hy'
      have h₁ := (hdeg y hy).1
      have h₂ := (hdeg z hz).1
      obtain ⟨α, hα, hα'⟩ := ih (deg y).toNat (by rw [← e, map_add]; omega) y hy hy' rfl
      exact (h α hα).not_gt hα'
    refine (h β ⟨hβ, fun y hy z hz e ↦ hκβ.not_ge ?_⟩).not_gt hκβ
    rw [← e, map_add]
    exact add_nonneg (key hy hz e) (key hz hy ((add_comm _ _).trans e))

include hH in
/-- There are arcs with given residues that remain arcs when they are moved by a cocharacter that
is not dominant. -/
theorem exists_isDeep_arcResidue_eq {f : P.simpleRoots → H ⧸ P.radical}
    (hf : ∀ α, f α ∈ P.radicalGrading α.1) (hf₀ : ∀ α, f α ≠ 0) {l κ : X →+ ℤ}
    (hl : ∀ α ∈ P.simpleRoots, 0 < l α) (hκ : ¬P.IsDominant κ) : ∃ t : k, t ≠ 0 ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (c : R),
        ∃ g : Points k (H ⧸ P.radical) (PowerSeries R), IsDeep P.radicalGrading (l + κ) g ∧
          arcResidue f l g = t • c := by
  classical
  have := hH.1
  obtain ⟨α, hα, hκα⟩ := exists_simpleRoots_lt_zero hH hκ
  obtain ⟨deg, hA, hdeg, hsimple⟩ := P.exists_isPositiveGrading_height hH
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k) P.radicalGrading
  have := G.finite hA
  have hbij := P.bijOn_degree hH hA G
  have hinj : Function.Injective G.degree := fun x y h ↦ hbij.injOn trivial trivial h
  have hmin (j) : 2 ≤ deg (G.degree j) := by
    have := hdeg _ (hbij.mapsTo (Set.mem_univ j))
    omega
  have key (β : P.simpleRoots) : ∃ (j : I) (t : k), G.degree j = β.1 ∧ f β = t • G.elem j := by
    obtain ⟨j, -, hj⟩ := hbij.surjOn β.2.1
    have hi := (hsimple _ β.2.1).2 β.2
    rw [← hj] at hi
    obtain ⟨t, ht⟩ := G.exists_smul_elem_eq hA hinj (by rw [hi]; norm_num) (fun j ↦ hi ▸ hmin j)
      (hj ▸ hf β)
    exact ⟨j, t, hj, ht.symm⟩
  choose j t hj ht using key
  refine ⟨t ⟨α, hα⟩, fun h ↦ hf₀ ⟨α, hα⟩ (by rw [ht, h, zero_smul]), fun R _ _ c ↦ ?_⟩
  let g : Points k (H ⧸ P.radical) (PowerSeries R) := (G.pointsEquiv hA).symm
    (Pi.single (j ⟨α, hα⟩) (PowerSeries.monomial (l α - 1).toNat c))
  have hg (i) : G.coord g i = Pi.single (M := fun _ ↦ PowerSeries R) (j ⟨α, hα⟩)
    (PowerSeries.monomial (l α - 1).toNat c) i := congrFun (G.coord_pointsEquiv_symm hA _) i
  refine ⟨g, (G.isDeep_iff hA).2 fun i ↦ ?_, ?_⟩
  · rw [hg, Pi.single_apply]
    split_ifs with h
    · have := hl α hα
      rw [h, show G.degree _ = α from hj _, AddMonoidHom.add_apply]
      refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
      rw [PowerSeries.coeff_monomial, if_neg (by omega)]
    · exact dvd_zero _
  · rw [arcResidue_eq_finsum hf hl, finsum_eq_single _ ⟨α, hα⟩ fun β hβ ↦ ?_]
    · rw [ht, map_smul, show pointHom g (G.elem _) = _ from hg _, Pi.single_eq_same,
        LinearMap.map_smul_of_tower, PowerSeries.coeff_monomial_same]
    · rw [ht, map_smul, show pointHom g (G.elem _) = _ from hg _, Pi.single_eq_of_ne fun h ↦ hβ ?_,
        smul_zero, map_zero]
      exact Subtype.ext ((hj β).symm.trans ((congrArg _ h).trans (hj _)))

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Arcs that are deep for `l + κ` move the loops of arcs by arcs. -/
theorem exists_movedArc_mul_eq {R : CommAlgCat.{u} k} {l κ : X →+ ℤ}
    {g : Points k (H ⧸ P.radical) (PowerSeries R)}
    (hg : IsDeep P.radicalGrading (l + κ) g) : ∃ y : ArcGroup k H R,
      ∀ n, P.movedArc l κ (g * n) = ArcGroup.toLoopGroup k H R y * P.movedArc l κ n := by
  have h := inv_arcLoop_mul (P := P) (l + κ) 1 g
  rw [inv_one, one_mul] at h
  obtain ⟨y, hy⟩ : subgroupPoints P.radical
      ((CharacterAction.conjugation P.isNormalised_radical).act (loopCharacter R (-(l + κ)))
        (pointsMap k (H ⧸ P.radical) (LaurentSeries.ofPowerSeriesAlgHom k R) g)) ∈
          (ArcGroup.toLoopGroup k H R).range :=
    mem_range_toLoopGroup_of_coeff fun b i hi ↦ CharacterAction.coeff_eq_zero_of_isDeep _ hg _ hi
  refine ⟨y, fun n ↦ ?_⟩
  rw [hy, ← h]
  simp only [movedArc, arcLoop, map_mul, map_one, one_mul]
  group

end HopfAlgebra.BorelTorus

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H]
  {ρ : MatrixRealisation k H} {N : ℕ} {R : CommAlgCat.{u} k}

/-- **Arcs move the points of loops** as their jets do. -/
theorem exists_hom_ambientAction_eq {x : LoopGroup k H R} (hx : HasLevel ρ N x)
    (y : ArcGroup k H R) (hy : HasLevel ρ N (ArcGroup.toLoopGroup k H R y * x)) :
    ∃ v : (algSpec (.of k)).obj (op R) ⟶ familySource ρ (JetAlgebra k H (2 * N)) N,
      v ≫ ρ.ambientProjection N (JetAlgebra k H (2 * N)) = loopPointOver hx ∧
        v ≫ ρ.ambientAction N = loopPointOver hy := by
  obtain ⟨φ, h⟩ := exists_pointJet_eq (m := 2 * N) y
  have h₁ := familyPoint_projection (K := .of k (JetAlgebra k H (2 * N))) ρ (loopPointOver hx) φ
  have h₂ := familyPoint_ambientAction ρ φ (loopPointOver hx)
  refine ⟨familyPoint ρ N (K := .of k (JetAlgebra k H (2 * N))) (loopPointOver hx) φ, h₁,
    h₂.trans ?_⟩
  rw [← pointJet, h, act_jet_loopPointOver]
  refine Over.OverMorphism.ext
    ((windowPoint_eq_iff (hx.mul_loops_mul (DiscChange.id R) y 1) hy).2 ⟨1, ?_⟩)
  rw [map_one, mul_one, DiscChange.loops_id, mul_one]

end SatakeTheory.OneLabel

namespace SatakeTheory

section Variety

variable {k : Type u} [Field k] {R S : CommAlgCat.{u} k} [Algebra.Smooth k R] [Algebra.Smooth k S]

instance : Algebra.Smooth k (R ⊗[k] S) := .comp k R _

/-- The constants come from the point. -/
theorem algebraFunction_notMem_range {F : R} (hF : F ∉ Set.range (algebraMap k R)) :
    algebraFunction F ∉ Set.range (pullFunction (toPoint (algebraVariety R))) := by
  rintro ⟨s, hs⟩
  refine hF ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom s, ?_⟩
  refine (congrArg (fun f ↦ f.hom s) (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (algebraMap k R)))).symm.trans ?_
  exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom hs).trans
    (congrArg (fun f ↦ f.hom F) (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id)

/-- The product of affine varieties, up to an automorphism over the second factor. -/
theorem isPullback_algebraVarietyMap (e : R ⊗[k] S ≃ₐ[k] R ⊗[k] S) (he : ∀ b, e (1 ⊗ₜ b) = 1 ⊗ₜ b) :
    IsPullback (toSchemeHom (algebraVarietyMap (S := .of k (R ⊗[k] S))
        (CommAlgCat.ofHom (e.toAlgHom.comp Algebra.TensorProduct.includeLeft))))
      (toSchemeHom (algebraVarietyMap (S := .of k (R ⊗[k] S))
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[k] R ⊗[k] S))))
      (toSchemeHom (toPoint (algebraVariety R))) (toSchemeHom (toPoint (algebraVariety S))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ <|
    (CommRingCat.isPushout_tensorProduct k R S).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      e.toRingEquiv.toCommRingCatIso ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
      (CommRingCat.hom_ext (RingHom.ext fun x ↦ he x))

end Variety

section Movement

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  [P.radical.IsHopfIdeal k] {ρ : MatrixRealisation k H} {N : ℕ} {l κ : X →+ ℤ}
  {R S : CommAlgCat.{u} k}

private theorem exists_map_loopPointOver_movedArc (φ : R ⟶ S)
    {n : Points k (H ⧸ P.radical) (PowerSeries R)} (h : HasLevel ρ N (P.movedArc l κ n)) :
    ∃ h' : HasLevel ρ N (P.movedArc l κ (pointsMap k _ (PowerSeries.mapAlgHom φ.hom) n)),
      (algSpec (.of k)).map φ.op ≫ loopPointOver h = loopPointOver h' := by
  rw [← BorelTorus.pointsMap_movedArc]
  exact ⟨h.map φ.hom, Over.OverMorphism.ext (map_windowPoint h φ.hom)⟩

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (a r : R ⟶ S)
  {n : Points k (H ⧸ P.radical) (PowerSeries R)} {g : Points k (H ⧸ P.radical) (PowerSeries S)}
  (hd : IsDeep P.radicalGrading l ((pointsMap k _ (PowerSeries.mapAlgHom a.hom) n)⁻¹ *
    (g * pointsMap k _ (PowerSeries.mapAlgHom r.hom) n)))

include hH hd

/-- Multiplication by an arc adds its residue. -/
theorem arcResidue_eq_add_of_isDeep {f : P.simpleRoots → H ⧸ P.radical}
    (hf : ∀ α, f α ∈ P.radicalGrading α.1) : a (BorelTorus.arcResidue f l n) =
      r (BorelTorus.arcResidue f l n) + BorelTorus.arcResidue f l g := by
  have := hH.1
  have h := BorelTorus.arcResidue_mul hf l hH (pointsMap k _ (PowerSeries.mapAlgHom a.hom) n)
    ((pointsMap k _ (PowerSeries.mapAlgHom a.hom) n)⁻¹ *
      (g * pointsMap k _ (PowerSeries.mapAlgHom r.hom) n))
  rw [BorelTorus.arcResidue_eq_zero hf l hd, add_zero, mul_inv_cancel_left,
    BorelTorus.arcResidue_mul hf l hH, add_comm] at h
  exact (BorelTorus.map_arcResidue l a.hom n).trans (h.symm.trans
    (congrArg (· + _) (BorelTorus.map_arcResidue l r.hom n).symm))

variable (h : HasLevel ρ N (P.movedArc l κ n)) (hg : IsDeep P.radicalGrading (l + κ) g)
  (hl : P.IsDominant l)

include hg hl

/-- Multiplication by an arc that remains one moves the lattices by jets. -/
theorem exists_hom_ambientAction_eq_map :
    ∃ v : (algSpec (.of k)).obj (op S) ⟶ familySource ρ (JetAlgebra k H (2 * N)) N,
      v ≫ ρ.ambientProjection N (JetAlgebra k H (2 * N)) =
        (algSpec (.of k)).map r.op ≫ loopPointOver h ∧
      v ≫ ρ.ambientAction N = (algSpec (.of k)).map a.op ≫ loopPointOver h := by
  have := hH.1
  obtain ⟨h₁, e₁⟩ := exists_map_loopPointOver_movedArc r h
  obtain ⟨h₂, e₂⟩ := exists_map_loopPointOver_movedArc a h
  obtain ⟨y, hy⟩ := BorelTorus.exists_movedArc_mul_eq hg
  have h₃ : HasLevel ρ N (P.movedArc l κ (g * pointsMap k _ (PowerSeries.mapAlgHom r.hom) n)) := by
    have h := h₁.mul_loops_mul (DiscChange.id S) y 1
    rwa [map_one, mul_one, DiscChange.loops_id, ← hy] at h
  rw [e₁, e₂, loopPointOver_movedArc_eq hH hl hd h₂ h₃]
  obtain ⟨v, hv, hv'⟩ := exists_hom_ambientAction_eq h₁ y (hy _ ▸ h₃)
  refine ⟨v, hv, hv'.trans ?_⟩
  congr 1
  exact (hy _).symm

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

/-- Multiplication by an arc that remains one does not change the inverse images of modules that are
invariant under jets. -/
theorem nonempty_holPull_iso_of_isDeep [Algebra.Smooth k R] [Algebra.Smooth k S]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {Q : HolonomicPreservation.{w} k}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : IsHolonomicDModule M) (hinv : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M) :
    let C := (Q.holPull (X := algebraVariety R) (ObjectProperty.homMk (loopPointOver h))).obj
      (moduleComplex (ambientVariety ρ N) hM)
    Nonempty ((Q.holPull (algebraVarietyMap a)).obj C ≅
      (Q.holPull (algebraVarietyMap r)).obj C) := by
  have := hH.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.smooth k H (2 * N)
  obtain ⟨v, hr, ha⟩ := exists_hom_ambientAction_eq_map hH a r hd h hg hl
  let J : SmoothVariety k := ⟨_, smoothSeparated_familySource ρ (JetAlgebra k H (2 * N)) N⟩
  let v' : algebraVariety S ⟶ J := ObjectProperty.homMk v
  let act : J ⟶ ambientVariety ρ N := ObjectProperty.homMk (ρ.ambientAction N)
  let proj : J ⟶ ambientVariety ρ N :=
    ObjectProperty.homMk (ρ.ambientProjection N (JetAlgebra k H (2 * N)))
  let x : algebraVariety R ⟶ ambientVariety ρ N := ObjectProperty.homMk (loopPointOver h)
  obtain ⟨m, hm₁, hm₂⟩ := exists_smoothOfRelativeDimension_ambientAction (H := H) ρ N
  have : SmoothOfRelativeDimension m (toSchemeHom act) := hm₁
  have : SmoothOfRelativeDimension m (toSchemeHom proj) := hm₂
  obtain ⟨q⟩ := nonempty_holPull_iso_of_isInvariantAlong Q act proj m hM hinv
  obtain ⟨g₁⟩ := Q.nonempty_holPullComp v' act
  obtain ⟨g₂⟩ := Q.nonempty_holPullComp v' proj
  rw [show v' ≫ act = algebraVarietyMap a ≫ x from ObjectProperty.hom_ext _ ha] at g₁
  rw [show v' ≫ proj = algebraVarietyMap r ≫ x from ObjectProperty.hom_ext _ hr] at g₂
  obtain ⟨g₃⟩ := Q.nonempty_holPullComp (algebraVarietyMap a) x
  obtain ⟨g₄⟩ := Q.nonempty_holPullComp (algebraVarietyMap r) x
  exact ⟨(g₃ ≪≫ g₁.symm).app _ ≪≫ (Q.holPull v').mapIso q ≪≫ (g₂ ≪≫ g₄.symm).app _⟩

end Movement

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} {N : ℕ} {l κ : X →+ ℤ}
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (E : ExponentialTwists Q) {m : ℕ}
  {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}
  (hu : IsUniversalArc P.radicalGrading l u) {f : P.simpleRoots → H ⧸ P.radical}
  (hf : ∀ α, f α ∈ P.radicalGrading α.1) (hx : HasLevel ρ N (P.movedArc l κ u))
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hM : IsHolonomicDModule M)

include hH hu hf in
/-- **Coefficients vanish at cocharacters that are not dominant.** -/
theorem isZero_coefficient_of_not_isDominant (hf₀ : ∀ α, f α ≠ 0)
    (hl : ∀ α ∈ P.simpleRoots, 0 < l α) (hκ : ¬P.IsDominant κ)
    (hinv : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M) :
    IsZero ((coefficient E (BorelTorus.arcResidue f l u) hx).obj
      (moduleComplex (ambientVariety ρ N) hM)) := by
  classical
  have := hH.1
  obtain ⟨t, ht, hg⟩ := BorelTorus.exists_isDeep_arcResidue_eq hH hf hf₀ hl hκ
  obtain ⟨g, hg, hres⟩ := hg (affineAlgebra k 1) (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_height hH
  obtain ⟨e, he, hd⟩ := hu.exists_translation hA g
  have hl' : P.IsDominant l := by
    by_contra h
    obtain ⟨α, hα, h'⟩ := BorelTorus.exists_simpleRoots_lt_zero hH h
    exact (hl α hα).not_gt h'
  let B : CommAlgCat.{u} k := .of k (affineAlgebra k m ⊗[k] affineAlgebra k 1)
  have : Algebra.Smooth k B := .comp k (affineAlgebra k m) _
  let r : affineAlgebra k m ⟶ B := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let q : affineAlgebra k 1 ⟶ B := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let a : affineAlgebra k m ⟶ B :=
    CommAlgCat.ofHom (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
  have : IrreducibleSpace (algebraVariety (affineAlgebra k 1)).obj.left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (MvPolynomial (Fin 1) k)))
  have hd : IsDeep P.radicalGrading l ((pointsMap k _ (PowerSeries.mapAlgHom a.hom) u)⁻¹ *
      (pointsMap k _ (PowerSeries.mapAlgHom q.hom) g *
        pointsMap k _ (PowerSeries.mapAlgHom r.hom) u)) := hd
  obtain ⟨i⟩ := nonempty_holPull_iso_of_isDeep (Q := Q) hH a r hd hx (hg.map q.hom) hl' hM hinv
  refine isZero_push_twist_of_translation E (q := algebraVarietyMap q)
    (isPullback_algebraVarietyMap .refl fun _ ↦ rfl) (isPullback_algebraVarietyMap e he) i
    (z := algebraFunction (BorelTorus.arcResidue f l g : affineAlgebra k 1))
    (algebraFunction_notMem_range ?_) ?_
  · rw [hres]
    rintro ⟨c, hc⟩
    have h (b : k) : c = t * b := by
      have h := congrArg (MvPolynomial.aeval fun _ : Fin 1 ↦ b) hc
      rwa [map_smul, MvPolynomial.aeval_X, smul_eq_mul, AlgHom.commutes] at h
    exact ht (by rw [← mul_one t, ← h, h 0, mul_zero])
  · rw [pullFunction_algebraFunction, pullFunction_algebraFunction, pullFunction_algebraFunction]
    refine (congrArg algebraFunction (arcResidue_eq_add_of_isDeep hH a r hd hf)).trans
      ((map_add (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom _ _).trans ?_)
    exact congrArg (_ + algebraFunction ·) (BorelTorus.map_arcResidue l q.hom g).symm

end SatakeTheory

end
