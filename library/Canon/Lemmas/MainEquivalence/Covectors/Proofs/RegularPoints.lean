import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Specialisation
import Canon.Lemmas.MainEquivalence.Uniformisation.FrameSpreading

/-!
# Regular covectors over the ground field

A covector of a bundle over a field, together with the value of a frame at a point of the curve, is
defined over a local ring with the ground field as residue field. If the covector is regular at the
point, then so is its specialisation over the ground field.

## Main results

* `SatakeTheory.MainEquivalence.IsRegularNilpotent.specialise`: specialisation of regular values.
* `SatakeTheory.MainEquivalence.IsCovectorOf.exists_isRegularAt`: **regular covectors over the ground
  field.**
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open AlgebraicGeometry ClassicalLanglands Opposite HopfAlgebra
open CategoryTheory.MonoidalCategory
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

section Values

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι Λ Y : Type*}
  [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
  {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Tangent vectors of the Borel subgroup over a larger algebra. -/
theorem tangentBaseChange_mem_borelTangent (φ : A →ₐ[k] B) {v : tangentSpace k H A}
    (hv : v ∈ D.borelTangent b A) : tangentBaseChange φ v ∈ D.borelTangent b B := by
  obtain ⟨⟨c, a⟩, h, rfl⟩ := hv
  rw [tangentMap_bigCellTangent]
  exact ⟨_, fun i hi => (congrArg φ (h i hi)).trans (map_zero φ), rfl⟩

/-- **Specialisation of regular nilpotent values**: a form over a subalgebra that contains the
inverses of the values at the simple roots is regular nilpotent at the points of the subalgebra. -/
theorem IsRegularNilpotent.specialise {θ : tangentSpace k H B⸨X⸩ →+ B}
    (h : IsRegularNilpotent D b θ) {j : A →ₐ[k] B} (hj : Function.Injective j)
    {θ₀ : tangentSpace k H A⸨X⸩ →+ A}
    (h₀ : ∀ v, θ (pole (tangentBaseChange j v)) = j (θ₀ (pole v)))
    (hu : ∀ i, b.height i = -1 → ∃ a, θ (pole ((D.isRootHom i).rootTangent B)) * j a = 1)
    {p : A →ₐ[k] k} {θ' : tangentSpace k H k⸨X⸩ →+ k}
    (h' : ∀ v, θ' (pole (tangentBaseChange p v)) = p (θ₀ (pole v))) :
    IsRegularNilpotent D b θ' := by
  refine ⟨fun v hv => ?_, fun i hi => ?_⟩
  · let v' := tangentBaseChange (Algebra.ofId k A) v
    have h₁ : θ₀ (pole v') = 0 := hj ((h₀ v').symm.trans ((h.1 _
      (tangentBaseChange_mem_borelTangent _ (tangentBaseChange_mem_borelTangent _ hv))).trans
        (map_zero j).symm))
    have h₂ : tangentBaseChange p v' = v := Subtype.ext (DFunLike.ext _ _ fun x => p.commutes _)
    rw [← h₂, h', h₁, map_zero]
  · obtain ⟨a, ha⟩ := hu i hi
    rw [← (D.isRootHom i).tangentBaseChange_rootTangent p, h']
    rw [← (D.isRootHom i).tangentBaseChange_rootTangent j, h₀, ← map_mul, ← map_one j] at ha
    exact (IsUnit.of_mul_eq_one _ (hj ha)).map p

end Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}
  (hα : ∀ (E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (_ : IsField E.algebra)
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) E),
    IsCovectorOf α ξ → ∀ D, ξ.toFun (𝟙 E) D = 0)
  {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}

include hG hα in
/-- **A covector over a field that is regular at a point gives one over the ground field.** -/
theorem IsCovectorOf.exists_isRegularAt {E : BunPoint X (hopfGroup k H)}
    (hE : IsField E.algebra) {ξ : Covector (X := bunStack X (hopfGroup k H)) E}
    (hξ : IsCovectorOf α ξ) (h : IsRegularAt D b ht ξ) :
    ∃ (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
      (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))),
      IsCovectorOf α ξ ∧ IsRegularAt D b ht ξ := by
  obtain ⟨r, h⟩ := h
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  let := hE.toField
  have : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj E) :=
    inferInstanceAs (IsLocalRing E.algebra)
  obtain ⟨P, rfl⟩ := exists_squareRootPoint_of_isLocalRing L E
  have : IsLocalRing ((squareRootGerbe L).p.obj P) := ‹_›
  obtain ⟨w, n, c, g, hw, _⟩ := exists_chart hG P
  have : Algebra.FinitePresentation k w.point.algebra :=
    inferInstanceAs (Algebra.FinitePresentation k ((squareRootGerbe L).p.obj w))
  obtain ⟨S, hS, hgS, hfr⟩ := exists_frame_of_fg g.point r
  let η := Covector.coordinates (X := squareRootGerbe L) (rootCovector ξ) c g
  let u (i : ι) := (loopForm r ξ (pole ((D.isRootHom i).rootTangent P.point.algebra)))⁻¹
  let V : Subalgebra k P.point.algebra := S ⊔ Algebra.adjoin k (Set.range η ∪ Set.range u)
  have hSV : S ≤ V := le_sup_left
  have hη (l) : η l ∈ V := (le_sup_right : _ ≤ V) (Algebra.subset_adjoin (.inl ⟨l, rfl⟩))
  have hu (l) : u l ∈ V := (le_sup_right : _ ≤ V) (Algebra.subset_adjoin (.inr ⟨l, rfl⟩))
  have : Algebra.FiniteType k V := (Subalgebra.fg_iff_finiteType V).1 (hS.sup
    (Subalgebra.fg_def.2 ⟨_, (Set.finite_range η).union (Set.finite_range u), rfl⟩))
  obtain ⟨φ⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := V)
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime (RingHom.ker φ)
  let i : R →ₐ[k] P.point.algebra := IsLocalization.liftAlgHom (M := (RingHom.ker φ).primeCompl)
    (f := V.val) fun a => isUnit_iff_ne_zero.2 fun h =>
      a.2 ((Subtype.ext h : a.1 = 0) ▸ zero_mem (RingHom.ker φ))
  let p : R →ₐ[k] k := IsLocalization.liftAlgHom (M := (RingHom.ker φ).primeCompl) (f := φ)
    fun a => isUnit_iff_ne_zero.2 a.2
  have hi : Function.Injective i := (IsLocalization.lift_injective_iff _).2 fun a b =>
    (IsLocalization.injective R (RingHom.ker φ).primeCompl_le_nonZeroDivisors).eq_iff.trans
      Subtype.val_injective.eq_iff.symm
  let gV : w.point.algebra →ₐ[k] V := g.point.map.hom.codRestrict V fun a => hSV (hgS ⟨a, rfl⟩)
  obtain ⟨Q, m, e, hm⟩ := (squareRootGerbe L).exists_image w
    ((IsScalarTower.toAlgHom k V R).comp gV)
  have : IsLocalRing ((squareRootGerbe L).p.obj Q) := e.toRingEquiv.isLocalRing
  have : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj Q.point) := ‹_›
  obtain ⟨j, hj, rfl⟩ := (squareRootGerbe L).exists_factor m g
    (CommAlgCat.ofHom (i.comp e.symm.toAlgHom)) (by
      ext a
      exact (IsLocalization.lift_eq _ (gV a)).symm.trans (congrArg i
        ((congrArg e.symm (hm a)).trans (e.symm_apply_apply _)).symm))
  have hji : Function.Injective ((squareRootGerbe L).p.map j).hom :=
    hj ▸ hi.comp e.symm.injective
  have hV (a : V) : ((squareRootGerbe L).p.map j).hom (e (algebraMap V R a)) = a.1 := by
    rw [hj]
    exact (congrArg i (e.symm_apply_apply _)).trans (IsLocalization.lift_eq _ a)
  obtain ⟨Z, hZ⟩ := Covector.exists_isMap_of_coordinates c hw (exists_gerbeCoproduct L w) hji
    (rootCovector ξ) (g := m) (η := fun l => e (algebraMap V R ⟨η l, hη l⟩))
    fun l => (hV ⟨η l, hη l⟩).symm
  obtain ⟨ζ, rfl⟩ := (bijective_rootCovector (P := Q) (isUnit_iff_ne_zero.2 two_ne_zero)).2 Z
  have hζ : ζ.IsMap j.point ξ := isMap_rootCovector_iff.1 hZ
  obtain ⟨s, hs⟩ := hfr m.point j.point rfl hji fun a ha =>
    ⟨e (algebraMap V R ⟨a, hSV ha⟩), hV _⟩
  let p' : Q.point.algebra ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (p.comp e.symm.toAlgHom)
  obtain ⟨G⟩ := Glueing.nonempty (s.offPoint.push p')
  obtain ⟨ξ', hξ', -⟩ := existsUnique_isMap_bunStack hμ ζ (s.toPush p' G)
  refine ⟨G.torsor, ξ', hξ.specialise hG hα hji hE hζ (Field.toIsField k) hξ', discFrame G,
    h.specialise hji (hs hζ) (fun l hl => ⟨e (algebraMap V R ⟨u l, hu l⟩), ?_⟩)
      (p := p'.hom) fun v => ?_⟩
  · exact (congrArg (fun z : P.point.algebra => _ * z) (hV ⟨u l, hu l⟩)).trans
      (mul_inv_cancel₀ (h.2 l hl).ne_zero)
  · exact (congrArg _ (tangentBaseChange_pole p'.hom v)).symm.trans (loopForm_of_isMap_toPush hξ' _)

end SatakeTheory.MainEquivalence

end
