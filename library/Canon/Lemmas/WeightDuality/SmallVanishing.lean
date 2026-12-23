import Canon.Lemmas.CategoryTheory.NoetherianLocalisation
import Canon.Lemmas.EtaleDuality.DirectImageVanishing
import Canon.Lemmas.EtaleDuality.Scalars.Orthogonal
import Canon.Lemmas.WeightDuality.CartesianImage
import Canon.Lemmas.WeightDuality.ConstantRestriction
import Canon.Lemmas.WeightDuality.NoetherianRestriction
import Canon.Lemmas.WeightDuality.SmoothScheme

/-!
# Maps from direct images to the constant sheaf on small étale sites

Let `j` be the inclusion of an open substack of the quotient of a smooth space, and `V` a
constructible Weil sheaf. On the schemes over the stack the maps from `j_* j^* V` to the shifts of
the constant sheaf vanish near the points outside the substack.

## Main results

* `WeightDuality.leftOrthogonal_toSmall_extension`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory WebsterWilliamson
  QuotientStack EtaleDuality StatementNotions.WebsterWilliamson ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace WeightDuality

/-- The quotient of a ring by a maximal ideal is a field. -/
theorem exists_toCommRing_eq {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] :
    ∃ f : Field (R ⧸ I), f.toCommRing = Ideal.Quotient.commRing I :=
  ⟨Ideal.Quotient.field I, rfl⟩

attribute [local instance 2000] CommRing.toRing in
/-- Maps from direct images to constant sheaves, for coefficients in a ring that is a field. -/
theorem leftOrthogonal_push_of_exists {k : Type} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) {κ : Type} [i : CommRing κ] [Finite κ] (hi : ∃ f : Field κ, f.toCommRing = i)
    (hκ : (ℓ : κ) = 0) {X U : Scheme.{0}} (s : X ⟶ Spec (.of k)) [Smooth s] (j : U ⟶ X)
    [IsOpenImmersion j] {K : EtaleComplex κ U} (hK : K.IsConstructible) {x : X}
    (hx : x ∉ Set.range j) : EtaleComplex.leftOrthogonal x
      ((Plus.singleFunctor _ 0).obj (unitConstant κ X)) ((EtaleComplex.push κ j).obj K) := by
  obtain ⟨f, rfl⟩ := hi
  have : CharP κ ℓ := (CharP.charP_iff_prime_eq_zero Fact.out).2 hκ
  let _ : Algebra (ZMod ℓ) κ := ZMod.algebra κ ℓ
  exact leftOrthogonal_push hℓ s j hK hx

/-- A scalar that kills an object kills the cohomology of this object in degree zero. -/
theorem smul_id_homology_single {R A : Type*} [CommRing R] [Category* A] [Abelian A] [Linear R A]
    [HasDerivedCategory A] {X : A} {r : R} (h : r • 𝟙 X = 0) (n : ℤ) :
    r • 𝟙 ((Plus.homologyFunctor A n).obj ((Plus.singleFunctor A 0).obj X)) = 0 := by
  obtain hn | rfl | hn := lt_trichotomy n 0
  · exact (isZero_of_isGE ((singleFunctor A 0).obj X) 0 n hn).eq_of_src _ _
  · let e : (Plus.homologyFunctor A 0).obj ((Plus.singleFunctor A 0).obj X) ≅ X :=
      (singleFunctorCompHomologyFunctorIso A 0).app X
    rw [← cancel_mono e.hom, Linear.smul_comp, Category.id_comp, zero_comp,
      ← Category.comp_id e.hom, ← Linear.comp_smul, h, comp_zero]
  · exact (isZero_of_isLE ((singleFunctor A 0).obj X) 0 n hn).eq_of_src _ _

theorem smul_id_adicQuotients {R : Type} [CommRing R] {ℓ i : ℕ} {r : R} (h : (ℓ : R) ^ i ∣ r) :
    r • 𝟙 ((adicQuotients ℓ R).obj (op i)) = 0 := by
  have hr : r ∈ Ideal.span {(ℓ : R)} ^ i := by
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right y _ hr)

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {U : OpenPart S} {Q : GeometricPoint S F}

/-- A geometric point lies in an open substack, if and only if its prime ideal lies in the preimage
of the substack. -/
theorem prime_mem_openPreimage_iff : Q.prime ∈ openPreimage U Q.scheme ↔ Q.point ∈ U.1 F := by
  let I := (U.2 _ Q.scheme.point).choose
  refine Iff.trans ?_ ((U.2 _ Q.scheme.point).choose_spec F Q.value).symm
  refine (not_congr (Ideal.map_eq_bot_iff_le_ker (I := I) Q.value)).symm.trans
    ⟨fun h ↦ ?_, fun h h' ↦ ?_⟩
  · exact (Ideal.eq_bot_or_top _).resolve_left h
  · exact bot_ne_top (h'.symm.trans h)

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {V : Charts.WeilSheaf S F R} {U : OpenPart S} {p : LisseEtale S F} {x : p.spectrum} {π : R}

/-- The maps from the direct image of a constructible Weil sheaf from an open substack to the shifts
of the constant sheaf vanish near the points outside the substack. -/
theorem leftOrthogonal_toSmall_extension [Fact S.HasSmoothSpace] (hπ : π ∈ nonZeroDivisors R)
    [(Ideal.span {π}).IsMaximal] [Finite (R ⧸ Ideal.span {π})] (hℓ : π ∣ (ℓ : R)) {e : ℕ}
    (he : (ℓ : R) ∣ π ^ e) (hV : Charts.IsConstructible ℓ V) (hx : x ∉ openPreimage U p) (i j : ℕ)
    [Finite ((adicQuotients ℓ R).obj (op i))] :
    EtaleComplex.leftOrthogonal x
      ((toSmall p i R).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ R) 1 ∅)))
      ((toSmall p j R).mapDerivedPlus.obj
        ((Charts.extension F R U true).obj ((Plus.singleFunctor _ 0).obj V))) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hF : (ℓ : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]
    exact (map_ne_zero _).2 (NeZero.ne _)
  have := smooth_specMap_structureMap p
  have : IsNoetherianRing p.ring := by
    let : Algebra F p.ring := p.structureMap.toRingHom.toAlgebra
    have : Algebra.FiniteType F p.ring := p.finiteType
    exact Algebra.FiniteType.isNoetherianRing F p.ring
  have hx : x ∉ Set.range (openPreimage U p).ι := by rwa [Scheme.Opens.range_ι]
  have hκ : (ℓ : R ⧸ Ideal.span {π}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {π}))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hℓ)
  have h (K : EtaleComplex (R ⧸ Ideal.span {π}) (openPreimage U p)) (hK : K.IsConstructible) :=
    leftOrthogonal_push_of_exists hF (exists_toCommRing_eq (Ideal.span {π})) hκ
      (X := p.spectrum) (Spec.map (CommRingCat.ofHom p.structureMap.toRingHom)) _ hK hx
  have : IsNoetherianObject ((toSmall p j R).obj V) := ⟨isNoetherianObject_toSmall p j hV⟩
  have hL := (EtaleSheaf.pullPushAdj R (openPreimage U p).ι).isNoetherianObject_obj
    ((toSmall p j R).obj V)
  have hπ' {n : ℕ} (hn : n ≤ max i j) : (ℓ : R) ^ n ∣ π ^ (e * max i j) :=
    (pow_dvd_pow _ hn).trans (pow_mul π e _ ▸ pow_dvd_pow_of_dvd he _)
  have hL' : π ^ (e * max i j) •
      𝟙 ((EtaleSheaf.pull R (openPreimage U p).ι).obj ((toSmall p j R).obj V)) = 0 := by
    obtain ⟨c, hc⟩ := hπ' (le_max_right i j)
    rw [hc, mul_comm, mul_smul, pow_smul_id_pull_toSmall (pow_smul_id_levelSheaf hV j), smul_zero]
  have h' := EtaleComplex.leftOrthogonal_push_of_quotient hπ h
    (EtaleComplex.isConstructible_single hL.1 0) (fun n ↦ smul_id_homology_single hL' n)
      (smul_id_adicQuotients (hπ' (le_max_left i j)))
  obtain ⟨e₁⟩ := nonempty_toSmall_extension_iso p j R U ((Plus.singleFunctor _ 0).obj V)
  obtain ⟨e₂⟩ := nonempty_toSmall_constant_iso p i (adicQuotients ℓ R)
  let e₃ := (EtaleComplex.pull R (openPreimage U p).ι).mapIso
    ((mapDerivedPlusSingleIso (toSmall p j R) 0).app V) ≪≫ (EtaleComplex.pullSingleIso R _ 0).app _
  let e₄ := (mapDerivedPlusSingleIso (toSmall p i R) 0).app
    (locallyConstantSheaf F (adicQuotients ℓ R) 1 ∅) ≪≫ (Plus.singleFunctor _ 0).mapIso e₂
  exact (EtaleComplex.rightOrthogonal x _).prop_of_iso e₄.symm
    ((EtaleComplex.leftOrthogonal x _).prop_of_iso
      (e₁ ≪≫ (EtaleComplex.push R (openPreimage U p).ι).mapIso e₃).symm h')

end WeightDuality
