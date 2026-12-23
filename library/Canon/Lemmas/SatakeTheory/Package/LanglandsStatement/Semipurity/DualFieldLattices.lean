import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.AffineSpaceSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DualChartBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.LocalizedTopHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.OrbitBound

/-!
# Support and fields of the dual of a module on a chart

On a chart isomorphic to affine space let `N` be the chart module dual to `M`, given by dual
resolutions. On a basic open, `N` is zero if `M` is, and vector fields with stable lattices for `M`
have stable lattices for `N`. So what equivariance gives for a module near an orbit holds for its
dual on the chart.

## Main results

* `Semipurity.subsingleton_dual_basicOpen`: the support.
* `Semipurity.hasFieldLattices_dual`: the fields.
-/

attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands LanglandsStatement Monodromic
  DifferentialFrame

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

section Dual

variable {k : Type u} [Field k] {A B D : Type u} [CommRing A] [CommRing B] [Ring D] [Algebra A B]
  {n : ℕ} {S : Submonoid A} {Φ : DifferentialFrame A (WeylAlgebra k (Fin n)) n}
  {Ψ : DifferentialFrame B D n} {ψ : WeylAlgebra k (Fin n) →+* D}
  (ho : ∀ i, Φ.op i = WeylAlgebra.D i) (hx : ∀ f, ∃ p, Φ.coeff f = Weyl.xPoly p)
  {M N : ModuleCat.{u} (WeylAlgebra k (Fin n))} {MB NB : ModuleCat.{u} D} {ℓ : M →+ MB}
  {ℓ' : N →+ NB}

include hx in
theorem transpose_coeff (f : A) : WeylAlgebra.principalAntiautomorphism k (Fin n)
    (MulOpposite.op (Φ.coeff f)) = Φ.coeff f := by
  obtain ⟨p, hp⟩ := hx f
  rw [hp, principalAntiautomorphism_xPoly]

/-- A vector with an inverted multiple in a lattice lies in it. -/
theorem mem_range_of_smul (hℓ' : IsModuleLocalization S Φ Ψ ψ ℓ') {r : ℕ} {m : Fin r → NB} {s : A}
    (hs : s ∈ S) {y : NB}
    (hy : Ψ.coeff (algebraMap A B s) • y ∈ (combination Ψ.coeff m).range) :
    y ∈ (combination Ψ.coeff m).range := by
  have := hℓ'.isLocalization
  obtain ⟨u, hu⟩ := IsLocalization.map_units B (⟨s, hs⟩ : S)
  have h := smul_mem_range_combination Ψ.coeff (↑u⁻¹ : B) hy
  rwa [smul_smul, ← map_mul, ← show (u : B) = algebraMap A B s from hu, Units.inv_mul, map_one,
    one_smul] at h

variable [HasExt.{u} (ModuleCat.{u} D)]
  (hℓ : IsModuleLocalization S Φ Ψ ψ ℓ) (hℓ' : IsModuleLocalization S Φ Ψ ψ ℓ')
  (R : ProjectiveResolution M) [∀ p, Module.Finite (WeylAlgebra k (Fin n)) (R.complex.X p)]
  (R' : ProjectiveResolution (Weyl.leftToRight.obj N))
  {l : ℕ} (θ : ∀ p q : ℕ, p + q = l → (R'.complex.X q ≃ₗ[(WeylAlgebra k (Fin n))ᵐᵒᵖ]
    (R.complex.X p →ₗ[WeylAlgebra k (Fin n)] WeylAlgebra k (Fin n))))
  (hθ : ∀ (p q : ℕ) (h : p + (q + 1) = l) (h' : p + 1 + q = l) (x : R'.complex.X (q + 1)),
    θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
      dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x))
  (hR : IsZero (R.complex.X (l + 1))) (hl : 0 < l)

include hx hℓ hℓ' hθ hR hl in
/-- If the localisation of a module is zero, so is that of its dual. -/
theorem subsingleton_of_dual (h0 : Subsingleton MB) : Subsingleton NB := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨s, hs, t, ht⟩ := hℓ'.surj y
  obtain ⟨w, hw, e⟩ := exists_coeff_smul_eq_zero hℓ R R' θ hθ hR hl
    (ModuleCat.isZero_of_subsingleton MB) t
  change WeylAlgebra.principalAntiautomorphism k (Fin n) (MulOpposite.op (Φ.coeff w)) • t = 0 at e
  rw [transpose_coeff hx] at e
  have h : y ∈ (combination Ψ.coeff (Fin.elim0 : Fin 0 → NB)).range := by
    refine mem_range_of_smul hℓ' hs (mem_range_of_smul hℓ' hw ⟨0, ?_⟩)
    rw [ht, hℓ'.coeff_smul, e, map_zero, map_zero]
  obtain ⟨c, rfl⟩ := h
  simp [combination_apply]

include ho hx hℓ hℓ' hθ hR hl in
/-- Lattices of the localisation of a module stable under operators of order one give lattices of
that of its dual stable under them. -/
theorem isLatticeModule_of_dual [IsNoetherianRing B] [IsNoetherianRing D] [Module.Finite D NB]
    {φ : B →+* D} (hφ : Ψ.coeff = φ) {d : ℕ} {v : Fin d → D} {δ : Fin d → B → B}
    (hv : ∀ j f, v j * φ f = φ f * v j + φ (δ j f)) (hord : ∀ j, v j ∈ Ψ.orderLT 2)
    (hlat : IsLatticeModule φ v MB) : IsLatticeModule φ v NB := by
  classical
  subst hφ
  refine ⟨inferInstance, fun s => ?_⟩
  let τ := (WeylAlgebra.principalAntiautomorphism k (Fin n)).toRingEquiv.toRingHom
  have hτc : ∀ a, τ (MulOpposite.op (Φ.coeff a)) = Φ.coeff a := transpose_coeff hx
  have hτo : ∀ i, τ (MulOpposite.op (Φ.op i)) = -Φ.op i := fun i => by
    rw [ho]
    change (WeylAlgebra.transposeHom k (Fin n) (WeylAlgebra.D i)).unop = _
    simp [WeylAlgebra.transposeHom, WeylAlgebra.D]
  choose a ha t ht using hℓ'.surj
  obtain ⟨r, m, hs, hm⟩ := exists_localizedLattice hℓ R R' θ hθ hR hl hv hord hlat
    (s.image fun y : NB => (show Weyl.leftToRight.obj N from t y))
  let m' : Fin r → NB := fun b => ℓ' (m b)
  have hsum : ∀ (w : A) (x : N) (cc : Fin r → A), w ∈ S →
      Φ.coeff w • x = ∑ b, Φ.coeff (cc b) • (show N from m b) →
      ℓ' x ∈ (combination Ψ.coeff m').range := fun w x cc hw e => by
    refine mem_range_of_smul hℓ' hw ⟨fun b => algebraMap A B (cc b), ?_⟩
    rw [hℓ'.coeff_smul, e, map_sum, combination_apply]
    exact Finset.sum_congr rfl fun b _ => hℓ'.coeff_smul _ _
  have hright : ∀ (w : A) (x : Weyl.leftToRight.obj N) (cc : Fin r → A),
      MulOpposite.op (Φ.coeff w) • x = ∑ b, MulOpposite.op (Φ.coeff (cc b)) • m b →
      Φ.coeff w • (show N from x) = ∑ b, Φ.coeff (cc b) • (show N from m b) := fun w x cc e => by
    change τ (MulOpposite.op (Φ.coeff w)) • (show N from x) =
      ∑ b, τ (MulOpposite.op (Φ.coeff (cc b))) • (show N from m b) at e
    simpa only [hτc] using e
  refine ⟨r, m', fun y hy => ?_, fun j b => ?_⟩
  · obtain ⟨w, hw, cc, e⟩ := hs (t y) (Finset.mem_image_of_mem _ hy)
    refine mem_range_of_smul hℓ' (ha y) ?_
    rw [ht y]
    exact hsum w _ cc hw (hright w _ cc e)
  · obtain ⟨q, hq, hqv⟩ := hord j
    have hfl := hℓ'.toIsFrameLocalization
    have := hfl.isLocalization
    obtain ⟨w, hw, p, hp, hpq⟩ := exists_map_eq_C_mul S hq
    have hP : ψ (Φ.nf p) = Ψ.coeff (algebraMap A B w) * v j := by
      rw [hfl.map_nf, hpq, Ψ.nf_C_mul]
      exact congrArg (_ * ·) hqv
    obtain ⟨h', hh'⟩ : τ (MulOpposite.op (Φ.nf p)) + Φ.nf p ∈ Φ.coeff.range :=
      transpose_op_add_mem_range Φ τ hτc hτo (Φ.nf_mem_orderLT hp)
    obtain ⟨w', hw', cc, e⟩ := hm j b (Φ.nf p) _ hP
    have h2 := hsum w' _ cc hw' (hright w' _ cc e)
    change ℓ' (τ (MulOpposite.op (Φ.nf p)) • (show N from m b)) ∈ _ at h2
    rw [hℓ'.map_smul, eq_sub_of_add_eq hh'.symm, map_sub, hfl.map_coeff, hP, sub_smul] at h2
    refine mem_range_of_smul hℓ' hw ?_
    have h3 := sub_mem (smul_mem_range_combination Ψ.coeff (algebraMap A B h')
      (self_mem_range_combination Ψ.coeff m' b)) h2
    rwa [sub_sub_cancel, mul_smul] at h3

end Dual

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))

/-- A map of rings as a ring homomorphism. -/
def ringHomOfHom {R R' : RingCat.{u}} (f : R ⟶ R') : R →+* R' :=
  f.hom

/-- Restriction of sections of the sheaf of operators. -/
def sectionsRestrict {V U : X.left.Opens} (h : V ≤ U) :
    (differentialOperatorSheaf X).obj.obj (op U) →+* (differentialOperatorSheaf X).obj.obj (op V) :=
  ringHomOfHom (R := (differentialOperatorSheaf X).obj.obj (op U))
    (R' := (differentialOperatorSheaf X).obj.obj (op V))
    ((differentialOperatorSheaf X).obj.map (homOfLE h).op)

omit [CharZero k] in
theorem sectionsRestrict_functionOperators {V U : X.left.Opens} (h : V ≤ U) (f : Γ(X.left, U)) :
    sectionsRestrict h (functionOperators X U f) =
      functionOperators X V (restrictSections X h f) :=
  restrictOperators_mulOn h f

theorem sectionsRestrict_coordinateOperator (g : Γ(X.left, U)) (i : Fin n) :
    sectionsRestrict (X.left.basicOpen_le g) (coordinateOperator X hU c i) =
      coordinateOperator X (hU.basicOpen g) (basicOpenCoordinates X hU g c) i :=
  restrictOperators_op X hU g c i

theorem weylSections_algebraMap (t : k) : weylSections hU c (algebraMap k _ t) =
    functionOperators X U (algebraMap k Γ(X.left, U) t) :=
  ((chartWeylHom X hU c).commutes t).trans (functionOperators_algebraMap t).symm

omit [CharZero k] in
include hU in
theorem isLocalizingOn_of_isQuasicoherent {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) : ((forgetAction X).obj M).IsLocalizingOn U :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj M) hU

omit [CharZero k] in
theorem map_smul_sections (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {V U : X.left.Opens} (h : V ≤ U) (P : (differentialOperatorSheaf X).obj.obj (op U))
    (s : (sectionsAt U).obj M) : (M.val.map (homOfLE h).op).hom.toAddMonoidHom (P • s) =
      (sectionsRestrict h P • (show (sectionsAt V).obj M from
        (M.val.map (homOfLE h).op).hom.toAddMonoidHom s) : (sectionsAt V).obj M) :=
  (M.val.map (homOfLE h).op).hom.map_smul P s

omit [CharZero k] in
theorem exists_torsion_sections {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : ((forgetAction X).obj M).IsLocalizingOn U) (g : Γ(X.left, U)) (s : (sectionsAt U).obj M)
    (hs : M.val.map (homOfLE (X.left.basicOpen_le g)).op s = 0) :
    ∃ j : ℕ, functionOperators X U (g ^ j) • s = 0 :=
  hM.exists_torsion g s hs

omit [CharZero k] in
theorem mul_eq_of_eq {D : Type u} {r' r : Ring D} (h : r' = r) {a b c d e : D}
    (hD : @HMul.hMul D D D (@instHMul D r'.toMul) a b = @HAdd.hAdd D D D (@instHAdd D r'.toAdd)
      (@HMul.hMul D D D (@instHMul D r'.toMul) c d) e) : a * b = c * d + e := by
  subst h
  exact hD

omit [CharZero k] in
/-- The commutation relation of a vector field with functions. -/
theorem vectorField_mul_functionOperators (P : vectorFields X U) (f : Γ(X.left, U)) :
    (show (differentialOperatorSheaf X).obj.obj (op U) from P.1) * functionOperators X U f =
      functionOperators X U f * (show (differentialOperatorSheaf X).obj.obj (op U) from P.1) +
        functionOperators X U (vectorFieldDerivation P f) :=
  mul_eq_of_eq (sections_ring_eq X U) ((vectorField_mul_mulOn P f).trans (add_comm _ _))

omit [CharZero k] in
/-- A map from the Weyl algebra on polynomials in the coordinates. -/
theorem map_xPoly {A D : Type u} [CommRing A] [Algebra k A] [Ring D]
    {φ : WeylAlgebra k (Fin n) →+* D} {ψ : A →+* D} {x : Fin n → A}
    (hX : ∀ i, φ (WeylAlgebra.X i) = ψ (x i))
    (hk : ∀ t, φ (algebraMap k _ t) = ψ (algebraMap k A t)) (p : MvPolynomial (Fin n) k) :
    φ (Weyl.xPoly p) = ψ (MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, ← hk]
    exact congrArg φ (Weyl.xPoly.commutes a)
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, ← hX]
    simp [Weyl.xPoly]

include hpoly in
/-- The Weyl algebra has a frame over the functions of the chart, localised by the restriction of
operators to a basic open, along which sections of a quasi-coherent module localise. -/
theorem exists_weylFrame_localization (g : Γ(X.left, U)) :
    letI := restrictionAlgebra X (X.left.basicOpen_le g)
    ∃ (Φ : DifferentialFrame Γ(X.left, U) (WeylAlgebra k (Fin n)) n)
      (ψ : WeylAlgebra k (Fin n) →+* (differentialOperatorSheaf X).obj.obj
          (op (X.left.basicOpen g))),
      (∀ i, Φ.op i = WeylAlgebra.D i) ∧ (∀ f, ∃ p, Φ.coeff f = Weyl.xPoly p) ∧
      ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X),
        ((forgetAction X).obj M).IsLocalizingOn U → ∃ ℓ, IsModuleLocalization (Submonoid.powers g) Φ
          (coordinateFrame X (hU.basicOpen g) (basicOpenCoordinates X hU g c)) ψ
          (M := (weylRestrict hU c).obj ((sectionsAt U).obj M))
          (M' := (sectionsAt (X.left.basicOpen g)).obj M) ℓ := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  let e := RingEquiv.ofBijective (weylSections hU c) (weylSections_bijective hU c hpoly)
  have hc (f) : weylSections hU c (((coordinateFrame X hU c).mapEquiv e.symm).coeff f) =
      functionOperators X U f :=
    (e.apply_symm_apply _).trans (RingHom.congr_fun (coordinateFrame_coeff X hU c) f)
  have ho (i) : weylSections hU c (((coordinateFrame X hU c).mapEquiv e.symm).op i) =
      coordinateOperator X hU c i :=
    e.apply_symm_apply _
  refine ⟨(coordinateFrame X hU c).mapEquiv e.symm,
    (sectionsRestrict (X.left.basicOpen_le g)).comp (weylSections hU c),
    fun i => e.injective ((ho i).trans (weylSections_D hU c i).symm), fun f => ?_,
    fun M hM => ⟨(M.val.map (homOfLE (X.left.basicOpen_le g)).op).hom.toAddMonoidHom, ?_⟩⟩
  · obtain ⟨p, rfl⟩ := hpoly.2 f
    exact ⟨p, e.injective ((hc _).trans (map_xPoly (φ := weylSections hU c) (weylSections_X hU c)
      (weylSections_algebraMap hU c) p).symm)⟩
  refine ⟨⟨hU.isLocalization_basicOpen g, fun f => ?_, fun i => ?_⟩, fun P m => ?_, fun y => ?_,
    fun m hm => ?_⟩
  · rw [coordinateFrame_coeff]
    exact (congrArg (sectionsRestrict (X.left.basicOpen_le g)) (hc f)).trans
      (sectionsRestrict_functionOperators _ f)
  · exact (congrArg (sectionsRestrict (X.left.basicOpen_le g)) (ho i)).trans
      (sectionsRestrict_coordinateOperator hU c g i)
  · exact map_smul_sections M (X.left.basicOpen_le g) (weylSections hU c P) m
  · obtain ⟨j, t, ht⟩ := hM.exists_lift g y
    refine ⟨g ^ j, ⟨j, rfl⟩, t, ?_⟩
    rw [coordinateFrame_coeff, map_pow]
    exact ht.symm
  · obtain ⟨j, hj⟩ := exists_torsion_sections hM g m hm
    refine ⟨g ^ j, ⟨j, rfl⟩, ?_⟩
    exact (congrArg (· • (show (sectionsAt U).obj M from m)) (hc _)).trans hj

variable [Smooth X.hom] {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hM : isQuasicoherentDModule X M) (hN : IsChartModule U N)
  (R : ProjectiveResolution ((weylRestrict hU c).obj ((sectionsAt U).obj M)))
  [∀ p, Module.Finite (WeylAlgebra k (Fin n)) (R.complex.X p)]
  (R' : ProjectiveResolution
    (Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N))))
  {l : ℕ} (θ : ∀ p q : ℕ, p + q = l → (R'.complex.X q ≃ₗ[(WeylAlgebra k (Fin n))ᵐᵒᵖ]
    (R.complex.X p →ₗ[WeylAlgebra k (Fin n)] WeylAlgebra k (Fin n))))
  (hθ : ∀ (p q : ℕ) (h : p + (q + 1) = l) (h' : p + 1 + q = l) (x : R'.complex.X (q + 1)),
    θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
      dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x))
  (hR : IsZero (R.complex.X (l + 1))) (hl : 0 < l) (g : Γ(X.left, U))

omit [Smooth X.hom] in
include hM hN hpoly hθ hR hl in
/-- The dual is zero on a basic open on which the module is. -/
theorem subsingleton_dual_basicOpen
    (h0 : Subsingleton (sectionsModule X M (X.left.basicOpen g))) :
    Subsingleton (sectionsModule X N (X.left.basicOpen g)) := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : HasExt.{u} (ModuleCat.{u}
      ((differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen g)))) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  obtain ⟨Φ, ψ, -, hx, hloc⟩ := exists_weylFrame_localization hU c hpoly g
  obtain ⟨ℓ, hℓ⟩ := hloc M (isLocalizingOn_of_isQuasicoherent hU hM)
  obtain ⟨ℓ', hℓ'⟩ := hloc N hN.1
  exact subsingleton_of_dual hx hℓ hℓ' R R' θ hθ hR hl h0

include hM hN hpoly hθ hR hl in
/-- Fields with stable lattices for the module on a basic open have stable lattices for its
dual. -/
theorem hasFieldLattices_dual {d : ℕ} (h : HasFieldLattices M d (X.left.basicOpen g)) :
    HasFieldLattices N d (X.left.basicOpen g) := by
  obtain ⟨v, f, hbr, hdet, hlat⟩ := h
  refine ⟨v, f, hbr, hdet, ?_⟩
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : HasExt.{u} (ModuleCat.{u}
      ((differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen g)))) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  have hW := hU.basicOpen g
  have : Algebra.Smooth k Γ(X.left, X.left.basicOpen g) := smooth_sections (k := k) hW
  have : IsNoetherianRing Γ(X.left, X.left.basicOpen g) := Algebra.FiniteType.isNoetherianRing k _
  have := isNoetherianRing_sheafSections hW (basicOpenCoordinates X hU g c)
  have := finite_sheafSections (hN.basicOpen hU g)
  obtain ⟨Φ, ψ, ho, hx, hloc⟩ := exists_weylFrame_localization hU c hpoly g
  obtain ⟨ℓ, hℓ⟩ := hloc M (isLocalizingOn_of_isQuasicoherent hU hM)
  obtain ⟨ℓ', hℓ'⟩ := hloc N hN.1
  exact isLatticeModule_of_dual ho hx hℓ hℓ' R R' θ hθ hR hl
    (coordinateFrame_coeff X hW (basicOpenCoordinates X hU g c))
    (fun j f => vectorField_mul_functionOperators (v j) f) (fun j => mem_orderLT_frameOfEq
      (sections_ring_eq X _) (vectorField_mem_orderLT hW (basicOpenCoordinates X hU g c) (v j)))
    hlat

end SatakePackage.Semipurity
