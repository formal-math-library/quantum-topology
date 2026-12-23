import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.CharacterSections
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.ContractionStack
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.GlobalSections
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.LoopFunctions
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.QuotientTorsor
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.TrivialCharacters
import Canon.Lemmas.MainEquivalence.Torus.Reductive

/-!
# Global sections on the quotient of the line by scaling

Functions on the quotient of the affine line by scaling are constant, and the sheaves of negative
characters of the multiplicative group have no global sections on it: the value of a section at the
coordinate is a polynomial, which the automorphism of this point that halves the coordinate
multiplies by a power of two.

## Main results

* `SatakeTheory.MainEquivalence.isIso_unit_scaledLine`: the structure sheaf.
* `SatakeTheory.MainEquivalence.isZero_sections_scaledLine`: negative characters.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack HopfAlgebra Polynomial
  LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

open CoarseFunctor DerivedGeometry.TrivialTorsors DerivedGeometry.PerfectStacks

attribute [local instance] DivisionRing.toRatAlgebra

section Universal

/-- A polynomial that halving the variable multiplies by a power of two is zero. -/
theorem eq_zero_of_mul_two_pow {k : Type*} [Field k] [CharZero k] {r : k[X]} {n : ℕ} (hn : 0 < n)
    (h : r * 2 ^ n = r.comp (C (1 / 2) * X)) : r = 0 := by
  ext i
  have h₁ := congrArg (coeff · i) h
  simp only [comp_C_mul_X_coeff] at h₁
  have h₂ : (r * 2 ^ n).coeff i = r.coeff i * 2 ^ n := by
    rw [← C_ofNat, ← C_pow, coeff_mul_C]
  rw [h₂, ← sub_eq_zero, ← mul_sub, mul_eq_zero] at h₁
  refine h₁.resolve_right fun h₃ => ?_
  have h₄ : (2 : k) ^ (n + i) = 1 := by
    rw [pow_add, sub_eq_zero.1 h₃, ← mul_pow]
    norm_num
  have h₅ : 2 ^ (n + i) = 1 := by exact_mod_cast h₄
  exact (Nat.one_lt_two_pow (by omega)).ne' h₅

/-- A polynomial that is invariant under halving the variable is constant. -/
theorem exists_eq_C_of_comp {k : Type*} [Field k] [CharZero k] {r : k[X]}
    (h : r.comp (C (1 / 2) * X) = r) : ∃ c, r = C c := by
  refine ⟨r.coeff 0, ?_⟩
  ext i
  rcases i with - | i
  · rw [coeff_C_zero]
  · have h₁ := congrArg (coeff · (i + 1)) h
    simp only [comp_C_mul_X_coeff] at h₁
    rw [← sub_eq_zero, ← mul_sub_one, mul_eq_zero] at h₁
    rw [coeff_C_succ]
    refine h₁.resolve_right fun h₂ => ?_
    have h₃ : (2 : k) ^ (i + 1) = 1 := by
      rw [sub_eq_zero, one_div, inv_pow, inv_eq_one] at h₂
      exact h₂
    have h₄ : 2 ^ (i + 1) = 1 := by exact_mod_cast h₃
    exact (Nat.one_lt_two_pow i.succ_ne_zero).ne' h₄

/-- The values at a negative character and at the generator. -/
theorem characterValue_neg_mul {k : Type u} [CommRing k] (n : ℕ) {R : CommAlgCat.{u} k}
    (g : (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R) :
    (characterValue (-(n : ℤ)) R g : R) * (characterValue (1 : ℤ) R g : R) ^ n = 1 := by
  have h := map_zsmul (characterHom g) (-(n : ℤ)) (1 : ℤ)
  rw [smul_eq_mul, mul_one] at h
  have h' : characterValue (-(n : ℤ)) R g = characterValue 1 R g ^ (-(n : ℤ)) :=
    congrArg Additive.toMul h
  rw [h', ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast, inv_mul_cancel,
    Units.val_one]

variable (k : Type u) [Field k]

/-- The coordinate, as a point of the scaled line. -/
def coordinatePoint : (scaledLine k).space.Elements :=
  ⟨CommAlgCat.of k k[X], (X : k[X])⟩

variable {k} in
/-- The map of algebras of a point of the line. -/
def polynomialEvaluation {R : CommAlgCat.{u} k} (r : R) : CommAlgCat.of k k[X] ⟶ R :=
  CommAlgCat.ofHom (aeval r)

/-- The coordinate is the initial point. -/
def isInitialCoordinatePoint : IsInitial (coordinatePoint k) :=
  IsInitial.ofUniqueHom
    (fun a => ⟨polynomialEvaluation (R := a.1) a.2, aeval_X (R := k) (A := a.1) a.2⟩)
    fun a f => Subtype.ext (CommAlgCat.hom_ext (Polynomial.algHom_ext
      ((f.2 : f.1.hom (X : k[X]) = a.2).trans (aeval_X (R := k) (A := a.1) a.2).symm)))

/-- Halving, as a loop at the coordinate. -/
theorem exists_coordinateLoop [CharZero k] :
    ∃ m : (scaledLine k).atlasFunctor.obj (coordinatePoint k) ⟶
        (scaledLine k).atlasFunctor.obj (coordinatePoint k),
      (∀ r : k[X], m.base.hom r = r.comp (C (1 / 2) * X)) ∧
        ((characterValue (1 : ℤ) (CommAlgCat.of k k[X]) m.elem : k[X]ˣ) : k[X]) = 2 := by
  have h : (C 2 : k[X]) * C (1 / 2) = 1 := by
    rw [← C_mul]
    norm_num
  obtain ⟨g, hg⟩ := exists_characterValue_one (k := k) (R := CommAlgCat.of k k[X])
    ⟨C 2, C (1 / 2), h, by rw [mul_comm]; exact h⟩
  refine ⟨⟨polynomialEvaluation (R := CommAlgCat.of k k[X]) (C (1 / 2) * X), g, ?_⟩, fun r => rfl,
    (congrArg Units.val hg).trans (map_ofNat C 2)⟩
  change (characterValue (1 : ℤ) (CommAlgCat.of k k[X]) g : k[X]) *
    aeval (C (1 / 2) * X : k[X]) (X : k[X]) = (X : k[X])
  rw [hg, aeval_X, ← mul_assoc, h, one_mul]

/-- Negative characters of the multiplicative group have no sections if halving does not scale
functions. -/
theorem subsingleton_sections_of_loop {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj} {n : ℕ} (hn : 0 < n)
    {V : FDComod.{u, u} k (AddMonoidAlgebra k ℤ)} (hV : (degreeZero V).IsWeightLine (-(n : ℤ)))
    {L : StableHomotopy (isStableCategory_qcoh Z)}
    (hL : IsRepresentationClass η (degreeZero V) (sheafClass L.as.as)) {f : Y ⟶ Z}
    {Q : Type (u + 1)} [Category.{u} Q] {τ : Q ⥤ TrivialTorsors k (AddMonoidAlgebra k ℤ)}
    {x : nerve Q ⟶ Y.points} (hx : x ≫ Hom.points f = nerveMap τ ≫ η.left)
    {s : nerve Q ⟶ (dgPoints Y : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap τ ≫ nerveMap (toBase k _)) x s) {q : Q} (m : q ⟶ q)
    (hm : (characterValue (1 : ℤ) (τ.obj q).base (τ.map m).elem : (τ.obj q).base) = 2)
    (hm' : ∀ (r : (τ.obj q).base) (n : ℕ), 0 < n → r * 2 ^ n = (τ.map m).base.hom r → r = 0)
    (hi : Function.Injective (sectionValue ((hoPull f).obj L) (s.app _ (nerveEquiv.symm q)))) :
    Subsingleton (unitObject Y ⟶ (hoPull f).obj L) := by
  obtain ⟨θ, hθ⟩ := exists_sectionScalar hV hL hx hs m
  refine subsingleton_of_forall_eq 0 fun c => hi ((θ.injective ?_).trans (map_zero _).symm)
  refine (hm' _ n hn ?_).trans (map_zero θ).symm
  have h := characterValue_neg_mul n (τ.map m).elem
  rw [hm] at h
  have key {R : Type u} [CommRing R] {a b c d : R} (h : a = b * c) (h' : c * d = 1) :
      a * d = b := by
    rw [h, mul_assoc, h', mul_one]
  exact key (hθ c) h

end Universal

section General

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : ActedFunctor (affineGroupFunctor k H)} {V D : Prestack k}
  {ηD : (quotient A).animatedPoints ⟶ D.obj}

/-- The points of a quotient lift to dg points. -/
theorem exists_isResolvedLift_quotient (ηD : (quotient A).animatedPoints ⟶ D.obj) :
    ∃ s, IsResolvedLift (nerveMap A.torsorFunctor ≫ nerveMap (toBase k H)) ηD.left s :=
  exists_isResolvedLift (Over.w ηD)

variable {s : nerve A.QuotientPoint ⟶ (dgPoints D : SSet.{u + 1})}
  (hs : IsResolvedLift (nerveMap A.torsorFunctor ≫ nerveMap (toBase k H)) ηD.left s)
  [Algebra.FiniteType k H] {ηG : classifyingPoints k H ⟶ V.obj} (hG : IsClassifyingStack k H ηG)
  (hD : IsUniversalMapTo IsDerivedStack ηD)
  {δ : D ⟶ V} (hδ : leftFibrations (Hom.points δ))
  (hfac : ηD.left ≫ Hom.points δ = nerveMap A.torsorFunctor ≫ ηG.left)

include hs hG hD hδ hfac

/-- The universal point of a quotient comes from an initial dg point of the torsor. -/
theorem exists_isStronglyInitial_dgPoint_torsor {a : A.space.Elements} (ha : IsInitial a) :
    ∃ v : (dgPoints (torsor ηG δ) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v ∧
      (dgPointsMap (torsor.proj ηG δ)).app _ v =
        s.app (op ⦋0⦌) (nerveEquiv.symm (A.atlasFunctor.obj a)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory D.points := quasicategory_of_leftFibrations D.property
  obtain ⟨z, hz, hzw⟩ := exists_isStronglyInitial_torsor hG hD δ hδ hfac ha
  obtain ⟨d, hd⟩ : ∃ d : SSet.Edge ((Hom.points (torsor.proj ηG δ)).app _ z)
      ((dgPoints.point D).app _ (s.app (op ⦋0⦌) (nerveEquiv.symm (A.atlasFunctor.obj a)))),
      InfinityCat.IsInvertibleEdge d := by
    rw [hzw]
    exact hs.areNaturallyEquivalent.exists_edge (nerveEquiv.symm (A.atlasFunctor.obj a))
  exact exists_isStronglyInitial_dgPoint (isAffineMorphism_torsor_proj δ hG).1 hz d hd

end General

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {V D : Prestack k}
  {ηG : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ V.obj}
  (hG : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηG)
  {ηD : (quotient (scaledLine k)).animatedPoints ⟶ D.obj}
  (hD : IsUniversalMapTo IsDerivedStack ηD) {δ : D ⟶ V} (hδ : leftFibrations (Hom.points δ))
  (hfac : ηD.left ≫ Hom.points δ = nerveMap (scaledLine k).torsorFunctor ≫ ηG.left)

include hG hD hδ hfac

/-- **Negative characters have no sections** on the quotient of the line by scaling. -/
theorem subsingleton_sections_of_neg {χ : ℤ} (hχ : χ < 0)
    {M : FDComod.{u, u} k (AddMonoidAlgebra k ℤ)} (hM : (degreeZero M).IsWeightLine χ)
    {L : StableHomotopy (isStableCategory_qcoh V)}
    (hL : IsRepresentationClass ηG (degreeZero M) (sheafClass L.as.as)) :
    Subsingleton (unitObject D ⟶ (hoPull δ).obj L) := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift_quotient ηD
  obtain ⟨m, hm, hm'⟩ := exists_coordinateLoop k
  obtain ⟨v, hv, hvw⟩ := exists_isStronglyInitial_dgPoint_torsor hs hG hD hδ hfac
    (isInitialCoordinatePoint k)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, χ = -(n : ℤ) := ⟨χ.natAbs, by omega⟩
  exact subsingleton_sections_of_loop (by omega) hM hL hfac hs m hm'
    (fun r n hn h => eq_zero_of_mul_two_pow hn (h.trans (hm r)))
    (injective_sectionValue_torsor (isReductive_addMonoidAlgebra k ℤ) hG δ hv hvw _)

/-- **Functions on the quotient of the line by scaling** are constant. -/
theorem exists_pullFunction_toPoint (f : End (unitObject D)) :
    ∃ a : End (unitObject (Prestack.point k)), pullFunction (toPoint D) a = f := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift_quotient ηD
  obtain ⟨m, hm, -⟩ := exists_coordinateLoop k
  obtain ⟨v, hv, hvw⟩ := exists_isStronglyInitial_dgPoint_torsor hs hG hD hδ hfac
    (isInitialCoordinatePoint k)
  have hi := injective_sectionValue_torsor (isReductive_addMonoidAlgebra k ℤ) hG δ hv hvw
    (unitObject D)
  refine exists_pullFunction_eq_of_loop (B := (scaledLine k).torsorFunctor ⋙ toBase k _) hs
    (m := m) (fun r h => ?_) hi f
  exact exists_eq_C_of_comp (r := r) ((hm r).symm.trans h)

omit [IsAlgClosed k] in
/-- The universal point of the line, as an initial point of the torsor of the quotient. -/
theorem exists_isStronglyInitial_lineTorsor : ∃ z : (torsor ηG δ).points _⦋0⦌, IsStronglyInitial z ∧
    (torsor ηG δ).proj.app _ z = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k[X])) ∧ ∃ a : TrivialTorsors k (AddMonoidAlgebra k ℤ),
        (Hom.points (torsor.proj ηG δ ≫ δ)).app _ z =
          ηG.left.app (op ⦋0⦌) (nerveEquiv.symm a) := by
  obtain ⟨z, hz, hzw⟩ := exists_isStronglyInitial_torsor hG hD δ hδ hfac
    (isInitialCoordinatePoint k)
  refine ⟨z, hz, ?_, (scaledLine k).torsorFunctor.obj
    ((scaledLine k).atlasFunctor.obj (coordinatePoint k)), ?_⟩
  · have h₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Hom.points_proj (torsor.proj ηG δ)) (op ⦋0⦌)) z
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ηD) (op ⦋0⦌))
      (nerveEquiv.symm ((scaledLine k).atlasFunctor.obj (coordinatePoint k)))
    refine h₁.symm.trans ((congrArg (D.proj.app (op ⦋0⦌)) hzw).trans (h₂.trans ?_))
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op ⦋0⦌))
      (nerveEquiv.symm ((scaledLine k).atlasFunctor.obj (coordinatePoint k)))
    refine (congrArg ((Hom.points δ).app (op ⦋0⦌)) hzw).trans (h₁.trans ?_)
    exact congrArg (ηG.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {R : ColoursQCoh hq D ⥤ ColoursQCoh hq (Prestack.point k)}
  (adj : pullbackColourMap hq (toPoint D) ⊣ R)

include adj

/-- **Functions on the quotient of the line by scaling** are the ground field. -/
theorem isIso_unit_scaledLine : IsIso (adj.unit.app (𝟙_ _)) := by
  obtain ⟨η₀, h₀⟩ := exists_isClassifyingStack_trivial k
  obtain ⟨σ, -⟩ := exists_isExtension (h₀.2.2 D.obj D.property hD.2.1) ηD (linePoint 0)
  obtain ⟨z, hz, hz', -⟩ := exists_isStronglyInitial_lineTorsor hG hD hδ hfac
  exact isIso_unit_of_functions adj σ (fun n hn => subsingleton_unit_shift_hom_of_torsor
    (isReductive_addMonoidAlgebra k ℤ) hG δ hz hz' (map_one _) hn)
      (exists_pullFunction_toPoint hG hD hδ hfac)

/-- **Negative characters have no global sections** on the quotient of the line by scaling. -/
theorem isZero_sections_scaledLine {χ : ℤ} (hχ : χ < 0) {c : SheafClasses V}
    (hc : ∀ M : ComoduleComplex k _, M.IsWeightLine χ → IsRepresentationClass ηG M c)
    {F : ColoursQCoh hq D} (hF : toSkeleton F = pullbackClass δ c) : IsZero (R.obj F) := by
  obtain ⟨z, hz, hz', a, ha⟩ := exists_isStronglyInitial_lineTorsor hG hD hδ hfac
  have : Subsingleton (𝟙_ (ColoursQCoh hq D) ⟶ F) := by
    obtain ⟨M, hM⟩ := exists_isWeightLine_degreeZero (k := k) χ
    obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
    have h := subsingleton_sections_of_neg hG hD hδ hfac hχ hM (L := hoObj x) (hc _ hM)
    obtain ⟨i⟩ := nonempty_toColours_unitObject_iso hq D
    obtain ⟨j⟩ : Nonempty ((toColours hq D).obj ((hoPull δ).obj (hoObj x)) ≅ F) :=
      CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
        ((pullbackClass_sheafClass δ x).symm.trans hF.symm)
    exact (i.homCongr j).subsingleton_congr.1
      (Functor.FullyFaithful.ofFullyFaithful (toColours hq D)).homEquiv.symm.subsingleton
  refine isZero_sections adj fun n hn => subsingleton_unit_shift_hom_of_torsor
    (isReductive_addMonoidAlgebra k ℤ) hG δ hz hz' ?_ hn
  rw [hF, pullbackClass_pullbackClass]
  exact pullbackClass_eq_one_of_isStronglyInitial hG hz ha hc

end SatakeTheory.MainEquivalence

end
