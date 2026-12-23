import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.SatakeTheory.DeRhamLine.ActionSingle
import Canon.Lemmas.SatakeTheory.DeRhamLine.ConeResolution

/-!
# Resolving complexes of Weyl modules by modules with connection

A complex of modules over the Weyl algebra of the line is quasi-isomorphic to the cone of
`x ⊗ 1 - 1 ⊗ x` on the polynomials with coefficients in it, with its connection.  This resolution
is natural.

## Main definitions and results

* `SatakeTheory.DeRhamLine.lineResolution k`: the functor to modules with connection;
* `SatakeTheory.DeRhamLine.lineResolutionHom k`: the natural map to the complex;
* `SatakeTheory.DeRhamLine.quasiIso_toComplex`: it is a quasi-isomorphism.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ConnectionModule SatakeTheory.ConnectionModule
  DirectSum

namespace SatakeTheory.DeRhamLine

variable {k : Type u} [Field k]

section Underlying

variable {A : Type u} [Ring A] [Algebra k A] (K L : ChainComplex (ModuleCat.{u} A) ℤ)

/-- A complex of modules, as a semifree complex of vector spaces. -/
abbrev underlyingTotal : (ActionEntry.underlying (k := k) (.inr K)).toDGModule ≅ total k K :=
  (ActionEntry.underlyingIso (.inr K)).symm

theorem elements_operator (a : A)
    (v : (ActionEntry.underlying (k := k) (.inr K)).toDGModule.carrier) :
    elements (underlyingTotal K).hom ((ActionEntry.operator a (.inr K)).toLinearMap v) =
      a • elements (underlyingTotal K).hom v := by
  have h : ActionEntry.operator a (.inr K) ≫ (underlyingTotal (k := k) K).hom =
      (underlyingTotal K).hom ≫ totalScale a K :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))))
  exact congrArg (fun f : (ActionEntry.underlying (k := k) (.inr K)).toDGModule ⟶ total k K =>
    f.toLinearMap v) h

variable {K L}

theorem elements_underlyingMap (f : K ⟶ L)
    (v : (ActionEntry.underlying (k := k) (.inr K)).toDGModule.carrier) :
    elements (underlyingTotal L).hom ((underlyingMap (k := k) f).toLinearMap v) =
      totalMap f (elements (underlyingTotal K).hom v) := by
  have h : underlyingMap (k := k) f ≫ (underlyingTotal L).hom =
      (underlyingTotal K).hom ≫ totalHom f :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))))
  exact congrArg (fun f : (ActionEntry.underlying (k := k) (.inr K)).toDGModule ⟶ total k L =>
    f.toLinearMap v) h

end Underlying

/-- The coordinate of the line. -/
def lineCoordinate (k : Type u) [Field k] : (polynomialDGAlgebra k 1).1.obj.carrier :=
  (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)

theorem isCoordinate_lineCoordinate :
    DGDerivation.IsCoordinate (lineDerivation k) (lineCoordinate k) where
  mem := CommDGAlgCat.mem_degreeZeroDeg_zero _
  d_eq_zero := rfl
  map_eq_one := MvPolynomial.pderiv_X_self 0

/-- The powers of the coordinate are a basis of the functions on the line. -/
def powerBasis (k : Type u) [Field k] :
    Module.Basis ℕ k (polynomialDGAlgebra k 1).1.obj.carrier :=
  (MvPolynomial.basisMonomials (Fin 1) k).reindex (Finsupp.uniqueEquiv (0 : Fin 1))

theorem powerBasis_apply (m : ℕ) : powerBasis k m = lineCoordinate k ^ m := by
  refine (Module.Basis.reindex_apply _ _ m).trans ?_
  rw [MvPolynomial.coe_basisMonomials]
  exact (congrArg (MvPolynomial.monomial · (1 : k)) (Finsupp.ext fun j => by
    rw [Subsingleton.elim j 0]; simp)).trans MvPolynomial.X_pow_eq_monomial.symm

/-- The differential of the complex of a module with connection, on elements. -/
theorem val_d_toWeylComplex (M : ConnectionModule (lineDerivation k)) {m n : ℤ} (h : n + 1 = m)
    (z : M.piece m) : (show M.piece n from (((toWeylComplex k).obj M).d m n).hom z).1 =
      M.toSemifree.toDGModule.d z.1 := by
  subst h
  change (show M.piece n from
    (ChainComplex.of.d M.weylPiece M.weylBoundary (n + 1) n).hom z).1 = _
  rw [ChainComplex.of_d]
  rfl

/-- One degree of the differential of a complex. -/
theorem totalDifferential_apply {A : Type u} [Ring A] (K : ChainComplex (ModuleCat.{u} A) ℤ)
    (v : ⨁ n, K.X n) (n : ℤ) : totalDifferential K v n = K.d (n + 1) n (v (n + 1)) := by
  induction v using total_induction with
  | h₀ => simp
  | h₂ y z hy hz =>
    rw [map_add, DirectSum.add_apply, hy, hz, DirectSum.add_apply, map_add]
  | h₁ m y =>
    rw [totalDifferential_term]
    obtain rfl | h := eq_or_ne (m - 1) n
    · have h : ∀ l, l = m → K.d m (m - 1) y = K.d l (m - 1) (term K m y l) := by
        rintro _ rfl
        rw [DirectSum.lof_apply]
      exact (DirectSum.lof_apply (R := A) (M := fun n => K.X n) (m - 1) _).trans
        (h _ (sub_add_cancel m 1))
    · have h₁ : term K m y (n + 1) = 0 := DirectSum.of_eq_of_ne _ _ _ fun h' => h (by omega)
      have h₂ : term K (m - 1) (K.d m (m - 1) y) n = 0 := DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
      rw [h₁, h₂, map_zero]

/-- An additive map of modules over the Weyl algebra that commutes with the functions and with the
derivation is linear. -/
theorem map_weyl_smul {M M' : Type u} [AddCommGroup M] [Module (WeylAlgebra k (Fin 1)) M]
    [AddCommGroup M'] [Module (WeylAlgebra k (Fin 1)) M'] (f : M →+ M')
    (hp : ∀ (p : MvPolynomial (Fin 1) k) (x : M),
      f (WeylAlgebra.ofPolynomial p • x) = WeylAlgebra.ofPolynomial p • f x)
    (hD : ∀ x, f ((WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • x) =
      (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • f x)
    (w : WeylAlgebra k (Fin 1)) (x : M) : f (w • x) = w • f x := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylAlgebra.Rel k (Fin 1)) w
  induction w using FreeAlgebra.induction generalizing x with
  | grade0 c =>
    rw [AlgHom.commutes, ← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1))]
    exact hp _ x
  | grade1 g =>
    rcases g with i | i
    · obtain rfl := Subsingleton.elim i 0
      change f (WeylAlgebra.X 0 • x) = WeylAlgebra.X 0 • f x
      rw [← WeylAlgebra.ofPolynomial_X]
      exact hp _ x
    · obtain rfl := Subsingleton.elim i 0
      exact hD x
  | mul a b ha hb => rw [map_mul, mul_smul, ha, hb, mul_smul]
  | add a b ha hb => rw [map_add, add_smul, map_add, ha, hb, add_smul]

/-- Complexes of Weyl modules, resolved by modules with connection on the line. -/
abbrev lineResolution (k : Type u) [Field k] :
    ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ ⥤ ConnectionModule (lineDerivation k) :=
  singleResolution k isCoordinate_lineCoordinate (WeylAlgebra.D_mul_X_self_eq 0)

variable (K : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ)

/-- The element of a complex given by one of its resolution. -/
def lineValue : ((lineResolution k).obj K).toSemifree.toDGModule.carrier →+ ⨁ n, K.X n :=
  coneValue (R := (polynomialDGAlgebra k 1).1) (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1))
    (underlyingTotal K).hom isCoordinate_lineCoordinate
      (ActionEntry.operator_comm (WeylAlgebra.D_mul_X_self_eq 0) K)

theorem elements_operator_X
    (v : (ActionEntry.underlying (k := k) (.inr K)).toDGModule.carrier) :
    elements (underlyingTotal K).hom
        ((ActionEntry.operator (WeylAlgebra.X 0) (.inr K)).toLinearMap v) =
      WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1) (MvPolynomial.X 0) •
        elements (underlyingTotal K).hom v :=
  (elements_operator K _ v).trans
    (congrArg (· • elements (underlyingTotal K).hom v) (WeylAlgebra.ofPolynomial_X 0).symm)

/-- The map from the resolution in one degree. -/
def resolutionPart (n : ℤ) : ((lineResolution k).obj K).piece n →+ K.X n :=
  (DirectSum.component (WeylAlgebra k (Fin 1)) ℤ (fun n => K.X n) n).toAddMonoidHom.comp
    ((lineValue K).comp (((lineResolution k).obj K).toSemifree.toDGModule.deg n).subtype)

theorem resolutionPart_smul (n : ℤ) (w : WeylAlgebra k (Fin 1))
    (z : ((lineResolution k).obj K).weylPiece n) :
    resolutionPart K n (w • z) = w • resolutionPart K n z := by
  refine map_weyl_smul (M := ((lineResolution k).obj K).weylPiece n) (M' := K.X n)
    (resolutionPart K n) (fun p x => ?_) (fun x => ?_) w z
  · refine (congrArg (resolutionPart K n)
      ((((lineResolution k).obj K).pieceConnection n).ofPolynomial_smul_section p x)).trans ?_
    refine (congrArg (fun v : ⨁ n, K.X n => v n) (coneValue_smul (R := (polynomialDGAlgebra k 1).1)
      (ρ := WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)) p _)).trans ?_
    exact (DirectSum.component (WeylAlgebra k (Fin 1)) ℤ (fun n => K.X n) n).map_smul _ _
  · refine (congrArg (resolutionPart K n)
      ((((lineResolution k).obj K).pieceConnection n).D_smul_section 0 x)).trans ?_
    refine (congrArg (fun v : ⨁ n, K.X n => v n) (coneValue_del (R := (polynomialDGAlgebra k 1).1)
      (ρ := WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)) (fun r => ?_)
        (elements_operator K _) _)).trans ?_
    · exact WeylAlgebra.D_mul_ofPolynomial 0 r
    · exact (DirectSum.component (WeylAlgebra k (Fin 1)) ℤ (fun n => K.X n) n).map_smul _ _

/-- The resolution of a complex of Weyl modules by a module with connection. -/
def toComplex : (toWeylComplex k).obj ((lineResolution k).obj K) ⟶ K where
  f n := ModuleCat.ofHom (X := ((lineResolution k).obj K).weylPiece n)
    { toFun := resolutionPart K n
      map_add' := map_add (resolutionPart K n)
      map_smul' := resolutionPart_smul K n }
  comm' m n h := by
    obtain rfl : n + 1 = m := h
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    refine (totalDifferential_apply K _ n).symm.trans (Eq.symm ?_)
    exact congrArg (fun v : ⨁ n, K.X n => v n) ((congrArg (lineValue K)
      (val_d_toWeylComplex ((lineResolution k).obj K) rfl z)).trans (coneValue_d
        CommDGAlgCat.mem_degreeZeroDeg_zero (fun _ => rfl) (elements_operator_X K) _))

/-- **It is a quasi-isomorphism.** -/
theorem quasiIso_toComplex : QuasiIso (toComplex K) := by
  refine ⟨fun n => (HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n + 1) n (n - 1)
    (ChainComplex.prev ℤ n) (ChainComplex.next ℤ n)).2 ⟨fun m hm => ?_, fun z m hz hzm => ?_⟩⟩
  · obtain ⟨z, hz, hzd, hzm⟩ := exists_cycle (R := (polynomialDGAlgebra k 1).1)
      (ρ := WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)) (ht := isCoordinate_lineCoordinate)
      (hDX := ActionEntry.operator_comm (WeylAlgebra.D_mul_X_self_eq 0) K)
      (e := underlyingTotal K) m hm
    refine ⟨(⟨z, hz⟩ : ((lineResolution k).obj K).piece n), 0, Subtype.ext ((val_d_toWeylComplex
      ((lineResolution k).obj K) (sub_add_cancel n 1) ⟨z, hz⟩).trans hzd), ?_⟩
    rw [map_zero, add_zero]
    refine Eq.symm ((congrArg (fun v : ⨁ n, K.X n => v n) hzm).trans ?_)
    exact DirectSum.lof_apply (R := WeylAlgebra k (Fin 1)) (M := fun n => K.X n) n m
  · obtain ⟨z', hz', hz'd⟩ := exists_boundary (R := (polynomialDGAlgebra k 1).1)
      (ρ := WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)) (ht := isCoordinate_lineCoordinate)
      (hDX := ActionEntry.operator_comm (WeylAlgebra.D_mul_X_self_eq 0) K)
      (e := underlyingTotal K) (powerBasis k) powerBasis_apply (elements_operator_X K)
      (show ((lineResolution k).obj K).piece n from z).2
      ((val_d_toWeylComplex ((lineResolution k).obj K) (sub_add_cancel n 1) z).symm.trans
        (congrArg Subtype.val hz)) m hzm
    exact ⟨(⟨z', hz'⟩ : ((lineResolution k).obj K).piece (n + 1)), Subtype.ext
      (hz'd.symm.trans (val_d_toWeylComplex ((lineResolution k).obj K) rfl ⟨z', hz'⟩).symm)⟩

variable (k) in
/-- **The resolution is natural.** -/
def lineResolutionHom : lineResolution k ⋙ toWeylComplex k ⟶ 𝟭 _ where
  app K := toComplex K
  naturality K L f := HomologicalComplex.Hom.ext (funext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun z => congrArg (fun v : ⨁ n, L.X n => v n)
      (coneValue_map (R := (polynomialDGAlgebra k 1).1)
        (ρ := WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)) (elements_underlyingMap f)
          (fst_singleResolution_map isCoordinate_lineCoordinate (WeylAlgebra.D_mul_X_self_eq 0) f
            (show ((lineResolution k).obj K).piece n from z).1))))

end SatakeTheory.DeRhamLine
