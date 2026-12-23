import Canon.Lemmas.OblomkovRozansky.BlockAction
import Canon.Lemmas.OblomkovRozansky.SliceModel
import Canon.OblomkovRozansky.FreeHilbert
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The infinitesimal action on the functions of the triples

The Lie algebra of the unipotent radical of `B` acts on the regular functions of the triples
`(X, Y, v)` by derivations with `D Z = Z E - E Z` and `D v = -E v`, `E` the matrix unit of the root
(`rootDerivation`). They extend to the functions on an intersection of chart opens, whose
Chevalley–Eilenberg complex is therefore a slice complex (`exists_isSliceComplex_chartOpen`).
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-- The infinitesimal action of a root on functions preserves the regular ones. -/
theorem lie_mem_functions (a : Root n 1) {f : FreeTriple n → ℂ} (hf : f ∈ functions n) :
    (freeTripleSpace n).lie 1 a f ∈ functions n :=
  regularMaps_complex.1 (BorelSpace.lie_mem_regularMaps (S := freeTripleSpace n)
    isRationalRep_trivial a (regularMaps_complex.2 hf))

/-- The infinitesimal action of a root on the regular functions of the triples. -/
def rootDerivation (a : Root n 1) : Derivation ℂ (functions n) (functions n) :=
  Derivation.mk'
    { toFun := fun f => ⟨(freeTripleSpace n).lie 1 a (f : FreeTriple n → ℂ), lie_mem_functions a f.2⟩
      map_add' := fun f g => Subtype.ext <| BorelSpace.lie_add (S := freeTripleSpace n)
        isRationalRep_trivial a (regularMaps_complex.2 f.2) (regularMaps_complex.2 g.2)
      map_smul' := fun c f => Subtype.ext <| BorelSpace.lie_smul (S := freeTripleSpace n)
        isRationalRep_trivial a c (regularMaps_complex.2 f.2) }
    fun f g => Subtype.ext <| by
      refine (BorelSpace.lie_bilinear (S := freeTripleSpace n) isRationalRep_trivial
        isRationalRep_trivial (LinearMap.mul ℂ ℂ) (fun _ _ _ => rfl) a
        (regularMaps_complex.2 f.2) (regularMaps_complex.2 g.2)).trans ?_
      funext p
      exact (add_comm _ _).trans (congrArg₂ (· + ·) rfl (mul_comm _ _))

/-- The derivative of a quadratic curve. -/
theorem curveDeriv_quadratic {V : Type*} [AddCommGroup V] [Module ℂ V] {c : ℂ → V} (x y z : V)
    (h : ∀ t, c t = x + t • y + (t * t) • z) : curveDeriv c = y := by
  refine curveDeriv_eq fun φ => ?_
  simp only [h, map_add, map_smul, smul_eq_mul]
  simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (φ y)).const_add (φ x) |>.fun_add
    (((hasDerivAt_id (0 : ℂ)).fun_mul (hasDerivAt_id (0 : ℂ))).mul_const (φ z))

/-- The translation of a triple along a root. -/
theorem rootSubgroup_inv_smul (a : Root n 1) (t : ℂ) (p : FreeTriple n) :
    (∀ b, ((rootSubgroup (G := Unit) a t)⁻¹ • p).pair b =
      transvection a.row a.col (-t) * p.pair b * transvection a.row a.col t) ∧
    ((rootSubgroup (G := Unit) a t)⁻¹ • p).v = transvection a.row a.col (-t) *ᵥ p.v := by
  obtain ⟨k, i, j, h⟩ := a
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rw [rootSubgroup_inv]
  refine ⟨fun b => ?_, ?_⟩
  · rw [pair_smul]
    fin_cases b <;>
      simp [pairFactor, conj, rootSubgroup, borelTransvection, matrixPart]
  · rw [v_smul]
    simp [rootSubgroup, borelTransvection, matrixPart]

/-- The derivation of a root on a matrix of the triple. -/
theorem rootDerivation_genericPair (a : Root n 1) (b : Fin 2) :
    (genericPair n b).map (rootDerivation a) =
      genericPair n b * Matrix.single a.row a.col 1 - Matrix.single a.row a.col 1 *
        genericPair n b := by
  set E : Matrix (Fin n) (Fin n) ℂ := Matrix.single a.row a.col 1 with hE
  refine Matrix.ext fun r c => Subtype.ext (funext fun p => ?_)
  have hcurve := curveDeriv_quadratic (fun q : FreeTriple n => q.pair b r c)
    (fun q => (q.pair b * E - E * q.pair b) r c) (fun q => (-(E * q.pair b * E)) r c)
    (c := fun t (q : FreeTriple n) => ((rootSubgroup (G := Unit) a t)⁻¹ • q).pair b r c) fun t => by
      funext q
      have ht : ∀ s : ℂ, Matrix.single a.row a.col s = s • E := fun s => by
        rw [hE, Matrix.smul_single, smul_eq_mul, mul_one]
      simp only [(rootSubgroup_inv_smul a t q).1, transvection, ht, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
  have hval : evalAt p (rootDerivation a (genericPair n b r c)) =
      (p.pair b * E - E * p.pair b) r c := congrFun hcurve p
  refine hval.trans ?_
  change _ = evalAt p ((genericPair n b * Matrix.single a.row a.col (1 : functions n) -
    Matrix.single a.row a.col (1 : functions n) * genericPair n b) r c)
  simp [hE, ← map_genericPair p, Matrix.mul_apply, Matrix.single_apply, apply_ite (evalAt p)]

/-- The derivation of a root on the vector of the triple. -/
theorem rootDerivation_vecEntry (a : Root n 1) :
    rootDerivation a ∘ vecEntry = -(Matrix.single a.row a.col 1 *ᵥ vecEntry (n := n)) := by
  set E : Matrix (Fin n) (Fin n) ℂ := Matrix.single a.row a.col 1 with hE
  funext r
  refine Subtype.ext (funext fun p => ?_)
  have hcurve := curveDeriv_quadratic (fun q : FreeTriple n => q.v r)
    (fun q => -(E *ᵥ q.v) r) 0
    (c := fun t (q : FreeTriple n) => ((rootSubgroup (G := Unit) a t)⁻¹ • q).v r) fun t => by
      funext q
      have ht : Matrix.single a.row a.col (-t) = -t • E := by
        rw [hE, Matrix.smul_single, smul_eq_mul, mul_one]
      simp [(rootSubgroup_inv_smul a t q).2, transvection, ht, add_mulVec, smul_mulVec, neg_mulVec]
  have hval : evalAt p (rootDerivation a (vecEntry r)) = -(E *ᵥ p.v) r := congrFun hcurve p
  refine hval.trans ?_
  change _ = evalAt p ((-(Matrix.single a.row a.col (1 : functions n) *ᵥ vecEntry)) r)
  simp [hE, Matrix.mulVec, dotProduct, Matrix.single_apply, apply_ite (evalAt p)]
  rfl

variable {T : Finset (Fin n → List (Fin 2))} {w : Fin n → List (Fin 2)} {L : Type*} [CommRing L]
  [Algebra ℂ L] [Algebra (functions n) L] [IsScalarTower ℂ (functions n) L]
  [IsLocalization.Away (∏ w ∈ T, chartMinor w : functions n) L]

omit [Algebra ℂ L] [IsScalarTower ℂ (functions n) L] in
/-- The word matrices of the generic triple on an intersection of chart opens have unit minor
products. -/
theorem isUnit_cornerMinors_chartRing (hw : w ∈ T) :
    IsUnit (cornerMinors (wordMatrix
      (fun b => (genericPair n b).map (algebraMap (functions n) L))
      (algebraMap (functions n) L ∘ vecEntry) w)) := by
  rw [cornerMinors_wordMatrix_map]
  exact isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem chartMinor hw))
    (IsLocalization.Away.algebraMap_isUnit _)

/-- The entries of the triple and the inverses of the minor products generate the functions on an
intersection of chart opens. -/
theorem adjoin_chartRing :
    Algebra.adjoin ℂ
      (Set.range (fun p : Fin 2 × Fin n × Fin n =>
          (genericPair n p.1).map (algebraMap (functions n) L) p.2.1 p.2.2) ∪
        Set.range (algebraMap (functions n) L ∘ vecEntry) ∪
        {Ring.inverse (cornerMinors (wordMatrix
          (fun b => (genericPair n b).map (algebraMap (functions n) L))
          (algebraMap (functions n) L ∘ vecEntry) w))} ∪
        (fun w' => Ring.inverse (cornerMinors (wordMatrix
          (fun b => (genericPair n b).map (algebraMap (functions n) L))
          (algebraMap (functions n) L ∘ vecEntry) w'))) '' (T : Set _)) = ⊤ := by
  set φ := algebraMap (functions n) L
  set S := Algebra.adjoin ℂ
      (Set.range (fun p : Fin 2 × Fin n × Fin n => (genericPair n p.1).map φ p.2.1 p.2.2) ∪
        Set.range (φ ∘ vecEntry) ∪
        {Ring.inverse (cornerMinors (wordMatrix (fun b => (genericPair n b).map φ)
          (φ ∘ vecEntry) w))} ∪
        (fun w' => Ring.inverse (cornerMinors (wordMatrix (fun b => (genericPair n b).map φ)
          (φ ∘ vecEntry) w'))) '' (T : Set _))
  have hφ : ∀ f, φ f ∈ S := by
    rintro ⟨f, hf⟩
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨q, rfl⟩ | ⟨i, rfl⟩
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨q, rfl⟩)))
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    | algebraMap c =>
      rw [show (⟨algebraMap ℂ (FreeTriple n → ℂ) c, _⟩ : functions n) =
        algebraMap ℂ (functions n) c from rfl,
        ← IsScalarTower.algebraMap_apply ℂ (functions n) L]
      exact S.algebraMap_mem c
    | add x y hx hy ihx ihy => exact map_add φ ⟨x, hx⟩ ⟨y, hy⟩ ▸ add_mem ihx ihy
    | mul x y hx hy ihx ihy => exact map_mul φ ⟨x, hx⟩ ⟨y, hy⟩ ▸ mul_mem ihx ihy
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨k, f, hk⟩ := IsLocalization.Away.surj (∏ w' ∈ T, chartMinor w' : functions n) z
  have hu : IsUnit (φ (∏ w' ∈ T, chartMinor w')) := IsLocalization.Away.algebraMap_isUnit _
  have hinv : Ring.inverse (φ (∏ w' ∈ T, chartMinor w')) ∈ S := by
    have e : φ (∏ w' ∈ T, chartMinor w') *
        ∏ w' ∈ T, Ring.inverse (cornerMinors (wordMatrix (fun b => (genericPair n b).map φ)
          (φ ∘ vecEntry) w')) = 1 := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun w' hw' => ?_
      rw [chartMinor, ← cornerMinors_wordMatrix_map]
      exact Ring.mul_inverse_cancel _ (isUnit_cornerMinors_chartRing hw')
    rw [show Ring.inverse (φ (∏ w' ∈ T, chartMinor w')) = _ from
      (left_inv_eq_right_inv (Ring.inverse_mul_cancel _ hu) e)]
    exact prod_mem fun w' hw' => Algebra.subset_adjoin (Or.inr ⟨w', hw', rfl⟩)
  rw [show z = φ f * Ring.inverse (φ (∏ w' ∈ T, chartMinor w')) ^ k by
    rw [← hk, mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ hu, one_pow, mul_one]]
  exact mul_mem (hφ f) (pow_mem hinv k)

omit [IsScalarTower ℂ (functions n) L] in
/-- An extension of the infinitesimal action turns the generic pair. -/
theorem map_rootDerivation_genericPair {a : Unit × PosRoot n} {D : Derivation ℂ L L}
    (hD : ∀ f, D (algebraMap (functions n) L f) =
      algebraMap (functions n) L (rootDerivation ⟨0, a.2.1.1, a.2.1.2, a.2.2⟩ f)) (b : Fin 2) :
    ((genericPair n b).map (algebraMap (functions n) L)).map D =
      (genericPair n b).map (algebraMap (functions n) L) * Matrix.single a.2.1.1 a.2.1.2 1 -
        Matrix.single a.2.1.1 a.2.1.2 1 * (genericPair n b).map (algebraMap (functions n) L) := by
  have h := rootDerivation_genericPair ⟨0, a.2.1.1, a.2.1.2, a.2.2⟩ b
  ext r c
  rw [Matrix.map_apply, Matrix.map_apply, hD, ← Matrix.map_apply (f := rootDerivation _), h,
    ← Matrix.map_apply (f := algebraMap (functions n) L)]
  simp [Matrix.mul_apply, Matrix.single_apply, apply_ite (algebraMap (functions n) L)]

omit [IsScalarTower ℂ (functions n) L] in
/-- An extension of the infinitesimal action turns the generic vector. -/
theorem map_rootDerivation_vecEntry {a : Unit × PosRoot n} {D : Derivation ℂ L L}
    (hD : ∀ f, D (algebraMap (functions n) L f) =
      algebraMap (functions n) L (rootDerivation ⟨0, a.2.1.1, a.2.1.2, a.2.2⟩ f)) :
    D ∘ (algebraMap (functions n) L ∘ vecEntry) =
      -(Matrix.single a.2.1.1 a.2.1.2 1 *ᵥ (algebraMap (functions n) L ∘ vecEntry)) := by
  funext r
  rw [Function.comp_apply, Function.comp_apply, hD,
    show rootDerivation _ (vecEntry r) = _ from
      congrFun (rootDerivation_vecEntry ⟨0, a.2.1.1, a.2.1.2, a.2.2⟩) r]
  simp [Matrix.mulVec, dotProduct, Matrix.single_apply, apply_ite (algebraMap (functions n) L)]

/-- **The slice complex of an intersection of chart opens.** -/
theorem exists_isSliceComplex_chartOpen (hw : w ∈ T) :
    ∃ D : Unit × PosRoot n → Derivation ℂ L L,
      (∀ a f, D a (algebraMap (functions n) _ f) =
        algebraMap (functions n) _ (rootDerivation ⟨0, a.2.1.1, a.2.1.2, a.2.2⟩ f)) ∧
      ∃ C β γ S₀, IsSliceComplex (SliceModel.parity L n) (SliceModel.differential D)
        (SliceModel.euler C) β γ (SliceModel.thetaMatrix L n) S₀ := by
  choose D hD using fun a : Unit × PosRoot n =>
    exists_derivation_localization (Submonoid.powers (∏ w' ∈ T, chartMinor w' : functions n))
      L (rootDerivation ⟨0, a.2.1.1, a.2.1.2, a.2.2⟩)
  have hgen := adjoin_chartRing (L := L) (T := T) (w := w)
  have hT : ∀ w' ∈ (T : Set (Fin n → List (Fin 2))), _ :=
    fun w' hw' => isUnit_cornerMinors_chartRing (L := L) (Finset.mem_coe.1 hw')
  exact ⟨D, hD, _, _, _, _, SliceModel.isSliceComplex_triple (D := D) (w := w)
    (T := (T : Set (Fin n → List (Fin 2))))
    (Z := fun b => (genericPair n b).map (algebraMap (functions n) L))
    (v := algebraMap (functions n) L ∘ vecEntry)
    (fun a b => map_rootDerivation_genericPair (hD a) b)
    (fun a => map_rootDerivation_vecEntry (hD a))
    (isUnit_cornerMinors_chartRing hw) hT hgen⟩

end OblomkovRozansky
