import Canon.Lemmas.FurtherTheory.EquivariantSplitting.TorusForm
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FixedPointFibre
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StableFibre
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TwoStrandValues
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.ChartSections
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CochainDescent
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrictLocalization
import Canon.OblomkovRozansky.Descent.Sanity

/-!
# Tests of the descent of complexes

A complex of equivariant bundles whose differential commutes with `B` descends to itself, and this
determines the functor.  On a factorization with corrections it is given by the cochains of the
unipotent radical that the torus fixes.  So the restriction of the standard representation to the
torus, with the matrix units of the roots as corrections, descends to the standard bundle.

An equivariant bundle descends to a sheaf with the same fibres.  The Koszul complex `[f, 0]` of a
function descends to the structure sheaf of the zeros of `f`, for example to that of the triples
where two eigenvalues of `X` agree.  So for `GL₁` the Koszul complex of the coordinate of the vector
descends to zero, although it is not contractible.
-/

noncomputable section

open CategoryTheory FurtherTheory MatrixFactorization MatrixFactorization.BorelSpace FurtherNotions
open FurtherTheory.StableFibre
open FurtherTheory.TwoStrands (koszulComplex koszulObj)

namespace OblomkovRozansky.DerivedDescentSanity

open FreeTriple (entry evalAt functions vecEntry)

variable {n : ℕ}

/-! ### The property that determines the functor -/

/-- A strictly equivariant factorization descends to the complex of its regular sections, naturally
in the equivariant maps. -/
theorem strict_to_sections : Nonempty (strictInclusion (freeTripleSpace n) (fun _ => 0) ⋙
    derivedDescent n ≅ equivariantSections n ⋙ (stableQuasiIsos n).Q) :=
  ⟨strictDescentIso n⟩

/-- Only one functor extends the descent of the strictly equivariant factorizations. -/
theorem unique_extension
    (F : LargeHomotopyCategory (freeTripleSpace n) (fun _ => 0) (split := false) ⥤
      DerivedCategory n)
    (h : Nonempty (strictInclusion (freeTripleSpace n) (fun _ => 0) ⋙ F ≅
      equivariantSections n ⋙ (stableQuasiIsos n).Q)) : Nonempty (F ≅ derivedDescent n) :=
  h.map fun i => Localization.liftNatIso (strictInclusion (freeTripleSpace n) fun _ => 0)
    ((MorphismProperty.isomorphisms _).inverseImage (strictInclusion (freeTripleSpace n) _)) _ _ F
    (derivedDescent n) (i ≪≫ (strictDescentIso n).symm)

/-- On all factorizations the descent is given by the torus-invariant Chevalley–Eilenberg cochains
of the unipotent radical. -/
theorem value_by_cochains (P : MixedFactorization (freeTripleSpace n) fun _ => 0) :
    Nonempty ((derivedDescent n).obj ((CategoryTheory.Quotient.functor _).obj P) ≅
      (stableQuasiIsos n).Q.obj ((descent n).obj P)) :=
  ⟨(derivedDescentIso n).app _⟩

/-! ### Equivariant bundles -/

section Bundles

variable {U : Type} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ (EquivGroup Unit n 1) U)
  (hρ : IsRationalRep unitFunctions ρ) (p : FreeTriple n)

/-- The equivariant bundle of a representation of `B × T_sc` descends to itself. -/
theorem bundle_to_itself : Nonempty ((derivedDescent n).obj
    ((CategoryTheory.Quotient.functor _).obj (bundleObj ρ hρ)) ≅ (stableQuasiIsos n).Q.obj
      ((FreeHilbertComplexSanity.structureSheaf n).tensorRep ρ hρ)) := by
  obtain ⟨i⟩ := value_by_cochains (bundleObj ρ hρ)
  exact (DescentSanity.bundle_to_itself ρ hρ).map (i ≪≫ ·)

/-- The sections of a bundle. -/
abbrev bundleSections : PeriodicComplex n :=
  sectionsComplex (bundleObj ρ hρ) (isStrict_bundleObj ρ hρ)

theorem differential_bundleSections (m : (bundleSections ρ hρ).carrier) :
    (bundleSections ρ hρ).differential m = 0 :=
  Subtype.ext (funext fun z => LinearMap.congr_fun (congrFun (diff_bundleObj ρ hρ ∅) z) (m.1 z))

/-- The value of a section at a triple. -/
def evalSection : cycles (bundleSections ρ hρ) →ₗ[ℂ] U where
  toFun m := m.1.1 p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The constant section. -/
def constSection (u : U) : cycles (bundleSections ρ hρ) :=
  ⟨⟨fun _ => u, const_mem_regularMaps u⟩, differential_bundleSections ρ hρ _⟩

theorem sub_const_mem {m : (freeTripleSpace n).Point → U}
    (hm : m ∈ regularMaps (freeTripleSpace n).ring U) :
    (⟨fun z => m z - m p, sub_mem hm (const_mem_regularMaps _)⟩ : (bundleSections ρ hρ).carrier) ∈
      trivialCycles (bundleSections ρ hρ) p := by
  suffices h : ∃ h, (⟨fun z => m z - m p, h⟩ : (bundleSections ρ hρ).carrier) ∈
      trivialCycles (bundleSections ρ hρ) p from h.2
  refine regularMaps_induction (P := fun m => ∃ h, (⟨fun z => m z - m p, h⟩ :
    (bundleSections ρ hρ).carrier) ∈ trivialCycles (bundleSections ρ hρ) p) hm (fun a ha v => ?_)
      fun f g ⟨hf, h⟩ ⟨hg, h'⟩ => ?_
  · let b : functions n := ⟨a, ha⟩ - algebraMap ℂ _ (a p)
    have e : (fun z => a z • v - a p • v) = fun z => b.1 z • v :=
      funext fun z => (sub_smul _ _ v).symm
    have hb : (fun z => a z • v - a p • v) ∈ regularMaps (freeTripleSpace n).ring U :=
      e ▸ smul_vec_mem_regularMaps b.2 v
    have e' : (⟨fun z => a z • v - a p • v, hb⟩ : (bundleSections ρ hρ).carrier) =
      b • (constSection ρ hρ v).1 := Subtype.ext e
    exact ⟨hb, e' ▸ smul_mem_trivialCycles (P := bundleSections ρ hρ) (p := p) (a := b)
      (sub_self (a p)) (constSection ρ hρ v).2⟩
  · have e : (fun z => f z + g z - (f p + g p)) = (fun z => f z - f p) + fun z => g z - g p :=
      funext fun z => add_sub_add_comm _ _ _ _
    have e' : (⟨_, e ▸ add_mem hf hg⟩ : (bundleSections ρ hρ).carrier) = ⟨_, hf⟩ + ⟨_, hg⟩ :=
      Subtype.ext e
    exact ⟨_, e' ▸ add_mem h h'⟩

theorem ker_evalSection : LinearMap.ker (evalSection ρ hρ p) =
    (trivialCycles (bundleSections ρ hρ) p).comap (cycles (bundleSections ρ hρ)).subtype := by
  ext m
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have e : m.1 = ⟨fun z => m.1.1 z - m.1.1 p, sub_mem m.1.2 (const_mem_regularMaps _)⟩ :=
      Subtype.ext (funext fun z => ((congrArg (m.1.1 z - ·) hm).trans (sub_zero _)).symm)
    exact (congrArg (· ∈ trivialCycles (bundleSections ρ hρ) p) e).mpr (sub_const_mem ρ hρ p m.1.2)
  · obtain ⟨_, ⟨x, rfl⟩, y, hy, e⟩ := Submodule.mem_sup.1
      (show m.1 ∈ LinearMap.range (bundleSections ρ hρ).differential ⊔
        RingHom.ker (evalAt p) • LinearMap.ker (bundleSections ρ hρ).differential from hm)
    rw [differential_bundleSections, zero_add] at e
    have hy0 : y.1 p = 0 := Submodule.smul_induction_on hy
      (fun a ha m _ => (congrArg (· • m.1 p) ha).trans (zero_smul ℂ _))
      fun x y hx hy => (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
    exact (congrArg (fun m : (bundleSections ρ hρ).carrier => m.1 p) e).symm.trans hy0

/-- The fibre of the sections is that of the bundle. -/
def fibreEquiv : Fibre (bundleSections ρ hρ) p ≃ₗ[ℂ] U :=
  (Submodule.quotEquivOfEq _ _ (ker_evalSection ρ hρ p).symm).trans
    ((evalSection ρ hρ p).quotKerEquivOfSurjective fun u => ⟨constSection ρ hρ u, rfl⟩)

theorem mapFibre_sign_bundle (x : Fibre (bundleSections ρ hρ) p) :
    mapFibre (preservesFibre_sign _ p) x = x := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem fibreEquiv_rep {h : EquivGroup Unit n 1} (hp : h • p = p)
    (x : Fibre (bundleSections ρ hρ) p) :
    fibreEquiv ρ hρ p (mapFibre (preservesFibre_rep _ hp) x) = ρ h (fibreEquiv ρ hρ p x) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg (fun q => ρ h (m.1.1 q)) (inv_smul_eq_iff.2 hp.symm)

end Bundles

/-- An equivariant bundle descends to a sheaf with the same fibres: at a stable triple they are
even, and the elements that fix the triple act on them by the representation. -/
theorem bundle_fibres : ∀ {n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ (EquivGroup Unit n 1) U) (hρ : IsRationalRep unitFunctions ρ)
    (Z : PeriodicComplex n), Nonempty ((derivedDescent n).obj
      ((CategoryTheory.Quotient.functor _).obj (bundleObj ρ hρ)) ≅ (stableQuasiIsos n).Q.obj Z) →
    ∀ p ∈ stableLocus n, ∀ χ : EquivGroup Unit n 1 → ℂ,
      Nonempty (weightSpace Z p χ 1 ≃
        {u : U // ∀ h : EquivGroup Unit n 1, h • p = p → ρ h u = χ h • u}) ∧
      Subsingleton (weightSpace Z p χ (-1)) := by
  rintro n U _ _ ρ hρ Z ⟨i⟩ p hp χ
  have e : (stableQuasiIsos n).Q.obj (bundleSections ρ hρ) ≅ (stableQuasiIsos n).Q.obj Z :=
    ((strictDescentIso n).app ⟨bundleObj ρ hρ, fun T _ => diff_bundleObj ρ hρ T⟩).symm ≪≫ i
  obtain ⟨e₁⟩ := nonempty_weightSpace_equiv e hp χ 1
  obtain ⟨e₂⟩ := nonempty_weightSpace_equiv e hp χ (-1)
  refine ⟨⟨e₁.symm.toEquiv.trans ((fibreEquiv ρ hρ p).toEquiv.subtypeEquiv fun x => ?_)⟩,
    e₂.symm.toEquiv.subsingleton_congr.2 ⟨fun x y => ?_⟩⟩
  · refine ⟨fun hx h hh => ?_, fun hx => ⟨?_, fun h hh => ?_⟩⟩
    · exact (fibreEquiv_rep ρ hρ p hh x).symm.trans
        ((congrArg _ (hx.2 h hh)).trans (map_smul (fibreEquiv ρ hρ p) _ _))
    · exact (mapFibre_sign_bundle ρ hρ p x).trans (one_smul ℂ x).symm
    · exact (fibreEquiv ρ hρ p).injective ((fibreEquiv_rep ρ hρ p hh x).trans
        ((hx h hh).trans (map_smul (fibreEquiv ρ hρ p) _ _).symm))
  · have h : ∀ x : weightSpace (bundleSections ρ hρ) p χ (-1), x = 0 := fun x => Subtype.ext (by
      have h := (mapFibre_sign_bundle ρ hρ p x.1).symm.trans x.2.1
      rw [neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
      exact (smul_eq_zero.1 h).resolve_left two_ne_zero)
    rw [h x, h y]

/-! ### Corrections -/

section Corrections

open FurtherTheory.EquivariantSplitting

/-- The standard representation of the Borel subgroup. -/
def standardRep (n : ℕ) : Representation ℂ (EquivGroup Unit n 1) (Fin n → ℂ) where
  toFun h := Matrix.mulVecLin (h.2.1 0 : GL (Fin n) ℂ).val
  map_one' := Matrix.mulVecLin_one
  map_mul' _ _ := Matrix.mulVecLin_mul _ _

theorem isRationalRep_standardRep : IsRationalRep unitFunctions (standardRep n) := fun v =>
  regularMaps_pi fun i => regularMaps_complex.2 (by
    have h : (fun h => standardRep n h v i) = ∑ j, (fun h : EquivGroup Unit n 1 =>
        (h.2.1 0 : GL (Fin n) ℂ).val i j) * algebraMap ℂ (EquivGroup Unit n 1 → ℂ) (v j) := by
      funext h
      simp [standardRep, Matrix.mulVec, dotProduct, Finset.sum_apply]
    exact h ▸ Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, i, j), rfl⟩))))
        (Subalgebra.algebraMap_mem _ _))

/-- A root subgroup adds a multiple of one coordinate to another. -/
theorem standardRep_rootSubgroup (a : Root n 1) (t : ℂ) (v : Fin n → ℂ) :
    standardRep n (rootSubgroup a t) v = v + t • Pi.single a.row (v a.col) := by
  have h : (rootSubgroup (G := Unit) a t).2.1 0 = borelTransvection a.row a.col a.row_lt_col t := by
    rw [Subsingleton.elim 0 a.copy]
    exact Function.update_self _ _ _
  show Matrix.mulVec ((rootSubgroup (G := Unit) a t).2.1 0 : GL (Fin n) ℂ).val v = _
  rw [h]
  show Matrix.mulVec (Matrix.transvection a.row a.col t) v = _
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq]
  simp [← Pi.single_smul]

/-- The vectors whose last `k` coordinates are zero. -/
abbrev firstCoordinates (n k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.pi {i | n ≤ i.val + k} fun _ => ⊥

theorem isUnipotentFiltration_standardRep : IsUnipotentFiltration
    (bundleObj (standardRep n) isRationalRep_standardRep) n (firstCoordinates n) where
  zero := top_unique fun v _ i hi => absurd i.2 (not_lt.2 hi)
  last := bot_unique fun v hv => funext fun i => hv i (Nat.le_add_left _ _)
  antitone i j hij v hv l hl := hv l (le_trans hl (Nat.add_le_add_left hij _))
  rep k g (v : Fin n → ℂ) hv i hi := by
    show ∑ j, (g.2.1 0 : GL (Fin n) ℂ).val i j * v j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_ge j i with h | h
    · exact (congrArg (· * v j) ((g.2.1 0).2 h)).trans (zero_mul _)
    · rw [show v j = 0 from hv j (le_trans hi (Nat.add_le_add_right h k)), mul_zero]
  sign _ _ hw := hw
  diff T _ z k w _ := by
    rw [diff_bundleObj]
    exact Submodule.zero_mem _
  unipotent a t k (v : Fin n → ℂ) hv i hi := by
    have := a.row_lt_col
    show standardRep n (rootSubgroup a t) v i - v i = 0
    rw [standardRep_rootSubgroup, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, Pi.single_apply]
    split_ifs with h
    · subst h
      rw [show v a.col = 0 from hv a.col (by simp at hi ⊢; omega), smul_zero]
    · rw [smul_zero]

/-- The corrections carry the action of the unipotent radical: the restriction of the standard
representation to the torus, with the matrix units of the roots as corrections, descends to the
bundle of the standard representation. -/
theorem corrections_to_bundle :
    ∃ (P : MixedFactorization (freeTripleSpace n) fun _ => 0)
      (e : P.carrier ≃ₗ[ℂ] (Fin n → ℂ)),
      (∀ a t, P.rep (rootSubgroup a t) = 1) ∧
      (∀ a z w, e (P.diff {a} z w) = Pi.single a.row (e w a.col)) ∧
      Nonempty ((derivedDescent n).obj ((CategoryTheory.Quotient.functor _).obj P) ≅
        (stableQuasiIsos n).Q.obj ((FreeHilbertComplexSanity.structureSheaf n).tensorRep
          (standardRep n) isRationalRep_standardRep)) := by
  have h := isUnipotentFiltration_standardRep (n := n)
  refine ⟨torusForm h, LinearEquiv.refl ℂ _, comp_torusProj_rootSubgroup,
    fun a z (w : Fin n → ℂ) => ?_, ?_⟩
  · refine (congrArg (fun d : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ =>
      d w + actionField (freeTripleSpace n) isRationalRep_standardRep {a} z w)
        (congrFun (diff_bundleObj (standardRep n) isRationalRep_standardRep {a}) z)).trans ?_
    refine (zero_add _).trans ((actionField_singleton _ a z w).trans ?_)
    refine (congrArg curveDeriv (funext fun t => standardRep_rootSubgroup a t w)).trans ?_
    let u : Fin n → ℂ := Pi.single a.row (w a.col)
    exact (curveDeriv_eq (w := u) fun φ => by
      simpa [u] using ((hasDerivAt_id (0 : ℂ)).mul_const (φ u)).const_add (φ w))
  · exact (bundle_to_itself (standardRep n) isRationalRep_standardRep).map
      (((CategoryTheory.Quotient.functor _ ⋙ derivedDescent n).mapIso (torusFormIso h)) ≪≫ ·)

end Corrections

/-! ### Koszul complexes -/

section Koszul

variable (f : functions n) {χ₀ χ₁ : EquivGroup Unit n 1 →* ℂˣ}
  (h₀ : (fun h => (χ₀ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
  (h₁ : (fun h => (χ₁ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
  (hf : ∀ h p, (χ₁ h : ℂ) * f.1 (h • p) = (h.2.2.2 : ℂ) * (χ₀ h : ℂ) * f.1 p)

/-- The Koszul complex of a function descends to itself. -/
def koszulIso : (derivedDescent n).obj
    ((CategoryTheory.Quotient.functor _).obj (koszulObj f h₀ h₁ hf)) ≅
      (stableQuasiIsos n).Q.obj (koszulComplex f h₀ h₁ hf) :=
  (strictDescentIso n).app
      ⟨koszulObj f h₀ h₁ hf, fun _ hT => TwoStrands.koszulObj_diff_ne f h₀ h₁ hf hT⟩ ≪≫
    (stableQuasiIsos n).Q.mapIso (TwoStrands.sectionsKoszulIso f h₀ h₁ hf)

/-- The multiples of a function. -/
abbrev multiples : Submodule ℂ (functions n) :=
  (Ideal.span {f}).restrictScalars ℂ

include hf in
theorem functionRep_mem (h : EquivGroup Unit n 1) {a : functions n} (ha : a ∈ Ideal.span {f}) :
    functionRep n h a ∈ Ideal.span {f} := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [functionRep_mul]
  refine Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2
    ⟨algebraMap ℂ _ (((h.2.2.2 : ℂ) * χ₀ h)⁻¹ * χ₁ h), Subtype.ext (funext fun p => ?_)⟩)
  have e := hf h (h⁻¹ • p)
  rw [smul_inv_smul] at e
  show ((h.2.2.2 : ℂ) * χ₀ h)⁻¹ * χ₁ h * f.1 p = f.1 (h⁻¹ • p)
  rw [mul_assoc, e, inv_mul_cancel_left₀ (mul_ne_zero h.2.2.2.ne_zero (χ₀ h).ne_zero)]

/-- The structure sheaf of the zeros of a function, twisted by a character. -/
def zerosSheaf : PeriodicComplex n where
  carrier := functions n ⧸ Ideal.span {f}
  rep :=
    { toFun := fun h => (multiples f).mapQ (multiples f) ((χ₀ h : ℂ) • functionRep n h)
        fun a ha => (multiples f).smul_mem _ (functionRep_mem f hf h ha)
      map_one' := LinearMap.ext fun q => q.inductionOn fun a =>
        congrArg (multiples f).mkQ (by simp)
      map_mul' := fun g h => LinearMap.ext fun q => q.inductionOn fun a =>
        congrArg (multiples f).mkQ (by simp [smul_smul, mul_comm]) }
  rational q := q.inductionOn fun a => linearMap_comp_mem_regularMaps (multiples f).mkQ
    (smul_mem_regularMaps h₀ (isRationalRep_functionRep a))
  rep_smul h a q := q.inductionOn fun b => congrArg (multiples f).mkQ
    ((congrArg ((χ₀ h : ℂ) • ·) (functionRep_mul h a b)).trans (mul_smul_comm _ _ _).symm)
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := neg_zero.symm
  differential_rep _ _ := by simp

/-- The contraction of the Koszul complex of a function. -/
def contraction : koszulComplex f h₀ h₁ hf ⟶ zerosSheaf f h₀ hf where
  linear := (Ideal.span {f}).mkQ ∘ₗ LinearMap.fst (functions n) (functions n) (functions n)
  map_rep _ _ := rfl
  map_sign _ := rfl
  map_differential m := (Submodule.Quotient.mk_eq_zero _).2
    (Ideal.mul_mem_right m.2 _ (Ideal.mem_span_singleton_self f))

theorem bijective_contraction (hf₀ : f ≠ 0) :
    Function.Bijective (PeriodicComplex.homologyMap (contraction f h₀ h₁ hf)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun q => ?_, fun q => ?_⟩
  · obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    intro h
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    have h₁ : m.1 ∈ Ideal.span {f} := (Submodule.Quotient.mk_eq_zero _).1 hx.symm
    have h₂ : m.2 = 0 := (mul_eq_zero.1 (congrArg Prod.fst hm)).resolve_left hf₀
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h₁
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨((0 : functions n), b), Prod.ext ((mul_comm f b).trans hb) h₂.symm⟩
  · obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨Submodule.Quotient.mk ⟨(a, (0 : functions n)), Prod.ext (mul_zero f) rfl⟩, rfl⟩

/-- The Koszul complex `[f, 0]` of a function `f ≠ 0` descends to the structure sheaf of the zeros
of `f`, with the character of the even part. -/
theorem koszul_to_zeros (hf₀ : f ≠ 0) : Nonempty ((derivedDescent n).obj
    ((CategoryTheory.Quotient.functor _).obj (koszulObj f h₀ h₁ hf)) ≅
      (stableQuasiIsos n).Q.obj (zerosSheaf f h₀ hf)) :=
  have h := bijective_contraction f h₀ h₁ hf hf₀
  ⟨koszulIso f h₀ h₁ hf ≪≫ Localization.isoOfHom (stableQuasiIsos n).Q (stableQuasiIsos n)
    (contraction f h₀ h₁ hf) fun _ _ =>
      ⟨LocalizedModule.map_injective _ _ h.1, LocalizedModule.map_surjective _ _ h.2⟩⟩

end Koszul

/-- A complex has no homology at a triple if a function kills its homology and does not vanish at
the triple. -/
theorem subsingleton_stalk {P : PeriodicComplex n} {p : FreeTriple n} {f : functions n}
    (hf : evalAt p f ≠ 0) (h : ∀ m, P.differential m = 0 → ∃ x, P.differential x = f • m) :
    Subsingleton (LocalizedModule (nonvanishing p) P.Homology) := by
  have hk : ∀ a : P.Homology, f • a = 0 := fun a => by
    obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact (Submodule.Quotient.mk_eq_zero _).2 (h m hm)
  refine ⟨fun x y => ?_⟩
  induction x, y using LocalizedModule.induction_on₂ with
  | h a b s t =>
    exact LocalizedModule.mk_eq.2 ⟨⟨f, hf.isUnit⟩,
      show f • (t : functions n) • a = f • (s : functions n) • b from (hk _).trans (hk _).symm⟩

/-- The Koszul complex `[f, 0]` of a function descends to a complex with the zeros of `f` as
support. -/
theorem koszul_support : ∀ {n : ℕ} (f : functions n) {χ₀ χ₁ : EquivGroup Unit n 1 →* ℂˣ}
    (h₀ : (fun h => (χ₀ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
    (h₁ : (fun h => (χ₁ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
    (hf : ∀ h p, (χ₁ h : ℂ) * f.1 (h • p) = (h.2.2.2 : ℂ) * (χ₀ h : ℂ) * f.1 p)
    (Z : PeriodicComplex n), Nonempty ((derivedDescent n).obj
      ((CategoryTheory.Quotient.functor _).obj (koszulObj f h₀ h₁ hf)) ≅
        (stableQuasiIsos n).Q.obj Z) →
    ∀ p ∈ stableLocus n, Subsingleton (LocalizedModule (nonvanishing p) Z.Homology) ↔
      evalAt p f ≠ 0 := by
  rintro n f χ₀ χ₁ h₀ h₁ hf Z ⟨i⟩ p hp
  obtain ⟨g⟩ := FreeHilbertComplexSanity.derived_iso_stalks ((koszulIso f h₀ h₁ hf).symm ≪≫ i) hp
  let K := koszulComplex f h₀ h₁ hf
  refine (g.toEquiv.subsingleton_congr.symm.trans ?_ : Subsingleton _ ↔ _)
  refine ⟨fun h h0 => ?_, fun h => subsingleton_stalk (P := K) h fun m hm =>
    ⟨((0 : functions n), m.1), Prod.ext rfl (congrArg Prod.fst hm).symm⟩⟩
  let one : LinearMap.ker K.differential :=
    ⟨((1 : functions n), (0 : functions n)), Prod.ext (mul_zero f) rfl⟩
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 (h.elim (LocalizedModule.mk
    (Submodule.Quotient.mk one : K.Homology) (1 : nonvanishing p)) (LocalizedModule.mk 0 1))
  rw [one_smul, one_smul, smul_zero] at hu
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1
    (show (Submodule.Quotient.mk ((u : functions n) • one) : K.Homology) = 0 from hu)
  have e : f * y.2 = u * 1 := congrArg Prod.fst hy
  refine u.2.ne_zero ?_
  rw [← mul_one (u : functions n), ← e]
  exact (map_mul (evalAt p) f y.2).trans (by rw [h0, zero_mul])

/-! ### Two eigenvalues -/

/-- The character `λ² μ`. -/
def eigenvalueCharacter (n : ℕ) : EquivGroup Unit n 1 →* ℂˣ where
  toFun h := h.2.2.1 ^ 2 * h.2.2.2
  map_one' := by simp
  map_mul' g h := by simp [mul_pow, mul_mul_mul_comm]

theorem eigenvalueCharacter_mem : (fun h => (eigenvalueCharacter n h : ℂ)) ∈
    equivGroupRing unitFunctions n 1 :=
  (equivGroupRing unitFunctions n 1).mul_mem
    ((equivGroupRing unitFunctions n 1).pow_mem (Algebra.subset_adjoin (Or.inr (Or.inl rfl))) 2)
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- The difference of two eigenvalues of `X`. -/
def eigenvalueDifference (i j : Fin n) : functions n :=
  entry 0 i i - entry 0 j j

theorem eigenvalueDifference_smul (i j : Fin n) (h : EquivGroup Unit n 1) (p : FreeTriple n) :
    (eigenvalueCharacter n h : ℂ) * (eigenvalueDifference i j).1 (h • p) =
      (h.2.2.2 : ℂ) * ((1 : EquivGroup Unit n 1 →* ℂˣ) h : ℂ) * (eigenvalueDifference i j).1 p := by
  have e : ∀ k, (h • p).X k k = ((h.2.2.1 : ℂ) ^ 2)⁻¹ * p.X k k := fun k =>
    congrArg (((h.2.2.1 : ℂ) ^ 2)⁻¹ * ·)
      (conj_apply_self (FreeTriple.blockTriangular_matrixPart h) p.blockTriangular_pair 0 k)
  have hl := h.2.2.1.ne_zero
  show ((h.2.2.1 ^ 2 * h.2.2.2 : ℂˣ) : ℂ) * ((h • p).X i i - (h • p).X j j) =
    h.2.2.2 * ((1 : ℂˣ) : ℂ) * (p.X i i - p.X j j)
  rw [e, e]
  push_cast
  field_simp

/-- The Koszul complex of the difference of two eigenvalues of `X` descends to the structure sheaf
of the triples on which they agree. -/
theorem eigenvalues_agree {i j : Fin n} (hij : i ≠ j) :
    Nonempty ((derivedDescent n).obj
      ((CategoryTheory.Quotient.functor _).obj (koszulObj (eigenvalueDifference i j)
        (Subalgebra.one_mem _) eigenvalueCharacter_mem (eigenvalueDifference_smul i j))) ≅
      (stableQuasiIsos n).Q.obj (zerosSheaf (eigenvalueDifference i j)
        (Subalgebra.one_mem _) (eigenvalueDifference_smul i j))) :=
  koszul_to_zeros _ _ _ _ fun h => by
    let p : FreeTriple n := ⟨Matrix.diagonal (Pi.single i 1), 0, 0,
      Matrix.blockTriangular_diagonal _, fun _ _ _ => rfl⟩
    have e : Matrix.diagonal (Pi.single i (1 : ℂ)) i i - Matrix.diagonal (Pi.single i 1) j j = 0 :=
      congrArg (evalAt p) h
    simp [hij.symm] at e

/-! ### The stable triples -/

/-- The character by which the coordinate of the vector changes, for `GL₁`. -/
def vectorCharacter : EquivGroup Unit 1 1 →* ℂˣ where
  toFun h := h.2.2.1 * borelEntry 0 (h.2.1 0)
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem vectorCharacter_mem : (fun h => (vectorCharacter h : ℂ)) ∈
    equivGroupRing unitFunctions 1 1 :=
  (equivGroupRing unitFunctions 1 1).mul_mem (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩))))

/-- The character `μ`. -/
def degreeCharacter : EquivGroup Unit 1 1 →* ℂˣ where
  toFun h := h.2.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem degreeCharacter_mem : (fun h => (degreeCharacter h : ℂ)) ∈
    equivGroupRing unitFunctions 1 1 :=
  Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem vecEntry_smul (h : EquivGroup Unit 1 1) (p : FreeTriple 1) :
    (degreeCharacter h : ℂ) * (vecEntry (0 : Fin 1)).1 (h • p) =
      (h.2.2.2 : ℂ) * (vectorCharacter h : ℂ) * (vecEntry (0 : Fin 1)).1 p := by
  show (h.2.2.2 : ℂ) * (h • p).v 0 =
    h.2.2.2 * ((h.2.2.1 * borelEntry 0 (h.2.1 0) : ℂˣ) : ℂ) * p.v 0
  have e : (h • p).v 0 = h.2.2.1 * ((borelEntry 0 (h.2.1 0) : ℂˣ) * p.v 0) :=
    congrArg ((h.2.2.1 : ℂ) * ·)
      (Fin.sum_univ_one fun i => (FreeTriple.matrixPart h).val 0 i * p.v i)
  rw [e, Units.val_mul, mul_assoc, mul_assoc]

/-- The Koszul complex of the coordinate of the vector, for `GL₁`. -/
abbrev vectorKoszul : MixedFactorization (freeTripleSpace 1) fun _ => 0 :=
  koszulObj (vecEntry 0) vectorCharacter_mem degreeCharacter_mem vecEntry_smul

/-- The quotient consists of the stable triples, whose vector is not zero: for `GL₁` the Koszul
complex of the coordinate of the vector descends to zero. -/
theorem vector_to_zero : Nonempty ((derivedDescent 1).obj
    ((CategoryTheory.Quotient.functor _).obj vectorKoszul) ≅
      (stableQuasiIsos 1).Q.obj (FreeHilbertComplexSanity.zero 1)) := by
  have h : stableQuasiIsos 1 (FreeHilbertComplexSanity.toZero
      (koszulComplex (vecEntry 0) vectorCharacter_mem degreeCharacter_mem vecEntry_smul)) :=
    FreeHilbertComplexSanity.quasiIso_of_homology_killed _ _ _
      (fun m hm => ⟨((0 : functions 1), m.1), Prod.ext rfl (congrArg Prod.fst hm).symm⟩)
      fun _ _ => ⟨0, rfl⟩
  exact ⟨koszulIso _ _ _ _ ≪≫ Localization.isoOfHom (stableQuasiIsos 1).Q (stableQuasiIsos 1) _ h⟩

/-- That Koszul complex is not contractible on all triples. -/
theorem vectorKoszul_not_zero (P : MixedFactorization (freeTripleSpace 1) fun _ => 0)
    (hP : Subsingleton P.carrier) :
    IsEmpty ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj vectorKoszul ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj P) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨φ, -⟩ := exists_equiv_of_iso i (z := FreeHilbertComplexSanity.origin 1)
    (LinearMap.ext fun w => (TwoStrands.koszulObj_diff _ _ _ _ _ w).trans
      (Prod.ext (zero_mul _) rfl))
    (LinearMap.ext fun w => hP.elim _ _)
  have h : ((1 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) := φ.injective (hP.elim _ _)
  exact one_ne_zero (congrArg Prod.fst h)

end OblomkovRozansky.DerivedDescentSanity

end
