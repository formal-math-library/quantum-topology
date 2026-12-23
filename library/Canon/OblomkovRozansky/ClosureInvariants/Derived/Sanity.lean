import Canon.Lemmas.FurtherTheory.OblomkovRozansky.BorelEntries
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.RootDerivative
import Canon.Lemmas.OblomkovRozansky.PushInvariants
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.RootValues
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.TotalDifferential
import Canon.MatrixFactorization.Equivariant.Category.Sanity
import Canon.OblomkovRozansky.ClosureInvariants.Derived
import Canon.OblomkovRozansky.FreeHilbertBundle
import Canon.OblomkovRozansky.FreeHilbertCohomology

/-!
# Tests of the derived invariants

* The derivatives in the Chevalley–Eilenberg differential `d_ce` exist and are unique.  The
  differential is odd, with the square `F`.  If that of the factorization, `D`, commutes with the
  radicals, then it is `d_ce + D`.  On one root and on two roots it is computed, with the correction
  of one root.
* For the representation `ℂⁿ` of `B` the root vectors act on the constant functions by matrices.
* The Koszul factorization of `x y` on `ℂ × ℂ × ℂ²`, with the Borel subgroup `B` of `GL₂` acting on
  the last part, has both summands.  As the radical fixes the origin, the functions there have an
  odd class.
* A factorization with a correction: a vector that the radical fixes has a term of degree one.
* On the functions of `B`, which acts by right translations, the differential sends one column to
  another.  The radical fixes the diagonal entries.  On the constant forms the differential is given
  by the bracket.
* If `B` acts freely, with a map to `B`, then the cycles are, up to boundaries, the sections that
  the radical fixes.
* The derived quotient by one copy of `B` is the push-forward: its derived invariants are a part of
  those of the factorization.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace FurtherTheory FurtherNotions.OblomkovRozansky

namespace OblomkovRozansky.DerivedInvariantsSanity

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-! ### The differential -/

section Differential

variable {S : BorelSpace G R₀ n ℓ} {F : S.invariantRing} {graded : Bool}
  (Q : MixedFactorization S F.1 graded) (m : S.cochainModule Q.carrier)

/-- The translates of a cochain along a root have exactly one derivative at each point, and this is
the term of that root in `d_ce`. -/
theorem existsUnique_derivative (a : Root n ℓ) (T : Finset (Root n ℓ)) (z : S.Point) :
    ∃! w, (∀ φ : Module.Dual ℂ Q.carrier, HasDerivAt (fun t => φ (Q.rep (rootSubgroup a t)
        (m.1 T ((rootSubgroup (G := G) a t)⁻¹ • z)))) (φ w) 0) ∧ S.lie Q.rep a (m.1 T) z = w := by
  obtain ⟨w, hw, hu⟩ := existsUnique_hasDerivAt_translates Q.rational a (m.2 T) z
  exact ⟨w, ⟨hw, (lie_apply_eq_iff Q.rational a (m.2 T) z w).2 hw⟩, fun v hv => hu v hv.1⟩

/-- The differential is the total differential of the factorization, on cochains. -/
theorem total_value : ((derivedInvariants Q).2 m).1 = Q.total m.1 :=
  rfl

/-- Without corrections the differential is the sum of `d_ce` and that of the factorization, with
the sign of the degree of a form. -/
theorem strict_value (hQ : ∀ T, T ≠ ∅ → Q.diff T = 0) (T : Finset (Root n ℓ)) (z : S.Point) :
    ((derivedInvariants Q).2 m).1 T z =
      S.ce Q.rep m.1 T z + (-1 : ℂ) ^ T.card • Q.diff ∅ z (m.1 T z) := by
  have h : Q.diff = Forms.single ∅ (Q.diff ∅) := funext fun T => by
    by_cases hT : T = ∅
    · rw [hT, Forms.single_apply_self]
    · rw [hQ T hT, Forms.single_apply_ne hT]
  have hodd : ∀ z w, Q.sign (Q.diff ∅ z w) = -Q.diff ∅ z (Q.sign w) := fun z w => by
    simpa using Q.isTorusHomogeneous.2.1 ∅ z w
  have e := act_single_empty (S := S) Q.sign_sign hodd m.1
  rw [← h] at e
  rw [total_value]
  exact congrArg (S.ce Q.rep m.1 T z + ·) (congrFun (congrFun e T) z)

/-- The differential is odd, and its square is the function `F`. -/
theorem square_value :
    (derivedInvariants Q).1 ((derivedInvariants Q).1 m) = m ∧
      (derivedInvariants Q).1 ((derivedInvariants Q).2 m) =
        -(derivedInvariants Q).2 ((derivedInvariants Q).1 m) ∧
      (derivedInvariants Q).2 ((derivedInvariants Q).2 m) = F • m := by
  refine ⟨Subtype.ext (funext fun T => funext fun z => ?_),
    Subtype.ext (FurtherNotions.DerivedInvariants.totalSign_total Q m.2),
    Subtype.ext (Q.total_total m.1 m.2)⟩
  show (-1 : ℂ) ^ T.card • Q.sign ((-1 : ℂ) ^ T.card • Q.sign (m.1 T z)) = m.1 T z
  rw [map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  exact Q.sign_sign _

/-- On one root the differential has the derivative of the function, the differential of the
factorization and its correction for this root. -/
theorem root_value (a : Root n ℓ) (z : S.Point) : ((derivedInvariants Q).2 m).1 {a} z =
    S.lie Q.rep a (m.1 ∅) z - Q.diff ∅ z (m.1 {a} z) + Q.diff {a} z (m.1 ∅ z) := by
  have hodd : Q.sign (Q.diff ∅ z (Q.sign (m.1 {a} z))) = -Q.diff ∅ z (m.1 {a} z) := by
    have h := Q.isTorusHomogeneous.2.1 ∅ z (Q.sign (m.1 {a} z))
    simpa [Q.sign_sign] using h
  have hp : ({a} : Finset (Root n ℓ)).powerset = {∅, {a}} := by
    ext T
    simp [Finset.subset_singleton_iff]
  rw [total_value]
  show S.ce Q.rep m.1 {a} z + S.act Q.sign Q.sign Q.diff m.1 {a} z = _
  rw [ce_root, sub_add_eq_add_sub, add_sub_assoc, sub_eq_neg_add, ← hodd]
  simp [act, Forms.mul, hp]

/-- Without corrections the differential has on two roots `a < b` the formula of Chevalley and
Eilenberg, in which the bracket of `E_{ij}` and `E_{jl}` is `E_{il}`. -/
theorem pair_value (hQ : ∀ T, T ≠ ∅ → Q.diff T = 0) {a b : Root n ℓ} (hab : a < b) (z : S.Point) :
    ((derivedInvariants Q).2 m).1 {a, b} z = S.lie Q.rep a (m.1 {b}) z -
      S.lie Q.rep b (m.1 {a}) z - bracketPart m.1 a b z + Q.diff ∅ z (m.1 {a, b} z) := by
  rw [strict_value Q m hQ, ce_pair _ hab, Finset.card_pair hab.ne, neg_one_sq, one_smul]

end Differential

/-- If the differential `D` of a factorization commutes with the radicals, then that of the derived
invariants is `d_ce + D`, with the sign of the degree of a form. -/
theorem equivariant_value {S : BorelSpace G R₀ n ℓ} (F : S.invariantRing) {W : Type}
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
    (hρ : IsRationalRep R₀ ρ) {σ : W →ₗ[ℂ] W} (hσ : ∀ w, σ (σ w) = w)
    (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) {D : S.Point → W →ₗ[ℂ] W}
    (hreg : ∀ w, (fun z => D z w) ∈ regularMaps S.ring W) (hodd : ∀ z w, σ (D z w) = -D z (σ w))
    (hweight : ∀ (s : StrongGroup G n ℓ) z w,
      D (strongIncl G n ℓ s • z) (ρ (strongIncl G n ℓ s) w) =
        (s.2.2.2 : ℂ) • ρ (strongIncl G n ℓ s) (D z w))
    (hroot : ∀ (a : Root n ℓ) t z w,
      D (rootSubgroup (G := G) a t • z) (ρ (rootSubgroup (G := G) a t) w) =
        ρ (rootSubgroup (G := G) a t) (D z w))
    (hsq : ∀ z w, D z (D z w) = F.1 z • w) (m : S.cochainModule W) (T : Finset (Root n ℓ))
    (z : S.Point) :
    let Q := EquivariantFactorization.ofStrict S F.1 ρ hρ σ hσ hσρ D hreg hodd hweight hroot hsq
    ((derivedInvariants Q).2 m).1 T z = S.ce ρ m.1 T z + (-1 : ℂ) ^ T.card • D z (m.1 T z) :=
  (strict_value (.ofStrict S F.1 ρ hρ σ hσ hσρ D hreg hodd hweight hroot hsq) m
    (fun _ hT => Forms.single_apply_ne hT D) T z).trans (congrArg (fun L : S.Point → W →ₗ[ℂ] W =>
      S.ce ρ m.1 T z + (-1 : ℂ) ^ T.card • L z (m.1 T z))
        (Forms.single_apply_self (∅ : Finset (Root n ℓ)) D))

/-- A representation `W` is a factorization of zero: the functions with values in `W`, without a
differential.  Its derived invariants have the differential `d_ce`. -/
theorem zero_value {S : BorelSpace Unit unitFunctions n 1} {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ)
    (m : S.cochainModule W) :
    ((derivedInvariants (F := 0) (zeroFactorization S hρ)).2 m).1 = S.ce ρ m.1 :=
  (total_value (F := 0) (zeroFactorization S hρ) m).trans (total_zeroFactorization hρ m.1)

/-- The derived invariants of the constant vectors in `ℂⁿ`, on which `B` acts by its matrices: the
root vector `E_{ij}` sends them to multiples of the `i`-th unit vector. -/
theorem vector_value (S : BorelSpace Unit unitFunctions n 1) (v : Fin n → ℂ) :
    let X := zeroFactorization S (isRationalRep_tautologicalRep (n := n))
    ∃ m : S.cochainModule (Fin n → ℂ), m.1 = Forms.single ∅ (fun _ => v) ∧ ∀ r z,
      ((derivedInvariants (F := 0) X).2 m).1 {r} z = Pi.single r.row (v r.col) := by
  refine ⟨⟨_, single_mem_cochains ∅ (const_mem_regularMaps v)⟩, rfl, fun r z => ?_⟩
  rw [zero_value, ce_root]
  show S.lie (tautologicalRep n) r (Forms.single ∅ (fun _ => v) ∅) z = _
  rw [Forms.single_apply_self]
  refine congrFun (curveDeriv_quadratic (fun _ : S.Point => v)
    (fun _ => Pi.single r.row (v r.col)) 0 fun t => funext fun z => ?_) z
  show tautologicalRep n (rootSubgroup r t) v = v + t • Pi.single r.row (v r.col) + (t * t) • 0
  simp [tautologicalRep, rootSubgroup, FreeTriple.matrixPart, Matrix.transvection,
    Matrix.single_mulVec_eq, mul_smul, ← Pi.single_smul, Subsingleton.elim (0 : Fin 1) r.copy]

/-! ### A factorization of `x y` -/

section Koszul

open CategorySanity

/-- The function `x y` on `ℂ × ℂ × ℂ²`, where the Borel subgroup of `GL 2` moves the last part. -/
def productFunction : space.invariantRing :=
  ⟨fun z => z.1 * z.2.1, mul_mem fst_mem snd_mem, fun r t z => by
    show (rootSubgroup r t • z).1 * (rootSubgroup r t • z).2.1 = z.1 * z.2.1
    simp [smul_fst, smul_snd, rootSubgroup]⟩

/-- The derived invariants of the factorization `ℂ² ⇄ ℂ²` of `x y`, on a function that the radical
moves: the differential sees that it moves, and the factorization. -/
theorem koszul_value : ∃ (X : MixedFactorization space productFunction.1)
    (e : X.carrier ≃ₗ[ℂ] ℂ × ℂ) (m : space.cochainModule X.carrier),
    (∀ z, e (m.1 ∅ z) = (z.2.2 0, 0)) ∧ m.1 {root} = 0 ∧ (derivedInvariants X).1 m = m ∧
      (∀ z, e (((derivedInvariants X).2 m).1 ∅ z) = (0, z.1 * z.2.2 0)) ∧
        ∀ z, e (((derivedInvariants X).2 m).1 {root} z) = (-z.2.2 1, 0) := by
  obtain ⟨X, e, hρ, hσ, hd⟩ : ∃ (X : MixedFactorization space productFunction.1)
      (e : X.carrier ≃ₗ[ℂ] ℂ × ℂ),
      (∀ h w, e (X.rep h w) = charRep (lamChar ^ 2 * muChar) 1 h (e w)) ∧
      (∀ w, e (X.sign w) = evenOdd (e w)) ∧ ∀ T z w, e (X.diff T z w) =
        Forms.single ∅ (swapField (fun z => z.1) fun z => z.2.1) T z (e w) := by
    obtain ⟨X, h⟩ := koszul_is_object
    exact ⟨(FurtherNotions.EquivariantSplit.unsplit space _ true).obj X, h⟩
  let f : space.Point → X.carrier := fun z => z.2.2 0 • e.symm ((1 : ℂ), (0 : ℂ))
  have hf : f ∈ regularMaps space.ring X.carrier := smul_vec_mem_regularMaps (vec_mem 0) _
  have he : (fun z => e (f z)) = fun z : space.Point => (1 * z.2.2 0, 0 * z.2.2 0) :=
    funext fun z => by simp [f]
  have hne : ({root} : Finset (Root 2 1)) ≠ ∅ := Finset.singleton_ne_empty root
  have hQ : ∀ T, T ≠ ∅ → X.diff T = 0 := fun T hT => funext fun z => LinearMap.ext fun w =>
    e.injective (by rw [hd, Forms.single_apply_ne hT]; simp)
  let m : space.cochainModule X.carrier := ⟨Forms.single ∅ f, single_mem_cochains ∅ hf⟩
  have h₀ : m.1 ∅ = f := Forms.single_apply_self (∅ : Finset (Root 2 1)) f
  have h₁ : m.1 {root} = 0 := Forms.single_apply_ne hne f
  refine ⟨X, e, m, fun z => ?_, h₁, Subtype.ext (funext fun T => funext fun z => e.injective ?_),
    fun z => ?_, fun z => ?_⟩
  · rw [h₀]
    exact (congrFun he z).trans (by simp)
  · show e ((-1 : ℂ) ^ T.card • X.sign (m.1 T z)) = e (m.1 T z)
    rcases forms_cases T with rfl | rfl
    · simp [h₀, hσ, f, evenOdd]
    · simp [h₁]
  · rw [strict_value X m hQ, (ce_apply _ _ z).1, zero_add, Finset.card_empty, pow_zero, one_smul,
      hd, Forms.single_apply_self, h₀]
    exact (congrArg _ (congrFun he z)).trans (by simp [swapField])
  · rw [strict_value X m hQ, (ce_apply _ _ z).2, h₀, h₁, Pi.zero_apply, map_zero, smul_zero,
      add_zero]
    refine (congrFun (lie_linearMap X.rational e.toLinearMap hρ root hf) z).symm.trans ?_
    show space.lie _ root (fun z => e (f z)) z = _
    rw [he, lie_vec_zero fun t => ⟨by simp [lamChar, muChar, rootSubgroup], rfl⟩]
    simp

/-- If the action is not free then there can be more than invariants: the functions have an odd
cycle that is no boundary, as the radical fixes a point. -/
theorem fixed_point_value : ∃ m : space.cochainModule ℂ,
    (derivedInvariants (F := 0) (functionFactorization space)).1 m = -m ∧
      (derivedInvariants (F := 0) (functionFactorization space)).2 m = 0 ∧
        ∀ m' : space.cochainModule ℂ,
          (derivedInvariants (F := 0) (functionFactorization space)).2 m' ≠ m := by
  let f : space.Point → ℂ := fun _ => 1
  let m : space.cochainModule ℂ :=
    ⟨Forms.single {root} f, single_mem_cochains _ (const_mem_regularMaps 1)⟩
  have h₀ : m.1 ∅ = 0 := Forms.single_apply_ne (Finset.singleton_ne_empty root).symm f
  have h₁ : m.1 {root} = f := Forms.single_apply_self ({root} : Finset (Root 2 1)) f
  refine ⟨m, Subtype.ext (funext fun T => funext fun z => ?_),
    Subtype.ext ((zero_value isRationalRep_trivial m).trans
      (funext fun T => funext fun z => ?_)), fun m' h => ?_⟩
  · show (-1 : ℂ) ^ T.card * m.1 T z = -m.1 T z
    rcases forms_cases T with rfl | rfl
    · rw [h₀, Pi.zero_apply, mul_zero, neg_zero]
    · rw [Finset.card_singleton, pow_one, neg_one_mul]
  · rcases forms_cases T with rfl | rfl
    · exact (ce_apply _ _ z).1
    · rw [(ce_apply _ _ z).2, h₀, BorelSpace.lie_zero]
      rfl
  · let z : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
    have hz (t : ℂ) : (rootSubgroup (G := Unit) root t)⁻¹ • z = z :=
      Prod.ext ((smul_fst _ z).trans (mul_zero _)) (Prod.ext
        ((smul_snd _ z).trans (mul_zero _)) ((smul_vec _ z).trans (Matrix.mulVec_zero _)))
    have e := congrFun (congrFun ((zero_value isRationalRep_trivial m').symm.trans
      (congrArg Subtype.val h)) {root}) z
    rw [(ce_apply _ _ z).2, lie_apply isRationalRep_trivial root (m'.2 ∅), h₁] at e
    simp only [hz, MonoidHom.one_apply, curveDeriv_const] at e
    exact zero_ne_one e

/-- The factorization with a correction, with mixed corrections allowed. -/
abbrev weakMixed : MixedFactorization space 0 :=
  (FurtherNotions.EquivariantSplit.unsplit space _ true).obj weakObject

/-- A correction makes the differential of a constant vector, which the radical fixes, have a term
of degree one: the differential of the factorization changes along the radical. -/
theorem correction_value : ∃ m : space.cochainModule weakMixed.carrier,
    m.1 = Forms.single ∅ (fun _ => ((0, 1), 0)) ∧ ∀ z : space.Point,
      ((derivedInvariants (F := 0) weakMixed).2 m).1 ∅ z = ((0, 0), -z.2.2 0) ∧
        ((derivedInvariants (F := 0) weakMixed).2 m).1 {root} z = ((z.2.2 1, 0), 0) := by
  let f : space.Point → (ℂ × ℂ) × ℂ := fun _ => ((0, 1), 0)
  let m : space.cochainModule weakMixed.carrier :=
    ⟨Forms.single ∅ f, single_mem_cochains ∅ (const_mem_regularMaps _)⟩
  have h₀ : m.1 ∅ = f := Forms.single_apply_self (∅ : Finset (Root 2 1)) f
  have h₁ : m.1 {root} = 0 := Forms.single_apply_ne (Finset.singleton_ne_empty root) f
  have hl : space.lie weakRep root f = 0 :=
    (congrArg curveDeriv (funext fun t => funext fun z => by
      rw [mapRep_apply, weakRep_root, Module.End.one_apply])).trans (curveDeriv_const f)
  refine ⟨m, rfl, fun z => ⟨?_, ?_⟩⟩
  · rw [total_value]
    refine ((congrArg₂ (· + ·) (ce_apply weakRep m.1 z).1
      (act_empty weakSign weakSign weakField m.1 z)).trans (zero_add _)).trans ?_
    rw [weakField_empty, h₀, weakOperator_apply]
    exact Prod.ext rfl (by simp [f])
  · refine (root_value (F := 0) weakMixed m root z).trans ?_
    rw [h₀, h₁]
    show space.lie weakRep root f z - weakField ∅ z 0 + weakField {root} z (f z) = _
    rw [hl, weakField_root, weakCorrection_apply]
    simp [f]

end Koszul

/-! ### Functions on the Borel subgroup -/

/-- The derived invariants of the functions on `B`, which acts by right translations: an elementary
matrix adds a multiple of one column to another. -/
theorem entry_value (i j : Fin n) : ∃ m : (rightTranslations n).cochainModule ℂ,
    m.1 = Forms.single ∅ (entryFunction i j) ∧
      (derivedInvariants (F := 0) (functionFactorization _)).1 m = m ∧
      ∀ r b, ((derivedInvariants (F := 0) (functionFactorization _)).2 m).1 {r} b =
        if j = r.col then entryFunction i r.row b else 0 := by
  refine ⟨⟨_, single_mem_cochains ∅ (regularMaps_complex.2 (entryFunction_mem_ring i j))⟩, rfl,
    Subtype.ext (funext fun T => funext fun b => ?_), fun r b => ?_⟩
  · show (-1 : ℂ) ^ T.card * Forms.single ∅ (entryFunction i j) T b =
      Forms.single ∅ (entryFunction i j) T b
    by_cases hT : T = ∅
    · rw [hT, Finset.card_empty, pow_zero, one_mul]
    · rw [Forms.single_apply_ne hT, Pi.zero_apply, mul_zero]
  · refine (congrFun (congrFun (zero_value isRationalRep_trivial _) {r}) b).trans ?_
    rw [ce_single_apply_singleton, lie_entryFunction]

/-- The constant forms on `B` satisfy the equation of Maurer and Cartan: the odd form `ξ_{il}` goes
to `-∑ ξ_{ij} ξ_{jl}`. -/
theorem constant_value (r : Root n 1) : ∃ m : (rightTranslations n).cochainModule ℂ,
    m.1 = Forms.single {r} (fun _ => 1) ∧
      (derivedInvariants (F := 0) (functionFactorization _)).1 m = -m ∧
      ∀ a b : Root n 1, a < b → ∀ z,
        ((derivedInvariants (F := 0) (functionFactorization _)).2 m).1 {a, b} z =
          if a.row = r.row ∧ a.col = b.row ∧ b.col = r.col then (-1 : ℂ) else 0 := by
  have hm : (fun _ => 1) ∈ regularMaps (rightTranslations n).ring ℂ := const_mem_regularMaps 1
  refine ⟨⟨_, single_mem_cochains {r} hm⟩, rfl, Subtype.ext (funext fun T => funext fun z => ?_),
    fun a b hab z => ?_⟩
  · show (-1 : ℂ) ^ T.card * Forms.single {r} (fun _ => 1) T z = -Forms.single {r} (fun _ => 1) T z
    by_cases hT : T = {r}
    · rw [hT, Finset.card_singleton, pow_one, neg_one_mul]
    · rw [Forms.single_apply_ne hT, Pi.zero_apply, mul_zero, neg_zero]
  refine (congrFun (congrFun (zero_value isRationalRep_trivial _) _) z).trans
    ((ce_constant_pair r (1 : ℂ) hab z).trans (if_congr ?_ rfl rfl))
  simp [Subsingleton.elim a.copy r.copy, Subsingleton.elim b.copy r.copy]

/-- The differential is linear over the functions on the quotient by the radical.  Of the entries
these are the ones on the diagonal, and the zeros below it. -/
theorem entry_smul_iff (i j : Fin n) : (∃ a : (rightTranslations n).invariantRing,
    a.1 = entryFunction i j ∧ ∀ m,
      (derivedInvariants (F := 0) (functionFactorization (rightTranslations n))).2 (a • m) =
        a • (derivedInvariants (F := 0) (functionFactorization (rightTranslations n))).2 m) ↔
      j ≤ i := by
  refine ⟨?_, fun hij => ⟨⟨entryFunction i j, entryFunction_mem_ring i j, fun r t b => ?_⟩, rfl,
    fun m => map_smul _ _ _⟩⟩
  · rintro ⟨a, ha, -⟩
    refine not_lt.1 fun hij => ?_
    have h := (entryFunction_smul i j ⟨0, i, j, hij⟩ 1 (1 : borelSubgroup n)).symm.trans
      ((congrFun ha _).symm.trans ((a.2.2 _ 1 _).trans (congrFun ha _)))
    simp [entryFunction] at h
  · rw [entryFunction_smul, sub_eq_self]
    split_ifs with hj
    · subst hj
      exact mul_eq_zero_of_right t (b.2 (r.row_lt_col.trans_le hij))
    · exact mul_zero t

/-! ### Free actions -/

section Free

variable {S : BorelSpace Unit unitFunctions n 1} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ)

include hρ in
/-- A map that the differential kills commutes with the radical. -/
theorem apply_smul_of_closed {f : S.Point → W} (hf : f ∈ regularMaps S.ring W)
    (h : S.ce ρ (Forms.single ∅ f) = 0) (r : Root n 1) (t : ℂ) (z : S.Point) :
    f ((rootSubgroup r t : EquivGroup Unit n 1) • z) = ρ (rootSubgroup r t) (f z) := by
  have e := congrFun (congrArg Subtype.val (rootSubgroup_apply_eq_self
    (isRationalRep_moduleRep (S := S) hρ) (a := r) (w := ⟨f, hf⟩)
    (Subtype.ext ((coe_rootLie_moduleRep hρ r ⟨f, hf⟩).trans (lie_eq_zero_of_ce_single h r))) t))
    ((rootSubgroup r t : EquivGroup Unit n 1) • z)
  refine e.symm.trans ?_
  show ρ _ (f ((rootSubgroup r t)⁻¹ • rootSubgroup r t • z)) = _
  rw [inv_smul_smul]

/-- If `B` acts freely, with an equivariant map to `B`, then the cycles of the derived invariants of
a trivial bundle are, up to boundaries, the sections that the radical fixes. -/
theorem free_value (β : BorelSpace.Morphism S (rightTranslations n)) (m : S.cochainModule W)
    (hm : (derivedInvariants (F := 0) (zeroFactorization S hρ)).2 m = 0) :
    ∃! f : S.Point → W, (∀ (r : Root n 1) (t : ℂ) z,
        f ((rootSubgroup r t : EquivGroup Unit n 1) • z) = ρ (rootSubgroup r t) (f z)) ∧
      ∃ m' k : S.cochainModule W, k.1 = Forms.single ∅ f ∧
        (derivedInvariants (F := 0) (zeroFactorization S hρ)).2 m' = m - k := by
  have total := zero_value (S := S) hρ
  have hce : S.ce ρ m.1 = 0 := (total m).symm.trans (congrArg Subtype.val hm)
  have e₀ : FurtherTheory.degreePart S.Point W 0 m.1 = Forms.single ∅ (m.1 ∅) := funext fun V => by
    rw [degreePart_apply]
    by_cases hV : V = ∅
    · rw [hV, Forms.single_apply_self, Finset.card_empty, if_pos rfl]
    · rw [Forms.single_apply_ne hV, if_neg fun h => hV (Finset.card_eq_zero.1 h)]
  have hc : S.ce ρ (Forms.single ∅ (m.1 ∅)) = 0 := by
    rw [← e₀, ce_degreePart hρ m.2, hce, map_zero]
  have hs := single_mem_cochains (S := S) ∅ (m.2 ∅)
  obtain ⟨y, hy, e⟩ := exists_ce_eq_of_morphism β hρ (sub_mem m.2 hs)
    (by rw [Pi.sub_apply, Forms.single_apply_self, sub_self])
    (by
      have h := ceOn_add (K := Finset.univ) hρ (sub_mem m.2 hs) hs
      rw [sub_add_cancel] at h
      exact ((add_zero _).symm.trans (congrArg (_ + ·) hc.symm)).trans (h.symm.trans hce))
  refine ⟨m.1 ∅, ⟨apply_smul_of_closed hρ (m.2 ∅) hc, ⟨y, hy⟩, ⟨_, hs⟩, rfl,
    Subtype.ext ((total _).trans e)⟩, ?_⟩
  rintro f ⟨-, m', k, ek, ed⟩
  have h := congrFun ((total m').symm.trans (congrArg Subtype.val ed)) ∅
  rw [ce_empty hρ m'.2] at h
  have h' : m.1 ∅ - k.1 ∅ = 0 := h.symm
  rw [ek, Forms.single_apply_self] at h'
  exact (sub_eq_zero.1 h').symm

end Free

/-! ### One copy after the others -/

section Push

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  {F : S.invariantRing} (X : MixedFactorization S' fun z => F.1 (P.toMorphism.toFun z))

/-- A function that the radicals fix, on the larger space. -/
def pullInvariant (F : S.invariantRing) : S'.invariantRing :=
  ⟨fun z => F.1 (P.toMorphism.toFun z), P.toMorphism.regular _ F.2.1, fun r t z => by
    refine (congrArg F.1 (P.toMorphism.map_smul _ z)).trans ?_
    by_cases h : r.copy ∈ Set.range P.toMorphism.copies
    · obtain ⟨k, hk⟩ := h
      rw [show r = Root.mapCopy P.toMorphism.copies ⟨k, r.row, r.col, r.row_lt_col⟩ from
        Root.ext hk.symm rfl rfl, restrictHom_rootSubgroup_map]
      exact F.2.2 _ t _
    · rw [restrictHom_rootSubgroup_of_notMem _ h, one_smul]⟩

/-- The derived quotient by one copy of `B` is the push-forward: its derived invariants are the part
of those of the factorization that the torus of this copy fixes. -/
theorem push_value :
    let Y := P.pushObj X
    ∃ e : S.cochainModule Y.carrier → S'.cochainModule X.carrier, Function.Injective e ∧
      (∀ m, m ∈ Set.range e ↔ ∀ c, S'.formRep X.rep (copyTorus G P.copy c) m.1 = m.1) ∧
      ∀ m m', e (m + m') = e m + e m' ∧
        (∀ a : S.invariantRing, e (a • m) = pullInvariant P a • e m) ∧
        e ((derivedInvariants Y).2 m) =
          (derivedInvariants (F := pullInvariant P F) X).2 (e m) ∧
        e ((derivedInvariants Y).1 m) =
          (derivedInvariants (F := pullInvariant P F) X).1 (e m) := by
  let X' : MixedFactorization S' (pullInvariant P F).1 := X
  have hd (m : S.cochainModule (P.pushObj X).carrier) :
      P.flattenFibre X.rep ((derivedInvariants (P.pushObj X)).2 m).1 = ((derivedInvariants X').2
        ⟨P.flattenFibre X.rep m.1, P.flatten_mem_cochains X.rep m.2⟩).1 := by
    rw [total_value, total_value]
    exact P.flatten_total X m.2
  refine ⟨fun m => ⟨P.flattenFibre X.rep m.1, P.flatten_mem_cochains X.rep m.2⟩,
    fun m m' h => Subtype.ext (P.flattenFibre_injective X.rep (congrArg Subtype.val h)),
    fun m => ⟨?_, fun hi => ?_⟩, fun m m' => ⟨Subtype.ext (P.flattenFibre_add X.rep m.1 m'.1),
      fun a => Subtype.ext (funext fun _ => funext fun _ => smul_comm _ _ _),
      Subtype.ext (hd m),
      Subtype.ext (P.flattenFibre_totalSign X.rep X.sign X.sign_rep m.1)⟩⟩
  · rintro ⟨m, rfl⟩
    exact P.isFibreInvariant_flatten X.rep m.1
  · exact ⟨⟨fun U x => ⟨P.unflatten m.1 U x, P.unflatten_mem X.rep m.2 hi U x⟩,
      P.unflatten_regular X.rep m.2 hi⟩, Subtype.ext (P.flatten_unflatten m.1)⟩

end Push

end OblomkovRozansky.DerivedInvariantsSanity

end
