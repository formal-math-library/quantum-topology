/-
Simple D-modules with nilpotent fields along an orbit.
-/
import Canon.ClassicalLanglands.VectorFieldAlgebra
import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Sections
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SliceEigen
import Canon.Lemmas.ClassicalLanglands.DModule.AffineHom
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleSections
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSupport
import Canon.Lemmas.LanglandsStatement.Semipurity.DeltaLocalization
import Canon.Lemmas.LanglandsStatement.Semipurity.FieldRestriction
import Canon.Lemmas.SatakeCategory.IntermediateUniqueness
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Simple D-modules with nilpotent fields along an orbit

Let `C` be an irreducible smooth subvariety of dimension at most `d` and `d` vector fields near
one of its points, tangent to `C`, triangular for brackets and independent at the point. A simple
module living on the closure of `C`, not zero near the point, on which the fields act locally
nilpotently is the intermediate extension of `O_C`, if they do so on the latter: near the point the
fields span the tangent derivations of `C`, so their common kernels on both modules consist of
eigenvectors of these for the same functions.

## Main results

* `ClassicalLanglands.exists_ne_zero_forall_smul_eq_zero`: the common kernel.
* `ClassicalLanglands.nonempty_iso_of_nilpotentFields`: the simple module is the extension.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace

namespace ClassicalLanglands

/-- A triangular family of elements, nilpotent on a non-zero group that they keep, kills a
non-zero element of it. -/
theorem exists_ne_zero_forall_smul_eq_zero {k D N : Type*} [Field k] [Ring D] [Algebra k D]
    [AddCommGroup N] [Module D N] {d : ℕ} (ξ : Fin d → D)
    (hbr : ∀ a b, a < b → ξ b * ξ a - ξ a * ξ b ∈ Submodule.span k (ξ '' Set.Ioi a))
    (K : AddSubgroup N) (hK : ∀ a, ∀ m ∈ K, ξ a • m ∈ K)
    (hnil : ∀ a, ∀ m ∈ K, ∃ i : ℕ, ξ a ^ i • m = 0) (hne : ∃ m ∈ K, m ≠ 0) :
    ∃ m ∈ K, m ≠ 0 ∧ ∀ a, ξ a • m = 0 := by
  classical
  suffices h : ∀ i ≤ d, ∃ m ∈ K, m ≠ 0 ∧ ∀ a : Fin d, d - i ≤ a → ξ a • m = 0 by
    obtain ⟨m, hm, hm0, hkill⟩ := h d le_rfl
    exact ⟨m, hm, hm0, fun a => hkill a (by omega)⟩
  intro i hi
  induction i with
  | zero =>
    obtain ⟨m, hm, hm0⟩ := hne
    exact ⟨m, hm, hm0, fun a ha => absurd a.2 (by omega)⟩
  | succ i ih =>
    obtain ⟨m, hm, hm0, hkill⟩ := ih (Nat.le_of_succ_le hi)
    let b : Fin d := ⟨d - (i + 1), by omega⟩
    have hpow : ∀ j, ξ b ^ j • m ∈ K ∧ ∀ l, b < l → ξ l • ξ b ^ j • m = 0 := by
      intro j
      induction j with
      | zero =>
        refine ⟨by rwa [pow_zero, one_smul], fun l hl => ?_⟩
        rw [pow_zero, one_smul]
        exact hkill l (by have := Fin.lt_def.1 hl; simp only [b] at this; omega)
      | succ j ihj =>
        refine ⟨by rw [pow_succ', mul_smul]; exact hK b _ ihj.1, fun l hl => ?_⟩
        have hspan : ∀ x ∈ Submodule.span k (ξ '' Set.Ioi b), x • ξ b ^ j • m = 0 := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨a, ha, rfl⟩ := hx
            exact ihj.2 a ha
          | zero => exact zero_smul _ _
          | add x y _ _ hx hy => rw [add_smul, hx, hy, add_zero]
          | smul c x _ hx => rw [Algebra.smul_def, mul_smul, hx, smul_zero]
        have h := hspan _ (hbr b l hl)
        rw [sub_smul, mul_smul, mul_smul, ihj.2 l hl, smul_zero, sub_zero] at h
        rwa [pow_succ', mul_smul]
    let p := Nat.find (hnil b m hm)
    have hp : ξ b ^ p • m = 0 := Nat.find_spec (hnil b m hm)
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
      hm0 (by rwa [h0, pow_zero, one_smul] at hp)
    refine ⟨ξ b ^ q • m, (hpow q).1, Nat.find_min (hnil b m hm) (hq ▸ q.lt_succ_self : q < p),
      fun a ha => ?_⟩
    rcases (show b ≤ a from ha).eq_or_lt with rfl | h
    · rw [← mul_smul, ← pow_succ', ← hq, hp]
    · exact (hpow q).2 a h

attribute [local instance] sectionsAlgebra operatorsRing

attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable [CharZero k]

/-- A vector field in the frame of coordinates. -/
theorem vectorField_eq_sum_op {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (E : vectorFields X U) :
    E.1 = ∑ l, (differentialFrameOn X hU c).coeff (vectorFieldDerivation E (c.coord l)) *
      (differentialFrameOn X hU c).op l := by
  refine evalOperators_injective X hU (Subtype.ext (LinearMap.ext fun a => ?_))
  change vectorFieldDerivation E a = _
  rw [map_sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine (DFunLike.congr_fun (c.derivation_eq_sum (vectorFieldDerivation E)) a).trans ?_
  refine (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := Γ(X.left, U))
    (M := Γ(X.left, U))) _ _) a).trans ?_
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, coe_differentialFrameOn_coeff]
  change _ * c.deriv l a = restrictSections X le_rfl _ *
    ((differentialFrameOn X hU c).op l).1 ⟨U, le_rfl⟩ a
  rw [restrictSections_self, differentialFrameOn_op_apply]

omit [CharZero k] in
/-- A field keeping the functions vanishing on a set keeps them on basic opens. -/
theorem notMem_basicOpen_vectorField_restrict {C : Set X.left} {U : X.left.Opens}
    (hU : IsAffineOpen U) (g : Γ(X.left, U)) (E : vectorFields X U)
    (hE : ∀ f, (∀ x ∈ C, x ∉ X.left.basicOpen f) →
      ∀ x ∈ C, x ∉ X.left.basicOpen (vectorFieldDerivation E f))
    {a : Γ(X.left, X.left.basicOpen g)} (ha : ∀ x ∈ C, x ∉ X.left.basicOpen a) :
    ∀ x ∈ C, x ∉ X.left.basicOpen
      (vectorFieldDerivation (restrictVectorField (X.left.basicOpen_le g) E) a) := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : IsLocalization.Away g Γ(X.left, X.left.basicOpen g) := hU.isLocalization_basicOpen g
  obtain ⟨⟨f, ⟨_, m, rfl⟩⟩, hf⟩ := IsLocalization.surj (Submonoid.powers g) a
  let res := restrictSections X (X.left.basicOpen_le g)
  change a * res (g ^ m) = res f at hf
  have hF : res (g * f) = a * res (g ^ (m + 1)) := by
    rw [map_mul, ← hf, pow_succ, map_mul]; ring
  have hEF := hE (g * f) fun x hx hxF => by
    rw [Scheme.basicOpen_mul] at hxF
    have h : x ∈ X.left.basicOpen (res f) := by
      change x ∈ X.left.basicOpen ((X.left.presheaf.map (homOfLE (X.left.basicOpen_le g)).op) f)
      rw [Scheme.basicOpen_res]
      exact hxF
    rw [← hf, Scheme.basicOpen_mul] at h
    exact ha x hx h.1
  intro x hx hxa
  have hV := hU.basicOpen g
  have hxV : x ∈ X.left.basicOpen g := X.left.basicOpen_le _ hxa
  let q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have hmem : ∀ b, b ∈ q ↔ x ∉ X.left.basicOpen b := fun b =>
    (iff_not_comm.1 (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hV ⟨x, hxV⟩ b))
  have hunit : res (g ^ (m + 1)) ∉ q := fun h =>
    (hV.primeIdealOf ⟨x, hxV⟩).isPrime.ne_top (q.eq_top_of_isUnit_mem h
      ((X.left.toRingedSpace.isUnit_res_basicOpen g).pow (m + 1) |> fun h' => by
        rw [map_pow]; exact h'))
  have hd : vectorFieldDerivation (restrictVectorField (X.left.basicOpen_le g) E) (res (g * f)) ∈
      q := by
    rw [Semipurity.vectorFieldDerivation_restrict, hmem]
    change x ∉ X.left.basicOpen ((X.left.presheaf.map (homOfLE (X.left.basicOpen_le g)).op) _)
    rw [Scheme.basicOpen_res]
    exact fun h => hEF x hx h.2
  rw [hF, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd
  have := (Submodule.add_mem_iff_right q (q.mul_mem_right _ ((hmem a).2 (ha x hx)))).1 hd
  exact (hmem _).1 (((hV.primeIdealOf ⟨x, hxV⟩).isPrime.mem_or_mem this).resolve_left hunit) hxa

omit [CharZero k] in
/-- A quasi-coherent D-module without sections on an affine open is zero on it. -/
theorem isZeroOn_of_subsingleton_affine {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) {U : X.left.Opens} (hU : IsAffineOpen U)
    [Subsingleton (sectionsModule X M U)] : IsZeroOn M U := fun V hV => by
  refine subsingleton_of_forall_eq 0 fun s => ?_
  choose g hg hxg using fun x : V => hU.exists_basicOpen_le x (hV x.2)
  refine (SheafOfModules.abSheaf M).eq_of_locally_eq' (fun x : V => X.left.basicOpen (g x)) V
    (fun x => homOfLE (hg x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxg ⟨x, hx⟩⟩) s 0 fun x => ?_
  have : Subsingleton (sectionsModule X M (X.left.basicOpen (g x))) :=
    subsingleton_of_forall_eq 0 fun y => by
      obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU (g x) y
      obtain ⟨b, hb⟩ := exists_mul_pow_restrictSections_eq_one hU (g x) j
      have h := congrArg (mulOn X _ b • ·) ht
      simp only [mulOn_smul_smul, hb] at h
      rw [map_one, one_smul, Subsingleton.elim t 0, map_zero, smul_zero] at h
      exact h.symm
  exact Subsingleton.elim (α := sectionsModule X M (X.left.basicOpen (g x))) _ _

omit [CharZero k] in
/-- The sections on the open are the quotient of the operators by the relations. -/
def IsQuotientOn {V : X.left.Opens}
    (I : Submodule (differentialOperatorsOn X V) (differentialOperatorsOn X V))
    (L : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  Nonempty ((differentialOperatorsOn X V ⧸ I) ≃ₗ[differentialOperatorsOn X V] dSections L V)

/-- The delta form passes to basic open subsets. -/
theorem IsQuotientOn.basicOpen {V : X.left.Opens} {hV : IsAffineOpen V} {n : ℕ}
    {c : CoordinateSystem k Γ(X.left, V) (Fin n)} {S : Set (Fin n)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : IsQuotientOn (deltaRelations hV c S) L)
    (hL : isQuasicoherentDModule X L) (g : Γ(X.left, V)) :
    IsQuotientOn (deltaRelations (hV.basicOpen g) (basicOpenCoordinates X hV g c) S) L :=
  h.elim (Semipurity.nonempty_deltaEquiv_basicOpen hV c g S hL)

/-- The intermediate extension is a delta module near the points of the subvariety. -/
theorem exists_isQuotientOn {C : Set X.left}
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : IsIntermediateExtensionOfStructure X C L) {x : X.left} (hx : x ∈ C) :
    ∃ (V : X.left.Opens) (hV : IsAffineOpen V) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (S : Set (Fin n)),
      x ∈ V ∧ (∀ y ∈ V, y ∈ C ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) ∧
        IsQuotientOn (deltaRelations hV c S) L :=
  hL.2.2.2 x hx

/-- The intermediate extension is quasi-coherent and lives on the closure of the subvariety. -/
theorem isQuasicoherent_and_isZeroOn {C : Set X.left}
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : IsIntermediateExtensionOfStructure X C L) :
    isQuasicoherentDModule X L ∧ IsZeroOn L ⟨(closure C)ᶜ, isClosed_closure.isOpen_compl⟩ :=
  ⟨hL.1.1.1, hL.2.1⟩

/-- A quotient of a ring has a generator killed by the relations. -/
theorem exists_generator_of_quotientEquiv {D N : Type*} [Ring D] [AddCommGroup N] [Module D N]
    {I : Submodule D D} (e : (D ⧸ I) ≃ₗ[D] N) :
    ∃ v : N, (∀ P ∈ I, P • v = 0) ∧ ∀ x, ∃ P : D, P • v = x := by
  have h : ∀ P : D, P • e (Submodule.Quotient.mk 1) = e (Submodule.Quotient.mk P) := fun P => by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  refine ⟨e (Submodule.Quotient.mk 1), fun P hP => ?_, fun x => ?_⟩
  · rw [h, (Submodule.Quotient.mk_eq_zero _).2 hP, map_zero]
  · obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (e.symm x)
    exact ⟨P, by rw [h, hP, e.apply_symm_apply]⟩

/-- The generator of a delta module. -/
theorem IsQuotientOn.exists_generator {V : X.left.Opens} {hV : IsAffineOpen V} {n : ℕ}
    {c : CoordinateSystem k Γ(X.left, V) (Fin n)} {S : Set (Fin n)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : IsQuotientOn (deltaRelations hV c S) L) :
    ∃ v : sectionsModule X L V, (∀ i ∈ S, (differentialFrameOn X hV c).coeff (c.coord i) • v = 0) ∧
      (∀ i ∉ S, (differentialFrameOn X hV c).op i • v = 0) ∧
      (∀ x, ∃ P : differentialOperatorsOn X V, P • v = x) :=
  (h.elim exists_generator_of_quotientEquiv).imp fun _ hv =>
    ⟨fun i hi => hv.1 _ (Submodule.subset_span (.inl ⟨i, hi, rfl⟩)),
      fun i hi => hv.1 _ (Submodule.subset_span (.inr ⟨i, hi, rfl⟩)), hv.2⟩

/-- Simple modules of sections on a chart with common kernels of fields spanning the tangent
derivations of a coordinate subspace are isomorphic if one is its delta module. -/
theorem nonempty_linearEquiv_sections_of_fields [Smooth X.hom] {V : X.left.Opens}
    (hV : IsAffineOpen V) {r s : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin r ⊕ Fin s))
    [IsDomain (Γ(X.left, V) ⧸ c.subspaceIdeal)]
    {L M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : IsQuotientOn (deltaRelations hV (c.reindex finSumFinEquiv) (Set.range (Fin.natAdd r))) L)
    (E : Fin r → vectorFields X V)
    (hE : ∀ a j, vectorFieldDerivation (E a) (c.coord (.inr j)) ∈ c.subspaceIdeal)
    (hdet : IsUnit (Matrix.of fun a i => Ideal.Quotient.mk c.subspaceIdeal
      (vectorFieldDerivation (E a) (c.coord (.inl i)))).det)
    [IsSimpleModule (differentialOperatorsOn X V) (sectionsModule X L V)]
    [IsSimpleModule (differentialOperatorsOn X V) (sectionsModule X M V)]
    {w' : sectionsModule X L V} (hw'0 : w' ≠ 0)
    (hw'c : ∀ j, mulOn X V (c.coord (.inr j)) • w' = 0) (hw'E : ∀ a, (E a).1 • w' = 0)
    {w : sectionsModule X M V} (hw0 : w ≠ 0)
    (hwc : ∀ j, mulOn X V (c.coord (.inr j)) • w = 0) (hwE : ∀ a, (E a).1 • w = 0) :
    Nonempty (sectionsModule X L V ≃ₗ[differentialOperatorsOn X V] sectionsModule X M V) := by
  classical
  let Φ := differentialFrameOn X hV (c.reindex finSumFinEquiv)
  let S : Φ.Slice c.quotient.differentialFrame :=
    { proj := c.slice.proj
      proj_surjective := c.slice.proj_surjective
      coord := c.slice.coord
      ker_proj := c.slice.ker_proj
      der_coord := c.slice.der_coord
      proj_der := c.slice.proj_der }
  let : Algebra ℚ Γ(X.left, V) := ((algebraMap k Γ(X.left, V)).comp (algebraMap ℚ k)).toAlgebra
  have hker : ∀ {P : SheafOfModules.{u} (differentialOperatorSheaf X)}
      {m : sectionsModule X P V}, (∀ j, mulOn X V (c.coord (.inr j)) • m = 0) → m ∈ S.kernel _ :=
    fun h j => (congrArg (· • _) (coe_differentialFrameOn_coeff X hV _ _)).trans (h j)
  have hc : ∀ l, (c.reindex finSumFinEquiv).coord l = c.coord (finSumFinEquiv.symm l) :=
    fun l => rfl
  obtain ⟨ν, hν⟩ := S.exists_eigen (fun a => (E a).1)
    (fun a l => vectorFieldDerivation (E a) ((c.reindex finSumFinEquiv).coord l))
    (fun a => vectorField_eq_sum_op hV (c.reindex finSumFinEquiv) (E a))
    (fun a j => by
      rw [hc, finSumFinEquiv_symm_apply_natAdd]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hE a j))
    (by
      simp only [hc, finSumFinEquiv_symm_apply_castAdd]
      exact hdet)
  obtain ⟨v, hvc, hvop, hgen⟩ := hL.exists_generator
  have hv : v ∈ S.kernel (sectionsModule X L V) := fun j =>
    (congrArg (fun f => Φ.coeff f • v) ((congrArg c.coord
      (finSumFinEquiv_symm_apply_natAdd j).symm).trans (hc _).symm)).trans (hvc _ ⟨j, rfl⟩)
  have hop : ∀ i, Φ.op (Fin.castAdd s i) • v = 0 := fun i => hvop _ fun ⟨j, hj⟩ => by
    have := congrArg Fin.val hj
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hv0 : v ≠ 0 := fun h0 => hw'0 <| by
    obtain ⟨P, hP⟩ := hgen w'
    rw [← hP, h0, smul_zero]
  have := ClassicalLanglands.smooth_sections (X := X) hV
  have := c.smooth_quotient_subspaceIdeal
  refine S.nonempty_linearEquiv_of_eigen hv hop (fun J hJ => ?_) hv0 hw'0 (hker hw'c)
    (hν _ _ (hker hw'c) hw'E) hw0 (hker hwc) (hν _ _ (hker hwc) hwE)
  refine or_iff_not_imp_left.2 fun h => SatakeCategory.eq_top_of_derivation_mem (k := k) J h
    fun D a ha => ?_
  rw [c.quotient.derivation_eq_sum D]
  change Derivation.coeFnAddMonoidHom
    (∑ i, D (c.quotient.coord i) • c.quotient.deriv i) a ∈ J
  rw [map_sum, Finset.sum_apply]
  exact sum_mem fun i _ => J.mul_mem_left _ (hJ i a ha)

/-- A module living on a coordinate subspace has non-zero sections killed by the coordinates. -/
theorem exists_ne_zero_forall_coord_smul_eq_zero {V : X.left.Opens} (hV : IsAffineOpen V) {r s : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin r ⊕ Fin s))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (h0 : ∀ j, Subsingleton (sectionsModule X M (X.left.basicOpen (c.coord (.inr j)))))
    [Nontrivial (sectionsModule X M V)] :
    ∃ m : sectionsModule X M V, m ≠ 0 ∧ ∀ j, mulOn X V (c.coord (.inr j)) • m = 0 := by
  let Φ := differentialFrameOn X hV (c.reindex finSumFinEquiv)
  let S : Φ.Slice c.quotient.differentialFrame :=
    { proj := c.slice.proj
      proj_surjective := c.slice.proj_surjective
      coord := c.slice.coord
      ker_proj := c.slice.ker_proj
      der_coord := c.slice.der_coord
      proj_der := c.slice.proj_der }
  let : Algebra ℚ Γ(X.left, V) := ((algebraMap k Γ(X.left, V)).comp (algebraMap ℚ k)).toAlgebra
  let : Module ℚ (sectionsModule X M V) := S.ratModule _
  have hT : S.IsTorsion (sectionsModule X M V) := fun m j => by
    obtain ⟨p, hp⟩ := exists_pow_smul_eq_zero hM hV (c.coord (.inr j)) m
      ((h0 j).elim _ _)
    exact ⟨p, (congrArg (· • m) (coe_differentialFrameOn_coeff X hV _ _)).trans hp⟩
  by_contra hcon
  push Not at hcon
  have hK : Subsingleton (S.kernel (sectionsModule X M V)) :=
    subsingleton_of_forall_eq 0 fun m => Subtype.ext <| by_contra fun hm => by
      obtain ⟨j, hj⟩ := hcon m.1 hm
      exact hj ((congrArg (· • m.1) (coe_differentialFrameOn_coeff X hV _ _)).symm.trans (m.2 j))
  exact not_subsingleton (sectionsModule X M V) (S.components hT).injective.subsingleton

omit [CharZero k] in
/-- Brackets in spans restrict. -/
theorem bracket_mem_span_restrict {U V : X.left.Opens} (h : V ≤ U) {d : ℕ}
    (v : Fin d → vectorFields X U) {a b : Fin d}
    (hab : (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a)) :
    (restrictVectorField h (v b)).1 * (restrictVectorField h (v a)).1 -
        (restrictVectorField h (v a)).1 * (restrictVectorField h (v b)).1 ∈
      Submodule.span k ((fun l => (restrictVectorField h (v l)).1) '' Set.Ioi a) := by
  have h' := Submodule.mem_map_of_mem (f := (restrictOperators X h).toLinearMap) hab
  rw [Submodule.map_span, ← Set.image_comp] at h'
  simp only [AlgHom.toLinearMap_apply, map_sub, map_mul] at h'
  exact h'

omit [CharZero k] in
/-- A field of an open kills after enough steps the restriction of what it kills. -/
theorem exists_pow_restrict_smul_eq_zero {U V : X.left.Opens} (h : V ≤ U)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (E : vectorFields X U)
    {t : sectionsModule X M U} (ht : ∃ i : ℕ, E.1 ^ i • t = 0) :
    ∃ i : ℕ, (restrictVectorField h E).1 ^ i • restrictModule X M h t = 0 := by
  obtain ⟨i, hi⟩ := ht
  refine ⟨i, ?_⟩
  change restrictOperators X h E.1 ^ i • _ = 0
  rw [← map_pow, ← restrictModule_smul, hi, map_zero]

omit [CharZero k] in
/-- A field moves a section killed by a function to one killed by it when its value on the
function kills the section. -/
theorem smul_field_smul_eq_zero {V : X.left.Opens}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (E : vectorFields X V)
    (g : Γ(X.left, V)) {x : sectionsModule X M V} (hx : mulOn X V g • x = 0)
    (hEx : mulOn X V (vectorFieldDerivation E g) • x = 0) : mulOn X V g • E.1 • x = 0 := by
  have h := congrArg (· • x) (vectorField_mul_mulOn E g)
  simp only [mul_smul, add_smul] at h
  rw [hx, smul_zero, show mulOn X V (vectorFieldApply E g) • x = 0 from hEx, zero_add] at h
  exact h.symm

omit [CharZero k] in
/-- An invertible function kills no non-zero section. -/
theorem eq_zero_of_isUnit_smul_eq_zero {V : X.left.Opens}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {b : Γ(X.left, V)} (hb : IsUnit b)
    {x : sectionsModule X M V} (hx : mulOn X V b • x = 0) : x = 0 := by
  obtain ⟨c, hc⟩ := hb.exists_left_inv
  have h := congrArg (mulOn X V c • ·) hx
  simp only [mulOn_smul_smul, hc, map_one, one_smul, smul_zero] at h
  exact h

omit [CharZero k] in
/-- On an open to which the sections of an affine open extend up to units, a triangular family of
nilpotent fields tangent to a coordinate subspace kills a section killed by its coordinates, if
there is a non-zero one. -/
theorem exists_ne_zero_coord_field_smul_eq_zero {U V : X.left.Opens} (hVU : V ≤ U) {s d : ℕ}
    (g : Fin s → Γ(X.left, V)) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (v : Fin d → vectorFields X U)
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a))
    (hnil : ∀ a, ∀ t : sectionsModule X M U, ∃ i : ℕ, (v a).1 ^ i • t = 0)
    (htan : ∀ a j, vectorFieldDerivation (restrictVectorField hVU (v a)) (g j) ∈
      Ideal.span (Set.range g))
    (hlift : ∀ m : sectionsModule X M V, ∃ (b : Γ(X.left, V)) (t : sectionsModule X M U),
      IsUnit b ∧ restrictModule X M hVU t = mulOn X V b • m)
    {m : sectionsModule X M V} (hm0 : m ≠ 0) (hm : ∀ j, mulOn X V (g j) • m = 0) :
    ∃ w : sectionsModule X M V, w ≠ 0 ∧ (∀ j, mulOn X V (g j) • w = 0) ∧
      ∀ a, (restrictVectorField hVU (v a)).1 • w = 0 := by
  let K : AddSubgroup (sectionsModule X M V) :=
    { carrier := {x | ∀ j, mulOn X V (g j) • x = 0}
      zero_mem' := fun j => smul_zero _
      add_mem' := fun hx hy j => by rw [smul_add, hx j, hy j, add_zero]
      neg_mem' := fun hx j => by rw [smul_neg, hx j, neg_zero] }
  have hI : ∀ f ∈ Ideal.span (Set.range g), ∀ x ∈ K, mulOn X V f • x = 0 := fun f hf x hx => by
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨j, rfl⟩ := hf; exact hx j
    | zero => rw [map_zero, zero_smul]
    | add f f' _ _ hf hf' => rw [map_add, add_smul, hf, hf', add_zero]
    | smul a f _ hf => rw [smul_eq_mul, map_mul, mul_smul, hf, smul_zero]
  obtain ⟨b, t, hb, ht⟩ := hlift m
  obtain ⟨w, ⟨hwK, -⟩, hw0, hw⟩ := exists_ne_zero_forall_smul_eq_zero (k := k)
    (fun a => (restrictVectorField hVU (v a)).1)
    (fun a b hab => bracket_mem_span_restrict hVU v (hbr a b hab))
    (K ⊓ (restrictModule X M hVU).range)
    (fun a x ⟨hx, t, ht⟩ =>
      ⟨fun j => smul_field_smul_eq_zero _ (g j) (hx j) (hI _ (htan a j) x hx),
        (v a).1 • t, (restrictModule_smul X M hVU _ t).trans (congrArg (_ • ·) ht)⟩)
    (fun a x ⟨_, t, ht⟩ => ht ▸ exists_pow_restrict_smul_eq_zero hVU (v a) (hnil a t))
    ⟨restrictModule X M hVU t, ⟨fun j => by
      rw [ht, mulOn_smul_smul, mul_comm, ← mulOn_smul_smul, hm j, smul_zero], t, rfl⟩, fun h =>
      hm0 (eq_zero_of_isUnit_smul_eq_zero hb (ht ▸ h))⟩
  exact ⟨w, hw0, hwK, hw⟩

omit [CharZero k] in
/-- The ideal of a coordinate subspace meeting an irreducible set in itself is prime. -/
theorem isPrime_subspaceIdeal_of_isIrreducible [Smooth X.hom] {V : X.left.Opens}
    (hV : IsAffineOpen V) {r s : ℕ} (c : CoordinateSystem k Γ(X.left, V) (Fin r ⊕ Fin s))
    {C : Set X.left} (hirr : IsIrreducible C)
    (hrange : ∀ y ∈ V, y ∈ C ↔ ∀ j, y ∉ X.left.basicOpen (c.coord (.inr j)))
    {x₀ : X.left} (hx₀ : x₀ ∈ C) (hx₀V : x₀ ∈ V) : c.subspaceIdeal.IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : Γ(X.left, V)) ∈ c.subspaceIdeal := h ▸ Submodule.mem_top
    have := (mem_subspaceIdeal_iff hV c 1).1 h1 x₀ hx₀V ((hrange _ hx₀V).1 hx₀)
    rw [Scheme.basicOpen_of_isUnit _ isUnit_one] at this
    exact this hx₀V
  · simp only [mem_subspaceIdeal_iff hV c] at hab ⊢
    by_contra! h
    obtain ⟨⟨y, hy, hyc, hya⟩, z, hz, hzc, hzb⟩ := h
    obtain ⟨w, hw, hwa, hwb⟩ := hirr.isPreirreducible _ _ (X.left.basicOpen a).isOpen
      (X.left.basicOpen b).isOpen ⟨y, (hrange y hy).2 hyc, hya⟩ ⟨z, (hrange z hz).2 hzc, hzb⟩
    have hwV : w ∈ V := X.left.basicOpen_le _ hwa
    refine hab w hwV ((hrange w hwV).1 hw) ?_
    rw [Scheme.basicOpen_mul]
    exact ⟨hwa, hwb⟩

/-- A coordinate subspace inside a closed set is at most as big. -/
theorem le_of_topologicalKrullDim_le [Smooth X.hom] {V : X.left.Opens} (hV : IsAffineOpen V)
    {r s d : ℕ} (c : CoordinateSystem k Γ(X.left, V) (Fin r ⊕ Fin s))
    (hprime : c.subspaceIdeal.IsPrime) {Z : Set X.left}
    (hZ : ∀ y ∈ V, (∀ j, y ∉ X.left.basicOpen (c.coord (.inr j))) → y ∈ Z)
    (hdim : topologicalKrullDim ↥Z ≤ d) : r ≤ d := by
  have := ClassicalLanglands.smooth_sections (X := X) hV
  have := c.smooth_quotient_subspaceIdeal
  let φ := Ideal.Quotient.mk c.subspaceIdeal
  have hmem : ∀ y, hV.fromSpec (PrimeSpectrum.comap φ y) ∈ Z := fun y => by
    refine hZ _ (hV.range_fromSpec.subset (Set.mem_range_self _)) fun j => ?_
    rw [fromSpec_mem_basicOpen_iff, not_not]
    change φ (c.coord (.inr j)) ∈ y.asIdeal
    rw [show φ (c.coord (.inr j)) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)]
    exact zero_mem _
  have h : ringKrullDim (Γ(X.left, V) ⧸ c.subspaceIdeal) ≤ topologicalKrullDim ↥Z := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ((hV.fromSpec.isOpenEmbedding.isEmbedding.comp
      (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ φ
        Ideal.Quotient.mk_surjective).isEmbedding).codRestrict _
          hmem).isInducing.topologicalKrullDim_le
  rw [c.quotient.ringKrullDim_eq] at h
  exact_mod_cast h.trans hdim

omit [CharZero k] in
/-- A point of a restricted basic open. -/
theorem mem_basicOpen_res_iff {U V : X.left.Opens} (h : V ≤ U) {x : X.left} (hx : x ∈ V)
    (a : Γ(X.left, U)) :
    x ∈ X.left.basicOpen (restrictSections X h a) ↔ x ∈ X.left.basicOpen a := by
  change x ∈ X.left.basicOpen ((X.left.presheaf.map (homOfLE h).op) a) ↔ _
  rw [Scheme.basicOpen_res]
  exact ⟨fun h' => h'.2, fun h' => ⟨hx, h'⟩⟩

/-- Delta coordinates on a basic open transported along an equality of opens. -/
theorem exists_chart_of_eq [Smooth X.hom] {V₀ : X.left.Opens} (hV₀ : IsAffineOpen V₀) {n : ℕ}
    (c₀ : CoordinateSystem k Γ(X.left, V₀) (Fin n)) (S : Set (Fin n)) {C : Set X.left}
    (hS₀ : ∀ y ∈ V₀, y ∈ C ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c₀.coord i))
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : isQuasicoherentDModule X L)
    (h₀ : IsQuotientOn (deltaRelations hV₀ c₀ S) L)
    (g₀ : Γ(X.left, V₀)) {V : X.left.Opens} (hV : IsAffineOpen V)
    (hVg : V = X.left.basicOpen g₀) :
    ∃ c : CoordinateSystem k Γ(X.left, V) (Fin n),
      (∀ y ∈ V, y ∈ C ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) ∧
      IsQuotientOn (deltaRelations hV c S) L := by
  subst hVg
  exact ⟨basicOpenCoordinates X hV₀ g₀ c₀, fun y hy => (hS₀ y (X.left.basicOpen_le _ hy)).trans
    (forall₂_congr fun i _ => not_congr (mem_basicOpen_res_iff _ hy _).symm),
    h₀.basicOpen hL g₀⟩

/-- Delta coordinates split along the coordinates cutting out the subspace. -/
theorem split_deltaEquiv {V : X.left.Opens} (hV : IsAffineOpen V) {n r s : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (S : Set (Fin n)) {C : Set X.left}
    (hS : ∀ y ∈ V, y ∈ C ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i))
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : IsQuotientOn (deltaRelations hV c S) L) (ε : Fin r ⊕ Fin s ≃ Fin n)
    (hε : ∀ i, i ∈ S ↔ ∃ j, ε (.inr j) = i) :
    (∀ y ∈ V, y ∈ C ↔ ∀ j, y ∉ X.left.basicOpen ((c.reindex ε.symm).coord (.inr j))) ∧
      IsQuotientOn (deltaRelations hV ((c.reindex ε.symm).reindex finSumFinEquiv)
        (Set.range (Fin.natAdd r))) L := by
  refine ⟨fun y hy => ?_, ?_⟩
  · simp only [CoordinateSystem.reindex_coord, Equiv.symm_symm]
    rw [hS y hy]
    exact ⟨fun h j => h _ ((hε _).2 ⟨j, rfl⟩), fun h i hi => by
      obtain ⟨j, rfl⟩ := (hε i).1 hi
      exact h j⟩
  · let σ : Fin n ≃ Fin (r + s) := ε.symm.trans finSumFinEquiv
    have hc : (c.reindex ε.symm).reindex finSumFinEquiv = c.reindex σ :=
      CoordinateSystem.ext fun _ => rfl
    have hσ : σ '' S = Set.range (Fin.natAdd r) := by
      ext i
      refine ⟨fun ⟨l, hl, hli⟩ => ?_, fun ⟨j, hj⟩ => ⟨ε (.inr j), (hε _).2 ⟨j, rfl⟩, ?_⟩⟩
      · obtain ⟨j, rfl⟩ := (hε l).1 hl
        exact ⟨j, by simpa [σ] using hli⟩
      · simpa [σ] using hj
    have heq : deltaRelations hV ((c.reindex ε.symm).reindex finSumFinEquiv)
        (Set.range (Fin.natAdd r)) = deltaRelations hV c S := by
      rw [hc, ← hσ, deltaRelations_reindex]
    rw [heq]
    exact h

omit [CharZero k] in
/-- The ideal of a coordinate subspace lies in the primes of its points. -/
theorem subspaceIdeal_le_primeIdealOf {V : X.left.Opens} (hV : IsAffineOpen V) {r s : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin r ⊕ Fin s)) {C : Set X.left}
    (hrange : ∀ y ∈ V, y ∈ C ↔ ∀ j, y ∉ X.left.basicOpen (c.coord (.inr j)))
    {x : X.left} (hx : x ∈ C) (hxV : x ∈ V) :
    c.subspaceIdeal ≤ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
  Ideal.span_le.2 (Set.range_subset_iff.2 fun j => by_contra fun h =>
    (hrange x hxV).1 hx j ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hV ⟨x, hxV⟩ _).2 h))

omit [CharZero k] in
/-- Independence of fields at a point passes to a basic open. -/
theorem det_notMem_primeIdealOf {U : X.left.Opens} (hU : IsAffineOpen U) (g : Γ(X.left, U))
    {d : ℕ} (v : Fin d → vectorFields X U) (f : Fin d → Γ(X.left, U)) {x : X.left}
    (hdet : x ∈ X.left.basicOpen (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det)
    (hx : x ∈ X.left.basicOpen g) :
    (Matrix.of fun a b => vectorFieldDerivation
        (restrictVectorField (X.left.basicOpen_le g) (v a))
        (restrictSections X (X.left.basicOpen_le g) (f b))).det ∉
      ((hU.basicOpen g).primeIdealOf ⟨x, hx⟩).asIdeal := by
  rw [← Scheme.mem_basicOpen_iff_notMem_primeIdealOf]
  rw [show (Matrix.of fun a b => vectorFieldDerivation
      (restrictVectorField (X.left.basicOpen_le g) (v a))
      (restrictSections X (X.left.basicOpen_le g) (f b))).det =
    restrictSections X (X.left.basicOpen_le g)
      (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det from ?_]
  · exact (mem_basicOpen_res_iff _ hx _).2 hdet
  · rw [AlgHom.map_det]
    congr 1
    ext a b
    exact Semipurity.vectorFieldDerivation_restrict _ (v a) (f b)

omit [CharZero k] in
/-- Sections over a basic open of a basic open extend up to units. -/
theorem exists_lift_two_steps {U : X.left.Opens} (hU : IsAffineOpen U) (g : Γ(X.left, U))
    (h : Γ(X.left, X.left.basicOpen g))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (m : sectionsModule X M (X.left.basicOpen h)) :
    ∃ (b : Γ(X.left, X.left.basicOpen h)) (t : sectionsModule X M U), IsUnit b ∧
      restrictModule X M ((X.left.basicOpen_le h).trans (X.left.basicOpen_le g)) t =
        mulOn X (X.left.basicOpen h) b • m := by
  obtain ⟨i, t₁, ht₁⟩ := exists_restrictModule_eq_pow_smul hM (hU.basicOpen g) h m
  obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU g t₁
  refine ⟨restrictSections X (X.left.basicOpen_le h)
    (restrictSections X (X.left.basicOpen_le g) g ^ j) *
      restrictSections X (X.left.basicOpen_le h) h ^ i, t,
    (((X.left.toRingedSpace.isUnit_res_basicOpen g).pow j).map _).mul
      ((X.left.toRingedSpace.isUnit_res_basicOpen h).pow i), ?_⟩
  rw [← restrictModule_restrictModule (X.left.basicOpen_le g) (X.left.basicOpen_le h), ht,
    restrictModule_smul, restrictOperators_mulOn, ht₁, mulOn_smul_smul]

omit [CharZero k] in
/-- Independent tangent fields number at most the dimension of the subspace and, if as many, span
its tangent derivations at the point. -/
theorem eq_and_det_notMem {R : Type u} [CommRing R] [Algebra k R] {r s d : ℕ} (hr : r ≤ d)
    (c : CoordinateSystem k R (Fin r ⊕ Fin s))
    (D : Fin d → Derivation k R R) (hD : ∀ a j, D a (c.coord (.inr j)) ∈ c.subspaceIdeal)
    (f : Fin d → R) {p : Ideal R} [p.IsPrime] (hp : c.subspaceIdeal ≤ p)
    (hdet : (Matrix.of fun a b => D a (f b)).det ∉ p) :
    ∃ h : r = d, (Matrix.of fun a i => D a (c.coord (.inl (Fin.cast h.symm i)))).det ∉ p := by
  classical
  let φ := algebraMap R p.ResidueField
  have hφ : ∀ a, φ a = 0 ↔ a ∈ p := fun a => Ideal.algebraMap_residueField_eq_zero
  let A : Matrix (Fin d) (Fin r) R := Matrix.of fun a i => D a (c.coord (.inl i))
  let J : Matrix (Fin r) (Fin d) R := Matrix.of fun i b => c.deriv (.inl i) (f b)
  have hmul : (Matrix.of fun a b => D a (f b)).map φ = A.map φ * J.map φ := by
    ext a b
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply]
    conv_lhs => rw [c.derivation_eq_sum (D a)]
    change φ (Derivation.coeFnAddMonoidHom (∑ l, D a (c.coord l) • c.deriv l) (f b)) = _
    rw [map_sum, Finset.sum_apply, map_sum, Fintype.sum_sum_type]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin s))) fun j _ => ?_, add_zero]
    · exact Finset.sum_congr rfl fun i _ => map_mul φ _ _
    · exact (map_mul φ _ _).trans (by rw [(hφ _).2 (hp (hD a j)), zero_mul])
  have hne : ((Matrix.of fun a b => D a (f b)).map φ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ne_eq, hφ]
    exact hdet
  have hd : d ≤ r := by
    have h := Matrix.rank_mul_le_left (A.map φ) (J.map φ)
    rw [← hmul, Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)), Fintype.card_fin] at h
    exact h.trans ((Matrix.rank_le_card_width _).trans (Fintype.card_fin r).le)
  obtain rfl : r = d := le_antisymm hr hd
  refine ⟨rfl, fun h => hne ?_⟩
  rw [hmul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact mul_eq_zero_of_left ((hφ _).2 h) _

/-- A chart at the point on which the fields have as many values as the subvariety has tangent
coordinates. -/
theorem exists_independentChart [Smooth X.hom] {C : Set X.left} (hirr : IsIrreducible C)
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : IsIntermediateExtensionOfStructure X C L) {U : X.left.Opens} (hU : IsAffineOpen U)
    {d : ℕ} (v : Fin d → vectorFields X U) (f : Fin d → Γ(X.left, U)) {x₀ : X.left}
    (hx₀ : x₀ ∈ C)
    (hdet : x₀ ∈ X.left.basicOpen (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det)
    (htan : ∀ a f, (∀ x ∈ C, x ∉ X.left.basicOpen f) →
      ∀ x ∈ C, x ∉ X.left.basicOpen (vectorFieldDerivation (v a) f))
    (hdim : topologicalKrullDim ↥(closure C) ≤ d) :
    ∃ (g : Γ(X.left, U)) (n s : ℕ) (c : CoordinateSystem k Γ(X.left, X.left.basicOpen g) (Fin n))
      (S : Set (Fin n)) (ε : Fin d ⊕ Fin s ≃ Fin n),
      (∀ i, i ∈ S ↔ ∃ j, ε (.inr j) = i) ∧
      (∀ y ∈ X.left.basicOpen g, y ∈ C ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) ∧
      IsQuotientOn (deltaRelations (hU.basicOpen g) c S) L ∧
      x₀ ∈ X.left.basicOpen (Matrix.of fun a i =>
        vectorFieldDerivation (restrictVectorField (X.left.basicOpen_le g) (v a))
          ((c.reindex ε.symm).coord (.inl i))).det := by
  classical
  have hx₀U : x₀ ∈ U := X.left.basicOpen_le _ hdet
  obtain ⟨V₀, hV₀, n, c₀, S, hx₀V₀, hS₀, h₀⟩ := exists_isQuotientOn hL hx₀
  obtain ⟨g, g₀, hgg, hx₁⟩ := exists_basicOpen_le_affine_inter hU hV₀ x₀ ⟨hx₀U, hx₀V₀⟩
  obtain ⟨c, hS, h⟩ := exists_chart_of_eq hV₀ c₀ S hS₀ (isQuasicoherent_and_isZeroOn hL).1 h₀ g₀
    (hU.basicOpen g) hgg
  obtain ⟨r, s, ε, hε⟩ := exists_sum_equiv S
  let hle := X.left.basicOpen_le g
  have hV₁ := hU.basicOpen g
  let c₁ := c.reindex ε.symm
  obtain ⟨hrange, -⟩ := split_deltaEquiv hV₁ c S hS h ε hε
  have hprime := isPrime_subspaceIdeal_of_isIrreducible hV₁ c₁ hirr hrange hx₀ hx₁
  have hr : r ≤ d := le_of_topologicalKrullDim_le hV₁ c₁ hprime
    (fun y hy h => subset_closure ((hrange y hy).2 h)) hdim
  have htan₁ : ∀ a j, vectorFieldDerivation (restrictVectorField hle (v a))
      (c₁.coord (.inr j)) ∈ c₁.subspaceIdeal := fun a j =>
    (mem_subspaceIdeal_iff hV₁ c₁ _).2 fun y hy hyc =>
      notMem_basicOpen_vectorField_restrict hU g (v a) (htan a) (fun z hz hza =>
        (hrange z (X.left.basicOpen_le _ hza)).1 hz j hza) y ((hrange y hy).2 hyc)
  let A : Matrix (Fin d) (Fin r) Γ(X.left, X.left.basicOpen g) := Matrix.of fun a i =>
    vectorFieldDerivation (restrictVectorField hle (v a)) (c₁.coord (.inl i))
  obtain ⟨rfl, hA⟩ := eq_and_det_notMem hr c₁
    (fun a => vectorFieldDerivation (restrictVectorField hle (v a))) htan₁
    (fun b => restrictSections X hle (f b))
    (p := (hV₁.primeIdealOf ⟨x₀, hx₁⟩).asIdeal)
    (subspaceIdeal_le_primeIdealOf hV₁ c₁ hrange hx₀ hx₁)
    (det_notMem_primeIdealOf hU g v f hdet hx₁)
  have hx : x₀ ∈ X.left.basicOpen A.det :=
    (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hV₁ ⟨x₀, hx₁⟩ _).2 hA
  exact ⟨g, n, s, c, S, ε, hε, hS, h, hx⟩

/-- **A chart at the point on which the fields span the tangent derivations of the subvariety.** -/
theorem exists_tangentChart [Smooth X.hom] {C : Set X.left} (hirr : IsIrreducible C)
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : IsIntermediateExtensionOfStructure X C L) {U : X.left.Opens} (hU : IsAffineOpen U)
    {d : ℕ} (v : Fin d → vectorFields X U) (f : Fin d → Γ(X.left, U)) {x₀ : X.left}
    (hx₀ : x₀ ∈ C)
    (hdet : x₀ ∈ X.left.basicOpen (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det)
    (htan : ∀ a f, (∀ x ∈ C, x ∉ X.left.basicOpen f) →
      ∀ x ∈ C, x ∉ X.left.basicOpen (vectorFieldDerivation (v a) f))
    (hdim : topologicalKrullDim ↥(closure C) ≤ d) :
    ∃ (V : X.left.Opens) (hV : IsAffineOpen V) (hVU : V ≤ U) (s : ℕ)
      (c : CoordinateSystem k Γ(X.left, V) (Fin d ⊕ Fin s)),
      x₀ ∈ V ∧ (∀ y ∈ V, y ∈ C ↔ ∀ j, y ∉ X.left.basicOpen (c.coord (.inr j))) ∧
      IsQuotientOn (deltaRelations hV (c.reindex finSumFinEquiv) (Set.range (Fin.natAdd d))) L ∧
      (∀ a j, vectorFieldDerivation (restrictVectorField hVU (v a)) (c.coord (.inr j)) ∈
        c.subspaceIdeal) ∧
      IsUnit (Matrix.of fun a i => Ideal.Quotient.mk c.subspaceIdeal
        (vectorFieldDerivation (restrictVectorField hVU (v a)) (c.coord (.inl i)))).det ∧
      ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), isQuasicoherentDModule X M →
        ∀ m : sectionsModule X M V, ∃ (b : Γ(X.left, V)) (t : sectionsModule X M U),
          IsUnit b ∧ restrictModule X M hVU t = mulOn X V b • m := by
  obtain ⟨g, n, s, c, S, ε, hε, hS, h, hx⟩ :=
    exists_independentChart hirr hL hU v f hx₀ hdet htan hdim
  let hle := X.left.basicOpen_le g
  have hV₁ := hU.basicOpen g
  let c₁ := c.reindex ε.symm
  let A : Matrix (Fin d) (Fin d) Γ(X.left, X.left.basicOpen g) := Matrix.of fun a i =>
    vectorFieldDerivation (restrictVectorField hle (v a)) (c₁.coord (.inl i))
  let hle' := X.left.basicOpen_le A.det
  have h' := h.basicOpen (isQuasicoherent_and_isZeroOn hL).1 A.det
  have hS' : ∀ y ∈ X.left.basicOpen A.det, y ∈ C ↔
      ∀ i ∈ S, y ∉ X.left.basicOpen ((basicOpenCoordinates X hV₁ A.det c).coord i) :=
    fun y hy => (hS y (hle' hy)).trans (forall₂_congr fun i _ => not_congr
      (mem_basicOpen_res_iff hle' hy _).symm)
  obtain ⟨hrange', he'⟩ :=
    split_deltaEquiv (hV₁.basicOpen A.det) (basicOpenCoordinates X hV₁ A.det c) S hS' h' ε hε
  refine ⟨X.left.basicOpen A.det, hV₁.basicOpen _, hle'.trans hle, s,
    (basicOpenCoordinates X hV₁ A.det c).reindex ε.symm, hx, hrange', he', fun a j => ?_, ?_,
    fun M hM m => exists_lift_two_steps hU g A.det hM m⟩
  · refine (mem_subspaceIdeal_iff (hV₁.basicOpen _) _ _).2 fun y hy hyc =>
      notMem_basicOpen_vectorField_restrict hV₁ A.det (restrictVectorField hle (v a))
        (fun f hf => notMem_basicOpen_vectorField_restrict hU g (v a) (htan a) hf)
        (fun z hz hza => (hrange' z (X.left.basicOpen_le _ hza)).1 hz j hza)
        y ((hrange' y hy).2 hyc)
  · have hu : IsUnit (restrictSections X hle' A.det) :=
      X.left.toRingedSpace.isUnit_res_basicOpen A.det
    rw [AlgHom.map_det] at hu
    have hu' := hu.map (Ideal.Quotient.mk
      ((basicOpenCoordinates X hV₁ A.det c).reindex ε.symm).subspaceIdeal)
    rw [RingHom.map_det] at hu'
    convert hu' using 2
    ext a i
    exact congrArg _ (Semipurity.vectorFieldDerivation_restrict hle'
      (restrictVectorField hle (v a)) (c₁.coord (.inl i)))

omit [CharZero k] in
/-- A module that is zero near no open containing a point has sections on affine opens around it. -/
theorem nontrivial_sectionsModule_of_not_isZeroOn
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    {x : X.left} (hne : ∀ W : X.left.Opens, x ∈ W → ¬ IsZeroOn M W) {V : X.left.Opens}
    (hV : IsAffineOpen V) (hx : x ∈ V) : Nontrivial (sectionsModule X M V) :=
  not_subsingleton_iff_nontrivial.1 fun h =>
    haveI := h
    hne V hx (isZeroOn_of_subsingleton_affine hM hV)

/-- Common kernels of the fields on a chart at a point of the subvariety. -/
theorem exists_ne_zero_field_smul_eq_zero [Smooth X.hom] {C : Set X.left} {U V : X.left.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ U) {d r s : ℕ} (v : Fin d → vectorFields X U)
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a))
    (c : CoordinateSystem k Γ(X.left, V) (Fin r ⊕ Fin s))
    (hrange : ∀ y ∈ V, y ∈ C ↔ ∀ j, y ∉ X.left.basicOpen (c.coord (.inr j)))
    (htan : ∀ a j, vectorFieldDerivation (restrictVectorField hVU (v a)) (c.coord (.inr j)) ∈
      c.subspaceIdeal)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (hM0 : IsZeroOn M ⟨(closure C)ᶜ, isClosed_closure.isOpen_compl⟩)
    (hlift : ∀ m : sectionsModule X M V, ∃ (b : Γ(X.left, V)) (t : sectionsModule X M U),
      IsUnit b ∧ restrictModule X M hVU t = mulOn X V b • m)
    (hnil : ∀ a, ∀ t : sectionsModule X M U, ∃ i : ℕ, (v a).1 ^ i • t = 0)
    [Nontrivial (sectionsModule X M V)] :
    ∃ w : sectionsModule X M V, w ≠ 0 ∧ (∀ j, mulOn X V (c.coord (.inr j)) • w = 0) ∧
      ∀ a, (restrictVectorField hVU (v a)).1 • w = 0 := by
  obtain ⟨m, hm0, hm⟩ := exists_ne_zero_forall_coord_smul_eq_zero hV c hM fun j =>
    hM0 _ fun y hy hyC => by
      obtain ⟨z, hz, hzC⟩ := mem_closure_iff.1 hyC _ (X.left.basicOpen _).isOpen hy
      exact (hrange z (X.left.basicOpen_le _ hz)).1 hzC j hz
  exact exists_ne_zero_coord_field_smul_eq_zero hVU _ v hbr hnil htan hlift hm0 hm

/-- **A simple module with nilpotent fields along a subvariety is its intermediate extension.** -/
theorem nonempty_iso_of_nilpotentFields [Smooth X.hom] [IsAlgClosed k] {C : Set X.left}
    (hC : IsLocallyClosed C) (hirr : IsIrreducible C)
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : IsIntermediateExtensionOfStructure X C L) {U : X.left.Opens} (hU : IsAffineOpen U)
    {d : ℕ} (v : Fin d → vectorFields X U)
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a))
    (f : Fin d → Γ(X.left, U)) {x₀ : X.left} (hx₀ : x₀ ∈ C)
    (hdet : x₀ ∈ X.left.basicOpen (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det)
    (htan : ∀ a f, (∀ x ∈ C, x ∉ X.left.basicOpen f) →
      ∀ x ∈ C, x ∉ X.left.basicOpen (vectorFieldDerivation (v a) f))
    (hdim : topologicalKrullDim ↥(closure C) ≤ d)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsSimpleDModule M)
    (hM0 : IsZeroOn M ⟨(closure C)ᶜ, isClosed_closure.isOpen_compl⟩)
    (hne : ∀ W : X.left.Opens, x₀ ∈ W → ¬ IsZeroOn M W)
    (hnilL : ∀ a, ∀ t : sectionsModule X L U, ∃ i : ℕ, (v a).1 ^ i • t = 0)
    (hnilM : ∀ a, ∀ t : sectionsModule X M U, ∃ i : ℕ, (v a).1 ^ i • t = 0) :
    Nonempty (M ≅ L) := by
  have hLs := hL.isSimpleDModule hC hirr
  have hneL : ∀ W : X.left.Opens, x₀ ∈ W → ¬ IsZeroOn L W := fun W hW h => by
    refine hL.subset_of_isZeroOn hC hirr W.isOpen.isClosed_compl ?_ hx₀ hW
    exact fun V hV => h V fun y hy => not_not.1 (hV hy)
  obtain ⟨V, hV, hVU, s, c, hxV, hrange, h, htanV, hdetV, hlift⟩ :=
    exists_tangentChart hirr hL hU v f hx₀ hdet htan hdim
  obtain ⟨hLq, hLsimple⟩ := hLs
  obtain ⟨hMq, hMsimple⟩ := hM
  have := nontrivial_sectionsModule_of_not_isZeroOn hLq hneL hV hxV
  have := nontrivial_sectionsModule_of_not_isZeroOn hMq hne hV hxV
  have hUc := fun (A : X.left.Opens) (hA : IsAffineOpen A) => isCompact_inf_of_smooth hA V
  have := IsSimpleDModule.isSimpleModule_sectionsModule hV ⟨hLq, hLsimple⟩ hUc
  have := IsSimpleDModule.isSimpleModule_sectionsModule hV ⟨hMq, hMsimple⟩ hUc
  obtain ⟨w', hw'0, hw'c, hw'E⟩ := exists_ne_zero_field_smul_eq_zero hV hVU v hbr c hrange htanV
    hLq (isQuasicoherent_and_isZeroOn hL).2 (hlift L hLq) hnilL
  obtain ⟨w, hw0, hwc, hwE⟩ := exists_ne_zero_field_smul_eq_zero hV hVU v hbr c hrange htanV
    hMq hM0 (hlift M hMq) hnilM
  have := isPrime_subspaceIdeal_of_isIrreducible hV c hirr hrange hx₀ hxV
  obtain ⟨E⟩ := nonempty_linearEquiv_sections_of_fields hV c h
    (fun a => restrictVectorField hVU (v a)) htanV hdetV hw'0 hw'c hw'E hw0 hwc hwE
  obtain ⟨φ⟩ := nonempty_iso_over_of_linearEquiv hV hMq hLq E.symm
  obtain ⟨ψ⟩ := nonempty_iso_of_over_iso (A := ⟨M, hMq⟩) (B := ⟨L, hLq⟩)
    (fun A hA => isCompact_inf_of_smooth hA V)
    (fun h0 => hne V hxV ((SheafOfModules.isZero_over_iff M).1 h0)) φ
  exact ⟨(isQuasicoherentDModule X).ι.mapIso ψ⟩

end ClassicalLanglands

end
