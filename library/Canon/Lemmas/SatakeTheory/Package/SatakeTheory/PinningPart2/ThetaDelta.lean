import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.OrbitCount
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.IntermediateClauses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.PavedUnion
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaFlag

/-!
# Delta modules on a chart and the class of a flag

On a chart isomorphic to affine space let `Q_C` be the quotient of the operators by the mixed
relations of a set `C` of coordinates, so that `Q_∅` is the trivial connection and `Q_C` the delta
module of the subspace of `C`. The only endomorphisms of `Q_C` are scalars. Hence a non-zero class
in `Ext^|C| (Q_∅, Q_C)` is the class of the flag up to a non-zero scalar, and composition with it
is bijective into the local cohomology along every smaller coordinate subspace.

## Main results

* `SatakeTheory.isIso_end_mixedQuotient`: non-zero endomorphisms of `Q_C` are invertible.
* `SatakeTheory.subsingleton_ext_delta_of_gt`: the vanishing above the codimension.
* `SatakeTheory.exists_comp_ne_zero`: a non-zero class does not kill the fundamental class.
-/

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace Opposite
  DerivedGeometry ClassicalLanglands LanglandsStatement Semipurity SatakePackage.Semipurity

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

/-- A polynomial with all derivatives zero is a constant. -/
theorem eq_C_of_forall_pderiv_eq_zero {k ι : Type*} [Field k] [CharZero k]
    (f : MvPolynomial ι k) (h : ∀ i, MvPolynomial.pderiv i f = 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  classical
  ext d
  rw [MvPolynomial.coeff_C]
  split_ifs with hd
  · rw [← hd]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm hd)
    have hsplit : d - Finsupp.single i 1 + Finsupp.single i 1 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (by simpa using hi)))
    have h0 := congrArg (MvPolynomial.coeff (d - Finsupp.single i 1)) (h i)
    rw [MvPolynomial.coeff_pderiv, hsplit, MvPolynomial.coeff_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_right (Nat.cast_add_one_ne_zero _)

section Frame

variable {k R D : Type u} [Field k] [CharZero k] [CommRing R] [Ring D] [Algebra k R] [Algebra k D]
  {n : ℕ} {Φ : DifferentialFrame R D n} {z : Fin n → R}

omit [Field k] [CharZero k] [Algebra k R] [Algebra k D] in
open Classical in
/-- A module with the generator and relations of a delta module is the quotient by the mixed
relations. -/
theorem nonempty_iso_of_generator {S : Set (Fin n)} {N : ModuleCat.{u} D} {η : N}
    (hη : ∀ y, ∃ P : D, P • η = y) (hann : ∀ P : D, P • η = 0 ↔
      P ∈ Submodule.span D ((fun i => Φ.coeff (z i)) '' S ∪ Φ.op '' Sᶜ)) :
    Nonempty (idealQuotient (mixedIdeal Φ z S.toFinset) ≅ N) := by
  have h : mixedIdeal Φ z S.toFinset = LinearMap.ker (LinearMap.toSpanSingleton D N η) := by
    ext P
    rw [LinearMap.mem_ker]
    refine Iff.trans ?_ (hann P).symm
    refine iff_of_eq (congrArg (P ∈ Submodule.span D ·) (Set.ext fun P => ⟨?_, ?_⟩))
    · rintro ⟨i, rfl⟩
      by_cases hi : i ∈ S
      · exact .inl ⟨i, hi, by simp [mixedOp, hi]⟩
      · exact .inr ⟨i, hi, by simp [mixedOp, hi]⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨i, by simp [mixedOp, hi]⟩
      · exact ⟨i, by simp [mixedOp, show i ∉ S from hi]⟩
  exact ⟨((Submodule.quotEquivOfEq _ _ h).trans
    (LinearMap.quotKerEquivOfSurjective _ hη)).toModuleIso⟩

omit [Field k] [CharZero k] [Algebra k R] [Algebra k D] in
/-- A module which a horizontal element identifies with the functions is the quotient by all
derivations. -/
theorem nonempty_iso_of_horizontal {φ : R →+* D} (hφ : Φ.coeff = φ) {N : ModuleCat.{u} D} {ν : N}
    {f : R → N} (hf : Function.Bijective f) (hν : ∀ r, φ r • ν = f r)
    (hop : ∀ i, Φ.op i • ν = 0) : Nonempty (idealQuotient (mixedIdeal Φ z ∅) ≅ N) := by
  subst hφ
  obtain ⟨hs, hk, -⟩ := isRegularFamily_rightMul Φ (by simpa only [hν] using hf) hop 1
  have hJ : mixedIdeal Φ z ∅ = LinearMap.ker (toTrivial ν).hom := by
    rw [hk]
    simp only [rightMul, ModuleCat.hom_ofHom, LinearMap.range_toSpanSingleton]
    rw [← Submodule.span_range_eq_iSup]
    exact congrArg (Submodule.span _) (congrArg Set.range (funext fun i => by simp [mixedOp]))
  exact ⟨((Submodule.quotEquivOfEq _ _ hJ).trans
    ((toTrivial ν).hom.quotKerEquivOfSurjective hs)).toModuleIso⟩

variable (hder : ∀ l i, Φ.der l (z i) = if l = i then 1 else 0)

section End

variable (hk : ∀ a : k, Φ.coeff (algebraMap k R a) = algebraMap k D a)
  (hpoly : Function.Bijective (MvPolynomial.aeval z : MvPolynomial (Fin n) k →ₐ[k] R))

include hder hk hpoly in
/-- **A non-zero endomorphism of a quotient by mixed relations is invertible**, when the coordinates
identify the functions with polynomials. -/
theorem isIso_end_mixedQuotient (C : Finset (Fin n))
    (φ : idealQuotient (mixedIdeal Φ z C) ⟶ idealQuotient (mixedIdeal Φ z C)) (hφ : φ ≠ 0) :
    IsIso φ := by
  classical
  let M := D ⧸ mixedIdeal Φ z C
  let ψ : WeylAlgebra k (Fin n) →ₐ[k] D := Φ.weylHom z hder
  have hψ : Function.Bijective ψ := Φ.weylHom_bijective hk z hder hpoly
  let : Module (WeylAlgebra k (Fin n)) M := Module.compHom M ψ.toRingHom
  have hact : ∀ (a : WeylAlgebra k (Fin n)) (x : M), a • x = ψ a • x := fun _ _ => rfl
  let e : M := Submodule.Quotient.mk 1
  have hmk : ∀ P : D, P • e = Submodule.Quotient.mk P := fun P => by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  let F : Fin n → Bool := fun i => decide (i ∉ C)
  -- vectors killed by the mixed relations are killed by the lowering operators
  have hvac : ∀ x : M, (∀ i, mixedOp Φ C z i • x = 0) →
      (∀ i, F i = true → (WeylAlgebra.D i : WeylAlgebra k (Fin n)) • x = 0) ∧
        ∀ i, F i = false → (WeylAlgebra.X i : WeylAlgebra k (Fin n)) • x = 0 := by
    intro x hx
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : i ∉ C := by simpa [F] using hi
      have h := hx i
      rw [mixedOp, if_neg hi'] at h
      rw [hact]
      exact (congrArg (fun Q : D => Q • x) (Φ.weylHom_D z hder i)).trans h
    · have hi' : i ∈ C := by simpa [F] using hi
      have h := hx i
      rw [mixedOp, if_pos hi'] at h
      rw [hact]
      exact (congrArg (fun Q : D => Q • x) (Φ.weylHom_X z hder i)).trans h
  have he : ∀ i, mixedOp Φ C z i • e = 0 := fun i => by
    rw [hmk]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩)
  let ℓ : M := φ.hom e
  have hℓ : ∀ i, mixedOp Φ C z i • ℓ = 0 := fun i =>
    (φ.hom.map_smul _ e).symm.trans ((congrArg φ.hom (he i)).trans (map_zero _))
  have hφP : ∀ P : D, φ.hom (Submodule.Quotient.mk P) = P • ℓ := fun P => by
    rw [← hmk P]
    exact φ.hom.map_smul P e
  have hℓ0 : ℓ ≠ 0 := fun h => hφ (ModuleCat.hom_ext (Submodule.linearMap_qext _
    (LinearMap.ext fun P => (hφP P).trans (by rw [h, smul_zero]; rfl))))
  have he0 : e ≠ 0 := fun h => hℓ0 (by simp [ℓ, h])
  have hgen : Submodule.span (WeylAlgebra k (Fin n)) {e} = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, rfl⟩ := hψ.2 P
    exact Submodule.mem_span_singleton.2 ⟨a, (hact a e).trans (hmk _)⟩
  obtain ⟨g⟩ := Monodromic.Weyl.exists_equiv_of_vacuum F (hvac e he).1 (hvac e he).2 he0 hgen
  -- a vector killed by the lowering operators is the image of a constant
  have hconst : ∀ x : M, (∀ i, mixedOp Φ C z i • x = 0) →
      ∃ a : k, g.symm x = (MvPolynomial.C a : MvPolynomial (Fin n) k) := by
    intro x hx
    refine ⟨_, eq_C_of_forall_pderiv_eq_zero _ fun i => ?_⟩
    obtain ⟨hD, hX⟩ := hvac x hx
    cases hi : F i
    · have h := (g.symm.map_smul _ x).symm.trans ((congrArg g.symm (hX i hi)).trans (map_zero _))
      change Monodromic.Weyl.standardAction F (WeylAlgebra.X i) _ = 0 at h
      rw [Monodromic.Weyl.standardAction_X, hi] at h
      exact neg_eq_zero.1 h
    · have h := (g.symm.map_smul _ x).symm.trans ((congrArg g.symm (hD i hi)).trans (map_zero _))
      change Monodromic.Weyl.standardAction F (WeylAlgebra.D i) _ = 0 at h
      rw [Monodromic.Weyl.standardAction_D, hi] at h
      simpa [Monodromic.Weyl.standardD] using h
  obtain ⟨a, ha⟩ := hconst e he
  obtain ⟨b, hb⟩ := hconst ℓ hℓ
  have ha0 : a ≠ 0 := fun h => he0 (g.symm.injective (by
    rw [ha, h, MvPolynomial.C_0, map_zero]; rfl))
  have hℓe : ℓ = algebraMap k D (b / a) • e := by
    have h1 : g.symm ℓ = algebraMap k (WeylAlgebra k (Fin n)) (b / a) • g.symm e := by
      rw [ha, hb]
      change _ = Monodromic.Weyl.standardAction F (algebraMap k _ (b / a)) _
      rw [AlgHom.commutes, Module.algebraMap_end_apply, MvPolynomial.smul_eq_C_mul, ← map_mul,
        div_mul_cancel₀ b ha0]
    refine g.symm.injective (h1.trans ((g.symm.map_smul _ e).symm.trans (congrArg g.symm ?_)))
    exact (hact _ e).trans (congrArg (· • e) (ψ.commutes (b / a)))
  have hb0 : b / a ≠ 0 := fun h => hℓ0 (by rw [hℓe, h, map_zero, zero_smul])
  have hscal : ∀ x : M, φ.hom x = algebraMap k D (b / a) • x := fun x => by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hφP, hℓe, smul_smul, hmk, ← Algebra.commutes, ← smul_eq_mul,
      Submodule.Quotient.mk_smul]
  refine (ConcreteCategory.isIso_iff_bijective φ).2 ⟨fun x y h => ?_, fun x => ?_⟩
  · have h' := congrArg (algebraMap k D (b / a)⁻¹ • ·)
      ((hscal x).symm.trans (h.trans (hscal y)))
    simpa only [smul_smul, ← map_mul, inv_mul_cancel₀ hb0, map_one, one_smul] using h'
  · refine ⟨algebraMap k D (b / a)⁻¹ • x, (hscal _).trans ?_⟩
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ hb0, map_one, one_smul]

end End

variable [HasExt.{u} (ModuleCat.{u} D)] (hreg : ∀ (T : Set (Fin n)) (j : Fin n), j ∉ T →
    IsSMulRegular (R ⧸ Ideal.span (z '' T)) (z j)) {S : Set (Fin n)} {T N : ModuleCat.{u} D}
  (hT : Nonempty (idealQuotient (mixedIdeal Φ z ∅) ≅ T)) {η : N} (hη : ∀ y, ∃ P : D, P • η = y)
  (hann : ∀ P : D, P • η = 0 ↔
    P ∈ Submodule.span D ((fun i => Φ.coeff (z i)) '' S ∪ Φ.op '' Sᶜ))
  {φ : R →+* D} (hφ : Φ.coeff = φ) {m : ℕ} {e : Fin m → Fin n} (hS : S ⊆ Set.range e)
  {Z : Set D} {L : ModuleCat.{u} D} (hL : HasSocle φ (fun j => z (e j)) Z L)

omit [Algebra k R] in
variable (k) in
include k hder hreg hT hη hann hφ hS hL in
/-- Extensions of a delta module by a module with a socle of its coordinates vanish in the degrees
below those where the extensions of the trivial connection do. -/
theorem subsingleton_ext_of_horizontal {i j : ℕ} (hij : i + S.ncard = j)
    [Subsingleton (Ext.{u} T L j)] : Subsingleton (Ext.{u} N L i) := by
  classical
  subst hφ
  obtain ⟨α⟩ := hT
  obtain ⟨β⟩ := nonempty_iso_of_generator hη hann
  obtain ⟨-, hnil, -⟩ := hL
  obtain ⟨w, hw⟩ := exists_flag_class k Φ z hder hreg S.toFinset
  have hinj : Function.Injective fun y : Ext.{u} (idealQuotient (mixedIdeal Φ z ∅)) L j =>
      (Ext.mk₀ α.inv).comp y (zero_add _) := fun x y h => by
    simpa using congrArg (fun z => (Ext.mk₀ α.hom).comp z (zero_add _)) h
  have := hinj.subsingleton
  have hinj' : Function.Injective fun y : Ext.{u} N L i =>
      (Ext.mk₀ β.hom).comp y (zero_add _) := fun x y h => by
    simpa using congrArg (fun z => (Ext.mk₀ β.inv).comp z (zero_add _)) h
  exact ((hw L (fun l hl ℓ => by
    obtain ⟨p, rfl⟩ := hS (Set.mem_toFinset.1 hl)
    simpa only [map_pow] using hnil _ ⟨p, rfl⟩ ℓ) i j
      (by rw [← Set.ncard_eq_toFinset_card', Nat.add_comm, hij])).1.comp hinj').subsingleton

variable (hk : ∀ a : k, φ (algebraMap k R a) = algebraMap k D a)
  (hpoly : Function.Bijective (MvPolynomial.aeval z : MvPolynomial (Fin n) k →ₐ[k] R))

include hder hreg hT hη hann hφ hS hL hk hpoly in
/-- **A non-zero class from the trivial connection to a delta module kills no class** into a module
with a socle of its coordinates. -/
theorem comp_ne_zero_of_horizontal {s : ℕ} (hs : S.ncard = s) {w' : Ext.{u} T N s} (hw' : w' ≠ 0)
    {r : ℕ} {y : Ext.{u} N L r} (hy : y ≠ 0) : w'.comp y rfl ≠ 0 := fun h0 => by
  classical
  subst hφ
  obtain ⟨α⟩ := hT
  obtain ⟨β⟩ := nonempty_iso_of_generator hη hann
  obtain ⟨-, hnil, -⟩ := hL
  obtain ⟨w, hw⟩ := exists_flag_class k Φ z hder hreg S.toFinset
  have hC : S.toFinset.card + 0 = s := by rw [← Set.ncard_eq_toFinset_card', hs, Nat.add_zero]
  -- the class is the class of the flag followed by an endomorphism
  obtain ⟨φ₀, hφ₀⟩ := (hw (idealQuotient (mixedIdeal Φ z S.toFinset))
    (fun i hi => SatakeTheory.exists_pow_smul_eq_zero Φ z hder hi) 0 s hC).2
      (((Ext.mk₀ α.hom).comp w' (zero_add s)).comp (Ext.mk₀ β.inv) (add_zero s))
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 φ₀
  dsimp only at hφ₀
  have hw'' : w' = (Ext.mk₀ α.inv).comp ((w.comp (Ext.mk₀ φ) hC).comp
      (Ext.mk₀ β.hom) (add_zero s)) (zero_add s) := by
    rw [hφ₀]
    simp
  have : IsIso φ := isIso_end_mixedQuotient hder hk hpoly _ φ fun h => hw' (by
    rw [hw'', h, Ext.mk₀_zero, Ext.comp_zero, Ext.zero_comp, Ext.comp_zero])
  have hCr : S.toFinset.card + r = s + r := by omega
  have hb := hw L (fun l hl ℓ => by
    obtain ⟨p, rfl⟩ := hS (Set.mem_toFinset.1 hl)
    simpa only [map_pow] using hnil _ ⟨p, rfl⟩ ℓ) r (s + r) hCr
  have hwy : w.comp ((Ext.mk₀ φ).comp ((Ext.mk₀ β.hom).comp y (zero_add r)) (zero_add r)) hCr =
      0 := by
    have h1 := congrArg (fun z => (Ext.mk₀ α.hom).comp z (zero_add (s + r))) h0
    rw [Ext.comp_zero, hw'', Ext.comp_assoc _ _ _ (zero_add s) rfl (by omega),
      Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp,
      Ext.comp_assoc_of_second_deg_zero] at h1
    exact (Ext.comp_assoc _ _ _ (by omega) (zero_add r) (by omega)).symm.trans h1
  have hzero := hb.1 (hwy.trans (Ext.comp_zero _ _ _ _ _).symm)
  refine hy ?_
  have h2 := congrArg (fun z => (Ext.mk₀ (β.inv ≫ inv φ)).comp z (zero_add r)) hzero
  simpa [Category.assoc] using h2

include hder hreg hT hη hann hφ hS hL hk hpoly in
/-- The same for modules isomorphic to these, when the extensions of the delta module are a line in
some degree. -/
theorem exists_comp_ne_zero {r : ℕ} (F : Ext.{u} N L r ≃ₗ[k] k) (hr : r + S.ncard = m)
    {T' N' : ModuleCat.{u} D} (α : T' ≅ T) (β : N' ≅ N) {s : ℕ} (hs : S.ncard = s)
    {w : Ext.{u} T' N' s} (hw : w ≠ 0) :
    ∃ (r : ℕ) (y : Ext.{u} N' L r), r + S.ncard = m ∧ w.comp y rfl ≠ 0 := by
  have hy : F.symm 1 ≠ 0 := fun h => one_ne_zero (F.symm.map_eq_zero_iff.1 h)
  refine ⟨r, (Ext.mk₀ β.hom).comp (F.symm 1) (zero_add r), hr, fun h => ?_⟩
  refine comp_ne_zero_of_horizontal hder hreg (hT.map fun γ => γ ≪≫ α.symm) hη hann hφ hS hL hk
    hpoly hs (w' := w.comp (Ext.mk₀ β.hom) (add_zero s)) (fun h => hw (by
      simpa using congrArg (fun z => Ext.comp z (Ext.mk₀ β.inv) (add_zero s)) h)) hy ?_
  rw [Ext.comp_assoc_of_second_deg_zero]
  exact h

end Frame

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The sections of the structure sheaf are the trivial connection. -/
theorem nonempty_iso_structureModule :
    Nonempty (idealQuotient (mixedIdeal (coordinateFrame X hU c) c.coord ∅) ≅
      (sectionsAt U).obj (structureModule X)) :=
  nonempty_iso_of_horizontal
    (ν := (show (structureModule X).val.obj (op U) from (1 : Γ(X.left, U))))
    (coordinateFrame_coeff X hU c) Function.bijective_id
    (fun r => (functionOperators_smul_self X r 1).trans (mul_one r))
    (coordinateOperator_one X hU c)

variable (S : Set (Fin n)) {A : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The isomorphisms of the sections with a delta module, over either structure of the ring. -/
theorem IsDeltaOn.nonempty_deltaEquiv (E : IsDeltaOn A hU c S) : Nonempty (DeltaEquiv hU c S A) :=
  E

variable (E : IsDeltaOn A hU c S)
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
  [IsNoetherianRing Γ(X.left, U)]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  {m : ℕ} (e : Fin m ↪ Fin n) (hS : S ⊆ Set.range e) {Z : Set X.left} (hZ : IsLocallyClosed Z)
  (hZeq : Z = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))

include hU hpoly E hS hZeq in
/-- The extensions of the delta module into the local cohomology vanish above the codimension. -/
theorem subsingleton_ext_delta_of_gt {i : ℕ} (hi : m < i + S.ncard) :
    Subsingleton (Ext.{u} ((sectionsAt U).obj A) (localModule U hZ (structureModule X) m) i) := by
  obtain ⟨E⟩ := E.nonempty_deltaEquiv
  obtain ⟨η, hη, hann⟩ := exists_deltaGenerator hU c S E
  have : Subsingleton (Ext.{u} ((sectionsAt U).obj (structureModule X))
      (localModule U hZ (structureModule X) m) (i + S.ncard)) :=
    subsingleton_ext_sections_of_gt hU c hpoly e hZ hZeq hi
  exact subsingleton_ext_of_horizontal k (fun l i => CoordinateSystem.deriv_coord c l i)
    (fun T j hj => isSMulRegular_coord_quotient c T hj) (nonempty_iso_structureModule hU c) hη hann
    (coordinateFrame_coeff X hU c) hS (hasSocle_structureModule X hU c e hZ hZeq).2 rfl

include hU hpoly E hS hZeq in
/-- **A non-zero class from the trivial connection to a delta module does not kill the fundamental
class** of a coordinate subspace inside that of the delta module. -/
theorem exists_comp_ne_zero_of_iso [IsAlgClosed k]
    {N L : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))}
    (α' : N ≅ (sectionsAt U).obj (structureModule X)) (β' : L ≅ (sectionsAt U).obj A) {s : ℕ}
    (hs : S.ncard = s) (w' : Ext.{u} N L s) (hw' : w' ≠ 0) :
    ∃ (r : ℕ) (y : Ext.{u} L (localModule U hZ (structureModule X) m) r), r + S.ncard = m ∧
      w'.comp y rfl ≠ 0 := by
  obtain ⟨E⟩ := E.nonempty_deltaEquiv
  obtain ⟨η, hη, hann⟩ := exists_deltaGenerator hU c S E
  obtain ⟨r, hr, -, hline⟩ := ext_deltaModule hU c S e hS E hZ hZeq
  obtain ⟨F⟩ := hline inferInstance (isPrime_span_coord c hpoly e)
  exact exists_comp_ne_zero (fun l i => CoordinateSystem.deriv_coord c l i)
    (fun T j hj => isSMulRegular_coord_quotient c T hj) (nonempty_iso_structureModule hU c) hη hann
    (coordinateFrame_coeff X hU c) hS (hasSocle_structureModule X hU c e hZ hZeq).2
    functionOperators_eq_algebraMap hpoly F hr α' β' hs hw'

end SatakePackage.SatakeTheory

end
