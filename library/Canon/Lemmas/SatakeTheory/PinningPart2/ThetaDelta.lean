import Canon.Lemmas.LanglandsSatake.Pinning.ChartLine
import Canon.Lemmas.LanglandsStatement.Semipurity.OrbitCount
import Canon.Lemmas.SatakeTheory.IntermediateClauses
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaFlag
import Canon.Lemmas.SatakeTheory.SchubertCells.PavedUnion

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
  DerivedGeometry ClassicalLanglands LanglandsStatement Semipurity

open LanglandsSatake (chartDifferentialFrame)

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing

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

open Classical in
/-- A quotient by the coordinates in a set and the derivations of the others, over an equal ring, is
the quotient by the mixed relations. -/
theorem nonempty_iso_idealQuotient_of_heq {R D D' : Type u} [CommRing R] {_ : Ring D}
    {rD' : Ring D'} {n : ℕ} (Φ : DifferentialFrame R D n) (z : Fin n → R) (S : Set (Fin n))
    {M : ModuleCat.{u} D} (hD : D' = D) (hr : HEq rD' ‹Ring D›) {M' : ModuleCat.{u} D'}
    (hM : HEq M' M) {I : Submodule D' D'}
    (hI : HEq I (Submodule.span D ((fun i => Φ.coeff (z i)) '' S ∪ Φ.op '' Sᶜ)))
    (E : Nonempty ((D' ⧸ I) ≃ₗ[D'] M')) :
    Nonempty (idealQuotient (mixedIdeal Φ z S.toFinset) ≅ M) := by
  subst hD
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hM
  obtain ⟨E⟩ := E
  refine ⟨((Submodule.quotEquivOfEq _ _ ?_).trans E).toModuleIso⟩
  rw [eq_of_heq hI]
  refine congrArg (Submodule.span _) (Set.ext fun P => ⟨?_, ?_⟩)
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ S
    · exact .inl ⟨i, hi, by simp [mixedOp, hi]⟩
    · exact .inr ⟨i, hi, by simp [mixedOp, hi]⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by simp [mixedOp, hi]⟩
    · exact ⟨i, by simp [mixedOp, show i ∉ S from hi]⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The quotient of the operators by the mixed relations of some coordinates. -/
abbrev mixedQuotient (C : Finset (Fin n)) :
    ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)) :=
  idealQuotient (mixedIdeal (chartDifferentialFrame hU c) c.coord C)

/-- The sections of the structure sheaf are the trivial connection. -/
theorem nonempty_iso_structureModule :
    Nonempty (mixedQuotient hU c ∅ ≅ (sectionsAt U).obj (structureModule X)) := by
  let Φ := chartDifferentialFrame hU c
  let ν : (sectionsAt U).obj (structureModule X) :=
    (show (structureModule X).val.obj (op U) from (1 : Γ(X.left, U)))
  have hgen : Function.Bijective fun r : Γ(X.left, U) => Φ.coeff r • ν := by
    have h : ∀ r : Γ(X.left, U), Φ.coeff r • ν = r := fun r => by
      rw [show Φ.coeff r = functionOperators X U r from coe_differentialFrameOn_coeff X hU c r]
      exact (functionOperators_smul_self X r 1).trans (mul_one r)
    exact ⟨fun r r' hrr => (h r).symm.trans (hrr.trans (h r')), fun r => ⟨_, h r⟩⟩
  obtain ⟨hs, hk, -⟩ :=
    isRegularFamily_rightMul Φ hgen (fun i => coordinateOperator_one X hU c i) 1
  have hJ : mixedIdeal Φ c.coord ∅ = LinearMap.ker (toTrivial ν).hom := by
    rw [hk]
    simp only [rightMul, ModuleCat.hom_ofHom, LinearMap.range_toSpanSingleton]
    rw [← Submodule.span_range_eq_iSup]
    exact congrArg (Submodule.span _) (congrArg Set.range (funext fun i => by simp [mixedOp]))
  exact ⟨((Submodule.quotEquivOfEq _ _ hJ).trans
    ((toTrivial ν).hom.quotKerEquivOfSurjective hs)).toModuleIso⟩

variable (U) in
/-- The local cohomology of the structure sheaf along a subset, in degree `m`. -/
abbrev structureLocalExt [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {Z : Set X.left} (hZ : IsLocallyClosed Z) (m : ℕ) :
    ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)) :=
  localExtModule U hZ (structureModule X) m

variable (S : Set (Fin n)) {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (E : IsDeltaOn A hU c S)

open Classical in
include E in
/-- The sections of a delta module are the quotient by the mixed relations. -/
theorem nonempty_iso_delta :
    Nonempty (mixedQuotient hU c S.toFinset ≅ (sectionsAt U).obj A) :=
  nonempty_iso_idealQuotient_of_heq (D' := differentialOperatorsOn X U) (rD' := operatorsRing X U)
    (M' := dSections A U) (I := deltaRelations hU c S) (chartDifferentialFrame hU c) c.coord S rfl
    HEq.rfl HEq.rfl HEq.rfl E

variable (hpoly : Function.Bijective
  (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))

include hpoly in
/-- **A non-zero endomorphism of a quotient by mixed relations is invertible.** -/
theorem isIso_end_mixedQuotient (C : Finset (Fin n))
    (φ : mixedQuotient hU c C ⟶ mixedQuotient hU c C) (hφ : φ ≠ 0) : IsIso φ := by
  classical
  let D := (differentialOperatorSheaf X).obj.obj (op U)
  let Φ := chartDifferentialFrame hU c
  let M := D ⧸ mixedIdeal Φ c.coord C
  let ψ : WeylAlgebra k (Fin n) →ₐ[k] D := chartWeylHom X hU c
  have hψ : Function.Bijective ψ := chartWeylHom_bijective X hU c hpoly
  let : Module (WeylAlgebra k (Fin n)) M := Module.compHom M ψ.toRingHom
  have hact : ∀ (a : WeylAlgebra k (Fin n)) (x : M), a • x = ψ a • x := fun _ _ => rfl
  let e : M := Submodule.Quotient.mk 1
  have hmk : ∀ P : D, P • e = Submodule.Quotient.mk P := fun P => by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  let F : Fin n → Bool := fun i => decide (i ∉ C)
  -- vectors killed by the mixed relations are killed by the lowering operators
  have hvac : ∀ x : M, (∀ i, mixedOp Φ C c.coord i • x = 0) →
      (∀ i, F i = true → (WeylAlgebra.D i : WeylAlgebra k (Fin n)) • x = 0) ∧
        ∀ i, F i = false → (WeylAlgebra.X i : WeylAlgebra k (Fin n)) • x = 0 := by
    intro x hx
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : i ∉ C := by simpa [F] using hi
      have h := hx i
      rw [mixedOp, if_neg hi'] at h
      rw [hact]
      exact (congrArg (fun Q : D => Q • x) (chartWeylHom_D X hU c i)).trans h
    · have hi' : i ∈ C := by simpa [F] using hi
      have h := hx i
      rw [mixedOp, if_pos hi'] at h
      rw [hact]
      exact (congrArg (fun Q : D => Q • x) ((chartWeylHom_X X hU c i).trans
        (coe_differentialFrameOn_coeff X hU c _).symm)).trans h
  have he : ∀ i, mixedOp Φ C c.coord i • e = 0 := fun i => by
    rw [hmk]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩)
  let ℓ : M := φ.hom e
  have hℓ : ∀ i, mixedOp Φ C c.coord i • ℓ = 0 := fun i =>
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
  have hconst : ∀ x : M, (∀ i, mixedOp Φ C c.coord i • x = 0) →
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

variable [IsNoetherianRing Γ(X.left, U)]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  {m : ℕ} (e : Fin m ↪ Fin n) (hS : S ⊆ Set.range e) {Z : Set X.left} (hZ : IsLocallyClosed Z)
  (hZeq : Z = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))

omit [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))] in
include hZeq in
/-- The coordinates cutting out a subspace are nilpotent on the local cohomology along it. -/
theorem exists_pow_smul_localExt {i : Fin n} (hi : i ∈ Set.range e)
    (ℓ : structureLocalExt U hZ m) :
    ∃ a : ℕ, (chartDifferentialFrame hU c).coeff (c.coord i) ^ a • ℓ = 0 := by
  obtain ⟨j, rfl⟩ := hi
  obtain ⟨-, ε, hε, -⟩ := exists_coordinateSocle_structureModule X hU c e hZ hZeq
  obtain ⟨b, hb⟩ := hε.nilpotent j ℓ
  refine ⟨b, ?_⟩
  rw [← map_pow, show (chartDifferentialFrame hU c).coeff (c.coord (e j) ^ b) =
    functionOperators X U (c.coord (e j) ^ b) from coe_differentialFrameOn_coeff X hU c _]
  exact (((chartExt_smul (ψ := functionOperators X U) (hV := le_rfl) _ _).trans
    (congrArg (· • _) (map_homOfLE_rfl _))).symm).trans hb

include hU hpoly E hS hZeq in
/-- The extensions of the delta module into the local cohomology vanish above the codimension. -/
theorem subsingleton_ext_delta_of_gt {i : ℕ} (hi : m < i + S.ncard) :
    Subsingleton (Ext.{u} ((sectionsAt U).obj A) (structureLocalExt U hZ m) i) := by
  classical
  obtain ⟨β⟩ := nonempty_iso_delta hU c S E
  obtain ⟨α⟩ := nonempty_iso_structureModule hU c
  obtain ⟨w, hw⟩ := exists_flag_class k (chartDifferentialFrame hU c) c.coord
    (fun l i => CoordinateSystem.deriv_coord c l i)
    (fun T j hj => isSMulRegular_coord_quotient c T hj) S.toFinset
  have := subsingleton_ext_sections_of_gt hU c hpoly e hZ hZeq
    (i := i + S.ncard) hi
  have hinj : Function.Injective
      fun y : Ext.{u} (mixedQuotient hU c ∅) (structureLocalExt U hZ m) (i + S.ncard) =>
        (Ext.mk₀ α.inv).comp y (zero_add _) := fun x y h => by
    simpa using congrArg (fun z => (Ext.mk₀ α.hom).comp z (zero_add _)) h
  have := hinj.subsingleton
  have hb := hw (structureLocalExt U hZ m) (fun l hl => exists_pow_smul_localExt hU c e hZ hZeq
    (hS (Set.mem_toFinset.1 hl))) i (i + S.ncard)
    (by rw [Set.ncard_eq_toFinset_card']; exact Nat.add_comm _ _)
  have hinj' : Function.Injective
      fun y : Ext.{u} ((sectionsAt U).obj A) (structureLocalExt U hZ m) i =>
      (Ext.mk₀ β.hom).comp y (zero_add _) := fun x y h => by
    simpa using congrArg (fun z => (Ext.mk₀ β.inv).comp z (zero_add _)) h
  exact (hb.1.comp hinj').subsingleton

include hU hpoly E hS hZeq in
/-- **A non-zero class from the trivial connection to a delta module does not kill the fundamental
class** of a coordinate subspace inside that of the delta module. -/
theorem exists_comp_ne_zero [IsAlgClosed k]
    {N : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))}
    (α' : N ≅ (sectionsAt U).obj (structureModule X)) {s : ℕ} (hs : S.ncard = s)
    (w' : Ext.{u} N ((sectionsAt U).obj A) s) (hw' : w' ≠ 0) :
    ∃ (r : ℕ) (y : Ext.{u} ((sectionsAt U).obj A) (structureLocalExt U hZ m) r),
      r + S.ncard = m ∧ w'.comp y rfl ≠ 0 := by
  classical
  obtain ⟨β⟩ := nonempty_iso_delta hU c S E
  obtain ⟨α₀⟩ := nonempty_iso_structureModule hU c
  let α := α₀ ≪≫ α'.symm
  have hC : S.toFinset.card = s := by rw [← hs, Set.ncard_eq_toFinset_card']
  obtain ⟨E'⟩ := E
  obtain ⟨r, hr, -, hline⟩ := ext_delta_localCohomology hU c S e hS E' hZ hZeq
  obtain ⟨F⟩ := hline inferInstance (isPrime_span_coord c hpoly e)
  refine ⟨r, F.symm 1, hr, fun h0 => ?_⟩
  have hy : F.symm 1 ≠ 0 := fun h => one_ne_zero (F.symm.map_eq_zero_iff.1 h)
  obtain ⟨w, hw⟩ := exists_flag_class k (chartDifferentialFrame hU c) c.coord
    (fun l i => CoordinateSystem.deriv_coord c l i)
    (fun T j hj => isSMulRegular_coord_quotient c T hj) S.toFinset
  -- the class is the class of the flag followed by an endomorphism
  obtain ⟨φ₀, hφ₀⟩ := (hw (mixedQuotient hU c S.toFinset)
    (fun i hi => exists_pow_smul_eq_zero (chartDifferentialFrame hU c) c.coord
      (fun l i => CoordinateSystem.deriv_coord c l i) hi) 0 s (by omega)).2
    (((Ext.mk₀ α.hom).comp w' (zero_add s)).comp (Ext.mk₀ β.inv) (add_zero s))
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 φ₀
  dsimp only at hφ₀
  have hC0 : S.toFinset.card + 0 = s := by omega
  have hw'' : w' = (Ext.mk₀ α.inv).comp ((w.comp (Ext.mk₀ φ) hC0).comp
      (Ext.mk₀ β.hom) (add_zero s)) (zero_add s) := by
    rw [hφ₀]
    simp
  have : IsIso φ := isIso_end_mixedQuotient hU c hpoly _ φ fun h => hw' (by
    rw [hw'', h, Ext.mk₀_zero, Ext.comp_zero, Ext.zero_comp, Ext.comp_zero])
  have hb := hw (structureLocalExt U hZ m) (fun l hl => exists_pow_smul_localExt hU c e hZ hZeq
    (hS (Set.mem_toFinset.1 hl))) r (s + r) (by omega)
  have hCr : S.toFinset.card + r = s + r := by omega
  have hwy : w.comp ((Ext.mk₀ φ).comp ((Ext.mk₀ β.hom).comp (F.symm 1) (zero_add r))
      (zero_add r)) hCr = 0 := by
    have h1 := congrArg (fun z => (Ext.mk₀ α.hom).comp z (zero_add (s + r))) h0
    rw [Ext.comp_zero, hw'', Ext.comp_assoc _ _ _ (zero_add s) rfl (by omega),
      Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp,
      Ext.comp_assoc_of_second_deg_zero] at h1
    exact (Ext.comp_assoc _ _ _ (by omega) (zero_add r) (by omega)).symm.trans h1
  have hzero := hb.1 (hwy.trans (Ext.comp_zero _ _ _ _ _).symm)
  refine hy ?_
  have h2 := congrArg (fun z => (Ext.mk₀ (β.inv ≫ inv φ)).comp z (zero_add r)) hzero
  simp [Category.assoc] at h2

include hU hpoly E hS hZeq in
/-- The same for modules isomorphic to these sections. -/
theorem exists_comp_ne_zero_of_iso [IsAlgClosed k]
    {N L : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))}
    (α' : N ≅ (sectionsAt U).obj (structureModule X)) (β' : L ≅ (sectionsAt U).obj A) {s : ℕ}
    (hs : S.ncard = s) (w' : Ext.{u} N L s) (hw' : w' ≠ 0) :
    ∃ (r : ℕ) (y : Ext.{u} L (structureLocalExt U hZ m) r), r + S.ncard = m ∧
      w'.comp y rfl ≠ 0 := by
  obtain ⟨r, y, hr, hy⟩ := exists_comp_ne_zero hU c S E hpoly e hS hZ hZeq α' hs
    (w'.comp (Ext.mk₀ β'.hom) (add_zero s)) fun h => hw' (by
      simpa using congrArg (fun z => Ext.comp z (Ext.mk₀ β'.inv) (add_zero s)) h)
  refine ⟨r, (Ext.mk₀ β'.hom).comp y (zero_add r), hr, fun h => hy ?_⟩
  rw [Ext.comp_assoc_of_second_deg_zero]
  exact h

end SatakeTheory

end
