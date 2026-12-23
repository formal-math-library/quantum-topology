import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.LanglandsSatake.Pinning.CoordinateChange
import Canon.Lemmas.LanglandsSatake.Pinning.LogarithmicSolve
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.CellSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.RestrictionInjective
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeltaLocalization
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.OrbitCount

/-!
# A delta module on a basic open where a function is a unit coordinate

On an affine space `V` let a quasi-coherent module be the delta module of the subspace cut out by
the last `q` variables, let the function `h` be non-constant on the subspace and `f` not zero on
it.  On a suitable basic open `W` inside those of `h` and `f`, still meeting the subspace, `h` is
a unit coordinate: there the extensions of the functions through the logarithm of `h` have at
most a line of extensions by the module in degree `q`, and restriction from `V` to `W` is
injective in that degree.

## Main results

* `LanglandsSatake.exists_shrunkChart`: the basic open with these properties.
* `LanglandsSatake.sub_algebraMap_notMem_subspaceIdeal`,
  `LanglandsSatake.exists_notMem_subspaceIdeal_basicOpen_le`: its hypotheses from points.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Abelian Limits Opposite DerivedGeometry LanglandsStatement
  SheafOfModules Semipurity SatakePackage.Semipurity

open ClassicalLanglands hiding sectionsAt

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra ClassicalLanglands.opRing

attribute [local instance 2000] ClassicalLanglands.opModule

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

/-- A non-constant polynomial in characteristic zero has a non-zero partial derivative. -/
theorem exists_pderiv_ne_zero {σ k : Type*} [Field k] [CharZero k] {G : MvPolynomial σ k}
    (hG : ∀ r, G ≠ MvPolynomial.C r) : ∃ v, MvPolynomial.pderiv v G ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  refine hG (MvPolynomial.coeff 0 G) (MvPolynomial.ext _ _ fun s => ?_)
  rw [MvPolynomial.coeff_C]
  split_ifs with hs
  · rw [hs]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (Ne.symm hs)
    have h1 := congrArg (MvPolynomial.coeff (s - Finsupp.single i 1)) (hcon i)
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero,
      Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hi), mul_eq_zero] at h1
    exact h1.resolve_right (Nat.cast_add_one_ne_zero _)

/-- Elements killed by powers of the image of a function are killed by images of its powers. -/
theorem exists_map_pow_smul_eq_zero {R D L : Type*} [CommRing R] [Ring D] [AddCommGroup L]
    [Module D L] {μ : R →+* D} {x : R} {y : L} (h : ∃ a : ℕ, μ x ^ a • y = 0) :
    ∃ a : ℕ, μ (x ^ a) • y = 0 :=
  h.imp fun a ha => (congrArg (· • y) (map_pow μ x a)).trans ha

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {V : X.left.Opens} (hV : IsAffineOpen V) {d q : ℕ}
  (φ : MvPolynomial (Fin d ⊕ Fin q) k ≃ₐ[k] Γ(X.left, V))

section Points

variable {x : X.left} (hxV : x ∈ V)
  (hx : ∀ j, x ∉ X.left.basicOpen (φ (MvPolynomial.X (Sum.inr j))))

omit [CharZero k] [Smooth X.hom] in
include hxV hx in
/-- A function that is invertible at a point of the subspace is not in its ideal. -/
theorem notMem_subspaceIdeal_of_mem_basicOpen {f : Γ(X.left, V)}
    (hf : x ∈ X.left.basicOpen f) : f ∉ (CoordinateSystem.ofMvPolynomial φ).subspaceIdeal := by
  intro hmem
  have hle : (CoordinateSystem.ofMvPolynomial φ).subspaceIdeal ≤
      (IsLocalRing.maximalIdeal (X.left.presheaf.stalk x)).comap
        (X.left.presheaf.germ V x hxV).hom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact fun hu => hx j ((X.left.mem_basicOpen _ x hxV).2 hu)
  exact hle hmem ((X.left.mem_basicOpen f x hxV).1 hf)

omit [CharZero k] [Smooth X.hom] in
include hV hxV hx in
/-- An open through a point of the subspace contains the basic open of a function not in its
ideal. -/
theorem exists_notMem_subspaceIdeal_basicOpen_le {T : X.left.Opens} (hxT : x ∈ T) :
    ∃ f : Γ(X.left, V), f ∉ (CoordinateSystem.ofMvPolynomial φ).subspaceIdeal ∧
      X.left.basicOpen f ≤ T := by
  obtain ⟨f, hfT, hxf⟩ := hV.exists_basicOpen_le (⟨x, hxT⟩ : T) hxV
  exact ⟨f, notMem_subspaceIdeal_of_mem_basicOpen φ hxV hx hxf, hfT⟩

omit [CharZero k] [Smooth X.hom] in
include hxV hx in
/-- A function vanishing at one point of the subspace and invertible at another is not constant
on it. -/
theorem sub_algebraMap_notMem_subspaceIdeal {y : X.left} (hyV : y ∈ V)
    (hy : ∀ j, y ∉ X.left.basicOpen (φ (MvPolynomial.X (Sum.inr j)))) {h : Γ(X.left, V)}
    (hyh : y ∉ X.left.basicOpen h) (hxh : x ∈ X.left.basicOpen h) (r : k) :
    h - algebraMap k Γ(X.left, V) r ∉ (CoordinateSystem.ofMvPolynomial φ).subspaceIdeal := by
  intro hmem
  rcases eq_or_ne r 0 with rfl | hr
  · rw [map_zero, sub_zero] at hmem
    exact notMem_subspaceIdeal_of_mem_basicOpen φ hxV hx hxh hmem
  · refine notMem_subspaceIdeal_of_mem_basicOpen φ hyV hy ((X.left.mem_basicOpen _ y hyV).2 ?_) hmem
    have hu : IsUnit (X.left.presheaf.germ V y hyV (algebraMap k Γ(X.left, V) r)) :=
      ((isUnit_iff_ne_zero.2 hr).map (algebraMap k Γ(X.left, V))).map
        (X.left.presheaf.germ V y hyV).hom
    rw [X.left.mem_basicOpen h y hyV] at hyh
    rw [map_sub]
    refine by_contra fun hn => hyh ?_
    obtain hd | hb := IsLocalRing.isUnit_or_isUnit_of_isUnit_add (R := X.left.presheaf.stalk y)
      (a := X.left.presheaf.germ V y hyV h)
      (b := -(X.left.presheaf.germ V y hyV h - X.left.presheaf.germ V y hyV
        (algebraMap k Γ(X.left, V) r))) (by rw [← sub_eq_add_neg, sub_sub_cancel]; exact hu)
    · exact hd
    · exact absurd ((IsUnit.neg_iff _).1 hb) hn

end Points

variable {A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : isQuasicoherentDModule X A)
  (ψ : (differentialOperatorsOn X V ⧸
      deltaRelations hV (cellCoordinates φ) (Set.range (Fin.natAdd d)))
    ≃ₗ[differentialOperatorsOn X V] dSections A V)
  {h f : Γ(X.left, V)}
  (hh : ∀ r : k, h - algebraMap k Γ(X.left, V) r ∉
    (CoordinateSystem.ofMvPolynomial φ).subspaceIdeal)
  (hf : f ∉ (CoordinateSystem.ofMvPolynomial φ).subspaceIdeal)

include hA ψ hh hf in
/-- **The shrunk chart.** A basic open where `h` and `f` are units, on which the extensions
through the logarithm of `h` have at most a line in degree `q` and to which restriction is
injective in that degree. -/
theorem exists_shrunkChart :
    ∃ (W : X.left.affineOpens) (hW : W.1 ≤ V), W.1 ≤ X.left.basicOpen f ∧
      W.1 ≤ X.left.basicOpen h ∧ IsNoetherianRing (differentialOperatorsOn X W.1) ∧
      (∀ [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W.1)))],
        (∀ i < q, Subsingleton
          (Ext.{u} ((sectionsAt W.1).obj (structureModule X)) ((sectionsAt W.1).obj A) i)) ∧
        ∀ g : Γ(X.left, W.1)ˣ, (g : Γ(X.left, W.1)) = X.left.presheaf.map (homOfLE hW).op h →
          ∀ E f' r e₂, IsTransitionExtension W g E f' r e₂ →
          ∀ z z' : Ext.{u} E ((sectionsAt W.1).obj A) q, z ≠ 0 → ∃ a : k, z' = a • z) ∧
      ∀ [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
        [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op V)))]
        (y : Ext.{u} (sectionsSupportedIn (structureModule X) V) A q),
        (Ext.mk₀ (sectionsSupportedInOfLE (structureModule X) hW)).comp y (zero_add q) = 0 →
          y = 0 := by
  classical
  let c := cellCoordinates φ
  let e : Fin q ↪ Fin (d + q) := ⟨Fin.natAdd d, Fin.natAdd_injective q d⟩
  have he : ∀ j, e j = finSumFinEquiv (Sum.inr j) := fun j => (finSumFinEquiv_apply_right j).symm
  have hι : ∀ v, c.coord (finSumFinEquiv v) = φ (MvPolynomial.X v) := fun v => by
    simp [c, CoordinateSystem.ofMvPolynomial_coord]
  have hzero : ∀ v, v ∈ (CoordinateSystem.ofMvPolynomial φ).subspaceIdeal ↔
      subspaceRestriction φ v = 0 := fun v => (subspaceRestriction_eq_zero_iff φ v).symm
  -- a derivative of `h` along the subspace
  have hG : ∀ r, subspaceRestriction φ h ≠ MvPolynomial.C r := fun r hr => hh r <|
    (hzero _).2 (by rw [map_sub, AlgHom.commutes, hr, MvPolynomial.algebraMap_eq, sub_self])
  obtain ⟨v, hv⟩ := exists_pderiv_ne_zero hG
  let l : Fin (d + q) := finSumFinEquiv (Sum.inl v)
  have hl : l ∉ Set.range e := by
    rintro ⟨j, hj⟩
    exact absurd (finSumFinEquiv.injective ((he j).symm.trans hj)) Sum.inr_ne_inl
  have hderiv : subspaceRestriction φ (c.deriv l h) ≠ 0 := by
    obtain ⟨p, rfl⟩ := φ.surjective h
    rw [deriv_coordinate_apply c φ finSumFinEquiv hι]
    simp only [subspaceRestriction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply] at hv ⊢
    rwa [← pderiv_aeval_sumElim]
  let f' : Γ(X.left, V) := h * c.deriv l h * f
  have hf' : f' ∉ (CoordinateSystem.ofMvPolynomial φ).subspaceIdeal := by
    rw [hzero, map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero (fun h0 => hG 0 (by rw [h0, map_zero])) hderiv)
      fun h0 => hf ((hzero f).2 h0)
  let W : X.left.affineOpens := ⟨X.left.basicOpen f', hV.basicOpen f'⟩
  have hW : W.1 ≤ V := X.left.basicOpen_le f'
  have hsplit : W.1 = X.left.basicOpen h ⊓ X.left.basicOpen (c.deriv l h) ⊓
      X.left.basicOpen f := by
    simp only [W, f', Scheme.basicOpen_mul]
  -- coordinates on `W` with `h` among them
  let := restrictionAlgebra X hW
  have := isScalarTower_restriction X hW
  have : IsLocalization.Away f' Γ(X.left, W.1) := hV.isLocalization_basicOpen f'
  let c₁ : CoordinateSystem k Γ(X.left, W.1) (Fin (d + q)) := basicOpenCoordinates X hV f' c
  have hu : IsUnit (c₁.deriv l (restrictSections X hW h)) := by
    rw [deriv_basicOpenCoordinates]
    have hdvd : c.deriv l h ∣ f' := (dvd_mul_left _ _).mul_right _
    exact isUnit_of_dvd_unit (map_dvd (restrictSections X hW) hdvd)
      (IsLocalization.Away.algebraMap_isUnit f')
  obtain ⟨c₂, hc₂l, hc₂, -, -⟩ := exists_coordinateSystem_replace c₁ _ l hu
  have : Algebra.Smooth k Γ(X.left, W.1) := smooth_sections (k := k) W.2
  have : IsNoetherianRing Γ(X.left, W.1) := Algebra.FiniteType.isNoetherianRing k _
  have : Algebra.Smooth k Γ(X.left, V) := smooth_sections (k := k) hV
  have : IsNoetherianRing Γ(X.left, V) := Algebra.FiniteType.isNoetherianRing k _
  -- the delta module on `W`
  obtain ⟨E₁⟩ := nonempty_deltaEquiv_basicOpen hV c f' (Set.range e) hA ψ
  have hrel : deltaRelations (hV.basicOpen f') c₁ (Set.range e) =
      deltaRelations (hV.basicOpen f') c₂ (Set.range e) :=
    deltaRelations_eq_of_coord_eq _ c₁ c₂ (by
      rintro _ ⟨j, rfl⟩
      exact hc₂ (e j) fun hj => hl ⟨j, hj⟩)
  let E₂ := (Submodule.quotEquivOfEq _ _ hrel.symm).trans E₁
  obtain ⟨ε, -, -, hnil, hann, hker, hop⟩ := exists_deltaSocle (hV.basicOpen f') c₂ E₂
  rw [show c₂.coord '' Set.range e = Set.range fun j => c₂.coord (e j) from
    (Set.range_comp _ _).symm] at hann
  refine ⟨W, hW, hsplit.trans_le inf_le_right,
    hsplit.trans_le (inf_le_left.trans inf_le_left),
    isNoetherianRing_differentialOperatorsOn W.1 W.2 c₂, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    exact subsingleton_ext_sections_of_torsion W.2 c₂ e ((sectionsAt W.1).obj A)
      (fun j ℓ => exists_map_pow_smul_eq_zero (hnil (e j) ⟨j, rfl⟩ ℓ)) hi
  · intro g hg E f'' r e₂ hE z z' hz
    exact exists_smul_eq_of_socle W c₂ e (ε := ε) (L := (sectionsAt W.1).obj A)
      (fun j ℓ => hnil (e j) ⟨j, rfl⟩ ℓ) hann
      (fun ℓ h => hker ℓ (by rintro _ ⟨j, rfl⟩; exact h j)) hop hl g (hc₂l.trans hg.symm)
      (fun a h₁ h₂ => exists_sub_algebraMap_mem_of_polynomial φ hf' hh c₂ finSumFinEquiv e he g
        hg
        (hc₂l.trans hg.symm) (fun i hi => by
          rw [hc₂ _ (finSumFinEquiv.injective.ne hi), ← hι i]
          rfl) a h₁ h₂) E f'' r e₂ hE z z' hz
  · intro _ _ y hy
    obtain ⟨ε₀, -, -, hnil₀, -, -, -⟩ := exists_deltaSocle hV c ψ
    refine ext_eq_zero_of_restriction_eq_zero hV c hA e (f := f')
      (fun j s => exists_map_pow_smul_eq_zero (hnil₀ (e j) ⟨j, rfl⟩ s)) (fun s hs => ?_) y hy
    · refine injective_mulOn_smul_of_deltaEquiv hV c ψ (f := f') ?_ (hs.trans (smul_zero _).symm)
      rw [show Ideal.span (c.coord '' Set.range (Fin.natAdd d)) =
          (CoordinateSystem.ofMvPolynomial φ).subspaceIdeal by
        rw [← Set.range_comp]
        simp only [Function.comp_def, c, cellCoordinates_natAdd]
        rfl]
      refine isSMulRegular_iff_right_eq_zero_of_smul.2 fun b hb => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      change Ideal.Quotient.mk _ (f' * b) = 0 at hb
      rw [Ideal.Quotient.eq_zero_iff_mem, hzero, map_mul, mul_eq_zero] at hb
      exact Ideal.Quotient.eq_zero_iff_mem.2
        ((hzero b).2 (hb.resolve_left fun h0 => hf' ((hzero f').2 h0)))

end SatakePackage.LanglandsSatake

end
