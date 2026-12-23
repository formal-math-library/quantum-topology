/-
The lifts of the curves dual to a Seifert surface present the Alexander module and its pairing.
-/
import Canon.Lemmas.Knot.Blanchfield.SurfaceIsometry
import Canon.Lemmas.StandardForms.Blanchfield.Chart
import Canon.Lemmas.StandardForms.Blanchfield.LiftedChains
import Canon.Lemmas.StandardForms.Blanchfield.Sheets
import Canon.Lemmas.StandardForms.Blanchfield.SurfaceComplement
import Canon.Lemmas.StandardForms.Blanchfield.SurfaceDuality

/-!
# The lifts of the dual basis

Let `F` be an oriented Seifert surface in `ℝ³`, carried to a Seifert surface of the knot `K` by an
orientation preserving diffeomorphism of the sphere after the inverse stereographic projection,
with a basis of its first homology and Seifert matrix `S`.  Let `Y` be the complement of the
surface in the sphere.  The linking numbers identify `H₁(Y; ℤ)` with `ℤʳ`; `Y` lifts to the
covering of the linking number; and the lifts of the dual classes to any sheet generate the
Alexander module, with the relations of `T S - Sᵀ` and the values of the Blanchfield form of `S`.

## Main results

* `StandardForms.Blanchfield.presentation_of_lifted_classes`: generators, relations and values.
* `StandardForms.Blanchfield.exists_dual_section`: the duality, the section and the presentation.
-/

open CategoryTheory AlgebraicTopology LaurentPolynomial Metric Set Knot Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.Blanchfield

/-- A monomial times its conjugate is one. -/
theorem T_mul_invert_T (n : ℤ) : (T n : ℤ[T;T⁻¹]) * invert (T n) = 1 := by
  rw [invert_T, ← T_add, add_neg_cancel, T_zero]

/-- **Translated generators.**  A sesquilinear pairing with the values of the form of `S` on
generators with the relations of `T S - Sᵀ` has the same values on their translates by `Tⁿ`, which
still generate with the same relations. -/
theorem presentation_of_lifted_classes {r : ℕ} {H : Type*} [AddCommGroup H]
    [_root_.Module ℤ[T;T⁻¹] H]
    (B : H → H → FractionRing ℤ[T;T⁻¹] ⧸
      LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))
    (hsmul : ∀ (f : ℤ[T;T⁻¹]) a b, B (f • a) b = f • B a b)
    (hsmul' : ∀ (f : ℤ[T;T⁻¹]) a b, B a (f • b) = invert f • B a b)
    (S : Matrix (Fin r) (Fin r) ℤ) (β : Fin r → H) (φ : S.seifertModule ≃ₗ[ℤ[T;T⁻¹]] H)
    (hφ : ∀ x, φ (Submodule.Quotient.mk x) = Fintype.linearCombination ℤ[T;T⁻¹] β x)
    (hB : ∀ x y, B (φ (Submodule.Quotient.mk x)) (φ (Submodule.Quotient.mk y)) =
      S.blanchfieldValue x y) (n : ℤ) :
    let v : Fin r → H := fun i => (T n : ℤ[T;T⁻¹]) • β i
    Function.Surjective (Fintype.linearCombination ℤ[T;T⁻¹] v) ∧
      LinearMap.ker (Fintype.linearCombination ℤ[T;T⁻¹] v) =
        LinearMap.range ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).mulVecLin ∧
      ∀ x y, B (Fintype.linearCombination ℤ[T;T⁻¹] v x)
        (Fintype.linearCombination ℤ[T;T⁻¹] v y) = S.blanchfieldValue x y := by
  intro v
  set c : ℤ[T;T⁻¹] := T n with hc
  have hv : ∀ x, Fintype.linearCombination ℤ[T;T⁻¹] v x =
      c • φ (Submodule.Quotient.mk x) := fun x => by
    rw [hφ]
    simp only [v, Fintype.linearCombination_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hu : IsUnit c := IsUnit.of_mul_eq_one _ (T_mul_invert_T n)
  refine ⟨fun z => ?_, ?_, fun x y => ?_⟩
  · obtain ⟨z', hz'⟩ := hu.exists_right_inv
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (φ.symm (z' • z))
    exact ⟨x, by rw [hv, hx, φ.apply_symm_apply, smul_smul, hz', one_smul]⟩
  · ext x
    rw [LinearMap.mem_ker, hv, hu.smul_eq_zero, LinearEquiv.map_eq_zero_iff,
      Submodule.Quotient.mk_eq_zero]
  · rw [hv, hv, hsmul, hsmul', smul_smul, hc, T_mul_invert_T, one_smul, hB]

/-- **The presentation in a chart.**  For a Seifert matrix `S` of `k` and an orientation
preserving diffeomorphism `Φ` of the sphere that carries `k` to `K`, the homology of the covering
of the linking number of `K` is presented by `T S - Sᵀ`. -/
theorem isPresentationMatrix_mapDiffeo {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : Type} [TopologicalSpace E]
    {p : E → K.complement} {t : E ≃ₜ E} (h : IsLinkingNumberCovering K p t)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hK : ∀ s, Φ (stereoInv (k 0 s)) = K 0 s) {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix k S) :
    _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] t.homologyModule
      ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) := by
  obtain rfl : K = k.toSphere.mapDiffeo Φ := Link.ext fun i s => by
    rw [Subsingleton.elim i 0]
    exact (hK s).symm
  have : PathConnectedSpace k.complement := pathConnectedSpace_compl_carrier_knot k
  obtain ⟨u⟩ := (inferInstance : Nonempty k.complement)
  obtain ⟨e₀, he₀⟩ := h.1.2.1 (chartCompl k Φ u)
  let φ : FundamentalGroup k.complement u →* Multiplicative ℤ := (k.componentLinkingHom 0 u)⁻¹
  have hφ : Function.Surjective φ := by
    obtain ⟨k', c, hc, -, -, hcC, -, hlw⟩ := exists_circle_linkingNumber_eq_one k
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop u
      (⟨fun z => ⟨c z, hcC z⟩, c.continuous.subtype_mk _⟩ : C(Circle, k.complement))
    have h1 : k.componentLinkingHom 0 u g = Multiplicative.ofAdd 1 := by
      rw [← hlw]
      exact linkingHom_eq_linkingWith _ _ (k.complementInclusion 0) hg c hc fun z => rfl
    refine Alexander.surjective_inv fun m => ⟨g ^ m.toAdd, ?_⟩
    rw [map_zpow, h1, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  obtain ⟨Ψ⟩ := h.nonempty_linearEquiv_deckHomology_chart hΦ ⟨e₀, he₀⟩ φ hφ fun _ => rfl
  refine Module.IsPresentationMatrix.map_linearEquiv Ψ ?_
  have hC : (fun m : ℤ => (C m : ℤ[T;T⁻¹])) = Int.cast :=
    funext fun m => (map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) m).trans (by simp)
  have h0 := hS.isPresentationMatrix_of_eq_inv_componentLinkingHom u φ hφ fun _ => rfl
  rw [show (⇑C : ℤ → ℤ[T;T⁻¹]) = Int.cast from hC] at h0 ⊢
  exact h0

/-- Composition of a duality with an isomorphism induced by a map, on the classes of curves. -/
theorem exists_addEquiv_of_bijective_homologyMap {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B))
    (hf : Function.Bijective (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom)
    {G : Type*} [AddCommGroup G] (l : ↥((singularChainComplexB ℤ A).homology 1) ≃+ G) :
    ∃ LK : ↥((singularChainComplexB ℤ B).homology 1) ≃+ G,
      (∀ e : C(Circle, A), LK (cycleClass ℤ (singularChainComplexB ℤ B) 1
          ((singularChainLinearEquivFinsupp ℤ B 1).symm (loopChain (f.comp e)))) =
        l (cycleClass ℤ (singularChainComplexB ℤ A) 1
          ((singularChainLinearEquivFinsupp ℤ A 1).symm (loopChain e)))) ∧
      ∀ ξ, ∃ η, (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom η = ξ := by
  let j := LinearEquiv.ofBijective
    (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom hf
  refine ⟨j.toAddEquiv.symm.trans l, fun e => ?_, fun ξ => hf.2 ξ⟩
  rw [← homologyMap_loopChain f e]
  exact congrArg l (j.symm_apply_apply _)

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {E : Type} [TopologicalSpace E]
  {p : E → K.complement} {t : E ≃ₜ E}

/-- **The classes of lifted chains.**  Chains as those of a Seifert surface give generators with
the relations and the values of its matrix, and so do their translates. -/
theorem presentation_of_lifts (h : IsLinkingNumberCovering K p t)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hK : ∀ s, Φ (stereoInv (k 0 s)) = K 0 s)
    (hF : IsSeifertMatrix.IsOrientedSurface k F ν) (x₀ : F) {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun s : ℝ => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
    (b : _root_.Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3))) S)
    (α β : Fin r → C(Circle, E)) (c : Fin r → singularChain E 2) (M : Matrix (Fin r) (Fin r) ℤ)
    (hαβ : ∀ i, ∃ w, singularChainBoundary E 2 w = loopChain (α i) - loopChain (β i))
    (hoff : ∀ i l z z', p (α i z) ≠ p (β l z'))
    (hc : ∀ j, singularChainBoundary E 2 (c j) = ∑ l, polynomialTranslate t
      (((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) l j) (loopChain (β l)))
    (hI : ∀ i j (n : ℤ), translateIndex h.1 n (loopChain (α i)) (c j) =
      (if n = 0 then (if i = j then 1 else 0) - ∑ l, S j l * M i l else 0) -
        (if n = -1 then (if i = j then 1 else 0) - ∑ l, S l j * M i l else 0))
    (n : ℤ) :
    let v : Fin r → t.homologyModule := fun i =>
      (T n : ℤ[T;T⁻¹]) • chainClass t (loopChain (β i))
    Function.Surjective (Fintype.linearCombination ℤ[T;T⁻¹] v) ∧
      LinearMap.ker (Fintype.linearCombination ℤ[T;T⁻¹] v) =
        LinearMap.range ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).mulVecLin ∧
      ∀ x y q, IsBlanchfieldValue h (Fintype.linearCombination ℤ[T;T⁻¹] v x)
        (Fintype.linearCombination ℤ[T;T⁻¹] v y) q ↔ q = S.blanchfieldValue x y := by
  obtain ⟨⟨g, hType⟩, hint, hedge, hν, hunit, ho⟩ := id hF
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have := h.t2Space
  have htor := h.isTorsion_deckHomology
  have hdetS : IsUnit (S - S.transpose).det := by
    rw [(det_seifertMatrix_sub_transpose k.isClosed_carrier hFc hint hedge hν hunit
      (fun γ w h1 h2 => (ho γ w h1 h2).1) hType
      (fun q => ⟨fun hpl hq => (hedge q hq).not_isPlanarAt hq hpl,
        fun hq => (hint q ⟨q.2, hq⟩).isPlanarAt⟩) a hsm b hb S hS).2]
    exact isUnit_one
  obtain ⟨hrel, hval⟩ := exists_values_of_lifted_chains h.1 S
    (Alexander.det_seifertMatrix_ne_zero S hdetS) α β c M hαβ hoff hc hI
  obtain ⟨Bl, hBl⟩ := exists_sesquilinear_blanchfieldValue h htor
  have hvalB : ∀ i j,
      Bl (chainClass t (loopChain (β j))) (chainClass t (loopChain (β i))) = _ := fun i j => by
    obtain ⟨hcls, hav, Δ, d, hΔ, hd, hfrac⟩ := hval i j
    exact ((hBl _ _ _).1 ((isBlanchfieldValue_iff h htor (singularChainBoundary_loopChain _)
      hcls (singularChainBoundary_loopChain _) rfl hav hΔ hd _).2 hfrac.symm)).symm
  obtain ⟨φ, hφ, hφB⟩ := Alexander.exists_seifertModule_equiv_of_pairing_values
    (fun a b => Bl b a) S hdetS
    (isPresentationMatrix_mapDiffeo h Φ hΦ hK ⟨F, ν, hF, x₀, a, b, hsm, hb, hS⟩)
    (fun a a' b => map_add (Bl b) a a') (fun f a b => map_smul (Bl b) f a)
    (fun a b b' => LinearMap.congr_fun (map_add Bl b b') a)
    (fun f a b => LinearMap.congr_fun (map_smulₛₗ Bl f b) a)
    (fun i => chainClass t (loopChain (β i))) hrel hvalB
  obtain ⟨hsurj, hker, hform⟩ := presentation_of_lifted_classes (fun a b => Bl b a)
    (fun f a b => map_smul (Bl b) f a)
    (fun f a b => LinearMap.congr_fun (map_smulₛₗ Bl f b) a) S
    (fun i => chainClass t (loopChain (β i))) φ hφ hφB n
  exact ⟨hsurj, hker, fun x y q => by rw [hBl]; rw [hform]⟩

/-- The dual curves, their sheet and the chains, for the chart given by `Φ`. -/
theorem exists_lifted_chains_sphere (h : IsLinkingNumberCovering K p t)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hK : ∀ s, Φ (stereoInv (k 0 s)) = K 0 s)
    (hF : IsSeifertMatrix.IsOrientedSurface k F ν) (x₀ : F) {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun s : ℝ => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
    (b : _root_.Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3))) S) :
    ∃ (e : Fin r → C(Circle, ↥(cutOpen F k.carrier))) (sU : C(↥(cutOpen F k.carrier), E))
      (α : Fin r → C(Circle, E)) (c : Fin r → singularChain E 2) (M : Matrix (Fin r) (Fin r) ℤ),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ =>
        ((e i (Circle.exp t) : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ i j, curveLinkingNumber
        (fun t => ((e i (Circle.exp t) : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)))
        (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = if i = j then 1 else 0) ∧
      (∀ u, (p (sU u) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        Φ (stereoInv ((u : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ i, ∃ w, singularChainBoundary E 2 w = loopChain (α i) - loopChain (sU.comp (e i))) ∧
      (∀ i l z z', p (α i z) ≠ p (sU (e l z'))) ∧
      (∀ j, singularChainBoundary E 2 (c j) = ∑ l, polynomialTranslate t
        (((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) l j) (loopChain (sU.comp (e l)))) ∧
      ∀ i j (n : ℤ), translateIndex h.1 n (loopChain (α i)) (c j) =
        (if n = 0 then (if i = j then 1 else 0) - ∑ l, S j l * M i l else 0) -
          (if n = -1 then (if i = j then 1 else 0) - ∑ l, S l j * M i l else 0) := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- the chart
  let ι : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => Φ (stereoInv x)
  let ι' : C(EuclideanSpace ℝ (Fin 3), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨ι, Φ.continuous.comp continuous_stereoInv⟩
  have hιi : Function.Injective ι := Φ.injective.comp stereoInv_injective
  have hιloc : IsLocallyInjective ι' := fun x =>
    ⟨univ, isOpen_univ, mem_univ x, hιi.injOn⟩
  have hιs : ContDiff ℝ ∞ (fun x => (ι x : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (Φ.contMDiff.comp contMDiff_stereoInv))
  have := h.t2Space
  obtain ⟨e, sU, α, c, M, hesm, hdual, hsU, hαβ, hoff, hc, hI⟩ :=
    exists_dual_lifted_chains h (sphereProjection h.1) (isLocallyInjective_sphereProjection h.1)
      (fun _ => rfl) ι' hιs (injective_fderiv_coe_diffeomorph_stereoInv Φ) hιi hιloc hK
      (fun L k' hL => by
        have hL' : L = k'.toSphere.mapDiffeo Φ := Link.ext fun i s => hL i s
        rw [hL', Link.sphereLinkingNumber_mapDiffeo _ _ hΦ, Link.sphereLinkingNumber_toSphere])
      (fun γ γ' σ hγ hγ' hne hσ => crossingIndex_loopChain_eq_curveLinkingNumber hιloc
        (hιs.differentiable (by simp)) (det_frame_pos Φ hΦ) γ γ' (hγ.of_le (by norm_cast))
        (hγ'.of_le (by norm_cast)) hne hσ)
      hF x₀ a hsm b hb S hS
  exact ⟨e, sU, α, c, M, hesm, hdual, hsU, hαβ, hoff, hc, hI⟩

/-- Translated lifts of classes dual for an additive isomorphism. -/
theorem homologyMap_translate_dual {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {r : ℕ}
    (LK : ↥((singularChainComplexB ℤ B).homology 1) ≃+ (Fin r → ℤ)) (f : C(A, B)) (s : C(B, E))
    (sU : C(A, E)) (hs : s.comp f = sU) (e : C(Circle, A)) (i : Fin r)
    (he : LK (cycleClass ℤ (singularChainComplexB ℤ B) 1
      ((singularChainLinearEquivFinsupp ℤ B 1).symm (loopChain (f.comp e)))) = Pi.single i 1)
    (t : E ≃ₜ E) (n : ℤ) :
    (HomologicalComplex.homologyMap
        (singularChainMap ℤ (((t ^ n : E ≃ₜ E) : C(E, E)).comp s)) 1).hom
      (LK.symm (Pi.single i 1)) =
      ((T n : ℤ[T;T⁻¹]) • chainClass t (loopChain (sU.comp e)) : t.homologyModule) := by
  refine homologyMap_translate t n s _ (chainClass t (loopChain (sU.comp e))) ?_
  rw [← he, AddEquiv.symm_apply_apply, homologyMap_loopChain, ← ContinuousMap.comp_assoc, hs]
  rfl

set_option maxHeartbeats 400000 in
-- The goal is large, so that each case split costs.
/-- **The duality, the section and the presentation.** -/
theorem exists_dual_section (h : IsLinkingNumberCovering K p t)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hK : ∀ s, Φ (stereoInv (k 0 s)) = K 0 s)
    (hF : IsSeifertMatrix.IsOrientedSurface k F ν) (x₀ : F) {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun s : ℝ => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
    (b : _root_.Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3))) S)
    (Y : Set K.complement)
    (hY : ∀ x : K.complement, x ∈ Y ↔
      (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ (fun y => Φ (stereoInv y)) '' F) :
    IsOpen Y ∧ PathConnectedSpace Y ∧
    ∃ (jY : C(↥(cutOpen F k.carrier), Y))
      (LK : ↥((singularChainComplexB ℤ Y).homology 1) ≃+ (Fin r → ℤ)) (s : C(Y, E)),
      (∀ u, ((jY u : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        Φ (stereoInv ((u : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ e : C(Circle, ↥(cutOpen F k.carrier)),
        ContDiff ℝ ∞ (fun t : ℝ =>
          ((e (Circle.exp t) : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))) →
        ∀ j,
          LK (cycleClass ℤ (singularChainComplexB ℤ Y) 1
            ((singularChainLinearEquivFinsupp ℤ Y 1).symm (loopChain (jY.comp e)))) j =
            curveLinkingNumber (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
              (fun t => ((e (Circle.exp t) : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ ξ, ∃ e : C(Circle, ↥(cutOpen F k.carrier)),
        ContDiff ℝ ∞ (fun t : ℝ =>
          ((e (Circle.exp t) : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))) ∧
        cycleClass ℤ (singularChainComplexB ℤ Y) 1
          ((singularChainLinearEquivFinsupp ℤ Y 1).symm (loopChain (jY.comp e))) = ξ) ∧
      (∀ y, p (s y) = y) ∧
      ∀ n : ℤ, ∀ v : Fin r → t.homologyModule,
        (∀ i, v i = (HomologicalComplex.homologyMap
          (singularChainMap ℤ (((t ^ n : E ≃ₜ E) : C(E, E)).comp s)) 1).hom
            (LK.symm (Pi.single i 1))) →
        Function.Surjective (Fintype.linearCombination ℤ[T;T⁻¹] v) ∧
          LinearMap.ker (Fintype.linearCombination ℤ[T;T⁻¹] v) =
            LinearMap.range ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).mulVecLin ∧
          ∀ x y q, IsBlanchfieldValue h (Fintype.linearCombination ℤ[T;T⁻¹] v x)
            (Fintype.linearCombination ℤ[T;T⁻¹] v y) q ↔ q = S.blanchfieldValue x y := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hF' := hF
  obtain ⟨⟨g, hType⟩, hint, hedge, hν, hunit, ho⟩ := hF'
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hkF : k.carrier ⊆ F := fun x hx => IsSurfaceWithEdgeAt.mem (hedge x hx) hx
  obtain ⟨hU, lkU, hlkU, hrepU⟩ := exists_linkingEquiv_cutOpen hF x₀ a hsm b hb S hS
  obtain ⟨jY, hjY, hYo, hYpc, hYlpc, hπ, hH⟩ := exists_cutOpen_map Φ hK hFc hkF hU Y hY
  obtain ⟨LK, hLK, hsurjH⟩ := exists_addEquiv_of_bijective_homologyMap jY hH lkU
  obtain ⟨e, sU, α, c, M, hesm, hdual, hsU, hαβ, hoff, hc, hI⟩ :=
    exists_lifted_chains_sphere h Φ hΦ hK hF x₀ a hsm b hb S hS
  have hp : ∀ u, p (sU u) = (jY u : K.complement) := fun u =>
    Subtype.ext ((hsU u).trans (hjY u).symm)
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  obtain ⟨s, hs, hsj⟩ := exists_section_comp_eq h.1.1 ⟨u₀, hu₀⟩ jY (hπ _).2
    (isPathConnected_iff_pathConnectedSpace.1 hU) sU hp
  refine ⟨hYo, hYpc, jY, LK, s, hjY, fun e' he' j => ?_, fun ξ => ?_, hs, fun n v hv => ?_⟩
  · rw [hLK, (hlkU e' he' j).2]
    exact (hlkU e' he' j).1
  · obtain ⟨η, rfl⟩ := hsurjH ξ
    obtain ⟨e', he', hξ⟩ := hrepU η
    exact ⟨e', he', (homologyMap_loopChain jY e').symm.trans
      (congrArg (HomologicalComplex.homologyMap (singularChainMap ℤ jY) 1).hom hξ)⟩
  -- the classes of the lifts
  have he : ∀ i, LK (cycleClass ℤ (singularChainComplexB ℤ Y) 1
      ((singularChainLinearEquivFinsupp ℤ Y 1).symm (loopChain (jY.comp (e i))))) =
        Pi.single i 1 := fun i => funext fun j => by
    rw [hLK, (hlkU (e i) (hesm i) j).1, hdual i j, Pi.single_apply]
    simp [eq_comm]
  have hvβ : v = fun i => (T n : ℤ[T;T⁻¹]) • chainClass t (loopChain (sU.comp (e i))) :=
    funext fun i => (hv i).trans (homologyMap_translate_dual LK jY s sU hsj (e i) i (he i) t n)
  subst hvβ
  exact presentation_of_lifts h Φ hΦ hK hF x₀ a hsm b hb S hS α (fun l => sU.comp (e l)) c M hαβ
    hoff hc hI n

end StandardForms.Blanchfield
