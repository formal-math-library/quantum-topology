/-
At every level the sum and the value of Reshetikhin and Turaev of a framed link do not depend on
the diagram.
-/
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.LinkPoly.MultiBracketSum
import Canon.Lemmas.Skein.TwistThreading
import Canon.Lemmas.WRT.LinkSum
import Canon.Lemmas.WRT.LinkValue
import Canon.WRT.LinkSum

/-!
# Uniqueness of the sum and of the value of a framed link

Two framed diagrams of one framed link of the 3-sphere give the same coloured bracket, at every
unit `A` of every commutative ring and for every finite set of colours.  A diagram is the
projection of a link with horizontal normals, whose self-linking numbers are the writhes of the
components; twisting these normals to the framings gives isotopic framed links of `ℝ³` for the
two diagrams.  Their threadings by Chebyshev polynomials have the same bracket, which is the
multi-bracket of either diagram times the powers of the twist factors.  The identity is proved
over the Laurent polynomials and carried to every ring; the coloured brackets are linear
combinations of its two sides.

## Main results

* `WRT.prod_mul_multiBracketAt_chebyshevS_eq`: the coloured invariant of a framed link.
* `WRT.colouredSum_eq_of_framedDiagrams`: the coloured bracket of a framed link.
* `WRT.IsLinkSum.eq`, `WRT.existsUnique_isLinkSum_of_two_le`: a framed link has exactly one sum
  at every level `r ≥ 2`.
* `WRT.IsLinkValue.eq`: a framed link has at most one value at every level.
-/

open scoped Manifold ContDiff
open Metric Polynomial LaurentPolynomial Diagram

noncomputable section

namespace WRT

open Skein

variable {n : ℕ}


variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {P P' : PD}
  {o : P.Orientation} {o' : P'.Orientation}
  {D D' : PlaneDiagram n} {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin n} {par' : P'.Dart → ℝ}
  {e : P.Component ≃ Fin n} {e' : P'.Component ≃ Fin n}

/-- A diagram of a framed link gives a framed link of `ℝ³` on the link of the diagram with the
self-linking numbers the framings, and the bracket of its Chebyshev threadings is the product of
the twist factors times the multi-bracket of the diagram. -/
theorem exists_framedLink_of_framedDiagram {A₀ : ℤ[T;T⁻¹]ˣ}
    (hA₀ : A₀ = (isUnit_T (R := ℤ) 1).unit) (hM : P.IsMarking o D comp par)
    (he : ∀ d, e (P.componentOf d) = comp d) (hD : D.IsProjectionOf K) :
    ∃ G : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n, G.toLink = K ∧
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
        Knot.linkingIntegral (G.toFun i) (G.pushoff i ε) = 4 * Real.pi * L.framing i) ∧
      ∃ w : ℝ, 0 < w ∧ IsBandFamily (𝓡 3) (G.bandOfWidth w) ∧ ∀ j : Fin n → ℕ,
        SkeinModule.bracket A₀ (threadFamily (Manifold.Orientation.euclidean 3) A₀
            (fun i => Chebyshev.S ℤ[T;T⁻¹] (j i)) (G.bandOfWidth w)) =
          ((∏ i, twistFactor A₀ (j i) ^ (L.framing i - P.linking o (e.symm i) (e.symm i)) :
              ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
            LinkPoly.multiBracketAt A₀ P fun c => Chebyshev.S ℤ[T;T⁻¹] (j (e c)) := by
  set H := horizontalFramed K hD.deriv_horizontal with hH
  set k : Fin n → ℤ := fun i => L.framing i - P.linking o (e.symm i) (e.symm i) with hk
  obtain ⟨w₀, hw₀, hfam₀⟩ := H.exists_pos_isBandFamily
  obtain ⟨w, hw, hfam⟩ := (H.twist k).exists_pos_isBandFamily
  refine ⟨H.twist k, rfl, ?_, w, hw, hfam w hw le_rfl, fun j => ?_⟩
  · have hh : ∀ i t, H.framing i t 2 = 0 ∧ inner ℝ (H.framing i t) (deriv (H.toFun i) t) = 0 :=
      fun i t => ⟨rfl, inner_leftNormal_self _⟩
    choose ε₁ hε₁ h1 using fun i => hD.exists_pos_linkingIntegral_pushoff_eq (K := H) hh i
    obtain ⟨ε₂, hε₂, h2⟩ := H.exists_pos_forall_linkingIntegral_pushoff_twist k
    obtain ⟨ε, hε, hle, hle'⟩ := Knot.exists_pos_le_forall_le ε₁ hε₁ hε₂
    refine ⟨ε, hε, fun δ hδ hδε i => ?_⟩
    rw [Knot.FramedLink.twist_toLink, h2 δ hδ (hδε.trans hle) i,
      h1 i δ hδ (hδε.trans (hle' i)), ← hM.linking_symm_self e he i]
    simp only [hk]
    push_cast
    ring
  · rw [bracket_thread_twist_chebyshevS hA₀ H k j hw₀ (hfam₀ w₀ hw₀ le_rfl) hw (hfam w hw le_rfl),
      bracket_thread_horizontalFramed A₀ hM he hD _ hw₀ (hfam₀ w₀ hw₀ le_rfl)]
    rfl

/-- **The coloured invariant over the Laurent polynomials.**  For two diagrams of one framed link
and colours `j i` of its components, the multi-brackets of the Chebyshev polynomials times the
powers of the twist factors by the framings less the writhes are equal. -/
theorem prod_mul_multiBracketAt_T_chebyshevS_eq {A₀ : ℤ[T;T⁻¹]ˣ}
    (hA₀ : A₀ = (isUnit_T (R := ℤ) 1).unit) (hM : P.IsMarking o D comp par)
    (he : ∀ d, e (P.componentOf d) = comp d) (hD : D.IsProjectionOf K)
    (hM' : P'.IsMarking o' D' comp' par') (he' : ∀ d, e' (P'.componentOf d) = comp' d)
    (hD' : D'.IsProjectionOf K') (hiso : K.IsotopicB K') (j : Fin n → ℕ) :
    ((∏ i, twistFactor A₀ (j i) ^ (L.framing i - P.linking o (e.symm i) (e.symm i)) :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        LinkPoly.multiBracketAt A₀ P (fun c => Chebyshev.S ℤ[T;T⁻¹] (j (e c))) =
      ((∏ i, twistFactor A₀ (j i) ^ (L.framing i - P'.linking o' (e'.symm i) (e'.symm i)) :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        LinkPoly.multiBracketAt A₀ P' (fun c => Chebyshev.S ℤ[T;T⁻¹] (j (e' c))) := by
  obtain ⟨G, hG, ⟨ε₁, hε₁, h1⟩, w, hw, hb, hbr⟩ :=
    exists_framedLink_of_framedDiagram (L := L) hA₀ hM he hD
  obtain ⟨G', hG', ⟨ε₂, hε₂, h2⟩, w', hw', hb', hbr'⟩ :=
    exists_framedLink_of_framedDiagram (L := L) hA₀ hM' he' hD'
  have hGG' : G.IsotopicB G' :=
    Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq (by rwa [hG, hG'])
      ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => by
        rw [h1 ε hε (hle.trans (min_le_left _ _)), h2 ε hε (hle.trans (min_le_right _ _))]⟩
  rw [← hbr, ← hbr', hGG'.thread_bandOfWidth_eq _ A₀ hw hw' hb hb']

/-- **The coloured invariant of a framed link**, at a unit `A` of a commutative ring. -/
theorem prod_mul_multiBracketAt_chebyshevS_eq {R : Type*} [CommRing R] (A : Rˣ)
    (hM : P.IsMarking o D comp par)
    (he : ∀ d, e (P.componentOf d) = comp d) (hD : D.IsProjectionOf K)
    (hM' : P'.IsMarking o' D' comp' par') (he' : ∀ d, e' (P'.componentOf d) = comp' d)
    (hD' : D'.IsProjectionOf K') (hiso : K.IsotopicB K') (j : Fin n → ℕ) :
    (∏ i, ((twistFactor A (j i) ^ (L.framing i - P.linking o (e.symm i) (e.symm i)) : Rˣ) : R)) *
        LinkPoly.multiBracketAt A P (fun c => Chebyshev.S R (j (e c))) =
      (∏ i, ((twistFactor A (j i) ^ (L.framing i - P'.linking o' (e'.symm i) (e'.symm i)) :
          Rˣ) : R)) * LinkPoly.multiBracketAt A P' (fun c => Chebyshev.S R (j (e' c))) := by
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℤ[T;T⁻¹]ˣ, A₀ = (isUnit_T (R := ℤ) 1).unit := ⟨_, rfl⟩
  set φ : ℤ[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) A with hφ
  have hA : Units.map (φ : ℤ[T;T⁻¹] →* R) A₀ = A := by
    rw [hA₀]
    refine Units.ext ?_
    rw [Units.coe_map, IsUnit.unit_spec]
    simp [hφ]
  have hμ : ∀ (m : ℕ) (z : ℤ), φ ((twistFactor A₀ m ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((twistFactor A m ^ z : Rˣ) : R) := fun m z => by
    change ((Units.map (φ : ℤ[T;T⁻¹] →* R) (twistFactor A₀ m ^ z) : Rˣ) : R) = _
    have hneg : Units.map (φ : ℤ[T;T⁻¹] →* R) (-1) = -1 := Units.ext (by simp)
    simp [twistFactor, map_zpow, map_mul, map_pow, hA, hneg]
  have h := congrArg φ (prod_mul_multiBracketAt_T_chebyshevS_eq (L := L) hA₀ hM he hD hM' he' hD'
    hiso j)
  simp only [map_mul, Units.coe_prod, map_prod, hμ, LinkPoly.map_multiBracketAt, hA,
    Chebyshev.map_S] at h
  exact h

/-- **Two framed diagrams of one framed link have the same coloured bracket**, for every set of
colours and every unit `A` of a commutative ring. -/
theorem colouredSum_eq_of_framedDiagrams {R : Type*} [CommRing R] (A : Rˣ) (s : Finset ℕ)
    {f : P.Component → ℤ} {f' : P'.Component → ℤ} (h : P.IsFramedDiagramOfSphere o f L)
    (h' : P'.IsFramedDiagramOfSphere o' f' L) :
    colouredSum A s P o f = colouredSum A s P' o' f' := by
  classical
  obtain ⟨K, D, comp, par, e, hK, hD, hM, he, hf⟩ := h
  obtain ⟨K', D', comp', par', e', hK', hD', hM', he', hf'⟩ := h'
  have hiso : K.IsotopicB K' := Knot.Link.isotopic_of_isotopic_toSphere (hK.symm.trans hK')
  have key : ∀ {Q : PD} (oQ : Q.Orientation) (g : Q.Component → ℤ) (ε : Q.Component ≃ Fin n),
      (∀ c, g c = L.framing (ε c)) → colouredSum A s Q oQ g =
        ∑ j ∈ Fintype.piFinset fun _ : Fin n => s,
          (∏ i, (Chebyshev.S R (j i)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))) *
            ((∏ i, ((twistFactor A (j i) ^
                (L.framing i - Q.linking oQ (ε.symm i) (ε.symm i)) : Rˣ) : R)) *
              LinkPoly.multiBracketAt A Q fun c => Chebyshev.S R (j (ε c))) := by
    intro Q oQ g ε hg
    unfold colouredSum twistedColor
    rw [LinkPoly.multiBracketAt_sum_C_mul]
    refine Finset.sum_equiv (Equiv.arrowCongr ε (Equiv.refl ℕ)) (fun j => ?_) fun j _ => ?_
    · simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply]
      exact ⟨fun hj i => hj _, fun hj c => by simpa using hj (ε c)⟩
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id,
      Equiv.symm_apply_apply]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv ε _ _ fun c => by simp only [hg, Equiv.symm_apply_apply]
  rw [key o f e hf, key o' f' e' hf']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prod_mul_multiBracketAt_chebyshevS_eq A hM he hD hM' he' hD' hiso j]

/-- The linking matrices of two framed diagrams of one framed link have the same numbers of
positive and of negative eigenvalues. -/
theorem inertia_framedLinkingMatrix_eq {f : P.Component → ℤ} {f' : P'.Component → ℤ}
    (h : P.IsFramedDiagramOfSphere o f L) (h' : P'.IsFramedDiagramOfSphere o' f' L) :
    ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).posInertia =
        ((framedLinkingMatrix P' o' f').map (Int.cast : ℤ → ℝ)).posInertia ∧
      ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).negInertia =
        ((framedLinkingMatrix P' o' f').map (Int.cast : ℤ → ℝ)).negInertia := by
  classical
  obtain ⟨K, D, comp, par, e, hK, hD, hM, he, hf⟩ := h
  obtain ⟨K', D', comp', par', e', hK', hD', hM', he', hf'⟩ := h'
  have hiso : K.IsotopicB K' := Knot.Link.isotopic_of_isotopic_toSphere (hK.symm.trans hK')
  set σ : P.Component ≃ P'.Component := e.trans e'.symm with hσ
  have hmat : ∀ a b, framedLinkingMatrix P o f a b =
      framedLinkingMatrix P' o' f' (σ a) (σ b) := fun a b => by
    simp only [framedLinkingMatrix, Matrix.of_apply]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (congrArg σ hab), hf, hf', hσ, Equiv.trans_apply,
        Equiv.apply_symm_apply]
    · rw [if_neg hab, if_neg (σ.injective.ne hab), hM.linking_eq hD e he hab,
        hM'.linking_eq hD' e' he' (σ.injective.ne hab), hiso.linkingNumber_eq]
      simp only [hσ, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact ⟨Matrix.posInertia_map_intCast_eq_of_equiv σ _ _ hmat,
    Matrix.negInertia_map_intCast_eq_of_equiv σ _ _ hmat⟩

variable {r : ℕ} {A : ℂˣ} {s s' t t' : ℂ}

/-- **A framed link in the 3-sphere has at most one sum at every level.** -/
theorem IsLinkSum.eq (h : IsLinkSum r A L s) (h' : IsLinkSum r A L s') : s = s' := by
  obtain ⟨-, P, o, f, hP, rfl⟩ := h
  obtain ⟨-, P', o', f', hP', rfl⟩ := h'
  exact colouredSum_eq_of_framedDiagrams A _ hP hP'

variable (A L) in
/-- **A framed link in the 3-sphere has exactly one sum at every level `r ≥ 2`.** -/
theorem existsUnique_isLinkSum_of_two_le (hr : 2 ≤ r) : ∃! s, IsLinkSum r A L s := by
  obtain ⟨s, hs⟩ := exists_isLinkSum A L hr
  exact ⟨s, hs, fun s' hs' => hs'.eq hs⟩

/-- **A framed link in the 3-sphere has at most one value of the invariant at every level.** -/
theorem IsLinkValue.eq (h : IsLinkValue r A L t) (h' : IsLinkValue r A L t') : t = t' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hr, P, o, f, hP, rfl⟩
  · exact (isLinkValue_one_iff.1 h').symm
  obtain ⟨P', o', f', hP', rfl⟩ := (isLinkValue_iff_of_two_le hr).1 h'
  obtain ⟨hp, hq⟩ := inertia_framedLinkingMatrix_eq hP hP'
  rw [diagramInvariant_of_ne_one A (by omega), diagramInvariant_of_ne_one A (by omega), hp, hq,
    colouredSum_eq_of_framedDiagrams A _ hP hP']

end WRT
