/-
A link with a meridian added is unique up to isotopy.
-/
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Manifold3.SlamDunk.MeridianHopf

/-!
# Uniqueness of a link with a meridian added

The meridians of a component in two tubes that preserve orientation are isotopic in the
complement of the whole link, so adding a meridian of a component to isotopic links gives
isotopic links.

## Main results

* `Knot.Tube.isotopicOff_meridian_of_preservesOrientation`: the meridians of two tubes.
* `Knot.Link.HasMeridian.isotopicB`: uniqueness.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The knots carried by a tube from a curve off the core under two members of a core family are
isotopic off the whole link. -/
theorem Tube.exists_isotopicOff_link_of_isCoreFamily {L : Link (𝓡 3) M n} (T : Tube L) (i : Fin n)
    {Γ : ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : IsCoreFamily Γ) {c : ℝ → ℝ × ℂ} (hc : ContDiff ℝ ∞ c)
    (hc0 : ∀ t, (c t).2 ≠ 0) (u₀ u₁ : ℝ) {D : Link (𝓡 3) M 1}
    (hD : ∀ t, D 0 t = T i (Γ u₀ (c t))) :
    ∃ D' : Link (𝓡 3) M 1, (∀ t, D' 0 t = T i (Γ u₁ (c t))) ∧
      Link.IsotopicOff {x | ∃ l, x ∈ Set.range (L l)} D D' := by
  obtain ⟨F, hF, hFv⟩ := T.exists_isSmoothFamily_of_isCoreFamily i hΓ hc u₀ hD
  have e : F u₀ = D := by
    refine Link.ext fun j t => ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hFv, hD]
  refine ⟨F u₁, fun t => hFv u₁ t, ?_⟩
  rw [← e]
  refine Link.isotopicOff_of_isSmoothFamily hF (fun u j t hx => ?_) u₀ u₁
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain ⟨l, s, hs⟩ := hx
  rw [hFv] at hs
  obtain rfl : i = l := (T.injective (hs.symm.trans (T.core l s).symm)).1
  exact T.apply_isCoreFamily_notMem_range i hΓ u (hc0 t) ⟨s, hs⟩

/-- **The meridians of two tubes that preserve orientation** are isotopic off the whole link. -/
theorem Tube.isotopicOff_meridian_of_preservesOrientation [IsManifold (𝓡 3) ∞ M]
    {L : Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M} (A B : Tube L)
    (hA : A.PreservesOrientation o) (hB : B.PreservesOrientation o) (i : Fin n) :
    Link.IsotopicOff {x | ∃ l, x ∈ Set.range (L l)} (B.meridian i) (A.meridian i) := by
  obtain ⟨S, G, k, ε, Γ₃, Γ₄, hS, hG, hAG, hε, hΓ₃, hΓ₄, h3G, h43, h4⟩ :=
    A.exists_isCoreFamily_change B i
  obtain rfl : ε = true := hε.2 fun t => coreDet_pos_of_preservesOrientation hA hB i hG hAG t
  set c : ℝ → ℝ × ℂ := fun t => ((0 : ℝ), Complex.exp (t * Complex.I))
  have hc : ContDiff ℝ ∞ c :=
    contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  have hc0 : ∀ t, (c t).2 ≠ 0 := fun t => Complex.exp_ne_zero _
  obtain ⟨D₁, hD₁, h1⟩ := B.exists_isotopicOff_link_of_isCoreFamily i
    (isCoreFamily_radialShrink hS) hc hc0 0 1 (D := B.meridian i)
    (fun t => by simp [c, Tube.meridian, Real.smoothTransition.zero, radialShrink_zero_left])
  obtain ⟨D₂, hD₂, h2⟩ := A.exists_isotopicOff_link_of_isCoreFamily i hΓ₃ hc hc0 1 0 (D := D₁)
    (fun t => by rw [hD₁, h3G, hAG]; simp [Real.smoothTransition.one])
  obtain ⟨D₃, hD₃, h3⟩ := A.exists_isotopicOff_link_of_isCoreFamily i hΓ₄ hc hc0 0 1 (D := D₂)
    (fun t => by rw [hD₂, h43])
  have e : D₃ = A.meridian i := by
    refine Link.ext fun j t => ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hD₃, h4]
    simp [c, Tube.meridian]
  exact e ▸ (h1.trans h2).trans h3

/-- Links that agree but for their last components, these isotopic off the others, are
isotopic. -/
theorem Link.isotopicB_of_isotopicOff_last {P Q : Link (𝓡 3) M (n + 1)} {D D' : Link (𝓡 3) M 1}
    {S : Set M} (h0 : ∀ (j : Fin n) t, Q j.castSucc t = P j.castSucc t)
    (hD : ∀ t, D 0 t = P (Fin.last n) t) (hD' : ∀ t, D' 0 t = Q (Fin.last n) t)
    (h : D.IsotopicOff S D') (hS : ∀ j : Fin n, Set.range (P j.castSucc) ⊆ S) :
    P.IsotopicB Q := by
  obtain ⟨F, hF, hF0, hF1, hoff⟩ := h
  have hne : ∀ u (j : Fin n) s t, P j.castSucc s ≠ F u 0 t := fun u j s t he =>
    hoff u 0 t (hS j ⟨s, he⟩)
  let G : ℝ → Link (𝓡 3) M (n + 1) := fun u =>
    { isManifold := P.isManifold
      t2Space := P.t2Space
      toFun := fun j => if j = Fin.last n then F u 0 else P j
      contMDiff' := fun j => by
        split_ifs
        exacts [(F u).contMDiff 0, P.contMDiff j]
      periodic' := fun j => by
        split_ifs
        exacts [(F u).periodic 0, P.periodic j]
      mfderiv_ne_zero' := fun j t => by
        by_cases hj : j = Fin.last n
        · rw [if_pos hj]; exact (F u).mfderiv_ne_zero 0 t
        · rw [if_neg hj]; exact P.mfderiv_ne_zero j t
      injective' := fun j j' s t he => by
        induction j using Fin.lastCases with
        | last =>
          induction j' using Fin.lastCases with
          | last =>
            rw [if_pos rfl] at he
            exact ⟨rfl, ((F u).injective he).2⟩
          | cast j' =>
            rw [if_pos rfl, if_neg (Fin.castSucc_ne_last j')] at he
            exact absurd he.symm (hne u j' t s)
        | cast j =>
          induction j' using Fin.lastCases with
          | last =>
            rw [if_pos rfl, if_neg (Fin.castSucc_ne_last j)] at he
            exact absurd he (hne u j s t)
          | cast j' =>
            rw [if_neg (Fin.castSucc_ne_last j), if_neg (Fin.castSucc_ne_last j')] at he
            exact P.injective he }
  refine ⟨G, fun j => ?_, Link.ext fun j t => ?_, Link.ext fun j t => ?_⟩
  · induction j using Fin.lastCases with
    | last => simpa [G] using hF 0
    | cast j => simpa [G, Fin.castSucc_ne_last, Function.comp_def] using
        (P.contMDiff j.castSucc).comp contMDiff_snd
  · induction j using Fin.lastCases with
    | last =>
      show (if Fin.last n = Fin.last n then F 0 0 else P _) t = _
      rw [if_pos rfl, hF0, hD]
    | cast j =>
      show (if j.castSucc = Fin.last n then F 0 0 else P _) t = _
      rw [if_neg (Fin.castSucc_ne_last j)]
  · induction j using Fin.lastCases with
    | last =>
      show (if Fin.last n = Fin.last n then F 1 0 else P _) t = _
      rw [if_pos rfl, hF1, hD']
    | cast j =>
      show (if j.castSucc = Fin.last n then F 1 0 else P _) t = _
      rw [if_neg (Fin.castSucc_ne_last j), h0]

/-- **Adding a meridian of a component to isotopic links gives isotopic links.** -/
theorem Link.HasMeridian.isotopicB {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {j : Fin n}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} (hK : K.IsotopicB K')
    (h : K.HasMeridian j L) (h' : K'.HasMeridian j L') : L.IsotopicB L' := by
  obtain ⟨hL, T, hT, hm⟩ := h
  obtain ⟨hL', T', hT', hm'⟩ := h'
  have h3 : ∀ _ : Fin n, (0 : ℝ) ≤ 3 := fun _ => by norm_num
  set U := T.squash (fun _ => 3) h3
  set U' := T'.squash (fun _ => 3) h3
  have hU : U.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Tube.squash_preservesOrientation hT _ h3
  have hU' : U'.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Tube.squash_preservesOrientation hT' _ h3
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.toSphere.exists_diffeomorph_family_sphere
  have hψo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1) :=
    Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
  let V : Tube K'.toSphere := (U.mapDiffeo (ψ 1)).copy K'.toSphere fun i t => (hψ1 i t).symm
  have hV : V.PreservesOrientation (Manifold.sphereOrientation 3) := hU.mapDiffeo hψo
  have hmove : L.toSphere.IsotopicB (L.toSphere.mapDiffeo (ψ 1)) :=
    Link.isotopic_of_smoothAmbientIsotopic
      ⟨inferInstance, inferInstance, ψ, hψ, hψ0, funext fun p => rfl⟩
  refine Link.isotopic_of_isotopic_toSphere (hmove.trans
    (Link.isotopicB_of_isotopicOff_last (D := V.meridian j) (D' := U'.meridian j)
      (fun i t => ?_) (fun t => ?_) (fun t => ?_)
      (Tube.isotopicOff_meridian_of_preservesOrientation U' V hU' hV j) fun i => ?_))
  · show stereoInv (L' i.castSucc t) = ψ 1 (stereoInv (L i.castSucc t))
    rw [hL', hL]
    exact (hψ1 i t).symm
  · show ψ 1 (U j (0, Complex.exp (t * Complex.I))) = ψ 1 (stereoInv (L (Fin.last n) t))
    rw [hm, Tube.squash_apply, Tube.radialShrink_three_exp]
  · show U' j (0, Complex.exp (t * Complex.I)) = stereoInv (L' (Fin.last n) t)
    rw [hm', Tube.squash_apply, Tube.radialShrink_three_exp]
  · rintro x ⟨t, rfl⟩
    refine ⟨i, t, ?_⟩
    show stereoInv (K' i t) = ψ 1 (stereoInv (L i.castSucc t))
    rw [hL]
    exact (hψ1 i t).symm

end Knot

end
