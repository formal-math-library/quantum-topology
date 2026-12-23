/-
The coloured bracket and the signature of framed links that are split by a plane.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Skein.SplitThreading
import Canon.Lemmas.WRT.LinkSumUnique

/-!
# Framed links split by a plane

## Main results

* `WRT.colouredSum_split`: the coloured bracket of a link split by a plane is the product of the
  coloured brackets of the two parts.
* `WRT.signature_split`: the signature of its linking matrix is the sum of the two signatures.
-/

open scoped Manifold ContDiff
open Polynomial LaurentPolynomial Diagram

noncomputable section

namespace Knot.FramedLink

/-- The framed link of the components picked by an injection of labels. -/
def sublink {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ} (G : FramedLink F n)
    (f : Fin m ↪ Fin n) : FramedLink F m where
  toLink := G.toLink.sublink f
  framing i := G.framing (f i)
  contDiff_framing' i := G.contDiff_framing' (f i)
  periodic_framing' i := G.periodic_framing' (f i)
  not_tangent' i := G.not_tangent' (f i)

/-- Thin bands of a framed link that avoids a plane stay on the sides of the components. -/
theorem exists_pos_bandOfWidth_mul_pos {n : ℕ} (G : FramedLink (EuclideanSpace ℝ (Fin 3)) n) {c : ℝ}
    (hG : ∀ i t, G.toFun i t 0 ≠ c) : ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w, 0 < w → w ≤ w₀ → ∀ i s t, |t| ≤ 1 →
      0 < (G.toFun i (2 * Real.pi * s) 0 - c) * (G.bandOfWidth w i (s, t) 0 - c) := by
  have h : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ s, ε * (1 + |G.framing i s 0|) ≤ |G.toFun i s 0 - c| :=
    fun i => by
      have h1 := (G.toLink.contDiff i).continuous
      have h2 := (G.contDiff_framing' i).continuous
      have hc : Continuous fun s => |G.toFun i s 0 - c| / (1 + |G.framing i s 0|) :=
        Continuous.div₀ (by fun_prop) (by fun_prop) fun s => by positivity
      have hp : Function.Periodic (fun s => |G.toFun i s 0 - c| / (1 + |G.framing i s 0|))
          (2 * Real.pi) := fun s => by
        simp only [G.toLink.periodic i s, G.periodic_framing' i s]
      obtain ⟨-, ⟨s₀, rfl⟩, hs₀⟩ := (hp.compact_of_continuous Real.two_pi_pos.ne' hc).exists_isLeast
        (Set.range_nonempty _)
      exact ⟨|G.toFun i s₀ 0 - c| / (1 + |G.framing i s₀ 0|),
        div_pos (abs_pos.2 (sub_ne_zero.2 (hG i s₀))) (by positivity),
        fun s => (le_div_iff₀ (by positivity)).1 (hs₀ (Set.mem_range_self s))⟩
  choose ε hε h using h
  obtain ⟨w₀, hw₀, -, hle⟩ := exists_pos_le_forall_le ε hε one_pos
  refine ⟨w₀, hw₀, fun w hw hww i s t ht => ?_⟩
  set a := G.toFun i (2 * Real.pi * s) 0 - c with ha
  set v := G.framing i (2 * Real.pi * s) 0 with hv
  have h1 : w * (1 + |v|) ≤ |a| :=
    (mul_le_mul_of_nonneg_right (hww.trans (hle i)) (by positivity)).trans (h i _)
  have h2 : -(w * |v| * |a|) ≤ w * t * v * a := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hw]
    have := mul_le_mul_of_nonneg_left ht hw.le
    gcongr
    linarith
  have h3 : 0 < |a| := abs_pos.2 (sub_ne_zero.2 (hG i _))
  have h4 : G.bandOfWidth w i (s, t) 0 - c = a + w * t * v := add_sub_right_comm _ _ _
  rw [h4, mul_add, ← abs_mul_abs_self a]
  nlinarith

end Knot.FramedLink

/-- Two curves on different sides of a plane do not link. -/
theorem Knot.linkingIntegral_eq_zero_of_plane {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ ∞ c₁) (h₂ : ContDiff ℝ ∞ c₂) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi)) (h : ∀ s t, c₁ s 0 < 0 ∧ 0 < c₂ t 0) :
    linkingIntegral c₁ c₂ = 0 := by
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => c₁)
    (g₂ := fun u t => (1 - u) • c₂ t + u • c₂ 0) (u := 0) (u' := 1)
    ((h₁.comp contDiff_snd).of_le ENat.LEInfty.out)
    ((((contDiff_const.sub contDiff_fst).smul (h₂.comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_const)).of_le ENat.LEInfty.out) (fun _ => hp₁)
    (fun u t => by simp only [hp₂ t]) fun u hu s t he => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) he
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
      have h3 := mul_nonneg (sub_nonneg.2 hu.2) (h s t).2.le
      have h4 := mul_nonneg hu.1 (h s 0).2.le
      linarith [(h s t).1]
  simpa [linkingIntegral_const_right] using key

namespace WRT

open Skein

variable {R : Type*} [CommRing R] {n n' : ℕ}

/-- The invariant of a framed link with coloured components, on a diagram. -/
private def colouredValue (A : Rˣ) (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin n)
    (φ : Fin n → ℤ) (j : Fin n → ℕ) : R :=
  (∏ i, ((twistFactor A (j i) ^ (φ i - P.linking o (e.symm i) (e.symm i)) : Rˣ) : R)) *
    LinkPoly.multiBracketAt A P fun c => Chebyshev.S R (j (e c))

/-- The value of a framed link with coloured components under a homomorphism of rings. -/
private theorem map_colouredValue {S : Type*} [CommRing S] (g : R →+* S) (A : Rˣ) (P : PD)
    (o : P.Orientation) (e : P.Component ≃ Fin n) (φ : Fin n → ℤ) (j : Fin n → ℕ) :
    g (colouredValue A P o e φ j) = colouredValue (Units.map (g : R →* S) A) P o e φ j := by
  have hμ : ∀ (m : ℕ) (z : ℤ), g ((twistFactor A m ^ z : Rˣ) : R) =
      ((twistFactor (Units.map (g : R →* S) A) m ^ z : Sˣ) : S) := fun m z => by
    change ((Units.map (g : R →* S) (twistFactor A m ^ z) : Sˣ) : S) = _
    have hneg : Units.map (g : R →* S) (-1) = -1 := Units.ext (by simp)
    simp [twistFactor, map_zpow, map_mul, map_pow, hneg]
  simp only [colouredValue, map_mul, map_prod, hμ, LinkPoly.map_multiBracketAt, Chebyshev.map_S]

/-- The coloured bracket as a sum over the colours of the components. -/
private theorem colouredSum_eq_sum (A : Rˣ) (s : Finset ℕ) {P : PD} (o : P.Orientation)
    {f : P.Component → ℤ} {e : P.Component ≃ Fin n} {φ : Fin n → ℤ} (hf : ∀ c, f c = φ (e c)) :
    colouredSum A s P o f = ∑ j ∈ Fintype.piFinset fun _ : Fin n => s,
      (∏ i, (Chebyshev.S R (j i)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))) *
        colouredValue A P o e φ j := by
  classical
  unfold colouredSum twistedColor colouredValue
  rw [LinkPoly.multiBracketAt_sum_C_mul]
  refine Finset.sum_equiv (Equiv.arrowCongr e (Equiv.refl ℕ)) (fun j => ?_) fun j _ => ?_
  · simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply]
    exact ⟨fun hj i => hj _, fun hj c => by simpa using hj (e c)⟩
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id,
    Equiv.symm_apply_apply]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv e _ _ fun c => by simp only [hf, Equiv.symm_apply_apply]

/-- A framed link of `ℝ³` on the link `K` with self-linking numbers `φ`. -/
private def IsFramedBy (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (φ : Fin n → ℤ)
    (G : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  G.toLink = K ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i,
    Knot.linkingIntegral (G.toFun i) (G.pushoff i ε) = 4 * Real.pi * φ i

/-- On a framed diagram the values of a link are the brackets of its threads. -/
private theorem exists_colouredValue_eq {A₀ : ℤ[T;T⁻¹]ˣ} (hA₀ : A₀ = (isUnit_T (R := ℤ) 1).unit)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {φ : Fin n → ℤ} {P : PD}
    {o : P.Orientation} {f : P.Component → ℤ} (h : P.IsFramedDiagramOfSphere o f ⟨K.toSphere, φ⟩) :
    ∃ e : P.Component ≃ Fin n, (∀ c, f c = φ (e c)) ∧ (∃ G, IsFramedBy K φ G) ∧
      ∀ G w, IsFramedBy K φ G → 0 < w → IsBandFamily (𝓡 3) (G.bandOfWidth w) → ∀ j : Fin n → ℕ,
        SkeinModule.bracket A₀ (threadFamily (Manifold.Orientation.euclidean 3) A₀
            (fun i => Chebyshev.S ℤ[T;T⁻¹] (j i)) (G.bandOfWidth w)) =
          colouredValue A₀ P o e φ j := by
  obtain ⟨K', D, comp, par, e, hK, hD, hM, he, hf⟩ := h
  have hiso : K.IsotopicB K' := Knot.Link.isotopic_of_isotopic_toSphere hK
  obtain ⟨G₀, rfl, ⟨ε₁, hε₁, h1⟩, w₀, hw₀, hb₀, hbr⟩ :=
    exists_framedLink_of_framedDiagram (L := ⟨K.toSphere, φ⟩) hA₀ hM he hD
  refine ⟨e, hf, ?_, ?_⟩
  · obtain ⟨G, hG, hGG⟩ := G₀.exists_isotopic_of_link_isotopic hiso.symm
    obtain ⟨ε₂, hε₂, h2⟩ := hGG.exists_pos_forall_linkingIntegral_pushoff_eq
    exact ⟨G, hG, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => by
      rw [← h2 ε hε (hle.trans (min_le_right _ _)), h1 ε hε (hle.trans (min_le_left _ _))]⟩
  · rintro G w ⟨rfl, ε₂, hε₂, h2⟩ hw hb j
    have hGG : G.IsotopicB G₀ := Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq
      hiso ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => by
        rw [h1 ε hε (hle.trans (min_le_left _ _)), h2 ε hε (hle.trans (min_le_right _ _))]⟩
    rw [hGG.thread_bandOfWidth_eq _ A₀ hw hw₀ hb hb₀, hbr, colouredValue, Units.coe_prod]

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + n')}
  {φ : Fin (n + n') → ℤ} {D D₁ D₂ : PD} {o : D.Orientation} {o₁ : D₁.Orientation}
  {o₂ : D₂.Orientation} {f : D.Component → ℤ} {f₁ : D₁.Component → ℤ} {f₂ : D₂.Component → ℤ}

/-- The coloured value of a link split by a plane is the product of the values of the parts. -/
private theorem exists_colouredValue_split (A : Rˣ)
    (hK : ∀ i j s t, K (Fin.castAdd n' i) s 0 < 0 ∧ 0 < K (Fin.natAdd n j) t 0)
    (h : D.IsFramedDiagramOfSphere o f ⟨K.toSphere, φ⟩)
    (h₁ : D₁.IsFramedDiagramOfSphere o₁ f₁ ⟨(K.sublink (Fin.castAddEmb n')).toSphere,
      fun i => φ (Fin.castAdd n' i)⟩)
    (h₂ : D₂.IsFramedDiagramOfSphere o₂ f₂ ⟨(K.sublink (Fin.natAddEmb n)).toSphere,
      fun j => φ (Fin.natAdd n j)⟩) :
    ∃ (e : D.Component ≃ Fin (n + n')) (e₁ : D₁.Component ≃ Fin n) (e₂ : D₂.Component ≃ Fin n'),
      (∀ c, f c = φ (e c)) ∧ (∀ c, f₁ c = φ (Fin.castAdd n' (e₁ c))) ∧
      (∀ c, f₂ c = φ (Fin.natAdd n (e₂ c))) ∧ ∀ j, colouredValue A D o e φ j =
        colouredValue A D₁ o₁ e₁ (fun i => φ (Fin.castAdd n' i)) (fun i => j (Fin.castAdd n' i)) *
        colouredValue A D₂ o₂ e₂ (fun i => φ (Fin.natAdd n i)) fun i => j (Fin.natAdd n i) := by
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℤ[T;T⁻¹]ˣ, A₀ = (isUnit_T (R := ℤ) 1).unit := ⟨_, rfl⟩
  obtain ⟨e, he, ⟨G, hG⟩, hv⟩ := exists_colouredValue_eq hA₀ h
  obtain ⟨e₁, he₁, -, hv₁⟩ := exists_colouredValue_eq hA₀ h₁
  obtain ⟨e₂, he₂, -, hv₂⟩ := exists_colouredValue_eq hA₀ h₂
  refine ⟨e, e₁, e₂, he, he₁, he₂, fun j => ?_⟩
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, (∀ i s, K (Fin.castAdd n' i) s 0 < c) ∧
      ∀ j t, c < K (Fin.natAdd n j) t 0 := by
    obtain ⟨R, -, hR⟩ := K.exists_forall_norm_le
    have hR' : ∀ i t, |K i t 0| ≤ R := fun i t => (PiLp.norm_apply_le (K i t) 0).trans (hR i t)
    rcases isEmpty_or_nonempty (Fin n') with h0 | ⟨⟨j₀⟩⟩
    · exact ⟨R + 1, fun i s => by linarith [(abs_le.1 (hR' (Fin.castAdd n' i) s)).2],
        fun j => isEmptyElim j⟩
    rcases isEmpty_or_nonempty (Fin n) with h0 | ⟨⟨i₀⟩⟩
    · exact ⟨-R - 1, fun i => isEmptyElim i,
        fun j t => by linarith [(abs_le.1 (hR' (Fin.natAdd n j) t)).1]⟩
    exact ⟨0, fun i s => (hK i j₀ s 0).1, fun j t => (hK i₀ j 0 t).2⟩
  obtain ⟨rfl, ε₀, hε₀, hε⟩ := hG
  have hne : ∀ k t, G.toFun k t 0 ≠ c := fun k t => by
    induction k using Fin.addCases with
    | left i => exact (hc i t).ne
    | right j => exact (hc' j t).ne'
  obtain ⟨w₁, hw₁, hside⟩ := G.exists_pos_bandOfWidth_mul_pos hne
  obtain ⟨w₂, hw₂, hfam⟩ := G.exists_pos_isBandFamily
  obtain ⟨w₃, hw₃, hfam₁⟩ := (G.sublink (Fin.castAddEmb n')).exists_pos_isBandFamily
  obtain ⟨w₄, hw₄, hfam₂⟩ := (G.sublink (Fin.natAddEmb n)).exists_pos_isBandFamily
  set w := min (min w₁ w₂) (min w₃ w₄) with hw
  have hw0 : 0 < w := lt_min (lt_min hw₁ hw₂) (lt_min hw₃ hw₄)
  have hb₁ := hfam₁ w hw0 ((min_le_right _ _).trans (min_le_left _ _))
  have hb₂ := hfam₂ w hw0 ((min_le_right _ _).trans (min_le_right _ _))
  have hap : G.bandOfWidth w = Fin.append ((G.sublink (Fin.castAddEmb n')).bandOfWidth w)
      ((G.sublink (Fin.natAddEmb n)).bandOfWidth w) := funext fun k => by
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right j => rw [Fin.append_right]; rfl
  have key : ∀ j : Fin (n + n') → ℕ, colouredValue A₀ D o e φ j =
      colouredValue A₀ D₁ o₁ e₁ (fun i => φ (Fin.castAdd n' i)) (fun i => j (Fin.castAdd n' i)) *
      colouredValue A₀ D₂ o₂ e₂ (fun i => φ (Fin.natAdd n i)) fun i => j (Fin.natAdd n i) := by
    intro j
    have hj : (fun i => Chebyshev.S ℤ[T;T⁻¹] (j i)) =
        Fin.append (fun i => Chebyshev.S ℤ[T;T⁻¹] (j (Fin.castAdd n' i)))
          fun i => Chebyshev.S ℤ[T;T⁻¹] (j (Fin.natAdd n i)) := funext fun k => by
      induction k using Fin.addCases with
      | left i => rw [Fin.append_left]
      | right j => rw [Fin.append_right]
    rw [← hv G w ⟨rfl, ε₀, hε₀, hε⟩ hw0 (hfam w hw0 ((min_le_left _ _).trans (min_le_right _ _))),
      ← hv₁ (G.sublink (Fin.castAddEmb n')) w
        ⟨rfl, ε₀, hε₀, fun ε h0 hle i => hε ε h0 hle _⟩ hw0 hb₁,
      ← hv₂ (G.sublink (Fin.natAddEmb n)) w
        ⟨rfl, ε₀, hε₀, fun ε h0 hle i => hε ε h0 hle _⟩ hw0 hb₂,
      hj, hap]
    refine bracket_threadFamily_append A₀ hb₁ hb₂ (u := EuclideanSpace.single 0 1) (by simp)
      (a := c) ?_ ?_ _ _
    · rintro _ ⟨i, s, t, ht, rfl⟩
      have h3 := hside w hw0 ((min_le_left _ _).trans (min_le_left _ _)) (Fin.castAdd n' i) s t ht
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      exact sub_neg.1 ((neg_iff_neg_of_mul_pos h3).1 (sub_neg.2 (hc i _)))
    · rintro _ ⟨i, s, t, ht, rfl⟩
      have h3 := hside w hw0 ((min_le_left _ _).trans (min_le_left _ _)) (Fin.natAdd n i) s t ht
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      exact sub_pos.1 ((pos_iff_pos_of_mul_pos h3).1 (sub_pos.2 (hc' i _)))
  set g : ℤ[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) A with hg
  have hA : Units.map (g : ℤ[T;T⁻¹] →* R) A₀ = A := by
    rw [hA₀]
    refine Units.ext ?_
    rw [Units.coe_map, IsUnit.unit_spec]
    simp [hg]
  have h3 := congrArg g (key j)
  rwa [map_mul, map_colouredValue, map_colouredValue, map_colouredValue, hA] at h3

/-- **The coloured bracket of a framed link split by a plane** is the product of the coloured
brackets of the two parts. -/
theorem colouredSum_split (A : Rˣ) (s : Finset ℕ)
    (hK : ∀ i j s t, K (Fin.castAdd n' i) s 0 < 0 ∧ 0 < K (Fin.natAdd n j) t 0)
    (h : D.IsFramedDiagramOfSphere o f ⟨K.toSphere, φ⟩)
    (h₁ : D₁.IsFramedDiagramOfSphere o₁ f₁ ⟨(K.sublink (Fin.castAddEmb n')).toSphere,
      fun i => φ (Fin.castAdd n' i)⟩)
    (h₂ : D₂.IsFramedDiagramOfSphere o₂ f₂ ⟨(K.sublink (Fin.natAddEmb n)).toSphere,
      fun j => φ (Fin.natAdd n j)⟩) :
    colouredSum A s D o f = colouredSum A s D₁ o₁ f₁ * colouredSum A s D₂ o₂ f₂ := by
  obtain ⟨e, e₁, e₂, he, he₁, he₂, hv⟩ := exists_colouredValue_split A hK h h₁ h₂
  rw [colouredSum_eq_sum A s o he,
    colouredSum_eq_sum A s o₁ (φ := fun i => φ (Fin.castAdd n' i)) he₁,
    colouredSum_eq_sum A s o₂ (φ := fun i => φ (Fin.natAdd n i)) he₂,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_equiv (Fin.appendEquiv n n').symm (fun j => ?_) fun j _ => ?_
  · simp [Fin.forall_fin_add]
  · rw [hv, Fin.prod_univ_add]
    exact mul_mul_mul_comm _ _ _ _

/-- The linking matrix of a framed diagram. -/
private theorem exists_framedLinkingMatrix_eq {N : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) N} {φ : Fin N → ℤ}
    (h : D.IsFramedDiagramOfSphere o f ⟨K.toSphere, φ⟩) : ∃ e : D.Component ≃ Fin N, ∀ a b,
      framedLinkingMatrix D o f a b =
        if e a = e b then φ (e a) else K.linkingNumber (e a) (e b) := by
  obtain ⟨K', E, comp, par, e, hK, hE, hM, he, hf⟩ := h
  refine ⟨e, fun a b => ?_⟩
  by_cases hab : a = b
  · simp [framedLinkingMatrix, hab, hf]
  · rw [if_neg (e.injective.ne hab), (Knot.Link.isotopic_of_isotopic_toSphere hK).linkingNumber_eq,
      ← hM.linking_eq hE e he hab]
    simp [framedLinkingMatrix, hab]

/-- **The signature of a framed link split by a plane** is the sum of the signatures of the two
parts. -/
theorem signature_split
    (hK : ∀ i j s t, K (Fin.castAdd n' i) s 0 < 0 ∧ 0 < K (Fin.natAdd n j) t 0)
    (h : D.IsFramedDiagramOfSphere o f ⟨K.toSphere, φ⟩)
    (h₁ : D₁.IsFramedDiagramOfSphere o₁ f₁ ⟨(K.sublink (Fin.castAddEmb n')).toSphere,
      fun i => φ (Fin.castAdd n' i)⟩)
    (h₂ : D₂.IsFramedDiagramOfSphere o₂ f₂ ⟨(K.sublink (Fin.natAddEmb n)).toSphere,
      fun j => φ (Fin.natAdd n j)⟩) :
    ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature =
      ((framedLinkingMatrix D₁ o₁ f₁).map (Int.cast : ℤ → ℝ)).signature +
        ((framedLinkingMatrix D₂ o₂ f₂).map (Int.cast : ℤ → ℝ)).signature := by
  classical
  obtain ⟨e, he⟩ := exists_framedLinkingMatrix_eq h
  obtain ⟨e₁, he₁⟩ := exists_framedLinkingMatrix_eq h₁
  obtain ⟨e₂, he₂⟩ := exists_framedLinkingMatrix_eq h₂
  have hl : ∀ i j, K.linkingNumber (Fin.castAdd n' i) (Fin.natAdd n j) = 0 := fun i j =>
    K.linkingNumber_eq_zero_of_linkingIntegral_eq_zero
      (Knot.linkingIntegral_eq_zero_of_plane (K.contDiff _) (K.contDiff _) (K.periodic _)
        (K.periodic _) (hK i j))
  have hne : ∀ (i : Fin n) (j : Fin n'), Fin.castAdd n' i ≠ Fin.natAdd n j := fun i j h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  set σ : D₁.Component ⊕ D₂.Component ≃ D.Component :=
    (e₁.sumCongr e₂).trans (finSumFinEquiv.trans e.symm) with hσ
  have hM : ∀ a b, Matrix.fromBlocks (framedLinkingMatrix D₁ o₁ f₁) 0 0
      (framedLinkingMatrix D₂ o₂ f₂) a b = framedLinkingMatrix D o f (σ a) (σ b) := by
    rintro (a | a) (b | b)
    · simp [he, he₁, hσ, Knot.Link.linkingNumber_sublink]
    · simp [he, hσ, hl, hne]
    · simp [he, hσ, K.linkingNumber_symm (Fin.natAdd n _), hl, (hne _ _).symm]
    · simp [he, he₂, hσ, Knot.Link.linkingNumber_sublink]
  unfold Matrix.signature
  rw [← Matrix.posInertia_map_intCast_eq_of_equiv σ _ _ hM,
    ← Matrix.negInertia_map_intCast_eq_of_equiv σ _ _ hM, Matrix.fromBlocks_map,
    Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero,
    Matrix.posInertia_fromBlocks_zero, Matrix.negInertia_fromBlocks_zero]
  push_cast
  ring

end WRT
