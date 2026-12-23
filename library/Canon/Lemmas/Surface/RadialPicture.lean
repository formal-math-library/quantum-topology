/-
Pictures of elementary moves carried by radial curves, and generic immersions of a disjoint union.
-/
import Canon.Lemmas.Manifold.LineImmersions
import Canon.Lemmas.Surface.RadialCurve

/-!
# Pictures drawn by radial curves

* `ClosedCurve.generic_sumElim`: two immersions in general position, the first injective, which
  meet transversally and have no triple point give such an immersion of the disjoint union.
* `ClosedCurve.radialPicture`: the arcs of radial curves over intervals `|q| ≤ a k` of the
  parameter of `ClosedCurve.sidePoint`, read in a disc `ClosedCurve.radialDisc c R`.
* `ClosedCurve.exists_disc_of_radial`: two such families of arcs, with common ends on the unit
  circle, show that the curves which carry them differ only inside an embedded disc.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace ClosedCurve

/-! ### Disjoint unions -/

section Sum

variable {A B : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {f : A → S} {g : B → S}

/-- Two immersions in general position, the first injective, which meet transversally and such
that no point of the first curve lies over a double point of the second, give such an immersion
of the disjoint union. -/
theorem generic_sumElim
    (hf : ContMDiff (𝓡 1) (𝓡 2) ∞ f ∧ (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) f x)) ∧
    (∀ x y, x ≠ y → f x = f y →
    LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) f x).toLinearMap ⊔
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) f y).toLinearMap = ⊤) ∧
    ∀ p, (f ⁻¹' {p}).encard ≤ 2)
    (hg : ContMDiff (𝓡 1) (𝓡 2) ∞ g ∧ (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) g x)) ∧
    (∀ x y, x ≠ y → g x = g y →
    LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) g x).toLinearMap ⊔
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) g y).toLinearMap = ⊤) ∧
    ∀ p, (g ⁻¹' {p}).encard ≤ 2)
    (hfi : Function.Injective f) (hcount : ∀ x y y', f x = g y → f x = g y' → y = y')
    (htr : ∀ x y, f x = g y →
    LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) f x).toLinearMap ⊔
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) g y).toLinearMap = ⊤) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (Sum.elim f g) ∧ (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) (Sum.elim f g) x)) ∧
    (∀ x y, x ≠ y → (Sum.elim f g) x = (Sum.elim f g) y →
    LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) (Sum.elim f g) x).toLinearMap ⊔
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) (Sum.elim f g) y).toLinearMap = ⊤) ∧
    ∀ p, ((Sum.elim f g) ⁻¹' {p}).encard ≤ 2 := by
  have hl := Manifold.mfderiv_sumElimLine_inl hf.1 hg.1
  have hr := Manifold.mfderiv_sumElimLine_inr hf.1 hg.1
  refine ⟨hf.1.sumElim hg.1, ?_, ?_, fun p => ?_⟩
  · rintro (x | y)
    · intro v w h
      exact hf.2.1 x
        ((DFunLike.congr_fun (hl x) v).symm.trans (h.trans (DFunLike.congr_fun (hl x) w)))
    · intro v w h
      exact hg.2.1 y
        ((DFunLike.congr_fun (hr y) v).symm.trans (h.trans (DFunLike.congr_fun (hr y) w)))
  · rintro (x | y) (x' | y') hne h
    · exact absurd (congrArg Sum.inl (hfi h)) hne
    · rw [hl x, hr y']
      exact htr x y' h
    · rw [hr y, hl x', sup_comm]
      exact htr x' y h.symm
    · rw [hr y, hr y']
      exact hg.2.2.1 y y' (fun h' => hne (congrArg Sum.inr h')) h
  · rw [encard_preimage_sumElim]
    rcases eq_empty_or_nonempty (f ⁻¹' {p}) with he | ⟨x, hx⟩
    · rw [he, encard_empty, zero_add]
      exact hg.2.2.2 p
    · have h1 : (f ⁻¹' {p}).encard ≤ 1 :=
        encard_le_one_iff.2 fun a b ha hb => hfi (ha.trans hb.symm)
      have h2 : (g ⁻¹' {p}).encard ≤ 1 := encard_le_one_iff.2 fun a b ha hb =>
        hcount x a b (hx.trans ha.symm) (hx.trans hb.symm)
      exact (add_le_add h1 h2).trans (by norm_num)

end Sum

/-- A radial curve is an immersion in general position. -/
theorem generic_radialCurve {L : ℂ → ℝ} (hL : ContDiff ℝ ∞ L) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (radialCurve L hL) ∧ (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) (radialCurve L hL) x)) ∧
    (∀ x y, x ≠ y → (radialCurve L hL) x = (radialCurve L hL) y →
    LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) (radialCurve L hL) x).toLinearMap ⊔
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) (radialCurve L hL) y).toLinearMap = ⊤) ∧
    ∀ p, ((radialCurve L hL) ⁻¹' {p}).encard ≤ 2 :=
  ⟨(radialCurve L hL).contMDiff, injective_mfderiv_radialCurve hL,
    fun _ _ hxy h => absurd (injective_radialCurve hL h) hxy,
    fun _ => (encard_le_one_iff.2 fun _ _ ha hb =>
      injective_radialCurve hL (ha.trans hb.symm)).trans (by norm_num)⟩

/-! ### Pictures -/

variable {j : ℕ}

/-- The picture, in the coordinates of `radialDisc c R`, of the radial curves of the functions
`L k` over the intervals `|q| ≤ a k`. -/
def radialPicture (c R : ℝ) (L : Fin j → ℂ → ℝ) (a : Fin j → ℝ) :
    Fin j → ℝ → EuclideanSpace ℝ (Fin 2) := fun k t =>
  planeEquiv ⟨a k * (2 * t - 1) / R, (L k (sidePoint (a k * (2 * t - 1))) - c) / R⟩

variable {c R : ℝ} {L : Fin j → ℂ → ℝ} {a : Fin j → ℝ}

/-- The disc map carries the arcs of a radial picture onto the radial curves. -/
theorem radialDisc_radialPicture (hR : R ≠ 0) (hL : ∀ k, ContDiff ℝ ∞ (L k)) (k : Fin j)
    (t : ℝ) :
    radialDisc c R (radialPicture c R L a k t) =
      radialCurve (L k) (hL k) (sidePoint (a k * (2 * t - 1))) := by
  rw [radialDisc, radialPicture, planeEquiv_apply_zero, planeEquiv_apply_one, radialCurve_apply]
  simp only [mul_div_cancel₀ _ hR, add_sub_cancel]

/-- The arcs of a radial picture are continuous. -/
theorem continuous_radialPicture (hL : ∀ k, ContDiff ℝ ∞ (L k)) (k : Fin j) :
    Continuous (radialPicture c R L a k) := by
  have h1 : Continuous fun t : ℝ => a k * (2 * t - 1) := by fun_prop
  have h2 : Continuous fun t : ℝ => L k (sidePoint (a k * (2 * t - 1))) :=
    (hL k).continuous.comp
      (continuous_subtype_val.comp (contMDiff_sidePoint.continuous.comp h1))
  exact planeEquiv.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
    ((h1.div_const R).prodMk ((h2.sub continuous_const).div_const R)))

/-- The square of the norm of a point of a radial picture. -/
theorem norm_sq_radialPicture (k : Fin j) (t : ℝ) :
    ‖radialPicture c R L a k t‖ ^ 2 =
      ((a k * (2 * t - 1)) ^ 2 + (L k (sidePoint (a k * (2 * t - 1))) - c) ^ 2) / R ^ 2 := by
  rw [radialPicture, norm_planeEquiv, Complex.sq_norm, Complex.normSq_mk]
  ring

/-- The parameters of two arcs of a radial picture at which they cross. -/
theorem mem_crossings_radialPicture (hR : R ≠ 0) (k l : Fin j) (s t : ℝ) :
    (s, t) ∈ {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      radialPicture c R L a k st.1 = radialPicture c R L a l st.2 ∧ (k = l → st.1 ≠ st.2)} ↔
      s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧ a k * (2 * s - 1) = a l * (2 * t - 1) ∧
        L k (sidePoint (a k * (2 * s - 1))) = L l (sidePoint (a k * (2 * s - 1))) ∧
        (k = l → s ≠ t) := by
  simp only [mem_ofPred_eq, radialPicture, planeEquiv.injective.eq_iff, Complex.ext_iff,
    div_left_inj' hR, sub_left_inj]
  constructor
  · rintro ⟨hs, ht, ⟨h1, h2⟩, h3⟩
    exact ⟨hs, ht, h1, by rw [h2, h1], h3⟩
  · rintro ⟨hs, ht, h1, h2, h3⟩
    exact ⟨hs, ht, ⟨h1, by rw [h2, h1]⟩, h3⟩

/-- No arc of a radial picture crosses itself. -/
theorem crossings_radialPicture_self (hR : R ≠ 0) (ha : ∀ k, 0 < a k) (k : Fin j) :
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      radialPicture c R L a k st.1 = radialPicture c R L a k st.2 ∧ (k = k → st.1 ≠ st.2)} = ∅ := by
  ext ⟨s, t⟩
  rw [mem_crossings_radialPicture hR, mem_empty_iff_false, iff_false]
  rintro ⟨-, -, h, -, hne⟩
  exact hne rfl (by linarith [mul_left_cancel₀ (ha k).ne' h])

/-- The values `q` at which the arcs `k` and `l` of a radial picture meet. -/
def meets (L : Fin j → ℂ → ℝ) (a : Fin j → ℝ) (k l : Fin j) : Set ℝ :=
  {q | |q| ≤ a k ∧ |q| ≤ a l ∧ L k (sidePoint q) = L l (sidePoint q)}

/-- The crossings of two arcs of a radial picture, in terms of the values at which they meet. -/
theorem crossings_radialPicture (hR : R ≠ 0) (ha : ∀ k, 0 < a k) {k l : Fin j} (hkl : k ≠ l) :
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      radialPicture c R L a k st.1 = radialPicture c R L a l st.2 ∧ (k = l → st.1 ≠ st.2)} =
      (fun q => ((q / a k + 1) / 2, (q / a l + 1) / 2)) '' meets L a k l := by
  ext ⟨s, t⟩
  rw [mem_crossings_radialPicture hR, mem_image]
  have hk := ha k
  have hl := ha l
  constructor
  · rintro ⟨hs, ht, h1, h2, -⟩
    refine ⟨a k * (2 * s - 1), ⟨?_, ?_, h2⟩, ?_⟩
    · rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
    · rw [h1, abs_le]; constructor <;> nlinarith [ht.1, ht.2]
    · refine Prod.ext ?_ ?_
      · dsimp only; field_simp; ring
      · dsimp only; rw [h1]; field_simp; ring
  · rintro ⟨q, ⟨h1, h2, h3⟩, hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    rw [abs_le] at h1 h2
    have e1 : a k * (2 * ((q / a k + 1) / 2) - 1) = q := by field_simp; ring
    have e2 : a l * (2 * ((q / a l + 1) / 2) - 1) = q := by field_simp; ring
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, e1.trans e2.symm, by rw [e1]; exact h3, fun h => absurd h hkl⟩
    all_goals nlinarith

/-- Two arcs of a radial picture cross as often as there are values at which they meet. -/
theorem ncard_crossings_radialPicture (hR : R ≠ 0) (ha : ∀ k, 0 < a k) {k l : Fin j}
    (hkl : k ≠ l) :
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      radialPicture c R L a k st.1 = radialPicture c R L a l st.2 ∧ (k = l → st.1 ≠ st.2)}.ncard = (meets L a k l).ncard := by
  rw [crossings_radialPicture hR ha hkl]
  refine ncard_image_of_injective _ fun p q h => ?_
  have := congrArg Prod.fst h
  dsimp only at this
  field_simp [(ha k).ne'] at this
  linarith

/-! ### Moves -/

/-- When two families of radial arcs have common ends on the unit circle and stand in a relation
`P`, the curves which carry them on the components `ι k` differ only inside an embedded disc, in
which they are two pictures related by `P`. -/
theorem exists_disc_of_radial {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] {f g : M → EuclideanSpace ℝ (Fin 2)}
    {Lf Lg : Fin j → ℂ → ℝ} {a : Fin j → ℝ} {c R : ℝ} (hR : 0 < R) (ha : ∀ k, 0 < a k)
    (hLf : ∀ k, ContDiff ℝ ∞ (Lf k)) (hLg : ∀ k, ContDiff ℝ ∞ (Lg k))
    (ι : Fin j → Circle → M) (hι : ∀ k, ContMDiff (𝓡 1) (𝓡 1) ∞ (ι k))
    (hinj : ∀ k l z w, ι k z = ι l w → k = l ∧ z = w)
    (hfι : ∀ k z, f (ι k z) = radialCurve (Lf k) (hLf k) z)
    (hgι : ∀ k z, g (ι k z) = radialCurve (Lg k) (hLg k) z)
    (hoff : ∀ x, f x ≠ g x → ∃ k q, |q| ≤ a k ∧ ι k (sidePoint q) = x)
    (hend : ∀ k q, |q| = a k → Lf k (sidePoint q) = Lg k (sidePoint q) ∧
      q ^ 2 + (Lf k (sidePoint q) - c) ^ 2 = R ^ 2)
    (hin : ∀ k q, |q| < a k → q ^ 2 + (Lf k (sidePoint q) - c) ^ 2 < R ^ 2 ∧
      q ^ 2 + (Lg k (sidePoint q) - c) ^ 2 < R ^ 2)
    {P : (Fin j → ℝ → EuclideanSpace ℝ (Fin 2)) → (Fin j → ℝ → EuclideanSpace ℝ (Fin 2)) → Prop}
    (hP : P (radialPicture c R Lf a) (radialPicture c R Lg a)) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (e : Fin j → ℝ → M)
      (b b' : Fin j → ℝ → EuclideanSpace ℝ (Fin 2)),
      ContMDiff (𝓡 2) (𝓡 2) ∞ φ ∧ (∀ u, Function.Injective (mfderiv (𝓡 2) (𝓡 2) φ u)) ∧
      Function.Injective φ ∧ (∀ k, ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (e k)) ∧
      Set.InjOn (fun kt : Fin j × ℝ => e kt.1 kt.2) (Set.univ ×ˢ Set.Icc 0 1) ∧
      (∀ x, (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, e k t ≠ x) → f x = g x) ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, f (e k t) = φ (b k t) ∧ g (e k t) = φ (b' k t)) ∧
      (∀ k, Continuous (b k) ∧ Continuous (b' k) ∧ b k 0 = b' k 0 ∧ b k 1 = b' k 1 ∧
        b k 0 ∈ Metric.sphere 0 1 ∧ b k 1 ∈ Metric.sphere 0 1 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, b k t ∈ Metric.ball 0 1 ∧ b' k t ∈ Metric.ball 0 1) ∧
      P b b' := by
  refine ⟨radialDisc c R, fun k t => ι k (sidePoint (a k * (2 * t - 1))),
    radialPicture c R Lf a, radialPicture c R Lg a, contMDiff_radialDisc c R,
    injective_mfderiv_radialDisc hR.ne', injective_radialDisc hR.ne', fun k => ?_, ?_,
    fun x hx => ?_, fun k t _ => ⟨?_, ?_⟩, fun k => ?_, hP⟩
  · exact (hι k).comp (contMDiff_sidePoint.comp
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff)
  · rintro ⟨k, s⟩ - ⟨l, t⟩ - h
    obtain ⟨rfl, h'⟩ := hinj k l _ _ h
    have := mul_left_cancel₀ (ha k).ne' (injective_sidePoint h')
    exact Prod.ext rfl (by linarith)
  · by_contra hne
    obtain ⟨k, q, hq, rfl⟩ := hoff x hne
    have hk := ha k
    rw [abs_le] at hq
    have e : a k * (2 * ((q / a k + 1) / 2) - 1) = q := by field_simp; ring
    refine hx k ((q / a k + 1) / 2) ⟨?_, ?_⟩ (by dsimp only; rw [e])
    · nlinarith
    · nlinarith
  · rw [hfι, radialDisc_radialPicture hR.ne' hLf]
  · rw [hgι, radialDisc_radialPicture hR.ne' hLg]
  · have hk := ha k
    have h0 : |a k * (2 * (0 : ℝ) - 1)| = a k := by
      rw [show a k * (2 * (0 : ℝ) - 1) = -a k by ring, abs_neg, abs_of_pos hk]
    have h1 : |a k * (2 * (1 : ℝ) - 1)| = a k := by
      rw [show a k * (2 * (1 : ℝ) - 1) = a k by ring, abs_of_pos hk]
    have hsph : ∀ t, |a k * (2 * t - 1)| = a k →
        radialPicture c R Lf a k t ∈ Metric.sphere 0 1 := fun t ht => by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        norm_sq_radialPicture, (hend k _ ht).2, one_pow, div_self (pow_ne_zero 2 hR.ne')]
    refine ⟨continuous_radialPicture hLf k, continuous_radialPicture hLg k, ?_, ?_,
      hsph 0 h0, hsph 1 h1, fun t ht => ?_⟩
    · rw [radialPicture, radialPicture, (hend k _ h0).1]
    · rw [radialPicture, radialPicture, (hend k _ h1).1]
    · have ht' : |a k * (2 * t - 1)| < a k := by
        rw [abs_lt]; constructor <;> nlinarith [ht.1, ht.2]
      simp only [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_radialPicture,
        div_lt_one (pow_pos hR 2)]
      exact hin k _ ht'

end ClosedCurve
