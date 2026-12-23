/-
Threading along vertical bands in a skein algebra, and the half-turn of the twice-punctured disc.
-/
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Canon.Lemmas.Skein.VerticalPower
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Skein.TwicePuncturedDisc.Loops
import Canon.Skein.TwicePuncturedDisc.Orientation
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Threading along vertical bands, and the half-turn of the twice-punctured disc

In the skein algebra of a surface `F`, threading a polynomial along a vertical band of constant
height over a simple closed curve is evaluating the polynomial at the class of the curve, and
threadings along bands that lie over disjoint parts of the surface commute.

The half-turn `p ↦ -p` of the plane preserves the interior of the twice-punctured disc
`Skein.twicePuncturedDisc` and its orientation, and so induces an automorphism of the skein
algebra of the twice-punctured disc.

## Main results

* `Skein.thread_verticalBand_const`: threading along a vertical band of constant height.
* `Skein.commute_thread_of_fst_ne`: threadings over disjoint parts of the surface commute.
* `Skein.SkeinModule.map_prodMap_id_thread_of_reparam`: the homomorphism induced by an embedding
  of surfaces sends a threading to the threading along the image bands.
* `Skein.TwicePuncturedDisc.halfTurn`: the half-turn of the interior of the twice-punctured disc,
  a diffeomorphism; `Skein.TwicePuncturedDisc.preserves_halfTurn`: it preserves the orientation.
* `Skein.TwicePuncturedDisc.thread_toDisc_planeCurve`: threading along the vertical band over a
  simple closed plane curve in the interior of the twice-punctured disc.
-/

open scoped Manifold ContDiff
open Set Polynomial TopologicalSpace

noncomputable section

namespace Skein

section Thread

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- In the skein algebra of a surface, threading a polynomial along the vertical band of constant
height `m` and half-height `r > 0` over a simple closed curve is evaluating the polynomial at
the class of the curve. -/
theorem thread_verticalBand_const (o : Manifold.Orientation I F) {R : Type*} [CommRing R]
    (A : Rˣ) {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Function.Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) (m : ℝ) {r : ℝ} (hr : 0 < r) (p : R[X]) :
    threadFamily (thickenedOrientation o) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand γ (fun _ => m) r) =
      aeval (curveClass o R A (range γ)) p := by
  have hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => verticalBand γ (fun _ => m) r :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => m) (r := fun _ => r)
      (fun _ => hr) (fun _ => hγ) (fun _ => hγp) (fun _ => himm) (fun _ => hinj)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hint)
  obtain ⟨-, hK⟩ := isBandFamily_verticalBand_standard hγ hγp himm hinj hint
  have hK' : ((FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (range γ ×ˢ Icc (-1 : ℝ) 1) :
      FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) = range γ ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hK, bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos, iUnion_const,
      zero_sub, zero_add]
  have hpow : ∀ k : ℕ, SkeinModule.mk (thickenedOrientation o) R A
      (cable (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ (fun _ => m) r) fun _ => k) =
      curveClass o R A (range γ) ^ k := by
    intro k
    have hlo : ∀ j : ℕ, stripCentre k j - stripWidth k = -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) := by
      intro j
      unfold stripCentre stripWidth
      ring
    have hup : ∀ j : ℕ,
        stripCentre k j + stripWidth k = -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1) := by
      intro j
      unfold stripCentre stripWidth
      ring
    rw [curveClass_of_forall_isInteriorPoint o R A (by rintro _ ⟨t, rfl⟩; exact hint t)]
    refine mk_prod_iUnion_Icc_eq_pow o R A hγ hγp himm hinj hint (by norm_num : (-1 : ℝ) < 1)
      hK' k (fun j => m + r * (stripCentre k j - stripWidth k))
      (fun j => m + r * (stripCentre k j + stripWidth k)) ?_ ?_ _
      (coe_cable_verticalBand_knot hr hb k)
    · intro j hj
      have h1 := strip_lower_lt_upper (Nat.zero_lt_of_lt hj) j
      rw [← hlo, ← hup] at h1
      have h2 := mul_lt_mul_of_pos_left h1 hr
      change m + r * _ < m + r * _
      linarith
    · intro j' hj' j hj
      have h1 := strip_upper_lt_lower (Nat.zero_lt_of_lt hj') hj
      rw [← hlo, ← hup] at h1
      have h2 := mul_lt_mul_of_pos_left h1 hr
      change m + r * _ < m + r * _
      linarith
  rw [thread_knot, aeval_def, eval₂_eq_sum]
  simp only [hpow, Algebra.smul_def]

/-- In the skein algebra of a surface, threadings along two systems of bands that lie over
disjoint parts of the surface commute. -/
theorem commute_thread_of_fst_ne (o : Manifold.Orientation I F) {R : Type*} [CommRing R]
    (A : Rˣ) {n n' : ℕ} (P : Fin n → R[X]) (Q : Fin n' → R[X]) {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ} (hd : ∀ i p j q, (b i p).1 ≠ (b' j q).1) :
    Commute (threadFamily (thickenedOrientation o) A P b) (threadFamily (thickenedOrientation o) A Q b') := by
  unfold threadFamily
  refine Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun k' _ => ?_
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine SkeinAlgebra.commute_mk_of_disjoint o R A (Set.disjoint_left.2 ?_)
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
  obtain ⟨i, s, t, -, rfl⟩ := coe_cable_subset b k hp
  obtain ⟨j, s', t', -, rfl⟩ := coe_cable_subset b' k' hq
  exact hd i (s, t) j (s', t') hpq.symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  [T2Space F']

/-- The homomorphism of skein algebras induced by a smooth injective orientation-preserving map
`f` of surfaces sends a threading along bands `b` to the threading of the same polynomials along
bands `b'`, when the thickened map carries each band `b i` to the band `b' i` up to a change of
the parameter along the band. -/
theorem SkeinModule.map_prodMap_id_thread_of_reparam {o : Manifold.Orientation I F}
    {o' : Manifold.Orientation I' F'} {R : Type*} [CommRing R] (A : Rˣ) {f : F → F'}
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f) (ho : o.Preserves o' f) {n : ℕ}
    (P : Fin n → R[X]) {b : Fin n → ℝ × ℝ → F × ℝ} {b' : Fin n → ℝ × ℝ → F' × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (I'.prod 𝓘(ℝ, ℝ)) b')
    {τ : ℝ → ℝ} (hτ : Function.Surjective τ)
    (h : ∀ i s t, Prod.map f id (b i (s, t)) = b' i (τ s, t)) :
    SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id)
        (threadFamily (thickenedOrientation o) A P b) =
      threadFamily (thickenedOrientation o') A P b' := by
  unfold threadFamily
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  congr 1
  refine SkeinModule.map_prodMap_id_mk_of_coe_eq hf hinj ho ?_
  rw [coe_cable hb' k, coe_cable hb k]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨s₀, rfl⟩ := hτ s
    exact ⟨b i (s₀, t), ⟨i, s₀, t, ht, rfl⟩, h i s₀ t⟩
  · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, τ s, t, ht, (h i s t).symm⟩

end Thread

end Skein

namespace Skein.TwicePuncturedDisc

/-- The half-turn of the plane about the origin maps the twice-punctured disc to itself: it
exchanges the two holes. -/
theorem neg_mem_twicePuncturedDisc {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ twicePuncturedDisc) :
    -p ∈ twicePuncturedDisc := by
  obtain ⟨h, h₁, h₂⟩ := hp
  have e₁ : dist (-p) !₂[-2, 0] = dist p !₂[2, 0] := by
    rw [← dist_neg_neg, neg_neg, neg_euclidean_two]
    norm_num
  have e₂ : dist (-p) !₂[2, 0] = dist p !₂[-2, 0] := by
    rw [← dist_neg_neg, neg_neg, neg_euclidean_two]
    norm_num
  exact ⟨by rwa [norm_neg], by rwa [e₁], by rwa [e₂]⟩

/-- The half-turn of the plane about the origin maps the interior of the twice-punctured disc to
itself. -/
theorem neg_mem_interior_twicePuncturedDisc {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Opens.interior twicePuncturedDisc) : -p ∈ Opens.interior twicePuncturedDisc := by
  have h : (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))) ⁻¹' twicePuncturedDisc =
      twicePuncturedDisc := by
    ext q
    constructor
    · intro hq
      simpa using neg_mem_twicePuncturedDisc hq
    · intro hq
      exact neg_mem_twicePuncturedDisc hq
  have h2 := (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).preimage_interior twicePuncturedDisc
  rw [h] at h2
  have h3 : p ∈ (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))) ⁻¹' interior twicePuncturedDisc := by
    rw [h2]
    exact hp
  exact h3

/-- The half-turn about the centre as a map of the interior of the twice-punctured disc. -/
def halfTurnMap (x : Opens.interior twicePuncturedDisc) : Opens.interior twicePuncturedDisc :=
  ⟨-x, neg_mem_interior_twicePuncturedDisc x.2⟩

/-- The half-turn is smooth. -/
theorem contMDiff_halfTurnMap : ContMDiff (𝓡 2) (𝓡 2) ∞ halfTurnMap := by
  refine (ContMDiff.subtypeVal_comp_iff _ halfTurnMap).1 ?_
  have h : (Subtype.val ∘ halfTurnMap : Opens.interior twicePuncturedDisc → _) =
      (fun p : EuclideanSpace ℝ (Fin 2) => -p) ∘ Subtype.val := rfl
  rw [h]
  exact (contMDiff_iff_contDiff.2 contDiff_neg).comp contMDiff_subtype_val

/-- The half-turn about the centre, a diffeomorphism of the interior of the twice-punctured disc:
it sends the point `p` to `-p`, and it is its own inverse. -/
def halfTurn : Opens.interior twicePuncturedDisc ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    Opens.interior twicePuncturedDisc where
  toFun := halfTurnMap
  invFun := halfTurnMap
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)
  contMDiff_toFun := contMDiff_halfTurnMap
  contMDiff_invFun := contMDiff_halfTurnMap

/-- The half-turn sends the point `p` to `-p`. -/
theorem coe_halfTurn (x : Opens.interior twicePuncturedDisc) :
    (halfTurn x : EuclideanSpace ℝ (Fin 2)) = -x :=
  rfl

/-- The half-turn is its own inverse. -/
theorem halfTurn_halfTurn (x : Opens.interior twicePuncturedDisc) : halfTurn (halfTurn x) = x :=
  Subtype.ext (neg_neg _)

/-- The half-turn of the interior of the twice-punctured disc preserves its orientation. -/
theorem preserves_halfTurn : orientation.Preserves orientation halfTurn := by
  intro x
  have hval : ∀ y : Opens.interior twicePuncturedDisc,
      MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : Opens.interior twicePuncturedDisc → _) y :=
    fun y => (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hneg : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
      (ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    refine Manifold.Orientation.euclidean_preserves_of_det_pos _ ?_
    have h : ((ContinuousLinearEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = -LinearMap.id := by
      ext v
      simp
    have h' : (-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (-1 : ℝ) • LinearMap.id := by simp
    rw [h, h', LinearMap.det_smul]
    simp
  have h1 : orientation.PreservesAt (Manifold.Orientation.euclidean 2)
      ((ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘
        Subtype.val) x :=
    Manifold.Orientation.PreservesAt.comp (hneg _)
      (Manifold.Orientation.restrictOpens_preserves _ _ x)
      ((contMDiff_iff_contDiff.2 (ContinuousLinearEquiv.contDiff (n := ∞) _)).mdifferentiableAt
        (by simp))
      (hval x)
  exact Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.restrictOpens_preserves _ _ (halfTurn x)) h1 (hval _)
    (halfTurn.contMDiff.mdifferentiableAt (by simp))

section

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Threading a polynomial along the vertical band of height `0` and length `1 / 4` over a simple
closed plane curve of period `1` that stays in the interior of the twice-punctured disc and has
nowhere vanishing velocity is evaluating the polynomial, in the skein algebra of the disc, at the
class of the curve. -/
theorem thread_toDisc_planeCurve {c c' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hmem : ∀ t, c t ∈ Opens.interior twicePuncturedDisc) (hc : ContDiff ℝ ∞ c)
    (hcp : Function.Periodic c 1) (hd : ∀ t, HasDerivAt c (c' t) t) (hne : ∀ t, c' t ≠ 0)
    (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc (c t)) (fun _ => 0) (1 / 4)) =
      aeval (curveClass orientation R A (Subtype.val ⁻¹' range c)) p := by
  have e : (fun t => (toDisc (c t) : EuclideanSpace ℝ (Fin 2))) = c :=
    funext fun t => coe_toDisc (hmem t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun t => toDisc (c t) :=
    contMDiff_of_contDiff_coe (by rw [e]; exact hc)
  have hr : range (fun t => toDisc (c t)) = Subtype.val ⁻¹' range c := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, (coe_toDisc (hmem t)).symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext ((coe_toDisc (hmem t)).trans ht)⟩
  rw [← hr]
  exact thread_verticalBand_const orientation A hγ (fun t => congrArg toDisc (hcp t))
    (fun t => mfderiv_ne_zero_of_hasDerivAt_coe (hγ.mdifferentiableAt (by simp))
      (by rw [e]; exact hd t) (hne t))
    (fun t t' heq => hinj t t' (by rw [← coe_toDisc (hmem t), ← coe_toDisc (hmem t'), heq]))
    (fun _ => BoundarylessManifold.isInteriorPoint) 0 (by norm_num) p

end

end Skein.TwicePuncturedDisc
