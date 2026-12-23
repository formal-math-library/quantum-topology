import Canon.Lemmas.GroupRing.ConeSeries.CrossingIdentity
import Canon.Lemmas.GroupRing.ConeSeries.Slices
import Canon.Lemmas.SeibergWitten.TorsionSide.Interface

/-!
# The crossing identity for two valuations

A crossing of an oriented link `L` is changed by a twist along a circle `c` of linking number
zero with `L`; let `c'` be a knot linking `c` once and `L` a non-zero number of times.  The
exterior `Z` of `L ∪ c' ∪ c` maps to `ℤ × (ℤ × ℤ)`, the meridians of `L` to `(1, 0, 0)`, that of
`c` to `(0, 1, 0)` and that of `c'` to `(0, 0, 1)`.  Filling `c` along the slopes `∞`, the
meridian, `q`, and the longitude gives three pieces, and the differences of the two valuations on
them are linearly dependent: any two of them vanishing, the third does.
-/

open GroupRing AddMonoidAlgebra

namespace SeibergWitten.TorsionSide.Valuation

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}}

/-- A filling of `Z` along a slope: after filling, the plane `ℤ × ℤ` maps to `ℤ` by `slope`, the
core goes to a generator, and classes near `(1, 0)` are admissible. -/
structure SlopeFilling (Z : 𝒯.Piece) (π : 𝒯.H Z →+ ℤ × (ℤ × ℤ)) (slope : ℤ × ℤ →+ ℤ) where
  /-- The filled piece. -/
  piece : 𝒯.Piece
  /-- The filling. -/
  filling : 𝒯.Filling Z piece
  /-- The classes of the filled piece in `ℤ × ℤ`. -/
  proj : 𝒯.H piece →+ ℤ × ℤ
  /-- They restrict to those of `Z` read through the slope. -/
  proj_comp : proj.comp (𝒯.fillIncl filling) = ((AddMonoidHom.id ℤ).prodMap slope).comp π
  /-- The orientation of the core. -/
  coreSign : ℤˣ
  /-- The core goes to a generator of the second factor. -/
  proj_core : proj (𝒯.core filling) = (0, (coreSign : ℤ))
  /-- Classes near `(1, 0)` are admissible. -/
  isAdmissible : ∀ (N : ℤ) (σ : ℤ →+ ℤ), |σ 1| < N →
    𝒯.IsAdmissible piece ((sliceLevel N σ).comp proj)

variable {J τ : Valuation 𝒯} {Z : 𝒯.Piece} {π : 𝒯.H Z →+ ℤ × (ℤ × ℤ)}
  {slope : ℤ × ℤ →+ ℤ}

namespace SlopeFilling

variable (S : SlopeFilling Z π slope)

/-- The class on the filled piece read by the meridians of the link alone. -/
def meridianHom : 𝒯.H S.piece →+ ℤ :=
  (AddMonoidHom.fst ℤ ℤ).comp S.proj

/-- The difference of two valuations on a filled piece, pushed forward to `ℤ`. -/
noncomputable def defect (J τ : Valuation 𝒯) : ℤ → ℤ :=
  mapSeries S.meridianHom (J.series S.piece S.meridianHom) -
    mapSeries S.meridianHom (τ.series S.piece S.meridianHom)

/-- The sign by which a filling along the slope enters the crossing identity. -/
def fillingSign : ℤˣ :=
  𝒯.fillSign S.filling * S.coreSign

/-- The translation by which a filling along the slope enters the crossing identity. -/
def fillingShift : ℤ :=
  (S.proj (𝒯.fillShift S.filling)).1

theorem defect_eq_zero_iff :
    S.defect J τ = 0 ↔ J.AgreeAlong τ S.piece S.meridianHom (AddMonoidHom.id ℤ) := by
  rw [defect, sub_eq_zero]
  rfl

private theorem series_eq_of_lt {N N' : ℤ} {σ σ' : ℤ →+ ℤ} (h : |σ 1| < N) (h' : |σ' 1| < N') :
    J.series S.piece ((sliceLevel N σ).comp S.proj) =
      J.series S.piece ((sliceLevel N' σ').comp S.proj) := by
  refine J.series_eq fun m k hmk => ?_
  have e : m • (sliceLevel N σ).comp S.proj + k • (sliceLevel N' σ').comp S.proj =
      (m • sliceLevel N σ + k • sliceLevel N' σ').comp S.proj := rfl
  rw [e, nsmul_sliceLevel_add]
  refine S.isAdmissible _ _ ?_
  simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  refine (abs_add_le _ _).trans_lt ?_
  simp only [abs_mul, Nat.abs_cast]
  rcases hmk with hm | hk
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (by positivity))
      (mul_le_mul_of_nonneg_left h'.le (by positivity))
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (by positivity))
      (mul_lt_mul_of_pos_left h' (by positivity))

private theorem meridianHom_eq :
    S.meridianHom = (sliceLevel 1 (0 : ℤ →+ ℤ)).comp S.proj := by
  refine AddMonoidHom.ext fun x => ?_
  simp [meridianHom]

/-- The difference of the valuations on the filled piece, in `ℤ × ℤ`. -/
private noncomputable def diff (J τ : Valuation 𝒯) (N : ℤ) : ℤ × ℤ → ℤ :=
  mapSeries S.proj (J.series S.piece ((sliceLevel N (AddMonoidHom.id ℤ)).comp S.proj)) -
    mapSeries S.proj (τ.series S.piece ((sliceLevel N (AddMonoidHom.id ℤ)).comp S.proj))

private theorem isFiniteBelow_push {N : ℤ} {σ : ℤ →+ ℤ} (h : |σ 1| < N) (hN : 1 < N) :
    IsFiniteBelow (sliceLevel N σ)
      (mapSeries S.proj (J.series S.piece ((sliceLevel N (AddMonoidHom.id ℤ)).comp S.proj))) := by
  rw [S.series_eq_of_lt (J := J) (σ := AddMonoidHom.id ℤ) (σ' := σ) (by simpa using hN) h]
  exact isFiniteBelow_mapSeries (S.isAdmissible N σ h)

private theorem finite_slice_diff {N : ℤ} (hN : 1 < N) (n : ℤ) :
    (Function.support fun x => S.diff J τ N (n, x)).Finite := by
  have h₁ : |(AddMonoidHom.id ℤ) 1| < N := by simpa using hN
  have h₂ : |(-AddMonoidHom.id ℤ) 1| < N := by simpa using hN
  exact finite_support_slice
    ((S.isFiniteBelow_push h₁ hN).sub (S.isFiniteBelow_push h₁ hN))
    ((S.isFiniteBelow_push h₂ hN).sub (S.isFiniteBelow_push h₂ hN)) n

private theorem mapSeries_fst_diff {N : ℤ} (hN : 1 < N) :
    mapSeries Prod.fst (S.diff J τ N) = S.defect J τ := by
  have h₁ : |(AddMonoidHom.id ℤ) 1| < N := by simpa using hN
  have h₀ : |(0 : ℤ →+ ℤ) 1| < N := by simp; omega
  have key : ∀ V : Valuation 𝒯,
      IsFiniteBelow (fun x => (fun k => N * k) (S.proj x).1)
        (V.series S.piece ((sliceLevel N (AddMonoidHom.id ℤ)).comp S.proj)) := fun V => by
    rw [S.series_eq_of_lt (J := V) h₁ h₀]
    simpa [Function.comp_def] using V.isFiniteBelow (S.isAdmissible N 0 h₀)
  have hfib : ∀ (V : Valuation 𝒯) b, (Function.support (mapSeries S.proj
      (V.series S.piece ((sliceLevel N (AddMonoidHom.id ℤ)).comp S.proj))) ∩
        Prod.fst ⁻¹' {b}).Finite := fun V b => by
    refine IsFiniteBelow.finite_fibre_of_factor (ψ := fun k => N * k) ?_ b
    exact IsFiniteBelow.mapSeries (π := S.proj) (ψ := fun p => N * p.1) (key V)
  rw [diff, mapSeries_sub (hfib J) (hfib τ),
    mapSeries_comp fun c => (key J).finite_fibre_of_factor (π := fun x => (S.proj x).1) c,
    mapSeries_comp fun c => (key τ).finite_fibre_of_factor (π := fun x => (S.proj x).1) c,
    defect, S.meridianHom_eq, S.series_eq_of_lt (J := J) h₁ (N' := 1) (σ' := 0) (by simp),
    S.series_eq_of_lt (J := τ) h₁ (N' := 1) (σ' := 0) (by simp)]
  congr 2 <;> funext x <;> simp

/-- The classes of `Z` near `(1, 0, 0)` which the crossing identity uses. -/
def NearlyAdmissible (π : 𝒯.H Z →+ ℤ × (ℤ × ℤ)) : Prop :=
  ∀ (N : ℤ) (σ : ℤ × ℤ →+ ℤ), σ ≠ 0 → |σ (1, 0)| + |σ (0, 1)| < N →
    𝒯.IsAdmissible Z ((sliceLevel N σ).comp π)

/-- Each slice of the difference on `Z`, read through the slope, is `v - 1` times a Laurent
polynomial whose value at `1` is a signed translate of the defect. -/
theorem exists_slice_division (hZ : NearlyAdmissible π) (hslope : slope ≠ 0) {N : ℤ}
    (hN : |slope (1, 0)| + |slope (0, 1)| < N) {F : ℤ × (ℤ × ℤ) → ℤ}
    (hF : F = mapSeries π (J.series Z ((sliceLevel N slope).comp π)) -
      mapSeries π (τ.series Z ((sliceLevel N slope).comp π)))
    (hfin : ∀ n, (Function.support fun p => F (n, p)).Finite) (n : ℤ) :
    ∃ A : AddMonoidAlgebra ℤ ℤ,
      AddMonoidAlgebra.mapDomain slope (.ofCoeff (Finsupp.ofSupportFinite _ (hfin n))) =
          (single 1 1 - 1) * A ∧
        (A.coeff.sum fun _ r => r) =
          (S.fillingSign : ℤ) * S.defect J τ (n - S.fillingShift) := by
  classical
  have hpos : 1 ≤ |slope (1, 0)| + |slope (0, 1)| := by
    by_contra hlt
    have n1 := abs_nonneg (slope (1, 0))
    have n2 := abs_nonneg (slope (0, 1))
    have h1 : slope (1, 0) = 0 := abs_eq_zero.1 (by omega)
    have h2 : slope (0, 1) = 0 := abs_eq_zero.1 (by omega)
    refine hslope (AddMonoidHom.ext fun p => ?_)
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    rw [hp, map_add, map_zsmul, map_zsmul, h1, h2]
    simp
  have hN' : 1 < N := by omega
  have hadm : 𝒯.IsAdmissible Z (((sliceLevel N (AddMonoidHom.id ℤ)).comp S.proj).comp
      (𝒯.fillIncl S.filling)) := by
    rw [AddMonoidHom.comp_assoc, S.proj_comp, ← AddMonoidHom.comp_assoc,
      sliceLevel_comp_prodMap]
    exact hZ N slope hslope hN
  have hadmS := S.isAdmissible N (AddMonoidHom.id ℤ) (by simpa using hN')
  set c := S.proj (𝒯.fillShift S.filling) with hc
  set G := S.diff J τ N with hG
  have key : mapSeries (Prod.map id slope) F =
      seriesAction (single c (𝒯.fillSign S.filling : ℤ) *
        (single ((0 : ℤ), (S.coreSign : ℤ)) 1 - 1)) G := by
    have hcomp : ∀ V : Valuation 𝒯,
        mapSeries (Prod.map id slope) (mapSeries π (V.series Z ((sliceLevel N slope).comp π))) =
          seriesAction (single c (𝒯.fillSign S.filling : ℤ) *
            (single ((0 : ℤ), (S.coreSign : ℤ)) 1 - 1))
            (mapSeries S.proj
              (V.series S.piece ((sliceLevel N (AddMonoidHom.id ℤ)).comp S.proj))) := by
      intro V
      have h := mapSeries_comp_fillIncl (J := V) (ψ := sliceLevel N (AddMonoidHom.id ℤ))
        S.filling S.proj hadm
      rw [S.proj_core, S.proj_comp, ← AddMonoidHom.comp_assoc, sliceLevel_comp_prodMap] at h
      refine Eq.trans ?_ h
      refine mapSeries_comp fun b => ?_
      exact IsFiniteBelow.finite_fibre_of_factor (π := fun x => Prod.map id slope (π x))
        (ψ := sliceLevel N (AddMonoidHom.id ℤ)) (V.isFiniteBelow (hZ N slope hslope hN)) b
    have hb : ∀ (V : Valuation 𝒯) b, (Function.support
        (mapSeries π (V.series Z ((sliceLevel N slope).comp π))) ∩
          Prod.map id slope ⁻¹' {b}).Finite := fun V b =>
      IsFiniteBelow.finite_fibre_of_factor (ψ := sliceLevel N (AddMonoidHom.id ℤ))
        (isFiniteBelow_mapSeries (J := V) (ψ := sliceLevel N slope) (hZ N slope hslope hN)) b
    rw [hF, mapSeries_sub (hb J) (hb τ), hcomp, hcomp, hG, diff, map_sub]
  set P : AddMonoidAlgebra ℤ (ℤ × ℤ) := .ofCoeff (Finsupp.ofSupportFinite _ (hfin n)) with hP
  set Q : AddMonoidAlgebra ℤ ℤ :=
    .ofCoeff (Finsupp.ofSupportFinite _ (S.finite_slice_diff (J := J) (τ := τ) hN' (n - c.1)))
    with hQ
  obtain ⟨C, hC, hCsum⟩ : ∃ C : AddMonoidAlgebra ℤ ℤ,
      (single (S.coreSign : ℤ) 1 - 1 : AddMonoidAlgebra ℤ ℤ) = (single 1 1 - 1) * C ∧
        AddMonoidAlgebra.lift ℤ ℤ ℤ 1 C = (S.coreSign : ℤ) := by
    rcases Int.units_eq_one_or S.coreSign with h | h
    · exact ⟨1, by simp [h], by simp [h]⟩
    · refine ⟨-single (-1) 1, ?_, by simp [h]⟩
      rw [h, sub_mul, mul_neg, single_mul_single, mul_neg, one_mul]
      simp [one_def]
      abel
  refine ⟨single c.2 (𝒯.fillSign S.filling : ℤ) * C * Q, ?_, ?_⟩
  · refine coeff_injective (DFunLike.coe_injective ?_)
    rw [← mapSeries_coeff, ← mul_assoc, ← mul_assoc, mul_comm _ (single c.2 _), mul_assoc _ _ C,
      ← hC, ← seriesAction_coeff]
    funext y
    calc mapSeries slope ⇑P.coeff y = mapSeries (Prod.map id slope) F (n, y) :=
          (mapSeries_prodMap_id_apply (hfin n) y).symm
      _ = _ := by rw [key, seriesAction_single_mul_sub_one_apply]; rfl
  · have hsum : ∀ x : AddMonoidAlgebra ℤ ℤ,
        (x.coeff.sum fun _ r => r) = AddMonoidAlgebra.lift ℤ ℤ ℤ 1 x := fun x => by
      simp [AddMonoidAlgebra.lift_apply]
    rw [hsum, map_mul, map_mul, hCsum, ← hsum Q, hQ, coeff_ofCoeff,
      ← mapSeries_fst_apply, S.mapSeries_fst_diff hN']
    simp [fillingSign, fillingShift, hc, Units.val_mul]

end SlopeFilling

/-- **The crossing identity.**  For the slopes `∞`, `q` and the longitude of `c`, the defects,
translated and signed as the fillings prescribe, satisfy a linear relation with coefficient
`q`. -/
theorem defect_eq_sub_mul (hZ : SlopeFilling.NearlyAdmissible π) (q : ℤ)
    (S₀ : SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ))
    (Sq : SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ - q • AddMonoidHom.fst ℤ ℤ))
    (Sinf : SlopeFilling Z π (AddMonoidHom.fst ℤ ℤ)) (n : ℤ) :
    (Sq.fillingSign : ℤ) * Sq.defect J τ (n - Sq.fillingShift) =
      S₀.fillingSign * S₀.defect J τ (n - S₀.fillingShift) -
        q * (Sinf.fillingSign * Sinf.defect J τ (n - Sinf.fillingShift)) := by
  have hv : (AddMonoidHom.snd ℤ ℤ - q • AddMonoidHom.fst ℤ ℤ) (0, 1) = 1 := by simp
  have hu : (AddMonoidHom.snd ℤ ℤ - q • AddMonoidHom.fst ℤ ℤ) (1, 0) = -q := by simp
  have hne : ∀ {σ : ℤ × ℤ →+ ℤ} {p : ℤ × ℤ}, σ p ≠ 0 → σ ≠ 0 := fun h h0 => h (by simp [h0])
  set N := |q| + 3 with hN
  have hq := abs_nonneg q
  -- the series of `Z` is the same for all the levels used
  have hseg : ∀ (V : Valuation 𝒯) {σ σ' : ℤ × ℤ →+ ℤ} (p : ℤ × ℤ), σ p = 1 → σ' p = 1 →
      |σ (1, 0)| + |σ (0, 1)| < N → |σ' (1, 0)| + |σ' (0, 1)| < N →
      V.series Z ((sliceLevel N σ).comp π) = V.series Z ((sliceLevel N σ').comp π) := by
    intro V σ σ' p hp hp' h h'
    refine V.series_eq fun m k hmk => ?_
    have e : m • (sliceLevel N σ).comp π + k • (sliceLevel N σ').comp π =
        (m • sliceLevel N σ + k • sliceLevel N σ').comp π := rfl
    rw [e, nsmul_sliceLevel_add]
    refine hZ _ _ (hne (p := p) ?_) ?_
    · simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, hp, hp']
      omega
    · simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
      refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans_lt ?_
      simp only [abs_mul, Nat.abs_cast]
      have h3 : (m : ℤ) * (|σ (1, 0)| + |σ (0, 1)|) ≤ m * (N - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg m)
      have h4 : (k : ℤ) * (|σ' (1, 0)| + |σ' (0, 1)|) ≤ k * (N - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
      have h5 : 0 < (m : ℤ) + k := by omega
      linarith
  have hfst : AddMonoidHom.fst ℤ ℤ ≠ 0 := hne (p := (1, 0)) (by simp)
  have hsnd : AddMonoidHom.snd ℤ ℤ ≠ 0 := hne (p := (0, 1)) (by simp)
  have hσne : (AddMonoidHom.snd ℤ ℤ - q • AddMonoidHom.fst ℤ ℤ) ≠ 0 :=
    hne (p := (0, 1)) (by simp [hv])
  have hnfst : -AddMonoidHom.fst ℤ ℤ ≠ 0 := neg_ne_zero.2 hfst
  set F : ℤ × (ℤ × ℤ) → ℤ :=
    mapSeries π (J.series Z ((sliceLevel N (AddMonoidHom.snd ℤ ℤ)).comp π)) -
      mapSeries π (τ.series Z ((sliceLevel N (AddMonoidHom.snd ℤ ℤ)).comp π)) with hF
  have hsfst : ∀ V : Valuation 𝒯,
      V.series Z ((sliceLevel N (AddMonoidHom.snd ℤ ℤ)).comp π) =
        V.series Z ((sliceLevel N (AddMonoidHom.fst ℤ ℤ)).comp π) := fun V =>
    hseg V (1, 1) (by simp) (by simp) (by simp; omega) (by simp; omega)
  have hsneg : ∀ V : Valuation 𝒯,
      V.series Z ((sliceLevel N (AddMonoidHom.snd ℤ ℤ)).comp π) =
        V.series Z ((sliceLevel N (-AddMonoidHom.fst ℤ ℤ)).comp π) := fun V =>
    hseg V (-1, 1) (by simp) (by simp) (by simp; omega) (by simp; omega)
  have hsq : ∀ V : Valuation 𝒯,
      V.series Z ((sliceLevel N (AddMonoidHom.snd ℤ ℤ)).comp π) =
        V.series Z ((sliceLevel N (AddMonoidHom.snd ℤ ℤ - q • AddMonoidHom.fst ℤ ℤ)).comp π) :=
    fun V =>
    hseg V (0, 1) (by simp) hv (by simp; omega) (by rw [hu, hv, abs_neg, abs_one]; omega)
  have hfin : ∀ n, (Function.support fun p => F (n, p)).Finite := by
    refine finite_support_slice (σ := AddMonoidHom.fst ℤ ℤ) (N := N) ?_ ?_
    · rw [hF, hsfst, hsfst]
      exact (isFiniteBelow_mapSeries (hZ N _ hfst (by simp; omega))).sub
        (isFiniteBelow_mapSeries (hZ N _ hfst (by simp; omega)))
    · rw [hF, hsneg, hsneg]
      exact (isFiniteBelow_mapSeries (hZ N _ hnfst (by simp; omega))).sub
        (isFiniteBelow_mapSeries (hZ N _ hnfst (by simp; omega)))
  obtain ⟨A₀, hA₀, hs₀⟩ := S₀.exists_slice_division (J := J) (τ := τ) hZ hsnd (N := N)
    (by simp; omega) hF hfin n
  obtain ⟨A, hA, hs⟩ := Sq.exists_slice_division (J := J) (τ := τ) hZ hσne (N := N)
    (by rw [hu, hv, abs_neg, abs_one]; omega) (F := F) (by rw [hF, hsq, hsq]) hfin n
  obtain ⟨Ainf, hAinf, hsinf⟩ := Sinf.exists_slice_division (J := J) (τ := τ) hZ hfst (N := N)
    (by simp; omega) (F := F) (by rw [hF, hsfst, hsfst]) hfin n
  rw [← hs, ← hs₀, ← hsinf]
  refine GroupRing.sum_coeff_eq_sub_intCast_mul _ q ?_ hA₀ hAinf
  rw [← hA]
  congr 1

variable (hZ : SlopeFilling.NearlyAdmissible π) {q : ℤ}
  (S₀ : SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ))
  (Sq : SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ - q • AddMonoidHom.fst ℤ ℤ))
  (Sinf : SlopeFilling Z π (AddMonoidHom.fst ℤ ℤ))

include hZ

/-- **Crossing change**: if the valuations agree on the longitudinal filling, they agree on one
side of the crossing if and only if they agree on the other. -/
theorem agreeAlong_crossing_iff
    (hinf : J.AgreeAlong τ Sinf.piece Sinf.meridianHom (AddMonoidHom.id ℤ)) :
    J.AgreeAlong τ Sq.piece Sq.meridianHom (AddMonoidHom.id ℤ) ↔
      J.AgreeAlong τ S₀.piece S₀.meridianHom (AddMonoidHom.id ℤ) := by
  rw [← SlopeFilling.defect_eq_zero_iff] at hinf
  rw [← SlopeFilling.defect_eq_zero_iff, ← SlopeFilling.defect_eq_zero_iff]
  have h := defect_eq_sub_mul (J := J) (τ := τ) hZ q S₀ Sq Sinf
  simp only [hinf, Pi.zero_apply, mul_zero, sub_zero] at h
  constructor <;> intro h' <;> funext n
  · simpa [h'] using (h (n + S₀.fillingShift)).symm
  · simpa [h'] using h (n + Sq.fillingShift)

/-- **Smoothing**: if the valuations agree on both sides of a crossing change with `q ≠ 0`,
they agree on the longitudinal filling. -/
theorem agreeAlong_smoothing (hq : q ≠ 0)
    (h₀ : J.AgreeAlong τ S₀.piece S₀.meridianHom (AddMonoidHom.id ℤ))
    (h₁ : J.AgreeAlong τ Sq.piece Sq.meridianHom (AddMonoidHom.id ℤ)) :
    J.AgreeAlong τ Sinf.piece Sinf.meridianHom (AddMonoidHom.id ℤ) := by
  rw [← SlopeFilling.defect_eq_zero_iff] at h₀ h₁ ⊢
  have h := defect_eq_sub_mul (J := J) (τ := τ) hZ q S₀ Sq Sinf
  simp only [h₀, h₁, Pi.zero_apply, mul_zero, zero_sub] at h
  funext n
  simpa [hq] using (h (n + Sinf.fillingShift)).symm

end SeibergWitten.TorsionSide.Valuation
