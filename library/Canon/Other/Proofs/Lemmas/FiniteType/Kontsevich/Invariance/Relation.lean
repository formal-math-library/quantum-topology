import Canon.Other.Proofs.FiniteType.Kontsevich.Final
import Canon.Other.Proofs.Lemmas.FiniteType.ConnectSum.AtAssoc
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpConvergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpMorse
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.IntegralUnique
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Invariance.CriticalCount
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Isotopy

/-!
# The normalised integral is an invariant

Suppose every family of Morse curves has an integral, Morse deformations keep it, and some
insertion of two critical points in each monotone window multiplies it at that component by the
integral of the hump. Then the normalised integrals do not change under Morse moves, so the final
and the renormalised integral of knots descend to knot types.

## Main results

* `Canon.Kontsevich.isMoveInvariant_normalizedIntegrals`: having the same normalised integrals is
  invariant under Morse moves.
* `Canon.Kontsevich.exists_finalIntegral_invariant`: the final integral is a function of the knot
  type.
-/

noncomputable section

open Set

namespace Canon.Kontsevich

open FiniteType
open UnframedCircleSeries (component mk connectSumAt)

variable {n : ℕ} {γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The corrections of all components of a family of curves applied to a series: on the `i`-th
circle connected sum with the power of exponent `c / 2 - 1` of `h`, `c` being the number of
critical points on that component. -/
def curveCorrection (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (h : UnframedCircleSeries ℂ)
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles n) m) : ∀ m, ChordSpace ℂ (Skeleton.circles n) m :=
  (List.finRange n).foldr
    (fun i => connectSumAt (.inl i) (h ^ (criticalCount γ i / 2 - 1))) Y

/-- The normalised integrals of a family of Morse curves: the series whose correction is an
integral of the family. -/
def normalizedIntegrals (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set (∀ m, ChordSpace ℂ (Skeleton.circles n) m) :=
  {Y | ∃ Z H, IsMorseCurves γ ∧ hump.IsKontsevichIntegral H ∧ HasIntegral γ Z ∧
    curveCorrection γ (mk H) Y = Z}

/-- The correction depends on the numbers of critical points only. -/
theorem curveCorrection_congr (h : ∀ i, criticalCount γ i = criticalCount γ' i)
    (z : UnframedCircleSeries ℂ) (Y : ∀ m, ChordSpace ℂ (Skeleton.circles n) m) :
    curveCorrection γ z Y = curveCorrection γ' z Y := by
  simp only [curveCorrection, h]

/-- Two more critical points on one component multiply the correction there once more. -/
theorem curveCorrection_add_two {i : Fin n}
    (h : ∀ j, criticalCount γ' j = criticalCount γ j + if j = i then 2 else 0)
    (h2 : 2 ≤ criticalCount γ i) (z : UnframedCircleSeries ℂ)
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles n) m) :
    curveCorrection γ' z Y = connectSumAt (.inl i) z (curveCorrection γ z Y) := by
  have hperm : List.Perm (i :: (List.finRange n).erase i) (List.finRange n) :=
    (List.perm_cons_erase (List.mem_finRange i)).symm
  have key : ∀ δ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3), curveCorrection δ z Y =
      connectSumAt (.inl i) (z ^ (criticalCount δ i / 2 - 1))
        (((List.finRange n).erase i).foldr
          (fun j => connectSumAt (.inl j) (z ^ (criticalCount δ j / 2 - 1))) Y) := fun δ =>
    (hperm.foldr_eq' (fun a _ b _ W => by
      rcases eq_or_ne a b with rfl | hab
      · rfl
      · exact UnframedCircleSeries.connectSumAt_comm (by simpa using hab) _ _ W) Y).symm
  have hrest : ((List.finRange n).erase i).foldr
      (fun j => connectSumAt (.inl j) (z ^ (criticalCount γ' j / 2 - 1))) Y =
      ((List.finRange n).erase i).foldr
        (fun j => connectSumAt (.inl j) (z ^ (criticalCount γ j / 2 - 1))) Y :=
    List.foldr_ext _ _ _ fun j hj W => by
      have : j ≠ i := fun e => by
        subst e
        exact (List.nodup_finRange n).not_mem_erase hj
      simp [h j, this]
  rw [key γ', key γ, hrest, ← UnframedCircleSeries.connectSumAt_mul, ← pow_succ]
  have := h i
  rw [if_pos rfl] at this
  congr 2
  omega

/-- Morse deformations keep the normalised integrals, if they keep the integral. -/
theorem normalizedIntegrals_subset
    (hD : ∀ γ γ', MorseDeformation γ γ' →
      ∀ Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m, HasIntegral γ Z → HasIntegral γ' Z)
    (h : MorseDeformation γ γ') : normalizedIntegrals γ ⊆ normalizedIntegrals γ' := by
  rintro Y ⟨Z, H, -, hH, hZ, e⟩
  exact ⟨Z, H, h.right, hH, hD γ γ' h Z hZ,
    (curveCorrection_congr (fun i => (h.criticalCount_eq i).symm) _ Y).trans e⟩

/-- Having the same normalised integrals is invariant under Morse moves, given existence of the
integral, invariance under deformation and the factor of one zigzag. -/
theorem isMoveInvariant_normalizedIntegrals
    (hB : ∀ γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3), IsMorseCurves γ → ∃ Z, HasIntegral γ Z)
    (hD : ∀ γ γ', MorseDeformation γ γ' →
      ∀ Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m, HasIntegral γ Z → HasIntegral γ' Z)
    (hZ : ∀ (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) i a b J, IsMorseCurves γ →
      IsWindow γ i a b J →
      (∀ s ∈ Icc a b, deriv (height ∘ γ i) s ≠ 0) →
      ∃ G, IsWindowHeight γ i a b J G ∧ IsMorseCurves (replaceHeight γ i G) ∧
        {s ∈ Icc a b | deriv G s = 0}.ncard = 2 ∧
        ∀ Z H, hump.IsKontsevichIntegral H → HasIntegral γ Z →
          HasIntegral (replaceHeight γ i G) (connectSumAt (.inl i) (mk H) Z)) :
    IsMoveInvariant fun γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) =>
      normalizedIntegrals γ = normalizedIntegrals γ' where
  equivalence := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  deformation _ _ h :=
    (normalizedIntegrals_subset hD h).antisymm (normalizedIntegrals_subset hD h.symm)
  zigzag γ i a b J hγ hW hmono := by
    obtain ⟨G, hG, hM, hcard, hmul⟩ := hZ γ i a b J hγ hW hmono
    refine ⟨G, hG, hM, hcard, ?_⟩
    have hc : ∀ z Y, curveCorrection (replaceHeight γ i G) z Y =
        connectSumAt (.inl i) z (curveCorrection γ z Y) := fun z Y =>
      curveCorrection_add_two (hW.criticalCount_replaceHeight hγ hmono hG hM hcard)
        (hγ.two_le_criticalCount i) z Y
    ext Y
    constructor
    · rintro ⟨Z, H, -, hH, hint, rfl⟩
      exact ⟨_, H, hM, hH, hmul _ H hH hint, hc _ Y⟩
    · rintro ⟨Z', H, -, hH, hint', e⟩
      obtain ⟨Z, hint⟩ := hB γ hγ
      refine ⟨Z, H, hγ, hH, hint,
        UnframedCircleSeries.connectSumAt_injective (.inl i)
          (Link.mk_zero_of_isKontsevichIntegral hH) ?_⟩
      rw [← hc, e, hint'.unique (hmul Z H hH hint)]

/-- For one circle the correction is multiplication by a power. -/
theorem curveCorrection_circle (γ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3))
    (z : UnframedCircleSeries ℂ) (Y : ∀ m, ChordSpace ℂ Skeleton.circle m) :
    mk (curveCorrection γ z Y) = mk Y * z ^ (criticalCount γ 0 / 2 - 1) :=
  UnframedCircleSeries.ext fun m => by
    rw [UnframedCircleSeries.component_mk]
    exact UnframedCircleSeries.connectSumAt_circle _ Y m

/-- The renormalised integrals of a knot are its normalised integrals. -/
theorem mem_normalizedIntegrals_knot {K : Knot} (hK : K.1.IsMorse)
    {Y : ∀ m, ChordSpace ℂ Skeleton.circle m} :
    Y ∈ normalizedIntegrals (fun _ : Fin 1 => K.curve) ↔
      K.IsRenormalizedKontsevichIntegral (mk Y) := by
  have hc : ∀ z, mk (curveCorrection (fun _ : Fin 1 => K.curve) z Y) =
      mk Y * z ^ (K.numCriticalPoints / 2 - 1) := fun z =>
    curveCorrection_circle (fun _ : Fin 1 => K.curve) z Y
  constructor
  · rintro ⟨Z, H, -, hH, hint, rfl⟩
    exact ⟨_, H, ⟨hK, hint⟩, hH, (hc _).symm⟩
  · rintro ⟨Z, H, hZ, hH, e⟩
    refine ⟨Z, H, ⟨⟨fun _ => K.contDiff_curve, fun _ => K.periodic_curve,
      fun _ => K.deriv_curve_ne_zero, fun i j s t he => ⟨Subsingleton.elim i j,
        (K.1.eq_imp _ _ s t he).2⟩⟩, fun _ => hK _⟩, hH, hZ.2, ?_⟩
    funext m
    have := congrArg (component ℂ m) ((hc (mk H)).trans e)
    rwa [UnframedCircleSeries.component_mk, UnframedCircleSeries.component_mk] at this

/-- Isotopic Morse knots are related by every move invariant relation. -/
theorem rel_knot_of_type_eq
    {R : (Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3)) → (Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3)) → Prop}
    (hR : IsMoveInvariant R) {K K' : Knot} (hK : K.1.IsMorse) (hK' : K'.1.IsMorse)
    (e : K.type = K'.type) : R (fun _ => K.curve) fun _ => K'.curve := by
  obtain ⟨⟨m, c, h₁, h₂, h₃, h₄⟩, hm⟩ := K
  have hm1 : m = 1 := hm
  subst hm1
  obtain ⟨σ, hσ⟩ := exists_equiv_rel_of_isIsotopic hK hK' hR (Knot.type_eq_iff.1 e)
  have hl : c = fun _ => Knot.curve ⟨⟨1, c, h₁, h₂, h₃, h₄⟩, hm⟩ :=
    funext fun i => Knot.curve_apply ⟨⟨1, c, h₁, h₂, h₃, h₄⟩, hm⟩ i
  have hr : (fun i => K'.1.curve (σ i)) = fun _ => K'.curve :=
    funext fun i => K'.curve_apply _
  simp only [hr] at hσ
  rw [← hl]
  exact hσ

/-- Given existence, deformation invariance and the factor of one zigzag, the final integral of
knots is a function of the knot type. -/
theorem exists_finalIntegral_invariant
    (hB : ∀ γ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3), IsMorseCurves γ → ∃ Z, HasIntegral γ Z)
    (hD : ∀ γ γ', MorseDeformation γ γ' →
      ∀ Z : ∀ m, ChordSpace ℂ Skeleton.circle m, HasIntegral γ Z → HasIntegral γ' Z)
    (hZ : ∀ (γ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3)) i a b J, IsMorseCurves γ →
      IsWindow γ i a b J → (∀ s ∈ Icc a b, deriv (height ∘ γ i) s ≠ 0) →
      ∃ G, IsWindowHeight γ i a b J G ∧ IsMorseCurves (replaceHeight γ i G) ∧
        {s ∈ Icc a b | deriv G s = 0}.ncard = 2 ∧
        ∀ Z H, hump.IsKontsevichIntegral H → HasIntegral γ Z →
          HasIntegral (replaceHeight γ i G) (connectSumAt (.inl i) (mk H) Z)) :
    ∃ Φ : KnotType → UnframedCircleSeries ℂ,
      ∀ K : Knot, K.1.IsMorse → K.IsFinalKontsevichIntegral (Φ K.type) := by
  have hR := isMoveInvariant_normalizedIntegrals hB hD hZ
  obtain ⟨H, hH⟩ := exists_hasIntegral_hump
  have hH : hump.IsKontsevichIntegral H := ⟨isMorse_hump, hH⟩
  obtain ⟨u, hu⟩ := isUnit_mk_of_isKontsevichIntegral hH
  have hex : ∀ K : Knot, K.1.IsMorse → ∃ Zt, K.IsRenormalizedKontsevichIntegral Zt := by
    intro K hK
    obtain ⟨Z, hZ'⟩ := hB (fun _ => K.curve) ⟨⟨fun _ => K.contDiff_curve,
      fun _ => K.periodic_curve, fun _ => K.deriv_curve_ne_zero,
      fun i j s t he => ⟨Subsingleton.elim i j, (K.1.eq_imp _ _ s t he).2⟩⟩, fun _ => hK _⟩
    exact ⟨mk Z * ↑(u ^ (K.numCriticalPoints / 2 - 1))⁻¹, Z, H, ⟨hK, hZ'⟩, hH, by
      rw [mul_assoc, ← hu, ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]⟩
  choose K₀ hK₀ hk₀ using KnotType.exists_isMorse_type_eq
  choose Zt hZt using fun k => hex (K₀ k) (hK₀ k)
  refine ⟨fun k => Zt k * ↑u⁻¹, fun K hK => ?_⟩
  have hmk : mk (fun m => component ℂ m (Zt K.type)) = Zt K.type :=
    UnframedCircleSeries.ext fun m => UnframedCircleSeries.component_mk _ m
  have h : (fun m => component ℂ m (Zt K.type)) ∈ normalizedIntegrals (fun _ : Fin 1 => K.curve) :=
    (rel_knot_of_type_eq hR (hK₀ K.type) hK (hk₀ K.type)) ▸
      (mem_normalizedIntegrals_knot (hK₀ K.type)).2 (hmk.symm ▸ hZt K.type)
  rw [mem_normalizedIntegrals_knot hK, hmk] at h
  obtain ⟨Z, H', hZ', hH', he⟩ := h
  obtain rfl := isKontsevichIntegral_unique hH hH'
  refine ⟨Z, H, hZ', hH, ?_⟩
  have h2 := IsMorseCurves.two_le_criticalCount (γ := fun _ : Fin 1 => K.curve)
    ⟨⟨fun _ => K.contDiff_curve, fun _ => K.periodic_curve, fun _ => K.deriv_curve_ne_zero,
      fun i j s t he => ⟨Subsingleton.elim i j, (K.1.eq_imp _ _ s t he).2⟩⟩, fun _ => hK _⟩ 0
  change 2 ≤ K.numCriticalPoints at h2
  obtain ⟨k, hk⟩ : ∃ k, K.numCriticalPoints / 2 = k + 1 := ⟨K.numCriticalPoints / 2 - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel] at he
  rw [hk, pow_succ', mul_assoc, ← mul_assoc (↑u⁻¹ : UnframedCircleSeries ℂ), ← hu,
    Units.inv_mul, one_mul, hu, he]

end Canon.Kontsevich

end
