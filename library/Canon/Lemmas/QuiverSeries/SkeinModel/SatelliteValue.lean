/-
Satellite values of links of framing zero as traces of cables with symmetrisers.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.SatelliteValue
import Canon.Lemmas.QuiverSeries.SkeinModel.RowIdempotent

/-!
# The symmetrically coloured invariant of a link and its specialisations

Every link has a symmetrically coloured HOMFLY invariant.  For a word whose framed closure is the
link with framing zero on every component, this invariant specialises at `a = u ^ n`, `q = u` to
the framed HOMFLY value of the cable of the word with one symmetriser on every cycle.

## Main definitions and results

* `QuiverSeries.SkeinModel.rowCableTrace`: the value of the cable with symmetrisers.
* `QuiverSeries.SkeinModel.exists_isSymmetricColouredHomfly`,
  `QuiverSeries.SkeinModel.exists_isReducedSymmetricColouredHomfly`: existence.
* `QuiverSeries.SkeinModel.specialises_rowCableTrace`: the specialisation.
-/

open Homfly Braid MvPolynomial
open Homfly.SymColour (Specialises powHom specRing specValue exists_specUnit)
open scoped Manifold

noncomputable section

namespace QuiverSeries.SkeinModel

/-- A link carries a framing that is zero on every component. -/
theorem exists_framing_zero {p : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p) :
    ∃ L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p, L'.toLink = L ∧
      ∀ (i : Fin p) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
        K.toFun 0 = L'.toFun i → K.framing 0 = L'.framing i → K.IsSelfLinkingNumber 0 := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨G, hG, -⟩ := (upright L₁ hbr).exists_isotopic_of_link_isotopic (L' := L) h01.symm
  obtain ⟨k, ε₀, hε₀, h⟩ := G.exists_int_forall_linkingIntegral_pushoff
  obtain ⟨ε₁, hε₁, h'⟩ := G.exists_pos_forall_linkingIntegral_pushoff_twist fun i => -k i
  refine ⟨G.twist fun i => -k i, hG, fun i K h0 h1 => ?_⟩
  obtain ⟨ε₂, hε₂, h''⟩ := (G.twist fun i => -k i).exists_pos_forall_link_pushoff i (z := 0)
    (lt_min hε₀ hε₁) fun ε hε hle => by
      show Knot.linkingIntegral (G.toFun i) _ = _
      rw [h' ε hε (hle.trans (min_le_right _ _)) i, (h ε hε (hle.trans (min_le_left _ _)) i).1]
      push_cast
      ring
  refine ⟨ε₂, hε₂, fun ε hε hle => ?_⟩
  obtain ⟨P, hP0, hP1, hlk⟩ := h'' ε hε hle
  exact ⟨P, hP0.trans h0.symm, hP1.trans (funext fun t => by rw [h0, h1]; rfl), hlk⟩

/-- **Every link has symmetrically coloured invariants.** -/
theorem exists_isSymmetricColouredHomfly {p : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p) :
    ∃ P, IsSymmetricColouredHomfly L P := by
  obtain ⟨L', hL, hsl⟩ := exists_framing_zero L
  obtain ⟨E, hE⟩ := exists_isTubularFamily L'
  obtain ⟨hq, -⟩ := admissible_and_injective_eval₂ SymColour.transcendental_q
  have hz : IsUnit ((AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField)) :=
    isUnit_iff_ne_zero.2 (SymColour.sub_inv_ne_zero_of_transcendental SymColour.transcendental_q)
  choose Q hQ using fun r =>
    Annulus.exists_isIdempotentClosure 1 AQField.a⁻¹ AQField.q hq (symmetricColour r)
  exact ⟨_, fun r => ⟨L', hL, hsl, E, hE, Q r, planeValue 1 AQField.a⁻¹ hz, hQ r,
    planeValue_empty _ _ hz, rfl⟩⟩

/-- The value of the unknot is not zero. -/
theorem symmetricUnknotValue_ne_zero (r : ℕ) : symmetricUnknotValue r ≠ 0 := by
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with ht
  have hne := (transcendental_int_unit_pow (u := t) SymColour.transcendental_t.1).2
  have hsub : ∀ (i j : ℤ), 0 < i + j → ∀ w : AQFieldˣ, AQField.a ^ i * AQField.q ^ j = w →
      (w : AQField) - ((w⁻¹ : AQFieldˣ) : AQField) ≠ 0 := by
    rintro i j hij _ rfl
    obtain ⟨m, hm⟩ : ∃ m : ℕ, i + j = m := ⟨(i + j).toNat, (Int.toNat_of_nonneg hij.le).symm⟩
    have h := SymColour.specialises_zpow_mul t 1 i j
    rw [one_mul, hm, zpow_natCast, Units.val_pow_eq_pow_val] at h
    rw [Units.val_inv_eq_inv_val]
    refine (h.sub (h.inv (pow_ne_zero _ t.ne_zero))).ne_zero fun e => hne (2 * m) (by omega) ?_
    have h2 := congrArg (· * (t : RatFunc ℚ) ^ m) e
    simp only [sub_mul, zero_mul, inv_mul_cancel₀ (pow_ne_zero m t.ne_zero), sub_eq_zero] at h2
    rw [two_mul, pow_add]
    exact h2
  refine Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero (hsub 1 i (by omega) _ ?_)
    (hsub 0 (i + 1 : ℕ) (by omega) _ ?_) <;> simp only [zpow_one, zpow_zero, one_mul, zpow_natCast]

/-- **Every link has reduced symmetrically coloured invariants.** -/
theorem exists_isReducedSymmetricColouredHomfly {p : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p) :
    ∃ P, IsReducedSymmetricColouredHomfly L P := by
  obtain ⟨P, hP⟩ := exists_isSymmetricColouredHomfly L
  refine ⟨fun r => P r / symmetricUnknotValue r, ?_⟩
  show IsSymmetricColouredHomfly L fun r => P r / symmetricUnknotValue r * symmetricUnknotValue r
  convert hP using 1
  funext r
  exact div_mul_cancel₀ _ (symmetricUnknotValue_ne_zero r)

/-- The framed HOMFLY value at `x = 1`, `v`, `s = q` of the cable of a word on `k` strands by `m`
strands, with a symmetriser in the cables of the strands `f c`. -/
def rowCableTrace {K : Type*} [Field K] (v q : Kˣ) (m : ℕ) {k p : ℕ}
    (w : List (Fin (k - 1) × Bool)) (f : Fin p → Fin k) : K :=
  skeinTrace 1 v q (m * k)
    ((List.ofFn fun c => SkeinAlgebra.shiftAlg _ _ (cableOffset (fun _ => m) (Equiv.refl _) (f c))
        (cableOffset_add_le (by simp [mul_comm]) _ _) (rowSym q m)).prod *
      SkeinAlgebra.ofBraid _ _
        (cableBraid (fun _ => m) (by simp [mul_comm]) w (Equiv.refl _)))

/-- A homomorphism of the coefficients on a multiple of an element of Aiston and Morton. -/
theorem mapRingHom_inv_smul_aistonMortonSum {R S : Type*} [CommRing R] [Field S] (h : R →+* S)
    (c x s : Rˣ) (μ : YoungDiagram) :
    MonoidAlgebra.mapRingHom _ h ((↑c⁻¹ : R) • aistonMortonSum x s μ) =
      ((Units.map (h : R →* S) c : Sˣ) : S)⁻¹ •
        aistonMortonSum (Units.map (h : R →* S) x) (Units.map (h : R →* S) s) μ := by
  have hsmul : ∀ (t : R) (a : MonoidAlgebra R (BraidGroup μ.cells.card)),
      MonoidAlgebra.mapRingHom _ h (t • a) = h t • MonoidAlgebra.mapRingHom _ h a :=
    fun t a => by induction a using MonoidAlgebra.induction_linear <;> simp_all [smul_add]
  rw [hsmul, mapRingHom_aistonMortonSum, map_units_inv]
  rfl

/-- One element of a ring of coefficients gives the traces of multiples of an element of Aiston
and Morton in some cables in two fields. -/
theorem exists_map_eq_cableRowTrace {Λ K G : Type*} [CommRing Λ] [Field K] [Field G]
    (f : Λ →+* K) (g : Λ →+* G) {xΛ vΛ sΛ cΛ : Λˣ} (hz : IsUnit ((sΛ : Λ) - ↑sΛ⁻¹))
    (hv : IsUnit (1 - (vΛ : Λ) ^ 2)) {x v s c : Kˣ} {y v' s' c' : Gˣ}
    (hxf : Units.map (f : Λ →* K) xΛ = x) (hvf : Units.map (f : Λ →* K) vΛ = v)
    (hsf : Units.map (f : Λ →* K) sΛ = s) (hcf : Units.map (f : Λ →* K) cΛ = c)
    (hxg : Units.map (g : Λ →* G) xΛ = y) (hvg : Units.map (g : Λ →* G) vΛ = v')
    (hsg : Units.map (g : Λ →* G) sΛ = s') (hcg : Units.map (g : Λ →* G) cΛ = c')
    (μ : YoungDiagram) {M p : ℕ} (o : Fin p → ℕ) (ho : ∀ j, o j + μ.cells.card ≤ M)
    (T : BraidGroup M) :
    ∃ d : Λ, f d = skeinTrace x v s M ((List.ofFn fun j => SkeinAlgebra.shiftAlg _ _ (o j) (ho j)
          ((c : K)⁻¹ • braidSkeinClass _ _ _ (aistonMortonSum x s μ))).prod *
        SkeinAlgebra.ofBraid _ _ T) ∧
      g d = skeinTrace y v' s' M ((List.ofFn fun j => SkeinAlgebra.shiftAlg _ _ (o j) (ho j)
          ((c' : G)⁻¹ • braidSkeinClass _ _ _ (aistonMortonSum y s' μ))).prod *
        SkeinAlgebra.ofBraid _ _ T) := by
  subst hxf hvf hsf hcf hxg hvg hsg hcg
  obtain ⟨d, hd, hd'⟩ := exists_map_eq_skeinTrace f g xΛ vΛ sΛ hz hv M
    ((List.ofFn fun j : Fin p => MonoidAlgebra.mapDomainAlgHom Λ Λ
        (BraidGroup.shiftHom (o j) (ho j)) ((↑cΛ⁻¹ : Λ) • aistonMortonSum xΛ sΛ μ)).prod *
      MonoidAlgebra.single T 1)
  rw [mapRingHom_cableProd, braidSkeinClass_cableProd] at hd hd'
  simp only [mapRingHom_inv_smul_aistonMortonSum, map_smul (braidSkeinClass _ _ _)] at hd hd'
  exact ⟨d, hd, hd'⟩

/-- **The specialisation of the invariant of a link.** Let the framed closure of `w` be the link
with framing zero.  At `a = u ^ n`, `q = u` the invariant of colour `S^r` is the value of the
cable with one symmetriser on every cycle. -/
theorem specialises_rowCableTrace {p : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    {P : ℕ → AQField} (hP : IsSymmetricColouredHomfly L P) {k : ℕ}
    {w : List (Fin (k - 1) × Bool)} {e : Fin p → ReshetikhinTuraev.Component w}
    (hfc : IsFramedClosure w ⟨L.toSphere, fun _ => 0⟩ e) (r : ℕ) {F : Type*} [Field F]
    [Algebra ℚ F] {u : Fˣ} (hu : @Transcendental ℤ F _ _ (Ring.toIntAlgebra _) (u : F)) {n : ℕ}
    (hn : 0 < n) :
    ∃ f : Fin p → Fin k, (∀ j, ∃! c, (strandPerm w).SameCycle (f c) j) ∧
      Specialises (SymColour.powHom u (n : ℤ)) (P r) (rowCableTrace (u ^ n)⁻¹ u r w f) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  obtain ⟨L', hL, hsl, E, hE, Q, X, ⟨α, hα, hQ⟩, hX, hy⟩ := hP r
  obtain ⟨f, L₀, h₀, -, hΓ⟩ := hfc.exists_isotopicB_upright (K := L') (by rw [hL]) fun c =>
    hsl c _ rfl rfl
  refine ⟨f, h₀.1, ?_⟩
  rw [show r = (symmetricColour r).cells.card from (card_symmetricColour r).symm] at hy ⊢
  generalize hμ : symmetricColour r = μ at *
  have hcells : ∀ c ∈ μ, c.1 = 0 := fun c hc => SymColour.fst_eq_zero_of_mem (hμ ▸ hc)
  -- the parameters and their values
  have hqF := SymColour.transcendental_q
  have hsF := SymColour.specialises_q u (n : ℤ)
  have hvF : Specialises (powHom u (n : ℤ)) ((AQField.a⁻¹ : AQFieldˣ) : AQField)
      (((u ^ n)⁻¹ : Fˣ) : F) := by
    have h := (SymColour.specialises_a u (n : ℤ)).inv (Units.ne_zero _)
    rwa [zpow_natCast, ← Units.val_inv_eq_inv_val, ← Units.val_inv_eq_inv_val] at h
  have hz : IsUnit ((AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField)) :=
    isUnit_iff_ne_zero.2 (SymColour.sub_inv_ne_zero_of_transcendental hqF)
  have hz' := SymColour.sub_inv_ne_zero_of_transcendental hu
  have hv' : (((u ^ n)⁻¹ : Fˣ) : F) ^ 2 ≠ 1 := fun h => by
    rw [Units.val_inv_eq_inv_val, inv_pow, inv_eq_one, Units.val_pow_eq_pow_val, ← pow_mul] at h
    exact (transcendental_int_unit_pow hu).2 (n * 2) (by omega) h
  have hα' := hα
  rw [aistonMortonElement_eq_skeinClass] at hα'
  replace hα' := braidSkeinClass_mul_self_of_eq _ (Units.val_inv_eq_inv_val _).symm
    (by rw [Units.val_inv_eq_inv_val]) hα'
  obtain ⟨β, hβ, hαβ, hββ⟩ := SymColour.specialises_scalar (x := 1) (x' := 1) hsF hqF hu μ hα'
  obtain ⟨vΛ, hvA, hvK⟩ := exists_specUnit hvF
  obtain ⟨sΛ, hsA, hsK⟩ := exists_specUnit hsF
  obtain ⟨cΛ, hcA, hcK⟩ := exists_specUnit (x := α) (x' := Units.mk0 β hβ) hαβ
  have hzΛ : IsUnit ((sΛ : specRing (powHom u (n : ℤ))) - ↑sΛ⁻¹) :=
    SymColour.isUnit_of_specValue_ne_zero _ (by
      rw [map_sub, map_units_inv (specValue (powHom u (n : ℤ))) sΛ,
        show specValue _ (sΛ : specRing (powHom u (n : ℤ))) = u from congrArg Units.val hsK,
        ← Units.val_inv_eq_inv_val]
      exact hz')
  have hvΛ : IsUnit (1 - (vΛ : specRing (powHom u (n : ℤ))) ^ 2) :=
    SymColour.isUnit_of_specValue_ne_zero _ (by
      rw [map_sub, map_one, map_pow,
        show specValue _ (vΛ : specRing (powHom u (n : ℤ))) = _ from congrArg Units.val hvK,
        sub_ne_zero]
      exact Ne.symm hv')
  -- the element of the cables
  have hM : ∑ _j : Fin k, μ.cells.card = μ.cells.card * k := by simp [mul_comm]
  obtain ⟨c, hc, hc'⟩ := exists_map_eq_cableRowTrace (specRing (powHom u (n : ℤ))).subtype
    (specValue (powHom u (n : ℤ))) hzΛ hvΛ (map_one _) hvA hsA hcA (map_one _) hvK hsK hcK μ
    (fun j : Fin p => cableOffset (fun _ => μ.cells.card) (Equiv.refl _) (f j))
    (fun _ => cableOffset_add_le hM _ _)
    (cableBraid (fun _ => μ.cells.card) hM w (Equiv.refl _))
  have hQ' : Q = Annulus.closureLin 1 AQField.a⁻¹ _ μ.cells.card
      ((α : AQField)⁻¹ • aistonMortonSum 1 AQField.q μ) := by
    rw [map_smul, ← inv_smul_smul₀ α.ne_zero Q, hQ, aistonMortonElement, Annulus.closure_mk]
  have hval := apply_satellite_eq_skeinTrace 1 AQField.a⁻¹ AQField.q hz
    (by rw [Units.val_inv_eq_inv_val]) SymColour.inv_a_sq_ne_one X
    (SymColour.apply_mk_eq_planeInvariant 1 AQField.a⁻¹ hz X hX) hE h₀ hΓ (fun _ => μ.cells.card)
    (fun _ => rfl) hM (fun _ => μ.cells.card) (fun _ => rfl)
    (fun _ => (α : AQField)⁻¹ • aistonMortonSum 1 AQField.q μ) fun _ => cableOffset_add_le hM _ _
  simp only [map_smul (braidSkeinClass _ _ _)] at hval
  rw [← hy, hQ', hval, ← hc]
  suffices e : rowCableTrace (u ^ n)⁻¹ u μ.cells.card w f = specValue _ c by
    rw [e]
    exact SymColour.specialises_specValue _ c
  rw [hc', rowCableTrace]
  have hne : braidSkeinClass ((1 : Fˣ) : F)⁻¹ ((u : F) - (u : F)⁻¹) _
      (aistonMortonSum 1 u μ) ≠ 0 := fun h => (exists_smul_mul_self (1 : Fˣ) u
        (z := (u : F) - (u : F)⁻¹) (by rw [Units.val_inv_eq_inv_val]) hu μ).1 (by
          convert h using 3; rw [Units.val_inv_eq_inv_val])
  rw [← smul_aistonMortonSum_row u (fun i hi h => (transcendental_int_unit_pow hu).2 (2 * i)
    (by omega) (by rwa [pow_mul])) hcells hne hββ]
  simp only [map_smul, Units.val_mk0]

end QuiverSeries.SkeinModel
