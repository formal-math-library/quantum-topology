/-
Lemmas only: parities, squares and the Leibniz rule for the absolute signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Count
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.LowerUnit
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.TriangleSign
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.TriangleAntichain
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.MultiDiagrams
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.EvenCorner
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.WeightedSquare

/-!
# Squares and the Leibniz rule for the absolute signs

The families of a multi-diagram cross, so their rigid discs and triangles have absolute signs.
Twisted by any character of classes these change the parities of the corners as they should, and the
matrix of the discs squares to zero.  The triangles obey the Leibniz rule: at each first corner this
is the rule of a coherent system for which that corner is even.

## Main results

* `RefinedNotions.SignedNaturality.parity_discs`, `RefinedNotions.SignedNaturality.parity_triangles`:
  parities.
* `RefinedNotions.SignedNaturality.finsum_discs_mul_discs_eq_zero`: the square.
* `RefinedNotions.SignedNaturality.leibniz_absoluteRule`: the Leibniz rule.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FarFloer.Signs
open FloerTheory.TriangleLevels
open FloerAnalysis.Degeneration (Disc)
open FloerAnalysis.Orientation (IsTamedPath)
open FurtherProofs.FloerNaturality (IsDiscSetting IsProductSetting)
open FurtherTheory.FloerNaturality (injective_three)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N}

variable (χ : ClassCharacter D.Surface D.d) {m : Fin D.k} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData D} {i j l : Fin N}

/-- A disc with a sign changes the parity. -/
theorem parity_of_disc_ne_zero {hij : i ≠ j} {P : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    {x y : D.Generator i j} {t : Disc (D.curve i) (D.curve j) P x y}
    (h : (absoluteRule D.Surface D.d).disc t ≠ 0) :
    (absoluteRule D.Surface D.d).parity _ _ y = (absoluteRule D.Surface D.d).parity _ _ x + 1 := by
  have hC := areCrossing_comp_curve (D := D) (injective_pair_iff_ne.2 hij)
  have h01 : (0 : Fin 2) < 1 := by decide
  have hP' : P ∈ {J | (Δ.pairData i j hij).IsPath J} := hP.path
  have e := absoluteRule_disc hC h01 (𝒥 := {J | (Δ.pairData i j hij).IsPath J})
    (fun J hJ => isTamedPath_of_isPath hJ) hP' t
  have h' := (ZMod.intCast_eq_zero_iff_even).2 <| even_one_add_levels_of_diskSign_ne_zero _
    (hC.extendsLocally_tori h01) (fun J hJ => isTamedPath_of_isPath hJ) (e ▸ h)
  push_cast at h'
  have h₂ : (2 : ZMod 2) = 0 := rfl
  change endParity ((hC.tori h01).angle y.1) = endParity ((hC.tori h01).angle x.1) + 1
  change 1 + endParity ((hC.tori h01).angle x.1) + endParity ((hC.tori h01).angle y.1) = 0 at h'
  linear_combination h' - (endParity ((hC.tori h01).angle x.1) + 1) * h₂

/-- **Discs change the parity.** -/
theorem parity_discs {hij : i ≠ j} {P : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    {x y : D.Generator i j} (h : ((absoluteRule _ _).twist χ).discs m P x y ≠ 0) :
    (absoluteRule D.Surface D.d).parity _ _ y = (absoluteRule D.Surface D.d).parity _ _ x + 1 := by
  obtain ⟨t, ht⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  exact parity_of_disc_ne_zero hP (right_ne_zero_of_mul ht)

/-- **The parity of a product.** -/
theorem parity_triangles {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 J i j l K) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l}
    (h : ((absoluteRule _ _).twist χ).triangles m K x y v ≠ 0) :
    (absoluteRule D.Surface D.d).parity _ _ v = (absoluteRule D.Surface D.d).parity _ _ x +
      (absoluteRule D.Surface D.d).parity _ _ y + D.d := by
  obtain ⟨t, ht⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  replace ht := right_ne_zero_of_mul ht
  obtain ⟨hC, P, hP⟩ : AreCrossing ![D.curve i, D.curve j, D.curve l] ∧
      ∃ P, IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) P :=
    not_not.1 fun hc => ht (dif_neg hc)
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  obtain ⟨O, hO⟩ := FloerTheory.InfinityPrime.exists_triangleOrientation_sign
    (hC.extendsLocally_triple h01 h12) (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d)
    (isTriangleSignSystem_triangleSigns D.d) (P₁ := {J | IsTamedPath _ _ J})
    (P₂ := {J | IsTamedPath _ _ J}) (P₃ := {J | IsTamedPath _ _ J}) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) hP P P
  have hK' := FloerTheory.InfinityPrime.mem_tamedFamilies Δ hK
  have e := absoluteRule_triangle hC h01 h12 O hP hK' hK' t.1 fun r β => hO _ K r β
  obtain ⟨r, b, hr, hb, he⟩ :=
    FloerTheory.RectangleSigns.exists_evenFraming_of_triangleSign O (e ▸ ht)
  have hp := FloerTheory.RectangleSigns.triangleParity_eq_of_framing
    (isTriangleSignSystem_triangleSigns D.d)
    (I := fun a b c => endParity a + endParity b + endParity c + D.d)
    (fun a b c ha hb hc S f hS hf => FloerTheory.RectangleSigns.triangleParity_eq ha hb hc hS hf)
    (hC.extendsLocally_triple h01 h12) hK' hr hb
  rw [ZMod.natCast_eq_zero_iff_even.2 he] at hp
  have h₂ : (2 : ZMod 2) = 0 := rfl
  change endParity ((hC.tori (h01.trans h12)).angle v.1) = endParity ((hC.tori h01).angle x.1) +
    endParity ((hC.tori h12).angle y.1) + D.d
  change endParity ((hC.tori h01).angle x.1) + endParity ((hC.tori h12).angle y.1) +
    endParity ((hC.tori (h01.trans h12)).angle v.1) + D.d = 0 at hp
  linear_combination hp - (endParity ((hC.tori h01).angle x.1) +
    endParity ((hC.tori h12).angle y.1) + D.d) * h₂

/-- **The matrix of the discs squares to zero.** -/
theorem finsum_discs_mul_discs_eq_zero (hk : D.k = 1) {hij : i ≠ j} {P : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) {f : Flavour} {S : Set (D.Generator i j)}
    (hS : IsDiscSetting (D.pair i j hij) f S)
    {x z : D.Generator i j} (hx : x ∈ S) (hz : z ∈ S) :
    ∑ᶠ y, ((absoluteRule _ _).twist χ).discs m P x y *
      ((absoluteRule _ _).twist χ).discs m P y z = 0 := by
  have hC := areCrossing_comp_curve (D := D) (injective_pair_iff_ne.2 hij)
  have h01 : (0 : Fin 2) < 1 := by decide
  have h𝒥 : ∀ J ∈ {J | (Δ.pairData i j hij).IsPath J},
      IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J :=
    fun J hJ => isTamedPath_of_isPath hJ
  have hP' : P ∈ {J | (Δ.pairData i j hij).IsPath J} := hP.path
  have ho (a b : D.Generator i j) := finsum_congr fun t : {t : Disc (D.curve i) (D.curve j) P a b //
      IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) t.1.1 0} =>
    congrArg ((χ.disc t.1.1.1 : ℤ) * ·) (absoluteRule_disc hC h01 h𝒥 hP' t.1)
  refine (finsum_congr fun y => congrArg₂ (· * ·) (ho x y) (ho y z)).trans ?_
  exact finsum_levelCount_mul_levelCount_eq_zero (Δ.pairData i j hij) hk (fun _ h => h)
    (orientationOfSigns (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d)
      (hC.extendsLocally_tori h01) h𝒥) (by norm_num) ENNReal.ofNat_ne_top hP.path
    hP.isMinusRegular hS (κ := fun {x y} φ => χ.disc (x := x) (x' := y) φ)
    (fun φ ψ => by rw [χ.disc_juxtapose, Units.val_mul]) hx hz

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A sign that an odd change of parity carries. -/
theorem neg_one_pow_mul_eq (p : ZMod 2) {q q' : ZMod 2} {a : ℤ} (h : a ≠ 0 → q' = q + 1) :
    (-1) ^ p.val * a = (-1) ^ (p * (q + q')).val * a := by
  by_cases ha : a = 0
  · rw [ha, mul_zero, mul_zero]
  · rw [h ha, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, mul_one]

/-- **The signs over a class of index one cancel** at three corners. -/
theorem finsum_configurationSign_eq_zero (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {J : Fin N → Fin N → D.PathOn} (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
    (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 i l hil (J i l))
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} {ψ : D.TriClass x y v}
    (hψ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 1)
    [Finite {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = ψ}] :
    ∑ᶠ t : {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = ψ}, configurationSign
        (fun x x' (t : Disc (D.curve i) (D.curve j) (J i j) x x') =>
          (absoluteRule D.Surface D.d).disc t)
        (fun y y' (t : Disc (D.curve j) (D.curve l) (J j l) y y') =>
          (absoluteRule D.Surface D.d).disc t)
        (fun v v' (t : Disc (D.curve i) (D.curve l) (J i l) v v') =>
          (absoluteRule D.Surface D.d).disc t)
        (fun x y v (t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v) =>
          (absoluteRule D.Surface D.d).triangle t)
        (fun x => (-1) ^ ((absoluteRule D.Surface D.d).parity _ _ x).val) x y v t.1 = 0 := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hC := areCrossing_comp_curve (D := D) (injective_three hij hjl hil)
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have p₁ : J i j ∈ {P | (Δ.pairData i j hij).IsPath P} := h₁.path
  have p₂ : J j l ∈ {P | (Δ.pairData j l hjl).IsPath P} := h₂.path
  have p₃ : J i l ∈ {P | (Δ.pairData i l hil).IsPath P} := h₃.path
  obtain ⟨obc, O, hO, hbc⟩ := exists_triangleOrientation_even (hC.extendsLocally_triple h01 h12)
    (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d)
    (isTriangleSignSystem_triangleSigns D.d) (P₁ := {P | (Δ.pairData i j hij).IsPath P})
    (P₂ := {P | (Δ.pairData j l hjl).IsPath P}) (P₃ := {P | (Δ.pairData i l hil).IsPath P})
    (fun _ h => isTamedPath_of_isPath h) (fun _ h => isTamedPath_of_isPath h)
    (fun _ h => isTamedPath_of_isPath h) (isTamedPath_of_isPath p₁) (J j l) (J i l) x
  have hK' := FloerTheory.InfinityPrime.mem_tamedFamilies Δ hK
  have h := finsum_signOf_eq_zero_of_isRegularFamily Δ hij hjl hil hp hp' h₁ h₂ h₃ hK hk O hK' hψ
  have e₁ {x x' : D.Generator i j} (t : Disc (D.curve i) (D.curve j) (J i j) x x') :=
    absoluteRule_disc hC h01 (fun _ h => isTamedPath_of_isPath h) p₁ t
  have e₂ {y y' : D.Generator j l} (t : Disc (D.curve j) (D.curve l) (J j l) y y') :=
    absoluteRule_disc hC h12 (fun _ h => isTamedPath_of_isPath h) p₂ t
  have e₃ {v v' : D.Generator i l} (t : Disc (D.curve i) (D.curve l) (J i l) v v') :=
    absoluteRule_disc hC (h01.trans h12) (fun _ h => isTamedPath_of_isPath h) p₃ t
  have e {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      (t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v) :=
    absoluteRule_triangle hC h01 h12 O (isTamedPath_of_isPath p₁) hK' hK' t fun r β => hO _ K r β
  refine (finsum_congr fun t => ?_).trans h
  obtain ⟨((⟨x', t, s⟩ | ⟨y', t, s⟩) | ⟨v', s, t⟩), -⟩ := t
  · exact congrArg₂ (· * ·) (e₁ t) (e s)
  · have hx : O.degree x = 0 := O.degree_eq_zero x rfl
    have key : (-1) ^ ((absoluteRule D.Surface D.d).parity _ _ x).val *
        (absoluteRule D.Surface D.d).disc t =
          obc.diskSign (x := y) (y := y') (J j l) t.1.1 t.2.1 :=
      (neg_one_pow_mul_eq (endParity ((hC.tori h01).angle x.1)) (parity_of_disc_ne_zero h₂)).trans
        ((hbc (y := y) (y' := y') t.1.1 (J j l) t.2.1).trans (congrArg (_ * ·) (e₂ t).symm)).symm
    refine (mul_assoc _ _ _).symm.trans ((congrArg₂ (· * ·) key (e s)).trans ?_)
    change _ = (-1) ^ (O.degree x).val * _
    rw [hx, ZMod.val_zero, pow_zero, one_mul]
    rfl
  · exact congrArg Neg.neg (congrArg₂ (· * ·) (e s) (e₃ t))

/-- **The Leibniz rule.** -/
theorem leibniz_absoluteRule {J : Fin N → Fin N → D.PathOn} {f₁ f₂ f₃ : Flavour}
    {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f₃ S₁ S₂ S₃) (h₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j))
    (h₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l)) (h₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l))
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (hx : x ∈ S₁) (hy : y ∈ S₂) (hv : v ∈ S₃) :
    ∑ᶠ x', ((absoluteRule _ _).twist χ).discs m (J i j) x x' *
        ((absoluteRule _ _).twist χ).triangles m K x' y v +
      (-1) ^ ((absoluteRule D.Surface D.d).parity _ _ x).val *
        ∑ᶠ y', ((absoluteRule _ _).twist χ).discs m (J j l) y y' *
          ((absoluteRule _ _).twist χ).triangles m K x y' v =
      ∑ᶠ v', ((absoluteRule _ _).twist χ).triangles m K x y v' *
        ((absoluteRule _ _).twist χ).discs m (J i l) v' v := by
  have : Finite (D.Generator i j) := (D.pair i j H.ne.1).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l H.ne.2.1).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l H.ne.2.2).finite_generator
  have h := convolve_weightCounts (R := ℤ) (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.transverse i j H.ne.1) (D.transverse j l H.ne.2.1)
    (D.transverse i l H.ne.2.2)
    (a := fun x x' (t : Disc (D.curve i) (D.curve j) (J i j) x x') =>
      ((absoluteRule _ _).twist χ).disc t)
    (b := fun y y' (t : Disc (D.curve j) (D.curve l) (J j l) y y') =>
      ((absoluteRule _ _).twist χ).disc t)
    (c := fun v v' (t : Disc (D.curve i) (D.curve l) (J i l) v v') =>
      ((absoluteRule _ _).twist χ).disc t)
    (s := fun x y v (t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v) =>
      ((absoluteRule _ _).twist χ).triangle t)
    (κ := fun x => (-1) ^ ((absoluteRule D.Surface D.d).parity _ _ x).val)
    (levelEndsAt_of_antichain Δ H.ne.1 H.ne.2.1 H.ne.2.2
      (by norm_num) ENNReal.ofNat_ne_top h₁ h₂ h₃ hK H.one m H.fst.antichain H.fst.closed
      H.snd.antichain H.snd.closed H.top.antichain H.top.closed H.triangles hx hy hv) 0
    (fun ψ hψ _ _ => ?_)
  · simp only [FlavourLevels.convolve, Finset.Icc_self, Finset.sum_singleton, sub_self] at h
    exact h
  · have h' := finsum_configurationSign_eq_zero H.one H.ne.1 H.ne.2.1 H.ne.2.2 h₁ h₂ h₃ hK hψ
    refine (finsum_congr fun t => ?_).trans ((mul_finsum _ (χ.triangle (x := x) (y := y) (v := v)
      ψ : ℤ)).symm.trans ((congrArg _ h').trans (mul_zero _)))
    obtain ⟨((⟨x', t, s⟩ | ⟨y', t, s⟩) | ⟨v', s, t⟩), rfl⟩ := t
    · have e := congrArg ((↑) : ℤˣ → ℤ) (χ.triangle_first (x := x) (x' := x') (y := y) (v := v)
        t.1.1 s.1.1)
      rw [Units.val_mul] at e
      exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·) e.symm rfl)
    · have e := congrArg ((↑) : ℤˣ → ℤ) (χ.triangle_second (x := x) (y := y) (y' := y') (v := v)
        t.1.1 s.1.1)
      rw [Units.val_mul] at e
      exact (congrArg₂ (· * ·) rfl ((mul_mul_mul_comm _ _ _ _).trans
        (congrArg₂ (· * ·) e.symm rfl))).trans (mul_left_comm _ _ _)
    · have e := congrArg ((↑) : ℤˣ → ℤ) (χ.triangle_third (x := x) (y := y) (v := v) (v' := v')
        s.1.1 t.1.1)
      rw [Units.val_mul] at e
      exact (congrArg Neg.neg ((mul_mul_mul_comm _ _ _ _).trans
        (congrArg₂ (· * ·) e.symm rfl))).trans (mul_neg _ _).symm

end RefinedNotions.SignedNaturality
