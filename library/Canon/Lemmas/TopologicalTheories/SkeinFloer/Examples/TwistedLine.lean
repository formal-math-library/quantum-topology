/-
Vanishing cycles of a square along a punctured line, twisted by the coordinate of the line.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.QuadraticStalk
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GermElement
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The twist along a clean critical line

On `ℂ × ℂ` let `f (x, y) = y ^ 2`, with critical line `y = 0`, punctured at `x = 0`.  The sheaf in
degree `-1` of the vanishing cycles twisted by the square roots of `x` has no non-zero global
section, while with constant twist it has one.

## Main results

* `FarTopology.SkeinFloer.twistedLine_section_eq_zero`.
* `FarTopology.SkeinFloer.exists_untwistedLine_section_ne_zero`.
-/

open AlgebraicTopology Metric Set Topology TopologicalSpace CategoryTheory Limits
  TopCat.Sheaf.Microlocal Opposite

noncomputable section

namespace FarTopology.SkeinFloer

/-- The punctured line. -/
abbrev puncturedLine : TopCat.{0} := TopCat.of {x : Fin 1 → ℂ // x 0 ≠ 0}

/-- The punctured line inside the critical line of `y ^ 2`. -/
def puncturedLineIncl : puncturedLine ⟶ squaresSpace 1 1 :=
  TopCat.ofHom ⟨fun x => (x.1, 0), by fun_prop⟩

/-- The coordinate of the line, the twist. -/
abbrev lineCoordinate : squaresSpace 1 1 → ℂ := fun u => u.1 0

variable (k : Type) [Field k] (φ : squaresSpace 1 1 → ℂ)

/-- The element given by a root of the twist on an open set. -/
def lineElement (O : Opens (squaresSpace 1 1)) (r : C(O, ℂ)) (hr : ∀ u, r u ^ 2 = φ u.1)
    (h0 : ∀ u, r u ≠ 0) (x : puncturedLine) (hx : puncturedLineIncl x ∈ O) :
    (moduleStalk k x).obj ((twistedVanishingCycles k (sumSquares 1 1) φ puncturedLineIncl
      2).homology (-1)) :=
  localConeClass k (sumSquares 1 1) φ puncturedLineIncl 2
    (show (2 : ℤ) - 1 + -1 = ((1 : ℕ) : ℤ) - 1 by norm_num) O hx
    (sheetGenerator k (sumSquares 1 1) r hr h0 (squaresCoord O) fun _ => rfl)

variable {φ}

/-- The element generates freely. -/
theorem bijective_smul_lineElement (O : Opens (squaresSpace 1 1)) (r : C(O, ℂ))
    (hr : ∀ u, r u ^ 2 = φ u.1) (h0 : ∀ u, r u ≠ 0) (x : puncturedLine)
    (hx : puncturedLineIncl x ∈ O) :
    Function.Bijective fun a : k => a • lineElement k φ O r hr h0 x hx := by
  refine localConeClass_smul_bijective k _ φ puncturedLineIncl 2 _ hx _ fun V hV => ?_
  obtain ⟨W, hxW, hWV, hW, hbox⟩ := exists_isCoordBox_sumSquares k x.1
    (Filter.inter_mem (V.isOpen.mem_nhds hV) (O.isOpen.mem_nhds hx))
  have hWO : W ≤ O := fun u hu => (hWV hu).2
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  let r' : C(W, ℂ) := r.comp ⟨Set.inclusion hWO, continuous_inclusion hWO⟩
  refine ⟨W, hWO, fun u hu => (hWV hu).1, hxW, ?_⟩
  rw [localConeRes_sheetGenerator r hr h0 hWO r' (fun u => hr _) (fun u => h0 _) (fun _ => rfl)
    (squaresCoord O) (fun _ => rfl) (squaresCoord W) (fun _ => rfl) fun _ => rfl]
  exact bijective_smul_sheetGenerator r' (fun u => hr _) (fun u => h0 _) hW hbox

/-- Roots which agree near a point give the same element, opposite roots opposite ones. -/
theorem lineElement_eq_smul (O O' W : Opens (squaresSpace 1 1)) (hW : W ≤ O) (hW' : W ≤ O')
    (r : C(O, ℂ)) (hr : ∀ u, r u ^ 2 = φ u.1) (h0 : ∀ u, r u ≠ 0)
    (r' : C(O', ℂ)) (hr' : ∀ u, r' u ^ 2 = φ u.1) (h0' : ∀ u, r' u ≠ 0)
    (x : puncturedLine) (hx : puncturedLineIncl x ∈ W) (σ : Bool)
    (h : ∀ u : W, r' ⟨u.1, hW' u.2⟩ = bif σ then r ⟨u.1, hW u.2⟩ else -r ⟨u.1, hW u.2⟩) :
    lineElement k φ O' r' hr' h0' x (hW' hx) =
      bif σ then lineElement k φ O r hr h0 x (hW hx) else -lineElement k φ O r hr h0 x (hW hx) := by
  let rW : C(W, ℂ) := r.comp ⟨Set.inclusion hW, continuous_inclusion hW⟩
  simp only [lineElement]
  cases σ
  · rw [cond_false, ← localConeClass_res k _ φ _ _ _ hW' hx,
      ← localConeClass_res k _ φ _ _ _ hW hx,
      localConeRes_sheetGenerator r hr h0 hW rW (fun u => hr _) (fun u => h0 _) (fun _ => rfl)
        (squaresCoord O) (fun _ => rfl) (squaresCoord W) (fun _ => rfl) fun _ => rfl,
      localConeRes_sheetGenerator r' hr' h0' hW' (-rW) (fun u => (neg_sq _).trans (hr _))
        (fun u => neg_ne_zero.2 (h0 _)) (fun u => (h u).symm)
        (squaresCoord O') (fun _ => rfl) (squaresCoord W) (fun _ => rfl) fun _ => rfl,
      sheetGenerator_neg rW (fun u => hr _) (fun u => h0 _), map_neg]
  · rw [cond_true, ← localConeClass_res k _ φ _ _ _ hW' hx,
      ← localConeClass_res k _ φ _ _ _ hW hx,
      localConeRes_sheetGenerator r hr h0 hW rW (fun u => hr _) (fun u => h0 _) (fun _ => rfl)
        (squaresCoord O) (fun _ => rfl) (squaresCoord W) (fun _ => rfl) fun _ => rfl,
      localConeRes_sheetGenerator r' hr' h0' hW' rW (fun u => hr _)
        (fun u => h0 _) (fun u => (h u).symm)
        (squaresCoord O') (fun _ => rfl) (squaresCoord W) (fun _ => rfl) fun _ => rfl]

/-- Over a connected open part a section is one multiple of the element. -/
theorem exists_germ_eq_smul_lineElement (O : Opens (squaresSpace 1 1)) (r : C(O, ℂ))
    (hr : ∀ u, r u ^ 2 = φ u.1) (h0 : ∀ u, r u ≠ 0)
    (hO : IsPreconnected {x : puncturedLine | puncturedLineIncl x ∈ O})
    (t : ((twistedVanishingCycles k (sumSquares 1 1) φ puncturedLineIncl
      2).homology (-1)).presheaf.obj (op ⊤)) :
    ∃ a : k, ∀ (x : puncturedLine) (hx : puncturedLineIncl x ∈ O),
      ((twistedVanishingCycles k (sumSquares 1 1) φ puncturedLineIncl 2).homology
        (-1)).presheaf.germ ⊤ x trivial t = a • lineElement k φ O r hr h0 x hx := by
  let H := (twistedVanishingCycles k (sumSquares 1 1) φ puncturedLineIncl 2).homology (-1)
  obtain ⟨s, hs⟩ := exists_section_localConeClass k (sumSquares 1 1) φ puncturedLineIncl 2
    (show (2 : ℤ) - 1 + -1 = ((1 : ℕ) : ℤ) - 1 by norm_num) O
    (sheetGenerator k (sumSquares 1 1) r hr h0 (squaresCoord O) fun _ => rfl)
  have : PreconnectedSpace {x : puncturedLine // puncturedLineIncl x ∈ O} :=
    Subtype.preconnectedSpace hO
  let c : {x : puncturedLine // puncturedLineIncl x ∈ O} → k := fun x =>
    ((bijective_smul_lineElement k O r hr h0 x.1 x.2).2 (H.presheaf.germ ⊤ x.1 trivial t)).choose
  have hc : ∀ x, c x • lineElement k φ O r hr h0 x.1 x.2 = H.presheaf.germ ⊤ x.1 trivial t :=
    fun x => ((bijective_smul_lineElement k O r hr h0 x.1 x.2).2
      (H.presheaf.germ ⊤ x.1 trivial t)).choose_spec
  have hlc : IsLocallyConstant c := (IsLocallyConstant.iff_exists_open c).2 fun x => by
    have e : H.presheaf.germ ⊤ x.1 trivial t =
        H.presheaf.germ ((Opens.map puncturedLineIncl).obj O) x.1 x.2 (c x • s) := by
      rw [map_smul, ← hc x, lineElement, hs x.1 x.2]; rfl
    obtain ⟨W, hxW, i₁, i₂, he⟩ := H.presheaf.germ_eq (U := ⊤) x.1 trivial x.2 _ _ e
    refine ⟨{y | y.1 ∈ W}, W.isOpen.preimage continuous_subtype_val, hxW, fun y hy => ?_⟩
    have e' : H.presheaf.germ ⊤ y.1 trivial t =
        H.presheaf.germ ((Opens.map puncturedLineIncl).obj O) y.1 y.2 (c x • s) :=
      (H.presheaf.germ_res_apply i₁ y.1 hy t).symm.trans ((congrArg (H.presheaf.germ W y.1 hy)
        he).trans (H.presheaf.germ_res_apply i₂ y.1 hy _))
    rw [map_smul, ← hc y, ← hs y.1 y.2] at e'
    exact (bijective_smul_lineElement k O r hr h0 y.1 y.2).1 e'
  rcases isEmpty_or_nonempty {x : puncturedLine // puncturedLineIncl x ∈ O} with he | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x hx => (he.false ⟨x, hx⟩).elim⟩
  · exact ⟨c x₀, fun x hx =>
      ((hc ⟨x, hx⟩).symm.trans (by rw [hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ x₀]))⟩

/-- The open set over a slit plane. -/
abbrev slitBox (ε : ℂ) : Opens (squaresSpace 1 1) :=
  ⟨{u | ε * u.1 0 ∈ Complex.slitPlane}, Complex.isOpen_slitPlane.preimage (by fun_prop)⟩

/-- The branch `ε' (ε x) ^ (1/2)` of the square root of `x` over a slit plane. -/
def slitRoot (ε ε' : ℂ) : C(slitBox ε, ℂ) :=
  ⟨fun u => ε' * (ε * u.1.1 0) ^ (2⁻¹ : ℂ), continuous_const.mul
    (continuous_iff_continuousAt.2 fun u =>
      (continuousAt_cpow_const u.2).comp
        (f := fun v : slitBox ε => ε * v.1.1 0) (Continuous.continuousAt (by fun_prop)))⟩

/-- A branch squares to the coordinate. -/
theorem slitRoot_sq {ε ε' : ℂ} (h : ε' ^ 2 * ε = 1) (u : slitBox ε) :
    slitRoot ε ε' u ^ 2 = lineCoordinate u.1 := by
  show (ε' * (ε * u.1.1 0) ^ (2⁻¹ : ℂ)) ^ 2 = u.1.1 0
  have := Complex.cpow_nat_inv_pow (ε * u.1.1 0) two_ne_zero
  push_cast at this
  rw [mul_pow, this, ← mul_assoc, h, one_mul]

/-- A branch has no zero. -/
theorem slitRoot_ne_zero {ε ε' : ℂ} (h : ε' ≠ 0) (u : slitBox ε) : slitRoot ε ε' u ≠ 0 :=
  mul_ne_zero h (fun h0 => Complex.slitPlane_ne_zero u.2 (by
    simpa using ((Complex.cpow_eq_zero_iff _ _).1 h0).1))

/-- The part of the punctured line over a slit plane is connected. -/
theorem isPreconnected_slit (ε : ℂ) (hε : ε * ε = 1) :
    IsPreconnected {x : puncturedLine | puncturedLineIncl x ∈ slitBox ε} := by
  let g : Complex.slitPlane → puncturedLine := fun z => ⟨fun _ => ε * z.1,
    mul_ne_zero (left_ne_zero_of_mul_eq_one hε) (Complex.slitPlane_ne_zero z.2)⟩
  have : PreconnectedSpace Complex.slitPlane := Subtype.preconnectedSpace
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
  have hg : range g = {x : puncturedLine | puncturedLineIncl x ∈ slitBox ε} := by
    refine Subset.antisymm ?_ fun x hx => ⟨⟨ε * x.1 0, hx⟩, Subtype.ext (funext fun j => ?_)⟩
    · rintro _ ⟨z, rfl⟩
      show ε * (ε * z.1) ∈ Complex.slitPlane
      rw [← mul_assoc, hε, one_mul]
      exact z.2
    · show ε * (ε * x.1 0) = x.1 j
      rw [← mul_assoc, hε, one_mul, Subsingleton.elim j 0]
  exact hg ▸ isPreconnected_range (by fun_prop)

/-- **The twist by the coordinate leaves no global section.** -/
theorem twistedLine_section_eq_zero (h2 : (2 : k) ≠ 0)
    (t : ((twistedVanishingCycles k (sumSquares 1 1) lineCoordinate puncturedLineIncl
      2).homology (-1)).presheaf.obj (op ⊤)) : t = 0 := by
  let H := (twistedVanishingCycles k (sumSquares 1 1) lineCoordinate puncturedLineIncl 2).homology
    (-1)
  let R := slitRoot 1 1
  let R' := slitRoot (-1) Complex.I
  have hR : ∀ u, R u ^ 2 = lineCoordinate u.1 := slitRoot_sq (by norm_num)
  have hR' : ∀ u, R' u ^ 2 = lineCoordinate u.1 := slitRoot_sq (by simp)
  have h0 : ∀ u, R u ≠ 0 := slitRoot_ne_zero one_ne_zero
  have h0' : ∀ u, R' u ≠ 0 := slitRoot_ne_zero Complex.I_ne_zero
  obtain ⟨a, ha⟩ := exists_germ_eq_smul_lineElement k (slitBox 1) R hR h0
    (isPreconnected_slit 1 (by norm_num)) t
  obtain ⟨b, hb⟩ := exists_germ_eq_smul_lineElement k (slitBox (-1)) R' hR' h0'
    (isPreconnected_slit (-1) (by norm_num)) t
  -- the half planes
  have key : ∀ (σ : Bool) (x : puncturedLine)
      (hx : bif σ then 0 < (x.1 0).im else (x.1 0).im < 0), b = bif σ then a else -a := by
    intro σ x hx
    let W : Opens (squaresSpace 1 1) := ⟨{u | bif σ then 0 < (u.1 0).im else (u.1 0).im < 0}, by
      cases σ
      · exact isOpen_lt (by fun_prop) continuous_const
      · exact isOpen_lt continuous_const (by fun_prop)⟩
    have him : ∀ u ∈ W, (u.1 0).im ≠ 0 := fun u hu => by
      cases σ
      · exact (show (u.1 0).im < 0 from hu).ne
      · exact (show 0 < (u.1 0).im from hu).ne'
    have hW : W ≤ slitBox 1 := fun u hu => Or.inr (by simpa using him u hu)
    have hW' : W ≤ slitBox (-1) := fun u hu => Or.inr (by simpa using him u hu)
    have hxW : puncturedLineIncl x ∈ W := hx
    have hroot : ∀ u : W, R' ⟨u.1, hW' u.2⟩ =
        bif σ then R ⟨u.1, hW u.2⟩ else -R ⟨u.1, hW u.2⟩ := fun u => by
      have hz : u.1.1 0 ≠ 0 := fun h => him u.1 u.2 (by rw [h]; rfl)
      show Complex.I * (-1 * u.1.1 0) ^ (2⁻¹ : ℂ) = bif σ then 1 * (1 * u.1.1 0) ^ (2⁻¹ : ℂ)
        else -(1 * (1 * u.1.1 0) ^ (2⁻¹ : ℂ))
      simp only [neg_one_mul, one_mul]
      rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 hz),
        Complex.cpow_def_of_ne_zero hz]
      have hI : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I :=
        Complex.exp_pi_div_two_mul_I
      have hu := u.2
      cases σ
      · have hlog : Complex.log (-(u.1.1 0)) = Complex.log (u.1.1 0) + Real.pi * Complex.I := by
          apply Complex.ext <;> simp [Complex.log_re, Complex.log_im,
            Complex.arg_neg_eq_arg_add_pi_of_im_neg (show (u.1.1 0).im < 0 from hu)]
        calc Complex.I * Complex.exp (Complex.log (-(u.1.1 0)) * 2⁻¹) =
              Complex.exp (Real.pi / 2 * Complex.I + Complex.log (-(u.1.1 0)) * 2⁻¹) := by
                rw [Complex.exp_add, hI]
          _ = Complex.exp (Complex.log (u.1.1 0) * 2⁻¹ + Real.pi * Complex.I) := by
                rw [hlog]; ring_nf
          _ = _ := by simp [Complex.exp_add, Complex.exp_pi_mul_I]
      · have hlog : Complex.log (-(u.1.1 0)) = Complex.log (u.1.1 0) - Real.pi * Complex.I := by
          apply Complex.ext <;> simp [Complex.log_re, Complex.log_im,
            Complex.arg_neg_eq_arg_sub_pi_of_im_pos (show 0 < (u.1.1 0).im from hu)]
        calc Complex.I * Complex.exp (Complex.log (-(u.1.1 0)) * 2⁻¹) =
              Complex.exp (Real.pi / 2 * Complex.I + Complex.log (-(u.1.1 0)) * 2⁻¹) := by
                rw [Complex.exp_add, hI]
          _ = Complex.exp (Complex.log (u.1.1 0) * 2⁻¹) := by rw [hlog]; ring_nf
          _ = _ := by simp
    have he := lineElement_eq_smul k (slitBox 1) (slitBox (-1)) W hW hW' R hR h0 R' hR' h0' x hxW
      σ hroot
    have hs := (ha x (hW hxW)).symm.trans (hb x (hW' hxW))
    rw [he] at hs
    refine (bijective_smul_lineElement k _ R hR h0 x (hW hxW)).1 ?_
    cases σ
    · simp only [cond_false, smul_neg, neg_smul] at hs ⊢
      rw [hs, neg_neg]
    · exact hs.symm
  have hab : b = a := key true ⟨fun _ => Complex.I, Complex.I_ne_zero⟩ (by simp)
  have hab' : b = -a := key false ⟨fun _ => -Complex.I, neg_ne_zero.2 Complex.I_ne_zero⟩ (by simp)
  have ha0 : a = 0 := (mul_eq_zero.1 (show (2 : k) * a = 0 by
    rw [two_mul]
    nth_rw 1 [hab.symm.trans hab']
    exact neg_add_cancel a)).resolve_left h2
  refine TopCat.Presheaf.section_ext H ⊤ t 0 fun x _ => ?_
  rw [map_zero]
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane x.2 with hx | hx
  · rw [ha x (show 1 * x.1 0 ∈ Complex.slitPlane by rwa [one_mul]), ha0, zero_smul]; rfl
  · rw [hb x (show -1 * x.1 0 ∈ Complex.slitPlane by rwa [neg_one_mul]), hab, ha0, zero_smul]; rfl

/-- **With constant twist there is a non-zero global section.** -/
theorem exists_untwistedLine_section_ne_zero :
    ∃ t : ((twistedVanishingCycles k (sumSquares 1 1) (fun _ => 1) puncturedLineIncl
      2).homology (-1)).presheaf.obj (op ⊤), t ≠ 0 := by
  let r : C((⊤ : Opens (squaresSpace 1 1)), ℂ) := ContinuousMap.const _ 1
  obtain ⟨s, hs⟩ := exists_section_localConeClass k (sumSquares 1 1) (fun _ => 1)
    puncturedLineIncl 2 (show (2 : ℤ) - 1 + -1 = ((1 : ℕ) : ℤ) - 1 by norm_num) ⊤
    (sheetGenerator k (sumSquares 1 1) (φ := fun _ => 1) r (fun _ => one_pow 2)
      (fun _ => one_ne_zero) (squaresCoord ⊤) fun _ => rfl)
  refine ⟨s, fun h => ?_⟩
  let x : puncturedLine := ⟨fun _ => 1, one_ne_zero⟩
  have he := hs x trivial
  have he0 := he.trans ((congrArg _ h).trans (map_zero _))
  exact one_ne_zero ((bijective_smul_lineElement k (φ := fun _ => 1) ⊤ r (fun _ => one_pow 2)
    (fun _ => one_ne_zero) x trivial).1 (a₁ := 1) (a₂ := 0)
      (by simp only [lineElement, he0, smul_zero]))

end FarTopology.SkeinFloer

end
