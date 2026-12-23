/-
The intersection form of the base model.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseSystems
import Canon.Lemmas.TopologicalTheories.Rank.Base.GramFrame
import Canon.Lemmas.TopologicalTheories.Rank.Base.SeamForms
import Canon.Lemmas.TopologicalTheories.Rank.Combination.SphereDegree
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Step

/-!
# The intersection form of the base model

Tubes about the oval at two heights and about the rim at two pairs of opposite heights, with the
linking numbers of the Seifert matrix of a base knot, make the twisted intersection numbers of a
meridian class and a rim class a rational multiple of those of the base form, so two combinations
of the classes have the base form for a fundamental cycle.

## Main definitions

* `FarTopology.Rank.Base.IsBandTube`: a tube that is a product in the coordinates of the band.

## Main results

* `FarTopology.Rank.Base.exists_baseForm`: the classes with the base form.
-/

open CategoryTheory Simplicial Opposite Set Real Topology AlgebraicTopology GroupRing
open SingularSimplex Knot
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L}
  {β : C(StandardCut.carrier 1 × ℝ, T.exterior)}

/-- A tube that is a product in the coordinates of the band along the family of curves `γ`, about
the parameter `c`, on one side of zero unless `c` is zero. -/
def IsBandTube (β : C(StandardCut.carrier 1 × ℝ, T.exterior)) (γ : ℝ → ℝ → ℝ × ℝ)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (Tk : Tube K) (c : ℝ) : Prop :=
  ∃ ρ s : ℝ → ℝ, IsOpenEmbedding ρ ∧ StrictMono ρ ∧ ρ 0 = 0 ∧ (∀ x, |ρ x| < 1 / 4) ∧
    IsOpenEmbedding s ∧ StrictMono s ∧ s 0 = c ∧
    (∀ y, |s y| < 1 ∧ (0 < c → 0 < s y) ∧ (c < 0 → s y < 0)) ∧
    ∀ t (z : ℂ) hm, stereoInv (Tk 0 (t, z)) = (β (⟨torusPoint (γ t (ρ z.re)), hm⟩, s z.im)).1

/-- The family of ovals. -/
abbrev ovalFamily : ℝ → ℝ → ℝ × ℝ := fun t u => (u, t)

/-- The family of rims. -/
abbrev rimFamily : ℝ → ℝ → ℝ × ℝ := fun t u => (t - π / 2, π + u)

/-- The product of two sums of tube classes with disjoint supports on the sphere. -/
theorem cupValue_classCochain {O : singularChain Sphere₃ 3 → Sphere₃ → Prop}
    (hβ : IsOpenEmbedding β) {k : ℚ}
    (hk : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι']
      {K : ι → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
      {K' : ι' → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
      (T : ∀ i, Tube (K i)) (T' : ∀ j, Tube (K' j))
      (w : ι → singularCochain Sphere₃ ℤ 2) (w' : ι' → singularCochain Sphere₃ ℤ 2)
      (d : ι → ℤ) (d' : ι' → ℤ) (l : ι → singularCochain Sphere₃ ℂ 1)
      (g : ι → Multiplicative ℤ) (g' : ι' → Multiplicative ℤ),
      (∀ i, IsTubeClass stereoMap (T i) (w i) (d i) (l i)) →
      (∀ j, ∃ l', IsTubeClass stereoMap (T' j) (w' j) (d' j) l') →
      (∀ i j, Disjoint (tubeBall stereoMap (T i) 0) (tubeBall stereoMap (T' j) 0)) →
      ∀ z : singularChain Sphere₃ 3, IsOrientedFundamentalChain O univ z →
      z ∈ singularChainsIn Sphere₃ (⋃ i, tubeBall stereoMap (T i) 0)ᶜ 3 ⊔
        singularChainsIn Sphere₃ (⋃ j, tubeBall stereoMap (T' j) 0)ᶜ 3 →
      cupValue (fun _ => (1 : Multiplicative ℤ)) 1 2 3 z
          (∑ i, fun σ => MonoidAlgebra.single (g i) (l i σ))
          (∑ j, fun σ => MonoidAlgebra.single (g' j) (intCochain (w' j) σ)) =
        ∑ i, ∑ j, MonoidAlgebra.single ((g i)⁻¹ * g' j) ((k : ℂ) *
          (tubeSign (T i) * (d i : ℂ)) * (tubeSign (T' j) * (d' j : ℂ)) *
          (curveLinkingNumber (K i 0) (K' j 0) : ℂ)))
    {ι ι' : Type} [Fintype ι] [Fintype ι'] {K : ι → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {K' : ι' → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T₁ : ∀ i, Tube (K i))
    (T₂ : ∀ j, Tube (K' j)) {w : ι → singularCochain Sphere₃ ℤ 2}
    {w' : ι' → singularCochain Sphere₃ ℤ 2} {d : ι → ℤ} {d' : ι' → ℤ}
    {l : ι → singularCochain Sphere₃ ℂ 1} {l' : ι' → singularCochain Sphere₃ ℂ 1}
    (g : ι → Multiplicative ℤ) (g' : ι' → Multiplicative ℤ) {Z Z' : Set SolidCircle}
    (hw : ∀ i, IsTubeClass stereoMap (T₁ i) (w i) (d i) (l i))
    (hw' : ∀ j, IsTubeClass stereoMap (T₂ j) (w' j) (d' j) (l' j))
    (hZ : ∀ i, tubeBall stereoMap (T₁ i) 0 ⊆ seamImage β Z)
    (hZ' : ∀ j, tubeBall stereoMap (T₂ j) 0 ⊆ seamImage β Z') (hd : Disjoint Z Z')
    {c : singularChain Sphere₃ 3} (hc : IsOrientedFundamentalChain O univ c)
    (hcZ : c ∈ singularChainsIn Sphere₃ (seamImage β Z)ᶜ 3 ⊔
      singularChainsIn Sphere₃ (seamImage β Z')ᶜ 3) :
    cupValue (fun _ => (1 : Multiplicative ℤ)) 1 2 3 c (classCochain g l)
        (classCochain g' fun j => intCochain (w' j)) =
      ∑ i, ∑ j, MonoidAlgebra.single ((g i)⁻¹ * g' j) ((k : ℂ) *
        (tubeSign (T₁ i) * (d i : ℂ)) * (tubeSign (T₂ j) * (d' j : ℂ)) *
        (curveLinkingNumber (K i 0) (K' j 0) : ℂ)) := by
  refine hk T₁ T₂ w w' d d' l g g' hw (fun j => ⟨_, hw' j⟩)
    (fun i j => (disjoint_seamImage hβ hd).mono (hZ i) (hZ' j)) c hc ?_
  exact sup_le_sup (singularChainsIn_mono (compl_subset_compl.2 (iUnion_subset hZ)) 3)
    (singularChainsIn_mono (compl_subset_compl.2 (iUnion_subset hZ')) 3) hcZ

/-- A sum of primitives of tube classes bounds the sum of the classes. -/
theorem equivariantCoboundary_classCochain_eq {ι : Type} [Fintype ι]
    {K : ι → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T₁ : ∀ i, Tube (K i))
    {w : ι → singularCochain Sphere₃ ℤ 2} {d : ι → ℤ} {l : ι → singularCochain Sphere₃ ℂ 1}
    (g : ι → Multiplicative ℤ) (hw : ∀ i, IsTubeClass stereoMap (T₁ i) (w i) (d i) (l i)) :
    equivariantCoboundary (fun _ => (1 : Multiplicative ℤ)) (classCochain g l) =
      classCochain g fun i => intCochain (w i) := by
  rw [equivariantCoboundary_classCochain]
  exact congrArg (classCochain g) (funext fun i => (hw i).2.2.1)

/-- A sum of classes vanishes off a set that holds all cores. -/
theorem isVanishingOn_classCochain {ι : Type} [Fintype ι]
    {K : ι → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T₁ : ∀ i, Tube (K i))
    {w : ι → singularCochain Sphere₃ ℤ 2} {d : ι → ℤ} {l : ι → singularCochain Sphere₃ ℂ 1}
    (g : ι → Multiplicative ℤ) {S : Set Sphere₃}
    (hw : ∀ i, IsTubeClass stereoMap (T₁ i) (w i) (d i) (l i))
    (hS : ∀ i, tubeBall stereoMap (T₁ i) 0 ⊆ S) :
    IsVanishingOn (classCochain g fun i => intCochain (w i)) Sᶜ := fun σ hσ => by
  rw [classCochain_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [isVanishingOn_intCochain (hw i).1 σ fun t ht => hσ t (hS i ht), MonoidAlgebra.single_zero]

/-- The intersection number of the meridian class. -/
theorem meridianSum_eq (u : ℤ) (k : ℚ) (q : ℂ) (hq : q * q = 1) :
    u • MonoidAlgebra.single ((1 : Multiplicative ℤ)⁻¹ * 1)
        ((k : ℂ) * (q * ((1 : ℤ) : ℂ)) * (q * ((1 : ℤ) : ℂ)) * (((-2 : ℤ)) : ℂ)) =
      (((u : ℚ) * k : ℚ) : ℂ) • (-2 : MonoidAlgebra ℂ (Multiplicative ℤ)) := by
  rw [show (-2 : MonoidAlgebra ℂ (Multiplicative ℤ)) = MonoidAlgebra.single 1 (-2 : ℂ) by
    rw [← map_ofNat (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative ℤ))) 2, ← map_neg]; simp,
    MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, inv_one, one_mul]
  congr 1
  push_cast
  simp only [zsmul_eq_mul, smul_eq_mul]
  linear_combination (-2 * (u : ℂ) * k) * hq

/-- The intersection number of the rim class. -/
theorem rimSum_eq (u : ℤ) (k : ℚ)
    (q : ℂ) (hq : q * q = 1) (m : ℕ) :
    u • (MonoidAlgebra.single ((![1, Multiplicative.ofAdd (-1 : ℤ)] 0)⁻¹ *
          ![1, Multiplicative.ofAdd (-1 : ℤ)] 0)
          ((k : ℂ) * (q * ((![1, -1] 0 : ℤ) : ℂ)) * (q * ((![1, -1] 0 : ℤ) : ℂ)) *
            ((-(m : ℤ) : ℤ) : ℂ)) +
        MonoidAlgebra.single ((![1, Multiplicative.ofAdd (-1 : ℤ)] 0)⁻¹ *
          ![1, Multiplicative.ofAdd (-1 : ℤ)] 1)
          ((k : ℂ) * (q * ((![1, -1] 0 : ℤ) : ℂ)) * (q * ((![1, -1] 1 : ℤ) : ℂ)) *
            ((-(m : ℤ) : ℤ) : ℂ)) +
      (MonoidAlgebra.single ((![1, Multiplicative.ofAdd (-1 : ℤ)] 1)⁻¹ *
          ![1, Multiplicative.ofAdd (-1 : ℤ)] 0)
          ((k : ℂ) * (q * ((![1, -1] 1 : ℤ) : ℂ)) * (q * ((![1, -1] 0 : ℤ) : ℂ)) *
            ((-(m : ℤ) : ℤ) : ℂ)) +
        MonoidAlgebra.single ((![1, Multiplicative.ofAdd (-1 : ℤ)] 1)⁻¹ *
          ![1, Multiplicative.ofAdd (-1 : ℤ)] 1)
          ((k : ℂ) * (q * ((![1, -1] 1 : ℤ) : ℂ)) * (q * ((![1, -1] 1 : ℤ) : ℂ)) *
            ((-(m : ℤ) : ℤ) : ℂ)))) =
      (((u : ℚ) * k : ℚ) : ℂ) • ((m : MonoidAlgebra ℂ (Multiplicative ℤ)) *
        (.single (Multiplicative.ofAdd 1) 1 + .single (Multiplicative.ofAdd 1)⁻¹ 1 - 2)) := by
  have h2 : (2 : MonoidAlgebra ℂ (Multiplicative ℤ)) = MonoidAlgebra.single 1 (2 : ℂ) := by
    rw [← map_ofNat (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative ℤ))) 2]; simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_one, one_mul,
    mul_one, Int.cast_neg, Int.cast_one, Int.cast_natCast, ← ofAdd_neg, ← ofAdd_add, neg_neg,
    add_neg_cancel, ofAdd_zero, MonoidAlgebra.natCast_def, h2, mul_add, mul_sub,
    MonoidAlgebra.single_mul_single, mul_neg, neg_mul, mul_one, smul_add, smul_sub,
    MonoidAlgebra.smul_single, zsmul_eq_mul, smul_eq_mul]
  rw [show (k : ℂ) * q * q = k by rw [mul_assoc, hq, mul_one]]
  push_cast
  simp only [MonoidAlgebra.single_neg, mul_assoc]
  rw [show (u : ℂ) * ((k : ℂ) * ((m : ℂ) * 2)) =
    (u : ℂ) * ((k : ℂ) * (m : ℂ)) + (u : ℂ) * ((k : ℂ) * (m : ℂ)) by ring,
    MonoidAlgebra.single_add]
  abel

/-- The intersection number of the meridian and the rim class. -/
theorem mixedSum_eq (u : ℤ) (k : ℚ) (p q ε : ℤ) (x : Multiplicative ℤ) :
    u • (MonoidAlgebra.single ((1 : Multiplicative ℤ)⁻¹ * ![1, x] 0)
          ((k : ℂ) * ((p : ℂ) * ((1 : ℤ) : ℂ)) * ((q : ℂ) * ((![1, -1] 0 : ℤ) : ℂ)) *
            ((![ε, 0] 0 : ℤ) : ℂ)) +
        MonoidAlgebra.single ((1 : Multiplicative ℤ)⁻¹ * ![1, x] 1)
          ((k : ℂ) * ((p : ℂ) * ((1 : ℤ) : ℂ)) * ((q : ℂ) * ((![1, -1] 1 : ℤ) : ℂ)) *
            ((![ε, 0] 1 : ℤ) : ℂ))) =
      (((u : ℚ) * k : ℚ) : ℂ) • ((p * q * ε : ℤ) : MonoidAlgebra ℂ (Multiplicative ℤ)) := by
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_one, one_mul,
    MonoidAlgebra.intCast_def, Int.cast_zero, mul_zero, MonoidAlgebra.single_zero, add_zero,
    MonoidAlgebra.smul_single, zsmul_eq_mul, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- **The base form.** -/
theorem exists_baseForm {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {j : C(Ball₄, W)} {j₂ : C(SolidCircle, W)} (h : IsSeamGlued β j j₂)
    {a : singularCochain W (Multiplicative ℤ) 1} (ha : IsGroupCocycle a)
    (haj : pullCochain j a = fun _ => 1) (ha₂ : pullCochain j₂ a = solidCocycle)
    {z : singularChain W 4} (hz : IsRelativeFundamentalCycle z) {m : ℕ} (hm : 1 ≤ m)
    {c₁ d d' : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (hdd : d ≠ d') {K₀ K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T₀ : Tube K₀)
    (T₁ : Tube K₁) (h₀ : IsBandTube β ovalFamily T₀ 0) (h₁ : IsBandTube β ovalFamily T₁ c₁)
    {Ky Ky' : Fin 2 → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (Ty : ∀ i, Tube (Ky i))
    (Ty' : ∀ i, Tube (Ky' i)) (hy : ∀ i, IsBandTube β rimFamily (Ty i) (![d, -d] i))
    (hy' : ∀ i, IsBandTube β rimFamily (Ty' i) (![d', -d'] i)) {sx sy : SignType}
    (hs₀ : SignType.sign (T₀.coreFrameDet 0) = sx) (hs₁ : SignType.sign (T₁.coreFrameDet 0) = sx)
    (hsy : ∀ i, SignType.sign ((Ty i).coreFrameDet 0) = sy)
    (hsy' : ∀ i, SignType.sign ((Ty' i).coreFrameDet 0) = sy) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hxx : curveLinkingNumber (K₀ 0) (K₁ 0) = -2)
    (hyy : ∀ i i', curveLinkingNumber (Ky i 0) (Ky' i' 0) = -(m : ℤ))
    (hxy : ∀ i, curveLinkingNumber (K₀ 0) (Ky i 0) = ![ε, 0] i) :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      ∃ φ : Fin 2 → singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2,
        (∀ k, φ k ∈ equivariantCocycles a (boundary 4 W)) ∧
          Matrix.of (fun k l => equivariantPairing a (t • z) (φ k) (φ l)) =
            baseForm m (Multiplicative.ofAdd (1 : ℤ)) := by
  classical
  have hβ := h.isOpenEmbedding_band
  set O := fun (z : singularChain Sphere₃ 3) x =>
    Manifold.IsLocalCycleAt (Manifold.sphereOrientation 3) z x
  have hO : IsOrientation O := isOrientation_sphere
  obtain ⟨k, hk0, hk⟩ := exists_forall_cupValue_sum (Γ := Multiplicative ℤ) hO
    isOpenEmbedding_stereoMap
  have h01 : |(0 : ℝ)| < 1 := by norm_num
  have hc1 : |c₁| < 1 := abs_lt.2 ⟨by linarith [hc₁.1], hc₁.2⟩
  -- the classes and their tubes
  obtain ⟨ρ, s, hρ, hρm, hρ0, hρb, hs, hsm, hs0, hsb, htube⟩ := h₀
  obtain ⟨x₀, hx₀⟩ := exists_meridianClass h01
  obtain ⟨hS₀, w₀, l₀, hw₀, hU₀⟩ := exists_meridianSystem hO hβ hx₀ T₀ hρb hρ hρm hρ0 hs hsm hs0
    (fun r => (hsb r).1) fun t z => htube t z _
  obtain ⟨ρ₁, s₁, hρ₁, hρm₁, hρ0₁, hρb₁, hs₁', hsm₁, hs0₁, hsb₁, htube₁⟩ := h₁
  obtain ⟨x₁, hx₁⟩ := exists_meridianClass hc1
  obtain ⟨hS₁, w₁, l₁, hw₁, hU₁⟩ := exists_meridianSystem hO hβ hx₁ T₁ hρb₁ hρ₁ hρm₁ hρ0₁ hs₁'
    hsm₁ hs0₁ (fun r => (hsb₁ r).1) fun t z => htube₁ t z _
  choose ρy sy' hρy hρmy hρ0y hρby hsy₀ hsmy hs0y hsby htubey using hy
  obtain ⟨y, hy₀⟩ := exists_rimClass hd.1.ne'
  obtain ⟨hSy, wy, ly, hwy, hUy⟩ := exists_rimSystem hO hβ hd hy₀ Ty hρby hρy hρmy hρ0y hsy₀ hsmy
    (hs0y 0) (hs0y 1) (fun i r => (hsby i r).1) (fun r => (hsby 0 r).2.1 hd.1)
    (fun r => (hsby 1 r).2.2 (neg_lt_zero.2 hd.1)) fun i t z => htubey i t z _
  choose ρy₁ sy₁ hρy₁ hρmy₁ hρ0y₁ hρby₁ hsy₁ hsmy₁ hs0y₁ hsby₁ htubey₁ using hy'
  obtain ⟨y', hy₁⟩ := exists_rimClass hd'.1.ne'
  obtain ⟨hSy₁, wy₁, ly₁, hwy₁, hUy₁⟩ := exists_rimSystem hO hβ hd' hy₁ Ty' hρby₁ hρy₁ hρmy₁
    hρ0y₁ hsy₁ hsmy₁ (hs0y₁ 0) (hs0y₁ 1) (fun i r => (hsby₁ i r).1)
    (fun r => (hsby₁ 0 r).2.1 hd'.1) (fun r => (hsby₁ 1 r).2.2 (neg_lt_zero.2 hd'.1))
    fun i t z => htubey₁ i t z _
  let g₁ : Fin 1 → Multiplicative ℤ := fun _ => 1
  let g₂ : Fin 2 → Multiplicative ℤ := ![1, Multiplicative.ofAdd (-1)]
  -- the four classes
  obtain ⟨u, c, φ, hu, hc, hcZ, hφ, hpair, hinv⟩ := exists_seamForms h ha haj ha₂ hz hO
    (κ := Fin 4)
    (Z := ![meridianSweep 0 0, meridianSweep c₁ c₁, rimSweep d d, rimSweep d' d'])
    (x := ![x₀, x₁, y, y'])
    (ℓ := ![classCochain g₁ fun _ => l₀, classCochain g₁ fun _ => l₁, classCochain g₂ ly,
      classCochain g₂ ly₁])
    (V := ![classCochain g₁ fun _ => intCochain w₀, classCochain g₁ fun _ => intCochain w₁,
      classCochain g₂ fun i => intCochain (wy i), classCochain g₂ fun i => intCochain (wy₁ i)])
    (by
      intro i
      fin_cases i
      exacts [isAdmissible_meridianSweep h01 h01, isAdmissible_meridianSweep hc1 hc1,
        isAdmissible_rimSweep hd hd, isAdmissible_rimSweep hd' hd'])
    (by
      intro i
      fin_cases i
      exacts [hx₀.cocycle, hx₁.cocycle, hy₀.cocycle, hy₁.cocycle])
    (by
      intro i
      fin_cases i
      exacts [hx₀.support, hx₁.support, hy₀.support, hy₁.support])
    (by
      intro i
      fin_cases i
      exacts [equivariantCoboundary_classCochain_eq (fun _ => T₀) g₁ (fun _ => hw₀),
        equivariantCoboundary_classCochain_eq (fun _ => T₁) g₁ (fun _ => hw₁),
        equivariantCoboundary_classCochain_eq Ty g₂ hwy,
        equivariantCoboundary_classCochain_eq Ty' g₂ hwy₁])
    (by
      intro i
      fin_cases i
      exacts [isVanishingOn_classCochain (fun _ => T₀) g₁ (fun _ => hw₀) (fun _ => hS₀),
        isVanishingOn_classCochain (fun _ => T₁) g₁ (fun _ => hw₁) (fun _ => hS₁),
        isVanishingOn_classCochain Ty g₂ hwy hSy, isVanishingOn_classCochain Ty' g₂ hwy₁ hSy₁])
    (by
      intro i
      fin_cases i
      exacts [hU₀, hU₁, hUy, hUy₁])
  have h2 : ∀ (p p' : Fin 4) (Z : Set SolidCircle)
      (η : singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 1),
      IsAdmissible Z → IsVanishingOn η Zᶜ →
      equivariantCoboundary solidCocycle η = ![x₀, x₁, y, y'] p' - ![x₀, x₁, y, y'] p →
        equivariantPairing a z (φ p) (φ p) = equivariantPairing a z (φ p) (φ p') := by
    intro p p' Z η hZ hη hd
    obtain ⟨θ, -, hθ'⟩ := hinv p p' Z η hZ hη hd
    rw [← sub_add_cancel (φ p') (φ p), ← hθ', equivariantPairing_eq_cupValue,
      equivariantPairing_eq_cupValue, map_add, cupValue_coboundary_eq_zero ha hz.1 (hφ p) θ,
      zero_add]
  have hsq : ∀ {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K) {q : SignType},
      SignType.sign (T.coreFrameDet 0) = q → tubeSign T = ((q : ℤ) : ℂ) ∧
        ((q : ℤ) : ℂ) * ((q : ℤ) : ℂ) = 1 ∧ ((q : ℤ) = 1 ∨ (q : ℤ) = -1) := fun T q hq => by
    refine ⟨by rw [tubeSign, hq], ?_⟩
    cases q
    · exact absurd (sign_eq_zero_iff.1 hq) (T.coreFrameDet_ne_zero 0)
    all_goals simp
  obtain ⟨hsx₀, hsx2, hsx'⟩ := hsq T₀ hs₀
  have hsx₁ := (hsq T₁ hs₁).1
  have hsyy := fun i => (hsq (Ty i) (hsy i)).1
  have hsyy' := fun i => (hsq (Ty' i) (hsy' i)).1
  obtain ⟨-, hsy2, hsy''⟩ := hsq (Ty 0) (hsy 0)
  obtain ⟨ηx, hηx, hηxZ⟩ := exists_meridianPrimitive h01 hc1 hx₀ hx₁
  obtain ⟨ηy, hηy, hηyZ⟩ := exists_rimPrimitive hd.1.ne' hd'.1.ne' hy₀ hy₁
  have hxd : Disjoint (meridianSweep 0 0) (meridianSweep c₁ c₁) :=
    disjoint_meridianSweep_self hc₁.1.ne
  have hyd : Disjoint (rimSweep d d) (rimSweep d' d') :=
    disjoint_rimSweep_self (by rw [abs_of_pos hd.1, abs_of_pos hd'.1]; exact hdd)
  have hxyd : Disjoint (meridianSweep 0 0) (rimSweep d d) :=
    disjoint_meridianSweep_rimSweep fun r hr => by
      rw [uIcc_self, mem_singleton_iff] at hr
      rw [hr, abs_zero, abs_of_pos hd.1]
      exact ⟨hd.1, hd.1⟩
  refine exists_gramFrame_rat ha hz.1 (hφ 0) (hφ 2) (κ := (u : ℚ) * k)
    (σ := (sx : ℤ) * (sy : ℤ) * ε) (mul_ne_zero (by exact_mod_cast hu.ne_zero) hk0) ?_ hm ?_ ?_ ?_
  · rcases hε with rfl | rfl <;> rcases hsx' with e | e <;> rcases hsy'' with e' | e' <;>
      simp [e, e']
  · rw [h2 2 3 _ ηy (isAdmissible_rimSweep hd hd') hηyZ hηy, hpair 2 3 hyd]
    refine (congrArg (u • ·) (cupValue_classCochain hβ @hk Ty Ty' g₂ g₂ hwy hwy₁ hSy hSy₁ hyd hc
      (hcZ 2 3 hyd))).trans ?_
    simp only [Fin.sum_univ_two, hsyy, hsyy', hyy]
    exact rimSum_eq u k _ hsy2 m
  · rw [h2 0 1 _ ηx (isAdmissible_meridianSweep h01 hc1) hηxZ hηx, hpair 0 1 hxd]
    refine (congrArg (u • ·) (cupValue_classCochain hβ @hk (fun _ : Fin 1 => T₀) (fun _ => T₁) g₁
      g₁ (fun _ => hw₀) (fun _ => hw₁) (fun _ => hS₀) (fun _ => hS₁) hxd hc
      (hcZ 0 1 hxd))).trans ?_
    simp only [Fin.sum_univ_one, hsx₀, hsx₁, hxx]
    exact meridianSum_eq u k _ hsx2
  · rw [hpair 0 2 hxyd]
    refine (congrArg (u • ·) (cupValue_classCochain hβ @hk (fun _ : Fin 1 => T₀) Ty g₁ g₂
      (fun _ => hw₀) hwy (fun _ => hS₀) hSy hxyd hc (hcZ 0 2 hxyd))).trans ?_
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, hsx₀, hsyy, hxy]
    exact mixedSum_eq u k _ _ _ _

end FarTopology.Rank.Base

end
