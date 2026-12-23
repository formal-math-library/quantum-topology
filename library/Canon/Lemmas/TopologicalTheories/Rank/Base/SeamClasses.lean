/-
The classes of the base model near the seam, as classes of tubes.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseClasses
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Setting
import Canon.Lemmas.TopologicalTheories.Rank.Base.SeamEvaluation
import Canon.Lemmas.TopologicalTheories.Rank.Base.SeamTubes

/-!
# The classes near the seam

The band about the cut torus maps to the solid torus times the circle.  Through it a meridian
class is the integral class of one tube about the oval and a rim class that of two tubes about the
rim, the lower one reversed and at the inverse of the generator.

## Main results

* `FarTopology.Rank.Base.exists_meridianSeamClass`, `FarTopology.Rank.Base.exists_rimSeamClass`.
-/

open CategoryTheory Simplicial Opposite Set Real Topology AlgebraicTopology GroupRing
open SingularSimplex Knot
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open Knot.SliceBoundary (arcPoint arcPoint_injective continuous_arcPoint)
open Surface (StandardCut.carrier)
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

/-- The values in a tube, read after a turn of the core. -/
theorem exists_rotatedValue {Γ : Type} [Group Γ] (a : Circle)
    {x : singularCochain SolidCircle (MonoidAlgebra ℂ Γ) 2} {Φ : C(Circle × ℂ, SolidCircle)}
    {g : Γ} {d : ℤ}
    (h : ∃ v : singularCochain (Circle × ℂ) ℤ 2, singularCoboundary ℤ _ ℤ 2 v = 0 ∧
      IsVanishingOn v (univ ×ˢ ({0} : Set ℂ))ᶜ ∧
      (∀ σ, pullCochain Φ x σ = MonoidAlgebra.single g ((v σ : ℤ) : ℂ)) ∧
      ∀ (τ : Circle) (R : ℝ), 0 < R → ∀ A : singularChain (Circle × ℂ) 2,
        singularChainBoundary _ 2 A = loopChain ⟨fun z => (τ, (R : ℂ) * z), by fun_prop⟩ →
          Finsupp.linearCombination ℤ v A = d) :
    ∃ v : singularCochain (Circle × ℂ) ℤ 2, singularCoboundary ℤ _ ℤ 2 v = 0 ∧
      IsVanishingOn v (univ ×ˢ ({0} : Set ℂ))ᶜ ∧
      (∀ σ, pullCochain (Φ.comp ⟨fun p => (p.1 * a, p.2), by fun_prop⟩) x σ =
        MonoidAlgebra.single g ((v σ : ℤ) : ℂ)) ∧
      ∀ A, singularChainBoundary (Circle × ℂ) 2 A = loopChain fibreCircle →
        Finsupp.linearCombination ℤ v A = d := by
  obtain ⟨v, hv, hv0, hxv, hd⟩ := h
  set r : C(Circle × ℂ, Circle × ℂ) := ⟨fun p => (p.1 * a, p.2), by fun_prop⟩
  refine ⟨singularCochainMap ℤ ℤ 2 r v, ?_, fun σ hσ => ?_, fun σ => ?_, fun A hA => ?_⟩
  · rw [← singularCochainMap_singularCoboundary, hv, map_zero]
  · rw [singularCochainMap_apply]
    refine hv0 _ fun s => ?_
    rw [toMap_toSSet_map]
    exact hσ s
  · rw [singularCochainMap_apply, ← hxv]
    rfl
  · rw [linearCombination_singularCochainMap_eq (R := ℤ)]
    refine hd (1 * a) 1 one_pos _ ?_
    rw [singularChainBoundary_singularChainPush, hA]
    refine (lmapDomain_loopChain r fibreCircle).trans (congrArg loopChain ?_)
    ext1 z
    simp [r, fibreCircle]

/-- The band about the oval, in the coordinates of a tube. -/
theorem exists_ovalMap {ρ s : ℝ → ℝ} (hρ : Continuous ρ) (hρb : ∀ r, |ρ r| < 1 / 4)
    (hs : Continuous s) (hsb : ∀ r, |s r| < 1) :
    ∃ t : C(Circle × ℂ, seamInterior 1), ∀ τ ζ,
      ((t (τ, ζ)).1.1 : EuclideanSpace ℝ (Fin 3)) = torusMap (Circle.exp (ρ ζ.re), τ) ∧
      (t (τ, ζ)).1.2 = s ζ.im := by
  have hlt : ∀ p : Circle × ℂ,
      (torusMap (Circle.exp (ρ p.2.re), p.1) : EuclideanSpace ℝ (Fin 3)) 0 <
        Surface.StandardCut.level 1 := fun p => by
    obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = p.1 := ⟨_, Circle.exp_arg _⟩
    rw [← ha, torusMap_exp]
    exact torusPoint_zero_lt_level (Or.inl ((hρb _).le.trans (by norm_num)))
  exact ⟨⟨fun p => ⟨(⟨_, (torusMap (Circle.exp (ρ p.2.re), p.1)).2, (hlt p).le⟩, s p.2.im),
    hlt p, abs_lt.1 (hsb _)⟩,
      ((((continuous_subtype_val.comp (torusMap.continuous.comp (by fun_prop))).subtype_mk
      _).prodMk (hs.comp (by fun_prop))).subtype_mk _)⟩, fun τ ζ => ⟨rfl, rfl⟩⟩

/-- The band about the rim, in the coordinates of a tube. -/
theorem exists_rimMap {ρ s : ℝ → ℝ} (hρ : Continuous ρ) (hρb : ∀ r, |ρ r| < 1 / 4)
    (hs : Continuous s) (hsb : ∀ r, |s r| < 1) :
    ∃ t : C(Circle × ℂ, seamInterior 1), ∀ τ ζ,
      ((t (τ, ζ)).1.1 : EuclideanSpace ℝ (Fin 3)) = torusMap (τ, Circle.exp (π + ρ ζ.re)) ∧
      (t (τ, ζ)).1.2 = s ζ.im := by
  have hlt : ∀ p : Circle × ℂ,
      (torusMap (p.1, Circle.exp (π + ρ p.2.re)) : EuclideanSpace ℝ (Fin 3)) 0 <
        Surface.StandardCut.level 1 := fun p => by
    obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = p.1 := ⟨_, Circle.exp_arg _⟩
    rw [← ha, torusMap_exp]
    exact torusPoint_zero_lt_level (Or.inr (by
      rw [add_sub_cancel_left]; exact (hρb _).le.trans (by norm_num)))
  exact ⟨⟨fun p => ⟨(⟨_, (torusMap (p.1, Circle.exp (π + ρ p.2.re))).2, (hlt p).le⟩, s p.2.im),
    hlt p, abs_lt.1 (hsb _)⟩,
      ((((continuous_subtype_val.comp (torusMap.continuous.comp (by fun_prop))).subtype_mk
      _).prodMk (hs.comp (by fun_prop))).subtype_mk _)⟩, fun τ ζ => ⟨rfl, rfl⟩⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [Subsingleton (singularCohomologyB ℚ M ℚ 1)]
  {O : singularChain M 3 → M → Prop} {e : C(EuclideanSpace ℝ (Fin 3), M)}
  {b : C(seamInterior 1, M)}

/-- **A class read in tubes of the band.** -/
theorem exists_seamClass (hO : IsOrientation O) (he : IsOpenEmbedding e) (hb : IsEmbedding b)
    {ι : Type} [Fintype ι] {K : ι → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (T : ∀ i, Tube (K i)) (t : ι → C(Circle × ℂ, seamInterior 1))
    (hbt : ∀ i, b.comp (t i) = e.comp (T i).circleTubeMap)
    (hdisj : Pairwise fun i j => Disjoint (range (t i)) (range (t j)))
    {x : singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 2} {Z : Set SolidCircle}
    (hx : IsVanishingOn x Zᶜ)
    (hZ : ∀ y, ((bandSolid 1).restrict (seamInterior 1)) y ∈ Z →
      ∃ i, y ∈ t i '' (univ ×ˢ ({0} : Set ℂ)))
    {g : ι → Multiplicative ℤ} {d : ι → ℤ}
    (hloc : ∀ i, ∃ v : singularCochain (Circle × ℂ) ℤ 2, singularCoboundary ℤ _ ℤ 2 v = 0 ∧
      IsVanishingOn v (univ ×ˢ ({0} : Set ℂ))ᶜ ∧
      (∀ σ, pullCochain (((bandSolid 1).restrict (seamInterior 1)).comp (t i)) x σ =
        MonoidAlgebra.single (g i) ((v σ : ℤ) : ℂ)) ∧
      ∀ A, singularChainBoundary (Circle × ℂ) 2 A = loopChain fibreCircle →
        Finsupp.linearCombination ℤ v A = d i) :
    ∃ (w : ι → singularCochain M ℤ 2) (l : ι → singularCochain M ℂ 1),
      (∀ i, IsTubeClass e (T i) (w i) (d i) (l i)) ∧
      ∃ 𝒰 : Set (Set (seamInterior 1)), (∀ V ∈ 𝒰, IsOpen V) ∧ ⋃₀ 𝒰 = univ ∧
        ∀ σ : (TopCat.toSSet.obj (TopCat.of (seamInterior 1))) _⦋2⦌,
          (∃ V ∈ 𝒰, ∀ s, toMap σ s ∈ V) →
            pullCochain ((bandSolid 1).restrict (seamInterior 1)) x σ =
            ∑ i, MonoidAlgebra.single (g i)
              (intCochain (w i) ((TopCat.toSSet.map (TopCat.ofHom b)).app (op ⦋2⦌) σ)) := by
  choose v hv hv0 hxv hd using hloc
  choose w A l hw0 hwc hwv hA hd' hl using fun i =>
    exists_tubeClass hO he (T i) (hv i) (hv0 i) fun A _ h => hd i A h
  have ht : ∀ i, IsOpenEmbedding (t i) := fun i => by
    have h := he.comp (T i).isOpenEmbedding_circleTubeMap
    rw [← ContinuousMap.coe_comp, ← hbt i, ContinuousMap.coe_comp] at h
    refine ⟨.of_comp (t i).continuous b.continuous h.isEmbedding, ?_⟩
    rw [show range (t i) = b ⁻¹' range (b ∘ t i) by
      rw [range_comp, preimage_image_eq _ hb.injective]]
    exact h.isOpen_range.preimage b.continuous
  refine ⟨w, l, fun i => ⟨hw0 i, hwc i, hl i, A i, hA i, hd' i⟩,
    exists_cover_pullCochain_eq_sum hb.injective t ht hdisj hx hZ hxv
      (fun i => by rw [hbt i]; exact hwv i) fun i => ?_⟩
  have h : tubeBall e (T i) 0 = b '' (t i '' (univ ×ˢ ({0} : Set ℂ))) := by
    rw [tubeBall_eq, ← hbt i, ContinuousMap.coe_comp, image_comp, Metric.closedBall_zero]
  exact h ▸ hw0 i

/-- **A meridian class is the class of a tube about the oval.** -/
theorem exists_meridianSeamClass (hO : IsOrientation O) (he : IsOpenEmbedding e)
    (hb : IsEmbedding b) {c : ℝ}
    {x : singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hx : IsWindingCocycle solidCocycle (fun _ => 1) meridianChart (meridianSweep c c)
      (meridianFun c) x)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K) {ρ s : ℝ → ℝ}
    (hρc : Continuous ρ) (hρ : StrictMono ρ) (hρ0 : ρ 0 = 0) (hρb : ∀ r, |ρ r| < 1 / 4)
    (hsc : Continuous s) (hs : StrictMono s) (hs0 : s 0 = c) (hsb : ∀ r, |s r| < 1)
    (htube : ∀ t (z : ℂ) (q : seamInterior 1), (q.1.1 : EuclideanSpace ℝ (Fin 3)) =
      torusPoint (ρ z.re, t) → q.1.2 = s z.im → e (T 0 (t, z)) = b q) :
    tubeBall e T 0 ⊆ b '' {q | q.1.2 = c} ∧
      ∃ (w : singularCochain M ℤ 2) (l : singularCochain M ℂ 1), IsTubeClass e T w 1 l ∧
        ∃ 𝒰 : Set (Set (seamInterior 1)), (∀ V ∈ 𝒰, IsOpen V) ∧ ⋃₀ 𝒰 = univ ∧
          ∀ σ : (TopCat.toSSet.obj (TopCat.of (seamInterior 1))) _⦋2⦌,
            (∃ V ∈ 𝒰, ∀ s, toMap σ s ∈ V) →
              pullCochain ((bandSolid 1).restrict (seamInterior 1)) x σ = MonoidAlgebra.single 1
              (intCochain w ((TopCat.toSSet.map (TopCat.ofHom b)).app (op ⦋2⦌) σ)) := by
  obtain ⟨t, ht⟩ := exists_ovalMap hρc hρb hsc hsb
  have hbt : b.comp t = e.comp T.circleTubeMap := ContinuousMap.ext fun ⟨τ, ζ⟩ => by
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = τ := ⟨_, Circle.exp_arg τ⟩
    show b (t (Circle.exp a, ζ)) = e (T.circleTubeMap (Circle.exp a, ζ))
    rw [Tube.circleTubeMap_exp]
    exact (htube a ζ _ ((ht _ ζ).1.trans (torusMap_exp _ _)) (ht _ ζ).2).symm
  refine ⟨?_, ?_⟩
  · rw [tubeBall_eq, ← hbt, Metric.closedBall_zero]
    rintro _ ⟨⟨τ, ζ⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨t (τ, 0), (ht τ 0).2.trans hs0, rfl⟩
  obtain ⟨w, l, hwl, 𝒰, h𝒰, h𝒰', h⟩ := exists_seamClass hO he hb (ι := Unit) (fun _ => T)
    (fun _ => t) (fun _ => hbt) (fun i j hij => absurd (Subsingleton.elim i j) hij) hx.support
    (fun y hy => show ∃ i : Unit, y ∈ t '' (univ ×ˢ ({0} : Set ℂ)) by
      obtain ⟨τ, r, hr, h2, h1⟩ := mem_meridianSweep_standard hy y.1.1.2.1
      rw [uIcc_self, mem_singleton_iff] at hr
      have hτ := ht τ 0
      simp only [Complex.zero_re, Complex.zero_im, hρ0, hs0, Circle.exp_zero] at hτ
      exact ⟨(), (τ, 0), ⟨mem_univ _, rfl⟩, Subtype.ext (Prod.ext (Subtype.ext
        (hτ.1.trans h1.symm)) (hτ.2.trans ((arcPoint_injective h2).trans hr).symm))⟩)
    (g := fun _ => 1) (d := fun _ => 1) fun _ =>
      (exists_meridian_local hx hρ hρ0 (fun r => (hρb r).trans (by norm_num)) hs hs0 hsb
        (Φ := ((bandSolid 1).restrict (seamInterior 1)).comp t)
        fun τ ζ => ⟨(ht τ ζ).1, congrArg arcPoint (ht τ ζ).2⟩).imp
      fun v hv => ⟨hv.1, hv.2.1, hv.2.2.1, fun A hA =>
        hv.2.2.2 1 1 one_pos A (hA.trans (congrArg loopChain (by ext1; simp [fibreCircle])))⟩
  exact ⟨w (), l (), hwl (), 𝒰, h𝒰, h𝒰', fun σ hσ => (h σ hσ).trans (Fintype.sum_unique _)⟩

/-- **A rim class is the class of two tubes about the rim**, the lower one reversed and at the
inverse of the generator. -/
theorem exists_rimSeamClass (hO : IsOrientation O) (he : IsOpenEmbedding e)
    (hb : IsEmbedding b) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {x : singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hx : IsWindingCocycle solidCocycle rimGauge rimChart (rimSweep c c) (rimFun c) x)
    {K : Fin 2 → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : ∀ i, Tube (K i))
    {ρ s : Fin 2 → ℝ → ℝ}
    (hρc : ∀ i, Continuous (ρ i)) (hρ : ∀ i, StrictMono (ρ i)) (hρ0 : ∀ i, ρ i 0 = 0)
    (hρb : ∀ i r, |ρ i r| < 1 / 4) (hsc : ∀ i, Continuous (s i)) (hs : ∀ i, StrictMono (s i))
    (hs0 : s 0 0 = c) (hs1 : s 1 0 = -c) (hsb : ∀ i r, |s i r| < 1)
    (hsp : ∀ r, 0 < s 0 r) (hsn : ∀ r, s 1 r < 0)
    (htube : ∀ i t (z : ℂ) (q : seamInterior 1), (q.1.1 : EuclideanSpace ℝ (Fin 3)) =
      torusPoint (t - π / 2, π + ρ i z.re) → q.1.2 = s i z.im → e (T i 0 (t, z)) = b q) :
    (∀ i, tubeBall e (T i) 0 ⊆ b '' {q | |q.1.2| = c}) ∧
      ∃ (w : Fin 2 → singularCochain M ℤ 2) (l : Fin 2 → singularCochain M ℂ 1),
        (∀ i, IsTubeClass e (T i) (w i) (![1, -1] i) (l i)) ∧
        ∃ 𝒰 : Set (Set (seamInterior 1)), (∀ V ∈ 𝒰, IsOpen V) ∧ ⋃₀ 𝒰 = univ ∧
          ∀ σ : (TopCat.toSSet.obj (TopCat.of (seamInterior 1))) _⦋2⦌,
            (∃ V ∈ 𝒰, ∀ s, toMap σ s ∈ V) →
              pullCochain ((bandSolid 1).restrict (seamInterior 1)) x σ = ∑ i,
              MonoidAlgebra.single (![1, Multiplicative.ofAdd (-1 : ℤ)] i)
                (intCochain (w i) ((TopCat.toSSet.map (TopCat.ofHom b)).app (op ⦋2⦌) σ)) := by
  choose t ht using fun i => exists_rimMap (hρc i) (hρb i) (hsc i) (hsb i)
  let r : C(Circle × ℂ, Circle × ℂ) :=
    ⟨fun p => (p.1 * Circle.exp (-(π / 2)), p.2), by fun_prop⟩
  have hbt : ∀ i, b.comp ((t i).comp r) = e.comp (T i).circleTubeMap := fun i =>
    ContinuousMap.ext fun ⟨τ, ζ⟩ => by
      obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = τ := ⟨_, Circle.exp_arg τ⟩
      show b (t i (Circle.exp a * Circle.exp (-(π / 2)), ζ)) =
        e ((T i).circleTubeMap (Circle.exp a, ζ))
      rw [Tube.circleTubeMap_exp, ← Circle.exp_add, ← sub_eq_add_neg]
      exact (htube i a ζ _ ((ht i _ ζ).1.trans (torusMap_exp _ _)) (ht i _ ζ).2).symm
  have hsi : ∀ i, |s i 0| = c := Fin.forall_fin_two.2
    ⟨by rw [hs0, abs_of_pos hc.1], by rw [hs1, abs_neg, abs_of_pos hc.1]⟩
  refine ⟨fun i => ?_, ?_⟩
  · rw [tubeBall_eq, ← hbt i, Metric.closedBall_zero]
    rintro _ ⟨⟨τ, ζ⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨t i (r (τ, 0)), (congrArg abs (ht i _ 0).2).trans (hsi i), rfl⟩
  refine exists_seamClass hO he hb T (fun i => (t i).comp r) hbt ?_ hx.support (fun y hy => ?_) ?_
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h := congrArg (fun y : seamInterior 1 => y.1.2) hq
    change (t j (r q)).1.2 = (t i (r p)).1.2 at h
    rw [(ht j _ _).2, (ht i _ _).2] at h
    fin_cases i <;> fin_cases j <;> simp at hij h ⊢ <;>
      linarith [hsp (r p).2.im, hsn (r p).2.im, hsp (r q).2.im, hsn (r q).2.im]
  · obtain ⟨τ, u, hu, h2, h1⟩ := mem_rimSweep_standard ⟨by linarith [hc.1], hc.2.le⟩
      ⟨by linarith [hc.1], hc.2.le⟩ hy y.1.1.2.1
    rw [uIcc_self, mem_singleton_iff, abs_of_pos hc.1, abs_eq hc.1.le] at hu
    obtain ⟨i, hi⟩ : ∃ i, s i 0 = u :=
      hu.elim (fun h => ⟨0, hs0.trans h.symm⟩) fun h => ⟨1, hs1.trans h.symm⟩
    have hτ := ht i τ 0
    simp only [Complex.zero_re, Complex.zero_im, hρ0, hi, add_zero] at hτ
    refine ⟨i, (τ * (Circle.exp (-(π / 2)))⁻¹, 0), ⟨mem_univ _, rfl⟩, ?_⟩
    show t i (τ * (Circle.exp (-(π / 2)))⁻¹ * Circle.exp (-(π / 2)), 0) = y
    rw [inv_mul_cancel_right]
    exact Subtype.ext (Prod.ext (Subtype.ext (hτ.1.trans h1.symm))
      (hτ.2.trans (arcPoint_injective h2).symm))
  have h0 := exists_rim_local_upper hx (hρ 0) (hρ0 0) (fun u => (hρb 0 u).trans (by norm_num))
    (hs 0) hs0 hsp (Φ := ((bandSolid 1).restrict (seamInterior 1)).comp (t 0))
    fun τ ζ => ⟨(ht 0 τ ζ).1, congrArg arcPoint (ht 0 τ ζ).2⟩
  have h1 := exists_rim_local_lower hx (hρ 1) (hρ0 1) (fun u => (hρb 1 u).trans (by norm_num))
    (hs 1) hs1 hsn (Φ := ((bandSolid 1).restrict (seamInterior 1)).comp (t 1))
    fun τ ζ => ⟨(ht 1 τ ζ).1, congrArg arcPoint (ht 1 τ ζ).2⟩
  intro i
  fin_cases i
  · exact exists_rotatedValue (Φ := ((bandSolid 1).restrict (seamInterior 1)).comp (t 0))
      (Circle.exp (-(π / 2))) h0
  · exact exists_rotatedValue (Φ := ((bandSolid 1).restrict (seamInterior 1)).comp (t 1))
      (Circle.exp (-(π / 2))) h1

end FarTopology.Rank.Base

end
