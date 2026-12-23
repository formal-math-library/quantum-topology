/-
Two parallel copies of a curve of a surface in its skein algebra; parallel pairs of slope curves
of the torus.
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.ThreadedDiagram
import Canon.Lemmas.Surface.LevelLink
import Canon.Skein.CurveClass
import Canon.Skein.Torus
import Canon.Surface.Torus
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Two parallel copies of a curve in the skein algebra

A smooth isotopy of a surface starting at the identity does not change the class of a system of
curves in the skein algebra.  Hence a system of curves together with a disjoint copy of it,
pushed off by such an isotopy, has for its class the square of the class of the system.

On the torus `Circle × Circle` the translations are such isotopies.  The curve of slope `(1, q)`
is the graph `w = z ^ q`, and its translate by half a turn in the second coordinate is the graph
`w = -z ^ q`; their union has for its class the square of the class of the slope curve.  The
same holds for the curves `z = w ^ p` and `z = -w ^ p` of slope `(p, 1)`.

## Main statements

* `Skein.curveClass_image_of_family`: an isotopy of the surface carries a system of curves to a
  system of curves with the same class.
* `Skein.curveClass_union_image_of_family`: the class of a system of curves together with a
  disjoint isotopic copy is the square of its class.
* `Skein.curveClass_union_torus_translate`: the same for a subset of the torus and a disjoint
  translate of it.
* `Skein.torusCurve_one_left`, `Skein.torusCurve_one_right`: the curves of slopes `(1, q)` and
  `(p, 1)` of the torus are graphs of powers.
* `Skein.curveClass_torus_graph_pair`, `Skein.curveClass_torus_cograph_pair`: the class of the
  two parallel curves `w = ±z ^ q`, and of `z = ±w ^ p`, is the square of the class of one.
* `Skein.curveClass_torus_meridian_pair`, `Skein.curveClass_torus_longitude_pair`,
  `Skein.curveClass_torus_diagonal_pair`, `Skein.curveClass_torus_antidiagonal_pair`: the four
  cases of two parallel meridians, longitudes, diagonals and antidiagonals.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- Let `C` be a subset of the surface over which the vertical band `C × [-1, 1]` is a framed
link of the thickened surface, and let `ψ` be a smooth isotopy of the surface starting at the
identity.  Then the vertical band over `ψ 1 '' C` is a framed link as well, and `ψ 1 '' C` has
the same class as `C` in the skein algebra. -/
theorem curveClass_image_of_family [T2Space F] {C : Set F}
    (hC : ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (ψ : ℝ → F ≃ₘ⟮I, I⟯ F)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl I F ∞) :
    (∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (L : Set (F × ℝ)) = (ψ 1 '' C) ×ˢ Icc (-1 : ℝ) 1) ∧
      curveClass o R A (ψ 1 '' C) = curveClass o R A C := by
  obtain ⟨L, hL⟩ := hC
  let Φ : ℝ → F × ℝ → F × ℝ := fun u x => (ψ u x.1, x.2)
  let Γ : ℝ → F × ℝ → F × ℝ := fun u x => ((ψ u).symm x.1, x.2)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × F × ℝ => Φ p.1 p.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × F × ℝ => (p.1, p.2.1)) :=
      contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
    exact (hψ.comp h1).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hΓ : ∀ u ∈ Icc (0 : ℝ) 1, ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Γ u) :=
    fun u _ => ((ψ u).symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hΓΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Γ u (Φ u x) = x := fun u _ x => by
    simp [Φ, Γ]
  have hΦΓ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y, Φ u (Γ u y) = y := fun u _ y => by
    simp [Φ, Γ]
  have him : ∀ u, Φ u '' (L : Set (F × ℝ)) = (ψ u '' C) ×ˢ Icc (-1 : ℝ) 1 := by
    intro u
    have hmap : Φ u = Prod.map (ψ u) id := rfl
    rw [hL, hmap, prodMap_image_prod, image_id]
  have h0' : (L : Set (F × ℝ)) = Φ 0 '' (L : Set (F × ℝ)) := by
    rw [him 0, h0, hL]
    simp
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hex : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧
      (ψ 1 '' C) ×ˢ Icc (-1 : ℝ) 1 = bandSet b := by
    obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
    have hL' : (L : Set (F × ℝ)) = bandSet b := hLb
    have hΦ1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Φ 1) :=
      hΦ.comp (contMDiff_const.prodMk contMDiff_id)
    rw [← him 1]
    refine L.exists_bands_image hΦ1 (Function.LeftInverse.injective (hΓΦ 1 h01)).injOn
      (fun x _ => injective_mfderiv_of_leftInverse (hΦ1.mdifferentiableAt (by simp))
        ((hΓ 1 h01).mdifferentiableAt (by simp)) (hΓΦ 1 h01)) (fun x hx => ?_)
    rw [hL'] at hx
    obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact isInteriorPoint_of_rightInverse (hΦ1.mdifferentiable (by simp))
      ((hΓ 1 h01).mdifferentiable (by simp)) (hΓΦ 1 h01) (hΦΓ 1 h01) (hb.2.2.2.2 i s t ht)
  have hL₁ := FramedLink.coe_ofSet hex
  refine ⟨⟨_, hL₁⟩, ?_⟩
  have h1' : ((FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((ψ 1 '' C) ×ˢ Icc (-1 : ℝ) 1) :
      FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) = Φ 1 '' (L : Set (F × ℝ)) := by
    rw [hL₁, him 1]
  have hband := FramedLink.bandIsotopic_of_inverse_families (L := L) Φ Γ hΦ hΓ hΓΦ hΦΓ h0' h1'
  rw [ThreadedDiagram.curveClass_eq_mk o R A hL, curveClass_of_exists_bands o R A hex]
  exact (SkeinModule.mk_eq_of_isotopic _ R A hband.isotopic).symm

/-- Let `C` be a subset of the surface over which the vertical band `C × [-1, 1]` is a framed
link, and let `ψ` be a smooth isotopy of the surface starting at the identity whose end `ψ 1`
moves `C` off itself.  Then the class of `C` together with its copy `ψ 1 '' C` is the square of
the class of `C` in the skein algebra. -/
theorem curveClass_union_image_of_family [T2Space F] {C : Set F}
    (hC : ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (ψ : ℝ → F ≃ₘ⟮I, I⟯ F)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl I F ∞) (hd : Disjoint C (ψ 1 '' C)) :
    curveClass o R A (C ∪ ψ 1 '' C) = curveClass o R A C ^ 2 := by
  obtain ⟨hC', he⟩ := curveClass_image_of_family o R A hC ψ hψ h0
  have h := SkeinAlgebra.mk_ofSet_union_prod o R A hC hC' hd
  have hi := forall_isInteriorPoint_of_exists_framedLink hC
  have hi' := forall_isInteriorPoint_of_exists_framedLink hC'
  rw [← curveClass_of_forall_isInteriorPoint o R A hi,
    ← curveClass_of_forall_isInteriorPoint o R A hi',
    ← curveClass_of_forall_isInteriorPoint o R A (fun x hx => hx.elim (hi x) (hi' x))] at h
  rw [pow_two]
  nth_rewrite 2 [← he]
  exact h

end Family

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Let `C` be a subset of the torus over which the vertical band `C × [-1, 1]` is a framed
link, and let the translation of the torus by the angles `(α, β)` move `C` off itself.  Then the
class of `C` together with its translate is the square of the class of `C` in the skein algebra
of the torus. -/
theorem curveClass_union_torus_translate {C : Set (Circle × Circle)}
    (hC : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (α β : ℝ)
    (hd : Disjoint C
      ((fun p : Circle × Circle => (Circle.exp α * p.1, Circle.exp β * p.2)) '' C)) :
    curveClass Surface.torusOrientation R A
        (C ∪ (fun p : Circle × Circle => (Circle.exp α * p.1, Circle.exp β * p.2)) '' C) =
      curveClass Surface.torusOrientation R A C ^ 2 := by
  let ψ : ℝ → (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
    fun t => (Surface.LevelLink.rotation α t).prodCongr (Surface.LevelLink.rotation β t)
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      fun p : ℝ × Circle × Circle => ψ p.1 p.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (fun p : ℝ × Circle × Circle => (p.1, p.2.1)) :=
      contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (fun p : ℝ × Circle × Circle => (p.1, p.2.2)) :=
      contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
    have h3 := ((Surface.LevelLink.contMDiff_rotation α).comp h1).prodMk
      ((Surface.LevelLink.contMDiff_rotation β).comp h2)
    exact h3
  have h0 : ψ 0 = Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞ := by
    ext p : 1
    simp only [ψ, Surface.LevelLink.rotation_zero, Diffeomorph.coe_prodCongr,
      Diffeomorph.coe_refl, Prod.map_id, id_eq]
  have h1 : (ψ 1 : Circle × Circle → Circle × Circle) =
      fun p : Circle × Circle => (Circle.exp α * p.1, Circle.exp β * p.2) := by
    funext ⟨z, w⟩
    simp only [ψ, Diffeomorph.coe_prodCongr, Prod.map_apply, Surface.LevelLink.rotation_apply,
      one_mul]
  have key := curveClass_union_image_of_family Surface.torusOrientation R A hC ψ hψ h0
  rw [h1] at key
  exact key hd

/-- The curve of slope `(1, q)` of the torus is the graph of the `q`-th power. -/
theorem torusCurve_one_left (q : ℤ) :
    torusCurve 1 q = {p : Circle × Circle | p.2 = p.1 ^ q} := by
  ext ⟨a, b⟩
  simp only [torusCurve, mem_range, zpow_one, Prod.mk.injEq, mem_ofPred_eq]
  exact ⟨fun ⟨_, h1, h2⟩ => by rw [← h1, ← h2], fun h => ⟨a, rfl, h.symm⟩⟩

/-- The curve of slope `(p, 1)` of the torus is the graph of the `p`-th power of the second
coordinate. -/
theorem torusCurve_one_right (p : ℤ) :
    torusCurve p 1 = {x : Circle × Circle | x.1 = x.2 ^ p} := by
  ext ⟨a, b⟩
  simp only [torusCurve, mem_range, zpow_one, Prod.mk.injEq, mem_ofPred_eq]
  exact ⟨fun ⟨_, h1, h2⟩ => by rw [← h1, ← h2], fun h => ⟨b, h.symm, rfl⟩⟩

/-- Half a turn of the circle is multiplication by `-1`. -/
theorem circle_exp_pi_mul_eq_neg (z : Circle) : Circle.exp Real.pi * z = -z := by
  ext
  simp [Circle.coe_exp]

/-- No point of the circle is its own opposite. -/
theorem circle_ne_neg_self (z : Circle) : z ≠ -z := by
  intro h
  have h1 : (z : ℂ) = -(z : ℂ) := by
    have := congrArg (fun w : Circle => (w : ℂ)) h
    simpa using this
  have h2 : (z : ℂ) = 0 := by linear_combination h1 / 2
  exact z.coe_ne_zero h2

/-- **Two parallel curves of slope `(1, q)` of the torus.**  In the skein algebra of the torus
the class of the two disjoint curves `w = z ^ q` and `w = -z ^ q` is the square of the class of
the curve of slope `(1, q)`. -/
theorem curveClass_torus_graph_pair (q : ℤ) :
    curveClass Surface.torusOrientation R A
        {p : Circle × Circle | p.2 = p.1 ^ q ∨ p.2 = -p.1 ^ q} =
      curveClass Surface.torusOrientation R A (torusCurve 1 q) ^ 2 := by
  have hcop : IsCoprime (1 : ℤ) q := isCoprime_one_left
  have hC : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) = torusCurve 1 q ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨_, coe_ofSet_torusCurve_prod_Icc hcop (by norm_num)⟩
  have him : (fun p : Circle × Circle => (Circle.exp 0 * p.1, Circle.exp Real.pi * p.2)) ''
      torusCurve 1 q = {p : Circle × Circle | p.2 = -p.1 ^ q} := by
    rw [torusCurve_one_left]
    ext ⟨a, b⟩
    simp only [mem_image, mem_ofPred_eq, Prod.mk.injEq, Prod.exists, Circle.exp_zero, one_mul,
      circle_exp_pi_mul_eq_neg]
    constructor
    · rintro ⟨a', b', h, rfl, rfl⟩
      rw [h]
    · intro h
      exact ⟨a, -b, by rw [h, neg_neg], rfl, neg_neg b⟩
  have hset : {p : Circle × Circle | p.2 = p.1 ^ q ∨ p.2 = -p.1 ^ q} =
      torusCurve 1 q ∪
        (fun p : Circle × Circle => (Circle.exp 0 * p.1, Circle.exp Real.pi * p.2)) ''
          torusCurve 1 q := by
    rw [him, torusCurve_one_left]
    rfl
  rw [hset]
  refine curveClass_union_torus_translate R A hC 0 Real.pi ?_
  rw [him, torusCurve_one_left, disjoint_left]
  intro p h1 h2
  exact circle_ne_neg_self _ (h1.symm.trans h2)

/-- **Two parallel curves of slope `(p, 1)` of the torus.**  In the skein algebra of the torus
the class of the two disjoint curves `z = w ^ p` and `z = -w ^ p` is the square of the class of
the curve of slope `(p, 1)`. -/
theorem curveClass_torus_cograph_pair (p : ℤ) :
    curveClass Surface.torusOrientation R A
        {x : Circle × Circle | x.1 = x.2 ^ p ∨ x.1 = -x.2 ^ p} =
      curveClass Surface.torusOrientation R A (torusCurve p 1) ^ 2 := by
  have hcop : IsCoprime p (1 : ℤ) := isCoprime_one_right
  have hC : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) = torusCurve p 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨_, coe_ofSet_torusCurve_prod_Icc hcop (by norm_num)⟩
  have him : (fun x : Circle × Circle => (Circle.exp Real.pi * x.1, Circle.exp 0 * x.2)) ''
      torusCurve p 1 = {x : Circle × Circle | x.1 = -x.2 ^ p} := by
    rw [torusCurve_one_right]
    ext ⟨a, b⟩
    simp only [mem_image, mem_ofPred_eq, Prod.mk.injEq, Prod.exists, Circle.exp_zero, one_mul,
      circle_exp_pi_mul_eq_neg]
    constructor
    · rintro ⟨a', b', h, rfl, rfl⟩
      rw [h]
    · intro h
      exact ⟨-a, b, by rw [h, neg_neg], neg_neg a, rfl⟩
  have hset : {x : Circle × Circle | x.1 = x.2 ^ p ∨ x.1 = -x.2 ^ p} =
      torusCurve p 1 ∪
        (fun x : Circle × Circle => (Circle.exp Real.pi * x.1, Circle.exp 0 * x.2)) ''
          torusCurve p 1 := by
    rw [him, torusCurve_one_right]
    rfl
  rw [hset]
  refine curveClass_union_torus_translate R A hC Real.pi 0 ?_
  rw [him, torusCurve_one_right, disjoint_left]
  intro x h1 h2
  exact circle_ne_neg_self _ (h1.symm.trans h2)

/-- In the skein algebra of the torus the class of the two parallel meridians `Circle × {1}` and
`Circle × {-1}` is the square of the class of the meridian, the curve of slope `(1, 0)`. -/
theorem curveClass_torus_meridian_pair :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} =
      curveClass Surface.torusOrientation R A (torusCurve 1 0) ^ 2 := by
  simpa using curveClass_torus_graph_pair R A 0

/-- In the skein algebra of the torus the class of the two parallel longitudes `{1} × Circle` and
`{-1} × Circle` is the square of the class of the longitude, the curve of slope `(0, 1)`. -/
theorem curveClass_torus_longitude_pair :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} =
      curveClass Surface.torusOrientation R A (torusCurve 0 1) ^ 2 := by
  simpa using curveClass_torus_cograph_pair R A 0

/-- In the skein algebra of the torus the class of the diagonal `w = z` together with its
parallel copy `w = -z` is the square of the class of the curve of slope `(1, 1)`. -/
theorem curveClass_torus_diagonal_pair :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.2 = p.1 ∨ p.2 = -p.1} =
      curveClass Surface.torusOrientation R A (torusCurve 1 1) ^ 2 := by
  simpa using curveClass_torus_graph_pair R A 1

/-- In the skein algebra of the torus the class of the antidiagonal `w = z⁻¹` together with its
parallel copy `w = -z⁻¹` is the square of the class of the curve of slope `(1, -1)`. -/
theorem curveClass_torus_antidiagonal_pair :
    curveClass Surface.torusOrientation R A
        {p : Circle × Circle | p.2 = p.1⁻¹ ∨ p.2 = -p.1⁻¹} =
      curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) ^ 2 := by
  simpa using curveClass_torus_graph_pair R A (-1)

end Torus

end Skein
