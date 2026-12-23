/-
The fundamental group and the first homology of a surgery on a knot; the surgeries on the
trefoil.
-/
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Manifold3.KnotSurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryHomologySphere

/-!
# The fundamental group and the first homology of a surgery on a knot

Let `M` be obtained by a surgery with coefficient `p / q` along a tube `T` of a knot `K`.  The
fundamental group of `M` is the group of the knot modulo the normal closure of the slope, the
curve `t ↦ T 0 (2π q t, e^{2π i p t})` of the boundary torus, which is the `p`-th power of the
meridian times the `q`-th power of the parallel.  For a knot of the 3-sphere and a tube with
framing `k`, the parallel is `k` times the meridian in the first homology of the knot complement,
which is infinite cyclic, so the first homology of `M` is cyclic of order `|p + q k|`.

## Main results

* `Manifold3.SurgeryData.exists_mulEquiv_quotient_normalClosure`,
  `Manifold3.IsOrientedDehnSurgery.exists_mulEquiv_quotient_normalClosure`: the fundamental group
  of the surgered manifold is the knot group modulo the normal closure of the slope.
* `Manifold3.IsOrientedDehnSurgery.nonempty_homologyOne_addEquiv_zmod`,
  `Manifold3.IsOrientedDehnSurgery.card_abelianization`: for a knot of the 3-sphere and a tube
  with framing `k`, the first homology of the surgery with coefficient `p / q` is cyclic of
  order `|p + q k|`.
* `Manifold3.IsOrientedDehnSurgery.isIntegralHomologySphere_iff`,
  `Manifold3.IsOrientedDehnSurgery.isIntegralHomologySphere_iff_of_isZeroFramed`,
  `Manifold3.IsOrientedDehnSurgery.isIntegralHomologySphere_torusKnot_iff`: the surgery is an
  integral homology sphere exactly when `p + q k = ± 1`.

## The surgeries on the trefoil

The group of the trefoil is `⟨x, y | x² = y³⟩`, and modulo its centre the slope `p / q` of the
tube twisted `k` times with respect to the Clifford torus is the `(p + k q)`-th power of the
meridian, which is `x y` or `x y⁻¹` there.  So the fundamental group of the surgery maps onto
every quotient of the triangle group `(2, 3, p + k q)`.

* `Knot.TrefoilMeridian.exists_sq_eq_one_and_cube_eq_one_and_zpow_eq_one`: the triangle group
  `(2, 3, n)` has a quotient that is not commutative, for `n ≠ ± 1`.
* `Manifold3.IsOrientedDehnSurgery.exists_monoidHom_trefoil`,
  `Manifold3.IsOrientedDehnSurgery.exists_mul_ne_mul_trefoil`: the fundamental group of the
  surgery is not commutative when `p + k q ≠ ± 1`.
* `Manifold3.IsOrientedDehnSurgery.not_simplyConnectedSpace_trefoil_of_ne_zero`,
  `Manifold3.IsDehnSurgery.isEmpty_homeomorph_sphere_trefoil`,
  `Manifold3.isDehnSurgery_trefoil_sphere_iff`: a surgery on the trefoil along a slope other
  than the meridian is not simply connected, so the 3-sphere is only obtained by the trivial
  surgery.
* `Manifold3.IsDehnSurgery.isEmpty_homeomorph_circle_prod_sphere_trefoil`,
  `Manifold3.IsDehnSurgery.isEmpty_homeomorph_circle_prod_sphere_trefoil_zero`: the `0`-surgery
  on the trefoil is not `S¹ × S²`.

## Dehn surgery of spaces

* `Manifold3.IsDehnSurgery.nonempty_homologyOne_addEquiv_zmod_of_isZeroFramed`,
  `Manifold3.IsDehnSurgery.nonempty_homologyOne_addEquiv_int`: the first homology of a space
  obtained by Dehn surgery with coefficient `p / q` on a knot of the 3-sphere, along a
  zero-framed tube, is cyclic of order `|p|`; it is infinite cyclic for the `0`-surgery.
* `Manifold3.IsDehnSurgery.eq_one_or_eq_neg_one_of_simplyConnectedSpace`: if the result is simply
  connected, then `p + q k = ± 1`.
-/

open scoped Manifold ContDiff Topology
open Set unitInterval

namespace Manifold3.SurgeryData

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L} {p q : Fin 1 → ℤ}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : L.complement → M} {h : Fin 1 → ℝ × ℂ → M} {r s : Fin 1 → ℤ}

/-- **The fundamental group of a surgery on a knot.**  For gluing data of a surgery with
coefficient `p / q` along a knot with path-connected complement, let `c` be a loop of the knot
complement that runs along the slope, `c t = T 0 (2π q t, e^{2π i p t})`.  The fundamental group
of the new manifold is the group of the knot modulo the normal closure of the class of `c`: the
isomorphism carries the image of a class of the knot group to its coset. -/
theorem exists_mulEquiv_quotient_normalClosure [IsManifold (𝓡 3) ∞ M]
    [PathConnectedSpace L.complement]
    (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ) (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin 1) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {y : L.complement} (c : Path y y)
    (hc : ∀ t : I, (c t : Y) = T 0 (q 0 * (2 * Real.pi * t),
      Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I))) :
    ∃ E : FundamentalGroup M (e y) ≃* FundamentalGroup L.complement y ⧸
        Subgroup.normalClosure {FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)},
      ∀ g : FundamentalGroup L.complement y,
        E (FundamentalGroup.map (⟨e, he.continuous⟩ : C(L.complement, M)) y g) =
          QuotientGroup.mk g := by
  set N := Subgroup.normalClosure
    {FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)} with hN
  have hcN : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) ∈ N :=
    Subgroup.subset_normalClosure (mem_singleton _)
  have hρ : QuotientGroup.mk' N (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 hcN
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_map_eq he hhs hbh hcov hdet hglue c hc
    (QuotientGroup.mk' N) hρ
  have hψg : ∀ g, ψ (FundamentalGroup.map (⟨e, he.continuous⟩ : C(L.complement, M)) y g) =
      QuotientGroup.mk g := fun g => DFunLike.congr_fun hψ g
  have hker : N ≤ (FundamentalGroup.map (⟨e, he.continuous⟩ : C(L.complement, M)) y).ker := by
    refine Subgroup.normalClosure_le_normal fun g hg => ?_
    rw [mem_singleton_iff.1 hg]
    exact MonoidHom.mem_ker.2 (map_slope_eq_one he.continuous (hhs 0).continuous hglue c hc)
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_one ψ).2 fun a ha => ?_
    obtain ⟨g, rfl⟩ := map_surjective he hhs hbh hcov hdet hglue y a
    rw [hψg] at ha
    exact hker ((QuotientGroup.eq_one_iff _).1 ha)
  have hsurj : Function.Surjective ψ := by
    intro b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨_, hψg g⟩
  exact ⟨MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩, hψg⟩

end Manifold3.SurgeryData

namespace Manifold3

open Metric

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {oY : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {p q : Fin 1 → ℤ} {oM : Manifold.Orientation (𝓡 3) M}

/-- **The fundamental group of an oriented Dehn surgery on a knot.**  Let `M` be obtained from a
Hausdorff 3-manifold `Y` by oriented Dehn surgery with coefficient `p / q` along a tube `T` of a
knot `K` with path-connected complement, and let `c` be a loop of the knot complement that runs
along the slope, `c t = T 0 (2π q t, e^{2π i p t})`.  Then the fundamental group of `M`, at some
base point, is the group of the knot modulo the normal closure of the class of `c`. -/
theorem IsOrientedDehnSurgery.exists_mulEquiv_quotient_normalClosure {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    {T : Knot.Tube K} [PathConnectedSpace K.complement]
    (hs : IsOrientedDehnSurgery oY T p q oM) {y : K.complement} (c : Path y y)
    (hc : ∀ t : I, (c t : Y) = T 0 (q 0 * (2 * Real.pi * t),
      Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I))) :
    ∃ x : M, Nonempty (FundamentalGroup M x ≃* FundamentalGroup K.complement y ⧸
      Subgroup.normalClosure {FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)}) := by
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨E, -⟩ := SurgeryData.exists_mulEquiv_quotient_normalClosure he.isEmbedding hhs hbh
    hcov hdet hglue c hc
  exact ⟨e y, ⟨E⟩⟩

/-- The number of elements of the abelianised fundamental group of a surgery on a knot of the
3-sphere: `|p + q k|` for the coefficient `p / q` in a tube with framing `k`; the value `0`
stands for an infinite group. -/
theorem IsOrientedDehnSurgery.card_abelianization
    (hs : IsOrientedDehnSurgery oY T p q oM) {k : ℤ} (hk : T.HasFraming 0 k) (x : M) :
    Nat.card (Abelianization (FundamentalGroup M x)) = (p 0 + q 0 * k).natAbs := by
  obtain ⟨E⟩ := hs.nonempty_abelianization_mulEquiv_zmod hk x
  rw [Nat.card_congr (E.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]

/-- **The first homology of a surgery on a knot of the 3-sphere.**  Let `T` be a tube of a knot
in the 3-sphere with framing `k`.  If `M` is obtained from the 3-sphere by oriented Dehn surgery
along `T` with coefficient `p / q`, then the first singular homology group of `M` with integer
coefficients is cyclic of order `|p + q k|`, and infinite cyclic when `p + q k = 0`. -/
theorem IsOrientedDehnSurgery.nonempty_homologyOne_addEquiv_zmod
    (hs : IsOrientedDehnSurgery oY T p q oM) {k : ℤ} (hk : T.HasFraming 0 k) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ≃+ ZMod (p 0 + q 0 * k).natAbs) := by
  have := hs.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ : Nonempty M := PathConnectedSpace.nonempty
  obtain ⟨E⟩ := hs.nonempty_abelianization_mulEquiv_zmod hk x
  exact ⟨(Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x).symm.trans
    ((MulEquiv.toAdditive E).trans (AddEquiv.additiveMultiplicative _))⟩

/-- **Which surgeries on a knot of the 3-sphere are homology spheres.**  Let `T` be a tube of a
knot in the 3-sphere with framing `k`.  A manifold obtained from the 3-sphere by oriented Dehn
surgery along `T` with coefficient `p / q` is an integral homology sphere exactly when
`p + q k` is `1` or `-1`. -/
theorem IsOrientedDehnSurgery.isIntegralHomologySphere_iff
    (hs : IsOrientedDehnSurgery oY T p q oM) {k : ℤ} (hk : T.HasFraming 0 k) :
    IsIntegralHomologySphere (𝓡 3) M ↔ p 0 + q 0 * k = 1 ∨ p 0 + q 0 * k = -1 := by
  have hpc := hs.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ : Nonempty M := PathConnectedSpace.nonempty
  obtain ⟨E⟩ := hs.nonempty_abelianization_mulEquiv_zmod hk x
  have hsub : Subsingleton (Abelianization (FundamentalGroup M x)) ↔
      p 0 + q 0 * k = 1 ∨ p 0 + q 0 * k = -1 := by
    rw [(E.toEquiv.trans Multiplicative.toAdd).subsingleton_congr, ZMod.subsingleton_iff,
      Int.natAbs_eq_iff]
    rfl
  have hH₁ : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ↔
      Subsingleton (Abelianization (FundamentalGroup M x)) :=
    Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv x
  refine ⟨fun hH => hsub.1 (hH₁.1 hH.2.2.2.2.2), fun hp => ?_⟩
  have hH := hH₁.2 (hsub.2 hp)
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  have : CompactSpace M := SurgeryData.compactSpace he.isEmbedding hhs hbh hcov hdet hglue
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, hH⟩

/-- **Surgery on a zero-framed tube gives a homology sphere exactly for the coefficients
`± 1 / q`.**  Let `T` be a zero-framed tube of a knot in the 3-sphere.  A manifold obtained from
the 3-sphere by oriented Dehn surgery along `T` with coefficient `p / q` is an integral homology
sphere exactly when `p` is `1` or `-1`. -/
theorem IsOrientedDehnSurgery.isIntegralHomologySphere_iff_of_isZeroFramed
    (hs : IsOrientedDehnSurgery oY T p q oM) (hT : T.IsZeroFramed) :
    IsIntegralHomologySphere (𝓡 3) M ↔ p 0 = 1 ∨ p 0 = -1 := by
  rw [hs.isIntegralHomologySphere_iff (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0),
    mul_zero, add_zero]

/-- **Surgery on a torus knot.**  The tube of the torus knot `T(a, b)` twisted `j` times with
respect to the Clifford torus has framing `a b + j`, so a manifold obtained from the 3-sphere by
oriented Dehn surgery along it with coefficient `p / q` is an integral homology sphere exactly
when `p + q (a b + j)` is `1` or `-1`. -/
theorem IsOrientedDehnSurgery.isIntegralHomologySphere_torusKnot_iff {a b : ℤ}
    {h : Int.gcd a b = 1} {j : ℤ}
    (hs : IsOrientedDehnSurgery oY (Knot.TorusKnotTube.tube a b h j) p q oM) :
    IsIntegralHomologySphere (𝓡 3) M ↔
      p 0 + q 0 * (a * b + j) = 1 ∨ p 0 + q 0 * (a * b + j) = -1 :=
  hs.isIntegralHomologySphere_iff (Knot.TorusKnotTube.hasFraming_tube a b h j)

end Manifold3

namespace Knot.TrefoilMeridian

/-- In a group with `a ^ 2 = 1`, `b ^ 3 = 1` and `(a * b) ^ n = 1`, the `n`-th power of
`a ^ i * b ^ j` is trivial when `i` is odd and `j` is prime to `3`: the element is `a * b` or
`a * b⁻¹`, and the second is conjugate to the inverse of the first. -/
theorem zpow_mul_zpow_zpow_eq_one {G : Type*} [Group G] {a b : G} (ha : a ^ 2 = 1)
    (hb : b ^ 3 = 1) {n : ℤ} (hab : (a * b) ^ n = 1) {i j : ℤ} (hi : Odd i)
    (hj : ¬ (3 : ℤ) ∣ j) : (a ^ i * b ^ j) ^ n = 1 := by
  have ha2 : a ^ (2 : ℤ) = 1 := by exact_mod_cast ha
  have hb3 : b ^ (3 : ℤ) = 1 := by exact_mod_cast hb
  have hai : a ^ i = a := by
    obtain ⟨k, rfl⟩ := hi
    rw [zpow_add, zpow_mul, ha2, one_zpow, one_mul, zpow_one]
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact ha)
  rw [hai]
  have hj3 : j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hj3 with hj1 | hj2
  · have hbj : b ^ j = b := by
      have : j = 3 * (j / 3) + 1 := by omega
      rw [this, zpow_add, zpow_mul, hb3, one_zpow, one_mul, zpow_one]
    rw [hbj, hab]
  · have hbj : b ^ j = b⁻¹ := by
      have : j = 3 * (j / 3 + 1) + (-1) := by omega
      rw [this, zpow_add, zpow_mul, hb3, one_zpow, one_mul, zpow_neg_one]
    have hc : a * b⁻¹ = a * (a * b)⁻¹ * a⁻¹ := by
      rw [mul_inv_rev, ha']
      simp only [mul_assoc]
      rw [← sq, ha, mul_one]
    rw [hbj, hc, conj_zpow, inv_zpow, hab, inv_one, mul_one, mul_inv_cancel]

/-- A homomorphism of the group `⟨x, y | x² = y³⟩` with prescribed images `a` of `x` and `b` of
`y`, for an involution `a` and an element `b` of order dividing three. -/
theorem exists_monoidHom_of_sq_eq_one {G : Type*} [Group G] {a b : G} (ha : a ^ 2 = 1)
    (hb : b ^ 3 = 1) :
    ∃ φ : PresentedGroup {FreeGroup.zpowRelator 2 3} →* G,
      φ (PresentedGroup.of 0) = a ∧ φ (PresentedGroup.of 1) = b := by
  have hr : ∀ r ∈ ({FreeGroup.zpowRelator 2 3} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![a, b] r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    rw [FreeGroup.zpowRelator, map_mul, map_inv, map_zpow, map_zpow, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    have ha2 : a ^ (2 : ℤ) = 1 := by exact_mod_cast ha
    have hb3 : b ^ (3 : ℤ) = 1 := by exact_mod_cast hb
    simp [ha2, hb3]
  exact ⟨PresentedGroup.toGroup hr, by simp, by simp⟩

open Matrix in
/-- **The triangle groups `(2, 3, n)` are not commutative.**  For every integer `n` other than
`1` and `-1` some group has elements `a` and `b` with `a ^ 2 = 1`, `b ^ 3 = 1` and
`(a * b) ^ n = 1` that do not commute: in the group of `2 × 2` matrices of determinant one over
the integers modulo `n`, modulo its centre, take the classes of `S = !![0, -1; 1, 0]` and of
`S * T`, where `T = !![1, 1; 0, 1]`; here the quotient by the centre is realised by the action of
the group on itself by conjugation. -/
theorem exists_sq_eq_one_and_cube_eq_one_and_zpow_eq_one {n : ℤ} (hn : n ≠ 1) (hn' : n ≠ -1) :
    ∃ (G : Type) (_ : Group G) (a b : G),
      a ^ 2 = 1 ∧ b ^ 3 = 1 ∧ (a * b) ^ n = 1 ∧ a * b ≠ b * a := by
  have hnt : Nontrivial (ZMod n.natAbs) := ZMod.nontrivial_iff.2 (by omega)
  set f : ℤ →+* ZMod n.natAbs := Int.castRingHom (ZMod n.natAbs) with hf
  set s : SpecialLinearGroup (Fin 2) (ZMod n.natAbs) :=
    SpecialLinearGroup.map f ModularGroup.S with hs
  set t : SpecialLinearGroup (Fin 2) (ZMod n.natAbs) :=
    SpecialLinearGroup.map f ModularGroup.T with ht
  -- an element with matrix `-1` acts trivially by conjugation
  have hcentral : ∀ c : SpecialLinearGroup (Fin 2) ℤ,
      (c : Matrix (Fin 2) (Fin 2) ℤ) = -1 → MulAut.conj (SpecialLinearGroup.map f c) = 1 := by
    intro c hc
    refine MulEquiv.ext fun g => ?_
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    show f.mapMatrix (c : Matrix (Fin 2) (Fin 2) ℤ) *
      (g : Matrix (Fin 2) (Fin 2) (ZMod n.natAbs)) =
        (g : Matrix (Fin 2) (Fin 2) (ZMod n.natAbs)) *
          f.mapMatrix (c : Matrix (Fin 2) (Fin 2) ℤ)
    rw [hc, map_neg, map_one, neg_one_mul, mul_neg_one]
  have hs2 : ((ModularGroup.S * ModularGroup.S : SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = -1 := ModularGroup.S_mul_S_eq
  have hst3 : (((ModularGroup.S * ModularGroup.T) ^ 3 : SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
    decide
  have htn : t ^ n = 1 := by
    rw [ht, ← map_zpow]
    apply Subtype.ext
    show f.mapMatrix ((ModularGroup.T ^ n : SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = 1
    rw [ModularGroup.coe_T_zpow]
    have h0 : f n = 0 :=
      (CharP.intCast_eq_zero_iff (ZMod n.natAbs) n.natAbs n).2 (Int.natAbs_dvd.2 dvd_rfl)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0]
  refine ⟨MulAut (SpecialLinearGroup (Fin 2) (ZMod n.natAbs)), inferInstance, MulAut.conj s,
    MulAut.conj (s * t), ?_, ?_, ?_, ?_⟩
  · rw [← map_pow, sq, hs, ← map_mul]
    exact hcentral _ hs2
  · rw [← map_pow, hs, ht, ← map_mul, ← map_pow]
    exact hcentral _ hst3
  · rw [← map_mul, ← mul_assoc, map_mul (MulAut.conj), hs, ← map_mul (SpecialLinearGroup.map f),
      hcentral _ hs2, one_mul, ← map_zpow, htn, map_one]
  · -- the two products act differently on `S`
    intro h1
    have hX : MulAut.conj s * MulAut.conj (s * t) = MulAut.conj (SpecialLinearGroup.map f
        (ModularGroup.S * (ModularGroup.S * ModularGroup.T))) := by
      rw [← map_mul, hs, ht, ← map_mul, ← map_mul]
    have hY : MulAut.conj (s * t) * MulAut.conj s = MulAut.conj (SpecialLinearGroup.map f
        (ModularGroup.S * ModularGroup.T * ModularGroup.S)) := by
      rw [← map_mul, hs, ht, ← map_mul, ← map_mul]
    have key : ∀ z : SpecialLinearGroup (Fin 2) ℤ, MulAut.conj (SpecialLinearGroup.map f z) s =
        SpecialLinearGroup.map f (z * ModularGroup.S * z⁻¹) := by
      intro z
      rw [MulAut.conj_apply, hs, map_mul, map_mul, map_inv]
    rw [hX, hY] at h1
    have h2 := DFunLike.congr_fun h1 s
    rw [key, key] at h2
    have h3 := congrArg (fun g : SpecialLinearGroup (Fin 2) (ZMod n.natAbs) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod n.natAbs)) 1 0) h2
    have e1 : ((ModularGroup.S * (ModularGroup.S * ModularGroup.T) * ModularGroup.S *
        (ModularGroup.S * (ModularGroup.S * ModularGroup.T))⁻¹ : SpecialLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by decide
    have e2 : ((ModularGroup.S * ModularGroup.T * ModularGroup.S * ModularGroup.S *
        (ModularGroup.S * ModularGroup.T * ModularGroup.S)⁻¹ : SpecialLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 2 := by decide
    have h4 : f 1 = f 2 := by
      rw [← e1, ← e2]
      exact h3
    rw [map_one, map_ofNat, ← one_add_one_eq_two, left_eq_add] at h4
    exact one_ne_zero h4

end Knot.TrefoilMeridian

namespace Manifold3

open Knot Knot.TorusKnotTube in
/-- **Homomorphisms of the fundamental group of a surgery on the trefoil.**  Let `N` be obtained
from the 3-sphere by oriented Dehn surgery with coefficient `p / q` on the trefoil `T(2, 3)`,
measured in its tube twisted `k` times with respect to the Clifford torus.  Let `a` and `b` be
elements of a group with `a ^ 2 = 1`, `b ^ 3 = 1` and `(a * b) ^ (p + k q) = 1`.  Then some
homomorphism of the fundamental group of `N` has `a` and `b` in its image: the group of the
trefoil `⟨x, y | x² = y³⟩` maps onto the group generated by `a` and `b`, the slope goes to
`(a * b) ^ (p + k q)` or to a conjugate of its inverse, and the fundamental group of `N` is the
group of the knot modulo the slope. -/
theorem IsOrientedDehnSurgery.exists_monoidHom_trefoil {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (h : Int.gcd 2 3 = 1) {k : ℤ} {p q : Fin 1 → ℤ}
    {oY : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) N}
    (hs : IsOrientedDehnSurgery oY (tube 2 3 h k) p q oN)
    {G : Type*} [Group G] {a b : G} (ha : a ^ 2 = 1) (hb : b ^ 3 = 1)
    (hab : (a * b) ^ (p 0 + k * q 0) = 1) :
    ∃ (x : N) (ψ : FundamentalGroup N x →* G), a ∈ ψ.range ∧ b ∈ ψ.range := by
  obtain ⟨hN, -, e, hh, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hN
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (hh i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  set K := torusKnot 2 3 h with hK
  set T := tube 2 3 h k with hT
  have hKpc : IsPathConnected
      (K.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [Knot.Tube.coe_complement_eq_compl_range K]
    exact T.isPathConnected_compl_range 0
  have : PathConnectedSpace K.complement := isPathConnected_iff_pathConnectedSpace.1 hKpc
  -- the base point and the slope on the boundary torus
  let y : K.complement := T.torusMap 0 (0, 0)
  let c : Path y y := FundamentalGroup.gridLoop (T.continuous_torusMap 0)
    (T.torusMap_add_one_left 0) (T.torusMap_add_one_right 0) rfl (q 0) (p 0)
  have hc : ∀ t : I, ((c t : K.complement) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (q 0 * (2 * Real.pi * t), Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I)) := by
    intro t
    show ((FundamentalGroup.gridLoop (T.continuous_torusMap 0) (T.torusMap_add_one_left 0)
      (T.torusMap_add_one_right 0) rfl (q 0) (p 0) t : K.complement) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    rw [FundamentalGroup.gridLoop_apply]
    show T 0 (2 * Real.pi * ((0 : ℝ) + t * ((q 0 : ℤ) : ℝ)),
      Complex.exp (2 * Real.pi * (((0 : ℝ) + t * ((p 0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)) = _
    congr 2
    · ring
    · push_cast
      ring_nf
  -- the knot group in the presentation of the trefoil
  let Φ : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_eq_compl_range K)
  have hx : torusPlane 2 3 h (0, 0) = Φ y := by
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_torusPlane]
    show _ = ((tube 2 3 h k 0 (2 * Real.pi * (0 : ℝ),
      Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
    rw [coe_tube, tubeFun_eq_tubeFun_zero 2 3 k]
    simp
  let g₁ : Path (Φ y) (Φ y) := FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
    (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 0
  let g₂ : Path (Φ y) (Φ y) := FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
    (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 0 1
  obtain ⟨Θ, hΘL, i, j, hi, hj, hΘM⟩ := exists_mulEquiv_presentedGroup_meridian_two_three h
    g₁ g₂
    (fun s => by
      show (((FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
        (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 0 s :
          ↥(Set.range (torusKnot 2 3 h 0))ᶜ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4)) = _
      rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
      simp)
    (fun s => by
      show (((FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
        (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 0 1 s :
          ↥(Set.range (torusKnot 2 3 h 0))ᶜ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4)) = _
      rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
      simp)
  -- the slope is the `(q, p + k q)` curve of the untwisted torus
  have hcΦ : c.map Φ.continuous = FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx (q 0)
        (p 0 + k * q 0) := by
    refine Path.ext (funext fun t => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_torusPlane]
    show (((c t : K.complement) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [hc t, hT, coe_tube, tubeFun_eq_tubeFun_zero 2 3 k, ← Complex.exp_add]
    congr 2
    · simp only [zero_add]
      ring
    · simp only [zero_add]
      congr 1
      push_cast
      ring
  let E : FundamentalGroup K.complement y ≃* FundamentalGroup ↥(Set.range (K 0))ᶜ (Φ y) :=
    MulEquiv.ofBijective (FundamentalGroup.map (Φ : C(K.complement, ↥(Set.range (K 0))ᶜ)) y)
      (FundamentalGroup.map_homeomorph_bijective Φ y)
  obtain ⟨φ, hφ0, hφ1⟩ := Knot.TrefoilMeridian.exists_monoidHom_of_sq_eq_one ha hb
  let ρ : FundamentalGroup K.complement y →* G := (φ.comp Θ.toMonoidHom).comp E.toMonoidHom
  have hEc : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c.map Φ.continuous)) := rfl
  have hρ : ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) = 1 := by
    show φ (Θ (E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)))) = 1
    rw [hEc, hcΦ, FundamentalGroup.gridLoop_eq_zpow_mul_zpow, map_mul, map_zpow, map_zpow, hΘL,
      hΘM, map_mul, map_zpow, map_zpow, map_pow, map_mul, map_zpow, map_zpow, hφ0, hφ1, ha,
      one_zpow, one_mul]
    exact Knot.TrefoilMeridian.zpow_mul_zpow_zpow_eq_one ha hb hab hi hj
  obtain ⟨ψ, hψ⟩ := SurgeryData.exists_monoidHom_comp_map_eq he.isEmbedding hhs hbh hcov hdet
    hglue c hc ρ hρ
  have key : ∀ w : PresentedGroup {FreeGroup.zpowRelator 2 3}, φ w ∈ ψ.range := by
    intro w
    have h8 := DFunLike.congr_fun hψ (E.symm (Θ.symm w))
    have h9 : ρ (E.symm (Θ.symm w)) = φ w := by
      show φ (Θ (E (E.symm (Θ.symm w)))) = _
      rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rw [h9, MonoidHom.comp_apply] at h8
    exact ⟨_, h8⟩
  exact ⟨_, ψ, hφ0 ▸ key _, hφ1 ▸ key _⟩

open Metric

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {oY : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {p q : Fin 1 → ℤ} {oM : Manifold.Orientation (𝓡 3) M}

open Knot.TorusKnotTube in
/-- **The fundamental group of a surgery on the trefoil is not commutative**, apart from the
lens space surgeries.  Let `M` be obtained from the 3-sphere by oriented Dehn surgery with
coefficient `p / q` on the trefoil `T(2, 3)`, measured in its tube twisted `k` times with respect
to the Clifford torus.  If `p + k q` is neither `1` nor `-1`, then two elements of the
fundamental group of `M`, at some base point, do not commute: the group maps onto a quotient of
the triangle group `(2, 3, p + k q)` that is not commutative. -/
theorem IsOrientedDehnSurgery.exists_mul_ne_mul_trefoil (h : Int.gcd 2 3 = 1) {k : ℤ}
    (hs : IsOrientedDehnSurgery oY (tube 2 3 h k) p q oM)
    (hn : p 0 + k * q 0 ≠ 1) (hn' : p 0 + k * q 0 ≠ -1) :
    ∃ (x : M) (g g' : FundamentalGroup M x), g * g' ≠ g' * g := by
  obtain ⟨G, _, a, b, ha, hb, hab, hne⟩ :=
    Knot.TrefoilMeridian.exists_sq_eq_one_and_cube_eq_one_and_zpow_eq_one hn hn'
  obtain ⟨x, ψ, ⟨g, rfl⟩, ⟨g', rfl⟩⟩ := hs.exists_monoidHom_trefoil h ha hb hab
  exact ⟨x, g, g', fun hc => hne (by rw [← map_mul, hc, map_mul])⟩

open Knot.TorusKnotTube in
/-- **A non-trivial surgery on the trefoil is not simply connected.**  Let `M` be obtained from
the 3-sphere by oriented Dehn surgery with coefficient `p / q` on the trefoil `T(2, 3)`, measured
in its tube twisted `k` times with respect to the Clifford torus.  If `q ≠ 0`, so that the slope
is not the meridian, then `M` is not simply connected: either `p + k q` is not `± 1` and the
fundamental group is not commutative, or `p + k q = ± 1` and the first homology has
`|6 q ± 1| > 1` elements. -/
theorem IsOrientedDehnSurgery.not_simplyConnectedSpace_trefoil_of_ne_zero
    (h : Int.gcd 2 3 = 1) {k : ℤ} (hs : IsOrientedDehnSurgery oY (tube 2 3 h k) p q oM)
    (hq : q 0 ≠ 0) : ¬ SimplyConnectedSpace M := by
  intro hsc
  by_cases hn : p 0 + k * q 0 = 1 ∨ p 0 + k * q 0 = -1
  · obtain ⟨x⟩ : Nonempty M := inferInstance
    have hcard := hs.card_abelianization (hasFraming_tube 2 3 h k) x
    have : Subsingleton (Abelianization (FundamentalGroup M x)) :=
      (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup M x))).subsingleton
    rw [Nat.card_unique] at hcard
    have e : p 0 + q 0 * (2 * 3 + k) = (p 0 + k * q 0) + 6 * q 0 := by ring
    rw [e] at hcard
    rcases hn with hn | hn <;> rw [hn] at hcard <;> omega
  · rw [not_or] at hn
    obtain ⟨x, g, g', hgg⟩ := hs.exists_mul_ne_mul_trefoil h hn.1 hn.2
    exact hgg (Subsingleton.elim _ _)

open Knot.TorusKnotTube in
/-- **The surgery theorem of Gordon and Luecke for the trefoil.**  A space obtained from the
3-sphere by Dehn surgery on the trefoil `T(2, 3)` with coefficient `p / q`, where `q ≠ 0`, so
that the slope is not the meridian, is not homeomorphic to the 3-sphere; the coefficient is
measured in any of the tubes of the trefoil, twisted `k` times with respect to the Clifford
torus. -/
theorem IsDehnSurgery.isEmpty_homeomorph_sphere_trefoil (h : Int.gcd 2 3 = 1) {k : ℤ}
    {W : Type*} [TopologicalSpace W] (hW : IsDehnSurgery (tube 2 3 h k) p q W) (hq : q 0 ≠ 0) :
    IsEmpty (W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨N, _, _, _, oN, hs, ⟨g⟩⟩ := hW.exists_isOrientedDehnSurgery
    (Manifold.sphereOrientation 3) (preservesOrientation_tube 2 3 h k)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact hs.not_simplyConnectedSpace_trefoil_of_ne_zero h hq
    (g.symm.trans f).toHomotopyEquiv.simplyConnectedSpace

open Knot.TorusKnotTube in
/-- **Which surgeries on the trefoil give the 3-sphere.**  The 3-sphere is obtained from itself
by Dehn surgery on the trefoil `T(2, 3)` with coefficient `p / q` exactly for the trivial
surgery: `q = 0` and `p = ± 1`. -/
theorem isDehnSurgery_trefoil_sphere_iff (h : Int.gcd 2 3 = 1) (k : ℤ) (p q : Fin 1 → ℤ) :
    IsDehnSurgery (tube 2 3 h k) p q (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      (p 0 = 1 ∨ p 0 = -1) ∧ q 0 = 0 := by
  constructor
  · intro hW
    have hq : q 0 = 0 := by
      by_contra hq
      exact (hW.isEmpty_homeomorph_sphere_trefoil h hq).false (Homeomorph.refl _)
    have hc := hW.isCoprime 0
    rw [hq, isCoprime_zero_right, Int.isUnit_iff] at hc
    exact ⟨hc, hq⟩
  · rintro ⟨hp, hq⟩
    refine (isDehnSurgery_one_zero (tube 2 3 h k)).of_neg fun i => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rcases hp with hp | hp
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hp, by rw [hq, neg_zero]⟩

open Knot.TorusKnotTube in
/-- **No surgery on the trefoil with a non-commutative triangle group is `S¹ × S²`.**  A space
obtained from the 3-sphere by Dehn surgery on the trefoil `T(2, 3)` with coefficient `p / q`,
measured in its tube twisted `k` times with respect to the Clifford torus, is not homeomorphic to
`S¹ × S²` when `p + k q` is neither `1` nor `-1`: its fundamental group is not commutative. -/
theorem IsDehnSurgery.isEmpty_homeomorph_circle_prod_sphere_trefoil (h : Int.gcd 2 3 = 1)
    {k : ℤ} {W : Type*} [TopologicalSpace W] (hW : IsDehnSurgery (tube 2 3 h k) p q W)
    (hn : p 0 + k * q 0 ≠ 1) (hn' : p 0 + k * q 0 ≠ -1) :
    IsEmpty (W ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨N, _, _, _, oN, hs, ⟨g⟩⟩ := hW.exists_isOrientedDehnSurgery
    (Manifold.sphereOrientation 3) (preservesOrientation_tube 2 3 h k)
  obtain ⟨x, a, b, hab⟩ := hs.exists_mul_ne_mul_trefoil h hn hn'
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
  let E := FundamentalGroup.homeoCircleProdEquiv (g.symm.trans f) x
  exact hab (E.injective (by rw [map_mul, map_mul, mul_comm]))

open Knot.TorusKnotTube in
/-- **Property R for the trefoil.**  The `0`-surgery on the trefoil `T(2, 3)`, the Dehn surgery
with coefficient `0 / 1` measured in its zero-framed tube, is not homeomorphic to `S¹ × S²`. -/
theorem IsDehnSurgery.isEmpty_homeomorph_circle_prod_sphere_trefoil_zero
    (h : Int.gcd 2 3 = 1) {W : Type*} [TopologicalSpace W]
    (hW : IsDehnSurgery (tube 2 3 h (-(2 * 3))) (fun _ => 0) (fun _ => 1) W) :
    IsEmpty (W ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  hW.isEmpty_homeomorph_circle_prod_sphere_trefoil h (by norm_num) (by norm_num)

end Manifold3

namespace Manifold3

open Metric

universe u

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q : Fin 1 → ℤ}

/-- **The first homology of a surgery along a zero-framed tube.**  For a zero-framed tube of a
knot in the 3-sphere, the first singular homology group of every space obtained by Dehn surgery
with coefficient `p / q` is cyclic of order `|p|`: the numerator alone decides, whatever the knot
is. -/
theorem IsDehnSurgery.nonempty_homologyOne_addEquiv_zmod_of_isZeroFramed {W : Type u}
    [TopologicalSpace W] (hW : IsDehnSurgery T p q W) (hT : T.IsZeroFramed) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) ≃+ ZMod (p 0).natAbs) := by
  have h1 := hW.nonempty_homologyOne_addEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0)
  rwa [mul_zero, add_zero] at h1

/-- **The first homology of the `0`-surgery on a knot is infinite cyclic.**  For a zero-framed
tube of a knot in the 3-sphere, the first singular homology group of every space obtained by
the Dehn surgery with coefficient `0 / 1` is isomorphic to the integers. -/
theorem IsDehnSurgery.nonempty_homologyOne_addEquiv_int {W : Type u} [TopologicalSpace W]
    (hW : IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) (hT : T.IsZeroFramed) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) ≃+ ℤ) :=
  hW.nonempty_homologyOne_addEquiv_zmod_of_isZeroFramed hT

/-- **A surgery on a knot of the 3-sphere that gives the 3-sphere has `p + q k = ± 1`.**  Let `T`
be a tube of a knot in the 3-sphere with framing `k`.  If the 3-sphere is obtained by Dehn
surgery along `T` with coefficient `p / q`, or any simply connected space is, then `p + q k` is
`1` or `-1`: for a zero-framed tube, the coefficient is `± 1 / q`. -/
theorem IsDehnSurgery.eq_one_or_eq_neg_one_of_simplyConnectedSpace {W : Type*}
    [TopologicalSpace W] [SimplyConnectedSpace W] (hW : IsDehnSurgery T p q W) {k : ℤ}
    (hk : T.HasFraming 0 k) : p 0 + q 0 * k = 1 ∨ p 0 + q 0 * k = -1 := by
  obtain ⟨x⟩ : Nonempty W := inferInstance
  obtain ⟨E⟩ := hW.nonempty_abelianization_mulEquiv_zmod hk x
  have : Subsingleton (Abelianization (FundamentalGroup W x)) :=
    (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup W x))).subsingleton
  have h1 : Subsingleton (ZMod (p 0 + q 0 * k).natAbs) :=
    (E.toEquiv.trans Multiplicative.toAdd).symm.subsingleton
  rw [ZMod.subsingleton_iff, Int.natAbs_eq_iff] at h1
  exact h1

end Manifold3
