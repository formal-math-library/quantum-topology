/-
The homotopy classification of cyclic quotients of the three-sphere.
-/
import Canon.Lemmas.Manifold3.ComplexSphere.EquivariantMaps
import Canon.Lemmas.Manifold3.LensSpace.Covering

/-!
# The homotopy classification of cyclic quotients of the three-sphere

Let `ζ = exp (2πi/p)` and write `T_q` for the rotation `(z, w) ↦ (ζ z, ζ ^ q w)` of the unit
sphere of `ℂ²`, with `q` coprime to `p`.

A self-map of the sphere with `H ∘ T_q = T_{q'} ^ j ∘ H` has degree `d` with `d q ≡ j² q'`
modulo `p`, and every such `d` occurs: `(z, w) ↦ (z ^ j, w ^ m)`, with the powers taken on the
unit circle and `m q ≡ j q'`, is such a map of degree `j m`, and the degrees of two such maps
differ by a multiple of `p`, which may be prescribed.

A map between two quotients lifts to such a map, and the lift of a map homotopic to the identity
has degree `1`; so the lift of a homotopy equivalence has degree `±1` and `q q'` is plus or minus
a square modulo `p`. Conversely such maps of degree `±1` in both directions descend, and their
composites are equivariantly homotopic to the identity, since they have degree `1`.

## Main results

* `Manifold3.ComplexSphere.degree_mul_modEq`,
  `Manifold3.ComplexSphere.exists_intertwining_degree_eq`: the degrees of intertwining maps.
* `Manifold3.ComplexSphere.nonempty_homotopyEquiv_iff_of_cyclic`: the classification.
-/

open Metric Topology
open scoped unitInterval

namespace Manifold3.ComplexSphere

/-- The unit sphere of `ℂ²`. -/
private abbrev S : Type := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- `powerMapFst n` intertwines the rotation `(a, b)` with the rotation `(a ^ n, b)`. -/
theorem powerMapFst_rot (n : ℤ) (a b : Circle) (x : S) :
    powerMapFst n (rot a b x) = rot (a ^ n) b (powerMapFst n x) := by
  apply ext <;> simp [powC_circle_mul]

/-- A map intertwining one rotation with another intertwines their powers. -/
theorem intertwining_zpow {H : C(S, S)} {a b c d : Circle}
    (h : ∀ x, H (rot a b x) = rot c d (H x)) (k : ℤ) (x : S) :
    H (rot (a ^ k) (b ^ k) x) = rot (c ^ k) (d ^ k) (H x) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, zpow_add_one, zpow_add_one, zpow_add_one, rot_mul, ih, h, ← rot_mul]
  | pred i ih =>
    refine (rot c d).injective ?_
    rw [← h, ← rot_mul, ← rot_mul, ← zpow_one_add, ← zpow_one_add, ← zpow_one_add,
      ← zpow_one_add, show 1 + (-(i : ℤ) - 1) = -(i : ℤ) by ring]
    exact ih x

variable {p : ℕ} {q q' j : ℤ}

/-- The map `(z, w) ↦ (z ^ j, w ^ m)`, powers taken on the unit circle, with `m q ≡ j q'`. -/
theorem exists_model_intertwining (hq : IsCoprime (p : ℤ) q) (q' j : ℤ) :
    ∃ H : C(S, S), (∀ x, H (rot (Circle.exp (2 * Real.pi / p))
          (Circle.exp (2 * Real.pi / p) ^ q) x) =
        rot (Circle.exp (2 * Real.pi / p) ^ j) (Circle.exp (2 * Real.pi / p) ^ (q' * j)) (H x)) ∧
      degree H * q ≡ j ^ 2 * q' [ZMOD p] := by
  obtain ⟨u, v, huv⟩ := hq
  refine ⟨(powerMapFst j).comp (powerMap (v * q' * j)), fun x => ?_, ?_⟩
  · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, powerMap_rot, powerMapFst_rot,
      ← zpow_mul]
    rw [zpow_eq_zpow_of_modEq (Circle.exp_two_pi_div_pow_self p)
      (a := q * (v * q' * j)) (b := q' * j)]
    refine Int.modEq_iff_dvd.2 ⟨u * (q' * j), ?_⟩
    linear_combination (-(q' * j)) * huv
  · rw [degree_comp, degree_powerMapFst, degree_powerMap]
    refine Int.modEq_iff_dvd.2 ⟨u * (j ^ 2 * q'), ?_⟩
    linear_combination (-(j ^ 2 * q')) * huv

/-- **The degree of an intertwining map.** If `H` intertwines `(z, w) ↦ (ζ z, ζ ^ q w)` with the
`j`-th power of `(z, w) ↦ (ζ z, ζ ^ q' w)`, its degree `d` satisfies `d q ≡ j² q'`. -/
theorem degree_mul_modEq (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q) {H : C(S, S)}
    (h : ∀ x, H (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      rot (Circle.exp (2 * Real.pi / p) ^ j) (Circle.exp (2 * Real.pi / p) ^ (q' * j)) (H x)) :
    degree H * q ≡ j ^ 2 * q' [ZMOD p] := by
  obtain ⟨F, hF, hdF⟩ := exists_model_intertwining hq q' j
  have hζ := Circle.exp_two_pi_div_pow_self p
  have hpow : ∀ k : ℤ, (Circle.exp (2 * Real.pi / p) ^ k) ^ p = 1 := fun k => by
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hζ, one_zpow]
  have hdvd := dvd_degree_sub_of_intertwining hp hq (hpow j) (hpow (q' * j)) hF h
  exact ((Int.modEq_iff_dvd.2 hdvd).symm.mul_right q).trans hdF

/-- Every degree allowed by `degree_mul_modEq` occurs. -/
theorem exists_intertwining_degree_eq (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q) {d : ℤ}
    (hd : d * q ≡ j ^ 2 * q' [ZMOD p]) :
    ∃ H : C(S, S), (∀ x, H (rot (Circle.exp (2 * Real.pi / p))
          (Circle.exp (2 * Real.pi / p) ^ q) x) =
        rot (Circle.exp (2 * Real.pi / p) ^ j) (Circle.exp (2 * Real.pi / p) ^ (q' * j)) (H x)) ∧
      degree H = d := by
  obtain ⟨F, hF, hdF⟩ := exists_model_intertwining hq q' j
  have hζ := Circle.exp_two_pi_div_pow_self p
  have hpow : ∀ k : ℤ, (Circle.exp (2 * Real.pi / p) ^ k) ^ p = 1 := fun k => by
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hζ, one_zpow]
  have hdvd : (p : ℤ) ∣ (d - degree F) * q := by
    rw [sub_mul]
    exact Int.modEq_iff_dvd.1 (hdF.trans hd.symm)
  obtain ⟨t, ht⟩ := hq.dvd_of_dvd_mul_right hdvd
  obtain ⟨H, hH, hdH⟩ := exists_intertwining_degree_eq_add hp (hpow j) (hpow (q' * j)) hF t
  exact ⟨H, hH, by rw [hdH, ← ht]; ring⟩

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {f : S → X} {f' : S → X'}

/-- A continuous map between cyclic quotients of the sphere lifts to an intertwining map. -/
theorem exists_intertwining_lift (hp : p ≠ 0) (hf : IsQuotientMap f) (hf' : IsQuotientMap f')
    (hq' : IsCoprime (p : ℤ) q')
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      rot (Circle.exp (2 * Real.pi / p) ^ k) (Circle.exp (2 * Real.pi / p) ^ (q * k)) x = y)
    (hfib' : ∀ x y, f' x = f' y ↔ ∃ k : ℤ,
      rot (Circle.exp (2 * Real.pi / p) ^ k) (Circle.exp (2 * Real.pi / p) ^ (q' * k)) x = y)
    (g : C(X, X')) :
    ∃ (H : C(S, S)) (j : ℤ), (∀ x, f' (H x) = g (f x)) ∧
      ∀ x, H (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
        rot (Circle.exp (2 * Real.pi / p) ^ j) (Circle.exp (2 * Real.pi / p) ^ (q' * j)) (H x) := by
  have hc' : IsCoveringMap f' := isCoveringMap_of_cyclic hf'
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp) (Nat.pos_of_ne_zero hp) hq'
    fun x y => (hfib' x y).trans (exists_congr fun k => rot_eq_iff)
  have := simplyConnectedSpace
  have := fact_finrank_real
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨e₀, he₀⟩ := hf'.surjective (g (f samplePoint))
  obtain ⟨H, ⟨-, hH⟩, -⟩ := hc'.existsUnique_continuousMap_lifts (g.comp ⟨f, hf.continuous⟩)
    samplePoint e₀ he₀
  have hH' : ∀ x, f' (H x) = g (f x) := fun x => congrFun hH x
  set ζ := Circle.exp (2 * Real.pi / p)
  have hT : ∀ x, f (rot ζ (ζ ^ q) x) = f x := fun x =>
    ((hfib x _).2 ⟨1, by rw [zpow_one, mul_one]⟩).symm
  obtain ⟨j, hj⟩ := (hfib' (H samplePoint) (H (rot ζ (ζ ^ q) samplePoint))).1
    (by rw [hH', hH', hT])
  refine ⟨H, j, hH', congrFun (hc'.eq_of_comp_eq (H.continuous.comp (rot ζ (ζ ^ q)).continuous)
    ((rot (ζ ^ j) (ζ ^ (q' * j))).continuous.comp H.continuous) ?_ samplePoint hj.symm)⟩
  funext x
  change f' (H (rot ζ (ζ ^ q) x)) = f' (rot (ζ ^ j) (ζ ^ (q' * j)) (H x))
  rw [← (hfib' (H x) _).2 ⟨j, rfl⟩, hH', hH', hT]

/-- An intertwining map descends to the quotients. -/
theorem exists_descend (hf : IsQuotientMap f) (hf' : Continuous f')
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      rot (Circle.exp (2 * Real.pi / p) ^ k) (Circle.exp (2 * Real.pi / p) ^ (q * k)) x = y)
    (hfib' : ∀ x y, f' x = f' y ↔ ∃ k : ℤ,
      rot (Circle.exp (2 * Real.pi / p) ^ k) (Circle.exp (2 * Real.pi / p) ^ (q' * k)) x = y)
    {H : C(S, S)}
    (h : ∀ x, H (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      rot (Circle.exp (2 * Real.pi / p) ^ j) (Circle.exp (2 * Real.pi / p) ^ (q' * j)) (H x)) :
    ∃ g : C(X, X'), ∀ x, g (f x) = f' (H x) := by
  have hfac : Function.FactorsThrough (f' ∘ H) f := fun x y hxy => by
    obtain ⟨k, rfl⟩ := (hfib x y).1 hxy
    refine (hfib' _ _).2 ⟨j * k, ?_⟩
    rw [zpow_mul (Circle.exp (2 * Real.pi / p)) q k, intertwining_zpow h k x, ← zpow_mul,
      ← zpow_mul, mul_assoc q' j k]
  let fc : C(S, X) := ⟨f, hf.continuous⟩
  let gc : C(S, X') := ⟨f' ∘ H, hf'.comp H.continuous⟩
  have hfc : IsQuotientMap fc := hf
  exact ⟨hfc.lift gc hfac, fun x => congr(⇑$(hfc.lift_comp gc hfac) x)⟩

/-- A lift of a map homotopic to the identity has degree `1`. -/
theorem degree_eq_one_of_lift_homotopic_id (hp : p ≠ 0) (hf : IsQuotientMap f)
    (hq : IsCoprime (p : ℤ) q)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      rot (Circle.exp (2 * Real.pi / p) ^ k) (Circle.exp (2 * Real.pi / p) ^ (q * k)) x = y)
    {g : C(X, X)} (hg : g.Homotopic (ContinuousMap.id X)) {H : C(S, S)}
    (hH : ∀ x, f (H x) = g (f x)) : degree H = 1 := by
  have hc : IsCoveringMap f := isCoveringMap_of_cyclic hf
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp) (Nat.pos_of_ne_zero hp) hq
    fun x y => (hfib x y).trans (exists_congr fun k => rot_eq_iff)
  obtain ⟨F⟩ := hg
  have F0 : ∀ x : S, (F.toContinuousMap.comp
      (ContinuousMap.prodMap (ContinuousMap.id I) ⟨f, hf.continuous⟩)) (0, x) = f (H x) :=
    fun x => (F.apply_zero (f x)).trans (hH x).symm
  set L := hc.liftHomotopy _ H F0 with hL
  set H₁ : C(S, S) := L.comp ((ContinuousMap.const S (1 : I)).prodMk (ContinuousMap.id S))
  have hHH₁ : H.Homotopic H₁ :=
    ⟨{ toContinuousMap := L
       map_zero_left := hc.liftHomotopy_zero _ H F0
       map_one_left := fun _ => rfl }⟩
  have hH₁ : ∀ x, f (H₁ x) = f x := fun x =>
    (congrFun (hc.liftHomotopy_lifts _ H F0) ((1 : I), x)).trans (F.apply_one (f x))
  obtain ⟨k, hk⟩ := (hfib samplePoint (H₁ samplePoint)).1 (hH₁ samplePoint).symm
  have hcon := connectedSpace
  have key : ⇑H₁ = rot (Circle.exp (2 * Real.pi / p) ^ k)
      (Circle.exp (2 * Real.pi / p) ^ (q * k)) := by
    refine hc.eq_of_comp_eq H₁.continuous (Homeomorph.continuous _) ?_ samplePoint hk.symm
    funext x
    exact (hH₁ x).trans ((hfib x _).2 ⟨k, rfl⟩)
  rw [homotopic_iff_degree_eq.1 hHH₁, show H₁ = ((rot (Circle.exp (2 * Real.pi / p) ^ k)
    (Circle.exp (2 * Real.pi / p) ^ (q * k)) : S ≃ₜ S) : C(S, S)) from DFunLike.coe_injective key,
    degree_rot]

/-- Intertwining maps in both directions, with product of exponents `1` and composite of degree
`1`, descend to maps whose composite is homotopic to the identity. -/
theorem comp_homotopic_id (hp : p ≠ 0) (hf : IsQuotientMap f) (hq : IsCoprime (p : ℤ) q)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      rot (Circle.exp (2 * Real.pi / p) ^ k) (Circle.exp (2 * Real.pi / p) ^ (q * k)) x = y)
    {g : C(X, X')} {g' : C(X', X)} {H G : C(S, S)} {j j' : ℤ} (hjj : j * j' ≡ 1 [ZMOD p])
    (hgH : ∀ x, g (f x) = f' (H x)) (hgG : ∀ x, g' (f' x) = f (G x))
    (hH : ∀ x, H (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      rot (Circle.exp (2 * Real.pi / p) ^ j) (Circle.exp (2 * Real.pi / p) ^ (q' * j)) (H x))
    (hG : ∀ x, G (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q') x) =
      rot (Circle.exp (2 * Real.pi / p) ^ j') (Circle.exp (2 * Real.pi / p) ^ (q * j')) (G x))
    (hdeg : degree G * degree H = 1) :
    (g'.comp g).Homotopic (ContinuousMap.id X) := by
  have hζ := Circle.exp_two_pi_div_pow_self p
  have hc : IsCoveringMap f := isCoveringMap_of_cyclic hf
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp) (Nat.pos_of_ne_zero hp) hq
    fun x y => (hfib x y).trans (exists_congr fun k => rot_eq_iff)
  set ζ := Circle.exp (2 * Real.pi / p)
  have h₀ : ∀ x, G.comp H (rot ζ (ζ ^ q) x) = rot ζ (ζ ^ q) (G.comp H x) := fun x => by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hH, zpow_mul ζ q' j,
      intertwining_zpow hG j, ← zpow_mul, ← zpow_mul,
      zpow_eq_zpow_of_modEq hζ (a := j' * j) (b := 1) (by rwa [mul_comm] at hjj),
      zpow_eq_zpow_of_modEq hζ (a := q * j' * j) (b := q)
        (by simpa [mul_assoc, mul_comm j] using hjj.mul_left q), zpow_one]
  obtain ⟨K, hK0, hK1, hKT⟩ := exists_intertwining_homotopy hp hq hζ
    (by rw [← zpow_natCast, zpow_comm, zpow_natCast, hζ, one_zpow] :
      (ζ ^ q) ^ p = 1) h₀ (H₁ := ContinuousMap.id S) (fun x => rfl)
    (by rw [degree_comp, hdeg, degree_id])
  let fc : C(I × S, I × X) := ⟨Prod.map id f, continuous_id.prodMap hf.continuous⟩
  have hq' : IsQuotientMap fc :=
    (IsOpenQuotientMap.mk (Function.surjective_id.prodMap hf.surjective)
      (continuous_id.prodMap hf.continuous)
      (IsOpenMap.id.prodMap hc.isLocalHomeomorph.isOpenMap)).isQuotientMap
  let K' : C(I × S, X) := ⟨fun v => f (K v), hf.continuous.comp K.continuous⟩
  have hfac : Function.FactorsThrough K' fc := fun a b hab => by
    obtain ⟨t, x⟩ := a
    obtain ⟨t', y⟩ := b
    obtain ⟨rfl, hxy⟩ := Prod.ext_iff.1 hab
    obtain ⟨k, rfl⟩ := (hfib x y).1 hxy
    let Kt : C(S, S) := K.comp ((ContinuousMap.const S t).prodMk (ContinuousMap.id S))
    refine (hfib _ _).2 ⟨k, ?_⟩
    rw [zpow_mul ζ q k]
    exact (intertwining_zpow (H := Kt) (hKT t) k x).symm
  refine ⟨{ toContinuousMap := hq'.lift K' hfac, map_zero_left := ?_, map_one_left := ?_ }⟩ <;>
    intro y <;> obtain ⟨x, rfl⟩ := hf.surjective y
  · refine (congr(⇑$(hq'.lift_comp K' hfac) ((0 : I), x))).trans ?_
    change f (K (0, x)) = g' (g (f x))
    rw [hK0, hgH, hgG]
    rfl
  · refine (congr(⇑$(hq'.lift_comp K' hfac) ((1 : I), x))).trans ?_
    change f (K (1, x)) = f x
    rw [hK1]
    rfl

/-- **The homotopy classification of cyclic quotients of the three-sphere.** Quotients by
`(z, w) ↦ (ζ z, ζ ^ q w)` and `(z, w) ↦ (ζ z, ζ ^ q' w)`, with `q` and `q'` coprime to `p`, are
homotopy equivalent exactly when `q q'` is plus or minus a square modulo `p`. -/
theorem nonempty_homotopyEquiv_iff_of_cyclic (hp : p ≠ 0) (hf : IsQuotientMap f)
    (hf' : IsQuotientMap f') (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p : ℤ) q')
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      rot (Circle.exp (2 * Real.pi / p) ^ k) (Circle.exp (2 * Real.pi / p) ^ (q * k)) x = y)
    (hfib' : ∀ x y, f' x = f' y ↔ ∃ k : ℤ,
      rot (Circle.exp (2 * Real.pi / p) ^ k) (Circle.exp (2 * Real.pi / p) ^ (q' * k)) x = y) :
    Nonempty (ContinuousMap.HomotopyEquiv X X') ↔
      ∃ n : ℤ, q * q' ≡ n ^ 2 [ZMOD p] ∨ q * q' ≡ -n ^ 2 [ZMOD p] := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨H, j, hH, hHT⟩ := exists_intertwining_lift hp hf hf' hq' hfib hfib' e.toFun
    obtain ⟨G, _, hG, -⟩ := exists_intertwining_lift hp hf' hf hq hfib' hfib e.invFun
    have hGH : degree G * degree H = 1 := by
      rw [← degree_comp]
      refine degree_eq_one_of_lift_homotopic_id hp hf hq hfib e.left_inv fun x => ?_
      rw [ContinuousMap.comp_apply, hG, hH]
      rfl
    have hmod := (degree_mul_modEq hp hq hHT).mul_right q'
    refine ⟨j * q', ?_⟩
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (by rwa [mul_comm] at hGH)) with h | h <;>
      rw [h] at hmod
    · refine Or.inl ?_
      convert hmod using 1 <;> ring
    · refine Or.inr ?_
      convert hmod.neg using 1 <;> ring
  · rintro ⟨n, h⟩
    obtain ⟨ε, hε, hn⟩ : ∃ ε : ℤ, ε * ε = 1 ∧ q * q' ≡ ε * n ^ 2 [ZMOD p] := by
      rcases h with h | h
      · exact ⟨1, rfl, by rwa [one_mul]⟩
      · exact ⟨-1, rfl, by rwa [neg_one_mul]⟩
    -- `j` is `n` divided by `q'`, and `j'` its inverse
    obtain ⟨u, v, huv⟩ := hq'
    have hv : v * q' ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 ⟨u, by linear_combination -huv⟩
    have hnp : IsCoprime (p : ℤ) n := by
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hn
      have h1 : IsCoprime (p : ℤ) (q * q' + p * c) :=
        (hq.mul_right ⟨u, v, huv⟩).add_mul_left_right c
      rw [← hc, add_sub_cancel] at h1
      exact h1.of_isCoprime_of_dvd_right ⟨ε * n, by ring⟩
    obtain ⟨u', v', huv'⟩ := hnp
    have hv' : v' * n ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 ⟨u', by linear_combination -huv'⟩
    have hj : ε * q ≡ (n * v) ^ 2 * q' [ZMOD p] := by
      have h1 : ε * q * (v * q') ≡ (n * v) ^ 2 * q' [ZMOD p] := by
        have e1 := (hn.mul_left ε).mul_right v
        have e2 : ε * (ε * n ^ 2) * v ≡ (n * v) ^ 2 * q' [ZMOD p] := by
          rw [← mul_assoc ε ε, hε, one_mul]
          have := (hv.mul_left (n ^ 2 * v)).symm
          rw [mul_one] at this
          convert this using 1
          ring
        exact (by convert e1.trans e2 using 1; ring)
      calc ε * q = ε * q * 1 := (mul_one _).symm
        _ ≡ ε * q * (v * q') [ZMOD p] := hv.symm.mul_left _
        _ ≡ (n * v) ^ 2 * q' [ZMOD p] := h1
    have hjj : n * v * (v' * q') ≡ 1 [ZMOD p] := by
      convert (hv'.mul hv) using 1 <;> ring
    have hj' : ε * q' ≡ (v' * q') ^ 2 * q [ZMOD p] := by
      have e1 := (hj.mul_right ((v' * q') ^ 2)).mul_left ε
      have e2 := ((hjj.pow 2).mul_right (q' * ε))
      rw [one_pow, one_mul, mul_comm q' ε] at e2
      refine (e2.symm.trans ?_)
      have e3 : ε * (ε * q * (v' * q') ^ 2) = (v' * q') ^ 2 * q := by
        linear_combination (q * (v' * q') ^ 2) * hε
      rw [e3] at e1
      convert e1.symm using 1
      ring
    obtain ⟨H, hH, hdH⟩ := exists_intertwining_degree_eq hp hq hj
    obtain ⟨G, hG, hdG⟩ := exists_intertwining_degree_eq hp ⟨u, v, huv⟩ hj'
    obtain ⟨g, hg⟩ := exists_descend hf hf'.continuous hfib hfib' hH
    obtain ⟨g', hg'⟩ := exists_descend hf' hf.continuous hfib' hfib hG
    exact ⟨{ toFun := g
             invFun := g'
             left_inv := comp_homotopic_id hp hf hq hfib hjj hg hg' hH hG (by rw [hdG, hdH, hε])
             right_inv := comp_homotopic_id hp hf' ⟨u, v, huv⟩ hfib' (by rwa [mul_comm] at hjj)
               hg' hg hG hH (by rw [hdG, hdH, hε]) }⟩

end Manifold3.ComplexSphere
