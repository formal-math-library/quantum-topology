/-
The ideal points of one face of a realisation.
-/
import Canon.Lemmas.Hyperbolic.Reflection.PlanesAtPoint
import Canon.Lemmas.Manifold3.Pattern.RealisationGroup

/-!
# Ideal points of a face

Let a point at infinity of the closed chamber of a realisation lie on the plane of a face whose
stabiliser is commutative and moves every neighbour.  If it is radial it is a fixed point of the
stabiliser.  Otherwise it is a cusp of full rank: its stabiliser in the reflection group consists
of the reflections in the planes through it and the elements of the piece fixing it, and no
unbounded ratio is invariant.  So it is either the common point of a square of four faces or the
fixed point of a nontrivial element fixing the face, on no neighbour; and up to the stabiliser
there are finitely many.

## Main results

* `Manifold3.Pattern.Realisation.exists_square_or_fixed_of_mem_face`: the two cases.
* `Manifold3.Pattern.Realisation.exists_finite_ideal_face`: finiteness up to the stabiliser.
-/

open Filter Topology Set Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups OnePoint

noncomputable section

namespace Manifold3.Pattern.Realisation

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} (R : Realisation G D σ) {n a : F} {q : OnePoint ℂ}

/-- An element fixing a point at infinity permutes the planes through it. -/
theorem idealValue_smul_eq_zero_iff {g : G} (hg : sphereMap (R.φ g) q = q) (x : F) :
    (R.wall (g • x)).idealValue q = 0 ↔ (R.wall x).idealValue q = 0 := by
  conv_lhs => rw [← hg]
  exact Wall.idealValue_sphereMap_eq_zero_iff (R.value_smul g x) q

/-- A point at infinity of the closed chamber is moved to such a point by the piece. -/
theorem idealValue_sphereMap_nonneg (hq : ∀ x, 0 ≤ (R.wall x).idealValue q) (g : G) (x : F) :
    0 ≤ (R.wall x).idealValue (sphereMap (R.φ g) q) := by
  have h := Wall.idealValue_sphereMap_nonneg_iff (R.value_smul g (g⁻¹ • x)) q
  rw [smul_inv_smul] at h
  exact h.2 (hq _)

/-- Planes orthogonal at a common point at infinity are adjacent. -/
theorem adj_of_inner_eq_zero {x y : F} (hne : x ≠ y) (h : (R.wall x).inner (R.wall y) = 0) :
    D.Adj x y := by
  by_contra hxy
  linarith [R.inner_le x y hne hxy]

/-- At most four planes pass through a point at infinity. -/
theorem finite_setOf_idealValue_eq_zero (q : OnePoint ℂ) :
    {x | (R.wall x).idealValue q = 0}.Finite := by
  set S := {x | (R.wall x).idealValue q = 0}
  -- opposite planes are unique
  have huniq : ∀ x ∈ S, {y ∈ S | (R.wall x).inner (R.wall y) = -1}.Subsingleton := by
    intro x hx y hy z hz
    by_contra hne
    rcases R.walls.inner_eq_zero_or_neg_one hne hy.1 hz.1 with h | h <;>
      change (R.wall y).inner (R.wall z) = _ at h <;>
      rw [Wall.inner_eq_neg_of_tangent hx hz.1 hz.2 hy.1, Wall.inner_comm, hy.2] at h <;>
      norm_num at h
  by_cases hS : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.1 hS]
  obtain ⟨n, hn⟩ := hS
  by_cases hB : ∃ y ∈ S, y ≠ n ∧ (R.wall n).inner (R.wall y) = 0
  · obtain ⟨a, ha, hane, hna⟩ := hB
    refine (((huniq n hn).finite.union (huniq a ha).finite).union
      (toFinite ({n, a} : Set F))).subset fun y hy => ?_
    by_cases hyn : y = n
    · exact Or.inr (Or.inl hyn)
    rcases R.walls.inner_eq_zero_or_neg_one (Ne.symm hyn) hn hy with h | h
    · by_cases hya : y = a
      · exact Or.inr (Or.inr hya)
      refine Or.inl (Or.inr ⟨hy, ?_⟩)
      exact (R.walls.inner_eq_zero_or_neg_one (Ne.symm hya) ha hy).resolve_left
        (Wall.inner_ne_zero_of_orthogonal hn ha hy hna h)
    · exact Or.inl (Or.inl ⟨hy, h⟩)
  · push Not at hB
    refine ((huniq n hn).finite.insert n).subset fun y hy => ?_
    by_cases hyn : y = n
    · exact Or.inl hyn
    · exact Or.inr ⟨hy, (R.walls.inner_eq_zero_or_neg_one (Ne.symm hyn) hn hy).resolve_left
        (hB y hy hyn)⟩

/-- A positive power of an element fixing a point at infinity fixes each plane through it. -/
theorem exists_pow_smul_eq {g : G} (hg : sphereMap (R.φ g) q = q) {x : F}
    (hx : (R.wall x).idealValue q = 0) : ∃ m, 0 < m ∧ g ^ m • x = x := by
  have hmem : ∀ k : ℕ, (R.wall (g ^ k • x)).idealValue q = 0 := fun k => by
    induction k with
    | zero => simpa using hx
    | succ k ih => rwa [pow_succ', mul_smul, R.idealValue_smul_eq_zero_iff hg]
  obtain ⟨i, j, hij, e⟩ := (R.finite_setOf_idealValue_eq_zero q).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => g ^ k • x) hmem
  refine ⟨j - i, by omega, ?_⟩
  have : g ^ i • g ^ (j - i) • x = g ^ i • x := by
    rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hij.le]
    exact e.symm
  exact smul_left_cancel _ this

variable (htf : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1)
  (hfree : ∀ a, D.Adj n a → ∀ g : G, g • n = n → g • a = a → g = 1)

include htf hfree in
/-- Nothing in the piece fixes a point common to the face and a neighbour. -/
theorem eq_one_of_sphereMap_eq (hn : (R.wall n).idealValue q = 0)
    (ha : (R.wall a).idealValue q = 0) (hna : D.Adj n a) {g : G}
    (hg : sphereMap (R.φ g) q = q) : g = 1 := by
  obtain ⟨i, hi, ei⟩ := R.exists_pow_smul_eq hg hn
  obtain ⟨j, hj, ej⟩ := R.exists_pow_smul_eq hg ha
  have e : ∀ (x : F) (m : ℕ), g ^ m • x = x → ∀ l : ℕ, g ^ (m * l) • x = x := fun x m h l => by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ, pow_add, mul_smul, h, ih]
  refine htf g (i * j) (Nat.mul_pos hi hj).ne' (hfree a hna _ (e n i ei j) ?_)
  rw [mul_comm]
  exact e a j ej i

/-- **A radial point on a face with commutative stabiliser is a fixed point of it.** -/
theorem exists_fixed_of_isRadialPoint
    (hcomm : ∀ g g' : G, g • n = n → g' • n = n → g * g' = g' * g)
    (hq : ∀ x, 0 ≤ (R.wall x).idealValue q) (hn : (R.wall n).idealValue q = 0)
    (hrad : Kleinian.IsRadialPoint (matrixGroup R.φ R.wall) q) :
    ∃ g : G, g ≠ 1 ∧ g • n = n ∧ sphereMap (R.φ g) q = q := by
  obtain ⟨A, f, D₀, t₀, ht₀, hA, hf, hprop⟩ := R.walls.exists_path_near_axis hq
  obtain ⟨C, hC⟩ := hrad.exists_dist_axis hA
  set C' := D₀ + (C + dist basePoint R.base)
  -- translates of the base point by the piece near the path
  have hnear : ∀ k : ℕ, ∃ (t : ℝ) (h : G), 0 < t ∧ t < t₀ ∧ t < 1 / (k + 1) ∧
      dist (R.φ h R.base) (f t) ≤ C' := fun k => by
    obtain ⟨t, ht, hlt, δ, hδ, hd⟩ := hC (min t₀ (1 / (k + 1))) (lt_min ht₀ (by positivity))
    rw [lt_min_iff] at hlt
    obtain ⟨a, ⟨h, rfl⟩, w, hw, e⟩ := R.walls_isPermutedBy.exists_eq_mul
      (g := moebius δ) hδ
    obtain ⟨hch, hdf, -⟩ := hprop t ht hlt.1
    refine ⟨t, h, ht, hlt.1, hlt.2, ?_⟩
    have hq' : (R.φ h)⁻¹ (f t) ∈ R.walls.closedChamber :=
      R.walls_isPermutedBy.apply_mem_closedChamber (inv_mem ⟨h, rfl⟩) hch
    have h1 := R.walls_isLocallyFinite.dist_base_le hq' (inv_mem hw)
    rw [← (R.φ h).dist_eq R.walls.base, ← w.dist_eq R.walls.base (w⁻¹ _),
      IsometryEquiv.apply_inv_self, IsometryEquiv.apply_inv_self,
      ← (R.φ h).dist_eq (w R.walls.base), IsometryEquiv.apply_inv_self,
      ← IsometryEquiv.mul_apply, ← e] at h1
    refine h1.trans ?_
    calc dist (δ • R.base) (f t) ≤ dist (δ • R.base) (δ • basePoint) +
          dist (δ • basePoint) (A • UpperHalfSpace.mk 0 t ht) +
          dist (A • UpperHalfSpace.mk 0 t ht) (f t) := dist_triangle4 _ _ _ _
      _ ≤ dist basePoint R.base + C + D₀ := by
          rw [dist_smul, dist_comm R.base, dist_comm (A • _)]
          gcongr
      _ = C' := by ring
  choose t h ht ht0 htk hd using hnear
  have htlim : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun k => (ht k).le) (fun k => (htk k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ht⟩
  have hq' : Tendsto (fun k => R.φ (h k) R.base) atTop (idealNhds q) :=
    tendsto_idealNhds_of_dist_le hd (hf.comp htlim)
  -- the face comes from finitely many
  set V := (R.wall n).value R.base
  set S := {x | |(R.wall x).value R.base| ≤ 1 + 2 * Real.cosh (2 * C' + 1 + V ^ 2)}
  have hS : ∀ k, (h k)⁻¹ • n ∈ S := fun k => by
    obtain ⟨hch, -, hle⟩ := hprop (t k) (ht k) (ht0 k)
    have e := R.value_smul (h k) ((h k)⁻¹ • n) R.base
    rw [smul_inv_smul] at e
    simp only [S, mem_ofPred_eq]
    rw [← e]
    refine Wall.abs_value_le_of_dist_le _ (p := f (t k)) ?_ (by rw [dist_comm]; exact hd k)
    exact (abs_of_nonneg (hch n)).trans_le (hle n hn)
  obtain ⟨n₀, -, hn₀⟩ : ∃ n₀ ∈ S, ∃ᶠ k in atTop, (h k)⁻¹ • n = n₀ := by
    by_contra! hc
    obtain ⟨k, hk⟩ := ((R.finite_near R.base _).eventually_all.2 hc).exists
    exact hk _ (hS k) rfl
  obtain ⟨k₀, hk₀⟩ := hn₀.exists
  set l := atTop ⊓ 𝓟 {k | (h k)⁻¹ • n = n₀}
  have : l.NeBot := frequently_mem_iff_neBot.1 hn₀
  set s : ℕ → G := fun k => h k * (h k₀)⁻¹
  have hs : ∀ᶠ k in l, s k • n = n := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with k (hk : (h k)⁻¹ • n = n₀)
    rw [mul_smul, hk₀, ← hk, smul_inv_smul]
  set y := R.φ (h k₀) R.base
  have hy : Tendsto (fun k => R.φ (s k) y) l (idealNhds q) := by
    refine (hq'.mono_left inf_le_left).congr fun k => ?_
    rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel_right]
  obtain ⟨j, hj, hj1⟩ : ∃ j, s j • n = n ∧ s j ≠ 1 := by
    by_contra! hc
    have hconst : Tendsto (fun _ : ℕ => y) l (idealNhds q) := hy.congr' <| by
      filter_upwards [hs] with k hk
      rw [hc k hk, map_one]
      rfl
    clear hy hq' hf hA hn hq hrad hprop
    induction q using OnePoint.rec with
    | infty =>
      obtain ⟨k, hk⟩ := ((tendsto_idealNhds_infty_iff.1 hconst).eventually
        (isCompact_singleton (x := ((y.z, y.t) : ℂ × ℝ))).compl_mem_cocompact).exists
      exact hk rfl
    | coe z =>
      have := tendsto_nhds_unique (tendsto_idealNhds_coe_iff.1 hconst) tendsto_const_nhds
      exact y.t_pos.ne' (congrArg Prod.snd this).symm
  refine ⟨s j, hj1, hj, eq_of_tendsto_idealNhds (l := l) ((tendsto_sphereMap _ q).comp hy) ?_⟩
  have hmoved : Tendsto (fun k => R.φ (s k) (R.φ (s j) y)) l (idealNhds q) :=
    tendsto_idealNhds_of_dist_le (R := dist (R.φ (s j) y) y)
      (fun k => by rw [(R.φ (s k)).dist_eq]) hy
  refine hmoved.congr' ?_
  filter_upwards [hs] with k hk
  have e := congrArg (fun g => R.φ g y) (hcomm _ _ hk hj)
  simp only [map_mul, IsometryEquiv.mul_apply] at e
  exact e

/-- At a cusp of full rank at which no element of the piece but the identity fixes the point, no
plane through it has an invariant ratio. -/
theorem false_of_invariant_ratio (hq : ∀ x, 0 ≤ (R.wall x).idealValue q)
    (hbp : Kleinian.IsBoundedParabolicPoint (matrixGroup R.φ R.wall) Set.univ q)
    (htriv : ∀ g : G, sphereMap (R.φ g) q = q → g = 1) {u : Wall}
    (hu : u.idealValue q = 0)
    (horth : ∀ x, (R.wall x).idealValue q = 0 → R.wall x = u ∨ (R.wall x).inner u = 0) :
    False := by
  obtain ⟨-, K, hK, hqK, hcov⟩ := hbp
  obtain ⟨u', hu', huu', hpos, hbound, hunb⟩ := Wall.exists_tangent_ratio hu
  obtain ⟨M, hM⟩ := hbound K hK hqK
  obtain ⟨y, hy, hlt⟩ := hunb M
  obtain ⟨δ, hδ, hfix, hmem⟩ := hcov y (mem_univ y) hy
  rw [← sphereMap_moebius] at hfix hmem
  obtain ⟨a, ⟨g, rfl⟩, w, hw, e⟩ := R.walls_isPermutedBy.exists_eq_mul (g := moebius δ) hδ
  rw [e] at hfix hmem
  have hwq : sphereMap w q = sphereMap (R.φ g⁻¹) q := by
    have h := congrArg (sphereMap (R.φ g)⁻¹) hfix
    rw [sphereMap_mul, sphereMap_inv_apply] at h
    rw [h, map_inv]
  obtain ⟨hwfix, hwcl⟩ := R.walls.sphereMap_eq_and_mem_closure hw hq fun i => by
    rw [hwq]
    exact R.idealValue_sphereMap_nonneg hq g⁻¹ i
  have hg : g = 1 := inv_eq_one.1 (htriv g⁻¹ (hwq.symm.trans hwfix))
  rw [hg, map_one, one_mul] at hmem
  obtain ⟨k, hk, e1, e2⟩ := Wall.exists_abs_idealValue_of_mem_closure hu hu' huu'
    (S := {x | (R.wall x).idealValue q = 0}) (fun x hx => hx) horth hwcl y
  have h := hM _ hmem
  rw [e1, e2] at h
  nlinarith

variable (hcomm : ∀ g g' : G, g • n = n → g' • n = n → g * g' = g' * g)

include htf hfree hcomm in
/-- **The two kinds of ideal points of a face.** A point at infinity of the closed chamber on the
plane of the face is either the point of a square of four faces, the only ones through it, or
fixed by a nontrivial element that fixes the face, and then on the plane of no neighbour. -/
theorem exists_square_or_fixed_of_mem_face (hq : ∀ x, 0 ≤ (R.wall x).idealValue q)
    (hn : (R.wall n).idealValue q = 0) :
    (∃ a b c, D.Adj n a ∧ D.Adj a c ∧ D.Adj c b ∧ D.Adj b n ∧
        (R.wall n).inner (R.wall c) = -1 ∧ (R.wall a).inner (R.wall b) = -1 ∧
        (R.wall a).idealValue q = 0 ∧ (R.wall b).idealValue q = 0 ∧
        (R.wall c).idealValue q = 0 ∧
        ∀ x, (R.wall x).idealValue q = 0 → x = n ∨ x = a ∨ x = b ∨ x = c) ∨
      ∃ g : G, g ≠ 1 ∧ g • n = n ∧ sphereMap (R.φ g) q = q ∧
        ∀ a, D.Adj n a → (R.wall a).idealValue q ≠ 0 := by
  rcases R.conical_or_cusp q with hrad | hbp
  · obtain ⟨g, hg, hgn, hgq⟩ := R.exists_fixed_of_isRadialPoint hcomm hq hn hrad
    exact Or.inr ⟨g, hg, hgn, hgq, fun a hna ha =>
      hg (R.eq_one_of_sphereMap_eq htf hfree hn ha hna hgq)⟩
  by_cases hnb : ∃ a, D.Adj n a ∧ (R.wall a).idealValue q = 0
  · refine Or.inl ?_
    obtain ⟨a, hna, ha⟩ := hnb
    have hna0 := R.inner_eq_zero n a hna
    have htriv : ∀ g : G, sphereMap (R.φ g) q = q → g = 1 := fun g =>
      R.eq_one_of_sphereMap_eq htf hfree hn ha hna
    have hopp : ∀ x, (R.wall x).idealValue q = 0 →
        ∃ y, (R.wall y).idealValue q = 0 ∧ (R.wall x).inner (R.wall y) = -1 := by
      intro x hx
      by_contra! hc
      refine R.false_of_invariant_ratio hq hbp htriv hx fun y hy => ?_
      by_cases hyx : y = x
      · exact Or.inl (by rw [hyx])
      refine Or.inr (((R.walls.inner_eq_zero_or_neg_one hyx hy hx)).resolve_right fun h => ?_)
      exact hc y hy (by rw [Wall.inner_comm]; exact h)
    obtain ⟨c, hc, hnc⟩ := hopp n hn
    obtain ⟨b, hb, hab⟩ := hopp a ha
    have hne : ∀ {x y}, (R.wall x).inner (R.wall y) = 0 → x ≠ y := fun h e => by
      rw [e, Wall.inner_self] at h
      exact one_ne_zero h
    have hac : (R.wall a).inner (R.wall c) = 0 := by
      rw [Wall.inner_eq_neg_of_tangent hn hc hnc ha, Wall.inner_comm, hna0, neg_zero]
    have hnb : (R.wall n).inner (R.wall b) = 0 := by
      rw [Wall.inner_eq_neg_of_tangent ha hb hab hn, hna0, neg_zero]
    have hcb : (R.wall c).inner (R.wall b) = 0 := by
      rw [Wall.inner_eq_neg_of_tangent ha hb hab hc, Wall.inner_comm, hac, neg_zero]
    refine ⟨a, b, c, hna, R.adj_of_inner_eq_zero (hne hac) hac,
      R.adj_of_inner_eq_zero (hne hcb) hcb, (R.adj_of_inner_eq_zero (hne hnb) hnb).symm,
      hnc, hab, ha, hb, hc, fun x hx => ?_⟩
    by_cases hxn : x = n
    · exact Or.inl hxn
    refine Or.inr ?_
    rcases R.walls.inner_eq_zero_or_neg_one (Ne.symm hxn) hn hx with h | h
    · by_cases hxa : x = a
      · exact Or.inl hxa
      refine Or.inr (Or.inl ?_)
      have hax := (R.walls.inner_eq_zero_or_neg_one (Ne.symm hxa) ha hx).resolve_left
        (Wall.inner_ne_zero_of_orthogonal hn ha hx hna0 h)
      by_contra hxb
      have h' := Wall.inner_eq_neg_of_tangent ha hb hab hx
      rw [Wall.inner_comm (R.wall x) (R.wall a)] at h'
      rcases R.walls.inner_eq_zero_or_neg_one hxb hx hb with e | e <;>
        change (R.wall x).inner (R.wall b) = _ at e <;>
        change (R.wall a).inner (R.wall x) = _ at hax <;> linarith
    · refine Or.inr (Or.inr ?_)
      by_contra hxc
      have h' := Wall.inner_eq_neg_of_tangent hn hc hnc hx
      rw [Wall.inner_comm (R.wall x) (R.wall n)] at h'
      rcases R.walls.inner_eq_zero_or_neg_one hxc hx hc with e | e <;>
        change (R.wall x).inner (R.wall c) = _ at e <;>
        change (R.wall n).inner (R.wall x) = _ at h <;> linarith
  · push Not at hnb
    refine Or.inr ?_
    obtain ⟨u, hu, hnu⟩ := Wall.exists_orthogonal hn
    obtain ⟨g, hgq, hg⟩ : ∃ g : G, sphereMap (R.φ g) q = q ∧ g ≠ 1 := by
      by_contra! hc
      refine R.false_of_invariant_ratio hq hbp hc hu fun x hx => Or.inr ?_
      by_cases hxn : x = n
      · rw [hxn]
        exact hnu
      have h : (R.wall n).inner (R.wall x) = -1 :=
        (R.walls.inner_eq_zero_or_neg_one (Ne.symm hxn) hn hx).resolve_left fun h =>
          hnb x (R.adj_of_inner_eq_zero (Ne.symm hxn) h) hx
      have := Wall.inner_eq_neg_of_tangent hn hx h hu
      rw [Wall.inner_comm, this, Wall.inner_comm, hnu, neg_zero]
    obtain ⟨m, hm, em⟩ := R.exists_pow_smul_eq hgq hn
    refine ⟨g ^ m, fun e => hg (htf g m hm.ne' e), em, ?_, hnb⟩
    clear em hm
    induction m with
    | zero => rw [pow_zero, map_one, sphereMap_one]
    | succ m ih => rw [pow_succ, map_mul, sphereMap_mul, hgq, ih]

include htf hfree hcomm in
/-- **Finitely many ideal points on a face up to its stabiliser**, if the neighbours of the faces
are finitely many up to the group. -/
theorem exists_finite_ideal_face
    (hfin : ∃ E : Finset (F × F), ∀ a b, D.Adj a b → ∃ g : G, (g • a, g • b) ∈ E) :
    ∃ Q : Set (OnePoint ℂ), Q.Finite ∧ ∀ q, (∀ x, 0 ≤ (R.wall x).idealValue q) →
      (R.wall n).idealValue q = 0 → ∃ h : G, h • n = n ∧ sphereMap (R.φ h) q ∈ Q := by
  classical
  obtain ⟨E, hE⟩ := hfin
  -- neighbours representing all of them
  set N₀ : Set F := (fun e : F × F => if h : ∃ a, D.Adj n a ∧ ∃ g : G, (g • n, g • a) = e
    then h.choose else n) '' E ∩ {a | D.Adj n a}
  have hN₀ : N₀.Finite := (E.finite_toSet.image _).inter_of_left _
  have hrep : ∀ a, D.Adj n a → ∃ h : G, h • n = n ∧ h • a ∈ N₀ := by
    intro a hna
    obtain ⟨g, hg⟩ := hE n a hna
    have hex : ∃ a', D.Adj n a' ∧ ∃ g' : G, (g' • n, g' • a') = (g • n, g • a) :=
      ⟨a, hna, g, rfl⟩
    obtain ⟨g', hg'⟩ := hex.choose_spec.2
    rw [Prod.mk.injEq] at hg'
    refine ⟨g'⁻¹ * g, by rw [mul_smul, ← hg'.1, inv_smul_smul], ?_⟩
    have e : (g'⁻¹ * g) • a = hex.choose := by
      rw [mul_smul]
      exact inv_smul_eq_iff.2 hg'.2.symm
    rw [e]
    exact ⟨⟨_, hg, dif_pos hex⟩, hex.choose_spec.1⟩
  -- the two kinds
  set Q₁ : Set (OnePoint ℂ) := ⋃ a ∈ N₀,
    {p | (R.wall n).idealValue p = 0 ∧ (R.wall a).idealValue p = 0}
  have hQ₁ : Q₁.Finite := hN₀.biUnion fun a ha => by
    obtain ⟨A, hA, htr⟩ := (R.wall n).exists_moebius_eq_refl_mul_refl (R.wall a)
    have hne : moebius A ≠ 1 := fun e => by
      rw [R.inner_eq_zero n a ha.2] at htr
      rcases (moebius_eq_one_iff A).1 e with rfl | rfl <;>
        simp at htr
    refine (finite_setOf_fixed hne).subset fun p hp => ?_
    show moebiusAtInfinity A p = p
    rw [← sphereMap_moebius, hA, sphereMap_mul, Wall.sphereMap_refl_eq_self hp.2,
      Wall.sphereMap_refl_eq_self hp.1]
  obtain ⟨Q₂, hQ₂, hQ₂mem⟩ : ∃ Q₂ : Set (OnePoint ℂ), Q₂.Finite ∧ ∀ p (g : G), g ≠ 1 →
      g • n = n → sphereMap (R.φ g) p = p → p ∈ Q₂ := by
    by_cases h0 : ∃ g₀ : G, g₀ ≠ 1 ∧ g₀ • n = n
    swap
    · exact ⟨∅, finite_empty, fun p g hg hgn _ => h0 ⟨g, hg, hgn⟩⟩
    obtain ⟨g₀, hg₀, hg₀n⟩ := h0
    have hne : ∀ {g : G}, g ≠ 1 → ∃ A : SL(2, ℂ), moebius A = R.φ g ∧ moebius A ≠ 1 :=
      fun {g} hg => by
        obtain ⟨A, hA⟩ := R.orientation ⟨g, rfl⟩
        exact ⟨A, hA, fun e => hg (R.injective (hA.symm.trans (e.trans (map_one R.φ).symm)))⟩
    obtain ⟨B, hB, hB1⟩ := hne (g := g₀ ^ 2) fun e => hg₀ (htf g₀ 2 two_ne_zero e)
    refine ⟨_, finite_setOf_fixed hB1, fun p g hg hgn hgp => ?_⟩
    obtain ⟨A, hA, hA1⟩ := hne hg
    set p₁ := sphereMap (R.φ g₀) p
    have hc : g * g₀ = g₀ * g := hcomm g g₀ hgn hg₀n
    have hp₁ : sphereMap (R.φ g) p₁ = p₁ := by
      rw [← sphereMap_mul, ← map_mul, hc, map_mul, sphereMap_mul, hgp]
    set p₂ := sphereMap (R.φ g₀) p₁
    have hp₂ : sphereMap (R.φ g) p₂ = p₂ := by
      rw [← sphereMap_mul, ← map_mul, hc, map_mul, sphereMap_mul, hp₁]
    show moebiusAtInfinity B p = p
    rw [← sphereMap_moebius, hB, pow_two, map_mul, sphereMap_mul]
    have hfix : ∀ {r}, sphereMap (R.φ g) r = r → moebiusAtInfinity A r = r := fun {r} h => by
      rw [← sphereMap_moebius, hA, h]
    have hinj : Function.Injective (sphereMap (R.φ g₀)) :=
      Function.LeftInverse.injective (sphereMap_inv_apply _)
    rcases eq_or_eq_or_eq_of_fixed hA1 (hfix hgp) (hfix hp₁) (hfix hp₂) with e | e | e
    · exact (congrArg (sphereMap (R.φ g₀)) e.symm).trans e.symm
    · exact e.symm
    · exact (congrArg (sphereMap (R.φ g₀)) (hinj e).symm).trans (hinj e).symm
  refine ⟨Q₁ ∪ Q₂, hQ₁.union hQ₂, fun q hq hn => ?_⟩
  rcases R.exists_square_or_fixed_of_mem_face htf hfree hcomm hq hn with
    ⟨a, b, c, hna, -, -, -, -, -, ha, -⟩ | ⟨g, hg, hgn, hgq, -⟩
  · obtain ⟨h, hhn, hha⟩ := hrep a hna
    refine ⟨h, hhn, Or.inl (mem_iUnion₂.2 ⟨h • a, hha, ?_, ?_⟩)⟩
    · have := (Wall.idealValue_sphereMap_eq_zero_iff (R.value_smul h n) q).2 hn
      rwa [hhn] at this
    · exact (Wall.idealValue_sphereMap_eq_zero_iff (R.value_smul h a) q).2 ha
  · exact ⟨1, one_smul _ _, Or.inr (by rw [map_one, sphereMap_one]; exact hQ₂mem q g hg hgn hgq)⟩

end Manifold3.Pattern.Realisation
