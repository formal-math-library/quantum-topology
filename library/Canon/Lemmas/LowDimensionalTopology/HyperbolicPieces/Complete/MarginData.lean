/-
Every lattice has a base point, a radius and null vectors with margins.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.CuspMargins
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeOfCovering
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Cusps
import Mathlib.Analysis.Real.Cardinality

/-!
# Margins of a lattice

For a faithful representation of a group that maps a normal subgroup of finite index onto a
torsion-free lattice with translations at the cusps there are, at any centre, a generic radius
and one null vector for each class of cusps such that balls and horoballs cover with room,
different horoballs are apart and no incidence is borderline.  The horoballs may be as deep as
wished.

## Main definitions

* `LowDimensionalTopology.IsMarginData`: the margins.

## Main results

* `LowDimensionalTopology.exists_marginData`: lattices have margins, beyond any finite set of elements.
-/

open Real Set Metric Pointwise Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord

noncomputable section

namespace LowDimensionalTopology

variable {G J : Type*} [Group G]

/-- A centre, a radius and null vectors with their subgroups that cover with room, are apart and
are generic; the first translations of each subgroup are shorter than `ε`. -/
structure IsMarginData (ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) (K : Subgroup G)
    (o : HalfSpaceModel 2) (R ε : ℝ) (n : J → (ℝ × EuclideanSpace ℝ (Fin 3)))
    (P : J → Subgroup G) : Prop where
  /-- The vectors are null. -/
  isFutureNull : ∀ j, IsFutureNull (n j)
  /-- Each subgroup fixes its vector. -/
  fix : ∀ j, ∀ p ∈ P j, linearRep (ρ p) (n j) = n j
  /-- Different translates of the horoballs are apart. -/
  two_lt : ∀ i j g, ¬(i = j ∧ g ∈ P j) → 2 < lorentzProd (n i) (linearRep (ρ g) (n j))
  /-- Balls and horoballs cover with room. -/
  cover : ∀ x, (∃ g, dist x (ρ g o) ≤ R - 1) ∨ ∃ j g, level x (linearRep (ρ g) (n j)) ≤ exp (-1)
  /-- The radius exceeds one. -/
  one_lt : 1 < R
  /-- Every horoball meets the ball. -/
  level_lt : ∀ j, level o (n j) < exp R
  /-- No translate of the ball touches the ball. -/
  dist_ne : ∀ g, dist (ρ g o) o ≠ 2 * R
  /-- No horoball touches the ball. -/
  level_ne : ∀ j g, level o (linearRep (ρ g) (n j)) ≠ exp R
  /-- The centre moves to finitely many places near it. -/
  finite_dist : ∀ M, {g | dist (ρ g o) o ≤ M}.Finite
  /-- Finitely many cosets reach a level at the centre. -/
  finite_level : ∀ j M,
    (((↑) : G → G ⧸ P j) '' {g | level o (linearRep (ρ g) (n j)) < M}).Finite
  /-- Up to finitely many elements each subgroup consists of the combinations of two translations
  in `K`, of which the first is short. -/
  translations : ∀ j, ∃ p ∈ P j, ∃ q ∈ P j, ∃ b c : (ℝ × EuclideanSpace ℝ (Fin 3)), p ∈ K ∧
      lorentzProd b (n j) = 0 ∧
    lorentzProd c (n j) = 0 ∧ 0 < gram b c ∧ -lorentzProd b b < ε ∧
    IsTranslation (n j) b (ρ p) ∧ IsTranslation (n j) c (ρ q) ∧
    ∃ T : Finset G, ↑T ⊆ (P j : Set G) ∧ ∀ g ∈ P j, ∃ s t : ℤ, ∃ u ∈ T, g = p ^ s * q ^ t * u

/-- A group with a normal subgroup of finite index that maps onto a torsion-free lattice moves a
point to finitely many places near it. -/
theorem finite_dist_le_of_finiteIndex {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (hρ : Function.Injective ρ)
    {K : Subgroup G} [K.FiniteIndex] (hΓ : IsTorsionFreeLattice (K.map ρ)) (o : HalfSpaceModel 2)
    (M : ℝ) :
    {g | dist (ρ g o) o ≤ M}.Finite := by
  refine (finite_iUnion fun q : G ⧸ K => ((hΓ.finite_le o
    (M + dist (ρ q.out o) o)).preimage hρ.injOn).image (q.out * ·)).subset fun g hg => ?_
  refine mem_iUnion.2 ⟨(g : G ⧸ K), (g : G ⧸ K).out⁻¹ * g, ⟨?_, ?_⟩, mul_inv_cancel_left _ _⟩
  · exact Subgroup.mem_map_of_mem ρ (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))
  · set r := (g : G ⧸ K).out
    rw [map_mul, IsometryEquiv.mul_apply, map_inv, ← (ρ r).dist_eq, IsometryEquiv.apply_inv_self]
    exact (dist_triangle_right _ _ o).trans (add_le_add hg le_rfl)

/-- Elements of the group carry the vectors of the cusps of the subgroup to multiples of
translates of them. -/
theorem exists_smul_translate {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G}
    [hK : K.Normal]
    (hΓ : IsTorsionFreeLattice (K.map ρ)) {k : ℕ}
    {a : Fin k → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {o : HalfSpaceModel 2} {R : ℝ}
    (hc : IsCuspSystem (K.map ρ) a o R) (g : G) (i : Fin k) :
    ∃ l, ∃ h ∈ K, ∃ s : ℝ, 0 < s ∧ linearRep (ρ g) (cuspVector (a i) (exp (-1))) =
      s • linearRep (ρ h) (cuspVector (a l) (exp (-1))) := by
  obtain ⟨_, hγ, hγ1⟩ := hc.exists_ne_one le_rfl i
  obtain ⟨γ, hγK, rfl⟩ := hγ.1
  have hfix : fixedBoundary (ρ (g * γ * g⁻¹)) = {boundaryMap (ρ g) (cuspPoint (a i))} := by
    have hsing := hc.fixedBoundary_eq_singleton hΓ hγ hγ1
    ext ξ
    rw [mem_fixedBoundary, map_mul, map_mul, map_inv, boundaryMap_mul, boundaryMap_mul,
      mem_singleton_iff]
    constructor
    · intro h
      have h' := congrArg (boundaryMap (ρ g)⁻¹) h
      rw [boundaryMap_inv_apply, ← mem_fixedBoundary, hsing, mem_singleton_iff] at h'
      rw [← h', ← boundaryMap_mul, mul_inv_cancel, boundaryMap_one]
    · rintro rfl
      rw [boundaryMap_inv_apply]
      exact congrArg _ ((mem_cuspStab.1 hγ).2)
  obtain ⟨l, _, ⟨h, hh, rfl⟩, hl⟩ := hc.exists_cusp _
    (Subgroup.mem_map_of_mem ρ (hK.conj_mem γ hγK g))
    (by rwa [map_mul, map_mul, map_inv, ne_eq, conj_eq_one_iff])
    (by rw [hfix]; exact subsingleton_singleton)
  rw [hfix, mem_singleton_iff] at hl
  have hb : boundaryMap (ρ (h⁻¹ * g)) (cuspPoint (a i)) = cuspPoint (a l) := by
    rw [map_mul, boundaryMap_mul, ← hl, map_inv, boundaryMap_inv_apply]
  obtain ⟨s, hs, he⟩ := exists_smul_eq_of_boundaryMap (exp (-1)) hb
  refine ⟨l, h, hh, s, hs, ?_⟩
  rw [map_mul, map_inv, map_mul, mul_apply_eq_comp] at he
  rw [← map_smul, ← he, linearRep_apply_inv_apply]

/-- A group with a normal subgroup of finite index that maps onto a torsion-free lattice with
translations at the cusps has margins at any point, with a radius beyond the displacements of a
finite set and with first translations as short as wished. -/
theorem exists_marginData {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (hρ : Function.Injective ρ) (K : Subgroup G)
    [K.Normal] [K.FiniteIndex] (hΓ : IsTorsionFreeLattice (K.map ρ))
    (htrans : ∀ (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), ∀ g ∈ cuspStab (K.map ρ) a,
      (∀ x, (a (g x)).height = (a x).height) →
        ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x))
    (o : HalfSpaceModel 2) {S : Set G} (hS : S.Finite) (R₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (R : ℝ) (n : Fin k → (ℝ × EuclideanSpace ℝ (Fin 3))) (P : Fin k → Subgroup G),
      IsMarginData ρ K o R ε n P ∧ R₁ < R ∧ ∀ s ∈ S, dist (ρ s o) o < R := by
  classical
  obtain ⟨k, a, Rs, hc⟩ := hΓ.exists_cuspSystem two_ne_zero o
  set v₀ : Fin k → (ℝ × EuclideanSpace ℝ (Fin 3)) := fun i => cuspVector (a i) (exp (-1)) with hv₀
  have hv₀n : ∀ i, IsFutureNull (v₀ i) := fun i => isFutureNull_cuspVector _ (exp_pos _)
  have htr := exists_smul_translate hΓ hc
  have huniq : ∀ {i l : Fin k} {h : G} {s : ℝ}, h ∈ K → 0 < s →
      linearRep (ρ h) (v₀ i) = s • v₀ l → i = l ∧ ρ h ∈ cuspStab (K.map ρ) (a i) ∧ s = 1 :=
    fun hh hs he => eq_of_linearRep_eq_smul hc (Subgroup.mem_map_of_mem ρ hh) hs he
  -- classes of cusps under the group
  let rel : Setoid (Fin k) :=
    { r := fun i l => ∃ g : G, ∃ s : ℝ, 0 < s ∧ linearRep (ρ g) (v₀ i) = s • v₀ l
      iseqv :=
        { refl := fun i => ⟨1, 1, one_pos, by simp⟩
          symm := by
            rintro i l ⟨g, s, hs, h⟩
            refine ⟨g⁻¹, s⁻¹, inv_pos.2 hs, ?_⟩
            have h' := congrArg (linearRep (ρ g)⁻¹) h
            rw [linearRep_inv_apply, map_smul] at h'
            rw [map_inv, h', smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
          trans := by
            rintro i l m ⟨g, s, hs, h⟩ ⟨g', s', hs', h'⟩
            refine ⟨g' * g, s * s', mul_pos hs hs', ?_⟩
            rw [map_mul, map_mul, mul_apply_eq_comp, h, map_smul, h', smul_smul] } }
  obtain ⟨k', ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient rel)
  let rep : Fin k' → Fin k := fun j => (e.symm j).out
  have hrep : ∀ i, ∃ j, rel.r (rep j) i := fun i =>
    ⟨e ⟦i⟧, Quotient.exact (show ⟦(e.symm (e ⟦i⟧)).out⟧ = ⟦i⟧ by rw [e.symm_apply_apply]; simp)⟩
  have hrep' : ∀ {j j'}, rel.r (rep j) (rep j') → j = j' := fun {j j'} h => by
    have := Quotient.sound (s := rel) h
    rw [Quotient.out_eq, Quotient.out_eq] at this
    exact e.symm.injective this
  -- the scales
  choose L H hH Sc hSc hL₀ using fun (g : G) (i : Fin k) => htr g i
  have hL : ∀ g i, linearRep (ρ g) (v₀ i) = Sc g i • linearRep (ρ (H g i)) (v₀ (L g i)) := hL₀
  have hscale : ∀ g i l, ∀ h ∈ K, ∀ t : ℝ, 0 < t →
      linearRep (ρ g) (v₀ i) = t • linearRep (ρ h) (v₀ l) →
        t = Sc (g : G ⧸ K).out i := fun g i l h hh t ht he => by
    set r := (g : G ⧸ K).out
    have hk : g * r⁻¹ ∈ K := by
      have h1 : r⁻¹ * g ∈ K := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ K))
      simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹_› _ h1 r
    have hgr : g = (g * r⁻¹) * r := by group
    rw [hgr, map_mul, map_mul, mul_apply_eq_comp, hL r i, map_smul] at he
    have he' := congrArg (linearRep (ρ h)⁻¹) he
    rw [map_smul, map_smul, linearRep_inv_apply, ← map_inv, ← mul_apply_eq_comp, ← map_mul,
      ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← map_mul] at he'
    have h3 : linearRep (ρ (h⁻¹ * (g * r⁻¹) * H r i)) (v₀ (L r i)) = (t / Sc r i) • v₀ l := by
      rw [div_eq_inv_mul, ← smul_smul, ← he', smul_smul, inv_mul_cancel₀ (hSc r i).ne', one_smul]
    obtain ⟨-, -, h4⟩ := huniq (K.mul_mem (K.mul_mem (K.inv_mem hh) hk) (hH r i))
      (div_pos ht (hSc r i)) h3
    exact ((div_eq_one_iff_eq (hSc r i).ne').1 h4)
  choose p hp q hq v w hvw hv hw hgen using fun j : Fin k' => exists_translation_basis hΓ hc
    (rep j) fun g hg => htrans _ g hg (hc.height_eq (rep j) g hg)
  -- the depth
  obtain ⟨c, hc1, hcs, hcv⟩ : ∃ c : ℝ, 1 ≤ c ∧ (∀ (x : (G ⧸ K) × Fin k), 1 ≤ c * Sc x.1.out x.2) ∧
      ∀ j, ‖v j‖ ^ 2 < ε * (c * exp (-1)) ^ 2 := by
    have := Fintype.ofFinite (G ⧸ K)
    have hev : ∀ᶠ c : ℝ in Filter.atTop, 1 ≤ c ∧ (∀ x : (G ⧸ K) × Fin k, 1 ≤ c * Sc x.1.out x.2) ∧
        ∀ j, ‖v j‖ ^ 2 < ε * (c * exp (-1)) ^ 2 := by
      refine (Filter.eventually_ge_atTop 1).and ((Filter.eventually_all.2 fun x => ?_).and
        (Filter.eventually_all.2 fun j => ?_))
      · exact (Filter.tendsto_id.atTop_mul_const (hSc _ _)).eventually_ge_atTop 1
      · exact ((Filter.tendsto_pow_atTop two_ne_zero).comp
          (Filter.tendsto_id.atTop_mul_const (exp_pos _))).const_mul_atTop hε
          |>.eventually_gt_atTop _
    exact hev.exists
  have hc0 : 0 < c := one_pos.trans_le hc1
  set n : Fin k' → (ℝ × EuclideanSpace ℝ (Fin 3)) := fun j => c • v₀ (rep j) with hn
  have hn' : ∀ j, n j = cuspVector (a (rep j)) (c * exp (-1)) := fun j => by
    simp only [hn, hv₀, cuspVector, map_smul, smul_smul]
  have hnull : ∀ j, IsFutureNull (n j) := fun j => by
    rw [hn']
    exact isFutureNull_cuspVector _ (mul_pos hc0 (exp_pos _))
  let P : Fin k' → Subgroup G := fun j =>
    { carrier := {g | linearRep (ρ g) (n j) = n j}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        show linearRep (ρ (x * y)) (n j) = n j
        rw [map_mul, map_mul, mul_apply_eq_comp, (hy : linearRep (ρ y) (n j) = n j)]
        exact hx
      inv_mem' := fun {x} hx => by
        show linearRep (ρ x⁻¹) (n j) = n j
        conv_lhs => rw [← (hx : linearRep (ρ x) (n j) = n j), map_inv, linearRep_inv_apply] }
  have hstab : ∀ j g, g ∈ K → (g ∈ P j ↔ ρ g ∈ cuspStab (K.map ρ) (a (rep j))) := fun j g hg => by
    constructor
    · intro h
      have h' : linearRep (ρ g) (n j) = n j := h
      simp only [hn, map_smul] at h'
      exact (huniq hg one_pos (by rw [one_smul]; exact smul_right_injective _ hc0.ne' h')).2.1
    · intro h
      show linearRep (ρ g) (n j) = n j
      rw [hn', linearRep_cuspVector_of_mem hc h]
  -- each translate of a vector is a deep multiple of a translate of a vector of the subgroup
  have hform : ∀ g j, ∃ l, ∃ h ∈ K, ∃ s : ℝ, 0 < s ∧ 1 ≤ c * s ∧
      linearRep (ρ g) (n j) = (c * s) • linearRep (ρ h) (v₀ l) := fun g j => by
    refine ⟨L g (rep j), H g (rep j), hH _ _, Sc g (rep j), hSc _ _, ?_, ?_⟩
    · rw [hscale g (rep j) _ _ (hH _ _) _ (hSc _ _) (hL g (rep j))]
      exact hcs ((g : G ⧸ K), rep j)
    · simp only [hn, map_smul, hL g (rep j), smul_smul]
  -- the radius
  choose B hB using fun x : (G ⧸ K) × Fin k =>
    fun i : Fin k => exists_dist_le_of_height hc i o (c * Sc x.1.out x.2)
  have := Fintype.ofFinite (G ⧸ K)
  obtain ⟨B', hB'⟩ := (finite_range fun x : ((G ⧸ K) × Fin k) × Fin k => B x.1 x.2).bddAbove
  obtain ⟨C, hC⟩ := (finite_range fun j => log (level o (n j))).bddAbove
  obtain ⟨D, hD⟩ := (hS.image fun s => dist (ρ s o) o).bddAbove
  set R₀ := max (max (max C D) (max Rs B' + 1)) (max 1 R₁)
  have hfinρ := finite_dist_le_of_finiteIndex hρ hΓ o
  have hG : Countable G := by
    refine countable_univ_iff.1 ?_
    refine (countable_iUnion fun N : ℕ => (hfinρ N).countable).mono fun g _ => ?_
    exact mem_iUnion.2 ⟨_, show dist (ρ g o) o ≤ _ from Nat.le_ceil _⟩
  set bad : Set ℝ := (range fun g => dist (ρ g o) o / 2) ∪
    range fun p : Fin k' × G => log (level o (linearRep (ρ p.2) (n p.1)))
  obtain ⟨R, hR, hbad⟩ : ∃ R ∈ Ioo R₀ (R₀ + 1), R ∉ bad := by
    by_contra h
    push Not at h
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (by linarith) :
      ¬(Ioo R₀ (R₀ + 1)).Countable) (((countable_range _).union (countable_range _)).mono h)
  have hR₀ : R₀ < R := hR.1
  simp only [R₀, max_lt_iff] at hR₀
  obtain ⟨⟨⟨hCR, hDR⟩, hRs⟩, h1R, hR₁⟩ := hR₀
  simp only [bad, mem_union, mem_range, not_or, not_exists, Prod.forall] at hbad
  refine ⟨k', R, n, P, ⟨hnull, fun j g hg => hg, ?_, ?_, h1R, fun j => ?_,
    fun g h => hbad.1 g (by linarith), fun j g h => hbad.2 j g (by rw [h, log_exp]), hfinρ,
    fun j M => ?_, fun j => ?_⟩, hR₁, fun s hs => (hD ⟨s, hs, rfl⟩).trans_lt hDR⟩
  · intro i j g hij
    obtain ⟨l, h, hh, s, hs, hcs1, he⟩ := hform g j
    rw [he]
    by_cases hsame : rep i = l ∧ ρ h ∈ cuspStab (K.map ρ) (a l)
    · exfalso
      rw [linearRep_cuspVector_of_mem hc hsame.2, ← hsame.1] at he
      simp only [hn, map_smul, ← smul_smul] at he
      have he' : linearRep (ρ g) (v₀ (rep j)) = s • v₀ (rep i) := smul_right_injective _ hc0.ne' he
      obtain rfl : j = i := hrep' ⟨g, s, hs, he'⟩
      refine hij ⟨rfl, ?_⟩
      have hgs : linearRep (ρ g) (n j) = s • n j := by
        simp only [hn, map_smul, he', smul_smul, mul_comm c s]
      have hpow : ∀ m : ℕ, linearRep (ρ (g ^ m)) (v₀ (rep j)) = (s ^ m) • v₀ (rep j) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, map_mul, map_mul, mul_apply_eq_comp, he', map_smul, ih, smul_smul,
            pow_succ, mul_comm]
      have hs1 : s = 1 := by
        have hm := (huniq (Subgroup.pow_index_mem K g) (pow_pos hs _) (hpow K.index)).2.2
        exact (pow_eq_one_iff_of_nonneg hs.le Subgroup.FiniteIndex.index_ne_zero).1 hm
      show linearRep (ρ g) (n j) = n j
      rw [hgs, hs1, one_smul]
    · have h2 := two_lt_lorentzProd_cuspVector hc (Subgroup.mem_map_of_mem ρ hh) hsame
      simp only [hn, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine h2.trans_le ?_
      have hpos : 0 ≤ lorentzProd (v₀ (rep i)) (linearRep (ρ h) (v₀ l)) :=
        lorentzProd_nonneg (hv₀n _) ((hv₀n _).map _)
      exact (le_mul_of_one_le_left hpos
        (one_le_mul_of_one_le_of_one_le hc1 hcs1)).trans_eq (by ring)
  · intro x
    rcases hc.cover x with ⟨_, ⟨g, -, rfl⟩, hd⟩ | ⟨i, _, ⟨h, hh, rfl⟩, hh1⟩
    · exact .inl ⟨g, hd.trans (by linarith [le_max_left Rs B'])⟩
    obtain ⟨j, g, s, hs, he⟩ := hrep i
    have hsS : s = Sc (g : G ⧸ K).out (rep j) :=
      hscale g (rep j) i 1 K.one_mem s hs (by rw [map_one, map_one, one_apply_eq_self]; exact he)
    have hlev : ∀ y, level y (linearRep (ρ g) (n j)) = c * s * level y (v₀ i) := fun y => by
      simp only [hn, map_smul, level_smul, he, mul_assoc]
    rcases le_or_gt (c * s * level (ρ h x) (v₀ i)) (exp (-1)) with hdeep | hband
    · refine .inr ⟨j, h⁻¹ * g, ?_⟩
      rw [← level_apply_linearRep (ρ h), ← mul_apply_eq_comp, ← map_mul, ← map_mul,
        mul_inv_cancel_left, hlev]
      exact hdeep
    · have hhigh : (a i (ρ h x)).height ≤ c * s := by
        rw [hv₀, level_cuspVector, mul_div, lt_div_iff₀ (height_pos' _), mul_comm,
          mul_lt_mul_iff_left₀ (exp_pos _)] at hband
        exact hband.le
      obtain ⟨_, ⟨g', -, rfl⟩, hd⟩ := hB ((g : G ⧸ K), rep j) i (ρ h x) hh1 (hsS ▸ hhigh)
      refine .inl ⟨h⁻¹ * g', ?_⟩
      rw [← (ρ h).dist_eq, ← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
      refine hd.trans ?_
      have := hB' ⟨(((g : G ⧸ K), rep j), i), rfl⟩
      simp only at this
      linarith [le_max_right Rs B']
  · rw [← exp_log ((hnull j).level_pos o)]
    exact exp_lt_exp.2 ((hC ⟨j, rfl⟩).trans_lt hCR)
  · choose Kf hKf hlevK using fun x : (G ⧸ K) × Fin k =>
      exists_finite_level_lt hΓ hc (L x.1.out x.2) o (M / (c * Sc x.1.out x.2))
    have hvec : ((fun g => linearRep (ρ g) (n j)) ''
        {g | level o (linearRep (ρ g) (n j)) < M}).Finite := by
      refine (finite_iUnion fun r : G ⧸ K => (hKf (r, rep j)).image fun h =>
        (c * Sc r.out (rep j)) • linearRep h (v₀ (L r.out (rep j)))).subset ?_
      rintro _ ⟨g, hg, rfl⟩
      set r := (g : G ⧸ K).out
      have hk : g * r⁻¹ ∈ K := by
        have h1 : r⁻¹ * g ∈ K := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ K))
        simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹_› _ h1 r
      have he : linearRep (ρ g) (n j) = (c * Sc r (rep j)) •
          linearRep (ρ (g * r⁻¹ * H r (rep j))) (v₀ (L r (rep j))) := by
        conv_lhs => rw [show g = (g * r⁻¹) * r by group, map_mul, map_mul, mul_apply_eq_comp]
        simp only [hn, map_smul]
        rw [hL r, map_smul, smul_smul, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      have hcs0 : 0 < c * Sc r (rep j) := mul_pos hc0 (hSc _ _)
      rw [mem_ofPred_eq, he, level_smul, ← lt_div_iff₀' hcs0] at hg
      obtain ⟨h', hh', -, hmem⟩ := hlevK ((g : G ⧸ K), rep j)
        (ρ (g * r⁻¹ * H r (rep j))) (Subgroup.mem_map_of_mem ρ (K.mul_mem hk (hH _ _))) hg
      refine mem_iUnion.2 ⟨(g : G ⧸ K), h', hh', ?_⟩
      show _ = linearRep (ρ g) (n j)
      rw [he]
      conv_rhs => rw [← mul_inv_cancel_left h' (ρ (g * r⁻¹ * H r (rep j))), map_mul,
        mul_apply_eq_comp, linearRep_cuspVector_of_mem hc hmem]
    refine (hvec.image (Function.invFun (fun g => linearRep (ρ g) (n j))) |>.image
      ((↑) : G → G ⧸ P j)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, QuotientGroup.eq.2 ?_⟩
    set g' := Function.invFun (fun g => linearRep (ρ g) (n j)) (linearRep (ρ g) (n j))
    have hg' : linearRep (ρ g') (n j) = linearRep (ρ g) (n j) :=
      Function.invFun_eq (f := fun g => linearRep (ρ g) (n j)) ⟨g, rfl⟩
    show linearRep (ρ (g'⁻¹ * g)) (n j) = n j
    rw [map_mul, map_mul, mul_apply_eq_comp, ← hg', map_inv, linearRep_inv_apply]
  · obtain ⟨p', hp'K, hp'⟩ := (hp j).1
    obtain ⟨q', hq'K, hq'⟩ := (hq j).1
    have hcc : 0 < c * exp (-1) := mul_pos hc0 (exp_pos _)
    have hfin : Finite (P j ⧸ (K.subgroupOf (P j))) := Subgroup.finite_quotient_of_finiteIndex
    let T : Finset G := (Set.finite_range fun r : P j ⧸ (K.subgroupOf (P j)) =>
      ((r.out⁻¹ : P j) : G)).toFinset
    refine ⟨p', (hstab j p' hp'K).2 (hp' ▸ hp j), q', (hstab j q' hq'K).2 (hq' ▸ hq j), _, _,
      hp'K, ?_, ?_, gram_translationVector_pos (a (rep j)) hcc (hvw j), ?_,
      ?_, ?_, T, ?_, fun g hg => ?_⟩
    · rw [hn']
      exact lorentzProd_translationVector_cuspVector _ _ (v j)
    · rw [hn']
      exact lorentzProd_translationVector_cuspVector _ _ (w j)
    · rw [lorentzProd_translationVector, neg_neg, real_inner_self_eq_norm_sq,
        div_lt_iff₀ (pow_pos hcc 2)]
      exact hcv j
    · rw [hn', hp']
      exact isTranslation_cuspVector hcc (hv j)
    · rw [hn', hq']
      exact isTranslation_cuspVector hcc (hw j)
    · intro x hx
      simp only [T, Set.Finite.coe_toFinset, mem_range] at hx
      obtain ⟨r, rfl⟩ := hx
      exact (r.out⁻¹).2
    · set y : P j := ⟨g, hg⟩⁻¹
      set r := (y : P j ⧸ (K.subgroupOf (P j))).out
      have hr : r⁻¹ * y ∈ K.subgroupOf (P j) := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
      have hk : g * (r : G) ∈ K := by
        have := K.inv_mem (show (r : G)⁻¹ * g⁻¹ ∈ K by
          simpa [y, Subgroup.mem_subgroupOf] using hr)
        simpa using this
      obtain ⟨s, t, hst⟩ := hgen j (ρ (g * r)) ((hstab j _ hk).1 ((P j).mul_mem hg r.2))
      refine ⟨s, t, (r⁻¹ : P j), ?_, ?_⟩
      · simp only [T, Set.Finite.mem_toFinset, mem_range]
        exact ⟨_, rfl⟩
      · have : g * r = p' ^ s * q' ^ t := hρ (by rw [hst, map_mul, map_zpow, map_zpow, hp', hq'])
        rw [← this]
        simp

end LowDimensionalTopology
