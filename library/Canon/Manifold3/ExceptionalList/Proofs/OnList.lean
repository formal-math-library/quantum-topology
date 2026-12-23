/-
The exceptional closed Seifert manifolds are those with fibrations that are not isomorphic.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.RecognitionProjective
import Canon.Lemmas.FurtherTheory.FlatSeifertSymbols
import Canon.Lemmas.FurtherTheory.PrismFibration
import Canon.Lemmas.FurtherTheory.ProjectiveGroup
import Canon.Lemmas.FurtherTheory.SeifertInvariants.Homology
import Canon.Lemmas.FurtherTheory.SeifertThree.Fibration
import Canon.Lemmas.FurtherTheory.SphereFibrations
import Canon.Lemmas.FloerTheory.PoincareTopology.TwistBlocks
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Lemmas.Manifold3.SeifertIsotopy.ExceptionalTube
import Canon.Lemmas.Topology.DeltaGeneratedCircle
import Canon.Manifold3.ExceptionalList.Proofs.OffList
import Canon.Manifold3.SeifertExceptional

/-!
# Seifert manifolds on the exceptional list

Every closed manifold on the exceptional list has two Seifert fibrations that no homeomorphism
carries to each other, and no other closed manifold has.  The lens space `L(p, q)` has a fibration
whose only exceptional fibre has multiplicity `n`, for every `n ≥ 2` congruent to `q` modulo `p`;
`S² × S¹` has fibrations with no and with two exceptional fibres; a prism manifold has one with
three over the sphere and one with at most one over the projective plane; the half-turn manifold
has fibrations over the sphere and over the Klein bottle.

## Main results

* `FurtherTheory.isExceptionalManifold_iff`: a closed manifold is on the exceptional list exactly
  when its fibrations are not unique up to isomorphism.
* `FurtherTheory.isExceptionalSeifert_iff`: the same for oriented manifolds.
-/

open Manifold3 NormalSurfaces.SeifertClass Set
open scoped Manifold ContDiff

universe u v

namespace FurtherTheory

/-- The space has two Seifert fibrations that no homeomorphism carries to each other. -/
def HasTwoFibrations (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ S S' : SeifertFibration M, ¬ ∃ h : M ≃ₜ M, ∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y)

variable {M : Type u} [TopologicalSpace M]

namespace HasTwoFibrations

/-- Two fibrations are not isomorphic if one has a fibre of a multiplicity that the other lacks. -/
theorem of_multiplicity {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] (e₁ : M ≃ₜ M₁)
    (e₂ : M ≃ₜ M₂) {S₁ : SeifertFibration M₁} {S₂ : SeifertFibration M₂} (V : S₁.FibredTube)
    (h : ∀ W : S₂.FibredTube, W.α ≠ V.α) : HasTwoFibrations M := by
  obtain ⟨T₁, h₁⟩ := exists_fibration_comap e₁ S₁
  obtain ⟨T₂, h₂⟩ := exists_fibration_comap e₂ S₂
  refine ⟨T₁, T₂, fun ⟨g, hg⟩ => h (V.map ((e₁.symm.trans g).trans e₂) fun x y => ?_) rfl⟩
  have := hg (e₁.symm x) (e₁.symm y)
  rw [h₁, h₂, e₁.apply_symm_apply, e₁.apply_symm_apply] at this
  exact this

/-- Two fibrations are not isomorphic if one has two exceptional fibres and the other has at most
one. -/
theorem of_two_tubes [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S S' : SeifertFibration M}
    (V W : S.FibredTube) (hV : 2 ≤ V.α) (hW : 2 ≤ W.α) (h : ¬ S.fibres V.centre W.centre)
    (hS' : S'.regularPartᶜ.Subsingleton) : HasTwoFibrations M := by
  refine ⟨S, S', fun ⟨g, hg⟩ => h ((hg _ _).2 (S'.fibreMk_eq_iff.1 ?_))⟩
  exact hS' ((V.map g hg).not_mem_regularPart hV) ((W.map g hg).not_mem_regularPart hW)

end HasTwoFibrations

/-- The exceptional fibres of a fibration with at most one have one multiplicity. -/
theorem multiplicity_eq_of_subsingleton [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S : SeifertFibration M} (hS : S.regularPartᶜ.Subsingleton)
    (V W : S.FibredTube) (hV : 2 ≤ V.α) (hW : 2 ≤ W.α) : V.α = W.α := by
  have h := S.fibreMk_eq_iff.1 (hS (V.not_mem_regularPart hV) (W.not_mem_regularPart hW))
  refine FurtherNotions.multiplicity_eq_of_mem_core V W (x := V.centre) ⟨_, rfl, rfl⟩ ?_
  rw [W.core_eq_fibre_centre]
  exact S.fibres.symm' h

/-- The multiplicities of the exceptional fibres are those of the pairs. -/
theorem exists_multiplicity_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}
    (h : S.HasInvariants o I) {n : ℕ} (hn : 2 ≤ n) :
    (∃ V : S.FibredTube, V.α = n) ↔ n ∈ I.pairs.map Prod.fst := by
  obtain ⟨-, r, V, σ, β, hV, -, -, -, -, hp⟩ := h
  rw [hp, Multiset.map_map]
  constructor
  · rintro ⟨W, rfl⟩
    obtain ⟨i, hi⟩ := hV.2.2.2 W hn
    exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, (FurtherNotions.multiplicity_eq_of_mem_core W
      (V i.succ) (x := W.centre) ⟨_, rfl, rfl⟩ (hi ▸ ⟨_, rfl, rfl⟩)).symm⟩
  · intro h
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
    exact ⟨V i.succ, hi⟩

/-- A fibration of a lens space with the given multiplicity. -/
theorem exists_lensFibration {p q : ℕ} (hp : 0 < p) (hq : 2 ≤ q) (hpq : IsCoprime (p : ℤ) (q : ℤ)) :
    ∃ S : SeifertFibration (LensSpace p q), (∃ V : S.FibredTube, V.α = q) ∧
      ∀ W : S.FibredTube, 2 ≤ W.α → W.α = q := by
  obtain ⟨cs, _, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp q hpq
  have hπ : IsLensSpaceProjection (𝓡 3) p q (LensSpace.mk p q) :=
    ⟨hloc, isQuotientMap_quotient_mk'.surjective, fun _ _ => Iff.rfl⟩
  obtain ⟨o, -⟩ := hπ.exists_orientation
  have hq' : Topology.IsQuotientMap (LensSpace.mk p q) := isQuotientMap_quotient_mk'
  have := ComplexSphere.compactSpace_of_isQuotientMap hq'
  have := hπ.t2Space hp
  have : IsManifold (𝓡 3) 1 (LensSpace p q) := .of_le (n := ∞) (by simp)
  obtain ⟨S, -, h1, k, φ, hφ⟩ := LensFibration.exists_seifertFibration_isTube hp.ne' (by omega) hpq
    (SeifertBlocks.isOrientableManifold_of_orientation o)
  exact ⟨S, ⟨hφ.toFibredTube one_pos, rfl⟩, fun W hW =>
    multiplicity_eq_of_subsingleton h1 W (hφ.toFibredTube one_pos) hW hq⟩

/-- **Lens spaces** have many fibrations. -/
theorem HasTwoFibrations.lensSpace {p : ℕ} {q : ℤ} (hp : 0 < p) (h : IsCoprime (p : ℤ) q)
    (e : M ≃ₜ LensSpace p q) : HasTwoFibrations M := by
  have hp' : (0 : ℤ) < p := Int.natCast_pos.2 hp
  -- the second parameter matters modulo the first
  have key : ∀ n : ℕ, (n : ℤ) ≡ q [ZMOD p] → IsCoprime (p : ℤ) (n : ℤ) ∧
      Nonempty (M ≃ₜ LensSpace p n) := by
    intro n hnq
    obtain ⟨k, hk⟩ := hnq.dvd
    have hpn : IsCoprime (p : ℤ) (n : ℤ) := by
      rw [show (n : ℤ) = q + p * -k by linear_combination -hk]
      exact h.add_mul_left_right _
    obtain ⟨f, -⟩ := ComplexSphere.exists_homeomorph_of_modEq (f := LensSpace.mk p q)
      (g := LensSpace.mk p n) isQuotientMap_quotient_mk' isQuotientMap_quotient_mk'
      (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne').pow_eq_one (LensSpace.mk_eq_mk_iff p q)
      (LensSpace.mk_eq_mk_iff p n) hnq.symm
    exact ⟨hpn, ⟨e.trans f⟩⟩
  obtain ⟨n, hn, hnq⟩ : ∃ n : ℕ, 2 ≤ n ∧ (n : ℤ) ≡ q [ZMOD p] := by
    refine ⟨(q % p + 2 * p).toNat, ?_, ?_⟩
    · have := Int.emod_nonneg q hp'.ne'
      omega
    · rw [Int.toNat_of_nonneg (by have := Int.emod_nonneg q hp'.ne'; omega)]
      simpa using Int.mod_modEq q p
  obtain ⟨h₁, ⟨e₁⟩⟩ := key n hnq
  obtain ⟨h₂, ⟨e₂⟩⟩ := key (n + p) (by simpa using hnq)
  obtain ⟨S₁, ⟨V, hV⟩, -⟩ := exists_lensFibration hp hn h₁
  obtain ⟨S₂, -, hS₂⟩ := exists_lensFibration hp (by omega) h₂
  refine .of_multiplicity e₁ e₂ (S₂ := S₂) V fun W hW => ?_
  have := hS₂ W (by omega)
  omega

/-- The space `L(1, 0)` is the 3-sphere. -/
theorem nonempty_homeomorph_lensSpace_one :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ LensSpace 1 0) := by
  obtain ⟨g⟩ := ComplexSphere.nonempty_homeomorph_real_sphere
  have h : IsHomeomorph (LensSpace.mk 1 0) :=
    isHomeomorph_iff_isQuotientMap_injective.2 ⟨isQuotientMap_quotient_mk', fun x y hxy => by
      obtain ⟨k, h₀, h₁⟩ := (LensSpace.mk_eq_mk_iff 1 0 x y).1 hxy
      exact ComplexSphere.ext (by simpa using h₀.symm) (by simpa using h₁.symm)⟩
  exact ⟨g.symm.trans h.homeomorph⟩

/-- A manifold over the sphere with at most two pairs is a lens space, `L(1, 0)` included, or
`S² × S¹`. -/
theorem lensSpace_or_sphereCircle [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {S : SeifertFibration M} {I : SeifertSymbol} (h : S.HasInvariants o I)
    (ho : I.orientableBase = true) (hg : I.genus = 0) (hc : Multiset.card I.pairs ≤ 2) :
    (∃ (p : ℕ) (q : ℤ), 0 < p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  obtain ⟨f⟩ := nonempty_homeomorph_lensSpace_one
  rcases h.sphere_or_lensSpace_or_product ho hg hc with ⟨⟨e⟩⟩ | ⟨p, q, hp, hpq, he⟩ | he
  · exact Or.inl ⟨1, 0, one_pos, isCoprime_one_left, ⟨e.trans f⟩⟩
  · exact Or.inl ⟨p, q, by omega, hpq, he⟩
  · exact Or.inr he

/-- Over the sphere with at most two pairs and Euler number zero there is only `S² × S¹`. -/
theorem nonempty_homeomorph_sphereCircle [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {b : ℤ} {m : Multiset (ℕ × ℤ)}
    (h : S.HasInvariants o ⟨b, true, 0, m⟩) (hc : Multiset.card m ≤ 2)
    (he : (b + (m.map fun x => (x.2 / x.1 : ℚ)).sum : ℚ) = 0) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  refine (lensSpace_or_sphereCircle h rfl rfl hc).resolve_left ?_
  rintro ⟨p, q, hp, hpq, ⟨e⟩⟩
  obtain ⟨x⟩ : Nonempty M := inferInstance
  have h1 := h.card_abelianization x
  rw [he, abs_zero, zero_mul, Nat.cast_eq_zero] at h1
  have h2 := ComplexSphere.card_fundamentalGroup_of_cyclic (f := LensSpace.mk p q)
    isQuotientMap_quotient_mk' (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp hpq
    (LensSpace.mk_eq_mk_iff p q) (e x)
  have : Finite (FundamentalGroup (LensSpace p q) (e x)) :=
    Nat.finite_of_card_ne_zero (h2.trans_ne hp.ne')
  have : Finite (FundamentalGroup M x) :=
    Finite.of_injective _ (FundamentalGroup.map_homeomorph_bijective e x).1
  have : Finite (Abelianization (FundamentalGroup M x)) := Quotient.finite _
  exact Nat.card_pos.ne' h1

/-- **The product** `S² × S¹` has fibrations with no and with two exceptional fibres. -/
theorem HasTwoFibrations.sphereCircle
    (e : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) : HasTwoFibrations M := by
  obtain ⟨N₁, S₁, _, h₁, -⟩ := SeifertFibration.exists_hasInvariants (-1) (α := ![2, 2])
    (β := ![1, 1]) (fun i => by fin_cases i <;> simp) fun i => by
      fin_cases i <;> simp [isCoprime_one_right]
  obtain ⟨N₂, S₂, _, h₂, -⟩ := SeifertFibration.exists_hasInvariants 0 (α := ![])
    (β := ![]) (fun i => i.elim0) fun i => i.elim0
  obtain ⟨e₁⟩ := nonempty_homeomorph_sphereCircle h₁ (by simp) (by norm_num)
  obtain ⟨e₂⟩ := nonempty_homeomorph_sphereCircle h₂ (by simp) (by simp)
  obtain ⟨V, hV⟩ := (exists_multiplicity_iff h₁ le_rfl).2 (by simp)
  refine .of_multiplicity (e.trans e₁.symm) (e.trans e₂.symm) (S₂ := S₂) V fun W hW => ?_
  simpa using (exists_multiplicity_iff h₂ le_rfl).1 ⟨W, hW.trans hV⟩

/-- **The half-turn manifold** is fibred over the sphere, with four exceptional fibres, and over the
Klein bottle, without. -/
theorem HasTwoFibrations.halfTurn (e : M ≃ₜ Manifold.HalfTurn) : HasTwoFibrations M := by
  obtain ⟨S₁, -, h₁⟩ := halfTurn_sphereSymbol Manifold.HalfTurn.orientation
  obtain ⟨S₂, -, h₂⟩ := halfTurn_kleinSymbol Manifold.HalfTurn.orientation
  obtain ⟨V, hV⟩ := (exists_multiplicity_iff h₁ le_rfl).2 (by simp)
  refine .of_multiplicity e e (S₂ := S₂) V fun W hW => ?_
  simpa using (exists_multiplicity_iff h₂ le_rfl).1 ⟨W, hW.trans hV⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {I : SeifertSymbol}

/-- The flat manifold of the list is the half-turn manifold. -/
theorem nonempty_homeomorph_halfTurn (h : S.HasInvariants o I)
    (hI : I = ⟨0, false, 2, 0⟩ ∨ I = ⟨-2, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩) :
    Nonempty (M ≃ₜ Manifold.HalfTurn) := by
  have : ConnectedSpace Manifold.HalfTurn := Manifold.HalfTurn.proj_surjective.connectedSpace
    Manifold.HalfTurn.isLocalHomeomorph_proj.continuous
  rcases hI with rfl | rfl
  · obtain ⟨S', -, h'⟩ := halfTurn_kleinSymbol Manifold.HalfTurn.orientation
    obtain ⟨k, -, -⟩ := h.exists_homeomorph h'
    exact ⟨k⟩
  · obtain ⟨S', -, h'⟩ := halfTurn_sphereSymbol Manifold.HalfTurn.orientation
    obtain ⟨k, -, -⟩ := h.exists_homeomorph h'
    exact ⟨k⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] in
/-- Integers of sum zero may be added to the slopes over the sphere. -/
theorem isSeifertManifold_add_intCast (q : Fin 3 → ℚ) {k : Fin 3 → ℤ} (hk : k 0 + k 1 + k 2 = 0)
    (h : IsSeifertManifold 0 0 [q 0, q 1, q 2] M) :
    IsSeifertManifold 0 0 [q 0 + k 0, q 1 + k 1, q 2 + k 2] M := by
  obtain ⟨_, _, _, _, o, a, b, ⟨B⟩⟩ := exists_seifertBlocks_of_isSeifertManifold q h
  obtain ⟨B'⟩ := FloerTheory.PoincareTopology.blocks_twist B (k := -k) (by
    simp only [Pi.neg_apply]
    omega)
  have h' := isSeifertManifold_of_seifertBlocks B' fun i => by exact_mod_cast (q i).pos
  have hq : ∀ i, (((q i).num - (-k) i * ((q i).den : ℤ) : ℤ) : ℚ) / ((q i).den : ℤ) = q i + k i :=
    fun i => by
      have h0 : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).pos.ne'
      conv_rhs => rw [← Rat.num_div_den (q i)]
      push_cast [Pi.neg_apply]
      field_simp
      ring
  rwa [hq, hq, hq] at h'

/-- A rational number of denominator two is a half up to an integer. -/
theorem exists_add_eq_half {q : ℚ} (h : q.den = 2) : ∃ k : ℤ, q + k = 1 / 2 := by
  have h1 := q.reduced
  rw [h, Nat.coprime_two_right, Int.natAbs_odd] at h1
  obtain ⟨k, hk⟩ := h1
  refine ⟨-k, ?_⟩
  rw [← Rat.num_div_den q, h, hk]
  push_cast
  ring

/-- **Prism manifolds** have a second fibration with at most one exceptional fibre. -/
theorem HasTwoFibrations.prism (h : S.HasInvariants o I) (ho : I.orientableBase = true)
    (hg : I.genus = 0) {x : ℕ × ℤ} (hx : I.pairs = {(2, 1), (2, 1), x}) : HasTwoFibrations M := by
  obtain ⟨V, n, hn, hB, hV, h1, h2, h3⟩ := h.exists_prism_system ho hg (by simp [hx]) (by simp [hx])
  have := S.t2Space_fibreSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  obtain ⟨f₀⟩ := Surface.nonempty_homeomorph_of_closedType (b := true) (by simpa using hB)
    (by simpa using Surface.isOfType_onePoint_complex)
  -- the slopes at the three exceptional fibres
  have hinj := hV.injective_centre.comp (Fin.succ_injective 3)
  obtain ⟨r, hr, htube⟩ := S.exists_isSeifertManifold_of_three o f₀
    (x := fun i => S.fibreMk (V i.succ).centre) hinj fun b hb => by
      simpa [hV.mem_regularPart_iff, eq_comm] using hb
  have hden : ∀ i, (r i).den = (V i.succ).α := fun i => by
    obtain ⟨p, φ, hφ, hφx, -⟩ := htube i
    refine FurtherNotions.multiplicity_eq_of_mem_core (hφ.toFibredTube one_pos) (V i.succ)
      (x := (V i.succ).centre) ?_ ⟨_, rfl, rfl⟩
    rw [SeifertFibration.FibredTube.core_eq_fibre_centre]
    refine S.fibreMk_eq_iff.1 (Eq.trans ?_ hφx)
    exact congrArg (fun z => S.fibreMk (φ (z, 1))) (mul_zero _)
  obtain ⟨k₀, hk₀⟩ := exists_add_eq_half ((hden 0).trans h1)
  obtain ⟨k₁, hk₁⟩ := exists_add_eq_half ((hden 1).trans h2)
  have h' := isSeifertManifold_add_intCast r (k := ![k₀, k₁ - 1, 1 - k₀ - k₁]) (by simp; ring) hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h'
  have e1 : r 0 + k₀ = 1 / 2 := hk₀
  have e2 : r 1 + (k₁ - 1 : ℤ) = -1 / 2 := by push_cast; linarith
  rw [e1, e2] at h'
  have hr0 : r 2 + (1 - k₀ - k₁ : ℤ) ≠ 0 := fun h0 => by
    have := (hden 2).trans h3
    rw [eq_neg_of_add_eq_zero_left h0, ← Int.cast_neg, Rat.den_intCast] at this
    omega
  obtain ⟨S', hS'⟩ := PrismFibration.exists_seifertFibration hr0 S.isOrientableManifold h'
  exact .of_two_tubes (V 1) (V 2) h1.ge h2.ge
    (fun h => absurd (@hinj 0 1 (S.fibreMk_eq_iff.2 h)) (by decide)) hS'

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [CompactSpace M]
  [ConnectedSpace M] in
/-- The quotient of `S² × S¹` by `(y, v) ↦ (-y, v⁻¹)` has an infinite fundamental group. -/
theorem infinite_fundamentalGroup_quotient
    {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → M} (hπ : Continuous π)
    (hs : Function.Surjective π) (hker : ∀ a b, π a = π b ↔ b = a ∨ b = (-a.1, a.2⁻¹)) (x : M) :
    Infinite (FundamentalGroup M x) := by
  obtain ⟨a, rfl⟩ := hs x
  have hcov : IsCoveringMap π := isCoveringMap_of_involution hπ hs
    (T := fun a => (-a.1, a.2⁻¹)) (by fun_prop) (fun a => by simp) (fun a h => by
      exact ne_neg_of_mem_unit_sphere ℝ a.1 (congrArg Prod.fst h).symm) hker
  have := Circle.infinite_fundamentalGroup a.2
  have h1 : Function.Injective (FundamentalGroup.map (⟨π, hπ⟩ : C(_, M)) a) := fun _ _ h =>
    hcov.injective_path_homotopic_map _ _ h
  let i : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    ⟨fun v => (a.1, v), by fun_prop⟩
  have h2 : Function.Injective (FundamentalGroup.map i a.2) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := ⟨Prod.snd, continuous_snd⟩)
      (Canon.fundamentalGroup_map_id_injective _)
  exact Infinite.of_injective _ (h1.comp h2)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A fibration with at most one pair has at most one exceptional fibre. -/
theorem subsingleton_of_card_le_one (h : S.HasInvariants o I) (hc : Multiset.card I.pairs ≤ 1) :
    S.regularPartᶜ.Subsingleton := by
  obtain ⟨-, r, V, σ, β, hV, -, -, -, -, hp⟩ := h
  have hr : r ≤ 1 := by simpa [hp] using hc
  intro b hb b' hb'
  obtain ⟨i, rfl⟩ : ∃ i : Fin r, b = S.fibreMk (V i.succ).centre := by
    simpa [hV.mem_regularPart_iff] using hb
  obtain ⟨i', rfl⟩ : ∃ i : Fin r, b' = S.fibreMk (V i.succ).centre := by
    simpa [hV.mem_regularPart_iff] using hb'
  obtain rfl : i = i' := Fin.ext (by omega)
  rfl

/-- **Over the projective plane**, with at most one exceptional fibre and an Euler number other than
zero, there is a second fibration. -/
theorem HasTwoFibrations.projective (hI : I.IsNormalised) (h : S.HasInvariants o I)
    (ho : I.orientableBase = false) (hg : I.genus = 1) (hc : Multiset.card I.pairs ≤ 1)
    (he : I.b ≠ 0 ∨ I.pairs ≠ 0) : HasTwoFibrations M := by
  rcases h.prism_or_sphereCircle_quotient ho hg hc with
    ⟨S', V, n, -, -, hV, h1, h2, -⟩ | (⟨⟨e⟩⟩ | ⟨p, q, hp, hpq, ⟨e⟩⟩ | ⟨⟨e⟩⟩) |
    ⟨π, hπ, hs, hker⟩
  · refine .of_two_tubes (V 1) (V 2) h1.ge h2.ge (fun h => ?_) (subsingleton_of_card_le_one h hc)
    exact absurd (hV.injective_centre (a₁ := 1) (a₂ := 2) (S'.fibreMk_eq_iff.2 h)) (by decide)
  · obtain ⟨f⟩ := nonempty_homeomorph_lensSpace_one
    exact .lensSpace one_pos isCoprime_one_left (e.trans f)
  · exact .lensSpace (by omega) hpq e
  · exact .sphereCircle e
  · exfalso
    obtain ⟨r, α, β, hp, ⟨P⟩⟩ := exists_markedPresentation h
    have := infinite_fundamentalGroup_quotient hπ hs hker (P.basePoint : M)
    have hfin : Finite (SeifertGroup I.orientableBase I.genus α β I.b) := by
      rw [ho, hg]
      have hr : r ≤ 1 := by simpa [hp] using hc
      have hx : ∀ i, 0 < β i ∧ β i < α i := fun i => by
        obtain ⟨h0, h1, -⟩ := hI (α i, β i) (hp ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
        exact ⟨h0, h1⟩
      refine finite_seifertGroup_projective hr (fun i => ?_) ?_
      · have := hx i
        omega
      · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
        · simpa [hp] using he
        · rw [Fin.prod_univ_one, Fin.sum_univ_one]
          intro h0
          obtain ⟨h1, h2⟩ := hx 0
          rcases lt_or_ge I.b 0 with h3 | h3 <;> nlinarith
    exact not_finite_iff_infinite.2 this (Finite.of_equiv _ P.presentation.toEquiv)

omit [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M] in
/-- A manifold without boundary is on the list through one of its fibrations. -/
theorem exists_isSymbol (h : IsExceptionalManifold M) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) 1 M)
      (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M) (I : SeifertSymbol),
      I.IsNormalised ∧ S.HasInvariants o I ∧ IsExceptionalManifold.IsSymbol I := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | h
  · have h := TopManifold.image_boundary (n := 3) (e.trans (Homeomorph.prodComm _ _))
    rw [hM, image_empty, TopManifold.boundary_solidTorus, eq_comm, eq_empty_iff_forall_notMem] at h
    exact absurd (by simp) (h (⟨1, by simp⟩, 1))
  · have hcov := isCoveringMap_of_involution (π := e.symm ∘ Quotient.mk _)
      (e.symm.continuous.comp continuous_quotient_mk')
      (e.symm.surjective.comp Quotient.mk_surjective)
      (T := fun x => ((x.1.1⁻¹, -x.1.2), unitInterval.symm x.2)) (by fun_prop) (fun x => by simp)
      (fun x h => ?_) fun x y => e.symm.injective.eq_iff.trans Quotient.eq
    · have h := TopManifold.mem_boundary_iff_of_isLocalHomeomorph (n := 3) hcov.isLocalHomeomorph
        ((1, 1), 0)
      rw [hM, TopManifold.boundary_torus_prod_unitInterval] at h
      exact absurd (Or.inl rfl) (notMem_empty _ ∘ h.2)
    · have h1 := congrArg (fun x : (Circle × Circle) × unitInterval => (x.1.2 : ℂ)) h
      simp only [Circle.coe_neg] at h1
      exact Circle.coe_ne_zero x.1.2 (self_eq_neg.1 h1.symm)
  · exact h

/-- The manifolds of the list have two fibrations that are not isomorphic. -/
theorem hasTwoFibrations_of_isSymbol (hI : I.IsNormalised) (h : S.HasInvariants o I)
    (hX : IsExceptionalManifold.IsSymbol I) : HasTwoFibrations M := by
  rcases hX with ⟨ho, hg, hc⟩ | ⟨ho, hg, x, hx⟩ | ⟨ho, hg, hc, he⟩ | hX
  · rcases lensSpace_or_sphereCircle h ho hg hc with ⟨p, q, hp, hpq, ⟨e⟩⟩ | ⟨⟨e⟩⟩
    exacts [.lensSpace hp hpq e, .sphereCircle e]
  · exact .prism h ho hg hx
  · exact .projective hI h ho hg hc he
  · exact .halfTurn (nonempty_homeomorph_halfTurn h hX).some

/-- **The closed manifolds of the list are those whose fibrations are not unique.**  A closed
connected 3-manifold with an orientation `o` is on the list exactly when it has two Seifert
fibrations that no homeomorphism of the manifold carries to each other. -/
theorem isExceptionalManifold_iff (o : Manifold.Orientation (𝓡 3) M) :
    IsExceptionalManifold M ↔ ∃ S S' : SeifertFibration M,
      ¬ ∃ h : M ≃ₜ M, ∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y) := by
  constructor
  · intro h
    obtain ⟨_, _, o', S, I, hI, hS, hX⟩ := exists_isSymbol h
    exact hasTwoFibrations_of_isSymbol hI hS hX
  · rintro ⟨S, S', h⟩
    by_contra hX
    obtain ⟨I, ⟨hI, hS⟩, -⟩ := S.existsUnique_normalised o
    obtain ⟨I', ⟨hI', hS'⟩, -⟩ := S'.existsUnique_normalised o
    obtain rfl := eq_of_homeomorphPreserves_of_not_isExceptionalManifold hI hS hI' hS' hX
      (f := Homeomorph.refl M) (Manifold.Orientation.homeomorphPreserves_id o)
    obtain ⟨k, -, hk⟩ := hS.exists_homeomorph hS'
    exact h ⟨k, hk⟩

/-- **The exceptional manifolds are those whose fibrations are not unique.**  A closed connected
3-manifold oriented by `o` is exceptional exactly when it has two Seifert fibrations that are not
isomorphic: no homeomorphism of the manifold carries the fibres of the first to those of the
second. -/
theorem isExceptionalSeifert_iff (o : Manifold.Orientation (𝓡 3) M) :
    IsExceptionalSeifert o ↔ ∃ S S' : SeifertFibration M,
      ¬ ∃ h : M ≃ₜ M, ∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y) :=
  isExceptionalManifold_iff o

end FurtherTheory
