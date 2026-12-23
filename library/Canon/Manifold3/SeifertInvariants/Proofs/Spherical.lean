/-
Fibrations over the spherical triples are classified by their invariants.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold3.SeifertFibred.InvariantsUnique
import Canon.Lemmas.NormalSurfaces.SeifertClass.SphericalSymbol
import Canon.Manifold3.SeifertExceptional
import Canon.Manifold3.SeifertInvariants.Proofs
import Canon.Manifold3.SeifertInvariants.Proofs.SphericalChirality

/-!
# The spherical triples

For a fibration over the sphere with cones of orders `2, 3, n`, `n = 3, 4, 5`, the group leaves
two symbols, those of the two orientations, and no homeomorphism reverses the orientation. So
positively homeomorphic manifolds have the same invariants.

## Main results

* `NormalSurfaces.SeifertClass.map_fst_eq_of_hasInvariants`: the multiplicities belong to the
  fibration alone.
* `NormalSurfaces.SeifertClass.eq_of_spherical_of_mulEquiv`: the classification, given the
  presentations of the groups.
-/

open Manifold3 Set
open scoped Manifold

noncomputable section

namespace NormalSurfaces.SeifertClass

universe u v

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- **The base and the multiplicities belong to the fibration alone.** -/
theorem map_fst_eq_of_hasInvariants
    {o o' : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I J : SeifertSymbol}
    (h : S.HasInvariants o I) (h' : S.HasInvariants o' J) :
    I.orientableBase = J.orientableBase ∧ I.genus = J.genus ∧
      I.pairs.map Prod.fst = J.pairs.map Prod.fst := by
  obtain ⟨hB, r, V, σ, β, hV, -, -, -, -, hp⟩ := h
  obtain ⟨hB', r', V', σ', β', hV', -, -, -, -, hp'⟩ := h'
  obtain ⟨he, hg⟩ := Surface.closedType_unique hB hB'
  refine ⟨he, hg, ?_⟩
  have hsame : ∀ i : Fin r, ∃ i' : Fin r',
      S.fibreMk (V' i'.succ).centre = S.fibreMk (V i.succ).centre := fun i => by
    by_contra hne
    push Not at hne
    exact hV.mem_regularPart_iff.1 (hV'.mem_regularPart_iff.2 fun i' h => hne i' h.symm) i rfl
  choose π hπ using hsame
  have hπbij : Function.Bijective π := by
    refine ⟨fun i i' h => Fin.succ_injective _ (hV.injective_centre ?_), fun i' => ?_⟩
    · simp only [← hπ, h]
    · by_contra hne
      push Not at hne
      refine hV'.mem_regularPart_iff.1 (hV.mem_regularPart_iff.2 fun i h => hne i ?_) i' rfl
      exact Fin.succ_injective _ (hV'.injective_centre ((hπ i).trans h.symm))
  rw [hp, hp', Multiset.map_map, Multiset.map_map,
    ← Multiset.map_univ_val_equiv (Equiv.ofBijective π hπbij), Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  obtain ⟨j, hj, hj0⟩ := (V i.succ).exists_isTubeChart
  obtain ⟨j', hj', hj0'⟩ := (V' (π i).succ).exists_isTubeChart
  exact hj.multiplicity_eq hj' (by rw [hj0, hj0', hπ])

/-- The group of a fibration is that of the symbol `I`. -/
def HasGroup (I : SeifertSymbol) (G : Type u) [Group G] : Prop :=
  ∃ (r : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ),
    I.pairs = Finset.univ.val.map (fun i => (α i, β i)) ∧
      Nonempty (SeifertGroup I.orientableBase I.genus α β I.b ≃* G)

/-- The group of a symbol passes along an isomorphism. -/
theorem HasGroup.congr {I : SeifertSymbol} {G : Type u} [Group G] {H : Type v} [Group H]
    (h : HasGroup I G) (e : G ≃* H) : HasGroup I H := by
  obtain ⟨r, α, β, hp, ⟨f⟩⟩ := h
  exact ⟨r, α, β, hp, ⟨f.trans e⟩⟩

/-- With positive characteristic the base is the sphere with a spherical triple. -/
theorem exists_triple_of_baseChar_pos {I : SeifertSymbol} (hI : I.IsNormalised)
    (hX : ¬ I.IsExceptional) (hg : I.orientableBase = false → I.genus ≠ 0)
    (hpos : 0 < baseChar I) :
    I.orientableBase = true ∧ I.genus = 0 ∧
      ∃ n, (n = 3 ∨ n = 4 ∨ n = 5) ∧ I.pairs.map Prod.fst = {2, 3, n} := by
  rcases baseChar_cases hI hX hg with h | ⟨ho, hg', hp⟩ | ⟨ho, hg', hp⟩
  · exact absurd hpos h.le.not_gt
  · simp [baseChar, ho, hg', hp] at hpos
  · simp only [rigidTriples, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h
    · exact ⟨ho, hg', 3, Or.inl rfl, h⟩
    · exact ⟨ho, hg', 4, Or.inr (Or.inl rfl), h⟩
    · exact ⟨ho, hg', 5, Or.inr (Or.inr rfl), h⟩
    all_goals
      rw [baseChar_of_triple ho hg' h] at hpos
      norm_num at hpos

/-- The centre of the group over a spherical triple has the index of the orbifold group. -/
theorem index_center_mul {α : Fin 3 → ℕ} {β : Fin 3 → ℤ} {b : ℤ} {n : ℕ}
    (hn : n = 3 ∨ n = 4 ∨ n = 5) (hα : Finset.univ.val.map α = {2, 3, n}) :
    (Subgroup.center (SeifertGroup true 0 α β b)).index * (6 - n) = 12 * n := by
  obtain ⟨-, hcard, hc⟩ := sphericalTriangle_facts hn hα
  have h : Subgroup.center (SeifertGroup true 0 α β b) = (toOrbifold true 0 α β b).ker := by
    refine le_antisymm (fun z hz => hc _ (Subgroup.mem_center_iff.2 fun q => ?_)) ?_
    · obtain ⟨p, rfl⟩ := toOrbifold_surjective (β := β) (b := b) q
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz]
    · rw [ker_toOrbifold, Subgroup.zpowers_le]
      exact fibre_mem_center
  rw [h, Subgroup.index_ker, MonoidHom.range_eq_top.2 toOrbifold_surjective, Subgroup.card_top,
    hcard]

/-- **What a group over a spherical triple says of a second symbol.** -/
theorem triple_and_abs_eq_of_hasGroup {G : Type u} [Group G] {I J : SeifertSymbol}
    (hI : I.IsNormalised) (hJ : J.IsNormalised) (hXJ : ¬ J.IsExceptional)
    (hgJ : J.orientableBase = false → J.genus ≠ 0) {n : ℕ} (hn : n = 3 ∨ n = 4 ∨ n = 5)
    (hIn : I.pairs.map Prod.fst = {2, 3, n}) (hεI : I.orientableBase = true) (hgI : I.genus = 0)
    (h : HasGroup I G) (h' : HasGroup J G) :
    J.orientableBase = true ∧ J.genus = 0 ∧ J.pairs.map Prod.fst = {2, 3, n} ∧
      |symbolEuler I| = |symbolEuler J| := by
  obtain ⟨r, α, β, hp, ⟨e⟩⟩ := h
  obtain rfl : r = 3 := by simpa [hp] using congrArg Multiset.card hIn
  rw [hεI, hgI] at e
  obtain ⟨r', α', β', hp', ⟨e'⟩⟩ := h'
  have hfin : Finite (SeifertGroup J.orientableBase J.genus α' β' J.b) :=
    have := (finite_and_exists_conjugate_of_symbol hI hn hIn hp).1
    Finite.of_equiv _ (e.trans e'.symm).toEquiv
  have hpos : 0 < baseChar J := by
    by_contra hle
    have := infinite_orbifoldGroup_of_symbol hJ hXJ hgJ hp' (not_lt.1 hle)
    exact not_finite_iff_infinite.2 this
      (Finite.of_surjective _ (toOrbifold_surjective (β := β') (b := J.b)))
  obtain ⟨hεJ, hgJ', m, hm, hJm⟩ := exists_triple_of_baseChar_pos hJ hXJ hgJ hpos
  obtain rfl : r' = 3 := by simpa [hp'] using congrArg Multiset.card hJm
  rw [hεJ, hgJ'] at e'
  have hα : Finset.univ.val.map α = {2, 3, n} := by
    rw [← hIn, hp, Multiset.map_map]
    rfl
  have hα' : Finset.univ.val.map α' = {2, 3, m} := by
    rw [← hJm, hp', Multiset.map_map]
    rfl
  have hidx : (Subgroup.center (SeifertGroup true 0 α β I.b)).index =
      (Subgroup.center (SeifertGroup true 0 α' β' J.b)).index := by
    have := Subgroup.index_map_equiv (Subgroup.center (SeifertGroup true 0 α β I.b))
      (e.trans e'.symm)
    rw [← this]
    congr 1
    ext z
    simp only [Subgroup.mem_map, Subgroup.mem_center_iff, MonoidHom.coe_coe]
    refine ⟨?_, fun h => ⟨(e.trans e'.symm).symm z, fun g => (e.trans e'.symm).injective
      (by simpa using h _), MulEquiv.apply_symm_apply _ z⟩⟩
    rintro ⟨y, hy, rfl⟩ g
    exact (e.trans e'.symm).symm.injective (by simpa using hy _)
  have h₁ := index_center_mul (β := β) (b := I.b) hn hα
  have h₂ := index_center_mul (β := β') (b := J.b) hm hα'
  obtain rfl : m = n := by
    rw [hidx] at h₁
    rcases hn with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl <;> omega
  exact ⟨hεJ, hgJ', hJm,
    abs_symbolEuler_eq_of_mulEquiv hI hJ hn hIn hJm hp hp' (e.trans e'.symm)⟩

end

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']

/-- **Fibrations over spherical triples**: positively homeomorphic manifolds have the same
invariants, once the groups are those of the symbols. -/
theorem eq_of_spherical_of_mulEquiv {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) M'} {S : SeifertFibration M} {S' : SeifertFibration M'}
    {I I' : SeifertSymbol} (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hX : ¬ I.IsExceptional) (hI' : I'.IsNormalised) (hS' : S'.HasInvariants o' I')
    (hX' : ¬ I'.IsExceptional) (hpos : 0 < baseChar I) {f : M ≃ₜ M'}
    (hf : o.HomeomorphPreserves o' f)
    (hM : ∀ (p : Manifold.Orientation (𝓡 3) M) (J : SeifertSymbol), J.IsNormalised →
      S.HasInvariants p J → ∃ x : M, HasGroup J (FundamentalGroup M x))
    (hM' : ∃ x' : M', HasGroup I' (FundamentalGroup M' x')) : I = I' := by
  obtain ⟨hε, hg, n, hn, hIn⟩ := exists_triple_of_baseChar_pos hI hX
    (genus_ne_zero_of_hasInvariants hS) hpos
  obtain ⟨x, hxI⟩ := hM o I hI hS
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M'
  have : PathConnectedSpace M' := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hchiral : ∀ k : M ≃ₜ M, ¬ o.HomeomorphPreserves (-o) k := by
    obtain ⟨r, α, β, hp, ⟨e⟩⟩ := hxI
    obtain rfl : r = 3 := by simpa [hp] using congrArg Multiset.card hIn
    rw [hε, hg] at e
    obtain ⟨hfin, g, hg3, hconj⟩ := finite_and_exists_conjugate_of_symbol hI hn hIn hp
    have : Finite (FundamentalGroup M x) := Finite.of_equiv _ e.toEquiv
    refine not_homeomorphPreserves_neg_of_conjugate o x ⟨e g, by rw [e.orderOf_eq, hg3],
      fun g' hg' => ?_⟩
    obtain ⟨c, i, hc⟩ := hconj (e.symm g') (by rw [e.symm.orderOf_eq, hg'])
    refine ⟨e c, i, ?_⟩
    simpa using congrArg e hc
  obtain ⟨J, ⟨hJ, hSJ⟩, -⟩ := S.existsUnique_normalised (-o)
  obtain ⟨hεJ, hgJ, hJn⟩ := map_fst_eq_of_hasInvariants hS hSJ
  obtain ⟨xJ, hxJ⟩ := hM (-o) J hJ hSJ
  have hXJ : ¬ J.IsExceptional := by
    refine not_isExceptional_of_triple (hεJ.symm.trans hε) ?_ ?_
    · rw [← Multiset.card_map Prod.fst, ← hJn, hIn]; rfl
    · rw [← hJn, hIn]
      rcases hn with rfl | rfl | rfl <;> simp
  obtain ⟨-, -, -, hJe⟩ := triple_and_abs_eq_of_hasGroup hI hJ hXJ
    (genus_ne_zero_of_hasInvariants hSJ) hn hIn hε hg hxI
    (hxJ.congr (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected xJ x))
  obtain ⟨x', hx'⟩ := hM'
  obtain ⟨ef⟩ := FundamentalGroup.nonempty_mulEquiv_apply_homeomorph f x
  obtain ⟨hε', hg', hIn', hI'e⟩ := triple_and_abs_eq_of_hasGroup hI hI' hX'
    (genus_ne_zero_of_hasInvariants hS') hn hIn hε hg hxI
    ((hx'.congr (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x' (f x))).congr
      ef.symm)
  have hJI : J ≠ I := by
    rintro rfl
    obtain ⟨k, hk, -⟩ := hS.exists_homeomorph hSJ
    exact hchiral k hk
  have hJneg : symbolEuler J = -symbolEuler I := by
    refine ((abs_eq_abs.1 hJe.symm).resolve_left fun e => hJI ?_)
    exact eq_of_symbolEuler_eq hJ hI hn (hJn ▸ hIn) hIn hεJ.symm hgJ.symm e
  rcases abs_eq_abs.1 hI'e.symm with e | e
  · exact (eq_of_symbolEuler_eq hI' hI hn hIn' hIn (hε'.trans hε.symm) (hg'.trans hg.symm) e).symm
  · obtain rfl : I' = J := eq_of_symbolEuler_eq hI' hJ hn hIn' (hJn ▸ hIn)
      (hε'.trans (hε.symm.trans hεJ)) (hg'.trans (hg.symm.trans hgJ)) (e.trans hJneg.symm)
    obtain ⟨k, hk, -⟩ := hSJ.exists_homeomorph hS'
    have hint : ∀ y : M, (𝓡 3).IsInteriorPoint y := fun _ => BoundarylessManifold.isInteriorPoint
    exact absurd (hf.trans_of_isInteriorPoint
      (hk.symm_of_isInteriorPoint fun _ _ => hint _)
      fun _ _ => BoundarylessManifold.isInteriorPoint) (hchiral _)

end NormalSurfaces.SeifertClass
