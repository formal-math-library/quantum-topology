/-
From the fundamental group of a model to the images of small balls.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AtoroidalGroup
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.CompactLoops
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.Compactness.Compact

/-!
# Images of small balls

In a collapse only large open pieces of a model `X` map into the manifold, not `X` itself.  If
`π₁(X)` has an abelian subgroup of finite index, then, since the loops of a compact set generate
finitely and each loop null-homotopic in `X` is so in one large piece, a single piece already
makes their image virtually abelian in every space to which it maps
(`LocalModels.exists_virtuallyAbelian_of_exhaustion`), and cyclic when the target group is
torsion-free without `ℤ²` (`LocalModels.exists_isCyclic_of_exhaustion`).
-/

open Set Topology Filter TopologicalSpace

namespace LocalModels

/-- The preimage of a subgroup of finite index has finite index. -/
theorem finiteIndex_comap {F H : Type*} [Group F] [Group H] (ψ : F →* H) (A : Subgroup H)
    [A.FiniteIndex] : (A.comap ψ).FiniteIndex :=
  ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := A)
    (Subgroup.index_eq_zero_of_relIndex_eq_zero (A.index_comap ψ ▸ h))⟩

/-- Homomorphisms on a finitely generated group that eventually kill each element of the kernel of
`ψ` eventually make commute the elements that `ψ` sends into a given abelian subgroup of finite
index. -/
theorem eventually_commute {ι : Type*} {l : Filter ι} {F H : Type*} [Group F] [Group H]
    [Group.FG F] {G : ι → Type*} [∀ i, Group (G i)] (φ : ∀ i, F →* G i) (ψ : F →* H)
    (hker : ∀ x, ψ x = 1 → ∀ᶠ i in l, φ i x = 1) (A : Subgroup H) [A.FiniteIndex]
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) :
    ∀ᶠ i in l, ∀ x ∈ A.comap ψ, ∀ y ∈ A.comap ψ, φ i x * φ i y = φ i y * φ i x := by
  have := finiteIndex_comap ψ A
  have : Group.FG (A.comap ψ) := Subgroup.fg_of_index_ne_zero _
  obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).1 ((Group.fg_iff_subgroup_fg (A.comap ψ)).1 this)
  have key : ∀ᶠ i in l, ∀ p ∈ S ×ˢ S, φ i (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) = 1 := by
    refine (hfin.prod hfin).eventually_all.2 fun p hp => hker _ ?_
    have h1 : ψ p.1 ∈ A := (hS ▸ Subgroup.subset_closure hp.1 :)
    have h2 : ψ p.2 ∈ A := (hS ▸ Subgroup.subset_closure hp.2 :)
    simp only [map_mul, map_inv]
    rw [hA _ h1 _ h2]
    group
  filter_upwards [key] with i hi
  have hgen : ∀ s ∈ S, ∀ t ∈ S, φ i s * φ i t = φ i t * φ i s := fun s hs t ht => by
    have := hi (s, t) ⟨hs, ht⟩
    simp only [map_mul, map_inv, mul_inv_eq_one] at this
    rwa [mul_inv_eq_iff_eq_mul] at this
  intro x hx y hy
  have hx' : x ∈ Subgroup.closure S := hS ▸ hx
  have hy' : y ∈ Subgroup.closure S := hS ▸ hy
  have hle : Subgroup.closure S ≤ (Subgroup.centralizer (φ i '' S)).comap (φ i) := by
    refine (Subgroup.closure_le _).2 fun s hs => ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hgen s hs t ht).symm
  have hxc : ∀ t ∈ S, φ i t * φ i x = φ i x * φ i t := fun t ht => hle hx' _ ⟨t, ht, rfl⟩
  have hle' : Subgroup.closure S ≤ (Subgroup.centralizer {φ i x}).comap (φ i) := by
    refine (Subgroup.closure_le _).2 fun s hs => Subgroup.mem_centralizer_singleton_iff.2 ?_
    exact hxc s hs
  exact (Subgroup.mem_centralizer_singleton_iff.1 (hle' hy')).symm

variable {X : Type*} [MetricSpace X]

/-- The inclusion of a smaller open set into a larger one. -/
def opensMap {U V : Opens X} (h : U ≤ V) : C(U, V) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- **Virtually abelian images.** If the fundamental group of `X` has an abelian subgroup of
finite index and the open sets `U n` exhaust `X`, then for large `n` every map of `U n` into a
space sends the loops in a given compact subset of `U 0` into a finitely generated subgroup that
has an abelian subgroup of finite index. -/
theorem exists_virtuallyAbelian_of_exhaustion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U : ℕ → Opens X} (hmono : Monotone U) (hcov : ∀ y, ∃ n, y ∈ U n)
    (hU0 : IsPathConnected (U 0 : Set X)) {K : Set (U 0)} (hK : IsCompact K) (x : U 0)
    (A : Subgroup (FundamentalGroup X x)) [A.FiniteIndex]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    ∀ᶠ n in atTop, ∀ {M : Type*} [TopologicalSpace M] (f : C(U n, M)),
      ∃ F : Subgroup (FundamentalGroup M (f (opensMap (hmono (Nat.zero_le n)) x))), F.FG ∧
        (∀ γ : Path x x, range γ ⊆ K → FundamentalGroup.map (f.comp (opensMap (hmono (Nat.zero_le n))))
          x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∈ F) ∧
        ∃ B : Subgroup F, B.FiniteIndex ∧ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
  have : LocallyPathConnectedSpace (U 0) := ChartedSpace.locallyPathConnectedSpace E (U 0)
  have : PathConnectedSpace (U 0) := isPathConnected_iff_pathConnectedSpace.1 hU0
  obtain ⟨F, hF, hFK⟩ := exists_fg_subgroup_of_isCompact
    (ChartedSpace.semilocallySimplyConnected E (U 0)) hK x
  have : Group.FG F := (Group.fg_iff_subgroup_fg F).2 hF
  let i0 : C(U 0, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ψ : F →* FundamentalGroup X x := (FundamentalGroup.map i0 x).comp F.subtype
  let φ : ∀ n : ℕ, F →* FundamentalGroup (U n) (opensMap (hmono (Nat.zero_le n)) x) := fun n =>
    (FundamentalGroup.map (opensMap (hmono (Nat.zero_le n))) x).comp F.subtype
  have hker : ∀ g : F, ψ g = 1 → ∀ᶠ n in atTop, φ n g = 1 := by
    rintro ⟨g, hg⟩ h
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    obtain ⟨H⟩ : (γ.map i0.continuous).Homotopic (Path.refl (x : X)) :=
      Path.Homotopic.Quotient.eq.1 h
    obtain ⟨m, hm⟩ := (isCompact_range H.continuous).elim_directed_cover (fun n => (U n : Set X))
      (fun n => (U n).isOpen) (fun y _ => mem_iUnion.2 (hcov y))
      (Monotone.directed_le fun a b hab => hmono hab)
    filter_upwards [eventually_ge_atTop m] with n hn
    refine Path.Homotopic.Quotient.eq.2 ⟨
      { toFun := fun p => ⟨H p, hmono hn (hm (mem_range_self p))⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun s => Subtype.ext (H.apply_zero s)
        map_one_left := fun s => Subtype.ext (H.apply_one s)
        prop' := fun t s hs => Subtype.ext (H.eq_fst t hs) }⟩
  have := finiteIndex_comap ψ A
  filter_upwards [eventually_commute φ ψ hker A hA] with n hn M _ f
  let Φ := (FundamentalGroup.map f _).comp (φ n)
  refine ⟨Φ.range, ?_, fun γ hγ => ⟨⟨_, hFK γ hγ⟩, ?_⟩, (A.comap ψ).map Φ.rangeRestrict,
    ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := A.comap ψ) ?_⟩, ?_⟩
  · exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective Φ.rangeRestrict_surjective)
  · obtain ⟨⟩ := γ
    rfl
  · exact zero_dvd_iff.1 ((dvd_of_eq h.symm).trans
      ((A.comap ψ).index_map_dvd Φ.rangeRestrict_surjective))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine Subtype.ext ?_
    simp only [MonoidHom.coe_rangeRestrict, Φ, MonoidHom.comp_apply, ← map_mul]
    rw [map_mul (φ n), map_mul (φ n), hn a ha b hb]

/-- **Cyclic images.** In the situation of `exists_virtuallyAbelian_of_exhaustion`, if the target
group is torsion-free without `ℤ²`, the loops of the compact set go into a cyclic subgroup. -/
theorem exists_isCyclic_of_exhaustion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U : ℕ → Opens X} (hmono : Monotone U) (hcov : ∀ y, ∃ n, y ∈ U n)
    (hU0 : IsPathConnected (U 0 : Set X)) {K : Set (U 0)} (hK : IsCompact K) (x : U 0)
    (A : Subgroup (FundamentalGroup X x)) [A.FiniteIndex]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    ∀ᶠ n in atTop, ∀ {M : Type*} [TopologicalSpace M] (f : C(U n, M)),
      (∀ g : FundamentalGroup M (f (opensMap (hmono (Nat.zero_le n)) x)),
        IsOfFinOrder g → g = 1) →
      (∀ e : Multiplicative (ℤ × ℤ) →* FundamentalGroup M (f (opensMap (hmono (Nat.zero_le n)) x)),
        ¬ Function.Injective e) →
      ∃ F : Subgroup (FundamentalGroup M (f (opensMap (hmono (Nat.zero_le n)) x))), IsCyclic F ∧
        ∀ γ : Path x x, range γ ⊆ K → FundamentalGroup.map (f.comp (opensMap (hmono (Nat.zero_le n))))
          x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∈ F := by
  filter_upwards [exists_virtuallyAbelian_of_exhaustion E hmono hcov hU0 hK x A hA]
    with n hn M _ f htf hno
  obtain ⟨F, hF, hFK, B, hB, hBc⟩ := hn f
  have : Group.FG F := (Group.fg_iff_subgroup_fg F).2 hF
  have : IsMulCommutative B := ⟨⟨fun a b => Subtype.ext (hBc a a.2 b b.2)⟩⟩
  exact ⟨F, Geometrisation.isCyclic_of_virtuallyAbelian
    (Geometrisation.subgroup_htf htf F) (fun e he => hno (F.subtype.comp e)
      (F.subtype_injective.comp he)) B, hFK⟩

end LocalModels
