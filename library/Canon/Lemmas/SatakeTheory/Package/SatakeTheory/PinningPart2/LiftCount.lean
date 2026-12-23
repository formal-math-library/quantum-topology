import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FinalClause

/-!
# The classes take the values of the centraliser on the lowest vectors

Let the classes of all degrees take, on the lowest vector of an irreducible representation, values
spanning at least as many dimensions as it has weights. They act there by the algebra of the
centraliser of the principal nilpotent, whose orbit of a vector is not larger, so a vector of the
centraliser of degree `a` takes the value of a class of degree `a`. If the classes also surject
onto the values on finitely many such vectors together, every vector of the centraliser of degree
`a` is the action of a class.

## Main results

* `SatakeTheory.ClassAction.exists_apply_eq_of_count`: one vector.
* `SatakeTheory.ClassAction.exists_act_eq_differential_of_count`: the vector is a class.
-/

noncomputable section

open CategoryTheory HopfAlgebra Module RootPairing WithConv

open scoped TensorProduct

universe u v w

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance 50] LieAlgebra.toModule

/-- Submodules of independent ones, inside one of dimension at most their sum, contain its vectors
of each part. -/
theorem mem_of_count {K : Type u} [Field K] {M₀ : Type w} [AddCommGroup M₀] [Module K M₀]
    [FiniteDimensional K M₀] (E : ℕ → Submodule K M₀) (hE : iSupIndep E)
    (U : ℕ → Submodule K M₀) (hUE : ∀ c, U c ≤ E c) (M : Submodule K M₀) (hUM : ∀ c, U c ≤ M)
    (s₀ : Finset ℕ) (hrank : finrank K M ≤ ∑ c ∈ s₀, finrank K (U c)) {a : ℕ} {x : M₀}
    (hxM : x ∈ M) (hxE : x ∈ E a) : x ∈ U a := by
  classical
  let s := insert a s₀
  have hind := iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _ |>.1
    (hE.comp (f := fun c : s => (c : ℕ)) Subtype.val_injective) Finset.univ
  let Φ : (∀ c : s, U c) →ₗ[K] M :=
    LinearMap.lsum K (fun c : s => U c) K fun c => Submodule.inclusion (hUM c)
  have hΦ : ∀ f, (Φ f : M₀) = ∑ c : s, (f c : M₀) := fun f => by simp [Φ]
  have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun f hf =>
    funext fun c => Subtype.ext (hind (fun c => (f c : M₀)) (fun c _ => hUE c (f c).2)
      (by rw [← hΦ, LinearMap.mem_ker.1 hf]; rfl) c (Finset.mem_univ c)))
  have hrank' : finrank K M ≤ finrank K (∀ c : s, U c) := by
    rw [finrank_pi_fintype, Finset.sum_coe_sort s (fun c => finrank K (U c))]
    exact hrank.trans (Finset.sum_le_sum_of_subset (Finset.subset_insert _ _))
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hrank')).1 hinj ⟨x, hxM⟩
  have hsum : ∑ c : s, (f c : M₀) = x := by rw [← hΦ, hf]
  have hzero := hind (fun c => (f c : M₀) - if (c : ℕ) = a then x else 0)
    (fun c _ => Submodule.sub_mem _ (hUE c (f c).2) (by
      show (if (c : ℕ) = a then _ else _) ∈ E c
      split_ifs with hca
      · exact hca ▸ hxE
      · exact Submodule.zero_mem _))
    (by
      rw [Finset.sum_sub_distrib, hsum,
        Finset.sum_eq_single (⟨a, Finset.mem_insert_self a s₀⟩ : s)
          (fun c _ hc => if_neg fun e => hc (Subtype.ext e)) (by simp), if_pos rfl, sub_self])
    ⟨a, Finset.mem_insert_self a s₀⟩ (Finset.mem_univ _)
  rw [if_pos rfl, sub_eq_zero] at hzero
  have hmem := (f ⟨a, Finset.mem_insert_self a s₀⟩).2
  rwa [hzero] at hmem

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {ι : Type u} [Fintype ι]
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base} {P : Pinning k H X}
  {A : TopFamily.{u, v} P b} {L : ℕ → ℕ → Type w} [∀ a n, AddCommGroup (L a n)]
  [∀ a n, Module k (L a n)] (D : ClassAction A L)

/-- The values of the classes of degree `a` on a vector. -/
def ClassAction.values (a : ℕ) {V : FDComod k H} (v : V) : Submodule k V :=
  Submodule.span k {x | ∃ y ∈ D.C a, ∃ T, D.act a y T ∧ T V v = x}

variable (hsmul : ∀ {a} (c : k) {x T}, x ∈ D.C a → D.act a x T →
  D.act a (c • x) fun V => c • T V)

include hsmul

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] in
/-- The values form a subspace already. -/
theorem ClassAction.exists_of_mem_values {a : ℕ} {V : FDComod k H} {v x : V}
    (hx : x ∈ D.values a v) : ∃ y ∈ D.C a, ∃ T, D.act a y T ∧ T V v = x := by
  obtain ⟨T, hT⟩ := D.exists_act a 0 (zero_mem _)
  have h0 : D.act a 0 fun _ => 0 := by simpa using D.act_sub hT hT
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, zero_mem _, _, h0, rfl⟩
  | add p q _ _ hp hq =>
    obtain ⟨y, hy, T, hT, rfl⟩ := hp
    obtain ⟨y', hy', T', hT', rfl⟩ := hq
    exact ⟨y - (0 - y'), sub_mem hy (sub_mem (zero_mem _) hy'), _,
      D.act_sub hT (D.act_sub h0 hT'), by simp⟩
  | smul c p _ hp =>
    obtain ⟨y, hy, T, hT, rfl⟩ := hp
    exact ⟨c • y, Submodule.smul_mem _ c hy, _, hsmul c hy hT, rfl⟩

/-- **Enough classes take the value of a vector of the centraliser.** -/
theorem ClassAction.exists_apply_eq_of_count (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) {V : FDComod k H} [Simple V] {χ : X} {v : V}
    (hv : v ∈ FDComod.weightSpace P.torus V χ)
    (hcount : ∃ s : Finset ℕ, Nat.card {ψ : X // FDComod.weightSpace P.torus V ψ ≠ ⊥} ≤
      ∑ c ∈ s, finrank k (D.values c v))
    {a : ℕ} {ξ : PointDerivation k H} (hξ : ξ ∈ principalCentralizer P)
    (hdeg : ξ ∈ rhoEigenspace P.torus (twoRhoCheckMap k b) (a : k)) :
    ∃ y ∈ D.C a, ∃ T, D.act a y T ∧ T V v = PointDerivation.differential V ξ v := by
  classical
  refine D.exists_of_mem_values hsmul ?_
  by_cases hv0 : v = 0
  · rw [hv0, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨s₀, hs₀⟩ := hcount
  set t := twoRhoCheckMap k b
  let E : ℕ → Submodule k V := fun c =>
    Module.End.eigenspace (V.lieAction (torusLie P.torus t) : End k V) (t χ + (c : k))
  have hE : iSupIndep E := (Module.End.eigenspaces_iSupIndep _).comp
    fun i j e => Nat.cast_injective (add_left_cancel e)
  let M := (Algebra.adjoin k ((principalCentralizer P).map
    (PointDerivation.differential V).toLinearMap : Set (End k V))).toSubmodule.map
      (LinearMap.applyₗ v)
  have hUE : ∀ c, D.values c v ≤ E c := fun c => Submodule.span_le.2 (by
    rintro _ ⟨y, hy, T, hT, rfl⟩
    refine Module.End.mem_eigenspace_iff.2 ?_
    have h := LinearMap.congr_fun (D.degree hy hT V) v
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
      FDComod.differential_eq_lieAction, V.lieAction_torusLie_of_mem hv, map_smul,
      sub_eq_iff_eq_add] at h
    rw [h, ← add_smul, add_comm])
  have hUM : ∀ c, D.values c v ≤ M := fun c => Submodule.span_le.2 (by
    rintro _ ⟨y, hy, T, hT, rfl⟩
    obtain ⟨u, hu, -, -, h⟩ := exists_mem_adjoin_principalCentralizer_act_eq hH hR c T
      (fun f => D.natural hy hT f) (D.degree hy hT) (D.commute hy hT) χ
    refine ⟨FDComod.act u.ofConv V, ?_, ?_⟩
    · have hu' : V.toRightComodule.convAction u ∈
          (centralizerAlgebra P).map V.toRightComodule.convAction :=
        Subalgebra.mem_map.2 ⟨u, hu, rfl⟩
      rw [AlgHom.map_adjoin, ← Set.image_comp] at hu'
      exact hu'
    · rw [h V χ ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩) (by simp)]
      rfl)
  have hξE : PointDerivation.differential V ξ v ∈ E a := Module.End.mem_eigenspace_iff.2
    (TriangularFrame.lieAction_torusLie_apply V t (Module.End.mem_eigenspace_iff.1 hdeg) hv)
  exact mem_of_count E hE (fun c => D.values c v) hUE M hUM s₀
    ((finrank_map_adjoin_principalCentralizer_le hH hR V v).trans hs₀)
    ⟨PointDerivation.differential V ξ, Algebra.subset_adjoin ⟨ξ, hξ, rfl⟩, rfl⟩ hξE

/-- **If on each lowest vector the classes take enough values and the values on finitely many
vectors are independent, every vector of the centraliser of degree `a` is a class.** -/
theorem ClassAction.exists_act_eq_differential_of_count (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) (hsimple : ∀ q n, Simple (A.obj q n))
    (hcount : ∀ q n, ∃ s : Finset ℕ,
      Nat.card {ψ : X // FDComod.weightSpace P.torus (A.obj q n) ψ ≠ ⊥} ≤
        ∑ c ∈ s, finrank k (D.values c (A.vec q n)))
    {a : ℕ}
    (hsplit : ∀ (Q : Finset A.Idx) (n : ℕ) (y : A.Idx → ∀ m, L a m), (∀ q, y q ∈ D.C a) →
      ∃ z ∈ D.C a, ∀ q ∈ Q, ∀ T T', D.act a z T → D.act a (y q) T' →
        T (A.obj q n) (A.vec q n) = T' (A.obj q n) (A.vec q n))
    {ξ : PointDerivation k H} (hξ : ξ ∈ principalCentralizer P)
    (hdeg : ξ ∈ rhoEigenspace P.torus (twoRhoCheckMap k b) (a : k)) :
    ∃ x ∈ D.C a, ∃ T, D.act a x T ∧ ∀ V, T V = PointDerivation.differential V ξ :=
  D.exists_act_eq_differential hH hR hξ fun Q n => by
    choose y hy T hT hyT using fun q =>
      have := hsimple q n
      D.exists_apply_eq_of_count hsmul hH hR (A.vec_mem q n) (hcount q n) hξ hdeg
    obtain ⟨z, hz, hzy⟩ := hsplit Q n y hy
    obtain ⟨Tz, hTz⟩ := D.exists_act a z hz
    exact ⟨z, hz, Tz, hTz, fun q hq => (hzy q hq Tz (T q) hTz (hT q)).trans (hyT q)⟩

end SatakePackage.SatakeTheory

end
