/-
The transfer of singular chains along the quotient by a finite group.
-/
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Duality.DirectedUnion
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Data.Fintype.Card

/-!
# Chains on a quotient by a finite group

Let a finite group `G` act on a space `Y` by homeomorphisms and let `q : Y → X` be a map constant
on the orbits.  The sum over the group of the translates of a chain, `transferSum G`, is the
operator behind the transfer: its image under `q` is `|G|` times the image of the chain.

`LiftsCycles G q V` says that every cycle carried by `V` is, up to a non-zero integer multiple,
homologous in `V` to the image of a cycle of the preimage, and `DetectsBoundaries G q V` that a
cycle of the preimage whose image bounds in `V` has, up to a non-zero integer multiple, a sum of
translates which bounds in the preimage.  Together they say that the rational homology of `V` is
the invariant part of that of its preimage.

## Main results

* `DetectsBoundaries.union`, `LiftsCycles.union`: the Mayer–Vietoris step for two open sets;
* `LiftsCycles.sUnion`, `DetectsBoundaries.sUnion`: directed unions of open sets.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable (G : Type*) [Group G] [Fintype G] {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
  [MulAction G Y] [ContinuousConstSMul G Y]

/-- The boundary out of the chains of degree `k + 1`, with values in the chains of degree `k`. -/
def succBoundary (X : Type u) [TopologicalSpace X] (k : ℕ) :
    singularChain X (k + 1) →ₗ[ℤ] singularChain X k :=
  singularChainBoundary X (k + 1)

/-- The translation of a space by a group element, as a continuous map. -/
abbrev translateMap (g : G) : C(Y, Y) := ⟨(g • ·), continuous_const_smul g⟩

/-- The sum over the group of the translates of a singular chain. -/
def transferSum (n : ℕ) : singularChain Y n →ₗ[ℤ] singularChain Y n :=
  ∑ g : G, singularChainPush n (translateMap G g)

/-- The sum of translates, evaluated on a chain. -/
theorem transferSum_apply (n : ℕ) (c : singularChain Y n) :
    transferSum G n c = ∑ g : G, singularChainPush n (translateMap G g) c :=
  LinearMap.sum_apply _ _ _

/-- The boundary commutes with the sum of translates. -/
theorem singularChainBoundary_transferSum (n : ℕ) (c : singularChain Y n) :
    singularChainBoundary Y n (transferSum G n c) =
      transferSum G (n - 1) (singularChainBoundary Y n c) := by
  simp only [transferSum_apply, map_sum, singularChainBoundary_singularChainPush]

/-- Summing the translates twice multiplies the sum by the order of the group. -/
theorem transferSum_transferSum (n : ℕ) (c : singularChain Y n) :
    transferSum G n (transferSum G n c) = (Fintype.card G : ℤ) • transferSum G n c := by
  have h : ∀ g : G, singularChainPush n (translateMap G g) (transferSum G n c) =
      transferSum G n c := fun g => by
    simp only [transferSum_apply, map_sum, ← singularChainPush_comp]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => ?_
    congr 2
    ext y
    exact (mul_smul g k y).symm
  rw [transferSum_apply, Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ,
    natCast_zsmul]

omit [Fintype G] in
variable {G} in
/-- The image of a translate of a chain is the image of the chain. -/
theorem singularChainPush_translateMap {q : C(Y, X)} (hq : ∀ (g : G) y, q (g • y) = q y) (g : G)
    (n : ℕ) (c : singularChain Y n) :
    singularChainPush n q (singularChainPush n (translateMap G g) c) = singularChainPush n q c := by
  rw [← singularChainPush_comp]
  congr 2
  exact ContinuousMap.ext (hq g)

/-- The image of the sum of translates is the order of the group times the image. -/
theorem singularChainPush_transferSum {q : C(Y, X)} (hq : ∀ (g : G) y, q (g • y) = q y) (n : ℕ)
    (c : singularChain Y n) :
    singularChainPush n q (transferSum G n c) =
      (Fintype.card G : ℤ) • singularChainPush n q c := by
  simp only [transferSum_apply, map_sum, singularChainPush_translateMap hq, Finset.sum_const,
    Finset.card_univ, natCast_zsmul]

/-- The sum of translates of a chain carried by an invariant set is carried by it. -/
theorem transferSum_mem_singularChainsIn {q : C(Y, X)} (hq : ∀ (g : G) y, q (g • y) = q y)
    {V : Set X} {n : ℕ} {c : singularChain Y n} (hc : c ∈ singularChainsIn Y (q ⁻¹' V) n) :
    transferSum G n c ∈ singularChainsIn Y (q ⁻¹' V) n := by
  rw [transferSum_apply]
  exact Submodule.sum_mem _ fun g _ =>
    singularChainPush_mem_singularChainsIn n _ (fun y hy => by
      change q (g • y) ∈ V
      rwa [hq]) hc

omit [TopologicalSpace Y] in
/-- The boundary of a boundary vanishes. -/
theorem singularChainBoundary_succBoundary (k : ℕ) (c : singularChain X (k + 1)) :
    singularChainBoundary X k (succBoundary X k c) = 0 := by
  cases k with
  | zero => rfl
  | succ m => exact singularChainBoundary_singularChainBoundary m c

omit [TopologicalSpace Y] in
/-- The boundary of a boundary vanishes. -/
theorem succBoundary_succBoundary (k : ℕ) (c : singularChain X (k + 2)) :
    succBoundary X k (succBoundary X (k + 1) c) = 0 :=
  singularChainBoundary_singularChainBoundary k c

omit [TopologicalSpace Y] in
/-- The boundary of a chain carried by a set is carried by it. -/
theorem succBoundary_mem {V : Set X} {k : ℕ} {c : singularChain X (k + 1)}
    (hc : c ∈ singularChainsIn X V (k + 1)) : succBoundary X k c ∈ singularChainsIn X V k := by
  have h := singularChainBoundary_mem_singularChainsIn (n := k + 1) hc
  exact h

/-- The boundary commutes with push forwards. -/
theorem succBoundary_singularChainPush (f : C(Y, X)) (k : ℕ) (c : singularChain Y (k + 1)) :
    succBoundary X k (singularChainPush (k + 1) f c) =
      singularChainPush k f (succBoundary Y k c) :=
  singularChainBoundary_singularChainPush (k + 1) f c

omit [TopologicalSpace X] in
/-- The boundary commutes with the sum of translates. -/
theorem succBoundary_transferSum (k : ℕ) (c : singularChain Y (k + 1)) :
    succBoundary Y k (transferSum G (k + 1) c) = transferSum G k (succBoundary Y k c) :=
  singularChainBoundary_transferSum G (k + 1) c

variable {G}

/-- Every cycle carried by `V` is, up to a non-zero integer multiple, homologous in `V` to the
image of a cycle of the preimage of `V`. -/
def LiftsCycles (q : C(Y, X)) (V : Set X) (k : ℕ) : Prop :=
  ∀ z ∈ singularChainsIn X V k, singularChainBoundary X k z = 0 →
    ∃ N : ℤ, N ≠ 0 ∧ ∃ z' ∈ singularChainsIn Y (q ⁻¹' V) k, singularChainBoundary Y k z' = 0 ∧
      ∃ r ∈ singularChainsIn X V (k + 1),
        N • z = singularChainPush k q z' + succBoundary X k r

variable (G) in
/-- A cycle of the preimage of `V` whose image bounds in `V` has, up to a non-zero integer
multiple, a sum of translates which bounds in the preimage. -/
def DetectsBoundaries (q : C(Y, X)) (V : Set X) (k : ℕ) : Prop :=
  ∀ z' ∈ singularChainsIn Y (q ⁻¹' V) k, singularChainBoundary Y k z' = 0 →
    ∀ c ∈ singularChainsIn X V (k + 1),
      succBoundary X k c = singularChainPush k q z' →
      ∃ N : ℤ, N ≠ 0 ∧ ∃ b ∈ singularChainsIn Y (q ⁻¹' V) (k + 1),
        succBoundary Y k b = N • transferSum G k z'

/-- Cycles of degree `0` lift along a map onto the set. -/
theorem liftsCycles_zero (q : C(Y, X)) {V : Set X} (hV : V ⊆ Set.range q) :
    LiftsCycles q V 0 := by
  classical
  intro z hz _
  suffices h : ∃ z' ∈ singularChainsIn Y (q ⁻¹' V) 0, singularChainPush 0 q z' = z by
    obtain ⟨z', hz', hqz⟩ := h
    exact ⟨1, one_ne_zero, z', hz', rfl, 0, Submodule.zero_mem _,
      by rw [map_zero, add_zero, one_smul, hqz]⟩
  have h : ∀ σ ∈ z.support, ∃ z' ∈ singularChainsIn Y (q ⁻¹' V) 0,
      singularChainPush 0 q z' = Finsupp.single σ (z σ) := by
    intro σ hσ
    obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have ha : a ∈ V := by
      have := (mem_singularChainsIn_iff z).1 hz _ hσ default
      rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at this
    obtain ⟨y, rfl⟩ := hV ha
    refine ⟨Finsupp.single (SingularSimplex.vertexAt y) (z (SingularSimplex.vertexAt (q y))),
      single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _, ?_⟩
    · rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
      exact ha
    · rw [singularChainPush_single]
      congr 1
  choose f hf hqf using h
  refine ⟨∑ σ : z.support, f σ σ.2, Submodule.sum_mem _ fun σ _ => hf σ σ.2, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun (σ : z.support) _ => hqf σ σ.2,
    Finset.sum_coe_sort z.support fun σ => Finsupp.single σ (z σ)]
  exact Finsupp.sum_single z

/-- **Mayer–Vietoris for the detection of boundaries.**  If the sums of translates detect
boundaries in degree `k` on two open sets and, one degree below, on their intersection, whose
cycles of degree `k + 1` lift, they detect boundaries on the union. -/
theorem DetectsBoundaries.union {q : C(Y, X)} (hq : ∀ (g : G) y, q (g • y) = q y) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) {k : ℕ} (hiU : DetectsBoundaries G q U k)
    (hiV : DetectsBoundaries G q V k)
    (hiI : ∀ j, k = j + 1 → DetectsBoundaries G q (U ∩ V) j)
    (hlI : LiftsCycles q (U ∩ V) k) : DetectsBoundaries G q (U ∪ V) k := by
  intro z' hz' hdz' c hc hdc
  set card : ℤ := (Fintype.card G : ℤ) with hcard
  have hcard0 : card ≠ 0 := Int.natCast_ne_zero.2 Fintype.card_ne_zero
  -- split the cycle and the chain that it bounds
  obtain ⟨e₁, he₁, a, ha, b, hb, hab : succBoundary Y k e₁ = z' - a - b⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union
      (hU.preimage q.continuous) (hV.preimage q.continuous) (n := k) hz'
      (by rw [hdz']; exact Submodule.zero_mem _)
  have hz'ab : a + b = z' - succBoundary Y k e₁ := by rw [hab]; abel
  have hqa : singularChainPush k q a ∈ singularChainsIn X U k :=
    singularChainPush_mem_singularChainsIn k q (fun y hy => hy) ha
  have hqb : singularChainPush k q b ∈ singularChainsIn X V k :=
    singularChainPush_mem_singularChainsIn k q (fun y hy => hy) hb
  have hd1 : succBoundary X k (c - singularChainPush (k + 1) q e₁) =
      singularChainPush k q a + singularChainPush k q b := by
    rw [map_sub, hdc, succBoundary_singularChainPush, ← map_add, hz'ab, map_sub]
  obtain ⟨e₂, he₂, cU, hcU, cV, hcV,
      hc12 : succBoundary X (k + 1) e₂ = c - singularChainPush (k + 1) q e₁ - cU - cV⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union
      hU hV (n := k + 1) (c := c - singularChainPush (k + 1) q e₁)
      (Submodule.sub_mem _ hc
        (singularChainPush_mem_singularChainsIn _ q (fun y hy => hy) he₁))
      (show succBoundary X k (c - singularChainPush (k + 1) q e₁) ∈ _ by
        rw [hd1]; exact Submodule.add_mem_sup hqa hqb)
  -- the chain of the intersection bounding the common boundary
  set e₀ := succBoundary X k cV - singularChainPush k q b with he₀
  have he₀' : e₀ = singularChainPush k q a - succBoundary X k cU := by
    have h := congrArg (succBoundary X k) hc12
    rw [succBoundary_succBoundary, map_sub, map_sub, hd1] at h
    rw [← sub_eq_zero]
    linear_combination (norm := (rw [he₀]; abel)) h
  have he₀I : e₀ ∈ singularChainsIn X (U ∩ V) k :=
    mem_singularChainsIn_inter
      (by rw [he₀']; exact Submodule.sub_mem _ hqa (succBoundary_mem hcU))
      (Submodule.sub_mem _ (succBoundary_mem hcV) hqb)
  have hde₀ : singularChainBoundary X k e₀ =
      singularChainPush (k - 1) q (singularChainBoundary Y k a) := by
    rw [he₀', map_sub, singularChainBoundary_succBoundary, sub_zero,
      singularChainBoundary_singularChainPush]
  have hdab : singularChainBoundary Y k a + singularChainBoundary Y k b = 0 := by
    rw [← map_add, hz'ab, map_sub, hdz', singularChainBoundary_succBoundary, sub_zero]
  -- the transferred boundary bounds in the preimage of the intersection
  obtain ⟨N, hN, f, hf, hdf⟩ : ∃ N : ℤ, N ≠ 0 ∧ ∃ f ∈ singularChainsIn Y (q ⁻¹' (U ∩ V)) k,
      singularChainBoundary Y k f = N • transferSum G (k - 1) (singularChainBoundary Y k a) := by
    cases k with
    | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, by simp [singularChainBoundary]⟩
    | succ j =>
      have hw : succBoundary Y j a ∈ singularChainsIn Y (q ⁻¹' (U ∩ V)) j := by
        refine mem_singularChainsIn_inter (succBoundary_mem ha) ?_
        have hdab' : succBoundary Y j a + succBoundary Y j b = 0 := hdab
        rw [eq_neg_of_add_eq_zero_left hdab']
        exact Submodule.neg_mem _ (succBoundary_mem hb)
      have hde₀' : succBoundary X j e₀ = singularChainPush j q (succBoundary Y j a) := hde₀
      obtain ⟨N, hN, f, hf, hdf⟩ := hiI j rfl (succBoundary Y j a) hw
        (singularChainBoundary_succBoundary j a) e₀ he₀I hde₀'
      exact ⟨N, hN, f, hf, hdf⟩
  -- correct it by a lifted cycle of the intersection
  have hy : (N * card) • e₀ - singularChainPush k q f ∈ singularChainsIn X (U ∩ V) k :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ he₀I)
      (singularChainPush_mem_singularChainsIn k q (fun y hy => hy) hf)
  have hdy : singularChainBoundary X k ((N * card) • e₀ - singularChainPush k q f) = 0 := by
    rw [map_sub, map_zsmul, hde₀, singularChainBoundary_singularChainPush, hdf, map_zsmul,
      singularChainPush_transferSum G hq, smul_smul, ← hcard, sub_self]
  obtain ⟨M, hM, h', hh', hdh', r, hr, hMy⟩ := hlI _ hy hdy
  have hmono : ∀ {W : Set X} {n : ℕ} {x : singularChain Y n}, U ∩ V ⊆ W →
      x ∈ singularChainsIn Y (q ⁻¹' (U ∩ V)) n → x ∈ singularChainsIn Y (q ⁻¹' W) n :=
    fun h hx => singularChainsIn_mono (Set.preimage_mono h) _ hx
  -- the two corrected cycles
  set α := (M * N) • transferSum G k a - M • f - h' with hα
  set β := (M * N) • transferSum G k b + M • f + h' with hβ
  obtain ⟨N₁, hN₁, p, hp, hdp⟩ := hiU α
    (Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (transferSum_mem_singularChainsIn G hq ha))
      (Submodule.smul_mem _ _ (hmono Set.inter_subset_left hf))) (hmono Set.inter_subset_left hh'))
    (by
      rw [hα, map_sub, map_sub, map_zsmul, map_zsmul, singularChainBoundary_transferSum, hdf,
        hdh', smul_smul, sub_self, sub_zero])
    ((M * N * card) • cU + r)
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hcU)
      (singularChainsIn_mono Set.inter_subset_left _ hr))
    (by
      have hr' : succBoundary X k r =
          M • ((N * card) • e₀ - singularChainPush k q f) - singularChainPush k q h' := by
        rw [hMy, add_sub_cancel_left]
      rw [map_add, map_zsmul, hr', he₀']
      simp only [hα, map_sub, map_zsmul, singularChainPush_transferSum G hq, ← hcard]
      module)
  obtain ⟨N₂, hN₂, p', hp', hdp'⟩ := hiV β
    (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (transferSum_mem_singularChainsIn G hq hb))
      (Submodule.smul_mem _ _ (hmono Set.inter_subset_right hf)))
      (hmono Set.inter_subset_right hh'))
    (by
      rw [hβ, map_add, map_add, map_zsmul, map_zsmul, singularChainBoundary_transferSum, hdf,
        hdh', add_zero, smul_smul, ← smul_add, ← map_add, add_comm, hdab, map_zero, smul_zero])
    ((M * N * card) • cV - r)
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ hcV)
      (singularChainsIn_mono Set.inter_subset_right _ hr))
    (by
      have hr' : succBoundary X k r =
          M • ((N * card) • e₀ - singularChainPush k q f) - singularChainPush k q h' := by
        rw [hMy, add_sub_cancel_left]
      rw [map_sub, map_zsmul, hr', he₀]
      simp only [hβ, map_add, map_zsmul, singularChainPush_transferSum G hq, ← hcard]
      module)
  refine ⟨N₁ * N₂ * (M * N * card), by simp [hN₁, hN₂, hM, hN, hcard0],
    N₂ • p + N₁ • p' + (N₁ * N₂ * (M * N * card)) • transferSum G (k + 1) e₁, ?_, ?_⟩
  · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
    · exact singularChainsIn_mono (Set.preimage_mono Set.subset_union_left) _ hp
    · exact singularChainsIn_mono (Set.preimage_mono Set.subset_union_right) _ hp'
    · exact transferSum_mem_singularChainsIn G hq (V := U ∪ V) he₁
  · have hsum : α + β = (M * N) • transferSum G k (z' - succBoundary Y k e₁) := by
      rw [← hz'ab, map_add, hα, hβ]
      module
    have key : transferSum G k α + transferSum G k β =
        (M * N * card) • (transferSum G k z' - transferSum G k (succBoundary Y k e₁)) := by
      rw [← map_add, hsum, map_zsmul, transferSum_transferSum, map_sub, smul_smul]
    simp only [map_add, map_zsmul, hdp, hdp', succBoundary_transferSum, smul_smul]
    linear_combination (norm := module) (N₁ * N₂) • key

/-- **Mayer–Vietoris for the lifting of cycles.**  If cycles of degree `k + 1` lift on two open
sets, on which the sums of translates detect boundaries in degree `k`, and cycles of degree `k`
lift on their intersection, then cycles of degree `k + 1` lift on the union. -/
theorem LiftsCycles.union {q : C(Y, X)} (hq : ∀ (g : G) y, q (g • y) = q y) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) {k : ℕ} (hlU : LiftsCycles q U (k + 1))
    (hlV : LiftsCycles q V (k + 1)) (hiU : DetectsBoundaries G q U k)
    (hiV : DetectsBoundaries G q V k) (hlI : LiftsCycles q (U ∩ V) k) :
    LiftsCycles q (U ∪ V) (k + 1) := by
  intro z hz hdz
  set card : ℤ := (Fintype.card G : ℤ) with hcard
  have hcard0 : card ≠ 0 := Int.natCast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨e, he, a, ha, b, hb, hab : succBoundary X (k + 1) e = z - a - b⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hU hV (n := k + 1) hz
      (by rw [hdz]; exact Submodule.zero_mem _)
  have hdab : succBoundary X k a + succBoundary X k b = 0 := by
    have h := congrArg (succBoundary X k) hab
    rw [succBoundary_succBoundary, map_sub, map_sub, show succBoundary X k z = 0 from hdz] at h
    linear_combination (norm := abel) h
  have hwI : succBoundary X k a ∈ singularChainsIn X (U ∩ V) k := by
    refine mem_singularChainsIn_inter (succBoundary_mem ha) ?_
    rw [eq_neg_of_add_eq_zero_left hdab]
    exact Submodule.neg_mem _ (succBoundary_mem hb)
  obtain ⟨M, hM, w', hw', hdw', r, hr, hMw⟩ :=
    hlI _ hwI (singularChainBoundary_succBoundary k a)
  -- the lifted cycle bounds on both sides
  have hr' : succBoundary X k r = M • succBoundary X k a - singularChainPush k q w' := by
    rw [hMw, add_sub_cancel_left]
  obtain ⟨N₁, hN₁, a', ha', hda'⟩ := hiU w'
    (singularChainsIn_mono (Set.preimage_mono Set.inter_subset_left) _ hw') hdw' (M • a - r)
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ ha)
      (singularChainsIn_mono Set.inter_subset_left _ hr))
    (by rw [map_sub, map_zsmul, hr']; abel)
  obtain ⟨N₂, hN₂, b', hb', hdb'⟩ := hiV w'
    (singularChainsIn_mono (Set.preimage_mono Set.inter_subset_right) _ hw') hdw' (-(M • b) - r)
    (Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ hb))
      (singularChainsIn_mono Set.inter_subset_right _ hr))
    (by
      rw [map_sub, map_neg, map_zsmul, hr', eq_neg_of_add_eq_zero_right hdab, smul_neg]
      abel)
  -- the two remainders are cycles
  obtain ⟨P, hP, u', hu', hdu', p, hp, hPu⟩ := hlU
    ((N₁ * N₂ * card) • (M • a - r) - N₂ • singularChainPush (k + 1) q a')
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ha)
      (singularChainsIn_mono Set.inter_subset_left _ hr)))
      (Submodule.smul_mem _ _ (singularChainPush_mem_singularChainsIn _ q (fun y hy => hy) ha')))
    (show succBoundary X k _ = 0 by
      simp only [map_sub, map_zsmul, succBoundary_singularChainPush, hda',
        singularChainPush_transferSum G hq, hr', ← hcard]
      module)
  obtain ⟨Q, hQ, v', hv', hdv', p', hp', hQv⟩ := hlV
    ((N₁ * N₂ * card) • (M • b + r) + N₁ • singularChainPush (k + 1) q b')
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hb)
      (singularChainsIn_mono Set.inter_subset_right _ hr)))
      (Submodule.smul_mem _ _ (singularChainPush_mem_singularChainsIn _ q (fun y hy => hy) hb')))
    (show succBoundary X k _ = 0 by
      simp only [map_add, map_zsmul, succBoundary_singularChainPush, hdb',
        singularChainPush_transferSum G hq, hr', eq_neg_of_add_eq_zero_right hdab, ← hcard]
      module)
  have hdw : succBoundary Y k (N₂ • a' - N₁ • b') = 0 := by
    rw [map_sub, map_zsmul, map_zsmul, hda', hdb', smul_smul, smul_smul, mul_comm, sub_self]
  refine ⟨P * Q * (N₁ * N₂ * card) * M, by simp [hP, hQ, hN₁, hN₂, hM, hcard0],
    Q • u' + P • v' + (P * Q) • (N₂ • a' - N₁ • b'), ?_, ?_,
    Q • p + P • p' + (P * Q * (N₁ * N₂ * card) * M) • e, ?_, ?_⟩
  · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)))
    · exact singularChainsIn_mono (Set.preimage_mono Set.subset_union_left) _ hu'
    · exact singularChainsIn_mono (Set.preimage_mono Set.subset_union_right) _ hv'
    · exact singularChainsIn_mono (Set.preimage_mono Set.subset_union_left) _ ha'
    · exact singularChainsIn_mono (Set.preimage_mono Set.subset_union_right) _ hb'
  · change succBoundary Y k _ = 0
    rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, hdw,
      show succBoundary Y k u' = 0 from hdu', show succBoundary Y k v' = 0 from hdv']
    simp only [smul_zero, add_zero]
  · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ he)
    · exact singularChainsIn_mono Set.subset_union_left _ hp
    · exact singularChainsIn_mono Set.subset_union_right _ hp'
  · simp only [map_add, map_sub, map_zsmul, hab]
    linear_combination (norm := module) Q • hPu + P • hQv

/-- Cycles lift on a directed union of open sets on whose members they lift. -/
theorem LiftsCycles.sUnion {q : C(Y, X)} {S : Set (Set X)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) S) (hopen : ∀ W ∈ S, IsOpen W) {k : ℕ}
    (h : ∀ W ∈ S, LiftsCycles q W k) : LiftsCycles q (⋃₀ S) k := by
  intro z hz hdz
  obtain ⟨W, hW, hzW⟩ := exists_mem_singularChainsIn_of_directedOn hne hdir hopen hz
  obtain ⟨N, hN, z', hz', hdz', r, hr, hNz⟩ := h W hW z hzW hdz
  exact ⟨N, hN, z', singularChainsIn_mono (Set.preimage_mono (Set.subset_sUnion_of_mem hW)) _ hz',
    hdz', r, singularChainsIn_mono (Set.subset_sUnion_of_mem hW) _ hr, hNz⟩

/-- The sums of translates detect boundaries on a directed union of open sets on whose members
they do. -/
theorem DetectsBoundaries.sUnion {q : C(Y, X)} {S : Set (Set X)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) S) (hopen : ∀ W ∈ S, IsOpen W) {k : ℕ}
    (h : ∀ W ∈ S, DetectsBoundaries G q W k) : DetectsBoundaries G q (⋃₀ S) k := by
  intro z' hz' hdz' c hc hdc
  obtain ⟨W₁, hW₁, hc₁⟩ := exists_mem_singularChainsIn_of_directedOn hne hdir hopen hc
  have hz'' : z' ∈ singularChainsIn Y (⋃₀ ((q ⁻¹' ·) '' S)) k := by
    rw [Set.sUnion_image]
    rwa [Set.preimage_sUnion] at hz'
  obtain ⟨_, ⟨W₂, hW₂, rfl⟩, hz₂⟩ := exists_mem_singularChainsIn_of_directedOn (hne.image _)
    (directedOn_image.2 (hdir.mono fun _ _ h => Set.preimage_mono h))
    (Set.forall_mem_image.2 fun W hW => (hopen W hW).preimage q.continuous) hz''
  obtain ⟨W, hW, h₁, h₂⟩ := hdir W₁ hW₁ W₂ hW₂
  obtain ⟨N, hN, b, hb, hdb⟩ := h W hW z' (singularChainsIn_mono (Set.preimage_mono h₂) _ hz₂)
    hdz' c (singularChainsIn_mono h₁ _ hc₁) hdc
  exact ⟨N, hN, b, singularChainsIn_mono (Set.preimage_mono (Set.subset_sUnion_of_mem hW)) _ hb,
    hdb⟩

end StableMappingClass.Moduli
