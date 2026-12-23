import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TriangularTransfer
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Transfer of the torsion along blocks

The basis of a complex `D` is cut into blocks with levels, so that the differential is integral
within a block and otherwise only leads to lower levels. An integral chain map from a complex `C`
sends each basis vector into one block, and in every block the images of its vectors form a basis
of the integral homology. Then in every extension of scalars to a field the two complexes are
acyclic together and their torsions differ by one universal sign. Acyclic blocks are allowed.

## Main results

* `BasedChainComplex.IsBlockTransfer.exists_completing`: integral chains completing the image.
* `BasedChainComplex.IsBlockTransfer.exists_sign_torsion_eq`: the comparison of torsions.
-/

noncomputable section

open Matrix Finset Module

namespace Canon

/-- A complex of finitely generated free abelian groups whose homology is free on given cycles
has bases of boundaries, those cycles and lifts of boundaries. -/
theorem exists_completing_of_homologyBasis {I J : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, Fintype (J k)] (δ : ∀ k, (I (k + 1) → ℤ) →ₗ[ℤ] (I k → ℤ))
    (Z : ∀ k, Submodule ℤ (I k → ℤ)) (hZ0 : Z 0 = ⊤) (hZs : ∀ k, Z (k + 1) = LinearMap.ker (δ k))
    (γ : ∀ k, J k → I k → ℤ) (hδ : ∀ k, LinearMap.range (δ k) ≤ Z k) (hγ : ∀ k j, γ k j ∈ Z k)
    (hspan : ∀ k, Z k ≤ LinearMap.range (δ k) ⊔ Submodule.span ℤ (Set.range (γ k)))
    (hind : ∀ k (c : J k → ℤ), ∑ j, c j • γ k j ∈ LinearMap.range (δ k) → c = 0) :
    ∃ (r : ℕ → ℕ) (u : ∀ k, Fin (r k) → (I (k + 1) → ℤ)),
      (∀ (k : ℕ) (v : I (k + 1) → ℤ), v ∈ Submodule.span ℤ
        (Set.range (fun j => δ (k + 1) (u (k + 1) j)) ∪ Set.range (u k) ∪
          Set.range (γ (k + 1)))) ∧
      (∀ v : I 0 → ℤ, v ∈ Submodule.span ℤ
        (Set.range (fun j => δ 0 (u 0 j)) ∪ Set.range (γ 0))) ∧
      (Fintype.card (I 0) = r 0 + Fintype.card (J 0)) ∧
      ∀ k, Fintype.card (I (k + 1)) = r (k + 1) + r k + Fintype.card (J (k + 1)) := by
  classical
  let r : ℕ → ℕ := fun k =>
    (Submodule.basisOfPid (Pi.basisFun ℤ (I k)) (LinearMap.range (δ k))).1
  let b : ∀ k, Basis (Fin (r k)) ℤ (LinearMap.range (δ k)) := fun k =>
    (Submodule.basisOfPid (Pi.basisFun ℤ (I k)) (LinearMap.range (δ k))).2
  choose u hu using fun k (j : Fin (r k)) => LinearMap.mem_range.1 (b k j).2
  have hb : ∀ k (v : I k → ℤ), v ∈ LinearMap.range (δ k) →
      v ∈ Submodule.span ℤ (Set.range fun j => δ k (u k j)) := by
    intro k v hv
    have h := Submodule.mem_map_of_mem (f := (LinearMap.range (δ k)).subtype)
      ((b k).mem_span ⟨v, hv⟩)
    rw [Submodule.map_span, ← Set.range_comp] at h
    convert h using 3
    · funext j
      exact hu k j
    · rfl
  have hr : ∀ k, finrank ℤ (LinearMap.range (δ k)) = r k := fun k => by
    rw [Module.finrank_eq_card_basis (b k), Fintype.card_fin]
  have hrankZ : ∀ k, finrank ℤ (Z k) = r k + Fintype.card (J k) := fun k => by
    let φ : (LinearMap.range (δ k) × (J k → ℤ)) →ₗ[ℤ] Z k :=
      ((LinearMap.range (δ k)).subtype.coprod (Fintype.linearCombination ℤ (γ k))).codRestrict _
        fun x => add_mem (hδ k x.1.2) (Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (hγ k j))
    have hφ : Function.Bijective φ := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨⟨x, hx⟩, c⟩ h => ?_, fun ⟨v, hv⟩ => ?_⟩
      · replace h : x + ∑ j, c j • γ k j = 0 := congrArg Subtype.val h
        have hc : c = 0 := hind k c <| by
          rw [eq_neg_of_add_eq_zero_right h]
          exact neg_mem hx
        subst hc
        exact Prod.ext (Subtype.ext (by simpa using h)) rfl
      · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hspan k hv)
        obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
        exact ⟨(⟨x, hx⟩, c), Subtype.ext rfl⟩
    rw [← (LinearEquiv.ofBijective φ hφ).finrank_eq, Module.finrank_prod, hr,
      Module.finrank_pi]
  have hcyc : ∀ k (v : I k → ℤ), v ∈ Z k → v ∈ Submodule.span ℤ
      (Set.range (fun j => δ k (u k j)) ∪ Set.range (γ k)) := by
    intro k v hv
    rw [Submodule.span_union]
    exact SetLike.le_def.1 (sup_le_sup_right
      (show LinearMap.range (δ k) ≤ _ from fun x hx => hb k x hx) _) (hspan k hv)
  refine ⟨r, u, fun k v => ?_, fun v => hcyc 0 v (hZ0 ▸ trivial), ?_, fun k => ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hb k (δ k v) ⟨v, rfl⟩)
    have hz : v - ∑ j, c j • u k j ∈ Z (k + 1) := by
      rw [hZs, LinearMap.mem_ker, map_sub, map_sum, sub_eq_zero]
      simp only [map_zsmul]
      exact hc.symm
    have h1 := Submodule.span_mono (Set.union_subset_union_left _ Set.subset_union_left)
      (t := Set.range (fun j => δ (k + 1) (u (k + 1) j)) ∪ Set.range (u k) ∪
        Set.range (γ (k + 1))) (hcyc (k + 1) _ hz)
    have h2 : ∑ j, c j • u k j ∈ Submodule.span ℤ
        (Set.range (fun j => δ (k + 1) (u (k + 1) j)) ∪ Set.range (u k) ∪
          Set.range (γ (k + 1))) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
    simpa using add_mem h1 h2
  · have := hrankZ 0
    rwa [hZ0, finrank_top, Module.finrank_pi] at this
  · have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker (δ k))
    rw [(δ k).quotKerEquivRange.finrank_eq, hr, ← hZs, hrankZ, Module.finrank_pi] at h
    omega

namespace BasedChainComplex

universe w

variable {A : Type*} [CommRing A] {C D : BasedChainComplex A}
  (N : ∀ k, Matrix (Fin (D.rank k)) (Fin (D.rank (k + 1))) ℤ)
  (g : ∀ i, Matrix (Fin (D.rank i)) (Fin (C.rank i)) ℤ)
  {ι : Type*} (blk : ∀ k, Fin (D.rank k) → ι) (own : ∀ i, Fin (C.rank i) → ι) (level : ι → ℕ)

/-- An integral chain of degree `k` lies in a block. -/
def InBlock {k : ℕ} (s : ι) (v : Fin (D.rank k) → ℤ) : Prop :=
  ∀ l, v l ≠ 0 → blk k l = s

/-- The integral chain map `g` sends the vectors of `C` into the blocks that own them and is an
isomorphism on the homology of each block, for the differential `N` within blocks. -/
structure IsBlockTransfer : Prop where
  /-- The differential towards blocks of the same or a higher level is the local one. -/
  differential_eq : ∀ k l m, level (blk (k + 1) m) ≤ level (blk k l) →
    D.differential k l m = (N k l m : A)
  /-- The local differential stays in each block. -/
  eq_of_local : ∀ k l m, N k l m ≠ 0 → blk k l = blk (k + 1) m
  /-- The local differential squares to zero. -/
  local_mul : ∀ k, N k * N (k + 1) = 0
  /-- The image of a vector lies in the block that owns it. -/
  inBlock_col : ∀ i a, InBlock blk (own i a) ((g i).col a)
  /-- The image of a vector is a local cycle. -/
  local_col : ∀ i a, N i *ᵥ (g (i + 1)).col a = 0
  /-- The map commutes with the differentials. -/
  comm : ∀ i, D.differential i * (g (i + 1)).map (Int.cast : ℤ → A) =
    (g i).map Int.cast * C.differential i
  /-- A combination of the images in one block which bounds there is trivial. -/
  independent : ∀ k s (c : Fin (C.rank k) → ℤ) (w : Fin (D.rank (k + 1)) → ℤ),
    (∀ a, c a ≠ 0 → own k a = s) → InBlock blk s w → g k *ᵥ c = N k *ᵥ w → c = 0
  /-- In degree zero a block is spanned by images and boundaries. -/
  span_zero : ∀ s (v : Fin (D.rank 0) → ℤ), InBlock blk s v →
    ∃ (c : Fin (C.rank 0) → ℤ) (w : Fin (D.rank 1) → ℤ),
      (∀ a, c a ≠ 0 → own 0 a = s) ∧ InBlock blk s w ∧ v = g 0 *ᵥ c + N 0 *ᵥ w
  /-- The cycles of a block are spanned by images and boundaries. -/
  span_succ : ∀ k s (v : Fin (D.rank (k + 1)) → ℤ), InBlock blk s v → N k *ᵥ v = 0 →
    ∃ (c : Fin (C.rank (k + 1)) → ℤ) (w : Fin (D.rank (k + 2)) → ℤ),
      (∀ a, c a ≠ 0 → own (k + 1) a = s) ∧ InBlock blk s w ∧
        v = g (k + 1) *ᵥ c + N (k + 1) *ᵥ w

open Classical in
/-- Coefficients on a block as a chain. -/
def blockChain (s : ι) (k : ℕ) :
    ({l // blk k l = s} → ℤ) →ₗ[ℤ] (Fin (D.rank k) → ℤ) where
  toFun v l := if h : blk k l = s then v ⟨l, h⟩ else 0
  map_add' v w := funext fun l => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := funext fun l => by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The differential of a block. -/
def blockBoundary (s : ι) (k : ℕ) :
    ({l // blk (k + 1) l = s} → ℤ) →ₗ[ℤ] ({l // blk k l = s} → ℤ) :=
  (LinearMap.funLeft ℤ ℤ Subtype.val).comp ((N k).mulVecLin.comp (blockChain blk s (k + 1)))

/-- The cycles of a block. -/
def blockCycles (s : ι) : ∀ k, Submodule ℤ ({l // blk k l = s} → ℤ)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (blockBoundary N blk s k)

variable {N g blk own level}

theorem inBlock_blockChain (s : ι) (k : ℕ) (v : {l // blk k l = s} → ℤ) :
    InBlock blk s (blockChain blk s k v) := fun l hl => by
  by_contra h
  exact hl (dif_neg h)

theorem blockChain_coe {s : ι} {k : ℕ} {v : Fin (D.rank k) → ℤ}
    (hv : InBlock blk s v) : blockChain blk s k (fun l => v l.1) = v := funext fun l => by
  by_cases h : blk k l = s
  · exact dif_pos h
  · exact (dif_neg h).trans (not_not.1 (fun hl => h (hv l hl))).symm

theorem blockChain_apply {s : ι} {k : ℕ} (v : {l // blk k l = s} → ℤ) (l : {l // blk k l = s}) :
    blockChain blk s k v l.1 = v l :=
  dif_pos l.2

namespace IsBlockTransfer

variable (hT : IsBlockTransfer N g blk own level)

include hT

/-- The local differential preserves each block. -/
theorem inBlock_mulVec {s : ι} {k : ℕ} {v : Fin (D.rank (k + 1)) → ℤ} (hv : InBlock blk s v) :
    InBlock blk s (N k *ᵥ v) := fun l hl => by
  by_contra h
  refine hl (show ∑ m, N k l m * v m = 0 from Finset.sum_eq_zero fun m _ => ?_)
  by_contra hm
  exact h ((hT.eq_of_local k l m (left_ne_zero_of_mul hm)).trans (hv m (right_ne_zero_of_mul hm)))

/-- The local differential commutes with the inclusion of a block. -/
theorem mulVec_blockChain (s : ι) (k : ℕ) (v : {l // blk (k + 1) l = s} → ℤ) :
    N k *ᵥ blockChain blk s (k + 1) v = blockChain blk s k (blockBoundary N blk s k v) :=
  (blockChain_coe (hT.inBlock_mulVec (inBlock_blockChain s _ v))).symm

/-- The chains that complete the image of the chain map, block by block. -/
theorem exists_completing [Fintype ι] :
    ∃ (r : ℕ → ℕ) (u : ∀ i, Fin (r i) → Fin (D.rank (i + 1)) → ℤ) (lev : ∀ i, Fin (r i) → ℕ),
      (∀ i, D.rank i = C.expandRank r i) ∧
      (∀ i j m, u i j m ≠ 0 → level (blk (i + 1) m) = lev i j) ∧
      (∀ i l, (Pi.single l 1 : Fin (D.rank i) → ℤ) ∈ Submodule.span ℤ
        (integralFamily N g u i ''
          {c | familyLevel lev (fun d a => level (own d a)) i c = level (blk i l)})) ∧
      ∀ i, D.length ≤ i → r i = 0 := by
  classical
  have key : ∀ s : ι, ∃ (r : ℕ → ℕ) (u : ∀ k, Fin (r k) → ({l // blk (k + 1) l = s} → ℤ)),
      (∀ (k : ℕ) (v : {l // blk (k + 1) l = s} → ℤ), v ∈ Submodule.span ℤ
        (Set.range (fun j => blockBoundary N blk s (k + 1) (u (k + 1) j)) ∪ Set.range (u k) ∪
          Set.range fun (a : {a // own (k + 1) a = s}) (l : {l // blk (k + 1) l = s}) =>
            g (k + 1) l.1 a.1)) ∧
      (∀ v : {l // blk 0 l = s} → ℤ, v ∈ Submodule.span ℤ
        (Set.range (fun j => blockBoundary N blk s 0 (u 0 j)) ∪
          Set.range fun (a : {a // own 0 a = s}) (l : {l // blk 0 l = s}) => g 0 l.1 a.1)) ∧
      (Fintype.card {l // blk 0 l = s} = r 0 + Fintype.card {a // own 0 a = s}) ∧
      ∀ k, Fintype.card {l // blk (k + 1) l = s} =
        r (k + 1) + r k + Fintype.card {a // own (k + 1) a = s} := by
    intro s
    have hsum : ∀ k (c : {a // own k a = s} → ℤ), ∃ c' : Fin (C.rank k) → ℤ,
        (∀ a, c' a ≠ 0 → own k a = s) ∧ (∀ a : {a // own k a = s}, c' a.1 = c a) ∧
        g k *ᵥ c' = blockChain blk s k
          (∑ a, c a • fun l : {l // blk k l = s} => g k l.1 a.1) := by
      intro k c
      let c' : Fin (C.rank k) → ℤ := fun a => if h : own k a = s then c ⟨a, h⟩ else 0
      have hc' : ∀ a, c' a ≠ 0 → own k a = s := fun a ha => by_contra fun h => ha (dif_neg h)
      have hcc : ∀ a : {a // own k a = s}, c' a.1 = c a := fun a => dif_pos a.2
      refine ⟨c', hc', hcc, funext fun l => ?_⟩
      show ∑ a, g k l a * c' a = _
      by_cases hl : blk k l = s
      · refine Eq.trans ?_ (blockChain_apply _ ⟨l, hl⟩).symm
        rw [Finset.sum_apply, ← Finset.sum_filter_of_ne (p := fun a => own k a = s)
          (fun a _ ha => hc' a (right_ne_zero_of_mul ha)),
          Finset.sum_subtype _ (p := fun a => own k a = s) (fun a => by simp)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hcc a]
        exact mul_comm _ _
      · refine Eq.trans (Finset.sum_eq_zero fun a _ => ?_)
          (of_not_not fun h => hl (inBlock_blockChain s k _ l h)).symm
        by_contra h
        exact hl ((hT.inBlock_col k a l (left_ne_zero_of_mul h)).trans
          (hc' a (right_ne_zero_of_mul h)))
    refine exists_completing_of_homologyBasis (I := fun k => {l // blk k l = s})
      (J := fun k => {a // own k a = s}) (blockBoundary N blk s) (blockCycles N blk s) rfl
      (fun _ => rfl) (fun k (a : {a // own k a = s}) l => g k l.1 a.1) (fun k => ?_) (fun k a => ?_)
      (fun k v hv => ?_) fun k c hc => ?_
    · rintro _ ⟨v, rfl⟩
      cases k with
      | zero => trivial
      | succ k =>
        refine LinearMap.mem_ker.2 (funext fun l => ?_)
        show (N k *ᵥ blockChain blk _ (k + 1) (blockBoundary N blk _ (k + 1) v)) l.1 = 0
        rw [← hT.mulVec_blockChain, Matrix.mulVec_mulVec, hT.local_mul, Matrix.zero_mulVec]
        rfl
    · cases k with
      | zero => trivial
      | succ k =>
        refine LinearMap.mem_ker.2 (funext fun l => ?_)
        exact congrArg (fun x => (N k *ᵥ x) l.1)
          (blockChain_coe (s := s) fun l hl => (hT.inBlock_col (k + 1) a.1 l hl).trans a.2) |>.trans
            (congrFun (hT.local_col k a.1) l.1)
    · obtain ⟨c, w, hc, hw, hvw⟩ : ∃ (c : Fin (C.rank k) → ℤ) (w : Fin (D.rank (k + 1)) → ℤ),
          (∀ a, c a ≠ 0 → own k a = s) ∧ InBlock blk s w ∧
            blockChain blk s k v = g k *ᵥ c + N k *ᵥ w := by
        cases k with
        | zero => exact hT.span_zero s _ (inBlock_blockChain s _ v)
        | succ k =>
          refine hT.span_succ k s _ (inBlock_blockChain s _ v) ?_
          rw [hT.mulVec_blockChain, show blockBoundary N blk s k v = 0 from hv, map_zero]
      obtain ⟨c', hc', hcc, hgc⟩ := hsum k fun a => c a.1
      have hce : c' = c := funext fun a => by
        by_cases h : own k a = s
        · exact hcc ⟨a, h⟩
        · rw [not_not.1 fun hn => h (hc' a hn), not_not.1 fun hn => h (hc a hn)]
      subst hce
      refine Submodule.mem_sup.2 ⟨_, ⟨fun l => w l.1, rfl⟩, _,
        (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun a => c' a.1, rfl⟩, funext fun l => ?_⟩
      rw [← blockChain_apply v l, hvw, hgc, ← blockChain_coe hw, hT.mulVec_blockChain,
        blockChain_coe hw]
      simp only [Pi.add_apply, blockChain_apply]
      exact add_comm _ _
    · obtain ⟨w, hw⟩ := hc
      obtain ⟨c', hc', hcc, hgc⟩ := hsum k c
      have h0 := hT.independent k s c' (blockChain blk s (k + 1) w) hc'
        (inBlock_blockChain s _ w) (by rw [hgc, hT.mulVec_blockChain, hw])
      exact funext fun a => by rw [← hcc a, h0]; rfl
  choose ra ua h1 h0 c0 cs using key
  let S : ℕ → Type _ := fun i => Σ s : ι, Fin (ra s i)
  let r : ℕ → ℕ := fun i => Fintype.card (S i)
  let e : ∀ i, S i ≃ Fin (r i) := fun i => Fintype.equivFin (S i)
  let u : ∀ i, Fin (r i) → Fin (D.rank (i + 1)) → ℤ := fun i j =>
    blockChain blk ((e i).symm j).1 (i + 1) (ua _ i ((e i).symm j).2)
  let lev : ∀ i, Fin (r i) → ℕ := fun i j => level ((e i).symm j).1
  have hu : ∀ i (z : S i), u i (e i z) = blockChain blk z.1 (i + 1) (ua _ i z.2) ∧
      lev i (e i z) = level z.1 := by
    intro i z
    constructor
    · show blockChain blk ((e i).symm (e i z)).1 (i + 1) (ua _ i _) = _
      rw [Equiv.symm_apply_apply]
    · show level ((e i).symm (e i z)).1 = _
      rw [Equiv.symm_apply_apply]
  have hrank : ∀ i, D.rank i = C.expandRank r i := fun i => by
    have hD : D.rank i = ∑ s, Fintype.card {l // blk i l = s} :=
      (Fintype.card_fin _).symm.trans
        ((Fintype.card_congr (Equiv.sigmaFiberEquiv (blk i)).symm).trans Fintype.card_sigma)
    have hC : C.rank i = ∑ s, Fintype.card {a // own i a = s} :=
      (Fintype.card_fin _).symm.trans
        ((Fintype.card_congr (Equiv.sigmaFiberEquiv (own i)).symm).trans Fintype.card_sigma)
    rw [hD, expandRank, hC]
    cases i with
    | zero => simp only [c0, r, S, Fintype.card_sigma, Fintype.card_fin, pairTops,
        Finset.sum_add_distrib, add_zero]
    | succ i =>
      simp only [cs, r, S, Fintype.card_sigma, Fintype.card_fin, pairTops, Finset.sum_add_distrib]
      omega
  refine ⟨r, u, lev, hrank, fun i j m hm => ?_, fun i l => ?_, fun i hi => ?_⟩
  · exact congrArg level (inBlock_blockChain _ _ _ m hm)
  · generalize hcar : blk i l = s
    set IMG := integralFamily N g u i ''
      {c | familyLevel lev (fun d a => level (own d a)) i c = level s}
    have hB : ∀ j, blockChain blk s i (blockBoundary N blk _ i (ua s i j)) ∈
        Submodule.span ℤ IMG := fun j => Submodule.subset_span
      ⟨.inl (.inl (e i ⟨s, j⟩)), (hu i ⟨s, j⟩).2, by
        show N i *ᵥ u i _ = _
        rw [(hu i ⟨s, j⟩).1]
        exact hT.mulVec_blockChain s i _⟩
    have hco : ∀ a : {a // own i a = s},
        blockChain blk s i (fun l => g i l.1 a.1) ∈ Submodule.span ℤ IMG := fun a =>
      Submodule.subset_span ⟨.inl (.inr a.1), congrArg level a.2,
        (blockChain_coe (s := s) fun l hl => (hT.inBlock_col i a.1 l hl).trans a.2).symm⟩
    have key : ∀ v, blockChain blk s i v ∈ Submodule.span ℤ IMG := by
      intro v
      show v ∈ (Submodule.span ℤ IMG).comap (blockChain blk s i)
      cases i with
      | zero =>
        refine Submodule.span_le.2 ?_ (h0 s v)
        rintro w (⟨j, rfl⟩ | ⟨a, rfl⟩)
        exacts [hB j, hco a]
      | succ i =>
        refine Submodule.span_le.2 ?_ (h1 s i v)
        rintro w ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨a, rfl⟩)
        · exact hB j
        · exact Submodule.subset_span ⟨.inr (e i ⟨s, j⟩), (hu i ⟨s, j⟩).2, (hu i ⟨s, j⟩).1⟩
        · exact hco a
    convert key fun m => (Pi.single l 1 : Fin (D.rank i) → ℤ) m.1
    exact (blockChain_coe fun m hm => by
      obtain rfl : m = l := by_contra fun h => hm (Pi.single_eq_of_ne h _)
      exact hcar).symm
  · have h := hrank (i + 1)
    rw [D.rank_eq_zero (i + 1) (by omega), expandRank] at h
    simp only [pairTops] at h
    omega

/-- In every extension of scalars to a field the two complexes are acyclic together, and their
torsions differ by one sign. -/
theorem exists_sign_torsion_eq [Finite ι] :
    ∃ ε : ℤˣ, ∀ (F : Type w) [Field F] (ψ : A →+* F),
      ((D.baseChange ψ).IsAcyclic ↔ (C.baseChange ψ).IsAcyclic) ∧
        ∀ (hD : (D.baseChange ψ).IsAcyclic) (hC : (C.baseChange ψ).IsAcyclic),
          hD.torsion = ((ε : ℤ) : F) * hC.torsion := by
  have := Fintype.ofFinite ι
  obtain ⟨r, u, lev, hrank, hu, hspan, hr⟩ := hT.exists_completing
  let d : ℕ → ℤˣ := fun i => (isUnit_det_integralMatrix N g u hrank (fun i l => level (blk i l)) lev
    (fun i a => level (own i a)) hspan i).unit
  set L := max C.length D.length
  have hrL : ∀ i, L ≤ i → r i = 0 := fun i hi => hr i (le_trans (le_max_right _ _) hi)
  refine ⟨(∏ i ∈ range (L + 1), d i ^ ((-1 : ℤ) ^ (i + 1))) *
    (-1) ^ (∑ i ∈ range (L + 1), r i * ∑ j ∈ range (i + 1), C.rank j), fun F _ ψ => ?_⟩
  have hdet : ∀ i, (completedMatrix (C := C.baseChange ψ) (D := D.baseChange ψ)
      (fun i => ((g i).map (Int.cast : ℤ → F)).mulVecLin) (fun i j m => (u i j m : F))
      hrank i).det = ((d i : ℤ) : F) := fun i =>
    det_completedMatrix N g u hrank (fun i l => level (blk i l)) lev (fun i a => level (own i a))
      hT.differential_eq hu hspan ψ i
  have hne := fun i => (hdet i).symm ▸ intCast_units_ne_zero (K := F) (d i)
  refine ⟨isAcyclic_iff_completed (C := C.baseChange ψ) (D := D.baseChange ψ) _ _ hrank hne
    (le_max_left _ _) hrL (d_integralMap g hT.comm ψ), fun hD hC => ?_⟩
  have hev : Even (∑ i ∈ range (C.length + 1), C.rank i) := by
    have h := even_boundaryRank_add (C.baseChange ψ) C.length
    have hb : (C.baseChange ψ).boundaryRank C.length = 0 := by
      have h := (C.baseChange ψ).rank_eq (C.length + 1)
      rw [(C.baseChange ψ).rank_eq_zero (C.length + 1) (Nat.lt_succ_self C.length)] at h
      simp only [prevRank] at h
      omega
    rw [hb, Finset.sum_eq_zero fun j _ => betti_eq_zero hC j, zero_add, zero_add] at h
    exact h
  have key := signRefinedTorsion_completed (C := C.baseChange ψ) (D := D.baseChange ψ)
    _ _ hrank hne (le_max_left _ _) hrL (d_integralMap g hT.comm ψ) (le_max_right _ _) hev
    hC.homologyBasis
  simp only [hdet, ← intCast_units_prod_zpow] at key
  have hsg : ∀ (E : BasedChainComplex F) (hE : E.IsAcyclic) (b : E.HomologyBasis),
      E.signRefinedTorsion b = hE.torsion := fun E hE b => by
    rw [hE.homologyBasis_eq b]
    simp [signRefinedTorsion, signExponent, betti_eq_zero hE, IsAcyclic.torsion]
  rw [hsg _ hD, hsg _ hC] at key
  exact key

end IsBlockTransfer

end BasedChainComplex

end Canon
