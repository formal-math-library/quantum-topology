/-
The fundamental chain of a closed surface and the chain of the relator differ at most by a sign.
-/
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus
import Canon.Lemmas.GroupHomology.CommutatorClass
import Canon.Lemmas.GroupHomology.SingularTwo
import Canon.Lemmas.Manifold.FundamentalClassGenerator

/-!
# The sign of the fundamental chain against the relator

By the theorem of Hopf the chain of the relator comes from a singular cycle, which is a multiple
of a fundamental cycle.  So evaluation on a fundamental chain is `± 1` times evaluation on the
chain of the relator.

## Main statements

* `Goldman.exists_sign_linearCombination_eq_handleSum`: the comparison.
-/

open CategoryTheory Simplicial AlgebraicTopology MulOpposite groupHomology
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Goldman

/-- The involution of the bar chains that reads a triangle backwards. -/
def reversePair {Γ : Type} [Group Γ] (p : Γ × Γ) : Γ × Γ :=
  (p.2⁻¹, p.1⁻¹)

section Group

variable {Γ : Type} [Group Γ] {g : ℕ}

/-- The chain of the relator in the bar complex. -/
def handleRelatorChain (a b : Fin g → Γ) : Γ × Γ →₀ ℤ :=
  ∑ i : Fin g, commutatorBlock (commutatorPrefix a b i) (a i) (b i)

/-- Evaluation on the chain of the relator. -/
theorem linearCombination_handleRelatorChain (a b : Fin g → Γ) {f : Γ → Γ → ℝ} (h1 : f 1 1 = 0) :
    Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) (handleRelatorChain a b) =
      handleSum a b f := by
  rw [handleRelatorChain, map_sum, handleSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [commutatorBlock, h1]

/-- The reversed chain of the relator is a cycle. -/
theorem mapDomain_reversePair_handleRelatorChain_mem_cycles₂ {a b : Fin g → Γ}
    (hab : commutatorPrefix a b g = 1) :
    Finsupp.mapDomain reversePair (handleRelatorChain a b) ∈ cycles₂ (Rep.trivial ℤ Γ ℤ) := by
  have hcomm : ∀ c : Γ × Γ →₀ ℤ,
      d₂₁ (Rep.trivial ℤ Γ ℤ) (Finsupp.mapDomain reversePair c) =
        Finsupp.mapDomain Inv.inv (d₂₁ (Rep.trivial ℤ Γ ℤ) c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [Finsupp.mapDomain_add, map_add, map_add, hu, hv]
      exact Finsupp.mapDomain_add.symm
    | single p n =>
      obtain ⟨x, y⟩ := p
      rw [Finsupp.mapDomain_single, reversePair]
      erw [d₂₁_single_trivial, d₂₁_single_trivial]
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
        _root_.mul_inv_rev]
      abel
  show d₂₁ (Rep.trivial ℤ Γ ℤ) _ = 0
  rw [hcomm]
  suffices h : ∀ k ≤ g, d₂₁ (Rep.trivial ℤ Γ ℤ) (∑ i : Fin g, if (i : ℕ) < k then
      commutatorBlock (commutatorPrefix a b i) (a i) (b i) else 0) =
      (Finsupp.single 1 1 - Finsupp.single (commutatorPrefix a b k) 1 : Γ →₀ ℤ) by
    have h' := h g le_rfl
    simp only [Fin.is_lt, if_true, hab, sub_self] at h'
    rw [handleRelatorChain, h', Finsupp.mapDomain_zero]
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∀ i : Fin g, (if (i : ℕ) < k + 1 then
        commutatorBlock (commutatorPrefix a b i) (a i) (b i) else 0) =
        (if (i : ℕ) < k then commutatorBlock (commutatorPrefix a b i) (a i) (b i) else 0) +
          if i = ⟨k, hk⟩ then commutatorBlock (commutatorPrefix a b i) (a i) (b i) else 0 := by
      intro i
      rcases lt_trichotomy (i : ℕ) k with h | h | h
      · simp [h, Nat.lt_succ_of_lt h, Fin.ext_iff, h.ne]
      · simp [h, Fin.ext_iff]
      · simp [Fin.ext_iff, h.ne', show ¬(i : ℕ) < k by omega, show ¬(i : ℕ) < k + 1 by omega]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, map_add,
      ih (Nat.le_of_succ_le hk), Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      d₂₁_commutatorBlock, commutatorPrefix_succ a b ⟨k, hk⟩, commutatorElement_def]
    simp only [mul_assoc]
    abel

end Group

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ} {x : S}

/-- **Evaluation on the fundamental class is evaluation on the chain of the relator up to a
sign.** -/
theorem exists_sign_linearCombination_eq_handleSum (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ c, IsFundamentalGroupCycle oS x c →
      ∀ f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ,
        (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
        Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c =
          s * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b) := by
  classical
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨r, -, hr⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS hg e
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oS
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  let q : ∀ y, Path x y :=
    Function.update (fun y => PathConnectedSpace.somePath x y) x (Path.refl x)
  have hq : q x = Path.refl x := Function.update_self ..
  set c₁ := Finsupp.mapDomain (edgePair q) z with hc₁
  have hc₁' : IsFundamentalGroupCycle oS x c₁ :=
    ⟨z, q, hz, by rw [hc₁]; exact (sub_self c₁).symm ▸ Submodule.zero_mem _⟩
  set A : Fin g → (FundamentalGroup S x)ᵐᵒᵖ := fun i => e.symm (surfaceA g i) with hA
  set B : Fin g → (FundamentalGroup S x)ᵐᵒᵖ := fun i => e.symm (surfaceB g i) with hB
  have hAB : commutatorPrefix A B g = 1 := by
    have h := map_commutatorPrefix e.symm.toMonoidHom (surfaceA g) (surfaceB g) g
    rw [commutatorPrefix_surface, map_one] at h
    exact h.symm
  -- the chain of the relator comes from a singular cycle
  let zc : LinearMap.ker (singularChainBoundary S 2) := ⟨z, hz.boundary_eq_zero⟩
  let cls := singularClass (FundamentalGroup.concatLabel q)
    (FundamentalGroup.isEdgeLabel_concatLabel q)
  obtain ⟨z₀, hz₀⟩ := FundamentalGroup.singularClass_concatLabel_surjective q hq
    (H2π (Rep.trivial ℤ _ ℤ) ⟨_, mapDomain_reversePair_handleRelatorChain_mem_cycles₂ hAB⟩)
  obtain ⟨m, w, hw⟩ := hz.exists_boundary_eq_sub_zsmul (c := z₀.1) z₀.2
  have hclass : cls (z₀ - m • zc) = 0 := singularClass_boundary _ _ hw
  rw [map_sub, map_zsmul, sub_eq_zero] at hclass
  have hlabel : ∀ τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌,
      edgePair q τ = reversePair (singularBarPair (FundamentalGroup.concatLabel q) τ) := by
    intro τ
    refine Prod.ext ?_ ?_ <;> refine (inv_inv _).symm.trans ?_ <;> rfl
  have key : ∀ f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ,
      (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      handleSum A B f = (m : ℝ) * Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c₁ := by
    intro f hf h1
    have hf' : ∀ a b d : (FundamentalGroup S x)ᵐᵒᵖ,
        f d⁻¹ b⁻¹ + f (b * d)⁻¹ a⁻¹ = f d⁻¹ (a * b)⁻¹ + f b⁻¹ a⁻¹ := fun a b d => by
      simp only [_root_.mul_inv_rev]
      linarith [hf d⁻¹ b⁻¹ a⁻¹]
    let L : ((FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ) →ₗ[ℤ] ℝ :=
      Finsupp.linearCombination ℤ fun ab => f ab.2⁻¹ ab.1⁻¹
    have hval : ∀ y : LinearMap.ker (singularChainBoundary S 2),
        L (barChain (FundamentalGroup.concatLabel q) y.1) =
          Finsupp.linearCombination ℤ (fun τ => f (edgePair q τ).1 (edgePair q τ).2) y.1 := by
      intro y
      show Finsupp.linearCombination ℤ _ (Finsupp.mapDomain _ y.1) = _
      rw [Finsupp.linearCombination_mapDomain]
      simp only [hlabel, reversePair, Function.comp_def]
    have hzero : ∀ u v : cycles₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ),
        H2π _ u = H2π _ v → L u.1 = L v.1 := by
      intro u v huv
      have h := linearCombination_eq_zero_of_mem_boundaries₂
        (f := fun a b => f b⁻¹ a⁻¹) hf' ((H2π_eq_iff _ _).1 huv)
      rwa [map_sub, sub_eq_zero] at h
    have h0 := hzero (barCycle _ (FundamentalGroup.isEdgeLabel_concatLabel q) z₀) _ hz₀
    have hm := hzero (barCycle _ (FundamentalGroup.isEdgeLabel_concatLabel q) z₀)
      (m • barCycle _ (FundamentalGroup.isEdgeLabel_concatLabel q) zc)
      (by rw [map_zsmul]; exact hclass)
    have hL : L (Finsupp.mapDomain reversePair (handleRelatorChain A B)) = handleSum A B f := by
      rw [← linearCombination_handleRelatorChain A B h1]
      show Finsupp.linearCombination ℤ _ (Finsupp.mapDomain _ _) = _
      rw [Finsupp.linearCombination_mapDomain]
      simp only [reversePair, inv_inv, Function.comp_def]
    have hz₁ : L (barChain (FundamentalGroup.concatLabel q) z) =
        Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c₁ := by
      rw [hc₁, Finsupp.linearCombination_mapDomain]
      exact hval zc
    rw [← hL, ← hz₁, ← h0, hm]
    show L (m • barChain (FundamentalGroup.concatLabel q) z) = _
    rw [map_zsmul, zsmul_eq_mul]
  -- an integral cocycle with value one
  have hrel : ∀ v : Fin g ⊕ Fin g → Multiplicative ℤ,
      ∀ w ∈ ({SurfaceGroup.relator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
        FreeGroup.lift v w = 1 := by
    rintro v w rfl
    simp [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def]
  let i₀ : Fin g := ⟨0, hg⟩
  let vA : Fin g ⊕ Fin g → Multiplicative ℤ := fun i =>
    Multiplicative.ofAdd (if i = Sum.inl i₀ then 1 else 0)
  let vB : Fin g ⊕ Fin g → Multiplicative ℤ := fun i =>
    Multiplicative.ofAdd (if i = Sum.inr i₀ then 1 else 0)
  let h : SurfaceGroup g →* Multiplicative ℤ := PresentedGroup.toGroup (hrel vA)
  let k : SurfaceGroup g →* Multiplicative ℤ := PresentedGroup.toGroup (hrel vB)
  let fZ : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℤ := fun a b =>
    (h (e a)).toAdd * (k (e b)).toAdd
  let f₀ : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ := fun a b => (fZ a b : ℝ)
  have hf₀ : ∀ a b d, f₀ b d + f₀ a (b * d) = f₀ (a * b) d + f₀ a b := fun a b d => by
    simp only [f₀, fZ, map_mul, toAdd_mul, Int.cast_mul, Int.cast_add]
    ring
  have hf₀1 : f₀ 1 1 = 0 := by simp only [f₀, fZ, map_one, toAdd_one, zero_mul, Int.cast_zero]
  have hhs : handleSum A B f₀ = 1 := by
    have hh : ∀ i, (h (surfaceA g i)).toAdd = (if i = i₀ then 1 else 0) ∧
        (h (surfaceB g i)).toAdd = 0 ∧ (k (surfaceA g i)).toAdd = 0 ∧
        (k (surfaceB g i)).toAdd = (if i = i₀ then 1 else 0) := fun i => by
      simp [h, k, vA, vB, surfaceA, surfaceB, PresentedGroup.toGroup.of]
    rw [handleSum, Finset.sum_eq_single i₀]
    · simp [f₀, fZ, hA, hB, hh, commutatorPrefix, i₀]
    · intro i _ hi
      simp [f₀, fZ, hA, hB, hh, hi]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  have hint : ∃ n : ℤ, Finsupp.linearCombination ℤ (fun ab => f₀ ab.1 ab.2) c₁ = (n : ℝ) := by
    refine ⟨Finsupp.linearCombination ℤ (fun ab => fZ ab.1 ab.2) c₁, ?_⟩
    simp [Finsupp.linearCombination_apply, Finsupp.sum, f₀]
  have hr₁ := hr c₁ hc₁' f₀ hf₀ hf₀1
  have hhs' : (handleSum (surfaceA g) (surfaceB g) fun a b => f₀ (e.symm a) (e.symm b)) =
      handleSum A B f₀ := by
    have hp : ∀ n, e.symm (commutatorPrefix (surfaceA g) (surfaceB g) n) =
        commutatorPrefix A B n := fun n =>
      map_commutatorPrefix e.symm.toMonoidHom (surfaceA g) (surfaceB g) n
    simp only [handleSum, map_mul, map_inv, hp, hA, hB]
  rw [hhs', hhs, mul_one] at hr₁
  obtain ⟨n, hn⟩ := hint
  have hmn : (m * n : ℤ) = 1 := by
    have := key f₀ hf₀ hf₀1
    rw [hhs, hn] at this
    exact_mod_cast this.symm
  refine ⟨r, ?_, hr⟩
  rw [← hr₁, hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm m n ▸ hmn) with h | h <;> simp [h]

end Goldman
