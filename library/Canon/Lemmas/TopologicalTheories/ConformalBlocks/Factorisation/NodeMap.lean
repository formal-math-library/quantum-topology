/-
The factorisation at a node by the invariant vectors of the dual pairs.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.TopLevel

/-!
# The factorisation map at a node

A block of the curve with two points of weights `a` and `a*` gives, by insertion of the invariant
vector of the top levels at these points, a block of the curve with the two points glued.  The
sum of these maps over the weights of level at most `K` is an isomorphism: it is injective, since
the forms inserted from different weights lie in pairwise different isotypic parts of the
representation of two copies of `sl_N` at the node, and the dimensions agree.

## Main definitions

* `FarTopology.ConformalBlocks.nodeInsert`: a vector of the two top levels put at the branches.

## Main results

* `FarTopology.ConformalBlocks.comp_nodeInsert_comp_tupleAction`: how the functions act on it.
* `FarTopology.ConformalBlocks.eq_zero_of_sum_eq_zero`: independence of isotypic subspaces.
* `FarTopology.ConformalBlocks.exists_nodalBlocks_equiv_pi_nodeInsert`: the factorisation.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Independence

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {A : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W}
  {α : Type*} {lam : α → Fin (n + 1) → ℕ} {S : α → Submodule ℂ W}

/-- **Isotypic subspaces are independent.**  Stable subspaces whose raised vectors of a weight
have, in the first copy, the weight of the subspace are independent when these weights differ. -/
theorem eq_zero_of_sum_eq_zero (hlam : Function.Injective lam)
    (hst : ∀ a z, ∀ w ∈ S a, A z w ∈ S a)
    (hwt : ∀ a, ∀ w ∈ S a, w ≠ 0 → w ∈ raised A → ∀ c d : Fin (n + 1) → ℕ,
      IsPairWeight A (fun i => (c i : ℂ)) (fun i => (d i : ℂ)) w → c = lam a)
    (s : Finset α) (x : α → W) (hx : ∀ a ∈ s, x a ∈ S a) (h : ∑ a ∈ s, x a = 0) :
    ∀ a ∈ s, x a = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    set U : Submodule ℂ W := S a ⊓ ⨆ b ∈ s, S b
    have hU : U = ⊥ := by
      by_contra hne
      have hstU : ∀ z, ∀ w ∈ U, A z w ∈ U := fun z w hw => ⟨hst a z w hw.1,
        (iSup₂_le fun b hb y hy => Submodule.mem_iSup_of_mem b
          (Submodule.mem_iSup_of_mem hb (hst b z y hy)) :
            (⨆ b ∈ s, S b) ≤ (⨆ b ∈ s, S b).comap (A z)) hw.2⟩
      obtain ⟨u, hu, hu0, hur, c, d, hcd⟩ := exists_raised_weight (A := A) hne
        (fun i j hij _ w hw => ⟨hstU _ w hw, hstU _ w hw⟩)
        fun p _ q _ w hw => hstU _ w hw
      obtain ⟨f, hf⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hu.2
      have hkill : ∀ F : Module.End ℂ W, (∀ b, ∀ w ∈ S b, F w ∈ S b) → F u = 0 →
          ∀ b ∈ s, F (f b : W) = 0 := fun F hF h0 =>
        ih (fun b => F (f b : W)) (fun b _ => hF b _ (f b).2)
          (by rw [← map_sum, hf, h0])
      have hzero : ∀ b ∈ s, (f b : W) = 0 := fun b hb => by
        by_contra hb0
        have h1 : (f b : W) ∈ raised A := mem_raised.2 fun i j hij hlt =>
          ⟨hkill _ (fun e => hst e _) ((mem_raised.1 hur i j hij hlt).1) b hb,
            hkill _ (fun e => hst e _) ((mem_raised.1 hur i j hij hlt).2) b hb⟩
        have hev : ∀ z (r : ℂ), A z u = r • u → A z (f b : W) = r • (f b : W) := fun z r hz => by
          have h' := hkill (A z - r • 1)
            (fun e w hw => sub_mem (hst e z w hw) ((S e).smul_mem r hw)) (by simp [hz]) b hb
          simpa [sub_eq_zero] using h'
        have h2 := hwt b _ (f b).2 hb0 h1 c d
          fun i => ⟨hev _ _ (hcd i).1, hev _ _ (hcd i).2⟩
        exact ha (hlam ((hwt a u hu.1 hu0 hur c d hcd).symm.trans h2) ▸ hb)
      exact hu0 (hf.symm.trans (Finset.sum_eq_zero hzero))
    have hxa : x a = 0 := (Submodule.eq_bot_iff _).1 hU _
      ⟨hx a (Finset.mem_insert_self a s), by
        rw [eq_neg_of_add_eq_zero_left h]
        exact neg_mem (sum_mem fun b hb => Submodule.mem_iSup_of_mem b
          (Submodule.mem_iSup_of_mem hb (hx b (Finset.mem_insert_of_mem hb))))⟩
    rw [hxa, zero_add] at h
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hxa
    · exact ih x (fun e he => hx e (Finset.mem_insert_of_mem he)) h b hb

end Independence

section Insert

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H : Option (Option ι) → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  (ρ : ∀ j, LevelModule hκ hκs ℓ (H j))

/-- A vector of the two top levels, put at the two branches of a node. -/
def nodeInsert : topSpace (ρ (some none)) ⊗[ℂ] topSpace (ρ none) →ₗ[ℂ]
    (⨂[ℂ] i, H (some (some i))) →ₗ[ℂ] ⨂[ℂ] j, H j :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun m m' => insertNone (m' : H none) ∘ₗ
      insertNone (H := fun j => H (some j)) (m : H (some none)))
    (fun m₁ m₂ m' => by simp [LinearMap.comp_add])
    (fun r m m' => by simp [LinearMap.comp_smul])
    (fun m m₁ m₂ => by simp [LinearMap.add_comp])
    (fun r m m' => by simp [LinearMap.smul_comp])

omit [Fintype ι] [Nonempty ι] in
/-- A pure tensor put at the branches. -/
@[simp]
theorem nodeInsert_tmul (m : topSpace (ρ (some none))) (m' : topSpace (ρ none))
    (t : ⨂[ℂ] i, H (some (some i))) :
    nodeInsert ρ (m ⊗ₜ m') t =
      insertNone (m' : H none) (insertNone (H := fun j => H (some j)) (m : H (some none)) t) :=
  rfl

variable {ρ}

/-- On a vector of a top level a series without pole acts by its value. -/
theorem op_eq_smul_of_mem_topSpace {k : Type*} {G : k → Type*} {j : k} [∀ i, AddCommGroup (G i)]
    [∀ i, Module ℂ (G i)] {σ : LevelModule hκ hκs ℓ (G j)} {f : LaurentSeries ℂ} {r : ℂ}
    (hf : VanishesBelow 1 (f - HahnSeries.single 0 r)) (x : g) (m : topSpace σ) :
    op σ f x (m : G j) = r • op σ 1 x (m : G j) := by
  have h := mem_topSpace.1 m.2 _ hf x
  have hs : HahnSeries.single (0 : ℤ) r = r • (1 : LaurentSeries ℂ) := by
    ext d
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · simp [HahnSeries.coeff_single_of_ne hd, HahnSeries.coeff_one, hd]
  rw [op, TensorProduct.sub_tmul, map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero, hs,
    ← TensorProduct.smul_tmul', map_smul, map_smul, LinearMap.smul_apply] at h
  exact h

/-- **The functions at a node.**  Against a block, a family without poles at the two branches
acts on the insertion of `z` through its values there acting on `z`. -/
theorem comp_nodeInsert_comp_tupleAction {Q : InsertionData X (Option (Option ι))}
    {φ : Module.Dual ℂ (⨂[ℂ] j, H j)} (hφ : φ ∈ conformalBlocks Q ρ)
    {d : Option (Option ι) → LaurentSeries ℂ} (hd : d ∈ Q.expansions) {r s : ℂ}
    (hr : VanishesBelow 1 (d none - HahnSeries.single 0 r))
    (hs : VanishesBelow 1 (d (some none) - HahnSeries.single 0 s)) (x : g)
    (z : topSpace (ρ (some none)) ⊗[ℂ] topSpace (ρ none)) (t : ⨂[ℂ] i, H (some (some i))) :
    φ (nodeInsert ρ z (tupleAction (fun i => ρ (some (some i))) (fun i => d (some (some i))) x t))
      = -φ (nodeInsert ρ (factorsAction (topAction (ρ (some none))) (topAction (ρ none))
          (s • x, r • x) z) t) := by
  induction z with
  | zero => simp
  | tmul m m' =>
    have h := LinearMap.congr_fun ((mem_conformalBlocks_iff Q).1 hφ d hd x)
      (insertNone (m' : H none) (insertNone (H := fun j => H (some j)) (m : H (some none)) t))
    rw [LinearMap.comp_apply, tupleAction_insertNone,
      tupleAction_insertNone (H := fun j => H (some j)) (ρ := fun j => ρ (some j)),
      op_eq_smul_of_mem_topSpace hr x m', op_eq_smul_of_mem_topSpace hs x m,
      LinearMap.zero_apply] at h
    simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    simp only [nodeInsert_tmul, factorsAction_tmul, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, topAction_coe, SetLike.val_smul, smul_eq_mul]
    linear_combination h
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, neg_add]

/-- **An invariant vector gives a block of the glued curve.** -/
theorem comp_nodeInsert_mem_dualAnnihilator {Q : InsertionData X (Option (Option ι))}
    {φ : Module.Dual ℂ (⨂[ℂ] j, H j)} (hφ : φ ∈ conformalBlocks Q ρ)
    {z : topSpace (ρ (some none)) ⊗[ℂ] topSpace (ρ none)}
    (hz : ∀ x, factorsAction (topAction (ρ (some none))) (topAction (ρ none)) (x, x) z = 0) :
    φ ∘ₗ nodeInsert ρ z ∈ (tupleRelations (fun i => ρ (some (some i)))
      (nodeTuples Q ⊔ ℂ ∙ 1)).dualAnnihilator := by
  rw [mem_dualAnnihilator_tupleRelations]
  intro c hc x
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hc
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
  obtain ⟨c', ⟨d, hd, hd0, hdc⟩, hc0, hcu⟩ := hu
  have h1 : ∀ {f : LaurentSeries ℂ}, VanishesBelow 1 f →
      VanishesBelow 1 (f + r •
          (1 : LaurentSeries ℂ) - HahnSeries.single 0 r) := fun {f} hf k hk => by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hf 0 hk]
    · simp [hf k hk, HahnSeries.coeff_single_of_ne hk0, HahnSeries.coeff_one, hk0]
  refine LinearMap.ext fun t => ?_
  have h := comp_nodeInsert_comp_tupleAction hφ
    (d := d + r • (1 : Option (Option ι) → LaurentSeries ℂ))
    (add_mem hd (Submodule.smul_mem _ r Q.one_mem_expansions)) (r := r) (s := r)
    (h1 hd0) (by simpa [hdc] using h1 hc0) x z t
  have hc : (fun i => (d + r • (1 : Option (Option ι) → LaurentSeries ℂ)) (some (some i))) =
      u + r • (1 : ι → LaurentSeries ℂ) :=
    funext fun i => by simp [hdc, hcu]
  rw [hc, show ((r • x, r • x) : g × g) = r • (x, x) from rfl, map_smul, LinearMap.smul_apply,
    hz, smul_zero, map_zero, LinearMap.zero_apply, map_zero, neg_zero] at h
  exact h

/-- **The forms of a block at a node.**  Insertion in a block intertwines two copies of `g` on the
top levels with their action on the forms killed by the functions vanishing at both branches. -/
theorem exists_pairForm {Q : InsertionData X (Option (Option ι))}
    {φ : Module.Dual ℂ (⨂[ℂ] j, H j)} (hφ : φ ∈ conformalBlocks Q ρ)
    {c₁ c₂ : ι → LaurentSeries ℂ} (hsp : IsSplitPair (nodeTuples Q) c₁ c₂)
    (hc₁ : ∃ c : vanishingPart Q.expansions 1,
      VanishesBelow 1 (newPart _ c - HahnSeries.single 0 1) ∧ c₁ = oldPart _ c)
    (hc₂ : ∃ d ∈ Q.expansions, VanishesBelow 1 (d none - HahnSeries.single 0 1) ∧
      VanishesBelow 1 (d (some none)) ∧ c₂ = fun i => d (some (some i))) :
    ∃ Ψ : topSpace (ρ (some none)) ⊗[ℂ] topSpace (ρ none) →ₗ[ℂ]
        Module.Dual ℂ ((⨂[ℂ] i, H (some (some i))) ⧸
          tupleRelations (fun i => ρ (some (some i))) (nodeTuples Q)),
      (∀ u t, Ψ u (Submodule.Quotient.mk t) = φ (nodeInsert ρ u t)) ∧
      ∀ p u, (splitAction (fun i => ρ (some (some i))) hsp).contragredient p (Ψ u) =
        Ψ (factorsAction (topAction (ρ (some none))) (topAction (ρ none)) p u) := by
  set R := tupleRelations (fun i => ρ (some (some i))) (nodeTuples Q)
  have hkill : ∀ u, R ≤ LinearMap.ker (φ ∘ₗ nodeInsert ρ u) := fun u => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, ⟨c', ⟨d, hd, hd0, hdc⟩, hc0, hcy⟩, x, t, rfl⟩
    have h := comp_nodeInsert_comp_tupleAction hφ hd (r := 0) (s := 0)
      (by simpa using hd0) (by simpa [hdc] using hc0) x u t
    rw [show (fun i => d (some (some i))) = y from funext fun i => by rw [hdc, hcy],
      show ((0 : ℂ) • x, (0 : ℂ) • x) = (0 : g × g) by simp, map_zero, LinearMap.zero_apply,
      map_zero, LinearMap.zero_apply, map_zero, neg_zero] at h
    exact h
  let Ψ : topSpace (ρ (some none)) ⊗[ℂ] topSpace (ρ none) →ₗ[ℂ]
      Module.Dual ℂ ((⨂[ℂ] i, H (some (some i))) ⧸ R) :=
    { toFun := fun u => R.liftQ _ (hkill u)
      map_add' := fun u u' => Submodule.linearMap_qext R (LinearMap.ext fun t => by simp)
      map_smul' := fun r u => Submodule.linearMap_qext R (LinearMap.ext fun t => by simp) }
  have hΨ : ∀ u t, Ψ u (Submodule.Quotient.mk t) = φ (nodeInsert ρ u t) := fun u t => rfl
  refine ⟨Ψ, hΨ, fun ⟨x, y⟩ u => Submodule.linearMap_qext R (LinearMap.ext fun t => ?_)⟩
  obtain ⟨c, hc, rfl⟩ := hc₁
  obtain ⟨d, hd, hd1, hd2, rfl⟩ := hc₂
  obtain ⟨d₁, hd₁, hd₁0, hd₁c⟩ := c.2
  have h1 := comp_nodeInsert_comp_tupleAction hφ hd₁ (r := 0) (s := 1)
    (by simpa using hd₁0) (by rw [hd₁c]; exact hc) x u t
  have h2 := comp_nodeInsert_comp_tupleAction hφ hd (r := 1) (s := 0)
    hd1 (by simpa using hd2) y u t
  simp only [zero_smul, one_smul] at h1 h2
  rw [show (fun i => d₁ (some (some i))) = oldPart _ c from
    funext fun i => hd₁c (some i)] at h1
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, contragredient_splitAction_mk (ρ := ρ) hsp,
    LinearMap.comp_apply, Submodule.mkQ_apply, hΨ, hΨ, hΨ, h1, h2,
    show ((x, y) : g × g) = (x, 0) + (0, y) by simp, map_add, LinearMap.add_apply, map_add,
    LinearMap.add_apply, map_add]
  ring

end Insert

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

section Injective

variable {H : Option (Option ι) → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  (ρ : ∀ j, LevelModule hκ hκs (K : ℂ) (H j))
  (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace)
  {lab : Option (Option ι) → Fin (n + 1) → ℕ} {v : ∀ j, H j}
  (hρ : ∀ j, IsIntegrableModule (ρ j) (lab j) (v j))

include htr hρ

omit htr in
/-- A block is determined by its values at the highest vectors of the two branches. -/
theorem eq_zero_of_insertNone_highest {Q : InsertionData X (Option (Option ι))}
    {φ : Module.Dual ℂ (⨂[ℂ] j, H j)} (hφ : φ ∈ conformalBlocks Q ρ)
    (h : ∀ t, φ (insertNone (v none)
      (insertNone (H := fun j => H (some j)) (v (some none)) t)) = 0) : φ = 0 := by
  have hA := isHighestVector_of_highestWeight (ρ (some none)) (hρ _).pos (hρ _).upper
    (hρ _).weight
  have hB := isHighestVector_of_highestWeight (ρ none) (hρ none).pos (hρ none).upper
    (hρ none).weight
  have hgen : ∀ j, ∀ S : Submodule ℂ (H j), v j ∈ S →
      (∀ f x, ∀ m ∈ S, op (ρ j) f x m ∈ S) → S = ⊤ :=
    fun j => eq_top_of_op_mem _ (hρ j).gen
  have hann := (((mem_conformalBlocks_option Q).1 hφ).isHighestBlock hB).mem_dualAnnihilator
  have hins : φ ∘ₗ insertNone (v none) = 0 :=
    eq_of_insertNone_eq hA.kill (hgen (some none)) hann (zero_mem _) fun t => by simpa using h t
  refine ext_insertNone fun m t => ?_
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (?_ : insertNone.compr₂ φ = insertNone.compr₂ (0 : Module.Dual ℂ (⨂[ℂ] j, H j))) m) t
  exact ((mem_conformalBlocks_option Q).1 hφ).ext Q.isExpansionSpace_expansions.isExpansionIdeal
    ((mem_conformalBlocks_option Q).1 (zero_mem _)) hB.kill (hgen none)
    (hins.trans (LinearMap.zero_comp _).symm)

/-- **Insertion of top levels is injective** at a non-zero block. -/
theorem nodeInsert_injective {Q : InsertionData X (Option (Option ι))}
    {φ : Module.Dual ℂ (⨂[ℂ] j, H j)} (hφ : φ ∈ conformalBlocks Q ρ) (hφ0 : φ ≠ 0)
    {z : topSpace (ρ (some none)) ⊗[ℂ] topSpace (ρ none)}
    (hz : ∀ t, φ (nodeInsert ρ z t) = 0) : z = 0 := by
  have hA := hρ (some none)
  have hB := hρ none
  have := finite_topSpace htr hA
  have := finite_topSpace htr hB
  let T := topPairAction (ρ (some none)) (ρ none)
  obtain ⟨e, he, he0, hea, -⟩ := exists_splitPair Q
  let U : Submodule ℂ (topSpace (ρ (some none)) ⊗[ℂ] topSpace (ρ none)) :=
    LinearMap.ker (φ.compRight ℂ ∘ₗ nodeInsert ρ)
  have hmem : ∀ w, w ∈ U ↔ ∀ t, φ (nodeInsert ρ w t) = 0 := fun w =>
    ⟨fun hw t => LinearMap.congr_fun hw t, fun hw => LinearMap.ext hw⟩
  have hst : ∀ p q, ∀ w ∈ U, T (p, q) w ∈ U := by
    intro p q w hw
    have h1 : (1 : Option (Option ι) → LaurentSeries ℂ) - e ∈ Q.expansions :=
      sub_mem Q.one_mem_expansions he
    have hsingle : ∀ f : LaurentSeries ℂ, f - HahnSeries.single 0 (0 : ℂ) = f := fun f => by simp
    have hp : T (p, 0) w ∈ U := (hmem _).2 fun t => by
      have h := comp_nodeInsert_comp_tupleAction hφ h1 (r := 0) (s := 1) (x := p)
        (by rw [hsingle, Pi.sub_apply, Pi.one_apply, ← HahnSeries.single_zero_one]
            intro k hk
            rw [← neg_sub, HahnSeries.coeff_neg, he0 k hk, neg_zero])
        (by rw [Pi.sub_apply, Pi.one_apply, HahnSeries.single_zero_one, sub_sub_cancel_left]
            intro k hk
            rw [HahnSeries.coeff_neg, hea k hk, neg_zero]) w t
      rw [(hmem w).1 hw, eq_comm, neg_eq_zero, zero_smul, one_smul] at h
      exact h
    have hq : T (0, q) w ∈ U := (hmem _).2 fun t => by
      have h := comp_nodeInsert_comp_tupleAction hφ he (r := 1) (s := 0) (x := q) he0
        (by rwa [hsingle]) w t
      rw [(hmem w).1 hw, eq_comm, neg_eq_zero, zero_smul, one_smul] at h
      exact h
    rw [show (p, q) = (p, 0) + (0, q) by simp, map_add, LinearMap.add_apply]
    exact add_mem hp hq
  by_contra hz0
  obtain ⟨u, hu, hu0, hur, c, d, hcd⟩ := exists_raised_weight (A := T) (S := U)
    (fun h => hz0 ((Submodule.mem_bot ℂ).1 (h ▸ (hmem z).2 hz)))
    (fun i j hij _ w hw => ⟨hst _ _ w hw, hst _ _ w hw⟩) fun p _ q _ w hw => hst p q w hw
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (mem_span_of_raised_pair htr hA hB hur hcd)
  refine hφ0 (eq_zero_of_insertNone_highest ρ hρ hφ fun t => ?_)
  exact (hmem _).1 ((Submodule.smul_mem_iff U (left_ne_zero_of_smul hu0)).1 hu) t

/-- **The isotypic part of a weight.**  The raised vectors with a weight among the forms of a
block at a node have the weight of the first branch in the first copy. -/
theorem eq_of_isPairWeight_range {Q : InsertionData X (Option (Option ι))}
    {φ : Module.Dual ℂ (⨂[ℂ] j, H j)} (hφ : φ ∈ conformalBlocks Q ρ)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {C : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W}
    {Ψ : topSpace (ρ (some none)) ⊗[ℂ] topSpace (ρ none) →ₗ[ℂ] W}
    (hΨ0 : ∀ u, Ψ u = 0 ↔ ∀ t, φ (nodeInsert ρ u t) = 0)
    (hΨ : ∀ p u, C p (Ψ u) = Ψ (topPairAction (ρ (some none)) (ρ none) p u))
    {w : W} (hw : w ∈ LinearMap.range Ψ) (hw0 : w ≠ 0) (hwr : w ∈ raised C)
    {c d : Fin (n + 1) → ℕ}
    (hcd : IsPairWeight C (fun i => (c i : ℂ)) (fun i => (d i : ℂ)) w) :
    c = lab (some none) := by
  obtain ⟨u, rfl⟩ := hw
  have hφ0 : φ ≠ 0 := fun h => hw0 ((hΨ0 u).2 fun t => by rw [h, LinearMap.zero_apply])
  have hinj : Function.Injective Ψ := (injective_iff_map_eq_zero _).2 fun y hy =>
    nodeInsert_injective ρ htr hρ hφ hφ0 ((hΨ0 y).1 hy)
  have hA := hρ (some none)
  have hB := hρ none
  obtain ⟨hu₁, hu₂⟩ := highest_tmul_mem_raised hA hB
  have hur : u ∈ raised (topPairAction (ρ (some none)) (ρ none)) := mem_raised.2 fun i j hij hlt =>
    ⟨hinj (by rw [← hΨ, (mem_raised.1 hwr i j hij hlt).1, map_zero]),
      hinj (by rw [← hΨ, (mem_raised.1 hwr i j hij hlt).2, map_zero])⟩
  have huw : IsPairWeight (topPairAction (ρ (some none)) (ρ none)) (fun i => (c i : ℂ))
      (fun i => (d i : ℂ)) u := fun i =>
    ⟨hinj (by rw [← hΨ, (hcd i).1, map_smul]), hinj (by rw [← hΨ, (hcd i).2, map_smul])⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (mem_span_of_raised_pair htr hA hB hur huw)
  have hr : r ≠ 0 := fun h => hw0 (by rw [h, zero_smul, map_zero])
  refine funext fun i => ?_
  have h := (huw i).1
  rw [map_smul, (hu₂ i).1, smul_smul, smul_smul, mul_comm r] at h
  exact (Nat.cast_injective (mul_right_cancel₀ hr
    (smul_left_injective ℂ (highest_tmul_ne_zero hA hB) h))).symm

end Injective

variable {L : LevelLabel n K → Type*} [∀ a, AddCommGroup (L a)] [∀ a, Module ℂ (L a)]

/-- **Factorisation by insertion.**  For vectors `z a`, killed by the diagonal and not zero, of
the top levels of `a` and of its dual, the sum of the insertions identifies the product of the
blocks of the normalised curve with the blocks of the glued curve. -/
theorem exists_nodalBlocks_equiv_pi_nodeInsert (Q : InsertionData X (Option (Option ι)))
    (π : ∀ a, LevelModule hκ hκs (K : ℂ) (L a))
    (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace) {v : ∀ a, L a}
    (hπ : ∀ a, IsIntegrableModule (π a) a.1 (v a)) (lab : ι → LevelLabel n K)
    (z : ∀ a : LevelLabel n K, topSpace (π a) ⊗[ℂ] topSpace (π a.rev))
    (hz : ∀ a, z a ∈ diagInvariants (topPairAction (π a) (π a.rev))) (hz0 : ∀ a, z a ≠ 0) :
    ∃ (_ : Fintype (LevelLabel n K))
      (E : (∀ a : LevelLabel n K, conformalBlocks Q fun j => π (nodeLabels lab a j)) ≃ₗ[ℂ]
        (tupleRelations (fun i => π (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)).dualAnnihilator),
      ∀ φ, (E φ).1 = ∑ a : LevelLabel n K,
        (φ a).1 ∘ₗ nodeInsert (fun j => π (nodeLabels lab a j)) (z a) := by
  classical
  have : Finite (LevelLabel n K) := Finite.of_injective
    (fun a i => (⟨a.1 i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans a.2)⟩ :
        Fin (K + 1)))
    fun a b h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  have := Fintype.ofFinite (LevelLabel n K)
  let N : ∀ a : LevelLabel n K, conformalBlocks Q (fun j => π (nodeLabels lab a j)) →ₗ[ℂ]
      Module.Dual ℂ (⨂[ℂ] i, L (lab i)) := fun a =>
    (nodeInsert (fun j => π (nodeLabels lab a j)) (z a)).dualMap ∘ₗ Submodule.subtype _
  have hN : ∀ a φ, N a φ ∈
      (tupleRelations (fun i => π (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)).dualAnnihilator := fun a φ =>
    comp_nodeInsert_mem_dualAnnihilator (ρ := fun j => π (nodeLabels lab a j)) (Q := Q) φ.2
      (z := z a) (mem_diagInvariants.1 (hz a))
  let F : (∀ a, conformalBlocks Q fun j => π (nodeLabels lab a j)) →ₗ[ℂ]
      (tupleRelations (fun i => π (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)).dualAnnihilator :=
    ∑ a, LinearMap.codRestrict _ (N a) (hN a) ∘ₗ LinearMap.proj a
  have hF : ∀ φ, (F φ).1 = ∑ a : LevelLabel n K,
      (φ a).1 ∘ₗ nodeInsert (fun j => π (nodeLabels lab a j)) (z a) := fun φ => by
    simp only [F, LinearMap.sum_apply, Submodule.coe_sum]
    rfl
  obtain ⟨e⟩ := exists_nodalBlocks_equiv_pi Q π htr hπ lab
  let a₀ : LevelLabel n K := ⟨0, by simp⟩
  obtain ⟨c₁, c₂, hsp, hc₁, hc₂, -, -⟩ := exists_nodeAction Q fun j => π (nodeLabels lab a₀ j)
  set R := tupleRelations (fun i => π (lab i)) (nodeTuples Q)
  have hfin : Module.Finite ℂ ((⨂[ℂ] i, L (lab i)) ⧸ R) :=
    finite_quotient_nodeTuples Q (fun j => π (nodeLabels lab a₀ j)) htr (v := fun i => v (lab i))
      fun i => hπ (lab i)
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro φ h0
    choose Ψ hΨ heq using fun a => exists_pairForm (ρ := fun j => π (nodeLabels lab a j))
      (φ a).2 hsp hc₁ hc₂
    have hΨ0 : ∀ a u, Ψ a u = 0 ↔
        ∀ t, (φ a).1 (nodeInsert (fun j => π (nodeLabels lab a j)) u t) = 0 := fun a u =>
      ⟨fun h t => (hΨ a u t).symm.trans (LinearMap.congr_fun h (Submodule.Quotient.mk t)),
        fun h => Submodule.linearMap_qext R (LinearMap.ext fun t => (hΨ a u t).trans (h t))⟩
    have hsum : ∑ a, Ψ a (z a) = (0 : Module.Dual ℂ ((⨂[ℂ] i, L (lab i)) ⧸ R)) :=
      Submodule.linearMap_qext R (LinearMap.ext fun t => by
        have h := LinearMap.congr_fun ((hF φ).symm.trans (congrArg Subtype.val h0)) t
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_zero,
          LinearMap.zero_apply, Submodule.mkQ_apply] at h ⊢
        exact (LinearMap.sum_apply _ _ _).trans
          ((Finset.sum_congr rfl fun a _ => hΨ a (z a) t).trans h))
    have hzero := eq_zero_of_sum_eq_zero
      (A := (splitAction (fun i => π (lab i)) hsp).contragredient)
      (lam := fun a : LevelLabel n K => a.1) (S := fun a => LinearMap.range (Ψ a))
      Subtype.val_injective
      (fun a p => by
        rintro _ ⟨u, rfl⟩
        exact ⟨_, (heq a p u).symm⟩)
      (fun a w hw hw0 hwr c d hcd => eq_of_isPairWeight_range
        (fun j => π (nodeLabels lab a j)) htr (fun j => hπ (nodeLabels lab a j)) (φ a).2
        (hΨ0 a) (heq a) hw hw0 hwr hcd)
      Finset.univ (fun a => Ψ a (z a)) (fun a _ => ⟨_, rfl⟩) hsum
    funext a
    by_contra hne
    exact hz0 a (nodeInsert_injective (fun j => π (nodeLabels lab a j)) htr
      (fun j => hπ (nodeLabels lab a j)) (φ a).2 (fun h => hne (Subtype.ext h))
      ((hΨ0 a (z a)).1 (hzero a (Finset.mem_univ a))))
  have := Module.Finite.equiv R.dualQuotEquivDualAnnihilator
  have : FiniteDimensional ℂ
      (tupleRelations (fun i => π (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)).dualAnnihilator :=
    Submodule.finiteDimensional_of_le (S₂ := R.dualAnnihilator)
      (Submodule.dualAnnihilator_anti (tupleRelations_mono _ le_sup_left))
  have := Module.Finite.equiv e
  exact ⟨inferInstance, LinearEquiv.ofBijective F ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm.finrank_eq).1 hinj⟩, hF⟩

end FarTopology.ConformalBlocks
