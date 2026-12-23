/-
Forms on a curve with two branches as pairings with values in forms at the other points.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Jets
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Leading

/-!
# Blocks at two branches

A block at points labelled by `Option (Option ι)` takes a pair of vectors at the two branches to a
form at the other points.  When each branch shares its component with another point, any finite
jets at the branches are those of a function, so for a family of blocks whose modules at the other
points are one family, jets of loops act on these forms through one operator.

## Main definitions

* `FarTopology.ConformalBlocks.branchForm`: the pairing of a block at the branches.

## Main results

* `FarTopology.ConformalBlocks.eq_zero_of_sum_branchForm`: independence at the leading terms.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Form

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : Option (Option ι) → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  (σ : ∀ j, LevelModule hκ hκs ℓ (H j))
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  (τ : ∀ i, LevelModule hκ hκs ℓ (W i))

/-- The pairing at the two branches of a form, its values read on other modules at the other
points. -/
def branchForm (φ : Module.Dual ℂ (⨂[ℂ] j, H j)) (e : ∀ i, H (some (some i)) ≃ₗ[ℂ] W i) :
    H (some none) ⊗[ℂ] H none →ₗ[ℂ] Module.Dual ℂ (⨂[ℂ] i, W i) :=
  LinearMap.lcomp ℂ ℂ (PiTensorProduct.congr e).symm.toLinearMap ∘ₗ
    (branchInsert H).compr₂ φ

omit [Fintype ι] in
/-- The value of the pairing at the branches. -/
@[simp]
theorem branchForm_apply (φ : Module.Dual ℂ (⨂[ℂ] j, H j))
    (e : ∀ i, H (some (some i)) ≃ₗ[ℂ] W i) (z : H (some none) ⊗[ℂ] H none)
    (t : ⨂[ℂ] i, W i) :
    branchForm φ e z t = φ (branchInsert H z ((PiTensorProduct.congr e).symm t)) :=
  rfl

/-- A tuple of loops on tensors put at the branches. -/
theorem tupleAction_branchInsert (c : Option (Option ι) → LaurentSeries ℂ) (x : g)
    (m : H (some none)) (m' : H none) (t : ⨂[ℂ] i, H (some (some i))) :
    tupleAction σ c x (branchInsert H (m ⊗ₜ m') t) =
      branchInsert H (op (σ (some none)) (c (some none)) x m ⊗ₜ m' +
        m ⊗ₜ op (σ none) (c none) x m') t +
      branchInsert H (m ⊗ₜ m')
        (tupleAction (fun i => σ (some (some i))) (fun i => c (some (some i))) x t) := by
  rw [branchInsert_tmul, tupleAction_insertNone,
    tupleAction_insertNone (H := fun j => H (some j)) (fun j => σ (some j)), map_add, map_add,
    LinearMap.add_apply, branchInsert_tmul, branchInsert_tmul, branchInsert_tmul]
  abel

/-- Intertwiners at the points carry the action of a tuple of loops. -/
theorem congr_symm_tupleAction {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℂ (G i)]
    (π : ∀ i, LevelModule hκ hκs ℓ (G i)) (e : ∀ i, G i ≃ₗ[ℂ] W i)
    (he : ∀ i u w, e i ((π i).toLieHom u w) = (τ i).toLieHom u (e i w))
    (c : ι → LaurentSeries ℂ) (x : g) (t : ⨂[ℂ] i, W i) :
    tupleAction π c x ((PiTensorProduct.congr e).symm t) =
      (PiTensorProduct.congr e).symm (tupleAction τ c x t) := by
  refine (LinearEquiv.eq_symm_apply _).2 ?_
  obtain ⟨t, rfl⟩ := (PiTensorProduct.congr e).surjective t
  rw [LinearEquiv.symm_apply_apply, tupleAction_apply, tupleAction_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => congr_map_update π τ e he i _ t

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- **Jets act on the pairing of a block through one operator**, which depends on the jets and
the modules at the other points only. -/
theorem exists_branchForm_op (Q : InsertionData X (Option (Option ι)))
    (ha : ∃ i, Q.point (some (some i)) ∈ connectedComponent (Q.point (some none)))
    (hb : ∃ i, Q.point (some (some i)) ∈ connectedComponent (Q.point none))
    (N : ℤ) (f h : LaurentSeries ℂ) (x : g) :
    ∃ T : Module.End ℂ (⨂[ℂ] i, W i), ∀ {H : Option (Option ι) → Type*}
      [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)] (σ : ∀ j, LevelModule hκ hκs ℓ (H j))
      (e : ∀ i, H (some (some i)) ≃ₗ[ℂ] W i),
      (∀ i u w, e i ((σ (some (some i))).toLieHom u w) = (τ i).toLieHom u (e i w)) →
      ∀ φ ∈ (conformalRelations Q σ).dualAnnihilator, ∀ (m : H (some none)) (m' : H none),
        (∀ k, VanishesBelow N k → ∀ y, op (σ (some none)) k y m = 0) →
        (∀ k, VanishesBelow N k → ∀ y, op (σ none) k y m' = 0) →
          branchForm φ e (op (σ (some none)) f x m ⊗ₜ m' + m ⊗ₜ op (σ none) h x m') =
            branchForm φ e (m ⊗ₜ m') ∘ₗ T := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := hb
  obtain ⟨c, hc, hca, hcb⟩ := exists_expansions_jets Q (a := some none) (b := none)
    (Option.some_ne_none none) ⟨_, by simp, by simp, hi⟩ ⟨_, by simp, by simp, hk⟩ f h N
  refine ⟨-tupleAction τ (fun i => c (some (some i))) x, ?_⟩
  intro H _ _ σ e he φ hφ m m' hm hm'
  refine LinearMap.ext fun t => ?_
  have hjet : ∀ {j : Option (Option ι)} {f' : LaurentSeries ℂ} {w : H j},
      VanishesBelow N (c j - f') → (∀ k, VanishesBelow N k → ∀ y, op (σ j) k y w = 0) →
        op (σ j) (c j) x w = op (σ j) f' x w := fun {j f' w} hv hw => by
    have h0 := hw _ hv x
    rwa [op, TensorProduct.sub_tmul, map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
  rw [conformalRelations_eq_tupleRelations, mem_dualAnnihilator_tupleRelations] at hφ
  have h0 := LinearMap.congr_fun (hφ c hc x)
    (branchInsert H (m ⊗ₜ m') ((PiTensorProduct.congr e).symm t))
  rw [LinearMap.comp_apply, tupleAction_branchInsert, hjet hca hm, hjet hcb hm',
    congr_symm_tupleAction τ (fun i => σ (some (some i))) e he, map_add, LinearMap.zero_apply]
    at h0
  rw [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, branchForm_apply, branchForm_apply]
  exact eq_neg_of_add_eq_zero_left h0

end Form

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} {H : α → Option (Option ι) → Type*}
  [∀ a j, AddCommGroup (H a j)] [∀ a j, Module ℂ (H a j)]
  {σ : ∀ a j, LevelModule hκ hκs (K : ℂ) (H a j)}
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {τ : ∀ i, LevelModule hκ hκs (K : ℂ) (W i)}

/-- **Independence of the blocks at the leading terms.**  Let each branch share its component with
another point and let the weights at the first branch differ.  If the sum of the blocks at
non-zero tensors of the top levels at the branches vanishes, the blocks vanish. -/
theorem eq_zero_of_sum_branchForm (Q : InsertionData X (Option (Option ι)))
    (ha : ∃ i, Q.point (some (some i)) ∈ connectedComponent (Q.point (some none)))
    (hb : ∃ i, Q.point (some (some i)) ∈ connectedComponent (Q.point none))
    (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace)
    {lam lam' : α → Fin (n + 1) → ℕ} {v : ∀ a, H a (some none)} {v' : ∀ a, H a none}
    (hv : ∀ a, IsIntegrableModule (σ a (some none)) (lam a) (v a))
    (hv' : ∀ a, IsIntegrableModule (σ a none) (lam' a) (v' a))
    (e : ∀ a i, H a (some (some i)) ≃ₗ[ℂ] W i)
    (he : ∀ a i u w, e a i ((σ a (some (some i))).toLieHom u w) = (τ i).toLieHom u (e a i w))
    (φ : ∀ a, Module.Dual ℂ (⨂[ℂ] j, H a j))
    (hφ : ∀ a, φ a ∈ (conformalRelations Q (σ a)).dualAnnihilator)
    (hlam : Function.Injective lam) (s : Finset α)
    (z : ∀ a, topSpace (σ a (some none)) ⊗[ℂ] topSpace (σ a none)) (hz : ∀ a ∈ s, z a ≠ 0)
    (h : ∑ a ∈ s, branchForm (φ a) (e a) (topInclusion (σ a (some none)) (σ a none) (z a)) = 0) :
    ∀ a ∈ s, φ a = 0 := by
  intro a ha'
  have h0 : branchForm (φ a) (e a) = 0 :=
    eq_zero_of_sum_pairing_top (F := fun a => branchForm (φ a) (e a))
      (fun N f h x => (exists_branchForm_op τ Q ha hb N f h x).imp fun T hT a m m' hm hm' =>
        hT (σ a) (e a) (he a) (φ a) (hφ a) m m' hm hm')
      hv hv' htr hlam s z hz h a ha'
  refine ext_insertNone fun m' t => ?_
  suffices h1 : φ a ∘ₗ insertNone m' = 0 from LinearMap.congr_fun h1 t
  refine ext_insertNone (H := fun j => H a (some j)) fun m t => ?_
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 (m ⊗ₜ m'))
    (PiTensorProduct.congr (e a) t)
  rw [branchForm_apply, LinearEquiv.symm_apply_apply] at h1
  exact h1

end FarTopology.ConformalBlocks
