import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.BlockInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ColourPlaces
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.TopVectors
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Weights
import Canon.Other.Proofs.Lemmas.LinearAlgebra.TensorPower.Fibres

/-!
# The part of given colours and weight of a tensor power

Let a module be split by equivariant projections into colours. The sum over a set of colourings of
the places of the products of their projections commutes with the action at every place and, when
the exchanges permute the colourings, with the braid operators. The vectors of weight `μ` that it
fixes are spanned by the pure tensors of weight vectors of the colours with these colourings and
weights of sum `μ`.

## Main definitions

* `Canon.FiniteType.KZ.colourSet`: the colourings by colours of a set with given weights up to
  order.
* `Canon.FiniteType.KZ.colourPart`: the sum of the products of the projections.

## Main results

* `Canon.FiniteType.KZ.mem_labelledSpan_iff_colourPart`
* `Canon.FiniteType.KZ.commute_colourPart_assocBraid`
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open SerreAlgebra WeightRepresentation

section Colourings

variable {R W : Type*} [Fintype R] {n : ℕ} {w : R → W} {S : Set R} {col : Fin n → W}

open Classical in
/-- The colourings by colours in `S` whose weights are `col` up to order. -/
def colourSet (w : R → W) (S : Set R) (col : Fin n → W) : Finset (Fin n → R) :=
  Finset.univ.filter fun r => (∀ j, r j ∈ S) ∧ ((List.ofFn r).map w).Perm (List.ofFn col)

/-- Membership of the set of colourings. -/
theorem mem_colourSet {r : Fin n → R} :
    r ∈ colourSet w S col ↔ (∀ j, r j ∈ S) ∧ ((List.ofFn r).map w).Perm (List.ofFn col) := by
  simp [colourSet]

/-- A permutation of the places keeps the colourings. -/
theorem comp_perm_mem_colourSet (σ : Equiv.Perm (Fin n)) {r : Fin n → R}
    (h : r ∈ colourSet w S col) : r ∘ σ ∈ colourSet w S col := by
  rw [mem_colourSet] at h ⊢
  exact ⟨fun j => h.1 (σ j), ((Equiv.Perm.ofFn_comp_perm σ r).map w).trans h.2⟩

/-- Sums over the colourings are invariant under permutations of the places. -/
theorem sum_colourSet_comp_perm {A : Type*} [AddCommMonoid A] (σ : Equiv.Perm (Fin n))
    (g : (Fin n → R) → A) :
    ∑ r ∈ colourSet w S col, g (r ∘ σ) = ∑ r ∈ colourSet w S col, g r :=
  Finset.sum_nbij' (fun r => r ∘ σ) (fun r => r ∘ σ.symm)
    (fun r hr => comp_perm_mem_colourSet σ hr) (fun r hr => comp_perm_mem_colourSet σ.symm hr)
    (fun r _ => by funext j; simp) (fun r _ => by funext j; simp) fun r _ => rfl

end Colourings

variable {V : Type} [AddCommGroup V] [Module ℂ V] {R : Type} {n : ℕ}

/-- The sum over the colourings in `F` of the products of their projections. -/
def colourPart (piV : R → Module.End ℂ V) (F : Finset (Fin n → R)) :
    Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  ∑ r ∈ F, PiTensorProduct.map fun j => piV (r j)

variable {piV : R → Module.End ℂ V} {S : Set R} {F : Finset (Fin n → R)}
  (hF : ∀ r ∈ F, ∀ j, r j ∈ S)
  (hid : ∀ r ∈ S, piV r * piV r = piV r)
  (horth : ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → piV r * piV r' = 0)

include hF horth in
/-- The projection on coloured pure tensors. -/
theorem colourPart_tprod [DecidableEq R] {r : Fin n → R} (hr : ∀ j, r j ∈ S) {u : Fin n → V}
    (hu : ∀ j, piV (r j) (u j) = u j) :
    colourPart piV F (PiTensorProduct.tprod ℂ u) =
      if r ∈ F then PiTensorProduct.tprod ℂ u else 0 := by
  have key : ∀ r' ∈ F, PiTensorProduct.map (fun j => piV (r' j)) (PiTensorProduct.tprod ℂ u) =
      if r' = r then PiTensorProduct.tprod ℂ u else 0 := fun r' h' => by
    rw [PiTensorProduct.map_tprod]
    split_ifs with e
    · subst e; rw [funext hu]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 e
      refine MultilinearMap.map_coord_zero _ j ?_
      rw [← hu j, ← Module.End.mul_apply, horth _ (hF r' h' j) _ (hr j) hj, LinearMap.zero_apply]
  rw [colourPart, LinearMap.sum_apply, Finset.sum_congr rfl key, Finset.sum_ite_eq']

include hF horth hid in
/-- The projection is idempotent. -/
theorem colourPart_mul_self : colourPart piV F * colourPart piV F = colourPart piV F := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  have e : colourPart piV F (PiTensorProduct.tprod ℂ v) =
      ∑ r ∈ F, PiTensorProduct.tprod ℂ fun j => piV (r j) (v j) := by
    simp [colourPart, PiTensorProduct.map_tprod]
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [colourPart_tprod hF horth (hF r hr) (fun j => by
    rw [← Module.End.mul_apply, hid _ (hF r hr j)]), if_pos hr]

variable {I : Type} [DecidableEq I] {D : CartanDatum I} [LieRingModule (D.lieAlgebra ℂ) V]
  [LieModule ℂ (D.lieAlgebra ℂ) V]
  (hequiv : ∀ r ∈ S, ∀ (x : D.lieAlgebra ℂ) v, piV r ⁅x, v⁆ = ⁅x, piV r v⁆)

include hF hequiv in
/-- The projection commutes with the action at every place. -/
theorem commute_colourPart_placeLie (a : Fin n) (x : D.lieAlgebra ℂ) :
    Commute (colourPart piV F) (placeLie (D.lieAlgebra ℂ) V a x) :=
  Commute.sum_left _ _ _ fun r hr => map_commute_placeLie (hequiv _ (hF r hr a)) x

include hF hequiv in
/-- The projection commutes with the braid operators when the exchanges permute the colourings. -/
theorem commute_colourPart_assocBraid [FiniteDimensional ℂ V]
    {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {ℏ : ℂ} (hℏ : ℏ ∈ braidDomain V n t) (i : Fin (n - 1))
    (hperm : ∑ r ∈ F, PiTensorProduct.map (fun j => piV (r (placeSwap i j))) = colourPart piV F) :
    Commute (colourPart piV F) (assocBraid V t i ℏ) := by
  have hc := commute_colourPart_placeLie hF hequiv
  refine commute_assocBraidFrom hℏ (by simp) (Commute.symm ?_) ?_ ?_
  · rw [Commute, SemiconjBy, colourPart, Finset.mul_sum,
      Finset.sum_congr rfl fun r _ => exchange_mul_map i (fun j => piV (r j)), ← Finset.sum_mul,
      hperm, colourPart]
  · rw [blockSum_eq_pairProduct t (by simp)]
    exact commute_pairProduct_of_forall (fun x => Commute.sum_right _ _ _ fun a _ => hc a x)
      (fun x => Commute.sum_right _ _ _ fun a _ => hc a x) t
  · rw [chord_eq_pairProduct t (left_ne_right i)]
    exact commute_pairProduct_of_forall (hc _) (hc _) t

variable [FiniteDimensional ℂ V]

include hF horth hid hequiv in
open Classical in
/-- The part of given colours and weight is the fixed space of the projection in that weight. -/
theorem mem_labelledSpan_iff_colourPart [Fintype R] (hD : D.IsFiniteType)
    (hsum : ∀ v, ∑ r with r ∈ S, piV r v = v) {μ : I → ℤ} {P : (Fin n → R × (I → ℤ)) → Prop}
    (hP : ∀ a, P a ↔ (fun j => (a j).1) ∈ F ∧ ∑ j, (a j).2 = μ) {u : ⨂[ℂ] _ : Fin n, V} :
    u ∈ labelledSpan (fun a : R × (I → ℤ) =>
        LinearMap.range (piV a.1) ⊓ lieWeightSpace (D := D) V a.2) P ↔
      (∀ i, blockLie D V Finset.univ (genH ℂ (Matrix.of D.a) i) u = (μ i : ℂ) • u) ∧
        colourPart piV F u = u := by
  set L := fun a : R × (I → ℤ) => LinearMap.range (piV a.1) ⊓ lieWeightSpace (D := D) V a.2
  have hfix : ∀ a, a.1 ∈ S → ∀ v ∈ L a, piV a.1 v = v := fun a ha v hv => by
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 hv.1
    rw [← Module.End.mul_apply, hid _ ha]
  have htprod : ∀ {a : Fin n → R × (I → ℤ)} {v : Fin n → V}, (∀ j, (a j).1 ∈ S) →
      (∀ j, v j ∈ L (a j)) →
      (∀ i, blockLie D V Finset.univ (genH ℂ (Matrix.of D.a) i) (PiTensorProduct.tprod ℂ v) =
          ((∑ j, (a j).2) i : ℂ) • PiTensorProduct.tprod ℂ v) ∧
        colourPart piV F (PiTensorProduct.tprod ℂ v) =
          if (fun j => (a j).1) ∈ F then PiTensorProduct.tprod ℂ v else 0 := fun {a v} ha hv =>
    ⟨fun i => by
      rw [Finset.sum_apply, Int.cast_sum]
      exact blockLie_tprod_of_eigen Finset.univ _ fun j _ => mem_lieWeightSpace.1 (hv j).2 i,
    colourPart_tprod hF horth ha fun j => hfix _ (ha j) _ (hv j)⟩
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, v, ha, hv, rfl⟩ := hu
      obtain ⟨haF, rfl⟩ := (hP a).1 ha
      obtain ⟨h₁, h₂⟩ := htprod (hF _ haF) hv
      exact ⟨h₁, h₂.trans (if_pos haF)⟩
    | zero => simp
    | add x y _ _ hx hy => exact ⟨fun i => by rw [map_add, hx.1, hy.1, smul_add],
        by rw [map_add, hx.2, hy.2]⟩
    | smul r x _ hx => exact ⟨fun i => by rw [map_smul, hx.1, smul_comm],
        by rw [map_smul, hx.2]⟩
  · rintro ⟨hμ, hQ⟩
    have hdec : ∀ v : V, v ∈ ⨆ a ∈ {a : R × (I → ℤ) | a.1 ∈ S}, L a := fun v => by
      rw [← hsum v]
      refine Submodule.sum_mem _ fun r hr => ?_
      have hr' : r ∈ S := (Finset.mem_filter.1 hr).2
      have hv : v ∈ ⨆ ν, lieWeightSpace (D := D) V ν :=
        (iSup_lieWeightSpace (V := V) hD).symm ▸ Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun v => piV r v ∈ _) hv (fun ν z hz => ?_)
        (by simp) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
      refine Submodule.mem_iSup_of_mem (r, ν) (Submodule.mem_iSup_of_mem hr'
        ⟨⟨z, rfl⟩, mem_lieWeightSpace.2 fun i => ?_⟩)
      change ⁅genH ℂ (Matrix.of D.a) i, piV r z⁆ = _
      rw [← hequiv r hr', ← map_smul]
      exact congrArg _ (mem_lieWeightSpace.1 hz i)
    set G : Submodule ℂ (⨂[ℂ] _ : Fin n, V) := labelledSpan L fun a => ∀ j, (a j).1 ∈ S
    have htop : ∀ T : Finset (Fin n), ∀ v : Fin n → V,
        (∀ j ∉ T, ∃ a : R × (I → ℤ), a.1 ∈ S ∧ v j ∈ L a) → PiTensorProduct.tprod ℂ v ∈ G := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro v hv
        choose a ha hva using fun j => hv j (Finset.notMem_empty j)
        exact tprod_mem_labelledSpan (Q := L) (P := fun a => ∀ j, (a j).1 ∈ S) (r := a) ha hva
      | insert j T hj ih =>
        intro v hv
        suffices h : ∀ z ∈ ⨆ a ∈ {a : R × (I → ℤ) | a.1 ∈ S}, L a,
            PiTensorProduct.tprod ℂ (update v j z) ∈ G by simpa using h (v j) (hdec _)
        intro z hz
        rw [iSup_subtype'] at hz
        refine Submodule.iSup_induction _
          (motive := fun z => PiTensorProduct.tprod ℂ (update v j z) ∈ G) hz
          (fun a z hz => ih _ fun k hk => ?_) (by simp)
          fun x y hx hy => by rw [MultilinearMap.map_update_add]; exact add_mem hx hy
        rcases eq_or_ne k j with rfl | hkj
        · exact ⟨a, a.2, by simpa using hz⟩
        · rw [update_of_ne hkj]
          exact hv k (by simp [hkj, hk])
    set W := (ofLieModule V hD).tensorPower n
    have hwt : ∀ {ν : I → ℤ} {x : ⨂[ℂ] _ : Fin n, V},
        (∀ i, blockLie D V Finset.univ (genH ℂ (Matrix.of D.a) i) x = (ν i : ℂ) • x) →
          (modulePowerEquiv V hD n).symm x ∈ W.weightSpace ν := fun {ν x} h =>
              mem_weightSpace_of_genH fun i => by
      refine (modulePowerEquiv V hD n).injective ?_
      simp only [W]
      rw [modulePowerEquiv_serreAction, LinearEquiv.apply_symm_apply, h i, map_smul,
        LinearEquiv.apply_symm_apply]
    have key : ∀ x ∈ G, (modulePowerEquiv V hD n) (W.weightProj μ
        ((modulePowerEquiv V hD n).symm (colourPart piV F x))) ∈
        labelledSpan L P := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, v, ha, hv, rfl⟩ := hx
        obtain ⟨h₁, h₂⟩ := htprod ha hv
        rw [h₂]
        split_ifs with haF
        swap
        · simp
        rcases eq_or_ne (∑ j, (a j).2) μ with e | e
        · rw [W.weightProj_self (e ▸ hwt h₁), LinearEquiv.apply_symm_apply]
          exact tprod_mem_labelledSpan ((hP a).2 ⟨haF, e⟩) hv
        · rw [W.weightProj_ne e (hwt h₁), map_zero]
          exact zero_mem _
      | zero => simp
      | add x y _ _ hx hy => simp only [map_add]; exact add_mem hx hy
      | smul r x _ hx => simp only [map_smul]; exact Submodule.smul_mem _ r hx
    have hall : ∀ y : ⨂[ℂ] _ : Fin n, V, y ∈ G := fun y => by
      induction y using PiTensorProduct.induction_on with
      | smul_tprod r v => exact G.smul_mem r (htop Finset.univ v fun j hj => by simp at hj)
      | add x y hx hy => exact G.add_mem hx hy
    have := key u (hall u)
    rwa [hQ, W.weightProj_self (hwt hμ), LinearEquiv.apply_symm_apply] at this

end Canon.FiniteType.KZ

end
