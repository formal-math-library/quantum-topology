import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CoreElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Merge
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Sandwich

/-!
# A bead between two merged legs is an inverse ribbon element modulo the core

When two legs joined by a bead are merged, the R-matrix sandwiches the merged leg. Moving an
element of the core across the R-matrix leaves an element of the square of the core, and the
sandwich of the balanced element is the ribbon element, which is central. So the bead becomes a
power of the inverse ribbon element of the merged leg times the core.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.exists_merge_crossing`: the crossing of merged legs.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {N : ℕ}

/-- An element in front of what a unit takes to a central multiple passes to its conjugate. -/
theorem sandwichLeg_mul_of_eq (U : (RootPower D.a d 2)ˣ) {c k₀ k₁ : RootPower D.a d 1}
    (hc : ∀ z, Commute c z) (hU : sandwichLeg h (0 : Fin 1) (U : RootPower D.a d 2) k₀ = c * k₁)
    (x : RootPower D.a d 1) :
    sandwichLeg h (0 : Fin 1) (U : RootPower D.a d 2) (x * k₀) = c * sandwichLeg h (0 : Fin 1)
      ((U : RootPower D.a d 2) * rootPlace D.a d (singleLeg 0) x *
        (↑U⁻¹ : RootPower D.a d 2)) k₁ := by
  rw [← sandwichLeg_central_mul h hc, ← hU, ← Module.End.mul_apply,
    ← map_mul (sandwichLeg h (0 : Fin 1)), Units.inv_mul_cancel_right,
    map_mul (sandwichLeg h (0 : Fin 1)), Module.End.mul_apply]
  congr 1
  rw [sandwichLeg, legAction_singleLeg_left h _ (i := (0 : Fin 2)) rfl, rootPlace_singleLeg_zero]

namespace IsStandardData

variable (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
    x * y ∈ coreTensorPower D d w h 1)
  (hS : ∀ x ∈ coreTensorPower D d w h 1, rootAntipode h x ∈ coreTensorPower D d w h 1)

include hmul hS in
/-- Sandwiching the core by the square of the core stays in the core. -/
theorem sandwichLeg_mem {W : RootPower D.a d 2} (hW : W ∈ coreTensorPower D d w h 2)
    {z : RootPower D.a d 1} (hz : z ∈ coreTensorPower D d w h 1) :
    sandwichLeg h (0 : Fin 1) W z ∈ coreTensorPower D d w h 1 := by
  refine h.map_mem_coreTensorPower ((sandwichLeg h (0 : Fin 1)).toLinearMap.flip z) (fun J ↦ ?_) hW
  rw [LinearMap.flip_apply, AlgHom.toLinearMap_apply, h.coreTensorBasis_two, sandwichLeg_pair,
    rootPlace_singleLeg_zero, rootPlace_singleLeg_zero]
  exact hmul _ (h.coreTensorBasis_mem_coreTensorPower _) _
    (hmul _ hz _ (hS _ (h.coreTensorBasis_mem_coreTensorPower _)))

variable (hg : ∀ e, rootBalanced D d w e ∈ coreTensorPower D d w h 1)
  (hconj : ∀ p q : Fin 2, ∀ x ∈ coreTensorPower D d w h 2,
    (legBead h p q : RootPower D.a d 2) * x * (↑(legBead h p q)⁻¹ : RootPower D.a d 2) ∈
      coreTensorPower D d w h 2 ∧
    (↑(legBead h p q)⁻¹ : RootPower D.a d 2) * x * (legBead h p q : RootPower D.a d 2) ∈
      coreTensorPower D d w h 2)
  (hcentral : ∀ z, Commute (ribbonUnit h : RootPower D.a d 1) z)
  (hr : sandwichLeg h (0 : Fin 1) (rootRMatrix h : RootPower D.a d 2) 1 =
    ribbonUnit h * rootBalanced D d w (-1))
  (hr' : sandwichLeg h (0 : Fin 1) (flipRMatrix h : RootPower D.a d 2)
    (rootBalanced D d w (-1)) = ribbonUnit h)

theorem legBead_zero_one : legBead h (0 : Fin 2) 1 = rootRMatrix h :=
  Units.ext <| by
    rw [coe_legBead_of_ne h zero_ne_one]
    exact DFunLike.congr_fun (rootPower_algHom_ext (φ := rootPlace D.a d (pairLeg zero_ne_one))
      (ψ := AlgHom.id _ _) fun i y ↦ by
        rw [rootPlace_rootLeg, AlgHom.id_apply]
        fin_cases i <;> rfl) _

theorem legBead_one_zero : legBead h (1 : Fin 2) 0 = flipRMatrix h := by
  rw [legBead, dif_neg (by decide)]
  rfl

include hmul hS hg hconj hcentral hr hr' in
/-- The four crossings of one leg. -/
theorem exists_merge_crossing_single {p q : Fin N} (hpq : p ≠ q) (f : Fin N × Fin N) (e : Bool)
    (hf : f = (p, q) ∨ f = (q, p)) {z : RootPower D.a d 1}
    (hz : z ∈ coreTensorPower D d w h 1) :
    ∃ y ∈ coreTensorPower D d w h 1,
      rootMerge D.a d p q (((if e then legBead h f.1 f.2 else (legBead h f.1 f.2)⁻¹ :
          (RootPower D.a d N)ˣ) : RootPower D.a d N) * rootPlace D.a d (singleLeg p) z) =
        rootPlace D.a d (singleLeg p)
          ((if e then (ribbonUnit h)⁻¹ else ribbonUnit h : (RootPower D.a d 1)ˣ) * y) := by
  set r := ribbonUnit h
  have hci : ∀ x, Commute (↑r⁻¹ : RootPower D.a d 1) x := fun x ↦ (hcentral x).units_inv_left
  set g := rootBalanced D d w 1
  set g' := rootBalanced D d w (-1)
  have hgg : g * g' = 1 := rootBalanced_mul_neg 1
  -- the anchors of the inverses
  have hinv : ∀ (U : (RootPower D.a d 2)ˣ) (x y : RootPower D.a d 1),
      sandwichLeg h (0 : Fin 1) (U : RootPower D.a d 2) x = r * y →
        sandwichLeg h (0 : Fin 1) (↑U⁻¹ : RootPower D.a d 2) y = ↑r⁻¹ * x := fun U x y hxy ↦ by
    rw [eq_comm, Units.inv_mul_eq_iff_eq_mul, ← sandwichLeg_central_mul h hcentral, ← hxy,
      ← Module.End.mul_apply, ← map_mul, Units.inv_mul, map_one, Module.End.one_apply]
  have hR₁ := hinv _ 1 g' hr
  have hR₂ := hinv _ g' 1 (by rw [hr', mul_one])
  -- the values
  have hval : ∀ (U : (RootPower D.a d 2)ˣ) {c : RootPower D.a d 1} {k₀ k₁ x : RootPower D.a d 1},
      (∀ v ∈ coreTensorPower D d w h 2, (U : RootPower D.a d 2) * v * (↑U⁻¹ : RootPower D.a d 2) ∈
        coreTensorPower D d w h 2) → (∀ v, Commute c v) →
      sandwichLeg h (0 : Fin 1) (U : RootPower D.a d 2) k₀ = c * k₁ →
      k₁ ∈ coreTensorPower D d w h 1 → x ∈ coreTensorPower D d w h 1 →
        ∃ y ∈ coreTensorPower D d w h 1,
          sandwichLeg h (0 : Fin 1) (U : RootPower D.a d 2) (x * k₀) = c * y :=
    fun U c k₀ k₁ x hU hc e hk hx ↦
      ⟨_, h.sandwichLeg_mem hmul hS (hU _ (h.singleLeg_mem h.one_mem_coreSubalgebra 0 hx)) hk,
        sandwichLeg_mul_of_eq h U hc e x⟩
  have h01 := fun v hv ↦ hconj 0 1 v hv
  have h10 := fun v hv ↦ hconj 1 0 v hv
  rw [h.legBead_zero_one] at h01
  rw [h.legBead_one_zero] at h10
  have hzg : z * g * g' = z := by rw [mul_assoc, hgg, mul_one]
  have hbead : ∀ {a b : Fin N} (hab : a ≠ b),
      (↑(legBead h a b)⁻¹ : RootPower D.a d N) =
        rootPlace D.a d (pairLeg hab) ↑(rootRMatrix h)⁻¹ := fun {a b} hab ↦ by
    rw [legBead, dif_neg hab]
    rfl
  rcases hf with rfl | rfl <;> cases e <;>
    simp only [if_true, Bool.false_eq_true, if_false]
  · rw [hbead hpq, rootMerge_rMatrix_inv h hpq]
    obtain ⟨y, hy, e⟩ := hval (rootRMatrix h) (x := z * g') (fun v hv ↦ (h01 v hv).1) hcentral hr
      (hg _) (hmul _ hz _ (hg _))
    rw [mul_one] at e
    exact ⟨y * g, hmul _ hy _ (hg _), by rw [e, mul_assoc]⟩
  · rw [coe_legBead_of_ne h hpq, rootMerge_rMatrix h hpq]
    obtain ⟨y, hy, e⟩ := hval (rootRMatrix h)⁻¹ (x := z * g)
      (fun v hv ↦ by rw [inv_inv]; exact (h01 v hv).2) hci hR₁
      h.one_mem_coreSubalgebra (hmul _ hz _ (hg _))
    exact ⟨y, hy, by rw [← e, hzg]⟩
  · rw [hbead hpq.symm, rootMerge_flip_rMatrix_inv h hpq]
    obtain ⟨y, hy, e⟩ := hval (flipRMatrix h) (k₁ := 1) (x := z * g) (fun v hv ↦ (h10 v hv).1)
      hcentral (by rw [hr', mul_one]) h.one_mem_coreSubalgebra (hmul _ hz _ (hg _))
    exact ⟨y, hy, by rw [← e, hzg]⟩
  · rw [coe_legBead_of_ne h hpq.symm, rootMerge_flip_rMatrix h hpq]
    obtain ⟨y, hy, e⟩ := hval (flipRMatrix h)⁻¹ (x := z * g')
      (fun v hv ↦ by rw [inv_inv]; exact (h10 v hv).2) hci hR₂ (hg _) (hmul _ hz _ (hg _))
    rw [mul_one] at e
    exact ⟨y * g, hmul _ hy _ (hg _), by rw [e, mul_assoc]⟩

include hmul in
/-- A crossing of merged legs of the core is decided by single legs. -/
theorem rootPlace_mul_rootMerge_mem {p q : Fin N} (hpq : p ≠ q) {u : RootPower D.a d N}
    {c : RootPower D.a d 1}
    (hu : ∀ z ∈ coreTensorPower D d w h 1, rootPlace D.a d (singleLeg p) c *
      rootMerge D.a d p q (u * rootPlace D.a d (singleLeg p) z) ∈ coreTensorPower D d w h N)
    {S : Finset (Fin N)} {x : RootPower D.a d N} (hx : x ∈ coreTensorPower D d w h N)
    (hxS : x ∈ legSupp D.a d S) (hq : q ∉ S) :
    rootPlace D.a d (singleLeg p) c * rootMerge D.a d p q (u * x) ∈
      coreTensorPower D d w h N := by
  have h1 := h.one_mem_coreSubalgebra
  have hfix : rootMerge D.a d p q x = x := by
    simpa [rootMerge_one] using rootMerge_mul_left 1 hpq hxS hq
  rw [← hfix]
  refine h.map_mem_coreTensorPower (m := N)
    { toFun := fun v ↦ rootPlace D.a d (singleLeg p) c *
        rootMerge D.a d p q (u * rootMerge D.a d p q v)
      map_add' := fun v v' ↦ by simp only [map_add, mul_add]
      map_smul' := fun r v ↦ by
        simp only [rootMerge_smul hpq, mul_smul_comm, RingHom.id_apply] }
    (fun J ↦ ?_) hx
  set g : Fin N → RootPower D.a d N := fun i ↦
    rootPlace D.a d (singleLeg i) (coreTensorBasis D d w h fun _ : Fin 1 ↦ J i)
  set L := ((List.finRange N).erase p).erase q with hL
  have hqmem : q ∈ (List.finRange N).erase p :=
    (List.mem_erase_of_ne hpq.symm).2 (List.mem_finRange q)
  have hperm : (List.finRange N).Perm (p :: q :: L) :=
    (List.perm_cons_erase (List.mem_finRange p)).trans ((List.perm_cons_erase hqmem).cons p)
  have hnd := hperm.nodup_iff.1 (List.nodup_finRange N)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨-, hpL⟩, hqL, -⟩ := hnd
  have hleg : ∀ (i : Fin N) (v : RootPower D.a d 1),
      rootPlace D.a d (singleLeg i) v ∈ legSupp D.a d {i} := fun i v ↦
    legSupp_mono (fun l hl ↦ by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.mem_singleton_self i) (rootPlace_mem_legSupp _ v)
  set Y := (L.map g).prod with hY
  have hYs : Y ∈ legSupp D.a d ((Finset.univ.erase q).erase p) := list_prod_mem fun v hv ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    exact legSupp_mono (by simp [show i ≠ q from fun e ↦ hqL (e ▸ hi),
      show i ≠ p from fun e ↦ hpL (e ▸ hi)]) (hleg i _)
  have hYfix : rootMerge D.a d p q Y = Y := by
    simpa [rootMerge_one] using rootMerge_mul_left 1 hpq hYs (by simp [hpq.symm])
  have hYmem : Y ∈ coreTensorPower D d w h N :=
    h.list_prod_mem_coreTensorPower h1 hmul fun v hv ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact h.singleLeg_mem h1 _ (h.coreTensorBasis_mem_coreTensorPower _)
  change rootPlace D.a d (singleLeg p) c *
    rootMerge D.a d p q (u * rootMerge D.a d p q (coreTensorBasis D d w h J)) ∈ _
  rw [h.coreTensorBasis_eq_prod, List.ofFn_eq_map]
  change _ * rootMerge D.a d p q (u * rootMerge D.a d p q ((List.finRange N).map g).prod) ∈ _
  rw [(hperm.map g).prod_eq' (List.pairwise_map.2 ((List.nodup_finRange N).imp
      fun {a b} hab ↦ commute_rootPlace (σ := singleLeg a) (τ := singleLeg b) hab _ _)),
    List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc (g p),
    ← hY, rootMerge_mul_right _ hpq hYs (by simp), hYfix,
    rootMerge_mul_left _ hpq (hleg p _) (by simp [hpq.symm]),
    rootMerge_rootPlace hpq (singleLeg q) (singleLeg p) (fun _ ↦ hpq.symm)
      (fun _ ↦ (if_pos rfl).symm)]
  rw [← map_mul, ← mul_assoc u, rootMerge_mul_right _ hpq hYs (by simp), hYfix, ← mul_assoc]
  exact h.mul_mem_coreTensorPower hmul (hu _ (hmul _ (h.coreTensorBasis_mem_coreTensorPower _) _
    (h.coreTensorBasis_mem_coreTensorPower _))) hYmem

include hmul hS hg hconj hcentral hr hr' in
/-- A bead between two merged legs is an inverse ribbon element of the merged leg modulo the
core. -/
theorem exists_merge_crossing {p q : Fin N} {S : Finset (Fin N)} {x : RootPower D.a d N}
    (f : Fin N × Fin N) (e : Bool) (hpq : p ≠ q) (hf : f = (p, q) ∨ f = (q, p))
    (hx : x ∈ coreTensorPower D d w h N) (hxS : x ∈ legSupp D.a d S) (hq : q ∉ S) :
    ∃ y ∈ coreTensorPower D d w h N, rootMerge D.a d p q
        ((if e then legBead h f.1 f.2 else (legBead h f.1 f.2)⁻¹ : (RootPower D.a d N)ˣ) * x) =
      (if e then legBead h p p else (legBead h p p)⁻¹ : (RootPower D.a d N)ˣ) * y := by
  set c : (RootPower D.a d 1)ˣ := if e then (ribbonUnit h)⁻¹ else ribbonUnit h with hc
  have hbead : ((if e then legBead h p p else (legBead h p p)⁻¹ : (RootPower D.a d N)ˣ) :
      RootPower D.a d N) = rootPlace D.a d (singleLeg p) c := by
    rw [hc, legBead, dif_pos rfl]
    cases e
    · simp only [Bool.false_eq_true, if_false, map_inv, inv_inv]
      rfl
    · rfl
  refine ⟨rootPlace D.a d (singleLeg p) ↑c⁻¹ * rootMerge D.a d p q
    ((if e then legBead h f.1 f.2 else (legBead h f.1 f.2)⁻¹ : (RootPower D.a d N)ˣ) * x),
    h.rootPlace_mul_rootMerge_mem hmul hpq (fun z hz ↦ ?_) hx hxS hq, ?_⟩
  · obtain ⟨y, hy, e'⟩ :=
      h.exists_merge_crossing_single hmul hS hg hconj hcentral hr hr' hpq f e hf hz
    rw [e', ← hc, ← map_mul, Units.inv_mul_cancel_left]
    exact h.singleLeg_mem h.one_mem_coreSubalgebra p hy
  · rw [hbead, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

end IsStandardData

end Canon.FormalQuantumGroup

end
