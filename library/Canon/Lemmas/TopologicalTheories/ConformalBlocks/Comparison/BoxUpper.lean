/-
At most one block with the box at one of three points of genus zero.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxTop
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxTriple

/-!
# The upper bound for the box

A block on three points of a surface of genus zero, the last labelled by the box, is determined by
its values on the highest vector at the first, the lowest at the second and the vectors of the
vector representation, and invariance under the constants leaves one of them.

## Main results

* `FarTopology.ConformalBlocks.eq_zero_of_top_values`: values on a top space determine a block.
* `FarTopology.ConformalBlocks.exists_boxValues`: the values and the weight they obey.
* `FarTopology.ConformalBlocks.finrank_slVacua_box_le`: at most one block.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.AffineLaurent QuantumGroup

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

/-- On a vector killed by the loops vanishing at zero a series without pole acts by its value. -/
theorem op_eq_coeff_zero_smul {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*}
    [AddCommGroup M] [Module ℂ M] (ρ : LevelModule hκ hκs ℓ M) {v : M}
    (hv : ∀ r, VanishesBelow 1 r → ∀ x, op ρ r x v = 0) {f : LaurentSeries ℂ}
    (hf : VanishesBelow 0 f) (x : g) : op ρ f x v = f.coeff 0 • op ρ 1 x v := by
  rw [show f = (f - HahnSeries.single 0 (f.coeff 0)) + f.coeff 0 • (1 : LaurentSeries ℂ) by
    rw [show f.coeff 0 • (1 : LaurentSeries ℂ) = HahnSeries.single 0 (f.coeff 0) by
      ext k; rcases eq_or_ne k 0 with rfl | hk <;> simp [HahnSeries.coeff_one, *],
      sub_add_cancel], op, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_add,
    map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hv _ hf.sub_const x, zero_add]
  simp [HahnSeries.coeff_one]

variable {n K : ℕ} {hN : 2 ≤ n + 2}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

omit [ConnectedSpace X] in
/-- A polar part at the last point is that of a function without pole at the others, with value
zero at a chosen point. -/
theorem exists_expansions_polar_box (hX : RiemannSurface.holomorphicOneForms X = ⊥)
    (P : InsertionData X (Option (Option Unit))) (f : LaurentSeries ℂ)
    (j₀ : Option (Option Unit)) :
    ∃ d ∈ P.expansions, VanishesBelow 0 (f - d (some (some ()))) ∧
      VanishesBelow 0 (d none) ∧ VanishesBelow 0 (d (some none)) ∧ (d j₀).coeff 0 = 0 := by
  obtain ⟨e, he, hea⟩ := P.exists_expansions_polar hX (Pi.single (some (some ())) f)
  have hlow : ∀ j (k : ℤ), k < 0 → ((e - (e j₀).coeff 0 • 1) j).coeff k =
      (Pi.single (M := fun _ => LaurentSeries ℂ) (some (some ())) f j).coeff k := fun j k hk => by
    have h := hea j k hk
    rw [HahnSeries.coeff_sub, sub_eq_zero] at h
    simp [h, HahnSeries.coeff_one, hk.ne]
  refine ⟨e - (e j₀).coeff 0 • 1, sub_mem he (Submodule.smul_mem _ _ P.one_mem_expansions),
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, by simp [HahnSeries.coeff_one]⟩
  · rw [HahnSeries.coeff_sub, hlow _ k hk]; simp
  · rw [hlow _ k hk]; simp
  · rw [hlow _ k hk]; simp

/-- **Values on a space of constants determine a block**: at a vector killed by the lowering
matrices and the loops vanishing at zero, and a space of such vectors stable under the constants
which holds the highest vector. -/
theorem eq_zero_of_top_values (hX : RiemannSurface.holomorphicOneForms X = ⊥)
    (P : InsertionData X (Option (Option Unit)))
    (lab : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    {u : slModule hN (lab (some none))} (hu : u ≠ 0)
    (hkill : ∀ f, VanishesBelow 1 f → ∀ x, op (slRep hN (lab (some none))) f x u = 0)
    (hlow : ∀ (a b : Fin (n + 2)) (h : a ≠ b), b < a →
      op (slRep hN (lab (some none))) 1 (single a b h (1 : ℂ)) u = 0)
    {V : Submodule ℂ (slModule hN (lab (some (some ()))))}
    (hVpos : ∀ v ∈ V, ∀ f, VanishesBelow 1 f → ∀ x,
      op (slRep hN (lab (some (some ())))) f x v = 0)
    (hVst : ∀ x, ∀ v ∈ V, op (slRep hN (lab (some (some ())))) 1 x v ∈ V)
    (hVv : slHighestVector hN (lab (some (some ()))) ∈ V) (ψ : slVacua hN P lab)
    (h0 : ∀ v ∈ V, threePointForm (H := fun j => slModule hN (lab j)) ψ.1
      (slHighestVector hN (lab none)) u v = 0) : ψ = 0 := by
  obtain ⟨hvb, hposB, hupB, hwtB⟩ := slRep_highest (hN := hN) (lab none)
  set vb := slHighestVector hN (lab none)
  have hposA := fun f hf x => hkill f hf x
  have hψ := (mem_conformalBlocks_iff_threePointForm
    (ρ := fun j => slRep hN (lab j))).1 ψ.2
  refine Subtype.ext (eq_zero_of_threePointForm_eq_zero (ρ := fun j => slRep hN (lab j)) hposB
    (slRep_eq_top_of_ne_zero hvb) hposA (slRep_eq_top_of_ne_zero hu) ψ.2 ?_)
  set ξ := threePointForm (H := fun j => slModule hN (lab j)) ψ.1 vb u
  set R := (slRep hN (lab (some (some ())))).toLieHom
  let T : Submodule ℂ (AffineLaurent (slTraceForm (n + 2)) (slTraceForm_lieInvariant (n + 2))
      (slTraceForm_isSymm (n + 2))) :=
    { carrier := {z | ∃ z', (∀ v ∈ V, R z' v ∈ V) ∧
        ∃ s : ℂ, ∀ w, ξ (R z w) = ξ (R z' w) + s • ξ w}
      add_mem' := by
        rintro z y ⟨z', hz, s, hs⟩ ⟨y', hy, t, ht⟩
        exact ⟨z' + y', fun v hv => by
          rw [map_add, LinearMap.add_apply]; exact add_mem (hz v hv) (hy v hv),
          s + t, fun w => by
            simp only [map_add, LinearMap.add_apply, hs, ht, smul_eq_mul]; ring⟩
      zero_mem' := ⟨0, fun v _ => by rw [map_zero]; exact zero_mem _, 0, fun w => by simp⟩
      smul_mem' := by
        rintro r z ⟨z', hz, s, hs⟩
        exact ⟨r • z', fun v hv => by
          rw [map_smul, LinearMap.smul_apply]; exact V.smul_mem r (hz v hv),
          r * s, fun w => by
            simp only [map_smul, LinearMap.smul_apply, hs, smul_eq_mul]; ring⟩ }
  have hloop : ∀ (f : LaurentSeries ℂ) x, AffineLaurent.loop (slTraceForm_lieInvariant (n + 2))
      (slTraceForm_isSymm (n + 2)) (f ⊗ₜ x) ∈ T := by
    intro f x
    let L : Submodule ℂ (sl (Fin (n + 2)) ℂ) := T.comap
      (AffineLaurent.loop (slTraceForm_lieInvariant (n + 2)) (slTraceForm_isSymm (n + 2)) ∘ₗ
        TensorProduct.mk ℂ (LaurentSeries ℂ) (sl (Fin (n + 2)) ℂ) f)
    have key : ∀ x j₀, (∀ d : Option (Option Unit) → LaurentSeries ℂ,
        VanishesBelow 0 (d none) → VanishesBelow 0 (d (some none)) → (d j₀).coeff 0 = 0 →
        ∃ s : ℂ, ∀ w, threePointForm (H := fun j => slModule hN (lab j)) ψ.1
            (op (slRep hN (lab none)) (d none) x vb) u w +
          threePointForm (H := fun j => slModule hN (lab j)) ψ.1 vb
            (op (slRep hN (lab (some none))) (d (some none)) x u) w = s • ξ w) → x ∈ L := by
      intro x j₀ hterm
      obtain ⟨d, hd, hdf, hdb, hda, hd0⟩ := exists_expansions_polar_box hX P f j₀
      obtain ⟨s, hs⟩ := hterm d hdb hda hd0
      refine ⟨AffineLaurent.loop _ _ ((f - d (some (some ()))) ⊗ₜ x), fun v hv => ?_, -s,
        fun w => ?_⟩
      · rw [show R _ v = _ from op_eq_coeff_zero_smul _ (hVpos v hv) hdf x]
        exact V.smul_mem _ (hVst x v hv)
      · have h := hψ d hd x vb u w
        rw [← add_assoc, hs] at h
        show ξ (op (slRep hN (lab (some (some ())))) f x w) =
          ξ (op (slRep hN (lab (some (some ())))) (f - d (some (some ()))) x w) + -s • ξ w
        rw [op, op, TensorProduct.sub_tmul, map_sub, map_sub, LinearMap.sub_apply, map_sub]
        have h' : s • ξ w +
            ξ (op (slRep hN (lab (some (some ())))) (d (some (some ()))) x w) = 0 := h
        rw [smul_eq_mul, op] at h'
        rw [smul_eq_mul]
        linear_combination h'
    suffices hL : (diagonalPart (n + 2) ⊔ Submodule.span ℂ
        (Set.range fun p : {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} =>
          single p.1.1 p.1.2 p.2 (1 : ℂ))) ≤ L from
      hL (diagonalPart_sup_span_single_eq_top.symm ▸ Submodule.mem_top : x ∈ _)
    refine sup_le (diagonalPart_le_span_coroot.trans (Submodule.span_le.2
      (Set.range_subset_iff.2 fun i => ?_))) (Submodule.span_le.2
      (Set.range_subset_iff.2 fun ⟨⟨a, b⟩, h⟩ => ?_))
    · refine key _ (some none) fun d hdb hda h0 =>
        ⟨(d none).coeff 0 * ((lab none).1 i : ℂ), fun w => ?_⟩
      rw [op_eq_coeff_zero_smul _ hposA hda, op_eq_coeff_zero_smul _ hposB hdb, h0, hwtB]
      simp [ξ, vb, smul_smul]
    · rcases lt_or_gt_of_ne h with hab | hba
      · refine key _ (some none) fun d hdb hda h0 => ⟨0, fun w => ?_⟩
        rw [op_eq_coeff_zero_smul _ hposA hda, op_eq_coeff_zero_smul _ hposB hdb, h0,
          hupB a b h hab]
        simp
      · refine key _ none fun d hdb hda h0 => ⟨0, fun w => ?_⟩
        rw [op_eq_coeff_zero_smul _ hposA hda, op_eq_coeff_zero_smul _ hposB hdb, h0,
          hlow a b h hba]
        simp
  have hT : T = ⊤ := eq_top_of_loop_mem hloop ⟨AffineLaurent.center _ _, fun v hv => by
    simpa [R, (slRep hN (lab (some (some ())))).map_center] using V.smul_mem (K : ℂ) hv,
    0, fun w => by simp⟩
  exact LieHom.form_eq_zero_of_split R (V := V) (ξ := ξ)
    (fun S hVS hS => slRep_eq_top_of_mem hN _ S (hVS hVv) hS)
    (fun z => (hT.ge Submodule.mem_top : z ∈ T)) h0

/-- **The weight of a value**: the weights at which a block is not zero sum to zero. -/
theorem weight_of_value_ne_zero (P : InsertionData X (Option (Option Unit)))
    (lab : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    {u : slModule hN (lab (some none))}
    (huwt : ∀ i : Fin (n + 1), op (slRep hN (lab (some none))) 1
      (singleSubSingle i.castSucc i.succ (1 : ℂ)) u = -((lab (some none)).1 i.rev : ℂ) • u)
    {z : slModule hN (lab (some (some ())))} {r : Fin (n + 1) → ℤ}
    (hz : ∀ i : Fin (n + 1), op (slRep hN (lab (some (some ())))) 1
      (singleSubSingle i.castSucc i.succ (1 : ℂ)) z = (r i : ℂ) • z)
    (ψ : slVacua hN P lab) (hne : threePointForm (H := fun j => slModule hN (lab j)) ψ.1
      (slHighestVector hN (lab none)) u z ≠ 0) (i : Fin (n + 1)) :
    (lab (some none)).1 i.rev = (lab none).1 i + r i := by
  obtain ⟨-, -, -, hwtB⟩ := slRep_highest (hN := hN) (lab none)
  set vb := slHighestVector hN (lab none)
  have hψ := (mem_conformalBlocks_iff_threePointForm
    (ρ := fun j => slRep hN (lab j))).1 ψ.2
  have h : threePointForm (H := fun j => slModule hN (lab j)) ψ.1
        (op (slRep hN (lab none)) 1 (singleSubSingle i.castSucc i.succ (1 : ℂ)) vb) u z +
      (threePointForm (H := fun j => slModule hN (lab j)) ψ.1 vb
        (op (slRep hN (lab (some none))) 1 (singleSubSingle i.castSucc i.succ (1 : ℂ)) u) z +
      threePointForm (H := fun j => slModule hN (lab j)) ψ.1 vb u
        (op (slRep hN (lab (some (some ())))) 1
          (singleSubSingle i.castSucc i.succ (1 : ℂ)) z)) = 0 :=
    hψ _ P.one_mem_expansions _ vb u z
  rw [hwtB, huwt, hz] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have he : ((lab none).1 i : ℂ) - (lab (some none)).1 i.rev + r i = 0 :=
    (mul_eq_zero.1 (show _ * threePointForm (H := fun j => slModule hN (lab j)) ψ.1 vb u z = 0
      by linear_combination h)).resolve_right hne
  have he' : (lab none).1 i - (lab (some none)).1 i.rev + r i = 0 := by
    exact_mod_cast he
  linarith

/-- The vectors of the vector representation have the weights `boxShift`. -/
theorem op_coroot_box {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A : sl (Fin (n + 2)) ℂ → Module.End ℂ M} {ε : Fin (n + 2) → M}
    (hε : ∀ X i, A X (ε i) = ∑ k, X.1 k i • ε k) (k : Fin (n + 2)) (i : Fin (n + 1)) :
    A (singleSubSingle i.castSucc i.succ (1 : ℂ)) (ε k) = (boxShift (n + 2) k i : ℂ) • ε k := by
  rw [hε, Finset.sum_eq_single k (fun l _ hl => by
      rw [singleSubSingle_mem_diagonalPart i.castSucc i.succ l k hl, zero_smul])
    (fun h => absurd (Finset.mem_univ k) h), boxShift_cast]

/-- A block vanishing at the highest vector, a lowest one and each vector of the box vanishes. -/
theorem eq_zero_of_box_values (hX : RiemannSurface.holomorphicOneForms X = ⊥)
    (P : InsertionData X (Option (Option Unit)))
    (lab : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    {u : slModule hN (lab (some none))} (hu : u ≠ 0)
    (hkill : ∀ f, VanishesBelow 1 f → ∀ x, op (slRep hN (lab (some none))) f x u = 0)
    (hlow : ∀ (a b : Fin (n + 2)) (h : a ≠ b), b < a →
      op (slRep hN (lab (some none))) 1 (single a b h (1 : ℂ)) u = 0)
    {ε : Fin (n + 2) → slModule hN (lab (some (some ())))}
    (hε0 : ε 0 = slHighestVector hN (lab (some (some ()))))
    (hεpos : ∀ i f, VanishesBelow 1 f → ∀ x,
      op (slRep hN (lab (some (some ())))) f x (ε i) = 0)
    (hεX : ∀ X i, op (slRep hN (lab (some (some ())))) 1 X (ε i) = ∑ k, X.1 k i • ε k)
    (ψ : slVacua hN P lab)
    (h0 : ∀ k, threePointForm (H := fun j => slModule hN (lab j)) ψ.1
      (slHighestVector hN (lab none)) u (ε k) = 0) : ψ = 0 := by
  refine eq_zero_of_top_values hX P lab hu hkill hlow
    (V := Submodule.span ℂ (Set.range ε)) (fun v hv f hf x => ?_) (fun x v hv => ?_)
    (hε0 ▸ Submodule.subset_span ⟨0, rfl⟩) ψ (fun v hv => ?_)
  · induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨i, rfl⟩ := hv; exact hεpos i f hf x
    | zero => exact map_zero _
    | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
    | smul r p _ hp => rw [map_smul, hp, smul_zero]
  · induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      rw [hεX]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | smul r p _ hp => rw [map_smul]; exact Submodule.smul_mem _ r hp
  · induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨k, rfl⟩ := hv; exact h0 k
    | zero => exact map_zero _
    | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
    | smul r p _ hp => rw [map_smul, hp, smul_zero]

/-- **The values of a block at the vectors of the box**: they determine it, and one which is not
zero has the weight at the first point plus that of its vector equal to the dual of the weight at
the second. -/
theorem exists_boxValues (hX : RiemannSurface.holomorphicOneForms X = ⊥)
    (P : InsertionData X (Option (Option Unit)))
    (lab : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    (hc : (lab (some (some ()))).1 = boxShift (n + 2) 0) :
    ∃ E : slVacua hN P lab →ₗ[ℂ] Fin (n + 2) → ℂ, Function.Injective E ∧
      ∀ ψ k, E ψ k ≠ 0 → dualWeight (lab (some none)).1 = (lab none).1 + boxShift (n + 2) k := by
  obtain ⟨V₀, u, -, -, huV, hu, -, hkill, hlow, huwt⟩ :=
    exists_lowest_slRep (hN := hN) (lab (some none))
  obtain ⟨ε, hε0, hεpos, hεX⟩ := exists_box_slRep (hN := hN) hc
  set vb := slHighestVector hN (lab none)
  let ev : slVacua hN P lab →ₗ[ℂ] (slModule hN (lab (some (some ()))) →ₗ[ℂ] ℂ) :=
    (LinearMap.applyₗ u ∘ₗ LinearMap.applyₗ vb ∘ₗ
      threePointForm (H := fun j => slModule hN (lab j))) ∘ₗ (slVacua hN P lab).subtype
  exact ⟨LinearMap.pi (fun k => LinearMap.applyₗ (ε k) ∘ₗ ev), (injective_iff_map_eq_zero _).2
    fun ψ hψ0 => eq_zero_of_box_values hX P lab hu (hkill u huV) hlow hε0 hεpos hεX ψ
      fun k => congrFun hψ0 k,
    fun ψ k hk => funext fun i => weight_of_value_ne_zero P lab huwt
      (fun i => op_coroot_box hεX k i) ψ hk i⟩

/-- **At most one block**, and none unless the weights differ by one of the box. -/
theorem finrank_slVacua_box_le (hX : RiemannSurface.holomorphicOneForms X = ⊥)
    (P : InsertionData X (Option (Option Unit)))
    (lab : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    (hc : (lab (some (some ()))).1 = boxShift (n + 2) 0) :
    Module.finrank ℂ (slVacua hN P lab) ≤ 1 ∧
      ((∀ k, dualWeight (lab (some none)).1 ≠ (lab none).1 + boxShift (n + 2) k) →
        slVacua hN P lab = ⊥) := by
  obtain ⟨E, hE, hEw⟩ := exists_boxValues (hN := hN) hX P lab hc
  have hzero : (∀ k, dualWeight (lab (some none)).1 ≠ (lab none).1 + boxShift (n + 2) k) →
      slVacua hN P lab = ⊥ := fun hno => (Submodule.eq_bot_iff _).2 fun ψ hψ =>
    congrArg Subtype.val (hE (a₁ := ⟨ψ, hψ⟩) (a₂ := 0) (funext fun k => by
      rw [map_zero]
      exact of_not_not fun h => hno k (hEw _ k h)))
  refine ⟨?_, hzero⟩
  by_cases h : ∃ k, dualWeight (lab (some none)).1 = (lab none).1 + boxShift (n + 2) k
  · obtain ⟨k₀, hk₀⟩ := h
    refine (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.proj k₀ ∘ₗ E)
      ((injective_iff_map_eq_zero _).2 fun ψ hψ => hE ((funext fun k => ?_).trans
        (map_zero E).symm))).trans (Module.finrank_self ℂ).le
    by_contra hne
    obtain rfl := boxShift_injective n (add_left_cancel ((hEw ψ k hne).symm.trans hk₀))
    exact hne hψ
  · simp only [not_exists] at h
    rw [hzero h, finrank_bot]
    exact Nat.zero_le _

end FarTopology.ConformalBlocks

end
