/-
Lowest vectors and the vector representation in the top spaces of integrable modules.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxSpace
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TopSpace
import Canon.Lemmas.ConformalBlock.Factorisation.SpecialLinear

/-!
# Top spaces of integrable modules

An irreducible space of constants with a highest vector of weight `w` has a lowest vector of
weight `-w ∘ rev`, and a form killing the images of the raising matrices which is not zero on it
is not zero there.  The top space of the box is the vector representation.

## Main definitions

* `FarTopology.ConformalBlocks.boxShift`: the weights of the vector representation.

## Main results

* `FarTopology.ConformalBlocks.exists_lowest_slRep`: the lowest vector of a top space.
* `FarTopology.ConformalBlocks.exists_box_slRep`: the top space of the box.
* `FarTopology.ConformalBlocks.exists_hom_of_dual_highest`: the module read from a form.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.AffineLaurent QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

/-- The weight of the `i`th vector of the vector representation, in fundamental weights. -/
def boxShift (N : ℕ) (i : Fin N) : Fin (N - 1) → ℤ :=
  fun j => (if (j : ℕ) = i then 1 else 0) - (if (j : ℕ) + 1 = i then 1 else 0)

/-- The weight of a vector is the difference of the diagonal entries of the coroots. -/
theorem boxShift_cast {n : ℕ} (k : Fin (n + 2)) (i : Fin (n + 1)) :
    (boxShift (n + 2) k i : ℂ) = (singleSubSingle i.castSucc i.succ (1 : ℂ)).1 k k := by
  simp [boxShift, Matrix.single_apply, Fin.ext_iff]

/-- Distinct vectors of the vector representation have distinct weights. -/
theorem boxShift_injective (n : ℕ) : Function.Injective (boxShift (n + 2)) := by
  intro a b h
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_iff.2 hne) with hab | hab
  · have h1 := congrFun h ⟨a, by omega⟩
    simp only [boxShift] at h1
    split_ifs at h1 with c1 c2 c3 <;> omega
  · have h1 := congrFun h ⟨b, by omega⟩
    simp only [boxShift] at h1
    split_ifs at h1 with c1 c2 c3 <;> omega

variable {n K : ℕ} (hN : 2 ≤ n + 2)
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  (π : LevelModule (slTraceForm_lieInvariant (n + 2)) (slTraceForm_isSymm (n + 2)) (K : ℂ) M)

/-- **The lowest vector** of a space stable under the constants with a highest vector. -/
theorem exists_lowest
    (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
      ∃ k, (π.toLieHom (rootLoop _ _ i j h m) ^ k) w = 0)
    {S : Submodule ℂ M} (hst : ∀ x, ∀ u ∈ S, constRep π x u ∈ S) {z : M} (hzS : z ∈ S)
    (hz : z ≠ 0) (hup : ∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      op π 1 (single a b h (1 : ℂ)) z = 0)
    {c : Fin (n + 1) → ℤ} (hc : ∀ i, 0 ≤ c i) (hwt : ∀ i : Fin (n + 1),
      op π 1 (singleSubSingle i.castSucc i.succ (1 : ℂ)) z = (c i : ℂ) • z) :
    ∃ u ∈ S, u ≠ 0 ∧ (∀ (a b : Fin (n + 2)) (h : a ≠ b), b < a →
        op π 1 (single a b h (1 : ℂ)) u = 0) ∧
      (∀ X ∈ diagonalPart (n + 2), ∃ r : ℂ, op π 1 X u = r • u) ∧
      ∀ i : Fin (n + 1), op π 1 (singleSubSingle i.castSucc i.succ (1 : ℂ)) u =
        -(c i.rev : ℂ) • u := by
  set a : Fin (n + 1) → ℕ := fun i => (c i).toNat
  have ha : ∀ i, ((a i : ℕ) : ℂ) = (c i : ℂ) := fun i => by
    rw [← Int.cast_natCast (R := ℂ), Int.toNat_of_nonneg (hc i)]
  let R : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ S := LieHom.restrictEnd (constRep π) hst
  have hz' : (⟨z, hzS⟩ : S) ≠ 0 := fun h => hz (congrArg Subtype.val h)
  set l : Fin (n + 2) → ℂ := fun i => ∑ j : Fin (n + 1), if (i : ℕ) ≤ j then (a j : ℂ) else 0
  have hl : ∀ i : Fin (n + 1), l i.castSucc - l i.succ = a i := fun i =>
    (diagonalForm_singleSubSingle l).symm.trans (weightForm_coroot a i)
  have hdiag : ∀ X ∈ diagonalPart (n + 2), R X ⟨z, hzS⟩ = (∑ i, l i * X.1 i i) • ⟨z, hzS⟩ := by
    intro X hX
    let T : sl (Fin (n + 2)) ℂ →ₗ[ℂ] S := LinearMap.applyₗ ⟨z, hzS⟩ ∘ₗ R.toLinearMap
    refine (?_ : X ∈ LinearMap.eqLocus T ((diagonalForm l).smulRight ⟨z, hzS⟩))
    refine diagonalPart_le_span_coroot.trans (Submodule.span_le.2 ?_) hX
    rintro _ ⟨i, rfl⟩
    refine Subtype.ext ((hwt i).trans ?_)
    simp [diagonalForm_singleSubSingle, hl, ha]
  have hdom : ∀ i j : Fin (n + 2), (j : ℕ) = i + 1 → ∃ m : ℕ, l i - l j = m := fun i j hij => by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (fun h : i = Fin.last _ => by
      subst h; simp only [Fin.val_last] at hij; omega)
    rw [show j = i.succ from Fin.ext (by simpa using hij)]
    exact ⟨a i, hl i⟩
  obtain ⟨u, hu, hlow, hwu⟩ := exists_lowestWeight R
    (fun i j h w => by
      obtain ⟨k, hk⟩ := hnil i j h 0 w.1
      rw [rootLoop_zero] at hk
      refine ⟨k, Subtype.ext ?_⟩
      rw [show ((R (single i j h (1 : ℂ)) ^ k) w).1 =
        (constRep π (single i j h (1 : ℂ)) ^ k) w.1 from ?_]
      · exact hk
      · clear hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
          rfl)
    l hdom hz' (fun i j h hlt => Subtype.ext (hup i j h hlt)) hdiag
  refine ⟨u.1, u.2, fun h => hu (Subtype.ext h), fun i j h hlt =>
    congrArg Subtype.val (hlow i j h hlt), fun X hX => ⟨_, congrArg Subtype.val (hwu X hX)⟩,
    fun i => (congrArg Subtype.val (hwu _ (singleSubSingle_mem_diagonalPart _ _))).trans ?_⟩
  rw [SetLike.val_smul]
  congr 1
  refine (diagonalForm_singleSubSingle fun a => l a.rev).trans ?_
  rw [Fin.rev_castSucc, Fin.rev_succ, ← neg_sub, hl, ha]

/-- The weights of level `K` are non-negative. -/
theorem weight_nonneg (w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    (i : Fin (n + 1)) : 0 ≤ w.1 i :=
  ((CartanDatum.mem_levelWeights_typeA_iff (by omega)).mp w.2).1 i

/-- **The module read from a form**: a form killing the raised images in a finite top space, of
weight `-e`, which is not zero there, is not zero on the image of the module of weight
`e ∘ rev`. -/
theorem exists_hom_of_dual_highest
    (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
      ∃ k, (π.toLieHom (rootLoop _ _ i j h m) ^ k) w = 0)
    {V : Submodule ℂ M} (hV : V.FG) (hstab : ∀ x, ∀ u ∈ V, constRep π x u ∈ V)
    (hkill : ∀ u ∈ V, ∀ f, VanishesBelow 1 f → ∀ x, op π f x u = 0) {F : M →ₗ[ℂ] ℂ}
    (hraise : ∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b → ∀ u ∈ V,
      F (op π 1 (single a b h (1 : ℂ)) u) = 0)
    {e : Fin (n + 1) → ℤ} (hwt : ∀ i : Fin (n + 1), ∀ u ∈ V,
      F (op π 1 (singleSubSingle i.castSucc i.succ (1 : ℂ)) u) = -(e i : ℂ) * F u)
    (hne : ∃ u ∈ V, F u ≠ 0) :
    ∃ (w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) (G : slModule hN w →ₗ[ℂ] M),
      (∀ f x m, G (op (slRep hN w) f x m) = op π f x (G m)) ∧ (∀ i : Fin (n + 1), w.1 i = e i.rev) ∧
      F ∘ₗ G ≠ 0 := by
  obtain ⟨S, hSV, hst, hirr, v, hv, hFv⟩ := exists_irreducible_not_killed π hV hstab hne
  have : FiniteDimensional ℂ V := Module.Finite.iff_fg.2 hV
  obtain ⟨w, G, hG, hSG, z, hzS, hz, hup, hzwt⟩ := exists_hom_of_irreducible hN π hnil
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le hSV))
    (fun h => hFv (by rw [(Submodule.eq_bot_iff S).1 h v hv, map_zero])) hst hirr
    fun u hu => hkill u (hSV hu)
  obtain ⟨u, huS, hu0, hlow, hdiag, huwt⟩ :=
    exists_lowest π hnil hst hzS hz hup (weight_nonneg w) hzwt
  have hFu : F u ≠ 0 := by
    intro h0
    let R : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ S := LieHom.restrictEnd (constRep π) hst
    let L : Submodule ℂ S := ℂ ∙ ⟨u, huS⟩
    let ξ : S →ₗ[ℂ] ℂ := F ∘ₗ S.subtype
    let T : Submodule ℂ (sl (Fin (n + 2)) ℂ) :=
      { carrier := {x | ∃ x', (∀ m ∈ L, R x' m ∈ L) ∧ ∀ m, ξ (R x m) = ξ (R x' m)}
        add_mem' := by
          rintro x y ⟨x', hx, hx'⟩ ⟨y', hy, hy'⟩
          exact ⟨x' + y', fun m hm => by
            rw [map_add, LinearMap.add_apply]; exact add_mem (hx m hm) (hy m hm),
            fun m => by simp only [map_add, LinearMap.add_apply, hx', hy']⟩
        zero_mem' := ⟨0, fun m _ => by rw [map_zero]; exact zero_mem _, fun m => rfl⟩
        smul_mem' := by
          rintro r x ⟨x', hx, hx'⟩
          exact ⟨r • x', fun m hm => by
            rw [map_smul, LinearMap.smul_apply]; exact L.smul_mem r (hx m hm),
            fun m => by simp only [map_smul, LinearMap.smul_apply, hx']⟩ }
    have hline : ∀ x, R x ⟨u, huS⟩ ∈ L → ∀ m ∈ L, R x m ∈ L := fun x hx m hm => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
      rw [map_smul]
      exact L.smul_mem r hx
    have hT : (diagonalPart (n + 2) ⊔ Submodule.span ℂ
        (Set.range fun p : {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} =>
          single p.1.1 p.1.2 p.2 (1 : ℂ))) ≤ T := by
      refine sup_le (fun X hX => ⟨X, hline X ?_, fun m => rfl⟩)
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun ⟨⟨a, b⟩, h⟩ => ?_))
      · obtain ⟨r, hr⟩ := hdiag X hX
        exact Submodule.mem_span_singleton.2 ⟨r, Subtype.ext hr.symm⟩
      · rcases lt_or_gt_of_ne h with hab | hba
        · exact ⟨0, fun m _ => by rw [map_zero]; exact zero_mem _, fun m => by
            rw [map_zero, LinearMap.zero_apply, map_zero]
            exact hraise a b h hab m.1 (hSV m.2)⟩
        · exact ⟨_, hline _ (by
            rw [show R (single a b h (1 : ℂ)) ⟨u, huS⟩ = 0 from Subtype.ext (hlow a b h hba)]
            exact zero_mem _), fun m => rfl⟩
    have hξ := LieHom.form_eq_zero_of_split R (V := L) (ξ := ξ) (fun U hU hUst => ?_)
      (fun x => by
        obtain ⟨x', h1, h2⟩ :=
          hT (diagonalPart_sup_span_single_eq_top.symm ▸ Submodule.mem_top : x ∈ _)
        exact ⟨x', h1, 0, fun m => by rw [h2, zero_smul, add_zero]⟩)
      (fun m hm => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
        simp [ξ, h0])
    · exact hFv (LinearMap.congr_fun hξ ⟨v, hv⟩)
    · refine Submodule.eq_top_iff'.2 fun m => ?_
      rcases hirr (U.map S.subtype) (Submodule.map_subtype_le _ _) (by
        rintro x _ ⟨p, hp, rfl⟩; exact ⟨R x p, hUst x p hp, rfl⟩) with h | h
      · exact absurd ((Submodule.mem_bot ℂ).1
          (h.le ⟨_, hU (Submodule.mem_span_singleton_self _), rfl⟩)) hu0
      · obtain ⟨p, hp, hpm⟩ := h.ge m.2
        rwa [← Subtype.ext hpm]
  refine ⟨w, G, hG, fun i => ?_, fun h => ?_⟩
  · have h1 := hwt i.rev u (hSV huS)
    rw [huwt, Fin.rev_rev, map_smul, smul_eq_mul] at h1
    exact_mod_cast neg_injective (mul_right_cancel₀ hFu h1)
  · obtain ⟨m, hm⟩ := hSG huS
    exact hFu (by rw [← hm, ← LinearMap.comp_apply, h, LinearMap.zero_apply])

variable {hN}

/-- The highest vector of a chosen module, with its constant weights. -/
theorem slRep_highest (w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    slHighestVector hN w ≠ 0 ∧
    (∀ f, VanishesBelow 1 f → ∀ x, op (slRep hN w) f x (slHighestVector hN w) = 0) ∧
    (∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      op (slRep hN w) 1 (single a b h (1 : ℂ)) (slHighestVector hN w) = 0) ∧
    ∀ i : Fin (n + 1), op (slRep hN w) 1 (singleSubSingle i.castSucc i.succ (1 : ℂ))
      (slHighestVector hN w) = (w.1 i : ℂ) • slHighestVector hN w := by
  obtain ⟨-, hv, hpos, hup, hH, -⟩ := isIntegrableHighestWeight_slRep hN w
  exact ⟨hv, fun f hf x => hpos f (fun k hk => hf k (by omega)) x,
    fun a b h hab => hup a b hab, fun i => hH i⟩

/-- The chosen module is generated by each of its vectors other than zero. -/
theorem slRep_eq_top_of_ne_zero {w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}}
    {u : slModule hN w} (hu : u ≠ 0) (S : Submodule ℂ (slModule hN w)) (huS : u ∈ S)
    (hS : ∀ f x, ∀ m ∈ S, op (slRep hN w) f x m ∈ S) : S = ⊤ :=
  ((isIntegrableHighestWeight_slRep hN w).2.2.2.2.2 S fun z _ hm =>
    apply_mem_of_loop_apply_mem (slRep hN w) hS z hm).resolve_left fun h =>
      hu ((Submodule.mem_bot ℂ).1 (h ▸ huS))

/-- **The top space of a chosen module** holds its highest vector and a lowest one. -/
theorem exists_lowest_slRep (w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    ∃ (V : Submodule ℂ (slModule hN w)) (u : slModule hN w), V.FG ∧ slHighestVector hN w ∈ V ∧
      u ∈ V ∧ u ≠ 0 ∧ (∀ x, ∀ m ∈ V, constRep (slRep hN w) x m ∈ V) ∧
      (∀ m ∈ V, ∀ f, VanishesBelow 1 f → ∀ x, op (slRep hN w) f x m = 0) ∧
      (∀ (a b : Fin (n + 2)) (h : a ≠ b), b < a → op (slRep hN w) 1 (single a b h (1 : ℂ)) u = 0) ∧
      ∀ i : Fin (n + 1), op (slRep hN w) 1 (singleSubSingle i.castSucc i.succ (1 : ℂ)) u =
        -(w.1 i.rev : ℂ) • u := by
  obtain ⟨hv, hpos, hup, hwt⟩ := slRep_highest (hN := hN) w
  have hnil := slRep_rootLoop_pow_apply_eq_zero hN w
  obtain ⟨V, hV, hvV, hst, hkill⟩ := exists_finite_stable_killed (slRep hN w) hnil hpos
  obtain ⟨u, huV, hu, hlow, -, huwt⟩ :=
    exists_lowest (slRep hN w) hnil hst hvV hv hup (weight_nonneg w) hwt
  exact ⟨V, u, hV, hvV, huV, hu, hst, hkill, hlow, huwt⟩

/-- **The top space of the box** is the vector representation. -/
theorem exists_box_slRep {w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}}
    (hw : w.1 = boxShift (n + 2) 0) :
    ∃ ε : Fin (n + 2) → slModule hN w, ε 0 = slHighestVector hN w ∧
      (∀ i f, VanishesBelow 1 f → ∀ x, op (slRep hN w) f x (ε i) = 0) ∧
      ∀ X i, op (slRep hN w) 1 X (ε i) = ∑ k, X.1 k i • ε k := by
  obtain ⟨hv, hpos, hup, hwt⟩ := slRep_highest (hN := hN) w
  have hnil := slRep_rootLoop_pow_apply_eq_zero hN w
  obtain ⟨V, -, hvV, hst, hkill⟩ := exists_finite_stable_killed (slRep hN w) hnil hpos
  let R : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (slModule hN w) := constRep (slRep hN w)
  obtain ⟨ε, hε0, hεX⟩ := exists_vector_copy R (v := slHighestVector hN w)
    (fun a b h m => by
      obtain ⟨k, hk⟩ := hnil a b h 0 m
      rw [rootLoop_zero] at hk
      exact ⟨k, hk⟩)
    hup fun X hX => by
      let T : sl (Fin (n + 2)) ℂ →ₗ[ℂ] slModule hN w :=
        LinearMap.applyₗ (slHighestVector hN w) ∘ₗ R.toLinearMap
      refine (?_ : X ∈ LinearMap.eqLocus T
        ((diagonalForm fun k : Fin (n + 2) => if k = 0 then (1 : ℂ) else 0).smulRight
          (slHighestVector hN w))).trans (by simp [diagonalForm])
      refine diagonalPart_le_span_coroot.trans (Submodule.span_le.2 ?_) hX
      rintro _ ⟨i, rfl⟩
      refine (hwt i).trans ?_
      rw [hw, LinearMap.smulRight_apply, diagonalForm_singleSubSingle, boxShift_cast]
      simp [Matrix.single_apply]
  refine ⟨ε, hε0, fun i f hf x => ?_, fun X i => hεX X i⟩
  rcases eq_or_ne i 0 with rfl | hi
  · rw [hε0]; exact hpos f hf x
  · have h := hεX (single i 0 hi (1 : ℂ)) 0
    rw [hε0, Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm])
      (fun h => absurd (Finset.mem_univ i) h)] at h
    simp only [val_single, Matrix.single_apply_same, one_smul] at h
    rw [← h]
    exact hkill _ (hst _ _ hvV) f hf x

end FarTopology.ConformalBlocks

end
