import Canon.Lemmas.GroupTheory.GroupAlgebraCompletion
import Canon.Lemmas.StatementNotions.CompleteHopf.HopfCompletion
import Canon.Lemmas.StatementNotions.CompleteHopf.Uniqueness
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The completed group algebra is a complete Hopf algebra

## Main results

* `StatementNotions.exists_completeHopfAlgebra_groupAlgebra`
-/

open MonoidAlgebra hiding of map
open GroupAlgebra Group Group.GroupAlgebraCompletion
open scoped TensorProduct

namespace StatementNotions

section Completion

variable {k : Type*} [CommRing k] {G : Type*} [Group G]

/-- The steps of the completed group algebra restrict to the powers of the augmentation ideal. -/
theorem of_mem_filtration_iff {m : ℕ} {a : MonoidAlgebra k G} :
    of k G a ∈ filtration k G m ↔ a ∈ augPow k G m :=
  mem_filtration_iff_sequence rfl

/-- An element of the completion near to one of the group algebra. -/
theorem exists_sub_of_mem (m : ℕ) (z : GroupAlgebraCompletion k G) :
    ∃ a, z - of k G a ∈ filtration k G m := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G m z)
  exact ⟨a, sub_eq_zero.2 ha.symm⟩

/-- The filtration of the completed group algebra is multiplicative. -/
theorem mul_mem_filtration {i j : ℕ} {x y : GroupAlgebraCompletion k G} (hx : x ∈ filtration k G i)
    (hy : y ∈ filtration k G j) : x * y ∈ filtration k G (i + j) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G (i + j) x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (proj k G (i + j) y)
  refine (mem_filtration_iff_sequence (a := a * b) (by rw [map_mul, map_mul, ha, hb])).2 ?_
  exact mul_mem_augPow_add
    ((mem_filtration_iff_sequence (proj_eq_of_le (Nat.le_add_right i j) ha.symm)).1 hx)
    ((mem_filtration_iff_sequence (proj_eq_of_le (Nat.le_add_left j i) hb.symm)).1 hy)

/-- Maps of completed group algebras respect the filtrations. -/
theorem filtration_le_comap {H : Type*} [Group H] (f : G →* H) (m : ℕ) :
    filtration k G m ≤ (filtration k H m).comap (map k f).toLinearMap :=
  SetLike.le_def.2 fun _ hx =>
    Submodule.mem_comap.2 ((congrArg (levelMap k f m) hx).trans (map_zero _))

/-- Maps of completed group algebras compose. -/
theorem map_map {H K : Type*} [Group H] [Group K] (f : G →* H) (g : H →* K)
    (x : GroupAlgebraCompletion k G) : map k g (map k f x) = map k (g.comp f) x := by
  refine ext k _ fun m => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G m x)
  rw [proj_map g (proj_map f ha.symm), proj_map (g.comp f) ha.symm, mapDomainAlgHom_comp]
  rfl

/-- The identity induces the identity of the completed group algebra. -/
theorem map_id (x : GroupAlgebraCompletion k G) : map k (MonoidHom.id G) x = x := by
  refine ext k _ fun m => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G m x)
  rw [proj_map _ ha.symm, mapDomainAlgHom_id, ← ha]
  rfl

/-- Isomorphic groups have isomorphic completed group algebras. -/
theorem exists_mapEquiv {H : Type*} [Group H] (f : G ≃* H) :
    ∃ e : GroupAlgebraCompletion k G ≃ₐ[k] GroupAlgebraCompletion k H,
      (∀ x, e x = map k f x) ∧ ∀ m x, e x ∈ filtration k H m ↔ x ∈ filtration k G m := by
  have h1 : ∀ x, map k (f.symm : H →* G) (map k (f : G →* H) x) = x := fun x => by
    rw [map_map, MulEquiv.coe_monoidHom_symm_comp_coe_monoidHom]
    exact map_id x
  have h2 : ∀ x, map k (f : G →* H) (map k (f.symm : H →* G) x) = x := fun x => by
    rw [map_map, MulEquiv.coe_monoidHom_comp_coe_monoidHom_symm]
    exact map_id x
  refine ⟨AlgEquiv.ofAlgHom (map k f) (map k f.symm) (AlgHom.ext h2) (AlgHom.ext h1), fun _ => rfl,
    fun m x => ⟨fun h => ?_, fun h => filtration_le_comap _ m h⟩⟩
  exact h1 x ▸ filtration_le_comap _ m h

/-- The completed group algebra is the completion of the group algebra. -/
theorem isCompletion_groupAlgebra :
    IsCompletion (augPow k G) (filtration k G) (of k G).toLinearMap := by
  refine isCompletion_of_forall (augPow_antitone k G) (antitone_nat_of_succ_le fun m x hx => ?_)
    (fun m a => of_mem_filtration_iff) exists_sub_of_mem (fun z hz => ext k G fun m => ?_)
    fun a ha => ?_
  · exact (x.2 m).symm.trans ((congrArg (transition k G m) hx).trans (map_zero _))
  · exact (hz m).trans (map_zero _).symm
  · obtain ⟨x, hx⟩ := exists_of_sequence fun m => ha m (m + 1) (Nat.le_succ m)
    exact ⟨x, fun m => sub_eq_zero.2 (hx m)⟩

end Completion

variable (k : Type*) [Field k] (G : Type*) [Group G]

/-- The completed group algebra of the square is the completion of the tensor square of the group
algebra. -/
theorem isCompletion_square :
    IsCompletion (tensorFiltration (augPow k G) (augPow k G)) (filtration k (G × G))
      ((of k (G × G)).comp (toSquare k G)).toLinearMap := by
  refine isCompletion_groupAlgebra.of_comp (j := (ofSquare k G).toLinearMap)
    (fun a => congrArg (of k (G × G)) (toSquare_ofSquare a)) (augPow_antitone k _)
    (antitone_tensorFiltration (augPow_antitone k G) (augPow_antitone k G))
    (fun m a ha => ofSquare_mem_augTensor_iff.2 ha) (fun m t => ⟨toSquare k G t, ?_⟩)
    fun m t ht => of_mem_filtration_iff.2 (ofSquare_mem_augTensor_iff.1
      ((ofSquare_toSquare t).symm ▸ ht))
  rw [AlgHom.toLinearMap_apply, ofSquare_toSquare, sub_self]
  exact zero_mem _

/-- The antipode of the group algebra respects the powers of the augmentation ideal. -/
theorem antipode_mem_augPow {m : ℕ} {a : MonoidAlgebra k G} (ha : a ∈ augPow k G m) :
    HopfAlgebra.antipode k a ∈ augPow k G m := by
  have hanti : ∀ x y : MonoidAlgebra k G, HopfAlgebra.antipode k (x * y) =
      HopfAlgebra.antipode k y * HopfAlgebra.antipode k x := fun x y => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', mul_add]
    | single g r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', add_mul]
      | single g' r' => simp [single_mul_single, mul_comm r r']
  induction m generalizing a with
  | zero => exact Submodule.mem_top
  | succ m ih =>
    rw [augPow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    rw [hanti]
    refine mul_mem_augPow_add (m := m) (n := 1) (ih hy) ?_
    rw [augPow_one]
    rw [augSub_eq_span] at hx
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
      (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun r x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ r hx) hx
    rintro _ ⟨g, rfl⟩
    simp only [map_sub, antipode_single, HopfAlgebra.antipode_one]
    exact single_sub_one_mem g⁻¹

variable {k G} in
/-- The inclusion `x ↦ x ⊗ 1` on the group algebra. -/
theorem includeLeft_of (b : MonoidAlgebra k G) :
    includeLeft k G (of k G b) = (of k (G × G)).comp (toSquare k G) (b ⊗ₜ 1) := by
  rw [AlgHom.comp_apply, toSquare, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

variable {k G} in
/-- The inclusion `x ↦ 1 ⊗ x` on the group algebra. -/
theorem includeRight_of (b : MonoidAlgebra k G) :
    includeRight k G (of k G b) = (of k (G × G)).comp (toSquare k G) (1 ⊗ₜ b) := by
  rw [AlgHom.comp_apply, toSquare, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

variable {k G} in
/-- The completed comultiplication on the group algebra. -/
theorem comul_of (b : MonoidAlgebra k G) :
    comul k G (of k G b) = (of k (G × G)).comp (toSquare k G) (Coalgebra.comul b) := by
  rw [AlgHom.comp_apply, toSquare_comul]
  rfl

/-- **The completed group algebra is a complete Hopf algebra**, in which group elements have
counit one and antipode the inverse. -/
theorem exists_completeHopfAlgebra_groupAlgebra :
    ∃ H : CompleteHopfAlgebra (filtration k G) (filtration k (G × G)) (includeLeft k G)
        (includeRight k G) (comul k G),
      (∀ g, H.counit (of k G (single g 1)) = 1) ∧
        ∀ g, H.antipode (of k G (single g 1)) = of k G (single g⁻¹ 1) := by
  have hε : ∀ b ∈ augPow k G 1, Coalgebra.counit (R := k) b = 0 := fun b hb => by
    rw [augPow_one, mem_augSub] at hb
    refine Eq.trans ?_ hb
    clear hb
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b c hb hc => rw [map_add, map_add, hb, hc]
    | single g r => simp
  have hS : ∀ m, augPow k G m ≤ (augPow k G m).comap (HopfAlgebra.antipode k) :=
    fun m b hb => antipode_mem_augPow k G hb
  obtain ⟨H, h1, h2⟩ := exists_completeHopfAlgebra (augPow_zero k G) (augPow_antitone k G) hε hS
    isCompletion_groupAlgebra (isCompletion_square k G) mul_mem_filtration mul_mem_filtration
    includeLeft_of includeRight_of comul_of (filtration_le_comap _) (filtration_le_comap _)
    (filtration_le_comap _)
  exact ⟨H, fun g => (h1 _).trans (by simp), fun g => (h2 _).trans (by simp)⟩

variable {k G} in
/-- The elements of a group with group-like values form a subgroup. -/
theorem groupLike_of_closure {A A₂ : Type*} [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
    {l r Δ : A →ₐ[k] A₂} {θ : MonoidAlgebra k G →ₐ[k] A} (hcomm : ∀ x y, Commute (l x) (r y))
    {s : Set G} (hs : Subgroup.closure s = ⊤)
    (hθ : ∀ g ∈ s, Δ (θ (single g 1)) = l (θ (single g 1)) * r (θ (single g 1))) (g : G) :
    Δ (θ (single g 1)) = l (θ (single g 1)) * r (θ (single g 1)) := by
  have hmul : ∀ g h, θ (single (g * h) 1) = θ (single g 1) * θ (single h 1) := fun g h => by
    rw [← map_mul, single_mul_single, mul_one]
  have hone : θ (single 1 1) = 1 := map_one θ
  have hprod : ∀ g h, l (θ (single (g * h) 1)) * r (θ (single (g * h) 1)) =
      (l (θ (single g 1)) * r (θ (single g 1))) * (l (θ (single h 1)) * r (θ (single h 1))) :=
    fun g h => by
      rw [hmul, map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (r _), (hcomm _ _).eq.symm,
        mul_assoc]
  have hg : g ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact hθ g hg
  | one => rw [hone, map_one, map_one, map_one, mul_one]
  | mul g h _ _ hg hh => rw [hprod, ← hg, ← hh, hmul, map_mul]
  | inv g _ hg =>
    refine left_inv_eq_right_inv (a := Δ (θ (single g 1))) ?_ ?_
    · rw [← map_mul, ← hmul, inv_mul_cancel, hone, map_one]
    · rw [hg, ← hprod, mul_inv_cancel, hone, map_one, map_one, mul_one]

variable {k G} in
/-- **Expansions of a group.**  Let the algebra `A` be the completion of the group algebra by a map
`θ` whose values on generators of the group are group-like for a comultiplication of `A`.  Then `A`
is a complete Hopf algebra, and `θ` extends to an isomorphism with the completed group algebra. -/
theorem exists_isIso_of_groupLike {A A₂ : Type*} [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
    {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r Δ : A →ₐ[k] A₂}
    {θ : MonoidAlgebra k G →ₐ[k] A} (h : IsCompletion (augPow k G) F θ.toLinearMap)
    (h₂ : IsCompletion (tensorFiltration F F) F₂ (tensorLift l r))
    (hmul : ∀ {i j x y}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hmul₂ : ∀ {i j x y}, x ∈ F₂ i → y ∈ F₂ j → x * y ∈ F₂ (i + j))
    (hcomm : ∀ x y, Commute (l x) (r y)) (hl : ∀ m, F m ≤ (F₂ m).comap l.toLinearMap)
    (hr : ∀ m, F m ≤ (F₂ m).comap r.toLinearMap) (hΔ : ∀ m, F m ≤ (F₂ m).comap Δ.toLinearMap)
    {s : Set G} (hs : Subgroup.closure s = ⊤)
    (hθ : ∀ g ∈ s, Δ (θ (single g 1)) = l (θ (single g 1)) * r (θ (single g 1)))
    (H : CompleteHopfAlgebra (filtration k G) (filtration k (G × G)) (includeLeft k G)
      (includeRight k G) (comul k G)) :
    ∃ (H' : CompleteHopfAlgebra F F₂ l r Δ) (φ : GroupAlgebraCompletion k G →ₐ[k] A),
      H.IsIso H' φ ∧ ∀ b, φ (of k G b) = θ b := by
  let f₂ : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₐ[k] A₂ :=
    Algebra.TensorProduct.lift (l.comp θ) (r.comp θ) fun _ _ => hcomm _ _
  have hf₂ : ∀ a b, f₂ (a ⊗ₜ b) = l (θ a) * r (θ b) := Algebra.TensorProduct.lift_tmul _ _ _
  have h1 : ∀ b, l (θ b) = f₂ (b ⊗ₜ 1) := fun b => by rw [hf₂, map_one, map_one, mul_one]
  have h3 : ∀ b, r (θ b) = f₂ (1 ⊗ₜ b) := fun b => by rw [hf₂, map_one, map_one, one_mul]
  have h4 : ∀ b, Δ (θ b) = f₂ (Coalgebra.comul b) := fun b => by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | single g c =>
      have e : single g c = c • single g (1 : k) := by rw [smul_single, smul_eq_mul, mul_one]
      have e' : Coalgebra.comul (R := k) (single g (1 : k)) =
          single g (1 : k) ⊗ₜ single g (1 : k) := by simp
      rw [e, map_smul, map_smul, map_smul, map_smul, groupLike_of_closure hcomm hs hθ, e', hf₂]
  have hA := augPow_antitone k G
  have hA₀ := augPow_zero k G
  exact H.exists_isIso_of_isCompletion isCompletion_groupAlgebra h (isCompletion_square k G)
    (h.square hA₀ hA h₂ h1 h3) hA₀ hA (tensorFiltration_zero hA₀ hA₀)
    (antitone_tensorFiltration hA hA) hmul hmul₂ includeLeft_of includeRight_of comul_of h1 h3 h4
    hl hr hΔ

end StatementNotions
