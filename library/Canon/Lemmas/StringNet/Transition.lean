import Canon.Lemmas.StringNet.EdgeMoveClosed
import Canon.Lemmas.StringNet.EdgeMoveStateSum
import Canon.Lemmas.StringNet.EdgeNetBijective
import Canon.Lemmas.StringNet.VertexMoveClosed
import Canon.Lemmas.StringNet.VertexMoveCylinder
import Canon.Lemmas.StringNet.VertexNetSurjective
import Canon.Lemmas.StringNet.Weights
import Canon.StringNet.Transition

/-!
# Sequences of elementary moves: the string-net space and the state sums

A sequence of elementary moves between two cell decompositions of a surface gives the state sum
`f` of the cylinder cut along the sequence and a relation `R` between the string nets dual to
the two decompositions (`StringNet.IsTransition`). This file proves that every string net is
related to one of the other decomposition, that `R` induces a linear equivalence `T` of the
string-net spaces of the closed surface, and that the maps from the state spaces to these
spaces correspond under `T` along `f`: Lemma 5.2 of Kirillov's paper for two decompositions
joined by moves.

## Main results

* `StringNet.IsTransition.exists_rel`: the relation of a sequence of moves is total.
* `StringNet.IsTransition.rel_of_toClosed_eq`: the relation is one between classes in the
  string-net space of the closed surface.
* `StringNet.IsTransition.exists_linearEquiv`: the relation induces a linear equivalence of
  the string-net spaces of the closed surface, under which the maps of the two decompositions
  correspond along the state sum of the cylinder.
* `StringNet.IsTransition.comp_cylinderStateSum`: the state sum of the cylinder along a sequence
  of moves absorbs the state sum of the cylinder over the first decomposition.
* `StringNet.IsTransition.card_sub_card_add_card`: a sequence of moves keeps the Euler
  characteristic.
* `StringNet.isTransition_eraseVertexStateSum` and its three companions: the state sum and the
  relation of a single move.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- Along a sequence of elementary moves every string net dual to the first decomposition is
related to a string net dual to the last one. -/
theorem IsTransition.exists_rel
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) (a : space k C M o base.1) :
    ∃ b, R a b := by
  induction h with
  | refl => exact ⟨a, rfl⟩
  | eraseVertex h ho hb _ ih =>
    obtain ⟨b, hab⟩ := ih
    exact ⟨_, b, hab, rfl⟩
  | @addVertex _ _ _ _ _ _ _ _ _ _ _ _ _ _ base₁ base₂ _ _ _ _ h ho hb _ ih =>
    obtain ⟨b, hab⟩ := ih
    obtain ⟨c, rfl⟩ := eraseVertexNetOfCompatible_surjective (C := C) k h ho hb base₁.2 b
    rw [← eraseVertexNet_eq_ofCompatible k h ho hb base₂.2 base₁.2] at hab
    exact ⟨c, hab⟩
  | eraseEdge h ho hd hd' hb _ ih =>
    obtain ⟨b, hab⟩ := ih
    exact ⟨_, b, hab, rfl⟩
  | @addEdge _ _ _ _ _ _ _ _ _ _ _ _ _ _ base₁ _ _ _ _ _ h ho hd hd' hb _ ih =>
    obtain ⟨b, hab⟩ := ih
    obtain ⟨c, rfl⟩ := (bijective_eraseEdgeNet k C h ho hd hd' hb base₁.2).2 b
    exact ⟨c, hab⟩

/-- **The state sums of the cylinders between cell decompositions are the identity on string
nets.** For a sequence of elementary moves from `M` to `M'`, with `f` the state sum of the
cylinder and `R` the relation between the string nets dual to the two decompositions that the
moves give, there is a linear equivalence `T` of the string-net spaces of the closed surface
that takes the class of `a` to the class of `b` whenever `R a b`, and the maps
`Dg⁻¹ ^ |V| • toClosed ∘ weightedDualGraphMap` of the two decompositions correspond under `T` along
`f`. -/
theorem IsTransition.exists_linearEquiv
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    ∃ T : closedSpace k C M o base.1 ≃ₗ[k] closedSpace k C M' o' base'.1,
      (∀ a b, R a b → T (toClosed k C M o base.1 a) = toClosed k C M' o' base'.1 b) ∧
      (Dg.1⁻¹ ^ Nat.card V' • toClosed k C M' o' base'.1 ∘ₗ
          weightedDualGraphMap k M' o' base'.1 r.1) ∘ₗ f =
        T.toLinearMap ∘ₗ
          (Dg.1⁻¹ ^ Nat.card V •
            toClosed k C M o base.1 ∘ₗ weightedDualGraphMap k M o base.1 r.1) := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hD := sq_eq_finsum_scalarDim_sq k Dg.2
  induction h with
  | refl =>
    refine ⟨LinearEquiv.refl k _, fun a b hab => hab, ?_⟩
    rw [LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.smul_comp,
      LinearMap.comp_assoc]
    exact congrArg _
      (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base.1 base.2 r.1 hr)
  | @eraseVertex _ _ _ _ _ _ _ _ _ _ M₁ M₂ o₁ o₂ base₁ base₂ f R ι d h ho hb hf ih =>
    obtain ⟨T₁, hR, hρ⟩ := ih
    obtain ⟨T₂, hT, hG, -⟩ := exists_linearEquiv_eraseVertex k h ho
      base₁.2 hb base₂.2 r.1 hr Dg.1 hD
    refine ⟨T₁.trans T₂, ?_, ?_⟩
    · rintro a c ⟨b, hab, hbc⟩
      rw [LinearEquiv.trans_apply, hR a b hab, hT,
        ← eraseVertexNet_eq_ofCompatible k h ho hb base₁.2 base₂.2, hbc]
    · unfold eraseVertexStateSum cylinderStateSum
      rw [weightedCylinderSum_comp_weightedEraseVertex_comp_weightedCylinderSum k h ho base₁.2 hb
          base₂.2 r.1 hr Dg.1]
      refine LinearMap.ext fun x => ?_
      exact (LinearMap.congr_fun hG (f x)).trans (congrArg T₂ (LinearMap.congr_fun hρ x))
  | @addVertex _ _ _ _ _ V₂ _ _ _ _ M₁ M₂ o₁ o₂ base₁ base₂ f R ι d h ho hb hf ih =>
    obtain ⟨T₁, hR, hρ⟩ := ih
    obtain ⟨T₂, hT, -, hH⟩ :=
      exists_linearEquiv_eraseVertex k h ho base₂.2 hb base₁.2 r.1 hr Dg.1 hD
    refine ⟨T₁.trans T₂.symm, ?_, ?_⟩
    · intro a c hac
      rw [eraseVertexNet_eq_ofCompatible k h ho hb base₂.2 base₁.2] at hac
      rw [LinearEquiv.trans_apply, hR a _ hac, ← hT, LinearEquiv.symm_apply_apply]
    · refine LinearMap.ext fun x => ?_
      change _ = T₂.symm (T₁ _)
      -- the cylinder over the new decomposition on top is not seen in the closed surface
      have hA := LinearMap.congr_fun
        (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M₂ o₂ base₂.1 base₂.2 r.1 hr)
        (weightedAddVertex k h ho hb base₁.2 r.1 Dg.1 (weightedCylinderSum k M₁ o₁ base₁.1 r.1 (f
            x)))
      exact T₂.eq_symm_apply.2 ((congrArg (fun z => T₂ (Dg.1⁻¹ ^ Nat.card V₂ • z)) hA).trans
        ((LinearMap.congr_fun hH (f x)).trans (LinearMap.congr_fun hρ x)))
  | @eraseEdge _ _ _ _ _ _ _ _ _ _ M₁ M₂ o₁ o₂ base₁ base₂ f R ι d h ho hd hd' hb hf ih =>
    obtain ⟨T₁, hR, hρ⟩ := ih
    obtain ⟨T₂, hT, hG, -⟩ := exists_linearEquiv_eraseEdge k h ho
      base₁.2 hd hd' hb base₂.2 r.1 hr Dg.1
    refine ⟨T₁.trans T₂, ?_, ?_⟩
    · rintro a c ⟨b, hab, hbc⟩
      rw [LinearEquiv.trans_apply, hR a b hab, hT, hbc]
    · refine LinearMap.ext fun x => ?_
      exact (LinearMap.congr_fun hG (f x)).trans (congrArg T₂ (LinearMap.congr_fun hρ x))
  | @addEdge _ _ _ _ _ _ _ _ _ _ M₁ M₂ o₁ o₂ base₁ base₂ f R ι d h ho hd hd' hb hf ih =>
    obtain ⟨T₁, hR, hρ⟩ := ih
    obtain ⟨T₂, hT, -, hH⟩ :=
      exists_linearEquiv_eraseEdge k h ho base₂.2 hd hd' hb base₁.2 r.1 hr Dg.1
    refine ⟨T₁.trans T₂.symm, ?_, ?_⟩
    · intro a c hac
      rw [LinearEquiv.trans_apply, hR a _ hac, ← hT, LinearEquiv.symm_apply_apply]
    · refine LinearMap.ext fun x => ?_
      change _ = T₂.symm (T₁ _)
      exact T₂.eq_symm_apply.2 ((LinearMap.congr_fun hH (f x)).trans (LinearMap.congr_fun hρ x))

/-- Two string nets related to the same string net along a sequence of elementary moves have
the same class in the string-net space of the closed surface. -/
theorem IsTransition.toClosed_eq_of_rel
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) {a : space k C M o base.1}
    {b b' : space k C M' o' base'.1} (hb : R a b) (hb' : R a b') :
    toClosed k C M' o' base'.1 b = toClosed k C M' o' base'.1 b' := by
  obtain ⟨T, hT, -⟩ := h.exists_linearEquiv k r Dg M o base
  rw [← hT a b hb, hT a b' hb']

/-- Two string nets to which the same string net is related along a sequence of elementary
moves have the same class in the string-net space of the closed surface. -/
theorem IsTransition.toClosed_eq_of_rel_left
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) {a a' : space k C M o base.1}
    {b : space k C M' o' base'.1} (ha : R a b) (ha' : R a' b) :
    toClosed k C M o base.1 a = toClosed k C M o base.1 a' := by
  obtain ⟨T, hT, -⟩ := h.exists_linearEquiv k r Dg M o base
  exact T.injective ((hT a b ha).trans (hT a' b ha').symm)

/-- The state sum of the cylinder along a sequence of elementary moves is not zero, when the
string-net space of the closed surface is not zero. -/
theorem IsTransition.ne_zero
    [Nontrivial (closedSpace k C M o base.1)]
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) : f ≠ 0 := by
  rintro rfl
  obtain ⟨T, -, hT⟩ := h.exists_linearEquiv k r Dg M o base
  have hDg : Dg.1 ≠ 0 := fun h0 => by
    have hne := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rw [PivotalCategoryB.categoryDim, ← sq_eq_finsum_scalarDim_sq k Dg.2, h0,
      zero_pow two_ne_zero] at hne
    exact hne rfl
  obtain ⟨z, hz⟩ := exists_ne (0 : closedSpace k C M o base.1)
  obtain ⟨x, -, rfl⟩ := (bijOn_toClosed_comp_weightedDualGraphMap k M o base.1 base.2
      ⟨r.1, r.2.1⟩).surjOn
    (Set.mem_univ z)
  have h0 := LinearMap.congr_fun hT x
  rw [LinearMap.comp_zero, LinearMap.zero_apply] at h0
  have h1 := T.injective (h0.symm.trans (map_zero T).symm)
  exact hz ((smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (inv_ne_zero hDg)))

include r Dg in
/-- Two string nets with one class in the string-net space of the closed surface keep one class
there when a vertex of valency two is erased. -/
theorem toClosed_eraseVertexNet_congr
    {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
    {o₁ : Orientation M₁} {o₂ : Orientation M₂} {base₁ : F₁ → D₁} {base₂ : F₂ → D₂}
    {ι : D₂ → D₁} {d : D₁} (h : M₁.IsVertexErasure M₂ ι d) (ho : ∀ x, o₂.1 x = o₁.1 (ι x))
    (hM : ∀ f, M₁.face (base₁ f) = f) (hb : ∀ f, base₁ (M₁.face (ι (base₂ f))) = ι (base₂ f))
    (hb' : ∀ f, M₂.face (base₂ f) = f) {a b : space k C M₁ o₁ base₁}
    (hab : toClosed k C M₁ o₁ base₁ a = toClosed k C M₁ o₁ base₁ b) :
    toClosed k C M₂ o₂ base₂ (eraseVertexNet k h hM hb' a) =
      toClosed k C M₂ o₂ base₂ (eraseVertexNet k h hM hb' b) := by
  obtain ⟨T, hT, -⟩ := exists_linearEquiv_eraseVertex k h ho hM hb hb' r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1
    (sq_eq_finsum_scalarDim_sq k Dg.2)
  rw [eraseVertexNet_eq_ofCompatible k h ho hb hM hb', ← hT, ← hT, hab]

include r Dg in
/-- Two string nets with one class in the string-net space of the closed surface keep one class
there when an edge between two faces is erased. -/
theorem toClosed_eraseEdgeNet_congr
    {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
    {o₁ : Orientation M₁} {o₂ : Orientation M₂} {base₁ : F₁ → D₁} {base₂ : F₂ → D₂}
    {ι : D₂ → D₁} {d : D₁} (h : M₁.IsEdgeErasure M₂ ι d) (ho : ∀ x, o₂.1 x = o₁.1 (ι x))
    (hM : ∀ f, M₁.face (base₁ f) = f) (hd : base₁ (M₁.face d) = d)
    (hd' : base₁ (M₁.face (M₁.flip d)) = M₁.flip d)
    (hb : ∀ f, ι (base₂ f) = (M₁.rot⁻¹ * M₁.flip) d ∨
      base₁ (M₁.face (ι (base₂ f))) = ι (base₂ f))
    (hb' : ∀ f, M₂.face (base₂ f) = f) {a b : space k C M₁ o₁ base₁}
    (hab : toClosed k C M₁ o₁ base₁ a = toClosed k C M₁ o₁ base₁ b) :
    toClosed k C M₂ o₂ base₂ (eraseEdgeNet k C h ho hd hd' hb hb' a) =
      toClosed k C M₂ o₂ base₂ (eraseEdgeNet k C h ho hd hd' hb hb' b) := by
  obtain ⟨T, hT, -⟩ := exists_linearEquiv_eraseEdge k h ho hM hd hd' hb hb' r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1
  rw [← hT, ← hT, hab]

/-- The relation of a sequence of elementary moves is one between classes in the string-net
space of the closed surface: with a string net it contains every string net of the same class. -/
theorem IsTransition.rel_of_toClosed_eq
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) {a : space k C M o base.1}
    {b b' : space k C M' o' base'.1} (hab : R a b)
    (hbb : toClosed k C M' o' base'.1 b = toClosed k C M' o' base'.1 b') : R a b' := by
  induction h with
  | refl => exact hab.trans hbb
  | eraseVertex h ho hb _ ih =>
    obtain ⟨c, hc, hcb⟩ := hab
    exact ⟨c, hc, hcb.trans hbb⟩
  | @addVertex _ _ _ _ _ _ _ _ _ _ _ _ _ _ base₁ base₂ _ _ _ _ h ho hb _ ih =>
    exact ih hab (toClosed_eraseVertexNet_congr k r Dg h ho base₂.2 hb base₁.2 hbb)
  | eraseEdge h ho hd hd' hb _ ih =>
    obtain ⟨c, hc, hcb⟩ := hab
    exact ⟨c, hc, hcb.trans hbb⟩
  | @addEdge _ _ _ _ _ _ _ _ _ _ _ _ _ _ base₁ base₂ _ _ _ _ h ho hd hd' hb _ ih =>
    exact ih hab (toClosed_eraseEdgeNet_congr k r Dg h ho base₂.2 hd hd' hb base₁.2 hbb)

/-- The relation of a sequence of elementary moves is additive. -/
theorem IsTransition.rel_add
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) {a a' : space k C M o base.1}
    {b b' : space k C M' o' base'.1} (hab : R a b) (hab' : R a' b') : R (a + a') (b + b') := by
  induction h generalizing a a' with
  | refl => rw [map_add, map_add, hab, hab']
  | eraseVertex h ho hb _ ih =>
    obtain ⟨c, hc, hcb⟩ := hab
    obtain ⟨c', hc', hcb'⟩ := hab'
    exact ⟨c + c', ih hc hc', by simp only [map_add, hcb, hcb']⟩
  | addVertex h ho hb _ ih =>
    have h1 := ih hab hab'
    rw [← map_add] at h1
    exact h1
  | eraseEdge h ho hd hd' hb _ ih =>
    obtain ⟨c, hc, hcb⟩ := hab
    obtain ⟨c', hc', hcb'⟩ := hab'
    exact ⟨c + c', ih hc hc', by simp only [map_add, hcb, hcb']⟩
  | addEdge h ho hd hd' hb _ ih =>
    have h1 := ih hab hab'
    rw [← map_add] at h1
    exact h1

/-- The relation of a sequence of elementary moves is homogeneous. -/
theorem IsTransition.rel_smul
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) (c : k) {a : space k C M o base.1}
    {b : space k C M' o' base'.1} (hab : R a b) : R (c • a) (c • b) := by
  induction h generalizing a with
  | refl => rw [map_smul, map_smul, hab]
  | eraseVertex h ho hb _ ih =>
    obtain ⟨x, hx, hxb⟩ := hab
    exact ⟨c • x, ih hx, by simp only [map_smul, hxb]⟩
  | addVertex h ho hb _ ih =>
    have h1 := ih hab
    rw [← map_smul] at h1
    exact h1
  | eraseEdge h ho hd hd' hb _ ih =>
    obtain ⟨x, hx, hxb⟩ := hab
    exact ⟨c • x, ih hx, by simp only [map_smul, hxb]⟩
  | addEdge h ho hd hd' hb _ ih =>
    have h1 := ih hab
    rw [← map_smul] at h1
    exact h1

/-- The state sum of the cylinder along a sequence of elementary moves absorbs the state sum of
the cylinder over the first decomposition. -/
theorem IsTransition.comp_cylinderStateSum
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    f ∘ₗ weightedCylinderSum k M o base.1 r.1 = f := by
  induction h with
  | refl => exact cylinderStateSum_comp_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩
  | eraseVertex h ho hb _ ih => rw [LinearMap.comp_assoc, ih]
  | addVertex h ho hb _ ih => rw [LinearMap.comp_assoc, ih]
  | eraseEdge h ho hd hd' hb _ ih => rw [LinearMap.comp_assoc, ih]
  | addEdge h ho hd hd' hb _ ih => rw [LinearMap.comp_assoc, ih]

/-- A sequence of elementary moves keeps the Euler characteristic. -/
theorem IsTransition.card_sub_card_add_card
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    (Nat.card V' : ℤ) - Nat.card E' + Nat.card F' = Nat.card V - Nat.card E + Nat.card F := by
  induction h with
  | refl => rfl
  | eraseVertex h ho hb _ ih => rw [h.card_sub_card_add_card, ih]
  | addVertex h ho hb _ ih => rw [← h.card_sub_card_add_card, ih]
  | eraseEdge h ho hd hd' hb _ ih => rw [h.card_sub_card_add_card, ih]
  | addEdge h ho hd hd' hb _ ih => rw [← h.card_sub_card_add_card, ih]

section Step

variable {k r Dg M o base}
  {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
  {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {ι : D' → D} {d : D}

/-- **The move M1.** Erasing a vertex of valency two is a sequence of one move: its state sum
is the state sum of the cylinder of the move, and its relation is the graph on classes
of the map that fills in the erased vertex. -/
theorem isTransition_eraseVertexStateSum
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    IsTransition k r Dg M o base M' o' base' (eraseVertexStateSum k h ho hb base'.2 r Dg)
      fun a c => toClosed k C M' o' base'.1 (eraseVertexNet k h base.2 base'.2 a) =
        toClosed k C M' o' base'.1 c := by
  have h1 := IsTransition.eraseVertex (Dg := Dg) h ho hb (IsTransition.refl (k := k) (r := r)
    (M := M) (o := o) (base := base))
  have hf : eraseVertexStateSum k h ho hb base'.2 r Dg ∘ₗ weightedCylinderSum k M o base.1 r.1 =
      eraseVertexStateSum k h ho hb base'.2 r Dg := by
    rw [eraseVertexStateSum, cylinderStateSum, cylinderStateSum, LinearMap.comp_assoc,
      LinearMap.comp_assoc, cylinderStateSum_comp_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩]
  have hR : (fun (a : space k C M o base.1) (c : space k C M' o' base'.1) =>
      ∃ b, toClosed k C M o base.1 a = toClosed k C M o base.1 b ∧
        toClosed k C M' o' base'.1 (eraseVertexNet k h base.2 base'.2 b) =
          toClosed k C M' o' base'.1 c) =
      fun a c => toClosed k C M' o' base'.1 (eraseVertexNet k h base.2 base'.2 a) =
        toClosed k C M' o' base'.1 c := by
    funext a c
    exact propext ⟨fun ⟨b, hab, hbc⟩ =>
      (toClosed_eraseVertexNet_congr k r Dg h ho base.2 hb base'.2 hab).trans hbc,
      fun hac => ⟨a, rfl, hac⟩⟩
  unfold cylinderStateSum at h1
  rw [hf, hR] at h1
  exact h1

/-- **The inverse of the move M1.** Adding a vertex on an edge is a sequence of one move: its
state sum is the state sum of the cylinder of the move, and its relation is the converse of the
graph on classes of the map that fills in the new vertex. -/
theorem isTransition_addVertexStateSum
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    IsTransition k r Dg M' o' base' M o base (addVertexStateSum k h ho hb base'.2 r Dg)
      fun a c => toClosed k C M' o' base'.1 a =
        toClosed k C M' o' base'.1 (eraseVertexNet k h base.2 base'.2 c) := by
  have h1 := IsTransition.addVertex (Dg := Dg) h ho hb (IsTransition.refl (k := k)
    (r := r) (M := M') (o := o') (base := base'))
  have hf : addVertexStateSum k h ho hb base'.2 r Dg ∘ₗ weightedCylinderSum k M' o' base'.1 r.1 =
      addVertexStateSum k h ho hb base'.2 r Dg := by
    unfold addVertexStateSum cylinderStateSum
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc,
      cylinderStateSum_comp_cylinderStateSum k M' o' base'.1 base'.2 ⟨r.1, r.2.1⟩]
  unfold cylinderStateSum at h1
  rw [hf] at h1
  exact h1

variable (hd : base.1 (M.face d) = d) (hd' : base.1 (M.face (M.flip d)) = M.flip d)

/-- **The move M2.** Erasing an edge between two different faces is a sequence of one move:
its state sum is the state sum of the cylinder of the move, and its relation is the graph on
classes of the map that reads a graph dual to the old decomposition as a graph dual to the new
one. -/
theorem isTransition_eraseEdgeStateSum
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    IsTransition k r Dg M o base M' o' base' (eraseEdgeStateSum k h ho hd hd' hb base'.2 r)
      fun a c => toClosed k C M' o' base'.1 (eraseEdgeNet k C h ho hd hd' hb base'.2 a) =
        toClosed k C M' o' base'.1 c := by
  have h1 := IsTransition.eraseEdge (Dg := Dg) h ho hd hd' hb (IsTransition.refl (k := k)
    (r := r) (M := M) (o := o) (base := base))
  have hR : (fun (a : space k C M o base.1) (c : space k C M' o' base'.1) =>
      ∃ b, toClosed k C M o base.1 a = toClosed k C M o base.1 b ∧
        toClosed k C M' o' base'.1 (eraseEdgeNet k C h ho hd hd' hb base'.2 b) =
          toClosed k C M' o' base'.1 c) =
      fun a c => toClosed k C M' o' base'.1 (eraseEdgeNet k C h ho hd hd' hb base'.2 a) =
        toClosed k C M' o' base'.1 c := by
    funext a c
    exact propext ⟨fun ⟨b, hab, hbc⟩ =>
      (toClosed_eraseEdgeNet_congr k r Dg h ho base.2 hd hd' hb base'.2 hab).trans hbc,
      fun hac => ⟨a, rfl, hac⟩⟩
  unfold cylinderStateSum at h1
  rw [eraseEdgeStateSum_comp_cylinderStateSum k h ho base.2 hd hd' hb base'.2 r, hR] at h1
  exact h1

/-- **The inverse of the move M2.** Adding an edge across a face is a sequence of one move:
its state sum is the state sum of the cylinder of the move, and its relation is the converse of
the graph on classes of the map that reads a graph dual to the new decomposition as a graph dual
to the old one. -/
theorem isTransition_addEdgeStateSum
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    IsTransition k r Dg M' o' base' M o base (addEdgeStateSum k h ho hd hd' hb base'.2 r)
      fun a c => toClosed k C M' o' base'.1 a =
        toClosed k C M' o' base'.1 (eraseEdgeNet k C h ho hd hd' hb base'.2 c) := by
  have h1 := IsTransition.addEdge (Dg := Dg) h ho hd hd' hb (IsTransition.refl (k := k)
    (r := r) (M := M') (o := o') (base := base'))
  unfold cylinderStateSum at h1
  rw [addEdgeStateSum_comp_cylinderStateSum k h ho hd hd' hb base'.2 r] at h1
  exact h1

end Step

end StringNet
