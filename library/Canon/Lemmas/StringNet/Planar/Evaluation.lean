/-
The evaluation of a graph on the sphere, computed by contracting its vertices.
-/
import Canon.Lemmas.StringNet.EdgePairing
import Canon.Lemmas.StringNet.Planar.ConstantLoops
import Canon.Lemmas.StringNet.Planar.Loops
import Canon.Lemmas.StringNet.SphereCompose

/-!
# The evaluation on the sphere by contraction

The evaluation of the graph dual to a cell decomposition of the sphere is the composite of the
morphisms at its vertices along its strands, in any order in which the vertices are joined one after
the other.

## Main definitions

* `StringNet.Contraction.value`: the value of a contraction of all vertices.

## Main results

* `StringNet.Contraction.value_comp_loops`: loops around all vertices may be removed.
* `StringNet.Contraction.graphEvaluation_smul_id`: the evaluation is the value of any contraction.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

namespace Contraction

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}
  {a b : List D}

/-- On the sphere a contraction of all vertices joins one strand less than there are vertices of the
cell decomposition at both ends to the contracted part. -/
theorem caps_add_one (hM : M.HasGenus 0) (hbase : ∀ f, M.face (base f) = f) {f₀ : F}
    (s : Contraction M base (walk M (base f₀)) []) (hs : (f₀ :: s.faces).Nodup)
    (hs' : ∀ f, f ∈ f₀ :: s.faces) : s.caps + 1 = Nat.card V := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  have hE : Fintype.card D = 2 * Fintype.card E := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := M.edge) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _), Finset.sum_const_nat (m := 2), mul_comm,
      Finset.card_univ]
    intro e _
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rw [← Finset.card_pair (M.flip_ne d)]
    congr 1
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [eq_comm, M.edge_eq_iff, or_comm]
  have hF : Fintype.card D = ∑ f, (walk M (base f)).length := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := M.face) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← List.toFinset_card_of_nodup (nodup_walk M (base f))]
    congr 1
    ext d
    rw [List.mem_toFinset, mem_walk_base_iff M hbase]
    simp
  have hu : (f₀ :: s.faces).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun f => List.mem_toFinset.2 (hs' f)
  have hl : ((f₀ :: s.faces).map fun f => (walk M (base f)).length).sum =
      ∑ f, (walk M (base f)).length := by
    rw [← List.sum_toFinset _ hs, hu]
  have hc : (f₀ :: s.faces).length = Fintype.card F := by
    rw [← List.toFinset_card_of_nodup hs, hu, Finset.card_univ]
  have h := s.length_add_sum
  have hχ := hM.2.2
  rw [Nat.card_eq_fintype_card (α := E), Nat.card_eq_fintype_card (α := F)] at hχ
  simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at h hl hc
  omega

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : D → C}
  {e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C} {ψ ψ₁ ψ₂ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f))}

/-- Only the vertices that are contracted count. -/
theorem eval_congr (s : Contraction M base a b) (h : ∀ f ∈ s.faces, ψ f = ψ₁ f) :
    s.eval L e ψ = s.eval L e ψ₁ := by
  induction s with
  | refl a => rfl
  | trans s s' ih ih' =>
    rw [eval, eval, ih fun f hf => h f (List.mem_append_left _ hf),
      ih' fun f hf => h f (List.mem_append_right _ hf)]
  | cons d s ih => rw [eval, eval, ih h]
  | cap d a => rfl
  | join f d w a hw => rw [eval, eval, h f (List.mem_singleton_self f)]

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The morphism of a contraction is linear in the morphism at a vertex that is contracted once. -/
theorem eval_linear (s : Contraction M base a b) (hs : s.faces.Nodup) {f₀ : F} (hf : f₀ ∈ s.faces)
    (h₁ : ∀ f ≠ f₀, ψ f = ψ₁ f) (h₂ : ∀ f ≠ f₀, ψ f = ψ₂ f) {c₁ c₂ : k}
    (h : ψ f₀ = c₁ • ψ₁ f₀ + c₂ • ψ₂ f₀) :
    s.eval L e ψ = c₁ • s.eval L e ψ₁ + c₂ • s.eval L e ψ₂ := by
  induction s with
  | refl a => exact absurd hf List.not_mem_nil
  | trans s s' ih ih' =>
    obtain ⟨hs₁, hs₂, hd⟩ := List.nodup_append'.1 hs
    simp only [eval]
    rcases List.mem_append.1 hf with hf | hf
    · have hne : ∀ f ∈ s'.faces, f ≠ f₀ := fun f hf' h' => hd hf (h' ▸ hf')
      rw [ih hs₁ hf, ← s'.eval_congr fun f hf' => h₁ f (hne f hf'),
        ← s'.eval_congr fun f hf' => h₂ f (hne f hf'), Preadditive.add_comp, Linear.smul_comp,
        Linear.smul_comp]
    · have hne : ∀ f ∈ s.faces, f ≠ f₀ := fun f hf' h' => hd (h' ▸ hf') hf
      rw [ih' hs₂ hf, ← s.eval_congr fun f hf' => h₁ f (hne f hf'),
        ← s.eval_congr fun f hf' => h₂ f (hne f hf'), Preadditive.comp_add, Linear.comp_smul,
        Linear.comp_smul]
  | cons d s ih =>
    simp only [eval]
    rw [ih hs hf, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.whiskerLeft_smul]
  | cap d a => exact absurd hf List.not_mem_nil
  | join f d w a hw =>
    obtain rfl := List.mem_singleton.1 hf
    simp only [eval, h, contractLeg]
    simp [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

end Linear

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Finite D] in
/-- The empty word of strands does not depend on how the word is written. -/
theorem unitWordIso_castIso (s : D → Bool) {l l' : List D} (h : l = l') :
    (unitWordIso (C := C) s l).inv ≫ (castIso (fun d => signed (s d) (𝟙_ C)) h).hom =
      (unitWordIso s l').inv := by
  subst h
  simp

omit [RightRigidCategory C] in
private theorem cap_aux {X Y W : C} (e : X ⊗ Y ⟶ 𝟙_ C) (a : 𝟙_ C ⟶ X) (b : 𝟙_ C ⟶ Y)
    (w : 𝟙_ C ⟶ W) (h : (a ⊗ₘ b) ≫ e = (ρ_ (𝟙_ C)).hom) :
    ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ w)))) ≫ (α_ X Y W).inv ≫ e ▷ W ≫
      (λ_ W).hom = w := by
  have h' : a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ w)) =
      𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ (b ⊗ₘ w)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h', Category.assoc, Category.assoc, associator_inv_naturality_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, h, tensorHom_def]
  monoidal

variable [PivotalCategoryB C]

/-- The contraction of the empty graph is the empty graph. -/
theorem unitWordIso_inv_comp_eval (o : Orientation M) (s : Contraction M base a b) :
    (unitWordIso (C := C) o.1 a).inv ≫ s.eval (leg M o fun _ => 𝟙_ C)
        (legPairing o fun _ => 𝟙_ C) (fun f => (unitWordIso o.1 (walk M (base f))).inv) =
      (unitWordIso o.1 b).inv := by
  induction s with
  | refl a => exact Category.comp_id _
  | trans s s' ih ih' => rw [eval, reassoc_of% ih, ih']
  | @cons d a b s ih =>
    change ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (o.1 d)).inv ⊗ₘ (unitWordIso o.1 a).inv)) ≫
      _ ◁ s.eval _ _ _ = (λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (o.1 d)).inv ⊗ₘ (unitWordIso o.1 b).inv)
    rw [← ih, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  | cap d a =>
    exact cap_aux (legPairing o (fun _ => 𝟙_ C) d) _ _ _
      (signedUnitIso_signedPairing (o.1 d) (o.1 (M.flip d)) (o.2 d))
  | join f d w a h =>
    have h1 := unitWordIso_append (C := C) o.1 w a
    rw [eval, unitWordIso_castIso]
    refine Eq.trans ?_ ((Iso.comp_inv_eq _).2 h1.symm)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact tensorHom_contractLeg (C := C) (legPairing o (fun _ => 𝟙_ C) d) _ _ _ _
        (signedUnitIso_signedPairing (o.1 d) (o.1 (M.flip d)) (o.2 d))

end Unit

section Loops

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Loops of the same colour around all vertices put a strand around the vertex in every face. -/
theorem cornerVertex_const (o : Orientation M) (A : C) (X : E → C) (f : F)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base (fun _ => A) (fun _ => η_ A (Aᘁ : C)) X f ψ =
      (ringVertex A ψ ≫ ringWord (leg M o X) A (walk M (base f))) ≫
        listMap (loopConv o (fun _ => A) X) (walk M (base f)) := by
  refine congrArg (· ≫ listMap (loopConv o (fun _ => A) X) (walk M (base f))) ?_
  rw [← thread_close_eq_ringWord]
  refine Eq.trans (b := pivotalCoevaluation A ≫ ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ ψ ≫
    thread (A := leg M o X) (P := fun _ => (Aᘁ : C)) (S := fun _ => A) (⇑(M.rot⁻¹ * M.flip))
      (fun _ => η_ A (Aᘁ : C)) _ (base f)) ▷ A ≫ (α_ _ _ _).hom ≫
        _ ◁ (eqToHom rfl ≫ ε_ A (Aᘁ : C)) ≫ (ρ_ _).hom) rfl ?_
  rw [ringVertex, eqToHom_refl, Category.id_comp]
  simp only [comp_whiskerRight, Category.assoc]

/-- A morphism on a strand may be moved from one end of the strand to the other one. -/
theorem comp_eval_toSource (o : Orientation M) {f₀ : F}
    (s : Contraction M base (walk M (base f₀)) []) {X Y : E → C} (g : ∀ e, X e ⟶ Y e)
    (ψ : ∀ f, 𝟙_ C ⟶
      listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d))) (walk M (base f))) :
    (ψ f₀ ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) ≫
        s.eval (leg M o X) (legPairing o X)
          (fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) =
      (ψ f₀ ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _) ≫
        s.eval (leg M o Y) (legPairing o Y)
          (fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _) := by
  have h (d : D) : (toTarget (o.1 (M.flip d)) (g (M.edge (M.flip d))) ⊗ₘ
      toTarget (o.1 d) (g (M.edge d))) ≫ legPairing o Y d =
        (toSource (o.1 (M.flip d)) (g (M.edge (M.flip d))) ⊗ₘ
          toSource (o.1 d) (g (M.edge d))) ≫ legPairing o X d :=
    (dartPairing_natural M o (fun b e => toTarget b (g e))
      (fun b e => signedPairing b (Y e)) d).trans
      ((dartPairing_toSource g d).symm.trans (dartPairing_natural M o (fun b e => toSource b (g e))
        (fun b e => signedPairing b (X e)) d).symm)
  rw [Category.assoc, Category.assoc, s.listMap_comp_eval _ (fun _ => rfl),
    s.listMap_comp_eval (e := fun d => (toSource (o.1 (M.flip d)) (g (M.edge (M.flip d))) ⊗ₘ
          toSource (o.1 d) (g (M.edge d))) ≫ legPairing o X d) _ h]
  rfl

end Loops

section Value

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The value of a contraction is linear in the morphism at every vertex. -/
theorem comp_eval_linear {L : D → C} {e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C}
    {ψ ψ₁ ψ₂ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f))} {f₀ : F}
    (s : Contraction M base (walk M (base f₀)) []) (hs : (f₀ :: s.faces).Nodup) {f₁ : F}
    (hf : f₁ ∈ f₀ :: s.faces) (h₁ : ∀ f ≠ f₁, ψ f = ψ₁ f) (h₂ : ∀ f ≠ f₁, ψ f = ψ₂ f) {c₁ c₂ : k}
    (h : ψ f₁ = c₁ • ψ₁ f₁ + c₂ • ψ₂ f₁) :
    ψ f₀ ≫ s.eval L e ψ = c₁ • (ψ₁ f₀ ≫ s.eval L e ψ₁) + c₂ • (ψ₂ f₀ ≫ s.eval L e ψ₂) := by
  obtain ⟨hs₀, hs⟩ := List.nodup_cons.1 hs
  rcases List.mem_cons.1 hf with rfl | hf
  · have hne : ∀ f ∈ s.faces, f ≠ f₁ := fun f hf' h' => hs₀ (h' ▸ hf')
    rw [← s.eval_congr fun f hf' => h₁ f (hne f hf'), ← s.eval_congr fun f hf' => h₂ f (hne f hf'),
      h, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp]
  · have hne : f₀ ≠ f₁ := fun h' => hs₀ (h' ▸ hf)
    rw [s.eval_linear hs hf h₁ h₂ h, ← h₁ f₀ hne, ← h₂ f₀ hne, Preadditive.comp_add,
      Linear.comp_smul, Linear.comp_smul]

variable [RightRigidCategory C] [PivotalCategoryB C] (o : Orientation M)

/-- The value of a contraction of all vertices, as a functional on the string nets. -/
noncomputable def value {f₀ : F} (s : Contraction M base (walk M (base f₀)) [])
    (hs : (f₀ :: s.faces).Nodup) (hs' : ∀ f, f ∈ f₀ :: s.faces) :
    space k C M o base →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
  lift (fun X ψ => ψ f₀ ≫ s.eval (leg M o X) (legPairing o X) ψ)
    (fun X ψ ψ₁ ψ₂ f h hf => by
      have := comp_eval_linear k (e := legPairing o X) s hs (hs' f)
        (fun f' hf' => (h f' hf').1.symm) (fun f' hf' => (h f' hf').2.symm) (c₁ := 1) (c₂ := 1)
        (by rw [one_smul, one_smul, hf])
      rwa [one_smul, one_smul] at this)
    (fun X ψ ψ₁ f c h hf => by
      have := comp_eval_linear k (e := legPairing o X) s hs (hs' f) (fun f' hf' => (h f' hf').symm)
        (fun f' hf' => (h f' hf').symm) (c₁ := c) (c₂ := 0) (by rw [zero_smul, add_zero, hf])
      rwa [zero_smul, add_zero] at this)
    (fun _ _ g ψ => comp_eval_toSource o s g ψ)

omit [Finite D] in
/-- A strand around nothing is a loop. -/
theorem ringVertex_comp_ringWord_nil (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (L : D → C) (A : C) (z : 𝟙_ C ⟶ 𝟙_ C) :
    ringVertex A z ≫ ringWord L A [] = scalarDim k A • z := by
  obtain ⟨c, rfl⟩ := exists_smul_id_eq hunit z
  have h : pivotalCoevaluation A ≫ ε_ A (Aᘁ : C) = scalarDim k A • 𝟙 (𝟙_ C) := by
    rw [scalarDim, endScalar_smul_id_eq hunit, dim, leftTrace, Category.comp_id,
      pivotalCoevaluation, Category.assoc]
  rw [smul_comm, ← h, ringVertex, ringWord, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Linear.comp_smul, Category.comp_id,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp, Category.assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The value of a contraction removes loops of the same colour around all vertices. -/
theorem value_comp_loops [IsSpherical C] (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {f₀ : F} (s : Contraction M base (walk M (base f₀)) []) (hs : (f₀ :: s.faces).Nodup)
    (hs' : ∀ f, f ∈ f₀ :: s.faces) (A : C) :
    value k o s hs hs' ∘ₗ loops k M o base (fun _ => A) =
      scalarDim k A ^ (s.caps + 1) • value k o s hs hs' := by
  refine hom_ext fun X ψ => ?_
  rw [LinearMap.comp_apply, loops, cornerLoops, lift_mk, LinearMap.smul_apply, value, lift_mk,
    lift_mk]
  have ht (d : D) : (loopConv o (fun _ => A) X (M.flip d) ⊗ₘ loopConv o (fun _ => A) X d) ≫
      legPairing o (loopColour o (fun _ => A) X) d =
        nestPairing (pivotalEvaluation A) (legPairing o X d) (ε_ A (Aᘁ : C)) := by
    rw [loopConv_tensorHom_loopConv_comp_legPairing, eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.id_comp]
  have h := s.listMap_comp_eval (loopConv o (fun _ => A) X) ht
    fun f => ringVertex A (ψ f) ≫ ringWord (leg M o X) A (walk M (base f))
  simp only [cornerVertex_const, Category.assoc] at h ⊢
  rw [h, ← Category.assoc (ringWord _ _ _), s.ringWord_comp_eval k hunit, Linear.smul_comp,
    Linear.comp_smul, listMap_nil, Category.comp_id, ringVertex_comp_whiskerRight_assoc,
    ringVertex_comp_ringWord_nil k hunit, smul_smul, pow_succ]

end Value

/-- **The evaluation of a graph on the sphere is the value of any contraction of its vertices.** -/
theorem graphEvaluation_smul_id (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F} (hM : M.HasGenus 0)
    (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f}) {f₀ : F}
    (s : Contraction M base.1 (walk M (base.1 f₀)) []) (hs : (f₀ :: s.faces).Nodup)
    (hs' : ∀ f, f ∈ f₀ :: s.faces) (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M hM o base X ψ • 𝟙 (𝟙_ C) =
      ψ f₀ ≫ s.eval (leg M o X) (legPairing o X) ψ := by
  have hunit := IsFusion.unit_end (k := k) (C := C)
  let q : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[k] k :=
    (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C))) hunit).symm
  have hq (c : k) : q (c • 𝟙 (𝟙_ C)) = c :=
    (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C))) hunit).symm_apply_apply c
  have h := eq_smul_sphereEvaluation_of_loops_const k hM o base
    (q.toLinearMap ∘ₗ value k o s hs hs') fun A => by
      rw [LinearMap.comp_assoc, value_comp_loops k o hunit, s.caps_add_one hM base.2 hs hs',
        LinearMap.comp_smul]
  have h1 : value k o s hs hs' (emptyNet k M o base.1) = 𝟙 (𝟙_ C) := by
    rw [emptyNet, value, lift_mk]
    exact s.unitWordIso_inv_comp_eval o
  have h2 := LinearMap.congr_fun h (mk k M o base.1 X ψ)
  have h3 : q (𝟙 (𝟙_ C)) = 1 := by simpa using hq 1
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.comp_apply, h1, LinearEquiv.coe_coe, h3,
    one_smul, value, lift_mk] at h2
  exact q.injective ((hq _).trans h2.symm)

end Contraction

end StringNet
