import Canon.Lemmas.StringNet.EdgeMoveClosed
import Canon.Lemmas.StringNet.FaceDualityUnit
import Canon.Lemmas.StringNet.SphereLoop

/-!
# The evaluation on the sphere and the composition of two vertices

When an edge between two faces is erased, the two vertices in these faces are replaced by their
composite along the strand across the edge. This carries the empty graph to the empty graph, so
it keeps the evaluation of every coloured graph on the sphere: this is the composition property
of the evaluation for a disc that holds two vertices joined by a strand.

## Main results

* `StringNet.eraseEdgeNet_emptyNet`: erasing an edge keeps the empty graph.
* `StringNet.sphereEvaluation_eraseEdgeNet`: erasing an edge keeps the evaluation on the sphere.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {D : Type t}

/-- The colour of the empty graph at a word cut in two. -/
theorem unitWordIso_append (s : D → Bool) : ∀ R T : List D,
    (unitWordIso (C := C) s (R ++ T)).inv ≫
        (appIso (fun d => signed (s d) (𝟙_ C)) R T).hom =
      (λ_ (𝟙_ C)).inv ≫ ((unitWordIso (C := C) s R).inv ⊗ₘ (unitWordIso (C := C) s T).inv)
  | [], T => by
    change (unitWordIso (C := C) s T).inv ≫ (λ_ _).inv =
      (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (unitWordIso (C := C) s T).inv)
    rw [id_tensorHom, leftUnitor_inv_naturality]
  | y :: R, T => by
    rw [appIso_cons_hom]
    change ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s y)).inv ⊗ₘ
      (unitWordIso (C := C) s (R ++ T)).inv)) ≫
      signed (s y) (𝟙_ C) ◁ (appIso (fun d => signed (s d) (𝟙_ C)) R T).hom ≫ (α_ _ _ _).inv =
      (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s y)).inv ⊗ₘ
        (unitWordIso (C := C) s R).inv)) ⊗ₘ (unitWordIso (C := C) s T).inv)
    rw [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      unitWordIso_append s R T]
    simp only [tensorHom_def]
    monoidal

omit [RightRigidCategory C] in
/-- Two vertices that close to one along a strand contract to the product of the other legs. -/
theorem tensorHom_contractLeg {A B W W' : C} (e : B ⊗ A ⟶ 𝟙_ C) (a : 𝟙_ C ⟶ B) (b : 𝟙_ C ⟶ A)
    (u : 𝟙_ C ⟶ W) (w : 𝟙_ C ⟶ W') (h : (a ⊗ₘ b) ≫ e = (ρ_ (𝟙_ C)).hom) :
    ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ w)) ≫ contractLeg e ((λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ u)) ▷ W' =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ w) := by
  have h1 : a ≫ contractLeg e ((λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ u)) = u := by
    rw [contractLeg, tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ (a ▷ 𝟙_ C ≫ B ◁ b) ⊗≫ ((B ⊗ A) ◁ u ≫ e ▷ W) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((a ⊗ₘ b) ≫ e) ⊗≫ u ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, tensorHom_def]
        monoidal
      _ = u := by
        rw [h]
        monoidal
  rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, h1, Category.comp_id]

variable [PivotalCategoryB C]

/-- The two legs of a strand coloured by the unit object close to one. -/
theorem signedUnitIso_signedPairing (b b' : Bool) (h : b' = !b) :
    ((signedUnitIso (C := C) b').inv ⊗ₘ (signedUnitIso b).inv) ≫
        eqToHom (congrArg (fun x => signed x (𝟙_ C) ⊗ signed b (𝟙_ C)) h) ≫
          signedPairing b (𝟙_ C) = (ρ_ (𝟙_ C)).hom := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  cases b
  · exact signedDuality_unit false
  · exact signedDuality_unit true

variable {E V F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The composite of two vertices of the empty graph is the vertex of the empty graph. -/
theorem eraseEdgeVertex_unit (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f)) (f : F') :
    eraseEdgeVertex h ho hd hd' hbase (fun _ => 𝟙_ C)
        (fun f => (unitWordIso o.1 (walk M (base f))).inv) f =
      (unitWordIso o'.1 (walk M' (base' f))).inv := by
  have hcast : ∀ {T T' : C} (_ : T = T') {a : 𝟙_ C ⟶ T} {a' : 𝟙_ C ⟶ T'} (e : T = T'),
      HEq a a' → a ≫ eqToHom e = a' := by
    rintro T _ rfl a a' e ha
    rw [eq_of_heq ha, eqToHom_refl, Category.comp_id]
  have hsign : (walk M' (base' f)).map o'.1 = ((walk M' (base' f)).map ι).map o.1 := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => ho x
  have hcons : ∀ y : D, walk M y = y :: (walk M y).tail := fun y => by
    exact iterate_eq_cons_tail _ _ (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts y))
  have hfirst : ∀ (y : D) (hy : base (M.face y) = y),
      (unitWordIso (C := C) o.1 (walk M (base (M.face y)))).inv ≫
          eqToHom (boundaryWord_eq_tensor (o := o) (fun _ => 𝟙_ C) hy) =
        (λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (o.1 y)).inv ⊗ₘ
          (unitWordIso (C := C) o.1 (walk M y).tail).inv) := fun y hy => by
    refine hcast (boundaryWord_eq_tensor (o := o) (fun _ => 𝟙_ C) hy) _
      (?_ : HEq _ (unitWordIso (C := C) o.1 (y :: (walk M y).tail)).inv)
    exact heq_unitWordIso_congr (by rw [hy, ← hcons])
  rw [eraseEdgeVertex]
  split_ifs with hx
  · rw [hfirst d hd, hfirst (M.flip d) hd', ← Category.assoc,
      tensorHom_contractLeg (C := C) (legPairing o (fun _ => 𝟙_ C) d) _ _ _ _
        (signedUnitIso_signedPairing (o.1 d) (o.1 (M.flip d)) (o.2 d)),
      ← unitWordIso_append o.1 (walk M d).tail (walk M (M.flip d)).tail]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc]
    refine hcast (boundaryWord_eraseEdge_merged h ho (fun _ => 𝟙_ C) hx) _
      (heq_unitWordIso_congr ?_)
    rw [hsign, h.map_iterate_faceStep (base' f) hx]
  · have hf := (hbase f).resolve_left hx
    refine hcast (boundaryWord_eraseEdge_of_ne h ho hd hd' (fun _ => 𝟙_ C) hf) _
      (heq_unitWordIso_congr ?_)
    rw [hsign, hf, h.map_iterate_faceStep_of_ne (base' f)]
    · intro h1
      rw [h1, hd] at hf
      exact h.ne_left _ hf.symm
    · intro h1
      rw [h1, hd'] at hf
      exact h.ne_right _ hf.symm

end Word

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C] in
/-- Erasing an edge keeps the empty graph. -/
theorem eraseEdgeNet_emptyNet (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = d) (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    eraseEdgeNet k C h ho hd hd' hb base'.2 (emptyNet k (C := C) M o base.1) =
      emptyNet k M' o' base'.1 := by
  rw [emptyNet, eraseEdgeNet_mk]
  exact congrArg (mk k M' o' base'.1 fun _ => 𝟙_ C)
    (funext fun f => eraseEdgeVertex_unit h ho hd hd' hb f)

/-- **The evaluation on the sphere keeps under composition of two vertices**: erasing an edge
between two faces replaces the two vertices by their composite along the strand across it and
does not change the number of a coloured graph. -/
theorem sphereEvaluation_eraseEdgeNet (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = d) (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) (x : space k C M o base.1) :
    sphereEvaluation k M' hM' o' base'
        (toClosed k C M' o' base'.1 (eraseEdgeNet k C h ho hd hd' hb base'.2 x)) =
      sphereEvaluation k M hM o base (toClosed k C M o base.1 x) := by
  obtain ⟨T, hT⟩ := exists_linearEquiv_of_comp_loops_of_bijective k
    (eraseEdgeNet k C h ho hd hd' hb base'.2) base.2 base'.2 h.vertEquiv
    h.vertEquiv.surjective
    (eraseEdgeNet_comp_loops_loopAt k h ho hd hd' hb base'.2)
    (bijective_eraseEdgeNet k C h ho hd hd' hb base'.2)
  have h1 := (existsUnique_sphereFunctional k hM
    (isTrivialNet_emptyNet k (C := C) M o base.1)).unique
      (y₁ := sphereEvaluation k M' hM' o' base' ∘ₗ T.toLinearMap)
      (y₂ := sphereEvaluation k M hM o base)
      (by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hT, eraseEdgeNet_emptyNet]
        exact graphEvaluation_empty k M' hM' o' base')
      (graphEvaluation_empty k M hM o base)
  rw [← h1, LinearMap.comp_apply, LinearEquiv.coe_coe, hT]

end StringNet
