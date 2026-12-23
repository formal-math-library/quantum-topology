import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.SourceRoots
import Canon.Lemmas.StringNet.Transition
import Canon.Lemmas.StringNet.TransitionConnect
import Canon.Lemmas.StringNet.UnitLabel

/-!
# The string-net space of a sphere is the ground field

For a cell decomposition of the sphere, the string-net space of the closed surface is spanned by
the class of any graph whose strands are coloured by the unit object and whose vertices are not
zero. The proof follows such graphs along moves to the sphere with one vertex and one loop.

## Main results

* `StringNet.IsTrivialNet`: a class of a graph with unit strands and nonzero vertices.
* `StringNet.exists_isTrivialNet`: there is such a class.
* `StringNet.existsUnique_sphereFunctional`: on the sphere a linear functional on the string-net
  space of the closed surface is determined by, and can take, any value at the empty graph.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB Autonomous

section Trivial

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

variable (M o base) in
/-- The class of a graph whose strands are coloured by objects isomorphic to the unit object and
whose vertices are nonzero. -/
def IsTrivialNet (x : space k C M o base) : Prop :=
  ∃ (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) (c : k),
    (∀ e, Nonempty (X e ≅ 𝟙_ C)) ∧ (∀ f, ψ f ≠ 0) ∧ c ≠ 0 ∧ x = c • mk k M o base X ψ

variable (M o base) in
/-- There is a class of a graph with unit strands and nonzero vertices. -/
theorem exists_isTrivialNet : ∃ x, IsTrivialNet k (C := C) M o base x := by
  have := IsFusion.simple_unit k C
  have hX : ∀ e : E, Nonempty ((fun _ : E => 𝟙_ C) e ≅ 𝟙_ C) := fun _ => ⟨Iso.refl _⟩
  choose ψ hψ using
    fun f => exists_hom_boundaryWord_ne_zero M o base (id_nonzero (𝟙_ C)) _ hX f
  exact ⟨_, _, ψ, 1, hX, hψ, one_ne_zero, (one_smul k _).symm⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] in
include k in
/-- A nonzero morphism from the unit object to an object isomorphic to it is invertible. -/
theorem isIso_of_ne_zero_of_iso_unit {W : C} (hW : Nonempty (W ≅ 𝟙_ C)) {f : 𝟙_ C ⟶ W}
    (hf : f ≠ 0) : IsIso f := by
  have := IsFusion.simple_unit k C
  have := IsLocallyFinite.hasKernels k C
  have : Simple W := Simple.of_iso hW.some
  exact isIso_of_hom_simple hf

omit [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] in
include k in
/-- The evaluation of two objects in duality, both isomorphic to the unit object, is
invertible. -/
theorem isIso_evaluation_of_iso_unit {A B : C} [ExactPairing A B] (hA : Nonempty (A ≅ 𝟙_ C))
    (hB : Nonempty (B ≅ 𝟙_ C)) : IsIso (ε_ A B) := by
  have := IsFusion.simple_unit k C
  have := IsLocallyFinite.hasKernels k C
  have : Simple A := Simple.of_iso hA.some
  have : Simple (B ⊗ A) := Simple.of_iso ((hB.some ⊗ᵢ hA.some) ≪≫ λ_ _)
  refine isIso_of_hom_simple fun h0 => id_nonzero A ?_
  have h := ExactPairing.evaluation_coevaluation'' (X := A) (Y := B)
  rw [h0] at h
  have h' := congrArg (fun f => f ≫ (ρ_ A).hom) h.symm
  have h2 := congrArg (fun f => (λ_ A).inv ≫ f) h'
  simpa [monoidalComp] using h2

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] in
/-- A tensor product of a list of isomorphisms is an isomorphism. -/
theorem isIso_listMap {L : Type*} {a b : L → C} (g : ∀ x, a x ⟶ b x) (hg : ∀ x, IsIso (g x)) :
    ∀ l : List L, IsIso (listMap g l)
  | [] => by rw [listMap_nil]; infer_instance
  | x :: l => by
    have := hg x
    have := isIso_listMap g hg l
    rw [listMap_cons]
    infer_instance

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- Colours of the strands that are isomorphic to the unit object make every leg so. -/
theorem nonempty_leg_iso_unit {X : E → C} (hX : ∀ e, Nonempty (X e ≅ 𝟙_ C)) (d : D) :
    Nonempty (leg M o X d ≅ 𝟙_ C) :=
  nonempty_signed_iso_unit (o.1 d) (hX (M.edge d))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
omit [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- The colours after a vertex is erased are isomorphic to the unit object. -/
theorem nonempty_eraseVertexColour_iso_unit (ι : D' → D) (d : D) {X : E → C}
    (hX : ∀ e, Nonempty (X e ≅ 𝟙_ C)) (e : E') :
    Nonempty (eraseVertexColour M ι d o' X e ≅ 𝟙_ C) := by
  rw [eraseVertexColour]
  cases isMerged M ι d (posDart M' o' e)
  · exact hX _
  · exact ⟨((hX _).some ⊗ᵢ (hX _).some) ≪≫ λ_ _⟩

omit [IsFusion k C] in
/-- Reading a graph with other orientations and first sides keeps it trivial. -/
theorem isTrivialNet_reorientRebase (o₁ : Orientation M) {base₁ : F → D}
    (h : ∀ f, M.face (base f) = M.face (base₁ f)) {x : space k C M o base}
    (hx : IsTrivialNet k M o base x) :
    IsTrivialNet k M o₁ base₁ (reorientRebase k o o₁ h x) := by
  obtain ⟨X, ψ, c, hX, hψ, hc, rfl⟩ := hx
  rw [map_smul, reorientRebase, LinearEquiv.trans_apply, reorient_mk, rebase_mk]
  refine ⟨_, _, c, fun e => ?_, fun f => ?_, hc, rfl⟩
  · rw [reverseColour]
    cases agree M o o₁ e
    · exact nonempty_signed_iso_unit false (hX e)
    · exact nonempty_signed_iso_unit true (hX e)
  · intro h0
    have h1 := congrArg (turnWalkLinear k (leg M o₁ (reverseColour M o o₁ X)) (h f)).symm h0
    rw [map_zero] at h1
    have h2 : ψ f ≫ listMap (fun d => (reverseLegIso M o o₁ X d).hom) (walk M (base f)) = 0 :=
      (Equiv.symm_apply_apply (turnWalk M _ (h f)) _).symm.trans h1
    have : IsIso (listMap (fun d => (reverseLegIso M o o₁ X d).hom) (walk M (base f))) :=
      isIso_listMap _ (fun d => inferInstance) _
    exact hψ f ((cancel_mono
      (listMap (fun d => (reverseLegIso M o o₁ X d).hom) (walk M (base f)))).1
        (h2.trans Limits.zero_comp.symm))

omit [IsFusion k C] in
/-- Erasing a vertex of valency two keeps a trivial net trivial. -/
theorem isTrivialNet_eraseVertexNet {ι : D' → D} {d : D} (h : M.IsVertexErasure M' ι d)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f)
    {x : space k C M o base} (hx : IsTrivialNet k M o base x) :
    IsTrivialNet k M' o' base' (eraseVertexNet k h hbase hbase' x) := by
  obtain ⟨X, ψ, c, hX, hψ, hc, hy⟩ := isTrivialNet_reorientRebase k (liftOrientation h o')
    (fun f => (hbase f).trans (face_liftBase h hbase' f).symm) hx
  rw [eraseVertexNet, LinearMap.comp_apply, LinearEquiv.coe_coe, hy, map_smul,
    eraseVertexNetOfCompatible, lift_mk]
  refine ⟨_, _, c, nonempty_eraseVertexColour_iso_unit ι d hX, fun f h0 => ?_, hc, rfl⟩
  exact hψ _ ((cancel_mono (wordIso h (liftOrientation_apply h o') (liftBase_face h hbase') X
    f).hom).1 (h0.trans Limits.zero_comp.symm))

/-- Erasing an edge keeps a trivial net trivial. -/
theorem isTrivialNet_eraseEdgeNet {ι : D' → D} {d : D} (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hb : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) {x : space k C M o base}
    (hx : IsTrivialNet k M o base x) :
    IsTrivialNet k M' o' base' (eraseEdgeNet k C h ho hd hd' hb hbase' x) := by
  obtain ⟨X, ψ, c, hX, hψ, hc, rfl⟩ := hx
  rw [map_smul, eraseEdgeNet]
  erw [lift_mk]
  refine ⟨_, _, c, fun e => hX (h.edgeMap e), fun f h0 => ?_, hc, rfl⟩
  have := IsFusion.simple_unit k C
  have := IsLocallyFinite.hasKernels k C
  have hW : ∀ L : List D, Nonempty (listObj (leg M o X) L ≅ 𝟙_ C) :=
    nonempty_listObj_iso_unit _ (nonempty_leg_iso_unit hX)
  have hI : ∀ f, IsIso (ψ f) := fun f => isIso_of_ne_zero_of_iso_unit k (hW _) (hψ f)
  change eraseEdgeVertex h ho hd hd' hb X ψ f = 0 at h0
  rw [eraseEdgeVertex] at h0
  split_ifs at h0 with hm
  · have := hI (M.face d)
    have := hI (M.face (M.flip d))
    have hs : ∀ (b : Bool) (Z : C), Nonempty (Z ≅ 𝟙_ C) → IsIso (signedPairing b Z) := by
      intro b Z hZ
      cases b
      · let _ := PivotalCategoryB.leftDualPairing Z
        exact isIso_evaluation_of_iso_unit k (A := (Zᘁ : C)) (B := Z)
          (nonempty_signed_iso_unit false hZ) hZ
      · exact isIso_evaluation_of_iso_unit k hZ (nonempty_signed_iso_unit false hZ)
    have := hs (o.1 d) _ (hX (M.edge d))
    have he : IsIso (legPairing o X d) := by
      rw [legPairing]
      infer_instance
    have : IsIso (contractLeg (legPairing o X d)
        (ψ (M.face d) ≫ eqToHom (boundaryWord_eq_tensor X hd))) := by
      rw [contractLeg]
      infer_instance
    exact id_nonzero (𝟙_ C) ((cancel_mono _).1 ((Category.id_comp _).trans h0 |>.trans
      Limits.zero_comp.symm))
  · exact hψ _ ((cancel_mono (eqToHom _)).1 (h0.trans Limits.zero_comp.symm))

omit [IsFusion k C] in
/-- A nonzero multiple of a trivial net is trivial. -/
theorem IsTrivialNet.smul {x : space k C M o base} (hx : IsTrivialNet k M o base x) {a : k}
    (ha : a ≠ 0) : IsTrivialNet k M o base (a • x) := by
  obtain ⟨X, ψ, c, hX, hψ, hc, rfl⟩ := hx
  exact ⟨X, ψ, a * c, hX, hψ, mul_ne_zero ha hc, smul_smul a c _⟩

omit [IsFusion k C] in
variable (M o base) in
/-- The slide along isomorphisms of the strands: the graph can be rewritten with other colours
isomorphic to the given ones, keeping the vertices nonzero. -/
theorem exists_mk_eq_mk_of_iso {X Y : E → C} (φ : ∀ e, X e ≅ Y e)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) (hψ : ∀ f, ψ f ≠ 0) :
    ∃ χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base Y f,
      (∀ f, χ f ≠ 0) ∧ mk k M o base X ψ = mk k M o base Y χ := by
  have hs : ∀ d : D, IsIso (toSource (o.1 d) (φ (M.edge d)).hom) := fun d => by
    cases o.1 d
    · change IsIso (rightAdjointMate (φ (M.edge d)).hom)
      exact ⟨rightAdjointMate (φ (M.edge d)).inv,
        by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id],
        by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]⟩
    · change IsIso (𝟙 _)
      infer_instance
  have ht : ∀ d : D, IsIso (toTarget (o.1 d) (φ (M.edge d)).hom) := fun d => by
    cases o.1 d
    · change IsIso (𝟙 _)
      infer_instance
    · change IsIso (φ (M.edge d)).hom
      infer_instance
  have hS := fun f => isIso_listMap (fun d => toSource (o.1 d) (φ (M.edge d)).hom) hs
    (walk M (base f))
  have hT := fun f => isIso_listMap (fun d => toTarget (o.1 d) (φ (M.edge d)).hom) ht
    (walk M (base f))
  refine ⟨fun f => (ψ f ≫ inv (listMap (fun d => toSource (o.1 d) (φ (M.edge d)).hom)
    (walk M (base f)))) ≫ listMap (fun d => toTarget (o.1 d) (φ (M.edge d)).hom)
    (walk M (base f)), fun f h0 => hψ f ?_, ?_⟩
  · exact (cancel_mono (inv (listMap (fun d => toSource (o.1 d) (φ (M.edge d)).hom)
      (walk M (base f))))).1 (((cancel_mono (listMap
        (fun d => toTarget (o.1 d) (φ (M.edge d)).hom) (walk M (base f)))).1
          (h0.trans Limits.zero_comp.symm)).trans Limits.zero_comp.symm)
  · refine Eq.trans (congrArg (mk k M o base X) (funext fun f => ?_))
      (mk_slide (fun e => (φ e).hom) _)
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Two trivial nets differ by a nonzero factor. -/
theorem IsTrivialNet.exists_smul_eq {x y : space k C M o base} (hx : IsTrivialNet k M o base x)
    (hy : IsTrivialNet k M o base y) : ∃ a : k, a ≠ 0 ∧ a • x = y := by
  classical
  obtain ⟨X, ψ, c, hX, hψ, hc, rfl⟩ := hx
  obtain ⟨Y, χ, c', hY, hχ, hc', rfl⟩ := hy
  obtain ⟨χ', hχ', he⟩ := exists_mk_eq_mk_of_iso k M o base
    (fun e => (hY e).some ≪≫ (hX e).some.symm) χ hχ
  rw [he]
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  have := IsFusion.simple_unit k C
  have hs : ∀ f, ∃ a : k, a • ψ f = χ' f := fun f => by
    have hW : Nonempty (boundaryWord M o base X f ≅ 𝟙_ C) :=
      nonempty_listObj_iso_unit _ (nonempty_leg_iso_unit hX) _
    have := isIso_of_ne_zero_of_iso_unit k hW (hψ f)
    obtain ⟨a, ha⟩ := (IsFusion.unit_end (k := k) (C := C)).2 (End.of (χ' f ≫ inv (ψ f)))
    refine ⟨a, ?_⟩
    have ha' : a • 𝟙 (𝟙_ C) = χ' f ≫ inv (ψ f) :=
      (Algebra.algebraMap_eq_smul_one (A := End (𝟙_ C)) a).symm.trans ha
    rw [← Category.id_comp (ψ f), ← Linear.smul_comp, ha', Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  choose a ha using hs
  have h0 : ∀ f, a f ≠ 0 := fun f h => hχ' f (by rw [← ha f, h, zero_smul])
  refine ⟨c' * (∏ f, a f) * c⁻¹,
    mul_ne_zero (mul_ne_zero hc' (Finset.prod_ne_zero_iff.2 fun f _ => h0 f)) (inv_ne_zero hc), ?_⟩
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, ← smul_smul]
  refine congrArg (c' • ·) ?_
  rw [← mkMultilinear_apply, ← mkMultilinear_apply, ← (mkMultilinear k M o base X).map_smul_univ]
  exact congrArg _ (funext ha)

/-- A trivial net is not zero in the space of the surface without the vertices. -/
theorem IsTrivialNet.ne_zero [IsAlgClosed k] (hbase : ∀ f, M.face (base f) = f)
    {x : space k C M o base} (hx : IsTrivialNet k M o base x) : x ≠ 0 := by
  classical
  obtain ⟨X, ψ, c, hX, hψ, hc, rfl⟩ := hx
  obtain ⟨e1⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  obtain ⟨χ, hχ, he⟩ := exists_mk_eq_mk_of_iso k M o base
    (fun e => (hX e).some ≪≫ e1.symm) ψ hψ
  have : Finite F := Finite.of_surjective _ M.face_surjective
  intro h0
  have h1 := (smul_eq_zero.1 h0).resolve_left hc
  rw [he] at h1
  have h2 := weightedDualGraphMap_labelIncl_labelTprod (k := k) (M := M) (o := o) (base := base)
    (fun _ => 1) (fun _ => SimpleClass.unit k C) χ
  rw [h1, smul_zero] at h2
  have hinj := (bijective_weightedDualGraphMap k M o base hbase (fun _ : SimpleClass C => (1 : k))
    (fun _ => one_ne_zero)).1 (h2.trans (map_zero _).symm)
  exact PiTensorProduct.tprod_ne_zero hχ
    (labelIncl_injective _ (hinj.trans (map_zero _).symm))

end Trivial

end StringNet

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB Autonomous

section Sphere

/-- The sphere with one vertex and one loop is connected. -/
theorem subsingleton_component_loopSphere : Subsingleton loopSphere.Component := by
  refine ⟨fun a b => Quotient.inductionOn₂' a b fun x y => Quotient.sound' ?_⟩
  by_cases hxy : x = y
  · exact hxy ▸ MulAction.mem_orbit_self y
  · refine ⟨⟨loopSphere.flip, Subgroup.subset_closure (Or.inr rfl)⟩, ?_⟩
    revert hxy
    revert x y
    decide

/-- The sphere with one vertex and one loop has Euler characteristic two. -/
theorem componentEulerChar_loopSphere (c : loopSphere.Component) :
    loopSphere.componentEulerChar c = 2 := by
  have := subsingleton_component_loopSphere
  have h : {d : Fin 2 | loopSphere.component d = c} = Set.univ :=
    Set.eq_univ_of_forall fun d => Subsingleton.elim _ _
  rw [componentEulerChar, h, Set.image_univ, Set.image_univ, Set.image_univ,
    loopSphere.vert_surjective.range_eq, loopSphere.edge_surjective.range_eq,
    loopSphere.face_surjective.range_eq]
  simp [Set.ncard_univ]

/-- A connected map of Euler characteristic two has the surface of the loop on the sphere. -/
theorem haveHomeomorphicSurfaces_loopSphere {D V E F : Type} [Finite D]
    {M : CombinatorialMapB D V E F} (d : D) (hconn : ∀ d', M.component d' = M.component d)
    (hχ : M.componentEulerChar (M.component d) = 2) : M.HaveHomeomorphicSurfaces loopSphere := by
  have : Subsingleton M.Component :=
    ⟨fun a b => Quotient.inductionOn₂' a b fun x y => (hconn x).trans (hconn y).symm⟩
  have := subsingleton_component_loopSphere
  exact ⟨equivOfSubsingletonOfSubsingleton (fun _ => loopSphere.component 0)
    (fun _ => M.component d),
    fun c => by rw [componentEulerChar_loopSphere, Subsingleton.elim c (M.component d), hχ]⟩

/-- A map of genus zero is connected and its only component has Euler characteristic two. -/
theorem connected_and_componentEulerChar_of_hasGenus_zero {D V E F : Type} [Finite D]
    {M : CombinatorialMapB D V E F} (hM : M.HasGenus 0) (d : D) :
    (∀ d', M.component d' = M.component d) ∧ M.componentEulerChar (M.component d) = 2 := by
  have hc : ∀ d', M.component d' = M.component d := fun d' => by
    obtain ⟨s, hs, hd⟩ := hM.2.1 d d'
    exact Quotient.sound' ⟨⟨s, hs⟩, hd⟩
  have h : {d' : D | M.component d' = M.component d} = Set.univ := Set.eq_univ_of_forall hc
  refine ⟨hc, ?_⟩
  rw [componentEulerChar, h, Set.image_univ, Set.image_univ, Set.image_univ,
    M.vert_surjective.range_eq, M.edge_surjective.range_eq, M.face_surjective.range_eq,
    Set.ncard_univ, Set.ncard_univ, Set.ncard_univ, hM.2.2]
  rfl

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- Along a sequence of moves a trivial net is related to a trivial net. -/
theorem IsTransition.exists_rel_isTrivialNet
    {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}}
    {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
    {D' V' E' F' : Type} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) {a : space k C M o base.1}
    (ha : IsTrivialNet k M o base.1 a) : ∃ b, IsTrivialNet k M' o' base'.1 b ∧ R a b := by
  induction h with
  | refl => exact ⟨a, ha, rfl⟩
  | @eraseVertex _ _ _ _ _ _ _ _ _ _ _ _ _ _ base₁ base₂ _ _ _ _ h ho hb _ ih =>
    obtain ⟨b, hb', hab⟩ := ih
    exact ⟨_, isTrivialNet_eraseVertexNet k h base₁.2 base₂.2 hb', b, hab, rfl⟩
  | @eraseEdge _ _ _ _ _ _ _ _ _ _ _ _ _ _ base₁ base₂ _ _ _ _ h ho hd hd' hb _ ih =>
    obtain ⟨b, hb', hab⟩ := ih
    exact ⟨_, isTrivialNet_eraseEdgeNet k h ho hd hd' hb base₂.2 hb', b, hab, rfl⟩
  | @addVertex _ _ _ _ _ _ _ _ _ _ _ _ o₁ o₂ base₁ base₂ _ _ _ _ h ho hb _ ih =>
    obtain ⟨b, hb', hab⟩ := ih
    obtain ⟨c, hc⟩ := exists_isTrivialNet k (C := C) _ o₂ base₂.1
    obtain ⟨s, hs, he⟩ := (isTrivialNet_eraseVertexNet k (o' := o₁) h base₂.2 base₁.2
      hc).exists_smul_eq k hb'
    refine ⟨s • c, hc.smul k hs, ?_⟩
    beta_reduce
    rw [map_smul, he]
    exact hab
  | @addEdge _ _ _ _ _ _ _ _ _ _ _ _ _ o₂ base₁ base₂ _ _ _ _ h ho hd hd' hb _ ih =>
    obtain ⟨b, hb', hab⟩ := ih
    obtain ⟨c, hc⟩ := exists_isTrivialNet k (C := C) _ o₂ base₂.1
    obtain ⟨s, hs, he⟩ := (isTrivialNet_eraseEdgeNet k h ho hd hd' hb base₁.2
      hc).exists_smul_eq k hb'
    refine ⟨s • c, hc.smul k hs, ?_⟩
    beta_reduce
    rw [map_smul, he]
    exact hab

/-- **On the sphere the string-net space of the closed surface is spanned freely by the class of
a trivial net.** -/
theorem exists_smul_eq_and_ne_zero_toClosed (d : D)
    (hconn : ∀ d', M.component d' = M.component d)
    (hχ : M.componentEulerChar (M.component d) = 2) {x : space k C M o base.1}
    (hx : IsTrivialNet k M o base.1 x) :
    (∀ z : closedSpace k C M o base.1, ∃ c : k, c • toClosed k C M o base.1 x = z) ∧
      toClosed k C M o base.1 x ≠ 0 := by
  obtain ⟨r, hr, -, hr'⟩ := exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  let r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i} := ⟨r, hr, hr'⟩
  have hunit := IsFusion.unit_end (k := k) (C := C)
  obtain ⟨g, hg⟩ := exists_smul_id_eq hunit
    (∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq g two_pos
  let Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out} :=
    ⟨a, ha.symm ▸ hg⟩
  obtain ⟨f, R, h⟩ := exists_isTransition_of_haveHomeomorphicSurfaces k r' Dg d
    (haveHomeomorphicSurfaces_loopSphere d hconn hχ) o loopSphereOrientation base
    ⟨id, by decide⟩
  obtain ⟨T, hT, -⟩ := h.exists_linearEquiv
  obtain ⟨b, hb, hab⟩ := h.exists_rel_isTrivialNet k hx
  have hTx := hT x b hab
  have hb0 : b ≠ 0 := hb.ne_zero k (by decide)
  have hspan : ∀ y : space k C loopSphere loopSphereOrientation id, ∃ c : k, c • b = y := by
    let g0 := mkLoopSphere k (𝟙_ C) (pairVertex (𝟙 (𝟙_ C)) (unitDualIso C).inv)
    have hs : ∀ y, y ∈ Submodule.span k {g0} := fun y => by
      have hy : y ∈ Submodule.span k (Set.range fun G : Graph C loopSphere loopSphereOrientation id
          => mk k loopSphere loopSphereOrientation id G.1 G.2) := by
        rw [span_range_mk]
        trivial
      refine Submodule.span_le.2 ?_ hy
      rintro _ ⟨G, rfl⟩
      obtain ⟨c, hc⟩ := exists_mk_eq_smul_mkLoopSphere k hunit G.1 G.2
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    intro y
    obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.1 (hs b)
    obtain ⟨cy, hcy⟩ := Submodule.mem_span_singleton.1 (hs y)
    have hne : cb ≠ 0 := fun h => hb0 (by rw [← hcb, h, zero_smul])
    exact ⟨cy * cb⁻¹, by rw [← hcb, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one, hcy]⟩
  have hinj : Function.Injective (toClosed k C loopSphere loopSphereOrientation id) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 hy
    rwa [crossRelations_eq_loopRelations k C loopSphere loopSphereOrientation id (by decide),
      loopRelations_loopSphere_eq_bot, Submodule.mem_bot] at h1
  refine ⟨fun z => ?_, fun h0 => ?_⟩
  · obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (T z)
    obtain ⟨c, rfl⟩ := hspan y
    refine ⟨c, T.injective ?_⟩
    rw [map_smul, hTx, ← hy]
    exact (map_smul _ c b).symm
  · exact hb0 (hinj ((hTx.symm.trans ((congrArg T h0).trans (map_zero T))).trans
      (map_zero _).symm))

/-- **A unique functional on the sphere.** A trivial net of the sphere is sent to `1` by exactly
one linear functional on the string-net space of the closed surface. -/
theorem existsUnique_sphereFunctional (hM : M.HasGenus 0) {x : space k C M o base.1}
    (hx : IsTrivialNet k M o base.1 x) :
    ∃! φ : closedSpace k C M o base.1 →ₗ[k] k, φ (toClosed k C M o base.1 x) = 1 := by
  obtain ⟨d⟩ := hM.1
  obtain ⟨hc, hχ⟩ := connected_and_componentEulerChar_of_hasGenus_zero hM d
  obtain ⟨hspan, hne⟩ := exists_smul_eq_and_ne_zero_toClosed k d hc hχ hx
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hne
  refine ⟨(φ (toClosed k C M o base.1 x))⁻¹ • φ, by simp [inv_mul_cancel₀ hφ],
    fun ψ hψ => LinearMap.ext fun z => ?_⟩
  obtain ⟨c, rfl⟩ := hspan z
  simp [hψ, inv_mul_cancel₀ hφ]

end Sphere

end StringNet
