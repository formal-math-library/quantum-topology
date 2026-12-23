/-
The family bimodule of the coloured graphs dual to a cell decomposition.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.Erasure
import Canon.Lemmas.StringNet.Coend
import Canon.Lemmas.StringNet.ListMap
import Canon.Lemmas.StringNet.Space
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The family bimodule of the coloured graphs dual to a cell decomposition

Let `M` be a combinatorial map with an orientation `o` of its edges and a first side `base f`
of every face `f`.  For two colourings `a b : E → C` of the edges by objects of a rigid linear
monoidal category, `StringNet.MixedSpace` is the tensor product over the faces of the spaces of
morphisms from the unit object to the product of the colours of the sides of the face, where a
positive side of the edge `e` has the colour `b e` and a negative side the dual of `a e`.
Families of morphisms act on the positive sides by composition and on the negative sides by
composition with the dual morphisms; this is a family bimodule
(`StringNet.graphBimodule`) in the sense of `Canon.Lemmas.StringNet.Coend`, and the classes of
coloured graphs form a cowedge of it with vertex the string-net space `StringNet.space`
(`StringNet.graphCowedge`).

The main result, `StringNet.bijective_of_apply_lof_tprod`, is Lemma 5.3 of Kirillov's
*String-net model of Turaev–Viro invariants*: when every object is a finite direct sum of
members of a Hom-orthogonal family `S` of objects with scalar endomorphisms, a linear map from
the direct sum, over the labellings `l` of the edges by members of `S`, of the tensor products
over the faces of the spaces of vertex colours, to the string-net space, which sends a pure
tensor with labelling `l` to a non-zero multiple of the class of the corresponding coloured
graph, is bijective.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Function Autonomous
open scoped TensorProduct

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {ι : Type t}

/-- The tensor product of morphisms along a list without repetitions is additive in the
morphism at each member of the list. -/
theorem listMap_add_of_mem {A B : ι → C} {g g₁ g₂ : ∀ i, A i ⟶ B i} (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → g₁ i = g i ∧ g₂ i = g i) (h₀ : g i₀ = g₁ i₀ + g₂ i₀) {L : List ι}
    (hL : L.Nodup) (hi : i₀ ∈ L) : listMap g L = listMap g₁ L + listMap g₂ L := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.nodup_cons] at hL
    by_cases hj : j = i₀
    · subst hj
      have h1 : listMap g₁ L = listMap g L :=
        listMap_congr fun i hi' => (h i fun e => hL.1 (e ▸ hi')).1
      have h2 : listMap g₂ L = listMap g L :=
        listMap_congr fun i hi' => (h i fun e => hL.1 (e ▸ hi')).2
      simp only [listMap_cons]
      rw [h1, h2, h₀]
      exact MonoidalPreadditive.add_tensor _ _ _
    · have hi' : i₀ ∈ L := (List.mem_cons.mp hi).resolve_left (Ne.symm hj)
      simp only [listMap_cons]
      rw [ih hL.2 hi', (h j hj).1, (h j hj).2]
      exact MonoidalPreadditive.tensor_add _ _ _

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The tensor product of morphisms along a list without repetitions is homogeneous in the
morphism at each member of the list. -/
theorem listMap_smul_of_mem {A B : ι → C} {g g₁ : ∀ i, A i ⟶ B i} (i₀ : ι) (c : k)
    (h : ∀ i, i ≠ i₀ → g₁ i = g i) (h₀ : g i₀ = c • g₁ i₀) {L : List ι}
    (hL : L.Nodup) (hi : i₀ ∈ L) : listMap g L = c • listMap g₁ L := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.nodup_cons] at hL
    by_cases hj : j = i₀
    · subst hj
      have h1 : listMap g₁ L = listMap g L :=
        listMap_congr fun i hi' => h i fun e => hL.1 (e ▸ hi')
      simp only [listMap_cons]
      rw [h1, h₀, tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp]
    · have hi' : i₀ ∈ L := (List.mem_cons.mp hi).resolve_left (Ne.symm hj)
      simp only [listMap_cons]
      rw [ih hL.2 hi', h j hj, tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul,
        Linear.comp_smul]

end Word

section Mixed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The action of two morphisms on a strand with a sign: `h : X ⟶ X'` for the sign `true`, and
the dual `Yᘁ ⟶ Y'ᘁ` of `g : Y' ⟶ Y` for the sign `false`. -/
def mixedMap : ∀ (s : Bool) {X X' Y Y' : C} (_ : X ⟶ X') (_ : Y' ⟶ Y),
    mixed s X Y ⟶ mixed s X' Y'
  | true, _, _, _, _, h, _ => h
  | false, _, _, _, _, _, g => gᘁ

/-- Identities act on a signed strand as the identity. -/
@[simp]
theorem mixedMap_id (s : Bool) (X Y : C) : mixedMap s (𝟙 X) (𝟙 Y) = 𝟙 (mixed s X Y) := by
  cases s
  · exact rightAdjointMate_id
  · rfl

/-- The actions on a signed strand compose, covariantly in the first morphism and
contravariantly in the second. -/
theorem mixedMap_comp (s : Bool) {X X' X'' Y Y' Y'' : C} (h : X ⟶ X') (h' : X' ⟶ X'')
    (g : Y' ⟶ Y) (g' : Y'' ⟶ Y') :
    mixedMap s h g ≫ mixedMap s h' g' = mixedMap s (h ≫ h') (g' ≫ g) := by
  cases s
  · exact comp_rightAdjointMate.symm
  · rfl

/-- On a strand of sign `false` the action does not depend on the first morphism. -/
theorem mixedMap_congr_left {s : Bool} (hs : s = false) {X X' Y Y' : C} (h h' : X ⟶ X')
    (g : Y' ⟶ Y) : mixedMap s h g = mixedMap s h' g := by
  subst hs
  rfl

/-- On a strand of sign `true` the action does not depend on the second morphism. -/
theorem mixedMap_congr_right {s : Bool} (hs : s = true) {X X' Y Y' : C} (h : X ⟶ X')
    (g g' : Y' ⟶ Y) : mixedMap s h g = mixedMap s h g' := by
  subst hs
  rfl

/-- The identification of a signed strand of colour `X` with the strand on which a morphism
`X ⟶ X` may act from either end. -/
def signedToMixed : ∀ (s : Bool) (X : C), signed s X ⟶ mixed s X X
  | true, X => 𝟙 X
  | false, X => 𝟙 (Xᘁ)

/-- Acting with `g` on the negative end of a strand and reading the result as a strand of the
source colour is the morphism `toSource`. -/
theorem mixedMap_comp_toSource (s : Bool) {X Y : C} (g : X ⟶ Y) :
    mixedMap s (𝟙 X) g ≫ toSource s (𝟙 X) = toSource s g := by
  cases s
  · exact (congrArg (fun m => gᘁ ≫ m) rightAdjointMate_id).trans (Category.comp_id _)
  · exact Category.comp_id _

/-- Acting with `g` on the positive end of a strand and reading the result as a strand of the
target colour is the morphism `toTarget`. -/
theorem mixedMap_comp_toSource' (s : Bool) {X Y : C} (g : X ⟶ Y) :
    mixedMap s g (𝟙 Y) ≫ toSource s (𝟙 Y) = toTarget s g := by
  cases s
  · exact (congrArg₂ (fun m m' => m ≫ m') rightAdjointMate_id rightAdjointMate_id).trans
      (Category.comp_id _)
  · exact Category.comp_id _

/-- The two identifications of a signed strand are inverse to each other. -/
@[reassoc (attr := simp)]
theorem signedToMixed_comp_toSource (s : Bool) (X : C) :
    signedToMixed s X ≫ toSource s (𝟙 X) = 𝟙 (signed s X) := by
  cases s
  · exact (Category.id_comp _).trans rightAdjointMate_id
  · exact Category.comp_id _

/-- The two identifications of a signed strand are inverse to each other. -/
@[reassoc (attr := simp)]
theorem toSource_comp_signedToMixed (s : Bool) (X : C) :
    toSource s (𝟙 X) ≫ signedToMixed s X = 𝟙 (mixed s X X) := by
  cases s
  · exact (Category.comp_id _).trans rightAdjointMate_id
  · exact Category.comp_id _

/-- The morphism `toSource`, read as a strand on which morphisms may act, is the action of `g`
on the negative end. -/
theorem toSource_comp_signedToMixed' (s : Bool) {X Y : C} (g : X ⟶ Y) :
    toSource s g ≫ signedToMixed s X = mixedMap s (𝟙 X) g := by
  cases s
  · exact Category.comp_id _
  · exact Category.comp_id _

/-- The morphism `toTarget`, read as a strand on which morphisms may act, is the action of `g`
on the positive end. -/
theorem toTarget_comp_signedToMixed (s : Bool) {X Y : C} (g : X ⟶ Y) :
    toTarget s g ≫ signedToMixed s Y = mixedMap s g (𝟙 Y) := by
  cases s
  · exact (Category.comp_id _).trans rightAdjointMate_id.symm
  · exact Category.comp_id _

variable [Preadditive C] [MonoidalPreadditive C]

omit [MonoidalPreadditive C] in
/-- On a strand of sign `true` the action is additive in the first morphism. -/
theorem mixedMap_add_left {s : Bool} (hs : s = true) {X X' Y Y' : C} (h h' : X ⟶ X')
    (g : Y' ⟶ Y) : mixedMap s (h + h') g = mixedMap s h g + mixedMap s h' g := by
  subst hs
  rfl

/-- On a strand of sign `false` the action is additive in the second morphism. -/
theorem mixedMap_add_right {s : Bool} (hs : s = false) {X X' Y Y' : C} (h : X ⟶ X')
    (g g' : Y' ⟶ Y) : mixedMap s h (g + g') = mixedMap s h g + mixedMap s h g' := by
  subst hs
  exact rightAdjointMate_add g g'

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On a strand of sign `true` the action is homogeneous in the first morphism. -/
theorem mixedMap_smul_left {s : Bool} (hs : s = true) {X X' Y Y' : C} (c : k) (h : X ⟶ X')
    (g : Y' ⟶ Y) : mixedMap s (c • h) g = c • mixedMap s h g := by
  subst hs
  rfl

/-- On a strand of sign `false` the action is homogeneous in the second morphism. -/
theorem mixedMap_smul_right {s : Bool} (hs : s = false) {X X' Y Y' : C} (c : k) (h : X ⟶ X')
    (g : Y' ⟶ Y) : mixedMap s h (c • g) = c • mixedMap s h g := by
  subst hs
  exact rightAdjointMate_smul k c g

end Mixed

section Walk

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- The walk around a face has no repetitions. -/
theorem nodup_walk (d : D) : (walk M d).Nodup :=
  CombinatorialMapB.nodup_iterate_minimalPeriod _ d

/-- The darts of the walk around the face to the left of `x` are the darts of that face. -/
theorem mem_walk_iff (x d : D) : d ∈ walk M x ↔ M.face d = M.face x := by
  rw [eq_comm, M.face_eq_iff, walk, List.mem_iterate]
  constructor
  · rintro ⟨m, -, rfl⟩
    exact ⟨m, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    have hper : x ∈ periodicPts (⇑(M.rot⁻¹ * M.flip)) :=
      mk_mem_periodicPts (orderOf_pos (M.rot⁻¹ * M.flip)) (by
        rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
        rfl)
    refine ⟨i % minimalPeriod (⇑(M.rot⁻¹ * M.flip)) x,
      Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hper), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hi]

/-- When `base f` is a side of the face `f` for every face `f`, a dart occurs in the walk from
`base f` exactly when `f` is its face. -/
theorem mem_walk_base_iff {base : F → D} (hbase : ∀ f, M.face (base f) = f) (f : F) (d : D) :
    d ∈ walk M (base f) ↔ M.face d = f := by
  rw [mem_walk_iff, hbase]

end Walk

section Bimodule

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The tensor product over the faces of the spaces of morphisms from the unit object to the
product of the colours of the sides of the face, a positive side of the edge `e` having the
colour `b e` and a negative side the dual of `a e`. -/
abbrev MixedSpace (a b : E → C) : Type _ :=
  ⨂[k] f : F, (𝟙_ C ⟶
    listObj (fun d => mixed (o.1 d) (b (M.edge d)) (a (M.edge d))) (walk M (base f)))

variable {a a' a'' b b' b'' : E → C}

/-- The morphism on the strand across the dart `d` given by families of morphisms `g` and `h`
on the edges: `h` on the positive darts and the dual of `g` on the negative darts. -/
def dartMap (g : ∀ e, a' e ⟶ a e) (h : ∀ e, b e ⟶ b' e) (d : D) :
    mixed (o.1 d) (b (M.edge d)) (a (M.edge d)) ⟶ mixed (o.1 d) (b' (M.edge d)) (a' (M.edge d)) :=
  mixedMap (o.1 d) (h (M.edge d)) (g (M.edge d))

/-- The action of two families of morphisms on the edges on the spaces `StringNet.MixedSpace`:
in every face, the composition with `h` on the positive sides and with the dual of `g` on the
negative sides. -/
noncomputable def mixedSpaceMap (g : ∀ e, a' e ⟶ a e) (h : ∀ e, b e ⟶ b' e) :
    MixedSpace k M o base a b →ₗ[k] MixedSpace k M o base a' b' :=
  PiTensorProduct.map fun f =>
    Linear.rightComp k (𝟙_ C) (listMap (dartMap M o g h) (walk M (base f)))

omit [PivotalCategoryB C] in
/-- The action of two families of morphisms on a pure tensor. -/
theorem mixedSpaceMap_tprod (g : ∀ e, a' e ⟶ a e) (h : ∀ e, b e ⟶ b' e)
    (ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun d => mixed (o.1 d) (b (M.edge d)) (a (M.edge d))) (walk M (base f))) :
    mixedSpaceMap k M o base g h (PiTensorProduct.tprod k ψ) =
      PiTensorProduct.tprod k fun f => ψ f ≫ listMap (dartMap M o g h) (walk M (base f)) :=
  PiTensorProduct.map_tprod _ _

omit [PivotalCategoryB C] in
/-- Families of identities act as the identity. -/
theorem mixedSpaceMap_id (a b : E → C) :
    mixedSpaceMap k M o base (fun e => 𝟙 (a e)) (fun e => 𝟙 (b e)) = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
  simp only [LinearMap.compMultilinearMap_apply, mixedSpaceMap_tprod, LinearMap.id_apply]
  congr 1
  funext f
  have h : dartMap M o (fun e => 𝟙 (a e)) (fun e => 𝟙 (b e)) =
      fun d => 𝟙 (mixed (o.1 d) (b (M.edge d)) (a (M.edge d))) :=
    funext fun d => mixedMap_id _ _ _
  rw [h, listMap_id, Category.comp_id]

omit [PivotalCategoryB C] in
/-- The action of composite families is the composite of the actions. -/
theorem mixedSpaceMap_comp (g : ∀ e, a' e ⟶ a e) (h : ∀ e, b e ⟶ b' e) (g' : ∀ e, a'' e ⟶ a' e)
    (h' : ∀ e, b' e ⟶ b'' e) :
    mixedSpaceMap k M o base g' h' ∘ₗ mixedSpaceMap k M o base g h =
      mixedSpaceMap k M o base (fun e => g' e ≫ g e) (fun e => h e ≫ h' e) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, mixedSpaceMap_tprod]
  congr 1
  funext f
  rw [Category.assoc, ← listMap_comp]
  congr 2
  funext d
  exact mixedMap_comp _ _ _ _ _

section GraphClass

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The class in the string-net space of a pure tensor of vertex colours on which morphisms may
act from either end of every strand, as a multilinear map of the vertex colours. -/
noncomputable def graphClassMultilinear (a : E → C) :
    MultilinearMap k
      (fun f : F => (𝟙_ C ⟶
        listObj (fun d => mixed (o.1 d) (a (M.edge d)) (a (M.edge d))) (walk M (base f))))
      (space k C M o base) where
  toFun ψ := mk k M o base a fun f =>
    ψ f ≫ listMap (fun d => toSource (o.1 d) (𝟙 (a (M.edge d)))) (walk M (base f))
  map_update_add' := by
    intro _ ψ f x y
    refine mk_add f (fun f' hf' => ⟨?_, ?_⟩) ?_
    · rw [update_of_ne hf', update_of_ne hf']
    · rw [update_of_ne hf', update_of_ne hf']
    · rw [update_self, update_self, update_self, Preadditive.add_comp]
  map_update_smul' := by
    intro _ ψ f c x
    refine mk_smul f c (fun f' hf' => ?_) ?_
    · rw [update_of_ne hf', update_of_ne hf']
    · rw [update_self, update_self, Linear.smul_comp]

/-- The linear map from the tensor product over the faces of the spaces of vertex colours to the
string-net space that takes a pure tensor to the class of the coloured graph. -/
noncomputable def graphClass (a : E → C) : MixedSpace k M o base a a →ₗ[k] space k C M o base :=
  PiTensorProduct.lift (graphClassMultilinear k M o base a)

/-- The class of a pure tensor. -/
theorem graphClass_tprod (a : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun d => mixed (o.1 d) (a (M.edge d)) (a (M.edge d))) (walk M (base f))) :
    graphClass k M o base a (PiTensorProduct.tprod k ψ) =
      mk k M o base a fun f =>
        ψ f ≫ listMap (fun d => toSource (o.1 d) (𝟙 (a (M.edge d)))) (walk M (base f)) :=
  PiTensorProduct.lift.tprod _

/-- The class of a coloured graph is the class of a pure tensor. -/
theorem mk_eq_graphClass (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    mk k M o base X ψ = graphClass k M o base X (PiTensorProduct.tprod k fun f =>
      ψ f ≫ listMap (fun d => signedToMixed (o.1 d) (X (M.edge d))) (walk M (base f))) := by
  rw [graphClass_tprod]
  congr 1
  funext f
  rw [Category.assoc, ← listMap_comp]
  have h : (fun d => signedToMixed (o.1 d) (X (M.edge d)) ≫ toSource (o.1 d) (𝟙 (X (M.edge d)))) =
      fun d => 𝟙 (leg M o X d) :=
    funext fun d => signedToMixed_comp_toSource _ _
  rw [h, listMap_id, Category.comp_id]

/-- The classes of the pure tensors span the string-net space. -/
theorem iSup_range_graphClass :
    ⨆ a : E → C, LinearMap.range (graphClass k M o base a) = ⊤ := by
  rw [eq_top_iff, ← span_range_mk (k := k) (C := C) (M := M) (o := o) (base := base),
    Submodule.span_le]
  rintro _ ⟨G, rfl⟩
  exact Submodule.mem_iSup_of_mem G.1 ⟨_, (mk_eq_graphClass k M o base G.1 G.2).symm⟩

end GraphClass

/-- The identification of the tensor product over the faces of the spaces of vertex colours of
the coloured graphs with edge colours `X` with the module of the pair `(X, X)` of the family
bimodule. -/
noncomputable def toMixedSpace (X : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f)) ≃ₗ[k] MixedSpace k M o base X X :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
      (listMap (fun d => signedToMixed (o.1 d) (X (M.edge d))) (walk M (base f))))
    (PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
      (listMap (fun d => toSource (o.1 d) (𝟙 (X (M.edge d)))) (walk M (base f))))
    (by
      rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_id]
      congr 1
      funext f
      refine LinearMap.ext fun x => ?_
      have h : (fun d => toSource (o.1 d) (𝟙 (X (M.edge d))) ≫
          signedToMixed (o.1 d) (X (M.edge d))) =
          fun d => 𝟙 (mixed (o.1 d) (X (M.edge d)) (X (M.edge d))) :=
        funext fun d => toSource_comp_signedToMixed _ _
      simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc, ← listMap_comp, h,
        listMap_id, Category.comp_id, LinearMap.id_apply])
    (by
      rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_id]
      congr 1
      funext f
      refine LinearMap.ext fun x => ?_
      have h : (fun d => signedToMixed (o.1 d) (X (M.edge d)) ≫
          toSource (o.1 d) (𝟙 (X (M.edge d)))) = fun d => 𝟙 (leg M o X d) :=
        funext fun d => signedToMixed_comp_toSource _ _
      simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc, ← listMap_comp, h,
        listMap_id, Category.comp_id, LinearMap.id_apply])

omit [PivotalCategoryB C] in
/-- The identification with the module of the family bimodule, on a pure tensor. -/
theorem toMixedSpace_tprod (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    toMixedSpace k M o base X (PiTensorProduct.tprod k ψ) = PiTensorProduct.tprod k fun f =>
      ψ f ≫ listMap (fun d => signedToMixed (o.1 d) (X (M.edge d))) (walk M (base f)) :=
  PiTensorProduct.map_tprod _ _

omit [Finite D] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A pure tensor is additive in each of its factors. -/
theorem tprod_add_of_eq_on {s : F → Type*} [∀ f, AddCommMonoid (s f)] [∀ f, Module k (s f)]
    {x x₁ x₂ : ∀ f, s f} (f₀ : F) (h : ∀ f, f ≠ f₀ → x₁ f = x f ∧ x₂ f = x f)
    (h₀ : x f₀ = x₁ f₀ + x₂ f₀) :
    PiTensorProduct.tprod k x = PiTensorProduct.tprod k x₁ + PiTensorProduct.tprod k x₂ := by
  classical
  have e : x = update x₁ f₀ (x₁ f₀ + x₂ f₀) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self, h₀]
    · rw [update_of_ne hf, (h f hf).1]
  have e2 : x₂ = update x₁ f₀ (x₂ f₀) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self]
    · rw [update_of_ne hf, (h f hf).2, (h f hf).1]
  rw [e, MultilinearMap.map_update_add, update_eq_self, ← e2]

omit [Finite D] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A pure tensor is homogeneous in each of its factors. -/
theorem tprod_smul_of_eq_on {s : F → Type*} [∀ f, AddCommMonoid (s f)] [∀ f, Module k (s f)]
    {x x₁ : ∀ f, s f} (f₀ : F) (c : k) (h : ∀ f, f ≠ f₀ → x₁ f = x f) (h₀ : x f₀ = c • x₁ f₀) :
    PiTensorProduct.tprod k x = c • PiTensorProduct.tprod k x₁ := by
  classical
  have e : x = update x₁ f₀ (c • x₁ f₀) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self, h₀]
    · rw [update_of_ne hf, h f hf]
  rw [e, MultilinearMap.map_update_smul, update_eq_self]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [RightRigidCategory C] [Finite D] [MonoidalLinear k C] in
/-- The tensor product over the faces of the compositions with the tensor products of a family
of morphisms on the darts is additive in the morphism at a dart that occurs in the word of
exactly one face, and there once. -/
theorem map_rightComp_listMap_add (word : F → List D) {A B : D → C} {G G₁ G₂ : ∀ d, A d ⟶ B d}
    (d₀ : D) (f₀ : F) (hd : ∀ d, d ≠ d₀ → G₁ d = G d ∧ G₂ d = G d) (h₀ : G d₀ = G₁ d₀ + G₂ d₀)
    (hnd : (word f₀).Nodup) (hmem : d₀ ∈ word f₀) (hnot : ∀ f, f ≠ f₀ → d₀ ∉ word f) :
    PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C) (listMap G (word f))) =
      PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C) (listMap G₁ (word f))) +
        PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C) (listMap G₂ (word f))) := by
  classical
  have e0 : (fun f => Linear.rightComp k (𝟙_ C) (listMap G (word f))) =
      update (fun f => Linear.rightComp k (𝟙_ C) (listMap G₁ (word f))) f₀
        (Linear.rightComp k (𝟙_ C) (listMap G₁ (word f₀)) +
          Linear.rightComp k (𝟙_ C) (listMap G₂ (word f₀))) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self, listMap_add_of_mem d₀ hd h₀ hnd hmem]
      ext x
      simp
    · rw [update_of_ne hf]
      congr 1
      exact (listMap_congr fun d hd' => (hd d fun e => hnot f hf (e ▸ hd')).1).symm
  have e1 : (fun f => Linear.rightComp k (𝟙_ C) (listMap G₁ (word f))) =
      update (fun f => Linear.rightComp k (𝟙_ C) (listMap G₁ (word f))) f₀
        (Linear.rightComp k (𝟙_ C) (listMap G₁ (word f₀))) :=
    (update_eq_self f₀ _).symm
  have e2 : (fun f => Linear.rightComp k (𝟙_ C) (listMap G₂ (word f))) =
      update (fun f => Linear.rightComp k (𝟙_ C) (listMap G₁ (word f))) f₀
        (Linear.rightComp k (𝟙_ C) (listMap G₂ (word f₀))) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self]
    · rw [update_of_ne hf]
      congr 1
      exact listMap_congr fun d hd' =>
        (hd d fun e => hnot f hf (e ▸ hd')).2.trans (hd d fun e => hnot f hf (e ▸ hd')).1.symm
  rw [e0, PiTensorProduct.map_update_add, ← e1, ← e2]

omit [RightRigidCategory C] [Finite D] in
/-- The tensor product over the faces of the compositions with the tensor products of a family
of morphisms on the darts is homogeneous in the morphism at a dart that occurs in the word of
exactly one face, and there once. -/
theorem map_rightComp_listMap_smul (word : F → List D) {A B : D → C} {G G₁ : ∀ d, A d ⟶ B d}
    (d₀ : D) (f₀ : F) (c : k) (hd : ∀ d, d ≠ d₀ → G₁ d = G d) (h₀ : G d₀ = c • G₁ d₀)
    (hnd : (word f₀).Nodup) (hmem : d₀ ∈ word f₀) (hnot : ∀ f, f ≠ f₀ → d₀ ∉ word f) :
    PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C) (listMap G (word f))) =
      c • PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C) (listMap G₁ (word f))) := by
  classical
  have e0 : (fun f => Linear.rightComp k (𝟙_ C) (listMap G (word f))) =
      update (fun f => Linear.rightComp k (𝟙_ C) (listMap G₁ (word f))) f₀
        (c • Linear.rightComp k (𝟙_ C) (listMap G₁ (word f₀))) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self, listMap_smul_of_mem d₀ c hd h₀ hnd hmem]
      ext x
      simp
    · rw [update_of_ne hf]
      congr 1
      exact (listMap_congr fun d hd' => hd d fun e => hnot f hf (e ▸ hd')).symm
  have e1 : (fun f => Linear.rightComp k (𝟙_ C) (listMap G₁ (word f))) =
      update (fun f => Linear.rightComp k (𝟙_ C) (listMap G₁ (word f))) f₀
        (Linear.rightComp k (𝟙_ C) (listMap G₁ (word f₀))) :=
    (update_eq_self f₀ _).symm
  rw [e0, PiTensorProduct.map_update_smul, ← e1]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] in
/-- Every edge has a dart of each sign. -/
theorem exists_edge_eq_and_sign (e : E) (s : Bool) : ∃ d, M.edge d = e ∧ o.1 d = s := by
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  by_cases h : o.1 d = s
  · exact ⟨d, rfl, h⟩
  · refine ⟨M.flip d, M.edge_flip_eq d, ?_⟩
    rw [o.2]
    cases hb : o.1 d <;> cases s <;> simp_all

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] in
/-- Two different darts of one edge have different signs. -/
theorem sign_eq_not_of_edge_eq {d d₀ : D} (he : M.edge d = M.edge d₀) (hne : d ≠ d₀) :
    o.1 d = !o.1 d₀ := by
  rcases (M.edge_eq_iff d₀ d).1 he.symm with h | h
  · exact absurd h hne
  · rw [h, o.2]

variable (hbase : ∀ f, M.face (base f) = f)
include hbase

omit [PivotalCategoryB C] in
omit [MonoidalLinear k C] in
/-- The action on the spaces `StringNet.MixedSpace` is additive in the morphism on the positive
side of each edge. -/
theorem mixedSpaceMap_add_right (g : ∀ e, a' e ⟶ a e) {h h₁ h₂ : ∀ e, b e ⟶ b' e} (e₀ : E)
    (hne : ∀ e, e ≠ e₀ → h₁ e = h e ∧ h₂ e = h e) (h₀ : h e₀ = h₁ e₀ + h₂ e₀) :
    mixedSpaceMap k M o base g h =
      mixedSpaceMap k M o base g h₁ + mixedSpaceMap k M o base g h₂ := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ true
  refine map_rightComp_listMap_add k (fun f => walk M (base f)) d₀ (M.face d₀) (fun d hd => ?_)
    ?_ (nodup_walk M _) ((mem_walk_base_iff M hbase _ _).2 rfl)
    fun f hf hmem => hf ((mem_walk_base_iff M hbase f d₀).1 hmem).symm
  · by_cases he : M.edge d = M.edge d₀
    · have hsd : o.1 d = false := by rw [sign_eq_not_of_edge_eq M o he hd, hs]; rfl
      exact ⟨mixedMap_congr_left hsd _ _ _, mixedMap_congr_left hsd _ _ _⟩
    · unfold dartMap
      rw [(hne _ he).1, (hne _ he).2]
      exact ⟨rfl, rfl⟩
  · unfold dartMap
    rw [h₀]
    exact mixedMap_add_left hs _ _ _

omit [PivotalCategoryB C] in
/-- The action on the spaces `StringNet.MixedSpace` is homogeneous in the morphism on the
positive side of each edge. -/
theorem mixedSpaceMap_smul_right (g : ∀ e, a' e ⟶ a e) {h h₁ : ∀ e, b e ⟶ b' e} (e₀ : E) (c : k)
    (hne : ∀ e, e ≠ e₀ → h₁ e = h e) (h₀ : h e₀ = c • h₁ e₀) :
    mixedSpaceMap k M o base g h = c • mixedSpaceMap k M o base g h₁ := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ true
  refine map_rightComp_listMap_smul k (fun f => walk M (base f)) d₀ (M.face d₀) c (fun d hd => ?_)
    ?_ (nodup_walk M _) ((mem_walk_base_iff M hbase _ _).2 rfl)
    fun f hf hmem => hf ((mem_walk_base_iff M hbase f d₀).1 hmem).symm
  · by_cases he : M.edge d = M.edge d₀
    · have hsd : o.1 d = false := by rw [sign_eq_not_of_edge_eq M o he hd, hs]; rfl
      exact mixedMap_congr_left hsd _ _ _
    · unfold dartMap
      rw [hne _ he]
  · unfold dartMap
    rw [h₀]
    exact mixedMap_smul_left hs _ _ _

omit [PivotalCategoryB C] in
omit [MonoidalLinear k C] in
/-- The action on the spaces `StringNet.MixedSpace` is additive in the morphism on the negative
side of each edge. -/
theorem mixedSpaceMap_add_left {g g₁ g₂ : ∀ e, a' e ⟶ a e} (h : ∀ e, b e ⟶ b' e) (e₀ : E)
    (hne : ∀ e, e ≠ e₀ → g₁ e = g e ∧ g₂ e = g e) (h₀ : g e₀ = g₁ e₀ + g₂ e₀) :
    mixedSpaceMap k M o base g h =
      mixedSpaceMap k M o base g₁ h + mixedSpaceMap k M o base g₂ h := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ false
  refine map_rightComp_listMap_add k (fun f => walk M (base f)) d₀ (M.face d₀) (fun d hd => ?_)
    ?_ (nodup_walk M _) ((mem_walk_base_iff M hbase _ _).2 rfl)
    fun f hf hmem => hf ((mem_walk_base_iff M hbase f d₀).1 hmem).symm
  · by_cases he : M.edge d = M.edge d₀
    · have hsd : o.1 d = true := by rw [sign_eq_not_of_edge_eq M o he hd, hs]; rfl
      exact ⟨mixedMap_congr_right hsd _ _ _, mixedMap_congr_right hsd _ _ _⟩
    · unfold dartMap
      rw [(hne _ he).1, (hne _ he).2]
      exact ⟨rfl, rfl⟩
  · unfold dartMap
    rw [h₀]
    exact mixedMap_add_right hs _ _ _

omit [PivotalCategoryB C] in
/-- The action on the spaces `StringNet.MixedSpace` is homogeneous in the morphism on the
negative side of each edge. -/
theorem mixedSpaceMap_smul_left {g g₁ : ∀ e, a' e ⟶ a e} (h : ∀ e, b e ⟶ b' e) (e₀ : E) (c : k)
    (hne : ∀ e, e ≠ e₀ → g₁ e = g e) (h₀ : g e₀ = c • g₁ e₀) :
    mixedSpaceMap k M o base g h = c • mixedSpaceMap k M o base g₁ h := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ false
  refine map_rightComp_listMap_smul k (fun f => walk M (base f)) d₀ (M.face d₀) c (fun d hd => ?_)
    ?_ (nodup_walk M _) ((mem_walk_base_iff M hbase _ _).2 rfl)
    fun f hf hmem => hf ((mem_walk_base_iff M hbase f d₀).1 hmem).symm
  · by_cases he : M.edge d = M.edge d₀
    · have hsd : o.1 d = true := by rw [sign_eq_not_of_edge_eq M o he hd, hs]; rfl
      exact mixedMap_congr_right hsd _ _ _
    · unfold dartMap
      rw [hne _ he]
  · unfold dartMap
    rw [h₀]
    exact mixedMap_smul_right hs _ _ _

/-- The action of a family of morphisms on the positive sides of the edges, as a multilinear
map of the family. -/
noncomputable def mixedSpaceMapRight (a b b' : E → C) :
    MultilinearMap k (fun e => (b e ⟶ b' e))
      (MixedSpace k M o base a b →ₗ[k] MixedSpace k M o base a b') where
  toFun h := mixedSpaceMap k M o base (fun e => 𝟙 (a e)) h
  map_update_add' := by
    intro _ h e x y
    exact mixedSpaceMap_add_right k M o base hbase _ e
      (fun e' he' => ⟨by rw [update_of_ne he', update_of_ne he'],
        by rw [update_of_ne he', update_of_ne he']⟩)
      (by rw [update_self, update_self, update_self])
  map_update_smul' := by
    intro _ h e c x
    exact mixedSpaceMap_smul_right k M o base hbase _ e c
      (fun e' he' => by rw [update_of_ne he', update_of_ne he'])
      (by rw [update_self, update_self])

/-- The action of a family of morphisms on the negative sides of the edges, as a multilinear
map of the family. -/
noncomputable def mixedSpaceMapLeft (a a' b : E → C) :
    MultilinearMap k (fun e => (a' e ⟶ a e))
      (MixedSpace k M o base a b →ₗ[k] MixedSpace k M o base a' b) where
  toFun g := mixedSpaceMap k M o base g (fun e => 𝟙 (b e))
  map_update_add' := by
    intro _ g e x y
    exact mixedSpaceMap_add_left k M o base hbase _ e
      (fun e' he' => ⟨by rw [update_of_ne he', update_of_ne he'],
        by rw [update_of_ne he', update_of_ne he']⟩)
      (by rw [update_self, update_self, update_self])
  map_update_smul' := by
    intro _ g e c x
    exact mixedSpaceMap_smul_left k M o base hbase _ e c
      (fun e' he' => by rw [update_of_ne he', update_of_ne he'])
      (by rw [update_self, update_self])

/-- **The family bimodule of the coloured graphs dual to a cell decomposition.**  The module
of two colourings `a b` of the edges is the tensor product over the faces of the spaces of
vertex colours for the colours `b e` on the positive sides and the duals of the `a e` on the
negative sides; families of morphisms act on the positive sides by composition and on the
negative sides by composition with the dual morphisms. -/
noncomputable abbrev graphBimodule : FamilyBimodule k C E where
  T a b := MixedSpace k M o base a b
  addCommGroup a b := inferInstance
  module a b := inferInstance
  lmap {a a'} b := mixedSpaceMapLeft k M o base hbase a a' b
  rmap a {b b'} := mixedSpaceMapRight k M o base hbase a b b'
  lmap_id a b := mixedSpaceMap_id k M o base a b
  lmap_comp b g g' := by
    change mixedSpaceMap k M o base (fun e => g' e ≫ g e) (fun e => 𝟙 (b e)) =
      mixedSpaceMap k M o base g' (fun e => 𝟙 (b e)) ∘ₗ
        mixedSpaceMap k M o base g (fun e => 𝟙 (b e))
    rw [mixedSpaceMap_comp]
    simp only [Category.comp_id]
  rmap_id a b := mixedSpaceMap_id k M o base a b
  rmap_comp a {b b' b''} h h' := by
    change mixedSpaceMap k M o base (fun e => 𝟙 (a e)) (fun e => h e ≫ h' e) =
      mixedSpaceMap k M o base (fun e => 𝟙 (a e)) h' ∘ₗ
        mixedSpaceMap k M o base (fun e => 𝟙 (a e)) h
    rw [mixedSpaceMap_comp]
    simp only [Category.comp_id]
  lmap_rmap {a a' b b'} g h := by
    change mixedSpaceMap k M o base g (fun e => 𝟙 (b' e)) ∘ₗ
        mixedSpaceMap k M o base (fun e => 𝟙 (a e)) h =
      mixedSpaceMap k M o base (fun e => 𝟙 (a' e)) h ∘ₗ
        mixedSpaceMap k M o base g (fun e => 𝟙 (b e))
    rw [mixedSpaceMap_comp, mixedSpaceMap_comp]
    simp only [Category.comp_id, Category.id_comp]

/-- **The classes of the coloured graphs form a cowedge** of the family bimodule of the
coloured graphs, with vertex the string-net space: the two actions of a family of morphisms
give graphs with the same class, by the slide relation. -/
noncomputable def graphCowedge :
    (graphBimodule (C := C) k M o base hbase).Cowedge (space k C M o base) where
  ι a := graphClass k M o base a
  condition a b g x := by
    change graphClass k M o base a (mixedSpaceMap k M o base g (fun e => 𝟙 (a e)) x) =
      graphClass k M o base b (mixedSpaceMap k M o base (fun e => 𝟙 (b e)) g x)
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r ψ =>
      rw [map_smul, map_smul, map_smul, map_smul, mixedSpaceMap_tprod, mixedSpaceMap_tprod,
        graphClass_tprod, graphClass_tprod]
      congr 1
      have h1 : ∀ f : F,
          (ψ f ≫ listMap (dartMap M o g fun e => 𝟙 (a e)) (walk M (base f))) ≫
            listMap (fun d => toSource (o.1 d) (𝟙 (a (M.edge d)))) (walk M (base f)) =
          ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) (walk M (base f)) := by
        intro f
        rw [Category.assoc, ← listMap_comp]
        congr 2
        funext d
        exact mixedMap_comp_toSource _ _
      have h2 : ∀ f : F,
          (ψ f ≫ listMap (dartMap M o (fun e => 𝟙 (b e)) g) (walk M (base f))) ≫
            listMap (fun d => toSource (o.1 d) (𝟙 (b (M.edge d)))) (walk M (base f)) =
          ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) (walk M (base f)) := by
        intro f
        rw [Category.assoc, ← listMap_comp]
        congr 2
        funext d
        exact mixedMap_comp_toSource' _ _
      simp_rw [h1, h2]
      exact mk_slide g ψ
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

section Simples

variable {J : Type*} (S : J → C) [Fintype E] [DecidableEq E] [DecidableEq J]

/-- The linear map from the string-net space to the direct sum, over the labellings of the
edges by members of a family `S`, of the tensor products over the faces of the spaces of vertex
colours: the class of a coloured graph goes to the sum, over the choices of a summand of the
colour of every edge, of the graph with the summands as colours and with the vertex colours
composed with the projections to the summands on the positive sides and with the duals of the
inclusions of the summands on the negative sides. -/
noncomputable def graphSection (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))
    (dec : ∀ X : C, Semisimple.Decomposition S X) :
    space k C M o base →ₗ[k]
      DirectSum (E → J) ((graphBimodule (C := C) k M o base hbase).simpleSummand S) :=
  lift
    (fun X ψ => (graphBimodule (C := C) k M o base hbase).toSimples S (fun e => dec (X e))
      (toMixedSpace k M o base X (PiTensorProduct.tprod k ψ)))
    (by
      intro X ψ ψ₁ ψ₂ f h hf
      rw [← map_add, ← map_add]
      congr 2
      exact tprod_add_of_eq_on k f h hf)
    (by
      intro X ψ ψ₁ f c h hf
      rw [← map_smul, ← map_smul]
      congr 2
      exact tprod_smul_of_eq_on k f c h hf)
    (by
      intro X Y g ψ
      have h1 : toMixedSpace k M o base X (PiTensorProduct.tprod k fun f =>
          ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) (walk M (base f))) =
          (graphBimodule (C := C) k M o base hbase).lmap X g (PiTensorProduct.tprod k ψ) := by
        change _ = mixedSpaceMap k M o base g (fun e => 𝟙 (X e)) (PiTensorProduct.tprod k ψ)
        rw [toMixedSpace_tprod, mixedSpaceMap_tprod]
        congr 1
        funext f
        rw [Category.assoc, ← listMap_comp]
        congr 2
        funext d
        exact toSource_comp_signedToMixed' _ _
      have h2 : toMixedSpace k M o base Y (PiTensorProduct.tprod k fun f =>
          ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) (walk M (base f))) =
          (graphBimodule (C := C) k M o base hbase).rmap Y g (PiTensorProduct.tprod k ψ) := by
        change _ = mixedSpaceMap k M o base (fun e => 𝟙 (Y e)) g (PiTensorProduct.tprod k ψ)
        rw [toMixedSpace_tprod, mixedSpaceMap_tprod]
        congr 1
        funext f
        rw [Category.assoc, ← listMap_comp]
        congr 2
        funext d
        exact toTarget_comp_signedToMixed _ _
      rw [h1, h2]
      exact (graphBimodule (C := C) k M o base hbase).toSimples_dinatural S hS hend _ _ g _)

/-- The section of the string-net space takes the class of an element of the module of a pair
`(a, a)` to its image under the comparison map of the family bimodule. -/
theorem graphSection_graphClass (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))
    (dec : ∀ X : C, Semisimple.Decomposition S X) (a : E → C)
    (x : MixedSpace k M o base a a) :
    graphSection k M o base hbase S hS hend dec (graphClass k M o base a x) =
      (graphBimodule (C := C) k M o base hbase).toSimples S (fun e => dec (a e)) x := by
  obtain ⟨y, rfl⟩ := (toMixedSpace k M o base a).surjective x
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r ψ =>
    rw [map_smul, map_smul, map_smul, map_smul, toMixedSpace_tprod, ← mk_eq_graphClass,
      graphSection, lift_mk, toMixedSpace_tprod]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The string-net space of a cell decomposition is the direct sum over the labellings, for the
decidable equality of labellings that comes from a decidable equality of the edges and of the
labels. -/
theorem bijective_of_apply_lof_tprod_aux (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))
    (hdec : ∀ X : C, Nonempty (Semisimple.Decomposition S X))
    (Φ : (DirectSum (E → J) fun l =>
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => S (l e)) f)) →ₗ[k] space k C M o base)
    (w : (E → J) → k) (hw : ∀ l, w l ≠ 0)
    (hΦ : ∀ (l : E → J) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => S (l e)) f),
      Φ (DirectSum.lof k (E → J)
          (fun l => ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => S (l e)) f)) l
          (PiTensorProduct.tprod k ψ)) = w l • mk k M o base (fun e => S (l e)) ψ) :
    Function.Bijective Φ := by
  have dec : ∀ X : C, Semisimple.Decomposition S X := fun X => (hdec X).some
  have hbij := ((graphCowedge (C := C) k M o base hbase).bijective_desc S hS hend dec
    (iSup_range_graphClass k M o base) (graphSection k M o base hbase S hS hend dec)
    (graphSection_graphClass k M o base hbase S hS hend dec)).1
  let θ : ∀ l : E → J, (⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => S (l e)) f)) ≃ₗ[k]
      (graphBimodule (C := C) k M o base hbase).simpleSummand S l := fun l =>
    (toMixedSpace k M o base fun e => S (l e)).trans (LinearEquiv.smulOfNeZero k _ (w l) (hw l))
  have hΘ : Function.Bijective (DirectSum.lmap fun l => (θ l).toLinearMap) :=
    ⟨(DirectSum.lmap_injective _).2 fun l => (θ l).injective,
      (DirectSum.lmap_surjective _).2 fun l => (θ l).surjective⟩
  have hΦΘ : Φ = (graphCowedge (C := C) k M o base hbase).desc S ∘ₗ
      DirectSum.lmap fun l => (θ l).toLinearMap := by
    refine DirectSum.linearMap_ext k fun l => PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, DirectSum.lmap_lof]
    rw [hΦ, FamilyBimodule.Cowedge.desc_lof]
    change _ = graphClass k M o base (fun e => S (l e))
      (w l • toMixedSpace k M o base (fun e => S (l e)) (PiTensorProduct.tprod k ψ))
    rw [map_smul, toMixedSpace_tprod, ← mk_eq_graphClass]
  rw [hΦΘ]
  exact hbij.comp hΘ

end Simples

/-- **The string-net space of a cell decomposition is the direct sum over the labellings**
(Kirillov, Lemma 5.3).  Let every object be a finite direct sum of members of a Hom-orthogonal
family `S` of objects with scalar endomorphisms.  A linear map from the direct sum, over the
labellings `l` of the edges by members of `S`, of the tensor products over the faces of the
spaces of vertex colours, to the string-net space, which sends a pure tensor with labelling `l`
to a non-zero multiple of the class of the coloured graph, is bijective. -/
theorem bijective_of_apply_lof_tprod {J : Type*} (S : J → C) (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))
    (hdec : ∀ X : C, Nonempty (Semisimple.Decomposition S X)) [inst : DecidableEq (E → J)]
    (Φ : (DirectSum (E → J) fun l =>
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => S (l e)) f)) →ₗ[k] space k C M o base)
    (w : (E → J) → k) (hw : ∀ l, w l ≠ 0)
    (hΦ : ∀ (l : E → J) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => S (l e)) f),
      Φ (DirectSum.lof k (E → J)
          (fun l => ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => S (l e)) f)) l
          (PiTensorProduct.tprod k ψ)) = w l • mk k M o base (fun e => S (l e)) ψ) :
    Function.Bijective Φ := by
  classical
  have : Finite E := Finite.of_surjective M.edge M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  obtain rfl : inst = Fintype.decidablePiFintype := Subsingleton.elim _ _
  exact bijective_of_apply_lof_tprod_aux k M o base hbase S hS hend hdec Φ w hw hΦ

end Bimodule

end StringNet
