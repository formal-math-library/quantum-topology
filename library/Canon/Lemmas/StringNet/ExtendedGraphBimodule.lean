import Canon.Lemmas.StringNet.ExtendedSpace
import Canon.Lemmas.StringNet.GraphBimodule

/-!
# The family bimodule of the coloured graphs on an extended surface

Let `M` be a combinatorial map with an orientation `o` of its edges and a first side `base f`
of every face `f`, some of whose faces are embedded discs with a boundary value in the Drinfeld
centre of a rigid linear monoidal category `C`: `Y f = some y` for a disc and `Y f = none` for
an ordinary 2-cell. The vertex of a coloured graph in the face `f` is a morphism from
`StringNet.discSource (Y f)`, the unit object or the object under the boundary value, to the
product of the colours of the sides. This file repeats for these graphs the description of
`Canon.Lemmas.StringNet.GraphBimodule`: for two colourings `a b : E → C` of the edges,
`StringNet.ExtendedMixedSpace` is the tensor product over the faces of the spaces of vertices
for the colours `b e` on the positive sides and the duals of the `a e` on the negative sides;
families of morphisms act on either kind of side, which gives a family bimodule
(`StringNet.extendedGraphBimodule`), and the classes of coloured graphs are a cowedge of it
with vertex the string-net space `StringNet.extendedSpace` (`StringNet.extendedGraphCowedge`).

The main result, `StringNet.bijective_of_apply_lof_tprod_extendedMk`, is the analogue for an
extended surface of Lemma 5.3 of Kirillov's *String-net model of Turaev–Viro invariants*: when
every object is a finite direct sum of members of a Hom-orthogonal family `S` of objects with
scalar endomorphisms, a linear map from the direct sum, over the labellings `l` of the edges by
members of `S`, of the tensor products over the faces of the spaces of vertices, to the
string-net space, which sends a pure tensor with labelling `l` to a non-zero multiple of the
class of the corresponding coloured graph, is bijective.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Function Autonomous
open scoped TensorProduct

section Source

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {F D : Type t} (src : F → C)

/-- The tensor product over a family of the compositions of morphisms out of the objects
`src f` with the tensor products of a family of morphisms on the darts along the words
`word f` is additive in the morphism at a dart that occurs in exactly one word, and there
once. -/
theorem map_rightComp_source_listMap_add (word : F → List D) {A B : D → C}
    {G G₁ G₂ : ∀ d, A d ⟶ B d} (d₀ : D) (f₀ : F) (hd : ∀ d, d ≠ d₀ → G₁ d = G d ∧ G₂ d = G d)
    (h₀ : G d₀ = G₁ d₀ + G₂ d₀) (hnd : (word f₀).Nodup) (hmem : d₀ ∈ word f₀)
    (hnot : ∀ f, f ≠ f₀ → d₀ ∉ word f) :
    PiTensorProduct.map (fun f => Linear.rightComp k (src f) (listMap G (word f))) =
      PiTensorProduct.map (fun f => Linear.rightComp k (src f) (listMap G₁ (word f))) +
        PiTensorProduct.map (fun f => Linear.rightComp k (src f) (listMap G₂ (word f))) := by
  classical
  have e0 : (fun f => Linear.rightComp k (src f) (listMap G (word f))) =
      update (fun f => Linear.rightComp k (src f) (listMap G₁ (word f))) f₀
        (Linear.rightComp k (src f₀) (listMap G₁ (word f₀)) +
          Linear.rightComp k (src f₀) (listMap G₂ (word f₀))) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self, listMap_add_of_mem d₀ hd h₀ hnd hmem]
      ext x
      simp
    · rw [update_of_ne hf]
      congr 1
      exact (listMap_congr fun d hd' => (hd d fun e => hnot f hf (e ▸ hd')).1).symm
  have e1 : (fun f => Linear.rightComp k (src f) (listMap G₁ (word f))) =
      update (fun f => Linear.rightComp k (src f) (listMap G₁ (word f))) f₀
        (Linear.rightComp k (src f₀) (listMap G₁ (word f₀))) :=
    (update_eq_self f₀ _).symm
  have e2 : (fun f => Linear.rightComp k (src f) (listMap G₂ (word f))) =
      update (fun f => Linear.rightComp k (src f) (listMap G₁ (word f))) f₀
        (Linear.rightComp k (src f₀) (listMap G₂ (word f₀))) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self]
    · rw [update_of_ne hf]
      congr 1
      exact listMap_congr fun d hd' =>
        (hd d fun e => hnot f hf (e ▸ hd')).2.trans (hd d fun e => hnot f hf (e ▸ hd')).1.symm
  rw [e0, PiTensorProduct.map_update_add, ← e1, ← e2]

variable [MonoidalLinear k C]

/-- The tensor product over a family of the compositions of morphisms out of the objects
`src f` with the tensor products of a family of morphisms on the darts along the words
`word f` is homogeneous in the morphism at a dart that occurs in exactly one word, and there
once. -/
theorem map_rightComp_source_listMap_smul (word : F → List D) {A B : D → C}
    {G G₁ : ∀ d, A d ⟶ B d} (d₀ : D) (f₀ : F) (c : k) (hd : ∀ d, d ≠ d₀ → G₁ d = G d)
    (h₀ : G d₀ = c • G₁ d₀) (hnd : (word f₀).Nodup) (hmem : d₀ ∈ word f₀)
    (hnot : ∀ f, f ≠ f₀ → d₀ ∉ word f) :
    PiTensorProduct.map (fun f => Linear.rightComp k (src f) (listMap G (word f))) =
      c • PiTensorProduct.map (fun f => Linear.rightComp k (src f) (listMap G₁ (word f))) := by
  classical
  have e0 : (fun f => Linear.rightComp k (src f) (listMap G (word f))) =
      update (fun f => Linear.rightComp k (src f) (listMap G₁ (word f))) f₀
        (c • Linear.rightComp k (src f₀) (listMap G₁ (word f₀))) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self, listMap_smul_of_mem d₀ c hd h₀ hnd hmem]
      ext x
      simp
    · rw [update_of_ne hf]
      congr 1
      exact (listMap_congr fun d hd' => hd d fun e => hnot f hf (e ▸ hd')).symm
  have e1 : (fun f => Linear.rightComp k (src f) (listMap G₁ (word f))) =
      update (fun f => Linear.rightComp k (src f) (listMap G₁ (word f))) f₀
        (Linear.rightComp k (src f₀) (listMap G₁ (word f₀))) :=
    (update_eq_self f₀ _).symm
  rw [e0, PiTensorProduct.map_update_smul, ← e1]

end Source

section Bimodule

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- The tensor product over the faces of an extended surface of the spaces of morphisms to the
product of the colours of the sides of the face, a positive side of the edge `e` having the
colour `b e` and a negative side the dual of `a e`, from the unit object for an ordinary 2-cell
and from the object under the boundary value for an embedded disc. -/
abbrev ExtendedMixedSpace (a b : E → C) : Type _ :=
  ⨂[k] f : F, (discSource (Y f) ⟶
    listObj (fun d => mixed (o.1 d) (b (M.edge d)) (a (M.edge d))) (walk M (base f)))

variable {a a' a'' b b' b'' : E → C}

/-- The action of two families of morphisms on the edges on the spaces
`StringNet.ExtendedMixedSpace`: in every face, the composition with `h` on the positive sides
and with the dual of `g` on the negative sides. -/
noncomputable def extendedMixedSpaceMap (g : ∀ e, a' e ⟶ a e) (h : ∀ e, b e ⟶ b' e) :
    ExtendedMixedSpace k M o base Y a b →ₗ[k] ExtendedMixedSpace k M o base Y a' b' :=
  PiTensorProduct.map fun f =>
    Linear.rightComp k (discSource (Y f)) (listMap (dartMap M o g h) (walk M (base f)))

/-- The action of two families of morphisms on a pure tensor. -/
theorem extendedMixedSpaceMap_tprod (g : ∀ e, a' e ⟶ a e) (h : ∀ e, b e ⟶ b' e)
    (ψ : ∀ f : F, discSource (Y f) ⟶
      listObj (fun d => mixed (o.1 d) (b (M.edge d)) (a (M.edge d))) (walk M (base f))) :
    extendedMixedSpaceMap k M o base Y g h (PiTensorProduct.tprod k ψ) =
      PiTensorProduct.tprod k fun f => ψ f ≫ listMap (dartMap M o g h) (walk M (base f)) :=
  PiTensorProduct.map_tprod _ _

/-- Families of identities act as the identity. -/
theorem extendedMixedSpaceMap_id (a b : E → C) :
    extendedMixedSpaceMap k M o base Y (fun e => 𝟙 (a e)) (fun e => 𝟙 (b e)) =
      LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
  simp only [LinearMap.compMultilinearMap_apply, extendedMixedSpaceMap_tprod,
    LinearMap.id_apply]
  congr 1
  funext f
  have h : dartMap M o (fun e => 𝟙 (a e)) (fun e => 𝟙 (b e)) =
      fun d => 𝟙 (mixed (o.1 d) (b (M.edge d)) (a (M.edge d))) :=
    funext fun d => mixedMap_id _ _ _
  rw [h, listMap_id, Category.comp_id]

/-- The action of composite families is the composite of the actions. -/
theorem extendedMixedSpaceMap_comp (g : ∀ e, a' e ⟶ a e) (h : ∀ e, b e ⟶ b' e)
    (g' : ∀ e, a'' e ⟶ a' e) (h' : ∀ e, b' e ⟶ b'' e) :
    extendedMixedSpaceMap k M o base Y g' h' ∘ₗ extendedMixedSpaceMap k M o base Y g h =
      extendedMixedSpaceMap k M o base Y (fun e => g' e ≫ g e) (fun e => h e ≫ h' e) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    extendedMixedSpaceMap_tprod]
  congr 1
  funext f
  rw [Category.assoc, ← listMap_comp]
  congr 2
  funext d
  exact mixedMap_comp _ _ _ _ _

/-- The class in the string-net space of an extended surface of a pure tensor of vertices on
which morphisms may act from either end of every strand, as a multilinear map of the
vertices. -/
noncomputable def extendedGraphClassMultilinear (a : E → C) :
    MultilinearMap k
      (fun f : F => (discSource (Y f) ⟶
        listObj (fun d => mixed (o.1 d) (a (M.edge d)) (a (M.edge d))) (walk M (base f))))
      (extendedSpace k C M o base Y) where
  toFun ψ := extendedMk k M o base Y a fun f =>
    ψ f ≫ listMap (fun d => toSource (o.1 d) (𝟙 (a (M.edge d)))) (walk M (base f))
  map_update_add' := by
    intro _ ψ f x y
    refine extendedMk_add f (fun f' hf' => ⟨?_, ?_⟩) ?_
    · rw [update_of_ne hf', update_of_ne hf']
    · rw [update_of_ne hf', update_of_ne hf']
    · rw [update_self, update_self, update_self, Preadditive.add_comp]
  map_update_smul' := by
    intro _ ψ f c x
    refine extendedMk_smul f c (fun f' hf' => ?_) ?_
    · rw [update_of_ne hf', update_of_ne hf']
    · rw [update_self, update_self, Linear.smul_comp]

/-- The linear map from the tensor product over the faces of the spaces of vertices to the
string-net space of an extended surface that takes a pure tensor to the class of the coloured
graph. -/
noncomputable def extendedGraphClass (a : E → C) :
    ExtendedMixedSpace k M o base Y a a →ₗ[k] extendedSpace k C M o base Y :=
  PiTensorProduct.lift (extendedGraphClassMultilinear k M o base Y a)

/-- The class of a pure tensor. -/
theorem extendedGraphClass_tprod (a : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶
      listObj (fun d => mixed (o.1 d) (a (M.edge d)) (a (M.edge d))) (walk M (base f))) :
    extendedGraphClass k M o base Y a (PiTensorProduct.tprod k ψ) =
      extendedMk k M o base Y a fun f =>
        ψ f ≫ listMap (fun d => toSource (o.1 d) (𝟙 (a (M.edge d)))) (walk M (base f)) :=
  PiTensorProduct.lift.tprod _

/-- The class of a coloured graph on an extended surface is the class of a pure tensor. -/
theorem extendedMk_eq_extendedGraphClass (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedMk k M o base Y X ψ =
      extendedGraphClass k M o base Y X (PiTensorProduct.tprod k fun f =>
        ψ f ≫ listMap (fun d => signedToMixed (o.1 d) (X (M.edge d))) (walk M (base f))) := by
  rw [extendedGraphClass_tprod]
  congr 1
  funext f
  rw [Category.assoc, ← listMap_comp]
  have h : (fun d => signedToMixed (o.1 d) (X (M.edge d)) ≫ toSource (o.1 d) (𝟙 (X (M.edge d)))) =
      fun d => 𝟙 (leg M o X d) :=
    funext fun d => signedToMixed_comp_toSource _ _
  rw [h, listMap_id, Category.comp_id]

/-- The classes of the pure tensors span the string-net space of an extended surface. -/
theorem iSup_range_extendedGraphClass :
    ⨆ a : E → C, LinearMap.range (extendedGraphClass k M o base Y a) = ⊤ := by
  rw [eq_top_iff,
    ← span_range_extendedMk (k := k) (C := C) (M := M) (o := o) (base := base) (Y := Y),
    Submodule.span_le]
  rintro _ ⟨G, rfl⟩
  exact Submodule.mem_iSup_of_mem G.1
    ⟨_, (extendedMk_eq_extendedGraphClass k M o base Y G.1 G.2).symm⟩

/-- The identification of the tensor product over the faces of the spaces of vertices of the
coloured graphs on an extended surface with edge colours `X` with the module of the pair
`(X, X)` of the family bimodule. -/
noncomputable def toExtendedMixedSpace (X : E → C) :
    (⨂[k] f : F, (discSource (Y f) ⟶ boundaryWord M o base X f)) ≃ₗ[k]
      ExtendedMixedSpace k M o base Y X X :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.map fun f => Linear.rightComp k (discSource (Y f))
      (listMap (fun d => signedToMixed (o.1 d) (X (M.edge d))) (walk M (base f))))
    (PiTensorProduct.map fun f => Linear.rightComp k (discSource (Y f))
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

/-- The identification with the module of the family bimodule, on a pure tensor. -/
theorem toExtendedMixedSpace_tprod (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    toExtendedMixedSpace k M o base Y X (PiTensorProduct.tprod k ψ) =
      PiTensorProduct.tprod k fun f =>
        ψ f ≫ listMap (fun d => signedToMixed (o.1 d) (X (M.edge d))) (walk M (base f)) :=
  PiTensorProduct.map_tprod _ _

variable [MonoidalPreadditive C] [MonoidalLinear k C]

variable (hbase : ∀ f, M.face (base f) = f)
include hbase

omit [MonoidalLinear k C] in
/-- The action on the spaces `StringNet.ExtendedMixedSpace` is additive in the morphism on the
positive side of each edge. -/
theorem extendedMixedSpaceMap_add_right (g : ∀ e, a' e ⟶ a e) {h h₁ h₂ : ∀ e, b e ⟶ b' e}
    (e₀ : E) (hne : ∀ e, e ≠ e₀ → h₁ e = h e ∧ h₂ e = h e) (h₀ : h e₀ = h₁ e₀ + h₂ e₀) :
    extendedMixedSpaceMap k M o base Y g h =
      extendedMixedSpaceMap k M o base Y g h₁ + extendedMixedSpaceMap k M o base Y g h₂ := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ true
  refine map_rightComp_source_listMap_add k (fun f => discSource (Y f))
    (fun f => walk M (base f)) d₀ (M.face d₀) (fun d hd => ?_)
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

/-- The action on the spaces `StringNet.ExtendedMixedSpace` is homogeneous in the morphism on
the positive side of each edge. -/
theorem extendedMixedSpaceMap_smul_right (g : ∀ e, a' e ⟶ a e) {h h₁ : ∀ e, b e ⟶ b' e}
    (e₀ : E) (c : k) (hne : ∀ e, e ≠ e₀ → h₁ e = h e) (h₀ : h e₀ = c • h₁ e₀) :
    extendedMixedSpaceMap k M o base Y g h = c • extendedMixedSpaceMap k M o base Y g h₁ := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ true
  refine map_rightComp_source_listMap_smul k (fun f => discSource (Y f))
    (fun f => walk M (base f)) d₀ (M.face d₀) c (fun d hd => ?_)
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

omit [MonoidalLinear k C] in
/-- The action on the spaces `StringNet.ExtendedMixedSpace` is additive in the morphism on the
negative side of each edge. -/
theorem extendedMixedSpaceMap_add_left {g g₁ g₂ : ∀ e, a' e ⟶ a e} (h : ∀ e, b e ⟶ b' e)
    (e₀ : E) (hne : ∀ e, e ≠ e₀ → g₁ e = g e ∧ g₂ e = g e) (h₀ : g e₀ = g₁ e₀ + g₂ e₀) :
    extendedMixedSpaceMap k M o base Y g h =
      extendedMixedSpaceMap k M o base Y g₁ h + extendedMixedSpaceMap k M o base Y g₂ h := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ false
  refine map_rightComp_source_listMap_add k (fun f => discSource (Y f))
    (fun f => walk M (base f)) d₀ (M.face d₀) (fun d hd => ?_)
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

/-- The action on the spaces `StringNet.ExtendedMixedSpace` is homogeneous in the morphism on
the negative side of each edge. -/
theorem extendedMixedSpaceMap_smul_left {g g₁ : ∀ e, a' e ⟶ a e} (h : ∀ e, b e ⟶ b' e)
    (e₀ : E) (c : k) (hne : ∀ e, e ≠ e₀ → g₁ e = g e) (h₀ : g e₀ = c • g₁ e₀) :
    extendedMixedSpaceMap k M o base Y g h = c • extendedMixedSpaceMap k M o base Y g₁ h := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ false
  refine map_rightComp_source_listMap_smul k (fun f => discSource (Y f))
    (fun f => walk M (base f)) d₀ (M.face d₀) c (fun d hd => ?_)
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

/-- The action of a family of morphisms on the positive sides of the edges of an extended
surface, as a multilinear map of the family. -/
noncomputable def extendedMixedSpaceMapRight (a b b' : E → C) :
    MultilinearMap k (fun e => (b e ⟶ b' e))
      (ExtendedMixedSpace k M o base Y a b →ₗ[k] ExtendedMixedSpace k M o base Y a b') where
  toFun h := extendedMixedSpaceMap k M o base Y (fun e => 𝟙 (a e)) h
  map_update_add' := by
    intro _ h e x y
    exact extendedMixedSpaceMap_add_right k M o base Y hbase _ e
      (fun e' he' => ⟨by rw [update_of_ne he', update_of_ne he'],
        by rw [update_of_ne he', update_of_ne he']⟩)
      (by rw [update_self, update_self, update_self])
  map_update_smul' := by
    intro _ h e c x
    exact extendedMixedSpaceMap_smul_right k M o base Y hbase _ e c
      (fun e' he' => by rw [update_of_ne he', update_of_ne he'])
      (by rw [update_self, update_self])

/-- The action of a family of morphisms on the negative sides of the edges of an extended
surface, as a multilinear map of the family. -/
noncomputable def extendedMixedSpaceMapLeft (a a' b : E → C) :
    MultilinearMap k (fun e => (a' e ⟶ a e))
      (ExtendedMixedSpace k M o base Y a b →ₗ[k] ExtendedMixedSpace k M o base Y a' b) where
  toFun g := extendedMixedSpaceMap k M o base Y g (fun e => 𝟙 (b e))
  map_update_add' := by
    intro _ g e x y
    exact extendedMixedSpaceMap_add_left k M o base Y hbase _ e
      (fun e' he' => ⟨by rw [update_of_ne he', update_of_ne he'],
        by rw [update_of_ne he', update_of_ne he']⟩)
      (by rw [update_self, update_self, update_self])
  map_update_smul' := by
    intro _ g e c x
    exact extendedMixedSpaceMap_smul_left k M o base Y hbase _ e c
      (fun e' he' => by rw [update_of_ne he', update_of_ne he'])
      (by rw [update_self, update_self])

/-- **The family bimodule of the coloured graphs on an extended surface.** The module of two
colourings `a b` of the edges is the tensor product over the faces of the spaces of vertices
for the colours `b e` on the positive sides and the duals of the `a e` on the negative sides;
families of morphisms act on the positive sides by composition and on the negative sides by
composition with the dual morphisms. -/
noncomputable abbrev extendedGraphBimodule : FamilyBimodule k C E where
  T a b := ExtendedMixedSpace k M o base Y a b
  addCommGroup a b := inferInstance
  module a b := inferInstance
  lmap {a a'} b := extendedMixedSpaceMapLeft k M o base Y hbase a a' b
  rmap a {b b'} := extendedMixedSpaceMapRight k M o base Y hbase a b b'
  lmap_id a b := extendedMixedSpaceMap_id k M o base Y a b
  lmap_comp b g g' := by
    change extendedMixedSpaceMap k M o base Y (fun e => g' e ≫ g e) (fun e => 𝟙 (b e)) =
      extendedMixedSpaceMap k M o base Y g' (fun e => 𝟙 (b e)) ∘ₗ
        extendedMixedSpaceMap k M o base Y g (fun e => 𝟙 (b e))
    rw [extendedMixedSpaceMap_comp]
    simp only [Category.comp_id]
  rmap_id a b := extendedMixedSpaceMap_id k M o base Y a b
  rmap_comp a {b b' b''} h h' := by
    change extendedMixedSpaceMap k M o base Y (fun e => 𝟙 (a e)) (fun e => h e ≫ h' e) =
      extendedMixedSpaceMap k M o base Y (fun e => 𝟙 (a e)) h' ∘ₗ
        extendedMixedSpaceMap k M o base Y (fun e => 𝟙 (a e)) h
    rw [extendedMixedSpaceMap_comp]
    simp only [Category.comp_id]
  lmap_rmap {a a' b b'} g h := by
    change extendedMixedSpaceMap k M o base Y g (fun e => 𝟙 (b' e)) ∘ₗ
        extendedMixedSpaceMap k M o base Y (fun e => 𝟙 (a e)) h =
      extendedMixedSpaceMap k M o base Y (fun e => 𝟙 (a' e)) h ∘ₗ
        extendedMixedSpaceMap k M o base Y g (fun e => 𝟙 (b e))
    rw [extendedMixedSpaceMap_comp, extendedMixedSpaceMap_comp]
    simp only [Category.comp_id, Category.id_comp]

/-- **The classes of the coloured graphs on an extended surface form a cowedge** of their
family bimodule, with vertex the string-net space: the two actions of a family of morphisms
give graphs with the same class, by the slide relation. -/
noncomputable def extendedGraphCowedge :
    (extendedGraphBimodule (C := C) k M o base Y hbase).Cowedge
      (extendedSpace k C M o base Y) where
  ι a := extendedGraphClass k M o base Y a
  condition a b g x := by
    change extendedGraphClass k M o base Y a
        (extendedMixedSpaceMap k M o base Y g (fun e => 𝟙 (a e)) x) =
      extendedGraphClass k M o base Y b
        (extendedMixedSpaceMap k M o base Y (fun e => 𝟙 (b e)) g x)
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r ψ =>
      rw [map_smul, map_smul, map_smul, map_smul, extendedMixedSpaceMap_tprod,
        extendedMixedSpaceMap_tprod, extendedGraphClass_tprod, extendedGraphClass_tprod]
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
      exact extendedMk_slide g ψ
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

section Simples

variable {J : Type*} (S : J → C) [Fintype E] [DecidableEq E] [DecidableEq J]

/-- The linear map from the string-net space of an extended surface to the direct sum, over
the labellings of the edges by members of a family `S`, of the tensor products over the faces
of the spaces of vertices: the class of a coloured graph goes to the sum, over the choices of
a summand of the colour of every edge, of the graph with the summands as colours and with the
vertices composed with the projections to the summands on the positive sides and with the
duals of the inclusions of the summands on the negative sides. -/
noncomputable def extendedGraphSection (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))
    (dec : ∀ X : C, Semisimple.Decomposition S X) :
    extendedSpace k C M o base Y →ₗ[k]
      DirectSum (E → J) ((extendedGraphBimodule (C := C) k M o base Y hbase).simpleSummand S) :=
  extendedLift
    (fun X ψ => (extendedGraphBimodule (C := C) k M o base Y hbase).toSimples S
      (fun e => dec (X e)) (toExtendedMixedSpace k M o base Y X (PiTensorProduct.tprod k ψ)))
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
      intro X X' g ψ
      have h1 : toExtendedMixedSpace k M o base Y X (PiTensorProduct.tprod k fun f =>
          ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) (walk M (base f))) =
          (extendedGraphBimodule (C := C) k M o base Y hbase).lmap X g
            (PiTensorProduct.tprod k ψ) := by
        change _ = extendedMixedSpaceMap k M o base Y g (fun e => 𝟙 (X e))
          (PiTensorProduct.tprod k ψ)
        rw [toExtendedMixedSpace_tprod, extendedMixedSpaceMap_tprod]
        congr 1
        funext f
        rw [Category.assoc, ← listMap_comp]
        congr 2
        funext d
        exact toSource_comp_signedToMixed' _ _
      have h2 : toExtendedMixedSpace k M o base Y X' (PiTensorProduct.tprod k fun f =>
          ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) (walk M (base f))) =
          (extendedGraphBimodule (C := C) k M o base Y hbase).rmap X' g
            (PiTensorProduct.tprod k ψ) := by
        change _ = extendedMixedSpaceMap k M o base Y (fun e => 𝟙 (X' e)) g
          (PiTensorProduct.tprod k ψ)
        rw [toExtendedMixedSpace_tprod, extendedMixedSpaceMap_tprod]
        congr 1
        funext f
        rw [Category.assoc, ← listMap_comp]
        congr 2
        funext d
        exact toTarget_comp_signedToMixed _ _
      rw [h1, h2]
      exact (extendedGraphBimodule (C := C) k M o base Y hbase).toSimples_dinatural S hS hend
        _ _ g _)

/-- The section of the string-net space of an extended surface takes the class of an element
of the module of a pair `(a, a)` to its image under the comparison map of the family
bimodule. -/
theorem extendedGraphSection_extendedGraphClass (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))
    (dec : ∀ X : C, Semisimple.Decomposition S X) (a : E → C)
    (x : ExtendedMixedSpace k M o base Y a a) :
    extendedGraphSection k M o base Y hbase S hS hend dec
        (extendedGraphClass k M o base Y a x) =
      (extendedGraphBimodule (C := C) k M o base Y hbase).toSimples S (fun e => dec (a e)) x := by
  obtain ⟨y, rfl⟩ := (toExtendedMixedSpace k M o base Y a).surjective x
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r ψ =>
    rw [map_smul, map_smul, map_smul, map_smul, toExtendedMixedSpace_tprod,
      ← extendedMk_eq_extendedGraphClass, extendedGraphSection, extendedLift_mk,
      toExtendedMixedSpace_tprod]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The string-net space of a cell decomposition of an extended surface is the direct sum over
the labellings, for the decidable equality of labellings that comes from a decidable equality
of the edges and of the labels. -/
theorem bijective_of_apply_lof_tprod_extendedMk_aux (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))
    (hdec : ∀ X : C, Nonempty (Semisimple.Decomposition S X))
    (Φ : (DirectSum (E → J) fun l =>
      ⨂[k] f : F, (discSource (Y f) ⟶ boundaryWord M o base (fun e => S (l e)) f)) →ₗ[k]
        extendedSpace k C M o base Y)
    (w : (E → J) → k) (hw : ∀ l, w l ≠ 0)
    (hΦ : ∀ (l : E → J)
      (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base (fun e => S (l e)) f),
      Φ (DirectSum.lof k (E → J)
          (fun l => ⨂[k] f : F, (discSource (Y f) ⟶ boundaryWord M o base (fun e => S (l e)) f))
          l (PiTensorProduct.tprod k ψ)) =
        w l • extendedMk k M o base Y (fun e => S (l e)) ψ) :
    Function.Bijective Φ := by
  have dec : ∀ X : C, Semisimple.Decomposition S X := fun X => (hdec X).some
  have hbij := ((extendedGraphCowedge (C := C) k M o base Y hbase).bijective_desc S hS hend dec
    (iSup_range_extendedGraphClass k M o base Y)
    (extendedGraphSection k M o base Y hbase S hS hend dec)
    (extendedGraphSection_extendedGraphClass k M o base Y hbase S hS hend dec)).1
  let θ : ∀ l : E → J,
      (⨂[k] f : F, (discSource (Y f) ⟶ boundaryWord M o base (fun e => S (l e)) f)) ≃ₗ[k]
        (extendedGraphBimodule (C := C) k M o base Y hbase).simpleSummand S l := fun l =>
    (toExtendedMixedSpace k M o base Y fun e => S (l e)).trans
      (LinearEquiv.smulOfNeZero k _ (w l) (hw l))
  have hΘ : Function.Bijective (DirectSum.lmap fun l => (θ l).toLinearMap) :=
    ⟨(DirectSum.lmap_injective _).2 fun l => (θ l).injective,
      (DirectSum.lmap_surjective _).2 fun l => (θ l).surjective⟩
  have hΦΘ : Φ = (extendedGraphCowedge (C := C) k M o base Y hbase).desc S ∘ₗ
      DirectSum.lmap fun l => (θ l).toLinearMap := by
    refine DirectSum.linearMap_ext k fun l => PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, DirectSum.lmap_lof]
    rw [hΦ, FamilyBimodule.Cowedge.desc_lof]
    change _ = extendedGraphClass k M o base Y (fun e => S (l e))
      (w l • toExtendedMixedSpace k M o base Y (fun e => S (l e)) (PiTensorProduct.tprod k ψ))
    rw [map_smul, toExtendedMixedSpace_tprod, ← extendedMk_eq_extendedGraphClass]
  rw [hΦΘ]
  exact hbij.comp hΘ

end Simples

/-- **The string-net space of a cell decomposition of an extended surface is the direct sum
over the labellings**, the analogue of Lemma 5.3 of Kirillov for a surface with embedded
discs. Let every object be a finite direct sum of members of a Hom-orthogonal family `S` of
objects with scalar endomorphisms. A linear map from the direct sum, over the labellings `l`
of the edges by members of `S`, of the tensor products over the faces of the spaces of
vertices, to the string-net space, which sends a pure tensor with labelling `l` to a non-zero
multiple of the class of the coloured graph, is bijective. -/
theorem bijective_of_apply_lof_tprod_extendedMk {J : Type*} (S : J → C) (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))
    (hdec : ∀ X : C, Nonempty (Semisimple.Decomposition S X)) [inst : DecidableEq (E → J)]
    (Φ : (DirectSum (E → J) fun l =>
      ⨂[k] f : F, (discSource (Y f) ⟶ boundaryWord M o base (fun e => S (l e)) f)) →ₗ[k]
        extendedSpace k C M o base Y)
    (w : (E → J) → k) (hw : ∀ l, w l ≠ 0)
    (hΦ : ∀ (l : E → J)
      (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base (fun e => S (l e)) f),
      Φ (DirectSum.lof k (E → J)
          (fun l => ⨂[k] f : F, (discSource (Y f) ⟶ boundaryWord M o base (fun e => S (l e)) f))
          l (PiTensorProduct.tprod k ψ)) =
        w l • extendedMk k M o base Y (fun e => S (l e)) ψ) :
    Function.Bijective Φ := by
  classical
  have : Finite E := Finite.of_surjective M.edge M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  obtain rfl : inst = Fintype.decidablePiFintype := Subsingleton.elim _ _
  exact bijective_of_apply_lof_tprod_extendedMk_aux k M o base Y hbase S hS hend hdec Φ w hw hΦ

end Bimodule

end StringNet
