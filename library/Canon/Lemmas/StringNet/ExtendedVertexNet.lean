/-
The maps of the spaces of coloured graphs on extended surfaces at the erasure of a vertex.
-/
import Canon.Lemmas.StringNet.ExtendedSpace
import Canon.Lemmas.StringNet.ExtendedStateSumLoops
import Canon.Lemmas.StringNet.VertexAdd
import Canon.Lemmas.StringNet.VertexUnbundle

/-!
# Erasing a vertex: the spaces of coloured graphs on an extended surface

When a vertex of valency two that is no marked point is erased from a cell decomposition of an
extended surface, every 2-cell keeps its boundary value, and the graphs dual to the two
decompositions have their vertices in the same 2-cells, with the same strands from the marked
points. As on a closed surface, bundling the two strands at the erased vertex gives a surjection
of the spaces of coloured graphs, of which unbundling is a section.

## Main definitions and results

* `StringNet.restrictVertices`, `StringNet.extendVertices`: families of vertices along the
  correspondence of the 2-cells.
* `StringNet.extendedEraseVertexNet`: the map that bundles the strands at the erased vertex.
* `StringNet.extendedUnbundleNet`: the map that unbundles the strand across the merged edge.
* `StringNet.surjective_extendedEraseVertexNet`: the first map is surjective.
* `StringNet.extendedMk_addVertex_slide`: morphisms slide along the strands of a graph made
  from a graph dual to the decomposition with the vertex erased.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Vertices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {base' : F' → D'} {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {P Q : F → C}

/-- The vertices in the 2-cells of the decomposition with the vertex erased that vertices in the
2-cells of the old decomposition give. -/
def restrictVertices (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')
    (ψ : ∀ f, discSource (Y f) ⟶ P f) (f' : F') :
    discSource (Y' f') ⟶ P (M.face (ι (base' f'))) :=
  eqToHom (congrArg discSource (hY f')).symm ≫ ψ (M.face (ι (base' f')))

omit [Finite D'] in
/-- Restricting vertices followed by morphisms is following the restricted vertices by them. -/
theorem restrictVertices_comp (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')
    (ψ : ∀ f, discSource (Y f) ⟶ P f) (w : ∀ f, P f ⟶ Q f) (f' : F') :
    restrictVertices hY (fun f => ψ f ≫ w f) f' =
      restrictVertices hY ψ f' ≫ w (M.face (ι (base' f'))) :=
  (Category.assoc _ _ _).symm

variable (h : M.IsVertexErasure M' ι d) (hbase' : ∀ f, M'.face (base' f) = f)

/-- The vertices in the 2-cells of the old decomposition that vertices in the 2-cells of the
decomposition with the vertex erased give. -/
noncomputable def extendVertices (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')
    (φ : ∀ f', discSource (Y' f') ⟶ P (M.face (ι (base' f')))) :
    ∀ f, discSource (Y f) ⟶ P f :=
  Equiv.piCongrLeft (fun f => (discSource (Y f) ⟶ P f)) (firstSideFace h hbase')
    fun f' => eqToHom (congrArg discSource (hY f')) ≫ φ f'

/-- An extended vertex in the 2-cell of a first side of the new decomposition. -/
theorem extendVertices_apply (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')
    (φ : ∀ f', discSource (Y' f') ⟶ P (M.face (ι (base' f')))) (f' : F') :
    extendVertices h hbase' hY φ (M.face (ι (base' f'))) =
      eqToHom (congrArg discSource (hY f')) ≫ φ f' :=
  Equiv.piCongrLeft_apply_apply (fun f => (discSource (Y f) ⟶ P f)) (firstSideFace h hbase')
    _ f'

/-- Restricting extended vertices gives them back. -/
theorem restrictVertices_extendVertices (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')
    (φ : ∀ f', discSource (Y' f') ⟶ P (M.face (ι (base' f')))) :
    restrictVertices hY (extendVertices h hbase' hY φ) = φ := by
  funext f'
  rw [restrictVertices, extendVertices_apply, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

include h hbase' in
/-- Two families of vertices with the same restriction are equal. -/
theorem restrictVertices_injective (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')
    {ψ₁ ψ₂ : ∀ f, discSource (Y f) ⟶ P f}
    (he : restrictVertices hY ψ₁ = restrictVertices hY ψ₂) : ψ₁ = ψ₂ := by
  funext f
  obtain ⟨f', rfl⟩ := (firstSideFace h hbase').surjective f
  exact (cancel_epi (eqToHom (congrArg discSource (hY f')).symm)).1 (congrFun he f')

/-- Extended vertices followed by morphisms are the extensions of the vertices followed by
them. -/
theorem extendVertices_comp (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')
    (φ : ∀ f', discSource (Y' f') ⟶ P (M.face (ι (base' f')))) (w : ∀ f, P f ⟶ Q f) :
    (fun f => extendVertices h hbase' hY φ f ≫ w f) =
      extendVertices h hbase' hY fun f' => φ f' ≫ w (M.face (ι (base' f'))) := by
  refine restrictVertices_injective h hbase' hY (funext fun f' => ?_)
  rw [restrictVertices_comp, restrictVertices_extendVertices, restrictVertices_extendVertices]

end Vertices

section Net

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)
  (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')

/-- The class, on the extended surface of the old decomposition, of extended vertices is additive
in each of the vertices. -/
theorem extendedMk_extendVertices_add {X : E → C}
    {φ φ₁ φ₂ : ∀ f', discSource (Y' f') ⟶ boundaryWord M o base X (M.face (ι (base' f')))}
    (f₀ : F') (hne : ∀ f', f' ≠ f₀ → φ₁ f' = φ f' ∧ φ₂ f' = φ f') (h₀ : φ f₀ = φ₁ f₀ + φ₂ f₀) :
    extendedMk k M o base Y X (extendVertices h hbase' hY φ) =
      extendedMk k M o base Y X (extendVertices h hbase' hY φ₁) +
        extendedMk k M o base Y X (extendVertices h hbase' hY φ₂) := by
  refine extendedMk_add (M.face (ι (base' f₀))) (fun f hf => ?_) ?_
  · obtain ⟨f', rfl⟩ := (firstSideFace h hbase').surjective f
    have hne' : f' ≠ f₀ := fun hc => hf (by rw [hc]; rfl)
    change extendVertices h hbase' hY φ₁ (M.face (ι (base' f'))) =
        extendVertices h hbase' hY φ (M.face (ι (base' f'))) ∧
      extendVertices h hbase' hY φ₂ (M.face (ι (base' f'))) =
        extendVertices h hbase' hY φ (M.face (ι (base' f')))
    rw [extendVertices_apply, extendVertices_apply, extendVertices_apply, (hne f' hne').1,
      (hne f' hne').2]
    exact ⟨rfl, rfl⟩
  · rw [extendVertices_apply, extendVertices_apply, extendVertices_apply, h₀,
      Preadditive.comp_add]

/-- The class, on the extended surface of the old decomposition, of extended vertices is
homogeneous in each of the vertices. -/
theorem extendedMk_extendVertices_smul {X : E → C}
    {φ φ₁ : ∀ f', discSource (Y' f') ⟶ boundaryWord M o base X (M.face (ι (base' f')))}
    (f₀ : F') (c : k) (hne : ∀ f', f' ≠ f₀ → φ₁ f' = φ f') (h₀ : φ f₀ = c • φ₁ f₀) :
    extendedMk k M o base Y X (extendVertices h hbase' hY φ) =
      c • extendedMk k M o base Y X (extendVertices h hbase' hY φ₁) := by
  refine extendedMk_smul (M.face (ι (base' f₀))) c (fun f hf => ?_) ?_
  · obtain ⟨f', rfl⟩ := (firstSideFace h hbase').surjective f
    have hne' : f' ≠ f₀ := fun hc => hf (by rw [hc]; rfl)
    change extendVertices h hbase' hY φ₁ (M.face (ι (base' f'))) =
      extendVertices h hbase' hY φ (M.face (ι (base' f')))
    rw [extendVertices_apply, extendVertices_apply, hne f' hne']
  · rw [extendVertices_apply, extendVertices_apply, h₀, Linear.comp_smul]

/-- The map of the spaces of coloured graphs on extended surfaces that bundles the two strands
at an erased vertex. -/
noncomputable def extendedEraseVertexNet :
    extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M' o' base' Y' :=
  extendedLift
    (fun X ψ => extendedMk k M' o' base' Y' (eraseVertexColour M ι d o' X)
      fun f' => restrictVertices hY ψ f' ≫ (wordIso h ho hbase X f').hom)
    (fun X ψ ψ₁ ψ₂ f hne h₀ => by
      obtain ⟨f₀, rfl⟩ := (firstSideFace h hbase').surjective f
      refine extendedMk_add f₀ (fun f' hf => ?_) ?_
      · have hne' := hne (firstSideFace h hbase' f')
          fun hc => hf ((firstSideFace h hbase').injective hc)
        simp only [restrictVertices]
        exact ⟨congrArg (fun m => (eqToHom _ ≫ m) ≫ _) hne'.1,
          congrArg (fun m => (eqToHom _ ≫ m) ≫ _) hne'.2⟩
      · change ψ (M.face (ι (base' f₀))) =
          ψ₁ (M.face (ι (base' f₀))) + ψ₂ (M.face (ι (base' f₀))) at h₀
        simp only [restrictVertices, h₀, Preadditive.comp_add, Preadditive.add_comp])
    (fun X ψ ψ₁ f c hne h₀ => by
      obtain ⟨f₀, rfl⟩ := (firstSideFace h hbase').surjective f
      refine extendedMk_smul f₀ c (fun f' hf => ?_) ?_
      · have hne' := hne (firstSideFace h hbase' f')
          fun hc => hf ((firstSideFace h hbase').injective hc)
        simp only [restrictVertices]
        exact congrArg (fun m => (eqToHom _ ≫ m) ≫ _) hne'
      · change ψ (M.face (ι (base' f₀))) = c • ψ₁ (M.face (ι (base' f₀))) at h₀
        simp only [restrictVertices, h₀, Linear.comp_smul, Linear.smul_comp])
    (fun X X₂ g ψ => by
      have key := extendedMk_slide (k := k) (M := M') (o := o') (base := base') (Y := Y')
        (eraseVertexHom M ι d o' g)
        (fun f' => restrictVertices hY ψ f' ≫ (mixedWordIso X X₂ h ho hbase f').hom)
      simp only [Category.assoc, ← listMap_toSource_comp_wordIso,
        ← listMap_toTarget_comp_wordIso] at key
      simp only [restrictVertices_comp, Category.assoc]
      exact key)

/-- The value of `StringNet.extendedEraseVertexNet` on the class of a coloured graph. -/
theorem extendedEraseVertexNet_mk (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedEraseVertexNet k h ho hbase hbase' hY (extendedMk k M o base Y X ψ) =
      extendedMk k M' o' base' Y' (eraseVertexColour M ι d o' X)
        fun f' => restrictVertices hY ψ f' ≫ (wordIso h ho hbase X f').hom :=
  extendedLift_mk _ _ _ _ X ψ

/-- **Moving morphisms along the strands of a graph on an extended surface made from a graph
with a vertex erased**, as `StringNet.mk_addVertex_slide` on a closed surface. -/
theorem extendedMk_addVertex_slide {X X₂ : E → C} {W W₂ : E' → C}
    (g : ∀ e, X e ⟶ X₂ e) (g' : ∀ e, W e ⟶ W₂ e)
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e)
    (γ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e)
    (β₂ : ∀ e, W₂ e ⟶ eraseVertexColour M ι d o' X₂ e)
    (γ₂ : ∀ e, eraseVertexColour M ι d o' X₂ e ⟶ W₂ e)
    (h1 : ∀ e, β e ≫ eraseVertexHom M ι d o' g e = g' e ≫ β₂ e)
    (h2 : ∀ e, γ e ≫ g' e = eraseVertexHom M ι d o' g e ≫ γ₂ e)
    (ψ' : ∀ f', discSource (Y' f') ⟶
      listObj (fun x => mixed (o'.1 x) (W (M'.edge x)) (W₂ (M'.edge x))) (walk M' (base' f'))) :
    extendedMk k M o base Y X (extendVertices h hbase' hY fun f' =>
        (ψ' f' ≫ listMap (fun x => toSource (o'.1 x) (g' (M'.edge x))) (walk M' (base' f'))) ≫
          listMap (fun x => signedMap (o'.1 x) (β (M'.edge x)) (γ (M'.edge x)))
            (walk M' (base' f')) ≫ (wordIso h ho hbase X f').inv) =
      extendedMk k M o base Y X₂ (extendVertices h hbase' hY fun f' =>
        (ψ' f' ≫ listMap (fun x => toTarget (o'.1 x) (g' (M'.edge x))) (walk M' (base' f'))) ≫
          listMap (fun x => signedMap (o'.1 x) (β₂ (M'.edge x)) (γ₂ (M'.edge x)))
            (walk M' (base' f')) ≫ (wordIso h ho hbase X₂ f').inv) := by
  have hS : ∀ f', (mixedWordIso X X₂ h ho hbase f').inv ≫
      listMap (fun y => toSource (o.1 y) (g (M.edge y)))
        (walk M (base (M.face (ι (base' f'))))) =
      listMap (fun x => toSource (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
        (walk M' (base' f')) ≫ (wordIso h ho hbase X f').inv := fun f' => by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, listMap_toSource_comp_wordIso]
  have hT : ∀ f', (mixedWordIso X X₂ h ho hbase f').inv ≫
      listMap (fun y => toTarget (o.1 y) (g (M.edge y)))
        (walk M (base (M.face (ι (base' f'))))) =
      listMap (fun x => toTarget (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
        (walk M' (base' f')) ≫ (wordIso h ho hbase X₂ f').inv := fun f' => by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, listMap_toTarget_comp_wordIso]
  have key := extendedMk_slide (k := k) (M := M) (o := o) (base := base) (Y := Y) g
    (extendVertices h hbase' hY fun f' =>
      ψ' f' ≫ listMap (fun x => mixedMap (o'.1 x) (β (M'.edge x)) (γ₂ (M'.edge x)))
        (walk M' (base' f')) ≫ (mixedWordIso X X₂ h ho hbase f').inv)
  rw [extendVertices_comp h hbase' hY _ fun f =>
      listMap (fun y => toSource (o.1 y) (g (M.edge y))) (walk M (base f)),
    extendVertices_comp h hbase' hY _ fun f =>
      listMap (fun y => toTarget (o.1 y) (g (M.edge y))) (walk M (base f))] at key
  simp only [Category.assoc, hS, hT] at key
  simp only [← Category.assoc (listMap _ _) (listMap _ _), ← listMap_comp,
    mixedMap_comp_toSource_eq _ _ (γ _) (γ₂ _) (g' _) _ (h2 _),
    mixedMap_comp_toTarget_eq _ (β _) (β₂ _) _ (g' _) _ (h1 _)] at key
  simp only [Category.assoc, ← Category.assoc (listMap _ _) (listMap _ _), ← listMap_comp]
  exact key

/-- The vertices, on the extended surface of the old decomposition, of the unbundled graph. -/
noncomputable def extendedUnbundleVertex (X : E' → C)
    (ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' X f') :
    ∀ f, discSource (Y f) ⟶ boundaryWord M o base (unbundleColour h o' X) f :=
  extendVertices h hbase' hY fun f' =>
    ψ f' ≫ listMap (fun x => signedMap (o'.1 x) (unbundleIso h o' X (M'.edge x)).inv
        (unbundleIso h o' X (M'.edge x)).hom) (walk M' (base' f')) ≫
      (wordIso h ho hbase (unbundleColour h o' X) f').inv

/-- The map of the spaces of coloured graphs on extended surfaces that unbundles the strand
across the merged edge. -/
noncomputable def extendedUnbundleNet :
    extendedSpace k C M' o' base' Y' →ₗ[k] extendedSpace k C M o base Y :=
  extendedLift
    (fun X ψ => extendedMk k M o base Y (unbundleColour h o' X)
      (extendedUnbundleVertex h ho hbase hbase' hY X ψ))
    (fun X ψ ψ₁ ψ₂ f hne h₀ => extendedMk_extendVertices_add k h hbase' hY f
      (fun f' hf => by rw [(hne f' hf).1, (hne f' hf).2]; exact ⟨rfl, rfl⟩)
      (by rw [h₀, Preadditive.add_comp]))
    (fun X ψ ψ₁ f c hne h₀ => extendedMk_extendVertices_smul k h hbase' hY f c
      (fun f' hf => by rw [hne f' hf]) (by rw [h₀, Linear.smul_comp]))
    (fun X X₂ g ψ => extendedMk_addVertex_slide k h ho hbase hbase' hY (unbundleHom h o' g) g
      (fun e => (unbundleIso h o' X e).inv) (fun e => (unbundleIso h o' X e).hom)
      (fun e => (unbundleIso h o' X₂ e).inv) (fun e => (unbundleIso h o' X₂ e).hom)
      (fun e => unbundleIso_inv_naturality h o' g e)
      (fun e => unbundleIso_hom_naturality h o' g e) ψ)

/-- The value of `StringNet.extendedUnbundleNet` on the class of a coloured graph. -/
theorem extendedUnbundleNet_mk (X : E' → C)
    (ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' X f') :
    extendedUnbundleNet k h ho hbase hbase' hY (extendedMk k M' o' base' Y' X ψ) =
      extendedMk k M o base Y (unbundleColour h o' X)
        (extendedUnbundleVertex h ho hbase hbase' hY X ψ) :=
  extendedLift_mk _ _ _ _ X ψ

/-- Bundling undoes unbundling. -/
theorem extendedEraseVertexNet_comp_extendedUnbundleNet :
    extendedEraseVertexNet k h ho hbase hbase' hY ∘ₗ
        extendedUnbundleNet k (Y := Y) (Y' := Y') h ho hbase hbase' hY = LinearMap.id := by
  refine extendedHom_ext fun X ψ => ?_
  rw [LinearMap.comp_apply, extendedUnbundleNet_mk, extendedEraseVertexNet_mk,
    LinearMap.id_apply]
  simp only [extendedUnbundleVertex, restrictVertices_extendVertices, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [extendedMk_comp_signedMap k o' base' Y' (fun e => (unbundleIso h o' X e).inv)
    (fun e => (unbundleIso h o' X e).hom) ψ]
  refine congrArg (extendedMk k M' o' base' Y' X) (funext fun f' => ?_)
  simp only [Iso.inv_hom_id, signedMap_id, listMap_id, Category.comp_id]

/-- **Bundling the strands at an erased vertex is surjective.** -/
theorem surjective_extendedEraseVertexNet :
    Function.Surjective (extendedEraseVertexNet k (C := C) h ho hbase hbase' hY) :=
  fun x => ⟨extendedUnbundleNet k h ho hbase hbase' hY x,
    LinearMap.congr_fun (extendedEraseVertexNet_comp_extendedUnbundleNet k h ho hbase hbase' hY) x⟩

end Net

end StringNet
