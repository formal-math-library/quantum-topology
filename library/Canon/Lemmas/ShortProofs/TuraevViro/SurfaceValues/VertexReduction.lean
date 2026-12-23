/-
The fixed graphs under the erasure of a vertex of valency two, naturally in the boundary values.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.FixedNets
import Canon.Lemmas.StringNet.ExtendedFunctorial

/-!
# Erasing a vertex of valency two, naturally in the colours of the discs

Bundling the two strands at an erased vertex commutes with composing the vertices of a coloured
graph with morphisms of boundary values.  So the isomorphism of fixed graphs that it gives is
natural in the colours of the discs, and a disc whose boundary is a polygon may be replaced by one
with fewer corners without changing the values of a surface as functors of its colours.

## Main results

* `ShortProofs.TuraevViroExtended.extendedPrecomp_comp_extendedLoops`: morphisms of boundary
  values commute with the loops around the vertices.
* `ShortProofs.TuraevViroExtended.extendedPrecomp_mem_fixedNets`: they carry fixed graphs to
  fixed graphs.
* `ShortProofs.TuraevViroExtended.extendedEraseVertexNet_comp_extendedPrecomp`: naturality.
* `ShortProofs.TuraevViroExtended.exists_eraseVertex_fixedNets`: the isomorphism.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Precomp

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D} {Y Y' : F → Option (Center C)}
  {g : ∀ f, discSource (Y' f) ⟶ discSource (Y f)}

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- Morphisms of boundary values commute with the loops around the vertices. -/
theorem extendedPrecomp_comp_extendedLoops (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f)) (a : V → C) :
    extendedPrecomp (o := o) (base := base) g ∘ₗ extendedLoops k M o base Y a =
      extendedLoops k M o base Y' a ∘ₗ extendedPrecomp g := by
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, extendedLoops_mk, extendedPrecomp_mk, extendedCornerVertex]
  refine congrArg _ (funext fun f => ?_)
  rw [← Category.assoc, comp_discCornerDress o base _ _ X f (hg f)]

omit [IsAlgClosed k] [IsSpherical C] in
/-- Morphisms of boundary values carry fixed graphs to fixed graphs. -/
theorem extendedPrecomp_mem_fixedNets (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f))
    {x : extendedSpace k C M o base Y} (hx : x ∈ fixedNets k M o base Y) :
    extendedPrecomp g x ∈ fixedNets k M o base Y' := by
  refine (mem_fixedNets k M o base Y').2 fun p => ?_
  have h := comp_extendedPlaquette_eq_extendedPlaquette_comp k
    (extendedPrecomp (k := k) (o := o) (base := base) g) p p
    fun X => extendedPrecomp_comp_extendedLoops k hg (loopAt p X)
  exact (LinearMap.congr_fun h x).symm.trans
    (congrArg _ ((mem_fixedNets k M o base Y).1 hx p))

end Precomp

section Erase

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **Bundling the strands at an erased vertex is natural in the boundary values.** -/
theorem extendedEraseVertexNet_comp_extendedPrecomp {Y₁ Y₂ : F → Option (Center C)}
    (g : ∀ f, discSource (Y₂ f) ⟶ discSource (Y₁ f)) :
    extendedEraseVertexNet k (Y' := fun f' => Y₂ (M.face (ι (base' f')))) h ho hbase hbase'
          (fun _ => rfl) ∘ₗ extendedPrecomp g =
      extendedPrecomp (fun f' => g (M.face (ι (base' f')))) ∘ₗ
        extendedEraseVertexNet k (Y := Y₁) (Y' := fun f' => Y₁ (M.face (ι (base' f')))) h ho hbase
          hbase' fun _ => rfl := by
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, extendedEraseVertexNet_mk, extendedPrecomp_mk]
  refine congrArg _ (funext fun f' => ?_)
  simp only [restrictVertices, eqToHom_refl, Category.id_comp, Category.assoc]

/-- **The fixed graphs with a vertex of valency two erased.**  When the dimension of the category
is not zero, bundling restricts to isomorphisms of the fixed graphs, one for all boundary values
of the 2-cells, natural in these values. -/
theorem exists_eraseVertex_fixedNets
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hb : ∀ f, M.face (base f) = f) :
    ∃ T : ∀ Y : F → Option (Center C), fixedNets k M o base Y ≃ₗ[k]
        fixedNets k M' o' base' fun f' => Y (M.face (ι (base' f'))),
      (∀ Y x, (T Y x : extendedSpace k C M' o' base' fun f' => Y (M.face (ι (base' f')))) =
        extendedEraseVertexNet k h ho hbase hbase' (fun _ => rfl) x.1) ∧
      ∀ (Y₁ Y₂ : F → Option (Center C)) (g : ∀ f, discSource (Y₂ f) ⟶ discSource (Y₁ f))
        (hg : ∀ f, IsDiscHom (Y₂ f) (Y₁ f) (g f)) (x : fixedNets k M o base Y₁),
        (T Y₂ ⟨extendedPrecomp g x.1, extendedPrecomp_mem_fixedNets k hg x.2⟩).1 =
          extendedPrecomp (fun f' => g (M.face (ι (base' f')))) (T Y₁ x).1 := by
  have hj : ∀ p, p = M.vert d ∨ ∃ p', h.vertMap p' = p := fun p => by
    by_cases hp : p = M.vert d
    · exact Or.inl hp
    · exact Or.inr ((h.range_vertMap ▸ hp : p ∈ Set.range h.vertMap))
  have hbij := fun Y : F → Option (Center C) =>
    bijOn_fixedNets_of_surjective k hdim hb
      (extendedEraseVertexNet k (Y := Y) (Y' := fun f' => Y (M.face (ι (base' f')))) h ho hbase
        hbase' fun _ => rfl)
      (surjective_extendedEraseVertexNet k h ho hbase hbase' _) h.vertMap (M.vert d) hj
      (extendedEraseVertexNet_comp_extendedLoops_loopAt_vertMap k h ho hbase hbase' _)
      (extendedEraseVertexNet_comp_extendedLoops_loopAt_vert k h ho hbase hbase' _
        IsFusion.unit_end)
      (ker_extendedEraseVertexNet_le_ker_extendedPlaquette k h ho hbase hbase' _)
  let T := fun Y => LinearEquiv.ofBijective
    ((extendedEraseVertexNet k (Y := Y) (Y' := fun f' => Y (M.face (ι (base' f')))) h ho hbase
      hbase' fun _ => rfl).restrict (hbij Y).mapsTo)
    ⟨fun a b he => Subtype.ext ((hbij Y).injOn a.2 b.2 (congrArg Subtype.val he)),
      fun y => ((hbij Y).surjOn y.2).elim fun x hx => ⟨⟨x, hx.1⟩, Subtype.ext hx.2⟩⟩
  refine ⟨T, fun Y x => rfl, fun Y₁ Y₂ g hg x => ?_⟩
  exact LinearMap.congr_fun (extendedEraseVertexNet_comp_extendedPrecomp k h ho hbase hbase' g) x.1

end Erase

end ShortProofs.TuraevViroExtended
