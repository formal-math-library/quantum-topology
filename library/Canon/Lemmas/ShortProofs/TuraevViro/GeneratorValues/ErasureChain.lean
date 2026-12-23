/-
Chains of erasures of vertices of valency two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeVertex
import Canon.Lemmas.CombinatorialMap.VertexErasureWalk
import Canon.Lemmas.StringNet.ExtendedVertexNet

/-!
# Chains of vertex erasures

Vertices of valency two erased one after another give an injection of darts and a map of coloured
graphs, the composite of the bundlings.  The injection keeps the rotation, the vertices and the
cells, the boundary walks below are the walks above without the erased darts, and the map
restricts to an injection of the fixed graphs.

## Main definitions

* `VertexChain`: the chains, with the composite injection, the list of erased vertices and the
  composite map.

## Main results

* `VertexChain.map_walk`: the walks.
* `VertexChain.injOn_fixedNets`: fixed graphs with the same image are equal.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

section Walk

variable {ι : D' → D} {d : D}

open Classical in
/-- The boundary walk below is the walk above without the erased darts. -/
theorem map_walk_eq_filter (h : M.IsVertexErasure M' ι d) (x : D') :
    (walk M' x).map ι = (walk M (ι x)).filter fun y => decide (y ∈ Set.range ι) := by
  rw [walk_eq_flatMap_sides h, List.filter_flatMap]
  refine (List.flatMap_pure_eq_map _ _).symm.trans (List.flatMap_congr fun y _ => ?_)
  cases hy : isMerged M ι d y with
  | false => simp [sides]
  | true =>
    have := h.faceStep_notMem_range y ((isMerged_eq_true_iff y).1 hy)
    simp only [sides, List.filter_cons, List.filter_nil, Set.mem_range_self, decide_true, if_true,
      decide_eq_true_eq, this, if_false]
    rfl

end Walk

variable (k : Type w) [Field k]

section Chain

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- `VertexChain k M o base Z M' o' base' Z' ι l T` says that `M'` is made from `M` by erasing
the vertices of valency two at the darts in `l`, one after another from the first, that `ι` is
the composite injection of the darts and `T` the composite of the bundlings, for compatible
orientations, first sides and colours. -/
inductive VertexChain : ∀ {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : Orientation M) (base : F → D) (Z : F → Option (Center C)) {D' V' E' F' : Type t}
    [Finite D'] (M' : CombinatorialMapB D' V' E' F') (o' : Orientation M') (base' : F' → D')
    (Z' : F' → Option (Center C)) (_ : D' → D) (_ : List D),
      (extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z') → Prop
  /-- Nothing is erased. -/
  | refl {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
      (base : F → D) (Z : F → Option (Center C)) :
      VertexChain M o base Z M o base Z id [] LinearMap.id
  /-- A vertex is erased, then the others. -/
  | step {D V E F D₁ V₁ E₁ F₁ D' V' E' F' : Type t} [Finite D] [Finite D₁] [Finite D']
      {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
      {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M} {o₁ : Orientation M₁}
      {o' : Orientation M'} {base : F → D} {base₁ : F₁ → D₁} {base' : F' → D'}
      {Z : F → Option (Center C)} {Z₁ : F₁ → Option (Center C)} {Z' : F' → Option (Center C)}
      {κ : D₁ → D} {v : D} {ι : D' → D₁} {l : List D₁}
      {T : extendedSpace k C M₁ o₁ base₁ Z₁ →ₗ[k] extendedSpace k C M' o' base' Z'}
      (h : M.IsVertexErasure M₁ κ v) (ho : ∀ x, o₁.1 x = o.1 (κ x))
      (hbase : ∀ f, base (M.face (κ (base₁ f))) = κ (base₁ f))
      (hbase₁ : ∀ f, M₁.face (base₁ f) = f) (hY : ∀ f, Z (M.face (κ (base₁ f))) = Z₁ f)
      (P : VertexChain M₁ o₁ base₁ Z₁ M' o' base' Z' ι l T) :
      VertexChain M o base Z M' o' base' Z' (κ ∘ ι) (v :: l.map κ)
        (T ∘ₗ extendedEraseVertexNet k h ho hbase hbase₁ hY)

namespace VertexChain

variable {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
  (P : VertexChain k M o base Z M' o' base' Z' ι l T)

include P

/-- The composite injection of the darts. -/
theorem injective : Function.Injective ι := by
  induction P with
  | refl => exact fun _ _ e => e
  | step h _ _ _ _ _ ih => exact h.injective.comp ih

/-- The signs are those above. -/
theorem orientation_eq (x : D') : o'.1 x = o.1 (ι x) := by
  induction P with
  | refl => rfl
  | step _ ho _ _ _ _ ih => exact (ih x).trans (ho _)

/-- The rotation is that above. -/
theorem rot_apply (x : D') : ι (M'.rot x) = M.rot (ι x) := by
  induction P with
  | refl => rfl
  | step h _ _ _ _ _ ih =>
    exact (congrArg _ (ih x)).trans (h.rot_apply _)

/-- The vertices are those above. -/
theorem vert_eq_iff (x y : D') : M'.vert x = M'.vert y ↔ M.vert (ι x) = M.vert (ι y) := by
  induction P with
  | refl => rfl
  | step h _ _ _ _ _ ih => exact (ih x y).trans (h.vert_eq_iff _ _)

/-- The cells are those above. -/
theorem face_eq_iff (x y : D') : M'.face x = M'.face y ↔ M.face (ι x) = M.face (ι y) := by
  induction P with
  | refl => rfl
  | step h _ _ _ _ _ ih => exact (ih x y).trans (h.face_eq_iff _ _)

/-- The first sides are sides of their cells. -/
theorem face_base' (hb : ∀ f, M.face (base f) = f) (f : F') : M'.face (base' f) = f := by
  induction P with
  | refl => exact hb f
  | step _ _ _ hbase₁ _ _ ih => exact ih hbase₁ f

/-- The first sides are those above. -/
theorem base_eq (hb : ∀ f, M.face (base f) = f) (f : F') :
    base (M.face (ι (base' f))) = ι (base' f) := by
  induction P with
  | refl => exact congrArg _ (hb f)
  | step h ho' hbase hbase₁ hY P' ih =>
    rw [Function.comp_apply, ← ih hbase₁ f]
    exact hbase _

/-- The colours are those above. -/
theorem colour_eq (hb : ∀ f, M.face (base f) = f) (f : F') :
    Z (M.face (ι (base' f))) = Z' f := by
  induction P with
  | refl => exact congrArg _ (hb f)
  | step h _ _ hbase₁ hY _ ih =>
    rw [← ih hbase₁ f, ← hY, (h.face_eq_iff _ _).1 (hbase₁ _)]
    rfl

/-- An edge with both darts kept is the edge above. -/
theorem flip_apply_of_mem {x : D'} (hx : M.flip (ι x) ∈ Set.range ι) :
    ι (M'.flip x) = M.flip (ι x) := by
  induction P with
  | refl => rfl
  | step h _ _ _ _ _ ih =>
    obtain ⟨z, hz⟩ := hx
    simp only [Function.comp_apply] at hz ⊢
    have hκ := h.flip_apply _
      (fun e => h.ne_left _ (by rw [hz, e]; exact CombinatorialMapB.flip_flip _ _))
      (fun e => h.ne_right _ (by rw [hz, e]; exact CombinatorialMapB.flip_flip _ _))
    exact (congrArg _ (ih ⟨z, h.injective (hz.trans hκ.symm)⟩)).trans hκ

/-- The darts kept are those at no erased vertex. -/
theorem mem_range_iff (x : D) : x ∈ Set.range ι ↔ ∀ v ∈ l, x ≠ v ∧ x ≠ M.rot v := by
  induction P with
  | refl => simp
  | step h _ _ _ _ _ ih =>
    simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Set.range_comp, Set.mem_image, ih]
    refine ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨⟨h.ne_left y, h.ne_right y⟩, fun u hu => ⟨fun e' =>
      (hy u hu).1 (h.injective e'), fun e' => (hy u hu).2 (h.injective
        (e'.trans (h.rot_apply u).symm))⟩⟩, fun ⟨hx, hl⟩ => ?_⟩
    obtain ⟨y, rfl⟩ := h.exists_eq hx.1 hx.2
    exact ⟨y, fun u hu => ⟨fun e => (hl u hu).1 (congrArg _ e), fun e => (hl u hu).2
      ((congrArg _ e).trans (h.rot_apply u))⟩, rfl⟩

open Classical in
/-- **The walks below are the walks above without the erased darts.** -/
theorem map_walk (x : D') :
    (walk M' x).map ι = (walk M (ι x)).filter fun y => decide (y ∈ Set.range ι) := by
  induction P with
  | refl => simp
  | step h ho' hbase hbase₁ hY P' ih =>
    rename_i κ v ι l T
    rw [← List.map_map, ih, Function.comp_apply]
    have hp : (fun y => decide (y ∈ Set.range ι)) =
        (fun y => decide (y ∈ Set.range (κ ∘ ι))) ∘ κ := funext fun y => by
      simp only [Function.comp_apply, Set.range_comp, h.injective.mem_set_image]
    rw [hp, ← List.filter_map, map_walk_eq_filter h, List.filter_filter]
    refine List.filter_congr fun y _ => ?_
    by_cases hy : y ∈ Set.range (κ ∘ ι)
    · simp [hy, Set.range_comp_subset_range ι κ hy]
    · simp [hy]

end VertexChain

end Chain

section Fixed

variable [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
  (P : VertexChain k M o base Z M' o' base' Z' ι l T)
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)

include P hdim in
/-- **A chain carries fixed graphs to fixed graphs, without identifying two of them.** -/
theorem VertexChain.injOn_fixedNets :
    Set.MapsTo T (fixedNets k M o base Z) (fixedNets k M' o' base' Z') ∧
      Set.InjOn T (fixedNets k M o base Z) := by
  induction P with
  | refl => exact ⟨fun _ hx => hx, fun _ _ _ _ e => e⟩
  | step h ho hbase hbase₁ hY _ ih =>
    obtain rfl := (funext hY).symm
    obtain ⟨E, hE, -⟩ := exists_eraseVertex_fixedNets k h ho hbase hbase₁ hdim
      (face_base_of_compatible h hbase hbase₁)
    refine ⟨fun x hx => ih.1 (extendedEraseVertexNet_mem_fixedNets (k := k) h ho hbase _ hdim
      hbase₁ hx), fun x hx y hy e => ?_⟩
    have hx' := extendedEraseVertexNet_mem_fixedNets (k := k) h ho hbase (fun _ => rfl) hdim
      hbase₁ hx
    have hy' := extendedEraseVertexNet_mem_fixedNets (k := k) h ho hbase (fun _ => rfl) hdim
      hbase₁ hy
    have := ih.2 hx' hy' e
    rw [← hE _ ⟨x, hx⟩, ← hE _ ⟨y, hy⟩] at this
    exact congrArg Subtype.val ((E _).injective (Subtype.ext this))

end Fixed

end ShortProofs.TuraevViroExtended
