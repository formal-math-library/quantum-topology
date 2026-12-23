/-
The spaces of extended surfaces as fixed coloured graphs, under the moves of cell decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.EdgeErasure
import Canon.Lemmas.StringNet.ExtendedMoveClosed
import Canon.Lemmas.StringNet.ExtendedReorient

/-!
# The space of an extended surface under the moves

When the dimension of the category is not zero, the range of the cylinder operator of an extended
surface is the space of coloured graphs fixed by every operator `B_p`, in every characteristic.
This space does not change when the edges are reoriented, when ordinary 2-cells get other first
sides, when an edge between ordinary 2-cells is erased or when a vertex of valency two is erased.

## Main results

* `ShortProofs.TuraevViroExtended.fixedNets`: the fixed coloured graphs.
* `ShortProofs.TuraevViroExtended.nonempty_range_equiv_fixedNets`: they are the range of the
  cylinder operator.
* `ShortProofs.TuraevViroExtended.nonempty_fixedNets_equiv_reorient`,
  `nonempty_fixedNets_equiv_rebase`,
  `nonempty_fixedNets_equiv_eraseEdge`, `nonempty_fixedNets_equiv_eraseVertex`: the moves.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TuraevViro.Excision

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Space

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- The coloured graphs of an extended surface fixed by the operator `B_p` of every vertex. -/
def fixedNets : Submodule k (extendedSpace k C M o base Y) :=
  ⨅ p, LinearMap.ker (extendedPlaquette k (C := C) M o base Y p - 1)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- A coloured graph is fixed when every `B_p` fixes it. -/
theorem mem_fixedNets {x : extendedSpace k C M o base Y} :
    x ∈ fixedNets k M o base Y ↔ ∀ p, extendedPlaquette k (C := C) M o base Y p x = x := by
  simp [fixedNets, sub_eq_zero]

/-- **The space of an extended surface is the space of fixed graphs** for the left duals of the
colours, in every characteristic. -/
theorem nonempty_range_equiv_fixedNets (base : {b : F → D // ∀ f, M.face (b f) = f})
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Nonempty (LinearMap.range (TuraevViro.cylinderOperator k M o base Y r) ≃ₗ[k]
      fixedNets k M o base.1 (leftDualColours Y)) := by
  classical
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  let W := leftDualColours Y
  let e := (dualColourEquiv k M o base Y).trans (graphMapEquiv k M o base W r)
  have hA : e.toLinearMap ∘ₗ TuraevViro.cylinderOperator k M o base Y r =
      Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base.1 W)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base.1 W p q) ∘ₗ e.toLinearMap := by
    rw [noncommProd_plaquettes k M o base.1 W hdim]
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun (dualColourEquiv_comp_cylinder k M o base Y r) x
    have h2 := LinearMap.congr_fun (weightedMap_comp_cylinder k M o base W r)
      (dualColourEquiv k M o base Y x)
    have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, LinearEquiv.trans_apply,
      graphMapEquiv_apply] at h1 h2 ⊢
    rw [h1, h2]
    simp [finsum_eq_sum_of_fintype]
  refine ⟨(e.submoduleMap _).trans (LinearEquiv.ofEq _ _ ?_)⟩
  rw [← LinearMap.range_comp, hA, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  exact range_noncommProd (extendedPlaquette k (C := C) M o base.1 W)
    (isIdempotentElem_plaquettes k M o base.1 W hdim base.2)
    fun p q _ => commute_extendedPlaquette k M o base.1 W p q

end Space

section Transfer

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}

omit [IsAlgClosed k] [IsSpherical C] in
/-- An isomorphism of coloured graphs that carries loops to loops carries the fixed graphs onto
the fixed graphs. -/
theorem map_fixedNets_of_equiv
    (τ : extendedSpace k C M o base Y ≃ₗ[k] extendedSpace k C M' o' base' Y')
    (e : V' ≃ V) (h : ∀ (p : V') (X : C),
      τ.toLinearMap ∘ₗ extendedLoops k M o base Y (loopAt (e p) X) =
        extendedLoops k M' o' base' Y' (loopAt p X) ∘ₗ τ.toLinearMap) :
    (fixedNets k M o base Y).map τ.toLinearMap = fixedNets k M' o' base' Y' := by
  have hB : ∀ (p : V') x, τ (extendedPlaquette k M o base Y (e p) x) =
      extendedPlaquette k M' o' base' Y' p (τ x) := fun p x =>
    LinearMap.congr_fun
      (comp_extendedPlaquette_eq_extendedPlaquette_comp k τ.toLinearMap (e p) p (h p)) x
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_fixedNets k M' o' base' Y').2 fun p =>
      (hB p x).symm.trans (congrArg τ ((mem_fixedNets k M o base Y).1 hx (e p)))
  · refine ⟨τ.symm y, (mem_fixedNets k M o base Y).2 fun q => ?_, τ.apply_symm_apply y⟩
    obtain ⟨p, rfl⟩ := e.surjective q
    apply τ.injective
    rw [hB, τ.apply_symm_apply]
    exact (mem_fixedNets k M' o' base' Y').1 hy p

omit [IsAlgClosed k] [IsSpherical C] in
/-- Such an isomorphism gives an isomorphism of fixed graphs. -/
theorem nonempty_fixedNets_equiv_of_equiv
    (τ : extendedSpace k C M o base Y ≃ₗ[k] extendedSpace k C M' o' base' Y')
    (e : V' ≃ V) (h : ∀ (p : V') (X : C),
      τ.toLinearMap ∘ₗ extendedLoops k M o base Y (loopAt (e p) X) =
        extendedLoops k M' o' base' Y' (loopAt p X) ∘ₗ τ.toLinearMap) :
    Nonempty (fixedNets k M o base Y ≃ₗ[k] fixedNets k M' o' base' Y') :=
  ⟨(τ.submoduleMap _).trans (LinearEquiv.ofEq _ _ (map_fixedNets_of_equiv k τ e h))⟩

/-- A surjection of coloured graphs that carries loops to loops, removes the loops around one
further vertex and has a kernel killed by its operator restricts to a bijection of fixed graphs. -/
theorem bijOn_fixedNets_of_surjective
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hbase : ∀ f, M.face (base f) = f)
    (τ : extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M' o' base' Y')
    (hsurj : Function.Surjective τ) (j : V' → V) (v : V)
    (hj : ∀ p, p = v ∨ ∃ p', j p' = p)
    (h : ∀ (p' : V') (X : C), τ ∘ₗ extendedLoops k M o base Y (loopAt (j p') X) =
      extendedLoops k M' o' base' Y' (loopAt p' X) ∘ₗ τ)
    (hv : ∀ X : C, τ ∘ₗ extendedLoops k M o base Y (loopAt v X) =
      PivotalCategoryB.scalarDim k X • τ)
    (hker : LinearMap.ker τ ≤ LinearMap.ker (extendedPlaquette k M o base Y v)) :
    Set.BijOn τ (fixedNets k M o base Y) (fixedNets k M' o' base' Y') := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hB : ∀ (p : V') x, τ (extendedPlaquette k M o base Y (j p) x) =
      extendedPlaquette k M' o' base' Y' p (τ x) := fun p x =>
    LinearMap.congr_fun (comp_extendedPlaquette_eq_extendedPlaquette_comp k τ (j p) p (h p)) x
  have hBv : ∀ x, τ (extendedPlaquette k M o base Y v x) = τ x := fun x => by
    have hD := hdim
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hD
    have hx : ∀ X : C, τ (extendedLoops k M o base Y (loopAt v X) x) =
        PivotalCategoryB.scalarDim k X • τ x := fun X => LinearMap.congr_fun (hv X) x
    unfold extendedPlaquette
    simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum, hx, smul_smul, ← Finset.sum_smul, ← sq]
    rw [inv_mul_cancel₀ hD, one_smul]
  have hfix : ∀ x, x ∈ fixedNets k M o base Y →
      τ x ∈ fixedNets k M' o' base' Y' := fun x hx =>
    (mem_fixedNets k M' o' base' Y').2 fun p =>
      (hB p x).symm.trans (congrArg τ ((mem_fixedNets k M o base Y).1 hx (j p)))
  refine ⟨hfix, fun x hx x' hx' hτ => sub_eq_zero.1 ?_, ?_⟩
  · exact ((mem_fixedNets k M o base Y).1 (Submodule.sub_mem _ hx hx') v).symm.trans
      (hker ((map_sub τ x x').trans (sub_eq_zero.2 hτ)))
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    have hcomm : ((Finset.univ : Finset V) : Set V).Pairwise fun p q => Commute
        (extendedPlaquette k (C := C) M o base Y p) (extendedPlaquette k M o base Y q) :=
      fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q
    let P := Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y) hcomm
    have hP : P x ∈ fixedNets k M o base Y :=
      (range_noncommProd (extendedPlaquette k (C := C) M o base Y)
        (isIdempotentElem_plaquettes k M o base Y hdim hbase)
        fun p q _ => commute_extendedPlaquette k M o base Y p q).le ⟨x, rfl⟩
    refine ⟨P x, hP, ?_⟩
    refine Finset.noncommProd_induction _ _ hcomm
      (fun g => ∀ z, τ z = τ x → τ (g z) = τ x) (fun g g' hg hg' z hz => hg _ (hg' z hz))
      (fun z hz => hz) (fun p _ z hz => ?_) x rfl
    rcases hj p with rfl | ⟨p', rfl⟩
    · exact (hBv z).trans hz
    · rw [hB, hz]
      exact (mem_fixedNets k M' o' base' Y').1 hy p'

/-- Such a surjection gives an isomorphism of fixed graphs. -/
theorem nonempty_fixedNets_equiv_of_surjective
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hbase : ∀ f, M.face (base f) = f)
    (τ : extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M' o' base' Y')
    (hsurj : Function.Surjective τ) (j : V' → V) (v : V)
    (hj : ∀ p, p = v ∨ ∃ p', j p' = p)
    (h : ∀ (p' : V') (X : C), τ ∘ₗ extendedLoops k M o base Y (loopAt (j p') X) =
      extendedLoops k M' o' base' Y' (loopAt p' X) ∘ₗ τ)
    (hv : ∀ X : C, τ ∘ₗ extendedLoops k M o base Y (loopAt v X) =
      PivotalCategoryB.scalarDim k X • τ)
    (hker : LinearMap.ker τ ≤ LinearMap.ker (extendedPlaquette k M o base Y v)) :
    Nonempty (fixedNets k M o base Y ≃ₗ[k] fixedNets k M' o' base' Y') :=
  have hbij := bijOn_fixedNets_of_surjective k hdim hbase τ hsurj j v hj h hv hker
  ⟨LinearEquiv.ofBijective (τ.restrict hbij.mapsTo)
    ⟨fun _ _ he => Subtype.ext (hbij.injOn (Subtype.property _) (Subtype.property _)
      (congrArg Subtype.val he)),
    fun y => (hbij.surjOn y.2).elim fun x hx => ⟨⟨x, hx.1⟩, Subtype.ext hx.2⟩⟩⟩

end Transfer

section Moves

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- Another orientation of the edges carries loops to loops. -/
theorem extendedReorient_comp_extendedLoops (o o' : Orientation M) (base : F → D)
    (Y : F → Option (Center C)) (a : V → C) :
    (extendedReorient k M o o' base Y).toLinearMap ∘ₗ extendedLoops k M o base Y a =
      extendedLoops k M o' base Y a ∘ₗ (extendedReorient k M o o' base Y).toLinearMap := by
  refine extendedHom_ext fun W ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedLoops_mk, extendedReorient_mk,
    extendedCornerVertex]
  have h := extendedReorient_coupon (k := k) o o' base Y a (fun d => η_ _ _) W ψ
    (fun d => 𝟙 _)
  simp only [listMap_id, Category.id_comp, extendedReorient_mk] at h
  convert h using 3 with f
  simp

omit [IsAlgClosed k] [IsSpherical C] in
/-- Another orientation of the edges. -/
theorem nonempty_fixedNets_equiv_reorient (o o' : Orientation M) (base : F → D)
    (Y : F → Option (Center C)) :
    Nonempty (fixedNets k M o base Y ≃ₗ[k] fixedNets k M o' base Y) :=
  nonempty_fixedNets_equiv_of_equiv k (extendedReorient k M o o' base Y) (Equiv.refl V)
    fun p X => extendedReorient_comp_extendedLoops k o o' base Y (loopAt p X)

omit [IsAlgClosed k] [IsSpherical C] in
/-- Other first sides of the ordinary 2-cells. -/
theorem nonempty_fixedNets_equiv_rebase (o : Orientation M) {base base' : F → D}
    (Y : F → Option (Center C))
    (h : ∀ f, M.face (base f) = M.face (base' f)) (hY : ∀ f, Y f ≠ none → base f = base' f) :
    Nonempty (fixedNets k M o base Y ≃ₗ[k] fixedNets k M o base' Y) :=
  nonempty_fixedNets_equiv_of_equiv k (extendedRebase k o h hY) (Equiv.refl V) fun p X =>
    extendedRebase_comp_loops k o h hY (loopAt p X)

omit [IsAlgClosed k] [IsSpherical C] in
/-- The erasure of an edge between two ordinary 2-cells. -/
theorem nonempty_fixedNets_equiv_eraseEdge {o : Orientation M} {o' : Orientation M'} {base : F → D}
    {base' : F' → D'} (hc : EraseCompatible M M' ι d o o' base base')
    (Y' : F' → Option (Center C)) (hY : Y' (hc.1.faceMap (M.face d)) = none) :
    Nonempty (fixedNets k M o base (fun f => Y' (hc.1.faceMap f)) ≃ₗ[k]
      fixedNets k M' o' base' Y') :=
  nonempty_fixedNets_equiv_of_equiv k (eraseEdgeNetEquiv k hc hY) hc.1.vertEquiv fun p X => by
    refine (eraseEdgeNetEquiv_comp_loops k hc hY (loopAt (hc.1.vertEquiv p) X)).trans ?_
    congr 2
    funext v
    by_cases hv : v = p
    · subst hv
      rw [loopAt_of_eq rfl, loopAt_of_eq rfl]
    · rw [loopAt_of_ne (fun h => hv (hc.1.vertEquiv.injective h)), loopAt_of_ne hv]

/-- The erasure of a vertex of valency two. -/
theorem nonempty_fixedNets_equiv_eraseVertex
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : M.IsVertexErasure M' ι d) (o' : Orientation M') {base' : F' → D'}
    (hbase' : ∀ f, M'.face (base' f) = f) (Y' : F' → Option (Center C)) :
    Nonempty (fixedNets k M (liftOrientation h o') (liftBase h hbase')
        (fun f => Y' ((firstSideFace h hbase').symm f)) ≃ₗ[k]
      fixedNets k M' o' base' Y') := by
  have ho := liftOrientation_apply h o'
  have hb := liftBase_face h hbase'
  have hY : ∀ f', Y' ((firstSideFace h hbase').symm (M.face (ι (base' f')))) = Y' f' :=
    fun f' => congrArg Y' ((firstSideFace h hbase').symm_apply_apply f')
  refine nonempty_fixedNets_equiv_of_surjective k hdim (face_liftBase h hbase')
    (extendedEraseVertexNet k (C := C) h ho hb hbase'
      (Y := fun f => Y' ((firstSideFace h hbase').symm f)) hY)
    (surjective_extendedEraseVertexNet k h ho hb hbase' hY) h.vertMap (M.vert d) (fun p => ?_)
    (extendedEraseVertexNet_comp_extendedLoops_loopAt_vertMap k h ho hb hbase' hY)
    (extendedEraseVertexNet_comp_extendedLoops_loopAt_vert k h ho hb hbase' hY IsFusion.unit_end)
    (ker_extendedEraseVertexNet_le_ker_extendedPlaquette k h ho hb hbase' hY)
  by_cases hp : p = M.vert d
  · exact Or.inl hp
  · have hmem : p ∈ Set.range h.vertMap := by
      rw [h.range_vertMap]
      exact hp
    exact Or.inr hmem

end Moves

end ShortProofs.TuraevViroExtended
