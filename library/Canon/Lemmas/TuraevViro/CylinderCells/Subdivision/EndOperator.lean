/-
Vertices of valency two drawn on the ends of a combinatorial cobordism.
-/
import Canon.Lemmas.StringNet.VertexMoveOperator
import Canon.Lemmas.TuraevViro.CylinderCells.EndSum
import Canon.Lemmas.TuraevViro.CylinderCells.LayerOperator
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Cobordism
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.EndLabels

/-!
# A vertex of valency two on an end of a cobordism

When a vertex of valency two is drawn on one of the two surfaces of a combinatorial cobordism, its
operator is followed by the operator of the addition of the vertex or preceded by that of its
erasure.

## Main results

* `TuraevViro.CombinatorialCobordism.IsOperator.subdivideTarget`: a new vertex on the second
  surface.
* `TuraevViro.CombinatorialCobordism.IsOperator.subdivideSource`: a new vertex on the first surface.
-/

universe w v u

namespace LinearMap

variable {k α β : Type*} [CommSemiring k] [Fintype α] [Finite β] {H₁ H' H'' : Type*} {H : α → Type*}
  [AddCommMonoid H₁] [Module k H₁] [AddCommMonoid H'] [Module k H'] [AddCommMonoid H'']
  [Module k H''] [∀ i, AddCommMonoid (H i)] [∀ i, Module k (H i)]

/-- A sum of maps after maps that are sums themselves. -/
theorem sum_smul_comp_finsum {L : ∀ i, β → H₁ →ₗ[k] H i} {L' : β → H₁ →ₗ[k] H'}
    {P : ∀ i, H i →ₗ[k] H'} {c : α → k} (hL : ∀ j, L' j = ∑ i, c i • (P i ∘ₗ L i j))
    (A : H' →ₗ[k] H'') {a b : α → k} {s : k} (hs : ∀ i, a i * b i = s * c i) (w : β → k) (x : H₁) :
    ∑ i, a i • A (P i (b i • (∑ᶠ j, w j • L i j) x)) = s • (∑ᶠ j, w j • (A ∘ₗ L' j)) x := by
  have := Fintype.ofFinite β
  simp only [finsum_eq_sum_of_fintype, sum_apply, smul_apply, comp_apply, map_sum, map_smul, hL,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
  rw [← mul_assoc, hs, mul_assoc, mul_comm (c i)]

/-- A sum of maps before maps that are sums themselves. -/
theorem sum_smul_finsum_comp {L : ∀ i, β → H i →ₗ[k] H''} {L' : β → H' →ₗ[k] H''}
    {P : ∀ i, H' →ₗ[k] H i} {c : α → k} (hL : ∀ j, L' j = ∑ i, c i • (L i j ∘ₗ P i))
    (A : H₁ →ₗ[k] H') {a b : α → k} {s : k} (hs : ∀ i, a i * b i = s * c i) (w : β → k) (x : H₁) :
    ∑ i, a i • (∑ᶠ j, w j • L i j) (b i • P i (A x)) = s • (∑ᶠ j, w j • (L' j ∘ₗ A)) x := by
  have := Fintype.ofFinite β
  simp only [finsum_eq_sum_of_fintype, sum_apply, smul_apply, comp_apply, map_smul, hL,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_comm (w j), ← mul_assoc, hs, mul_assoc, mul_comm (c i)]

end LinearMap

/-- A vector of the state space is the sum of its parts in the summands of the labellings. -/
theorem StringNet.sum_labelIncl_labelProj {k : Type w} [Field k] {C : Type u}
    [CategoryTheory.Category.{v} C] [CategoryTheory.Preadditive C] [CategoryTheory.Linear k C]
    [CategoryTheory.MonoidalCategory C] [CategoryTheory.RightRigidCategory C] {D V E F : Type}
    [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}
    [Fintype (E → TensorCat.SimpleClass C)] (y : labelSumSpace k C M o base) :
    ∑ l, labelIncl k C M o base l (labelProj k C M o base l y) = y := by
  refine stateSpace_ext fun l => ?_
  rw [map_sum, Finset.sum_eq_single l]
  · rw [labelProj_labelIncl_self]
  · exact fun l' _ hl => labelProj_labelIncl_of_ne hl _
  · exact fun hl => absurd (Finset.mem_univ _) hl

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet Bundle CombinatorialCobordism
open scoped TensorProduct

/-- Labels of the cut manifold as labels of the manifold: the two halves of the cut edge are taken
as one edge. -/
theorem CombinatorialThreeManifold.IsSubdivision.exists_labels
    {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
    {ι : ∀ p, M'.Dart p → M.Dart (σ p)} (h : M.IsSubdivision M' σ ι) {o : M.EdgeOrientation}
    {o' : M'.EdgeOrientation} (ho : ∀ x, o.1 (Sigma.map σ ι x) = o'.1 x)
    {e₀ : M'.toCellGluing.MEdge}
    (hc : ∀ x, M.toCellGluing.flip (Sigma.map σ ι x) ∉ Set.range (Sigma.map σ ι) ↔
      M'.toCellGluing.edgeOf x = e₀) {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : M.toCellGluing.MEdge → C) :
    ∃ (X' : M'.toCellGluing.MEdge → C) (β : (Σ p, M'.Dart p) → Bundle C),
      (∀ x, (β x).strands =
        (M.cutSides σ ι x).map fun d => (o.1 d, X (M.toCellGluing.edgeOf d))) ∧
      (∀ x, (β x).strand = (o'.1 x, X' (M'.toCellGluing.edgeOf x))) ∧
      ∀ x, M'.toCellGluing.edgeOf x ≠ e₀ →
        X (M.toCellGluing.edgeOf (Sigma.map σ ι x)) = X' (M'.toCellGluing.edgeOf x) := by
  classical
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_edgeEquiv o' hc
  let X' : M'.toCellGluing.MEdge → C := fun e =>
    if he : e = e₀ then X (ψ (.inr true)) ⊗ X (ψ (.inr false)) else X (ψ (.inl ⟨e, he⟩))
  have hX : ∀ x, M'.toCellGluing.edgeOf x ≠ e₀ →
      X (M.toCellGluing.edgeOf (Sigma.map σ ι x)) = X' (M'.toCellGluing.edgeOf x) := fun x hx => by
    simp only [X', hx, dif_neg, not_false_iff, hψ₁ x hx]
  obtain ⟨β, hβ, hβ', -⟩ := h.exists_bundles ho hc (X' := X') (fun t => X (ψ (.inr t))) hX
    (fun x hx => congrArg X (hψ₂ x hx).symm) (dif_pos rfl)
  exact ⟨X', β, hβ, hβ', hX⟩

/-- The labels of a surface on the boundary whose edges are not cut. -/
theorem BoundaryPiece.label_eq {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
    {ι : ∀ p, M'.Dart p → M.Dart (σ p)} {D V E F : Type} [Finite D] {N : CombinatorialMapB D V E F}
    {P : BoundaryPiece M N} {P' : BoundaryPiece M' N}
    (hP : ∀ x, (P.side x).1 = Sigma.map σ ι (P'.side x).1) {C : Type*}
    {X : M.toCellGluing.MEdge → C} {X' : M'.toCellGluing.MEdge → C}
    (hX : ∀ x, X (M.toCellGluing.edgeOf (Sigma.map σ ι (P'.side x).1)) =
      X' (M'.toCellGluing.edgeOf (P'.side x).1)) :
    (fun e => X' (P'.edge e).1) = fun e => X (P.edge e).1 := by
  funext e
  obtain ⟨x, rfl⟩ := N.edge_surjective e
  have h₁ := congrArg (fun e : M'.BoundaryEdge => X' e.1) (P'.edge_apply x)
  have h₂ := congrArg (fun e : M.BoundaryEdge => X e.1) (P.edge_apply x)
  refine h₁.trans ((hX x).symm.trans (Eq.trans ?_ h₂.symm))
  exact congrArg (fun d => X (M.toCellGluing.edgeOf d)) (hP x).symm

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (TensorCat.SimpleClass.dual k i) = r i}}
  {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : TensorCat.SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
  {D₁ V₁ E₁ F₁ D V E F D' V' E' F' : Type} [Finite D₁] [Finite D] [Finite D'] [Finite F]
  [Finite F']
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N : CombinatorialMapB D V E F}
  {N' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}}
  {o : Orientation N} {o' : Orientation N'} {b : {s : F → D // ∀ f, N.face (s f) = f}}
  {b' : {s : F' → D' // ∀ f, N'.face (s f) = f}} (h : N.IsVertexErasure N' ι d)
  (ho : ∀ x, o'.1 x = o.1 (ι x)) (hb : ∀ f, b.1 (N.face (ι (b'.1 f))) = ι (b'.1 f)) {e : E'}
  (he : ∀ x, N'.edge x = e ↔ N.flip (ι x) ∉ Set.range ι)

/-- **A new vertex on the second surface** of a cobordism: the operator is followed by the addition
of the vertex. -/
theorem CombinatorialCobordism.IsOperator.subdivideTarget {W : CombinatorialCobordism N₁ N'}
    {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N' o' b'}
    (hf : W.IsOperator k r Dg f) :
    (W.subdivideTarget h.isSubdivision he).IsOperator k r Dg (b₂ := b)
      (weightedAddVertex k h ho hb b'.2 r.1 Dg.1 ∘ₗ f) := by
  classical
  obtain ⟨oW, bW, hW, rfl⟩ := hf
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite E₁ := Finite.of_surjective _ N₁.edge_surjective
  have : Finite E' := Finite.of_surjective _ N'.edge_surjective
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite E₁
  have := Fintype.ofFinite E'
  obtain ⟨L, hL, hL₂, -⟩ := exists_labelMap hW k (C := C)
  let W' := W.subdivideTarget h.isSubdivision he
  let σ : W.manifold.Cell ≃ W'.manifold.Cell := Equiv.refl _
  let κ : ∀ p, W.manifold.Dart p → W'.manifold.Dart (σ p) := fun _ => Sum.inl
  have hs : W'.manifold.IsSubdivision W.manifold σ κ :=
    W.manifold.subdivide_isSubdivision (W.target.edge e).1
  have hc : ∀ x, W'.manifold.toCellGluing.flip (Sigma.map σ κ x) ∉ Set.range (Sigma.map σ κ) ↔
      W.manifold.toCellGluing.edgeOf x = (W.target.edge e).1 := fun x =>
    not_iff_comm.1 (W.manifold.flip_subdivide_mem_range_iff _ x).symm
  obtain ⟨oM, hoM⟩ := hs.exists_edgeOrientation oW
  obtain ⟨bM, hbM⟩ := hs.exists_firstSides bW
  have hκ₁ : ∀ x, (W'.source.side x).1 = Sigma.map σ κ (W.source.side x).1 :=
    W.subdivideTarget_source_side h.isSubdivision he
  have hκ₂ : ∀ x, (W'.target.side (ι x)).1 = Sigma.map σ κ (W.target.side x).1 :=
    W.subdivideTarget_target_side h.isSubdivision he
  have hR : W'.Restricts oM bM o₁ b₁ o b := Restricts.of_cut (κ₁ := id) hκ₁ hκ₂ hbM (.refl N₁)
    h.isSubdivision hoM hW (fun _ => rfl) (fun f => congrArg b₁.1 (b₁.2 _)) ho hb
  refine ⟨oM, bM, hR, ?_⟩
  obtain ⟨vert, hbij, hvert, hv⟩ := exists_interiorEdge hs hc (W.target.edge e).2 W.bijective_mEdge
    fun a => a.2
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have : Finite {e // ¬ W.manifold.toCellGluing.IsBoundaryEdge e} := inferInstance
  have hlab : ∀ X : W'.manifold.toCellGluing.MEdge → C,
      labelHom hR k rfl rfl (W'.manifold.labelledInvariant k oM bM X) =
        addVertexTensor k h ho hb b'.2 (fun e => X (W'.target.edge e).1) ∘ₗ
          L (fun e => X (W'.source.edge e).1) (fun v => X (vert v))
            (eraseVertexColour N ι d o' fun e => X (W'.target.edge e).1) := by
    intro X
    obtain ⟨X', β, hβ, hβ', hX⟩ := hs.exists_labels hoM hc X
    have hX₁ : (fun e => X' (W.source.edge e).1) = fun e => X (W'.source.edge e).1 :=
      BoundaryPiece.label_eq (P := W'.source) (P' := W.source) hκ₁ fun x =>
        hX _ (W.edgeOf_source_ne e x)
    have hX₂ := target_label_eq_eraseVertexColour hs hR hβ hβ' h hκ₂ ho
    have ha : (fun v : {e // ¬ W.manifold.toCellGluing.IsBoundaryEdge e} => X' v.1) =
        fun v => X (vert v) := funext fun v => by
      obtain ⟨x, hx, hx'⟩ := hv v
      rw [← hx, ← hx']
      exact (hX x fun h' => v.2 (hx ▸ h' ▸ (W.target.edge e).2)).symm
    exact (labelHom_eq_addVertexTensor_comp k hR rfl rfl hs hκ₁ hκ₂ h hbM hW hβ hβ' hX₁ hX₂ ho
      hb).trans (congrArg (_ ∘ₗ ·) (hL X' hX₁ ha hX₂))
  refine stateSpace_hom_ext' fun l₁ => LinearMap.ext fun x => stateSpace_ext fun l₂ => ?_
  refine Eq.trans ?_ (labelProj_operatorOf_labelIncl k r Dg hR vert hbij hvert (fun X₁ a X₂ =>
    addVertexTensor k h ho hb b'.2 X₂ ∘ₗ L X₁ a (eraseVertexColour N ι d o' X₂)) hlab l₁ l₂ x).symm
  have hV : W'.manifold.twiceVertexNumber = W.manifold.twiceVertexNumber + 1 :=
    W.manifold.twiceVertexNumber_subdivide _ (W.target.edge e).2
  let y : labelSumSpace k C N' o' b'.1 := operatorOf hW k r Dg (labelIncl k C N₁ o₁ b₁.1 l₁ x)
  let T := labelProj k C N o b.1 l₂ ∘ₗ weightedAddVertex k h ho hb b'.2 r.1 Dg.1
  have hy : T y = ∑ m, T (labelIncl k C N' o' b'.1 m (labelProj k C N' o' b'.1 m y)) :=
    (congrArg T (sum_labelIncl_labelProj y).symm).trans (map_sum T _ _)
  refine hy.trans ((Finset.sum_congr rfl fun m _ => (labelProj_weightedAddVertex_labelIncl k h ho hb
    b'.2 r.1 Dg.1 l₂ m _).trans (congrArg (fun z => _ • addVertexTensor k h ho hb b'.2 _
      (project k N' o' b'.1 _ _ z)) (labelProj_operatorOf_labelIncl k r Dg hW Subtype.val
        W.bijective_mEdge (fun a => a.2) L (fun X => hL X rfl rfl rfl) l₁ m x))).trans ?_)
  refine LinearMap.sum_smul_comp_finsum (fun κ => hL₂ _ _ _) (addVertexTensor k h ho hb b'.2 _)
    (fun m => ?_) _ x
  rw [hV, pow_succ]
  simp only [finprod_eq_prod_of_fintype, ← hr, Finset.prod_pow]
  ring

/-- **A new vertex on the first surface** of a cobordism: the operator follows the erasure of the
vertex. -/
theorem CombinatorialCobordism.IsOperator.subdivideSource [Finite F₁]
    {W : CombinatorialCobordism N' N₁}
    {f : surfaceStateSpace k C N' o' b' →ₗ[k] surfaceStateSpace k C N₁ o₁ b₁}
    (hf : W.IsOperator k r Dg f) :
    (W.subdivideSource h.isSubdivision he).IsOperator k r Dg (b₁ := b)
      (f ∘ₗ weightedEraseVertex k h ho hb b'.2 r.1 Dg.1) := by
  classical
  obtain ⟨oW, bW, hW, rfl⟩ := hf
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite E₁ := Finite.of_surjective _ N₁.edge_surjective
  have : Finite E' := Finite.of_surjective _ N'.edge_surjective
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite E₁
  have := Fintype.ofFinite E'
  obtain ⟨L, hL, -, hL₁⟩ := exists_labelMap hW k (C := C)
  let W' := W.subdivideSource h.isSubdivision he
  let σ : W.manifold.Cell ≃ W'.manifold.Cell := Equiv.refl _
  let κ : ∀ p, W.manifold.Dart p → W'.manifold.Dart (σ p) := fun _ => Sum.inl
  have hs : W'.manifold.IsSubdivision W.manifold σ κ :=
    W.manifold.subdivide_isSubdivision (W.source.edge e).1
  have hc : ∀ x, W'.manifold.toCellGluing.flip (Sigma.map σ κ x) ∉ Set.range (Sigma.map σ κ) ↔
      W.manifold.toCellGluing.edgeOf x = (W.source.edge e).1 := fun x =>
    not_iff_comm.1 (W.manifold.flip_subdivide_mem_range_iff _ x).symm
  obtain ⟨oM, hoM⟩ := hs.exists_edgeOrientation oW
  obtain ⟨bM, hbM⟩ := hs.exists_firstSides bW
  have hκ₁ : ∀ x, (W'.source.side (ι x)).1 = Sigma.map σ κ (W.source.side x).1 :=
    W.subdivideSource_source_side h.isSubdivision he
  have hκ₂ : ∀ x, (W'.target.side x).1 = Sigma.map σ κ (W.target.side x).1 :=
    W.subdivideSource_target_side h.isSubdivision he
  have hR : W'.Restricts oM bM o b o₁ b₁ := Restricts.of_cut (κ₂ := id) hκ₁ hκ₂ hbM
    h.isSubdivision (.refl N₁) hoM hW ho hb (fun _ => rfl) fun f => congrArg b₁.1 (b₁.2 _)
  refine ⟨oM, bM, hR, ?_⟩
  obtain ⟨vert, hbij, hvert, hv⟩ := exists_interiorEdge hs hc (W.source.edge e).2 W.bijective_mEdge
    fun a => a.2
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have : Finite {e // ¬ W.manifold.toCellGluing.IsBoundaryEdge e} := inferInstance
  have hlab : ∀ X : W'.manifold.toCellGluing.MEdge → C,
      labelHom hR k rfl rfl (W'.manifold.labelledInvariant k oM bM X) =
        L (eraseVertexColour N ι d o' fun e => X (W'.source.edge e).1) (fun v => X (vert v))
            (fun e => X (W'.target.edge e).1) ∘ₗ
          eraseVertexTensor k h ho hb b'.2 fun e => X (W'.source.edge e).1 := by
    intro X
    obtain ⟨X', β, hβ, hβ', hX⟩ := hs.exists_labels hoM hc X
    have hX₁ := source_label_eq_eraseVertexColour hs hR hβ hβ' h hκ₁ ho
    have hX₂ : (fun e => X' (W.target.edge e).1) = fun e => X (W'.target.edge e).1 :=
      BoundaryPiece.label_eq (P := W'.target) (P' := W.target) hκ₂ fun x =>
        hX _ (W.edgeOf_target_ne e x)
    have ha : (fun v : {e // ¬ W.manifold.toCellGluing.IsBoundaryEdge e} => X' v.1) =
        fun v => X (vert v) := funext fun v => by
      obtain ⟨x, hx, hx'⟩ := hv v
      rw [← hx, ← hx']
      exact (hX x fun h' => v.2 (hx ▸ h' ▸ (W.source.edge e).2)).symm
    exact (labelHom_eq_comp_eraseVertexTensor k hR rfl rfl hs hκ₂ hκ₁ h hbM hW hβ hβ' hX₁ hX₂ ho
      hb).trans (congrArg (· ∘ₗ _) (hL X' hX₁ ha hX₂))
  refine stateSpace_hom_ext' fun l₁ => LinearMap.ext fun x => stateSpace_ext fun l₂ => ?_
  refine Eq.trans ?_ (labelProj_operatorOf_labelIncl k r Dg hR vert hbij hvert (fun X₁ a X₂ =>
    L (eraseVertexColour N ι d o' X₁) a X₂ ∘ₗ eraseVertexTensor k h ho hb b'.2 X₁) hlab l₁ l₂
      x).symm
  have hV : W'.manifold.twiceVertexNumber = W.manifold.twiceVertexNumber + 1 :=
    W.manifold.twiceVertexNumber_subdivide _ (W.source.edge e).2
  let y : labelSumSpace k C N' o' b'.1 :=
    weightedEraseVertex k h ho hb b'.2 r.1 Dg.1 (labelIncl k C N o b.1 l₁ x)
  let T : labelSumSpace k C N' o' b'.1 →ₗ[k] labelledStateSpace k N₁ o₁ b₁ fun e => (l₂ e).out :=
    labelProj k C N₁ o₁ b₁.1 l₂ ∘ₗ operatorOf hW k r Dg
  have hy : T y = ∑ m, T (labelIncl k C N' o' b'.1 m (labelProj k C N' o' b'.1 m y)) :=
    (congrArg T (sum_labelIncl_labelProj y).symm).trans (map_sum T _ _)
  refine hy.trans ((Finset.sum_congr rfl fun m _ => (congrArg (fun z => T (labelIncl k C N' o' b'.1
    m z)) (labelProj_weightedEraseVertex_labelIncl k h ho hb b'.2 r.1 Dg.1 l₁ m x)).trans
      (labelProj_operatorOf_labelIncl k r Dg hW Subtype.val W.bijective_mEdge (fun a => a.2) L
        (fun X => hL X rfl rfl rfl) m l₂ _)).trans ?_)
  refine LinearMap.sum_smul_finsum_comp (fun κ => hL₁ _ _ _) (eraseVertexTensor k h ho hb b'.2 _)
    (fun m => ?_) _ x
  rw [hV, pow_succ]
  simp only [finprod_eq_prod_of_fintype, ← hr, Finset.prod_pow]
  ring

end TuraevViro
