/-
Combinatorial cobordisms with the same operator.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.OperatorValue

/-!
# Cobordisms with the same operator

Two cobordisms between the same surfaces have some edges in common, among them those of the two
surfaces.  When the sums over the labels of the other edges agree for all labels of the common edges
and all colours of the two surfaces, the operators of the two cobordisms are the same.

## Main results

* `TuraevViro.CombinatorialCobordism.operatorOf_eq_sum`: the operator as a sum over the labels of
  some of the edges.
* `TuraevViro.CombinatorialCobordism.operatorOf_congr`, `operatorOf_congr_of_injective`: cobordisms
  with the same operator.
-/

universe w v u

namespace TuraevViro.CombinatorialCobordism

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}

/-- The edges on the boundary are those of the two surfaces. -/
theorem isBoundaryEdge_iff (M : CombinatorialCobordism N₁ N₂) {e : M.manifold.toCellGluing.MEdge} :
    M.manifold.toCellGluing.IsBoundaryEdge e ↔
      (∃ a, (M.source.edge a).1 = e) ∨ ∃ a, (M.target.edge a).1 = e := by
  constructor
  · intro he
    obtain ⟨a | a, ha⟩ := M.bijective_edge.2 ⟨e, he⟩
    · exact .inl ⟨a, congrArg Subtype.val ha⟩
    · exact .inr ⟨a, congrArg Subtype.val ha⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (M.source.edge a).2
    · exact (M.target.edge a).2

/-- Labels of edges that belong to a part are labels of this part. -/
theorem comp_eq_comp {A B S E : Type*} {ε : S → B} {ι : E → B} {ε₁ : E → S}
    (h : ∀ a, ε (ε₁ a) = ι a) {l : B → A} {s : S → A} (hl : l ∘ ε = s) :
    (fun a => l (ι a)) = s ∘ ε₁ := by
  subst hl
  exact funext fun a => congrArg l (h a).symm

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} {S : Type*} (ε₁ : E₁ → S) (ε₂ : E₂ → S)

open Classical in
/-- The weight of a labelled edge that belongs to several cobordisms between the same surfaces. -/
noncomputable def commonWeight (r : SimpleClass C → k) (s : S → SimpleClass C) (x : S) : k :=
  if (∃ a, ε₁ a = x) ∨ ∃ a, ε₂ a = x then r (s x) else PivotalCategoryB.scalarDim k (s x).out

variable {M : CombinatorialCobordism N₁ N₂} {ε : S → M.manifold.toCellGluing.MEdge}
  (hε : Function.Injective ε) {ε₁ ε₂} (hε₁ : ∀ a, ε (ε₁ a) = (M.source.edge a).1)
  (hε₂ : ∀ a, ε (ε₂ a) = (M.target.edge a).1)
include hε hε₁ hε₂

open Classical in
omit [IsSpherical C] [IsFusion k C] in
/-- The weight of a labelling is the product of the weights of the common edges and of the
dimensions of the labels of the others. -/
theorem finprod_edgeWeight (r : SimpleClass C → k)
    (l : M.manifold.toCellGluing.MEdge → SimpleClass C) :
    ∏ᶠ e, M.manifold.edgeWeight k r l e = (∏ᶠ x, commonWeight k ε₁ ε₂ r (l ∘ ε) x) *
      ∏ᶠ e : {e // e ∉ Set.range ε}, PivotalCategoryB.scalarDim k (l e).out := by
  have hb (x : S) : M.manifold.toCellGluing.IsBoundaryEdge (ε x) ↔
      (∃ a, ε₁ a = x) ∨ ∃ a, ε₂ a = x := by
    rw [M.isBoundaryEdge_iff]
    simp only [← hε₁, ← hε₂, hε.eq_iff]
  rw [← finprod_mem_univ, ← finprod_mem_mul_sdiff (Set.subset_univ (Set.range ε)) (Set.toFinite _),
    finprod_mem_range hε, finprod_subtype_eq_finprod_cond (· ∉ Set.range ε)
      (f := fun e => PivotalCategoryB.scalarDim k (l e).out)]
  refine congrArg₂ _ (finprod_congr fun x => ?_) (finprod_congr fun e => ?_)
  · exact if_congr (hb x) rfl rfl
  · refine finprod_congr_Prop (by simp) fun he => if_neg fun he' => he ?_
    obtain ⟨a, ha⟩ | ⟨a, ha⟩ := M.isBoundaryEdge_iff.1 he'
    · exact ⟨_, (hε₁ a).trans ha⟩
    · exact ⟨_, (hε₂ a).trans ha⟩

variable {o : M.manifold.EdgeOrientation} {b : M.manifold.FirstSides}
  (h : M.Restricts o b o₁ b₁ o₂ b₂) [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C]
  [MonoidalLinear k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

open Classical in
/-- The operator of a cobordism as a sum over the labels of some of its edges. -/
theorem operatorOf_eq_sum : operatorOf h k r Dg = ∑ᶠ s : S → SimpleClass C,
    (∏ᶠ x, commonWeight k ε₁ ε₂ r.1 s x) • DirectSum.entryHom k
      (fun l₁ : E₁ → SimpleClass C => labelledStateSpace k N₁ o₁ b₁ fun e => (l₁ e).out)
      (fun l₂ : E₂ → SimpleClass C => labelledStateSpace k N₂ o₂ b₂ fun e => (l₂ e).out)
      (s ∘ ε₁) (s ∘ ε₂) (Dg.1⁻¹ ^ M.manifold.twiceVertexNumber •
        ∑ᶠ l : {l : M.manifold.toCellGluing.MEdge → SimpleClass C // l ∘ ε = s},
          (∏ᶠ e : {e // e ∉ Set.range ε}, PivotalCategoryB.scalarDim k (l.1 e).out) •
            labelHom h k (X₁ := fun e => ((s ∘ ε₁) e).out) (X₂ := fun e => ((s ∘ ε₂) e).out)
              (congrArg (fun l e => (l e).out) (comp_eq_comp hε₁ l.2))
              (congrArg (fun l e => (l e).out) (comp_eq_comp hε₂ l.2))
              (M.manifold.labelledInvariant k o b fun e => (l.1 e).out)) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite S := Finite.of_injective _ hε
  have := Fintype.ofFinite (S → SimpleClass C)
  have := Fintype.ofFinite (M.manifold.toCellGluing.MEdge → SimpleClass C)
  refine (congrArg (_ • ·) (finsum_eq_sum_of_fintype _)).trans
    (Eq.trans ?_ (finsum_eq_sum_of_fintype _).symm)
  rw [← Fintype.sum_fiberwise (· ∘ ε), Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_comm]
  refine congrArg _ (Eq.trans ?_ (congrArg _ (congrArg _ (finsum_eq_sum_of_fintype _).symm)))
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [finprod_edgeWeight k hε hε₁ hε₂, l.2, mul_smul, map_smul]
  refine congrArg _ (congrArg _ ?_)
  exact labelOperator_eq h k (comp_eq_comp hε₁ l.2) (comp_eq_comp hε₂ l.2)

omit hε hε₁ hε₂ [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Linear maps between the state spaces of two labelled surfaces are determined by their matrix
entries. -/
theorem ext_of_faceDuality [Finite F₂] {X₁ : E₁ → C} {X₂ : E₂ → C}
    {A B : labelledStateSpace k N₁ o₁ b₁ X₁ →ₗ[k] labelledStateSpace k N₂ o₂ b₂ X₂}
    (h : ∀ (u : ∀ f : F₁, 𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f)
      (φ : ∀ f : F₂, 𝟙_ C ⟶
        boundaryWord N₂.mirror (mirrorOrientation N₂ o₂) (mirrorBase N₂ b₂).1 X₂ f),
      PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N₂ o₂ k X₂ b₂ f (φ f))
          (A (PiTensorProduct.tprod k u)) =
        PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N₂ o₂ k X₂ b₂ f (φ f))
          (B (PiTensorProduct.tprod k u))) : A = B := by
  have := fun f : F₂ => IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (boundaryWord N₂ o₂ b₂.1 X₂ f)
  refine PiTensorProduct.ext <| MultilinearMap.ext fun u =>
    PiTensorProduct.ext_of_pairing fun χ => ?_
  have h' := h u fun f => (faceDuality N₂ o₂ k X₂ b₂ f).symm (χ f)
  simp only [LinearEquiv.apply_symm_apply] at h'
  exact h'

variable {M' : CombinatorialCobordism N₁ N₂} {ε' : S → M'.manifold.toCellGluing.MEdge}
  (hε' : Function.Injective ε') (hε₁' : ∀ a, ε' (ε₁ a) = (M'.source.edge a).1)
  (hε₂' : ∀ a, ε' (ε₂ a) = (M'.target.edge a).1) {o' : M'.manifold.EdgeOrientation}
  {b' : M'.manifold.FirstSides} (h' : M'.Restricts o' b' o₁ b₁ o₂ b₂)
include hε' hε₁' hε₂'

/-- **Cobordisms with the same operator.**  Two cobordisms between the same surfaces have the edges
`S` in common, among them the edges of the surfaces.  When, for all labels of the common edges and
all colours of the faces of the two surfaces, the sums over the labels of the other edges agree, the
operators of the cobordisms agree. -/
theorem operatorOf_congr (H : ∀ (s : S → SimpleClass C)
      (u : ∀ f : F₁, 𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 (fun e => ((s ∘ ε₁) e).out) f)
      (φ : ∀ f : F₂, 𝟙_ C ⟶ boundaryWord N₂.mirror (mirrorOrientation N₂ o₂) (mirrorBase N₂ b₂).1
        (fun e => ((s ∘ ε₂) e).out) f)
      (ψ : ∀ (l : {l : M.manifold.toCellGluing.MEdge → SimpleClass C // l ∘ ε = s})
        (t : M.manifold.BoundaryFace), M.manifold.outerColours o b (fun e => (l.1 e).out) t.1)
      (ψ' : ∀ (l : {l : M'.manifold.toCellGluing.MEdge → SimpleClass C // l ∘ ε' = s})
        (t : M'.manifold.BoundaryFace), M'.manifold.outerColours o' b' (fun e => (l.1 e).out) t.1),
      (∀ l f, HEq (ψ l (M.source.face f)) (u f)) → (∀ l f, HEq (ψ l (M.target.face f)) (φ f)) →
      (∀ l f, HEq (ψ' l (M'.source.face f)) (u f)) → (∀ l f, HEq (ψ' l (M'.target.face f)) (φ f)) →
      Dg.1⁻¹ ^ M.manifold.twiceVertexNumber *
          ∑ᶠ l, (∏ᶠ e : {e // e ∉ Set.range ε}, PivotalCategoryB.scalarDim k (l.1 e).out) *
            PiTensorProduct.dualDistrib (⨂ₜ[k] t : M.manifold.BoundaryFace,
              M.manifold.coFaceColours k o b (fun e => (l.1 e).out) t.1.1 t.1.2 (ψ l t))
              (M.manifold.labelledInvariant k o b fun e => (l.1 e).out) =
        Dg.1⁻¹ ^ M'.manifold.twiceVertexNumber *
          ∑ᶠ l, (∏ᶠ e : {e // e ∉ Set.range ε'}, PivotalCategoryB.scalarDim k (l.1 e).out) *
            PiTensorProduct.dualDistrib (⨂ₜ[k] t : M'.manifold.BoundaryFace,
              M'.manifold.coFaceColours k o' b' (fun e => (l.1 e).out) t.1.1 t.1.2 (ψ' l t))
              (M'.manifold.labelledInvariant k o' b' fun e => (l.1 e).out)) :
    operatorOf h k r Dg = operatorOf h' k r Dg := by
  classical
  have : Finite F₂ := Finite.of_surjective _ N₂.face_surjective
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  rw [operatorOf_eq_sum k hε hε₁ hε₂, operatorOf_eq_sum k hε' hε₁' hε₂']
  refine finsum_congr fun s => congrArg _ (congrArg _ (ext_of_faceDuality k fun u φ => ?_))
  have hX (l : {l : M.manifold.toCellGluing.MEdge → SimpleClass C // l ∘ ε = s}) :=
    exists_outerColours (X := fun e => (l.1 e).out) h
      (congrArg (fun l e => (l e).out) (comp_eq_comp hε₁ l.2))
      (congrArg (fun l e => (l e).out) (comp_eq_comp hε₂ l.2)) u φ
  have hX' (l : {l : M'.manifold.toCellGluing.MEdge → SimpleClass C // l ∘ ε' = s}) :=
    exists_outerColours (X := fun e => (l.1 e).out) h'
      (congrArg (fun l e => (l e).out) (comp_eq_comp hε₁' l.2))
      (congrArg (fun l e => (l e).out) (comp_eq_comp hε₂' l.2)) u φ
  choose ψ hψ₁ hψ₂ using hX
  choose ψ' hψ₁' hψ₂' using hX'
  have key {ι A : Type _} [Finite ι] [AddCommMonoid A] [Module k A] (F : A →ₗ[k] k) (a : k)
      (w : ι → k) (B : ι → A) : F (a • ∑ᶠ l, w l • B l) = a * ∑ᶠ l, w l * F (B l) := by
    have := Fintype.ofFinite ι
    simp only [finsum_eq_sum_of_fintype, map_smul, map_sum, smul_eq_mul]
  let G : (labelledStateSpace k N₁ o₁ b₁ (fun e => ((s ∘ ε₁) e).out) →ₗ[k]
      labelledStateSpace k N₂ o₂ b₂ (fun e => ((s ∘ ε₂) e).out)) →ₗ[k] k :=
    PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N₂ o₂ k _ b₂ f (φ f)) ∘ₗ
      LinearMap.applyₗ (PiTensorProduct.tprod k u)
  refine (key G _ _ _).trans (Eq.trans ?_ ((H s u φ ψ ψ' hψ₁ hψ₂ hψ₁' hψ₂').trans
    (Eq.trans ?_ (key G _ _ _).symm)))
  · refine congrArg _ (finsum_congr fun l => congrArg _ ?_)
    exact dualDistrib_labelHom k h _ _ _ u φ (ψ l) (hψ₁ l) (hψ₂ l)
  · refine congrArg _ (finsum_congr fun l => congrArg _ ?_)
    exact (dualDistrib_labelHom k h' _ _ _ u φ (ψ' l) (hψ₁' l) (hψ₂' l)).symm

omit hε hε₁ hε₂ hε' hε₁' hε₂' in
/-- **Cobordisms with the same operator, when one has all edges of the other.**  The first cobordism
has the edges of the second one and maybe more edges in the interior, and the two vertex numbers
agree.  When the sum over the labels of the further edges gives the pairings of the second
cobordism, the operators agree. -/
theorem operatorOf_congr_of_injective
    (hν : M.manifold.twiceVertexNumber = M'.manifold.twiceVertexNumber)
    {ε : M'.manifold.toCellGluing.MEdge → M.manifold.toCellGluing.MEdge}
    (hε : Function.Injective ε) (hε₁ : ∀ a, ε (M'.source.edge a).1 = (M.source.edge a).1)
    (hε₂ : ∀ a, ε (M'.target.edge a).1 = (M.target.edge a).1)
    (H : ∀ (l' : M'.manifold.toCellGluing.MEdge → SimpleClass C)
      (ψ' : ∀ t : M'.manifold.BoundaryFace,
        M'.manifold.outerColours o' b' (fun e => (l' e).out) t.1)
      (ψ : ∀ (l : {l : M.manifold.toCellGluing.MEdge → SimpleClass C // l ∘ ε = l'})
        (t : M.manifold.BoundaryFace), M.manifold.outerColours o b (fun e => (l.1 e).out) t.1),
      (∀ l f, HEq (ψ l (M.source.face f)) (ψ' (M'.source.face f))) →
      (∀ l f, HEq (ψ l (M.target.face f)) (ψ' (M'.target.face f))) →
      ∑ᶠ l, (∏ᶠ e : {e // e ∉ Set.range ε}, PivotalCategoryB.scalarDim k (l.1 e).out) *
          PiTensorProduct.dualDistrib (⨂ₜ[k] t : M.manifold.BoundaryFace,
            M.manifold.coFaceColours k o b (fun e => (l.1 e).out) t.1.1 t.1.2 (ψ l t))
            (M.manifold.labelledInvariant k o b fun e => (l.1 e).out) =
        PiTensorProduct.dualDistrib (⨂ₜ[k] t : M'.manifold.BoundaryFace,
          M'.manifold.coFaceColours k o' b' (fun e => (l' e).out) t.1.1 t.1.2 (ψ' t))
          (M'.manifold.labelledInvariant k o' b' fun e => (l' e).out)) :
    operatorOf h k r Dg = operatorOf h' k r Dg := by
  refine operatorOf_congr k hε hε₁ hε₂ h r Dg (ε' := id) Function.injective_id (fun _ => rfl)
    (fun _ => rfl) h' fun s u φ ψ ψ' h₁ h₂ h₁' h₂' => ?_
  have : IsEmpty {e // e ∉ Set.range (id (α := M'.manifold.toCellGluing.MEdge))} :=
    ⟨fun e => e.2 ⟨e.1, rfl⟩⟩
  let l₀ : {l : M'.manifold.toCellGluing.MEdge → SimpleClass C // l ∘ id = s} := ⟨s, rfl⟩
  rw [hν, H s (ψ' l₀) ψ (fun l f => (h₁ l f).trans (h₁' _ f).symm)
      fun l f => (h₂ l f).trans (h₂' _ f).symm,
    finsum_eq_single _ l₀ fun l hl => absurd (Subtype.ext l.2) hl, finprod_of_isEmpty, one_mul]

end TuraevViro.CombinatorialCobordism
