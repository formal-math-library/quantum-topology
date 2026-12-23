/-
Disjoint unions and relabellings of the surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelBand

/-!
# Relabelled disjoint unions

Relabellings of the two parts of a disjoint union make a relabelling of the whole, and the
product of two states is relabelled part by part.

## Main results

* `TuraevViro.Excision.CellRelabel.state_comp_spaceUnion`: states of the parts of a decomposition.
* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.union`: relabellings of the parts make one
  of the union.
* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.relabel_comp_spaceUnion`: **relabelling
  commutes with disjoint unions.**
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t

noncomputable section

namespace TuraevViro.Excision.CellRelabel

open ShortProofs.TuraevViro (CellEmbedding)

variable {D V E F D' V' E' F' D₁ V₁ E₁ F₁ D₁' V₁' E₁' F₁' D₂ V₂ E₂ F₂ D₂' V₂' E₂' F₂' : Type t}
  [Finite D] [Finite D'] [Finite D₁] [Finite D₁'] [Finite D₂] [Finite D₂']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {M₂' : CombinatorialMapB D₂' V₂' E₂' F₂'}
  {o : Orientation M} {o' : Orientation M'} {o₁ : Orientation M₁} {o₁' : Orientation M₁'}
  {o₂ : Orientation M₂} {o₂' : Orientation M₂'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₁' : {b : F₁' → D₁' // ∀ f, M₁'.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {base₂' : {b : F₂' → D₂' // ∀ f, M₂'.face (b f) = f}}
  {R : CellRelabel M M'} {R₁ : CellRelabel M₁ M₁'} {R₂ : CellRelabel M₂ M₂'}
  {ι₁ : CellEmbedding M₁ o₁ base₁.1 M o base.1}
  {ι₁' : CellEmbedding M₁' o₁' base₁'.1 M' o' base'.1}
  {ι₂ : CellEmbedding M₂ o₂ base₂.1 M o base.1}
  {ι₂' : CellEmbedding M₂' o₂' base₂'.1 M' o' base'.1}
  (hd₁ : ∀ x, R.dart (ι₁.dart x) = ι₁'.dart (R₁.dart x))
  (hd₂ : ∀ x, R.dart (ι₂.dart x) = ι₂'.dart (R₂.dart x))

/-- The 2-cell of the image of a dart of a part. -/
theorem part_face_dart (ι : CellEmbedding M₁ o₁ base₁.1 M o base.1) (x : D₁) :
    M.face (ι.dart x) = ι.face (M₁.face x) := by
  have hx : x ∈ walk M₁ (base₁.1 (M₁.face x)) := (mem_walk_iff M₁ _ _).2 (base₁.2 _).symm
  have h := List.mem_map_of_mem (f := ι.dart) hx
  rw [ι.walk_map] at h
  exact ((mem_walk_iff M _ _).1 h).trans (base.2 _)

include hd₁ in
/-- The 2-cells of corresponding parts correspond. -/
theorem face_part (f : F₁) : R.face (ι₁.face f) = ι₁'.face (R₁.face f) := by
  rw [← base₁.2 f, ← part_face_dart ι₁, R.map_face, hd₁, part_face_dart ι₁', ← R₁.map_face]

include hd₁ in
/-- The edges of corresponding parts correspond. -/
theorem edge_part (e : E₁) : R.edge (ι₁.edge e) = ι₁'.edge (R₁.edge e) := by
  obtain ⟨x, rfl⟩ := M₁.edge_surjective e
  rw [ι₁.map_edge, R.map_edge, hd₁, R₁.map_edge, ι₁'.map_edge]

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {Y₁ : F₁ → Option (Center C)}
  {Y₁' : F₁' → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Y₂' : F₂' → Option (Center C)}
  (hY : ∀ f, Y f = Y' (R.face f)) (hb : ∀ f, Y f ≠ none → R.dart (base.1 f) = base'.1 (R.face f))
  (hY₁ : ∀ f, Y₁ f = Y₁' (R₁.face f))
  (hb₁ : ∀ f, Y₁ f ≠ none → R₁.dart (base₁.1 f) = base₁'.1 (R₁.face f))
  (hY₂ : ∀ f, Y₂ f = Y₂' (R₂.face f))
  (hb₂ : ∀ f, Y₂ f ≠ none → R₂.dart (base₂.1 f) = base₂'.1 (R₂.face f))
  (hc₁ : ∀ f, Y₁ f = Y (ι₁.face f)) (hc₁' : ∀ f, Y₁' f = Y' (ι₁'.face f))
  (hc₂ : ∀ f, Y₂ f = Y (ι₂.face f)) (hc₂' : ∀ f, Y₂' f = Y' (ι₂'.face f))

include hd₁ hc₁ hc₁' in
omit [IsSpherical C] [IsAlgClosed k] in
/-- The relabelled vertex of a 2-cell of a part is that of its image. -/
theorem vertexImage_part {l : E → SimpleClass C} {m : E' → SimpleClass C}
    (hm : ∀ e, reverseLabel k M o (R.pullOrientation o') l e = m (R.edge e))
    (hm₁ : ∀ e, reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') (fun e => l (ι₁.edge e)) e =
      m (ι₁'.edge (R₁.edge e)))
    {g : ∀ e, reverseColour M o (R.pullOrientation o') (fun e => (l e).out) e ≅
      (reverseLabel k M o (R.pullOrientation o') l e).out}
    {g₁ : ∀ e, reverseColour M₁ o₁ (R₁.pullOrientation o₁') (fun e => (l (ι₁.edge e)).out) e ≅
      (reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') (fun e => l (ι₁.edge e)) e).out}
    (hg : ∀ e, HEq (g (ι₁.edge e)) (g₁ e)) (f : F₁)
    (ψ : 𝟙_ C ⟶
      discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 (fun e => (l (ι₁.edge e)).out) f)) :
    ∃ H, R.vertexImage k hY hb hm g (ι₁.face f)
        (ι₁.factorMap (X := fun e => (l e).out) (fun _ => rfl) hc₁ k f ψ) =
      ι₁'.factorMap (X := fun e => (m e).out) (fun _ => rfl) hc₁' k (R₁.face f)
        (R₁.vertexImage k hY₁ hb₁ (L := fun e => m (ι₁'.edge e)) hm₁ g₁ f ψ) ≫ eqToHom H := by
  have hq := ι₁'.discWord_eq (X₁ := fun e => (m (ι₁'.edge e)).out) (X := fun e => (m e).out)
    (fun _ => rfl) hc₁' (R₁.face f)
  rw [← face_part hd₁] at hq
  refine ⟨((ι₁'.discWord_eq (X₁ := fun e => (m (ι₁'.edge e)).out) (X := fun e => (m e).out)
    (fun _ => rfl) hc₁' (R₁.face f)).symm.trans hq), ?_⟩
  simp only [CellEmbedding.factorMap, Linear.rightComp_apply, Category.assoc, eqToHom_trans]
  exact vertexImage_map (R := R) (R₁ := R₁) (base := base) (base₁ := base₁) hd₁ ι₁.map_edge
    ι₁.map_orientation ι₁'.map_orientation k (l₁ := fun e => l (ι₁.edge e)) (fun _ => rfl) hY hb
    hY₁ hb₁ hm hm₁ hg (hc₁ f) (ι₁.walk_map f)
    ((ι₁'.walk_map (R₁.face f)).trans (by rw [face_part hd₁])) _ hq ψ

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hU : CellEmbedding.IsUnion ι₁ ι₂) (hU' : CellEmbedding.IsUnion ι₁' ι₂')

include hd₁ hd₂ in
omit [IsSpherical C] in
/-- **The states of two parts are relabelled part by part.** -/
theorem state_comp_spaceUnion (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) :
    (R.state k hY hb r).toLinearMap ∘ₗ CellEmbedding.spaceUnion hU k hc₁ hc₂ =
      CellEmbedding.spaceUnion hU' k hc₁' hc₂' ∘ₗ
        TensorProduct.map (R₁.state k hY₁ hb₁ r).toLinearMap
          (R₂.state k hY₂ hb₂ r).toLinearMap := by
  refine CellEmbedding.spaceUnion_hom_ext k fun l₁ x₁ l₂ x₂ => ?_
  induction x₁ using PiTensorProduct.induction_on with
  | add y y' hy hy' => simp only [map_add, TensorProduct.add_tmul, hy, hy']
  | smul_tprod c₁ ψ₁ =>
  induction x₂ using PiTensorProduct.induction_on with
  | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
  | smul_tprod c₂ ψ₂ =>
    simp only [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    congr 2
    obtain ⟨l, h₁, h₂⟩ : ∃ l : E → SimpleClass C,
        (∀ e, l₁ e = l (ι₁.edge e)) ∧ ∀ e, l₂ e = l (ι₂.edge e) :=
      ⟨(CellEmbedding.splitEdges hU _).symm (l₁, l₂),
        fun e => (CellEmbedding.splitEdges_symm_fst hU (l₁, l₂) e).symm,
        fun e => (CellEmbedding.splitEdges_symm_snd hU (l₁, l₂) e).symm⟩
    obtain rfl : l₁ = fun e => l (ι₁.edge e) := funext h₁
    obtain rfl : l₂ = fun e => l (ι₂.edge e) := funext h₂
    obtain ⟨m, hm⟩ : ∃ m : E' → SimpleClass C,
        ∀ e, reverseLabel k M o (R.pullOrientation o') l e = m (R.edge e) :=
      ⟨fun e => reverseLabel k M o (R.pullOrientation o') l (R.edge.symm e),
        fun e => congrArg _ (R.edge.symm_apply_apply e).symm⟩
    let g := outIso k o (R.pullOrientation o') l
    have hm₁ : ∀ e, reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') (fun e => l (ι₁.edge e)) e =
        m (ι₁'.edge (R₁.edge e)) := fun e => by
      rw [reverseLabel_map (R := R) (R₁ := R₁) (o := o) (o' := o') hd₁ ι₁.map_edge
        ι₁.map_orientation ι₁'.map_orientation k (l := l) (fun _ => rfl), hm, edge_part hd₁]
    have hm₂ : ∀ e, reverseLabel k M₂ o₂ (R₂.pullOrientation o₂') (fun e => l (ι₂.edge e)) e =
        m (ι₂'.edge (R₂.edge e)) := fun e => by
      rw [reverseLabel_map (R := R) (R₁ := R₂) (o := o) (o' := o') hd₂ ι₂.map_edge
        ι₂.map_orientation ι₂'.map_orientation k (l := l) (fun _ => rfl), hm, edge_part hd₂]
    obtain ⟨g₁, hg₁, -⟩ := exists_iso_map (R := R) (R₁ := R₁) (o₁ := o₁) (o₁' := o₁') hd₁
      ι₁.map_edge ι₁.map_orientation ι₁'.map_orientation k (l₁ := fun e => l (ι₁.edge e))
      (fun _ => rfl) g
    obtain ⟨g₂, hg₂, -⟩ := exists_iso_map (R := R) (R₁ := R₂) (o₁ := o₂) (o₁' := o₂') hd₂
      ι₂.map_edge ι₂.map_orientation ι₂'.map_orientation k (l₁ := fun e => l (ι₂.edge e))
      (fun _ => rfl) g
    let y₁ := Equiv.piCongrLeft (fun f => 𝟙_ C ⟶ discWord (Y₁' f)
        (boundaryWord M₁' o₁' base₁'.1 (fun e => (m (ι₁'.edge e)).out) f))
      R₁.face fun f => R₁.vertexImage k hY₁ hb₁ (L := fun e => m (ι₁'.edge e)) hm₁ g₁ f (ψ₁ f)
    let y₂ := Equiv.piCongrLeft (fun f => 𝟙_ C ⟶ discWord (Y₂' f)
        (boundaryWord M₂' o₂' base₂'.1 (fun e => (m (ι₂'.edge e)).out) f))
      R₂.face fun f => R₂.vertexImage k hY₂ hb₂ (L := fun e => m (ι₂'.edge e)) hm₂ g₂ f (ψ₂ f)
    have hy₁ : ∀ f, y₁ (R₁.face f) = _ := fun f => Equiv.piCongrLeft_apply_apply _ _ _ f
    have hy₂ : ∀ f, y₂ (R₂.face f) = _ := fun f => Equiv.piCongrLeft_apply_apply _ _ _ f
    obtain ⟨x, hx₁, hx₂⟩ := ShortProofs.TuraevViro.exists_eq_of_bijective_elim hU.face
      (N := fun f => 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))
      (fun f => ι₁.factorMap (X := fun e => (l e).out) (fun _ => rfl) hc₁ k f (ψ₁ f))
      (fun f => ι₂.factorMap (X := fun e => (l e).out) (fun _ => rfl) hc₂ k f (ψ₂ f))
    obtain ⟨z, hz₁, hz₂⟩ := ShortProofs.TuraevViro.exists_eq_of_bijective_elim hU'.face
      (N := fun f => 𝟙_ C ⟶ discWord (Y' f) (boundaryWord M' o' base'.1 (fun e => (m e).out) f))
      (fun f => ι₁'.factorMap (X := fun e => (m e).out) (fun _ => rfl) hc₁' k f (y₁ f))
      (fun f => ι₂'.factorMap (X := fun e => (m e).out) (fun _ => rfl) hc₂' k f (y₂ f))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul]
    rw [R₁.state_tprod k hY₁ hb₁ r hr hm₁ g₁ ψ₁ y₁ hy₁, R₂.state_tprod k hY₂ hb₂ r hr hm₂ g₂ ψ₂ y₂
      hy₂, CellEmbedding.spaceUnion_incl hU k hc₁ hc₂ (l := l) (fun _ => rfl) (fun _ => rfl),
      CellEmbedding.spaceUnion_incl hU' k hc₁' hc₂' (l := m) (fun _ => rfl) (fun _ => rfl)]
    simp only [CellEmbedding.labelledUnion]
    rw [ShortProofs.TuraevViro.tensorUnion_tprod hU.face _ _ ψ₁ ψ₂ x hx₁ hx₂,
      ShortProofs.TuraevViro.tensorUnion_tprod hU'.face _ _ y₁ y₂ z hz₁ hz₂]
    refine R.state_tprod k hY hb r hr hm g x z fun f => ?_
    obtain ⟨f | f, rfl⟩ := hU.face.2 f
    · obtain ⟨H, hH⟩ := vertexImage_part hd₁ k hY hb hY₁ hb₁ hc₁ hc₁' hm hm₁ hg₁ f (ψ₁ f)
      show z (R.face (ι₁.face f)) = R.vertexImage k hY hb hm g (ι₁.face f) (x (ι₁.face f))
      refine Eq.trans ?_ ((congrArg (R.vertexImage k hY hb hm g (ι₁.face f)) (hx₁ f)).trans
        hH).symm
      rw [← hy₁, ← hz₁,
        eqToHom_congr_family z (face_part (ι₁' := ι₁') hd₁ f).symm H rfl, eqToHom_refl,
        Category.comp_id]
    · obtain ⟨H, hH⟩ := vertexImage_part hd₂ k hY hb hY₂ hb₂ hc₂ hc₂' hm hm₂ hg₂ f (ψ₂ f)
      show z (R.face (ι₂.face f)) = R.vertexImage k hY hb hm g (ι₂.face f) (x (ι₂.face f))
      refine Eq.trans ?_ ((congrArg (R.vertexImage k hY hb hm g (ι₂.face f)) (hx₂ f)).trans
        hH).symm
      rw [← hy₂, ← hz₂,
        eqToHom_congr_family z (face_part (ι₁' := ι₂') hd₂ f).symm H rfl, eqToHom_refl,
        Category.comp_id]

end TuraevViro.Excision.CellRelabel

namespace ShortProofs.TuraevViroExtended.Pieces

open PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.Excision
open ShortProofs.TuraevViro (IsDisjointUnion IsPart CellEmbedding)

variable {n n₁ n₂ n' n₁' n₂' : ℕ} {ι ι₁ ι₂ ι' ι₁' ι₂' : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {K₁' : PreAbstractSimplicialComplex (Fin n₁')} {P₁' : Set (Fin 3 → Fin n₁')}
  {v₁' : ι₁' → Fin n₁'} {K₂' : PreAbstractSimplicialComplex (Fin n₂')}
  {P₂' : Set (Fin 3 → Fin n₂')} {v₂' : ι₂' → Fin n₂'}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {S' : DiscClosure K' P' v'} {S₁' : DiscClosure K₁' P₁' v₁'} {S₂' : DiscClosure K₂' P₂' v₂'}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
  {i₁' : Fin n₁' → Fin n'} {i₂' : Fin n₂' → Fin n'} {j₁' : ι₁' → ι'} {j₂' : ι₂' → ι'}
  {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'} {σ₁ : Fin n₁ ≃ Fin n₁'} {e₁ : ι₁ ≃ ι₁'}
  {σ₂ : Fin n₂ ≃ Fin n₂'} {e₂ : ι₂ ≃ ι₂'}

/-- An edge of a part has its two ends there. -/
theorem exists_part_edge {i : Fin n₁ → Fin n} (hi : Function.Injective i) {a b : Fin n}
    {s : Finset (Fin n₁)} (hs : s ∈ K₁.faces) (h : s.image i = {a, b}) :
    ∃ x y, i x = a ∧ i y = b ∧ {x, y} ∈ K₁.faces := by
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (h ▸ by simp : a ∈ s.image i)
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (h ▸ by simp : b ∈ s.image i)
  refine ⟨x, y, hx, hy, ?_⟩
  rwa [show ({x, y} : Finset _) = s from
    Finset.image_injective hi (by rw [h, Finset.image_insert, Finset.image_singleton, hx, hy])]

namespace IsRelabelling

variable (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (h' : IsDisjointUnion S' S₁' S₂' i₁' i₂' j₁' j₂')
  (hσ₁ : ∀ x, σ (i₁ x) = i₁' (σ₁ x)) (hσ₂ : ∀ x, σ (i₂ x) = i₂' (σ₂ x))
  (he₁ : ∀ c, e (j₁ c) = j₁' (e₁ c)) (he₂ : ∀ c, e (j₂ c) = j₂' (e₂ c))

include h h' hσ₁ hσ₂ he₁ he₂ in
/-- **Relabellings of the parts make a relabelling of the union.** -/
theorem union (R₁ : IsRelabelling S₁ S₁' σ₁ e₁) (R₂ : IsRelabelling S₂ S₂' σ₂ e₂) :
    IsRelabelling S S' σ e where
  edge_iff a b hab := by
    constructor
    · intro hs
      rcases h'.cover _ hs with ⟨s, hs, hsi⟩ | ⟨s, hs, hsi⟩
      · obtain ⟨x, y, hx, hy, hxy⟩ := exists_part_edge h'.left.strictMono.injective hs hsi
        obtain ⟨x, rfl⟩ := σ₁.surjective x
        obtain ⟨y, rfl⟩ := σ₁.surjective y
        obtain rfl := σ.injective ((hσ₁ x).trans hx)
        obtain rfl := σ.injective ((hσ₁ y).trans hy)
        simpa using h.left.image_mem _ ((R₁.edge_iff x y fun he => hab (congrArg i₁ he)).1 hxy)
      · obtain ⟨x, y, hx, hy, hxy⟩ := exists_part_edge h'.right.strictMono.injective hs hsi
        obtain ⟨x, rfl⟩ := σ₂.surjective x
        obtain ⟨y, rfl⟩ := σ₂.surjective y
        obtain rfl := σ.injective ((hσ₂ x).trans hx)
        obtain rfl := σ.injective ((hσ₂ y).trans hy)
        simpa using h.right.image_mem _ ((R₂.edge_iff x y fun he => hab (congrArg i₂ he)).1 hxy)
    · intro hs
      rcases h.cover _ hs with ⟨s, hs, hsi⟩ | ⟨s, hs, hsi⟩
      · obtain ⟨x, y, rfl, rfl, hxy⟩ := exists_part_edge h.left.strictMono.injective hs hsi
        simpa [hσ₁] using
          h'.left.image_mem _ ((R₁.edge_iff x y fun he => hab (congrArg i₁ he)).2 hxy)
      · obtain ⟨x, y, rfl, rfl, hxy⟩ := exists_part_edge h.right.strictMono.injective hs hsi
        simpa [hσ₂] using
          h'.right.image_mem _ ((R₂.edge_iff x y fun he => hab (congrArg i₂ he)).2 hxy)
  rot d d' hd := by
    rcases h.cover _ d.2.2 with ⟨s, hs, hsi⟩ | ⟨s, hs, hsi⟩
    · obtain ⟨x, y, hx, hy, hxy⟩ := exists_part_edge h.left.strictMono.injective hs hsi
      let d₁ : K₁.Dart := ⟨(x, y), fun he => d.2.1 (hx.symm.trans ((congrArg i₁ he).trans hy)), hxy⟩
      rw [h.left.rot d₁ d (Prod.ext hx.symm hy.symm),
        h'.left.rot (R₁.mapDart d₁) d' (hd.trans (Prod.ext (by rw [← hx]; exact hσ₁ x)
          (by rw [← hy]; exact hσ₁ y))), R₁.rot d₁ (R₁.mapDart d₁) rfl, hσ₁, hσ₁]
    · obtain ⟨x, y, hx, hy, hxy⟩ := exists_part_edge h.right.strictMono.injective hs hsi
      let d₂ : K₂.Dart := ⟨(x, y), fun he => d.2.1 (hx.symm.trans ((congrArg i₂ he).trans hy)), hxy⟩
      rw [h.right.rot d₂ d (Prod.ext hx.symm hy.symm),
        h'.right.rot (R₂.mapDart d₂) d' (hd.trans (Prod.ext (by rw [← hx]; exact hσ₂ x)
          (by rw [← hy]; exact hσ₂ y))), R₂.rot d₂ (R₂.mapDart d₂) rfl, hσ₂, hσ₂]
  discBase a := by
    obtain ⟨c | c, rfl⟩ := h.discs.2 a
    · rw [Sum.elim_inl, he₁, h'.left.discBase, h.left.discBase, R₁.discBase, hσ₁, hσ₁]
    · rw [Sum.elim_inr, he₂, h'.right.discBase, h.right.discBase, R₂.discBase, hσ₂, hσ₂]

variable (R : IsRelabelling S S' σ e) (R₁ : IsRelabelling S₁ S₁' σ₁ e₁)
  (R₂ : IsRelabelling S₂ S₂' σ₂ e₂)
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (Y : ι' → Center C)

include he₁ in
/-- The colours of the discs of a part correspond. -/
theorem colours_comp_part {α : Type*} (Y : ι' → α) : (Y ∘ e) ∘ j₁ = (Y ∘ j₁') ∘ e₁ :=
  funext fun c => congrArg Y (he₁ c)

include hσ₁ hσ₂ in
omit [IsSpherical C] in
/-- **Relabelling commutes with disjoint unions.** -/
theorem relabel_comp_spaceUnion (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) :
    (R.relabel k Y r).toLinearMap ∘ₗ h.spaceUnion k (Y ∘ e) =
      h'.spaceUnion k Y ∘ₗ TensorProduct.map
        ((R₁.relabel k (Y ∘ j₁') r).toLinearMap ∘ₗ spaceCast k S₁ (colours_comp_part he₁ Y))
        ((R₂.relabel k (Y ∘ j₂') r).toLinearMap ∘ₗ spaceCast k S₂ (colours_comp_part he₂ Y)) := by
  have hc₁ : ∀ f, S₁.colours ((Y ∘ e) ∘ j₁) f = S₁'.colours (Y ∘ j₁') (R₁.cells.face f) :=
    fun f => (congrArg (S₁.colours · f) (colours_comp_part he₁ Y)).trans (R₁.colours_face _ f)
  have hb₁ : ∀ f, S₁.colours ((Y ∘ e) ∘ j₁) f ≠ none →
      R₁.cells.dart (S₁.base.1 f) = S₁'.base.1 (R₁.cells.face f) := fun f hf =>
    R₁.base_face (Y ∘ j₁') f (by rwa [← colours_comp_part he₁ Y])
  have hc₂ : ∀ f, S₂.colours ((Y ∘ e) ∘ j₂) f = S₂'.colours (Y ∘ j₂') (R₂.cells.face f) :=
    fun f => (congrArg (S₂.colours · f) (colours_comp_part he₂ Y)).trans (R₂.colours_face _ f)
  have hb₂ : ∀ f, S₂.colours ((Y ∘ e) ∘ j₂) f ≠ none →
      R₂.cells.dart (S₂.base.1 f) = S₂'.base.1 (R₂.cells.face f) := fun f hf =>
    R₂.base_face (Y ∘ j₂') f (by rwa [← colours_comp_part he₂ Y])
  refine (CellRelabel.state_comp_spaceUnion (R := R.cells) (R₁ := R₁.cells) (R₂ := R₂.cells)
    (ι₁ := h.left.embedding) (ι₁' := h'.left.embedding) (ι₂ := h.right.embedding)
    (ι₂' := h'.right.embedding) (fun d => Subtype.ext (Prod.ext (hσ₁ d.1.1) (hσ₁ d.1.2)))
    (fun d => Subtype.ext (Prod.ext (hσ₂ d.1.1) (hσ₂ d.1.2))) k (R.colours_face Y) (R.base_face Y)
    hc₁ hb₁ hc₂ hb₂ (h.left.colours_eq _) (h'.left.colours_eq _) (h.right.colours_eq _)
    (h'.right.colours_eq _) r h.isUnion_embedding h'.isUnion_embedding hr).trans ?_
  refine congrArg (h'.spaceUnion k Y ∘ₗ ·) (congrArg₂ TensorProduct.map ?_ ?_)
  · exact LinearMap.ext fun x => (R₁.relabel_spaceCast k r _ hc₁ hb₁ x).symm
  · exact LinearMap.ext fun x => (R₂.relabel_spaceCast k r _ hc₂ hb₂ x).symm

end IsRelabelling

end ShortProofs.TuraevViroExtended.Pieces
