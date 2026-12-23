/-
The map of a band beside a bystander.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandBeside

/-!
# The map of a band commutes with a disjoint union

## Main results

* `TuraevViro.Excision.exists_union_tprod`: two families of vertices as one of the union.
* `TuraevViro.Excision.IsBandBeside.summand_union`: a summand of the part, united with the
  bystander, is one of the union.
* `TuraevViro.Excision.IsBandBeside.bandMap_comp_spaceUnion`: **a band commutes with the union
  with a bystander.**
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open ShortProofs.TuraevViroExtended
open ShortProofs.TuraevViro (IsDisjointUnion IsPart CellEmbedding)
open scoped TensorProduct

variable {n₀ n₁ m n n' : ℕ} {ι₀ ι₁ ιS ι ι' α J : Type}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {KS : PreAbstractSimplicialComplex (Fin m)} {PS : Set (Fin 3 → Fin m)} {vS : ιS → Fin m}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {U : DiscClosure K₀ P₀ v₀} {U₁ : DiscClosure K₁ P₁ v₁} {S : DiscClosure KS PS vS}
  {T : DiscClosure K P v} {T₁ : DiscClosure K' P' v'}
  {i₁ : Fin n₁ → Fin n₀} {i₂ : Fin m → Fin n₀} {j₁ : ι₁ → ι₀} {j₂ : ιS → ι₀}
  {i₁' : Fin n' → Fin n} {i₂' : Fin m → Fin n} {j₁' : ι' → ι} {j₂' : ιS → ι}
  {hU : IsDisjointUnion U U₁ S i₁ i₂ j₁ j₂} {hV : IsDisjointUnion T T₁ S i₁' i₂' j₁' j₂'}
  {jb : ι → ι₀} {j : ι' → ι₁} {emb' : α → K.Dart} {emb : α → K'.Dart}
  {ιD' : K₀.Dart ⊕ Bool → K.Dart} {ιD : K₁.Dart ⊕ Bool → K'.Dart} {word : J → List α}
  {L : List α} {Pl : MergePlan word L} {a b : ι₁} {cell : J → K'.OrdTriangle}
  {cell' : J → K.OrdTriangle}
  {keep : {f : K₁.OrdTriangle ⊕ ι₁ // f ≠ Sum.inr b} → K'.OrdTriangle ⊕ ι'}
  {keep' : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr (j₁ b)} → K.OrdTriangle ⊕ ι}
  {em : K₁.OrdEdge ⊕ PUnit.{1} → K'.OrdEdge} {em' : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}
  (h : IsBandBeside hU hV jb j emb' emb ιD' ιD)
  (hs : IsBandGluing Pl U₁ T₁ a b j emb cell ιD keep em)
  (hb : IsBandGluing Pl U T (j₁ a) (j₁ b) jb emb' cell' ιD' keep' em')
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] in
/-- Two morphisms with equal casts have equal casts to any object. -/
theorem comp_eqToHom_eq_comp_eqToHom {X A B D W : C} {x : X ⟶ A} {z : X ⟶ D} {p : A = B}
    {q : D = B} (h : x ≫ eqToHom p = z ≫ eqToHom q) (p' : A = W) (q' : D = W) :
    x ≫ eqToHom p' = z ≫ eqToHom q' := by
  subst p'
  subst q
  subst p
  simpa using h

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] [IsSpherical C]
  [IsFusion k C] in
include hU in
/-- Two families of vertices as one of the union. -/
theorem exists_union_tprod (Y₀ : ι₀ → Center C) {l : K₀.OrdEdge → SimpleClass C}
    {l₁ : K₁.OrdEdge → SimpleClass C} {l₂ : KS.OrdEdge → SimpleClass C}
    (h₁ : ∀ e, l₁ e = l (hU.left.embedding.edge e))
    (h₂ : ∀ e, l₂ e = l (hU.right.embedding.edge e))
    (ψ₁ : ∀ f, 𝟙_ C ⟶ cellWord U₁.toMap U₁.orientation U₁.base (U₁.colours (Y₀ ∘ j₁)) l₁ f)
    (ψ₂ : ∀ f, 𝟙_ C ⟶ cellWord S.toMap S.orientation S.base (S.colours (Y₀ ∘ j₂)) l₂ f) :
    ∃ x : ∀ f, 𝟙_ C ⟶ cellWord U.toMap U.orientation U.base (U.colours Y₀) l f,
      hU.spaceUnion k Y₀
          (discLabelIncl k U₁.toMap U₁.orientation U₁.base (U₁.colours (Y₀ ∘ j₁)) l₁
              (PiTensorProduct.tprod k ψ₁) ⊗ₜ
            discLabelIncl k S.toMap S.orientation S.base (S.colours (Y₀ ∘ j₂)) l₂
              (PiTensorProduct.tprod k ψ₂)) =
        discLabelIncl k U.toMap U.orientation U.base (U.colours Y₀) l
          (PiTensorProduct.tprod k x) ∧
      (∀ f p, x (hU.left.embedding.face f) ≫ eqToHom p = ψ₁ f) ∧
      ∀ f p, x (hU.right.embedding.face f) ≫ eqToHom p = ψ₂ f := by
  have : Finite (K₀.OrdTriangle ⊕ ι₀) := Finite.of_surjective _ U.toMap.face_surjective
  have hX₁ : ∀ e, (l₁ e).out = (l (hU.left.embedding.edge e)).out :=
    fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e)
  have hX₂ : ∀ e, (l₂ e).out = (l (hU.right.embedding.edge e)).out :=
    fun e => congrArg (fun i : SimpleClass C => i.out) (h₂ e)
  obtain ⟨x, hx₁, hx₂⟩ := ShortProofs.TuraevViro.exists_eq_of_bijective_elim
    hU.isUnion_embedding.face (N := fun f => 𝟙_ C ⟶ discWord (U.colours Y₀ f)
      (boundaryWord U.toMap U.orientation U.base.1 (fun e => (l e).out) f))
    (fun f => hU.left.embedding.factorMap (X := fun e => (l e).out) hX₁
      (hU.left.colours_eq Y₀) k f (ψ₁ f))
    (fun f => hU.right.embedding.factorMap (X := fun e => (l e).out) hX₂
      (hU.right.colours_eq Y₀) k f (ψ₂ f))
  refine ⟨x, ?_, fun f p => ?_, fun f p => ?_⟩
  · refine (CellEmbedding.spaceUnion_incl hU.isUnion_embedding k (hU.left.colours_eq Y₀)
      (hU.right.colours_eq Y₀) h₁ h₂ _ _).trans (congrArg _ ?_)
    exact ShortProofs.TuraevViro.tensorUnion_tprod hU.isUnion_embedding.face _ _ ψ₁ ψ₂ x hx₁ hx₂
  · rw [hx₁ f]
    simp [CellEmbedding.factorMap]
  · rw [hx₂ f]
    simp [CellEmbedding.factorMap]

section Summand

variable {Y₀ : ι₀ → Center C} {l : K₀.OrdEdge → SimpleClass C}
  {ψ₁ : ∀ f, 𝟙_ C ⟶ cellWord U₁.toMap U₁.orientation U₁.base (U₁.colours (Y₀ ∘ j₁))
    (fun e => l (hU.left.embedding.edge e)) f}
  {ψ₂ : ∀ f, 𝟙_ C ⟶ cellWord S.toMap S.orientation S.base (S.colours (Y₀ ∘ j₂))
    (fun e => l (hU.right.embedding.edge e)) f}
  {x : ∀ f, 𝟙_ C ⟶ cellWord U.toMap U.orientation U.base (U.colours Y₀) l f}
  (hx₁ : ∀ f p, x (hU.left.embedding.face f) ≫ eqToHom p = ψ₁ f)
  (hx₂ : ∀ f p, x (hU.right.embedding.face f) ≫ eqToHom p = ψ₂ f)
  {κ : SimpleClass C} {μ : α → SimpleClass C}
  {χ : ∀ i, 𝟙_ C ⟶ listObj (fun y => signed (T₁.orientation.1 (emb y)) (μ y).out) (word i)}
  {lab : K.OrdEdge → SimpleClass C}
  {Z₁ : ∀ f, 𝟙_ C ⟶ cellWord T₁.toMap T₁.orientation T₁.base (T₁.colours ((Y₀ ∘ j₁) ∘ j))
    (fun e => lab (hV.left.embedding.edge e)) f}
  (hem : ∀ s, lab (hV.left.embedding.edge (em s)) =
    Sum.elim (fun e => l (hU.left.embedding.edge e)) (fun _ => κ) s)
  (hlab : ∀ e, lab (hV.right.embedding.edge e) = l (hU.right.embedding.edge e))
  (hl : ∀ y, lab (hV.left.embedding.edge (T₁.toMap.edge (emb y))) = μ y)
  (hZb : ∀ i p, Z₁ (Sum.inl (cell i)) ≫ eqToHom p = χ i)
  (hZk : ∀ (f : {f : K₁.OrdTriangle ⊕ ι₁ // f ≠ Sum.inr b}) (_ : f.1 ≠ Sum.inr a) p,
    Z₁ (keep f) ≫ eqToHom p = ψ₁ f.1)
  {Z : ∀ f, 𝟙_ C ⟶ cellWord T.toMap T.orientation T.base (T.colours (Y₀ ∘ jb)) lab f}
  (hz₁ : ∀ f {W : C} (p : cellWord T.toMap T.orientation T.base (T.colours (Y₀ ∘ jb)) lab
      (hV.left.embedding.face f) = W) (q : cellWord T₁.toMap T₁.orientation T₁.base
        (T₁.colours ((Y₀ ∘ j₁) ∘ j)) (fun e => lab (hV.left.embedding.edge e)) f = W),
    Z (hV.left.embedding.face f) ≫ eqToHom p = Z₁ f ≫ eqToHom q)
  (hz₂ : ∀ f p, Z (hV.right.embedding.face f) ≫ eqToHom p = ψ₂ f)
  (hκ : ∀ y ∈ L, ιD' (Sum.inr false) = emb' y → μ y = κ)

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
include h hs hb hx₁ hx₂ hem hlab hl hZb hZk hz₁ hz₂ hκ in
/-- A summand of the part, united with the bystander, is one of the union. -/
theorem IsBandBeside.summand_union :
    (∀ s, lab (em' s) = Sum.elim l (fun _ => κ) s) ∧
      (∀ y, lab (T.toMap.edge (emb' y)) = μ y) ∧
      (∀ i p, Z (Sum.inl (cell' i)) ≫ eqToHom p = χ i) ∧
      ∀ (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr (j₁ b)}) (_ : f.1 ≠ Sum.inr (j₁ a)) p,
        Z (keep' f) ≫ eqToHom p = x f.1 := by
  have hband : ∀ y, lab (T.toMap.edge (emb' y)) = μ y := fun y => by
    rw [h.band]
    exact (congrArg lab (hV.left.embedding.map_edge (emb y)).symm).trans (hl y)
  have hcolours : (Y₀ ∘ j₁) ∘ j = (Y₀ ∘ jb) ∘ j₁' :=
    funext fun e => congrArg Y₀ (h.discs_part e).symm
  have q₁ : ∀ f, cellWord T₁.toMap T₁.orientation T₁.base (T₁.colours ((Y₀ ∘ j₁) ∘ j))
      (fun e => lab (hV.left.embedding.edge e)) f =
        cellWord T.toMap T.orientation T.base (T.colours (Y₀ ∘ jb)) lab
          (hV.left.embedding.face f) := fun f => by
    rw [hcolours]
    exact hV.left.embedding.discWord_eq (X := fun e => (lab e).out) (fun _ => rfl)
      (hV.left.colours_eq _) f
  refine ⟨fun s => ?_, hband, fun i p => ?_, fun f hf p => ?_⟩
  · rcases s with e | e
    · obtain ⟨e₁ | e₂, rfl⟩ := hU.isUnion_embedding.edge.2 e
      · obtain ⟨d, rfl⟩ := U₁.toMap.edge_surjective e₁
        show lab (em' (Sum.inl (hU.left.embedding.edge (U₁.toMap.edge d)))) = _
        rw [hU.left.embedding.map_edge]
        refine (congrArg lab (hb.isMerged.edge_apply (Sum.inl (hU.left.mapDart d)))).trans ?_
        rw [h.old]
        refine (congrArg lab (hV.left.embedding.map_edge (ιD (Sum.inl d))).symm).trans ?_
        rw [← hs.isMerged.edge_apply (Sum.inl d)]
        exact hem (Sum.inl (U₁.toMap.edge d))
      · obtain ⟨d, rfl⟩ := S.toMap.edge_surjective e₂
        show lab (em' (Sum.inl (hU.right.embedding.edge (S.toMap.edge d)))) = _
        rw [hU.right.embedding.map_edge]
        refine (congrArg lab (hb.isMerged.edge_apply (Sum.inl (hU.right.mapDart d)))).trans ?_
        rw [h.bystander]
        exact (congrArg lab (hV.right.embedding.map_edge d).symm).trans (hlab _)
    · obtain ⟨y, hy, he⟩ := hb.exists_inr false
      refine Eq.trans ?_ (hκ y hy he)
      rw [← hband y, ← he]
      exact congrArg lab (hb.isMerged.edge_apply (Sum.inr false))
  · refine comp_eqToHom_congr Z (f := hV.left.embedding.face (Sum.inl (cell i)))
      (congrArg Sum.inl (h.mapTriangle_cell hs hb i)) (fun p => ?_) p
    have q := (q₁ (Sum.inl (cell i))).trans p
    rw [← hZb i q, hz₁ _ p q]
  · obtain ⟨f, hfb⟩ := f
    obtain ⟨f₁ | f₂, rfl⟩ := hU.isUnion_embedding.face.2 f
    · have ha : f₁ ≠ Sum.inr a := fun e => hf (congrArg hU.left.embedding.face e)
      have hb' : f₁ ≠ Sum.inr b := fun e => hfb (congrArg hU.left.embedding.face e)
      obtain ⟨_, -, he⟩ := h.keep_part hs hb ⟨f₁, hb'⟩ ha
      have q : cellWord U.toMap U.orientation U.base (U.colours Y₀) l
          (hU.left.embedding.face f₁) = cellWord U₁.toMap U₁.orientation U₁.base
            (U₁.colours (Y₀ ∘ j₁)) (fun e => l (hU.left.embedding.edge e)) f₁ :=
        (hU.left.embedding.discWord_eq (X := fun e => (l e).out) (fun _ => rfl)
          (hU.left.colours_eq Y₀) f₁).symm
      refine comp_eqToHom_congr Z he.symm (fun p => ?_) p
      refine comp_eqToHom_of_comp_eqToHom (r := p.trans q) (q := q) ?_ p
      rw [hz₁ _ (p.trans q) ((q₁ (keep ⟨f₁, hb'⟩)).trans (p.trans q)), hZk ⟨f₁, hb'⟩ ha]
      exact (hx₁ f₁ q).symm
    · obtain ⟨_, -, he⟩ := h.keep_bystander hb f₂
      have q : cellWord U.toMap U.orientation U.base (U.colours Y₀) l
          (hU.right.embedding.face f₂) = cellWord S.toMap S.orientation S.base
            (S.colours (Y₀ ∘ j₂)) (fun e => l (hU.right.embedding.edge e)) f₂ :=
        (hU.right.embedding.discWord_eq (X := fun e => (l e).out) (fun _ => rfl)
          (hU.right.colours_eq Y₀) f₂).symm
      refine comp_eqToHom_congr Z he.symm (fun p => ?_) p
      exact comp_eqToHom_of_comp_eqToHom ((hz₂ f₂ (p.trans q)).trans (hx₂ f₂ q).symm) p

end Summand

include h hs hb in
/-- **A band commutes with the union with a bystander.** -/
theorem IsBandBeside.bandMap_comp_spaceUnion (hall : ∀ i, i ∈ Pl.faces)
    (hcov : ∀ y, ∃ i, y ∈ word i) (hsp : Pl.spokes ≠ []) (Y₀ : ι₀ → Center C)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (π : Y₀ (j₁ b) ⊗ Y₀ (j₁ a) ⟶ 𝟙_ (Center C)) :
    hb.bandMap k hsp Y₀ r π ∘ₗ hU.spaceUnion k Y₀ =
      hV.spaceUnion k (Y₀ ∘ jb) ∘ₗ TensorProduct.map
        (spaceCast k T₁ (funext fun e => congrArg Y₀ (h.discs_part e).symm :
            (Y₀ ∘ j₁) ∘ j = (Y₀ ∘ jb) ∘ j₁') ∘ₗ hs.bandMap k hsp (Y₀ ∘ j₁) r π)
        (spaceCast k S (funext fun e => congrArg Y₀ (h.discs_bystander e).symm :
            Y₀ ∘ j₂ = (Y₀ ∘ jb) ∘ j₂')) := by
  classical
  refine CellEmbedding.spaceUnion_hom_ext k fun l₁ y₁ l₂ y₂ => ?_
  induction y₁ using PiTensorProduct.induction_on with
  | add y y' hy hy' => simp only [map_add, TensorProduct.add_tmul, hy, hy']
  | smul_tprod c₁ ψ₁ =>
  induction y₂ using PiTensorProduct.induction_on with
  | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
  | smul_tprod c₂ ψ₂ =>
    simp only [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    congr 2
    have : Finite (K₁.OrdTriangle ⊕ ι₁) := Finite.of_surjective _ U₁.toMap.face_surjective
    let _ := Fintype.ofFinite (K₁.OrdTriangle ⊕ ι₁)
    by_cases hψ : ∀ f, ψ₁ f ≠ 0
    swap
    · obtain ⟨f, hf⟩ := not_forall_not.1 hψ
      rw [MultilinearMap.map_coord_zero _ f hf, map_zero, TensorProduct.zero_tmul, map_zero,
        map_zero]
    have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    let _ := Fintype.ofFinite (SimpleClass C)
    obtain ⟨l, h₁, h₂⟩ : ∃ l : K₀.OrdEdge → SimpleClass C,
        (∀ e, l₁ e = l (hU.left.embedding.edge e)) ∧
          ∀ e, l₂ e = l (hU.right.embedding.edge e) :=
      ⟨(CellEmbedding.splitEdges hU.isUnion_embedding _).symm (l₁, l₂),
        fun e => (CellEmbedding.splitEdges_symm_fst hU.isUnion_embedding (l₁, l₂) e).symm,
        fun e => (CellEmbedding.splitEdges_symm_snd hU.isUnion_embedding (l₁, l₂) e).symm⟩
    obtain rfl : l₁ = fun e => l (hU.left.embedding.edge e) := funext h₁
    obtain rfl : l₂ = fun e => l (hU.right.embedding.edge e) := funext h₂
    obtain ⟨x, hx, hx₁, hx₂⟩ := exists_union_tprod (hU := hU) k Y₀ (fun _ => rfl) (fun _ => rfl)
      ψ₁ ψ₂
    choose μ hμ using fun κ : SimpleClass C =>
      haveI : Nonempty (SimpleClass C) := ⟨κ⟩
      hs.exists_colours (Sum.elim (fun e => l (hU.left.embedding.edge e)) fun _ => κ)
    have wd := fun κ => hs.word_tube (Y₀ ∘ j₁)
      (fun e => (Sum.elim (fun e => l (hU.left.embedding.edge e)) (fun _ => κ) e).out) _
      (fun _ => rfl) (fun x => (μ κ x).out) fun z x hx hz =>
        congrArg (fun i : SimpleClass C => i.out) (hμ κ z x hx hz)
    let t := fun κ => (r.1 κ • tubeVertex U₁.orientation hs.ne (U₁.colours (Y₀ ∘ j₁))
      (fun e => (Sum.elim (fun e => l (hU.left.embedding.edge e)) (fun _ => κ) e).out) rfl rfl π
      (ψ₁ (Sum.inr a)) (ψ₁ (Sum.inr b))) ≫ eqToHom (wd κ)
    let ex := fun κ => (hs.exists_expansion k hsp (Y₀ ∘ j₁) r _ ψ₁ _ (fun _ => rfl)
      (fun f _ _ => hψ f) κ (μ κ) (hμ κ) (t κ)).some
    choose lab₁ Z₁ hem hl hZb hZk using fun κ i =>
      hs.exists_summand (Y₀ ∘ j₁) _ ψ₁ _ (fun _ => rfl) hall hcov κ (μ κ) (hμ κ)
        ((ex κ).label i) ((ex κ).label_eq i) ((ex κ).label_spoke i) ((ex κ).vertex i)
    choose lab hlab₁ hlab₂ using fun κ i => (⟨_,
      fun e => (CellEmbedding.splitEdges_symm_fst hV.isUnion_embedding
        (lab₁ κ i, fun e => l (hU.right.embedding.edge e)) e).symm,
      fun e => (CellEmbedding.splitEdges_symm_snd hV.isUnion_embedding
        (lab₁ κ i, fun e => l (hU.right.embedding.edge e)) e).symm⟩ :
      ∃ lab : K.OrdEdge → SimpleClass C, (∀ e, lab₁ κ i e = lab (hV.left.embedding.edge e)) ∧
        ∀ e, l (hU.right.embedding.edge e) = lab (hV.right.embedding.edge e))
    have hc₁ : (Y₀ ∘ j₁) ∘ j = (Y₀ ∘ jb) ∘ j₁' :=
      funext fun e => congrArg Y₀ (h.discs_part e).symm
    have hc₂ : Y₀ ∘ j₂ = (Y₀ ∘ jb) ∘ j₂' :=
      funext fun e => congrArg Y₀ (h.discs_bystander e).symm
    choose Z hZ hz₁ hz₂ using fun κ i => exists_union_tprod (hU := hV) k (Y₀ ∘ jb)
      (hlab₁ κ i) (hlab₂ κ i) (fun f => Z₁ κ i f ≫ eqToHom (by rw [hc₁]))
      (fun f => ψ₂ f ≫ eqToHom (by rw [hc₂]))
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
    rw [hs.bandMap_eq_sum k hsp (Y₀ ∘ j₁) r π _ ψ₁ _ (fun _ => rfl) μ hμ t (fun _ _ => rfl) ex
      lab₁ hem hl Z₁ hZb hZk, hx]
    simp only [map_sum, map_smul, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
    refine Eq.trans ?_ (Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun i _ =>
      congrArg ((ex κ).coeff i • ·) ((congrArg (hV.spaceUnion k (Y₀ ∘ jb))
        (congrArg₂ (· ⊗ₜ[k] ·) (spaceCast_discLabelIncl k hc₁ (lab₁ κ i) (Z₁ κ i))
          (spaceCast_discLabelIncl k hc₂ _ ψ₂))).trans (hZ κ i))).symm
    have hdart : ∀ y, T.orientation.1 (emb' y) = T₁.orientation.1 (emb y) := fun y => by
      rw [h.band]
      exact (hV.left.embedding.map_orientation (emb y)).symm
    have hμ' : ∀ κ z y, y ∈ L → ιD' z = emb' y →
        μ κ y = Sum.elim l (fun _ => κ) ((tubeMap U.toMap U.base hb.ne).edge z) := by
      intro κ z y hy hz
      obtain ⟨w, hw, hw'⟩ := hs.isMerged.exists_side hy
      obtain rfl : z = Sum.map hU.left.mapDart id w := hb.isMerged.injective
        (by rw [hz, h.side_eq hs hb hw, hw', h.band])
      rw [hμ κ w y hy hw']
      rcases w with q | q
      · exact congrArg l (hU.left.embedding.map_edge q)
      · rfl
    have hleg : ∀ e : ι₁,
        (walk U₁.toMap (U₁.base.1 (Sum.inr e))).map (leg U₁.toMap U₁.orientation fun s =>
          (l (hU.left.embedding.edge s)).out) =
        (walk U.toMap (U.base.1 (Sum.inr (j₁ e)))).map
          (leg U.toMap U.orientation fun s => (l s).out) := fun e => by
      have hw : (walk U₁.toMap (U₁.base.1 (Sum.inr e))).map hU.left.mapDart =
          walk U.toMap (U.base.1 (Sum.inr (j₁ e))) := hU.left.embedding.walk_map (Sum.inr e)
      rw [← hw, List.map_map]
      apply List.map_congr_left
      intro d _
      exact hU.left.embedding.leg_eq (X₁ := fun s => (l (hU.left.embedding.edge s)).out)
        (X := fun s => (l s).out) (fun _ => rfl) d
    have hkept : ∀ e : ι₁, ∃ p, x (Sum.inr (j₁ e)) = ψ₁ (Sum.inr e) ≫ eqToHom p := fun e =>
      exists_eqToHom_of_comp_eqToHom (hx₁ (Sum.inr e)
        (hU.left.embedding.discWord_eq (X := fun s => (l s).out) (fun _ => rfl)
          (hU.left.colours_eq Y₀) (Sum.inr e)).symm)
    have ht : ∀ κ p, (r.1 κ • tubeVertex U.orientation hb.ne (U.colours Y₀)
        (fun e => (Sum.elim l (fun _ => κ) e).out) rfl rfl π
        (x (Sum.inr (j₁ a))) (x (Sum.inr (j₁ b)))) ≫ eqToHom p = t κ := fun κ p => by
      obtain ⟨u, hu⟩ := tubeVertex_congr U₁.orientation hs.ne U.orientation hb.ne
        (U₁.colours (Y₀ ∘ j₁)) (U.colours Y₀)
        (fun e => (Sum.elim (fun e => l (hU.left.embedding.edge e)) (fun _ => κ) e).out)
        (fun e => (Sum.elim l (fun _ => κ) e).out) (hleg a) (hleg b) rfl rfl rfl rfl rfl π
        (ψ₁ (Sum.inr a)) (ψ₁ (Sum.inr b)) (x (Sum.inr (j₁ a))) (x (Sum.inr (j₁ b)))
        (hkept a) (hkept b)
      rw [hu]
      simp [t]
    have hsum := fun κ i => h.summand_union hs hb (x := x) (κ := κ) (Z₁ := fun f => Z₁ κ i f ≫
        eqToHom (congrArg (fun m => cellWord T₁.toMap T₁.orientation T₁.base
          (T₁.colours ((Y₀ ∘ j₁) ∘ j)) m f) (funext (hlab₁ κ i))))
      hx₁ hx₂ (fun s => (hlab₁ κ i (em s)).symm.trans (hem κ i s))
      (fun e => (hlab₂ κ i e).symm) (fun y => (hlab₁ κ i _).symm.trans (hl κ i y))
      (fun j p => by
        rw [Category.assoc, eqToHom_trans]
        exact hZb κ i j _)
      (fun f hf p => by
        rw [Category.assoc, eqToHom_trans]
        exact hZk κ i f hf _)
      (Z := Z κ i) (fun f W p q => by
        rw [Category.assoc, eqToHom_trans]
        exact comp_eqToHom_eq_comp_eqToHom (hz₁ κ i f ((p.trans q.symm).trans
          (by rw [← hc₁, funext (hlab₁ κ i)]))) p _)
      (fun f p => (comp_eqToHom_eq_comp_eqToHom (hz₂ κ i f (p.trans (by rw [hc₂]))) p rfl).trans
        (Category.comp_id _))
      fun y hy he => ((ex κ).label_eq i y hy).trans (hμ' κ _ y hy he)
    exact hb.bandMap_eq_sum k hsp Y₀ r π l x _ hdart μ hμ' t ht ex lab
      (fun κ i => (hsum κ i).1) (fun κ i => (hsum κ i).2.1) Z (fun κ i => (hsum κ i).2.2.1)
      (fun κ i => (hsum κ i).2.2.2)

end TuraevViro.Excision
