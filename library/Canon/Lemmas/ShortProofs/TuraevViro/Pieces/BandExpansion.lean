/-
Expansions of a vertex of a merged band into vertices of the band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandErasure
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.FaceSwap
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.SwapMerge

/-!
# Expansions of a band

A vertex of the 2-cell of a merged band is a combination of merged vertices of the band, weighted
by the erased colours.  Such an expansion lives on the darts of the plan alone; it determines the
inverse of merging the band at the states whose other 2-cells are arbitrary.

## Main definitions

* `TuraevViro.Excision.MergePlan.Expansion`: an expansion.

## Main results

* `TuraevViro.Excision.MergePlan.nonempty_expansion`: **expansions exist**.
* `TuraevViro.Excision.MergePlan.exists_labels`, `TuraevViro.Excision.MergePlan.exists_vertices`:
  the labellings and vertices of the band inside a decomposition.
* `TuraevViro.Excision.MergePlan.map_sum_expansion`: **an expansion merges to its vertex**.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t s

noncomputable section

namespace TuraevViro.Excision.MergePlan

variable {α : Type t} {J : Type s} {word : J → List α} {L : List α}

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Products along lists with one image and equal objects over equal images agree. -/
theorem listObj_eq_of_map_map {A B K : Type t} {f : A → K} {g : B → K} {P : A → C} {Q : B → C} :
    ∀ {a : List A} {b : List B}, a.map f = b.map g →
      (∀ x ∈ a, ∀ y ∈ b, f x = g y → P x = Q y) → listObj P a = listObj Q b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | x :: a, y :: b, h, hPQ => by
    obtain ⟨h₀, h₁⟩ := List.cons.inj h
    exact congrArg₂ (fun X Y : C => X ⊗ Y) (hPQ x List.mem_cons_self y List.mem_cons_self h₀)
      (listObj_eq_of_map_map h₁ fun u hu w hw =>
        hPQ u (List.mem_cons_of_mem _ hu) w (List.mem_cons_of_mem _ hw))

/-- Equal colours of the sides of a word give the word. -/
theorem word_congr [RightRigidCategory C] {σ : α → Bool} {X X' : α → C} {l : List α}
    (h : ∀ x ∈ l, X x = X' x) :
    listObj (fun x => signed (σ x) (X x)) l = listObj (fun x => signed (σ x) (X' x)) l :=
  listObj_eq_of_map_map rfl fun x hx y _ hxy => by rw [show y = x from hxy.symm, h x hx]

end Words

section Sides

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {P : MergePlan word L}
  {M : CombinatorialMapB D V E F} {base : F → D} {emb : α → D} {cell : J → F}
  (hP : P.IsBand M base emb cell) (hall : ∀ j, j ∈ P.faces) (hcov : ∀ x, ∃ j, x ∈ word j)

include hall hcov in
/-- A side of the band is a side of the merged 2-cell or of an erased edge. -/
theorem mem_or_spoke (x : α) : x ∈ L ∨ ∃ p ∈ P.spokes, x = p.1 ∨ x = p.2 := by
  obtain ⟨j, hx⟩ := hcov x
  have := (P.flatMap_word_perm.mem_iff).1 (List.mem_flatMap.2 ⟨j, hall j, hx⟩)
  rcases List.mem_append.1 this with h | h
  · exact Or.inl h
  · obtain ⟨p, hp, hp'⟩ := List.mem_flatMap.1 h
    exact Or.inr ⟨p, hp, by simpa using hp'⟩

include hP hall hcov in
/-- The band has no side twice. -/
theorem IsBand.injective_emb (hbase : ∀ f, M.face (base f) = f) : Function.Injective emb := by
  intro x y h
  have hmem : ∀ z, z ∈ L ++ P.spokes.flatMap fun p => [p.1, p.2] := fun z => by
    obtain ⟨j, hz⟩ := hcov z
    exact (P.flatMap_word_perm.mem_iff).1 (List.mem_flatMap.2 ⟨j, hall j, hz⟩)
  exact List.inj_on_of_nodup_map (hP.nodup_sides hbase) (hmem x) (hmem y) h

variable {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'} {ι : D' → D} {f₀ : F'}
  {keep : F' → F} {em : E' → E}

/-- The sides of a merged 2-cell are those of the list of the plan. -/
theorem IsMerged.exists_side (h : P.IsMerged M base emb cell M' base' ι f₀ keep em) {x : α}
    (hx : x ∈ L) : ∃ z ∈ walk M' (base' f₀), ι z = emb x := by
  have := List.mem_map_of_mem (f := emb) hx
  rw [← h.walk_merged] at this
  obtain ⟨z, hz, hz'⟩ := List.mem_map.1 this
  exact ⟨z, hz, hz'⟩

include hP hall hcov in
/-- **The labellings of the band inside the decomposition.** -/
theorem exists_labels {S : Type*} (hbase : ∀ f, M.face (base f) = f)
    (h : P.IsMerged M base emb cell M' base' ι f₀ keep em) (m : E' → S) (lab : α → S)
    (hL : ∀ z x, x ∈ L → ι z = emb x → lab x = m (M'.edge z))
    (hS : ∀ p ∈ P.spokes, lab p.1 = lab p.2) :
    ∃ l : E → S, (∀ e, l (em e) = m e) ∧ ∀ x, l (M.edge (emb x)) = lab x := by
  have hmem : ∀ {z x}, M.edge (ι z) = M.edge (emb x) →
      x ∈ L ∧ lab x = m (M'.edge z) := fun {z x} he => by
    obtain ⟨z', hz', hze⟩ : ∃ z', ι z' = emb x ∧ M'.edge z' = M'.edge z := by
      rcases (M.edge_eq_iff _ _).1 he with hd | hd
      · exact ⟨z, hd.symm, rfl⟩
      · exact ⟨M'.flip z, (h.flip_apply z).trans hd.symm,
          ((M'.edge_eq_iff _ _).2 (Or.inr rfl)).symm⟩
    have hxL : x ∈ L := by
      refine (mem_or_spoke hall hcov x).resolve_right ?_
      rintro ⟨p, hp, hxp⟩
      have hr : ι z' ∈ Set.range ι := ⟨z', rfl⟩
      rw [h.range_eq] at hr
      rcases hxp with rfl | rfl
      exacts [(hr p hp).1 hz', (hr p hp).2 hz']
    exact ⟨hxL, (hL z' x hxL hz').trans (congrArg m hze)⟩
  have key : ∀ e, ∃ v, (∀ e', em e' = e → m e' = v) ∧ ∀ x, M.edge (emb x) = e → lab x = v := by
    intro e
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    by_cases hd : d ∈ Set.range ι
    · obtain ⟨z, rfl⟩ := hd
      refine ⟨m (M'.edge z), fun e' he' => ?_, fun x hx => (hmem hx.symm).2⟩
      obtain ⟨z', rfl⟩ := M'.edge_surjective e'
      rw [h.edge_apply] at he'
      refine congrArg m ((M'.edge_eq_iff _ _).2 ?_)
      rcases (M.edge_eq_iff _ _).1 he' with hd | hd
      · exact Or.inl (h.injective hd)
      · exact Or.inr (h.injective (hd.trans (h.flip_apply z').symm))
    · obtain ⟨p, hp, hdp⟩ : ∃ p ∈ P.spokes, d = emb p.1 ∨ d = emb p.2 := by
        rw [h.range_eq] at hd
        simp only [Set.mem_ofPred_eq, not_forall] at hd
        obtain ⟨p, hp, hd⟩ := hd
        exact ⟨p, hp, by tauto⟩
      refine ⟨lab p.1, fun e' he' => ?_, fun x hx => ?_⟩
      · obtain ⟨z, rfl⟩ := M'.edge_surjective e'
        rw [h.edge_apply] at he'
        exfalso
        rcases (M.edge_eq_iff _ _).1 he' with he | he
        · exact hd ⟨z, he.symm⟩
        · exact hd ⟨M'.flip z, (h.flip_apply z).trans he.symm⟩
      · have hx' : emb x = emb p.1 ∨ emb x = emb p.2 := by
          have hfl := hP.flip_eq p hp
          rcases (M.edge_eq_iff _ _).1 hx with he | he <;> rcases hdp with hp' | hp'
          · exact Or.inl (he.symm.trans hp')
          · exact Or.inr (he.symm.trans hp')
          · refine Or.inr ?_
            rw [← hfl, ← hp', he, M.flip_flip]
          · refine Or.inl ?_
            apply M.flip.injective
            rw [hfl, ← hp', he]
        rcases hx' with hx' | hx'
        · rw [hP.injective_emb hall hcov hbase hx']
        · rw [hP.injective_emb hall hcov hbase hx', hS p hp]
  choose l hl hl' using key
  exact ⟨l, fun e' => (hl _ e' rfl).symm, fun x => (hl' _ x rfl).symm⟩

/-- The word of the merged 2-cell at given colours of the sides of the list of the plan. -/
theorem IsMerged.word_target {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {o : Orientation M} {o' : Orientation M'}
    (h : P.IsMerged M base emb cell M' base' ι f₀ keep em) (ho : ∀ x, o'.1 x = o.1 (ι x))
    {m : E' → C} {μ : α → C} (hμ : ∀ z x, x ∈ L → ι z = emb x → μ x = m (M'.edge z)) :
    listObj (fun x => signed (o.1 (emb x)) (μ x)) L = boundaryWord M' o' base' m f₀ :=
  listObj_eq_of_map_map h.walk_merged.symm fun x hx z _ he => by
    simp only [leg, hμ z x hx he.symm, ho z, ← he]

end Sides

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- An expansion of the vertex `t` of the merged 2-cell: colours of the erased edges and vertices
of the band whose merged vertices add up to `t`, with the weights `r` of the erased colours. -/
structure Expansion (P : MergePlan word L) (r : SimpleClass C → k) (σ : α → Bool)
    (μ : α → SimpleClass C)
    (t : 𝟙_ C ⟶ listObj (fun x => signed (σ x) (μ x).out) L) where
  /-- The number of the summands. -/
  size : ℕ
  /-- The coefficients. -/
  coeff : Fin size → k
  /-- The colours of the sides. -/
  label : Fin size → α → SimpleClass C
  label_eq : ∀ i, ∀ x ∈ L, label i x = μ x
  label_spoke : ∀ i, ∀ p ∈ P.spokes, label i p.1 = label i p.2
  /-- The vertices of the band. -/
  vertex : ∀ i j, 𝟙_ C ⟶ listObj (fun x => signed (σ x) (label i x).out) (word j)
  sum_eq : ∑ i, coeff i • (P.spokes.map fun p => r (label i p.1)).prod •
    (P.vertex σ (fun x => (label i x).out) (vertex i) ≫
      eqToHom (word_congr fun x hx => congrArg (fun c : SimpleClass C => c.out)
        (label_eq i x hx))) = t

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {P : MergePlan word L}
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M}
  {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {emb : α → D} {cell : J → F} {ι : D' → D}
  {f₀ : F'} {keep : F' → F} {em : E' → E} {hP : P.IsBand M base.1 emb cell}
  {h : P.IsMerged M base.1 emb cell M' base'.1 ι f₀ keep em} {ho : ∀ x, o'.1 x = o.1 (ι x)}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {hY₀ : Y' f₀ = none}
  {hYk : ∀ f, f ≠ f₀ → Y' f = Y (keep f)} {r : SimpleClass C → k}
  (T : extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M' o' base' Y')
  (hT : ∀ (l : E → SimpleClass C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)),
    T (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      (P.spokes.map fun p => r (l (M.edge (emb p.1)))).prod •
        discLabelIncl k M' o' base' Y' (fun e => l (em e)) (PiTensorProduct.tprod k
          (mergedVertices ho hP h Y hY₀ hYk (fun e => (l e).out) ψ)))
  {m : E' → SimpleClass C} {μ : α → SimpleClass C}
  (hμ : ∀ z x, x ∈ L → ι z = emb x → μ x = m (M'.edge z))

include hT hμ in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- **Expansions exist**, when merging is onto and the other 2-cells carry nonzero vertices. -/
theorem nonempty_expansion (hsurj : Function.Surjective T)
    (z : ∀ f, 𝟙_ C ⟶ cellWord M' o' base' Y' m f) (hz : ∀ f, f ≠ f₀ → z f ≠ 0)
    (t : 𝟙_ C ⟶ listObj (fun x => signed (o.1 (emb x)) (μ x).out) L) :
    Nonempty (Expansion k P r (fun x => o.1 (emb x)) μ t) := by
  classical
  let S : Set (𝟙_ C ⟶ listObj (fun x => signed (o.1 (emb x)) (μ x).out) L) :=
    {u | ∃ (lab : α → SimpleClass C) (hL : ∀ x ∈ L, lab x = μ x)
      (_ : ∀ p ∈ P.spokes, lab p.1 = lab p.2)
      (χ : ∀ j, 𝟙_ C ⟶ listObj (fun x => signed (o.1 (emb x)) (lab x).out) (word j)),
      u = (P.spokes.map fun p => r (lab p.1)).prod •
        (P.vertex (fun x => o.1 (emb x)) (fun x => (lab x).out) χ ≫
          eqToHom (word_congr fun x hx => congrArg (fun c : SimpleClass C => c.out) (hL x hx)))}
  suffices ht : t ∈ Submodule.span k S by
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 ht
    choose lab hL hS χ hu using fun i => (g i).2
    exact ⟨⟨n, c, lab, hL, hS, χ, (Finset.sum_congr rfl fun i _ => by rw [← hu i]).trans hg⟩⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ t).1 fun θ hθ => ?_
  rw [Submodule.mem_dualAnnihilator] at hθ
  have : Finite F' := Finite.of_surjective _ M'.face_surjective
  let _ := Fintype.ofFinite F'
  have hw := h.word_target (m := fun e => (m e).out) (μ := fun x => (μ x).out) ho
    fun z x hx he => congrArg (fun c : SimpleClass C => c.out) (hμ z x hx he)
  have hcell : cellWord M' o' base' Y' m f₀ = listObj (fun x => signed (o.1 (emb x)) (μ x).out) L :=
    (discWord_of_eq_none hY₀ _).trans hw.symm
  have hdual : ∀ f : {f : F' // f ≠ f₀}, ∃ φ : Module.Dual k (𝟙_ C ⟶ cellWord M' o' base' Y' m f.1),
      φ (z f.1) ≠ 0 := fun f =>
    not_forall.1 ((Module.forall_dual_apply_eq_zero_iff k _).not.2 (hz f.1 f.2))
  choose φ hφ using hdual
  let Φ : ∀ f, (𝟙_ C ⟶ cellWord M' o' base' Y' m f) →ₗ[k] k := fun f =>
    if hf : f = f₀ then θ ∘ₗ Linear.rightComp k (𝟙_ C) (eqToHom (hf ▸ hcell)) else φ ⟨f, hf⟩
  have hΦ₀ : ∀ u : 𝟙_ C ⟶ cellWord M' o' base' Y' m f₀, Φ f₀ u = θ (u ≫ eqToHom hcell) := fun u =>
    by simp only [Φ, dif_pos]; rfl
  let Ψ := (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k F' k).compLinearMap Φ)) ∘ₗ
    labelPart k M' o' base' Y' m
  have hΨ : Ψ ∘ₗ T = 0 := by
    refine discLabelIncl_hom_ext k M o base Y fun l y => ?_
    induction y using PiTensorProduct.induction_on with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | smul_tprod c ψ =>
      simp only [map_smul]
      refine congrArg (c • ·) ?_
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hT, map_smul, Ψ]
      by_cases hm : (fun e => l (em e)) = m
      · subst hm
        rw [labelPart_discLabelIncl, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
          MultilinearMap.mkPiAlgebra_apply, ← Finset.mul_prod_erase Finset.univ _
            (Finset.mem_univ f₀), smul_eq_mul, ← mul_assoc, hΦ₀]
        have hL : ∀ x ∈ L, l (M.edge (emb x)) = μ x := fun x hx => by
          obtain ⟨d, -, hd⟩ := h.exists_side hx
          rw [hμ d x hx hd]
          show l (M.edge (emb x)) = l (em (M'.edge d))
          rw [h.edge_apply, hd]
        have hS : ∀ p ∈ P.spokes, l (M.edge (emb p.1)) = l (M.edge (emb p.2)) := fun p hp => by
          rw [← hP.flip_eq p hp]
          exact congrArg l ((M.edge_eq_iff _ _).2 (Or.inr rfl))
        have hmem : (P.spokes.map fun p => r (l (M.edge (emb p.1)))).prod •
            (P.vertex (fun x => o.1 (emb x)) (fun x => (l (M.edge (emb x))).out)
              (bandVertices hP Y (fun e => (l e).out) ψ) ≫
                eqToHom (word_congr fun x hx => congrArg (fun c : SimpleClass C => c.out)
                  (hL x hx))) ∈ S :=
          ⟨fun x => l (M.edge (emb x)), hL, hS, bandVertices hP Y (fun e => (l e).out) ψ, rfl⟩
        have hu := hθ _ (Submodule.subset_span hmem)
        rw [map_smul, smul_eq_mul] at hu
        refine mul_eq_zero_of_left (Eq.trans ?_ hu) _
        simp [mergedVertices]
      · rw [labelPart_discLabelIncl_of_ne k M' o' base' Y' hm, map_zero, smul_zero]
  obtain ⟨y, hy⟩ := hsurj (discLabelIncl k M' o' base' Y' m (PiTensorProduct.tprod k
    (Function.update z f₀ (t ≫ eqToHom hcell.symm))))
  have h0 := LinearMap.congr_fun hΨ y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, hy, Ψ, labelPart_discLabelIncl,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply] at h0
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f₀), Function.update_self, hΦ₀] at h0
  rcases mul_eq_zero.1 h0 with h0 | h0
  · simpa using h0
  · refine absurd h0 (Finset.prod_ne_zero_iff.2 fun f hf => ?_)
    have hne := (Finset.mem_erase.1 hf).1
    simp only [Function.update_of_ne hne, Φ, dif_neg hne]
    exact hφ ⟨f, hne⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] [Linear k C]
  [PivotalCategoryB C] in
include h in
/-- **The vertices of the band inside the decomposition.** -/
theorem exists_vertices (hall : ∀ j, j ∈ P.faces) (hYc : ∀ j, Y (cell j) = none)
    {l : E → SimpleClass C} {lab : α → SimpleClass C} (hl : ∀ x, l (M.edge (emb x)) = lab x)
    (hem : ∀ e, l (em e) = m e)
    (χ : ∀ j, 𝟙_ C ⟶ listObj (fun x => signed (o.1 (emb x)) (lab x).out) (word j))
    (z : ∀ f, 𝟙_ C ⟶ cellWord M' o' base' Y' m f) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hYk : ∀ f, f ≠ f₀ → Y' f = Y (keep f)) :
    ∃ ψ : ∀ f, 𝟙_ C ⟶ cellWord M o base Y l f,
      (∀ j, bandVertices hP Y (fun e => (l e).out) ψ j = χ j ≫ eqToHom (word_congr fun x _ =>
        congrArg (fun c : SimpleClass C => c.out) (hl x).symm)) ∧
      ∀ f, f ≠ f₀ → ∀ p, ψ (keep f) ≫ eqToHom p = z f := by
  classical
  have hband : ∀ j, cellWord M o base Y l (cell j) =
      listObj (fun x => signed (o.1 (emb x)) (lab x).out) (word j) := fun j => by
    refine (discWord_of_eq_none (hYc j) _).trans (listObj_eq_of_map_map (f := id) (g := emb)
      ((List.map_id _).trans (hP.walk_eq j).symm) fun d _ x _ he => ?_)
    obtain rfl : d = emb x := he
    simp only [leg, hl]
  have hkeep : ∀ f, f ≠ f₀ → cellWord M' o' base' Y' m f = cellWord M o base Y l (keep f) :=
    fun f hf => congrArg₂ discWord (hYk f hf)
      ((congrArg (fun m : E' → SimpleClass C => boundaryWord M' o' base'.1 (fun e => (m e).out) f)
        (funext hem).symm).trans (h.word_kept ho (fun e => (l e).out) hf).symm)
  have key : ∀ f, ∃ u : 𝟙_ C ⟶ cellWord M o base Y l f,
      (∀ j, cell j = f → ∀ p, u ≫ eqToHom p = χ j) ∧
        ∀ f', f' ≠ f₀ → keep f' = f → ∀ p, u ≫ eqToHom p = z f' := by
    intro f
    by_cases hf : ∃ j, cell j = f
    · obtain ⟨j, rfl⟩ := hf
      refine ⟨χ j ≫ eqToHom (hband j).symm, fun i hi p => ?_,
        fun f' hf' he => absurd he (h.keep_ne f' hf' j (hall j))⟩
      obtain rfl := hP.cell_injective hi
      simp
    · obtain ⟨f', hf', rfl⟩ := h.exists_keep_eq hP base.2 fun j _ he => hf ⟨j, he.symm⟩
      refine ⟨z f' ≫ eqToHom (hkeep f' hf'), fun j hj => absurd ⟨j, hj⟩ hf,
        fun g hg he p => ?_⟩
      obtain rfl := h.keep_injective hg hf' he
      simp
  choose ψ hψ hψ' using key
  refine ⟨ψ, fun j => ?_, fun f hf => hψ' _ f hf rfl⟩
  rw [← hψ _ j rfl (hband j)]
  simp [bandVertices, discHollow, dif_pos (hYc j)]

include hT hμ in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- **An expansion merges to its vertex.** -/
theorem map_sum_expansion {t : 𝟙_ C ⟶ listObj (fun x => signed (o.1 (emb x)) (μ x).out) L}
    (e : Expansion k P r (fun x => o.1 (emb x)) μ t) (l : Fin e.size → E → SimpleClass C)
    (hem : ∀ i a, l i (em a) = m a) (hl : ∀ i x, l i (M.edge (emb x)) = e.label i x)
    (ψ : ∀ i f, 𝟙_ C ⟶ cellWord M o base Y (l i) f)
    (hψ : ∀ i j, bandVertices hP Y (fun a => (l i a).out) (ψ i) j = e.vertex i j ≫
      eqToHom (word_congr fun x _ => congrArg (fun c : SimpleClass C => c.out) (hl i x).symm))
    (z : ∀ f, 𝟙_ C ⟶ cellWord M' o' base' Y' m f)
    (hz₀ : ∀ p, z f₀ = t ≫ eqToHom p)
    (hzk : ∀ i f, f ≠ f₀ → ∀ p, ψ i (keep f) ≫ eqToHom p = z f) :
    T (∑ i, e.coeff i • discLabelIncl k M o base Y (l i) (PiTensorProduct.tprod k (ψ i))) =
      discLabelIncl k M' o' base' Y' m (PiTensorProduct.tprod k z) := by
  classical
  have hw := h.word_target (m := fun e => (m e).out) (μ := fun x => (μ x).out) ho
    fun z x hx he => congrArg (fun c : SimpleClass C => c.out) (hμ z x hx he)
  have hcell : listObj (fun x => signed (o.1 (emb x)) (μ x).out) L = cellWord M' o' base' Y' m f₀ :=
    hw.trans (discWord_of_eq_none hY₀ _).symm
  let u : Fin e.size → (𝟙_ C ⟶ cellWord M' o' base' Y' m f₀) := fun i =>
    (e.coeff i * (P.spokes.map fun p => r (e.label i p.1)).prod) •
      (P.vertex (fun x => o.1 (emb x)) (fun x => (e.label i x).out) (e.vertex i) ≫
        eqToHom ((word_congr fun x hx => congrArg (fun c : SimpleClass C => c.out)
          (e.label_eq i x hx)).trans hcell))
  have hu : ∑ i, u i = z f₀ := by
    refine Eq.trans ?_ ((congrArg (fun v => v ≫ eqToHom hcell) e.sum_eq).trans (hz₀ hcell).symm)
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, Linear.smul_comp, smul_smul, Category.assoc, eqToHom_trans]
  have hterm : ∀ i, T (e.coeff i • discLabelIncl k M o base Y (l i)
      (PiTensorProduct.tprod k (ψ i))) = discLabelIncl k M' o' base' Y' m
        (PiTensorProduct.tprod k (Function.update z f₀ (u i))) := fun i => by
    rw [map_smul, hT, smul_smul, discLabelIncl_congr k Y' base' (funext (hem i))]
    simp only [u, MultilinearMap.map_update_smul, map_smul, hl]
    refine congrArg _ (congrArg _ (congrArg _ (funext fun f => ?_)))
    by_cases hf : f = f₀
    · subst hf
      simp only [mergedVertices, dif_pos, Function.update_self]
      rw [vertex_congr P (σ := fun x => o.1 (emb x)) rfl
        (funext fun x => congrArg (fun c : SimpleClass C => c.out) (hl i x).symm) (e.vertex i) _
        fun j => hψ i j]
      simp
    · simp only [mergedVertices, dif_neg hf, Function.update_of_ne hf, Category.assoc,
        eqToHom_trans]
      exact hzk i f hf _
  rw [map_sum, Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, ← MultilinearMap.map_update_sum,
    hu, Function.update_eq_self]

end TuraevViro.Excision.MergePlan
