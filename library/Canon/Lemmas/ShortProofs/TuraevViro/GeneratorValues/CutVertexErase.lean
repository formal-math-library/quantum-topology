/-
The erasure of a vertex of valency two off the spine of a decomposition that is cut along it.
-/
import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PlainNetVertex
import Canon.Lemmas.StringNet.BlockMapIdentity

/-!
# Cutting commutes with the erasure of a vertex off the spine

When a vertex of valency two whose edges are off the spine is erased, the rim is unchanged, the
cut decomposition of the new map is that of the old one with the vertex over the erased one
erased, and the scalar of the cells inside the spine is unchanged when the strands at the vertex
are bundled.

## Main results

* `IsCutRim.exists_eraseVertex`, `IsCutRim.of_eraseVertex`: the rim passes both ways.
* `IsCutRim.isVertexErasure_cutMap`: the erasure of the vertex above.
* `IsCutRim.isCutSphere_eraseVertex_iff`: sphere values of the cuts pass through it.
* `IsCutRim.cutScalar_vertexErasure`: so does the scalar.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Blocks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L K L' K' : Type*}

/-- Products of morphisms out of blocks with the same strands are heterogeneously equal. -/
theorem blockMap_heq {A : L → C} {A' : K → C} {B : L' → C} {B' : K' → C} (s : L' → List L)
    (r : K' → List K) (g : ∀ x, listObj A (s x) ⟶ B x) (g' : ∀ y, listObj A' (r y) ⟶ B' y)
    (p : L' → K') : ∀ l : List L', (∀ x ∈ l, (s x).map A = (r (p x)).map A') →
      (∀ x ∈ l, B x = B' (p x)) → (∀ x ∈ l, HEq (g x) (g' (p x))) →
      HEq (blockMap s g l) (blockMap r g' (l.map p))
  | [], _, _, _ => HEq.rfl
  | x :: l, hA, hB, hg => by
    have hA' : ∀ z ∈ l, (s z).map A = (r (p z)).map A' :=
      fun z hz => hA z (List.mem_cons_of_mem x hz)
    have hB₁ : ∀ z ∈ l, B z = B' (p z) := fun z hz => hB z (List.mem_cons_of_mem x hz)
    have hx := hA x List.mem_cons_self
    have hl : (l.flatMap s).map A = ((l.map p).flatMap r).map A' := by
      simp only [List.map_flatMap, List.flatMap_map]
      exact List.flatMap_congr hA'
    have hBl : listObj B l = listObj B' (l.map p) :=
      listObj_eq_of_map_eq (by rw [List.map_map]; exact List.map_congr_left hB₁)
    have eB := hB x List.mem_cons_self
    rw [List.map_cons, blockMap_cons, blockMap_cons]
    refine CategoryTheory.heq_comp ?_ ?_ ?_ (appIso_hom_heq hx hl) (tensorHom_heq (listObj_eq_of_map_eq hx) eB
      (listObj_eq_of_map_eq hl) hBl (hg x List.mem_cons_self)
      (blockMap_heq s r g g' p l hA' hB₁ fun z hz => hg z (List.mem_cons_of_mem x hz)))
    · exact listObj_eq_of_map_eq (by simp only [List.map_append, hx, hl])
    · exact congrArg₂ (fun P Q : C => P ⊗ Q) (listObj_eq_of_map_eq hx) (listObj_eq_of_map_eq hl)
    · exact congrArg₂ (fun P Q : C => P ⊗ Q) eB hBl

end Blocks

section Leg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' N Vn En Fn N' Vn' En' Fn' : Type t}
  [Finite D] [Finite D'] [Finite N] [Finite N']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {M₂ : CombinatorialMapB N Vn En Fn} {M₂' : CombinatorialMapB N' Vn' En' Fn'} {κ : N' → N}
  {c : N} {o : Orientation M} {o' : Orientation M'} {p : Orientation M₂} {p' : Orientation M₂'}

omit [RightRigidCategory C] in
/-- The colour of an edge after an erasure depends only on its sign and the colours of its
sides. -/
theorem eraseVertexColour_eq_of_sides (h : M.IsVertexErasure M' ι d)
    (h₂ : M₂.IsVertexErasure M₂' κ c) (X : E → C) (Z : En → C) {x : D'} {y : N'}
    (hm : isMerged M ι d x = isMerged M₂ κ c y) (hs : o'.1 x = p'.1 y)
    (hX : (sides M (isMerged M ι d x) (ι x)).map (fun z => X (M.edge z)) =
      (sides M₂ (isMerged M₂ κ c y) (κ y)).map fun z => Z (M₂.edge z)) :
    eraseVertexColour M ι d o' X (M'.edge x) = eraseVertexColour M₂ κ c p' Z (M₂'.edge y) := by
  cases ha : isMerged M ι d x with
  | false =>
    have ha' := hm.symm.trans ha
    simp only [ha, ha', sides, List.map_cons, List.map_nil, List.cons.injEq] at hX
    rw [eraseVertexColour_edge_of_isMerged_eq_false h X ha,
      eraseVertexColour_edge_of_isMerged_eq_false h₂ Z ha', hX.1]
  | true =>
    have ha' := hm.symm.trans ha
    simp only [ha, ha', sides, List.map_cons, List.map_nil, List.cons.injEq] at hX
    cases hb : o'.1 x with
    | true =>
      rw [eraseVertexColour_edge_of_pos X ha hb,
        eraseVertexColour_edge_of_pos Z ha' (hs.symm.trans hb), hX.1, hX.2.1]
    | false =>
      rw [eraseVertexColour_edge_of_neg h X ha hb,
        eraseVertexColour_edge_of_neg h₂ Z ha' (hs.symm.trans hb), hX.1, hX.2.1]

/-- Bundled legs depend only on their sign and the colours of their sides. -/
theorem legIso_heq (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (h₂ : M₂.IsVertexErasure M₂' κ c) (hp : ∀ y, p'.1 y = p.1 (κ y)) (X : E → C) (Z : En → C)
    {x : D'} {y : N'} (hm : isMerged M ι d x = isMerged M₂ κ c y) (hs : o'.1 x = p'.1 y)
    (hX : (sides M (isMerged M ι d x) (ι x)).map (fun z => X (M.edge z)) =
      (sides M₂ (isMerged M₂ κ c y) (κ y)).map fun z => Z (M₂.edge z)) :
    HEq (legIso h ho X x).hom (legIso h₂ hp Z y).hom := by
  have hW := eraseVertexColour_eq_of_sides h h₂ X Z hm hs hX
  have key : ∀ (a a' b b' : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b)
      (ha' : isMerged M₂ κ c y = a') (hb' : p'.1 y = b'), a = a' → b = b' →
      (sides M a (ι x)).map (fun z => X (M.edge z)) =
        (sides M₂ a' (κ y)).map (fun z => Z (M₂.edge z)) →
      HEq (legIsoAux h ho X x a b ha hb).hom (legIsoAux h₂ hp Z y a' b' ha' hb').hom := by
    rintro a a' b b' ha hb ha' hb' rfl rfl hX
    have h1 : o.1 (ι x) = p.1 (κ y) := by rw [← ho, ← hp, hs]
    cases a with
    | false =>
      simp only [sides, List.map_cons, List.map_nil, List.cons.injEq] at hX
      have h0 : ∀ (P P₁ W W₁ : C), P = P₁ → W = W₁ → ∀ (q : P = W) (q₁ : P₁ = W₁),
          HEq ((ρ_ P).hom ≫ eqToHom q) ((ρ_ P₁).hom ≫ eqToHom q₁) := by
        intro P P₁ W W₁ hP hW q q₁
        subst hP hW
        rfl
      simp only [legIsoAux]
      generalize_proofs
      exact h0 _ _ _ _ (congrArg₂ signed h1 hX.1) (congrArg (signed b) hW) (by assumption)
        (by assumption)
    | true =>
      simp only [sides, List.map_cons, List.map_nil, List.cons.injEq] at hX
      have h2 : o.1 ((M.rot⁻¹ * M.flip) (ι x)) = p.1 ((M₂.rot⁻¹ * M₂.flip) (κ y)) := by
        rw [apply_faceStep_of_isMerged h ho ha, apply_faceStep_of_isMerged h₂ hp ha', hs]
      cases b with
      | true =>
        have h0 : ∀ (P P₁ Q Q₁ W W₁ : C), P = P₁ → Q = Q₁ → W = W₁ →
            ∀ (q : P ⊗ Q = W) (q₁ : P₁ ⊗ Q₁ = W₁),
              HEq (P ◁ (ρ_ Q).hom ≫ eqToHom q) (P₁ ◁ (ρ_ Q₁).hom ≫ eqToHom q₁) := by
          intro P P₁ Q Q₁ W W₁ hP hQ hW q q₁
          subst hP hQ hW
          rfl
        simp only [legIsoAux]
        generalize_proofs
        exact h0 _ _ _ _ _ _ (congrArg₂ signed h1 hX.1) (congrArg₂ signed h2 hX.2.1)
          (congrArg (signed true) hW) (by assumption) (by assumption)
      | false =>
        have h0 : ∀ (P P₁ Q Q₁ W W₁ A A₁ B B₁ : C), P = P₁ → Q = Q₁ → W = W₁ → A = A₁ → B = B₁ →
            ∀ (q : P ⊗ Q = (Aᘁ : C) ⊗ (Bᘁ : C)) (q₁ : P₁ ⊗ Q₁ = (A₁ᘁ : C) ⊗ (B₁ᘁ : C))
              (r : ((B ⊗ A)ᘁ : C) = W) (r₁ : ((B₁ ⊗ A₁)ᘁ : C) = W₁),
              HEq (P ◁ (ρ_ Q).hom ≫ eqToHom q ≫ (rightDualTensorIso B A).inv ≫ eqToHom r)
                (P₁ ◁ (ρ_ Q₁).hom ≫ eqToHom q₁ ≫ (rightDualTensorIso B₁ A₁).inv ≫
                  eqToHom r₁) := by
          intro P P₁ Q Q₁ W W₁ A A₁ B B₁ hP hQ hW hA hB q q₁ r r₁
          subst hP hQ hW hA hB
          rfl
        simp only [legIsoAux]
        generalize_proofs
        exact h0 _ _ _ _ _ _ _ _ _ _ (congrArg₂ signed h1 hX.1) (congrArg₂ signed h2 hX.2.1)
          (congrArg (signed false) hW) hX.1 hX.2.1 (by assumption) (by assumption) (by assumption)
          (by assumption)
  exact key _ _ _ _ rfl rfl rfl rfl hm hs hX

end Leg

variable {D V E F Rm D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {A : Set F} {Γ : Set E} {A' : Set F'} {Γ' : Set E'} {j : Rm → D} {j' : Rm → D'}
  {ν : Equiv.Perm Rm}

/-- Turning several times commutes with the erasure of a vertex. -/
theorem rot_iterate_of_isVertexErasure (he : M.IsVertexErasure M' ι d) (n : ℕ) (x : D') :
    ι (M'.rot^[n] x) = M.rot^[n] (ι x) :=
  Function.Semiconj.iterate_right (f := ι) he.rot_apply n x

/-- The edges at the erased vertex are off the spine, the cells at it are kept, and the cells and
spine edges after the erasure are those before. -/
structure KeepsSpineVertex (he : M.IsVertexErasure M' ι d) (A : Set F) (Γ : Set E) (A' : Set F')
    (Γ' : Set E') : Prop where
  edge_notMem : M.edge d ∉ Γ
  edge_rot_notMem : M.edge (M.rot d) ∉ Γ
  face_mem : M.face d ∈ A
  face_rot_mem : M.face (M.rot d) ∈ A
  face_mem_iff : ∀ x, M'.face x ∈ A' ↔ M.face (ι x) ∈ A
  edge_mem_iff : ∀ x, M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ

namespace KeepsSpineVertex

variable {he : M.IsVertexErasure M' ι d} (hk : KeepsSpineVertex he A Γ A' Γ')

include hk

theorem mem_range_of_mem {y : D} (hy : M.edge y ∈ Γ) : ∃ x, ι x = y :=
  he.exists_eq (fun e => hk.edge_notMem (e ▸ hy)) fun e => hk.edge_rot_notMem (e ▸ hy)

theorem isMerged_eq_false {x : D'} (hx : M.edge (ι x) ∈ Γ) : isMerged M ι d x = false := by
  refine Bool.eq_false_iff.2 fun hm => ?_
  rcases (isMerged_eq_true_iff x).1 hm with e | e <;> rw [e, M.edge_flip_eq] at hx
  exacts [hk.edge_notMem hx, hk.edge_rot_notMem hx]

theorem flip_apply_of_mem {x : D'} (hx : M.edge (ι x) ∈ Γ) : ι (M'.flip x) = M.flip (ι x) :=
  he.flip_apply x (fun e => hk.edge_notMem (by rwa [e, M.edge_flip_eq] at hx))
    fun e => hk.edge_rot_notMem (by rwa [e, M.edge_flip_eq] at hx)

theorem isMerged_root (h' : IsCutRim M' A' Γ' j' ν) (b : Rm) :
    isMerged M ι d (cutProj M' A' j' (.inr b)) = false :=
  hk.isMerged_eq_false (by
    rw [← hk.edge_mem_iff, cutProj_inr, M'.edge_flip_eq]
    exact h'.edge_rim b)

end KeepsSpineVertex

namespace IsCutRim

variable {he : M.IsVertexErasure M' ι d}

/-- **The rim of the old map is that of the map with the vertex erased.** -/
theorem exists_eraseVertex (h : IsCutRim M A Γ j ν) (hk : KeepsSpineVertex he A Γ A' Γ') :
    ∃ j' : Rm → D', (∀ b, ι (j' b) = j b) ∧ IsCutRim M' A' Γ' j' ν := by
  choose j' hj' using fun b => hk.mem_range_of_mem (h.edge_rim b)
  refine ⟨j', hj', ⟨fun a b e => h.injective ?_, Set.ext fun x => ⟨?_, ?_⟩,
    fun x hx => ?_, fun b => ?_⟩⟩
  · rw [← hj', ← hj', e]
  · rintro ⟨b, rfl⟩
    exact ⟨(hk.face_mem_iff _).2 (hj' b ▸ h.face_rim b),
      (hk.edge_mem_iff _).2 (hj' b ▸ h.edge_rim b)⟩
  · rintro ⟨hA, hΓ⟩
    obtain ⟨b, hb⟩ := h.mem_range.2 ⟨(hk.face_mem_iff x).1 hA, (hk.edge_mem_iff x).1 hΓ⟩
    exact ⟨b, he.injective ((hj' b).trans hb)⟩
  · rw [hk.edge_mem_iff] at hx
    exact (hk.face_mem_iff x).2 (h.face_mem _ hx)
  · obtain ⟨n, hn, hlow⟩ := h.next b
    refine ⟨n, he.injective ?_, fun m hm hΓ => hlow m hm ?_⟩
    · rw [rot_iterate_of_isVertexErasure he, hj', hk.flip_apply_of_mem (hj' _ ▸ h.edge_rim _), hj',
        hn]
    · rwa [hk.edge_mem_iff, rot_iterate_of_isVertexErasure he, hj'] at hΓ

/-- **The rim of the map with the vertex erased is one of the old map.** -/
theorem of_eraseVertex (h' : IsCutRim M' A' Γ' j' ν) (hk : KeepsSpineVertex he A Γ A' Γ') :
    IsCutRim M A Γ (fun b => ι (j' b)) ν := by
  refine ⟨fun a b e => h'.injective (he.injective e), Set.ext fun y => ⟨?_, ?_⟩,
    fun y hy => ?_, fun b => ?_⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(hk.face_mem_iff _).1 (h'.face_rim b), (hk.edge_mem_iff _).1 (h'.edge_rim b)⟩
  · rintro ⟨hA, hΓ⟩
    obtain ⟨x, rfl⟩ := hk.mem_range_of_mem hΓ
    obtain ⟨b, rfl⟩ := h'.mem_range.2 ⟨(hk.face_mem_iff x).2 hA, (hk.edge_mem_iff x).2 hΓ⟩
    exact ⟨b, rfl⟩
  · by_cases hd : y ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hd
      rw [← hk.edge_mem_iff] at hy
      exact (hk.face_mem_iff x).1 (h'.face_mem _ hy)
    · rcases he.mem_of_notMem_range hd with rfl | rfl
      exacts [hk.face_mem, hk.face_rot_mem]
  · obtain ⟨n, hn, hlow⟩ := h'.next b
    refine ⟨n, ?_, fun m hm hΓ => hlow m hm ?_⟩
    · rw [← rot_iterate_of_isVertexErasure he, ← hn,
        hk.flip_apply_of_mem ((hk.edge_mem_iff _).1 (h'.edge_rim _))]
    · rwa [hk.edge_mem_iff, rot_iterate_of_isVertexErasure he]

/-- The darts of the cut new map in the cut old map. -/
def cutVertexIota (hk : KeepsSpineVertex he A Γ A' Γ') : CutDart M' A' Rm → CutDart M A Rm :=
  Sum.map (fun x => ⟨ι x.1, (hk.face_mem_iff _).1 x.2⟩) id

/-- The dart below a dart of the cut new map. -/
theorem cutProj_cutVertexIota (h' : IsCutRim M' A' Γ' j' ν) (hk : KeepsSpineVertex he A Γ A' Γ')
    (hj : ∀ b, ι (j' b) = j b) (x : CutDart M' A' Rm) :
    cutProj M A j (cutVertexIota hk x) = ι (cutProj M' A' j' x) := by
  rcases x with x | b
  · rfl
  · exact ((hk.flip_apply_of_mem ((hk.edge_mem_iff _).1 (h'.edge_rim b))).trans
      (congrArg M.flip (hj b))).symm

variable (h : IsCutRim M A Γ j ν) (h' : IsCutRim M' A' Γ' j' ν)
  (hk : KeepsSpineVertex he A Γ A' Γ') (hj : ∀ b, ι (j' b) = j b) [Finite Rm]

include h h' hk hj

/-- **The cut new map is the cut old map with the vertex over the erased one erased.** -/
theorem isVertexErasure_cutMap :
    h.cutMap.IsVertexErasure h'.cutMap (cutVertexIota hk) (.inl ⟨d, hk.face_mem⟩) := by
  have hinl : ∀ y, M.edge (M.rot y) ∉ Γ → ∀ hy : M.face y ∈ A,
      ∃ hy', h.cutMap.rot (.inl ⟨y, hy⟩) = .inl ⟨M.rot y, hy'⟩ := fun y hy hA =>
    ⟨h.face_mem _ hy, h.eq_of_cutProj_eq (h.cutProj_rot_inl ⟨y, hA⟩)
      (h.isLeft_rot_inl_of_notMem ⟨y, hA⟩ hy)⟩
  obtain ⟨hr, er⟩ := hinl d hk.edge_rot_notMem hk.face_mem
  obtain ⟨hr', er'⟩ := hinl (M.rot d) (by rw [he.rot_rot]; exact hk.edge_notMem) hr
  have hfd : h.cutMap.flip (.inl ⟨d, hk.face_mem⟩) =
      .inl ⟨M.flip d, h.face_mem _ (by rw [M.edge_flip_eq]; exact hk.edge_notMem)⟩ :=
    h.cutFlip_inl_inner hk.edge_notMem
  have hfr : h.cutMap.flip (.inl ⟨M.rot d, hr⟩) =
      .inl ⟨M.flip (M.rot d), h.face_mem _ (by rw [M.edge_flip_eq]; exact hk.edge_rot_notMem)⟩ :=
    h.cutFlip_inl_inner hk.edge_rot_notMem
  refine ⟨?_, ?_, ?_, ?_, Set.ext fun y => ?_, fun x => ?_, fun x h₁ h₂ => ?_, fun x hx => ?_⟩
  · rw [er, er']
    exact congrArg Sum.inl (Subtype.ext he.rot_rot)
  · rw [er]
    exact fun e => he.rot_ne (congrArg Subtype.val (Sum.inl.inj e))
  · rw [er, hfd]
    exact fun e => he.rot_ne_flip (congrArg Subtype.val (Sum.inl.inj e))
  · exact Sum.map_injective.2
      ⟨fun a b e => Subtype.ext (he.injective (congrArg Subtype.val e)), fun _ _ e => e⟩
  · rw [er]
    constructor
    · rintro ⟨x | b, rfl⟩ hy <;> simp [cutVertexIota, he.ne_left, he.ne_right] at hy
    · intro hy
      rcases y with ⟨y, hy'⟩ | b
      · obtain ⟨x, rfl⟩ := he.exists_eq (fun e => hy (Or.inl (congrArg Sum.inl (Subtype.ext e))))
          fun e => hy (Or.inr (congrArg Sum.inl (Subtype.ext e)))
        exact ⟨.inl ⟨x, (hk.face_mem_iff x).2 hy'⟩, rfl⟩
      · exact ⟨.inr b, rfl⟩
  · rcases x with x | b
    · refine h.eq_of_cutProj_eq ?_ ?_
      · rw [cutProj_cutVertexIota h' hk hj, h'.cutProj_rot_inl, he.rot_apply]
        exact (h.cutProj_rot_inl ⟨ι x.1, (hk.face_mem_iff _).1 x.2⟩).symm
      · rw [show ∀ z : CutDart M' A' Rm, (cutVertexIota hk z).isLeft = z.isLeft by
          rintro (z | b) <;> rfl]
        by_cases hΓ : M'.edge (M'.rot x.1) ∈ Γ'
        · rw [h'.isLeft_rot_inl_of_mem x hΓ]
          exact (h.isLeft_rot_inl_of_mem _
            (by rwa [hk.edge_mem_iff, he.rot_apply] at hΓ)).symm
        · rw [h'.isLeft_rot_inl_of_notMem x hΓ]
          exact (h.isLeft_rot_inl_of_notMem _
            (by rwa [hk.edge_mem_iff, he.rot_apply] at hΓ)).symm
    · rw [h'.rot_inr, show cutVertexIota hk (.inr b) = .inr b from rfl, h.rot_inr]
      exact congrArg Sum.inl (Subtype.ext (hj _))
  · rw [hfd] at h₁
    rw [er, hfr] at h₂
    rcases x with x | b
    · by_cases e : M'.edge x.1 ∈ Γ'
      · obtain ⟨b, hb⟩ := h'.mem_range.2 ⟨x.2, e⟩
        exact (congrArg (cutVertexIota hk) (h'.cutFlip_inl_rim hb)).trans
          (h.cutFlip_inl_rim (show j b = ι x.1 by rw [← hj, hb])).symm
      · refine (congrArg (cutVertexIota hk) (h'.cutFlip_inl_inner e)).trans (Eq.trans ?_
          (h.cutFlip_inl_inner (d := ⟨ι x.1, _⟩) (mt (hk.edge_mem_iff _).2 e)).symm)
        exact congrArg Sum.inl (Subtype.ext (he.flip_apply _
          (fun e' => h₁ (congrArg Sum.inl (Subtype.ext e')))
          fun e' => h₂ (congrArg Sum.inl (Subtype.ext e'))))
    · exact congrArg Sum.inl (Subtype.ext (hj b))
  · rw [hfd] at hx
    rcases x with x | b
    · have hx' : ι x.1 = M.flip d := congrArg Subtype.val (Sum.inl.inj hx)
      have e : M'.edge x.1 ∉ Γ' := by
        rw [hk.edge_mem_iff, hx', M.edge_flip_eq]
        exact hk.edge_notMem
      rw [er, hfr]
      refine (congrArg (cutVertexIota hk) (h'.cutFlip_inl_inner e)).trans ?_
      exact congrArg Sum.inl (Subtype.ext (he.flip_apply_flip _ hx'))
    · exact absurd hx Sum.inr_ne_inl

/-- The dart above is an end of the merged edge exactly when the dart below is. -/
theorem isMerged_cutMap (x : CutDart M' A' Rm) :
    isMerged h.cutMap (cutVertexIota hk) (.inl ⟨d, hk.face_mem⟩) x =
      isMerged M ι d (cutProj M' A' j' x) := by
  rcases x with x | b
  · rw [Bool.eq_iff_iff, isMerged_eq_true_iff, isMerged_eq_true_iff,
      show h.cutMap.flip = h.cutFlip from rfl, h.cutFlip_inl_inner hk.edge_notMem]
    obtain ⟨hr, er⟩ : ∃ hr, h.cutMap.rot (.inl ⟨d, hk.face_mem⟩) = .inl ⟨M.rot d, hr⟩ :=
      ⟨hk.face_rot_mem, h.eq_of_cutProj_eq (h.cutProj_rot_inl _)
        (h.isLeft_rot_inl_of_notMem _ hk.edge_rot_notMem)⟩
    rw [er, h.cutFlip_inl_inner hk.edge_rot_notMem]
    simp [cutVertexIota, Subtype.ext_iff]
  · have hb : M.edge (ι (cutProj M' A' j' (.inr b))) ∈ Γ := by
      rw [← hk.edge_mem_iff, cutProj_inr, M'.edge_flip_eq]
      exact h'.edge_rim b
    rw [hk.isMerged_root h']
    refine Bool.eq_false_iff.2 fun hm => ?_
    rcases (isMerged_eq_true_iff _).1 hm with e | e
    · have := congrArg (cutProj M A j) e
      rw [cutProj_cutVertexIota h' hk hj, show h.cutMap.flip = h.cutFlip from rfl,
        h.cutProj_cutFlip, cutProj_inl] at this
      rw [this, M.edge_flip_eq] at hb
      exact hk.edge_notMem hb
    · have := congrArg (cutProj M A j) e
      rw [cutProj_cutVertexIota h' hk hj, show h.cutMap.flip = h.cutFlip from rfl,
        h.cutProj_cutFlip, h.cutProj_rot_inl] at this
      rw [this, M.edge_flip_eq] at hb
      exact hk.edge_rot_notMem hb

/-- The colours of the sides above are those below. -/
theorem map_sides_cutMap {γ : Type*} (X : E → γ) (x : CutDart M' A' Rm) :
    (sides h.cutMap (isMerged h.cutMap (cutVertexIota hk) (.inl ⟨d, hk.face_mem⟩) x)
        (cutVertexIota hk x)).map (fun z => X (h.cutEdge (h.cutMap.edge z))) =
      (sides M (isMerged M ι d (cutProj M' A' j' x)) (ι (cutProj M' A' j' x))).map
        fun z => X (M.edge z) := by
  rw [h.isMerged_cutMap h' hk hj]
  have h₀ := cutProj_cutVertexIota h' hk hj x
  cases ha : isMerged M ι d (cutProj M' A' j' x) with
  | false => simp [sides, h₀]
  | true =>
    rcases x with x | b
    · simp [sides, h.cutMap_next, cutVertexIota]
    · exact absurd ((hk.isMerged_root h' b).symm.trans ha) Bool.false_ne_true

section Sphere

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))

include ho in
/-- The signs above are those below. -/
theorem cutOrientation_eraseVertex (x : CutDart M' A' Rm) :
    (h'.cutOrientation o').1 x = (h.cutOrientation o).1 (cutVertexIota hk x) := by
  rw [cutOrientation_apply, cutOrientation_apply, cutProj_cutVertexIota h' hk hj, ho]

omit hj in
include hbase in
/-- The first sides above correspond. -/
theorem cutBase_eraseVertex (f) :
    (h.cutBase base).1 (h.cutMap.face (cutVertexIota hk ((h'.cutBase base').1 f))) =
      cutVertexIota hk ((h'.cutBase base').1 f) := by
  rcases f with f | q
  · exact congrArg Sum.inl (Subtype.ext (hbase f.1))
  · exact congrArg Sum.inr (congrArg Quotient.out (Quotient.out_eq q))

include ho hbase in
/-- **Sphere values of the cuts pass through the erasure of a vertex.** -/
theorem isCutSphere_eraseVertex_iff [IsSpherical C] [IsAlgClosed k] [IsFusion k C]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    h.IsCutSphere k C o base ↔ h'.IsCutSphere k C o' base' :=
  hasSphereValue_eraseVertex_iff (h.isVertexErasure_cutMap h' hk hj)
    (h.cutOrientation_eraseVertex h' hk hj ho) (h.cutBase_eraseVertex h' hk hbase)
    (h'.cutBase base').2 hdim hunit

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- The colour of an edge of the cut new map is that of the edge below. -/
theorem eraseVertexColour_cutMap (X : E → C) (x : CutDart M' A' Rm) :
    eraseVertexColour h.cutMap (cutVertexIota hk) (.inl ⟨d, hk.face_mem⟩) (h'.cutOrientation o')
        (fun e => X (h.cutEdge e)) (h'.cutMap.edge x) =
      eraseVertexColour M ι d o' X (M'.edge (cutProj M' A' j' x)) :=
  eraseVertexColour_eq_of_sides (h.isVertexErasure_cutMap h' hk hj) he _ _
    (h.isMerged_cutMap h' hk hj x) rfl (h.map_sides_cutMap h' hk hj X x)

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
include ho in
/-- The word of a root cell is unchanged. -/
theorem rootWord_eraseVertex (X : E → C) (q : Quotient (Equiv.Perm.SameCycle.setoid ν)) :
    h.rootWord o base X q = h'.rootWord o' base' (eraseVertexColour M ι d o' X) q := by
  refine (Eq.trans (listObj_eq_of_map_eq ?_) rfl).symm
  show (walk h'.cutMap (.inr q.out)).map _ = (walk h.cutMap (.inr q.out)).map _
  rw [h'.map_walk_root, h.map_walk_root, List.map_map, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  have hm := hk.isMerged_root h' b
  refine congrArg₂ signed ?_ ?_
  · exact h.cutOrientation_eraseVertex h' hk hj ho (.inr b)
  · show eraseVertexColour M ι d o' X (M'.edge (cutProj M' A' j' (.inr b))) =
      X (M.edge (cutProj M A j (.inr b)))
    rw [eraseVertexColour_edge_of_isMerged_eq_false he X hm,
      ← cutProj_cutVertexIota h' hk hj]
    rfl

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
include ho hbase in
/-- Bundling in a kept cell of the cut is bundling below. -/
theorem wordIso_cutMap_heq (X : E → C) (f : {f : F' // f ∈ A'}) :
    HEq (wordIso (h.isVertexErasure_cutMap h' hk hj) (h.cutOrientation_eraseVertex h' hk hj ho)
        (h.cutBase_eraseVertex h' hk hbase) (fun e => X (h.cutEdge e)) (Sum.inl f)).hom
      (wordIso he ho hbase X f.1).hom := by
  rw [wordIso, wordIso, Iso.trans_hom, Iso.trans_hom, blockIso_hom, blockIso_hom]
  simp only [castIso, eqToIso.hom]
  rw [eqToHom_comp_heq_iff, heq_eqToHom_comp_iff]
  have hw : (walk h'.cutMap ((h'.cutBase base').1 (.inl f))).map (cutProj M' A' j') =
      walk M' (base'.1 f.1) := h'.map_walk_cutMap _
  refine (blockMap_heq _ (fun y => sides M (isMerged M ι d y) (ι y)) _
    (fun y => (legIso he ho X y).hom) (cutProj M' A' j') _ (fun x _ => ?_) (fun x _ => ?_)
    fun x _ => ?_).trans (congr_arg_heq
      (blockMap (fun y => sides M (isMerged M ι d y) (ι y)) fun y => (legIso he ho X y).hom) hw)
  · have hs := h.map_sides_cutMap h' hk hj (γ := E) id x
    rw [h.isMerged_cutMap h' hk hj] at hs ⊢
    cases ha : isMerged M ι d (cutProj M' A' j' x) with
    | false =>
      simp only [sides, List.map_cons, List.map_nil, leg, cutOrientation_apply, cutEdge_edge,
        cutProj_cutVertexIota h' hk hj]
    | true =>
      rw [ha] at hs
      rcases x with x | b
      · simp [sides, leg, h.cutMap_next, cutVertexIota]
      · exact absurd ((hk.isMerged_root h' b).symm.trans ha) Bool.false_ne_true
  · exact congrArg (signed _) (h.eraseVertexColour_cutMap h' hk hj X x)
  · exact legIso_heq _ _ he ho _ _ (h.isMerged_cutMap h' hk hj x) rfl
      (h.map_sides_cutMap h' hk hj X x)

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
include ho hbase in
/-- Bundling in a root cell is an equality. -/
theorem wordIso_cutMap_root (X : E → C) (q : Quotient (Equiv.Perm.SameCycle.setoid ν)) (e) :
    (wordIso (h.isVertexErasure_cutMap h' hk hj) (h.cutOrientation_eraseVertex h' hk hj ho)
        (h.cutBase_eraseVertex h' hk hbase) (fun e => X (h.cutEdge e)) (Sum.inr q)).hom =
      eqToHom e := by
  rw [wordIso, Iso.trans_hom, blockIso_hom]
  have hc := h.isVertexErasure_cutMap h' hk hj
  have hroot : ∀ x ∈ walk h'.cutMap ((h'.cutBase base').1 (.inr q)),
      isMerged h.cutMap (cutVertexIota hk) (.inl ⟨d, hk.face_mem⟩) x = false := fun x hx => by
    rw [show (h'.cutBase base').1 (.inr q) = .inr q.out from rfl, h'.map_walk_root] at hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    rw [h.isMerged_cutMap h' hk hj]
    exact hk.isMerged_root h' b
  rw [blockMap_eq_eqToHom _ _ _ (fun x hx => ?_)
    ((congrArg (listObj _) ((congrArg (walk h.cutMap) (h.cutBase_eraseVertex h' hk hbase _)).trans
      (walk_eq_flatMap_sides hc _))).symm.trans e)]
  · simp only [castIso, eqToIso.hom, eqToHom_trans]
  · have key : ∀ (a b : Bool) (ha : isMerged h.cutMap (cutVertexIota hk)
        (.inl ⟨d, hk.face_mem⟩) x = a) (hb : (h'.cutOrientation o').1 x = b), a = false →
        ∃ (y : CutDart M A Rm) (hs : sides h.cutMap a (cutVertexIota hk x) = [y])
          (e : leg h.cutMap (h.cutOrientation o) (fun e => X (h.cutEdge e)) y =
            signed b (eraseVertexColour h.cutMap (cutVertexIota hk) (.inl ⟨d, hk.face_mem⟩)
              (h'.cutOrientation o') (fun e => X (h.cutEdge e)) (h'.cutMap.edge x))),
          (legIsoAux hc (h.cutOrientation_eraseVertex h' hk hj ho) (fun e => X (h.cutEdge e))
            x a b ha hb).hom = eqToHom (congrArg (listObj _) hs) ≫ (ρ_ _).hom ≫ eqToHom e := by
      rintro a b ha hb rfl
      have e₁ : leg h.cutMap (h.cutOrientation o) (fun e => X (h.cutEdge e)) (cutVertexIota hk x) =
          signed b (eraseVertexColour h.cutMap (cutVertexIota hk) (.inl ⟨d, hk.face_mem⟩)
            (h'.cutOrientation o') (fun e => X (h.cutEdge e)) (h'.cutMap.edge x)) := by
        rw [eraseVertexColour_edge_of_isMerged_eq_false hc _ ha, ← hb,
          h.cutOrientation_eraseVertex h' hk hj ho]
      exact ⟨_, rfl, e₁, (Category.id_comp _).symm⟩
    exact key _ _ rfl rfl (hroot x hx)

include ho hbase in
/-- **The scalar passes through the erasure of a vertex off the spine.** -/
theorem cutScalar_vertexErasure [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hs : h.IsCutSphere k C o base)
    (hs' : h'.IsCutSphere k C o' base') (X : E → C)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q) :
    h.cutScalar o base hs X χ g =
      h'.cutScalar o' base' hs' (eraseVertexColour M ι d o' X)
        (fun f => χ (M.face (ι (base'.1 f))) ≫ (wordIso he ho hbase X f).hom)
        (fun q => g q ≫ eqToHom (h.rootWord_eraseVertex h' hk hj ho X q)) := by
  have hc := h.isVertexErasure_cutMap h' hk hj
  have hco := h.cutOrientation_eraseVertex h' hk hj ho
  have hcb := h.cutBase_eraseVertex h' hk hbase
  refine (LinearMap.congr_fun (sphereValue_comp_extendedEraseVertexNet hc hco hcb
    (h'.cutBase base').2 hunit hs hs') _).symm.trans ?_
  refine (congrArg (sphereValue hs') (extendedEraseVertexNet_mk k hc hco hcb
    (h'.cutBase base').2 (fun _ => rfl) _ _)).trans (congrArg (sphereValue hs') ?_)
  refine extendedMk_eq_extendedMk_of_eqToHom k (fun _ => none) (funext fun e => ?_) _ _
    fun f e => ?_
  · obtain ⟨x, rfl⟩ := h'.cutMap.edge_surjective e
    exact h.eraseVertexColour_cutMap h' hk hj X x
  · simp only [restrictVertices, eqToHom_refl, Category.assoc]
    refine Eq.trans (congrArg (· ≫ _) (Category.id_comp _)) ?_
    rcases f with f | q
    · have key : ∀ {P Q P' Q' Z : C} (φ : 𝟙_ C ⟶ P) (φ' : 𝟙_ C ⟶ P') (W : P ⟶ Q) (W' : P' ⟶ Q'),
          P = P' → Q = Q' → HEq φ φ' → HEq W W' → ∀ (e : Q = Z) (e' : Q' = Z),
          φ ≫ W ≫ eqToHom e = (φ' ≫ W') ≫ eqToHom e' := by
        rintro P Q P' Q' Z φ φ' W W' rfl rfl hφ hW e e'
        cases hφ
        cases hW
        exact (Category.assoc _ _ _).symm
      have hw := h.boundaryWord_cutMap o base X
        ⟨M.face (ι (base'.1 f.1)), (hk.face_mem_iff _).1 ((base'.2 f.1).symm ▸ f.2)⟩
      exact key _ (χ (M.face (ι (base'.1 f.1)))) _ (wordIso he ho hbase X f.1).hom hw
        (e.trans (h'.boundaryWord_cutMap o' base' _ f)) ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)
        (h.wordIso_cutMap_heq h' hk hj ho hbase X f) _ _
    · have eW := (congrArg (fun a => h.rootWord o base X a) (Quotient.out_eq q)).trans
        ((h.rootWord_eraseVertex (base' := base') h' hk hj ho X q).trans e.symm)
      rw [h.wordIso_cutMap_root h' hk hj ho hbase X q eW]
      show g ⟦q.out⟧ ≫ eqToHom _ ≫ eqToHom e = g q ≫ eqToHom _
      rw [eqToHom_trans]
      exact TuraevViro.Excision.eqToHom_congr_family g (Quotient.out_eq q) _ _

end Sphere

end IsCutRim

end ShortProofs.TuraevViroExtended
