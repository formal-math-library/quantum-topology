/-
Tree values read in the product of the colours of the leaves without brackets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainSwap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeFlat
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeVertex
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeWordSphere

/-!
# Values of trees in a row

A shape of a plane tree in a decomposition with one ordinary cell is given by the word and by the
far sides of its darts.  Along a chain of erasures of vertices of the tree the values read in the
row of the colours of the leaves agree, so they do not see how the edges are subdivided.

## Main definitions

* `treeFlat`: the row of the colours of the leaves of a tree sphere.

## Main results

* `TreeShape.eq_of_paired`, `IsTreeSphere.shape_eq`: the shape is unique.
* `VertexChain.exists_flat`: **values in a row along a chain.**
* `IsBandTreeValue.flat_eq`: **tree values of one functional in a row.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet

namespace TreeShape

variable {ι : Type t} {s fl : ι → ι}

/-- **Two shapes that close up over the same word without repetitions**, with the same leaves, are
equal. -/
theorem eq_of_paired : ∀ (T T' : TreeShape) (n : ℕ) (i : ι),
    T.len n = T'.len n → (List.iterate s i (T.len n)).Nodup → T.Paired s fl i →
    T'.Paired s fl i → (∀ x ∈ T.leaves s i, fl x ∉ List.iterate s i (T.len n)) →
    (∀ x ∈ T'.leaves s i, fl x ∉ List.iterate s i (T.len n)) → T = T' := by
  intro T
  induction T with
  | nil =>
    intro T' n i e
    cases T' with
    | nil => simp
    | leaf r => have := r.len_eq_add n; simp only [len] at e; omega
    | spike a r =>
      have := a.len_eq_add (r.len n + 1); have := r.len_eq_add n; simp only [len] at e; omega
  | leaf r ih =>
    intro T' n i e hnd hp hp' hl hl'
    cases T' with
    | nil => have := r.len_eq_add n; simp only [len] at e; omega
    | leaf r' =>
      rw [ih r' n (s i) (by simpa [len] using e) (List.nodup_cons.1 hnd).2 hp hp'
        (fun x hx hm => hl x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hm))
        fun x hx hm => hl' x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hm)]
    | spike a r' =>
      refine absurd ?_ (hl i List.mem_cons_self)
      rw [e, List.mem_iterate]
      refine ⟨a.len 0 + 1, by have := a.len_eq_add (r'.len n + 1); simp only [len]; omega, ?_⟩
      rw [Function.iterate_succ_apply, a.iterate_len s 0]
      exact hp'.2.2.symm
  | spike a r iha ihr =>
    intro T' n i e hnd hp hp' hl hl'
    cases T' with
    | nil =>
      have := a.len_eq_add (r.len n + 1); have := r.len_eq_add n; simp only [len] at e; omega
    | leaf r' =>
      refine absurd ?_ (hl' i List.mem_cons_self)
      rw [List.mem_iterate]
      refine ⟨a.len 0 + 1, by have := a.len_eq_add (r.len n + 1); simp only [len]; omega, ?_⟩
      rw [Function.iterate_succ_apply, a.iterate_len s 0]
      exact hp.2.2.symm
    | spike a' r' =>
      simp only [len] at e hnd hl hl'
      have ea : s^[a.len 0 + 1] i = s^[a'.len 0 + 1] i := by
        rw [Function.iterate_succ_apply, a.iterate_len s 0, Function.iterate_succ_apply,
          a'.iterate_len s 0]
        exact hp.2.2.trans hp'.2.2.symm
      have h₁ := a.len_eq_add (r.len n + 1)
      have h₂ := a'.len_eq_add (r'.len n + 1)
      have h₃ : a.len 0 = a'.len 0 := by
        have := (List.Nodup.getElem_inj_iff hnd (i := a.len 0 + 1) (j := a'.len 0 + 1)
          (hi := by rw [List.length_iterate]; omega)
          (hj := by rw [List.length_iterate]; omega)).1
          (by simpa [List.getElem_iterate] using ea)
        omega
      have hsub : ∀ x ∈ List.iterate s (s i) (a.len 0),
          x ∈ List.iterate s i (a.len (r.len n + 1) + 1) := fun x hx => by
        obtain ⟨m, hm, rfl⟩ := List.mem_iterate.1 hx
        exact List.mem_iterate.2 ⟨m + 1, by omega, rfl⟩
      have hq : s (a'.last s (s i)) = s (a.last s (s i)) := by rw [hp.2.2, hp'.2.2]
      have hsub' : ∀ x ∈ List.iterate s (s (a.last s (s i))) (r.len n),
          x ∈ List.iterate s i (a.len (r.len n + 1) + 1) := fun x hx => by
        obtain ⟨m, hm, rfl⟩ := List.mem_iterate.1 hx
        refine List.mem_iterate.2 ⟨a.len 0 + 1 + 1 + m, by omega, ?_⟩
        rw [Nat.add_comm _ m, Function.iterate_add_apply, Function.iterate_succ_apply',
          Function.iterate_succ_apply, a.iterate_len s 0]
        rfl
      obtain rfl := iha a' 0 (s i) h₃ (hnd.sublist ((show List.Sublist _ _ by
          rw [h₁, List.iterate_add]; exact List.sublist_append_left _ _).trans
            (List.sublist_cons_self _ _))) hp.1 hp'.1
        (fun x hx hm => hl x (List.mem_append_left _ hx) (hsub _ hm))
        fun x hx hm => hl' x (List.mem_append_left _ hx) (hsub _ hm)
      obtain rfl := ihr r' n (s (a.last s (s i))) (by omega)
        (hnd.sublist ((show List.Sublist _ _ by
          rw [h₁, List.iterate_add, a.iterate_len s 0]
          exact (List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)).trans
            (List.sublist_cons_self _ _)))
        hp.2.1 hp'.2.1
        (fun x hx hm => hl x (List.mem_append_right _ hx) (hsub' _ hm))
        fun x hx hm => hl' x (List.mem_append_right _ hx) (hsub' _ hm)
      rfl

end TreeShape

section Sphere

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : F → D} {Y : F → Option (Center C)} {f₀ : F}
  {T T' : TreeShape}

omit [RigidCategory C] in
/-- A far side of a leaf is no side of the ordinary cell. -/
theorem IsTreeSphere.flip_leaf_notMem (h : IsTreeSphere M base Y f₀ T) {x : D}
    (hx : x ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)) :
    M.flip x ∉ walk M (base f₀) := fun hm => by
  have hf : M.face (M.flip x) = f₀ := (mem_walk_base_iff M h.face_base f₀ _).1 hm
  have e := h.disc x hx
  rw [hf] at e
  have hxw : x ∈ walk M (base f₀) := by
    rw [h.word_eq]
    exact (T.word_perm 0 _ h.paired).mem_iff.2 (List.mem_append_left _ hx)
  rw [e, List.mem_singleton] at hxw
  exact M.flip_ne x hxw.symm

omit [RigidCategory C] in
/-- **The shape of a tree sphere is unique.** -/
theorem IsTreeSphere.shape_eq (h : IsTreeSphere M base Y f₀ T)
    (h' : IsTreeSphere M base Y f₀ T') : T = T' :=
  TreeShape.eq_of_paired T T' 0 (base f₀) (h.period.symm.trans h'.period)
    (h.word_eq ▸ nodup_walk M _) h.paired h'.paired
    (fun _ hx hm => h.flip_leaf_notMem hx (h.word_eq ▸ hm))
    fun _ hx hm => h'.flip_leaf_notMem hx (h.word_eq ▸ hm)

/-- The colours of the leaves of a tree sphere in a row. -/
abbrev treeRow (M : CombinatorialMapB D V E F) (base : F → D) (Y : F → Option (Center C))
    (f₀ : F) (T : TreeShape) : List (Center C) :=
  (T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)).map fun i => treeColour (Y (M.face (M.flip i)))

/-- The product of the colours of the leaves of a tree sphere as a row. -/
abbrev treeFlat (M : CombinatorialMapB D V E F) (base : F → D) (Y : F → Option (Center C))
    (f₀ : F) (T : TreeShape) : treeBlock M base Y f₀ T ≅ listObj id (treeRow M base Y f₀ T) :=
  TreeShape.flatIso _ _ T (base f₀)

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  {d : D} {base' : F' → D'} {Y' : F' → Option (Center C)} {f₁ : F'}
  (he : M.IsVertexErasure M' ι d) (h' : IsTreeSphere M' base' Y' f₁ T)
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
  (hY : ∀ f, Y (M.face (ι (base' f))) = Y' f)
  (hl : ∀ x ∈ T.leaves (⇑(M'.rot⁻¹ * M'.flip)) (base' f₁), isMerged M ι d x = false)

include he h' hbase hY hl in
/-- The row is that without the vertex. -/
theorem IsTreeSphere.treeRow_subdivide :
    treeRow M base Y (M.face (ι (base' f₁)))
        (T.subdivide (⇑(M'.rot⁻¹ * M'.flip)) (isMerged M ι d) (base' f₁)) =
      treeRow M' base' Y' f₁ T := by
  rw [treeRow, treeRow, hbase, TreeShape.leaves_subdivide
      (s := ⇑(M.rot⁻¹ * M.flip)) (s' := ⇑(M'.rot⁻¹ * M'.flip))
      (b := isMerged M ι d) (j := ι)
    (fun _ hy => faceStep_of_not_merged he hy) (fun _ hy => faceStep_of_merged he hy) T _
    (marked_isMerged he h'.paired hl), List.map_map]
  exact List.map_congr_left fun y _ =>
    congrArg treeColour (colour_face_flip he hY h'.face_base y)

include he h' hbase hY hl in
/-- The isomorphism of the products keeps the row. -/
theorem IsTreeSphere.vertexBlockIso_treeFlat :
    (h'.vertexBlockIso he hbase hY hl).hom ≫ (treeFlat M' base' Y' f₁ T).hom =
      (treeFlat M base Y (M.face (ι (base' f₁)))
        (T.subdivide (⇑(M'.rot⁻¹ * M'.flip)) (isMerged M ι d) (base' f₁))).hom ≫
          eqToHom (congrArg (listObj id) (h'.treeRow_subdivide he hbase hY hl)) := by
  have hz : ((fun i => treeColour (Y (M.face (M.flip i)))) ∘ ι) =
      fun y => treeColour (Y' (M'.face (M'.flip y))) :=
    funext fun y => congrArg treeColour (colour_face_flip he hY h'.face_base y)
  simp only [IsTreeSphere.vertexBlockIso, treeFlat, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [TreeShape.flatIso_congr rfl rfl hz, reassoc_of% (TreeShape.flatIso_subdivide
    (z := fun i => treeColour (Y (M.face (M.flip i))))
      (s := ⇑(M.rot⁻¹ * M.flip)) (s' := ⇑(M'.rot⁻¹ * M'.flip))
      (b := isMerged M ι d) (j := ι)
    (fun _ hy => faceStep_of_not_merged he hy) (fun _ hy => faceStep_of_merged he hy) T
    (base' f₁) (marked_isMerged he h'.paired hl)),
    reassoc_of% (TreeShape.flatIso_congr (s := ⇑(M.rot⁻¹ * M.flip))
      (z := fun i => treeColour (Y (M.face (M.flip i)))) rfl (hbase f₁) rfl _),
    eqToHom_trans, eqToHom_trans]

end Sphere

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {L : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- **Values in a row along a chain.**  Above a chain of erasures at vertices between sides of the
one ordinary cell a tree sphere is a tree sphere, and the values agree in the row of the colours
of its leaves. -/
theorem VertexChain.exists_flat (P : VertexChain k M o base Z M' o' base' Z' ι l L)
    (hb : ∀ f, M.face (base f) = f) (hone : ∀ f g, Z f = none → Z g = none → f = g)
    (hl : ∀ v ∈ l, Z (M.face v) = none ∧ Z (M.face (M.rot v)) = none) {f₁ : F'} {T' : TreeShape}
    (h' : IsTreeSphere M' base' Z' f₁ T') :
    ∃ (f₀ : F) (T : TreeShape) (h : IsTreeSphere M base Z f₀ T)
      (e : treeRow M base Z f₀ T = treeRow M' base' Z' f₁ T'),
      ∀ x, evalTree k o' h' (L x) ≫ (treeFlat M' base' Z' f₁ T').hom.f =
        evalTree k o h x ≫
          ((treeFlat M base Z f₀ T).hom ≫ eqToHom (congrArg (listObj id) e)).f := by
  induction P with
  | refl =>
    exact ⟨f₁, T', h', rfl, fun x => by
      rw [LinearMap.id_apply, eqToHom_refl, Category.comp_id]⟩
  | step he ho hbase hbase₁ hY P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ v ι l L
    have hone₁ : ∀ f g, Z₁ f = none → Z₁ g = none → f = g := fun f g hf hg => by
      rw [← hbase₁ f, ← hbase₁ g]
      exact (he.face_eq_iff _ _).2
        (hone _ _ ((hY f).trans hf) ((hY g).trans hg))
    have hcol : ∀ x, Z₁ (M₁.face x) = Z (M.face (κ x)) := fun x => by
      rw [← hY, (he.face_eq_iff _ _).1 (hbase₁ (M₁.face x))]
    obtain ⟨f, T, h, e, hv⟩ := ih hbase₁ hone₁ (fun u hu => by
      rw [hcol, hcol, he.rot_apply]
      exact hl _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hu))) h'
    have hmerge : ∀ x ∈ T.leaves (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f),
        isMerged M κ v x = false := fun x hx => by
      refine Bool.eq_false_iff.2 fun hm => h.flip_leaf_notMem hx
        ((mem_walk_base_iff M₁ h.face_base f _).2 (hone₁ _ _ ?_ h.ordinary))
      rw [hcol, ← face_flip_image he]
      have hd := hl v List.mem_cons_self
      rcases (isMerged_eq_true_iff x).1 hm with e' | e'
      · rw [e', M.flip_flip]
        exact hd.1
      · rw [e', M.flip_flip]
        exact hd.2
    refine ⟨_, _, IsTreeSphere.subdivide he h hbase hY hmerge,
      (h.treeRow_subdivide he hbase hY hmerge).trans e, fun x => ?_⟩
    rw [LinearMap.comp_apply, hv, evalTree_extendedEraseVertexNet k he h hbase hY hmerge ho,
      Category.assoc, ← Center.comp_f, ← Category.assoc (h.vertexBlockIso he hbase hY hmerge).hom,
      h.vertexBlockIso_treeFlat he hbase hY hmerge, Category.assoc, eqToHom_trans]

section Band

open TuraevViro.Excision (CellRelabel leftDualColours)

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- The row of a tree sphere read along a map of its darts. -/
theorem treeFlat_eq_flatIso {Rm : Type t} {T : TreeShape} {f₀ : F'} (σ : Rm → Rm)
    (z : Rm → Center C) (g : D' → Rm) {b₀ : Rm}
    (hg : ∀ m < T.len 0, g ((⇑(M'.rot⁻¹ * M'.flip))^[m] (base' f₀)) = σ^[m] b₀)
    (hz : ∀ x ∈ T.leaves (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀),
      treeColour (Z' (M'.face (M'.flip x))) = z (g x))
    (e : treeBlock M' base' Z' f₀ T = T.block σ z b₀) :
    ∃ e' : treeRow M' base' Z' f₀ T = (T.leaves σ b₀).map z,
      eqToHom e ≫ (TreeShape.flatIso σ z T b₀).hom =
        (treeFlat M' base' Z' f₀ T).hom ≫ eqToHom (congrArg (listObj id) e') := by
  set s := ⇑(M'.rot⁻¹ * M'.flip)
  have hl := TreeShape.map_leaves s σ g T 0 hg
  have hr : treeRow M' base' Z' f₀ T = (T.leaves s (base' f₀)).map (z ∘ g) :=
    List.map_congr_left hz
  have hr' : (T.leaves s (base' f₀)).map (z ∘ g) = (T.leaves σ b₀).map z := by
    rw [← List.map_map, hl]
  refine ⟨hr.trans hr', ?_⟩
  have e₁ : T.block s (fun x => treeColour (Z' (M'.face (M'.flip x)))) (base' f₀) =
      T.block s (z ∘ g) (base' f₀) := TreeShape.block_congr s T (base' f₀) hz
  have e₂ := TreeShape.block_map s σ g z T 0 hg
  rw [show eqToHom e = eqToHom e₁ ≫ eqToHom e₂ from (eqToHom_trans _ _).symm, Category.assoc,
    TreeShape.flatIso_map σ g z T 0 hg e₂ (congrArg (listObj id) hr'),
    reassoc_of% (TreeShape.flatIso_leaves_congr (z' := z ∘ g) T (base' f₀) hz e₁
      (congrArg (listObj id) hr)),
    eqToHom_trans]

variable {Rm κ : Type t} [Finite Rm] [Fintype κ] [IsAlgClosed k] [IsSpherical C] [IsFusion k C]

open Classical in
/-- **Tree values of one functional in a row.**  Let two lists begin with the same sides and
continue with sides between two sides of the rim.  The tree values of one functional for these
lists agree in the row of the colours of the leaves. -/
theorem IsBandTreeValue.flat_eq
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {sgn : Rm → Bool} {c a₁ a₂ : List Rm}
    (ha : ∀ a ∈ a₁ ++ a₂, pair (S.next a) ≠ S.next a) (ha₂ : a₂ ≠ [])
    {S₁ S₂ : BandShape C Rm κ} (hS₁' : S₁ = { S with sign := sgn })
    (hS₂' : S₂ = { S with sign := sgn })
    {T₁ T₂ : TreeShape} {σ₁ τ₁ σ₂ τ₂ : Rm → Rm} {d₁ d₂ : Rm → κ}
    (hS₁ : IsTreePathShape S₁ pair (c ++ a₁) b₀ T₁ σ₁ τ₁ d₁)
    (hS₂ : IsTreePathShape S₂ pair (c ++ a₂) b₀ T₂ σ₂ τ₂ d₂)
    {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k} :
    let z₁ := fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d₁ b))
    let z₂ := fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d₂ b))
    ∀ (f₁ : 𝟙_ C ⟶ (T₁.block σ₁ z₁ b₀).1) (f₂ : 𝟙_ C ⟶ (T₂.block σ₂ z₂ b₀).1),
    IsBandTreeValue k r w S pair b₀ sgn (c ++ a₁) T₁ Φ (T₁.block σ₁ z₁ b₀) f₁ →
    IsBandTreeValue k r w S pair b₀ sgn (c ++ a₂) T₂ Φ (T₂.block σ₂ z₂ b₀) f₂ →
    ∃ e : (T₁.leaves σ₁ b₀).map z₁ = (T₂.leaves σ₂ b₀).map z₂,
      f₁ ≫ ((TreeShape.flatIso σ₁ z₁ T₁ b₀).hom ≫ eqToHom (congrArg (listObj id) e)).f =
        f₂ ≫ (TreeShape.flatIso σ₂ z₂ T₂ b₀).hom.f := by
  intro z₁ z₂ f₁ f₂ hf hf'
  subst hS₁' hS₂'
  obtain ⟨D, V, E, F, _, M, o, base, Y, Γ, j, disc, h, p, hp, x, hx, D₁, V₁, E₁, F₁, _, M₁, o₁,
    base₁, Z₁, ι₁, L₁, g₁, hT₁, e₁, P₁, rfl⟩ := hf
  obtain ⟨D', V', E', F', _, M', o', base', Y', Γ', j', disc', h', p', hp', x', hx', D₂, V₂, E₂,
    F₂, _, M₂, o₂, base₂, Z₂, ι₂', L₂', g₂, hT₂, e₂, P₂', rfl⟩ := hf'
  obtain ⟨R, hj, hdisc, hY, ho, hb⟩ := h.exists_relabel h'
  have hnet := IsBandIn.relabelNet_eq_of_bandNet_eq R hdim r hr hY ho hb hj h.band h'.band hdisc
    h.sphere h'.sphere h'.vert_ne (h'.band.cutRim.face_rim b₀)
    (fun f hf => h'.eq_of_none f _ hf (h'.band.cutRim.face_rim b₀)) h'.cover h'.root_cycle
    (.inr b₀) (fun d' => h'.component_eq d' _) (h'.eulerChar _) hw
    (fun g θ => (hx g θ).trans (hx' g θ).symm)
  have hop : ∀ d, p.1 d = p'.1 (R.dart d) := fun d => by
    obtain ⟨b | c, rfl⟩ := h.bijective_darts.2 d
    · show p.1 (j b) = p'.1 (R.dart (j b))
      have h₁ := p.2 (j b)
      have h₂ := p'.2 (j' b)
      rw [hp] at h₁
      rw [hp', h₁] at h₂
      rw [hj]
      simpa using h₂
    · show p.1 (M.flip (j c.1)) = p'.1 (R.dart (M.flip (j c.1)))
      rw [R.map_flip, hj, hp, hp']
  have hZ : ∀ f, leftDualColours Y f = leftDualColours Y' (R.face f) := fun f =>
    congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hY f)
  -- both chains on one decomposition
  obtain ⟨ι₂, l₂, L₂, P₂, hl₂, -, hL₂⟩ :=
    P₂'.exists_transport (by simp [ha₂]) R hZ hop hb
  obtain rfl : l₂ = (c ++ a₂).map j := List.map_injective_iff.2 R.dart.injective
    (hl₂.trans (by rw [List.map_map]; exact List.map_congr_left fun b _ => (hj b).symm))
  obtain ⟨Dc, Vc, Ec, Fc, _, Mc, oc, bc, Zc, κc, ν₁, b₁, U₁, W₁, H₁, G₁, hb₁, -, hU₁⟩ :=
    P₁.exists_split (c.map j) (a₁.map j) List.map_append
  obtain ⟨Dc', Vc', Ec', Fc', _, Mc', oc', bc', Zc', κc', ν₂, b₂, U₂, W₂, H₂, G₂, hb₂, -, hU₂⟩ :=
    P₂.exists_split (c.map j) (a₂.map j) List.map_append
  obtain ⟨R', hZ', ho', hb', hd', hR'⟩ := H₁.exists_relabel H₂ (reflRelabel M)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (List.map_id _)
  obtain ⟨ν₂', l', W₂', G₂', hl', -, hW₂⟩ := G₂.exists_transport
    (fun e => ha₂ (List.map_eq_nil_iff.1 (hb₂.symm.trans (by rw [e, List.map_nil]))))
    R' hZ' ho' hb'
  have hbc := H₁.face_base' k base.2
  have hnone : ∀ y, Zc (Mc.face y) = none ↔ Y (M.face (κc y)) = none := fun y => by
    rw [← H₁.colour_eq k base.2, (H₁.face_eq_iff k _ _).1 (hbc _)]
    exact Option.map_eq_none_iff
  have hone : ∀ f g, Zc f = none → Zc g = none → f = g := fun f g hf hg => by
    rw [← hbc f, ← hbc g]
    exact (H₁.face_eq_iff k _ _).2 (h.eq_of_none _ _ ((hnone _).1 (by rw [hbc]; exact hf))
      ((hnone _).1 (by rw [hbc]; exact hg)))
  have hside : ∀ v : Dc, (∃ a ∈ a₁ ++ a₂, κc v = j a) →
      Zc (Mc.face v) = none ∧ Zc (Mc.face (Mc.rot v)) = none := by
    rintro v ⟨a, ha', hv⟩
    rw [hnone, hnone, H₁.rot_apply k, hv, h.rot_rim, h.flip_pair _ (ha a ha')]
    exact ⟨h.band.cutRim.face_rim a, h.band.cutRim.face_rim _⟩
  obtain ⟨f₀, T, hT, er₁, hv₁⟩ := G₁.exists_flat hbc hone (fun v hv => hside v (by
    have := List.mem_map_of_mem (f := κc) hv
    rw [hb₁, List.mem_map] at this
    obtain ⟨a, ha', e⟩ := this
    exact ⟨a, List.mem_append_left _ ha', e.symm⟩)) hT₁
  obtain ⟨f₀', T', hT', er₂, hv₂⟩ := G₂'.exists_flat hbc hone (fun v hv => hside v (by
    have := List.mem_map_of_mem (f := κc') (hl' ▸ List.mem_map_of_mem (f := R'.dart) hv)
    rw [hb₂, List.mem_map, ← hd'] at this
    obtain ⟨a, ha', e⟩ := this
    exact ⟨a, List.mem_append_right _ ha', e.symm⟩)) hT₂
  obtain rfl := hone _ _ hT'.ordinary hT.ordinary
  obtain rfl := hT'.shape_eq hT
  -- the rows of the two trees
  have hflat : ∀ {D₁ V₁ E₁ F₁ : Type t} [Finite D₁] {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
      {o₁ : Orientation M₁} {base₁ : F₁ → D₁} {Z₁ : F₁ → Option (Center C)} {ι : D₁ → D}
      {l : List Rm} {L : extendedSpace k C M p base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M₁ o₁ base₁ Z₁} {T : TreeShape} {σ τ : Rm → Rm} {d : Rm → κ}
      (_ : VertexChain k M p base.1 (leftDualColours Y) M₁ o₁ base₁ Z₁ ι (l.map j) L)
      (_ : IsTreePathShape { S with sign := sgn } pair l b₀ T σ τ d) {g : F₁}
      (hTg : IsTreeSphere M₁ base₁ Z₁ g T),
      let z := fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))
      ∀ e : treeBlock M₁ base₁ Z₁ g T = T.block σ z b₀,
      ∃ e' : treeRow M₁ base₁ Z₁ g T = (T.leaves σ b₀).map z,
        eqToHom e ≫ (TreeShape.flatIso σ z T b₀).hom =
          (treeFlat M₁ base₁ Z₁ g T).hom ≫ eqToHom (congrArg (listObj id) e') := by
    intro D₁ V₁ E₁ F₁ _ M₁ o₁ base₁ Z₁ ι l L T σ τ d P hS g hTg z e
    have : Nonempty Rm := ⟨b₀⟩
    obtain ⟨g', hT', hword, hcol, -⟩ := hS.isTreeSphere_of_chain (h.reorient hp) P
    have hone₁ : g' = g := by
      rw [← hT'.face_base g', ← hTg.face_base g, P.face_eq_iff k]
      refine h.eq_of_none _ _ (Option.map_eq_none_iff.1 ((P.colour_eq k base.2 _).trans ?_))
        (Option.map_eq_none_iff.1 ((P.colour_eq k base.2 _).trans ?_))
      exacts [hT'.ordinary, hTg.ordinary]
    subst hone₁
    refine treeFlat_eq_flatIso σ z (fun y => Function.invFun j (ι y)) (fun m hm => ?_)
      (fun y hy => ?_) e
    · rw [hword m hm, Function.leftInverse_invFun h.band.cutRim.injective]
    · obtain ⟨m, hm, rfl⟩ := List.mem_iterate.1
        ((T.word_perm 0 _ hTg.paired).mem_iff.2 (List.mem_append_left _ hy))
      rw [hword m hm, Function.leftInverse_invFun h.band.cutRim.injective]
      refine congrArg treeColour (hcol m hm ?_)
      have hl := TreeShape.map_leaves (⇑(M₁.rot⁻¹ * M₁.flip)) σ
        (fun y => Function.invFun j (ι y)) T 0 fun m hm => by
          rw [hword m hm, Function.leftInverse_invFun h.band.cutRim.injective]
      rw [← hl]
      refine List.mem_map.2 ⟨_, hy, ?_⟩
      rw [hword m hm, Function.leftInverse_invFun h.band.cutRim.injective]
  obtain ⟨e₁', he₁⟩ := hflat P₁ hS₁ hT₁ e₁
  obtain ⟨e₂', he₂⟩ := hflat P₂ hS₂ hT₂ e₂
  refine ⟨(e₁'.symm.trans er₁.symm).trans (er₂.trans e₂'), ?_⟩
  have hy : W₁ (U₁ (extendedReorient k M o p base.1 (leftDualColours Y) x.1)) = W₁ _ := rfl
  have hw₂ : L₂' (extendedReorient k M' o' p' base'.1 (leftDualColours Y') x'.1) =
      W₂' (U₁ (extendedReorient k M o p base.1 (leftDualColours Y) x.1)) := by
    rw [hW₂, (hR' _).trans (congrArg U₂ (relabelNet_refl _ _ _ _)), ← hU₂, hL₂,
      relabelNet_extendedReorient R hZ ho hop hb, hnet]
  have hf : ∀ {X Y : Center C} (e : X = Y), eqToHom (congrArg (·.1) e) = (eqToHom e).f := by
    rintro X _ rfl
    rfl
  rw [hf e₁, hf e₂, Category.assoc, Category.assoc, ← Center.comp_f, ← Center.comp_f,
    reassoc_of% he₁, he₂, hU₁, hw₂, Center.comp_f, Center.comp_f, Center.comp_f,
    ← Category.assoc (evalTree k o₁ hT₁ _), ← Category.assoc (evalTree k o₂ hT₂ _), hv₁, hv₂]
  simp only [Category.assoc, ← Center.comp_f, eqToHom_trans]

end Band

end ShortProofs.TuraevViroExtended
