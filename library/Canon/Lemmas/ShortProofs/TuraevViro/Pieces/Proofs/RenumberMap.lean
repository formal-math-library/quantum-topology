/-
The map of a relative complex under a renumbering of its vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Proofs.RenumberSlots
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscsTrans
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RenumberDeltas
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RenumberExtract

/-!
# Renumbering a relative complex

When the vertices of a relative complex are renumbered so that the sides of the discs keep their
directions, the map intertwines the relabellings of its two ends.  When the source keeps its
numbers, it is followed by the relabelling of the target.

## Main results

* `map_renumber_ends_refl`: the renumbered map, the discs keeping their names.
* `map_renumber`: the source keeps its numbers.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro ShortProofs.TuraevViroExtended.Pieces
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

namespace ShortProofs.TuraevViroExtended

section Surface

variable {a b : ℕ} {ι : Type} {A : PreAbstractSimplicialComplex (Fin a)}
  {R : Set (Fin 3 → Fin a)} {u : ι → Fin a} {B : PreAbstractSimplicialComplex (Fin b)}
  {R' : Set (Fin 3 → Fin b)} {u' : ι → Fin b} {U : DiscClosure A R u} {U' : DiscClosure B R' u'}
  {τ : Fin a ≃ Fin b} (h : IsRelabelling U U' τ (Equiv.refl ι))

/-- The vertices of a relabelled triangle are the images of its vertices. -/
theorem verts_tri (t : A.OrdTriangle) : (h.tri t).verts = t.verts.image τ := by
  classical
  have hsub : ∀ {m : ℕ} {A : PreAbstractSimplicialComplex (Fin m)} {R : Set (Fin 3 → Fin m)}
      {u : ι → Fin m} (U : DiscClosure A R u) (t : A.OrdTriangle) (d : A.Dart),
      U.face d = Sum.inl t → d.1.1 ∈ t.verts := by
    intro m A R u U t d hd
    have hmem : d ∈ walk U.toMap (U.base.1 (Sum.inl t)) :=
      (mem_walk_iff _ _ _).2 (hd.trans (U.face_side t).symm)
    rw [U.walk_triangle t] at hmem
    generalize decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ R) = b at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> cases b <;>
      simp [OrdTriangle.side, Dart.swap, OrdTriangle.verts]
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨d, hd, hda⟩ : ∃ d : A.Dart, U.face d = Sum.inl t ∧ d.1.1 = a := by
      have hface : ∀ i, U.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ R)) i) = Sum.inl t :=
        fun i => by
          have hm : t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ R)) i ∈
              walk U.toMap (U.base.1 (Sum.inl t)) := by
            rw [U.walk_triangle t]
            fin_cases i <;> simp
          exact ((mem_walk_iff _ _ _).1 hm).trans (U.face_side t)
      generalize decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ R) = b at hface
      obtain rfl | rfl | rfl : a = t.1.1 ∨ a = t.1.2.1 ∨ a = t.1.2.2 := by
        simpa [OrdTriangle.verts] using ha
      all_goals cases b
      all_goals first
        | exact ⟨_, hface 0, rfl⟩ | exact ⟨_, hface 1, rfl⟩ | exact ⟨_, hface 2, rfl⟩
    subst hda
    refine hsub U' (h.tri t) (h.mapDart d) ?_
    rw [← h.mapFaceFun_face, hd]
    exact h.cells_face_triFun t
  · rw [Finset.card_image_of_injective _ τ.injective, t.card_verts, (h.tri t).card_verts]

variable {m m' : ℕ} {M : PreAbstractSimplicialComplex (Fin m)} (f : Fin m ≃ Fin m')
  {g : Fin a → Fin m} (hg : StrictMono g) (hA : ∀ s ∈ A.faces, s.image g ∈ M.faces)
  {g' : Fin b → Fin m'} (hg' : StrictMono g') (hB : ∀ s ∈ B.faces, s.image g' ∈ (M.map f).faces)
  (hσ : ∀ x, g' (τ x) = f (g x))

include hσ in
/-- A triangle of an end in the renumbered complex. -/
theorem mapTri_tri (t : A.OrdTriangle) :
    mapTri f (RelativeComplex.mapTriangle g hg hA t) =
      RelativeComplex.mapTriangle g' hg' hB (h.tri t) := by
  refine OrdTriangle.verts_injective ((verts_ordTriangleEquivMap _ _).trans ?_)
  have himg : ∀ {a b : ℕ} {A : PreAbstractSimplicialComplex (Fin a)}
      {B : PreAbstractSimplicialComplex (Fin b)} (g : Fin a → Fin b) (hg : StrictMono g)
      (hA : ∀ s ∈ A.faces, s.image g ∈ B.faces) (t : A.OrdTriangle),
      (RelativeComplex.mapTriangle g hg hA t).verts = t.verts.image g := fun g hg hA t => by
    simp [OrdTriangle.verts, RelativeComplex.mapTriangle, Finset.image_insert]
  rw [himg, himg, verts_tri h, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun x _ => (hσ x).symm

include hσ in
/-- An edge of an end in the renumbered complex. -/
theorem mapEdge_edge (e : A.OrdEdge) :
    ordEdgeEquivMap f.injective.injOn (RelativeComplex.mapEdge g hg hA e) =
      RelativeComplex.mapEdge g' hg' hB (h.cells.edge e) := by
  have himg : ∀ {a b : ℕ} {A : PreAbstractSimplicialComplex (Fin a)}
      {B : PreAbstractSimplicialComplex (Fin b)} (g : Fin a → Fin b) (hg : StrictMono g)
      (hA : ∀ s ∈ A.faces, s.image g ∈ B.faces) (e : A.OrdEdge),
      (RelativeComplex.mapEdge g hg hA e).verts = e.verts.image g := fun g hg hA e => by
    simp [OrdEdge.verts, RelativeComplex.mapEdge, Finset.image_insert]
  have hedge : ∀ d : B.Dart, d.edge.verts = {d.1.1, d.1.2} := fun d => by
    by_cases h' : d.1.1 < d.1.2
    · simp [OrdEdge.verts, Dart.edge, h']
    · simp [OrdEdge.verts, Dart.edge, Dart.swap, h', Finset.pair_comm]
  refine OrdEdge.verts_injective ((verts_ordEdgeEquivMap _ _).trans ?_)
  have he : (h.cells.edge e).verts = e.verts.image τ := by
    refine (hedge (h.mapDart ⟨e.1, e.2.1.ne, e.2.2⟩)).trans ?_
    simp only [OrdEdge.verts, Finset.image_insert, Finset.image_singleton]
    rfl
  rw [himg, himg, he, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun x _ => (hσ x).symm

end Surface

section Ends

variable {n n₁ n' n'' m m' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {K'' : PreAbstractSimplicialComplex (Fin n'')}
  {P'' : Set (Fin 3 → Fin n'')} {v'' : ι → Fin n''} {S : DiscClosure K P v}
  {S₁ : DiscClosure K₁ P₁ v₁} {T : DiscClosure K' P' v'} {T' : DiscClosure K'' P'' v''}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)} {f : Fin m ≃ Fin m'}
  {Q' : Set (Fin 4 → Fin m')} {σ₀ : Fin n ≃ Fin n₁} {σ : Fin n' ≃ Fin n''}
  (h₀ : IsRelabelling S S₁ σ₀ (Equiv.refl ι)) (h : IsRelabelling T T' σ (Equiv.refl ι))
  (W : RelativeComplex S T L Q) (W' : RelativeComplex S₁ T' (L.map f) Q')
  (hs : ∀ a, W'.source (σ₀ a) = f (W.source a)) (ht : ∀ a, W'.target (σ a) = f (W.target a))
  (hdisc : ∀ j, ∀ d ∈ walk S.toMap (S.base.1 (Sum.inr j)),
    (d.1.2 < d.1.1 ↔ σ₀ d.1.2 < σ₀ d.1.1))

include W W' hs ht hdisc in
/-- The sides of the discs keep their directions. -/
theorem disc_lt_iff (j : ι) (d : K'.Dart) (hd : d ∈ walk T.toMap (T.base.1 (Sum.inr j))) :
    d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1 := by
  have hmem : (W.target d.1.1, W.target d.1.2) ∈ (walk T.toMap (T.base.1 (Sum.inr j))).map
      fun d => (W.target d.1.1, W.target d.1.2) := List.mem_map.2 ⟨d, hd, rfl⟩
  rw [← W.disc_sides j, List.mem_map] at hmem
  obtain ⟨d₀, hd₀, he⟩ := hmem
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
  simp only at h₁ h₂
  calc d.1.2 < d.1.1 ↔ W.source d₀.1.2 < W.source d₀.1.1 := by
        rw [h₁, h₂, W.target_strictMono.lt_iff_lt]
    _ ↔ d₀.1.2 < d₀.1.1 := W.source_strictMono.lt_iff_lt
    _ ↔ σ₀ d₀.1.2 < σ₀ d₀.1.1 := hdisc j d₀ hd₀
    _ ↔ W'.source (σ₀ d₀.1.2) < W'.source (σ₀ d₀.1.1) := W'.source_strictMono.lt_iff_lt.symm
    _ ↔ σ d.1.2 < σ d.1.1 := by
        rw [hs, hs, h₁, h₂, ← ht, ← ht, W'.target_strictMono.lt_iff_lt]

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [IsAlgClosed k]

include h₀ h hs ht in
omit [IsAlgClosed k] in
/-- The factors of the vertices and edges do not change. -/
theorem cellWeight_renumber
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (ℓ : L.OrdEdge → SimpleClass C) :
    W'.cellWeight k r D (mapLabels k f ℓ) = W.cellWeight k r D ℓ := by
  classical
  let emap : L.OrdEdge ≃ (L.map f).OrdEdge := ordEdgeEquivMap f.injective.injOn
  have hv : ∀ e, (emap e).verts = e.verts.image f := verts_ordEdgeEquivMap _
  have hsrc : ∀ a, emap (W.sourceEdge a) = W'.sourceEdge (h₀.cells.edge a) := fun a =>
    mapEdge_edge h₀ f W.source_strictMono W.image_source_mem W'.source_strictMono
      W'.image_source_mem hs a
  have htgt : ∀ a, emap (W.targetEdge a) = W'.targetEdge (h.cells.edge a) := fun a =>
    mapEdge_edge h f W.target_strictMono W.image_target_mem W'.target_strictMono
      W'.image_target_mem ht a
  have hlab : ∀ e, PivotalCategoryB.scalarDim k (mapLabels k f ℓ (emap e)).out =
      PivotalCategoryB.scalarDim k (ℓ e).out ∧ r.1 (mapLabels k f ℓ (emap e)) = r.1 (ℓ e) := by
    intro e
    have hve := hv e
    have h1 := Finset.ext_iff.1 hve (emap e).1.1
    have h2 := Finset.ext_iff.1 hve (emap e).1.2
    simp only [OrdEdge.verts, Finset.mem_insert, Finset.mem_singleton, Finset.image_insert,
      Finset.image_singleton, true_or, or_true, true_iff] at h1 h2
    have hne := (emap e).2.1.ne
    show PivotalCategoryB.scalarDim k (renumberLabels k f (edgeLabels k ℓ) (emap e).1.1
      (emap e).1.2).out = _ ∧ r.1 (renumberLabels k f (edgeLabels k ℓ) _ _) = _
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;>
      first
        | exact absurd (h1.trans h2.symm) hne
        | rw [renumberLabels_apply_of_lt k e.2.1, edgeLabels_edge]
          exact ⟨rfl, rfl⟩
        | rw [renumberLabels_apply_of_gt k e.2.1, edgeLabels_edge]
          exact ⟨scalarDim_out_dual k _, hr _⟩
  unfold RelativeComplex.cellWeight
  congr 1
  · refine (finprod_eq_of_bijective f f.bijective fun x => ?_).symm
    have h1 : f x ∈ Set.range W'.source ↔ x ∈ Set.range W.source := by
      simp [Set.mem_range, σ₀.surjective.exists, hs]
    have h2 : f x ∈ Set.range W'.target ↔ x ∈ Set.range W.target := by
      simp [Set.mem_range, σ.surjective.exists, ht]
    simp only [RelativeComplex.cellFactor, h1, h2]
    split_ifs <;> rfl
  · refine (finprod_eq_of_bijective emap emap.bijective fun e => ?_).symm
    have h1 : emap e ∈ Set.range W'.sourceEdge ↔ e ∈ Set.range W.sourceEdge := by
      simp [Set.mem_range, h₀.cells.edge.surjective.exists, ← hsrc]
    have h2 : emap e ∈ Set.range W'.targetEdge ↔ e ∈ Set.range W.targetEdge := by
      simp [Set.mem_range, h.cells.edge.surjective.exists, ← htgt]
    simp only [RelativeComplex.cellFactor, h1, h2, hlab e]

variable (Y : ι → Center C) [Fintype ι] [Fintype (SimpleClass C)] [Fintype L.OrdTriangle]
  [Fintype K.OrdTriangle] [Fintype K₁.OrdTriangle] [Fintype K'.OrdTriangle]
  [Fintype K''.OrdTriangle] [Fintype (L.map f).OrdTriangle] [Fintype L.OrdTetrahedron]
  [Fintype (L.map f).OrdTetrahedron]
  (hQQ' : ∀ w : Fin 4 → Fin m, Function.Injective w → Finset.univ.image w ∈ L.faces →
    (f ∘ w ∈ Q' ↔ w ∈ Q))

include h₀ h hs ht hdisc hQQ' in
omit [Fintype ι] in
open Classical in
/-- **The two state sums of a labelling.** -/
theorem sum_stateTerm_renumber
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (ℓ : L.OrdEdge → SimpleClass C) :
    ∑ s' : ∀ t', DiscClosure.State k (mapLabels k f ℓ) t',
        (∏ τ, (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Q'ᶜ
          (fun e => label k (mapLabels k f ℓ e)) s' τ) •
          (W'.stateTerm k Y ⟨mapLabels k f ℓ, s'⟩ ∘ₗ (h₀.relabel k Y r).toLinearMap) =
      ∑ s : ∀ t, DiscClosure.State k ℓ t,
        (∏ τ, (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
          (fun e => label k (ℓ e)) s τ) •
          ((h.relabel k Y r).toLinearMap ∘ₗ W.stateTerm k Y ⟨ℓ, s⟩) := by
  set ℓ' := mapLabels k f ℓ with hℓ'
  set lS := ℓ ∘ W.sourceEdge with hlS
  set L₀ := ℓ' ∘ W'.sourceEdge with hL₀
  set L' := ℓ' ∘ W'.targetEdge with hL'
  have hl₀ : ∀ e : K.OrdEdge, lS e = edgeLabels k ℓ (W.source e.1.1) (W.source e.1.2) := fun e =>
    (edgeLabels_edge k ℓ (W.sourceEdge e)).symm
  have hd₀ : ∀ a, S.discSides Y lS a = S₁.discSides Y L₀ a :=
    h₀.discSides_relabel k ℓ f W.source_strictMono hs hl₀ (fun _ => rfl) Y hdisc
  have hE : ∀ a, S.discSides Y lS a = T'.discSides Y L' a := fun a =>
    (hd₀ a).trans (W'.discSides_eq Y ℓ' a)
  let E : (∀ t, DiscClosure.State k lS t) → (∀ t', DiscClosure.State k L' t') →
      (S.space k Y →ₗ[k] T'.space k Y) := fun α τ' =>
    T'.stateInsert k Y L' τ' ∘ₗ discTransport k hE ∘ₗ S.stateExtract k Y lS α
  let srcT := RelativeComplex.mapTriangle W.source W.source_strictMono W.image_source_mem
  let tgtT := RelativeComplex.mapTriangle W.target W.target_strictMono W.image_target_mem
  let coeff₀ : (∀ t, DiscClosure.State k lS t) → (∀ t, DiscClosure.State k L₀ t) → k := fun α β =>
    ∏ t, IsRelabelling.relabelCoeff k (P := P) ℓ f W.source_strictMono (L := L₀) (l := lS) t (α t)
      (β (h₀.tri t))
  have hcongr : ∀ {t₁ t₂ : (L.map f).OrdTriangle} (_ : t₁ = t₂)
      (s' : ∀ t', DiscClosure.State k ℓ' t'), (s' t₁ : ℕ) = s' t₂ := by
    rintro t₁ _ rfl s'
    rfl
  have hcast : ∀ {t₁ t₂ : (L.map f).OrdTriangle} (e : t₁ = t₂) (j : DiscClosure.State k ℓ' t₂),
      ∃ i : DiscClosure.State k ℓ' t₁, stateIndex k ℓ' t₂ j = stateIndex k ℓ' t₁ i ∧
        (i : ℕ) = j := by
    rintro t₁ _ rfl j
    exact ⟨j, rfl, rfl⟩
  have hterm' : ∀ s', W'.stateTerm k Y ⟨ℓ', s'⟩ ∘ₗ (h₀.relabel k Y r).toLinearMap =
      ∑ α, coeff₀ α (W'.sourceState k ⟨ℓ', s'⟩) • E α (W'.targetState k ⟨ℓ', s'⟩) := by
    intro s'
    show (T'.stateInsert k Y L' _ ∘ₗ discTransport k _ ∘ₗ S₁.stateExtract k Y L₀ _) ∘ₗ _ = _
    have hR := h₀.stateExtract_comp_relabel k ℓ f W.source_strictMono W'.source_strictMono hs
      hl₀ (fun _ => rfl) Y hdisc r hr hd₀ (W'.sourceState k ⟨ℓ', s'⟩)
    refine LinearMap.ext fun z => ?_
    let F := T'.stateInsert k Y L' (W'.targetState k ⟨ℓ', s'⟩) ∘ₗ
      discTransport k (W'.discSides_eq Y ℓ')
    have hsum : ∀ G : (∀ t, DiscClosure.State k lS t) → (S.space k Y →ₗ[k] S₁.discsSpace k Y L₀),
        (∑ α, G α) z = ∑ α, G α z := fun G => LinearMap.sum_apply _ _ _
    refine ((congrArg F ((LinearMap.congr_fun hR z).trans (hsum _))).trans
      (map_sum F _ _)).trans ?_
    refine Eq.trans ?_ (LinearMap.sum_apply (M := S.space k Y) _ _ _).symm
    refine Finset.sum_congr rfl fun α _ => (map_smul F _ _).trans ?_
    refine congrArg (coeff₀ α _ • T'.stateInsert k Y L' _ ·) ?_
    exact LinearMap.congr_fun (discTransport_comp k hd₀ _) _
  have hd : ∀ a, T.discSides Y (ℓ ∘ W.targetEdge) a = T'.discSides Y L' a :=
    h.discSides_relabel k ℓ f W.target_strictMono ht
      (fun e => (edgeLabels_edge k ℓ (W.targetEdge e)).symm) (fun _ => rfl) Y
      (disc_lt_iff W W' hs ht hdisc)
  have hterm : ∀ s, (h.relabel k Y r).toLinearMap ∘ₗ W.stateTerm k Y ⟨ℓ, s⟩ =
      ∑ τ' : ∀ t', DiscClosure.State k L' t',
        (∏ t, IsRelabelling.relabelCoeff k (P := P') ℓ f W.target_strictMono (L := L')
          (l := ℓ ∘ W.targetEdge) t (W.targetState k ⟨ℓ, s⟩ t) (τ' (h.tri t))) •
          E (W.sourceState k ⟨ℓ, s⟩) τ' := by
    intro s
    show _ ∘ₗ (T.stateInsert k Y _ _ ∘ₗ discTransport k _ ∘ₗ S.stateExtract k Y _ _) = _
    have hR := h.relabel_stateInsert k ℓ f W.target_strictMono W'.target_strictMono ht
      (l := ℓ ∘ W.targetEdge) (L := L') (fun e => (edgeLabels_edge k ℓ (W.targetEdge e)).symm)
      (fun _ => rfl) Y r hr (disc_lt_iff W W' hs ht hdisc) hd (W.targetState k ⟨ℓ, s⟩)
    refine LinearMap.ext fun z => ?_
    refine (LinearMap.congr_fun hR (discTransport k (W.discSides_eq Y ℓ)
      (S.stateExtract k Y lS (W.sourceState k ⟨ℓ, s⟩) z))).trans ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, E]
    refine Finset.sum_congr rfl fun τ' _ => congrArg (_ • T'.stateInsert k Y L' τ' ·) ?_
    exact LinearMap.congr_fun (discTransport_comp k _ hd) _
  -- the forms on the legs of a source state and a new target state
  let A := K.OrdTriangle ⊕ K'.OrdTriangle
  let cst : (∀ t, DiscClosure.State k lS t) → (∀ t', DiscClosure.State k L' t') → ∀ a : A,
      (modelEdges k (edgeLabels k ℓ)).TriState (endTriangle W a).1.1 (endTriangle W a).1.2.1
        (endTriangle W a).1.2.2 := fun α τ' a => match a with
    | .inl t => legState k ℓ (srcT t) (α t)
    | .inr t => renumberedState k f (edgeLabels k ℓ)
        (fun _ _ _ => stateIndex k L' (h.tri t) (τ' (h.tri t))) (W.target t.1.1) (W.target t.1.2.1)
        (W.target t.1.2.2) (W.target_strictMono t.2.1).ne
        (W.target_strictMono (t.2.1.trans t.2.2.1)).ne (W.target_strictMono t.2.2.1).ne
  let vec := IsVectorEnd K P K' P'
  have hind : ∀ {X : Type} [Fintype X] (F : X → k) (p : X → Prop) (q : Prop) [Decidable q],
      (∀ x, (p x → F x = 1) ∧ (¬p x → F x = 0)) → ((∀ x, p x) ↔ q) →
        ∏ x, F x = if q then 1 else 0 := by
    intro X _ F p q _ hF hpq
    split_ifs with hq
    · exact Finset.prod_eq_one fun x _ => (hF x).1 (hpq.2 hq x)
    · obtain ⟨x, hx⟩ := not_forall.1 (mt hpq.1 hq)
      exact Finset.prod_eq_zero (Finset.mem_univ x) ((hF x).2 hx)
  have hleg : ∀ α τ' s,
      ∏ a, legForm k ℓ (vec a) (cst α τ' a) (legState k ℓ (endTriangle W a) (s (endTriangle W a))) =
        (if W.sourceState k ⟨ℓ, s⟩ = α then 1 else 0) *
          ∏ t, IsRelabelling.relabelCoeff k (P := P') ℓ f W.target_strictMono (L := L')
            (l := ℓ ∘ W.targetEdge) t (W.targetState k ⟨ℓ, s⟩ t) (τ' (h.tri t)) := by
    intro α τ' s
    rw [Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (hind _ _ _ (fun t => ?_) funext_iff.symm) rfl
    have hl := legForm_legState k ℓ (vec (Sum.inl t)) (srcT t) (α t) (s (srcT t))
    exact ⟨fun e => hl.trans (if_pos e), fun e => hl.trans (if_neg e)⟩
  have hswap : ∀ {a b c : Fin m} (p : Prop)
      (x y : (modelEdges k (edgeLabels k ℓ)).TriState a b c),
      legForm k ℓ p x y = legForm k ℓ (¬p) y x := fun p x y => by
    by_cases hp : p <;> simp [legForm, hp]
  have hleg' : ∀ α τ' s',
      ∏ a, legForm k ℓ (vec a) (cst α τ' a)
          (legState' k f ℓ (endTriangle W a) (s' (mapTri f (endTriangle W a)))) =
        coeff₀ α (W'.sourceState k ⟨ℓ', s'⟩) *
          (if W'.targetState k ⟨ℓ', s'⟩ = τ' then 1 else 0) := by
    intro α τ' s'
    rw [Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ => ?_)
      (hind _ (fun t => W'.targetState k ⟨ℓ', s'⟩ (h.tri t) = τ' (h.tri t)) _ (fun t => ?_)
        ⟨fun H => funext fun t' => ?_, fun H t => congrFun H _⟩)
    · have e := mapTri_tri h₀ f W.source_strictMono W.image_source_mem W'.source_strictMono
        W'.image_source_mem hs t
      obtain ⟨j, hj, hjv⟩ := hcast e (W'.sourceState k ⟨ℓ', s'⟩ (h₀.tri t))
      obtain rfl : j = s' (mapTri f (srcT t)) := Fin.ext (hjv.trans (hcongr e s').symm)
      refine (hswap _ _ _).trans ?_
      show _ = legForm k ℓ (![t.1.1, t.1.2.1, t.1.2.2] ∉ P)
        (renumberedState k f (edgeLabels k ℓ) _ _ _ _ _ _ _) _
      rw [show stateIndex k L₀ (h₀.tri t) (W'.sourceState k ⟨ℓ', s'⟩ (h₀.tri t)) = _ from hj]
      rfl
    · have e := mapTri_tri h f W.target_strictMono W.image_target_mem W'.target_strictMono
        W'.image_target_mem ht t
      obtain ⟨j, hj, hjv⟩ := hcast e (τ' (h.tri t))
      have hc : cst α τ' (Sum.inr t) = legState' k f ℓ (tgtT t) j := by
        show renumberedState k f (edgeLabels k ℓ) _ _ _ _ _ _ _ =
          renumberedState k f (edgeLabels k ℓ) _ _ _ _ _ _ _
        rw [show stateIndex k L' (h.tri t) (τ' (h.tri t)) = _ from hj]
      have hl : legForm k ℓ (vec (Sum.inr t)) (cst α τ' (Sum.inr t))
          (legState' k f ℓ (tgtT t) (s' (mapTri f (tgtT t)))) =
            if s' (mapTri f (tgtT t)) = j then 1 else 0 :=
        (congrArg (fun c => legForm k ℓ (vec (Sum.inr t)) c _) hc).trans
          (legForm_legState' k f ℓ (vec (Sum.inr t)) (tgtT t) j (s' (mapTri f (tgtT t))))
      have hiff : W'.targetState k ⟨ℓ', s'⟩ (h.tri t) = τ' (h.tri t) ↔
          s' (mapTri f (tgtT t)) = j := by
        rw [Fin.ext_iff, Fin.ext_iff, hjv, hcongr e s']
      exact ⟨fun e => hl.trans (if_pos (hiff.1 e)), fun e => hl.trans (if_neg (mt hiff.2 e))⟩
    · obtain ⟨t, rfl⟩ := h.tri.surjective t'
      exact H t
  simp only [hterm', hterm, Finset.smul_sum, smul_smul]
  calc
    _ = ∑ s' : ∀ t', DiscClosure.State k ℓ' t', ∑ α, ∑ τ',
        ((∏ τ, (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Q'ᶜ
          (fun e => label k (ℓ' e)) s' τ) *
          ∏ a, legForm k ℓ (vec a) (cst α τ' a)
            (legState' k f ℓ (endTriangle W a) (s' (mapTri f (endTriangle W a))))) • E α τ' := by
      refine Finset.sum_congr rfl fun s' _ => Finset.smul_sum.trans
        (Finset.sum_congr rfl fun α _ => (smul_smul _ _ _).trans ?_)
      simp only [hleg', mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ α, ∑ τ', (∑ s : ∀ t, DiscClosure.State k ℓ t,
        (∏ τ, (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
          (fun e => label k (ℓ e)) s τ) *
          ∏ a, legForm k ℓ (vec a) (cst α τ' a)
            (legState k ℓ (endTriangle W a) (s (endTriangle W a)))) • E α τ' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ' _ => ?_
      rw [← Finset.sum_smul]
      refine congrArg (· • E α τ') (sum_prod_renumber k f ℓ Q Q' W'.isOrientation hQQ'
        (endTriangle W) vec (cst α τ') ?_ ?_).symm
      · exact existsUnique_vectorSlot_or_end W
      · exact existsUnique_covectorSlot_or_end W
    _ = _ := by
      simp only [Finset.sum_smul, hleg]
      rw [Finset.sum_comm]
      refine Eq.trans ?_ (Finset.sum_comm)
      refine Finset.sum_congr rfl fun τ' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, one_mul, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]

include h₀ h hs ht hdisc hQQ' in
omit [Fintype ι] [Fintype (SimpleClass C)] [Fintype L.OrdTriangle] [Fintype K.OrdTriangle]
  [Fintype K₁.OrdTriangle] [Fintype K'.OrdTriangle] [Fintype K''.OrdTriangle]
  [Fintype (L.map f).OrdTriangle] [Fintype L.OrdTetrahedron]
  [Fintype (L.map f).OrdTetrahedron] in
/-- **The map of a renumbered relative complex** intertwines the relabellings of the ends. -/
theorem map_renumber_ends_refl
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    W'.map k Y r D ∘ₗ (h₀.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap =
      (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ W.map k Y r D := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype L.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype (L.map f).OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype (L.map f).OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype K.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype K'.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype K₁.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype K''.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype (L.map f).OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  rw [W'.map_eq_sum k Y r D, W.map_eq_sum k Y r D, Fintype.sum_sigma, Fintype.sum_sigma]
  refine LinearMap.ext fun (z : S.space k Y) => ?_
  let R : T.space k Y →ₗ[k] T'.space k Y := (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap
  let R₀ : S.space k Y →ₗ[k] S₁.space k Y := (h₀.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap
  show (∑ ℓ' : (L.map f).OrdEdge → SimpleClass C, ∑ s', W'.stateWeight k ⟨r.1, r.2.1⟩ D ⟨ℓ', s'⟩ •
    W'.stateTerm k Y ⟨ℓ', s'⟩) (R₀ z) = R ((∑ ℓ : L.OrdEdge → SimpleClass C,
    ∑ s, W.stateWeight k ⟨r.1, r.2.1⟩ D ⟨ℓ, s⟩ • W.stateTerm k Y ⟨ℓ, s⟩) z)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine (Fintype.sum_bijective (mapLabels k f) (bijective_mapLabels k f) _ _ fun ℓ => ?_).symm
  have h0 : ∑ s' : ∀ t', DiscClosure.State k (mapLabels k f ℓ) t',
      (∏ τ, (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Q'ᶜ
        (fun e => label k (mapLabels k f ℓ e)) s' τ) •
        W'.stateTerm k Y ⟨mapLabels k f ℓ, s'⟩ (R₀ z) =
      ∑ s : ∀ t, DiscClosure.State k ℓ t,
        (∏ τ, (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
          (fun e => label k (ℓ e)) s τ) • R (W.stateTerm k Y ⟨ℓ, s⟩ z) :=
    (LinearMap.sum_apply (M := S.space k Y) _ _ z).symm.trans ((LinearMap.congr_fun
      (sum_stateTerm_renumber h₀ h W W' hs ht hdisc k Y hQQ' ⟨r.1, r.2.1⟩ r.2.2.1 ℓ) z).trans
        (LinearMap.sum_apply (M := S.space k Y) _ _ z))
  simp only [RelativeComplex.stateWeight, finprod_eq_prod_of_fintype, mul_smul, ← Finset.smul_sum,
    cellWeight_renumber h₀ h W W' hs ht k ⟨r.1, r.2.1⟩ r.2.2.1 D ℓ]
  exact congrArg (_ • ·) h0.symm

end Ends

section SourceKept

variable {n n' n'' m m' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {K'' : PreAbstractSimplicialComplex (Fin n'')}
  {P'' : Set (Fin 3 → Fin n'')} {v'' : ι → Fin n''} {S : DiscClosure K P v}
  {T : DiscClosure K' P' v'} {T' : DiscClosure K'' P'' v''}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)} {f : Fin m ≃ Fin m'}
  {Q' : Set (Fin 4 → Fin m')} {σ : Fin n' ≃ Fin n''}
  (h : IsRelabelling T T' σ (Equiv.refl ι)) (W : RelativeComplex S T L Q)
  (W' : RelativeComplex S T' (L.map f) Q') (hs : ∀ a, W'.source a = f (W.source a))
  (ht : ∀ a, W'.target (σ a) = f (W.target a))

include h hs ht in
/-- **The source keeps its numbers**: the map followed by the relabelling of the target. -/
theorem map_renumber (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    (Y : ι → Center C)
    (hQQ' : ∀ w : Fin 4 → Fin m, Function.Injective w → Finset.univ.image w ∈ L.faces →
      (f ∘ w ∈ Q' ↔ w ∈ Q))
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    W'.map k Y r D = (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ W.map k Y r D := by
  have h₀ := IsRelabelling.of_marked_eq S S rfl rfl (Equiv.refl ι) fun _ => rfl
  refine Eq.trans ?_
    (map_renumber_ends_refl h₀ h W W' hs ht (fun _ _ _ => Iff.rfl) k Y hQQ' r D)
  exact LinearMap.ext fun z => congrArg (W'.map k Y r D)
    (IsRelabelling.relabel_refl_discs k Y ⟨r.1, r.2.1⟩ r.2.2.1 h₀ z).symm

end SourceKept

end ShortProofs.TuraevViroExtended
