/-
A vertex of valency two and then the merged edge erased inside a band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandFunctional
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutVertexErase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeScalar

/-!
# The scalar of a band and two edges in succession erased

When the vertex of valency two and both its edges are off the spine, the erasures of the vertex
and of the merged edge pass to the cut decompositions, so the scalar of the band is that of the
band after both erasures, with the two vertices at the merged edge contracted along both strands.

## Main results

* `IsCutRim.isCutSphere_mergeVertex_iff`: sphere values of the cuts pass through both erasures.
* `IsCutRim.cutScalar_mergeVertex`: so does the scalar.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TuraevViro.Excision (eqToHom_congr_family)

namespace IsCutRim

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' D'' V'' E'' F'' Rm : Type t} [Finite D] [Finite D'] [Finite D'']
  [Finite Rm] {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {ι : D' → D} {d : D} {κ : D'' → D'}
  {he : M.IsVertexErasure M' ι d} {x : D'} {hE : M'.IsEdgeErasure M'' κ x}
  {A : Set F} {Γ : Set E} {A' : Set F'} {Γ' : Set E'} {A'' : Set F''} {Γ'' : Set E''}
  {j : Rm → D} {j' : Rm → D'} {j'' : Rm → D''} {ν : Equiv.Perm Rm}
  (h : IsCutRim M A Γ j ν) (h' : IsCutRim M' A' Γ' j' ν) (h'' : IsCutRim M'' A'' Γ'' j'' ν)
  (hk₁ : KeepsSpineVertex he A Γ A' Γ') (hk₂ : KeepsSpine hE A' Γ' A'' Γ'')
  (hj₁ : ∀ b, ι (j' b) = j b) (hj₂ : ∀ b, κ (j'' b) = j' b)
  (hm : isMerged M ι d x = true) {o : Orientation M} {o'' : Orientation M''}
  (ho'' : ∀ y, o''.1 y = o.1 (ι (κ y)))
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base'' : {b : F'' → D'' // ∀ f, M''.face (b f) = f}}
  (hy : base.1 (M.face (ι x)) = ι x)
  (hz : base.1 (M.face (ι (M'.flip x))) = ι (M'.flip x))
  (hb : ∀ f, κ (base''.1 f) ≠ (M'.rot⁻¹ * M'.flip) x →
    base.1 (M.face (ι (κ (base''.1 f)))) = ι (κ (base''.1 f)))

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
include hk₂ in
/-- The reverse of the merged edge in the cut decomposition. -/
theorem cutMap_flip_merged :
    ∃ hf, h'.cutMap.flip (.inl ⟨x, hk₂.face_erased⟩) = .inl ⟨M'.flip x, hf⟩ :=
  ⟨_, h'.cutFlip_inl_inner hk₂.edge_notMem⟩

include h h' h'' hk₁ hk₂ hj₁ hj₂ hm ho'' hy hz hb

/-- **Sphere values of the cuts pass through both erasures.** -/
theorem isCutSphere_mergeVertex_iff
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    h.IsCutSphere k C o base ↔ h''.IsCutSphere k C o'' base'' := by
  obtain ⟨hf, hflip⟩ := cutMap_flip_merged h' hk₂
  refine hasSphereValue_mergeVertex_iff (h.isVertexErasure_cutMap h' hk₁ hj₁)
    (x := .inl ⟨x, hk₂.face_erased⟩) (h'.isEdgeErasure_cutMap h'' hk₂ hj₂)
    (by rw [h.isMerged_cutMap h' hk₁ hj₁]; exact hm) (fun y => ?_) (h.cutBase base).2
    (h''.cutBase base'').2 (congrArg Sum.inl (Subtype.ext hy)) ?_ (fun f hne => ?_) hdim
  · rw [cutOrientation_apply, cutOrientation_apply, cutProj_cutVertexIota h' hk₁ hj₁,
      cutProj_cutIota hk₂ hj₂, ho'']
  · rw [hflip]
    exact congrArg Sum.inl (Subtype.ext hz)
  · rcases f with f | q
    · refine congrArg Sum.inl (Subtype.ext (hb f.1 fun e => hne ?_))
      rw [h'.cutMap_next_erased hk₂]
      exact congrArg Sum.inl (Subtype.ext e)
    · exact congrArg Sum.inr (congrArg Quotient.out (Quotient.out_eq q))

/-- **The scalar passes through both erasures**: the two vertices at the merged edge are
contracted along both strands. -/
theorem cutScalar_mergeVertex
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hs : h.IsCutSphere k C o base) (hs'' : h''.IsCutSphere k C o'' base'') (X : E → C)
    {X'' : E'' → C} (hX : ∀ y, X'' (M''.edge y) = X (M.edge (ι (κ y))))
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) {a b c d' : D} {l₁ l₂ : List D}
    (hwy : walk M (ι x) = a :: b :: l₁) (hwz : walk M (ι (M'.flip x)) = c :: d' :: l₂)
    (χ'' : ∀ f, 𝟙_ C ⟶ boundaryWord M'' o'' base''.1 X'' f)
    (hoff : ∀ f ∈ A'', κ (base''.1 f) ≠ (M'.rot⁻¹ * M'.flip) x →
      ∃ e, χ'' f = χ (M.face (ι (κ (base''.1 f)))) ≫ eqToHom e)
    (hat : ∀ f, κ (base''.1 f) = (M'.rot⁻¹ * M'.flip) x → ∃ e₂ e₁ p q e, χ'' f =
      (nestContract (eqToHom e₂ ≫ legPairing o X b : leg M o X c ⊗ leg M o X b ⟶ 𝟙_ C)
          (eqToHom e₁ ≫ legPairing o X a : leg M o X d' ⊗ leg M o X a ⟶ 𝟙_ C)
          (χ (M.face (ι x)) ≫ eqToHom p : 𝟙_ C ⟶ listObj (leg M o X) (a :: b :: l₁))
          (χ (M.face (ι (M'.flip x))) ≫ eqToHom q :
            𝟙_ C ⟶ listObj (leg M o X) (c :: d' :: l₂)) ≫
        (appIso (leg M o X) l₁ l₂).inv) ≫ eqToHom e)
    (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q) (g'' : ∀ q, 𝟙_ C ⟶ h''.rootWord o'' base'' X'' q)
    (hg : ∀ q, ∃ e, g'' q = g q ≫ eqToHom e) :
    h.cutScalar o base hs X χ g = h''.cutScalar o'' base'' hs'' X'' χ'' g'' := by
  obtain ⟨hf, hflip⟩ := cutMap_flip_merged h' hk₂
  have hA : M.face (ι x) ∈ A := (hk₁.face_mem_iff x).1 hk₂.face_erased
  have hA' : M.face (ι (M'.flip x)) ∈ A := (hk₁.face_mem_iff _).1 hf
  obtain ⟨a', t₁, hwy', ha, ht₁⟩ :=
    List.map_eq_cons_iff.1 ((h.map_walk_cutMap ⟨ι x, hA⟩).trans hwy)
  obtain ⟨b', m₁, rfl, hb', hl₁⟩ := List.map_eq_cons_iff.1 ht₁
  obtain ⟨c', t₂, hwz', hc, ht₂⟩ :=
    List.map_eq_cons_iff.1 ((h.map_walk_cutMap ⟨ι (M'.flip x), hA'⟩).trans hwz)
  obtain ⟨d'', m₂, rfl, hd, hl₂⟩ := List.map_eq_cons_iff.1 ht₂
  refine sphereValue_mk_mergeVertex (h.isVertexErasure_cutMap h' hk₁ hj₁)
    (x := .inl ⟨x, hk₂.face_erased⟩) (h'.isEdgeErasure_cutMap h'' hk₂ hj₂)
    (by rw [h.isMerged_cutMap h' hk₁ hj₁]; exact hm) (fun y => ?_) (h.cutBase base).2
    (h''.cutBase base'').2 (congrArg Sum.inl (Subtype.ext hy)) ?_ (fun f hne => ?_) hdim hs hs'' _
    _ (fun y => ?_) (l₁ := m₁) (l₂ := m₂) hwy' (by rw [hflip]; exact hwz') _ (fun f hne => ?_)
    fun f he' => ?_
  · rw [cutOrientation_apply, cutOrientation_apply, cutProj_cutVertexIota h' hk₁ hj₁,
      cutProj_cutIota hk₂ hj₂, ho'']
  · rw [hflip]
    exact congrArg Sum.inl (Subtype.ext hz)
  · rcases f with f | q
    · refine congrArg Sum.inl (Subtype.ext (hb f.1 fun e => hne ?_))
      rw [h'.cutMap_next_erased hk₂]
      exact congrArg Sum.inl (Subtype.ext e)
    · exact congrArg Sum.inr (congrArg Quotient.out (Quotient.out_eq q))
  · rw [cutEdge_edge, cutEdge_edge, cutProj_cutVertexIota h' hk₁ hj₁, cutProj_cutIota hk₂ hj₂, hX]
  · rcases f with f | q
    · obtain ⟨e, hχ⟩ := hoff f.1 f.2 fun e => hne (by
        rw [h'.cutMap_next_erased hk₂]
        exact congrArg Sum.inl (Subtype.ext e))
      simp only [cutVertices]
      rw [hχ]
      refine ⟨(h.boundaryWord_cutMap o base X ⟨M.face (ι (κ (base''.1 f.1))), ?_⟩).trans
        (e.trans (h''.boundaryWord_cutMap o'' base'' X'' f).symm), ?_⟩
      · exact (hk₁.face_mem_iff _).1 ((hk₂.face_mem_iff _).1 ((base''.2 f.1).symm ▸ f.2))
      · show (χ _ ≫ eqToHom e) ≫ eqToHom _ = (χ _ ≫ eqToHom _) ≫ eqToHom _
        exact (comp_eqToHom_trans _ _ _).trans (comp_eqToHom_trans _ _ _).symm
    · obtain ⟨e, hge⟩ := hg q
      refine ⟨(congrArg (h.rootWord o base X) (Quotient.out_eq q)).trans e, ?_⟩
      show g'' q = g ⟦q.out⟧ ≫ eqToHom _
      rw [hge]
      exact eqToHom_congr_family g (Quotient.out_eq q).symm _ _
  · rcases f with f | q
    · have hxf : κ (base''.1 f.1) = (M'.rot⁻¹ * M'.flip) x := by
        rw [h'.cutMap_next_erased hk₂] at he'
        exact congrArg Subtype.val (Sum.inl.inj he')
      obtain ⟨e₂, e₁, p, q, e, hχ⟩ := hat f.1 hxf
      have hleg : ∀ {y : CutDart M A Rm} {y₀ : D}, cutProj M A j y = y₀ →
          leg h.cutMap (h.cutOrientation o) (fun e => X (h.cutEdge e)) y = leg M o X y₀ :=
        fun hy₀ => congrArg (leg M o X) hy₀
      have hobj : ∀ {l : List (CutDart M A Rm)} {l₀ : List D}, l.map (cutProj M A j) = l₀ →
          l₀.map (leg M o X) =
            l.map (leg h.cutMap (h.cutOrientation o) fun e => X (h.cutEdge e)) := fun hl => by
        rw [← hl, List.map_map]
        rfl
      have hpair : ∀ {y : CutDart M A Rm} {y₀ : D} (hy₀ : cutProj M A j y = y₀) {W : C}
          (u : W = leg M o X (M.flip y₀) ⊗ leg M o X y₀) (u' : W =
            leg h.cutMap (h.cutOrientation o) (fun e => X (h.cutEdge e)) (h.cutMap.flip y) ⊗
              leg h.cutMap (h.cutOrientation o) (fun e => X (h.cutEdge e)) y),
          eqToHom u' ≫ legPairing (h.cutOrientation o) (fun e => X (h.cutEdge e)) y =
            eqToHom u ≫ legPairing o X y₀ := by
        intro y y₀ hy₀ W u u'
        subst hy₀
        exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _).symm
      have q₂ := congrArg₂ (· ⊗ ·) (hleg hc) (hleg hb')
      have q₁ := congrArg₂ (· ⊗ ·) (hleg hd) (hleg ha)
      have hL₁ := hobj hl₁
      have hL₂ := hobj hl₂
      have he₁₂ : listObj (leg M o X) (l₁ ++ l₂) =
          listObj (leg h.cutMap (h.cutOrientation o) fun e => X (h.cutEdge e)) (m₁ ++ m₂) :=
        listObj_eq_of_map_eq (by rw [List.map_append, List.map_append, hL₁, hL₂])
      have hp₀ : listObj (leg M o X) (a :: b :: l₁) =
          listObj (leg h.cutMap (h.cutOrientation o) fun e => X (h.cutEdge e)) (a' :: b' :: m₁) :=
        listObj_eq_of_map_eq (by rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          hL₁, hleg ha, hleg hb'])
      have hq₀ : listObj (leg M o X) (c :: d' :: l₂) =
          listObj (leg h.cutMap (h.cutOrientation o) fun e => X (h.cutEdge e)) (c' :: d'' :: m₂) :=
        listObj_eq_of_map_eq (by rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          hL₂, hleg hc, hleg hd])
      have u₂ := q₂.trans (e₂.trans (congrArg₂ (· ⊗ ·)
        (hleg ((h.cutProj_cutFlip b').trans (congrArg M.flip hb'))) (hleg hb')).symm)
      have u₁ := q₁.trans (e₁.trans (congrArg₂ (· ⊗ ·)
        (hleg ((h.cutProj_cutFlip a').trans (congrArg M.flip ha))) (hleg ha)).symm)
      have hcong := nestContract_congr (A := leg M o X)
        (A₁ := leg h.cutMap (h.cutOrientation o) fun e => X (h.cutEdge e)) (hleg ha) (hleg hb')
        (hleg hc) (hleg hd) hL₁ hL₂ (ev₂ := eqToHom e₂ ≫ legPairing o X b)
        (ev₁ := eqToHom e₁ ≫ legPairing o X a)
        (ev₂' := eqToHom u₂ ≫ legPairing (h.cutOrientation o) (fun e => X (h.cutEdge e)) b')
        (ev₁' := eqToHom u₁ ≫ legPairing (h.cutOrientation o) (fun e => X (h.cutEdge e)) a')
        ((hpair hb' (q₂.trans e₂) u₂).trans (eqToHom_trans_assoc _ _ _).symm)
        ((hpair ha (q₁.trans e₁) u₁).trans (eqToHom_trans_assoc _ _ _).symm)
        (χ (M.face (ι x)) ≫ eqToHom p) (χ (M.face (ι (M'.flip x))) ≫ eqToHom q)
        (φ' := (h.cutVertices o base X χ g (Sum.inl ⟨_, hA⟩)) ≫
          eqToHom ((h.boundaryWord_cutMap o base X ⟨_, hA⟩).trans (p.trans hp₀)))
        (χ' := (h.cutVertices o base X χ g (Sum.inl ⟨_, hA'⟩)) ≫
          eqToHom ((h.boundaryWord_cutMap o base X ⟨_, hA'⟩).trans (q.trans hq₀)))
        (p := hp₀) (q := hq₀)
        ((comp_eqToHom_trans _ _ _).trans (comp_eqToHom_trans _ _ _).symm)
        ((comp_eqToHom_trans _ _ _).trans (comp_eqToHom_trans _ _ _).symm) he₁₂
      have hfd : h.cutMap.face (cutVertexIota hk₁ (h'.cutMap.flip (.inl ⟨x, hk₂.face_erased⟩))) =
          Sum.inl ⟨M.face (ι (M'.flip x)), hA'⟩ := by
        rw [hflip]
        rfl
      refine ⟨u₂, u₁, (h.boundaryWord_cutMap o base X ⟨_, hA⟩).trans (p.trans hp₀),
        (congrArg (boundaryWord h.cutMap (h.cutOrientation o) (h.cutBase base).1
          fun e => X (h.cutEdge e)) hfd).trans
        ((h.boundaryWord_cutMap o base X ⟨_, hA'⟩).trans (q.trans hq₀)),
        he₁₂.symm.trans (e.trans (h''.boundaryWord_cutMap o'' base'' X'' f).symm), ?_⟩
      rw [eqToHom_congr_family (h.cutVertices o base X χ g) hfd _
        ((h.boundaryWord_cutMap o base X ⟨_, hA'⟩).trans (q.trans hq₀))]
      show χ'' f.1 ≫ eqToHom _ = _
      rw [hχ]
      refine Eq.trans ?_ (congrArg (· ≫ eqToHom _) hcong).symm
      rw [Category.assoc _ (eqToHom he₁₂), eqToHom_trans, Category.assoc _ (eqToHom e),
        eqToHom_trans]
    · exact absurd (he'.trans (h'.cutMap_next_erased hk₂)) Sum.inr_ne_inl

end IsCutRim

end ShortProofs.TuraevViroExtended
