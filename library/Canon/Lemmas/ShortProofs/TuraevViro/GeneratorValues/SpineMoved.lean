/-
Joined spines on relabelled surfaces and in other coordinates.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.JoinedSpine
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineCells
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandSphere
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelClosure

/-!
# Joined spines moved

An isomorphism of combinatorial maps onto another carries a sphere to a sphere, so a relabelling
of a surface closed by discs carries the spine of a sphere to one.  A joined spine is then one on
the relabelled surface, and it is one in any coordinates in which the points stay apart.

## Main results

* `IsRelabelling.isSphereSpine_image`, `IsRelabelling.isFullSpine_image`: spines moved.
* `IsJoinedSpine.comp`: other coordinates.
* `IsJoinedSpine.map_relabelling`: **a relabelled surface.**
-/

noncomputable section

open PreAbstractSimplicialComplex Function CombinatorialMapB Set
open TuraevViro TuraevViro.Excision StringNet
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)

namespace ShortProofs.TuraevViroExtended

universe t

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} (R : CellRelabel M M')

/-- An isomorphism of combinatorial maps carries components to components. -/
theorem component_map_cells {d d' : D} (h : M.component d = M.component d') :
    M'.component (R.dart d) = M'.component (R.dart d') := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := Quotient.eq''.1 h
  show M'.component (R.dart (g d')) = _
  clear h
  induction hg using Subgroup.closure_induction generalizing d' with
  | mem x hx =>
    refine Quotient.sound' ?_
    rcases hx with rfl | rfl
    · exact ⟨⟨M'.rot, Subgroup.subset_closure (Or.inl rfl)⟩, (R.map_rot d').symm⟩
    · exact ⟨⟨M'.flip, Subgroup.subset_closure (Or.inr rfl)⟩, (R.map_flip d').symm⟩
  | one => rfl
  | mul a b _ _ iha ihb => exact (iha (d' := b d')).trans ihb
  | inv a _ ih =>
    have := (ih (d' := a⁻¹ d')).symm
    rwa [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this

include R in
/-- An isomorphism of combinatorial maps carries a sphere to a sphere. -/
theorem sphere_map_cells (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2) :
    (∀ d d', M'.component d = M'.component d') ∧
      ∀ d, M'.componentEulerChar (M'.component d) = 2 := by
  have hconn' : ∀ d d', M'.component d = M'.component d' := fun d d' => by
    rw [← R.dart.apply_symm_apply d, ← R.dart.apply_symm_apply d']
    exact component_map_cells R (hconn _ _)
  refine ⟨hconn', fun d => ?_⟩
  rw [componentEulerChar_eq_of_connected hconn', ← Nat.card_congr R.vert,
    ← Nat.card_congr R.edge, ← Nat.card_congr R.face,
    ← componentEulerChar_eq_of_connected hconn (R.dart.symm d)]
  exact hχ _

variable {n n' n₁ n₂ : ℕ} {ι ι' ι₁ ι₂ X : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}

section Moved

variable {T : DiscClosure K P v} {T' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
  (h : IsRelabelling T T' σ e) (Γ : Set K.OrdEdge)

/-- A relabelling keeps triangles apart from discs. -/
theorem Pieces.IsRelabelling.face_mem_range_inl (f : K.OrdTriangle ⊕ ι) :
    f ∈ range Sum.inl ↔ h.cells.face f ∈ range Sum.inl := by
  rcases f with t | a
  · obtain ⟨t', ht'⟩ := h.exists_mapFaceFun_inl t
    exact iff_of_true ⟨t, rfl⟩ ⟨t', ht'.symm⟩
  · refine iff_of_false (fun ⟨_, e'⟩ => Sum.inl_ne_inr e') fun ⟨_, e'⟩ => ?_
    exact Sum.inl_ne_inr (e'.trans (h.cells_face_inr a))

/-- A relabelling carries a full spine to one. -/
theorem Pieces.IsRelabelling.isFullSpine_image (hf : IsFullSpine T.toMap (range Sum.inl) Γ) :
    IsFullSpine T'.toMap (range Sum.inl) (h.cells.edge '' Γ) :=
  hf.map_cells h.cells h.face_mem_range_inl fun _ => h.cells.edge.injective.mem_set_image.symm

/-- A relabelling carries the spine of a sphere to one. -/
theorem Pieces.IsRelabelling.isSphereSpine_image (hs : IsSphereSpine T.toMap (range Sum.inl) Γ) :
    IsSphereSpine T'.toMap (range Sum.inl) (h.cells.edge '' Γ) :=
  have hsph := sphere_map_cells h.cells hs.component_eq hs.eulerChar
  hs.map_cells h.cells h.face_mem_range_inl (fun _ => h.cells.edge.injective.mem_set_image.symm)
    hsph.1 hsph.2

end Moved

namespace IsJoinedSpine

variable {T : DiscClosure K P v} {Γ : Set K.OrdEdge} {f : Fin n → X}
  {U₁ : DiscClosure K₁ P₁ v₁} {Γ₁ : Set K₁.OrdEdge} {a₁ : ι₁} {e₁ : Fin n₁ → X}
  {U₂ : DiscClosure K₂ P₂ v₂} {Γ₂ : Set K₂.OrdEdge} {b₂ : ι₂} {e₂ : Fin n₂ → X}
  (h : IsJoinedSpine T Γ f U₁ Γ₁ a₁ e₁ U₂ Γ₂ b₂ e₂)

include h

/-- **A joined spine in other coordinates.** -/
theorem comp {Y : Type} {g : X → Y} (hg : Injective g) :
    IsJoinedSpine T Γ (g ∘ f) U₁ Γ₁ a₁ (g ∘ e₁) U₂ Γ₂ b₂ (g ∘ e₂) := by
  have key : ∀ {m : ℕ} (u : Fin m → X) (p : Fin n × Fin n) (q : Fin m × Fin m),
      Prod.map (g ∘ f) (g ∘ f) p = Prod.map (g ∘ u) (g ∘ u) q ↔
        Prod.map f f p = Prod.map u u q := fun u p q => by
    simp [Prod.ext_iff, hg.eq_iff]
  have key' : ∀ (p : Fin n × Fin n) (a b : X),
      Prod.map (g ∘ f) (g ∘ f) p = (g a, g b) ↔ Prod.map f f p = (a, b) := fun p a b => by
    simp [Prod.ext_iff, hg.eq_iff]
  refine ⟨h.isFullSpine, h.isSphereSpine, hg.comp h.injective, hg.comp h.injective_left,
    hg.comp h.injective_right, fun x y e => h.disjoint x y (hg e), fun z => ?_, fun z => ?_, ?_,
    fun x => ?_⟩
  · exact (h.exists_left z).imp fun x hx => (key _ _ _).2 hx
  · exact (h.exists_right z).imp fun x hx => (key _ _ _).2 hx
  · exact h.exists_cut.imp fun x hx => (key' _ _ _).2 hx
  · simp only [h.mem_iff x, key, comp_apply, key']

/-- **A joined spine on a relabelled surface**, with the relabelling in the coordinates. -/
theorem map_relabelling {T' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
    (hσ : IsRelabelling T T' σ e) :
    IsJoinedSpine T' (hσ.cells.edge '' Γ) (f ∘ σ.symm) U₁ Γ₁ a₁ e₁ U₂ Γ₂ b₂ e₂ := by
  have hd : ∀ d : K.Dart, Prod.map (f ∘ σ.symm) (f ∘ σ.symm) (hσ.mapDart d).1 =
      Prod.map f f d.1 := fun d =>
    Prod.ext (congrArg f (σ.symm_apply_apply _)) (congrArg f (σ.symm_apply_apply _))
  refine ⟨hσ.isFullSpine_image Γ h.isFullSpine, hσ.isSphereSpine_image Γ h.isSphereSpine,
    h.injective.comp σ.symm.injective, h.injective_left, h.injective_right, h.disjoint,
    fun z => ?_, fun z => ?_, ?_, fun x' => ?_⟩
  · obtain ⟨x, hx⟩ := h.exists_left z
    exact ⟨hσ.mapDart x, (hd x).trans hx⟩
  · obtain ⟨x, hx⟩ := h.exists_right z
    exact ⟨hσ.mapDart x, (hd x).trans hx⟩
  · obtain ⟨x, hx⟩ := h.exists_cut
    exact ⟨hσ.mapDart x, (hd x).trans hx⟩
  · obtain ⟨x, rfl⟩ := hσ.mapDart.surjective x'
    rw [hd, ← h.mem_iff x]
    refine (iff_of_eq (congrArg (· ∈ hσ.cells.edge '' Γ) (hσ.cells.map_edge x).symm)).trans ?_
    exact hσ.cells.edge.injective.mem_set_image

end IsJoinedSpine

end ShortProofs.TuraevViroExtended
