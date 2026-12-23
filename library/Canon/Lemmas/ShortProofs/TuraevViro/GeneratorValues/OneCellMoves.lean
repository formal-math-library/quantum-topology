/-
The reduction of a band on a sphere to one cell as a composite of moves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreeEquiv

/-!
# The reduction to one cell, with its moves

The reduction of a band on a sphere to one cell is a composite of moves inside the band, so it can
be made below a tube.  An edge of the cell is on a disc exactly when the edge above is.

## Main results

* `IsBandIn.exists_oneCellBand_moves`: the reduction.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
  {Rm κ : Type t} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm}
  {j : Rm → D} {disc : κ → F}

open Classical in
/-- **A band on a sphere reduces to one cell by moves inside it.** -/
theorem IsBandIn.exists_oneCellBand_moves
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsBandIn S M o base Y Γ j disc)
    (hs : h.cutRim.IsCutSphere k C o base) (hf : IsFullSpine M {f | Y f = none} Γ)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hv : M.vert (j b₀) ≠ M.vert (M.flip (j b₀)))
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
      (Y' : F' → Option (Center C)) (Γ₁ Γ' : Set E') (j' : Rm → D') (disc' : κ → F') (ι : D' → D)
      (n : ℕ) (L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M' o' base'.1 (leftDualColours Y'))
      (h' : IsOneCellBand k S pair b₀ M' o' base' Y' Γ' j' disc'),
      BandMoves k C M o base Y Γ M' o' base' Y' Γ₁ ι n L ∧
        (∀ x, M.edge (ι x) ∈ Γ) ∧ (∀ x, M.flip (ι x) = ι (M'.flip x)) ∧ (∀ b, ι (j' b) = j b) ∧
        (∀ i, ι (base'.1 (disc' i)) = base.1 (disc i)) ∧
        (∀ i x, M'.face x = disc' i ↔ M.face (ι x) = disc i) ∧
        ∀ x g θ (r : {r : SimpleClass C → k //
          ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k), h.bandNet hs g θ r w x = w ^ n * h'.band.bandNet h'.sphere g θ r w (L x) := by
  have hne : Γ.Nonempty := ⟨_, h.cutRim.edge_rim b₀⟩
  obtain ⟨X, hX₁, hX₂, hX₃, -⟩ := h.cutRim.exists_reduced_of_graph hf hconn hχ hne hjoin
  let := X.finite
  obtain ⟨o₁, base₁, Y₁, n, L₁, P₁, hA, hΦ⟩ :=
    X.reduces.exists_bandMoves (k := k) (C := C) o base Y fun _ => Iff.rfl
  -- one kept cell
  have hcell : ∀ f g : F, f ∈ {f | Y f = none} → g ∈ {f | Y f = none} →
      X.cellMap f = X.cellMap g := fun f g hf' hg' => by
    obtain ⟨d, rfl⟩ := M.face_surjective f
    obtain ⟨d', rfl⟩ := M.face_surjective g
    refine (hX₃ _ _).2 (Or.inr ⟨⟨d, hf'⟩, ⟨d', hg'⟩, rfl, rfl, ?_⟩)
    obtain ⟨b, hb⟩ := h.cutRim.exists_component_eq_inr hconn hne (.inl ⟨d, hf'⟩)
    obtain ⟨b', hb'⟩ := h.cutRim.exists_component_eq_inr hconn hne (.inl ⟨d', hg'⟩)
    rw [hb, hb']
    exact h.cutRim.component_inr_eq (Quotient.exact (hroot (Quotient.mk _ b) (Quotient.mk _ b')))
  have hcol : ∀ x, Y₁ (X.map.face x) = Y (M.face (X.dartBelow x)) := fun x => by
    rw [← X.reduces.face_apply]
    exact hΦ _
  have hone : ∀ f f', Y₁ f = none → Y₁ f' = none → f = f' := fun f f' hf' hg' => by
    obtain ⟨x, rfl⟩ := X.map.face_surjective f
    obtain ⟨y, rfl⟩ := X.map.face_surjective f'
    rw [hcol] at hf' hg'
    rw [← X.reduces.face_apply, ← X.reduces.face_apply]
    exact hcell _ _ hf' hg'
  -- the first side of the cell
  obtain ⟨x₀, hx₀⟩ := (hX₂ (j b₀)).2 (h.cutRim.edge_rim b₀)
  have hx₀A : Y₁ (X.map.face x₀) = none := by
    rw [hcol, hx₀]
    exact h.cutRim.face_rim b₀
  let base₂ : {b : X.Cell → X.Dart // ∀ f, X.map.face (b f) = f} :=
    ⟨Function.update (β := fun _ => X.Dart) base₁.1 (X.map.face x₀) x₀, fun f => by
      by_cases e : f = X.map.face x₀
      · rw [e, Function.update_self]
      · rw [Function.update_of_ne e, base₁.2]⟩
  have hb₂ : ∀ f, Y₁ f ≠ none → base₁.1 f = base₂.1 f := fun f hf' =>
    (Function.update_of_ne (show f ≠ X.map.face x₀ from fun e => hf' (e ▸ hx₀A)) _ _).symm
  have P := P₁.trans (BandMoves.rebase (k := k) o₁ X.spine hb₂)
  obtain ⟨Γ', j', disc', h', hs', hΓ', hj, hd, hval⟩ := P.exists_band hdim h subset_rfl hs
  have hj'' : ∀ b, X.dartBelow (j' b) = j b := hj
  have hinj : Function.Injective X.dartBelow := X.reduces.injective
  have hedge : ∀ x, M.edge (X.dartBelow x) ∈ Γ := fun x => (hX₂ _).1 ⟨x, rfl⟩
  have hall : ∀ e, e ∈ Γ' := fun e => by
    obtain ⟨x, rfl⟩ := X.map.edge_surjective e
    exact (hΓ' x).2 (hedge x)
  have hflip : ∀ b, X.dartBelow (X.map.flip (j' b)) = M.flip (j b) := fun b => by
    rw [X.flip_apply, hj'']
  obtain ⟨hcomp, heuler⟩ := h'.cutRim.sphere_of_one_cell (fun f g => hone f g) hall hroot b₀
  have key : IsOneCellBand k S pair b₀ X.map o₁ base₂ Y₁ Γ' j' disc' := by
    refine ⟨h', hs', hone, fun e => ?_, fun b hb => hinj ?_,
      fun b hb => by rw [hcol, hflip]; exact hpair' b hb, ?_, ?_, hroot, hcomp, heuler⟩
    · obtain ⟨x, rfl⟩ := X.map.edge_surjective e
      rcases hf.face_or _ (hedge x) with hxA | hxA
      · obtain ⟨b, hb⟩ := h.cutRim.mem_range.2 ⟨hxA, hedge x⟩
        exact ⟨b, congrArg _ (hinj ((hj'' b).trans hb))⟩
      · obtain ⟨b, hb⟩ := h.cutRim.mem_range.2 ⟨hxA, by rw [M.edge_flip_eq]; exact hedge x⟩
        refine ⟨b, ?_⟩
        rw [hinj ((hj'' b).trans (hb.trans (X.flip_apply x).symm)), X.map.edge_flip_eq]
    · rw [hflip, hj'', hpair b hb]
    · obtain rfl : x₀ = j' b₀ := hinj (hx₀.trans (hj'' b₀).symm)
      simp only [base₂, Function.update_self]
    · rw [Ne, X.reduces.vert_eq_iff, hflip, hj'']
      exact hv
  refine ⟨X.Dart, X.Vertex, X.Edge, X.Cell, X.finite, X.map, o₁, base₂, Y₁, _, Γ', j', disc',
    _, _, _, key, P, hedge, fun x => (X.flip_apply x).symm, hj, hd,
    fun i x => ⟨fun e => ?_, fun e => ?_⟩,
    fun x g θ r w => hval g θ r w x⟩
  · exact P.face_of_disc (by rw [h.colour_eq]; exact Option.some_ne_none _) (hd i) e
  · have hx : Y₁ (X.map.face x) ≠ none := by
      rw [hcol, show M.face (X.dartBelow x) = disc i from e, h.colour_eq]
      exact Option.some_ne_none _
    obtain ⟨i', hi'⟩ := h'.exists_disc _ hx
    have he := P.face_of_disc (by rw [h.colour_eq i']; exact Option.some_ne_none _) (hd i') hi'.symm
    rw [← hi', h.disc_injective (he.symm.trans e)]

end ShortProofs.TuraevViroExtended

end
