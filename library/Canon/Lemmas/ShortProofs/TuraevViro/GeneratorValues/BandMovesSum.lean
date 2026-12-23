/-
Forward moves inside bands of one of two decompositions side by side.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainRebase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SumMap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBandSide
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.UnionNetMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.UnionNetVertex

/-!
# Band moves in a sum

Moves inside bands of one decomposition are moves of its sum with another one, and on two coloured
graphs side by side they act on the graph of the first alone.

## Main results

* `EraseCompatible.faceMap_sum_inl`, `EraseCompatible.faceMap_sum_inr` and the two on the right:
  the 2-cells of the sum under an erasure in a summand.
* `BandMoves.sum_left`, `BandMoves.sum_right`: **the moves in the sum.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours base_eq_of_leftDualColours_ne_none
  leftDualColours_faceMap_face)

section Cells

variable {D V E F D' V' E' F' D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D'] [Finite D₂]
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι : D' → D} {d : D} {o : Orientation M}
  {o' : Orientation M'} {o₂ : Orientation M₂} {b : F → D} {b' : F' → D'} {b₂ : F₂ → D₂}
  (hc : EraseCompatible M M' ι d o o' b b') (h₂ : ∀ f, M₂.face (b₂ f) = f)

/-- The 2-cells of the summand with an edge erased. -/
theorem EraseCompatible.faceMap_sum_inl (f : F) :
    (EraseCompatible.sum_left (o₂ := o₂) hc h₂).1.faceMap (Sum.inl f) =
      Sum.inl (hc.1.faceMap f) := by
  set hs := EraseCompatible.sum_left (o₂ := o₂) hc h₂
  obtain ⟨x, hx, e⟩ := hc.1.exists_faceMap_eq f
  have key : hs.1.faceMap (Sum.inl (M.face (ι x))) = Sum.inl (M'.face x) :=
    hs.1.faceMap_face (Sum.inl x)
  rw [hx, ← key]
  rcases e with e | ⟨e₁, e₂⟩
  · rw [e]
  · exact (hs.1.faceMap_eq_iff _ _).2 (Or.inr ⟨e₁.imp (congrArg Sum.inl) (congrArg Sum.inl),
      e₂.imp (fun e => congrArg Sum.inl e.symm) fun e => congrArg Sum.inl e.symm⟩)

/-- The 2-cells of the other summand are kept. -/
theorem EraseCompatible.faceMap_sum_inr (f : F₂) :
    (EraseCompatible.sum_left (o₂ := o₂) hc h₂).1.faceMap (Sum.inr f) = Sum.inr f := by
  obtain ⟨y, rfl⟩ := M₂.face_surjective f
  exact (EraseCompatible.sum_left (o₂ := o₂) hc h₂).1.faceMap_face (Sum.inr y)

variable {b₁ : F₂ → D₂} {o₁ : Orientation M₂} (h₁ : ∀ f, M₂.face (b₁ f) = f)

/-- The 2-cells of the second summand with an edge erased. -/
theorem EraseCompatible.faceMap_sum_right_inr (f : F) :
    (EraseCompatible.sum_right (o₁ := o₁) hc h₁).1.faceMap (Sum.inr f) =
      Sum.inr (hc.1.faceMap f) := by
  set hs := EraseCompatible.sum_right (o₁ := o₁) hc h₁
  obtain ⟨x, hx, e⟩ := hc.1.exists_faceMap_eq f
  have key : hs.1.faceMap (Sum.inr (M.face (ι x))) = Sum.inr (M'.face x) :=
    hs.1.faceMap_face (Sum.inr x)
  rw [hx, ← key]
  rcases e with e | ⟨e₁, e₂⟩
  · rw [e]
  · exact (hs.1.faceMap_eq_iff _ _).2 (Or.inr ⟨e₁.imp (congrArg Sum.inr) (congrArg Sum.inr),
      e₂.imp (fun e => congrArg Sum.inr e.symm) fun e => congrArg Sum.inr e.symm⟩)

/-- The 2-cells of the first summand are kept. -/
theorem EraseCompatible.faceMap_sum_right_inl (f : F₂) :
    (EraseCompatible.sum_right (o₁ := o₁) hc h₁).1.faceMap (Sum.inl f) = Sum.inl f := by
  obtain ⟨y, rfl⟩ := M₂.face_surjective f
  exact (EraseCompatible.sum_right (o₁ := o₁) hc h₁).1.faceMap_face (Sum.inl y)

end Cells

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D'] [Finite D₂]
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Y : F → Option (Center C)}
  {Y' : F' → Option (Center C)} {Γ : Set E} {Γ' : Set E'} {ι : D' → D} {n : ℕ}
  {L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
    extendedSpace k C M' o' base'.1 (leftDualColours Y')}

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Reading a coloured graph for its own orientation does nothing. -/
theorem extendedReorient_self (o : Orientation M) (b : F → D) (Z : F → Option (Center C))
    (x : extendedSpace k C M o b Z) : extendedReorient k M o o b Z x = x :=
  (extendedReorient k M o o b Z).injective
    (extendedReorient_trans_of_or o o o (fun _ => Or.inl rfl) b Z x)

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- Reading a coloured graph from its own first sides does nothing. -/
theorem extendedRebase_self (o : Orientation M) {b : F → D} {Z : F → Option (Center C)}
    (h : ∀ f, M.face (b f) = M.face (b f)) (hY : ∀ f, Z f ≠ none → b f = b f)
    (x : extendedSpace k C M o b Z) : extendedRebase k o h hY x = x :=
  (extendedRebase k o h hY).injective (extendedRebase_trans h hY h hY x)

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- Graphs side by side at equal colours. -/
theorem extendedPrecomp_netUnion {D₁ V₁ E₁ F₁ : Type t} [Finite D₁]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁} {o₂ : Orientation M₂}
    {b₁ : F₁ → D₁} {b₂ : F₂ → D₂} {b : F → D}
    {ι₁ : ShortProofs.TuraevViro.CellEmbedding M₁ o₁ b₁ M o b}
    {ι₂ : ShortProofs.TuraevViro.CellEmbedding M₂ o₂ b₂ M o b}
    (h : ShortProofs.TuraevViro.CellEmbedding.IsUnion ι₁ ι₂)
    {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Z Z' : F → Option (Center C)}
    (hY₁ : ∀ f, Y₁ f = Z (ι₁.face f)) (hY₂ : ∀ f, Y₂ f = Z (ι₂.face f))
    (hY₁' : ∀ f, Y₁ f = Z' (ι₁.face f)) (hY₂' : ∀ f, Y₂ f = Z' (ι₂.face f))
    (e : ∀ f, discSource (Z' f) = discSource (Z f)) (hZ : Z' = Z)
    (x : extendedSpace k C M₁ o₁ b₁ Y₁) (y : extendedSpace k C M₂ o₂ b₂ Y₂) :
    extendedPrecomp (fun f => eqToHom (e f)) (netUnion h hY₁ hY₂ k x y) =
      netUnion h hY₁' hY₂' k x y := by
  subst hZ
  exact LinearMap.congr_fun extendedPrecomp_id _

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- **Moves in the first summand are moves of the sum.** -/
theorem BandMoves.sum_left (P : BandMoves k C M o base Y Γ M' o' base' Y' Γ' ι n L)
    (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂) (o₂ : Orientation M₂)
    (base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}) (Y₂ : F₂ → Option (Center C))
    (Γ₂ : Set E₂) :
    ∃ L' : extendedSpace k C (sumMap M M₂) (sumOrientation o o₂) (sumBase base.1 base₂.1)
          (leftDualColours (Sum.elim Y Y₂)) →ₗ[k]
        extendedSpace k C (sumMap M' M₂) (sumOrientation o' o₂) (sumBase base'.1 base₂.1)
          (leftDualColours (Sum.elim Y' Y₂)),
      BandMoves k C (sumMap M M₂) (sumOrientation o o₂)
          ⟨sumBase base.1 base₂.1, face_sumBase base.2 base₂.2⟩ (Sum.elim Y Y₂)
          {e | Sum.elim (· ∈ Γ) (· ∈ Γ₂) e} (sumMap M' M₂) (sumOrientation o' o₂)
          ⟨sumBase base'.1 base₂.1, face_sumBase base'.2 base₂.2⟩ (Sum.elim Y' Y₂)
          {e | Sum.elim (· ∈ Γ') (· ∈ Γ₂) e} (Sum.map ι id) n L' ∧
        ∀ (x : extendedSpace k C M o base.1 (leftDualColours Y))
          (y : extendedSpace k C M₂ o₂ base₂.1 (leftDualColours Y₂)),
          L' (netUnion (isUnion_sumMap o o₂ base.1 base₂.1) (fun _ => rfl) (fun _ => rfl) k x y) =
            netUnion (isUnion_sumMap o' o₂ base'.1 base₂.1) (fun _ => rfl) (fun _ => rfl) k
              (L x) y := by
  induction P with
  | refl M o base Y Γ =>
    refine ⟨LinearMap.id, ?_, fun _ _ => rfl⟩
    rw [Sum.map_id_id]
    exact .refl _ _ _ _ _
  | @rebase D V E F _ M o base base' Y Γ hb =>
    have hb' : ∀ f, Sum.elim Y Y₂ f ≠ none →
        (sumBase base.1 base₂.1 f : D ⊕ D₂) = sumBase base'.1 base₂.1 f := by
      rintro (f | f) hf
      exacts [congrArg Sum.inl (hb f hf), rfl]
    refine ⟨_, Sum.map_id_id ▸ BandMoves.rebase (k := k) (sumOrientation o o₂) _ hb', fun x y => ?_⟩
    refine (netUnion_extendedRebase (Y₁ := leftDualColours Y) (Y₂ := leftDualColours Y₂)
      (Y := leftDualColours (Sum.elim Y Y₂)) k (isUnion_sumMap o o₂ base.1 base₂.1) (fun _ => rfl)
      (fun _ => rfl) (isUnion_sumMap o o₂ base'.1 base₂.1) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun f => (base.2 f).trans (base'.2 f).symm) (base_eq_of_leftDualColours_ne_none Y hb)
      (fun _ => rfl) (fun _ _ => rfl) _ _ x y).symm.trans ?_
    exact congrArg (netUnion _ _ _ k _) (extendedRebase_self o₂ _ _ y)
  | @reorient D V E F _ M o o' base Y Γ ho =>
    have ho' : ∀ x, (sumMap M M₂).edge x ∈ {e | Sum.elim (· ∈ Γ) (· ∈ Γ₂) e} →
        (sumOrientation o o₂).1 x = (sumOrientation o' o₂).1 x := by
      rintro (x | x) hx
      exacts [ho x hx, rfl]
    refine ⟨_, Sum.map_id_id ▸ BandMoves.reorient (k := k)
      ⟨sumBase base.1 base₂.1, face_sumBase base.2 base₂.2⟩ (Sum.elim Y Y₂) ho', fun x y => ?_⟩
    refine (netUnion_extendedReorient (Y₁ := leftDualColours Y) (Y₂ := leftDualColours Y₂)
      (Y := leftDualColours (Sum.elim Y Y₂)) k (isUnion_sumMap o o₂ base.1 base₂.1) (fun _ => rfl)
      (fun _ => rfl) (isUnion_sumMap o' o₂ base.1 base₂.1) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) x y).symm.trans ?_
    exact congrArg (netUnion _ _ _ k _) (extendedReorient_self o₂ _ _ y)
  | @eraseEdge D V E F D' V' E' F' _ _ M M' ι d o o' base base' Y Y' Γ Γ' hc hY hd hdΓ hΓ' =>
    obtain rfl : Y = fun f => Y' (hc.1.faceMap f) := funext hY
    have hs := EraseCompatible.sum_left (o₂ := o₂) hc base₂.2
    have hl : ∀ f, hs.1.faceMap (Sum.inl f) = Sum.inl (hc.1.faceMap f) :=
      EraseCompatible.faceMap_sum_inl (o₂ := o₂) hc base₂.2
    have hr : ∀ f, hs.1.faceMap (Sum.inr f) = Sum.inr f :=
      EraseCompatible.faceMap_sum_inr (o₂ := o₂) hc base₂.2
    have hY' : ∀ f, Sum.elim (fun f => Y' (hc.1.faceMap f)) Y₂ f =
        Sum.elim Y' Y₂ (hs.1.faceMap f) := by
      rintro (f | f)
      exacts [(congrArg (Sum.elim Y' Y₂) (hl f)).symm, (congrArg (Sum.elim Y' Y₂) (hr f)).symm]
    have hd' : Sum.elim Y' Y₂ (hs.1.faceMap ((sumMap M M₂).face (Sum.inl d))) = none :=
      (congrArg (Sum.elim Y' Y₂) (hl _)).trans hd
    have hΓ₂ : ∀ e, e ∈ {e | Sum.elim (· ∈ Γ') (· ∈ Γ₂) e} ↔
        hs.1.edgeMap e ∈ {e | Sum.elim (· ∈ Γ) (· ∈ Γ₂) e} := fun e => by
      obtain ⟨x | x, rfl⟩ := (sumMap M' M₂).edge_surjective e <;> rw [hs.1.edgeMap_edge]
      · exact (hΓ' _).trans (by rw [hc.1.edgeMap_edge]; rfl)
      · exact Iff.rfl
    refine ⟨_, BandMoves.eraseEdge (k := k)
      (base := ⟨sumBase base.1 base₂.1, face_sumBase base.2 base₂.2⟩)
      (base' := ⟨sumBase base'.1 base₂.1, face_sumBase base'.2 base₂.2⟩) hs hY' hd' hdΓ hΓ₂,
      fun x y => ?_⟩
    have e₁ := LinearMap.congr_fun (extendedPrecomp_id (k := k) (M := M) (o := o) (base := base.1)
      (Y := leftDualColours fun f => Y' (hc.1.faceMap f))) x
    refine Eq.trans ?_ (congrArg (fun x => netUnion _ _ _ k (extendedEraseEdgeNet k hc
      (leftDualColours_faceMap_face hc Y' hd) x) y) e₁).symm
    refine Eq.trans ?_ (netUnion_extendedEraseEdgeNet k (isUnion_sumMap o o₂ base.1 base₂.1)
      (isUnion_sumMap o' o₂ base'.1 base₂.1) hc hs (fun _ => rfl) (fun _ => rfl) rfl base₂.2
      (fun _ => rfl) (fun _ => rfl)
      (fun f => congrArg (leftDualColours (Sum.elim Y' Y₂)) (hl f).symm)
      (fun f => congrArg (leftDualColours (Sum.elim Y' Y₂)) (hr f).symm)
      (leftDualColours_faceMap_face hc Y' hd)
      (leftDualColours_faceMap_face hs (Sum.elim Y' Y₂) hd') x y).symm
    refine congrArg (extendedEraseEdgeNet k hs _) ?_
    exact extendedPrecomp_netUnion _ _ _ _ _ _ (congrArg _ (funext hY')).symm x y
  | @eraseVertex D V E F D' V' E' F' _ _ M M' ι d o o' base base' Y Y' Γ Γ' he ho hbase hY hd hd'
      hΓ' =>
    have hs := isVertexErasure_sum_left (M₂ := M₂) he
    have ho₂ : ∀ x, (sumOrientation o' o₂).1 x = (sumOrientation o o₂).1 (Sum.map ι id x) := by
      rintro (x | x)
      exacts [ho x, rfl]
    have hb₂ : ∀ f, sumBase base.1 base₂.1 ((sumMap M M₂).face
        (Sum.map ι id (sumBase base'.1 base₂.1 f))) = Sum.map ι id (sumBase base'.1 base₂.1 f) := by
      rintro (f | f)
      exacts [congrArg Sum.inl (hbase f), congrArg Sum.inr (congrArg base₂.1 (base₂.2 f))]
    have hY₂ : ∀ f, Sum.elim Y Y₂ ((sumMap M M₂).face
        (Sum.map ι id (sumBase base'.1 base₂.1 f))) = Sum.elim Y' Y₂ f := by
      rintro (f | f)
      exacts [hY f, congrArg Y₂ (base₂.2 f)]
    have hΓ₂ : ∀ x, (sumMap M' M₂).edge x ∈ {e | Sum.elim (· ∈ Γ') (· ∈ Γ₂) e} ↔
        (sumMap M M₂).edge (Sum.map ι id x) ∈ {e | Sum.elim (· ∈ Γ) (· ∈ Γ₂) e} := by
      rintro (x | x)
      exacts [hΓ' x, Iff.rfl]
    refine ⟨_, BandMoves.eraseVertex (k := k)
      (base := ⟨sumBase base.1 base₂.1, face_sumBase base.2 base₂.2⟩)
      (base' := ⟨sumBase base'.1 base₂.1, face_sumBase base'.2 base₂.2⟩)
      (Γ' := {e | Sum.elim (· ∈ Γ') (· ∈ Γ₂) e}) hs ho₂ hb₂ hY₂ hd hd' hΓ₂, fun x y => ?_⟩
    exact (netUnion_extendedEraseVertexNet (Y₁ := leftDualColours Y) (Y₂ := leftDualColours Y₂)
      (Y := leftDualColours (Sum.elim Y Y₂)) (Y₁' := leftDualColours Y')
      (Y' := leftDualColours (Sum.elim Y' Y₂)) (isUnion_sumMap o o₂ base.1 base₂.1)
      (isUnion_sumMap o' o₂ base'.1 base₂.1) (fun _ => rfl) (fun _ => rfl) k (fun _ => rfl)
      (fun _ => rfl) he hs ho ho₂ hbase hb₂ base'.2 (face_sumBase base'.2 base₂.2) base.2 base₂.2
      (face_sumBase base.2 base₂.2) (fun f => congrArg (fun y : Option (Center C) =>
        (show Option (DrinfeldCenter C) from y).map fun Z => (ᘁZ : DrinfeldCenter C)) (hY f))
      (fun f => congrArg (fun y : Option (Center C) =>
        (show Option (DrinfeldCenter C) from y).map fun Z => (ᘁZ : DrinfeldCenter C)) (hY₂ f))
      (fun _ => rfl)
      (fun _ => rfl) x y).symm
  | trans P Q ih ih' =>
    obtain ⟨L₁, P₁, h₁⟩ := ih
    obtain ⟨L₂, P₂, h₂⟩ := ih'
    refine ⟨L₂ ∘ₗ L₁, ?_, fun x y => (congrArg L₂ (h₁ x y)).trans (h₂ _ y)⟩
    have := P₁.trans P₂
    rw [Sum.map_comp_map, Function.id_comp] at this
    exact this

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- An edge erased in the second summand inside bands. -/
theorem BandMoves.exists_sum_right_eraseEdge {d : D}
    (hc : EraseCompatible M M' ι d o o' base.1 base'.1)
    (hd : Y' (hc.1.faceMap (M.face d)) = none) (hdΓ : M.edge d ∉ Γ)
    (hΓ' : ∀ e, e ∈ Γ' ↔ hc.1.edgeMap e ∈ Γ) (o₂ : Orientation M₂)
    (base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}) (Y₂ : F₂ → Option (Center C))
    (Γ₂ : Set E₂) :
    ∃ L' : extendedSpace k C (sumMap M₂ M) (sumOrientation o₂ o) (sumBase base₂.1 base.1)
          (leftDualColours (Sum.elim Y₂ fun f => Y' (hc.1.faceMap f))) →ₗ[k]
        extendedSpace k C (sumMap M₂ M') (sumOrientation o₂ o') (sumBase base₂.1 base'.1)
          (leftDualColours (Sum.elim Y₂ Y')),
      BandMoves k C (sumMap M₂ M) (sumOrientation o₂ o)
          ⟨sumBase base₂.1 base.1, face_sumBase base₂.2 base.2⟩
          (Sum.elim Y₂ fun f => Y' (hc.1.faceMap f))
          {e | Sum.elim (· ∈ Γ₂) (· ∈ Γ) e} (sumMap M₂ M') (sumOrientation o₂ o')
          ⟨sumBase base₂.1 base'.1, face_sumBase base₂.2 base'.2⟩ (Sum.elim Y₂ Y')
          {e | Sum.elim (· ∈ Γ₂) (· ∈ Γ') e} (Sum.map id ι) 0 L' ∧
        ∀ (x : extendedSpace k C M₂ o₂ base₂.1 (leftDualColours Y₂))
          (y : extendedSpace k C M o base.1 (leftDualColours fun f => Y' (hc.1.faceMap f))),
          L' (netUnion (isUnion_sumMap o₂ o base₂.1 base.1) (fun _ => rfl) (fun _ => rfl) k x y) =
            netUnion (isUnion_sumMap o₂ o' base₂.1 base'.1) (fun _ => rfl) (fun _ => rfl) k
              x ((extendedEraseEdgeNet k hc (leftDualColours_faceMap_face hc Y' hd) ∘ₗ
          extendedPrecomp fun f => eqToHom (congrArg discSource
            (congrArg (fun Z => leftDualColours Z f)
              (rfl : (fun f => Y' (hc.1.faceMap f)) = fun f => Y' (hc.1.faceMap f))).symm)) y) := by
  have hs := EraseCompatible.sum_right (o₁ := o₂) hc base₂.2
  have hr : ∀ f, hs.1.faceMap (Sum.inr f) = Sum.inr (hc.1.faceMap f) :=
    EraseCompatible.faceMap_sum_right_inr (o₁ := o₂) hc base₂.2
  have hl : ∀ f, hs.1.faceMap (Sum.inl f) = Sum.inl f :=
    EraseCompatible.faceMap_sum_right_inl (o₁ := o₂) hc base₂.2
  have hY' : ∀ f, Sum.elim Y₂ (fun f => Y' (hc.1.faceMap f)) f =
      Sum.elim Y₂ Y' (hs.1.faceMap f) := by
    rintro (f | f)
    exacts [(congrArg (Sum.elim Y₂ Y') (hl f)).symm, (congrArg (Sum.elim Y₂ Y') (hr f)).symm]
  have hd' : Sum.elim Y₂ Y' (hs.1.faceMap ((sumMap M₂ M).face (Sum.inr d))) = none :=
    (congrArg (Sum.elim Y₂ Y') (hr _)).trans hd
  have hΓ₂ : ∀ e, e ∈ {e | Sum.elim (· ∈ Γ₂) (· ∈ Γ') e} ↔
      hs.1.edgeMap e ∈ {e | Sum.elim (· ∈ Γ₂) (· ∈ Γ) e} := fun e => by
    obtain ⟨x | x, rfl⟩ := (sumMap M₂ M').edge_surjective e <;> rw [hs.1.edgeMap_edge]
    · exact Iff.rfl
    · exact (hΓ' _).trans (by rw [hc.1.edgeMap_edge]; rfl)
  refine ⟨_, BandMoves.eraseEdge (k := k)
    (base := ⟨sumBase base₂.1 base.1, face_sumBase base₂.2 base.2⟩)
    (base' := ⟨sumBase base₂.1 base'.1, face_sumBase base₂.2 base'.2⟩) hs hY' hd' hdΓ hΓ₂,
    fun x y => ?_⟩
  have e₁ := LinearMap.congr_fun (extendedPrecomp_id (k := k) (M := M) (o := o) (base := base.1)
    (Y := leftDualColours fun f => Y' (hc.1.faceMap f))) y
  refine Eq.trans ?_ (congrArg (fun y => netUnion _ _ _ k x (extendedEraseEdgeNet k hc
    (leftDualColours_faceMap_face hc Y' hd) y)) e₁).symm
  refine Eq.trans ?_ (netUnion_comm (Y₁ := leftDualColours Y₂) (Y₂ := leftDualColours Y')
    (Y := leftDualColours (Sum.elim Y₂ Y')) (isUnion_sumMap o₂ o' base₂.1 base'.1) (fun _ => rfl)
    (fun _ => rfl) k x _)
  refine Eq.trans ?_ (netUnion_extendedEraseEdgeNet k
    (isUnion_symm (isUnion_sumMap o₂ o base₂.1 base.1))
    (isUnion_symm (isUnion_sumMap o₂ o' base₂.1 base'.1)) hc hs (fun _ => rfl) (fun _ => rfl) rfl
    base₂.2 (fun _ => rfl) (fun _ => rfl)
    (fun f => congrArg (leftDualColours (Sum.elim Y₂ Y')) (hr f).symm)
    (fun f => congrArg (leftDualColours (Sum.elim Y₂ Y')) (hl f).symm)
    (leftDualColours_faceMap_face hc Y' hd)
    (leftDualColours_faceMap_face hs (Sum.elim Y₂ Y') hd') y x).symm
  have hl' := fun f => congrArg (leftDualColours (Sum.elim Y₂ Y')) (hl f).symm
  have hr' := fun f => congrArg (leftDualColours (Sum.elim Y₂ Y')) (hr f).symm
  refine congrArg (extendedEraseEdgeNet k hs _) ?_
  refine Eq.trans ?_ (netUnion_comm (Y₁ := leftDualColours Y₂)
    (Y₂ := leftDualColours fun f => Y' (hc.1.faceMap f))
    (Y := fun f => leftDualColours (Sum.elim Y₂ Y') (hs.1.faceMap f))
    (isUnion_sumMap o₂ o base₂.1 base.1) hl' hr' k x y).symm
  exact extendedPrecomp_netUnion (isUnion_sumMap o₂ o base₂.1 base.1) _ _ hl' hr' _
    (congrArg (leftDualColours (C := C)) (funext hY')).symm x y

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- **Moves in the second summand are moves of the sum.** -/
theorem BandMoves.sum_right (P : BandMoves k C M o base Y Γ M' o' base' Y' Γ' ι n L)
    (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂) (o₂ : Orientation M₂)
    (base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}) (Y₂ : F₂ → Option (Center C))
    (Γ₂ : Set E₂) :
    ∃ L' : extendedSpace k C (sumMap M₂ M) (sumOrientation o₂ o) (sumBase base₂.1 base.1)
          (leftDualColours (Sum.elim Y₂ Y)) →ₗ[k]
        extendedSpace k C (sumMap M₂ M') (sumOrientation o₂ o') (sumBase base₂.1 base'.1)
          (leftDualColours (Sum.elim Y₂ Y')),
      BandMoves k C (sumMap M₂ M) (sumOrientation o₂ o)
          ⟨sumBase base₂.1 base.1, face_sumBase base₂.2 base.2⟩ (Sum.elim Y₂ Y)
          {e | Sum.elim (· ∈ Γ₂) (· ∈ Γ) e} (sumMap M₂ M') (sumOrientation o₂ o')
          ⟨sumBase base₂.1 base'.1, face_sumBase base₂.2 base'.2⟩ (Sum.elim Y₂ Y')
          {e | Sum.elim (· ∈ Γ₂) (· ∈ Γ') e} (Sum.map id ι) n L' ∧
        ∀ (x : extendedSpace k C M₂ o₂ base₂.1 (leftDualColours Y₂))
          (y : extendedSpace k C M o base.1 (leftDualColours Y)),
          L' (netUnion (isUnion_sumMap o₂ o base₂.1 base.1) (fun _ => rfl) (fun _ => rfl) k x y) =
            netUnion (isUnion_sumMap o₂ o' base₂.1 base'.1) (fun _ => rfl) (fun _ => rfl) k
              x (L y) := by
  induction P with
  | refl M o base Y Γ =>
    refine ⟨LinearMap.id, ?_, fun _ _ => rfl⟩
    rw [Sum.map_id_id]
    exact .refl _ _ _ _ _
  | @rebase D V E F _ M o base base' Y Γ hb =>
    have hb' : ∀ f, Sum.elim Y₂ Y f ≠ none →
        (sumBase base₂.1 base.1 f : D₂ ⊕ D) = sumBase base₂.1 base'.1 f := by
      rintro (f | f) hf
      exacts [rfl, congrArg Sum.inr (hb f hf)]
    refine ⟨_, Sum.map_id_id ▸ BandMoves.rebase (k := k) (sumOrientation o₂ o) _ hb', fun x y => ?_⟩
    refine (netUnion_extendedRebase (Y₁ := leftDualColours Y₂) (Y₂ := leftDualColours Y)
      (Y := leftDualColours (Sum.elim Y₂ Y)) k (isUnion_sumMap o₂ o base₂.1 base.1) (fun _ => rfl)
      (fun _ => rfl) (isUnion_sumMap o₂ o base₂.1 base'.1) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun f => (base.2 f).trans (base'.2 f).symm)
      (base_eq_of_leftDualColours_ne_none Y hb) _ _ x y).symm.trans ?_
    exact congrArg (fun x => netUnion _ _ _ k x _) (extendedRebase_self o₂ _ _ x)
  | @reorient D V E F _ M o o' base Y Γ ho =>
    have ho' : ∀ x, (sumMap M₂ M).edge x ∈ {e | Sum.elim (· ∈ Γ₂) (· ∈ Γ) e} →
        (sumOrientation o₂ o).1 x = (sumOrientation o₂ o').1 x := by
      rintro (x | x) hx
      exacts [rfl, ho x hx]
    refine ⟨_, Sum.map_id_id ▸ BandMoves.reorient (k := k)
      ⟨sumBase base₂.1 base.1, face_sumBase base₂.2 base.2⟩ (Sum.elim Y₂ Y) ho', fun x y => ?_⟩
    refine (netUnion_extendedReorient (Y₁ := leftDualColours Y₂) (Y₂ := leftDualColours Y)
      (Y := leftDualColours (Sum.elim Y₂ Y)) k (isUnion_sumMap o₂ o base₂.1 base.1) (fun _ => rfl)
      (fun _ => rfl) (isUnion_sumMap o₂ o' base₂.1 base.1) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) x y).symm.trans ?_
    exact congrArg (fun x => netUnion _ _ _ k x _) (extendedReorient_self o₂ _ _ x)
  | @eraseEdge D V E F D' V' E' F' _ _ M M' ι d o o' base base' Y Y' Γ Γ' hc hY hd hdΓ hΓ' =>
    obtain rfl : Y = fun f => Y' (hc.1.faceMap f) := funext hY
    exact BandMoves.exists_sum_right_eraseEdge hc hd hdΓ hΓ' o₂ base₂ Y₂ Γ₂
  | @eraseVertex D V E F D' V' E' F' _ _ M M' ι d o o' base base' Y Y' Γ Γ' he ho hbase hY hd hd'
      hΓ' =>
    have hs := isVertexErasure_sum_right (M₁ := M₂) he
    have ho₂ : ∀ x, (sumOrientation o₂ o').1 x = (sumOrientation o₂ o).1 (Sum.map id ι x) := by
      rintro (x | x)
      exacts [rfl, ho x]
    have hb₂ : ∀ f, sumBase base₂.1 base.1 ((sumMap M₂ M).face
        (Sum.map id ι (sumBase base₂.1 base'.1 f))) = Sum.map id ι (sumBase base₂.1 base'.1 f) := by
      rintro (f | f)
      exacts [congrArg Sum.inl (congrArg base₂.1 (base₂.2 f)), congrArg Sum.inr (hbase f)]
    have hY₂ : ∀ f, Sum.elim Y₂ Y ((sumMap M₂ M).face
        (Sum.map id ι (sumBase base₂.1 base'.1 f))) = Sum.elim Y₂ Y' f := by
      rintro (f | f)
      exacts [congrArg Y₂ (base₂.2 f), hY f]
    have hΓ₂ : ∀ x, (sumMap M₂ M').edge x ∈ {e | Sum.elim (· ∈ Γ₂) (· ∈ Γ') e} ↔
        (sumMap M₂ M).edge (Sum.map id ι x) ∈ {e | Sum.elim (· ∈ Γ₂) (· ∈ Γ) e} := by
      rintro (x | x)
      exacts [Iff.rfl, hΓ' x]
    refine ⟨_, BandMoves.eraseVertex (k := k)
      (base := ⟨sumBase base₂.1 base.1, face_sumBase base₂.2 base.2⟩)
      (base' := ⟨sumBase base₂.1 base'.1, face_sumBase base₂.2 base'.2⟩)
      (Γ' := {e | Sum.elim (· ∈ Γ₂) (· ∈ Γ') e}) hs ho₂ hb₂ hY₂ hd hd' hΓ₂, fun x y => ?_⟩
    refine Eq.trans ?_ (netUnion_comm (Y₁ := leftDualColours Y₂) (Y₂ := leftDualColours Y')
      (Y := leftDualColours (Sum.elim Y₂ Y')) (isUnion_sumMap o₂ o' base₂.1 base'.1) (fun _ => rfl)
      (fun _ => rfl) k x _)
    refine Eq.trans (congrArg _ (netUnion_comm (Y₁ := leftDualColours Y₂)
      (Y₂ := leftDualColours Y) (Y := leftDualColours (Sum.elim Y₂ Y))
      (isUnion_sumMap o₂ o base₂.1 base.1) (fun _ => rfl)
      (fun _ => rfl) k x y).symm) ?_
    exact (netUnion_extendedEraseVertexNet (Y₁ := leftDualColours Y) (Y₂ := leftDualColours Y₂)
      (Y := leftDualColours (Sum.elim Y₂ Y)) (Y₁' := leftDualColours Y')
      (Y' := leftDualColours (Sum.elim Y₂ Y'))
      (isUnion_symm (isUnion_sumMap o₂ o base₂.1 base.1))
      (isUnion_symm (isUnion_sumMap o₂ o' base₂.1 base'.1)) (fun _ => rfl) (fun _ => rfl) k
      (fun _ => rfl) (fun _ => rfl) he hs ho ho₂ hbase hb₂ base'.2 (face_sumBase base₂.2 base'.2)
      base.2 base₂.2 (face_sumBase base₂.2 base.2) (fun f => congrArg (fun y : Option (Center C) =>
        (show Option (DrinfeldCenter C) from y).map fun Z => (ᘁZ : DrinfeldCenter C)) (hY f))
      (fun f => congrArg (fun y : Option (Center C) =>
        (show Option (DrinfeldCenter C) from y).map fun Z => (ᘁZ : DrinfeldCenter C)) (hY₂ f))
      (fun _ => rfl) (fun _ => rfl) y x).symm
  | trans P Q ih ih' =>
    obtain ⟨L₁, P₁, h₁⟩ := ih
    obtain ⟨L₂, P₂, h₂⟩ := ih'
    refine ⟨L₂ ∘ₗ L₁, ?_, fun x y => (congrArg L₂ (h₁ x y)).trans (h₂ x _)⟩
    have := P₁.trans P₂
    rw [Sum.map_comp_map, Function.id_comp] at this
    exact this

end ShortProofs.TuraevViroExtended

end
