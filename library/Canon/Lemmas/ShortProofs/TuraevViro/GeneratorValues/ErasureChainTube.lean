/-
Chains of vertex erasures in a sum and under a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMovesSum
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMovesTube
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain

/-!
# Chains in a sum and under a tube

A chain of vertex erasures in one of two decompositions side by side is a chain in the sum and
acts on two coloured graphs side by side through the one of them.  A chain is also one under a
tube between two discs, and it commutes with the insertion of the tube: the erased vertices may
lie on the circles of the two discs, as the first sides are kept.

## Main results

* `VertexChain.exists_sum_left`, `VertexChain.exists_sum_right`: **chains in a sum.**
* `VertexChain.exists_tube`: **chains under a tube.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D'] [Finite D₂]
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'} {Y : F → Option (Center C)}
  {Z Z' : F → Option (Center C)} {W : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' W}

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The left duals of colours along a face map. -/
theorem leftDualColours_eq_of_forall {Y : F → Option (Center C)} {W : F' → Option (Center C)}
    {φ : F' → F} (h : ∀ f, leftDualColours Y (φ f) = W f) :
    W = leftDualColours fun f => Y (φ f) :=
  funext fun f => (h f).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **A chain in the first summand is a chain in the sum.** -/
theorem VertexChain.exists_sum_left (P : VertexChain k M o base Z M' o' base' W ι l T)
    (hb : ∀ f, M.face (base f) = f) (Y : F → Option (Center C)) (hZ : Z = leftDualColours Y)
    (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂) (o₂ : Orientation M₂)
    (base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}) (Y₂ : F₂ → Option (Center C)) :
    ∃ (_ : ∀ f, M'.face (base' f) = f) (Y' : F' → Option (Center C))
      (_ : W = leftDualColours Y')
      (L : extendedSpace k C (sumMap M M₂) (sumOrientation o o₂) (sumBase base base₂.1)
          (leftDualColours (Sum.elim Y Y₂)) →ₗ[k]
        extendedSpace k C (sumMap M' M₂) (sumOrientation o' o₂) (sumBase base' base₂.1)
          (leftDualColours (Sum.elim Y' Y₂))),
      VertexChain k (sumMap M M₂) (sumOrientation o o₂) (sumBase base base₂.1)
          (leftDualColours (Sum.elim Y Y₂)) (sumMap M' M₂) (sumOrientation o' o₂)
          (sumBase base' base₂.1) (leftDualColours (Sum.elim Y' Y₂)) (Sum.map ι id)
          (l.map Sum.inl) L ∧
        ∀ (x : extendedSpace k C M o base (leftDualColours Y))
          (x₀ : extendedSpace k C M o base Z)
          (x' : extendedSpace k C M' o' base' (leftDualColours Y'))
          (y : extendedSpace k C M₂ o₂ base₂.1 (leftDualColours Y₂)),
          HEq x₀ x → HEq (T x₀) x' →
          L (netUnion (isUnion_sumMap o o₂ base base₂.1) (fun _ => rfl) (fun _ => rfl) k x y) =
            netUnion (isUnion_sumMap o' o₂ base' base₂.1) (fun _ => rfl) (fun _ => rfl) k x' y := by
  induction P with
  | refl M o base Z =>
    subst hZ
    refine ⟨hb, Y, rfl, LinearMap.id, ?_, fun x x₀ x' y h₀ h₁ => ?_⟩
    · rw [Sum.map_id_id]
      exact .refl _ _ _ _
    · obtain rfl := eq_of_heq h₀
      obtain rfl := eq_of_heq h₁
      rfl
  | step h ho hbase hbase₁ hY P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ W κ v ι l T
    subst hZ
    obtain rfl := leftDualColours_eq_of_forall hY
    obtain ⟨hb', Y', eW, L, PL, hL⟩ := ih hbase₁ _ rfl
    have hs := isVertexErasure_sum_left (M₂ := M₂) h
    have ho₂ : ∀ x, (sumOrientation o₁ o₂).1 x = (sumOrientation o o₂).1 (Sum.map κ id x) := by
      rintro (x | x)
      exacts [ho x, rfl]
    have hb₂ : ∀ f, sumBase base base₂.1 ((sumMap M M₂).face
        (Sum.map κ id (sumBase base₁ base₂.1 f))) = Sum.map κ id (sumBase base₁ base₂.1 f) := by
      rintro (f | f)
      exacts [congrArg Sum.inl (hbase f), congrArg Sum.inr (congrArg base₂.1 (base₂.2 f))]
    have hY₂ : ∀ f, leftDualColours (Sum.elim Y Y₂) ((sumMap M M₂).face
        (Sum.map κ id (sumBase base₁ base₂.1 f))) =
        leftDualColours (Sum.elim (fun f => Y (M.face (κ (base₁ f)))) Y₂) f := by
      rintro (f | f)
      exacts [rfl, congrArg (leftDualColours Y₂) (base₂.2 f)]
    refine ⟨hb', Y', eW, L ∘ₗ extendedEraseVertexNet k hs ho₂ hb₂
      (face_sumBase hbase₁ base₂.2) hY₂, ?_, fun x x₀ x' y h₀ h₁ => ?_⟩
    · have := VertexChain.step hs ho₂ hb₂ (face_sumBase hbase₁ base₂.2) hY₂ PL
      rw [List.map_cons, List.map_map] at *
      rw [Sum.map_comp_map, Function.id_comp] at this
      exact this
    · obtain rfl := eq_of_heq h₀
      refine (congrArg L ?_).trans (hL _ _ x' y HEq.rfl h₁)
      exact (netUnion_extendedEraseVertexNet (Y₁ := leftDualColours Y)
        (Y₂ := leftDualColours Y₂) (Y := leftDualColours (Sum.elim Y Y₂))
        (Y₁' := leftDualColours fun f => Y (M.face (κ (base₁ f))))
        (Y' := leftDualColours (Sum.elim (fun f => Y (M.face (κ (base₁ f)))) Y₂))
        (isUnion_sumMap o o₂ base base₂.1) (isUnion_sumMap o₁ o₂ base₁ base₂.1) (fun _ => rfl)
        (fun _ => rfl) k (fun _ => rfl) (fun _ => rfl) h hs ho ho₂ hbase hb₂ hbase₁
        (face_sumBase hbase₁ base₂.2) hb base₂.2 (face_sumBase hb base₂.2) hY hY₂ (fun _ => rfl)
        (fun _ => rfl) x₀ y).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **A chain in the second summand is a chain in the sum.** -/
theorem VertexChain.exists_sum_right (P : VertexChain k M o base Z M' o' base' W ι l T)
    (hb : ∀ f, M.face (base f) = f) (Y : F → Option (Center C)) (hZ : Z = leftDualColours Y)
    (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂) (o₂ : Orientation M₂)
    (base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}) (Y₂ : F₂ → Option (Center C)) :
    ∃ (_ : ∀ f, M'.face (base' f) = f) (Y' : F' → Option (Center C))
      (_ : W = leftDualColours Y')
      (L : extendedSpace k C (sumMap M₂ M) (sumOrientation o₂ o) (sumBase base₂.1 base)
          (leftDualColours (Sum.elim Y₂ Y)) →ₗ[k]
        extendedSpace k C (sumMap M₂ M') (sumOrientation o₂ o') (sumBase base₂.1 base')
          (leftDualColours (Sum.elim Y₂ Y'))),
      VertexChain k (sumMap M₂ M) (sumOrientation o₂ o) (sumBase base₂.1 base)
          (leftDualColours (Sum.elim Y₂ Y)) (sumMap M₂ M') (sumOrientation o₂ o')
          (sumBase base₂.1 base') (leftDualColours (Sum.elim Y₂ Y')) (Sum.map id ι)
          (l.map Sum.inr) L ∧
        ∀ (x : extendedSpace k C M₂ o₂ base₂.1 (leftDualColours Y₂))
          (y : extendedSpace k C M o base (leftDualColours Y))
          (y₀ : extendedSpace k C M o base Z)
          (y' : extendedSpace k C M' o' base' (leftDualColours Y')),
          HEq y₀ y → HEq (T y₀) y' →
          L (netUnion (isUnion_sumMap o₂ o base₂.1 base) (fun _ => rfl) (fun _ => rfl) k x y) =
            netUnion (isUnion_sumMap o₂ o' base₂.1 base') (fun _ => rfl) (fun _ => rfl) k x y' := by
  induction P with
  | refl M o base Z =>
    subst hZ
    refine ⟨hb, Y, rfl, LinearMap.id, ?_, fun x y y₀ y' h₀ h₁ => ?_⟩
    · rw [Sum.map_id_id]
      exact .refl _ _ _ _
    · obtain rfl := eq_of_heq h₀
      obtain rfl := eq_of_heq h₁
      rfl
  | step h ho hbase hbase₁ hY P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ W κ v ι l T
    subst hZ
    obtain rfl := leftDualColours_eq_of_forall hY
    obtain ⟨hb', Y', eW, L, PL, hL⟩ := ih hbase₁ _ rfl
    have hs := isVertexErasure_sum_right (M₁ := M₂) h
    have ho₂ : ∀ x, (sumOrientation o₂ o₁).1 x = (sumOrientation o₂ o).1 (Sum.map id κ x) := by
      rintro (x | x)
      exacts [rfl, ho x]
    have hb₂ : ∀ f, sumBase base₂.1 base ((sumMap M₂ M).face
        (Sum.map id κ (sumBase base₂.1 base₁ f))) = Sum.map id κ (sumBase base₂.1 base₁ f) := by
      rintro (f | f)
      exacts [congrArg Sum.inl (congrArg base₂.1 (base₂.2 f)), congrArg Sum.inr (hbase f)]
    have hY₂ : ∀ f, leftDualColours (Sum.elim Y₂ Y) ((sumMap M₂ M).face
        (Sum.map id κ (sumBase base₂.1 base₁ f))) =
        leftDualColours (Sum.elim Y₂ fun f => Y (M.face (κ (base₁ f)))) f := by
      rintro (f | f)
      exacts [congrArg (leftDualColours Y₂) (base₂.2 f), rfl]
    refine ⟨hb', Y', eW, L ∘ₗ extendedEraseVertexNet k hs ho₂ hb₂
      (face_sumBase base₂.2 hbase₁) hY₂, ?_, fun x y y₀ y' h₀ h₁ => ?_⟩
    · have := VertexChain.step hs ho₂ hb₂ (face_sumBase base₂.2 hbase₁) hY₂ PL
      rw [List.map_cons, List.map_map] at *
      rw [Sum.map_comp_map, Function.id_comp] at this
      exact this
    · obtain rfl := eq_of_heq h₀
      refine (congrArg L ?_).trans (hL x _ _ y' HEq.rfl h₁)
      refine Eq.trans ?_ (netUnion_comm (Y₁ := leftDualColours Y₂)
        (Y₂ := leftDualColours fun f => Y (M.face (κ (base₁ f))))
        (Y := leftDualColours (Sum.elim Y₂ fun f => Y (M.face (κ (base₁ f)))))
        (isUnion_sumMap o₂ o₁ base₂.1 base₁) (fun _ => rfl) (fun _ => rfl) k x _)
      refine Eq.trans (congrArg _ (netUnion_comm (Y₁ := leftDualColours Y₂)
        (Y₂ := leftDualColours Y) (Y := leftDualColours (Sum.elim Y₂ Y))
        (isUnion_sumMap o₂ o base₂.1 base) (fun _ => rfl) (fun _ => rfl) k x y₀).symm) ?_
      exact (netUnion_extendedEraseVertexNet (Y₁ := leftDualColours Y)
        (Y₂ := leftDualColours Y₂) (Y := leftDualColours (Sum.elim Y₂ Y))
        (Y₁' := leftDualColours fun f => Y (M.face (κ (base₁ f))))
        (Y' := leftDualColours (Sum.elim Y₂ fun f => Y (M.face (κ (base₁ f)))))
        (isUnion_symm (isUnion_sumMap o₂ o base₂.1 base))
        (isUnion_symm (isUnion_sumMap o₂ o₁ base₂.1 base₁)) (fun _ => rfl) (fun _ => rfl) k
        (fun _ => rfl) (fun _ => rfl) h hs ho ho₂ hbase hb₂ hbase₁
        (face_sumBase base₂.2 hbase₁) hb base₂.2 (face_sumBase base₂.2 hb) hY hY₂ (fun _ => rfl)
        (fun _ => rfl) y₀ x).symm

variable [IsAlgClosed k] [IsFusion k C]

open Classical in
/-- **A chain under a tube between two discs is a chain.** -/
theorem VertexChain.exists_tube (P : VertexChain k M o base Z M' o' base' W ι l T)
    (hb : ∀ f, M.face (base f) = f) (Y : F → Option (Center C)) (hZ : Z = leftDualColours Y)
    {f g : F} (h : f ≠ g) {z₁ z₂ : Center C} (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hf : Y f = some z₁) (hg : Y g = some z₂) :
    ∃ (hb' : ∀ a, M'.face (base' a) = a) (Y' : F' → Option (Center C))
      (_ : W = leftDualColours Y') (f' g' : F') (h' : f' ≠ g') (hf' : Y' f' = some z₁)
      (hg' : Y' g' = some z₂)
      (L : extendedSpace k C (tubeMap M ⟨base, hb⟩ h) (tubeOrientation ⟨base, hb⟩ o h)
          (tubeBase M ⟨base, hb⟩ h).1 (leftDualColours (tubeColours f g Y)) →ₗ[k]
        extendedSpace k C (tubeMap M' ⟨base', hb'⟩ h') (tubeOrientation ⟨base', hb'⟩ o' h')
          (tubeBase M' ⟨base', hb'⟩ h').1 (leftDualColours (tubeColours f' g' Y'))),
      ι (base' f') = base f ∧ ι (base' g') = base g ∧
      VertexChain k (tubeMap M ⟨base, hb⟩ h) (tubeOrientation ⟨base, hb⟩ o h)
          (tubeBase M ⟨base, hb⟩ h).1 (leftDualColours (tubeColours f g Y))
          (tubeMap M' ⟨base', hb'⟩ h') (tubeOrientation ⟨base', hb'⟩ o' h')
          (tubeBase M' ⟨base', hb'⟩ h').1 (leftDualColours (tubeColours f' g' Y'))
          (Sum.map ι id) (l.map Sum.inl) L ∧
        ∀ (x : extendedSpace k C M o base (leftDualColours Y))
          (x₀ : extendedSpace k C M o base Z)
          (x' : extendedSpace k C M' o' base' (leftDualColours Y')),
          HEq x₀ x → HEq (T x₀) x' →
          L (tubeNet (base := ⟨base, hb⟩) o h Y k hf hg π r x) =
            tubeNet (base := ⟨base', hb'⟩) o' h' Y' k hf' hg' π r x' := by
  induction P with
  | refl M o base Z =>
    subst hZ
    refine ⟨hb, Y, rfl, f, g, h, hf, hg, LinearMap.id, rfl, rfl, ?_, fun x x₀ x' h₀ h₁ => ?_⟩
    · rw [Sum.map_id_id]
      exact .refl _ _ _ _
    · obtain rfl := eq_of_heq h₀
      obtain rfl := eq_of_heq h₁
      rfl
  | step he ho hbase hbase₁ hY P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ W κ v ι l T
    subst hZ
    obtain rfl := leftDualColours_eq_of_forall hY
    have hsurj : ∀ a, ∃ a₁, κ (base₁ a₁) = base a := fun a => by
      have e : M.face (κ (base₁ (he.faceEquiv.symm a))) = a := by
        rw [← he.faceEquiv_face, hbase₁, Equiv.apply_symm_apply]
      exact ⟨_, (hbase _).symm.trans (congrArg base e)⟩
    obtain ⟨f₁, hif⟩ := hsurj f
    obtain ⟨g₁, hig⟩ := hsurj g
    have hf₁ : Y (M.face (κ (base₁ f₁))) = some z₁ := by rw [hif, hb, hf]
    have hg₁ : Y (M.face (κ (base₁ g₁))) = some z₂ := by rw [hig, hb, hg]
    have h₁ : f₁ ≠ g₁ := fun e => h (by rw [← hb f, ← hif, e, hig, hb])
    obtain ⟨hb', Y', eW, f', g', h', hf', hg', L, hif', hig', PL, hL⟩ :=
      ih hbase₁ _ rfl h₁ hf₁ hg₁
    have hvf := vert_ne_of_mem_range (M := M) he ⟨_, hif⟩
    have hvg := vert_ne_of_mem_range (M := M) he ⟨_, hig⟩
    have hT := isVertexErasure_tube (base := ⟨base, hb⟩) (base' := ⟨base₁, hbase₁⟩) he h h₁ hif hig
      hvf hvg
    have hot : ∀ z, (tubeOrientation ⟨base₁, hbase₁⟩ o₁ h₁).1 z =
        (tubeOrientation ⟨base, hb⟩ o h).1 (Sum.map κ id z) := by
      rintro (x | x)
      exacts [ho x, rfl]
    have hbt := tubeBase_face_tube (base := ⟨base, hb⟩) (base' := ⟨base₁, hbase₁⟩) he.injective
      hbase h h₁ hig
    have hYt : ∀ a, leftDualColours (tubeColours f g Y) ((tubeMap M ⟨base, hb⟩ h).face
        (Sum.map κ id ((tubeBase M₁ ⟨base₁, hbase₁⟩ h₁).1 a))) =
        leftDualColours (tubeColours f₁ g₁ fun a => Y (M.face (κ (base₁ a)))) a :=
      fun a => congrArg (fun y : Option (Center C) =>
        (show Option (DrinfeldCenter C) from y).map fun Z => (ᘁZ : DrinfeldCenter C))
      (tubeColours_face_tube (base := ⟨base, hb⟩) (base' := ⟨base₁, hbase₁⟩) (Y := Y)
        (Y' := fun a => Y (M.face (κ (base₁ a)))) he.injective hbase h h₁ hif hig (fun _ => rfl) a)
    refine ⟨hb', Y', eW, f', g', h', hf', hg', L ∘ₗ extendedEraseVertexNet k hT hot hbt
      (tubeBase M₁ ⟨base₁, hbase₁⟩ h₁).2 hYt, (congrArg κ hif').trans hif,
      (congrArg κ hig').trans hig, ?_, fun x x₀ x' h₀ h₁' => ?_⟩
    · have := VertexChain.step hT hot hbt (tubeBase M₁ ⟨base₁, hbase₁⟩ h₁).2 hYt PL
      rw [List.map_cons, List.map_map] at *
      rw [Sum.map_comp_map, Function.id_comp] at this
      exact this
    · obtain rfl := eq_of_heq h₀
      refine (congrArg L ?_).trans (hL _ _ x' HEq.rfl h₁')
      exact tubeNet_extendedEraseVertexNet k h h₁ Y (fun a => Y (M.face (κ (base₁ a)))) π r he hif
        hig hvf hvg hf hg hf₁ hg₁ ho hot hbase hbt _ _ x₀

end ShortProofs.TuraevViroExtended

end
