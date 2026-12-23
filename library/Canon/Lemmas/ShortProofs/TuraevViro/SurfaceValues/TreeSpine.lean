/-
The darts of the word of a plane tree and its invertible values.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeLoops

/-!
# The darts of a tree word

Every dart of the word of a plane tree is a leaf or belongs to an edge of the tree, and every
edge starts at the root or at the far end of an earlier edge.  If the morphisms at the leaves and
the pairings at the edges are invertible, so is the value of the word.

## Main results

* `TreeShape.mem_word_cases`, `TreeShape.near_eq_or_mem`: the darts.
* `TreeShape.isIso_value`: invertible values.
* `IsTreeSphere.vert_spike_ne`, `IsTreeSphere.mem_leaves_or_spikes`: the edges of a tree sphere.
-/

universe w v u t

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

namespace TreeShape

variable {ι : Type t} (s : ι → ι)

/-- A dart of the word followed by `n` darts is a leaf, a dart of an edge of the tree, or one of
the `n` darts. -/
theorem mem_word_cases (flip : ι → ι) (hflip : ∀ x, flip (flip x) = x) :
    ∀ (T : TreeShape) (n : ℕ) (i : ι), T.Paired s flip i → ∀ x ∈ List.iterate s i (T.len n),
      x ∈ T.leaves s i ∨ x ∈ T.spikes s i ∨ flip x ∈ T.spikes s i ∨
        x ∈ List.iterate s (T.last s i) n
  | nil, _, _, _, _, hx => Or.inr (Or.inr (Or.inr hx))
  | leaf r, n, i, hp, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl List.mem_cons_self
    · rcases mem_word_cases flip hflip r n (s i) hp x hx with h | h | h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  | spike a r, n, i, ⟨hpa, hpr, hj⟩, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr (Or.inl List.mem_cons_self)
    rcases mem_word_cases flip hflip a (r.len n + 1) (s i) hpa x hx with h | h | h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    · exact Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h))))
    rcases List.mem_cons.1 h with rfl | h
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [hj, hflip]
      exact List.mem_cons_self
    rcases mem_word_cases flip hflip r n (s (a.last s (s i))) hpr x h with h | h | h | h
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    · exact Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h))))
    · exact Or.inr (Or.inr (Or.inr h))

/-- Every edge of the tree starts at the vertex of the first dart or at the far end of an
earlier edge, if the leaves are loops. -/
theorem near_eq_or_mem {α : Type*} (vert : ι → α) (flip : ι → ι)
    (hnext : ∀ x, vert (s x) = vert (flip x)) (hflip : ∀ x, flip (flip x) = x) :
    ∀ (T : TreeShape) (i : ι), T.Paired s flip i →
      (∀ x ∈ T.leaves s i, vert (flip x) = vert x) → ∀ (l₁ : List ι) (j : ι) (l₂ : List ι),
      T.spikes s i = l₁ ++ j :: l₂ → vert j = vert i ∨ vert j ∈ l₁.map fun x => vert (flip x)
  | nil, _, _, _, l₁, j, l₂, he => by simp [spikes] at he
  | leaf r, i, hp, hl, l₁, j, l₂, he => by
    rw [← hl i List.mem_cons_self, ← hnext]
    exact near_eq_or_mem vert flip hnext hflip r (s i) hp
      (fun x hx => hl x (List.mem_cons_of_mem _ hx)) l₁ j l₂ he
  | spike a r, i, ⟨hpa, hpr, hj⟩, hl, l₁, j, l₂, he => by
    change i :: (a.spikes s (s i) ++ r.spikes s (s (a.last s (s i)))) = _ at he
    cases l₁ with
    | nil =>
      rw [List.nil_append, List.cons.injEq] at he
      exact Or.inl (by rw [he.1])
    | cons c l₁ =>
      rw [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rw [List.map_cons]
      rcases List.append_eq_append_iff.1 he with ⟨m, hm, hm'⟩ | ⟨m, hm, hm'⟩
      · have h := near_eq_or_mem vert flip hnext hflip r (s (a.last s (s i))) hpr
          (fun x hx => hl x (List.mem_append_right _ hx)) m j l₂ hm'
        rw [hnext, hj, hflip] at h
        rcases h with h | h
        · exact Or.inl h
        · rw [hm, List.map_append]
          exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      · cases m with
        | nil =>
          rw [List.append_nil] at hm
          rw [List.nil_append] at hm'
          have h := near_eq_or_mem vert flip hnext hflip r (s (a.last s (s i))) hpr
            (fun x hx => hl x (List.mem_append_right _ hx)) [] j l₂ hm'.symm
          rw [hnext, hj, hflip] at h
          rcases h with h | h
          · exact Or.inl h
          · simp at h
        | cons c m =>
          rw [List.cons_append, List.cons.injEq] at hm'
          obtain ⟨rfl, -⟩ := hm'
          have h := near_eq_or_mem vert flip hnext hflip a (s i) hpa
            (fun x hx => hl x (List.mem_append_left _ hx)) l₁ j m hm
          rw [hnext] at h
          refine Or.inr ?_
          rcases h with h | h
          · rw [h]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (z : ι → Center C) {B : ι → C}
  {v : ∀ i, B i ⟶ (z i).1} {e : ∀ i j, B i ⊗ B j ⟶ 𝟙_ C}

/-- Invertible morphisms at the leaves and pairings at the edges give an invertible value. -/
theorem isIso_value : ∀ (T : TreeShape) (n : ℕ) (i : ι),
    (∀ x ∈ T.leaves s i, IsIso (v x)) → (∀ (flip : ι → ι), T.Paired s flip i →
      (∀ x ∈ T.spikes s i, IsIso (e x (flip x))) → ∀ {G : C}
        (g : listObj B (List.iterate s (T.last s i) n) ⟶ G), IsIso g →
        IsIso (T.value s z v e n i g))
  | nil, n, i, _, _, _, _, G, g, hg => by
    change listObj B (List.iterate s i n) ⟶ G at g
    change IsIso g at hg
    show IsIso (g ≫ (λ_ G).inv)
    infer_instance
  | leaf r, n, i, hv, flip, hp, he, G, g, hg => by
    change listObj B (List.iterate s (r.last s (s i)) n) ⟶ G at g
    change IsIso g at hg
    have h1 := hv i List.mem_cons_self
    have h2 : IsIso (r.value s z v e n (s i) g) :=
      isIso_value r n (s i) (fun x hx => hv x (List.mem_cons_of_mem _ hx)) flip hp he g hg
    show IsIso ((v i ⊗ₘ r.value s z v e n (s i) g) ≫ (α_ (z i).1 (r.block s z (s i)).1 G).inv)
    exact IsIso.comp_isIso' inferInstance inferInstance
  | spike a r, n, i, hv, flip, ⟨hpa, hpr, hj⟩, he, G, g, hg => by
    change listObj B (List.iterate s (r.last s (s (a.last s (s i)))) n) ⟶ G at g
    change IsIso g at hg
    have h1 : IsIso (r.value s z v e n (s (a.last s (s i))) g) :=
      isIso_value r n _ (fun x hx => hv x (List.mem_append_right _ hx)) flip hpr
        (fun x hx => he x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) g hg
    have h2 : IsIso (a.value s z v e (r.len n + 1) (s i)
        (B (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) g)) :=
      isIso_value a (r.len n + 1) (s i) (fun x hx => hv x (List.mem_append_left _ hx)) flip hpa
        (fun x hx => he x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) _
        (inferInstanceAs (IsIso (_ ◁ _)))
    have h3 : IsIso (e i (a.last s (s i))) := hj ▸ he i List.mem_cons_self
    have h4 : ∀ (b : Center C) {A A' : C} (p : A ⊗ A' ⟶ 𝟙_ C) [IsIso p] (W : C),
        IsIso (crossPair b p W) := fun b A A' p _ W => by
      unfold crossPair
      infer_instance
    show IsIso (B i ◁ _ ≫ crossPair (a.block s z (s i)) (e i (a.last s (s i))) _ ≫
      (α_ (a.block s z (s i)).1 _ G).inv)
    exact IsIso.comp_isIso' inferInstance
      (IsIso.comp_isIso' (h4 _ _ _) inferInstance)

end TreeShape

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An invertible morphism bent through a perfect pairing is invertible. -/
theorem isIso_mateThrough {A A' y yd : C} [ExactPairing y yd] [i : ExactPairing A' A]
    (ψ : y ⟶ A') [IsIso ψ] : IsIso (mateThrough (yd := yd) (ε_ A' A) ψ) := by
  let _ : HasRightDual A' := ⟨A⟩
  let _ : HasRightDual y := ⟨yd⟩
  have h : mateThrough (yd := yd) (ε_ A' A) ψ = (ψᘁ) := by
    dsimp only [mateThrough, rightAdjointMate]
    monoidal
  rw [h]
  exact ⟨(inv ψ)ᘁ, by rw [← comp_rightAdjointMate, IsIso.inv_hom_id, rightAdjointMate_id]; rfl,
    by rw [← comp_rightAdjointMate, IsIso.hom_inv_id, rightAdjointMate_id]; rfl⟩

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The pairing of two signed strands is perfect. -/
theorem exists_exactPairing_signedPairing : ∀ (b b' : Bool), b' = !b → ∀ (Z Z' : C), Z' = Z →
    ∀ e : signed b' Z' ⊗ signed b Z = signed (!b) Z ⊗ signed b Z,
      ∃ i : ExactPairing (signed b Z) (signed b' Z'),
        eqToHom e ≫ signedPairing b Z =
          @ExactPairing.evaluation _ _ _ (signed b Z) (signed b' Z') i := by
  intro b b' hb Z Z' hZ e
  subst hb hZ
  cases b
  · exact ⟨PivotalCategoryB.leftDualPairing _, Category.id_comp _⟩
  · exact ⟨HasRightDual.exact, Category.id_comp _⟩

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)

/-- The pairing of the two legs across an edge is perfect. -/
theorem exists_exactPairing_pairTo [Preadditive C] (X : E → C) (j : D) :
    ∃ i : ExactPairing (leg M o X (M.flip j)) (leg M o X j),
      pairTo o X j (M.flip j) =
        @ExactPairing.evaluation _ _ _ (leg M o X (M.flip j)) (leg M o X j) i := by
  have h := exists_exactPairing_signedPairing (o.1 (M.flip j)) (o.1 (M.flip (M.flip j)))
    (o.2 _) (X (M.edge (M.flip j))) (X (M.edge (M.flip (M.flip j))))
    (congrArg X (M.edge_flip_eq _))
  obtain ⟨i, hi⟩ := h (congrArg₂ (fun b Z => signed b Z ⊗ signed (o.1 (M.flip j))
    (X (M.edge (M.flip j)))) (o.2 _) (congrArg X (M.edge_flip_eq _)))
  have key : ∀ {j' : D}, j' = M.flip (M.flip j) →
      ∃ i : ExactPairing (leg M o X (M.flip j)) (leg M o X j'),
        pairTo o X j' (M.flip j) =
          @ExactPairing.evaluation _ _ _ (leg M o X (M.flip j)) (leg M o X j') i := by
    rintro _ rfl
    exact ⟨i, (pairTo_flip o X (M.flip j)).trans hi⟩
  exact key (M.flip_flip j).symm

end Mate

section Sphere

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}
  {Y : F → Option (Center C)} {f₀ : F} {T : TreeShape}

/-- The two ends of an edge of a tree sphere avoid the far end of every later edge. -/
theorem IsTreeSphere.vert_spike_ne (h : IsTreeSphere M base Y f₀ T) {l₁ : List D} {j : D}
    {l₂ : List D} (he : T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀) = l₁ ++ j :: l₂) :
    M.vert j ≠ M.vert (M.flip j) ∧
      ∀ x ∈ l₁, M.vert x ≠ M.vert (M.flip j) ∧ M.vert (M.flip x) ≠ M.vert (M.flip j) := by
  have hloop : ∀ x ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀),
      M.vert (M.flip x) = M.vert x := fun x hx => (h.vert_leaf hx).2.2.1
  have hnd := h.nodup_far
  rw [he, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hroot : M.vert (M.flip j) ≠ M.vert (base f₀) :=
    (h.far_iff _).1 (List.mem_map.2 ⟨j, he ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩)
  have hfar : ∀ x ∈ l₁, M.vert (M.flip x) ≠ M.vert (M.flip j) := fun x hx =>
    hnd.2.2 _ (List.mem_map.2 ⟨x, hx, rfl⟩) _ List.mem_cons_self
  have hne : ∀ (m₁ : List D) (x : D) (m₂ : List D), T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀) =
      m₁ ++ x :: m₂ → (∀ y ∈ m₁, y ∈ l₁) → M.vert x ≠ M.vert (M.flip j) := by
    intro m₁ x m₂ hx hsub hxe
    rcases T.near_eq_or_mem (⇑(M.rot⁻¹ * M.flip)) M.vert M.flip
        (fun y => (vert_flip_eq_vert_next M y).symm) M.flip_flip (base f₀) h.paired hloop
        m₁ x m₂ hx with hv | hv
    · exact hroot (hxe.symm.trans hv)
    · obtain ⟨y, hy, hy'⟩ := List.mem_map.1 hv
      exact hfar y (hsub y hy) (hy'.trans hxe)
  refine ⟨hne l₁ j l₂ he fun _ hy => hy, fun x hx => ⟨?_, hfar x hx⟩⟩
  obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hx
  exact hne m₁ x (m₂ ++ j :: l₂) (by rw [he]; simp) fun y hy => List.mem_append_left _ hy

/-- The ends of a tree edge differ. -/
theorem IsTreeSphere.vert_flip_spike_ne (h : IsTreeSphere M base Y f₀ T) {j : D}
    (hj : j ∈ T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀)) : M.vert j ≠ M.vert (M.flip j) := by
  obtain ⟨l₁, l₂, he⟩ := List.append_of_mem hj
  exact (h.vert_spike_ne he).1

/-- Every edge is a leaf or a tree edge. -/
theorem IsTreeSphere.mem_leaves_or_spikes (h : IsTreeSphere M base Y f₀ T) (e : E) :
    ∃ x, M.edge x = e ∧ (x ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀) ∨
      x ∈ T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀)) := by
  obtain ⟨x, rfl⟩ := M.edge_surjective e
  by_cases hx : M.face x = f₀
  · have hw := (mem_walk_base_iff M h.face_base f₀ x).2 hx
    rw [h.word_eq] at hw
    rcases T.mem_word_cases (⇑(M.rot⁻¹ * M.flip)) M.flip M.flip_flip 0 (base f₀) h.paired x hw
      with hc | hc | hc | hc
    · exact ⟨x, rfl, Or.inl hc⟩
    · exact ⟨x, rfl, Or.inr hc⟩
    · exact ⟨M.flip x, M.edge_flip_eq x, Or.inr hc⟩
    · exact absurd hc List.not_mem_nil
  · obtain ⟨i, hi, he⟩ := h.covered _ hx
    have hw := (mem_walk_base_iff M h.face_base (M.face x) x).2 rfl
    rw [← he, h.disc i hi, List.mem_singleton] at hw
    exact ⟨i, by rw [hw, M.edge_flip_eq], Or.inl hi⟩

/-- The edge of a leaf is neither a tree edge nor the edge of another leaf. -/
theorem IsTreeSphere.edge_leaf (h : IsTreeSphere M base Y f₀ T) {i : D}
    (hi : i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)) {x : D} (he : M.edge x = M.edge i) :
    (x ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀) → x = i) ∧
      x ∉ T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀) := by
  have hl := (h.vert_leaf hi).2.2.1
  rcases (M.edge_eq_iff x i).1 he with hx | hx
  · subst hx
    exact ⟨fun _ => rfl, fun hs => h.vert_flip_spike_ne hs hl.symm⟩
  · subst hx
    rw [M.flip_flip] at hl
    refine ⟨fun hx => ?_, fun hs => h.vert_flip_spike_ne hs hl⟩
    have hw := T.mem_word_of_mem_leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀) hx
    rw [← h.word_eq, mem_walk_base_iff M h.face_base] at hw
    exact absurd hw (M.flip_flip x ▸ h.face_flip_ne hi)

end Sphere

end ShortProofs.TuraevViroExtended
