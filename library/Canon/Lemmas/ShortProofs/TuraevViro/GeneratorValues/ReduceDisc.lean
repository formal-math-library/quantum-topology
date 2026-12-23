/-
Triangulated regions of a spine are merged into one cell each by forward moves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.DiscCells
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Reduction

/-!
# One cell for each region

The lifted triangles of a cut decomposition are split into triangulated discs, the regions.
Erasing the common side when two discs are glued, and the notch vertex with its two edges when a
notch is closed, carries the decomposition to one with one cell in each region and all edges on
the spine.

## Main results

* `IsCutRim.exists_mergeDisc`: one disc.
* `IsCutRim.exists_reduced`: all regions.
* `IsCutRim.exists_reduced_of_spine`: the spine of a sphere.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CombinatorialMapB DiscMoves
open scoped Classical

variable {D V E F Rm : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}

namespace IsCutRim

variable {j : Rm → D} {ν : Perm Rm} (h : IsCutRim M A Γ j ν) [Finite Rm]
  (hf : IsFullSpine M A Γ)

include h hf

/-- Darts with the same lifted ends lie on one edge. -/
theorem edge_eq_of_ends {y z : D} {hy : M.face y ∈ A} {hz : M.face z ∈ A}
    (e : s(h.cutMap.vert (.inl ⟨y, hy⟩), h.cutMap.vert (h.cutMap.flip (.inl ⟨y, hy⟩))) =
      s(h.cutMap.vert (.inl ⟨z, hz⟩), h.cutMap.vert (h.cutMap.flip (.inl ⟨z, hz⟩)))) :
    M.edge y = M.edge z := by
  rcases h.eq_or_flip_of_ends hf e with e | e
  · exact congrArg M.edge (congrArg Subtype.val (Sum.inl.inj e))
  · have e' := congrArg (cutProj M A j) e
    rw [show h.cutMap.flip = h.cutFlip from rfl, h.cutProj_cutFlip, cutProj_inl, cutProj_inl] at e'
    exact (congrArg M.edge e').trans (M.edge_flip_eq z)

/-- The dart from the vertex closed by a notch to a neighbour of it. -/
theorem exists_notch_dart {a x b w} {l T} (hd : Disc (a :: x :: b :: l) T)
    (hab : ∀ t ∈ T, a ∈ t → b ∉ t) (hT : T ⊆ h.cutTriangles) {d₀}
    (hd₀ : h.cutTriangle d₀ = {a, x, b}) (hxw : x ≠ w) (hw : w = a ∨ w = b) :
    ∃ y, ∃ hy : M.face y ∈ A, M.edge y ∉ Γ ∧ h.cutMap.vert (.inl ⟨y, hy⟩) = x ∧
      h.cutMap.vert (h.cutMap.flip (.inl ⟨y, hy⟩)) = w ∧
      (M.face y = M.face d₀.1 ∧ M.face (M.flip y) ∈ h.discCells T ∨
        M.face y ∈ h.discCells T ∧ M.face (M.flip y) = M.face d₀.1) := by
  obtain ⟨t, ht, hxt, hwt⟩ : ∃ t ∈ T, x ∈ t ∧ w ∈ t := by
    rcases hw with rfl | rfl
    · obtain ⟨t, ht, h1, h2⟩ := hd.exists_mem_side (p := (w, x))
        (by rw [sides_cons_cons]; exact List.mem_cons_self)
      exact ⟨t, ht, h2, h1⟩
    · obtain ⟨t, ht, h1, h2⟩ := hd.exists_mem_side (p := (x, w))
        (by simp [sides_cons_cons, pairs_cons_cons])
      exact ⟨t, ht, h1, h2⟩
  obtain ⟨d, rfl⟩ := h.mem_cutTriangles.1 (hT ht)
  obtain ⟨z, hzv, hzw⟩ : ∃ z, h.cutMap.vert z = x ∧ h.cutMap.vert (h.cutMap.flip z) = w := by
    obtain ⟨d', -, e⟩ := h.exists_side hf hxt hwt hxw
    rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    exacts [⟨_, e₁, e₂⟩, ⟨_, e₂, (congrArg _ (h.cutMap.flip_flip _)).trans e₁⟩]
  have hx₀ : x ∈ h.cutTriangle d₀ := by rw [hd₀]; simp
  have hw₀ : w ∈ h.cutTriangle d₀ := by rw [hd₀]; rcases hw with rfl | rfl <;> simp
  have hne : h.cutTriangle d₀ ≠ h.cutTriangle d := fun e => by
    rw [hd₀] at e
    exact hab _ (e ▸ ht) (Finset.mem_insert_self _ _) (by simp)
  obtain ⟨y, hy, rfl, he, hfaces⟩ := h.two_sides hf hne hxw hx₀ hw₀ hxt hwt (z := z)
    (by rw [hzv, hzw])
  have hdT := (h.mem_discCells hf).2 ht
  exact ⟨y, hy, he, hzv, hzw, hfaces.imp (fun ⟨e₁, e₂⟩ => ⟨e₁, e₂ ▸ hdT⟩)
    fun ⟨e₁, e₂⟩ => ⟨e₁ ▸ hdT, e₂⟩⟩

/-- The inner edges added by a notch are its two sides. -/
theorem edge_eq_of_mem_notch {a x b} {T} (hab : ∀ t ∈ T, a ∈ t → b ∉ t) {d₀}
    (hd₀ : h.cutTriangle d₀ = {a, x, b}) {p q : D} {hpA : M.face p ∈ A} {hqA : M.face q ∈ A}
    (hpx : h.cutMap.vert (.inl ⟨p, hpA⟩) = x)
    (hpa : h.cutMap.vert (h.cutMap.flip (.inl ⟨p, hpA⟩)) = a)
    (hqx : h.cutMap.vert (.inl ⟨q, hqA⟩) = x)
    (hqb : h.cutMap.vert (h.cutMap.flip (.inl ⟨q, hqA⟩)) = b) {y₀ : D}
    (hy : M.edge y₀ ∈ innerEdges M Γ (h.discCells T ∪ {M.face d₀.1}))
    (hy' : M.edge y₀ ∉ innerEdges M Γ (h.discCells T)) :
    M.edge y₀ = M.edge p ∨ M.edge y₀ = M.edge q := by
  obtain ⟨hΓ, h₁, h₂⟩ := mem_innerEdges.1 hy
  have key : ∀ y, M.edge y ∉ Γ → M.face y ∈ h.discCells T →
      M.face (M.flip y) = M.face d₀.1 → M.edge y = M.edge p ∨ M.edge y = M.edge q := by
    intro y he hyT hy₀
    obtain ⟨hyA, t, ht, t', ht', hm⟩ := h.exists_common_side hf (T₂ := {h.cutTriangle d₀}) he
      hyT (by rw [h.discCells_singleton hf]; exact hy₀)
    obtain rfl := Finset.mem_singleton.1 ht'
    obtain ⟨hne, h1, h2, h3, h4⟩ := hm _ _ rfl
    rw [hd₀, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h3 h4
    have hp : ∀ {u v}, h.cutMap.vert (.inl ⟨y, hyA⟩) = u →
        h.cutMap.vert (h.cutMap.flip (.inl ⟨y, hyA⟩)) = v → s(u, v) = s(x, a) →
        M.edge y = M.edge p := fun e₁ e₂ e =>
      h.edge_eq_of_ends hf (by rw [e₁, e₂, hpx, hpa]; exact e)
    have hq : ∀ {u v}, h.cutMap.vert (.inl ⟨y, hyA⟩) = u →
        h.cutMap.vert (h.cutMap.flip (.inl ⟨y, hyA⟩)) = v → s(u, v) = s(x, b) →
        M.edge y = M.edge q := fun e₁ e₂ e =>
      h.edge_eq_of_ends hf (by rw [e₁, e₂, hqx, hqb]; exact e)
    rcases h3 with e₁ | e₁ | e₁ <;> rcases h4 with e₂ | e₂ | e₂
    · exact absurd (e₁.trans e₂.symm) hne
    · exact Or.inl (hp e₁ e₂ Sym2.eq_swap)
    · exact absurd (e₂ ▸ h2) (hab t ht (e₁ ▸ h1))
    · exact Or.inl (hp e₁ e₂ rfl)
    · exact absurd (e₁.trans e₂.symm) hne
    · exact Or.inr (hq e₁ e₂ rfl)
    · exact absurd (e₁ ▸ h1) (hab t ht (e₂ ▸ h2))
    · exact Or.inr (hq e₁ e₂ Sym2.eq_swap)
    · exact absurd (e₁.trans e₂.symm) hne
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd (mem_innerEdges.2 ⟨hΓ, h₁, h₂⟩) hy'
  · exact key _ hΓ h₁ h₂
  · have := key (M.flip y₀) (by rwa [M.edge_flip_eq]) h₂ (by rw [M.flip_flip]; exact h₁)
    rwa [M.edge_flip_eq] at this
  · exact absurd (h₂.trans h₁.symm) (hf.face_flip_ne (h₁.symm ▸ d₀.2))

/-- A notch is closed by removing its vertex and its two edges. -/
theorem exists_mergeNotch {a x b} {l T} (hd : Disc (a :: x :: b :: l) T)
    (hab : ∀ t ∈ T, a ∈ t → b ∉ t) (hT : insert {a, x, b} T ⊆ h.cutTriangles)
    {X Y : Reduction M A Γ}
    (hkeep : ∀ y, M.edge y ∈ innerEdges M Γ (h.discCells (insert {a, x, b} T)) →
      y ∈ Set.range X.dartBelow)
    (hsep : ∀ f ∈ h.discCells (insert {a, x, b} T), ∀ g, X.cellMap f = X.cellMap g → g = f)
    (hYr : ∀ y, y ∈ Set.range Y.dartBelow ↔
      y ∈ Set.range X.dartBelow ∧ M.edge y ∉ innerEdges M Γ (h.discCells T))
    (hYc : ∀ f g, Y.cellMap f = Y.cellMap g ↔
      X.cellMap f = X.cellMap g ∨ f ∈ h.discCells T ∧ g ∈ h.discCells T) :
    ∃ Z : Reduction M A Γ,
      (∀ y, y ∈ Set.range Z.dartBelow ↔ y ∈ Set.range X.dartBelow ∧
        M.edge y ∉ innerEdges M Γ (h.discCells (insert {a, x, b} T))) ∧
      ∀ f g, Z.cellMap f = Z.cellMap g ↔ X.cellMap f = X.cellMap g ∨
        f ∈ h.discCells (insert {a, x, b} T) ∧ g ∈ h.discCells (insert {a, x, b} T) := by
  obtain ⟨d₀, hd₀⟩ := h.mem_cutTriangles.1 (hT (Finset.mem_insert_self _ _))
  have hins : h.discCells (insert {a, x, b} T) = h.discCells T ∪ {M.face d₀.1} := by
    rw [Finset.insert_eq, h.discCells_union, ← hd₀, h.discCells_singleton hf, Set.union_comm]
  have hall := fun {z} (hz : M.vert z = h.cutBelow x) =>
    (h.mem_innerEdges_of_vert hf hd hab hT hz).1
  rw [hins] at hkeep hsep hall ⊢
  have hf₀T : M.face d₀.1 ∉ h.discCells T := fun e => by
    have := (h.mem_discCells hf).1 e
    rw [hd₀] at this
    exact hab _ this (Finset.mem_insert_self _ _) (by simp)
  have hsub : h.discCells T ⊆ h.discCells T ∪ {M.face d₀.1} := Set.subset_union_left
  have hf₀ : M.face d₀.1 ∈ h.discCells T ∪ {M.face d₀.1} := Or.inr rfl
  have hc₁ : ∀ f₁ ∈ h.discCells T, ∀ f, Y.cellMap f = Y.cellMap f₁ ↔ f ∈ h.discCells T :=
    fun f₁ h₁ f => (hYc f f₁).trans
      ⟨fun e => e.elim (fun e => hsep f₁ (hsub h₁) f e.symm ▸ h₁) And.left,
        fun e => Or.inr ⟨e, h₁⟩⟩
  have hc₀ : ∀ f, Y.cellMap f = Y.cellMap (M.face d₀.1) ↔
      f ∈ ({M.face d₀.1} : Set F) := fun f => (hYc f _).trans
    ⟨fun e => e.elim (fun e => hsep _ hf₀ f e.symm) fun e => absurd e.2 hf₀T,
      fun e => Or.inl (congrArg _ e)⟩
  obtain ⟨hax, hxb, hnab⟩ : a ≠ x ∧ x ≠ b ∧ a ≠ b := by
    have hn := hd.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨hn.1.1, hn.2.1.1, hn.1.2.1⟩
  have hTc := (Finset.subset_insert _ _).trans hT
  obtain ⟨p, hpA, hpΓ, hpx, hpa, hpf⟩ :=
    h.exists_notch_dart hf hd hab hTc hd₀ hax.symm (Or.inl rfl)
  obtain ⟨q, hqA, hqΓ, hqx, hqb, hqf⟩ :=
    h.exists_notch_dart hf hd hab hTc hd₀ hxb (Or.inr rfl)
  have hmem : ∀ {y}, (M.face y = M.face d₀.1 ∧ M.face (M.flip y) ∈ h.discCells T ∨
      M.face y ∈ h.discCells T ∧ M.face (M.flip y) = M.face d₀.1) → M.edge y ∉ Γ →
      M.edge y ∈ innerEdges M Γ (h.discCells T ∪ {M.face d₀.1}) ∧
        M.edge y ∉ innerEdges M Γ (h.discCells T) := fun hy he => by
    rcases hy with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact ⟨mem_innerEdges.2 ⟨he, Or.inr e₁, hsub e₂⟩,
        fun hi => hf₀T (e₁ ▸ (mem_innerEdges.1 hi).2.1)⟩
    · exact ⟨mem_innerEdges.2 ⟨he, hsub e₁, Or.inr e₂⟩,
        fun hi => hf₀T (e₂ ▸ (mem_innerEdges.1 hi).2.2)⟩
  obtain ⟨hpS, hpT⟩ := hmem hpf hpΓ
  obtain ⟨hqS, hqT⟩ := hmem hqf hqΓ
  have hvp : M.vert p = h.cutBelow x := by rw [← hpx, cutBelow_vert, cutProj_inl]
  have hvq : M.vert q = h.cutBelow x := by rw [← hqx, cutBelow_vert, cutProj_inl]
  have hap : M.vert (M.flip p) = h.cutBelow a := by rw [← hpa, h.cutBelow_end, cutProj_inl]
  have hbq : M.vert (M.flip q) = h.cutBelow b := by rw [← hqb, h.cutBelow_end, cutProj_inl]
  have hcorner : ∀ {u v}, u = a ∨ u = x ∨ u = b → v = a ∨ v = x ∨ v = b → u ≠ v →
      h.cutBelow u ≠ h.cutBelow v := fun hu hv =>
    h.cutBelow_ne hf (d := d₀) (by simpa [hd₀] using hu) (by simpa [hd₀] using hv)
  have hab' : M.vert (M.flip p) ≠ M.vert (M.flip q) := by
    rw [hap, hbq]
    exact hcorner (Or.inl rfl) (Or.inr (Or.inr rfl)) hnab
  have honly : ∀ z ∈ Set.range Y.dartBelow, M.vert z = M.vert p → z = p ∨ z = q := by
    intro z hz hzv
    rcases h.edge_eq_of_mem_notch hf hab hd₀ hpx hpa hqx hqb (hall (hzv.trans hvp))
      ((hYr z).1 hz).2 with e | e <;> rcases (M.edge_eq_iff _ _).1 e.symm with e' | e'
    · exact Or.inl e'
    · exact absurd (hap.symm.trans ((congrArg M.vert e').symm.trans (hzv.trans hvp)))
        (hcorner (Or.inl rfl) (Or.inr (Or.inl rfl)) hax)
    · exact Or.inr e'
    · exact absurd (hbq.symm.trans ((congrArg M.vert e').symm.trans (hzv.trans hvp)))
        (hcorner (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hxb.symm)
  obtain ⟨Z, hZr, hZc⟩ := Y.exists_removeVertex (p := p) (q := q)
    ((hYr p).2 ⟨hkeep p hpS, hpT⟩) ((hYr q).2 ⟨hkeep q hqS, hqT⟩)
    (fun e => hab' (by rw [e])) (hvp.trans hvq.symm) honly hpΓ hqΓ
    (hf.vert_flip_ne p) hab'
    (fun e => by
      rcases hpf with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · rw [e₁, hc₀] at e
        exact hf₀T (Set.mem_singleton_iff.1 e ▸ e₂)
      · rw [e₂] at e
        exact hf₀T ((hc₁ _ e₁ _).1 e))
    hpA (h.face_mem _ (by rwa [M.edge_flip_eq])) hqA
  refine ⟨Z, fun y => ?_, fun f g => ?_⟩
  · rw [hZr, hYr]
    exact ⟨fun ⟨⟨hy, hyT⟩, hnp, hnq⟩ =>
        ⟨hy, fun e => (h.edge_eq_of_mem_notch hf hab hd₀ hpx hpa hqx hqb e hyT).elim hnp hnq⟩,
      fun ⟨hy, hyS⟩ => ⟨⟨hy, fun e => hyS (innerEdges_mono hsub e)⟩,
        fun e => hyS (e ▸ hpS), fun e => hyS (e ▸ hqS)⟩⟩
  · rcases hpf with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [merge_classes_iff (hc₁ _ e₂) (by rw [e₁]; exact hc₀) hZc f g, hYc, or_assoc]
      exact or_congr_right (or_iff_right_of_imp (And.imp (@hsub _) (@hsub _)))
    · rw [merge_classes_iff (by rw [e₂]; exact hc₀) (hc₁ _ e₁) hZc f g, hYc, or_assoc,
        Set.union_comm {M.face d₀.1}]
      exact or_congr_right (or_iff_right_of_imp (And.imp (@hsub _) (@hsub _)))

/-- The dart between two glued discs. -/
theorem exists_glue_dart {u v} {T₁ T₂} (hne : ∀ t ∈ T₁, t ∉ T₂) (huv : u ≠ v) {d₁ d₂}
    (ht₁ : h.cutTriangle d₁ ∈ T₁) (hu₁ : u ∈ h.cutTriangle d₁) (hv₁ : v ∈ h.cutTriangle d₁)
    (ht₂ : h.cutTriangle d₂ ∈ T₂) (hu₂ : u ∈ h.cutTriangle d₂) (hv₂ : v ∈ h.cutTriangle d₂) :
    ∃ y, ∃ hy : M.face y ∈ A, M.edge y ∉ Γ ∧
      M.face y ∈ h.discCells T₁ ∧ M.face (M.flip y) ∈ h.discCells T₂ ∧
      s(h.cutMap.vert (.inl ⟨y, hy⟩), h.cutMap.vert (h.cutMap.flip (.inl ⟨y, hy⟩))) = s(u, v) := by
  obtain ⟨d', -, hs⟩ := h.exists_side hf hu₁ hv₁ huv
  obtain ⟨y, hy, hz, he, hfs⟩ := h.two_sides hf (d := d₁) (d' := d₂)
    (fun e => hne _ ht₁ (e ▸ ht₂)) huv hu₁ hv₁ hu₂ hv₂ hs
  have hS₁ := (h.mem_discCells hf).2 ht₁
  have hS₂ := (h.mem_discCells hf).2 ht₂
  rw [hz] at hs
  rcases hfs with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact ⟨y, hy, he, e₁ ▸ hS₁, e₂ ▸ hS₂, hs⟩
  · refine ⟨M.flip y, h.discCells_subset_cells (e₂ ▸ hS₁), by rwa [M.edge_flip_eq],
      e₂ ▸ hS₁, by rw [M.flip_flip]; exact e₁ ▸ hS₂, ?_⟩
    have hflip : h.cutMap.flip (.inl ⟨y, hy⟩) =
        .inl ⟨M.flip y, h.discCells_subset_cells (e₂ ▸ hS₁)⟩ := h.cutFlip_inl_inner he
    rw [← hflip, h.cutMap.flip_flip, Sym2.eq_swap]
    exact hs

/-- The inner edge added by gluing is the common side. -/
theorem edge_eq_of_mem_glue {u v} {T₁ T₂}
    (hmeet : ∀ t₁ ∈ T₁, ∀ t₂ ∈ T₂, ∀ p, p ∈ t₁ → p ∈ t₂ → p = u ∨ p = v)
    {y : D} {hyA : M.face y ∈ A}
    (hyuv : s(h.cutMap.vert (.inl ⟨y, hyA⟩), h.cutMap.vert (h.cutMap.flip (.inl ⟨y, hyA⟩))) =
      s(u, v)) {z₀ : D}
    (hz : M.edge z₀ ∈ innerEdges M Γ (h.discCells T₁ ∪ h.discCells T₂))
    (hz₁ : M.edge z₀ ∉ innerEdges M Γ (h.discCells T₁))
    (hz₂ : M.edge z₀ ∉ innerEdges M Γ (h.discCells T₂)) : M.edge z₀ = M.edge y := by
  have key : ∀ z, M.edge z ∉ Γ → M.face z ∈ h.discCells T₁ →
      M.face (M.flip z) ∈ h.discCells T₂ → M.edge z = M.edge y := by
    intro z he e₁ e₂
    obtain ⟨hzA, t, ht, t', ht', hm⟩ := h.exists_common_side hf he e₁ e₂
    obtain ⟨hne, g₁, g₂, g₃, g₄⟩ := hm _ _ rfl
    refine h.edge_eq_of_ends hf (Eq.trans ?_ hyuv.symm) (hy := hzA)
    rcases hmeet t ht t' ht' _ g₁ g₃ with a | a <;> rcases hmeet t ht t' ht' _ g₂ g₄ with c | c
    exacts [absurd (a.trans c.symm) hne, by rw [a, c], by rw [a, c, Sym2.eq_swap],
      absurd (a.trans c.symm) hne]
  obtain ⟨hΓ, e₁, e₂⟩ := mem_innerEdges.1 hz
  rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
  · exact absurd (mem_innerEdges.2 ⟨hΓ, e₁, e₂⟩) hz₁
  · exact key _ hΓ e₁ e₂
  · have := key (M.flip z₀) (by rwa [M.edge_flip_eq]) e₂ (by rwa [M.flip_flip])
    rwa [M.edge_flip_eq] at this
  · exact absurd (mem_innerEdges.2 ⟨hΓ, e₁, e₂⟩) hz₂

/-- **A triangulated disc becomes one cell.** -/
theorem exists_mergeDisc {w T} (hd : Disc w T) (hT : T ⊆ h.cutTriangles) :
    ∀ X : Reduction M A Γ,
      (∀ y, M.edge y ∈ innerEdges M Γ (h.discCells T) → y ∈ Set.range X.dartBelow) →
      (∀ f ∈ h.discCells T, ∀ g, X.cellMap f = X.cellMap g → g = f) →
      ∃ Y : Reduction M A Γ,
        (∀ y, y ∈ Set.range Y.dartBelow ↔
          y ∈ Set.range X.dartBelow ∧ M.edge y ∉ innerEdges M Γ (h.discCells T)) ∧
        ∀ f g, Y.cellMap f = Y.cellMap g ↔
          X.cellMap f = X.cellMap g ∨ f ∈ h.discCells T ∧ g ∈ h.discCells T := by
  induction hd with
  | @triangle a b c _ =>
    obtain ⟨d, hd⟩ := h.mem_cutTriangles.1 (hT (Finset.mem_singleton_self _))
    rw [← hd, h.discCells_singleton hf]
    refine fun X _ _ => ⟨X, fun y => ⟨fun hy => ⟨hy, fun hy' => ?_⟩, And.left⟩, fun f g => ?_⟩
    · obtain ⟨-, h1, h2⟩ := mem_innerEdges.1 hy'
      exact hf.face_flip_ne ((Set.mem_singleton_iff.1 h1).symm ▸ d.2) (h2.trans h1.symm)
    · exact ⟨Or.inl, fun e => e.elim id fun ⟨e₁, e₂⟩ => congrArg X.cellMap (e₁.trans e₂.symm)⟩
  | @notch a x b l T hd hl hab ih =>
    intro X hkeep hsep
    have hsub := h.discCells_mono (Finset.subset_insert {a, x, b} T)
    obtain ⟨Y, hYr, hYc⟩ := ih ((Finset.subset_insert _ _).trans hT) X
      (fun y hy => hkeep y (innerEdges_mono hsub hy)) fun f hf' => hsep f (hsub hf')
    exact h.exists_mergeNotch hf hd hab hT hkeep hsep hYr hYc
  | @glue u v l₁ l₂ T₁ T₂ h₁ h₂ hmeet ih₁ ih₂ =>
    intro X hkeep hsep
    rw [h.discCells_union] at hkeep hsep ⊢
    obtain ⟨hT₁, hT₂⟩ := Finset.union_subset_iff.1 hT
    have hdisj : ∀ {f}, f ∈ h.discCells T₁ → f ∉ h.discCells T₂ := fun hf' =>
      h.disjoint_discCells hf (fun t ht => h₁.notMem_of_meet hmeet ht) hf'
    obtain ⟨Y₁, hr₁, hc₁⟩ := ih₁ hT₁ X
      (fun y hy => hkeep y (innerEdges_mono Set.subset_union_left hy))
      fun f hf' => hsep f (Or.inl hf')
    obtain ⟨Y, hr, hc⟩ := ih₂ hT₂ Y₁
      (fun y hy => (hr₁ y).2 ⟨hkeep y (innerEdges_mono Set.subset_union_right hy), fun e =>
        hdisj (mem_innerEdges.1 e).2.1 (mem_innerEdges.1 hy).2.1⟩)
      fun f hf' g e => ((hc₁ f g).1 e).elim (hsep f (Or.inr hf') g) fun e =>
        absurd hf' (hdisj e.1)
    have huv : u ≠ v := fun e => by simpa [e] using (List.nodup_cons.1 h₁.nodup).1
    obtain ⟨t₁, ht₁, hu₁, hv₁⟩ := h₁.exists_mem_side (p := (u, v))
      (by rw [sides_cons_cons]; exact List.mem_cons_self)
    obtain ⟨t₂, ht₂, hv₂, hu₂⟩ := h₂.exists_mem_side (p := (v, u))
      (by rw [sides_cons_cons]; exact List.mem_cons_self)
    obtain ⟨d₁, rfl⟩ := h.mem_cutTriangles.1 (hT₁ ht₁)
    obtain ⟨d₂, rfl⟩ := h.mem_cutTriangles.1 (hT₂ ht₂)
    obtain ⟨y, hyA, hyΓ, hy₁, hy₂, hyuv⟩ := h.exists_glue_dart hf
      (fun t ht => h₁.notMem_of_meet hmeet ht) huv ht₁ hu₁ hv₁ ht₂ hu₂ hv₂
    have hS₁ : ∀ f, Y.cellMap f = Y.cellMap (M.face y) ↔ f ∈ h.discCells T₁ := fun f => by
      rw [hc, hc₁]
      refine ⟨fun e => ?_, fun e => Or.inl (Or.inr ⟨e, hy₁⟩)⟩
      rcases e with (e | e) | e
      exacts [hsep _ (Or.inl hy₁) f e.symm ▸ hy₁, e.1, absurd e.2 (hdisj hy₁)]
    have hS₂ : ∀ f, Y.cellMap f = Y.cellMap (M.face (M.flip y)) ↔ f ∈ h.discCells T₂ := fun f => by
      rw [hc, hc₁]
      refine ⟨fun e => ?_, fun e => Or.inr ⟨e, hy₂⟩⟩
      rcases e with (e | e) | e
      exacts [hsep _ (Or.inr hy₂) f e.symm ▸ hy₂, absurd hy₂ (hdisj e.2), e.1]
    have hin : M.edge y ∈ innerEdges M Γ (h.discCells T₁ ∪ h.discCells T₂) :=
      mem_innerEdges.2 ⟨hyΓ, Or.inl hy₁, Or.inr hy₂⟩
    obtain ⟨Z, hZr, hZc⟩ := Y.exists_removeEdge (y := y)
      ((hr y).2 ⟨(hr₁ y).2 ⟨hkeep y hin, fun e => hdisj (mem_innerEdges.1 e).2.2 hy₂⟩,
        fun e => hdisj hy₁ (mem_innerEdges.1 e).2.1⟩)
      hyΓ (hf.vert_flip_ne y).symm (fun e => hdisj ((hS₁ _).1 e.symm) hy₂) hyA
      (h.discCells_subset_cells hy₂)
    refine ⟨Z, fun z => ?_, fun f g => ?_⟩
    · rw [hZr, hr, hr₁]
      exact ⟨fun ⟨⟨⟨hz, hz₁⟩, hz₂⟩, hne⟩ =>
          ⟨hz, fun e => hne (h.edge_eq_of_mem_glue hf hmeet hyuv e hz₁ hz₂)⟩,
        fun ⟨hz, hzS⟩ => ⟨⟨⟨hz, fun e => hzS (innerEdges_mono Set.subset_union_left e)⟩,
          fun e => hzS (innerEdges_mono Set.subset_union_right e)⟩, fun e => hzS (e ▸ hin)⟩⟩
    · rw [merge_classes_iff hS₁ hS₂ hZc f g, hc, hc₁, or_assoc, or_assoc]
      exact or_congr_right ⟨fun e => e.elim (And.imp Or.inl Or.inl) fun e =>
        e.elim (And.imp Or.inr Or.inr) id, fun e => Or.inr (Or.inr e)⟩
  | rotate hd ih => exact ih hT

omit h hf [Finite Rm] in
/-- The decomposition itself. -/
theorem _root_.ShortProofs.TuraevViroExtended.Reduction.exists_identity : ∃ X : Reduction M A Γ,
    (∀ y, y ∈ Set.range X.dartBelow) ∧ ∀ f g, X.cellMap f = X.cellMap g ↔ f = g :=
  ⟨⟨D, V, E, F, M, id, id, A, Γ, .refl, fun _ => rfl⟩, fun y => ⟨y, rfl⟩, fun _ _ => Iff.rfl⟩

/-- **Every region becomes one cell and every edge off the spine is removed.** -/
theorem exists_reduced {I : Type*} [Finite I]
    {w : I → List (Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹)))}
    {T : I → Finset (Finset (Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹))))}
    (hd : ∀ i : I, Disc (w i) (T i))
    (hT : ∀ i, T i ⊆ h.cutTriangles) (hdisj : ∀ i i', ∀ t ∈ T i, t ∈ T i' → i = i')
    (hcover : ∀ t ∈ h.cutTriangles, ∃ i, t ∈ T i)
    (hrim : ∀ i z, IsSide (w i) (h.cutMap.vert z) (h.cutMap.vert (h.cutMap.flip z)) →
      M.edge (cutProj M A j z) ∈ Γ) :
    ∃ X : Reduction M A Γ, (∀ e, e ∈ X.spine) ∧
      (∀ y, y ∈ Set.range X.dartBelow ↔ M.edge y ∈ Γ) ∧
      ∀ f g, X.cellMap f = X.cellMap g ↔
        f = g ∨ ∃ i, f ∈ h.discCells (T i) ∧ g ∈ h.discCells (T i) := by
  have := Fintype.ofFinite I
  have key : ∀ J : Finset I, ∃ X : Reduction M A Γ,
      (∀ y, y ∈ Set.range X.dartBelow ↔
        ∀ i ∈ J, M.edge y ∉ innerEdges M Γ (h.discCells (T i))) ∧
      ∀ f g, X.cellMap f = X.cellMap g ↔
        f = g ∨ ∃ i ∈ J, f ∈ h.discCells (T i) ∧ g ∈ h.discCells (T i) := by
    intro J
    induction J using Finset.induction with
    | empty =>
      obtain ⟨X, h₁, h₂⟩ := Reduction.exists_identity (M := M) (A := A) (Γ := Γ)
      exact ⟨X, fun y => ⟨fun _ i hi => absurd hi (Finset.notMem_empty i), fun _ => h₁ y⟩,
        fun f g => (h₂ f g).trans ⟨Or.inl, fun e => e.elim id fun ⟨i, hi, _⟩ =>
          absurd hi (Finset.notMem_empty i)⟩⟩
    | @insert i J hi ih =>
      obtain ⟨X, hr, hc⟩ := ih
      have hdis : ∀ i' ∈ J, ∀ f ∈ h.discCells (T i), f ∉ h.discCells (T i') := fun i' hi' f hf' =>
        h.disjoint_discCells hf (fun t ht ht' => hi (hdisj i i' t ht ht' ▸ hi')) hf'
      obtain ⟨Y, hYr, hYc⟩ := h.exists_mergeDisc hf (hd i) (hT i) X
        (fun y hy => (hr y).2 fun i' hi' e =>
          hdis i' hi' _ (mem_innerEdges.1 hy).2.1 (mem_innerEdges.1 e).2.1)
        fun f hf' g e => ((hc f g).1 e).elim Eq.symm fun ⟨i', hi', e₁, _⟩ =>
          absurd e₁ (hdis i' hi' f hf')
      refine ⟨Y, fun y => ?_, fun f g => ?_⟩
      · rw [hYr, hr, Finset.forall_mem_insert]
        exact and_comm
      · rw [hYc, hc, Finset.exists_mem_insert, or_assoc]
        exact or_congr_right or_comm
  obtain ⟨X, hr, hc⟩ := key Finset.univ
  have hr' : ∀ y, y ∈ Set.range X.dartBelow ↔ M.edge y ∈ Γ := fun y => by
    rw [hr]
    refine ⟨fun hy => ?_, fun hy i _ e => e.1 hy⟩
    by_contra hΓ
    set d : {d : D // M.face d ∈ A} := ⟨y, h.face_mem y hΓ⟩
    obtain ⟨i, hi⟩ := hcover _ (h.mem_cutTriangles.2 ⟨d, rfl⟩)
    have hne := (h.vert_flip_ne_vert hf (.inl d)).symm
    have hp : h.cutMap.vert (.inl d) ∈ h.cutTriangle d := by simp [cutTriangle]
    have hq : h.cutMap.vert (h.cutMap.flip (.inl d)) ∈ h.cutTriangle d := by simp [cutTriangle]
    obtain ⟨t, ht, htd, hpt, hqt⟩ := (hd i).exists_other hi hp hq hne fun e => hΓ (hrim i _ e)
    obtain ⟨d', rfl⟩ := h.mem_cutTriangles.1 (hT i ht)
    obtain ⟨y', hy', hz, -, hfs⟩ :=
      h.two_sides hf htd.symm hne hp hq hpt hqt (z := .inl d) rfl
    obtain rfl : y = y' := congrArg Subtype.val (Sum.inl.inj hz)
    refine hy i (Finset.mem_univ i) (mem_innerEdges.2 ⟨hΓ, (h.mem_discCells hf (d := d)).2 hi, ?_⟩)
    rcases hfs with ⟨-, e⟩ | ⟨e, -⟩
    · exact e ▸ (h.mem_discCells hf).2 ht
    · exact absurd (h.cutTriangle_eq_of_face_eq hf (d := d) (d' := d') e) htd.symm
  refine ⟨X, fun e => ?_, hr', fun f g => by simpa using hc f g⟩
  let := X.finite
  obtain ⟨x, rfl⟩ := X.map.edge_surjective e
  exact (X.reduces.mem_spine x).2 ((hr' _).1 ⟨x, rfl⟩)

/-- **The inside of the spine of a sphere becomes one cell.** -/
theorem exists_reduced_of_spine (hs : IsSphereSpine M A Γ) :
    ∃ X : Reduction M A Γ, (∀ e, e ∈ X.spine) ∧ X.cells.Subsingleton ∧
      (∀ y, y ∈ Set.range X.dartBelow ↔ M.edge y ∈ Γ) ∧
      ∀ f g, f ∉ A → X.cellMap f = X.cellMap g → g = f := by
  obtain ⟨b₀⟩ := h.nonempty_of_spine hs
  obtain ⟨X, h₁, h₂, h₃⟩ := h.exists_reduced hf (I := Unit)
    (fun _ => h.disc_cut hf hs b₀) (fun _ => subset_rfl) (fun _ _ _ _ _ => rfl)
    (fun t ht => ⟨(), ht⟩) fun _ z hz => by
      have key : ∀ (z : CutDart M A Rm) b,
          s(h.cutMap.vert z, h.cutMap.vert (h.cutMap.flip z)) =
            s(h.cutMap.vert (.inr b), h.cutMap.vert (h.cutMap.flip (.inr b))) →
          M.edge (cutProj M A j z) ∈ Γ := fun z b e => by
        have hb : M.edge (cutProj M A j (.inr b)) ∈ Γ := by
          rw [cutProj_inr, M.edge_flip_eq]
          exact h.edge_rim b
        rcases h.eq_or_flip_of_ends hf e with rfl | rfl
        · exact hb
        · rw [show h.cutMap.flip = h.cutFlip from rfl, h.cutProj_cutFlip, M.edge_flip_eq]
          exact hb
      have hend : ∀ b, h.cutMap.vert (h.cutMap.flip (.inr b)) = h.cutMap.vert (.inr (ν b)) :=
        fun b => (congrArg h.cutMap.vert (h.cutFlip_inr b)).trans (h.vert_inl_rim b)
      rcases hz with hz | hz <;> obtain ⟨b, hb⟩ := (h.mem_sides_cutRimList hs).1 hz <;>
        rw [Prod.mk.injEq] at hb
      · exact key z b (by rw [hb.1, hb.2, hend, Sym2.eq_swap])
      · exact key z b (by rw [hb.1, hb.2, hend])
  refine ⟨X, h₁, fun c hc c' hc' => ?_, h₂, fun f g hfA e => ?_⟩
  · let := X.finite
    obtain ⟨f, rfl⟩ := X.reduces.face_surjective c
    obtain ⟨g, rfl⟩ := X.reduces.face_surjective c'
    have hS : ∀ f ∈ A, f ∈ h.discCells h.cutTriangles := fun f hfA => by
      obtain ⟨d, rfl⟩ := M.face_surjective f
      exact (h.mem_discCells hf (d := ⟨d, hfA⟩)).2 (h.mem_cutTriangles.2 ⟨_, rfl⟩)
    exact (h₃ f g).2 (Or.inr ⟨(), hS f ((X.reduces.mem_cells f).1 hc),
      hS g ((X.reduces.mem_cells g).1 hc')⟩)
  · rcases (h₃ f g).1 e with e | ⟨i, e', -⟩
    exacts [e.symm, absurd (h.discCells_subset_cells e') hfA]

end IsCutRim

end ShortProofs.TuraevViroExtended
