/-
The cells and inner edges of a set of lifted triangles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Inner
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutDisc

/-!
# The cells of lifted triangles

A set of lifted triangles of a cut decomposition gives a set of cells of the decomposition below.
Two such triangles with two common corners lie on the two sides of one edge off the spine.

## Main definitions

* `IsCutRim.discCells`: the cells.
* `innerEdges`: the edges off the spine between cells of a set.

## Main results

* `IsCutRim.two_sides`: two triangles at a side.
* `IsCutRim.mem_innerEdges_of_vert`: all edges at the vertex closed by a notch are inner.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CombinatorialMapB DiscMoves
open scoped Classical

variable {D V E F Rm : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}

/-- The edges off the spine with both sides in cells of the set. -/
def innerEdges (M : CombinatorialMapB D V E F) (Γ : Set E) (S : Set F) : Set E :=
  {e | e ∉ Γ ∧ ∀ y, M.edge y = e → M.face y ∈ S}

theorem mem_innerEdges {S : Set F} {y : D} :
    M.edge y ∈ innerEdges M Γ S ↔ M.edge y ∉ Γ ∧ M.face y ∈ S ∧ M.face (M.flip y) ∈ S := by
  refine ⟨fun h => ⟨h.1, h.2 y rfl, h.2 _ (M.edge_flip_eq y)⟩, fun ⟨h, h1, h2⟩ =>
    ⟨h, fun z hz => ?_⟩⟩
  rcases (M.edge_eq_iff y z).1 hz.symm with e | e
  · rwa [e]
  · rwa [e]

theorem innerEdges_mono {S S' : Set F} (h : S ⊆ S') :
    innerEdges M Γ S ⊆ innerEdges M Γ S' :=
  fun _ he => ⟨he.1, fun y hy => h (he.2 y hy)⟩

namespace IsCutRim

variable {j : Rm → D} {ν : Perm Rm} (h : IsCutRim M A Γ j ν) [Finite Rm]

include h

/-- The cells under a set of lifted triangles. -/
def discCells (T : Finset (Finset (Quotient (Perm.SameCycle.setoid
    (h.cutFlip * (cutStep M A ν)⁻¹))))) : Set F :=
  {f | ∃ d, M.face d.1 = f ∧ h.cutTriangle d ∈ T}

theorem discCells_union (T₁ T₂) :
    h.discCells (T₁ ∪ T₂) = h.discCells T₁ ∪ h.discCells T₂ := by
  ext f
  simp only [discCells, Finset.mem_union, Set.mem_union, Set.mem_ofPred_eq, and_or_left, exists_or]

theorem discCells_subset_cells {T} {f : F} (hf : f ∈ h.discCells T) : f ∈ A := by
  obtain ⟨d, rfl, -⟩ := hf
  exact d.2

theorem discCells_mono {T T'} (hT : T ⊆ T') : h.discCells T ⊆ h.discCells T' :=
  fun _ ⟨d, e, hd⟩ => ⟨d, e, hT hd⟩

variable (hf : IsFullSpine M A Γ)

include hf

/-- Darts of one cell have one lifted triangle. -/
theorem cutTriangle_eq_of_face_eq {d d' : {d : D // M.face d ∈ A}}
    (e : M.face d.1 = M.face d'.1) : h.cutTriangle d = h.cutTriangle d' := by
  have hprev : ∀ (a b : {d : D // M.face d ∈ A}), b.1 = M.flip (M.rot a.1) →
      h.cutTriangle b = h.cutTriangle a := fun a b hb => by
    rw [← h.cutTriangle_prev hf a (hb ▸ b.2)]
    exact congrArg h.cutTriangle (Subtype.ext hb)
  rcases hf.eq_or_of_face_eq d.2 e with e' | e' | e'
  · exact congrArg h.cutTriangle (Subtype.ext e'.symm)
  · refine hprev d' d ?_
    rw [e', Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply, M.flip_flip]
  · exact (hprev d d' e').symm

theorem mem_discCells {T} {d : {d : D // M.face d ∈ A}} :
    M.face d.1 ∈ h.discCells T ↔ h.cutTriangle d ∈ T :=
  ⟨fun ⟨_, e, hd⟩ => h.cutTriangle_eq_of_face_eq hf e ▸ hd, fun hd => ⟨d, rfl, hd⟩⟩

theorem discCells_singleton (d : {d : D // M.face d ∈ A}) :
    h.discCells {h.cutTriangle d} = {M.face d.1} := by
  ext f
  refine ⟨fun ⟨d', e, hd'⟩ => ?_, fun hf' => ⟨d, hf'.symm, Finset.mem_singleton_self _⟩⟩
  rw [← e, Set.mem_singleton_iff]
  exact h.eq_of_cutTriangle_eq hf (Finset.mem_singleton.1 hd')

theorem disjoint_discCells {T₁ T₂} (hT : ∀ t ∈ T₁, t ∉ T₂) {f : F}
    (h₁ : f ∈ h.discCells T₁) : f ∉ h.discCells T₂ := by
  obtain ⟨d, rfl, hd⟩ := h₁
  exact fun h₂ => hT _ hd ((h.mem_discCells hf).1 h₂)

omit h hf [Finite Rm] in
/-- A triangle does not meet itself along a side. -/
theorem _root_.ShortProofs.TuraevViroExtended.IsFullSpine.face_flip_ne (hf : IsFullSpine M A Γ)
    {y : D} (hy : M.face y ∈ A) : M.face (M.flip y) ≠ M.face y := fun e => by
  rcases hf.eq_or_of_face_eq hy e.symm with e' | e' | e'
  · exact M.flip_ne y e'
  · rw [Perm.mul_apply] at e'
    refine hf.rot_ne (e.symm ▸ hy : M.face (M.flip y) ∈ A) ?_
    conv_lhs => rw [e']
    rw [Perm.inv_def, Equiv.apply_symm_apply]
  · exact hf.rot_ne hy (M.flip.injective e').symm

/-- The darts with the same ends. -/
theorem eq_or_flip_of_ends {x y : CutDart M A Rm}
    (e : s(h.cutMap.vert y, h.cutMap.vert (h.cutMap.flip y)) =
      s(h.cutMap.vert x, h.cutMap.vert (h.cutMap.flip x))) : y = x ∨ y = h.cutMap.flip x := by
  rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact Or.inl (h.eq_of_vert_eq hf e₁ (congrArg h.cutBelow e₂))
  · refine Or.inr (h.eq_of_vert_eq hf e₁ (congrArg h.cutBelow ?_))
    rw [h.cutMap.flip_flip]
    exact e₂

/-- A side of a lifted triangle is a dart of its cell. -/
theorem exists_side {d : {d : D // M.face d ∈ A}} {p q} (hp : p ∈ h.cutTriangle d)
    (hq : q ∈ h.cutTriangle d) (hpq : p ≠ q) :
    ∃ d', h.cutTriangle d' = h.cutTriangle d ∧
      s(h.cutMap.vert (.inl d'), h.cutMap.vert (h.cutMap.flip (.inl d'))) = s(p, q) := by
  obtain ⟨d₁, rfl, hd₁⟩ := h.exists_corner hf hp
  obtain ⟨hm, e⟩ := h.flip_rot_inl d₁
  rw [← hd₁] at hq
  simp only [cutTriangle, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨d₁, hd₁, rfl⟩
  · refine ⟨⟨_, hm⟩, (h.cutTriangle_prev hf d₁ hm).trans hd₁, ?_⟩
    rw [← e, h.cutMap.flip_flip, CombinatorialMapB.vert_rot_eq]
    exact Sym2.eq_swap

/-- The ends of a side of a lifted triangle lie over different vertices. -/
theorem cutBelow_ne {d : {d : D // M.face d ∈ A}} {p q} (hp : p ∈ h.cutTriangle d)
    (hq : q ∈ h.cutTriangle d) (hpq : p ≠ q) : h.cutBelow p ≠ h.cutBelow q := by
  obtain ⟨d', -, hd'⟩ := h.exists_side hf hp hq hpq
  rcases Sym2.eq_iff.1 hd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [h.cutBelow_end, cutBelow_vert]
  exacts [(hf.vert_flip_ne _).symm, hf.vert_flip_ne _]

/-- **Two lifted triangles with a common side lie on the two sides of an edge off the spine.** -/
theorem two_sides {d d' : {d : D // M.face d ∈ A}} (hne : h.cutTriangle d ≠ h.cutTriangle d')
    {p q} (hpq : p ≠ q) (hp : p ∈ h.cutTriangle d) (hq : q ∈ h.cutTriangle d)
    (hp' : p ∈ h.cutTriangle d') (hq' : q ∈ h.cutTriangle d') {z : CutDart M A Rm}
    (hz : s(h.cutMap.vert z, h.cutMap.vert (h.cutMap.flip z)) = s(p, q)) :
    ∃ y hy, z = .inl ⟨y, hy⟩ ∧ M.edge y ∉ Γ ∧
      (M.face y = M.face d.1 ∧ M.face (M.flip y) = M.face d'.1 ∨
        M.face y = M.face d'.1 ∧ M.face (M.flip y) = M.face d.1) := by
  obtain ⟨d₁, hd₁, he₁⟩ := h.exists_side hf hp hq hpq
  obtain ⟨d₂, hd₂, he₂⟩ := h.exists_side hf hp' hq' hpq
  have hflip : h.cutMap.flip (.inl d₁) = .inl d₂ := by
    refine ((h.eq_or_flip_of_ends hf (he₂.trans he₁.symm)).resolve_left fun e => hne ?_).symm
    rw [← hd₁, ← hd₂, Sum.inl.inj e]
  have hedge : M.edge d₁.1 ∉ Γ := fun e => by
    obtain ⟨b, hb⟩ := h.mem_range.2 ⟨d₁.2, e⟩
    exact Sum.inr_ne_inl ((h.cutFlip_inl_rim hb).symm.trans hflip)
  have hd₂' : d₂.1 = M.flip d₁.1 :=
    (congrArg Subtype.val (Sum.inl.inj ((h.cutFlip_inl_inner hedge).symm.trans hflip))).symm
  have hf₁ := h.eq_of_cutTriangle_eq hf hd₁
  have hf₂ := h.eq_of_cutTriangle_eq hf hd₂
  rcases h.eq_or_flip_of_ends hf (hz.trans he₁.symm) with rfl | rfl
  · exact ⟨d₁.1, d₁.2, rfl, hedge, Or.inl ⟨hf₁, by rw [← hd₂', hf₂]⟩⟩
  · refine ⟨d₂.1, d₂.2, hflip, ?_, Or.inr ⟨hf₂, ?_⟩⟩
    · rw [hd₂', M.edge_flip_eq]
      exact hedge
    · rw [hd₂', M.flip_flip, hf₁]

/-- An edge off the spine between lifted triangles gives a common side. -/
theorem exists_common_side {T₁ T₂} {y : D} (he : M.edge y ∉ Γ)
    (h₁ : M.face y ∈ h.discCells T₁) (h₂ : M.face (M.flip y) ∈ h.discCells T₂) :
    ∃ hy : M.face y ∈ A, ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, ∀ p q,
      s(h.cutMap.vert (.inl ⟨y, hy⟩), h.cutMap.vert (h.cutMap.flip (.inl ⟨y, hy⟩))) = s(p, q) →
      p ≠ q ∧ p ∈ t₁ ∧ q ∈ t₁ ∧ p ∈ t₂ ∧ q ∈ t₂ := by
  have hy := h.discCells_subset_cells h₁
  have hy' := h.discCells_subset_cells h₂
  have hz : h.cutMap.flip (.inl ⟨y, hy⟩) = .inl ⟨M.flip y, hy'⟩ := h.cutFlip_inl_inner he
  refine ⟨hy, _, (h.mem_discCells hf (d := ⟨y, hy⟩)).1 h₁, _,
    (h.mem_discCells hf (d := ⟨_, hy'⟩)).1 h₂, fun p q e => ?_⟩
  have hne := (h.vert_flip_ne_vert hf (.inl ⟨y, hy⟩)).symm
  have a₁ : ∀ d, h.cutMap.vert (.inl d) ∈ h.cutTriangle d ∧
      h.cutMap.vert (h.cutMap.flip (.inl d)) ∈ h.cutTriangle d := fun d => by
    simp [cutTriangle]
  obtain ⟨a, a'⟩ := a₁ ⟨y, hy⟩
  obtain ⟨b, b'⟩ := a₁ ⟨_, hy'⟩
  rw [← hz, h.cutMap.flip_flip] at b'
  rw [← hz] at b
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨hne, a, a', b', b⟩, ⟨hne.symm, a', a, b, b'⟩]

/-- **All edges at the vertex closed by a notch are inner.** -/
theorem mem_innerEdges_of_vert {a x b} {l T} (hd : Disc (a :: x :: b :: l) T)
    (hab : ∀ t ∈ T, a ∈ t → b ∉ t) (hT : insert {a, x, b} T ⊆ h.cutTriangles) {y : D}
    (hy : M.vert y = h.cutBelow x) :
    M.edge y ∈ innerEdges M Γ (h.discCells (insert {a, x, b} T)) ∧
      ∃ hyA, h.cutMap.vert (.inl ⟨y, hyA⟩) = x := by
  obtain ⟨d₀, hd₀⟩ := h.mem_cutTriangles.1 (hT (Finset.mem_insert_self _ _))
  have hxa : x ≠ a := fun e => by simpa [e] using (List.nodup_cons.1 hd.nodup).1
  have hside : ∀ w ∈ ({a, b} : Finset _), ∃ t ∈ T, x ∈ t ∧ w ∈ t := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · obtain ⟨t, ht, h1, h2⟩ := hd.exists_mem_side (p := (w, x))
        (by rw [sides_cons_cons]; exact List.mem_cons_self)
      exact ⟨t, ht, h2, h1⟩
    · obtain rfl := Finset.mem_singleton.1 hw
      obtain ⟨t, ht, h1, h2⟩ := hd.exists_mem_side (p := (x, w))
        (by simp [sides_cons_cons, pairs_cons_cons])
      exact ⟨t, ht, h1, h2⟩
  have hnew : ({a, x, b} : Finset _) ∉ T := fun e => hab _ e (by simp) (by simp)
  have step : ∀ d, h.cutMap.vert (.inl d) = x → h.cutTriangle d ∈ insert {a, x, b} T →
      M.edge (M.rot d.1) ∈ innerEdges M Γ (h.discCells (insert {a, x, b} T)) ∧
        ∃ hm, h.cutMap.vert (.inl ⟨M.rot d.1, hm⟩) = x ∧
          h.cutTriangle ⟨M.rot d.1, hm⟩ ∈ insert {a, x, b} T := by
    intro d hdx hdT
    have hzv : h.cutMap.vert (h.cutMap.rot (.inl d)) = x :=
      (CombinatorialMapB.vert_rot_eq _ _).trans hdx
    set w := h.cutMap.vert (h.cutMap.flip (h.cutMap.rot (.inl d)))
    have hwd : w ∈ h.cutTriangle d := by simp [cutTriangle, w]
    have hxd : x ∈ h.cutTriangle d := hdx ▸ Finset.mem_insert_self _ _
    have hxw : x ≠ w := fun e => h.vert_flip_ne_vert hf (h.cutMap.rot (.inl d)) (hzv.trans e).symm
    obtain ⟨t₁, ht₁, t₂, ht₂, hne, hm⟩ : ∃ t₁ ∈ insert {a, x, b} T, ∃ t₂ ∈ insert {a, x, b} T,
        t₁ ≠ t₂ ∧ (x ∈ t₁ ∧ w ∈ t₁) ∧ x ∈ t₂ ∧ w ∈ t₂ := by
      by_cases hw : w ∈ ({a, b} : Finset _)
      · obtain ⟨t, ht, ht'⟩ := hside w hw
        refine ⟨_, Finset.mem_insert_self _ _, t, Finset.mem_insert_of_mem ht,
          (ne_of_mem_of_not_mem ht hnew).symm, ?_, ht'⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        tauto
      · rcases Finset.mem_insert.1 hdT with e | hdT
        · rw [e] at hwd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwd hw
          rcases hwd with e' | e' | e'
          exacts [absurd (Or.inl e') hw, absurd e'.symm hxw, absurd (Or.inr e') hw]
        · obtain ⟨t', ht', hne, h'⟩ := hd.exists_other hdT hxd hwd hxw fun e => hw (by
            rcases eq_or_of_isSide_snd hd.nodup e with e | e <;> simp [e])
          exact ⟨_, Finset.mem_insert_of_mem hdT, t', Finset.mem_insert_of_mem ht', hne.symm,
            ⟨hxd, hwd⟩, h'⟩
    obtain ⟨d₁, rfl⟩ := h.mem_cutTriangles.1 (hT ht₁)
    obtain ⟨d₂, rfl⟩ := h.mem_cutTriangles.1 (hT ht₂)
    obtain ⟨y, hyA, hz, he, hfaces⟩ := h.two_sides hf hne hxw hm.1.1 hm.1.2 hm.2.1 hm.2.2
      (z := h.cutMap.rot (.inl d)) (by rw [hzv])
    have hproj := congrArg (cutProj M A j) hz
    rw [h.cutProj_rot_inl, cutProj_inl] at hproj
    subst hproj
    have hS₁ := (h.mem_discCells hf).2 ht₁
    have hS₂ := (h.mem_discCells hf).2 ht₂
    rcases hfaces with ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩
    · exact ⟨mem_innerEdges.2 ⟨he, f₁ ▸ hS₁, f₂ ▸ hS₂⟩, hyA, hz ▸ hzv,
        (h.mem_discCells hf).1 (show M.face (⟨_, hyA⟩ : {d : D // M.face d ∈ A}).1 ∈ _ from
          f₁ ▸ hS₁)⟩
    · exact ⟨mem_innerEdges.2 ⟨he, f₁ ▸ hS₂, f₂ ▸ hS₁⟩, hyA, hz ▸ hzv,
        (h.mem_discCells hf).1 (show M.face (⟨_, hyA⟩ : {d : D // M.face d ∈ A}).1 ∈ _ from
          f₁ ▸ hS₂)⟩
  obtain ⟨d, hdx, hdt⟩ := h.exists_corner hf (d := d₀) (q := x) (by rw [hd₀]; simp)
  have key : ∀ i, ∃ hm, h.cutMap.vert (.inl ⟨M.rot^[i] d.1, hm⟩) = x ∧
      h.cutTriangle ⟨M.rot^[i] d.1, hm⟩ ∈ insert {a, x, b} T := by
    intro i
    induction i with
    | zero => exact ⟨d.2, hdx, Finset.mem_insert.2 (Or.inl (hdt.trans hd₀))⟩
    | succ i ih =>
      obtain ⟨hm, e1, e2⟩ := ih
      obtain ⟨-, hm', e1', e2'⟩ := step _ e1 e2
      simp only [Function.iterate_succ_apply']
      exact ⟨hm', e1', e2'⟩
  have hvy : M.vert d.1 = M.vert y := by rw [hy, ← hdx, cutBelow_vert, cutProj_inl]
  obtain ⟨i, hi, -, hiy⟩ := ((M.vert_eq_iff d.1 y).1 hvy).exists_pow_eq''
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [← Perm.iterate_eq_pow, Function.iterate_succ_apply'] at hiy
  subst hiy
  obtain ⟨hm, e1, e2⟩ := key i
  obtain ⟨he, hm', e1', -⟩ := step _ e1 e2
  exact ⟨he, hm', e1'⟩

end IsCutRim

end ShortProofs.TuraevViroExtended
