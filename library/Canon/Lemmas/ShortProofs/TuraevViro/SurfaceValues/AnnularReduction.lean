/-
Annular maps reduced to two loops joined by an edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.AnnularMoves

/-!
# The values of annular maps

In an annular map the edges between two ordinary 2-cells are erased; then a vertex of valency one
is removed by an edge across the 2-cell, the erasure of a vertex and the erasure of an edge, and
the vertices of valency two off the discs are erased.  One cut remains, whose ends are slid to
the first corners of the discs.  So the fixed coloured graphs of every annular map are naturally
those of two loops joined by an edge.

## Main results

* `ShortProofs.TuraevViroExtended.IsAnnularMap.hasTreeSphereNets`: the reduction.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {fa fb f₀ : F} {base : F → D}

/-- First sides with given sides in two 2-cells. -/
theorem exists_firstSides (M : CombinatorialMapB D V E F) {f g : F} (hne : f ≠ g) {x y : D}
    (hx : M.face x = f) (hy : M.face y = g) :
    ∃ base : F → D, (∀ f, M.face (base f) = f) ∧ base f = x ∧ base g = y := by
  classical
  refine ⟨Function.update (Function.update (Function.surjInv M.face_surjective) f x) g y,
    fun f' => ?_, ?_, Function.update_self ..⟩
  · by_cases h₂ : f' = g
    · rw [h₂, Function.update_self, hy]
    · rw [Function.update_of_ne h₂]
      by_cases h₁ : f' = f
      · rw [h₁, Function.update_self, hx]
      · rw [Function.update_of_ne h₁, Function.surjInv_eq M.face_surjective]
  · rw [Function.update_of_ne hne, Function.update_self]

namespace IsAnnularMap

/-- A vertex that starts a side of a disc has at least two darts. -/
theorem rot_ne_of_disc (h : IsAnnularMap M fa fb) {z w : D} (hv : M.vert w = M.vert z)
    (hw : M.face w = fa ∨ M.face w = fb) : M.rot z ≠ z := fun e => by
  obtain rfl := ((M.vert_eq_iff z w).1 hv.symm).eq_of_left e
  obtain ⟨k₁, k₂⟩ := h.face_rot hw
  rw [e] at k₁ k₂
  exact hw.elim k₁ k₂

/-- When all vertices are on the discs there is a cut from `fa` to `fb`. -/
theorem exists_cut (h : IsAnnularMap M fa fb) (hF : ∀ f, f = f₀ ∨ f = fa ∨ f = fb)
    (hall : ∀ z, ∃ w, M.vert w = M.vert z ∧ (M.face w = fa ∨ M.face w = fb)) :
    ∃ c, M.face c = f₀ ∧ M.face (M.flip c) = f₀ ∧
      (∃ w, M.vert w = M.vert c ∧ M.face w = fa) ∧
      ∃ w, M.vert w = M.vert (M.flip c) ∧ M.face w = fb := by
  obtain ⟨ca, cb, a₁, a₂, -, -, hwa, hwb, huniq, -⟩ := h.exists_cuts hF fun z => by
    obtain ⟨w, hw, hwd⟩ := hall z
    exact h.rot_ne_of_disc hw hwd
  refine ⟨ca, a₁, a₂, hwa, ?_⟩
  obtain ⟨w, hw, hwd⟩ := hall (M.flip ca)
  rcases huniq _ w hw hwd a₂ (by rw [M.flip_flip]; exact a₁) with e | e
  · exact absurd e (M.flip_ne ca)
  · rw [e]
    exact hwb

/-- When all vertices are on the discs there is only one cut. -/
theorem eq_or_eq_flip (h : IsAnnularMap M fa fb) (hF : ∀ f, f = f₀ ∨ f = fa ∨ f = fb)
    (hall : ∀ z, ∃ w, M.vert w = M.vert z ∧ (M.face w = fa ∨ M.face w = fb)) {c : D}
    (hc : M.face c = f₀) (hc' : M.face (M.flip c) = f₀) {z : D} (hz : M.face z = f₀)
    (hz' : M.face (M.flip z) = f₀) : z = c ∨ z = M.flip c := by
  obtain ⟨ca, cb, -, -, -, -, -, -, huniq, -⟩ := h.exists_cuts hF fun z => by
    obtain ⟨w, hw, hwd⟩ := hall z
    exact h.rot_ne_of_disc hw hwd
  have key : ∀ x, M.face x = f₀ → M.face (M.flip x) = f₀ → x = ca ∨ x = cb := fun x h₁ h₂ => by
    obtain ⟨w, hw, hwd⟩ := hall x
    exact huniq x w hw hwd h₁ h₂
  have hne := M.flip_ne c
  rcases key c hc hc' with e | e <;>
    rcases key (M.flip c) hc' (by rw [M.flip_flip]; exact hc) with e' | e' <;>
    rcases key z hz hz' with e'' | e''
  all_goals first
    | exact Or.inl (e''.trans e.symm)
    | exact Or.inr (e''.trans e'.symm)
    | exact absurd (e'.trans e.symm) hne

/-- **A cut between the first corners** leaves two loops joined by an edge. -/
theorem hasTreeSphereNets_of_cut
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsAnnularMap M fa fb) (hf : f₀ ≠ fa ∧ f₀ ≠ fb) (hF : ∀ f, f = f₀ ∨ f = fa ∨ f = fb)
    (hall : ∀ z, ∃ w, M.vert w = M.vert z ∧ (M.face w = fa ∨ M.face w = fb))
    (hbase : ∀ f, M.face (base f) = f) {c : D} (hc : M.face c = f₀)
    (hc' : M.face (M.flip c) = f₀) (hl : M.vert c = M.vert (base fa))
    (hr : M.vert (M.flip c) = M.vert (base fb)) : HasTreeSphereNets k C M base fa fb := by
  classical
  set base₁ := Function.update base f₀ c
  have hb₁ : ∀ f, f ≠ f₀ → base₁ f = base f := fun f hf => Function.update_of_ne hf _ _
  have h₀ : base₁ f₀ = c := Function.update_self ..
  have hbase₁ : ∀ f, M.face (base₁ f) = f := fun f => by
    by_cases e : f = f₀
    · rw [e, h₀, hc]
    · rw [hb₁ f e, hbase]
  have hA : IsCutAnnulus M base₁ fa fb f₀ := by
    refine ⟨hbase₁, hf.1.symm, hf.2.symm, h.ne, hF, by rw [h₀, hc'], ?_, ?_,
      fun z z' hz hz' hv => h.ne ?_, fun z hz hz' => ?_, fun z hz => ?_,
      fun z z' hzz hz hv => ?_⟩
    · rw [h₀, hb₁ fa hf.1.symm, hl]
    · rw [h₀, hb₁ fb hf.2.symm, hr]
    · rw [← hz, ← hz', h.disc_vertex_inj z z' (Or.inl hz) (Or.inr hz') hv]
    · rw [h₀]
      exact h.eq_or_eq_flip hF hall hc hc' hz hz'
    · obtain ⟨k₁, k₂⟩ := h.disc_opposite z ((hF _).resolve_left hz)
      exact (hF _).resolve_right fun e => e.elim k₁ k₂
    · exact h.disc_vertex_inj z z' ((hF _).resolve_left hz)
        ((hF _).resolve_left (hzz ▸ hz)) hv
  refine HasTreeSphereNets.of_rebase hbase hbase₁ (hb₁ fa hf.1.symm).symm
    (hb₁ fb hf.2.symm).symm fun o => ?_
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, base₂, φ, g, -, hg, hlb, hla, hT, hN⟩ :=
    IsCutAnnulus.exists_treeSphere (C := C) k hdim hA o
  have hS : ({f₀} : Set F) = {f | f ≠ fa ∧ f ≠ fb} := by
    ext f
    refine ⟨fun e => (Set.mem_singleton_iff.1 e) ▸ hf,
      fun e => (hF f).resolve_right fun k => k.elim e.1 e.2⟩
  exact ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, o₂, base₂, φ, g, hg ▸ hf.1, hg ▸ hf.2, hlb, hla,
    fun Y hY => hT Y ((hY f₀).2 hf), hS ▸ hN⟩

variable (k C) in
omit [IsAlgClosed k] [IsSpherical C] in
/-- **One end of the cut slides to the first corner of its disc.** -/
theorem exists_slide (h : IsAnnularMap M fa fb) (hf : f₀ ≠ fa ∧ f₀ ≠ fb)
    (hF : ∀ f, f = f₀ ∨ f = fa ∨ f = fb)
    (hall : ∀ z, ∃ w, M.vert w = M.vert z ∧ (M.face w = fa ∨ M.face w = fb))
    (hbase : ∀ f, M.face (base f) = f) {c : D} (hc : M.face c = f₀)
    (hc' : M.face (M.flip c) = f₀) (hcb : ∃ w, M.vert w = M.vert (M.flip c) ∧ M.face w = fb) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (base' : F' → D') (ga gb g₀ : F') (c' : D'),
      IsAnnularMap M' ga gb ∧ (g₀ ≠ ga ∧ g₀ ≠ gb) ∧ (∀ f, f = g₀ ∨ f = ga ∨ f = gb) ∧
      (∀ z, ∃ w, M'.vert w = M'.vert z ∧ (M'.face w = ga ∨ M'.face w = gb)) ∧
      (∀ f, M'.face (base' f) = f) ∧ M'.face c' = g₀ ∧ M'.face (M'.flip c') = g₀ ∧
      M'.vert c' = M'.vert (base' ga) ∧
      (∃ w, M'.vert w = M'.vert (M'.flip c') ∧ M'.face w = gb) ∧
      (M.vert (M.flip c) = M.vert (base fb) → M'.vert (M'.flip c') = M'.vert (base' gb)) ∧
      (HasTreeSphereNets k C M' base' ga gb → HasTreeSphereNets k C M base fa fb) ∧
      (HasTreeSphereNets k C M' base' gb ga → HasTreeSphereNets k C M base fb fa) := by
  classical
  obtain ⟨wb, hwb, hwb'⟩ := hcb
  set x := M.rot (base fa) with hx
  obtain ⟨kx, kx'⟩ := h.face_rot (Or.inl (hbase fa))
  have hxf : M.face x = f₀ := (hF _).resolve_right fun e => e.elim kx kx'
  have hxy : M.vert x ≠ M.vert (M.flip c) := fun e => h.ne <| by
    rw [← hbase fa, ← hwb', h.disc_vertex_inj (base fa) wb (Or.inl (hbase fa)) (Or.inr hwb')
      ((M.vert_rot_eq _).symm.trans (e.trans hwb.symm))]
  obtain ⟨V₂, E₂, F₂, M₂, h2, hflip, hs₀, hs₁⟩ :=
    M.exists_isEdgeErasure_inl (hxf.trans hc'.symm) hxy
  set e₀ : D ⊕ Bool := Sum.inr false
  set e₁ : D ⊕ Bool := Sum.inr true
  have hflip' : M₂.flip e₁ = e₀ := by rw [← hflip, M₂.flip_flip]
  have hv₁ : M₂.vert e₁ = M₂.vert (Sum.inl (M.flip c)) := by
    have := (face_step M₂ e₀).2
    rwa [hs₀, hflip, eq_comm] at this
  have hv₀ : M₂.vert e₀ = M₂.vert (Sum.inl x) := by
    have := (face_step M₂ e₁).2
    rwa [hs₁, hflip', eq_comm] at this
  have hm₀ : h2.faceMap (M₂.face e₀) = f₀ := by
    have := (face_step M₂ e₀).1
    rw [hs₀] at this
    rw [← this, h2.faceMap_face, hc']
  have hm₁ : h2.faceMap (M₂.face e₁) = f₀ := by
    have := (face_step M₂ e₁).1
    rw [hs₁] at this
    rw [← this, h2.faceMap_face, hxf]
  set fa₂ := M₂.face (Sum.inl (base fa))
  set fb₂ := M₂.face (Sum.inl (base fb))
  have ha₂ : h2.faceMap fa₂ = fa := (h2.faceMap_face _).trans (hbase fa)
  have hb₂ : h2.faceMap fb₂ = fb := (h2.faceMap_face _).trans (hbase fb)
  have hA₂ : IsAnnularMap M₂ fa₂ fb₂ := h.insertEdge h2 ha₂ hb₂
    (by rw [show M₂.face (Sum.inr false) = M₂.face e₀ from rfl, hm₀]; exact hf)
  have hord : ∀ g, h2.faceMap g = f₀ → g ≠ fa₂ ∧ g ≠ fb₂ := fun g e =>
    ⟨fun k => hf.1 (by rw [← e, k, ha₂]), fun k => hf.2 (by rw [← e, k, hb₂])⟩
  have hmap : ∀ g, g ≠ fa₂ → g ≠ fb₂ → h2.faceMap g = f₀ := fun g n₁ n₂ => by
    have hne : ∀ g' : F₂, h2.faceMap g' ≠ f₀ → ∀ g, h2.faceMap g = h2.faceMap g' → g = g' :=
      fun g' hg' g e => ((h2.faceMap_eq_iff _ _).1 e).resolve_right fun k => hg' <| by
        rcases k.2 with k | k <;> rw [k]
        exacts [hm₀, hflip ▸ hm₁]
    exact (hF _).resolve_right fun e => e.elim
      (fun e => n₁ (hne fa₂ (by rw [ha₂]; exact hf.1.symm) g (e.trans ha₂.symm)))
      fun e => n₂ (hne fb₂ (by rw [hb₂]; exact hf.2.symm) g (e.trans hb₂.symm))
  have hdisc : ∀ v : V₂, ∃ w, M₂.vert (Sum.inl w) = v ∧
      (M₂.face (Sum.inl w) = fa₂ ∨ M₂.face (Sum.inl w) = fb₂) := fun v => by
    obtain ⟨z, rfl⟩ := h2.vert_surjective v
    obtain ⟨w, hw, hwd⟩ := hall z
    refine ⟨w, (h2.vert_eq_iff w z).1 hw, ?_⟩
    by_contra hcon
    have e := hmap _ (fun k => hcon (Or.inl k)) fun k => hcon (Or.inr k)
    rw [h2.faceMap_face] at e
    exact hwd.elim (fun k => hf.1 (e.symm.trans k)) fun k => hf.2 (e.symm.trans k)
  have hall₂ : ∀ z, ∃ w, M₂.vert w = M₂.vert z ∧ (M₂.face w = fa₂ ∨ M₂.face w = fb₂) := fun z =>
    let ⟨w, hw, hwd⟩ := hdisc (M₂.vert z)
    ⟨Sum.inl w, hw, hwd⟩
  obtain ⟨base₂, hbase₂, hb₂a, hb₂b⟩ := exists_firstSides M₂ hA₂.ne
    (x := Sum.inl (base fa)) (y := Sum.inl (base fb)) rfl rfl
  -- the old cut separates the new 2-cells
  have hva : M₂.vert (Sum.inl (base fa)) = M₂.vert e₀ :=
    hv₀ ▸ (h2.vert_eq_iff _ _).1 (M.vert_rot_eq (base fa)).symm
  have hvb : M₂.vert (Sum.inl wb) = M₂.vert e₁ := hv₁ ▸ (h2.vert_eq_iff _ _).1 hwb
  have hwb₂ : M₂.face (Sum.inl wb) = fb₂ := by
    by_contra n₂
    have n₁ : M₂.face (Sum.inl wb) ≠ fa₂ := fun e => h.ne <| by
      rw [← ha₂, ← e, h2.faceMap_face, hwb']
    have e := hmap _ n₁ n₂
    rw [h2.faceMap_face, hwb'] at e
    exact hf.2 e.symm
  have hends : ∀ e, (e = e₀ ∨ e = e₁) → ∀ w w', M₂.vert w = M₂.vert e →
      M₂.vert w' = M₂.vert (M₂.flip e) → (M₂.face w = fa₂ ∨ M₂.face w = fb₂) →
      (M₂.face w' = fa₂ ∨ M₂.face w' = fb₂) → (M₂.face w = fa₂ ↔ M₂.face w' = fb₂) := by
    rintro e (rfl | rfl) w w' hw hw' hwd hwd'
    · rw [hflip] at hw'
      rw [hA₂.disc_vertex_inj w _ hwd (Or.inl rfl) (hw.trans hva.symm),
        hA₂.disc_vertex_inj w' _ hwd' (Or.inr hwb₂) (hw'.trans hvb.symm)]
      exact iff_of_true rfl hwb₂
    · rw [hflip'] at hw'
      rw [hA₂.disc_vertex_inj w _ hwd (Or.inr hwb₂) (hw.trans hvb.symm),
        hA₂.disc_vertex_inj w' _ hwd' (Or.inl rfl) (hw'.trans hva.symm), hwb₂]
      exact iff_of_false hA₂.ne.symm hA₂.ne
  have hside : ∀ e, (e = e₀ ∨ e = e₁) →
      M₂.face e = M₂.face (Sum.inl c) ∨ M₂.face e = M₂.face (Sum.inl (M.flip c)) := by
    intro e he
    obtain ⟨z, hze, hzf, hz₁, hz₂⟩ := hA₂.exists_opposite_ordinary hall₂ (hends e he)
    have hne : M₂.face e₀ ≠ M₂.face e₁ := hflip ▸ h2.face_ne
    obtain ⟨z', rfl⟩ := h2.exists_eq (y := z)
      (fun k => by
        subst k
        rcases he with rfl | rfl
        exacts [hze rfl, hne hzf])
      (fun k => by
        rw [hflip] at k
        subst k
        rcases he with rfl | rfl
        exacts [hne hzf.symm, hze rfl])
    have h₁ : M.face z' = f₀ := by
      rw [← h2.faceMap_face, hzf]
      rcases he with rfl | rfl
      exacts [hm₀, hm₁]
    have h₂ : M.face (M.flip z') = f₀ := by
      rw [← h2.faceMap_face, h2.flip_apply]
      exact hmap _ hz₁ hz₂
    rcases h.eq_or_eq_flip hF hall hc hc' h₁ h₂ with e' | e'
    · exact Or.inl (by rw [← hzf, e'])
    · exact Or.inr (by rw [← hzf, e'])
  have hfl : M₂.flip (Sum.inl c) = Sum.inl (M.flip c) := (h2.flip_apply c).symm
  have hcf : M₂.face (Sum.inl c) ≠ M₂.face (M₂.flip (Sum.inl c)) := by
    rw [hfl]
    intro hg
    refine h2.face_ne ?_
    rw [hflip]
    exact ((hside e₀ (Or.inl rfl)).elim id fun k => k.trans hg.symm).trans
      ((hside e₁ (Or.inr rfl)).elim id fun k => k.trans hg.symm).symm
  obtain ⟨D', V', E', F', _, M', ι, h4⟩ :=
    M₂.exists_isEdgeErasure (hA₂.vert_flip_ne (Sum.inl c)) hcf
  have hd₁ := hord _ ((h2.faceMap_face c).trans hc)
  have hd₂ : M₂.face (M₂.flip (Sum.inl c)) ≠ fa₂ ∧ M₂.face (M₂.flip (Sum.inl c)) ≠ fb₂ := by
    rw [hfl]
    exact hord _ ((h2.faceMap_face _).trans hc')
  have hA' := hA₂.eraseEdge h4 hd₁ hd₂
  have hkeep : ∀ g, (g = fa₂ ∨ g = fb₂) → ∀ z, M₂.face z = g → ∃ z', ι z' = z :=
    fun g hg z hz => h4.exists_eq
      (fun k => by subst k hz; exact hg.elim hd₁.1 hd₁.2)
      fun k => by subst k hz; exact hg.elim hd₂.1 hd₂.2
  obtain ⟨xa, hxa⟩ := hkeep fa₂ (Or.inl rfl) _ rfl
  obtain ⟨xb, hxb⟩ := hkeep fb₂ (Or.inr rfl) _ rfl
  obtain ⟨base', hbase', hba', hbb'⟩ := exists_firstSides M' hA'.ne (x := xa) (y := xb)
    (by rw [← h4.faceMap_face, hxa]) (by rw [← h4.faceMap_face, hxb])
  obtain ⟨c', hc₀⟩ := h4.exists_eq (y := e₀) Sum.inr_ne_inl (by rw [hfl]; exact Sum.inr_ne_inl)
  have hc₁ : ι (M'.flip c') = e₁ := by rw [h4.flip_apply, hc₀, hflip]
  have hFcard : Nat.card F' = 3 := by
    have : Nat.card F = 3 := by
      have : Set.univ = ({f₀, fa, fb} : Set F) := by
        ext f
        simpa using hF f
      rw [← Set.ncard_univ, this]
      simp [hf.1, hf.2, h.ne]
    have := h2.card_face
    have := h4.card_face
    omega
  set g₀ := h4.faceMap (M₂.face (Sum.inl c))
  have hg₀ : g₀ ≠ h4.faceMap fa₂ ∧ g₀ ≠ h4.faceMap fb₂ :=
    ⟨fun e => hd₁.1 ((faceMap_eq_iff_of_ne h4 hd₁.1.symm hd₂.1.symm _).1 e),
      fun e => hd₁.2 ((faceMap_eq_iff_of_ne h4 hd₁.2.symm hd₂.2.symm _).1 e)⟩
  have hF' : ∀ f, f = g₀ ∨ f = h4.faceMap fa₂ ∨ f = h4.faceMap fb₂ := by
    have : Finite F' := Finite.of_surjective _ M'.face_surjective
    have hs : ({g₀, h4.faceMap fa₂, h4.faceMap fb₂} : Set F') = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
        rw [Set.ncard_univ, hFcard]
        simp [hg₀.1, hg₀.2, hA'.ne])
    exact fun f => by simpa [← hs] using Set.mem_univ f
  have hordinary : ∀ z, h2.faceMap (M₂.face (ι z)) = f₀ → M'.face z = g₀ := fun z e => by
    obtain ⟨k₁, k₂⟩ := hord _ e
    refine (hF' _).resolve_right fun k => ?_
    rw [← h4.faceMap_face] at k
    exact k.elim (fun k => k₁ ((faceMap_eq_iff_of_ne h4 hd₁.1.symm hd₂.1.symm _).1 k))
      fun k => k₂ ((faceMap_eq_iff_of_ne h4 hd₁.2.symm hd₂.2.symm _).1 k)
  refine ⟨D', V', E', F', ‹_›, M', base', _, _, g₀, c', hA', hg₀, hF', fun z => ?_, hbase',
    hordinary c' (by rw [hc₀]; exact hm₀), hordinary _ (by rw [hc₁]; exact hm₁), ?_, ?_,
    fun e => ?_, fun H => ?_, fun H => ?_⟩
  · obtain ⟨w, hw, hwd⟩ := hall₂ (ι z)
    obtain ⟨w', rfl⟩ := hkeep _ hwd w rfl
    exact ⟨w', (h4.vert_eq_iff _ _).2 hw, hwd.imp (fun k => by rw [← h4.faceMap_face, k])
      fun k => by rw [← h4.faceMap_face, k]⟩
  · rw [hba', h4.vert_eq_iff, hc₀, hxa, hva]
  · obtain ⟨w, hw⟩ := hkeep fb₂ (Or.inr rfl) _ hwb₂
    exact ⟨w, (h4.vert_eq_iff _ _).2 (by rw [hw, hc₁, hvb]), by rw [← h4.faceMap_face, hw, hwb₂]⟩
  · rw [hbb', h4.vert_eq_iff, hc₁, hxb, hv₁]
    exact (h2.vert_eq_iff _ _).1 e
  · exact (H.of_eraseEdge h4 hd₁ hd₂ hbase₂ hbase' (by rw [hba', hxa, hb₂a])
      (by rw [hbb', hxb, hb₂b])).of_insertEdge h2 ha₂ hb₂
      (by rw [hm₀]; exact hf) hbase₂ hbase hb₂a hb₂b
  · exact (H.of_eraseEdge h4 hd₁.symm hd₂.symm hbase₂ hbase' (by rw [hbb', hxb, hb₂b])
      (by rw [hba', hxa, hb₂a])).of_insertEdge h2 hb₂ ha₂
      (by rw [hm₀]; exact hf.symm) hbase₂ hbase hb₂b hb₂a

/-- **The values when all vertices are on the discs.** -/
theorem hasTreeSphereNets_of_all
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsAnnularMap M fa fb) (hf : f₀ ≠ fa ∧ f₀ ≠ fb) (hF : ∀ f, f = f₀ ∨ f = fa ∨ f = fb)
    (hall : ∀ z, ∃ w, M.vert w = M.vert z ∧ (M.face w = fa ∨ M.face w = fb))
    (hbase : ∀ f, M.face (base f) = f) : HasTreeSphereNets k C M base fa fb := by
  obtain ⟨c, hc, hc', -, hwb⟩ := h.exists_cut hF hall
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, base₁, ga, gb, g₀, c₁, h₁, hg, hF₁, hall₁, hbase₁, hc₁, hc₁',
    hl, hwb₁, -, himp, -⟩ := h.exists_slide k C hf hF hall hbase hc hc' hwb
  refine himp ?_
  -- the other end
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, base₂, gb', ga', g', c₂, h₂, hg', hF₂, hall₂, hbase₂, hc₂, hc₂',
    hl₂, -, hkeep, -, himp₂⟩ := h₁.symm.exists_slide k C hg.symm
      (fun f => (hF₁ f).imp id Or.symm) (fun z => let ⟨w, hw, hwd⟩ := hall₁ z
        ⟨w, hw, hwd.symm⟩) hbase₁ (c := M₁.flip c₁) hc₁' (by rw [M₁.flip_flip, hc₁])
      (by rw [M₁.flip_flip]; exact ⟨base₁ ga, hl.symm, hbase₁ ga⟩)
  refine himp₂ (h₂.symm.hasTreeSphereNets_of_cut hdim hg'.symm
    (fun f => (hF₂ f).imp id Or.symm) (fun z => let ⟨w, hw, hwd⟩ := hall₂ z
      ⟨w, hw, hwd.symm⟩) hbase₂ (c := M₂.flip c₂) hc₂' (by rw [M₂.flip_flip, hc₂]) ?_
    (by rw [M₂.flip_flip, hl₂]))
  exact hkeep (by rw [M₁.flip_flip, hl])

/-- A vertex off the discs is erased. -/
theorem exists_smaller_of_interior
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsAnnularMap M fa fb) (hF : ∀ f, f = f₀ ∨ f = fa ∨ f = fb)
    (hleaf : ∀ z, M.rot z ≠ z) (hbase : ∀ f, M.face (base f) = f) {d : D}
    (hd : ∀ w, M.vert w = M.vert d → M.face w ≠ fa ∧ M.face w ≠ fb) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (base' : F' → D') (ga gb : F'), IsAnnularMap M' ga gb ∧ (∀ f, M'.face (base' f) = f) ∧
        Nat.card E' < Nat.card E ∧
        (HasTreeSphereNets k C M' base' ga gb → HasTreeSphereNets k C M base fa fb) := by
  obtain ⟨ca, cb, -, -, -, -, ⟨wa, hwa, hwa'⟩, ⟨wb, hwb, hwb'⟩, huniq, htwo⟩ :=
    h.exists_cuts hF hleaf
  have hrr := htwo d hd
  have hne := hleaf d
  have hnf : M.rot d ≠ M.flip d := fun e => h.vert_flip_ne d (by rw [← e, M.vert_rot_eq])
  have hface : ∀ z, M.vert z = M.vert d → M.face z = f₀ ∧ M.face (M.flip z) = f₀ := fun z hz => by
    obtain ⟨k₁, k₂⟩ := hd z hz
    refine ⟨(hF _).resolve_right fun e => e.elim k₁ k₂, ?_⟩
    obtain ⟨l₁, l₂⟩ := hd (M.rot.symm z) (((M.vert_rot_eq _).symm.trans
      (congrArg M.vert (Equiv.apply_symm_apply _ _))).trans hz)
    rw [M.face_flip_eq]
    exact (hF _).resolve_right fun e => e.elim l₁ l₂
  obtain ⟨hd₁, hd₂⟩ := hface d rfl
  obtain ⟨hr₁, hr₂⟩ := hface (M.rot d) (M.vert_rot_eq d)
  have hloop : M.vert (M.flip d) ≠ M.vert (M.flip (M.rot d)) := by
    intro e
    have hpq : M.flip d ≠ M.flip (M.rot d) := fun k => hne (M.flip.injective k).symm
    by_cases hu : ∃ w, M.vert w = M.vert (M.flip d) ∧ (M.face w = fa ∨ M.face w = fb)
    · obtain ⟨w, hw, hwd⟩ := hu
      have hab : M.vert ca ≠ M.vert cb := fun k => h.ne <| by
        rw [← hwa', ← hwb', h.disc_vertex_inj wa wb (Or.inl hwa') (Or.inr hwb')
          (hwa.trans (k.trans hwb.symm))]
      have k₁ := huniq (M.flip d) w hw hwd hd₂ (by rw [M.flip_flip]; exact hd₁)
      have k₂ := huniq (M.flip (M.rot d)) w (hw.trans e) hwd hr₂ (by rw [M.flip_flip]; exact hr₁)
      rcases k₁ with k₁ | k₁ <;> rcases k₂ with k₂ | k₂ <;> rw [k₁, k₂] at hpq e
      exacts [hpq rfl, hab e, hab e.symm, hpq rfl]
    · have hint : ∀ w, M.vert w = M.vert (M.flip d) → M.face w ≠ fa ∧ M.face w ≠ fb := fun w hw =>
        ⟨fun k => hu ⟨w, hw, Or.inl k⟩, fun k => hu ⟨w, hw, Or.inr k⟩⟩
      have hp := htwo _ hint
      have hq : M.rot (M.flip d) = M.flip (M.rot d) := by
        rcases mem_of_sameCycle_of_mapsTo
          (S := ({M.flip d, M.rot (M.flip d)} : Set D)) (π := M.rot)
          (by rintro z (rfl | rfl); exacts [Or.inr rfl, Or.inl hp])
          (Set.mem_insert _ _) ((M.vert_eq_iff _ _).1 e) with k | k
        · exact absurd k.symm hpq
        · exact k.symm
      obtain ⟨za, hza⟩ := M.face_surjective fa
      have hmem := h.mem_of_closed
        (A := ({d, M.rot d, M.flip d, M.flip (M.rot d)} : Set D))
        (by
          rintro z (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hrr
          · exact Or.inr (Or.inr (Or.inr hq))
          · exact Or.inr (Or.inr (Or.inl (by rw [← hq, hp]))))
        (by
          rintro z (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl (M.flip_flip d)
          · exact Or.inr (Or.inl (M.flip_flip _)))
        (Set.mem_insert d _) za
      obtain ⟨n₁, -⟩ := h.disc_opposite za (Or.inl hza)
      rcases hmem with rfl | rfl | rfl | rfl
      · exact (hd _ rfl).1 hza
      · exact (hd _ (M.vert_rot_eq d)).1 hza
      · exact (hd d rfl).1 (hd₁.trans (hd₂.symm.trans hza))
      · exact (hd _ (M.vert_rot_eq d)).1 (hr₁.trans (hr₂.symm.trans hza))
  obtain ⟨D', V', E', F', _, M', ι, he⟩ := M.exists_isVertexErasure hrr hne hnf
  have hA' := h.eraseVertex he hloop
  have hkeep : ∀ g, (g = fa ∨ g = fb) → ∃ x, ι x = base g := fun g hg => by
    refine he.exists_eq (fun k => ?_) fun k => ?_
    · have := hd (base g) (by rw [k])
      rw [hbase] at this
      exact hg.elim this.1 this.2
    · have := hd (base g) (by rw [k, M.vert_rot_eq])
      rw [hbase] at this
      exact hg.elim this.1 this.2
  obtain ⟨xa, hxa⟩ := hkeep fa (Or.inl rfl)
  obtain ⟨xb, hxb⟩ := hkeep fb (Or.inr rfl)
  obtain ⟨base', hbase', hba, hbb⟩ := exists_firstSides M' hA'.ne (x := xa) (y := xb)
    (by rw [Equiv.eq_symm_apply, he.faceEquiv_face, hxa, hbase])
    (by rw [Equiv.eq_symm_apply, he.faceEquiv_face, hxb, hbase])
  refine ⟨D', V', E', F', ‹_›, M', base', _, _, hA', hbase', ?_,
    fun H => H.of_eraseVertex hdim he hbase hbase' (by rw [hba, hxa]) (by rw [hbb, hxb])⟩
  have := he.card_edge
  omega

omit [IsAlgClosed k] [IsSpherical C] in
/-- An edge between two ordinary 2-cells is erased. -/
theorem exists_smaller_of_face_ne (h : IsAnnularMap M fa fb) (hbase : ∀ f, M.face (base f) = f)
    {d : D} (hd : M.face d ≠ fa ∧ M.face d ≠ fb)
    (hd' : M.face (M.flip d) ≠ fa ∧ M.face (M.flip d) ≠ fb)
    (hne : M.face d ≠ M.face (M.flip d)) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (base' : F' → D') (ga gb : F'), IsAnnularMap M' ga gb ∧ (∀ f, M'.face (base' f) = f) ∧
        Nat.card E' < Nat.card E ∧
        (HasTreeSphereNets k C M' base' ga gb → HasTreeSphereNets k C M base fa fb) := by
  obtain ⟨D', V', E', F', _, M', ι, he⟩ := M.exists_isEdgeErasure (h.vert_flip_ne d) hne
  have hA' := h.eraseEdge he hd hd'
  have hkeep : ∀ g, (g = fa ∨ g = fb) → ∃ x, ι x = base g := fun g hg =>
    he.exists_eq (fun k => by rw [← k, hbase] at hd; exact hg.elim hd.1 hd.2)
      fun k => by rw [← k, hbase] at hd'; exact hg.elim hd'.1 hd'.2
  obtain ⟨xa, hxa⟩ := hkeep fa (Or.inl rfl)
  obtain ⟨xb, hxb⟩ := hkeep fb (Or.inr rfl)
  obtain ⟨base', hbase', hba, hbb⟩ := exists_firstSides M' hA'.ne (x := xa) (y := xb)
    (by rw [← he.faceMap_face, hxa, hbase]) (by rw [← he.faceMap_face, hxb, hbase])
  refine ⟨D', V', E', F', ‹_›, M', base', _, _, hA', hbase', ?_,
    fun H => H.of_eraseEdge he hd hd' hbase hbase' (by rw [hba, hxa]) (by rw [hbb, hxb])⟩
  have := he.card_edge
  omega

/-- A vertex of valency one is removed. -/
theorem exists_smaller_of_leaf
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsAnnularMap M fa fb) (hf : f₀ ≠ fa ∧ f₀ ≠ fb) (hF : ∀ f, f = f₀ ∨ f = fa ∨ f = fb)
    (hbase : ∀ f, M.face (base f) = f) {d : D} (hd : M.rot d = d) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (base' : F' → D') (ga gb : F'), IsAnnularMap M' ga gb ∧ (∀ f, M'.face (base' f) = f) ∧
        Nat.card E' < Nat.card E ∧
        (HasTreeSphereNets k C M' base' ga gb → HasTreeSphereNets k C M base fa fb) := by
  classical
  have honly : ∀ z, M.vert z = M.vert d → z = d := fun z hz =>
    (((M.vert_eq_iff d z).1 hz.symm).eq_of_left hd).symm
  have hfd : M.face (M.flip d) = M.face d := by
    rw [M.face_flip_eq, show M.rot.symm d = d by rw [Equiv.symm_apply_eq, hd]]
  have hd₀ : M.face d = f₀ := by
    refine (hF _).resolve_right fun e => ?_
    have := h.disc_opposite d e
    rw [hfd] at this
    exact e.elim this.1 this.2
  obtain ⟨ka, ka'⟩ := h.disc_opposite _ (Or.inl (hbase fa))
  obtain ⟨kb, kb'⟩ := h.disc_opposite _ (Or.inr (hbase fb))
  -- a corner of the ordinary 2-cell on a disc, away from the edge of `d`
  obtain ⟨y, hyf, hyv, hyd⟩ : ∃ y, M.face y = f₀ ∧ M.vert y ≠ M.vert (M.flip d) ∧
      M.vert y ≠ M.vert d := by
    have hnext : ∀ g, (g = fa ∨ g = fb) → ∃ w, M.face w = g ∧
        M.vert w = M.vert (M.flip (base g)) := fun g _ =>
      ⟨_, (face_step M (base g)).1.trans (hbase g), (face_step M (base g)).2⟩
    obtain ⟨wa, hwa, hwa'⟩ := hnext fa (Or.inl rfl)
    obtain ⟨wb, hwb, hwb'⟩ := hnext fb (Or.inr rfl)
    have hoff : ∀ w, M.face w ≠ f₀ → M.vert w ≠ M.vert d := fun w hw e =>
      hw (honly w e ▸ hd₀)
    by_cases e : M.vert (M.flip (base fa)) = M.vert (M.flip d)
    · refine ⟨M.flip (base fb), (hF _).resolve_right fun k => k.elim kb kb', fun k => h.ne ?_,
        fun k => hoff wb (hwb ▸ hf.2.symm) (hwb'.trans k)⟩
      rw [← hwa, ← hwb, h.disc_vertex_inj wa wb (Or.inl hwa) (Or.inr hwb)
        (hwa'.trans (e.trans (k.symm.trans hwb'.symm)))]
    · exact ⟨M.flip (base fa), (hF _).resolve_right fun k => k.elim ka ka', e,
        fun k => hoff wa (hwa ▸ hf.1.symm) (hwa'.trans k)⟩
  obtain ⟨V₂, E₂, F₂, M₂, h2, hflip, hφf, hφt⟩ :=
    M.exists_isEdgeErasure_inl (x := d) (y := y) (hd₀.trans hyf.symm) hyd.symm
  have hm₀ : h2.faceMap (M₂.face (Sum.inr false)) = f₀ := by
    have := (face_step M₂ (Sum.inr false)).1
    rw [hφf] at this
    rw [← this, h2.faceMap_face, hyf]
  have hr1 : M₂.rot (Sum.inl d) = Sum.inr false := by
    rw [← hφt, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, ← hflip,
      M₂.flip_flip]
  have hr2 : M₂.rot (Sum.inr false) = Sum.inl d := by
    rcases hcs : M₂.rot (Sum.inr false) with z | (_ | _)
    · have h1 : M₂.vert (Sum.inl z) = M₂.vert (Sum.inl d) := by
        rw [← hcs, M₂.vert_rot_eq, ← hr1, M₂.vert_rot_eq]
      rw [honly z ((h2.vert_eq_iff z d).2 h1)]
    · exact absurd (M₂.rot.injective (hcs.trans hr1.symm)) Sum.inr_ne_inl
    · refine absurd ?_ h2.vert_ne
      rw [hflip, ← hcs, M₂.vert_rot_eq]
  have hvy : M₂.vert (Sum.inr true) = M₂.vert (Sum.inl y) := by
    have := (face_step M₂ (Sum.inr false)).2
    rwa [hφf, hflip, eq_comm] at this
  set fa₂ := M₂.face (Sum.inl (base fa))
  set fb₂ := M₂.face (Sum.inl (base fb))
  have ha₂ : h2.faceMap fa₂ = fa := (h2.faceMap_face _).trans (hbase fa)
  have hb₂ : h2.faceMap fb₂ = fb := (h2.faceMap_face _).trans (hbase fb)
  have hA₂ := h.insertEdge h2 ha₂ hb₂ (by rw [hm₀]; exact hf)
  obtain ⟨base₂, hbase₂, hb₂a, hb₂b⟩ := exists_firstSides M₂ hA₂.ne
    (x := Sum.inl (base fa)) (y := Sum.inl (base fb)) rfl rfl
  -- the new vertex of valency two
  have hrr : M₂.rot (M₂.rot (Sum.inl d)) = Sum.inl d := by rw [hr1, hr2]
  have hrne : M₂.rot (Sum.inl d) ≠ Sum.inl d := by rw [hr1]; exact Sum.inr_ne_inl
  have hrnf : M₂.rot (Sum.inl d) ≠ M₂.flip (Sum.inl d) := by
    rw [hr1, ← h2.flip_apply d]; exact Sum.inr_ne_inl
  obtain ⟨D₃, V₃, E₃, F₃, _, M₃, ι₃, h3⟩ := M₂.exists_isVertexErasure hrr hrne hrnf
  have hA₃ := hA₂.eraseVertex h3 (by
    rw [hr1, hflip, hvy, ← h2.flip_apply d]
    exact fun e => hyv ((h2.vert_eq_iff _ _).2 e).symm)
  have hkeep₃ : ∀ g, (g = fa ∨ g = fb) → ∃ x, ι₃ x = Sum.inl (base g) := fun g hg => by
    refine h3.exists_eq (fun k => ?_) fun k => ?_
    · obtain rfl := Sum.inl_injective k.symm
      rw [hbase] at hd₀
      exact hg.elim (fun e => hf.1 (hd₀.symm.trans e)) fun e => hf.2 (hd₀.symm.trans e)
    · rw [hr1] at k
      exact Sum.inl_ne_inr k
  obtain ⟨xa, hxa⟩ := hkeep₃ fa (Or.inl rfl)
  obtain ⟨xb, hxb⟩ := hkeep₃ fb (Or.inr rfl)
  obtain ⟨base₃, hbase₃, hb₃a, hb₃b⟩ := exists_firstSides M₃ hA₃.ne (x := xa) (y := xb)
    (by rw [Equiv.eq_symm_apply, h3.faceEquiv_face, hxa])
    (by rw [Equiv.eq_symm_apply, h3.faceEquiv_face, hxb])
  -- the edge left in the place of the two
  obtain ⟨x, hx⟩ := h3.exists_eq_flip
  have hxf : ι₃ (M₃.flip x) = Sum.inr true := by
    rw [h3.flip_apply_flip x hx, hr1, hflip]
  have hxs : M₂.face (ι₃ x) = M₂.face (Sum.inr false) := by
    rw [hx, h3.face_flip_left, hr1]
  have hx₃ : ∀ g, M₂.face g ≠ fa₂ ∧ M₂.face g ≠ fb₂ → ∀ z, ι₃ z = g →
      M₃.face z ≠ h3.faceEquiv.symm fa₂ ∧ M₃.face z ≠ h3.faceEquiv.symm fb₂ := fun g hg z hz => by
    constructor <;> intro e <;> rw [Equiv.eq_symm_apply, h3.faceEquiv_face, hz] at e
    exacts [hg.1 e, hg.2 e]
  have hord : ∀ g, h2.faceMap g = f₀ → g ≠ fa₂ ∧ g ≠ fb₂ := fun g e =>
    ⟨fun k => hf.1 (by rw [← e, k, ha₂]), fun k => hf.2 (by rw [← e, k, hb₂])⟩
  have hm₁ : h2.faceMap (M₂.face (Sum.inr true)) = f₀ := by
    rw [← hflip, (h2.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)]
    exact hm₀
  have hx₁ := hx₃ _ (hord _ (by rw [hxs]; exact hm₀)) x rfl
  have hx₂ := hx₃ _ (hord _ hm₁) (M₃.flip x) hxf
  have hxne : M₃.face x ≠ M₃.face (M₃.flip x) := by
    rw [Ne, h3.face_eq_iff, hxf, hxs, ← hflip]
    exact h2.face_ne
  obtain ⟨D', V', E', F', _, M', base', ga, gb, hA', hbase', hlt, himp⟩ :=
    hA₃.exists_smaller_of_face_ne (k := k) (C := C) hbase₃ hx₁ hx₂ hxne
  refine ⟨D', V', E', F', ‹_›, M', base', ga, gb, hA', hbase', ?_, fun H =>
    ((himp H).of_eraseVertex hdim h3 hbase₂ hbase₃ (by rw [hb₃a, hxa, hb₂a])
      (by rw [hb₃b, hxb, hb₂b])).of_insertEdge h2 ha₂ hb₂ (by rw [hm₀]; exact hf) hbase₂ hbase
      hb₂a hb₂b⟩
  have := h2.card_edge
  have := h3.card_edge
  omega

/-- **The fixed coloured graphs of an annular map are those of two loops joined by an edge**,
naturally in the colours of the discs. -/
theorem hasTreeSphereNets
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsAnnularMap M fa fb) (hbase : ∀ f, M.face (base f) = f) :
    HasTreeSphereNets k C M base fa fb := by
  induction hn : Nat.card E using Nat.strong_induction_on generalizing D V E F with
  | _ n ih =>
  by_cases hm : ∀ z, M.face z ≠ fa → M.face z ≠ fb → M.face (M.flip z) ≠ fa →
      M.face (M.flip z) ≠ fb → M.face z = M.face (M.flip z)
  swap
  · push Not at hm
    obtain ⟨z, h₁, h₂, h₃, h₄, hne⟩ := hm
    obtain ⟨D', V', E', F', _, M', base', ga, gb, hA', hb', hlt, himp⟩ :=
      h.exists_smaller_of_face_ne (k := k) (C := C) hbase ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ hne
    exact himp (ih _ (hn ▸ hlt) hA' hb' rfl)
  obtain ⟨f₀, hfa, hfb, hF⟩ := h.exists_ordinary_eq hm
  by_cases hleaf : ∀ z, M.rot z ≠ z
  swap
  · push Not at hleaf
    obtain ⟨z, hz⟩ := hleaf
    obtain ⟨D', V', E', F', _, M', base', ga, gb, hA', hb', hlt, himp⟩ :=
      h.exists_smaller_of_leaf (k := k) (C := C) hdim ⟨hfa, hfb⟩ hF hbase hz
    exact himp (ih _ (hn ▸ hlt) hA' hb' rfl)
  by_cases hall : ∀ z, ∃ w, M.vert w = M.vert z ∧ (M.face w = fa ∨ M.face w = fb)
  · exact h.hasTreeSphereNets_of_all hdim ⟨hfa, hfb⟩ hF hall hbase
  push Not at hall
  obtain ⟨z, hz⟩ := hall
  obtain ⟨D', V', E', F', _, M', base', ga, gb, hA', hb', hlt, himp⟩ :=
    h.exists_smaller_of_interior (k := k) (C := C) hdim hF hleaf hbase hz
  exact himp (ih _ (hn ▸ hlt) hA' hb' rfl)


end IsAnnularMap

end ShortProofs.TuraevViroExtended
