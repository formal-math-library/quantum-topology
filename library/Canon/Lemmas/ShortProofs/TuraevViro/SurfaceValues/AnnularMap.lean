/-
Decompositions of the sphere with two discs whose closures are disjoint.
-/
import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.CombinatorialMap.FaceSetInvariance
import Canon.Lemmas.CombinatorialMap.MoveExistence

/-!
# Annular maps

An annular map is a decomposition of the sphere without loops with two marked 2-cells, the discs,
no two sides of which start at one vertex and on the other sides of which lie other 2-cells.
Erasing and inserting edges and vertices among the other 2-cells keeps these properties.  When no
edge separates two of the other 2-cells there is only one, and the vertices are counted by their
valencies.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsAnnularMap`: the decompositions in question.

## Main results

* `ShortProofs.TuraevViroExtended.IsAnnularMap.exists_ordinary_eq`: one ordinary 2-cell.
* `ShortProofs.TuraevViroExtended.IsAnnularMap.exists_cuts`: two cut sides and vertices of
  valency two.
* `ShortProofs.TuraevViroExtended.IsAnnularMap.exists_opposite_ordinary`: an ordinary 2-cell next
  to an edge between the discs meets a second such edge.
-/

universe u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CombinatorialMapB

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {fa fb : F}

/-- A sphere without loops and with two discs `fa`, `fb`: the other side of a side of a disc is
no disc, and no vertex starts two sides of discs. -/
structure IsAnnularMap (M : CombinatorialMapB D V E F) (fa fb : F) : Prop where
  hasGenus : M.HasGenus 0
  ne : fa ≠ fb
  disc_opposite : ∀ z, M.face z = fa ∨ M.face z = fb →
    M.face (M.flip z) ≠ fa ∧ M.face (M.flip z) ≠ fb
  disc_vertex_inj : ∀ z z', M.face z = fa ∨ M.face z = fb → M.face z' = fa ∨ M.face z' = fb →
    M.vert z = M.vert z' → z = z'
  vert_flip_ne : ∀ z, M.vert z ≠ M.vert (M.flip z)

namespace IsAnnularMap

variable {ι : D' → D} {d : D}

/-- The two discs can be exchanged. -/
theorem symm (h : IsAnnularMap M fa fb) : IsAnnularMap M fb fa :=
  ⟨h.hasGenus, h.ne.symm, fun z hz => (h.disc_opposite z hz.symm).symm,
    fun z z' hz hz' => h.disc_vertex_inj z z' hz.symm hz'.symm, h.vert_flip_ne⟩

/-- Erasing an edge between ordinary 2-cells keeps annular maps. -/
theorem eraseEdge (h : IsAnnularMap M fa fb) (he : M.IsEdgeErasure M' ι d)
    (hd : M.face d ≠ fa ∧ M.face d ≠ fb) (hd' : M.face (M.flip d) ≠ fa ∧ M.face (M.flip d) ≠ fb) :
    IsAnnularMap M' (he.faceMap fa) (he.faceMap fb) := by
  have key : ∀ f, M.face d ≠ f → M.face (M.flip d) ≠ f →
      ∀ x, M'.face x = he.faceMap f ↔ M.face (ι x) = f := fun f h₁ h₂ x => by
    refine ⟨fun e => ?_, fun e => by rw [← he.faceMap_face x, e]⟩
    rw [← he.faceMap_face x] at e
    exact ((he.faceMap_eq_iff _ _).1 e).resolve_right fun k => k.2.elim (fun k => h₁ k.symm)
      fun k => h₂ k.symm
  have ka := key fa hd.1 hd'.1
  have kb := key fb hd.2 hd'.2
  refine ⟨?_, fun e => ?_, fun z hz => ?_, fun z z' hz hz' hv => ?_, fun z e => ?_⟩
  · obtain ⟨σ, hσ⟩ := he.exists_componentEquiv
    have h1 := connected_iff_of_component M M' ι σ hσ
    have h2 := h.hasGenus
    simp only [HasGenus, ← and_assoc, h1, he.card_sub_card_add_card] at h2 ⊢
    exact h2
  · exact h.ne (((he.faceMap_eq_iff _ _).1 e).resolve_right fun k => k.1.elim
      (fun k => hd.1 k.symm) fun k => hd'.1 k.symm)
  · rw [ka, kb] at hz
    rw [Ne, Ne, ka, kb, he.flip_apply]
    exact h.disc_opposite _ hz
  · rw [ka, kb] at hz hz'
    exact he.injective (h.disc_vertex_inj _ _ hz hz' ((he.vert_eq_iff _ _).1 hv))
  · rw [he.vert_eq_iff, he.flip_apply] at e
    exact h.vert_flip_ne _ e

/-- Inserting an edge across an ordinary 2-cell keeps annular maps. -/
theorem insertEdge {fa' fb' : F'} (h : IsAnnularMap M' fa' fb') (he : M.IsEdgeErasure M' ι d)
    (ha : he.faceMap fa = fa') (hb : he.faceMap fb = fb')
    (hd : he.faceMap (M.face d) ≠ fa' ∧ he.faceMap (M.face d) ≠ fb') : IsAnnularMap M fa fb := by
  have hd' : he.faceMap (M.face (M.flip d)) = he.faceMap (M.face d) :=
    (he.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
  have hdisc : ∀ z, M.face z = fa ∨ M.face z = fb →
      ∃ x, ι x = z ∧ (M'.face x = fa' ∨ M'.face x = fb') := by
    intro z hz
    have hz' : he.faceMap (M.face z) = fa' ∨ he.faceMap (M.face z) = fb' :=
      hz.imp (fun e => by rw [e, ha]) fun e => by rw [e, hb]
    obtain ⟨x, rfl⟩ := he.exists_eq (y := z)
      (fun e => by subst e; exact hz'.elim hd.1 hd.2)
      fun e => by subst e; rw [hd'] at hz'; exact hz'.elim hd.1 hd.2
    exact ⟨x, rfl, by rwa [he.faceMap_face] at hz'⟩
  refine ⟨?_, fun e => h.ne (by rw [← ha, ← hb, e]), fun z hz => ?_,
    fun z z' hz hz' hv => ?_, fun z e => ?_⟩
  · obtain ⟨σ, hσ⟩ := he.exists_componentEquiv
    have h1 := connected_iff_of_component M M' ι σ hσ
    have h2 := h.hasGenus
    simp only [HasGenus, ← and_assoc, h1, he.card_sub_card_add_card] at h2 ⊢
    exact h2
  · obtain ⟨x, rfl, hx⟩ := hdisc z hz
    obtain ⟨k₁, k₂⟩ := h.disc_opposite x hx
    rw [← he.flip_apply]
    exact ⟨fun e => k₁ (by rw [← he.faceMap_face, e, ha]),
      fun e => k₂ (by rw [← he.faceMap_face, e, hb])⟩
  · obtain ⟨x, rfl, hx⟩ := hdisc z hz
    obtain ⟨x', rfl, hx'⟩ := hdisc z' hz'
    exact congrArg ι (h.disc_vertex_inj x x' hx hx' ((he.vert_eq_iff x x').2 hv))
  · by_cases h1 : z = d
    · exact he.vert_ne (h1 ▸ e)
    by_cases h2 : z = M.flip d
    · rw [h2, M.flip_flip] at e
      exact he.vert_ne e.symm
    obtain ⟨x, rfl⟩ := he.exists_eq h1 h2
    rw [← he.flip_apply, ← he.vert_eq_iff] at e
    exact h.vert_flip_ne _ e

/-- Erasing a vertex of valency two keeps annular maps when the new edge is no loop. -/
theorem eraseVertex (h : IsAnnularMap M fa fb) (he : M.IsVertexErasure M' ι d)
    (hloop : M.vert (M.flip d) ≠ M.vert (M.flip (M.rot d))) :
    IsAnnularMap M' (he.faceEquiv.symm fa) (he.faceEquiv.symm fb) := by
  have key : ∀ f x, M'.face x = he.faceEquiv.symm f ↔ M.face (ι x) = f := fun f x => by
    rw [Equiv.eq_symm_apply, he.faceEquiv_face]
  refine ⟨?_, he.faceEquiv.symm.injective.ne h.ne, fun z hz => ?_, fun z z' hz hz' hv => ?_,
    fun z e => ?_⟩
  · obtain ⟨σ, hσ⟩ := he.exists_componentEquiv
    have h1 := connected_iff_of_component M M' ι σ hσ
    have h2 := h.hasGenus
    simp only [HasGenus, ← and_assoc, h1, he.card_sub_card_add_card] at h2 ⊢
    exact h2
  · rw [key, key] at hz
    rw [Ne, Ne, key, key, he.face_flip_apply]
    exact h.disc_opposite _ hz
  · rw [key, key] at hz hz'
    exact he.injective (h.disc_vertex_inj _ _ hz hz' ((he.vert_eq_iff _ _).1 hv))
  · rw [he.vert_eq_iff] at e
    by_cases h1 : ι z = M.flip d
    · rw [he.flip_apply_flip z h1, h1] at e
      exact hloop e
    by_cases h2 : ι z = M.flip (M.rot d)
    · rw [he.flip_apply_flip_rot z h2, h2] at e
      exact hloop e.symm
    rw [he.flip_apply z h1 h2] at e
    exact h.vert_flip_ne _ e

/-- The next side of a side lies in its 2-cell and starts where it ends. -/
theorem face_step (M : CombinatorialMapB D V E F) (z : D) :
    M.face ((M.rot⁻¹ * M.flip) z) = M.face z ∧
      M.vert ((M.rot⁻¹ * M.flip) z) = M.vert (M.flip z) :=
  ⟨((M.face_eq_iff _ _).2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))).symm,
    (M.vert_rot_eq _).symm.trans (congrArg M.vert (by simp))⟩

/-- The other side of the next dart around a vertex lies in the 2-cell of the dart. -/
theorem face_flip_rot (M : CombinatorialMapB D V E F) (z : D) :
    M.face (M.flip (M.rot z)) = M.face z := by
  rw [M.face_flip_eq, Equiv.symm_apply_apply]

/-- A set of darts closed under both permutations is everything. -/
theorem mem_of_closed (h : IsAnnularMap M fa fb) {A : Set D} (hr : Set.MapsTo M.rot A A)
    (hf : Set.MapsTo M.flip A A) {x : D} (hx : x ∈ A) (y : D) : y ∈ A := by
  have hiff : ∀ σ : Perm D, Set.MapsTo σ A A → ∀ z, σ z ∈ A ↔ z ∈ A := fun σ hσ z =>
    ⟨fun hz => mem_of_sameCycle_of_mapsTo hσ hz
      (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)), fun hz => hσ hz⟩
  obtain ⟨s, hs, rfl⟩ := h.hasGenus.2.1 x y
  have key : ∀ z, s z ∈ A ↔ z ∈ A := by
    induction hs using Subgroup.closure_induction with
    | mem σ hσ =>
      rcases hσ with rfl | rfl
      exacts [hiff _ hr, hiff _ hf]
    | one => exact fun z => Iff.rfl
    | mul σ τ _ _ hσ hτ => exact fun z => (hσ (τ z)).trans (hτ z)
    | inv σ _ hσ => exact fun z => by rw [← hσ (σ⁻¹ z), Perm.inv_def, Equiv.apply_symm_apply]
  exact (key x).2 hx

/-- The dart after a side of a disc around its vertex has an ordinary 2-cell. -/
theorem face_rot (h : IsAnnularMap M fa fb) {z : D} (hz : M.face z = fa ∨ M.face z = fb) :
    M.face (M.rot z) ≠ fa ∧ M.face (M.rot z) ≠ fb := by
  have := h.disc_opposite (M.flip (M.rot z)) (by rwa [face_flip_rot])
  rwa [M.flip_flip] at this

/-- Every vertex starts a side of an ordinary 2-cell. -/
theorem exists_ordinary (h : IsAnnularMap M fa fb) (z : D) :
    ∃ x, M.vert x = M.vert z ∧ M.face x ≠ fa ∧ M.face x ≠ fb := by
  by_cases hz : M.face z = fa ∨ M.face z = fb
  · exact ⟨M.rot z, M.vert_rot_eq z, h.face_rot hz⟩
  · exact ⟨z, rfl, fun e => hz (Or.inl e), fun e => hz (Or.inr e)⟩

/-- **When no edge separates two ordinary 2-cells, there is only one.** -/
theorem exists_ordinary_eq (h : IsAnnularMap M fa fb)
    (hmerge : ∀ z, M.face z ≠ fa → M.face z ≠ fb → M.face (M.flip z) ≠ fa →
      M.face (M.flip z) ≠ fb → M.face z = M.face (M.flip z)) :
    ∃ f₀, f₀ ≠ fa ∧ f₀ ≠ fb ∧ ∀ f, f = f₀ ∨ f = fa ∨ f = fb := by
  let ord : D → Prop := fun z => M.face z ≠ fa ∧ M.face z ≠ fb
  have hnot : ∀ {z}, ¬ ord z → M.face z = fa ∨ M.face z = fb := fun {z} hz => by
    by_contra hc
    exact hz ⟨fun e => hc (Or.inl e), fun e => hc (Or.inr e)⟩
  -- the ordinary 2-cells at one vertex are one
  have hvert : ∀ x y, M.vert x = M.vert y → ord x → ord y → M.face x = M.face y := by
    intro x y hv hx hy
    by_cases hdisc : ∃ w, M.vert w = M.vert x ∧ ¬ ord w
    · obtain ⟨w, hw, hwo⟩ := hdisc
      -- all darts at the vertex, counted from the one after the side of the disc
      have hiter : ∀ n : ℕ, (∀ m ≤ n, M.rot^[m + 1] w ≠ w) →
          ord (M.rot^[n + 1] w) ∧ M.face (M.rot^[n + 1] w) = M.face (M.rot w) := by
        intro n
        induction n with
        | zero => exact fun _ => ⟨h.face_rot (hnot hwo), rfl⟩
        | succ n ih =>
          intro hn
          obtain ⟨ho, he⟩ := ih fun m hm => hn m (by omega)
          have hne := hn (n + 1) le_rfl
          have ho' : ord (M.rot^[n + 1 + 1] w) := by
            by_contra hc
            exact hne (h.disc_vertex_inj _ _ (hnot hc) (hnot hwo)
              ((vert_iterate_rot M w _).trans rfl))
          refine ⟨ho', ?_⟩
          have e := face_flip_rot M (M.rot^[n + 1] w)
          rw [← Function.iterate_succ_apply' M.rot (n + 1)] at e
          exact (hmerge _ ho'.1 ho'.2 (by rw [e]; exact ho.1) (by rw [e]; exact ho.2)).trans
            (e.trans he)
      have hall : ∀ z, M.vert z = M.vert x → ord z → M.face z = M.face (M.rot w) := by
        intro z hz hzo
        obtain ⟨j, hj⟩ := ((M.vert_eq_iff w z).1 (hw.trans hz.symm)).exists_nat_pow_eq
        rw [← Perm.iterate_eq_pow] at hj
        have hex : ∃ j, M.rot^[j] w = z := ⟨j, hj⟩
        classical
        obtain ⟨hn, hmin⟩ := Nat.find_spec hex, fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
        obtain ⟨n, hn'⟩ : ∃ n, Nat.find hex = n + 1 := by
          rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
          · rw [h0] at hn
            refine absurd ?_ hwo
            show ord (M.rot^[0] w)
            rw [hn]
            exact hzo
          · exact ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
        rw [hn'] at hn
        refine hn ▸ (hiter n fun m hm e => ?_).2
        -- a return to the side of the disc would come before the first visit of `z`
        have hper : M.rot^[n + 1 - (m + 1)] w = z := by
          conv_lhs => rw [← e, ← Function.iterate_add_apply,
            show n + 1 - (m + 1) + (m + 1) = n + 1 by omega]
          exact hn
        exact hmin _ (by omega) hper
      exact (hall x rfl hx).trans (hall y hv.symm hy).symm
    · push Not at hdisc
      have key : ∀ n : ℕ, M.face (M.rot^[n] x) = M.face x := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          have o₁ := hdisc _ (vert_iterate_rot M x (n + 1))
          have o₂ := hdisc _ (vert_iterate_rot M x n)
          have e := face_flip_rot M (M.rot^[n] x)
          rw [← Function.iterate_succ_apply' M.rot n] at e
          exact (hmerge _ o₁.1 o₁.2 (by rw [e]; exact o₂.1) (by rw [e]; exact o₂.2)).trans
            (e.trans ih)
      obtain ⟨j, rfl⟩ := ((M.vert_eq_iff x y).1 hv).exists_nat_pow_eq
      rw [← Perm.iterate_eq_pow]
      exact (key j).symm
  obtain ⟨za, hza⟩ := M.face_surjective fa
  set f₀ := M.face (M.flip za)
  obtain ⟨hfa, hfb⟩ := h.disc_opposite za (Or.inl hza)
  let A : Set D := {z | ∀ x, M.vert x = M.vert z → ord x → M.face x = f₀}
  have hA : ∀ z x, M.vert x = M.vert z → ord x → M.face x = f₀ → z ∈ A := fun z x hv ho e y hy hyo =>
    (hvert y x (hy.trans hv.symm) hyo ho).trans e
  have hstart : M.flip za ∈ A := hA _ _ rfl ⟨hfa, hfb⟩ rfl
  have hclosed := h.mem_of_closed (A := A)
    (fun z hz x hx => hz x (hx.trans (M.vert_rot_eq z))) (fun z hz => ?_) hstart
  swap
  · obtain ⟨e₁, e₂⟩ := face_step M z
    by_cases hzo : ord z
    · exact hA _ _ e₂ (by show _ ∧ _; rw [e₁]; exact hzo)
        (e₁.trans (hz z rfl hzo))
    · have hr : M.face (M.rot.symm z) = M.face (M.flip z) := (M.face_flip_eq z).symm
      have hv : M.vert (M.rot.symm z) = M.vert z :=
        (M.vert_rot_eq _).symm.trans (congrArg M.vert (Equiv.apply_symm_apply _ _))
      have ho := h.disc_opposite z (hnot hzo)
      exact hA _ (M.flip z) rfl ho (hr.symm.trans (hz _ hv (by
        show _ ∧ _; rw [hr]; exact ho)))
  refine ⟨f₀, hfa, hfb, fun f => ?_⟩
  obtain ⟨z, rfl⟩ := M.face_surjective f
  by_cases hzo : ord z
  · exact Or.inl (hclosed z z rfl hzo)
  · exact Or.inr (hnot hzo)

variable {f₀ : F}

/-- **Valencies with one ordinary 2-cell.**  Without vertices of valency one off the discs there
are two sides of edges inside that 2-cell starting on the two discs, every other such side starts
off the discs, and the vertices off the discs have valency two. -/
theorem exists_cuts (h : IsAnnularMap M fa fb) (hF : ∀ f, f = f₀ ∨ f = fa ∨ f = fb)
    (hleaf : ∀ z, M.rot z ≠ z) :
    ∃ ca cb, M.face ca = f₀ ∧ M.face (M.flip ca) = f₀ ∧ M.face cb = f₀ ∧
      M.face (M.flip cb) = f₀ ∧ (∃ w, M.vert w = M.vert ca ∧ M.face w = fa) ∧
      (∃ w, M.vert w = M.vert cb ∧ M.face w = fb) ∧
      (∀ z w, M.vert w = M.vert z → (M.face w = fa ∨ M.face w = fb) → M.face z = f₀ →
        M.face (M.flip z) = f₀ → z = ca ∨ z = cb) ∧
      ∀ z, (∀ w, M.vert w = M.vert z → M.face w ≠ fa ∧ M.face w ≠ fb) →
        M.rot (M.rot z) = z := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Fintype V := Fintype.ofFinite V
  have : Fintype E := Fintype.ofFinite E
  obtain ⟨za, hza⟩ := M.face_surjective fa
  obtain ⟨zb, hzb⟩ := M.face_surjective fb
  obtain ⟨hfa, hfb⟩ := h.disc_opposite za (Or.inl hza)
  obtain e₀ := (hF (M.face (M.flip za))).resolve_right fun k => k.elim hfa hfb
  have hne : f₀ ≠ fa ∧ f₀ ≠ fb := ⟨e₀ ▸ hfa, e₀ ▸ hfb⟩
  -- each disc has a vertex with a side inside the ordinary 2-cell
  have hcut : ∀ g g' : F, IsAnnularMap M g g' → (∀ f, f = f₀ ∨ f = g ∨ f = g') →
      ∃ c, M.face c = f₀ ∧ M.face (M.flip c) = f₀ ∧ ∃ w, M.vert w = M.vert c ∧ M.face w = g := by
    intro g g' hg hF'
    by_contra! hno
    obtain ⟨z, hz⟩ := M.face_surjective g
    obtain ⟨z', hz'⟩ := M.face_surjective g'
    have hmem := hg.mem_of_closed (A := {y | ∃ w, M.vert w = M.vert y ∧ M.face w = g})
      (fun y ⟨w, hw, e⟩ => ⟨w, hw.trans (M.vert_rot_eq y).symm, e⟩)
      (fun y ⟨w, hw, e⟩ => ?_) (x := z) ⟨z, rfl, hz⟩ z'
    · obtain ⟨w, hw, e⟩ := hmem
      exact hg.ne (e.symm.trans ((congrArg M.face
        (hg.disc_vertex_inj w z' (Or.inl e) (Or.inr hz') hw)).trans hz'))
    · by_cases hy : M.face y = g ∨ M.face y = g'
      · obtain rfl := hg.disc_vertex_inj w y (Or.inl e) hy hw
        exact ⟨_, (face_step M w).2, (face_step M w).1.trans e⟩
      · have ey : M.face y = f₀ := (hF' _).resolve_right hy
        rcases (hF' (M.face (M.flip y))).resolve_left
          (fun e' => hno y ey e' w hw e) with e' | e'
        · exact ⟨M.flip y, rfl, e'⟩
        · have hv : M.vert ((M.rot⁻¹ * M.flip) (M.flip y)) = M.vert y :=
            (face_step M _).2.trans (congrArg M.vert (M.flip_flip y))
          have := hg.disc_vertex_inj w _ (Or.inl e) (Or.inr ((face_step M _).1.trans e'))
            (hw.trans hv.symm)
          exact absurd (e.symm.trans ((congrArg M.face this).trans
            ((face_step M _).1.trans e'))) hg.ne
  obtain ⟨ca, a₁, a₂, wa, ha, hwa⟩ := hcut fa fb h hF
  obtain ⟨cb, b₁, b₂, wb, hb, hwb⟩ := hcut fb fa h.symm fun f => (hF f).imp id Or.symm
  have hab : M.vert ca ≠ M.vert cb := fun e => h.ne
    (hwa.symm.trans ((congrArg M.face (h.disc_vertex_inj wa wb (Or.inl hwa) (Or.inr hwb)
      (ha.trans (e.trans hb.symm)))).trans hwb))
  -- three darts at a vertex of a disc with such a side
  have hthree : ∀ c w, M.vert w = M.vert c → (M.face w = fa ∨ M.face w = fb) → M.face c = f₀ →
      M.face (M.flip c) = f₀ → c ≠ w ∧ c ≠ M.rot w ∧ w ≠ M.rot w := by
    intro c w hv hw h₁ h₂
    refine ⟨fun e => ?_, fun e => ?_, fun e => hleaf w e.symm⟩
    · subst e
      exact hw.elim (fun k => hne.1 (h₁.symm.trans k)) fun k => hne.2 (h₁.symm.trans k)
    · subst e
      rw [face_flip_rot] at h₂
      exact hw.elim (fun k => hne.1 (h₂.symm.trans k)) fun k => hne.2 (h₂.symm.trans k)
  let n : V → ℕ := fun v => Nat.card {d // M.vert d = v}
  have htwo : ∀ v, 2 ≤ n v := fun v => by
    obtain ⟨x, rfl⟩ := M.vert_surjective v
    have : Nontrivial {d // M.vert d = M.vert x} :=
      ⟨⟨⟨x, rfl⟩, ⟨M.rot x, M.vert_rot_eq x⟩, fun e => hleaf x (congrArg Subtype.val e).symm⟩⟩
    exact Finite.one_lt_card
  have hge : ∀ c w (s : Finset D), M.vert w = M.vert c → (∀ x ∈ s, M.vert x = M.vert c) →
      s.card ≤ n (M.vert c) := fun c w s _ hs => by
    have h' := Nat.card_le_card_of_injective
      (fun x : s => (⟨x.1, hs x.1 x.2⟩ : {d // M.vert d = M.vert c}))
      fun a b e => Subtype.ext (congrArg Subtype.val e :)
    simpa [n] using h'
  have hge3 : ∀ c w, M.vert w = M.vert c → (M.face w = fa ∨ M.face w = fb) → M.face c = f₀ →
      M.face (M.flip c) = f₀ → 3 ≤ n (M.vert c) := fun c w hv hw h₁ h₂ => by
    obtain ⟨k₁, k₂, k₃⟩ := hthree c w hv hw h₁ h₂
    refine le_trans (le_of_eq ?_) (hge c w {c, w, M.rot w} hv ?_)
    · simp [k₁, k₂, k₃]
    · simp [hv, M.vert_rot_eq]
  -- the valencies
  have hsum : ∑ v, n v = 2 * Fintype.card V + 2 := by
    have h3 : Nat.card F = 3 := by
      have : Set.univ = ({f₀, fa, fb} : Set F) := by
        ext f
        simpa using hF f
      rw [← Set.ncard_univ, this]
      simp [hne.1, hne.2, h.ne]
    have h1 := h.hasGenus.2.2
    rw [h3] at h1
    rw [← card_darts_eq_sum M.vert, card_darts_eq_sum M.edge]
    simp only [M.card_darts_of_edge, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simp only [Nat.card_eq_fintype_card] at h1
    push_cast at h1
    omega
  have hsplit : ∑ v, n v = n (M.vert ca) + n (M.vert cb) +
      ∑ v ∈ ((Finset.univ : Finset V).erase (M.vert ca)).erase (M.vert cb), n v := by
    rw [add_assoc, Finset.add_sum_erase _ n (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.add_sum_erase _ n (Finset.mem_univ _)]
  have hcard : (((Finset.univ : Finset V).erase (M.vert ca)).erase (M.vert cb)).card + 2 =
      Fintype.card V := by
    have h₁ : M.vert cb ∈ (Finset.univ : Finset V).erase (M.vert ca) :=
      Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩
    have h₂ := Finset.card_erase_add_one h₁
    have h₃ := Finset.card_erase_add_one (Finset.mem_univ (M.vert ca))
    rw [Finset.card_univ] at h₃
    omega
  have hrest : ∑ _v ∈ ((Finset.univ : Finset V).erase (M.vert ca)).erase (M.vert cb), 2 ≤
      ∑ v ∈ ((Finset.univ : Finset V).erase (M.vert ca)).erase (M.vert cb), n v :=
    Finset.sum_le_sum fun v _ => htwo v
  have k₁ := hge3 ca wa ha (Or.inl hwa) a₁ a₂
  have k₂ := hge3 cb wb hb (Or.inr hwb) b₁ b₂
  rw [Finset.sum_const, smul_eq_mul] at hrest
  have hna : n (M.vert ca) = 3 ∧ n (M.vert cb) = 3 := by omega
  have heq : ∀ v, v ≠ M.vert ca → v ≠ M.vert cb → n v = 2 := fun v hva hvb => by
    refine ((Finset.sum_eq_sum_iff_of_le fun v _ => htwo v).1 ?_ v
      (Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ _⟩⟩)).symm
    rw [Finset.sum_const, smul_eq_mul]
    omega
  refine ⟨ca, cb, a₁, a₂, b₁, b₂, ⟨wa, ha, hwa⟩, ⟨wb, hb, hwb⟩, fun z w hv hw h₁ h₂ => ?_,
    fun z hz => ?_⟩
  · have k₃ := hge3 z w hv hw h₁ h₂
    by_contra! hcon
    have hfour : ∀ c wc, M.vert wc = M.vert c → (M.face wc = fa ∨ M.face wc = fb) →
        M.face c = f₀ → M.face (M.flip c) = f₀ → M.vert z = M.vert c → z ≠ c →
        4 ≤ n (M.vert c) := by
      intro c wc hvc hwc hc₁ hc₂ e hzc
      obtain rfl := h.disc_vertex_inj w wc hw hwc (hv.trans (e.trans hvc.symm))
      obtain ⟨p₁, p₂, p₃⟩ := hthree c w hvc hwc hc₁ hc₂
      obtain ⟨q₁, q₂, -⟩ := hthree z w hv hw h₁ h₂
      refine le_trans (le_of_eq ?_) (hge c w {z, c, w, M.rot w} hvc ?_)
      · simp [p₁, p₂, p₃, q₁, q₂, hzc]
      · simp [hvc, e, M.vert_rot_eq]
    by_cases ea : M.vert z = M.vert ca
    · have := hfour ca wa ha (Or.inl hwa) a₁ a₂ ea hcon.1
      omega
    by_cases eb : M.vert z = M.vert cb
    · have := hfour cb wb hb (Or.inr hwb) b₁ b₂ eb hcon.2
      omega
    have := heq _ ea eb
    omega
  · have hva : M.vert z ≠ M.vert ca := fun e => (hz wa (ha.trans e.symm)).1 hwa
    have hvb : M.vert z ≠ M.vert cb := fun e => (hz wb (hb.trans e.symm)).2 hwb
    have h' := heq _ hva hvb
    rw [show n (M.vert z) = Function.minimalPeriod M.rot z from M.card_darts_at_vert z] at h'
    have := Function.iterate_minimalPeriod (f := ⇑M.rot) (x := z)
    rwa [h'] at this

/-- An ordinary 2-cell at an edge `e` from one disc to the other contains another side of an edge
between ordinary 2-cells. -/
theorem exists_opposite_ordinary (h : IsAnnularMap M fa fb)
    (hall : ∀ z, ∃ w, M.vert w = M.vert z ∧ (M.face w = fa ∨ M.face w = fb)) {e : D}
    (hends : ∀ w w', M.vert w = M.vert e → M.vert w' = M.vert (M.flip e) →
      (M.face w = fa ∨ M.face w = fb) → (M.face w' = fa ∨ M.face w' = fb) →
      (M.face w = fa ↔ M.face w' = fb)) :
    ∃ x, x ≠ e ∧ M.face x = M.face e ∧ M.face (M.flip x) ≠ fa ∧ M.face (M.flip x) ≠ fb := by
  classical
  by_contra! hno
  set s := M.rot⁻¹ * M.flip with hs
  let P : D → Prop := fun z => ∃ w, M.vert w = M.vert z ∧ M.face w = fa
  have key : ∀ n, (s ^ (n + 1)) e ≠ e ∧ M.face ((s ^ (n + 1)) e) = M.face e ∧
      (P ((s ^ (n + 1)) e) ↔ P (s e)) := by
    have hse : P (s e) ↔ ¬ P e := by
      obtain ⟨w, hw, hwd⟩ := hall e
      obtain ⟨w', hw', hwd'⟩ := hall (M.flip e)
      have hP : ∀ {x v}, M.vert v = M.vert x → (M.face v = fa ∨ M.face v = fb) →
          (P x ↔ M.face v = fa) := fun {x v} hv hvd =>
        ⟨fun ⟨u, hu, eu⟩ => by
          rwa [← h.disc_vertex_inj u v (Or.inl eu) hvd (hu.trans hv.symm)], fun eu => ⟨v, hv, eu⟩⟩
      rw [hP (hw'.trans (face_step M e).2.symm) hwd', hP hw hwd]
      have p := hends w w' hw hw' hwd hwd'
      rcases hwd with k | k
      · exact iff_of_false (fun k' => h.ne (k'.symm.trans (p.1 k))) (not_not.2 k)
      · exact iff_of_true (hwd'.resolve_right fun k' => h.ne ((p.2 k').symm.trans k))
          fun k' => h.ne (k'.symm.trans k)
    intro n
    induction n with
    | zero =>
      simp only [zero_add, pow_one]
      refine ⟨fun k => ?_, (face_step M e).1, trivial⟩
      rw [k] at hse
      exact iff_not_self hse
    | succ n ih =>
      obtain ⟨hne, hf, hP⟩ := ih
      set x := (s ^ (n + 1)) e with hx
      have hpow : (s ^ (n + 1 + 1)) e = s x := by rw [pow_succ', Perm.mul_apply]
      have hstep : P (s x) ↔ P x := by
        have hd := hno x hne hf
        have hd' : M.face (M.flip x) = fa ∨ M.face (M.flip x) = fb := by
          by_contra k
          exact k (Or.inr (hd fun k' => k (Or.inl k')))
        have hnext := face_step M (M.flip x)
        rw [M.flip_flip] at hnext
        constructor
        · rintro ⟨w, hw, ew⟩
          obtain rfl := h.disc_vertex_inj w (M.flip x) (Or.inl ew) hd'
            (hw.trans (face_step M x).2)
          exact ⟨_, hnext.2, hnext.1.trans ew⟩
        · rintro ⟨w, hw, ew⟩
          obtain rfl := h.disc_vertex_inj w _ (Or.inl ew) (hnext.1 ▸ hd') (hw.trans hnext.2.symm)
          exact ⟨M.flip x, (face_step M x).2.symm, hnext.1.symm.trans ew⟩
      rw [hpow]
      refine ⟨fun k => ?_, (face_step M x).1.trans hf, hstep.trans hP⟩
      have := hstep.trans hP
      rw [k, hse] at this
      exact iff_not_self this
  obtain ⟨n, hn⟩ : ∃ n, (s ^ (n + 1)) e = e :=
    ⟨orderOf s - 1, by
      rw [Nat.sub_add_cancel (orderOf_pos s), pow_orderOf_eq_one]
      rfl⟩
  exact (key n).1 hn

end IsAnnularMap

end ShortProofs.TuraevViroExtended
