/-
Rooted gluings lose a vertex with a pillow for its star.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.ThickeningMoves

/-!
# Removing the corner of a pillow

Two tetrahedra with three common faces around a vertex and a further one beyond the fourth face
become, by a 2–3 move at that face, four tetrahedra around the vertex.  A 4–1 move removes it.
If nothing is beyond the fourth face the two tetrahedra are a piece of which every vertex has a
negative deficit, so no root.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' τ : Type}

/-- At every root there are at least twice as many corners as edges: no root is spherical. -/
def RootsNonneg (X : Rooted) : Prop :=
  ∀ r ∈ X.2.2, 2 * Nat.card (X.2.1.EdgeFrom r) ≤ Nat.card (X.2.1.CornerAt r)

/-- The numbers of corners and edges at a vertex compared through the deficit. -/
theorem two_mul_edgeFrom_le_iff_deficit [Fintype σ] (K : TetrahedralGluing σ) (v : K.EndPair) :
    2 * Nat.card (K.EdgeFrom v) ≤ Nat.card (K.CornerAt v) ↔ 0 ≤ K.deficit v := by
  classical
  rw [deficit]
  let := Fintype.ofFinite K.EndPair
  have he : ∀ e : K.EndPair, K.tail e = v ∧ e ≠ v ↔ K.tail e = v ∧ K.tail e ≠ e := fun e =>
    and_congr_right fun h => by rw [h]; exact ne_comm
  rw [Nat.subtype_card (Finset.univ.filter fun c : σ × Fin 4 => K.endPair (c.1, c.2, c.2) = v)
      (fun c => by simp),
    Nat.subtype_card (Finset.univ.filter fun e : K.EndPair => K.tail e = v ∧ K.tail e ≠ e)
      (fun e => by simp [he]), Finset.sum_boole, Finset.sum_boole]
  omega

/-- A gluing can lose a vertex by rooted moves. -/
def CanShrink (X : Rooted) : Prop :=
  ∃ Y, RootedEquivalent X Y ∧ Nat.card Y.2.1.Vertices < Nat.card X.2.1.Vertices

/-- Whether a vertex can be lost passes to an equivalent gluing with as many vertices. -/
theorem CanShrink.of_equivalent {X Y : Rooted} (hY : CanShrink Y) (h : RootedEquivalent X Y)
    (he : Nat.card X.2.1.Vertices = Nat.card Y.2.1.Vertices) : CanShrink X :=
  let ⟨Z, hZ, hlt⟩ := hY
  ⟨Z, h.trans _ _ _ hZ, hlt.trans_eq he.symm⟩

/-- Four tetrahedra glued around a common corner are, after relabelling, the cones of a 4–1
move. -/
theorem exists_relabel_eq_coneTetrahedra (K : TetrahedralGluing σ) (g : Fin 4 → σ)
    (hg : Function.Injective g) (f : Fin 4 → Perm (Fin 4))
    (h : ∀ k l : Fin 4, k ≠ l →
      K.partner (g k, f k l) = (g l, f l k) ∧
        K.vertexMap (g k, f k l) * f k = f l * swap k l) :
    ∃ (τ : Type) (e : σ ≃ τ ⊕ Fin 4) (π : σ → Perm (Fin 4)) (C : Context τ (Fin 4)),
      K.relabel e π = Patch.coneTetrahedra.assemble C ∧
        ∀ k, e (g k) = .inr k ∧ π (g k) = (f k)⁻¹ := by
  classical
  let e' : {s : σ // ∀ k, s ≠ g k} ⊕ Fin 4 ≃ σ := Equiv.ofBijective (Sum.elim Subtype.val g) ⟨by
      rintro (p | i) (q | j) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd h (p.2 j)
      · exact absurd h.symm (q.2 i)
      · exact congrArg Sum.inr (hg h), fun s => by
      by_cases hs : ∀ k, s ≠ g k
      · exact ⟨.inl ⟨s, hs⟩, rfl⟩
      · push Not at hs
        obtain ⟨k, rfl⟩ := hs
        exact ⟨.inr k, rfl⟩⟩
  let π : σ → Perm (Fin 4) := fun s => Sum.elim (fun _ => 1) (fun k => (f k)⁻¹) (e'.symm s)
  have he : ∀ k, e'.symm (g k) = .inr k := fun k => e'.symm_apply_eq.2 rfl
  have hπ : ∀ k, π (g k) = (f k)⁻¹ := fun k => by simp [π, he]
  have key : ∀ i j, Patch.coneTetrahedra.partner (.inl i) = .inl j →
      ∃ k l : Fin 4, k ≠ l ∧ i = (k, l) ∧ j = (l, k) ∧
        Patch.coneTetrahedra.map (.inl i) = swap k l := by
    decide +kernel
  obtain ⟨C, hC⟩ := Patch.coneTetrahedra.exists_eq_assemble (K.relabel e'.symm π) fun i j hi => by
    obtain ⟨k, l, hkl, rfl, rfl, hm⟩ := key i j hi
    have hs : e'.symm.symm (.inr k) = g k := rfl
    obtain ⟨h1, h2⟩ := h k l hkl
    simp only [TetrahedralGluing.relabel, hs, hπ, he, inv_inv, h1, hm]
    refine ⟨by simp, ?_⟩
    rw [mul_assoc, h2]
    simp
  exact ⟨_, e'.symm, π, C, hC, fun k => ⟨he k, hπ k⟩⟩

open Patch in
/-- A vertex with four tetrahedra around it as in a 1–4 move, and others elsewhere, can be lost
unless it is a root. -/
theorem canShrink_of_cones {K : TetrahedralGluing σ} {S : Set K.EndPair} (hK : K.IsRooted S)
    (g : Fin 4 → σ) (hg : Function.Injective g) (f : Fin 4 → Perm (Fin 4))
    (h : ∀ k l : Fin 4, k ≠ l →
      K.partner (g k, f k l) = (g l, f l k) ∧
        K.vertexMap (g k, f k l) * f k = f l * swap k l)
    (hw : K.cornerClass (g 0, f 0 0) ∉ S) (hout : ∃ s, ∀ k, s ≠ g k) :
    CanShrink ⟨σ, K, S⟩ := by
  obtain ⟨τ, e, π, C, hC, hek⟩ := exists_relabel_eq_coneTetrahedra K g hg f h
  obtain ⟨s, hs⟩ := hout
  have : Nonempty τ := by
    rcases he : e s with s' | k
    · exact ⟨s'⟩
    · exact absurd (e.injective (he.trans (hek k).1.symm)) (hs k)
  have hstep : RootedEquivalent ⟨σ, K, S⟩ ⟨_, K.relabel e π, K.relabelEndPair e π '' S⟩ :=
    Relation.EqvGen.rel _ _ (.relabel K S e π)
  have hroot := hstep.isRooted_iff.1 hK
  have hcard := card_vertices_relabel K e π
  have hc : (K.relabel e π).cornerClass (.inr 0, 0) ∉ K.relabelEndPair e π '' S := by
    rintro ⟨r, hr, he⟩
    have e0 := cornerClass_relabel K e π (g 0, f 0 0)
    simp only [(hek 0).1, (hek 0).2, Perm.coe_inv, Equiv.symm_apply_apply] at e0
    rw [e0, EmbeddingLike.apply_eq_iff_eq] at he
    exact hw (he ▸ hr)
  revert hroot hcard hc hstep
  generalize K.relabelEndPair e π '' S = S'
  revert S'
  rw [hC]
  intro S' hstep hroot hcard hc
  have : Finite (τ ⊕ Fin 4) := hroot.finite
  have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 4))
  have hcentre : (coneTetrahedra.assemble C).cornerClass (.inr 0, 0) =
      coneReplacement.transfer C (.inr none) := rfl
  have himg : coneReplacement.oldClass C '' (coneReplacement.oldClass C ⁻¹' S') = S' := by
    refine Set.image_preimage_eq_of_subset fun r hr => ?_
    obtain ⟨u | k, rfl⟩ := coneReplacement.transfer_surjective C r
    · exact ⟨u, rfl⟩
    · have key : ∀ k, IsVertexPair (coneReplacement.extra k) → k = none := by decide +kernel
      obtain rfl := key k
        ((coneReplacement.transfer_inr_isVertex C k).1 (hroot.isVertex _ hr))
      exact absurd (hcentre ▸ hr) hc
  refine ⟨⟨_, tetrahedron.assemble C, coneReplacement.oldClass C ⁻¹' S'⟩,
    hstep.trans _ _ _ (.symm _ _ ?_), ?_⟩
  · have hcone : RootedEquivalent ⟨_, tetrahedron.assemble C, coneReplacement.oldClass C ⁻¹' S'⟩
        ⟨_, coneTetrahedra.assemble C,
          coneReplacement.oldClass C '' (coneReplacement.oldClass C ⁻¹' S')⟩ :=
      Relation.EqvGen.rel _ _ (.cone C _)
    rwa [himg] at hcone
  · change Nat.card (tetrahedron.assemble C).Vertices < Nat.card K.Vertices
    rw [← hcard, card_vertices_cone]
    exact Nat.lt_succ_self _

open Patch in
/-- The corner of a pillow with a further tetrahedron beyond it and one elsewhere can be lost
unless it is a root. -/
theorem canShrink_of_pillow {K : TetrahedralGluing σ} {S : Set K.EndPair} (hK : K.IsRooted S)
    {t t' : σ} (htt : t ≠ t') {a : Fin 4} {M : Perm (Fin 4)}
    (hM : ∀ c, c ≠ a → K.partner (t, c) = (t', M c) ∧ K.vertexMap (t, c) = M)
    (hne : (K.partner (t, a)).1 ≠ t) (hne' : (K.partner (t, a)).1 ≠ t')
    (hout : ∃ s, s ≠ t ∧ s ≠ t' ∧ s ≠ (K.partner (t, a)).1)
    (hw : K.cornerClass (t, a) ∉ S) : CanShrink ⟨σ, K, S⟩ := by
  obtain ⟨τ, e, π, C, hC, e0, p0, e1, -⟩ :=
    K.exists_relabel_eq_twoBipyramid a hne (swap a 3) (swap_apply_left a 3)
  set u := (K.partner (t, a)).1
  obtain ⟨s, hst, hst', hsu⟩ := hout
  have hinl : ∀ x, x ≠ t → x ≠ u → ∃ x', e x = .inl x' := by
    intro x hx hxu
    rcases h : e x with x' | i
    · exact ⟨x', rfl⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact absurd (e.injective (h.trans e0.symm)) hx
      · exact absurd (e.injective (h.trans e1.symm)) hxu
  obtain ⟨t₁, ht₁⟩ := hinl t' htt.symm hne'.symm
  obtain ⟨s₁, hs₁⟩ := hinl s hst hsu
  set F : Perm (Fin 4) := π t' * M * (swap a 3)⁻¹ with hF
  have hface : ∀ k : Fin 3,
      (K.relabel e π).partner (.inr 0, k.castSucc) = (.inl t₁, F k.castSucc) ∧
        (K.relabel e π).vertexMap (.inr 0, k.castSucc) = F := by
    intro k
    have hc : (swap a 3)⁻¹ k.castSucc ≠ a := fun h => by
      have := congrArg (swap a 3) h
      simp at this
      exact Fin.castSucc_ne_last k this
    have hs : e.symm (.inr 0) = t := e.symm_apply_eq.2 e0.symm
    obtain ⟨h1, h2⟩ := hM _ hc
    simp only [TetrahedralGluing.relabel, hs, p0, h1, h2, ht₁, hF, Perm.mul_apply, and_self]
  have hstep : RootedEquivalent ⟨σ, K, S⟩ ⟨_, K.relabel e π, K.relabelEndPair e π '' S⟩ :=
    Relation.EqvGen.rel _ _ (.relabel K S e π)
  have hroot := hstep.isRooted_iff.1 hK
  have hcard := card_vertices_relabel K e π
  have hc : (K.relabel e π).cornerClass (.inr 0, 3) ∉ K.relabelEndPair e π '' S := by
    rintro ⟨r, hr, he⟩
    have h0 := cornerClass_relabel K e π (t, a)
    simp only [e0, p0, swap_apply_left] at h0
    rw [h0, EmbeddingLike.apply_eq_iff_eq] at he
    exact hw (he ▸ hr)
  revert hroot hcard hc hstep hface
  generalize K.relabelEndPair e π '' S = S'
  revert S'
  rw [hC]
  intro S' hface hstep hroot hcard hc
  have : Finite (τ ⊕ Fin 2) := hroot.finite
  have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
  have hmove : RootedEquivalent ⟨_, twoBipyramid.assemble C, S'⟩
      ⟨_, threeBipyramid.assemble C, bipyramidReplacement.oldClass C '' S'⟩ :=
    Relation.EqvGen.rel _ _ (.move C S')
  refine CanShrink.of_equivalent ?_ (hstep.trans _ _ _ hmove)
    (hcard.symm.trans (card_vertices_move C).symm)
  obtain ⟨-, -, m3, m4⟩ := isMove23_bipyramid C
  let g : Fin 4 → τ ⊕ Fin 3 := Fin.lastCases (.inl t₁) fun k => .inr k
  let f : Fin 4 → Perm (Fin 4) := Fin.lastCases F fun k => swap k.castSucc 3
  have gk : ∀ k : Fin 3, g k.castSucc = .inr k := fun k => Fin.lastCases_castSucc k
  have fk : ∀ k : Fin 3, f k.castSucc = swap k.castSucc 3 := fun k => Fin.lastCases_castSucc k
  have g3 : g 3 = .inl t₁ := Fin.lastCases_last
  have f3 : f 3 = F := Fin.lastCases_last
  have hside : ∀ k : Fin 3, (threeBipyramid.assemble C).partner (.inr k, k.castSucc) =
        (.inl t₁, F k.castSucc) ∧
      (threeBipyramid.assemble C).vertexMap (.inr k, k.castSucc) = F := by
    intro k
    obtain ⟨h1, h2⟩ := m4 (.inr 0, k.castSucc) fun _ => Fin.castSucc_ne_last k
    obtain ⟨f1, f2⟩ := hface k
    rw [f1] at h1 h2
    rw [f2] at h2
    have hmod : (⟨(k.castSucc : Fin 4).val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp only [move23Face, if_true, hmod] at h1 h2
    exact ⟨h1, by simpa using h2⟩
  refine canShrink_of_cones (hmove.isRooted_iff.1 hroot) g ?_ f ?_ ?_ ⟨.inl s₁, ?_⟩
  · intro i j h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => exact absurd (g3.symm.trans (h.trans (gk j))) Sum.inl_ne_inr
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd ((gk i).symm.trans (h.trans g3)) Sum.inr_ne_inl
      | cast j => rw [gk, gk] at h; rw [Sum.inr_injective h]
  · intro k l hkl
    induction k using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last => exact absurd rfl hkl
      | cast l =>
        rw [show (Fin.last 3 : Fin 4) = 3 from rfl, g3, f3, gk, fk]
        obtain ⟨h1, h2⟩ := hside l
        have p1 : (threeBipyramid.assemble C).partner (.inl t₁, F l.castSucc) =
            (.inr l, l.castSucc) := by
          rw [← h1, TetrahedralGluing.partner_partner]
        refine ⟨p1.trans (by simp), ?_⟩
        have p2 : (threeBipyramid.assemble C).vertexMap (.inl t₁, F l.castSucc) = F⁻¹ := by
          rw [← h1, TetrahedralGluing.vertexMap_partner, h2]
        rw [p2, inv_mul_cancel, swap_comm, swap_mul_self]
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        rw [show (Fin.last 3 : Fin 4) = 3 from rfl, g3, f3, gk, fk, swap_apply_right]
        obtain ⟨h1, h2⟩ := hside k
        exact ⟨h1, by rw [h2]⟩
      | cast l =>
        have hkl' : k ≠ l := fun h => hkl (by rw [h])
        have key : ∀ k l : Fin 3, k ≠ l →
            swap k.castSucc (3 : Fin 4) l.castSucc = l.castSucc ∧
              swap l.castSucc (3 : Fin 4) k.castSucc = k.castSucc ∧
              swap k.castSucc l.castSucc * swap k.castSucc (3 : Fin 4) =
                swap l.castSucc 3 * swap k.castSucc l.castSucc := by decide +kernel
        obtain ⟨a1, a2, a3⟩ := key k l hkl'
        obtain ⟨h1, h2⟩ := m3 k l hkl'
        rw [gk, gk, fk, fk, a1, a2]
        exact ⟨h1, by rw [h2]; exact a3⟩
  · rintro ⟨r, hr, he⟩
    have h0 : g 0 = .inr 0 ∧ f 0 0 = 3 := ⟨gk 0, (congrArg (· 0) (fk 0)).trans (by decide)⟩
    have hlab : bipyramidTally.label (0, 3) = some (0, 3) := by decide +kernel
    rw [h0.1, h0.2, cornerClass_label C bipyramidTally (0, 3) hlab] at he
    exact hc (bipyramidReplacement.oldClass_injective C rfl he ▸ hr)
  · intro k
    induction k using Fin.lastCases with
    | last =>
      rw [show (Fin.last 3 : Fin 4) = 3 from rfl, g3]
      intro h
      exact hst' (e.injective (hs₁.trans ((congrArg Sum.inl (Sum.inl_injective h)).trans ht₁.symm)))
    | cast k => simp [gk]

/-- Every vertex of two tetrahedra glued along all their faces has a negative deficit. -/
theorem card_cornerAt_lt_of_double [Finite σ] {K : TetrahedralGluing σ} {t t' : σ} (htt : t ≠ t')
    {a : Fin 4} {M : Perm (Fin 4)}
    (hM : ∀ c, c ≠ a → K.partner (t, c) = (t', M c) ∧ K.vertexMap (t, c) = M)
    (hu : (K.partner (t, a)).1 = t') {r : K.EndPair}
    (hl : K.Linked (K.cornerClass (t, a)) r) (hr : r ≠ K.cornerClass (t, a)) :
    Nat.card (K.CornerAt r) < 2 * Nat.card (K.EdgeFrom r) := by
  classical
  let In : σ → Prop := fun s => s = t ∨ s = t'
  have hback : ∀ c, c ≠ a → K.partner (t', M c) = (t, c) := fun c hc => by
    rw [← (hM c hc).1, K.partner_partner]
  have hua : (K.partner (t, a)).2 = M a := by
    obtain ⟨c, hc⟩ := M.surjective (K.partner (t, a)).2
    by_contra hne
    have hca : c ≠ a := fun h => hne (by rw [← hc, h])
    have := congrArg K.partner (show K.partner (t, a) = (t', M c) from Prod.ext hu hc.symm)
    rw [K.partner_partner, hback c hca] at this
    exact hca (congrArg Prod.snd this).symm
  have hpart : ∀ s b, In s → In (K.partner (s, b)).1 := by
    rintro s b (rfl | rfl)
    · by_cases hb : b = a
      · exact .inr (hb ▸ hu)
      · exact .inr (congrArg Prod.fst (hM b hb).1)
    · obtain ⟨c, rfl⟩ := M.surjective b
      by_cases hc : c = a
      · have h := congrArg K.partner (Prod.ext hu hua : K.partner (t, a) = (s, M a))
        rw [K.partner_partner] at h
        rw [hc, ← h]
        exact .inl rfl
      · rw [hback c hc]
        exact .inl rfl
  -- the vertices of the two tetrahedra have no other corners
  have hclass : ∀ {x y}, Relation.EqvGen K.PairGlued x y → (In x.1 ↔ In y.1) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨b, -, -, rfl⟩ := h
      refine ⟨hpart _ _, fun h => ?_⟩
      have h' := hpart _ (K.partner (x.1, b)).2 h
      rw [show ((K.partner (x.1, b)).1, (K.partner (x.1, b)).2) = K.partner (x.1, b) from rfl,
        K.partner_partner] at h'
      exact h'
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  have hcorner : ∀ c c' : σ × Fin 4, K.cornerClass c = K.cornerClass c' → (In c.1 ↔ In c'.1) :=
    fun c c' h => hclass (Quot.eqvGen_exact h)
  obtain ⟨c₀, hc₀, hc₀r⟩ : ∃ c, In c.1 ∧ K.cornerClass c = r := by
    suffices key : ∀ x y, K.Linked x y →
        ((∃ c, In c.1 ∧ K.cornerClass c = x) ↔ ∃ c, In c.1 ∧ K.cornerClass c = y) from
      (key _ _ hl).1 ⟨(t, a), .inl rfl, rfl⟩
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨s, i, j, rfl, rfl⟩ := h
      exact ⟨fun ⟨c, hc, he⟩ => ⟨(s, j), (hcorner c (s, i) he).1 hc, rfl⟩,
        fun ⟨c, hc, he⟩ => ⟨(s, i), (hcorner c (s, j) he).1 hc, rfl⟩⟩
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  -- a side face takes each corner of the first tetrahedron to the second
  have hcl : ∀ x, K.cornerClass (t', M x) = K.cornerClass (t, x) := fun x => by
    obtain ⟨c, hca, hcx⟩ : ∃ c : Fin 4, c ≠ a ∧ c ≠ x :=
      (by decide : ∀ a x : Fin 4, ∃ c : Fin 4, c ≠ a ∧ c ≠ x) a x
    have h := K.endPair_map (t := t) hcx hcx
    rw [(hM c hca).1, (hM c hca).2] at h
    exact h
  let A := {x : Fin 4 // K.cornerClass (t, x) = r}
  have hAa : ∀ x : A, x.1 ≠ a := fun x h => hr (by rw [← x.2, h])
  have hF : Nat.card (K.CornerAt r) ≤ Nat.card (A ⊕ A) := by
    refine Nat.card_le_card_of_surjective (Sum.elim (fun x => ⟨(t, x.1), x.2⟩)
      fun x => ⟨(t', M x.1), (hcl x.1).trans x.2⟩) fun ⟨⟨s, i⟩, hi⟩ => ?_
    rcases (hcorner (s, i) c₀ (hi.trans hc₀r.symm)).2 hc₀ with h | h <;> dsimp only at h <;>
      subst h
    · exact ⟨.inl ⟨i, hi⟩, rfl⟩
    · obtain ⟨x, rfl⟩ := M.surjective i
      exact ⟨.inr ⟨x, (hcl x).symm.trans hi⟩, rfl⟩
  -- the edges to the corner of the pillow are different
  let P : Fin 4 → σ × Fin 4 × Fin 4 → Prop := fun x y => y = (t, x, a) ∨ y = (t', M x, M a)
  have hP : ∀ {x : Fin 4} {y z}, Relation.EqvGen K.PairGlued y z → (P x y ↔ P x z) := by
    intro x y z h
    induction h with
    | rel y z h =>
      obtain ⟨b, hb1, hb2, rfl⟩ := h
      constructor
      · rintro (rfl | rfl)
        · exact .inr (by simp [(hM b hb2).1, (hM b hb2).2])
        · obtain ⟨c, rfl⟩ := M.surjective b
          have hc : c ≠ a := fun h => hb2 (by rw [h])
          refine .inl ?_
          have hm : K.vertexMap (t', M c) = M⁻¹ := by
            rw [← (hM c hc).1, K.vertexMap_partner, (hM c hc).2]
          simp [hback c hc, hm]
      · intro hz
        have hv : K.vertexMap (K.partner (y.1, b)) = (K.vertexMap (y.1, b))⁻¹ :=
          K.vertexMap_partner _
        obtain ⟨p, i, j⟩ := y
        dsimp only at hz hv hb1 hb2 ⊢
        rcases hz with hz | hz <;> simp only [Prod.mk.injEq] at hz <;> obtain ⟨h1, h2, h3⟩ := hz
        · have hd : (K.partner (p, b)).2 ≠ a := fun e => hb2 ((K.vertexMap (p, b)).injective
            (((K.vertexMap_self _).trans e).trans h3.symm))
          obtain ⟨hp, hq⟩ := hM _ hd
          rw [← h1, show ((K.partner (p, b)).1, (K.partner (p, b)).2) = K.partner (p, b) from rfl,
            K.partner_partner] at hp
          rw [← h1, show ((K.partner (p, b)).1, (K.partner (p, b)).2) = K.partner (p, b) from rfl,
            hv] at hq
          refine .inr ?_
          have hpp := congrArg Prod.fst hp
          dsimp only at hpp
          rw [← hq, ← h2, ← h3]
          simp [hpp]
        · obtain ⟨c, hc⟩ := M.surjective (K.partner (p, b)).2
          have hd : c ≠ a := fun e => hb2 ((K.vertexMap (p, b)).injective
            (((K.vertexMap_self _).trans (hc.symm.trans (congrArg M e))).trans h3.symm))
          have hp := hback c hd
          rw [← h1, hc, show ((K.partner (p, b)).1, (K.partner (p, b)).2) = K.partner (p, b) from rfl,
            K.partner_partner] at hp
          have hq := (hM c hd).2
          rw [← hp] at hq
          rw [hq] at h2 h3
          refine .inl ?_
          have hpp := congrArg Prod.fst hp
          dsimp only at hpp
          rw [hpp, M.injective h2, M.injective h3]
    | refl y => rfl
    | symm y z _ ih => exact ih.symm
    | trans y z v _ _ ih ih' => exact ih.trans ih'
  obtain ⟨x₀, hx₀⟩ : ∃ x, K.cornerClass (t, x) = r := by
    obtain ⟨s, i⟩ := c₀
    rcases hc₀ with h | h <;> dsimp only at h <;> subst h
    · exact ⟨i, hc₀r⟩
    · obtain ⟨x, rfl⟩ := M.surjective i
      exact ⟨x, (hcl x).symm.trans hc₀r⟩
  obtain ⟨y, hya, hyx⟩ : ∃ y : Fin 4, y ≠ a ∧ y ≠ x₀ :=
    (by decide : ∀ a x : Fin 4, ∃ c : Fin 4, c ≠ a ∧ c ≠ x) a x₀
  have edge : ∀ i j, i ≠ j → K.cornerClass (t, i) = r →
      K.tail (K.endPair (t, i, j)) = r ∧ K.endPair (t, i, j) ≠ r := fun i j hij hi =>
    ⟨hi, fun h => hij ((K.isVertexPair_iff_of_eq (h.trans hi.symm)).2 rfl)⟩
  let E : Option A → K.EdgeFrom r := fun o =>
    o.elim ⟨_, edge x₀ y hyx.symm hx₀⟩ fun x => ⟨_, edge x.1 a (hAa x) x.2⟩
  have hEv : ∀ (x : A) z, (E (some x)).1 = K.endPair z → P x.1 z := fun x z h =>
    (hP (Quot.eqvGen_exact h)).1 (.inl rfl)
  have hE : Function.Injective E := by
    rintro (_ | x) (_ | z) h
    · rfl
    · rcases hEv z (t, x₀, y) (congrArg Subtype.val h).symm with h' | h'
      · exact absurd (congrArg (·.2.2) h') hya
      · exact absurd (congrArg Prod.fst h') htt
    · rcases hEv x (t, x₀, y) (congrArg Subtype.val h) with h' | h'
      · exact absurd (congrArg (·.2.2) h') hya
      · exact absurd (congrArg Prod.fst h') htt
    · rcases hEv x (t, z.1, a) (congrArg Subtype.val h) with h' | h'
      · exact congrArg some (Subtype.ext (congrArg (·.2.1) h').symm)
      · exact absurd (congrArg Prod.fst h') htt
  have hV := Nat.card_le_card_of_injective E hE
  rw [Finite.card_option] at hV
  rw [Nat.card_sum] at hF
  omega

open Patch in
/-- In a rooted gluing without spherical roots the corner of a pillow can be lost unless it is a
root. -/
theorem canShrink_pillow {K : TetrahedralGluing σ} {S : Set K.EndPair} (hK : K.IsRooted S)
    (h0 : RootsNonneg ⟨σ, K, S⟩) {t t' : σ} (htt : t ≠ t') {a : Fin 4} {M : Perm (Fin 4)}
    (hM : ∀ c, c ≠ a → K.partner (t, c) = (t', M c) ∧ K.vertexMap (t, c) = M)
    (hw : K.cornerClass (t, a) ∉ S) : CanShrink ⟨σ, K, S⟩ := by
  classical
  have := hK.finite
  by_cases hu : (K.partner (t, a)).1 = t'
  · obtain ⟨r, hr, hl⟩ := hK.exists_root (t, a)
    have h : 2 * Nat.card (K.EdgeFrom r) ≤ Nat.card (K.CornerAt r) := h0 r hr
    have := card_cornerAt_lt_of_double htt hM hu hl fun h => hw (h ▸ hr)
    omega
  have hne : (K.partner (t, a)).1 ≠ t := fun h => by
    have hb : (K.partner (t, a)).2 ≠ a := fun e => K.partner_ne (t, a) (Prod.ext h e)
    have e := K.partner_partner (t, a)
    rw [show K.partner (t, a) = (t, (K.partner (t, a)).2) from Prod.ext h rfl, (hM _ hb).1] at e
    exact htt (congrArg Prod.fst e).symm
  -- thicken the tetrahedron beyond
  set u := (K.partner (t, a)).1
  obtain ⟨τ, e, π, C, hC, e0, p0, hπ⟩ := K.exists_relabel_eq_tetrahedron u 1
  have hπ1 : ∀ s, π s = 1 := fun s => by
    by_cases h : s = u
    · rw [h, p0]
    · exact hπ s h
  have hinl : ∀ x, x ≠ u → ∃ x', e x = .inl x' := by
    intro x hx
    rcases h : e x with x' | i
    · exact ⟨x', rfl⟩
    · exact absurd (e.injective (h.trans ((congrArg Sum.inr (Subsingleton.elim i 0)).trans
        e0.symm))) hx
  obtain ⟨t₁, ht₁⟩ := hinl t (Ne.symm hne)
  obtain ⟨t₁', ht₁'⟩ := hinl t' (Ne.symm hu)
  have htt₁ : t₁ ≠ t₁' := fun h => htt (e.injective (by rw [ht₁, ht₁', h]))
  have : Nonempty τ := ⟨t₁⟩
  have hMr : ∀ c, c ≠ a → (K.relabel e π).partner (.inl t₁, c) = (.inl t₁', M c) ∧
      (K.relabel e π).vertexMap (.inl t₁, c) = M := by
    intro c hc
    have hs : e.symm (.inl t₁) = t := e.symm_apply_eq.2 ht₁.symm
    simp [TetrahedralGluing.relabel, hs, hπ1, (hM c hc).1, (hM c hc).2, ht₁']
  have hbeyond : ∃ i, ((K.relabel e π).partner (.inl t₁, a)).1 = .inr i := by
    have hs : e.symm (.inl t₁) = t := e.symm_apply_eq.2 ht₁.symm
    exact ⟨0, by simp [TetrahedralGluing.relabel, hs, hπ1, u, e0]⟩
  have hstep : RootedEquivalent ⟨σ, K, S⟩ ⟨_, K.relabel e π, K.relabelEndPair e π '' S⟩ :=
    Relation.EqvGen.rel _ _ (.relabel K S e π)
  have hroot := hstep.isRooted_iff.1 hK
  have hcard := card_vertices_relabel K e π
  have hc : (K.relabel e π).cornerClass (.inl t₁, a) ∉ K.relabelEndPair e π '' S := by
    rintro ⟨r, hr, he⟩
    have h0 := cornerClass_relabel K e π (t, a)
    simp only [ht₁, hπ1, Perm.one_apply] at h0
    rw [h0, EmbeddingLike.apply_eq_iff_eq] at he
    exact hw (he ▸ hr)
  revert hroot hcard hc hstep hMr hbeyond
  generalize K.relabelEndPair e π '' S = S'
  revert S'
  rw [hC]
  intro S' hMr hbeyond hstep hroot hcard hc
  have : Finite (τ ⊕ Fin 1) := hroot.finite
  have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 1))
  have hthick := rootedEquivalent_thick C hroot.isVertex
  refine CanShrink.of_equivalent ?_ (hstep.trans _ _ _ hthick)
    (hcard.symm.trans (card_vertices_thick C).symm)
  have hout : ∀ (x : τ) b, ∃ z : τ × Fin 4 ⊕ Fin 4,
      (tetrahedron.assemble C).partner (.inl x, b) = (tetrahedron.embed z).1 ∧
      (thickTetrahedron.assemble C).partner (.inl x, b) = (thickTetrahedron.embed z).1 ∧
      (tetrahedron.assemble C).vertexMap (.inl x, b) =
        (tetrahedron.embed z).2 * C.map (.inl (x, b)) ∧
      (thickTetrahedron.assemble C).vertexMap (.inl x, b) =
        (thickTetrahedron.embed z).2 * C.map (.inl (x, b)) := by
    intro x b
    obtain ⟨p1, p2⟩ := tetrahedron.assemble_embed C (.inl (x, b))
    obtain ⟨q1, q2⟩ := thickTetrahedron.assemble_embed C (.inl (x, b))
    exact ⟨C.partner (.inl (x, b)), p1, q1, by simpa [embed] using p2,
      by simpa [embed] using q2⟩
  have hpillow : ∀ c, c ≠ a →
      (thickTetrahedron.assemble C).partner (.inl t₁, c) = (.inl t₁', M c) ∧
        (thickTetrahedron.assemble C).vertexMap (.inl t₁, c) = M := by
    intro c hc
    obtain ⟨z, p1, q1, p2, q2⟩ := hout t₁ c
    obtain ⟨h1, h2⟩ := hMr c hc
    rw [h1] at p1
    rcases z with f | b
    · exact ⟨q1.trans (by simpa [embed] using p1.symm),
        q2.trans (by simpa [embed] using p2.symm.trans h2)⟩
    · simp [embed] at p1
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, ((thickTetrahedron.assemble C).partner (.inl t₁, a)).1 = .inr i := by
    obtain ⟨z, p1, q1, -, -⟩ := hout t₁ a
    obtain ⟨i, hi⟩ := hbeyond
    rw [p1] at hi
    rcases z with f | b
    · simp [embed] at hi
    · exact ⟨(thickTetrahedron.portFace b).1, by simp [q1, embed]⟩
  refine canShrink_of_pillow (t := .inl t₁) (t' := .inl t₁') (hthick.isRooted_iff.1 hroot)
    (by simpa using htt₁) hpillow (by rw [hi]; simp) (by rw [hi]; simp)
    ⟨.inr (i + 1), by simp, by simp, by rw [hi]; simp⟩ ?_
  rintro ⟨r, hr, he⟩
  have he' : thickReplacement.oldClass C r =
      thickReplacement.oldClass C ((tetrahedron.assemble C).cornerClass (.inl t₁, a)) := he
  exact hc (thickReplacement.oldClass_injective C rfl he' ▸ hr)

end TetrahedralGluing
