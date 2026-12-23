import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SubdivisionSide
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Vertex
import Mathlib.Topology.Connected.PathConnected

/-!
# Levels inside the stars of a subdivided three-manifold

Inside the open star of a face the middle level is path connected: a point is joined straight to
the midpoint of the centres of the face and of a nested face of the other side, and the nested
faces of the other side are joined by inclusions, above through the tetrahedra around the face,
below inside it.

## Main results

* `Canon.joinedIn_of_faceWeight`
* `Canon.isPathConnected_faceStar_level`
-/

noncomputable section

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
  {k : ℕ} {s t : Finset E}

section Pure

variable (hpure : ∀ r ∈ K.faces, ∃ q ∈ topFaces hK 3, r ⊆ q)
include hpure

omit [FiniteDimensional ℝ E] in
/-- Between two points whose faces of positive weight are nested the weights are affine. -/
theorem faceWeight_segment {x y : K.space}
    (hchain : ∀ s ∈ K.faces, ∀ t ∈ K.faces, (0 < faceWeight hK s x ∨ 0 < faceWeight hK s y) →
      (0 < faceWeight hK t x ∨ 0 < faceWeight hK t y) → s ⊆ t ∨ t ⊆ s)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) • (x : E) + u • (y : E) ∈ K.space ∧ ∀ r ∈ K.faces,
      faceWeight hK r ((1 - u) • (x : E) + u • (y : E)) =
        (1 - u) * faceWeight hK r x + u * faceWeight hK r y := by
  have h := faceWeight_combination hK hpure
    (l := fun r ↦ (1 - u) * faceWeight hK r x + u * faceWeight hK r y)
    (fun r _ ↦ add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) (faceWeight_nonneg hK))
      (mul_nonneg hu.1 (faceWeight_nonneg hK)))
    (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_faceWeight hK hpure x.2,
      sum_faceWeight hK hpure y.2]) ?_
  · simpa [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      sum_faceWeight_smul_faceCentre hK hpure x.2,
      sum_faceWeight_smul_faceCentre hK hpure y.2] using h
  · have hpos : ∀ r, 0 < (1 - u) * faceWeight hK r x + u * faceWeight hK r y →
        0 < faceWeight hK r x ∨ 0 < faceWeight hK r y := fun r h ↦ by
      contrapose! h
      rw [le_antisymm h.1 (faceWeight_nonneg hK), le_antisymm h.2 (faceWeight_nonneg hK)]
      simp
    exact fun a ha b hb ha' hb' ↦ hchain a ha b hb (hpos a ha') (hpos b hb')

omit [FiniteDimensional ℝ E] in
/-- Two points whose faces of positive weight are nested are joined by the segment on which the
weights are affine. -/
theorem joinedIn_of_faceWeight {x y : K.space} {S : Set K.space}
    (hchain : ∀ s ∈ K.faces, ∀ t ∈ K.faces, (0 < faceWeight hK s x ∨ 0 < faceWeight hK s y) →
      (0 < faceWeight hK t x ∨ 0 < faceWeight hK t y) → s ⊆ t ∨ t ⊆ s)
    (hS : ∀ z : K.space, ∀ u ∈ Icc (0 : ℝ) 1, (∀ r ∈ K.faces,
      faceWeight hK r z = (1 - u) * faceWeight hK r x + u * faceWeight hK r y) → z ∈ S) :
    JoinedIn S x y := by
  have key := fun u hu ↦ faceWeight_segment hK hpure hchain (u := u) hu
  refine ⟨⟨⟨fun u ↦ ⟨(1 - (u : ℝ)) • (x : E) + (u : ℝ) • (y : E), (key u u.2).1⟩, by fun_prop⟩,
    by simp, by simp⟩, fun u ↦ hS _ u u.2 (key u u.2).2⟩

omit [FiniteDimensional ℝ E] in
/-- The midpoint of the centres of two nested faces has weight one half on each. -/
theorem exists_midpoint (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊆ t ∨ t ⊆ s)
    (hne : s ≠ t) : ∃ y : K.space, ∀ r ∈ K.faces,
      faceWeight hK r y = if r = s ∨ r = t then 1 / 2 else 0 := by
  have h := faceWeight_combination hK hpure
    (l := fun r ↦ if r = s ∨ r = t then (1 / 2 : ℝ) else 0)
    (fun r _ ↦ by positivity) ?_ ?_
  · exact ⟨⟨_, h.1⟩, h.2⟩
  · have : hK.toFinset.filter (fun r ↦ r = s ∨ r = t) = {s, t} := by
      ext r
      simp only [Finset.mem_filter, Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
        and_iff_right_iff_imp]
      rintro (rfl | rfl) <;> assumption
    rw [← Finset.sum_filter, this, Finset.sum_pair hne]
    norm_num
  · intro a _ b _ ha hb
    have ha' : a = s ∨ a = t := by by_contra h; simp [h] at ha
    have hb' : b = s ∨ b = t := by by_contra h; simp [h] at hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [hst, Or.comm.1 hst]

omit [FiniteDimensional ℝ E] in
/-- If the faces of the other side that are nested with a face are joined by inclusions, the
middle level inside its star is path connected. -/
theorem isPathConnected_faceStar_level_of_reflTransGen [FiniteDimensional ℝ E]
    (hs : s ∈ sideFaces hK k)
    (hne : ∃ t ∈ K.faces, t ∉ sideFaces hK k ∧ (s ⊆ t ∨ t ⊆ s))
    (hjoin : ∀ t t', (t ∈ K.faces ∧ t ∉ sideFaces hK k ∧ (s ⊆ t ∨ t ⊆ s)) →
      (t' ∈ K.faces ∧ t' ∉ sideFaces hK k ∧ (s ⊆ t' ∨ t' ⊆ s)) → Relation.ReflTransGen
        (fun a b ↦ (a ∈ K.faces ∧ a ∉ sideFaces hK k ∧ (s ⊆ a ∨ a ⊆ s)) ∧
          (b ∈ K.faces ∧ b ∉ sideFaces hK k ∧ (s ⊆ b ∨ b ⊆ s)) ∧ (a ⊆ b ∨ b ⊆ a)) t t') :
    IsPathConnected (faceStar hK s ∩ sideHeight hK k ⁻¹' {1 / 2}) := by
  set S := faceStar hK s ∩ sideHeight hK k ⁻¹' {1 / 2} with hS
  obtain ⟨hsK, -⟩ := (mem_sideFaces hK).1 hs
  let N : Finset E → Prop := fun t ↦ t ∈ K.faces ∧ t ∉ sideFaces hK k ∧ (s ⊆ t ∨ t ⊆ s)
  have hmid : ∀ t, ∃ y : K.space, N t → ∀ r ∈ K.faces,
      faceWeight hK r y = if r = s ∨ r = t then 1 / 2 else 0 := fun t ↦ by
    by_cases h : N t
    · obtain ⟨y, hy⟩ := exists_midpoint hK hpure hsK h.1 h.2.2 fun h' ↦ h.2.1 (h' ▸ hs)
      exact ⟨y, fun _ ↦ hy⟩
    · obtain ⟨p, hp⟩ := openFace_nonempty (K.nonempty_of_mem_faces hsK)
      exact ⟨⟨p, openFace_subset_space hsK hp⟩, fun h' ↦ absurd h' h⟩
  choose m hm using hmid
  have hside : ∀ t, N t → ∑ r ∈ sideFaces hK k, faceWeight hK r (m t) = 1 / 2 := fun t ht ↦ by
    rw [Finset.sum_eq_single_of_mem s hs fun r hr hrs ↦ by
      rw [hm t ht r ((mem_sideFaces hK).1 hr).1, if_neg]
      rintro (rfl | rfl)
      exacts [hrs rfl, ht.2.1 hr]]
    simp [hm t ht s hsK]
  -- a segment between points of the level with nested positive faces stays in the level
  have hconv : ∀ x y : K.space, 0 < faceWeight hK s y → 0 < faceWeight hK s x →
      ∑ r ∈ sideFaces hK k, faceWeight hK r x = 1 / 2 →
      ∑ r ∈ sideFaces hK k, faceWeight hK r y = 1 / 2 →
      (∀ a ∈ K.faces, ∀ b ∈ K.faces, (0 < faceWeight hK a x ∨ 0 < faceWeight hK a y) →
        (0 < faceWeight hK b x ∨ 0 < faceWeight hK b y) → a ⊆ b ∨ b ⊆ a) → JoinedIn S x y := by
    intro x y hys hxs hx hy hchain
    refine joinedIn_of_faceWeight hK hpure hchain fun z u hu hz ↦ ⟨?_, ?_⟩
    · change 0 < faceWeight hK s z
      rw [hz s hsK]
      rcases hu.1.eq_or_lt with rfl | hu'
      · simpa using hxs
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) hxs.le) (mul_pos hu' hys)
    · change sideHeight hK k z = 1 / 2
      rw [sideHeight_apply, Finset.sum_congr rfl fun r hr ↦ hz r ((mem_sideFaces hK).1 hr).1,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
      ring
  have hpos : ∀ t, N t → 0 < faceWeight hK s (m t) := fun t ht ↦ by simp [hm t ht s hsK]
  have hpos' : ∀ {t}, N t → ∀ r ∈ K.faces, 0 < faceWeight hK r (m t) → r = s ∨ r = t :=
    fun {t} ht r hr h ↦ by
      by_contra h'
      simp [hm t ht r hr, h'] at h
  have hstep : ∀ a b, N a → N b → (a ⊆ b ∨ b ⊆ a) → JoinedIn S (m a) (m b) := fun a b ha hb hab ↦
    hconv _ _ (hpos b hb) (hpos a ha) (hside a ha) (hside b hb) fun c hc d hd hc' hd' ↦ by
      have h₁ : ∀ {r}, r ∈ K.faces → (0 < faceWeight hK r (m a) ∨ 0 < faceWeight hK r (m b)) →
          r = s ∨ r = a ∨ r = b := by
        rintro r hr (h | h)
        · exact (hpos' ha r hr h).imp_right Or.inl
        · exact (hpos' hb r hr h).imp_right Or.inr
      have ha' := ha.2.2
      have hb' := hb.2.2
      rcases h₁ hc hc' with rfl | rfl | rfl <;> rcases h₁ hd hd' with rfl | rfl | rfl <;>
        first | exact Or.inl subset_rfl | assumption | exact Or.symm ‹_›
  obtain ⟨t₀, ht₀⟩ := hne
  have hmS : m t₀ ∈ S := ⟨hpos t₀ ht₀, by
    change sideHeight hK k _ = 1 / 2
    rw [sideHeight_apply, hside t₀ ht₀]
    norm_num⟩
  refine ⟨m t₀, hmS, fun {x} hx ↦ ?_⟩
  have hxs : 0 < faceWeight hK s x := hx.1
  have hx1 : ∑ r ∈ sideFaces hK k, faceWeight hK r x = 1 / 2 := by
    have : (1 : ℝ) - ∑ r ∈ sideFaces hK k, faceWeight hK r x = 1 / 2 := hx.2
    linarith
  -- some face of the other side has positive weight
  obtain ⟨t, ht, htx⟩ : ∃ t ∈ hK.toFinset \ sideFaces hK k, 0 < faceWeight hK t x := by
    by_contra! h
    have hsub : sideFaces hK k ⊆ hK.toFinset := Finset.filter_subset _ _
    have := Finset.sum_sdiff (f := fun r ↦ faceWeight hK r x) hsub
    rw [sum_faceWeight hK hpure x.2, hx1,
      Finset.sum_eq_zero fun r hr ↦ le_antisymm (h r hr) (faceWeight_nonneg hK)] at this
    norm_num at this
  rw [Finset.mem_sdiff, Finite.mem_toFinset] at ht
  have hN : N t := ⟨ht.1, ht.2, subset_or_subset_of_faceWeight_pos hK hsK ht.1 hxs htx⟩
  have hto : JoinedIn S x (m t) :=
    hconv _ _ (hpos t hN) hxs hx1 (hside t hN) fun a ha b hb ha' hb' ↦ by
      have h₁ : ∀ {r}, r ∈ K.faces → (0 < faceWeight hK r x ∨ 0 < faceWeight hK r (m t)) →
          0 < faceWeight hK r x := by
        rintro r hr (h | h)
        · exact h
        · rcases hpos' hN r hr h with rfl | rfl <;> assumption
      exact subset_or_subset_of_faceWeight_pos hK ha hb (h₁ ha ha') (h₁ hb hb')
  have hchain : ∀ {a b}, Relation.ReflTransGen (fun a b ↦ N a ∧ N b ∧ (a ⊆ b ∨ b ⊆ a)) a b →
      N a → JoinedIn S (m a) (m b) := by
    intro a b h ha
    induction h with
    | refl => exact JoinedIn.refl ⟨hpos a ha, by
        change sideHeight hK k _ = 1 / 2
        rw [sideHeight_apply, hside a ha]
        norm_num⟩
    | tail _ hbc ih => exact ih.trans (hstep _ _ hbc.1 hbc.2.1 hbc.2.2)
  exact (hto.trans (hchain (hjoin t t₀ hN ht₀) hN)).symm

end Pure

/-- Inside the open star of a face the middle level of either side is path connected. -/
theorem isPathConnected_faceStar_level (hM : IsTopologicalManifoldWithBoundary 3 K.space)
    (hk : k = 1 ∨ k = 3) (hs : s ∈ sideFaces hK k) :
    IsPathConnected (faceStar hK s ∩ sideHeight hK k ⁻¹' {1 / 2}) := by
  have hpure : ∀ r ∈ K.faces, ∃ q ∈ topFaces hK 3, r ⊆ q :=
    fun r hr ↦ exists_topFace_superset_of_manifold hK hM hr
  obtain ⟨hsK, hsc⟩ := (mem_sideFaces hK).1 hs
  have hcard : ∀ {r}, r ∈ K.faces → 1 ≤ r.card ∧ r.card ≤ 4 := fun {r} hr ↦ by
    obtain ⟨q, hq, hrq⟩ := hpure r hr
    exact ⟨(K.nonempty_of_mem_faces hr).card_pos,
      (Finset.card_le_card hrq).trans_eq ((mem_topFaces hK).1 hq).2⟩
  let N : Finset E → Prop := fun t ↦ t ∈ K.faces ∧ t ∉ sideFaces hK k ∧ (s ⊆ t ∨ t ⊆ s)
  let R : Finset E → Finset E → Prop := fun a b ↦ N a ∧ N b ∧ (a ⊆ b ∨ b ⊆ a)
  have hsymm : Std.Symm R := ⟨fun a b h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  rcases hk with rfl | rfl
  · -- above: through the tetrahedra around the face
    have hN : ∀ {t}, t ∈ K.faces → s ⊆ t → 3 ≤ t.card → N t := fun {t} ht h hc ↦
      ⟨ht, fun h' ↦ by have := ((mem_sideFaces hK).1 h').2; omega, Or.inl h⟩
    have habove : ∀ {t}, N t → s ⊆ t ∧ 3 ≤ t.card := fun {t} ⟨ht, h, h'⟩ ↦ by
      have hc : 3 ≤ t.card := by
        by_contra hlt
        exact h ((mem_sideFaces hK).2 ⟨ht, by have := (hcard ht).1; omega⟩)
      refine ⟨h'.elim id fun h'' ↦ ?_, hc⟩
      have := Finset.card_le_card h''
      omega
    obtain ⟨q, hq, hsq⟩ := hpure s hsK
    refine isPathConnected_faceStar_level_of_reflTransGen hK hpure hs ⟨q, hN
      ((mem_topFaces hK).1 hq).1 hsq (by have := ((mem_topFaces hK).1 hq).2; omega)⟩
      fun t t' ht ht' ↦ ?_
    obtain ⟨hst, -⟩ := habove ht
    obtain ⟨hst', -⟩ := habove ht'
    obtain ⟨a, ha, hta⟩ := hpure t ht.1
    obtain ⟨b, hb, htb⟩ := hpure t' ht'.1
    have hca : 3 ≤ a.card := by have := ((mem_topFaces hK).1 ha).2; omega
    have hcb : 3 ≤ b.card := by have := ((mem_topFaces hK).1 hb).2; omega
    have hab : Relation.ReflTransGen (AdjAround K 3 s) a b := by
      rcases hsc with hc | hc
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
        exact reflTransGen_adjAround_vertex hK (isManifoldVertex_of_manifold hK hM) hsK ha
          (hst.trans hta (Finset.mem_singleton_self v)) hb
          (hst'.trans htb (Finset.mem_singleton_self v))
      · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hc
        exact reflTransGen_adjAround_edge hK hM hvw hsK ha (hst.trans hta) hb (hst'.trans htb)
    have hmid : Relation.ReflTransGen R a b := by
      refine (Relation.ReflTransGen.lift' id (fun p p' h ↦ ?_) _ _ hab)
      obtain ⟨⟨hp, hsp, hpc⟩, ⟨hp', hsp', hpc'⟩, hc⟩ := h
      have hi : p ∩ p' ∈ K.faces :=
        K.down_closed hp Finset.inter_subset_left (Finset.card_pos.1 (by omega))
      have hNi := hN hi (Finset.subset_inter hsp hsp') (by omega)
      change Relation.ReflTransGen R p p'
      exact (Relation.ReflTransGen.single
        ⟨hN hp hsp (by omega), hNi, Or.inr Finset.inter_subset_left⟩).tail
        ⟨hNi, hN hp' hsp' (by omega), Or.inl Finset.inter_subset_right⟩
    exact (Relation.ReflTransGen.head
      ⟨ht, hN ((mem_topFaces hK).1 ha).1 (hst.trans hta) hca, Or.inl hta⟩ hmid).tail
      ⟨hN ((mem_topFaces hK).1 hb).1 (hst'.trans htb) hcb, ht', Or.inr htb⟩
  · -- below: inside the face
    have hN : ∀ {t}, t.Nonempty → t ⊆ s → t.card ≤ 2 → N t := fun {t} ht h hc ↦
      ⟨K.down_closed hsK h ht, fun h' ↦ by have := ((mem_sideFaces hK).1 h').2; omega, Or.inr h⟩
    have hbelow : ∀ {t}, N t → t ⊆ s ∧ t.card ≤ 2 := fun {t} ⟨ht, h, h'⟩ ↦ by
      have hc : t.card ≤ 2 := by
        by_contra hlt
        exact h ((mem_sideFaces hK).2 ⟨ht, by have := (hcard ht).2; omega⟩)
      refine ⟨h'.elim (fun h'' ↦ ?_) id, hc⟩
      have := Finset.card_le_card h''
      omega
    obtain ⟨v₀, hv₀⟩ := K.nonempty_of_mem_faces hsK
    refine isPathConnected_faceStar_level_of_reflTransGen hK hpure hs ⟨{v₀}, hN
      (Finset.singleton_nonempty v₀) (Finset.singleton_subset_iff.2 hv₀) (by simp)⟩
      fun t t' ht ht' ↦ ?_
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ht.1
    obtain ⟨v', hv'⟩ := K.nonempty_of_mem_faces ht'.1
    obtain ⟨hts, -⟩ := hbelow ht
    obtain ⟨hts', -⟩ := hbelow ht'
    have h₁ : N {v} := hN (Finset.singleton_nonempty v)
      (Finset.singleton_subset_iff.2 (hts hv)) (by simp)
    have h₂ : N {v'} := hN (Finset.singleton_nonempty v')
      (Finset.singleton_subset_iff.2 (hts' hv')) (by simp)
    have h₃ : N {v, v'} := hN (Finset.insert_nonempty v _)
      (Finset.insert_subset (hts hv) (Finset.singleton_subset_iff.2 (hts' hv'))) Finset.card_le_two
    exact (((Relation.ReflTransGen.single (r := R)
      ⟨ht, h₁, Or.inr (Finset.singleton_subset_iff.2 hv)⟩).tail
      ⟨h₁, h₃, Or.inl (by simp)⟩).tail ⟨h₃, h₂, Or.inr (by simp)⟩).tail
      ⟨h₂, ht', Or.inl (Finset.singleton_subset_iff.2 hv')⟩

end Canon
