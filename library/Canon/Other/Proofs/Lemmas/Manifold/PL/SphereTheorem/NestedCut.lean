import Canon.Other.Proofs.Lemmas.Combinatorics.OptimalCut
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Outside

/-!
# A large cut nested with its translates

In the setting of the sphere theorem the lifted tetrahedra, glued along each component over the
outside and joined by their common triangles, form a connected multigraph when the covering space
is connected, and the deck transformations act on it. An optimal cut of this graph is a large cut
nested with each of its translates.
-/

open Set Topology Geometry
open scoped Manifold Classical Pointwise

noncomputable section

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M] {p : X → M}
  {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E} {A : Set (Finset X)}

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A deck transformation maps the lifted faces into themselves. -/
theorem image_mem_liftedFaces {g : X ≃ₜ X} (hg : ∀ z, p (g z) = p z) {a : Finset X}
    (ha : a ∈ liftedFaces p K ρ) : a.image g ∈ liftedFaces p K ρ := by
  obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
  exact ⟨s, hs, g ∘ σ, ⟨g.continuous.comp_continuousOn hσ.1,
    fun y hy ↦ (hg _).trans (hσ.2 y hy)⟩, Finset.image_image⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A deck transformation permutes the lifted tetrahedra. -/
theorem image_mem_tetrahedra_iff {g : X ≃ₜ X} (hg : ∀ z, p (g z) = p z) {q : Finset X} :
    q.image g ∈ tetrahedra p K ρ ↔ q ∈ tetrahedra p K ρ := by
  have hg' : ∀ z, p (g.symm z) = p z := fun z ↦ by rw [← hg (g.symm z), g.apply_symm_apply]
  refine and_congr ⟨fun hq ↦ ?_, image_mem_liftedFaces hg⟩
    (by rw [Finset.card_image_of_injective _ g.injective])
  simpa [Finset.image_image, Function.comp_def] using image_mem_liftedFaces hg' hq

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The triangles between a translate and the others are the translates of those between the set
and the others. -/
theorem cutTriangles_image {g : X ≃ₜ X} (hg : ∀ z, p (g z) = p z) :
    cutTriangles p K ρ (Finset.image g '' A) = Finset.image g '' cutTriangles p K ρ A := by
  have hsurj : Function.Surjective (Finset.image g : Finset X → Finset X) := fun t ↦
    ⟨t.image g.symm, by simp [Finset.image_image, Function.comp_def]⟩
  have hinj := Finset.image_injective g.injective
  ext t
  obtain ⟨t, rfl⟩ := hsurj t
  rw [hinj.mem_set_image]
  simp only [cutTriangles, mem_ofPred_eq, Finset.card_image_of_injective _ g.injective]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, q', ⟨hq', hq'A⟩, h₁, h₂⟩
    obtain ⟨q', rfl⟩ := hsurj q'
    exact ⟨q, hq, q', ⟨(image_mem_tetrahedra_iff hg).1 hq', fun h ↦ hq'A (mem_image_of_mem _ h)⟩,
      (Finset.image_subset_image_iff g.injective).1 h₁,
      (Finset.image_subset_image_iff g.injective).1 h₂⟩
  · rintro ⟨q, hq, q', ⟨hq', hq'A⟩, h₁, h₂⟩
    exact ⟨_, mem_image_of_mem _ hq, _, ⟨(image_mem_tetrahedra_iff hg).2 hq',
      fun h ↦ hq'A (hinj.mem_set_image.1 h)⟩, Finset.image_subset_image h₁,
      Finset.image_subset_image h₂⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A deck transformation maps small sets onto small sets. -/
theorem isSmall_image {g : X ≃ₜ X} (hg : ∀ z, p (g z) = p z) :
    IsSmall p K ρ (Finset.image g '' A) ↔ IsSmall p K ρ A := by
  simp [IsSmall, Set.finite_image_iff (Finset.image_injective g.injective).injOn, hg]

namespace IsCoveredPolyhedron

variable (h : IsCoveredPolyhedron p K K₂ ρ coord)

include h

/-- At most two lifted tetrahedra have a triangle in common. -/
theorem eq_or_eq_of_triangle_subset {t q q' q'' : Finset X} (ht : t.card = 3)
    (hq : q ∈ tetrahedra p K ρ) (hq' : q' ∈ tetrahedra p K ρ) (hq'' : q'' ∈ tetrahedra p K ρ)
    (hne : q ≠ q') (htq : t ⊆ q) (htq' : t ⊆ q') (htq'' : t ⊆ q'') : q'' = q ∨ q'' = q' := by
  have htl : t ∈ liftedFaces p K ρ := down_closed hq.1 htq (Finset.card_pos.1 (by omega))
  set b := t.image (coord ∘ p)
  have hb : b ∈ K.faces := h.image_coord_mem htl
  have hbc : b.card = 3 := by rw [Finset.card_image_of_injOn (h.injOn_coord htl), ht]
  have above : ∀ r ∈ tetrahedra p K ρ, t ⊆ r →
      ∃ w ∉ b, insert w b ∈ K.faces ∧ r.image (coord ∘ p) = insert w b := by
    intro r hr htr
    obtain ⟨w, hw, hwb⟩ := Finset.exists_eq_insert_iff.2
      ⟨(Finset.image_subset_image htr : b ⊆ r.image (coord ∘ p)),
        show b.card + 1 = _ by rw [hbc, Finset.card_image_of_injOn (h.injOn_coord hr.1), hr.2]⟩
    exact ⟨w, hw, hwb ▸ h.image_coord_mem hr.1, hwb.symm⟩
  have inj : ∀ {r r'}, r ∈ tetrahedra p K ρ → r' ∈ tetrahedra p K ρ → t ⊆ r → t ⊆ r' →
      r.image (coord ∘ p) = r'.image (coord ∘ p) → r = r' := fun hr hr' hr1 hr2 e ↦
    (h.exists_unique_above htl (h.image_coord_mem hr'.1) (Finset.image_subset_image hr2)).unique
      ⟨hr.1, hr1, e⟩ ⟨hr'.1, hr2, rfl⟩
  obtain ⟨w, hw, hwf, hwi⟩ := above q hq htq
  obtain ⟨w', hw', hwf', hwi'⟩ := above q' hq' htq'
  obtain ⟨w'', hw'', hwf'', hwi''⟩ := above q'' hq'' htq''
  have hww' : w ≠ w' := fun e ↦ hne (inj hq hq' htq htq' (by rw [hwi, hwi', e]))
  obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hb)
  obtain ⟨U, f, hf, hyU⟩ := h.manifold y (openFace_subset_space hb hy)
  rcases (pos_and_eq_of_two_cofaces hf hb hbc hy hyU hw hw' hww' hwf hwf').2 w'' hw'' hwf'' with
    rfl | rfl
  · exact Or.inl (inj hq'' hq htq'' htq (hwi''.trans hwi.symm))
  · exact Or.inr (inj hq'' hq' htq'' htq' (hwi''.trans hwi'.symm))

end IsCoveredPolyhedron

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The map on lifted tetrahedra sending one to its translate keeps the relation of meeting one
component over the outside. -/
theorem outerAdj_image {g : X ≃ₜ X} (hg : ∀ z, p (g z) = p z) {q q' : Finset X}
    (hqq' : ∃ v ∈ q, ∃ v' ∈ q', p v ∈ outside K ρ ∧
      v' ∈ connectedComponentIn (p ⁻¹' outside K ρ) v) :
    ∃ v ∈ q.image g, ∃ v' ∈ q'.image g, p v ∈ outside K ρ ∧
      v' ∈ connectedComponentIn (p ⁻¹' outside K ρ) v := by
  obtain ⟨v, hv, v', hv', hvo, hc⟩ := hqq'
  refine ⟨g v, Finset.mem_image_of_mem g hv, g v', Finset.mem_image_of_mem g hv', by rwa [hg], ?_⟩
  refine (isPreconnected_connectedComponentIn.image g g.continuous.continuousOn
    ).subset_connectedComponentIn ⟨v, mem_connectedComponentIn hvo, rfl⟩ ?_ ⟨v', hc, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_preimage, hg u]
  exact connectedComponentIn_subset (p ⁻¹' outside K ρ) v hu

/-- **A nested large cut.** If some cut is large then some large cut is nested with each of its
translates by deck transformations. -/
theorem IsCoveredPolyhedron.exists_nested_isLargeCut [FiniteDimensional ℝ E]
    [T2Space M] [PreconnectedSpace X] (h : IsCoveredPolyhedron p K K₂ ρ coord)
    (hex : ∃ A, IsLargeCut p K ρ A) :
    ∃ A, IsLargeCut p K ρ A ∧ ∀ g : X ≃ₜ X, (∀ z, p (g z) = p z) →
      Disjoint A (Finset.image g '' A) ∨ A ⊆ Finset.image g '' A ∨ Finset.image g '' A ⊆ A ∨
        tetrahedra p K ρ ⊆ A ∪ Finset.image g '' A := by
  let r : tetrahedra p K ρ → tetrahedra p K ρ → Prop := fun q q' ↦
    ∃ v ∈ q.1, ∃ v' ∈ q'.1, p v ∈ outside K ρ ∧ v' ∈ connectedComponentIn (p ⁻¹' outside K ρ) v
  let pre : Set (Quot r) → Set (Finset X) := fun S ↦
    Subtype.val '' {q : tetrahedra p K ρ | Quot.mk r q ∈ S}
  let T := {t : Finset X // t.card = 3 ∧ ∃ q q' : tetrahedra p K ρ, q ≠ q' ∧ t ⊆ q ∧ t ⊆ q'}
  let ends : T → Sym2 (Quot r) := fun t ↦
    s(Quot.mk r t.2.2.choose, Quot.mk r t.2.2.choose_spec.choose)
  have mem_pre : ∀ {S} {q : tetrahedra p K ρ}, q.1 ∈ pre S ↔ Quot.mk r q ∈ S := fun {S q} ↦
    Subtype.val_injective.mem_set_image
  have pre_subset : ∀ {S}, pre S ⊆ tetrahedra p K ρ := by
    rintro S _ ⟨q, -, rfl⟩
    exact q.2
  have pre_compl : ∀ {S}, pre Sᶜ = tetrahedra p K ρ \ pre S := fun {S} ↦ Set.ext fun q ↦
    ⟨fun hq ↦ ⟨pre_subset hq, by
      obtain ⟨q, hq, rfl⟩ := hq
      exact fun h' ↦ hq (mem_pre.1 h')⟩,
    fun hq ↦ ⟨⟨q, hq.1⟩, fun h' ↦ hq.2 (mem_pre.2 h'), rfl⟩⟩
  have cut_eq : ∀ S, Subtype.val '' OptimalCut.cutEdges ends S = cutTriangles p K ρ (pre S) := by
    intro S
    ext t
    constructor
    · rintro ⟨⟨t, ht, hex⟩, hte, rfl⟩
      replace hte := (OptimalCut.mem_cutEdges (ends := ends) (e := ⟨t, ht, hex⟩) rfl).1 hte
      obtain ⟨-, h₁, h₂⟩ := hex.choose_spec.choose_spec
      by_cases hm : Quot.mk r hex.choose ∈ S
      · exact ⟨ht, _, mem_pre.2 hm, _, ⟨hex.choose_spec.choose.2,
          fun h' ↦ hte (iff_of_true hm (mem_pre.1 h'))⟩, h₁, h₂⟩
      · exact ⟨ht, _, mem_pre.2 (by_contra fun h' ↦ hte (iff_of_false hm h')), _,
          ⟨hex.choose.2, fun h' ↦ hm (mem_pre.1 h')⟩, h₂, h₁⟩
    · rintro ⟨ht, q, hq, q', ⟨hq', hq'S⟩, htq, htq'⟩
      have hT : ∃ a b : tetrahedra p K ρ, a ≠ b ∧ t ⊆ a ∧ t ⊆ b :=
        ⟨⟨q, pre_subset hq⟩, ⟨q', hq'⟩, fun e ↦ hq'S (by cases e; exact hq), htq, htq'⟩
      refine ⟨⟨t, ht, hT⟩, (OptimalCut.mem_cutEdges rfl).2 fun hiff ↦ hq'S ?_, rfl⟩
      obtain ⟨hne, h₁, h₂⟩ := hT.choose_spec.choose_spec
      have two := fun (c : Finset X) hc htc ↦ h.eq_or_eq_of_triangle_subset (q'' := c) ht
        hT.choose.2 hT.choose_spec.choose.2 hc (Subtype.val_injective.ne hne) h₁ h₂ htc
      replace hiff : hT.choose.1 ∈ pre S ↔ hT.choose_spec.choose.1 ∈ pre S :=
        mem_pre.trans (hiff.trans mem_pre.symm)
      rcases two q (pre_subset hq) htq with e | e <;>
        rcases two q' hq' htq' with e' | e' <;> subst e e' <;> simp_all
  have cut_card : ∀ S, (OptimalCut.cutEdges ends S).encard =
      (cutTriangles p K ρ (pre S)).encard := fun S ↦ by
    rw [← cut_eq, Subtype.val_injective.encard_image]
  have isCut : ∀ {S}, (OptimalCut.cutEdges ends S).Finite → IsCut p K ρ (pre S) := fun {S} hS ↦
    ⟨pre_subset, cut_eq S ▸ hS.image _, fun q hq q' hq' v hv v' hv' hvo hc ↦ by
      rw [mem_pre (q := ⟨q, hq⟩), mem_pre (q := ⟨q', hq'⟩),
        Quot.sound (r := r) (a := ⟨q, hq⟩) (b := ⟨q', hq'⟩) ⟨v, hv, v', hv', hvo, hc⟩]⟩
  let Small : Set (Quot r) → Prop := fun S ↦ IsSmall p K ρ (pre S)
  let D : Subgroup (Equiv.Perm (Quot r)) :=
    { carrier := {σ | ∀ S, (OptimalCut.cutEdges ends (σ '' S)).encard =
          (OptimalCut.cutEdges ends S).encard ∧ (Small (σ '' S) ↔ Small S)}
      one_mem' := fun S ↦ by simp
      mul_mem' := fun {a b} ha hb S ↦ by
        rw [Equiv.Perm.coe_mul, image_comp]
        exact ⟨(ha _).1.trans (hb S).1, (ha _).2.trans (hb S).2⟩
      inv_mem' := fun {a} ha S ↦ by
        have := ha ((a⁻¹ : Equiv.Perm _) '' S)
        rw [← image_comp, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, image_id]
          at this
        exact ⟨this.1.symm, this.2.symm⟩ }
  have hconn : ∀ S : Set (Quot r), S.Nonempty → S ≠ univ →
      (OptimalCut.cutEdges ends S).Nonempty := fun S hS hS' ↦ by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    obtain ⟨⟨q⟩, hq⟩ := hS
    obtain ⟨⟨q'⟩, hq'⟩ := (ne_univ_iff_exists_notMem S).1 hS'
    have hcut : cutTriangles p K ρ (pre S) = ∅ := by rw [← cut_eq, he, image_empty]
    rcases h.eq_empty_or_eq_tetrahedra pre_subset
      (fun a ha b hb hab haS ↦ by_contra fun hbS ↦ eq_empty_iff_forall_notMem.1 hcut (a ∩ b)
        ⟨hab, a, haS, b, ⟨hb, hbS⟩, Finset.inter_subset_left, Finset.inter_subset_right⟩)
      (fun a ha b hb v hv v' hv' hvo hc ↦
        ((isCut (S := S) (he ▸ finite_empty)).mem_iff a ha b hb v hv v' hv' hvo hc).1) with e | e
    · exact eq_empty_iff_forall_notMem.1 e q (mem_pre.2 hq)
    · exact hq' (mem_pre.1 (show q'.1 ∈ pre S from e.symm.subset q'.2))
  obtain ⟨A₀, hA₀, hA₀s, hA₀s'⟩ := hex
  have hA₀eq : pre (Quot.mk r '' {q | q.1 ∈ A₀}) = A₀ := by
    ext q
    refine ⟨?_, fun hq ↦ ⟨⟨q, hA₀.subset hq⟩, ⟨_, hq, rfl⟩, rfl⟩⟩
    rintro ⟨q, ⟨q', hq', he⟩, rfl⟩
    have hlift : ∀ a b, r a b → (a.1 ∈ A₀) = (b.1 ∈ A₀) := fun a b ⟨v, hv, v', hv', hvo, hc⟩ ↦
      propext (hA₀.mem_iff a a.2 b b.2 v hv v' hv' hvo hc)
    exact (congrArg (Quot.lift _ hlift) he).mp hq'
  obtain ⟨S, ⟨hS₁, hS₂⟩, hSfin, -, -, -, hnested⟩ := OptimalCut.exists_isNested_smul (G := D)
    (ends := ends) (Small := Small) hconn (fun σ S ↦ (σ.2 S).1)
    (fun S₁ S₂ hS hs ↦
      have hsub : pre S₁ ⊆ pre S₂ := image_mono fun _ hq ↦ hS hq
      ⟨hs.1.subset hsub, fun q hq ↦ hs.2 q (hsub hq)⟩)
    (fun S₁ S₂ h₁ h₂ ↦ by
      refine ⟨(h₁.1.union h₂.1).subset ?_, ?_⟩
      · rintro _ ⟨q, hq | hq, rfl⟩
        exacts [Or.inl (mem_pre.2 hq), Or.inr (mem_pre.2 hq)]
      · rintro _ ⟨q, hq | hq, rfl⟩
        exacts [h₁.2 _ (mem_pre.2 hq), h₂.2 _ (mem_pre.2 hq)])
    (fun σ S hS ↦ (σ.2 S).2.2 hS)
    ⟨Quot.mk r '' {q | q.1 ∈ A₀}, ⟨by simpa [Small, hA₀eq] using hA₀s,
      by simpa [Small, pre_compl, hA₀eq] using hA₀s'⟩,
      Set.Finite.of_finite_image (by rw [cut_eq, hA₀eq]; exact hA₀.finite)
        Subtype.val_injective.injOn⟩
  refine ⟨pre S, ⟨isCut hSfin, hS₁, pre_compl ▸ hS₂⟩, fun g hg ↦ ?_⟩
  have hg' : ∀ z, p (g.symm z) = p z := fun z ↦ by rw [← hg (g.symm z), g.apply_symm_apply]
  let γ : tetrahedra p K ρ ≃ tetrahedra p K ρ :=
    { toFun := fun q ↦ ⟨q.1.image g, (image_mem_tetrahedra_iff hg).2 q.2⟩
      invFun := fun q ↦ ⟨q.1.image g.symm, (image_mem_tetrahedra_iff hg').2 q.2⟩
      left_inv := fun q ↦ Subtype.ext (by simp [Finset.image_image, Function.comp_def])
      right_inv := fun q ↦ Subtype.ext (by simp [Finset.image_image, Function.comp_def]) }
  let σ : Equiv.Perm (Quot r) := Quot.congr γ fun a b ↦ by
    refine ⟨outerAdj_image hg, fun hab ↦ ?_⟩
    have := outerAdj_image hg' hab
    simpa [γ, r, Finset.image_image, Function.comp_def] using this
  have pre_image : ∀ S, pre (σ '' S) = Finset.image g '' pre S := by
    intro S
    ext q
    constructor
    · rintro ⟨q, ⟨c, hc, hcq⟩, rfl⟩
      obtain ⟨q, rfl⟩ := γ.surjective q
      exact ⟨q.1, mem_pre.2 ((σ.injective (hcq.trans rfl) : c = Quot.mk r q) ▸ hc), rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨γ q, ⟨_, hq, rfl⟩, rfl⟩
  have hσ : σ ∈ D := fun S ↦ ⟨by
    rw [cut_card, cut_card, pre_image, cutTriangles_image hg,
      (Finset.image_injective g.injective).encard_image],
    by rw [show Small (σ '' S) = IsSmall p K ρ (pre (σ '' S)) from rfl, pre_image,
      isSmall_image hg]⟩
  rw [← pre_image]
  rcases hnested ⟨σ, hσ⟩ with hn | hn | hn | hn
  · exact Or.inl (disjoint_image_of_injective Subtype.val_injective
      (hn.preimage (Quot.mk r)))
  · exact Or.inr (Or.inl (image_mono (preimage_mono (f := Quot.mk r) hn)))
  · exact Or.inr (Or.inr (Or.inl (image_mono (preimage_mono (f := Quot.mk r) hn))))
  · refine Or.inr (Or.inr (Or.inr fun q hq ↦ ?_))
    rcases eq_univ_iff_forall.1 hn (Quot.mk r ⟨q, hq⟩) with h' | h'
    exacts [Or.inl ((mem_pre (q := ⟨q, hq⟩)).2 h'), Or.inr ((mem_pre (q := ⟨q, hq⟩)).2 h')]

end Canon.SphereTheorem
