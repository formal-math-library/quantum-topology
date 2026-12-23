/-
Spaces glued from truncated tetrahedra inside the spaces glued from whole tetrahedra.
-/
import Canon.Lemmas.SharedLemmasB.TetrahedralGluings
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff

/-!
# Truncated tetrahedra in whole ones

A space triangulated by tetrahedra that are truncated at their ideal vertices is embedded in the
space glued from the whole tetrahedra by the same pairings.  So a subset of the first space is a
subset of the second one that stays away from the cut corners, and it has the same parts in the
tetrahedra.

## Main definitions and results

* `ComparisonTheorems.NormalEfficiency.inclusion`: the inclusion.
* `ComparisonTheorems.NormalEfficiency.isClosedEmbedding_inclusion`: it is a closed embedding.
* `ComparisonTheorems.NormalEfficiency.tetrahedronPart_image_inclusion`: the parts of an image.
* `ComparisonTheorems.NormalEfficiency.exists_image_inclusion_eq`: sets off the cut corners are images.
-/

open Set Topology TuraevViro

namespace ComparisonTheorems.NormalEfficiency

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

/-- A triangulated space is compact. -/
theorem compactSpace_of_gluedTetrahedra (T : GluedTetrahedra M) : CompactSpace M := by
  have : ∀ t, CompactSpace (truncatedTetrahedron (T.ideal t)) := fun t => by
    refine isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ (Fin 4)).inter_right ?_)
    show IsClosed {x : Fin 4 → ℝ | ∀ a, T.ideal t a → x a ≤ 2 / 3}
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) continuous_const
  have : CompactSpace (GluedSpace T.side T.perm T.ideal) := inferInstanceAs (CompactSpace (Quot _))
  exact T.homeo.compactSpace

/-- The corners that are cut off are matched by the gluing. -/
theorem ideal_vertexMap_iff (hg : T.HasSamePairings g) (t : T.Tet) {a c : Fin 4} (hc : c ≠ a) :
    T.ideal (g.partner (t, a)).1 (g.vertexMap (t, a) c) ↔ T.ideal t c := by
  obtain ⟨⟨f, _ | _⟩, hf⟩ := T.side.surjective (t, a)
  · rw [← hf, (hg f).1, (hg f).2, T.ideal_perm f c (by rwa [hf]), hf]
  · have h := SharedLemmasB.TetrahedralGluings.partner_side_true hg f
    rw [← hf, h.1, h.2, ← T.ideal_perm f _ fun e => hc ?_, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply, hf]
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, T.perm_apex, hf] at e
    exact e

/-- Glued points of whole tetrahedra lie in the truncated tetrahedra together. -/
theorem le_of_glued (hg : T.HasSamePairings g) {p q : Σ _ : T.Tet, stdSimplex ℝ (Fin 4)}
    (h : g.Glued p q) (hp : ∀ a, T.ideal p.1 a → (p.2 : Fin 4 → ℝ) a ≤ 2 / 3) (b : Fin 4)
    (hb : T.ideal q.1 b) : (q.2 : Fin 4 → ℝ) b ≤ 2 / 3 := by
  obtain ⟨a, ha, hq, hc⟩ := h
  obtain ⟨c, rfl⟩ := (g.vertexMap (p.1, a)).surjective b
  rw [hc]
  rcases eq_or_ne c a with rfl | hca
  · rw [ha]
    norm_num
  · exact hp c ((ideal_vertexMap_iff hg p.1 hca).1 (hq ▸ hb))

/-- The **inclusion** of a triangulated space in the space glued from the whole tetrahedra. -/
def inclusion (hg : T.HasSamePairings g) (m : M) : g.space :=
  Quot.lift (fun p : Σ t, truncatedTetrahedron (T.ideal t) =>
    (Quot.mk g.Glued ⟨p.1, p.2.1, p.2.2.1⟩ : g.space))
    (fun p q h => Quot.sound ((SharedLemmasB.TetrahedralGluings.glued_iff hg p q).2 (.inl h)))
    (T.homeo.symm m)

/-- It is the inclusion on every truncated tetrahedron. -/
theorem inclusion_homeo (hg : T.HasSamePairings g) (t : T.Tet)
    (x : truncatedTetrahedron (T.ideal t)) :
    inclusion hg (T.homeo (Quot.mk _ ⟨t, x⟩)) = Quot.mk g.Glued ⟨t, x.1, x.2.1⟩ :=
  congrArg (Quot.lift _ _) (T.homeo.symm_apply_apply _)

/-- Every point of a triangulated space lies in a tetrahedron. -/
theorem exists_homeo_mk_eq (T : GluedTetrahedra M) (m : M) :
    ∃ t, ∃ x : truncatedTetrahedron (T.ideal t), T.homeo (Quot.mk _ ⟨t, x⟩) = m := by
  obtain ⟨⟨t, x⟩, h⟩ := Quot.exists_rep (T.homeo.symm m)
  exact ⟨t, x, (congrArg T.homeo h).trans (T.homeo.apply_symm_apply m)⟩

/-- A point of the space glued from the whole tetrahedra that comes from the triangulated space has
all its coordinates in truncated tetrahedra, and it comes from no other point. -/
theorem eq_of_inclusion_eq (hg : T.HasSamePairings g) {m : M} {t : T.Tet}
    {x : stdSimplex ℝ (Fin 4)} (h : inclusion hg m = Quot.mk g.Glued ⟨t, x⟩) :
    ∃ hx : (x : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal t),
      T.homeo (Quot.mk _ ⟨t, x, hx⟩) = m := by
  obtain ⟨s, y, rfl⟩ := exists_homeo_mk_eq T m
  rw [inclusion_homeo] at h
  let R (p q : Σ _ : T.Tet, stdSimplex ℝ (Fin 4)) : Prop :=
    ∀ hp : (p.2 : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal p.1),
      ∃ hq : (q.2 : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal q.1),
        (Quot.mk _ ⟨q.1, q.2, hq⟩ : GluedSpace T.side T.perm T.ideal) = Quot.mk _ ⟨p.1, p.2, hp⟩
  have hR : ∀ {p q}, g.Glued p q → R p q := fun {p q} hpq hp => by
    have hq : (q.2 : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal q.1) :=
      ⟨q.2.2, le_of_glued hg hpq hp.2⟩
    refine ⟨hq, ?_⟩
    rcases (SharedLemmasB.TetrahedralGluings.glued_iff hg ⟨p.1, p.2, hp⟩ ⟨q.1, q.2, hq⟩).1 hpq
      with h | h
    · exact (Quot.sound h).symm
    · exact Quot.sound h
  have key : ∀ {p q}, Relation.EqvGen g.Glued p q → R p q ∧ R q p := fun {p q} hpq => by
    induction hpq with
    | rel p q hpq => exact ⟨hR hpq, hR (g.glued_symm hpq)⟩
    | refl p => exact ⟨fun hp => ⟨hp, rfl⟩, fun hp => ⟨hp, rfl⟩⟩
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih ih' =>
      refine ⟨fun hp => ?_, fun hr => ?_⟩
      · obtain ⟨hq, h₁⟩ := ih.1 hp
        obtain ⟨hr, h₂⟩ := ih'.1 hq
        exact ⟨hr, h₂.trans h₁⟩
      · obtain ⟨hq, h₁⟩ := ih'.2 hr
        obtain ⟨hp, h₂⟩ := ih.2 hq
        exact ⟨hp, h₂.trans h₁⟩
  obtain ⟨hx, e⟩ := (key (Quot.eqvGen_exact h)).1 y.2
  exact ⟨hx, congrArg T.homeo e⟩

/-- **The inclusion is a closed embedding.** -/
theorem isClosedEmbedding_inclusion (hg : T.HasSamePairings g) :
    IsClosedEmbedding (inclusion hg) := by
  have := compactSpace_of_gluedTetrahedra T
  have := g.t2Space_space
  refine Continuous.isClosedEmbedding ?_ fun m m' h => ?_
  · refine (continuous_quot_lift _ ?_).comp T.homeo.symm.continuous
    exact continuous_quot_mk.comp (continuous_sigma fun t =>
      continuous_sigmaMk.comp (continuous_induced_rng.2 continuous_subtype_val))
  · obtain ⟨t, x, rfl⟩ := exists_homeo_mk_eq T m'
    rw [inclusion_homeo] at h
    obtain ⟨_, e⟩ := eq_of_inclusion_eq hg h
    exact e.symm

/-- **The parts of a subset** of a triangulated space are those of its image. -/
theorem tetrahedronPart_image_inclusion (hg : T.HasSamePairings g) (t : T.Tet) (S : Set M) :
    g.tetrahedronPart t (inclusion hg '' S) =
      {x : stdSimplex ℝ (Fin 4) | ∃ hx : (x : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal t),
        T.homeo (Quot.mk _ ⟨t, x, hx⟩) ∈ S} := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨m, hm, h⟩
    obtain ⟨hx, e⟩ := eq_of_inclusion_eq hg h
    exact ⟨hx, e.symm ▸ hm⟩
  · rintro ⟨hx, hS⟩
    exact ⟨_, hS, inclusion_homeo hg t ⟨x, hx⟩⟩

/-- **A subset off the cut corners** of the space glued from the whole tetrahedra comes from the
triangulated space. -/
theorem exists_image_inclusion_eq (hg : T.HasSamePairings g) {S : Set g.space}
    (hS : ∀ t, ∀ x ∈ g.tetrahedronPart t S, ∀ a, T.ideal t a → (x : Fin 4 → ℝ) a ≤ 2 / 3) :
    ∃ S' : Set M, inclusion hg '' S' = S := by
  refine ⟨inclusion hg ⁻¹' S, image_preimage_eq_of_subset ?_⟩
  rintro ⟨t, x⟩ h
  exact ⟨_, inclusion_homeo hg t ⟨x, x.2, hS t x h⟩⟩

end ComparisonTheorems.NormalEfficiency
