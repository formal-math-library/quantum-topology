/-
Gluing Seifert fibrations along common boundary fibres.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.GluedTube

/-!
# Gluing Seifert fibrations

An orientable 3-manifold covered by two closed parts with Seifert fibrations, which meet in parts
of the boundary of each on which the fibres agree, is Seifert fibred by the fibres of both. The
common part may be several tori, so a piece may be glued to itself through a collar band.

Route: the partitions of the parts make one partition; across the common part a closed disc of
the glued tube of type `(0, 1)` is a local model, elsewhere a local model of a part serves.

## Main results

* `NormalSurfaces.TorusFamily.exists_seifertFibration_union`: the glued fibration.
* `NormalSurfaces.TorusFamily.exists_seifertFibration_openUnion`: the same over open parts.
-/

noncomputable section

open Set Topology Metric Filter Manifold3

namespace NormalSurfaces.TorusFamily

variable {Y : Type*} [TopologicalSpace Y] {A B : Set Y}

/-- A closed disc of an open tube of type `(0, 1)` is a fibred solid torus. -/
private theorem exists_nhds_of_tube {r : Setoid Y} {x : Y} {Ψ : ℂ × Circle → Y}
    (hΨ : IsOpenEmbedding Ψ) (hx : ∃ θ, Ψ (0, θ) = x)
    (hΨr : ∀ a b, r (Ψ a) (Ψ b) ↔ a.1 = b.1) (hΨs : ∀ a y, r (Ψ a) y → y ∈ range Ψ) :
    ∃ (N : Set Y) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r y x} ∧ (∀ a ∈ N, ∀ b, r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := by
  obtain ⟨θ, rfl⟩ := hx
  let f : closedBall (0 : ℂ) 1 × Circle → Y := fun a => Ψ ((a.1 : ℂ), a.2)
  have hf : IsEmbedding f :=
    hΨ.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
  refine ⟨range f, 0, 1, hf.toHomeomorph.symm, mem_nhdsSet_iff_forall.2 fun y hy => ?_, ?_,
    isCoprime_one_right, one_ne_zero, fun a b => ?_⟩
  · obtain ⟨c, rfl⟩ := hΨs _ y (r.symm hy)
    have hc : c.1 = 0 := (hΨr _ _).1 hy
    refine mem_of_superset ((hΨ.isOpenMap _ ((isOpen_ball (x := (0 : ℂ)) (ε := 1)).prod
      isOpen_univ)).mem_nhds ⟨c, ⟨by simp [hc], mem_univ _⟩, rfl⟩) ?_
    rintro _ ⟨d, ⟨hd, -⟩, rfl⟩
    exact ⟨(⟨d.1, ball_subset_closedBall hd⟩, d.2), rfl⟩
  · rintro _ ⟨a, rfl⟩ y hy
    obtain ⟨c, rfl⟩ := hΨs _ y hy
    have hc : c.1 = (a.1 : ℂ) := ((hΨr _ _).1 hy).symm
    exact ⟨(a.1, c.2), congrArg Ψ (Prod.ext hc.symm rfl)⟩
  · obtain ⟨a, rfl⟩ := hf.toHomeomorph.surjective a
    obtain ⟨b, rfl⟩ := hf.toHomeomorph.surjective b
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    refine (hΨr _ _).trans ⟨fun h => ⟨b.2 / a.2, ?_, by simp⟩,
      fun ⟨θ', h, _⟩ => ?_⟩
    · rw [zpow_zero, Circle.coe_one, one_mul]
      exact h.symm
    exact (h.trans (by simp)).symm

/-- A local model in an open piece whose range is a union of classes is a local model. -/
theorem exists_nhds_of_isOpenEmbedding {U : Type*} [TopologicalSpace U] {j : U → Y}
    (hj : IsOpenEmbedding j) {s : Setoid U} {r : Setoid Y} (hsr : ∀ a b, s a b ↔ r (j a) (j b))
    (hjs : ∀ a y, r (j a) y → y ∈ range j) {u : U}
    (hloc : ∃ (N : Set U) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | s y u} ∧ (∀ a ∈ N, ∀ b, s a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, s a b ↔ (fibredSolidTorus p q).r (e a) (e b)) :
    ∃ (N : Set Y) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r y (j u)} ∧ (∀ a ∈ N, ∀ b, r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := by
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := hloc
  have hf : IsEmbedding fun a : N => j a := hj.isEmbedding.comp IsEmbedding.subtypeVal
  refine ⟨range fun a : N => j a, p, q, hf.toHomeomorph.symm.trans e,
    mem_nhdsSet_iff_forall.2 fun y hy => ?_, ?_, hpq, hq, fun a b => ?_⟩
  · obtain ⟨c, rfl⟩ := hjs u y (r.symm hy)
    refine mem_of_superset
      (hj.isOpenMap.image_mem_nhds (mem_nhdsSet_iff_forall.1 hN c ((hsr _ _).2 hy))) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro _ ⟨a, rfl⟩ y hy
    obtain ⟨c, rfl⟩ := hjs _ y hy
    exact ⟨⟨c, hsat _ a.2 _ ((hsr _ _).2 hy)⟩, rfl⟩
  · obtain ⟨a, rfl⟩ := hf.toHomeomorph.surjective a
    obtain ⟨b, rfl⟩ := hf.toHomeomorph.surjective b
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    exact (hsr a b).symm.trans (he a b)

omit [TopologicalSpace Y] in
/-- Two partitions of the parts of a covering, which agree on the common part and have it as a
union of classes, make a partition of the whole, in which the parts are unions of classes. -/
private theorem exists_setoid_union (hAB : A ∪ B = univ) (sA : Setoid A) (sB : Setoid B)
    (hagree : ∀ (x y : A) (x' y' : B), (x : Y) = x' → (y : Y) = y' → (sA x y ↔ sB x' y'))
    (satA : ∀ a b : A, (a : Y) ∈ B → sA a b → (b : Y) ∈ B)
    (satB : ∀ a b : B, (a : Y) ∈ A → sB a b → (b : Y) ∈ A) :
    ∃ r : Setoid Y, (∀ a b : A, r a b ↔ sA a b) ∧ (∀ a b : B, r a b ↔ sB a b) ∧
      ∀ x y, r x y → (x ∈ A → y ∈ A) ∧ (x ∈ B → y ∈ B) := by
  let R : Y → Y → Prop := fun x y => (∃ a b : A, sA a b ∧ (a : Y) = x ∧ (b : Y) = y) ∨
    ∃ a b : B, sB a b ∧ (a : Y) = x ∧ (b : Y) = y
  have hRA : ∀ a b : A, R a b ↔ sA a b := fun a b => by
    refine ⟨?_, fun h => Or.inl ⟨a, b, h, rfl, rfl⟩⟩
    rintro (⟨u, v, h, hu, hv⟩ | ⟨u, v, h, hu, hv⟩)
    · rwa [← Subtype.ext hu, ← Subtype.ext hv]
    · exact (hagree a b u v hu.symm hv.symm).2 h
  have hRB : ∀ a b : B, R a b ↔ sB a b := fun a b => by
    refine ⟨?_, fun h => Or.inr ⟨a, b, h, rfl, rfl⟩⟩
    rintro (⟨u, v, h, hu, hv⟩ | ⟨u, v, h, hu, hv⟩)
    · exact (hagree u v a b hu hv).1 h
    · rwa [← Subtype.ext hu, ← Subtype.ext hv]
  have hequiv : Equivalence R := by
    refine ⟨fun y => ?_, ?_, ?_⟩
    · rcases (hAB.symm ▸ mem_univ y : y ∈ A ∪ B) with h | h
      · exact (hRA ⟨y, h⟩ ⟨y, h⟩).2 (sA.refl _)
      · exact (hRB ⟨y, h⟩ ⟨y, h⟩).2 (sB.refl _)
    · rintro x y (⟨u, v, h, hu, hv⟩ | ⟨u, v, h, hu, hv⟩)
      exacts [Or.inl ⟨v, u, sA.symm h, hv, hu⟩, Or.inr ⟨v, u, sB.symm h, hv, hu⟩]
    · intro x y z hxy hyz
      rcases hxy with ⟨u, v, h, rfl, rfl⟩ | ⟨u, v, h, rfl, rfl⟩ <;>
        rcases hyz with ⟨u', v', h', hu', rfl⟩ | ⟨u', v', h', hu', rfl⟩
      · rw [Subtype.ext hu'] at h'
        exact (hRA u v').2 (sA.trans h h')
      · have hu : (u : Y) ∈ B := satA _ _ (hu' ▸ u'.2) (sA.symm h)
        exact (hRB ⟨u, hu⟩ v').2 (sB.trans ((hagree u v _ u' rfl hu'.symm).1 h) h')
      · have hu : (u : Y) ∈ A := satB _ _ (hu' ▸ u'.2) (sB.symm h)
        exact (hRA ⟨u, hu⟩ v').2 (sA.trans ((hagree _ u' u v rfl hu').2 h) h')
      · rw [Subtype.ext hu'] at h'
        exact (hRB u v').2 (sB.trans h h')
  refine ⟨⟨R, hequiv⟩, hRA, hRB, ?_⟩
  rintro _ _ (⟨u, v, h, rfl, rfl⟩ | ⟨u, v, h, rfl, rfl⟩)
  exacts [⟨fun _ => v.2, fun hu => satA u v hu h⟩, ⟨fun hu => satB u v hu h, fun _ => v.2⟩]

/-- **Gluing Seifert fibrations.** An orientable 3-manifold covered by two closed parts with
Seifert fibrations, meeting in relatively open parts of their boundaries with the same fibres,
has a Seifert fibration that restricts to both, with both parts unions of fibres. -/
theorem exists_seifertFibration_union (hY : IsOrientableManifold Y) (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = univ) (SA : SeifertFibration A) (SB : SeifertFibration B)
    (hagree : ∀ (x y : A) (x' y' : B), (x : Y) = x' → (y : Y) = y' →
      (SA.fibres x y ↔ SB.fibres x' y'))
    (hbdA : ∀ x : A, (x : Y) ∈ B →
      x ∈ TopManifold.boundary 3 A ∧ Subtype.val ⁻¹' B ∈ 𝓝[TopManifold.boundary 3 A] x)
    (hbdB : ∀ x : B, (x : Y) ∈ A →
      x ∈ TopManifold.boundary 3 B ∧ Subtype.val ⁻¹' A ∈ 𝓝[TopManifold.boundary 3 B] x) :
    ∃ S : SeifertFibration Y, (∀ a b : A, S.fibres a b ↔ SA.fibres a b) ∧
      (∀ a b : B, S.fibres a b ↔ SB.fibres a b) ∧
        ∀ x y, S.fibres x y → (x ∈ A → y ∈ A) ∧ (x ∈ B → y ∈ B) := by
  have satA := fun (a b : A) (ha : (a : Y) ∈ B) (h : SA.fibres a b) =>
    mem_of_rel_of_nhdsWithin_boundary SA hB hbdA ha h
  have satB := fun (a b : B) (ha : (a : Y) ∈ A) (h : SB.fibres a b) =>
    mem_of_rel_of_nhdsWithin_boundary SB hA hbdB ha h
  obtain ⟨r, hRA, hRB, hsat⟩ := exists_setoid_union hAB SA.fibres SB.fibres hagree satA satB
  suffices hloc : ∀ x : Y, ∃ (N : Set Y) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r y x} ∧ (∀ a ∈ N, ∀ b, r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r a b ↔ (fibredSolidTorus p q).r (e a) (e b) from
    ⟨SeifertFibration.ofLocalModels hY r hloc, hRA, hRB, hsat⟩
  intro x
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · have hr : ∀ y z, r y z ↔ (∃ a b : A, SA.fibres a b ∧ (a : Y) = y ∧ (b : Y) = z) ∨
          ∃ a b : B, SB.fibres a b ∧ (a : Y) = y ∧ (b : Y) = z := by
        refine fun y z => ⟨fun h => ?_, ?_⟩
        · rcases (hAB.symm ▸ mem_univ y : y ∈ A ∪ B) with hy | hy
          · exact .inl ⟨⟨y, hy⟩, ⟨z, (hsat _ _ h).1 hy⟩, (hRA _ _).1 h, rfl, rfl⟩
          · exact .inr ⟨⟨y, hy⟩, ⟨z, (hsat _ _ h).2 hy⟩, (hRB _ _).1 h, rfl, rfl⟩
        · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
          exacts [(hRA a b).2 h, (hRB a b).2 h]
      obtain ⟨Ψ, hΨ, hx, hΨr, hΨs⟩ :=
        exists_gluedTube hA hB hAB SA SB hagree hbdA hbdB (r := r) hr hxA hxB
      exact exists_nhds_of_tube hΨ hx hΨr hΨs
    · let U : Set A := {a | (a : Y) ∉ B}
      have hj : IsOpenEmbedding fun u : U => ((u : A) : Y) := by
        refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
        have : range (fun u : U => ((u : A) : Y)) = Bᶜ := by
          ext y
          exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hy =>
            ⟨⟨⟨y, (hAB.symm ▸ mem_univ y : y ∈ A ∪ B).resolve_right hy⟩, hy⟩, rfl⟩⟩
        rw [this]
        exact hB.isOpen_compl
      refine exists_nhds_of_isOpenEmbedding hj (s := Setoid.comap Subtype.val SA.fibres)
        (r := r) (u := ⟨⟨x, hxA⟩, hxB⟩) (fun a b => (hRA a b).symm) ?_ <|
          exists_nhds_restrict SA.exists_nhds U
            (hB.preimage continuous_subtype_val).isOpen_compl
            (fun a ha b hab hb => ha (satA _ _ hb (SA.fibres.symm hab))) _
      exact fun a y h => ⟨⟨⟨y, (hsat _ _ h).1 a.1.2⟩, fun hy =>
        a.2 ((hsat _ _ (r.symm h)).2 hy)⟩, rfl⟩
  · have hxB : x ∈ B := (hAB.symm ▸ mem_univ x : x ∈ A ∪ B).resolve_left hxA
    let U : Set B := {a | (a : Y) ∉ A}
    have hj : IsOpenEmbedding fun u : U => ((u : B) : Y) := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      have : range (fun u : U => ((u : B) : Y)) = Aᶜ := by
        ext y
        exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hy =>
          ⟨⟨⟨y, (hAB.symm ▸ mem_univ y : y ∈ A ∪ B).resolve_left hy⟩, hy⟩, rfl⟩⟩
      rw [this]
      exact hA.isOpen_compl
    refine exists_nhds_of_isOpenEmbedding hj (s := Setoid.comap Subtype.val SB.fibres)
      (r := r) (u := ⟨⟨x, hxB⟩, hxA⟩) (fun a b => (hRB a b).symm) ?_ <|
        exists_nhds_restrict SB.exists_nhds U
          (hA.preimage continuous_subtype_val).isOpen_compl
          (fun a ha b hab hb => ha (satB _ _ hb (SB.fibres.symm hab))) _
    exact fun a y h => ⟨⟨⟨y, (hsat _ _ h).2 a.1.2⟩, fun hy =>
      a.2 ((hsat _ _ (r.symm h)).1 hy)⟩, rfl⟩

/-- **Gluing over open parts.** An orientable 3-manifold covered by two open parts with Seifert
fibrations that have the same fibres in the common part has a Seifert fibration that restricts to
both. -/
theorem exists_seifertFibration_openUnion (hY : IsOrientableManifold Y) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : A ∪ B = univ) (SA : SeifertFibration A) (SB : SeifertFibration B)
    (hagree : ∀ (x y : A) (x' y' : B), (x : Y) = x' → (y : Y) = y' →
      (SA.fibres x y ↔ SB.fibres x' y'))
    (satA : ∀ a b : A, (a : Y) ∈ B → SA.fibres a b → (b : Y) ∈ B)
    (satB : ∀ a b : B, (a : Y) ∈ A → SB.fibres a b → (b : Y) ∈ A) :
    ∃ S : SeifertFibration Y, (∀ a b : A, S.fibres a b ↔ SA.fibres a b) ∧
      ∀ a b : B, S.fibres a b ↔ SB.fibres a b := by
  obtain ⟨r, hRA, hRB, hsat⟩ := exists_setoid_union hAB SA.fibres SB.fibres hagree satA satB
  refine ⟨SeifertFibration.ofLocalModels hY r fun x => ?_, hRA, hRB⟩
  rcases (hAB.symm ▸ mem_univ x : x ∈ A ∪ B) with hx | hx
  · exact exists_nhds_of_isOpenEmbedding hA.isOpenEmbedding_subtypeVal
      (fun a b => (hRA a b).symm) (fun a y h => ⟨⟨y, (hsat _ _ h).1 a.2⟩, rfl⟩)
      (SA.exists_nhds ⟨x, hx⟩)
  · exact exists_nhds_of_isOpenEmbedding hB.isOpenEmbedding_subtypeVal
      (fun a b => (hRB a b).symm) (fun a y h => ⟨⟨y, (hsat _ _ h).2 a.2⟩, rfl⟩)
      (SB.exists_nhds ⟨x, hx⟩)

end NormalSurfaces.TorusFamily
