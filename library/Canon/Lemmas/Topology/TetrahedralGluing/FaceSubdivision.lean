/-
Subdividing the tetrahedra and faces of a gluing.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Decomposition
import Canon.Lemmas.Topology.TetrahedralGluing.FaceStar
import Canon.Lemmas.Topology.TetrahedralGluing.PatchFamily

/-!
# Gluings subdivided at tetrahedra and faces

The cone subdivision of a gluing has the cone over each face from the centre of its tetrahedron,
indexed by the face.  The face subdivision has a tetrahedron for each tetrahedron `t` and two
labels `a ≠ k`: the label `a` stands for the centre of `t`, the label `k` for the centre of the
face `a`, and the two others for themselves.  A gluing is exchanged for both by the four moves,
keeping marks that are the same across glued faces.
-/

open Equiv

namespace TetrahedralGluing

variable {σ : Type} (K : TetrahedralGluing σ)

/-- The marks at corners are the same across every glued face. -/
def RespectsGluing (m : σ × Fin 4 → Prop) : Prop :=
  ∀ t a c, a ≠ c → (m ((K.partner (t, a)).1, K.vertexMap (t, a) c) ↔ m (t, c))

/-- The cones over the faces of the tetrahedra from their centres, the label of a face standing
for the centre. -/
def coneSubdivision : TetrahedralGluing (σ × Fin 4) where
  partner x := if x.2 = x.1.2 then (K.partner x.1, (K.partner x.1).2) else ((x.1.1, x.2), x.1.2)
  vertexMap x := if x.2 = x.1.2 then K.vertexMap x.1 else swap x.1.2 x.2
  partner_partner x := by
    obtain ⟨f, c⟩ := x
    by_cases h : c = f.2
    · simp [h, K.partner_partner]
    · simp [h, Ne.symm h]
  partner_ne x := by
    obtain ⟨⟨t, a⟩, c⟩ := x
    by_cases h : c = a
    · simp [h, K.partner_ne]
    · simp [h]
  vertexMap_self x := by
    obtain ⟨f, c⟩ := x
    by_cases h : c = f.2
    · simp [h, K.vertexMap_self]
    · simp [h]
  vertexMap_partner x := by
    obtain ⟨f, c⟩ := x
    by_cases h : c = f.2
    · simp [h, K.vertexMap_partner]
    · simp [h, Ne.symm h, swap_comm]

/-- The marks of the old vertices in the cone subdivision. -/
def coneMarks (m : σ × Fin 4 → Prop) (x : (σ × Fin 4) × Fin 4) : Prop :=
  x.2 ≠ x.1.2 ∧ m (x.1.1, x.2)

/-- A gluing of several tetrahedra is exchanged for its cone subdivision by 1–4 moves. -/
theorem markedEquivalent_coneSubdivision [Finite σ] [Nontrivial σ] (m : σ × Fin 4 → Prop) :
    MarkedEquivalent ⟨K, m⟩ ⟨coneSubdivision K, coneMarks m⟩ := by
  classical
  let P := Patch.sigma fun _ : σ => Patch.tetrahedron
  let Q := Patch.sigma fun _ : σ => Patch.coneTetrahedra
  let e : (Σ _ : σ, Fin 1) ≃ σ :=
    (Equiv.sigmaEquivProd σ (Fin 1)).trans (Equiv.prodUnique σ (Fin 1))
  let d : (Σ _ : σ, Fin 4) ≃ σ × Fin 4 := Equiv.sigmaEquivProd σ (Fin 4)
  have hP : P.HasInner K e fun _ => 1 := by
    rintro ⟨⟨t, i⟩, a⟩ g h
    simp [P, Patch.sigma, Patch.tetrahedron] at h
  have hQ : Q.HasInner (coneSubdivision K) d fun _ => 1 := by
    have key : ∀ (a c : Fin 4) g, Patch.coneTetrahedra.partner (.inl (a, c)) = .inl g →
        c ≠ a ∧ g = (c, a) ∧ Patch.coneTetrahedra.map (.inl (a, c)) = swap a c := by
      decide +kernel
    rintro ⟨⟨t, a⟩, c⟩ g h
    change Sum.map _ _ (Patch.coneTetrahedra.partner (.inl (a, c))) = _ at h
    cases hp : Patch.coneTetrahedra.partner (.inl (a, c)) with
    | inr b => simp [hp] at h
    | inl k =>
      obtain ⟨hca, rfl, hm⟩ := key a c k hp
      simp only [hp, Sum.map_inl, Sum.inl.injEq] at h
      subst h
      refine ⟨by simp [d, coneSubdivision, hca], ?_⟩
      change _ = 1 * Patch.coneTetrahedra.map (.inl (a, c)) * 1⁻¹
      simp [d, coneSubdivision, hca, hm]
  obtain ⟨C, hC⟩ := P.exists_context K e (fun _ => 1) hP
  refine (P.markedEquivalent_of_context K m e _ hP C hC).symm.trans ?_
  refine ((Patch.MarkedEquivalent.sigma_of (p := False) (μ := fun t c => m (t, c.2))
    (ν := fun t c => c.2 ≠ c.1 ∧ m (t, c.2)) (Q := fun _ => Patch.coneTetrahedra)
      (fun t τ D n hτ => ?_)) _ C _
        (.inr (.inr ⟨inferInstance, fun _ => ⟨inferInstance, inferInstance⟩⟩))).trans
    (Q.markedEquivalent_of_context (coneSubdivision K) (coneMarks m) d _ hQ C ?_)
  · let μ : Fin 5 → Prop := fun i => if h : i.val < 4 then m (t, ⟨i, h⟩) else False
    have h1 : (fun c => μ (Patch.oneVertex c)) = fun c : Fin 1 × Fin 4 => m (t, c.2) := by
      funext c
      simp [μ, Patch.oneVertex]
    have h4 : (fun c => μ (Patch.fourVertex c)) =
        fun c : Fin 4 × Fin 4 => c.2 ≠ c.1 ∧ m (t, c.2) := by
      funext c
      by_cases hc : c.2 = c.1
      · simp [μ, Patch.fourVertex, hc]
      · simp [μ, Patch.fourVertex, hc]
    have := hτ.resolve_left id
    have := Relation.EqvGen.rel _ _ (MarkedStep.oneFour D n μ (by simp [μ]))
    simp only [Function.comp_def, h1, h4] at this
    exact this
  · intro b b' hbb
    obtain ⟨⟨t, i⟩, ⟨t', i'⟩⟩ := (b, b')
    obtain ⟨h1, h2⟩ := hC _ _ hbb
    have hP' : ∀ t i, P.portSite e (fun _ => 1) ⟨t, i⟩ = ((t, i), swap i 3) := fun t i => by
      simp [Patch.portSite, P, e, Patch.portFace, Patch.sigma, Patch.tetrahedron]
    have hQ' : ∀ t i, Q.portSite d (fun _ => 1) ⟨t, i⟩ = (((t, i), i), swap i 3) := fun t i => by
      simp [Patch.portSite, Q, d, Patch.portFace, Patch.sigma, Patch.coneTetrahedra]
    simp only [hP'] at h1 h2
    simp only [hQ', coneSubdivision, if_true, h1, h2]
    exact ⟨trivial, trivial⟩

/-- A tetrahedron of a gluing with two different labels. -/
abbrev FaceFlag (σ : Type) : Type :=
  σ × {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

/-- The gluing subdivided at the centres of tetrahedra and of faces. -/
def faceSubdivision : TetrahedralGluing (FaceFlag σ) where
  partner x :=
    if h : x.2 = x.1.2.1.1 then
      (((K.partner (x.1.1, x.1.2.1.1)).1, ⟨((K.partner (x.1.1, x.1.2.1.1)).2,
        K.vertexMap (x.1.1, x.1.2.1.1) x.1.2.1.2), by
          rw [← K.vertexMap_self]
          exact (K.vertexMap _).injective.ne x.1.2.2⟩), (K.partner (x.1.1, x.1.2.1.1)).2)
    else if x.2 = x.1.2.1.2 then ((x.1.1, ⟨(x.1.2.1.2, x.1.2.1.1), x.1.2.2.symm⟩), x.1.2.1.1)
    else ((x.1.1, ⟨(x.1.2.1.1, x.2), Ne.symm h⟩), x.1.2.1.2)
  vertexMap x :=
    if x.2 = x.1.2.1.1 then K.vertexMap (x.1.1, x.1.2.1.1)
    else if x.2 = x.1.2.1.2 then swap x.1.2.1.1 x.1.2.1.2
    else swap x.1.2.1.2 x.2
  partner_partner x := by
    obtain ⟨⟨t, ⟨⟨a, k⟩, hak⟩⟩, c⟩ := x
    by_cases h : c = a
    · simp [h, K.partner_partner, K.vertexMap_partner]
    by_cases h' : c = k
    · subst h'
      simp [h, Ne.symm h]
    · simp [h, h', Ne.symm hak, Ne.symm h']
  partner_ne x := by
    obtain ⟨⟨t, ⟨⟨a, k⟩, hak⟩⟩, c⟩ := x
    by_cases h : c = a
    · simp only [h, dite_true, ne_eq, Prod.mk.injEq, not_and]
      intro h1 h2
      exact K.partner_ne (t, a) (Prod.ext h1.1 h2)
    by_cases h' : c = k
    · subst h'
      simp [h]
    · simp [h, h']
  vertexMap_self x := by
    obtain ⟨⟨t, ⟨⟨a, k⟩, hak⟩⟩, c⟩ := x
    by_cases h : c = a
    · simp [h, K.vertexMap_self]
    by_cases h' : c = k
    · subst h'
      simp [h]
    · simp [h, h']
  vertexMap_partner x := by
    obtain ⟨⟨t, ⟨⟨a, k⟩, hak⟩⟩, c⟩ := x
    by_cases h : c = a
    · simp [h, K.vertexMap_partner]
    by_cases h' : c = k
    · subst h'
      simp [h, Ne.symm h, swap_comm]
    · simp [h, h', Ne.symm hak, Ne.symm h', swap_comm]

/-- The marks of the old vertices in the face subdivision. -/
def faceMarks (m : σ × Fin 4 → Prop) (x : FaceFlag σ × Fin 4) : Prop :=
  x.2 ≠ x.1.2.1.1 ∧ x.2 ≠ x.1.2.1.2 ∧ m (x.1.1, x.2)

section Pairs

/-- The two sides of a pair of glued faces. -/
def pairSide (f : σ × Fin 4) (i : Fin 2) : σ × Fin 4 :=
  if i = 0 then f else K.partner f

/-- The labels of the two sides of a pair of glued faces read from the bipyramid. -/
def pairLabel (f : σ × Fin 4) (i : Fin 2) : Perm (Fin 4) :=
  if i = 0 then swap f.2 3 else K.vertexMap f * swap f.2 3

/-- The apex of a side is the label of its face. -/
theorem pairLabel_three (f : σ × Fin 4) (i : Fin 2) :
    K.pairLabel f i 3 = (K.pairSide f i).2 := by
  simp only [pairLabel, pairSide]
  split <;> simp [K.vertexMap_self]

/-- A vertex of a common face is not an apex. -/
theorem pairLabel_castSucc_ne (f : σ × Fin 4) (i : Fin 2) (k : Fin 3) :
    K.pairLabel f i k.castSucc ≠ (K.pairSide f i).2 := by
  rw [← K.pairLabel_three]
  exact (K.pairLabel f i).injective.ne (Fin.castSucc_ne_last k)

/-- The cone subdivision is exchanged for the face subdivision by 1–4 and 2–3 moves. -/
theorem markedEquivalent_faceSubdivision [Finite σ] {m : σ × Fin 4 → Prop}
    (hm : K.RespectsGluing m) :
    MarkedEquivalent ⟨coneSubdivision K, coneMarks m⟩ ⟨faceSubdivision K, faceMarks m⟩ := by
  classical
  let idx := Finite.equivFin (σ × Fin 4)
  let J := {f : σ × Fin 4 // idx f < idx (K.partner f)}
  let side : (Σ _ : J, Fin 2) → σ × Fin 4 := fun x => K.pairSide x.1.1 x.2
  have hside : Function.Bijective side := by
    refine ⟨?_, fun g => ?_⟩
    · rintro ⟨⟨f, hf⟩, i⟩ ⟨⟨f', hf'⟩, i'⟩ h
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals obtain rfl | rfl : i' = 0 ∨ i' = 1 := by omega
      all_goals simp only [side, pairSide, if_true, Fin.reduceEq, if_false] at h
      · subst h
        rfl
      · subst h
        rw [K.partner_partner] at hf
        exact absurd hf hf'.asymm
      · subst h
        rw [K.partner_partner] at hf'
        exact absurd hf' hf.asymm
      · obtain rfl : f = f' := by rw [← K.partner_partner f, h, K.partner_partner]
        rfl
    · rcases lt_or_gt_of_ne (idx.injective.ne (K.partner_ne g)) with h | h
      · exact ⟨⟨⟨K.partner g, by rwa [K.partner_partner]⟩, 1⟩, by
          simp [side, pairSide, K.partner_partner]⟩
      · exact ⟨⟨⟨g, h⟩, 0⟩, rfl⟩
  let e := Equiv.ofBijective side hside
  let π : (Σ _ : J, Fin 2) → Perm (Fin 4) := fun x => K.pairLabel x.1.1 x.2
  let star : (Σ _ : J, Fin 2 × Fin 3) → FaceFlag σ := fun x =>
    ((K.pairSide x.1.1 x.2.1).1, ⟨((K.pairSide x.1.1 x.2.1).2,
      K.pairLabel x.1.1 x.2.1 x.2.2.castSucc), (K.pairLabel_castSucc_ne _ _ _).symm⟩)
  have hstar : Function.Bijective star := by
    refine ⟨?_, ?_⟩
    · rintro ⟨j, i, k⟩ ⟨j', i', k'⟩ h
      simp only [star, Prod.mk.injEq, Subtype.mk.injEq] at h
      have := hside.1 (a₁ := ⟨j, i⟩) (a₂ := ⟨j', i'⟩) (Prod.ext h.1 h.2.1)
      simp only [Sigma.mk.injEq, heq_eq_eq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [Fin.castSucc_injective _ ((K.pairLabel j.1 i).injective h.2.2)]
    · rintro ⟨t, ⟨⟨a, k⟩, hak⟩⟩
      obtain ⟨⟨j, i⟩, hji⟩ := hside.2 (t, a)
      obtain ⟨c, rfl⟩ := (K.pairLabel j.1 i).surjective k
      have hc : c ≠ 3 := fun hc => hak (by
        simp only [side] at hji
        simp [hc, K.pairLabel_three, hji])
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hc
      simp only [side] at hji
      exact ⟨⟨j, i, k⟩, by simp [star, hji]⟩
  let d := Equiv.ofBijective star hstar
  let ρ : (Σ _ : J, Fin 2 × Fin 3) → Perm (Fin 4) := fun x => K.pairLabel x.1.1 x.2.1
  let P := Patch.sigma fun _ : J => Patch.twoBipyramid
  let Q := Patch.sigma fun _ : J => Patch.faceStar
  have hswap : ∀ (p : Perm (Fin 4)) a b, swap (p a) (p b) = p * swap a b * p⁻¹ := fun p a b =>
    swap_apply_apply p a b
  have hP : P.HasInner (coneSubdivision K) e π := by
    have key : ∀ (i : Fin 2) (a : Fin 4) g, Patch.twoBipyramid.partner (.inl (i, a)) = .inl g →
        a = 3 ∧ g = (1 - i, 3) ∧ Patch.twoBipyramid.map (.inl (i, a)) = 1 := by
      decide +kernel
    rintro ⟨⟨⟨f, hf⟩, i⟩, a⟩ g h
    change Sum.map _ _ (Patch.twoBipyramid.partner (.inl (i, a))) = _ at h
    cases hp : Patch.twoBipyramid.partner (.inl (i, a)) with
    | inr b => simp [hp] at h
    | inl k =>
      obtain ⟨rfl, rfl, hk⟩ := key i a k hp
      simp only [hp, Sum.map_inl, Sum.inl.injEq] at h
      subst h
      change (coneSubdivision K).partner (side _, K.pairLabel f i 3) = (side _, K.pairLabel f _ 3) ∧
        (coneSubdivision K).vertexMap (side _, K.pairLabel f i 3) =
          K.pairLabel f (1 - i) * Patch.twoBipyramid.map (.inl (i, 3)) * (K.pairLabel f i)⁻¹
      simp only [hk, side, K.pairLabel_three]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [coneSubdivision, pairSide, pairLabel, mul_assoc]
      · simp [coneSubdivision, pairSide, pairLabel, K.partner_partner,
          K.vertexMap_partner]
  have hQ : Q.HasInner (faceSubdivision K) d ρ := by
    have key : ∀ (i : Fin 2) (k : Fin 3) (c : Fin 4) g,
        Patch.faceStar.partner (.inl ((i, k), c)) = .inl g →
        c ≠ k.castSucc ∧ (c = 3 ∧ g = ((1 - i, k), 3) ∧
            Patch.faceStar.map (.inl ((i, k), c)) = 1 ∨
          c ≠ 3 ∧ g.1.1 = i ∧ g.1.2.castSucc = c ∧ g.2 = k.castSucc ∧
            Patch.faceStar.map (.inl ((i, k), c)) = swap k.castSucc c) := by
      decide +kernel
    rintro ⟨⟨⟨f, hf⟩, i, k⟩, c⟩ g h
    change Sum.map _ _ (Patch.faceStar.partner (.inl ((i, k), c))) = _ at h
    cases hp : Patch.faceStar.partner (.inl ((i, k), c)) with
    | inr b => simp [hp] at h
    | inl l =>
      simp only [hp, Sum.map_inl, Sum.inl.injEq] at h
      subst h
      obtain ⟨hck, ⟨rfl, rfl, hk⟩ | ⟨hc, hl1, hl2, hl3, hk⟩⟩ := key i k c l hp
      · change (faceSubdivision K).partner (star _, K.pairLabel f i 3) =
            (star _, K.pairLabel f _ 3) ∧
          (faceSubdivision K).vertexMap (star _, K.pairLabel f i 3) =
            K.pairLabel f (1 - i) * Patch.faceStar.map (.inl ((i, k), 3)) * (K.pairLabel f i)⁻¹
        simp only [hk, star, K.pairLabel_three]
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [faceSubdivision, pairSide, pairLabel, mul_assoc]
        · simp [faceSubdivision, pairSide, pairLabel, K.partner_partner,
            K.vertexMap_partner]
      · obtain ⟨⟨i', k'⟩, c'⟩ := l
        simp only at hl1 hl2 hl3
        subst hl1 hl2 hl3
        change (faceSubdivision K).partner (star _, K.pairLabel f i' k'.castSucc) =
            (star _, K.pairLabel f i' k.castSucc) ∧
          (faceSubdivision K).vertexMap (star _, K.pairLabel f i' k'.castSucc) =
            K.pairLabel f i' * Patch.faceStar.map (.inl ((i', k), k'.castSucc)) *
              (K.pairLabel f i')⁻¹
        have h1 : K.pairLabel f i' k'.castSucc ≠ (K.pairSide f i').2 :=
          K.pairLabel_castSucc_ne _ _ _
        have h2 : K.pairLabel f i' k'.castSucc ≠ K.pairLabel f i' k.castSucc :=
          (K.pairLabel f i').injective.ne hck
        simp [hk, star, faceSubdivision, h1, h2, hswap]
  obtain ⟨C, hC⟩ := P.exists_context (coneSubdivision K) e π hP
  refine (P.markedEquivalent_of_context (coneSubdivision K) (coneMarks m) e π hP C hC).symm.trans
    ?_
  let μ : J → Fin 6 → Prop := fun j =>
    ![m (j.1.1, swap j.1.2 3 0), m (j.1.1, swap j.1.2 3 1), m (j.1.1, swap j.1.2 3 2),
      False, False, False]
  have hμ : ∀ (j : J) (i : Fin 2) (c : Fin 4),
      μ j (Patch.twoName i c) ↔ c ≠ 3 ∧ m ((K.pairSide j.1 i).1, K.pairLabel j.1 i c) := by
    intro j i c
    have hside' : ∀ c, c ≠ 3 → (m ((K.pairSide j.1 i).1, K.pairLabel j.1 i c) ↔
        m (j.1.1, swap j.1.2 3 c)) := by
      intro c hc
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rfl
      · simp only [pairSide, pairLabel, Fin.reduceEq, if_false, Perm.mul_apply]
        refine hm j.1.1 j.1.2 _ fun e' => hc ?_
        exact (swap j.1.2 3).injective (e'.symm.trans (swap_apply_right _ _).symm)
    obtain rfl | hc := eq_or_ne c 3
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals simp [μ, Patch.twoName, Patch.twoVertex]
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hc
      rw [hside' _ hc, and_iff_right hc]
      fin_cases k <;> simp [μ, Patch.twoName, Patch.twoVertex]
  have hold : (fun c : (Σ _ : J, Fin 2) × Fin 4 => coneMarks m (e c.1, π c.1 c.2)) =
      Patch.sigmaMarks fun j c => μ j (Patch.twoName c.1 c.2) := by
    funext ⟨⟨j, i⟩, c⟩
    refine propext (Iff.trans ?_ (hμ j i c).symm)
    simp only [coneMarks, e, Equiv.ofBijective_apply, side, π, ← K.pairLabel_three,
      EmbeddingLike.apply_eq_iff_eq, ne_eq]
  rw [hold]
  refine ((Patch.MarkedEquivalent.sigma (ν := fun j c => μ j (Patch.starName c.1 c.2))
    (Q := fun _ => Patch.faceStar)
    fun j => Patch.markedEquivalent_faceStar (μ j) (by simp [μ])) _ C _).trans ?_
  have hnew : (fun c : (Σ _ : J, Fin 2 × Fin 3) × Fin 4 => faceMarks m (d c.1, ρ c.1 c.2)) =
      Patch.sigmaMarks fun j c => μ j (Patch.starName c.1 c.2) := by
    funext ⟨⟨j, i, k⟩, c⟩
    refine propext ?_
    simp only [faceMarks, d, Equiv.ofBijective_apply, star, ρ, ← K.pairLabel_three,
      EmbeddingLike.apply_eq_iff_eq, ne_eq, Patch.sigmaMarks, Patch.starName]
    by_cases hc : c = k.castSucc
    · simp [hc, μ]
    · rw [if_neg hc, hμ]
      simp [hc]
  rw [← hnew]
  refine Q.markedEquivalent_of_context (faceSubdivision K) (faceMarks m) d ρ hQ C fun b b' hb => ?_
  obtain ⟨h1, h2⟩ := hC b b' hb
  obtain ⟨⟨f, hf⟩, i, k⟩ := b
  obtain ⟨⟨f', hf'⟩, i', k'⟩ := b'
  have hP' : ∀ (j : J) (i : Fin 2) (k : Fin 3), P.portSite e π ⟨j, i, k⟩ =
      ((K.pairSide j.1 i, K.pairLabel j.1 i k.castSucc),
        K.pairLabel j.1 i * swap k.castSucc 3) := fun j i k => by
    simp [Patch.portSite, P, e, π, side, Patch.portFace, Patch.sigma, Patch.twoBipyramid]
  have hQ' : ∀ (j : J) (i : Fin 2) (k : Fin 3), Q.portSite d ρ ⟨j, i, k⟩ =
      ((star ⟨j, i, k⟩, K.pairLabel j.1 i k.castSucc),
        K.pairLabel j.1 i * swap k.castSucc 3) := fun j i k => by
    simp [Patch.portSite, Q, d, ρ, Patch.portFace, Patch.sigma, Patch.faceStar]
  simp only [hP'] at h1 h2
  simp only [hQ', star]
  have hne : K.pairLabel f i k.castSucc ≠ (K.pairSide f i).2 := K.pairLabel_castSucc_ne _ _ _
  simp only [coneSubdivision, hne, if_false, Prod.ext_iff] at h1 h2
  simp only [faceSubdivision, hne, dite_false, if_true, if_false, ← h2, ← h1.1.1, ← h1.1.2,
    ← h1.2]
  exact ⟨trivial, trivial⟩

end Pairs

end TetrahedralGluing
