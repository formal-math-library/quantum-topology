/-
The sides of a piece in each face of its tetrahedron.
-/
import Canon.Lemmas.NormalSurface.Gluing.SurfacePolygons
import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations

/-!
# The sides of a piece in a face

A piece read as a polygon has in each face as many sides as it has normal arcs there: the corners
in the face are the points of the piece on its three edges, two for each side.

* `NormalSurfaces.ncard_face_eq`: the count.
-/

open Set Metric NormalSurface

namespace NormalSurfaces

variable {D : Set (stdSimplex ℝ (Fin 4))} {n : ℕ} [NeZero n] {h : ℂ → stdSimplex ℝ (Fin 4)}
  {face : Fin n → Fin 4}

/-- The start of a side is the end of the side before it. -/
theorem rim_start_eq (l : Fin n) :
    Surface.rim n (((l - 1 : Fin n) : ℕ) + 1) = Surface.rim n ((l : ℕ) + (0 : ℝ)) := by
  have h1 : (((l - 1 : Fin n) : ℕ) + 1) % n = (l : ℕ) := by
    have := congrArg Fin.val (sub_add_cancel l 1)
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod] at this
    exact this
  have h2 := Surface.rim_mod_add (NeZero.ne n) (((l - 1 : Fin n) : ℕ) + 1) 0
  rw [h1] at h2
  rw [h2, Nat.cast_add, Nat.cast_one, add_zero]

/-- Different sides end at different points. -/
theorem injective_sideEnd (hP : IsPolygonPiece D h face) :
    Function.Injective fun l : Fin n => h (Surface.rim n ((l : ℕ) + 1)) := by
  intro l m he
  obtain ⟨z, hz⟩ := (Surface.rim_eq_rim_iff (NeZero.ne n)).1
    (hP.injOn (Surface.rim_mem_closedBall _ _) (Surface.rim_mem_closedBall _ _) he)
  have hz' : (l : ℤ) = m + z * n := by
    have := add_right_cancel (show ((l : ℕ) : ℝ) + 1 = ((m : ℕ) + z * n) + 1 by linarith)
    exact_mod_cast this
  refine Fin.ext ?_
  have hl : (l : ℤ) < n := by exact_mod_cast l.2
  have hm : (m : ℤ) < n := by exact_mod_cast m.2
  have hl0 : (0 : ℤ) ≤ (l : ℕ) := Int.natCast_nonneg _
  have hm0 : (0 : ℤ) ≤ (m : ℕ) := Int.natCast_nonneg _
  have h0 : z = 0 := by
    rcases lt_trichotomy z 0 with h' | h' | h'
    · nlinarith
    · exact h'
    · nlinarith
  rw [h0] at hz'
  omega

/-- A point of a piece lies in two faces at most. -/
theorem not_three_zeros (hP : IsPolygonPiece D h face) {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ D)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : (y : Fin 4 → ℝ) a = 0)
    (hb : (y : Fin 4 → ℝ) b = 0) : (y : Fin 4 → ℝ) c ≠ 0 := by
  intro hc
  obtain ⟨l, rfl⟩ := hP.exists_corner hy hab ha hb
  rcases (hP.start l a).1 ha with rfl | rfl <;> rcases (hP.start l b).1 hb with rfl | rfl <;>
    rcases (hP.start l c).1 hc with rfl | rfl <;> simp_all

/-- **A piece has in each face as many sides as normal arcs.** -/
theorem ncard_face_eq {k : Fin 10} (hD : IsPieceOfType k D) (hP : IsPolygonPiece D h face)
    (a : Fin 4) : {l | face l = a}.ncard = ∑ b, arcNumber k a b := by
  obtain ⟨b, c, d, hba, hca, hda, hbc, hbd, hcd, huniv⟩ : ∃ b c d : Fin 4, b ≠ a ∧ c ≠ a ∧
      d ≠ a ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ (Finset.univ : Finset (Fin 4)) = {a, b, c, d} :=
    (by decide : ∀ a : Fin 4, ∃ b c d : Fin 4, b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (Finset.univ : Finset (Fin 4)) = {a, b, c, d}) a
  have hcases : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d := fun i => by
    simpa [huniv] using Finset.mem_univ i
  set C := {l | face l = a}
  set K := {l | face l = a ∨ face (l + 1) = a}
  have hK : K.ncard = 2 * C.ncard := by
    have hu : K = C ∪ (· - 1) '' C := by
      ext l
      simp only [K, C, mem_ofPred_eq, mem_union, mem_image]
      refine or_congr Iff.rfl ⟨fun hl => ⟨l + 1, hl, add_sub_cancel_right l 1⟩, ?_⟩
      rintro ⟨m, hm, rfl⟩
      rwa [sub_add_cancel]
    rw [hu, ncard_union_eq (Set.disjoint_left.2 ?_) (toFinite _) (toFinite _),
      ncard_image_of_injective _ sub_left_injective]
    · ring
    · rintro l hl ⟨m, hm, rfl⟩
      exact hP.face_ne (m - 1) (hl.trans (by rw [sub_add_cancel]; exact hm.symm))
  set p := fun l : Fin n => h (Surface.rim n ((l : ℕ) + 1))
  have himage : p '' K = D ∩ edgeOf b c ∪ (D ∩ edgeOf b d ∪ D ∩ edgeOf c d) := by
    apply Subset.antisymm
    · rintro _ ⟨l, hl, rfl⟩
      have hD' : p l ∈ D := hP.image_eq ▸ mem_image_of_mem h (Surface.rim_mem_closedBall _ _)
      have ha : (p l : Fin 4 → ℝ) a = 0 := (hP.corner l a).2 (by
        rcases hl with e | e <;> simp [e])
      obtain ⟨e, hea, he⟩ : ∃ e, e ≠ a ∧ (p l : Fin 4 → ℝ) e = 0 := by
        rcases hl with e | e
        · exact ⟨_, fun e' => hP.face_ne l (e.trans e'.symm), (hP.corner l _).2 (Or.inr rfl)⟩
        · exact ⟨_, fun e' => hP.face_ne l (e'.trans e.symm), (hP.corner l _).2 (Or.inl rfl)⟩
      rcases hcases e with rfl | rfl | rfl | rfl
      · exact absurd rfl hea
      · refine Or.inr (Or.inr ⟨hD', fun i hic hid => ?_⟩)
        rcases hcases i with rfl | rfl | rfl | rfl <;> first | assumption | contradiction
      · refine Or.inr (Or.inl ⟨hD', fun i hib hid => ?_⟩)
        rcases hcases i with rfl | rfl | rfl | rfl <;> first | assumption | contradiction
      · refine Or.inl ⟨hD', fun i hib hic => ?_⟩
        rcases hcases i with rfl | rfl | rfl | rfl <;> first | assumption | contradiction
    · intro y hy
      obtain ⟨e, hea, hyD, hya, hye⟩ : ∃ e, e ≠ a ∧ y ∈ D ∧ (y : Fin 4 → ℝ) a = 0 ∧
          (y : Fin 4 → ℝ) e = 0 := by
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨d, hda, h1, h2 a hba.symm hca.symm, h2 d hbd.symm hcd.symm⟩
        · exact ⟨c, hca, h1, h2 a hba.symm hda.symm, h2 c hbc.symm hcd⟩
        · exact ⟨b, hba, h1, h2 a hca.symm hda.symm, h2 b hbc hbd⟩
      obtain ⟨l, rfl⟩ := hP.exists_corner hyD hea.symm hya hye
      refine ⟨l - 1, ?_, congrArg h (rim_start_eq l)⟩
      rcases (hP.start l a).1 hya with e' | e'
      · exact Or.inl e'.symm
      · exact Or.inr (by rw [sub_add_cancel]; exact e'.symm)
  have hfin : ∀ i j : Fin 4, i ≠ j → (D ∩ edgeOf i j).encard ≠ ⊤ := fun i j hij => by
    obtain ⟨e, hei, hej⟩ := (by decide : ∀ i j : Fin 4, ∃ e, e ≠ i ∧ e ≠ j) i j
    rw [encard_inter_edgeOf hD hei hej hij]
    exact ENat.natCast_ne_top _
  have hdisj1 : Disjoint (D ∩ edgeOf b c) (D ∩ edgeOf b d ∪ D ∩ edgeOf c d) :=
    Set.disjoint_left.2 fun y h1 h2 => by
      have ha := h1.2 a hba.symm hca.symm
      have hd := h1.2 d hbd.symm hcd.symm
      rcases h2 with h2 | h2
      · exact not_three_zeros hP h1.1 hda.symm hca.symm hcd.symm ha hd (h2.2 c hbc.symm hcd)
      · exact not_three_zeros hP h1.1 hda.symm hba.symm hbd.symm ha hd (h2.2 b hbc hbd)
  have hdisj2 : Disjoint (D ∩ edgeOf b d) (D ∩ edgeOf c d) :=
    Set.disjoint_left.2 fun y h1 h2 => not_three_zeros hP h1.1 hba.symm hca.symm hbc
      (h1.2 a hba.symm hda.symm) (h2.2 b hbc hbd) (h1.2 c hbc.symm hcd)
  have he : (p '' K).encard = ((2 * ∑ i, arcNumber k a i : ℕ) : ℕ∞) := by
    rw [himage, encard_union_eq hdisj1, encard_union_eq hdisj2,
      encard_inter_edgeOf hD hba.symm hca.symm hbc, encard_inter_edgeOf hD hba.symm hda.symm hbd,
      encard_inter_edgeOf hD hca.symm hda.symm hcd, huniv, Finset.sum_insert (by
        simp [hba.symm, hca.symm, hda.symm]), Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_pair hcd, show arcNumber k a a = 0 by simp [arcNumber]]
    norm_cast
    ring
  rw [(injective_sideEnd hP).encard_image, (toFinite K).encard_eq_coe_toFinset_card,
    ← ncard_eq_toFinset_card K (toFinite K), hK] at he
  have : 2 * C.ncard = 2 * ∑ i, arcNumber k a i := by exact_mod_cast he
  omega

end NormalSurfaces
