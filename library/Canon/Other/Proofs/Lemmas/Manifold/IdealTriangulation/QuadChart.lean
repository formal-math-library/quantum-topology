import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.GluingInvariance
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SquareModel

/-!
# The square chart of two adjacent faces

Two different faces with an edge in common glue to a continuous map of the closed square which is
injective and positive on the open square, covers there the two open faces and the open edge, and
runs on the four sides along the other edges of the two faces, anticlockwise. That the two faces
run along their common edge in opposite directions follows from positivity on the open square.
-/

noncomputable section

open Set Filter Topology

namespace Canon

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- On each side the face map is the edge in a strictly monotone parameter onto the interval. -/
lemma exists_side_parameter_bijOn (f : Fin T.numFaces) (k : Fin 3) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ BijOn φ (Icc 0 1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, T.edge (T.side f k) (φ s) = T.face f (sidePath k s) := by
  obtain ⟨φ, hc, hm, h₀, h₁, he⟩ := T.exists_side_parameter f k
  set a := T.edge (T.side f k)
  have hside : ∀ s ∈ Ioo (0 : ℝ) 1, sidePath k s ∈ stdTriangleSide k := fun s hs =>
    sidePath_image k ▸ mem_image_of_mem _ hs
  have hIoo : ∀ s ∈ Ioo (0 : ℝ) 1, φ s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    obtain ⟨t, ht, hta⟩ := (T.face_side f k).mapsTo (hside s hs)
    have hn : a (φ s) ∉ S.marked := by
      rw [he s (Ioo_subset_Icc_self hs), ← hta]; exact a.notMem_marked t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hm (Ioo_subset_Icc_self hs)) with h | h | h
    · exact absurd (h ▸ a.zero_mem) hn
    · exact absurd (h ▸ a.one_mem) hn
    · exact h
  have hi : InjOn φ (Ioo 0 1) := fun s hs t ht e => sidePath_injective k <|
    (T.face_side f k).injOn (hside s hs) (hside t ht)
      (by rw [← he s (Ioo_subset_Icc_self hs), ← he t (Ioo_subset_Icc_self ht), e])
  have hne : φ 0 ≠ φ 1 := by
    intro e
    rcases (hc.mono Ioo_subset_Icc_self).strictMonoOn_of_injOn_Ioo zero_lt_one hi with hmono | hmono
    · have hlow : φ 0 ≤ φ (1 / 4) := by
        refine le_of_tendsto ((hc 0 (left_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_mono 0 Ioo_subset_Icc_self |>.trans' (le_of_eq
            (nhdsWithin_Ioo_eq_nhdsGT one_pos).symm))) ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
        exact (hmono ⟨hs.1, by linarith [hs.2]⟩ (by norm_num) hs.2).le
      have hhigh : φ (3 / 4) ≤ φ 1 := by
        refine ge_of_tendsto ((hc 1 (right_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_mono 1 Ioo_subset_Icc_self |>.trans' (le_of_eq
            (nhdsWithin_Ioo_eq_nhdsLT one_pos).symm))) ?_
        filter_upwards [Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with s hs
        exact (hmono (by norm_num) ⟨by linarith [hs.1], hs.2⟩ hs.1).le
      have := hmono (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
        (show (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (by norm_num)
      linarith
    · have hlow : φ (1 / 4) ≤ φ 0 := by
        refine ge_of_tendsto ((hc 0 (left_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_mono 0 Ioo_subset_Icc_self |>.trans' (le_of_eq
            (nhdsWithin_Ioo_eq_nhdsGT one_pos).symm))) ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
        exact (hmono ⟨hs.1, by linarith [hs.2]⟩ (by norm_num) hs.2).le
      have hhigh : φ 1 ≤ φ (3 / 4) := by
        refine le_of_tendsto ((hc 1 (right_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_mono 1 Ioo_subset_Icc_self |>.trans' (le_of_eq
            (nhdsWithin_Ioo_eq_nhdsLT one_pos).symm))) ?_
        filter_upwards [Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with s hs
        exact (hmono (by norm_num) ⟨by linarith [hs.1], hs.2⟩ hs.1).le
      have := hmono (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
        (show (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (by norm_num)
      linarith
  refine ⟨φ, hc, ⟨hm, fun s hs t ht e => ?_, fun y hy => ?_⟩, he⟩
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    all_goals first
      | rfl
      | exact hi hs ht e
      | exact absurd e hne
      | exact absurd e.symm hne
      | (exfalso
         first
         | (obtain ⟨a, b⟩ := hIoo _ hs; rcases h₀ with h | h <;> rcases h₁ with h' | h' <;>
              linarith)
         | (obtain ⟨a, b⟩ := hIoo _ ht; rcases h₀ with h | h <;> rcases h₁ with h' | h' <;>
              linarith))
  · have hsub := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
      (by rwa [uIcc_of_le zero_le_one])
    rw [uIcc_of_le zero_le_one] at hsub
    apply hsub
    rcases h₀ with h | h <;> rcases h₁ with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · rwa [h, h', uIcc_of_le zero_le_one]
    · rwa [h, h', uIcc_of_ge zero_le_one]
    · exact absurd (h.trans h'.symm) hne

/-- The common edge of two sides gives an increasing change of parameter from one to the other,
after reversing the second or not. -/
lemma exists_seam {f₁ f₂ : Fin T.numFaces} {n₁ n₂ : Fin 3} (h : T.side f₂ n₂ = T.side f₁ n₁) :
    ∃ (b : Bool) (θ : ℝ → ℝ), ContinuousOn θ (Icc 0 1) ∧ StrictMonoOn θ (Icc 0 1) ∧ θ 0 = 0 ∧
      θ 1 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        T.face f₁ (sidePath n₁ s) = T.face f₂ (sidePath n₂ (θ (if b then s else 1 - s))) := by
  obtain ⟨φ₁, hc₁, hb₁, he₁⟩ := T.exists_side_parameter_bijOn f₁ n₁
  obtain ⟨φ₂, hc₂, hb₂, he₂⟩ := T.exists_side_parameter_bijOn f₂ n₂
  set χ : ℝ → ℝ := Function.invFunOn φ₂ (Icc 0 1) ∘ φ₁
  have hinv : ContinuousOn (Function.invFunOn φ₂ (Icc (0 : ℝ) 1)) (Icc 0 1) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨φ₂ '' (Icc 0 1 ∩ C),
      ((isCompact_Icc.inter_right hC).image_of_continuousOn (hc₂.mono inter_subset_left)).isClosed,
      ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyI⟩
      obtain ⟨x, hx, rfl⟩ := hb₂.surjOn hyI
      rw [mem_preimage, hb₂.injOn.leftInvOn_invFunOn hx] at hy
      exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, hyI⟩
    · rintro ⟨⟨x, hx, rfl⟩, hyI⟩
      exact ⟨show _ ∈ C by rw [hb₂.injOn.leftInvOn_invFunOn hx.1]; exact hx.2, hyI⟩
  have hχb : BijOn χ (Icc 0 1) (Icc 0 1) :=
    (hb₂.invOn_invFunOn.symm.bijOn (hb₂.surjOn.mapsTo_invFunOn) hb₂.mapsTo).comp hb₁
  have hχc : ContinuousOn χ (Icc 0 1) := hinv.comp hc₁ hb₁.mapsTo
  have hχe : ∀ s ∈ Icc (0 : ℝ) 1,
      T.face f₁ (sidePath n₁ s) = T.face f₂ (sidePath n₂ (χ s)) := fun s hs => by
    rw [← he₁ s hs, ← he₂ (χ s) (hχb.mapsTo hs), h]
    congr 1
    exact (hb₂.invOn_invFunOn.2 (hb₁.mapsTo hs)).symm
  have hflip : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hends : ∀ θ : ℝ → ℝ, StrictMonoOn θ (Icc 0 1) → MapsTo θ (Icc 0 1) (Icc 0 1) →
      SurjOn θ (Icc 0 1) (Icc 0 1) → θ 0 = 0 ∧ θ 1 = 1 := fun θ hm hmap hsurj => by
    obtain ⟨u, hu, hu0⟩ := hsurj (left_mem_Icc.2 zero_le_one)
    obtain ⟨v, hv, hv1⟩ := hsurj (right_mem_Icc.2 zero_le_one)
    have a := hm.monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1
    have c := hm.monotoneOn hv (right_mem_Icc.2 zero_le_one) hv.2
    exact ⟨le_antisymm (a.trans hu0.le) (hmap (left_mem_Icc.2 zero_le_one)).1,
      le_antisymm (hmap (right_mem_Icc.2 zero_le_one)).2 (hv1.ge.trans c)⟩
  rcases hχc.strictMonoOn_of_injOn_Icc' zero_le_one hχb.injOn with hm | hm
  · exact ⟨true, χ, hχc, hm, (hends χ hm hχb.mapsTo hχb.surjOn).1,
      (hends χ hm hχb.mapsTo hχb.surjOn).2, fun s hs => by simpa using hχe s hs⟩
  · have hm' : StrictMonoOn (fun u => χ (1 - u)) (Icc 0 1) := fun u hu v hv huv =>
      hm (hflip hv) (hflip hu) (by linarith)
    have hsurj : SurjOn (fun u => χ (1 - u)) (Icc 0 1) (Icc 0 1) := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hχb.surjOn hy
      exact ⟨1 - x, hflip hx, by simp⟩
    exact ⟨false, fun u => χ (1 - u), hχc.comp (by fun_prop) hflip, hm',
      (hends _ hm' (hχb.mapsTo.comp hflip) hsurj).1, (hends _ hm' (hχb.mapsTo.comp hflip) hsurj).2,
      fun s hs => by simpa using hχe s hs⟩

/-- A third side is not the common edge of two sides of different faces. -/
lemma side_add_ne {f₁ f₂ : Fin T.numFaces} {n₁ n₂ : Fin 3} (h : T.side f₂ n₂ = T.side f₁ n₁)
    (hne : f₁ ≠ f₂) {d : Fin 3} (hd : d ≠ 0) :
    T.side f₁ (n₁ + d) ≠ T.side f₁ n₁ ∧ T.side f₂ (n₂ + d) ≠ T.side f₁ n₁ := by
  constructor <;> intro hc
  · rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f₁, n₁))
      (b := (f₂, n₂)) (c := (f₁, n₁ + d)) rfl h hc with e | e | e
    · exact hne (congrArg Prod.fst e)
    · exact hd (by simpa using (congrArg Prod.snd e).symm)
    · exact hne (congrArg Prod.fst e).symm
  · rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f₁, n₁))
      (b := (f₂, n₂)) (c := (f₂, n₂ + d)) rfl h hc with e | e | e
    · exact hne (congrArg Prod.fst e)
    · exact hne (congrArg Prod.fst e)
    · exact hd (by simpa using (congrArg Prod.snd e).symm)

/-- The edges along the sides of the square of two adjacent faces, anticlockwise. -/
def quadSide (f₁ : Fin T.numFaces) (n₁ : Fin 3) (f₂ : Fin T.numFaces) (n₂ : Fin 3) :
    Fin 4 → Fin T.numEdges :=
  ![T.side f₁ (n₁ + 2), T.side f₂ (n₂ + 1), T.side f₂ (n₂ + 2), T.side f₁ (n₁ + 1)]

/-- A square chart of two faces along their sides `n₁` and `n₂`: positive and injective on the
open square, onto the two open faces and the open edge between them, with the other edges along
the sides, the diagonal from the second corner to the fourth along the common edge, and exactly
the corners at marked points. -/
structure IsQuadChart (f₁ : Fin T.numFaces) (n₁ : Fin 3) (f₂ : Fin T.numFaces) (n₂ : Fin 3)
    (H : EuclideanPlane → S.carrier) : Prop where
  continuousOn : ContinuousOn H quadSquare
  injOn : InjOn H openQuadSquare
  image_interior : H '' openQuadSquare =
    T.openFace f₁ ∪ T.openFace f₂ ∪ (T.edge (T.side f₁ n₁)).inner
  eq_of_apply_eq : ∀ a ∈ openQuadSquare, ∀ z ∈ quadSquare, H z = H a → z = a
  mem_marked_iff : ∀ z ∈ quadSquare, H z ∈ S.marked ↔ z ∈ range squareVertex
  finite_fibre : ∀ y, (quadSquare ∩ H ⁻¹' {y}).Finite
  positive : ∀ z ∈ openQuadSquare, PositivelyEmbeds S.orientation H z
  mapsTo_side : ∀ k, MapsTo H (openSegment ℝ (squareVertex k) (squareVertex (k + 1)))
    (T.edge (T.quadSide f₁ n₁ f₂ n₂ k)).inner
  image_diagonal : H '' openSegment ℝ (squareVertex 1) (squareVertex 3) =
    (T.edge (T.side f₁ n₁)).inner

/-- The map of the square given by two faces glued along a seam. -/
def squareMap (f₁ : Fin T.numFaces) (n₁ : Fin 3) (f₂ : Fin T.numFaces) (n₂ : Fin 3) (b : Bool)
    (θ : ℝ → ℝ) (z : EuclideanPlane) : S.carrier :=
  if z 0 + z 1 ≤ 1 then T.face f₁ (triangleTurn (n₁ - 1) z)
  else T.face f₂ (triangleTurn (n₂ - 1) (seamCone θ (squareFold b z)))

/-- **Square chart**: two different faces with a common edge have one. -/
theorem exists_quadChart {f₁ f₂ : Fin T.numFaces} {n₁ n₂ : Fin 3}
    (h : T.side f₂ n₂ = T.side f₁ n₁) (hne : f₁ ≠ f₂) :
    ∃ H, T.IsQuadChart f₁ n₁ f₂ n₂ H := by
  classical
  obtain ⟨b, θ, hθc, hθm, hθ₀, hθ₁, hseam⟩ := T.exists_seam h
  set H := T.squareMap f₁ n₁ f₂ n₂ b θ with hH
  set i := T.side f₁ n₁
  have hn : ∀ n : Fin 3, 1 + (n - 1) = n ∧ 0 + (n - 1) = n + 2 ∧ 2 + (n - 1) = n + 1 := by decide
  set low : EuclideanPlane → S.carrier := fun z => T.face f₁ (triangleTurn (n₁ - 1) z)
  set up : EuclideanPlane → S.carrier := fun z =>
    T.face f₂ (triangleTurn (n₂ - 1) (seamCone θ (squareFold b z)))
  have hlow : ∀ z, z 0 + z 1 ≤ 1 → H z = low z := fun z hz => if_pos hz
  have hup : ∀ z ∈ quadSquare, 1 ≤ z 0 + z 1 → H z = up z := by
    intro z hz ht
    rcases ht.eq_or_lt with e | e
    · have hs : z 1 ∈ Icc (0 : ℝ) 1 := ⟨hz.2.2.1, hz.2.2.2⟩
      have hzp : z = sidePath 1 (z 1) := euclideanPlane_ext
        (by simp [sidePath, stdTriangleVertex]; linarith) (by simp [sidePath, stdTriangleVertex])
      rw [hlow z e.ge]
      simp only [low, up]
      rw [hzp, squareFold_sidePath, seamCone_sidePath, triangleTurn_sidePath,
        triangleTurn_sidePath, (hn n₁).1, (hn n₂).1]
      exact hseam _ hs
    · exact if_neg e.not_ge
  have hturn : ∀ d, Function.Injective (triangleTurn d) := fun d z w e => by
    have e' := congrArg (triangleTurn (-d)) e
    rwa [triangleTurn_add, triangleTurn_add, neg_add_cancel, triangleTurn_zero,
      triangleTurn_zero] at e'
  have hupT : ∀ z ∈ quadSquare, 1 ≤ z 0 + z 1 → squareFold b z ∈ stdTriangle := fun z hz ht =>
    (squareFold_mem_iff b z).2 ⟨hz.2.1, hz.2.2.2, ht⟩
  have hupI : ∀ z ∈ openQuadSquare, 1 < z 0 + z 1 →
      seamCone θ (squareFold b z) ∈ stdTriangleInterior := fun z hz ht =>
    (seamCone_mem_interior_iff hθm hθ₀ hθ₁ (hupT z ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
      ht.le)).2 ((squareFold_mem_interior_iff b z).2 ⟨hz.2.1, hz.2.2.2, ht⟩)
  have hopen : openQuadSquare ⊆ quadSquare := fun z hz =>
    ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  have hO : IsOpen openQuadSquare := interior_quadSquare ▸ isOpen_interior
  have hTI : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  have hTsub : stdTriangleInterior ⊆ stdTriangle := interior_stdTriangle ▸ interior_subset
  -- continuity
  have hc : ContinuousOn H quadSquare := by
    have hcl₁ : IsClosed {z : EuclideanPlane | z 0 + z 1 ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have hcl₂ : IsClosed {z : EuclideanPlane | 1 ≤ z 0 + z 1} :=
      isClosed_le continuous_const (by fun_prop)
    have hK := isCompact_quadSquare.isClosed
    have e : quadSquare = (quadSquare ∩ {z | z 0 + z 1 ≤ 1}) ∪
        (quadSquare ∩ {z | 1 ≤ z 0 + z 1}) := by
      ext z
      constructor
      · exact fun hz => (le_total (z 0 + z 1) 1).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
      · rintro (hz | hz) <;> exact hz.1
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hK.inter hcl₁) (hK.inter hcl₂)
    · exact ((T.face_continuousOn f₁).comp (continuous_triangleTurn _).continuousOn fun z hz =>
        triangleTurn_mem _ ⟨hz.1.1, hz.1.2.2.1, hz.2⟩).congr fun z hz => hlow z hz.2
    · refine ((T.face_continuousOn f₂).comp ((continuous_triangleTurn _).comp_continuousOn
        ((continuousOn_seamCone hθc hθm hθ₀ hθ₁).comp (continuous_squareFold b).continuousOn
          fun z hz => hupT z hz.1 hz.2)) fun z hz => ?_).congr fun z hz => hup z hz.1 hz.2
      exact triangleTurn_mem _ (seamCone_mem hθm hθ₀ hθ₁ (hupT z hz.1 hz.2))
  -- where the points of the open square go
  have hreg : ∀ z ∈ openQuadSquare,
      (z 0 + z 1 < 1 ∧ H z ∈ T.openFace f₁) ∨ (z 0 + z 1 = 1 ∧ H z ∈ (T.edge i).inner) ∨
        (1 < z 0 + z 1 ∧ H z ∈ T.openFace f₂) := by
    intro z hz
    rcases lt_trichotomy (z 0 + z 1) 1 with ht | ht | ht
    · exact .inl ⟨ht, hlow z ht.le ▸ ⟨_, triangleTurn_mem_interior _ ⟨hz.1, hz.2.2.1, ht⟩, rfl⟩⟩
    · refine .inr (.inl ⟨ht, ?_⟩)
      rw [hlow z ht.le]
      refine (T.face_side f₁ n₁).mapsTo ?_
      rw [show stdTriangleSide n₁ = triangleTurn (n₁ - 1) '' stdTriangleSide 1 by
        rw [triangleTurn_image_side, (hn n₁).1]]
      refine ⟨z, ?_, rfl⟩
      rw [← sidePath_image]
      exact ⟨z 1, ⟨hz.2.2.1, hz.2.2.2⟩, euclideanPlane_ext
        (by simp [sidePath, stdTriangleVertex]; linarith) (by simp [sidePath, stdTriangleVertex])⟩
    · exact .inr (.inr ⟨ht, hup z (hopen hz) ht.le ▸
        ⟨_, triangleTurn_mem_interior _ (hupI z hz ht), rfl⟩⟩)
  have hd₁₂ : Disjoint (T.openFace f₁) (T.openFace f₂) := T.face_disjoint hne
  have hde : ∀ f, Disjoint (T.openFace f) (T.edge i).inner :=
    fun f => (T.edge_face_disjoint i f).symm
  have hinj : InjOn H openQuadSquare := by
    intro z hz w hw e
    rcases hreg z hz with ⟨tz, mz⟩ | ⟨tz, mz⟩ | ⟨tz, mz⟩ <;>
      rcases hreg w hw with ⟨tw, mw⟩ | ⟨tw, mw⟩ | ⟨tw, mw⟩
    · rw [hlow z tz.le, hlow w tw.le] at e
      exact hturn _ (T.face_injOn f₁ (triangleTurn_mem_interior _ ⟨hz.1, hz.2.2.1, tz⟩)
        (triangleTurn_mem_interior _ ⟨hw.1, hw.2.2.1, tw⟩) e)
    · exact absurd mw ((hde f₁).notMem_of_mem_left (e ▸ mz))
    · exact absurd mw (hd₁₂.notMem_of_mem_left (e ▸ mz))
    · exact absurd mz ((hde f₁).notMem_of_mem_left (e ▸ mw))
    · rw [hlow z tz.le, hlow w tw.le] at e
      have hside : ∀ u ∈ openQuadSquare, u 0 + u 1 = 1 →
          triangleTurn (n₁ - 1) u ∈ stdTriangleSide n₁ := by
        intro u hu hu'
        rw [show stdTriangleSide n₁ = triangleTurn (n₁ - 1) '' stdTriangleSide 1 by
        rw [triangleTurn_image_side, (hn n₁).1]]
        refine mem_image_of_mem _ ?_
        rw [← sidePath_image]
        exact ⟨u 1, ⟨hu.2.2.1, hu.2.2.2⟩, euclideanPlane_ext
          (by simp [sidePath, stdTriangleVertex]; linarith) (by simp [sidePath, stdTriangleVertex])⟩
      exact hturn _ ((T.face_side f₁ n₁).injOn (hside z hz tz) (hside w hw tw) e)
    · exact absurd mz ((hde f₂).notMem_of_mem_left (e ▸ mw))
    · exact absurd mz (hd₁₂.notMem_of_mem_left (e ▸ mw))
    · exact absurd mw ((hde f₂).notMem_of_mem_left (e ▸ mz))
    · rw [hup z (hopen hz) tz.le, hup w (hopen hw) tw.le] at e
      have := injOn_seamCone hθm (hupT z (hopen hz) tz.le) (hupT w (hopen hw) tw.le)
        (hturn _ (T.face_injOn f₂ (triangleTurn_mem_interior _ (hupI z hz tz))
          (triangleTurn_mem_interior _ (hupI w hw tw)) e))
      simpa [squareFold_squareFold] using congrArg (squareFold b) this
  have hface : ∀ (f : Fin T.numFaces), ∀ z ∈ stdTriangleInterior,
      PositivelyEmbeds S.orientation (T.face f) z := fun f z hz =>
    positivelyEmbeds_of_mfderiv hTI hz ((T.face_continuousOn f).mono hTsub)
      (((T.face_contMDiffOn f).contMDiffAt (hTI.mem_nhds hz)).mdifferentiableAt (by simp))
      (T.face_positive f z hz)
  set c₁ : EuclideanPlane :=
    (1 / 4 : ℝ) • EuclideanSpace.single 0 1 + (1 / 4 : ℝ) • EuclideanSpace.single 1 1
  have m₁ : c₁ ∈ openQuadSquare := by simp [c₁, openQuadSquare]; norm_num
  have p₁ : PositivelyEmbeds S.orientation H c₁ := by
    have hc₁ : c₁ ∈ stdTriangleInterior := by simp [c₁, stdTriangleInterior]; norm_num
    refine (PositivelyEmbeds.comp hTI hc₁ (continuous_triangleTurn (n₁ - 1)).continuousOn
      (triangleTurn_mem_interior _ hc₁) hTI ((T.face_continuousOn f₁).mono hTsub)
      (T.face_injOn f₁) (hface f₁ _ (triangleTurn_mem_interior _ hc₁))
      (isOrientationPreservingAt_triangleTurn _ _)).congr ?_
    filter_upwards [hTI.mem_nhds hc₁] with v hv
    exact (hlow v hv.2.2.le).symm
  have hpos : ∀ z ∈ openQuadSquare, PositivelyEmbeds S.orientation H z := fun z hz =>
    (positivelyEmbeds_iff_of_isPreconnected hO
      (interior_quadSquare ▸ convex_quadSquare.interior.isPreconnected)
      (hc.mono hopen) hinj m₁ hz).1 p₁
  -- the seam is glued with the point reflection, by positivity
  have hb : b = false := by
    set c₂ : EuclideanPlane :=
      (3 / 4 : ℝ) • EuclideanSpace.single 0 1 + (3 / 4 : ℝ) • EuclideanSpace.single 1 1
    have m₂ : c₂ ∈ openQuadSquare := by simp [c₂, openQuadSquare]; norm_num
    have p₂ := hpos c₂ m₂
    set V := openQuadSquare ∩ {z : EuclideanPlane | 1 < z 0 + z 1}
    have hV : IsOpen V := hO.inter (isOpen_lt continuous_const (by fun_prop))
    have hc₂ : c₂ ∈ V := ⟨m₂, by simp [c₂]; norm_num⟩
    set g : EuclideanPlane → EuclideanPlane := fun z => triangleTurn (n₂ - 1) (seamCone θ z)
    have hgc : ContinuousOn g stdTriangleInterior := (continuous_triangleTurn _).comp_continuousOn
      ((continuousOn_seamCone hθc hθm hθ₀ hθ₁).mono hTsub)
    have hgi : InjOn g stdTriangleInterior := fun z hz w hw e =>
      injOn_seamCone hθm (hTsub hz) (hTsub hw) (hturn _ e)
    have hq : squareFold b c₂ ∈ stdTriangleInterior :=
      (squareFold_mem_interior_iff b _).2 ⟨m₂.2.1, m₂.2.2.2, hc₂.2⟩
    have hgq : g (squareFold b c₂) ∈ stdTriangleInterior :=
      triangleTurn_mem_interior _ ((seamCone_mem_interior_iff hθm hθ₀ hθ₁ (hTsub hq)).2 hq)
    have hg : IsOrientationPreservingAt g (squareFold b c₂) :=
      IsOrientationPreservingAt.comp (g := triangleTurn (n₂ - 1)) (f := seamCone θ)
        (isOrientationPreservingAt_triangleTurn _ _)
        (isOrientationPreservingAt_seamCone hθc hθm hθ₀ hθ₁ hq)
        (((continuousOn_seamCone hθc hθm hθ₀ hθ₁).mono hTsub).continuousAt (hTI.mem_nhds hq))
        (Eventually.of_forall fun y => (continuous_triangleTurn _).continuousAt)
        (eventually_mem_nhdsWithin.mono fun y hy e => hy (hturn _ e))
    have hgf : IsOrientationPreservingAt (g ∘ squareFold b) c₂ := by
      refine PositivelyEmbeds.isOrientationPreservingAt (V := V) (o := S.orientation)
        (γ := T.face f₂) hV hc₂ ?_ ?_ hTI hgq ((T.face_continuousOn f₂).mono hTsub)
        (T.face_injOn f₂) (hface f₂ _ hgq) (p₂.congr ?_)
      · exact hgc.comp (continuous_squareFold b).continuousOn fun z hz =>
          (squareFold_mem_interior_iff b z).2 ⟨hz.1.2.1, hz.1.2.2.2, hz.2⟩
      · intro z hz w hw e
        have := hgi ((squareFold_mem_interior_iff b z).2 ⟨hz.1.2.1, hz.1.2.2.2, hz.2⟩)
          ((squareFold_mem_interior_iff b w).2 ⟨hw.1.2.1, hw.1.2.2.2, hw.2⟩) e
        simpa [squareFold_squareFold] using congrArg (squareFold b) this
      · filter_upwards [hV.mem_nhds hc₂] with v hv
        exact hup v (hopen hv.1) hv.2.le
    obtain ⟨F, hF⟩ := exists_hasLocalClass (continuous_squareFold b).continuousOn
      (fun z _ w _ e => by simpa [squareFold_squareFold] using congrArg (squareFold b) e)
      (univ_mem : univ ∈ 𝓝 c₂)
    have hcomp := HasLocalClass.comp hg hF (continuous_squareFold b).continuousAt
      (eventually_of_mem (hTI.mem_nhds hq) fun y hy => hgc.continuousAt (hTI.mem_nhds hy)) (by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hTI.mem_nhds hq), self_mem_nhdsWithin]
          with y hy hne' e
        exact hne' (hgi hy hq e))
    exact (isOrientationPreservingAt_squareFold_iff b c₂).1
      (hF.of_homotopic ((sphereClassComp_left_homotopic F).symm.trans (hcomp.homotopic hgf)))
  subst hb
  -- the sides and the corners
  have hv : ∀ k, H (squareVertex k) ∈ S.marked := by
    intro k
    have hlt : ∀ j, H (stdTriangleVertex j) ∈ S.marked := fun j => by
      rw [hlow _ (stdTriangleVertex_mem j).2.2]
      simp only [low]
      rw [show stdTriangleVertex j = sidePath j 0 by simp [sidePath], triangleTurn_sidePath,
        show sidePath (j + (n₁ - 1)) 0 = stdTriangleVertex (j + (n₁ - 1)) by simp [sidePath]]
      exact T.face_vertex_mem_marked _ _
    fin_cases k
    · exact hlt 0
    · exact hlt 1
    · have hu : squareVertex 2 ∈ quadSquare := by simp [squareVertex, quadSquare]
      show H (squareVertex 2) ∈ _
      rw [hup _ hu (by simp [squareVertex])]
      have hf : squareFold false (squareVertex 2) = sidePath 0 0 :=
        euclideanPlane_ext (by simp [squareFold, squareVertex, sidePath, stdTriangleVertex])
          (by simp [squareFold, squareVertex, sidePath, stdTriangleVertex])
      simp only [up]
      rw [hf, seamCone_of_snd_eq_zero hθ₀ (by simp [sidePath, stdTriangleVertex]),
        triangleTurn_sidePath,
        show sidePath (0 + (n₂ - 1)) 0 = stdTriangleVertex (0 + (n₂ - 1)) by simp [sidePath]]
      exact T.face_vertex_mem_marked _ _
    · exact hlt 2
  have hside : ∀ k, MapsTo H (openSegment ℝ (squareVertex k) (squareVertex (k + 1)))
      (T.edge (T.quadSide f₁ n₁ f₂ n₂ k)).inner := by
    intro k z hz
    have hzK : z ∈ quadSquare := by
      rcases squareSide_coord hz with ⟨-, a, b, c⟩ | ⟨-, a, b, c⟩ | ⟨-, a, b, c⟩ | ⟨-, a, b, c⟩ <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    rcases squareSide_coord hz with ⟨rfl, a, b, c⟩ | ⟨rfl, a, b, c⟩ | ⟨rfl, a, b, c⟩ |
      ⟨rfl, a, b, c⟩
    · rw [hlow z (by linarith), show T.quadSide f₁ n₁ f₂ n₂ 0 = T.side f₁ (n₁ + 2) from rfl,
        ← (hn n₁).2.1]
      refine (T.face_side f₁ _).mapsTo (triangleTurn_image_side (n₁ - 1) 0 ▸ mem_image_of_mem _ ?_)
      rw [← sidePath_image]
      exact ⟨z 0, ⟨a, b⟩, euclideanPlane_ext (by simp [sidePath, stdTriangleVertex])
        (by simp [sidePath, stdTriangleVertex, c])⟩
    · rw [hup z hzK (by linarith), show T.quadSide f₁ n₁ f₂ n₂ 1 = T.side f₂ (n₂ + 1) from rfl,
        ← (hn n₂).2.2]
      simp only [up]
      rw [seamCone_of_fst_eq_zero hθ₁ (by simp [squareFold, a]) (by simp [squareFold]; linarith)]
      refine (T.face_side f₂ _).mapsTo (triangleTurn_image_side (n₂ - 1) 2 ▸ mem_image_of_mem _ ?_)
      rw [← sidePath_image]
      exact ⟨z 1, ⟨b, c⟩, euclideanPlane_ext
        (by simp [squareFold, sidePath, stdTriangleVertex, a, Fin.add_def])
        (by simp [squareFold, sidePath, stdTriangleVertex, Fin.add_def])⟩
    · rw [hup z hzK (by linarith), show T.quadSide f₁ n₁ f₂ n₂ 2 = T.side f₂ (n₂ + 2) from rfl,
        ← (hn n₂).2.1]
      simp only [up]
      rw [seamCone_of_snd_eq_zero hθ₀ (by simp [squareFold, c])]
      refine (T.face_side f₂ _).mapsTo (triangleTurn_image_side (n₂ - 1) 0 ▸ mem_image_of_mem _ ?_)
      rw [← sidePath_image]
      exact ⟨1 - z 0, ⟨by linarith, by linarith⟩, euclideanPlane_ext
        (by simp [squareFold, sidePath, stdTriangleVertex])
        (by simp [squareFold, sidePath, stdTriangleVertex, c])⟩
    · rw [hlow z (by linarith), show T.quadSide f₁ n₁ f₂ n₂ 3 = T.side f₁ (n₁ + 1) from rfl,
        ← (hn n₁).2.2]
      refine (T.face_side f₁ _).mapsTo (triangleTurn_image_side (n₁ - 1) 2 ▸ mem_image_of_mem _ ?_)
      rw [← sidePath_image]
      exact ⟨1 - z 1, ⟨by linarith, by linarith⟩, euclideanPlane_ext
        (by simp [sidePath, stdTriangleVertex, Fin.add_def, a])
        (by simp [sidePath, stdTriangleVertex, Fin.add_def])⟩
  have hquad : ∀ k, T.quadSide f₁ n₁ f₂ n₂ k ≠ i := by
    intro k
    fin_cases k
    exacts [(T.side_add_ne h hne (by decide)).1, (T.side_add_ne h hne (by decide)).2,
      (T.side_add_ne h hne (by decide)).2, (T.side_add_ne h hne (by decide)).1]
  have himg : H '' openQuadSquare = T.openFace f₁ ∪ T.openFace f₂ ∪ (T.edge i).inner := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rcases hreg z hz with ⟨-, m⟩ | ⟨-, m⟩ | ⟨-, m⟩
      exacts [.inl (.inl m), .inr m, .inl (.inr m)]
    rintro x ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | hx)
    · have hz := triangleTurn_mem_interior (-(n₁ - 1)) hw
      refine ⟨_, ⟨hz.1, by linarith [hz.2.1, hz.2.2], hz.2.1, by linarith [hz.1, hz.2.2]⟩, ?_⟩
      rw [hlow _ hz.2.2.le]
      simp only [low]
      rw [triangleTurn_add, add_neg_cancel, triangleTurn_zero]
    · obtain ⟨u, hu, hue⟩ := surjOn_seamCone hθc hθ₀ hθ₁
        (hTsub (triangleTurn_mem_interior (-(n₂ - 1)) hw))
      have hu' : u ∈ stdTriangleInterior := (seamCone_mem_interior_iff hθm hθ₀ hθ₁ hu).1
        (hue ▸ triangleTurn_mem_interior _ hw)
      obtain ⟨a₀, a₁, a₂⟩ := (squareFold_mem_interior_iff false (squareFold false u)).1
        (by rwa [squareFold_squareFold])
      have hz : squareFold false u ∈ openQuadSquare :=
        ⟨by linarith, a₀, by linarith, a₁⟩
      refine ⟨_, hz, ?_⟩
      rw [hup _ (hopen hz) a₂.le]
      simp only [up]
      rw [squareFold_squareFold, hue, triangleTurn_add, add_neg_cancel, triangleTurn_zero]
    · obtain ⟨w, hw, rfl⟩ := (T.face_side f₁ n₁).surjOn hx
      rw [← sidePath_image] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨sidePath 1 s, ?_, ?_⟩
      · obtain ⟨a, b⟩ := hs
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sidePath, stdTriangleVertex] <;> linarith
      · rw [hlow _ (by simp [sidePath, stdTriangleVertex])]
        simp only [low]
        rw [triangleTurn_sidePath, (hn n₁).1]
  have hcases : ∀ z ∈ quadSquare, z ∈ openQuadSquare ∨ z ∈ range squareVertex ∨
      ∃ k, z ∈ openSegment ℝ (squareVertex k) (squareVertex (k + 1)) := by
    intro z hz
    by_cases ho : z ∈ openQuadSquare
    · exact .inl ho
    have hf : z ∈ frontier quadSquare := by
      rw [isCompact_quadSquare.isClosed.frontier_eq, interior_quadSquare]
      exact ⟨hz, ho⟩
    rw [frontier_quadSquare] at hf
    obtain ⟨k, hk⟩ := mem_iUnion.1 hf
    rw [← insert_endpoints_openSegment] at hk
    rcases hk with rfl | rfl | hk
    exacts [.inr (.inl ⟨_, rfl⟩), .inr (.inl ⟨_, rfl⟩), .inr (.inr ⟨k, hk⟩)]
  have hnm : ∀ x ∈ H '' openQuadSquare, x ∉ S.marked := by
    rw [himg]
    rintro x ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨t, ht, rfl⟩)
    exacts [T.notMem_marked _ w hw, T.notMem_marked _ w hw, (T.edge i).notMem_marked t ht]
  refine ⟨H, hc, hinj, himg, fun a ha z hz e => ?_, fun z hz => ?_, fun y => ?_, fun z hz => ?_,
    hside, ?_⟩
  · rcases hcases z hz with ho | ⟨k, rfl⟩ | ⟨k, hk⟩
    · exact hinj ho ha e
    · exact absurd (hv k) (e ▸ hnm _ (mem_image_of_mem H ha))
    · exfalso
      have hx : H a ∈ (T.edge (T.quadSide f₁ n₁ f₂ n₂ k)).inner := e ▸ hside k hk
      rcases himg.subset (mem_image_of_mem H ha) with (m | m) | m
      · exact (T.edge_face_disjoint _ f₁).notMem_of_mem_left hx m
      · exact (T.edge_face_disjoint _ f₂).notMem_of_mem_left hx m
      · exact (T.edge_disjoint (hquad k)).notMem_of_mem_left hx m
  · refine ⟨fun hm => ?_, fun ⟨k, hk⟩ => hk ▸ hv k⟩
    rcases hcases z hz with ho | h' | ⟨k, hk⟩
    · exact absurd hm (hnm _ (mem_image_of_mem H ho))
    · exact h'
    · obtain ⟨t, ht, et⟩ := hside k hk
      exact absurd (et ▸ hm) ((T.edge _).notMem_marked t ht)
  · have hfin : ∀ (F : Set EuclideanPlane) (f : Fin T.numFaces)
        (g : EuclideanPlane → EuclideanPlane),
        MapsTo g F stdTriangle → InjOn g F → (∀ z ∈ F, H z = T.face f (g z)) →
        (F ∩ H ⁻¹' {y}).Finite := fun F f g hm hi he => by
      refine ((T.finite_face_fibre f y).subset ?_).of_finite_image (hi.mono inter_subset_left)
      rintro _ ⟨z, ⟨hz, hy⟩, rfl⟩
      exact ⟨hm hz, (he z hz).symm.trans hy⟩
    refine ((hfin (quadSquare ∩ {z | z 0 + z 1 ≤ 1}) f₁ (triangleTurn (n₁ - 1))
      (fun z hz => triangleTurn_mem _ ⟨hz.1.1, hz.1.2.2.1, hz.2⟩) (hturn _).injOn
      fun z hz => hlow z hz.2).union (hfin (quadSquare ∩ {z | 1 ≤ z 0 + z 1}) f₂
      (fun z => triangleTurn (n₂ - 1) (seamCone θ (squareFold false z)))
      (fun z hz => triangleTurn_mem _ (seamCone_mem hθm hθ₀ hθ₁ (hupT z hz.1 hz.2)))
      (fun z hz w hw e => by
        have := injOn_seamCone hθm (hupT z hz.1 hz.2) (hupT w hw.1 hw.2) (hturn _ e)
        simpa [squareFold_squareFold] using congrArg (squareFold false) this)
      fun z hz => hup z hz.1 hz.2)).subset ?_
    rintro z ⟨hz, hy⟩
    exact (le_total (z 0 + z 1) 1).imp (fun h => ⟨⟨hz, h⟩, hy⟩) fun h => ⟨⟨hz, h⟩, hy⟩
  · exact hpos z hz
  · have e : openSegment ℝ (squareVertex 1) (squareVertex 3) = sidePath 1 '' Ioo 0 1 :=
      (sidePath_image 1).symm
    rw [e, ← (T.face_side f₁ n₁).image_eq, ← sidePath_image, image_image, image_image]
    refine image_congr fun s hs => ?_
    rw [hlow _ (by simp [sidePath, stdTriangleVertex])]
    simp only [low]
    rw [triangleTurn_sidePath, (hn n₁).1]

end IdealTriangulation

end Canon

end
