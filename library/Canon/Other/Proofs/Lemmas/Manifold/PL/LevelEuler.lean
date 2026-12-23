import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelFlow
import Canon.Other.Proofs.Lemmas.Manifold.PL.RelOpen
import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel

/-!
# Euler sums of polyhedra and of levels

A polyhedron has an Euler characteristic, read from any finite complex on it or from any finite
partition into relatively open convex cells, and kept by injective piecewise-affine maps. A level
of a function affine on the faces which avoids the values at the vertices has the Euler sum of the
faces it crosses, one dimension down, and so has the closed band around it.
-/

open Set Topology Module Geometry

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {A : Set E} {χ χ' : ℤ}

/-- The set is the space of a finite complex whose faces have alternating sum `χ`. -/
def HasPLEulerChar (A : Set E) (χ : ℤ) : Prop :=
  ∃ (L : SimplicialComplex ℝ E) (hL : L.faces.Finite), L.space = A ∧
    ∑ s ∈ hL.toFinset, (-1 : ℤ) ^ (s.card - 1) = χ

/-- The faces of a complex on a set compute its Euler characteristic. -/
theorem hasPLEulerChar_space (hK : K.faces.Finite) :
    HasPLEulerChar K.space (∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1)) :=
  ⟨K, hK, rfl, rfl⟩

variable [FiniteDimensional ℝ E]

/-- A set has one Euler characteristic. -/
theorem HasPLEulerChar.unique (h : HasPLEulerChar A χ) (h' : HasPLEulerChar A χ') : χ = χ' := by
  obtain ⟨L, hL, rfl, rfl⟩ := h
  obtain ⟨L', hL', hspace, rfl⟩ := h'
  exact euler_sum_eq_of_image_space_eq hL hL'
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _)
    (fun a _ b _ h ↦ h) (by rw [ContinuousAffineMap.coe_id, image_id, hspace])

/-- An injective piecewise-affine map keeps the Euler characteristic. -/
theorem HasPLEulerChar.image [FiniteDimensional ℝ F] (h : HasPLEulerChar A χ) {f : E → F}
    (hf : IsPiecewiseAffineOn f A) (hinj : InjOn f A) : HasPLEulerChar (f '' A) χ := by
  obtain ⟨L, hL, rfl, rfl⟩ := h
  obtain ⟨L', g, hL', hspace, -⟩ := exists_inverse_of_injOn hL hf hinj
  exact ⟨L', hL', hspace, (euler_sum_eq_of_image_space_eq hL hL' hf hinj hspace.symm).symm⟩

/-- Any finite partition into relatively open convex cells computes the Euler characteristic. -/
theorem HasPLEulerChar.eq_sum_cells (h : HasPLEulerChar A χ) {ι : Type*} (s : Finset ι)
    (C : ι → Set E)
    (hC : ∀ i ∈ s, IsRelOpenConvex (C i) ∧ (C i).Nonempty ∧ Bornology.IsBounded (C i))
    (hd : (s : Set ι).PairwiseDisjoint C) (hU : ⋃ i ∈ s, C i = A) :
    χ = ∑ i ∈ s, (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ (C i)) := by
  obtain ⟨L, hL, rfl, rfl⟩ := h
  obtain ⟨c, d, u, n⟩ := openFace_cells hL
  rw [← euler_sum_eq_of_partition _ s _ C c hC d hd (u.trans hU.symm)]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [n t ht]

omit [FiniteDimensional ℝ E] in
/-- A closed part of the space which holds each face whose open part it meets is the space of a
complex of such faces. -/
theorem exists_subcomplex_space (hK : K.faces.Finite) (hA : A ⊆ K.space)
    (hsat : ∀ s ∈ K.faces, (openFace s ∩ A).Nonempty → convexHull ℝ (s : Set E) ⊆ A) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = A ∧
      ∀ s, s ∈ L.faces ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ A := by
  let L : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ A}
      isRelLowerSet_faces := fun s hs ↦ ⟨K.nonempty_of_mem_faces hs.1, fun u hu hne ↦
        ⟨K.down_closed hs.1 hu hne, (convexHull_mono (Finset.coe_subset.2 hu)).trans hs.2⟩⟩
      indep := fun hs ↦ K.indep hs.1
      inter_subset_convexHull := fun hs ht ↦ K.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨L, hK.subset fun s hs ↦ hs.1, subset_antisymm ?_ fun x hx ↦ ?_, fun s ↦ Iff.rfl⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact hs.2 hxs
  · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (hA hx)
    exact SimplicialComplex.mem_space_iff.2
      ⟨s, ⟨hs, hsat s hs ⟨x, hxs, hx⟩⟩, openFace_subset_convexHull s hxs⟩

open Classical in
/-- The alternating count, one dimension down, of the faces which the part `S` of a level
crosses. -/
noncomputable def crossingSum (hK : K.faces.Finite) (S : Set E) : ℤ :=
  ∑ s ∈ hK.toFinset.filter (fun s ↦ (openFace s ∩ S).Nonempty), (-1) ^ s.card

variable {P : E → ℝ} {S : Set E} {η t : ℝ}

/-- A face crossed by the level zero meets every level of the band, and the open band, in a
relatively open convex cell. -/
theorem crossed_face_cells (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) {s : Finset E}
    (hs : s ∈ K.faces) {x : E} (hx : x ∈ openFace s) (hx0 : vertexMap K P x = 0)
    (ht : |t| < η) :
    let L := openFace s ∩ {y | vertexMap K P y = t}
    (IsRelOpenConvex L ∧ L.Nonempty ∧ Bornology.IsBounded L ∧
      (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ L) = (-1) ^ s.card) ∧
    ∀ r, 0 < r → r < η →
      let B := openFace s ∩ {y | |vertexMap K P y| < r}
      IsRelOpenConvex B ∧ B.Nonempty ∧ Bornology.IsBounded B ∧
        (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ B) = -(-1) ^ s.card := by
  classical
  intro L
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hs) P
  let φ : E →ₗ[ℝ] ℝ := g.contLinear.toLinearMap
  have hφ : ∀ y, g y = φ y + g 0 := fun y ↦ congrFun g.decomp y
  have hk : ∀ y ∈ openFace s, vertexMap K P y = φ y + g 0 := fun y hy ↦
    (vertexMap_eq_affine hs (openFace_subset_convexHull s hy) hg).trans (hφ y)
  have hη : 0 < η := (abs_nonneg t).trans_lt ht
  have hxK := openFace_subset_space hs hx
  have hcell := isRelOpenConvex_openFace s
  have hb : Bornology.IsBounded (openFace s) :=
    (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded.subset (openFace_subset_convexHull s)
  have hmem : ∀ u, |u| < η → ∃ y ∈ openFace s, vertexMap K P y = u := fun u hu ↦
    ⟨_, (levelFlow_spec hP hxK (by rwa [hx0, abs_zero]) hu).1 s hs hx,
      (levelFlow_spec hP hxK (by rwa [hx0, abs_zero]) hu).2.1⟩
  have hLeq : L = openFace s ∩ {y | φ y = t - g 0} := by
    ext y
    refine and_congr_right fun hy ↦ ?_
    show vertexMap K P y = t ↔ _
    rw [hk y hy]
    exact ⟨fun h ↦ by show φ y = _; linarith, fun h ↦ by rw [show φ y = t - g 0 from h]; ring⟩
  have hvar : ¬ vectorSpan ℝ (openFace s) ≤ LinearMap.ker φ := fun hle ↦ by
    obtain ⟨a, ha, ha'⟩ := hmem 0 (by rwa [abs_zero])
    obtain ⟨b, hb, hb'⟩ := hmem (η / 2) (by rw [abs_of_pos (half_pos hη)]; linarith)
    have := hle (vsub_mem_vectorSpan ℝ hb ha)
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub] at this
    rw [hk a ha] at ha'
    rw [hk b hb] at hb'
    linarith
  have hLne : L.Nonempty := hmem t ht
  have hne : s.Nonempty := K.nonempty_of_mem_faces hs
  have hdim : finrank ℝ (vectorSpan ℝ L) + 1 + 1 = s.card := by
    rw [hLeq] at hLne ⊢
    rw [hcell.vectorSpan_inter_level φ hLne, finrank_inf_ker_add_one _ φ hvar,
      finrank_vectorSpan_openFace (K.indep hs) hne, Nat.sub_add_cancel hne.card_pos]
  refine ⟨⟨hLeq ▸ hcell.inter_level φ _, hLne, hb.subset inter_subset_left, ?_⟩, fun r hr hrη ↦ ?_⟩
  · rw [← hdim, pow_succ, pow_succ]
    ring
  have hBeq : openFace s ∩ {y | |vertexMap K P y| < r} =
      (openFace s ∩ {y | φ y < r - g 0}) ∩ {y | -r - g 0 < φ y} := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
    refine and_congr_right fun hy ↦ ?_
    rw [hk y hy, abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hBne : (openFace s ∩ {y | |vertexMap K P y| < r}).Nonempty :=
    ⟨x, hx, by show |_| < r; rwa [hx0, abs_zero]⟩
  have hcl := φ.continuous_of_finiteDimensional
  have h1 : IsOpen {y | φ y < r - g 0} := isOpen_lt hcl continuous_const
  have h2 : IsOpen {y | -r - g 0 < φ y} := isOpen_lt continuous_const hcl
  refine ⟨hBeq ▸ (hcell.inter_isOpen h1 (convex_halfSpace_lt φ.isLinear _)).inter_isOpen h2
    (convex_halfSpace_gt φ.isLinear _), hBne, hb.subset inter_subset_left, ?_⟩
  rw [hBeq, inter_assoc] at hBne ⊢
  rw [hcell.vectorSpan_inter_isOpen (h1.inter h2) hBne,
    finrank_vectorSpan_openFace (K.indep hs) hne]
  conv_rhs => rw [← Nat.sub_add_cancel hne.card_pos, pow_succ]
  ring

/-- A preconnected set in the band which meets the band of a part of the level open and closed in
it lies in that band. -/
theorem subset_levelBand_of_isPreconnected (hK : K.faces.Finite)
    (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) (hSc : IsClosed S)
    (hSo : ∃ U, IsOpen U ∧ S = U ∩ {y | y ∈ K.space ∧ vertexMap K P y = 0}) {C : Set E}
    (hC : IsPreconnected C) (hCK : C ⊆ {y | y ∈ K.space ∧ |vertexMap K P y| < η})
    (hne : (C ∩ levelBand K P η S).Nonempty) : C ⊆ levelBand K P η S := by
  obtain ⟨U, hU, hSU⟩ := hSo
  obtain ⟨x, hxC, -, -, hxS⟩ := hne
  intro y hy
  refine ⟨(hCK hy).1, (hCK hy).2, ?_⟩
  have hη : |(0 : ℝ)| < η := by simpa using (abs_nonneg _).trans_lt (hCK hy).2
  have hlev : ∀ z ∈ C, levelFlow K P z 0 ∈ K.space ∧ vertexMap K P (levelFlow K P z 0) = 0 :=
    fun z hz ↦ ⟨levelFlow_mem hP (hCK hz).1 (hCK hz).2 hη,
      (levelFlow_spec hP (hCK hz).1 (hCK hz).2 hη).2.1⟩
  have hcont : ContinuousOn (fun z ↦ levelFlow K P z 0) C :=
    (continuousOn_levelFlow hP hK).comp (continuousOn_id.prodMk continuousOn_const)
      fun z hz ↦ ⟨hCK hz, trivial⟩
  by_contra hn
  obtain ⟨w, ⟨z, hz, rfl⟩, hwU, hwS⟩ := (hC.image _ hcont) U Sᶜ hU hSc.isOpen_compl
    (fun w _ ↦ (em (w ∈ S)).imp (fun h ↦ (hSU.subset h).1) id)
    ⟨_, mem_image_of_mem _ hxC, (hSU.subset hxS).1⟩ ⟨_, mem_image_of_mem _ hy, hn⟩
  exact hwS (hSU.superset ⟨hwU, hlev z hz⟩)

/-- A level of the band of a part of the level zero is a polyhedron with the crossing sum of that
part as Euler characteristic, and so is the closed band. -/
theorem hasPLEulerChar_level (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|)
    (hS : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0) (hSc : IsCompact S)
    (hSo : ∃ U, IsOpen U ∧ S = U ∩ {y | y ∈ K.space ∧ vertexMap K P y = 0}) (ht : |t| < η) :
    HasPLEulerChar {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t} (crossingSum hK S) ∧
      ∀ r, 0 < r → r < η →
        HasPLEulerChar {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ r} (crossingSum hK S) := by
  classical
  have hη : 0 < η := (abs_nonneg t).trans_lt ht
  set J := hK.toFinset.filter fun s ↦ (openFace s ∩ S).Nonempty with hJdef
  have hJ : ∀ {s}, s ∈ J → ∃ x, s ∈ K.faces ∧ x ∈ openFace s ∧ x ∈ S := fun {s} hs ↦ by
    obtain ⟨hsK, x, hxs, hxS⟩ := Finset.mem_filter.1 hs
    exact ⟨x, hK.mem_toFinset.1 hsK, hxs, hxS⟩
  have h0 : |(0 : ℝ)| < η := by rwa [abs_zero]
  -- the part of the band in an open face is all or nothing
  have hall : ∀ {s}, s ∈ J → openFace s ∩ {y | |vertexMap K P y| < η} ⊆ levelBand K P η S := by
    intro s hs
    obtain ⟨x, hsK, hxs, hxS⟩ := hJ hs
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hsK) P
    have hconv : Convex ℝ (openFace s ∩ {y | |vertexMap K P y| < η}) := by
      have : openFace s ∩ {y | |vertexMap K P y| < η} = openFace s ∩ g ⁻¹' Ioo (-η) η := by
        ext y
        refine and_congr_right fun hy ↦ ?_
        show |_| < η ↔ _
        rw [vertexMap_eq_affine hsK (openFace_subset_convexHull s hy) hg, abs_lt]
        rfl
      rw [this]
      exact (convex_openFace s).inter ((convex_Ioo _ _).affine_preimage (g : E →ᵃ[ℝ] ℝ))
    refine subset_levelBand_of_isPreconnected hK hP hSc.isClosed hSo hconv.isPreconnected
      (fun y hy ↦ ⟨openFace_subset_space hsK hy.1, hy.2⟩) ⟨x, ⟨hxs, ?_⟩, ?_⟩
    · show |_| < η
      rwa [(hS x hxS).2, abs_zero]
    · have := levelFlow_mem_levelBand hP hxS (hS x hxS).1 (hS x hxS).2 h0
      rwa [← (hS x hxS).2, levelFlow_self] at this
  have hmemJ : ∀ {s y}, s ∈ K.faces → y ∈ openFace s → y ∈ levelBand K P η S → s ∈ J :=
    fun {s y} hs hy hyS ↦ Finset.mem_filter.2 ⟨hK.mem_toFinset.2 hs, _,
      (levelFlow_spec hP hyS.1 hyS.2.1 h0).1 s hs hy, hyS.2.2⟩
  -- the levels are spaces of complexes
  have hsat : ∀ {A : Set ℝ} (L : SimplicialComplex ℝ E), L.faces.Finite → (∀ a ∈ A, |a| < η) →
      (∀ u ∈ L.faces, (∀ y ∈ openFace u, y ∈ levelBand K P η S → vertexMap K P y ∈ A →
        ∀ z ∈ convexHull ℝ (u : Set E), z ∈ K.space ∧ vertexMap K P z ∈ A)) →
      {x | x ∈ levelBand K P η S ∧ vertexMap K P x ∈ A} ⊆ L.space →
      ∃ χ, HasPLEulerChar {x | x ∈ levelBand K P η S ∧ vertexMap K P x ∈ A} χ := by
    intro A L hL hA hu hsub
    obtain ⟨L', hL', hspace, -⟩ := exists_subcomplex_space hL hsub fun u huL ⟨y, hyu, hyS, hyA⟩ ↦ by
      have hC := hu u huL y hyu hyS hyA
      exact fun z hz ↦ ⟨subset_levelBand_of_isPreconnected hK hP hSc.isClosed hSo
        (convex_convexHull ℝ _).isPreconnected (fun w hw ↦ ⟨(hC w hw).1, hA _ (hC w hw).2⟩)
        ⟨y, openFace_subset_convexHull u hyu, hyS⟩ hz, (hC z hz).2⟩
    exact ⟨_, L', hL', hspace, rfl⟩
  have hlevel : ∀ u, |u| < η →
      HasPLEulerChar {x | x ∈ levelBand K P η S ∧ vertexMap K P x = u} (crossingSum hK S) := by
    intro u hu
    obtain ⟨L, hL, hLs, hLf, -⟩ := exists_triangulation_superlevel hK P u (S := ∅) finite_empty
    have hflat : ∀ v ∈ L.faces, ∀ y ∈ openFace v, y ∈ levelBand K P η S →
        vertexMap K P y ∈ ({u} : Set ℝ) →
        ∀ z ∈ convexHull ℝ (v : Set E), z ∈ K.space ∧ vertexMap K P z ∈ ({u} : Set ℝ) := by
      intro v hv y hy _ hyu
      obtain ⟨T, hT, hvT⟩ := hLf v hv
      obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hT) P
      have hsubT := convexHull_min hvT (convex_convexHull ℝ _)
      have hge : ∀ z ∈ convexHull ℝ (v : Set E), u ≤ g z := fun z hz ↦ by
        rw [← vertexMap_eq_affine hT (hsubT hz) hg]
        exact (hLs.subset (L.convexHull_subset_space hv hz)).2
      obtain ⟨w, hw, hw₁, rfl⟩ := hy
      have hsum : ∑ a ∈ v, w a * (g a - u) = 0 := by
        have := affine_sum_smul g hw₁
        rw [← vertexMap_eq_affine hT (hsubT (openFace_subset_convexHull v ⟨w, hw, hw₁, rfl⟩)) hg,
          show vertexMap K P _ = u from hyu] at this
        simp only [smul_eq_mul] at this
        simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, ← this]
      have hv0 : ∀ a ∈ v, g a = u := fun a ha ↦ by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
          mul_nonneg (hw b hb).le (sub_nonneg.2 (hge b (subset_convexHull ℝ _ hb)))).1 hsum a ha
        rcases mul_eq_zero.1 this with h | h
        exacts [absurd h (hw a ha).ne', sub_eq_zero.1 h]
      intro z hz
      refine ⟨K.convexHull_subset_space hT (hsubT hz), ?_⟩
      obtain ⟨w', hw', hw'₁, rfl⟩ := Finset.mem_convexHull'.1 hz
      show vertexMap K P _ = u
      rw [vertexMap_eq_affine hT (hsubT hz) hg, affine_sum_smul g hw'₁,
        Finset.sum_congr rfl fun a ha ↦ by rw [hv0 a ha], ← Finset.sum_smul, hw'₁, one_smul]
    obtain ⟨χ, hχ⟩ := hsat (A := {u}) L hL (fun a ha ↦ by rw [ha]; exact hu) hflat
      fun x hx ↦ hLs.superset ⟨hx.1.1, (hx.2 : _ = u).ge⟩
    have hχ' : χ = crossingSum hK S := by
      refine (hχ.eq_sum_cells J (fun s ↦ openFace s ∩ {y | vertexMap K P y = u})
        (fun s hs ↦ ?_) (fun s hs s' hs' hne ↦ Set.disjoint_left.2 fun y hy hy' ↦ hne
          (face_eq_of_mem_openFace (hK.mem_toFinset.1 (Finset.mem_filter.1 hs).1)
            (hK.mem_toFinset.1 (Finset.mem_filter.1 hs').1) hy.1 hy'.1)) ?_).trans
        (Finset.sum_congr rfl fun s hs ↦ ?_)
      · obtain ⟨x, hsK, hxs, hxS⟩ := hJ hs
        obtain ⟨a, b, c, -⟩ := (crossed_face_cells hP hsK hxs (hS x hxS).2 hu).1
        exact ⟨a, b, c⟩
      · refine subset_antisymm (iUnion₂_subset fun s hs y hy ↦ ⟨hall hs ⟨hy.1, ?_⟩, hy.2⟩)
          fun y hy ↦ ?_
        · show |_| < η
          rw [show vertexMap K P y = u from hy.2]
          exact hu
        · obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hy.1.1
          exact mem_iUnion₂.2 ⟨s, hmemJ hs hys hy.1, hys, hy.2⟩
      · obtain ⟨x, hsK, hxs, hxS⟩ := hJ hs
        exact (crossed_face_cells hP hsK hxs (hS x hxS).2 hu).1.2.2.2
    exact hχ' ▸ hχ
  refine ⟨hlevel t ht, fun r hr hrη ↦ ?_⟩
  obtain ⟨L₁, hL₁, hL₁s, hL₁f, -⟩ := exists_triangulation_superlevel hK P (-r) (S := ∅) finite_empty
  obtain ⟨L, hL, hLs, hLf, -⟩ :=
    exists_triangulation_superlevel hL₁ (fun v ↦ -vertexMap K P v) (-r) (S := ∅) finite_empty
  have haff : ∀ y ∈ L₁.space,
      vertexMap L₁ (fun v ↦ -vertexMap K P v) y = -vertexMap K P y := by
    intro y hy
    obtain ⟨v, hv, hyv⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨T, hT, hvT⟩ := hL₁f v hv
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hT) P
    have hsubT := convexHull_min hvT (convex_convexHull ℝ _)
    rw [vertexMap_eq_affine hv hyv (g := -g) fun a ha ↦ by
      rw [ContinuousAffineMap.neg_apply, vertexMap_eq_affine hT (hvT ha) hg],
      vertexMap_eq_affine hT (hsubT hyv) hg, ContinuousAffineMap.neg_apply]
  have hLs' : L.space = {y | y ∈ K.space ∧ |vertexMap K P y| ≤ r} := by
    rw [hLs]
    ext y
    refine ⟨fun ⟨hy, h⟩ ↦ ?_, fun ⟨hy, h⟩ ↦ ?_⟩
    · rw [haff y hy] at h
      obtain ⟨hyK, h'⟩ := hL₁s.subset hy
      exact ⟨hyK, abs_le.2 ⟨h', by linarith⟩⟩
    · have hy' := hL₁s.superset ⟨hy, (abs_le.1 h).1⟩
      exact ⟨hy', by rw [haff y hy']; linarith [(abs_le.1 h).2]⟩
  obtain ⟨χ, hχ⟩ := hsat (A := {a | |a| ≤ r}) L hL (fun a ha ↦ lt_of_le_of_lt ha hrη)
    (fun v hv y _ _ _ z hz ↦ hLs'.subset (L.convexHull_subset_space hv hz))
    fun x hx ↦ hLs'.superset ⟨hx.1.1, hx.2⟩
  let C : Finset E × Fin 3 → Set E := fun si ↦ openFace si.1 ∩
    ![{y | vertexMap K P y = r}, {y | vertexMap K P y = -r}, {y | |vertexMap K P y| < r}] si.2
  have hr' : |r| < η := by rwa [abs_of_pos hr]
  have hnr : |(-r)| < η := by rwa [abs_neg]
  have hcells : ∀ si ∈ J ×ˢ (Finset.univ : Finset (Fin 3)),
      (IsRelOpenConvex (C si) ∧ (C si).Nonempty ∧ Bornology.IsBounded (C si)) ∧
      (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ (C si)) = ![1, 1, -1] si.2 * (-1) ^ si.1.card := by
    rintro ⟨s, i⟩ hsi
    obtain ⟨x, hsK, hxs, hxS⟩ := hJ (Finset.mem_product.1 hsi).1
    obtain ⟨a₁, b₁, c₁, d₁⟩ := (crossed_face_cells hP hsK hxs (hS x hxS).2 hr').1
    obtain ⟨a₂, b₂, c₂, d₂⟩ := (crossed_face_cells hP hsK hxs (hS x hxS).2 hnr).1
    obtain ⟨a₃, b₃, c₃, d₃⟩ := (crossed_face_cells hP hsK hxs (hS x hxS).2 hr').2 r hr hrη
    fin_cases i
    · exact ⟨⟨a₁, b₁, c₁⟩, d₁.trans (one_mul _).symm⟩
    · exact ⟨⟨a₂, b₂, c₂⟩, d₂.trans (one_mul _).symm⟩
    · exact ⟨⟨a₃, b₃, c₃⟩, d₃.trans (neg_one_mul _).symm⟩
  have hχ' : χ = crossingSum hK S := by
    rw [hχ.eq_sum_cells (J ×ˢ Finset.univ) C (fun si hsi ↦ (hcells si hsi).1) ?_ ?_,
      Finset.sum_congr rfl fun si hsi ↦ (hcells si hsi).2, Finset.sum_product]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fin.sum_univ_three]
      simp
    · rintro ⟨s, i⟩ hsi ⟨s', i'⟩ hsi' hne
      refine Set.disjoint_left.2 fun y hy hy' ↦ hne ?_
      obtain rfl := face_eq_of_mem_openFace
        (hK.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_product.1 hsi).1).1)
        (hK.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_product.1 hsi').1).1) hy.1 hy'.1
      have h₁ := hy.2
      have h₂ := hy'.2
      clear hne
      have key : ∀ j : Fin 3, y ∈ C (s, j) → j =
          if vertexMap K P y = r then 0 else if vertexMap K P y = -r then 1 else 2 := by
        intro j hj
        have hj' := hj.2
        fin_cases j
        · simp [show vertexMap K P y = r from hj']
        · have h : vertexMap K P y = -r := hj'
          rw [h, if_neg (by linarith), if_pos rfl]; rfl
        · have h : |vertexMap K P y| < r := hj'
          rw [if_neg fun e ↦ ?_, if_neg fun e ↦ ?_]; rfl
          · rw [e, abs_neg, abs_of_pos hr] at h; exact h.false
          · rw [e, abs_of_pos hr] at h; exact h.false
      exact Prod.ext rfl ((key i hy).trans (key i' hy').symm)
    · refine subset_antisymm (iUnion₂_subset fun si hsi y hy ↦ ?_) fun y hy ↦ ?_
      · have hle : |vertexMap K P y| ≤ r := by
          obtain ⟨s, i⟩ := si
          have h₁ := hy.2
          fin_cases i
          · rw [show vertexMap K P y = r from h₁, abs_of_pos hr]
          · rw [show vertexMap K P y = -r from h₁, abs_neg, abs_of_pos hr]
          · exact (show |vertexMap K P y| < r from h₁).le
        exact ⟨hall (Finset.mem_product.1 hsi).1 ⟨hy.1, hle.trans_lt hrη⟩, hle⟩
      · obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hy.1.1
        have hsJ := hmemJ hs hys hy.1
        rcases (show |vertexMap K P y| ≤ r from hy.2).eq_or_lt with h | h
        · rcases eq_or_eq_neg_of_abs_eq h with h | h
          · exact mem_iUnion₂.2 ⟨(s, 0), Finset.mem_product.2 ⟨hsJ, Finset.mem_univ _⟩, hys, h⟩
          · exact mem_iUnion₂.2 ⟨(s, 1), Finset.mem_product.2 ⟨hsJ, Finset.mem_univ _⟩, hys, h⟩
        · exact mem_iUnion₂.2 ⟨(s, 2), Finset.mem_product.2 ⟨hsJ, Finset.mem_univ _⟩, hys, h⟩
  exact hχ' ▸ hχ

end Canon
