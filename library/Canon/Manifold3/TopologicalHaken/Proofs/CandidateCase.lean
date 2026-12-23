/-
A compressible side of a candidate gives a disc in its tower of covers.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CandidateDecide
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.SheetClass
import Canon.Manifold3.TopologicalHaken.Proofs.InputInvolutions
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.InvolutionCover
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Split

/-!
# The case analysis of a compressible side

A compressible side has a disc with odd rim in itself or in the double cover of each class that is
one given class on the boundary.  Where the fundamental group retracts on a group that holds all
involutions up to conjugation, the class is changed to kill this group without changing it on the
boundary; then the cover, or the double cover of it in which no involution is left, passes the disc
test.

## Main results

* `NormalSurfaces.Haken.exists_listDiscTest_tower`.
* `NormalSurfaces.Haken.exists_listDiscTest_of_side`.
* `NormalSurfaces.Haken.exists_listDiscTest_of_candidateCut`: the case analysis of a candidate.
-/

open Set Topology Metric Manifold3 NormalSurface TetrahedralGluing
open Canon (IsOrientableManifold manifoldBoundary topFaces IsEdgeCocycle unitVertex)
open Canon.TriangleSurface (boundaryTriangles)

namespace NormalSurfaces.Haken

variable {d : ℕ × List (List ℕ)}

/-- A disc with odd rim passes the test when no character is odd on an involution. -/
theorem listDiscTest_of_hasOddRim (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hinv : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x), g * g = 1 →
      ∀ χ : FundamentalGroup (tetrahedraSpace d) x →* Multiplicative (ZMod 2), χ g = 1)
    (h : HasOddRim (tetrahedraSpace d)) : listDiscTest d = true := by
  obtain ⟨w, hw, hP⟩ := exists_oddPattern_listTriangulation hX.1 h
  exact listDiscTest_of_oddPattern hd hX hinv hw hP

/-- Even involutions at one base point are even at each. -/
theorem forall_hom_involution_of_forall {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {x : X} (h : ∀ g : FundamentalGroup X x, g * g = 1 →
      ∀ χ : FundamentalGroup X x →* Multiplicative (ZMod 2), χ g = 1) (y : X)
    (g : FundamentalGroup X y) (hg : g * g = 1)
    (χ : FundamentalGroup X y →* Multiplicative (ZMod 2)) : χ g = 1 := by
  let f := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
  have := h (f g) (by rw [← map_mul, hg, map_one]) (χ.comp f.symm.toMonoidHom)
  simpa using this

/-- A member with an odd rim, or a double cover of it, passes. -/
theorem exists_pass_of_retraction (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (y : tetrahedraSpace d) {G P : Type*} [Group G] [Group P] (r : G →* P) (j : P →* G)
    (hrj : ∀ p, r (j p) = p)
    (hinv : ∀ g : G, g * g = 1 → ∃ h b, b * b = 1 ∧ g = h * j b * h⁻¹)
    (hker : ∀ (χ : P →* Multiplicative (ZMod 2)) (a k : P),
      a * a = 1 → χ a ≠ 1 → k * k = 1 → χ k = 1 → k = 1)
    {F : FundamentalGroup (tetrahedraSpace d) y →* G} (hF : Function.Injective F)
    (hrange : ∀ h p, h * j p * h⁻¹ ∈ F.range) (hrim : HasOddRim (tetrahedraSpace d)) :
    listDiscTest d = true ∨ ∃ s ∈ cocycleList d, listDiscTest (coverList d s) = true := by
  have := hX.1.locallyPathConnectedSpace
  have : PathConnectedSpace (tetrahedraSpace d) := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  rcases forall_hom_involution_or_exists_hom r j hrj hinv hker hF hrange with h | ⟨χ, hne, hχ⟩
  · exact Or.inl (listDiscTest_of_hasOddRim hd hX (forall_hom_involution_of_forall h) hrim)
  · obtain ⟨s, hs, hconn, hcov, -⟩ := exists_cover_of_hom hd (χ := χ.comp F) hne
    have hs' := (List.mem_filter.1 hs).2
    refine Or.inr ⟨s, hs, listDiscTest_of_hasOddRim (isTetrahedronList_coverList hd s)
      (isOrientableManifold_coverList hd hs' hX) (fun z g hg ψ => ?_)
      (hasOddRim_coverList hd hX hs' hrim)⟩
    obtain ⟨F', hF', hF'r⟩ := hcov z
    have h1 : F (F' g) = 1 := hχ _ (by rw [← map_mul, ← map_mul, hg, map_one, map_one])
      (show F' g ∈ (χ.comp F).ker from hF'r ▸ ⟨g, rfl⟩)
    rw [hF' (hF (h1.trans (map_one F).symm) |>.trans (map_one F').symm), map_one]

open scoped Classical in
/-- **A compressible side fails the test.** -/
theorem exists_listDiscTest_tower (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hinj : ¬ Canon.IsPi1Injective (manifoldBoundary 3 (tetrahedraSpace d))) (x : tetrahedraSpace d)
    {U : Set (tetrahedraSpace d)} (hxU : x ∈ U) (hU : IsPathConnected U)
    (hUb : manifoldBoundary 3 (tetrahedraSpace d) ⊆ U) {P : Type*} [Group P]
    (r : FundamentalGroup (tetrahedraSpace d) x →* P)
    (j : P →* FundamentalGroup (tetrahedraSpace d) x) (hrj : ∀ p, r (j p) = p)
    (e : FundamentalGroup (tetrahedraSpace d) x →* FundamentalGroup (tetrahedraSpace d) x)
    (hej : ∀ p, e (j p) = 1)
    (heU : ∀ l : Path x x, range l ⊆ U →
      e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
    (hinv : ∀ g, g * g = 1 → ∃ h b, b * b = 1 ∧ g = h * j b * h⁻¹)
    (hker : ∀ (χ : P →* Multiplicative (ZMod 2)) (a k : P),
      a * a = 1 → χ a ≠ 1 → k * k = 1 → χ k = 1 → k = 1) :
    ∃ Y ∈ towerList d, listDiscTest Y = true := by
  rcases exists_hasOddRim_or_class hd hX hinj with hrim | ⟨c, hc, hne, hall⟩
  · rcases exists_pass_of_retraction hd hX x r j hrj hinv hker
      (F := MonoidHom.id _) Function.injective_id (fun h p => ⟨_, rfl⟩) hrim with h | ⟨s, hs, h⟩
    · exact ⟨d, mem_towerList.2 (Or.inl rfl), h⟩
    · exact ⟨_, mem_towerList.2 (Or.inr ⟨s, hs, Or.inl rfl⟩), h⟩
  · have := hX.1.locallyPathConnectedSpace
    have : PathConnectedSpace (tetrahedraSpace d) := pathConnectedSpace_iff_connectedSpace.2 ‹_›
    obtain ⟨s₀, hs₀, hbit⟩ := exists_bitVector_eq hd hc
    have hs₀' := (List.mem_filter.1 hs₀).2
    have hon : ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
        ∀ a ∈ t, ∀ b ∈ t, bitVector d s₀ a b = c a b := fun t ht a ha b hb =>
      have htV := subset_unitVertices t ((Canon.mem_boundaryTriangles_topFaces _).1 ht).1
      hbit a (htV ha) b (htV hb)
    have hagree : ∀ γ : Path x x, (∀ t, γ t ∈ U) → (sheetHom hs₀' x).comp e
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
          (sheetTransport hs₀').toFun γ := fun γ hγ => by
      rw [MonoidHom.comp_apply, heU γ (range_subset_iff.2 hγ), sheetHom_mk]
    have hχ : (sheetHom hs₀' x).comp e ≠ 1 :=
      ne_one_of_class hd hX.1 hs₀' hon hne hU hxU hUb hagree
    obtain ⟨s, hs, hconn, hcov, hclass⟩ := exists_cover_of_hom hd hχ
    obtain ⟨φ, hφ⟩ := hclass hs₀' hX.1 hU hxU hUb hagree
    have hsame : ∃ φ : (Fin (d.1 + 1) → ℝ) → ZMod 2,
        ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
          ∀ a ∈ t, ∀ b ∈ t, bitVector d s a b = c a b + φ a + φ b :=
      ⟨φ, fun t ht a ha b hb => (hφ t ht a ha b hb).trans (by rw [hon t ht a ha b hb])⟩
    have hs' := (List.mem_filter.1 hs).2
    obtain ⟨y⟩ := hconn.nonempty
    obtain ⟨F, hF, hFr⟩ := hcov y
    have hmem : ∀ h p, h * j p * h⁻¹ ∈ F.range := fun h p => by
      rw [hFr, MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.comp_apply,
        MonoidHom.comp_apply, hej, map_one, mul_one, mul_inv_cancel]
    rcases exists_pass_of_retraction (isTetrahedronList_coverList hd s)
      (isOrientableManifold_coverList hd hs' hX) y r j hrj hinv hker hF hmem
      (hall s hs' hsame) with h | ⟨t, ht, h⟩
    · exact ⟨_, mem_towerList.2 (Or.inr ⟨s, hs, Or.inl rfl⟩), h⟩
    · exact ⟨_, mem_towerList.2 (Or.inr ⟨s, hs, Or.inr ⟨t, ht, rfl⟩⟩), h⟩

/-- The same for a space homeomorphic to that of a list. -/
theorem exists_listDiscTest_tower_of_homeomorph (hd : IsTetrahedronList d) {X : Type}
    [TopologicalSpace X]
    (hX : Canon.IsOrientableManifold 3 X) [ConnectedSpace X] (f : tetrahedraSpace d ≃ₜ X)
    (hinj : ¬ Canon.IsPi1Injective (Canon.manifoldBoundary 3 X)) {x : X} {U : Set X} (hxU : x ∈ U)
    (hU : IsPathConnected U) (hUb : Canon.manifoldBoundary 3 X ⊆ U) {P : Type*} [Group P]
    (r : FundamentalGroup X x →* P) (j : P →* FundamentalGroup X x) (hrj : ∀ p, r (j p) = p)
    (e : FundamentalGroup X x →* FundamentalGroup X x) (hej : ∀ p, e (j p) = 1)
    (heU : ∀ l : Path x x, range l ⊆ U →
      e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
    (hinv : ∀ g, g * g = 1 → ∃ h b, b * b = 1 ∧ g = h * j b * h⁻¹)
    (hker : ∀ (χ : P →* Multiplicative (ZMod 2)) (a k : P),
      a * a = 1 → χ a ≠ 1 → k * k = 1 → χ k = 1 → k = 1) :
    ∃ Y ∈ towerList d, listDiscTest Y = true := by
  obtain ⟨x', rfl⟩ := f.surjective x
  let φ : FundamentalGroup (tetrahedraSpace d) x' ≃* FundamentalGroup X (f x') :=
    MulEquiv.ofBijective (FundamentalGroup.map (f : C(tetrahedraSpace d, X)) x')
      (FundamentalGroup.map_homeomorph_bijective f x')
  have : ConnectedSpace (tetrahedraSpace d) :=
    f.symm.surjective.connectedSpace f.symm.continuous
  have hb : Canon.manifoldBoundary 3 (tetrahedraSpace d) = f.symm '' Canon.manifoldBoundary 3 X :=
    (Canon.image_manifoldBoundary f.symm).symm
  refine exists_listDiscTest_tower hd (hX.of_homeomorph f.symm) ?_ x' (U := f.symm '' U)
    ⟨f x', hxU, f.symm_apply_apply x'⟩ (hU.image f.symm.continuous) (hb ▸ image_mono hUb)
    (r.comp φ.toMonoidHom) (φ.symm.toMonoidHom.comp j) (fun p => by simp [hrj])
    ((φ.symm.toMonoidHom.comp e).comp φ.toMonoidHom)
    (fun p => show φ.symm (e (φ (φ.symm (j p)))) = 1 by rw [φ.apply_symm_apply, hej, map_one])
    (fun l hl => ?_) (fun g hg => ?_) hker
  · exact fun h => hinj <| by
      have h' := h.image f
      rwa [hb, ← image_comp, f.self_comp_symm, image_id] at h'
  · have hmap : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map f.continuous)) := rfl
    have hrange : range (l.map f.continuous) ⊆ U := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨u, hu, e'⟩ := hl (mem_range_self t)
      show f (l t) ∈ U
      rwa [← e', f.apply_symm_apply]
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [hmap, heU _ hrange, ← hmap, MulEquiv.symm_apply_apply]
  · obtain ⟨h, b, hb', hg'⟩ := hinv (φ g) (by rw [← map_mul, hg, map_one])
    refine ⟨φ.symm h, b, hb', ?_⟩
    rw [← φ.symm_apply_apply g, hg', map_mul, map_mul, map_inv]
    rfl

/-- A compressible side without involutions fails the test. -/
theorem exists_listDiscTest_tower_of_noInvolution (hd : IsTetrahedronList d) {X : Type}
    [TopologicalSpace X]
    (hX : Canon.IsOrientableManifold 3 X) [ConnectedSpace X] (f : tetrahedraSpace d ≃ₜ X)
    (hinj : ¬ Canon.IsPi1Injective (Canon.manifoldBoundary 3 X))
    (hno : ∀ (x : X) (g : FundamentalGroup X x), g * g = 1 → g = 1) :
    ∃ Y ∈ towerList d, listDiscTest Y = true := by
  have := hX.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact exists_listDiscTest_tower_of_homeomorph hd hX f hinj (mem_univ x)
    (pathConnectedSpace_iff_univ.1 ‹_›) (subset_univ _) (P := Unit) 1 1 (fun _ => rfl)
    (MonoidHom.id _) (fun _ => rfl) (fun _ _ => rfl)
    (fun g hg => ⟨1, (), rfl, by simp [hno x g hg]⟩) fun _ _ _ _ _ _ _ => rfl

variable {g : TetrahedralGluing (Fin (tetraList d).length)}

/-- **The case analysis**: a compressible side gives a disc in a tower. -/
theorem exists_listDiscTest_of_side (hd : IsTriangulatedClosedManifold d)
    (hg : g.numberList = listedGluing d) (hin : IsHakenInput g) {C : Canon.TwoSidedCut g.space}
    {A B : Set g.space} (h : HasBandSides C A B) (hconn : IsConnected C.surface)
    (hSi : Canon.manifoldInterior 2 C.surface = univ)
    (hsph : ¬ Nonempty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {d₁ : ℕ × List (List ℕ)} (hd₁ : IsTetrahedronList d₁) (f : tetrahedraSpace d₁ ≃ₜ A)
    (hinj : ¬ Canon.IsPi1Injective
      ((Subtype.val : A → g.space) ⁻¹' (C.collar '' (univ ×ˢ {1}))))
    (hsplit : Canon.IsIrreducible A ∨ ∃ (x : A) (U : Set A), x ∈ U ∧ IsPathConnected U ∧
      (∀ s, (⟨C.collar (s, 1), (h.collar_mem_left s 1).2 le_rfl⟩ : A) ∈ U) ∧
      ∃ (j : FundamentalGroup g.space x →* FundamentalGroup A x)
        (e : FundamentalGroup A x →* FundamentalGroup A x),
        (∀ p, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, g.space)) x
          (j p) = p) ∧ (∀ p, e (j p) = 1) ∧
        (∀ l : Path x x, range l ⊆ U → e (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk l)) =
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ∧
        ∀ u, u * u = 1 → ∃ v b, b * b = 1 ∧ u = v * j b * v⁻¹) :
    ∃ Y ∈ towerList d₁, listDiscTest Y = true := by
  have := g.t2Space_space
  have := g.compactSpace_space
  have : Nonempty C.surface := hconn.nonempty.to_subtype
  obtain ⟨horA, hbA⟩ := h.isOrientableManifold_left (isOrientableManifold_of_isHakenInput hin)
    (manifoldInterior_eq_univ_of_isHakenInput hin) hSi
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 h.isConnected_left
  have : CompactSpace A := isCompact_iff_compactSpace.1 h.isClosed_left.isCompact
  rw [← hbA] at hinj
  rcases hsplit with hirr | ⟨x, U, hxU, hU, hUe, j, e, hrj, hej, heU, hinv⟩
  · refine exists_listDiscTest_tower_of_noInvolution hd₁ horA f hinj fun z u hu => ?_
    let φ : C.surface ≃ₜ Canon.manifoldBoundary 3 A :=
      { toFun := fun s => ⟨⟨C.collar (s, 1), (h.collar_mem_left s 1).2 le_rfl⟩,
          hbA.symm.subset ⟨(s, 1), ⟨trivial, rfl⟩, rfl⟩⟩
        invFun := fun y => (C.coord ⟨(y.1 : g.space),
          image_subset_range _ _ (hbA.subset y.2)⟩).1
        left_inv := fun s => congrArg Prod.fst
          (C.isOpenEmbedding.injective (C.collar_coord ⟨C.collar (s, 1), mem_range_self _⟩))
        right_inv := fun y => by
          obtain ⟨⟨s, t⟩, ⟨-, ht⟩, e'⟩ := hbA.subset y.2
          obtain rfl : t = 1 := ht
          refine Subtype.ext (Subtype.ext (Eq.trans ?_ e'))
          show C.collar ((C.coord ⟨(y.1 : g.space), _⟩).1, 1) = _
          rw [show C.coord ⟨(y.1 : g.space), image_subset_range _ _ (hbA.subset y.2)⟩ = (s, 1)
            from C.isOpenEmbedding.injective ((C.collar_coord _).trans e'.symm)]
        continuous_toFun := ((C.isOpenEmbedding.continuous.comp
          (continuous_id.prodMk continuous_const)).subtype_mk _).subtype_mk _
        continuous_invFun := continuous_fst.comp (C.continuous_coord.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) }
    have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hconn
    have : ConnectedSpace (Canon.manifoldBoundary 3 A) := φ.surjective.connectedSpace φ.continuous
    have hne : (Canon.manifoldBoundary 3 A).Nonempty := nonempty_subtype.1 inferInstance
    exact eq_one_of_mul_self_of_boundary horA hirr hne (fun y hy => ⟨fun e' => hsph ⟨φ.trans
      ((Homeomorph.setCongr (isPreconnected_iff_preconnectedSpace.2 inferInstance
        |>.connectedComponentIn hy).symm).trans e')⟩⟩) hu
  · refine exists_listDiscTest_tower_of_homeomorph hd₁ horA f hinj hxU hU ?_ _ j hrj e hej heU
      hinv fun χ a k ha hχa hk hχk => hin.eq_one_of_hom_eq_one hd hg χ ha hχa hk hχk
    rw [hbA]
    rintro y ⟨⟨s, t⟩, ⟨-, ht⟩, e'⟩
    obtain rfl : t = 1 := ht
    rw [show y = ⟨C.collar (s, 1), (h.collar_mem_left s 1).2 le_rfl⟩ from Subtype.ext e'.symm]
    exact hUe s

/-- **A compressible candidate fails the test**: one of its sides has a disc in its tower. -/
theorem exists_listDiscTest_of_candidateCut (hd : IsTriangulatedClosedManifold d)
    (hg : g.numberList = listedGluing d) (hin : IsHakenInput g) {C : Canon.TwoSidedCut g.space}
    {A B : Set g.space} (h : HasBandSides C A B) (hconn : IsConnected C.surface)
    (hSi : Canon.manifoldInterior 2 C.surface = univ)
    (hsph : ¬ Nonempty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {d₁ : ℕ × List (List ℕ)} (hd₁ : IsTetrahedronList d₁) (f : tetrahedraSpace d₁ ≃ₜ A)
    (hinj : ¬ Canon.IsPi1Injective
      ((Subtype.val : A → g.space) ⁻¹' (C.collar '' (univ ×ˢ {1})))) :
    ∃ Y ∈ towerList d₁, listDiscTest Y = true := by
  have := hin.connected
  have := g.compactSpace_space
  have hor := isOrientableManifold_of_isHakenInput hin
  have hM := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hin.closed).1
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hconn
  choose ch hch using fun z : C.surface =>
    (hSi.symm.subset (mem_univ z) : z ∈ Canon.manifoldInterior 2 C.surface)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface :=
    { atlas := range ch, chartAt := ch, mem_chart_source := hch,
      chart_mem_atlas := fun z => mem_range_self z }
  refine exists_listDiscTest_of_side hd hg hin h hconn hSi hsph hd₁ f hinj ?_
  exact (isIrreducible_or_split hor (hin.irreducible.toOther hM)
    (Canon.manifoldBoundary_eq_empty_iff.2 (manifoldInterior_eq_univ_of_isHakenInput hin)) C
    (not_nonempty_iff.1 hsph) zero_lt_one h.isClosed_left h.isClosed_right h.isConnected_left
    h.isConnected_right h.disjoint h.union_eq h.collar_mem_left h.collar_mem_right).imp id
    fun ⟨_, x, U, hxU, hU, hUe, j, e, hrj, hej, heU, hinv⟩ =>
      ⟨x, U, hxU, hU, hUe, j, e, hrj, hej, fun l hl => (heU l hl).1, hinv⟩

end NormalSurfaces.Haken
