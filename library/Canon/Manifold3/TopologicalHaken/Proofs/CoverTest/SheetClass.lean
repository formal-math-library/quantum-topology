/-
Listed covers of homomorphisms of the fundamental group.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListedRim
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.SheetHom

/-!
# Listed covers of homomorphisms to two elements

Every homomorphism of the fundamental group of a listed space to the group of two elements is that
of a listed cocycle.  When two listed cocycles agree on the loops in a path connected set that holds
the boundary, they have one class on the boundary, as the paths to the vertices in this set give
the coboundary.  So a homomorphism that agrees there with the class of a compressible boundary has
a connected cover with a disc of odd rim, and the fundamental group of this cover is its kernel.

## Main results

* `NormalSurfaces.Haken.sheetHom_mulEquivOfPath`.
* `NormalSurfaces.Haken.exists_sheetHom_eq`.
* `NormalSurfaces.Haken.exists_class_of_eqOn`, `NormalSurfaces.Haken.ne_one_of_class`.
* `NormalSurfaces.Haken.exists_cover_of_hom`.
-/

open Set Topology Filter Geometry Canon Canon.TriangleSurface Manifold3 unitInterval
open NormalSurfaces.EdgeGroup

noncomputable section

namespace NormalSurfaces.Haken

variable {d : ℕ × List (List ℕ)} {s : List ℕ}

/-- Backwards a path has the same value. -/
theorem sheetTransport_symm (hs : isCocycleList d s = true) {x y : tetrahedraSpace d}
    (γ : Path x y) : (sheetTransport hs).toFun γ.symm = (sheetTransport hs).toFun γ := by
  have h : (sheetTransport hs).toFun γ * (sheetTransport hs).toFun γ.symm = 1 := by
    rw [← (sheetTransport hs).map_trans,
      (sheetTransport hs).map_homotopic ⟨(Path.Homotopy.reflTransSymm γ).symm⟩,
      (sheetTransport hs).map_refl]
  generalize (sheetTransport hs).toFun γ = a, (sheetTransport hs).toFun γ.symm = b at h ⊢
  revert a b
  decide

/-- The homomorphisms at the ends of a path agree through it. -/
theorem sheetHom_mulEquivOfPath (hs : isCocycleList d s = true) {x y : tetrahedraSpace d}
    (q : Path x y) (g : FundamentalGroup (tetrahedraSpace d) x) :
    sheetHom hs y (FundamentalGroup.fundamentalGroupMulEquivOfPath q g) = sheetHom hs x g := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    show (sheetTransport hs).toFun (q.symm.trans (γ.trans q)) = (sheetTransport hs).toFun γ
    rw [(sheetTransport hs).map_trans, (sheetTransport hs).map_trans, sheetTransport_symm hs]
    generalize (sheetTransport hs).toFun γ = a, (sheetTransport hs).toFun q = b
    revert a b
    decide

/-- **Every homomorphism to two elements is that of a listed cocycle.** -/
theorem exists_sheetHom_eq (hd : IsTetrahedronList d) {x : tetrahedraSpace d}
    (χ : FundamentalGroup (tetrahedraSpace d) x →* Multiplicative (ZMod 2)) :
    ∃ s ∈ cocycleList d, ∃ hs : isCocycleList d s = true, sheetHom hs x = χ := by
  classical
  set K := usedComplex d
  let e := (listTriangulation d).homeo
  let χ' : FundamentalGroup K.stdRealization (readPoint d x) →* Multiplicative (ZMod 2) :=
    χ.comp (FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(K.stdRealization, tetrahedraSpace d))
      (e.apply_symm_apply x))
  let P := χ'.comp (toFundamentalGroup K (readPoint d x))
  let f : Fin (d.1 + 1) → Fin (d.1 + 1) → ZMod 2 := fun u v =>
    if h : (∃ i, labelAt (d := d) i = u) ∧ ∃ j, labelAt (d := d) j = v then
      Multiplicative.toAdd (P (PresentedGroup.of (h.1.choose, h.2.choose))) else 0
  have hf : ∀ i j, f (labelAt i) (labelAt j) =
      Multiplicative.toAdd (P (PresentedGroup.of (i, j))) := fun i j => by
      have h : (∃ i', labelAt (d := d) i' = labelAt i) ∧ ∃ j', labelAt (d := d) j' = labelAt j :=
        ⟨⟨i, rfl⟩, j, rfl⟩
      simp only [f, dif_pos h]
      rw [strictMono_labelAt.injective h.1.choose_spec,
        strictMono_labelAt.injective h.2.choose_spec]
  obtain ⟨s, hs, hbit⟩ := exists_mem_cocycleList (c := d)
    (fun l hl v hv => ((hd l hl).2.2 v hv).2) f fun l hl u v w hu hv hw => by
      obtain ⟨i, rfl⟩ := exists_labelAt_eq hl hu
      obtain ⟨j, rfl⟩ := exists_labelAt_eq hl hv
      obtain ⟨k, rfl⟩ := exists_labelAt_eq hl hw
      have hm : ∀ {a}, (labelAt a : ℕ) ∈ l → a ∈ memberNumbers (d := d) l := fun h =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      rw [hf, hf, hf, ← toAdd_mul, ← map_mul,
        of_mul_of (K := K) ⟨⟨i, hm hu⟩, l, hl, subset_rfl⟩ (hm hu) (hm hv) (hm hw)]
  have hs' := (List.mem_filter.1 hs).2
  refine ⟨s, hs, hs', MonoidHom.ext fun g => ?_⟩
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have hP : sheetValue hs' = P := PresentedGroup.ext fun q => by
      by_cases hq : ∃ t ∈ K.faces, q.1 ∈ t ∧ q.2 ∈ t
      · rw [show PresentedGroup.of q = PresentedGroup.of (q.1, q.2) from rfl, sheetValue_of hs' hq,
          hbit, hf, ofAdd_toAdd]
      · rw [show (PresentedGroup.of q : Presentation K) = 1 from PresentedGroup.one_of_mem
          (rels := edgeRels K) (.inl ⟨q.1, q.2, rfl, hq⟩), map_one, map_one]
    let γ' : Path (readPoint d x) (readPoint d x) := γ.map (readPoint d).continuous
    obtain ⟨c, hc⟩ : ∃ c, (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'))⁻¹ =
        c⁻¹ * toFundamentalGroup K (readPoint d x) ((edgeTransport K).toFun γ') * c := by
      obtain ⟨c, -, hc⟩ := exists_baseTransport_eq K (readPoint d x)
      exact ⟨c (readPoint d x), (baseTransport_loop K _ γ').symm.trans (hc γ')⟩
    have hback : χ' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) =
        χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
      refine congrArg χ ((FundamentalGroup.mapOfEq_apply _ _ _).trans ?_)
      exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => e.apply_symm_apply (γ t)))
    rw [sheetHom_mk]
    show sheetValue hs' ((edgeTransport K).toFun γ') = _
    rw [hP, ← hback]
    have h := congrArg χ' hc
    simp only [map_mul, map_inv] at h
    show χ' (toFundamentalGroup K _ _) = _
    generalize χ' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) = a,
      χ' (toFundamentalGroup K (readPoint d x) ((edgeTransport K).toFun γ')) = b,
      χ' c = r at h ⊢
    revert a b r
    decide

open scoped Classical in
/-- **Cocycles that agree on the loops of a set that holds the boundary have one class on the
boundary.** -/
theorem exists_class_of_eqOn {s₀ : List ℕ}
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d))
    (hs : isCocycleList d s = true) (hs₀ : isCocycleList d s₀ = true)
    {U : Set (tetrahedraSpace d)} {x : tetrahedraSpace d} (hU : IsPathConnected U) (hxU : x ∈ U)
    (hb : manifoldBoundary 3 (tetrahedraSpace d) ⊆ U)
    (h : ∀ γ : Path x x, (∀ t, γ t ∈ U) →
      (sheetTransport hs).toFun γ = (sheetTransport hs₀).toFun γ) :
    ∃ φ : (Fin (d.1 + 1) → ℝ) → ZMod 2,
      ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
        ∀ a ∈ t, ∀ b ∈ t, bitVector d s a b = bitVector d s₀ a b + φ a + φ b := by
  set K := spanComplex (memberSets d)
  have hsp : K.space = tetrahedraSpace d := space_spanComplex_members
  have hKX : IsPLManifoldSet 3 K.space := hsp ▸ isPLManifoldSet_tetrahedraSpace hM
  let e : K.space ≃ₜ tetrahedraSpace d := Homeomorph.setCongr hsp
  have hin : ∀ {t},
      t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3) →
      ∀ {z}, z ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) →
        ∃ hz : z ∈ tetrahedraSpace d, (⟨z, hz⟩ : tetrahedraSpace d) ∈ U := by
    intro t ht z hz
    have hzb := convexHull_subset_plBoundary finite_faces_spanComplex hKX ht hz
    refine ⟨hsp ▸ hzb.1, hb ?_⟩
    have := (mem_plBoundary_iff_mem_manifoldBoundary hKX ⟨z, hzb.1⟩).1 hzb
    exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff e.toOpenPartialHomeomorph
      (mem_univ (⟨z, hzb.1⟩ : K.space))).1 this
  let φ : (Fin (d.1 + 1) → ℝ) → ZMod 2 := fun z =>
    if hz : ∃ hz : z ∈ tetrahedraSpace d, (⟨z, hz⟩ : tetrahedraSpace d) ∈ U then
      Multiplicative.toAdd ((sheetTransport hs).toFun (hU.joinedIn x hxU _ hz.snd).somePath *
        (sheetTransport hs₀).toFun (hU.joinedIn x hxU _ hz.snd).somePath)
    else 0
  refine ⟨φ, fun t ht a ha b hb' => ?_⟩
  obtain ⟨t₀, ⟨-, q, ⟨l, hl, rfl⟩, htl⟩, rfl⟩ := ((mem_boundaryTriangles_topFaces _).1 ht).1
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hb'
  have hu' := subset_convexHull ℝ _ ha
  have hv' := subset_convexHull ℝ _ hb'
  obtain ⟨hu₁, hu₂⟩ := id (hin ht hu')
  obtain ⟨hv₁, hv₂⟩ := id (hin ht hv')
  let seg : Path (⟨unitVertex u, hu₁⟩ : tetrahedraSpace d) ⟨unitVertex v, hv₁⟩ :=
    { toFun := fun r => ⟨(1 - (r : ℝ)) • unitVertex u + (r : ℝ) • unitVertex v,
        (hin ht (convex_convexHull ℝ _ hu' hv' (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _))).1⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hsegU : ∀ r, seg r ∈ U := fun r =>
    (hin ht (convex_convexHull ℝ _ hu' hv' (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _))).2
  have htop : ∀ r, topLabel (seg r) ∈ t₀ := fun r => by
    by_contra hn
    have hz := convex_convexHull ℝ _ hu' hv' (sub_nonneg.2 r.2.2) r.2.1
      (sub_add_cancel (1 : ℝ) (r : ℝ))
    rw [convexHull_map_unitVertex] at hz
    exact (topLabel_pos (seg r)).ne' (hz.2 _ hn)
  have hval : ∀ {s' : List ℕ} (hs' : isCocycleList d s' = true),
      (sheetTransport hs').toFun seg =
        Multiplicative.ofAdd (bitFun (d.1 + 1) s' u v) := by
    intro s' hs'
    have hm : ∀ {w}, w ∈ t₀ → (w : ℕ) ∈ l := fun hw => (Finset.mem_filter.1 (htl hw)).2
    have hend : ∀ (w : Fin (d.1 + 1)) (hw : unitVertex w ∈ tetrahedraSpace d),
        topLabel ⟨unitVertex w, hw⟩ = w := fun w hw => by
      by_contra hne
      have := topLabel_pos ⟨unitVertex w, hw⟩
      change 0 < unitVertex w (topLabel ⟨unitVertex w, hw⟩) at this
      rw [unitVertex_apply, if_neg hne] at this
      exact lt_irrefl 0 this
    have hk := mul_sheetTransport hs' seg
      (fun r => bitFun (d.1 + 1) s' u (topLabel (seg r))) fun r => Eventually.of_forall fun r' =>
        (bitFun_add_of_mem hs' hl (hm hu) (hm (htop r)) (hm (htop r'))).symm
    have h0 : bitFun (d.1 + 1) s' u u = 0 := by
      simpa using bitFun_add_of_mem hs' hl (hm hu) (hm hu) (hm hu)
    simpa only [seg.source, seg.target, hend, h0, ofAdd_zero, one_mul] using hk
  have hloop := h (((hU.joinedIn x hxU _ hu₂).somePath.trans seg).trans
    (hU.joinedIn x hxU _ hv₂).somePath.symm) fun r => by
      have hr : ∀ r, ((hU.joinedIn x hxU _ hu₂).somePath.trans seg) r ∈ U := fun r => by
        rw [Path.trans_apply]
        split_ifs
        exacts [(hU.joinedIn x hxU _ hu₂).somePath_mem _, hsegU _]
      rw [Path.trans_apply]
      split_ifs
      exacts [hr _, (hU.joinedIn x hxU _ hv₂).somePath_mem _]
  simp only [(sheetTransport hs).map_trans, (sheetTransport hs₀).map_trans, sheetTransport_symm,
    hval] at hloop
  rw [bitVector_unitVertex, bitVector_unitVertex]
  simp only [φ, dif_pos (hin ht hu'), dif_pos (hin ht hv'), toAdd_mul]
  generalize (sheetTransport hs).toFun (hU.joinedIn x hxU _ hu₂).somePath = a₁,
    (sheetTransport hs).toFun (hU.joinedIn x hxU _ hv₂).somePath = a₂,
    (sheetTransport hs₀).toFun (hU.joinedIn x hxU _ hu₂).somePath = b₁,
    (sheetTransport hs₀).toFun (hU.joinedIn x hxU _ hv₂).somePath = b₂,
    bitFun (d.1 + 1) s u v = c₁, bitFun (d.1 + 1) s₀ u v = c₂ at hloop ⊢
  revert a₁ a₂ b₁ b₂ c₁ c₂
  decide

open scoped Classical in
/-- **A class on the boundary makes a homomorphism non-trivial**: one that agrees with the cocycle
of the class on the loops of a set that holds the boundary is not trivial. -/
theorem ne_one_of_class (hd : IsTetrahedronList d)
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d))
    {c : (Fin (d.1 + 1) → ℝ) → (Fin (d.1 + 1) → ℝ) → ZMod 2} {s₀ : List ℕ}
    (hs₀ : isCocycleList d s₀ = true)
    (hon : ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
      ∀ a ∈ t, ∀ b ∈ t, bitVector d s₀ a b = c a b)
    (hne : ¬ ∃ φ : (Fin (d.1 + 1) → ℝ) → ZMod 2,
      ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
        ∀ a ∈ t, ∀ b ∈ t, c a b = φ a + φ b)
    {U : Set (tetrahedraSpace d)} {x : tetrahedraSpace d} (hU : IsPathConnected U) (hxU : x ∈ U)
    (hb : manifoldBoundary 3 (tetrahedraSpace d) ⊆ U)
    {χ : FundamentalGroup (tetrahedraSpace d) x →* Multiplicative (ZMod 2)}
    (hagree : ∀ γ : Path x x, (∀ t, γ t ∈ U) →
      χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        (sheetTransport hs₀).toFun γ) : χ ≠ 1 := fun h1 => by
  obtain ⟨z, hz, hzbit⟩ := exists_bitVector_eq (c := 0) hd fun _ _ _ _ _ _ _ _ => add_zero 0
  have hz' := (List.mem_filter.1 hz).2
  have hzero : ∀ u v, bitFun (d.1 + 1) z u v = 0 := fun u v => by
    rw [← bitVector_unitVertex (c := d) (s := z)]
    exact hzbit _ (unitVertex_mem_unitVertices u) _ (unitVertex_mem_unitVertices v)
  obtain ⟨φ, hφ⟩ := exists_class_of_eqOn hM hz' hs₀ hU hxU hb fun γ hγ => by
    have h0 := mul_sheetTransport hz' γ (fun _ => 0) fun t =>
      Filter.Eventually.of_forall fun u => by rw [hzero, add_zero]
    rw [ofAdd_zero, one_mul] at h0
    rw [h0, ← hagree γ hγ, h1, MonoidHom.one_apply]
  refine hne ⟨φ, fun t ht a ha b hb => ?_⟩
  have htV := subset_unitVertices t ((mem_boundaryTriangles_topFaces _).1 ht).1
  have h := hφ t ht a ha b hb
  rw [hon t ht a ha b hb, hzbit a (htV ha) b (htV hb)] at h
  exact (by decide : ∀ p q r : ZMod 2, 0 = p + q + r → p = q + r) _ _ _ h

open scoped Classical in
/-- **The cover of a homomorphism**: a homomorphism that is not trivial has a connected listed
cover with its kernel as fundamental group; where it agrees with a listed cocycle on the loops of
a set that holds the boundary the cover has the class of this cocycle on the boundary. -/
theorem exists_cover_of_hom (hd : IsTetrahedronList d) [PathConnectedSpace (tetrahedraSpace d)]
    {x : tetrahedraSpace d}
    {χ : FundamentalGroup (tetrahedraSpace d) x →* Multiplicative (ZMod 2)} (hχ : χ ≠ 1) :
    ∃ s ∈ cocycleList d, PathConnectedSpace (tetrahedraSpace (coverList d s)) ∧
      (∀ y, ∃ F : FundamentalGroup (tetrahedraSpace (coverList d s)) y →*
          FundamentalGroup (tetrahedraSpace d) x, Function.Injective F ∧ F.range = χ.ker) ∧
      ∀ {s₀ : List ℕ} (hs₀ : isCocycleList d s₀ = true) {U : Set (tetrahedraSpace d)},
        IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d) → IsPathConnected U → x ∈ U →
        manifoldBoundary 3 (tetrahedraSpace d) ⊆ U →
        (∀ γ : Path x x, (∀ t, γ t ∈ U) →
          χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
            (sheetTransport hs₀).toFun γ) →
        ∃ φ : (Fin (d.1 + 1) → ℝ) → ZMod 2,
          ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
            ∀ a ∈ t, ∀ b ∈ t, bitVector d s a b = bitVector d s₀ a b + φ a + φ b := by
  obtain ⟨s, hs, hs', hhom⟩ := exists_sheetHom_eq hd χ
  obtain ⟨p, -, -, hinj, hrange, hconn⟩ := exists_cover_sheetHom hd hs'
  refine ⟨s, hs, hconn (x := x) (hhom.symm ▸ hχ), fun y => ?_,
    fun hs₀ U hM hU hxU hb h => exists_class_of_eqOn hM hs' hs₀ hU hxU hb fun γ hγ => by
      rw [← sheetHom_mk, hhom, h γ hγ]⟩
  let q := PathConnectedSpace.somePath (p y) x
  let eq := FundamentalGroup.fundamentalGroupMulEquivOfPath q
  refine ⟨eq.toMonoidHom.comp (FundamentalGroup.map p y), eq.injective.comp (hinj y), ?_⟩
  rw [MonoidHom.range_comp, hrange, ← hhom]
  ext g
  constructor
  · rintro ⟨g', hg', rfl⟩
    exact (sheetHom_mulEquivOfPath hs' q g').trans hg'
  · intro hg
    obtain ⟨g', rfl⟩ := eq.surjective g
    exact ⟨g', (sheetHom_mulEquivOfPath hs' q g').symm.trans hg, rfl⟩

end NormalSurfaces.Haken

end
