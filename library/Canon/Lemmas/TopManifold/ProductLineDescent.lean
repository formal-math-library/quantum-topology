/-
An orientation of the product of a surface with the line gives one of the surface.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Manifold.Orientation.SimplexClass
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# Descent of local classes from the product with the line

For a subset `A` of a space `F` and a subset `T` of `A × (-1, 1)` in `F × ℝ`, the prism over a
chain of `F` with boundary off `A`, between the heights `-1` and `1`, is a chain with boundary off
`T`.  This gives a map `H_2(F | A) → H_3(F × ℝ | T)` which commutes with the restrictions.  At a
point of a surface it sends a generator to a generator, since one tetrahedron of the prism over a
triangle contains the point and the other two miss it.  So a locally consistent family of
generators of `F × ℝ` descends to one of `F`.

## Main results

* `TopManifold.exists_isLocallyConsistent_of_prod_real`: the descent.
-/

open Set Metric Topology AlgebraicTopology CategoryTheory Simplicial Opposite Module

noncomputable section

namespace TopManifold.ProductLine

variable {F : Type} [TopologicalSpace F]

/-- The segment of heights `[-1, 1]` over every point. -/
def levels : C(unitInterval × F, F × ℝ) :=
  ⟨fun p => (p.2, 2 * (p.1 : ℝ) - 1), by fun_prop⟩

variable {A : Set F} {T : Set (F × ℝ)}

/-- The prism over a relative cycle of `A` is a relative cycle of `T`. -/
theorem boundary_prism_mem (hT : T ⊆ A ×ˢ Ioo (-1 : ℝ) 1) {z : singularChain F 2}
    (hz : singularChainBoundary F 2 z ∈ singularChainsIn F Aᶜ 1) :
    singularChainBoundary (F × ℝ) 3 (prismOperator levels 2 z) ∈
      singularChainsIn (F × ℝ) Tᶜ 2 := by
  rw [singularChainBoundary_prismOperator_succ]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
  · refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x hx => ?_) _
    have := (hT hx).2
    norm_num [homotopySlice, levels] at this
  · refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x hx => ?_) _
    have := (hT hx).2
    norm_num [homotopySlice, levels] at this
  · exact prismOperator_mem_singularChainsIn (S := Aᶜ) (T := Tᶜ) levels _
      (fun x hx t h => hx (hT h).1) hz

/-- The class of the prism over a class of `F` along `A`, along `T`. -/
def lineProd (A : Set F) (T : Set (F × ℝ)) (κ : homologyAlong ℤ A 2) : homologyAlong ℤ T 3 :=
  relChainClass Tᶜ 3 (prismOperator levels 2 (exists_relChainClass_eq Aᶜ 1 κ).choose)

/-- The class of the prism does not depend on the chain. -/
theorem lineProd_relChainClass (hT : T ⊆ A ×ˢ Ioo (-1 : ℝ) 1) {z : singularChain F 2}
    (hz : singularChainBoundary F 2 z ∈ singularChainsIn F Aᶜ 1) :
    lineProd A T (relChainClass Aᶜ 2 z) = relChainClass Tᶜ 3 (prismOperator levels 2 z) := by
  obtain ⟨hz', he⟩ := (exists_relChainClass_eq Aᶜ 1 (relChainClass Aᶜ 2 z)).choose_spec
  obtain ⟨w, u, hu, hw⟩ := homologousRel_of_relChainClass_eq hz' hz he
  refine relChainClass_eq_of_homologousRel (n := 3) (boundary_prism_mem hT hz')
    ⟨-prismOperator levels 3 w,
      -(singularChainPush 3 (homotopySlice levels 0) w) +
        singularChainPush 3 (homotopySlice levels 1) w + prismOperator levels 2 u, ?_, ?_⟩
  · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_)
      (prismOperator_mem_singularChainsIn (S := Aᶜ) (T := Tᶜ) levels _ (fun x hx t h => hx (hT h).1) hu)
    all_goals
      refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x hx => ?_) _
      have := (hT hx).2
      norm_num [homotopySlice, levels] at this
  · rw [map_neg, singularChainBoundary_prismOperator_succ, hw, map_sub, map_sub]
    abel

/-- Integer multiples go to multiples. -/
theorem lineProd_zsmul (hT : T ⊆ A ×ˢ Ioo (-1 : ℝ) 1) (m : ℤ) (κ : homologyAlong ℤ A 2) :
    lineProd A T (m • κ) = m • lineProd A T κ := by
  obtain ⟨z, hz, rfl⟩ := exists_relChainClass_eq Aᶜ 1 κ
  rw [← relChainClass_zsmul (n := 2) hz, lineProd_relChainClass hT, lineProd_relChainClass hT hz,
    map_zsmul, relChainClass_zsmul (n := 3) (boundary_prism_mem hT hz)]
  rw [map_zsmul]
  exact zsmul_mem hz m

/-- The map commutes with the restrictions. -/
theorem restrict_lineProd {A' : Set F} {T' : Set (F × ℝ)} (hA : A' ⊆ A) (hTT : T' ⊆ T)
    (hT : T ⊆ A ×ˢ Ioo (-1 : ℝ) 1) (hT' : T' ⊆ A' ×ˢ Ioo (-1 : ℝ) 1) (κ : homologyAlong ℤ A 2) :
    (homologyAlong.restrict ℤ hTT 3).hom (lineProd A T κ) =
      lineProd A' T' ((homologyAlong.restrict ℤ hA 2).hom κ) := by
  obtain ⟨z, hz, rfl⟩ := exists_relChainClass_eq Aᶜ 1 κ
  rw [lineProd_relChainClass hT hz,
    restrict_relChainClass (n := 3) hTT (boundary_prism_mem hT hz),
    restrict_relChainClass (n := 2) hA hz, lineProd_relChainClass hT']
  exact singularChainsIn_mono (compl_subset_compl.2 hA) _ hz

/-! ### At a point -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A chart makes the map at a point send a generator to a generator. -/
theorem exists_generator [T2Space F] {x : F} (e : OpenPartialHomeomorph F E2) (hx : x ∈ e.source)
    (he : e.target = univ) :
    ∃ κ : homologyAlong ℤ ({x} : Set F) 2,
      (Function.Bijective fun r : ℤ => r • κ) ∧
      Function.Bijective fun r : ℤ => r • lineProd {x} {(x, (0 : ℝ))} κ := by
  set q := e x
  let a : Fin 3 → E2 := ![q + !₂[-1, -1], q + !₂[1, 0], q + !₂[-1, 1]]
  have hg : ContinuousOn e.symm (univ : Set E2) := he ▸ e.continuousOn_symm
  have hinj : InjOn e.symm (univ : Set E2) := he ▸ e.symm.injOn
  have hopen : ∀ U ⊆ (univ : Set E2), IsOpen U → IsOpen (e.symm '' U) := fun U _ hU =>
    e.symm.isOpen_image_of_subset_source hU (by rw [e.symm_source, he]; exact subset_univ U)
  have li : LinearIndependent ℝ fun i : Fin 2 => a i.succ - a 0 := by
    rw [Fintype.linearIndependent_iff]
    intro g hgs
    have h0 := congrArg (fun v : E2 => v 0) hgs
    have h1 := congrArg (fun v : E2 => v 1) hgs
    simp [a, Fin.sum_univ_two] at h0 h1
    intro i
    fin_cases i <;> simp <;> linarith
  let w : Basis (Fin 2) ℝ E2 := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have hw : ∀ i, w i = a i.succ - a 0 := fun i => by simp [w]
  let t₂ : stdSimplex ℝ (Fin 3) := ⟨![1 / 4, 1 / 2, 1 / 4],
    fun i => by fin_cases i <;> norm_num, by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val]
      norm_num⟩
  have ht₂ : ∀ k, 0 < t₂ k := fun k => by
    change (0 : ℝ) < ![1 / 4, 1 / 2, 1 / 4] k
    fin_cases k <;> norm_num
  have haq : SingularSimplex.affine a t₂ = q := by
    rw [SingularSimplex.affine_apply, Fin.sum_univ_three]
    have e0 : t₂ 0 = 1 / 4 := rfl
    have e1 : t₂ 1 = 1 / 2 := rfl
    have e2 : t₂ 2 = 1 / 4 := rfl
    rw [e0, e1, e2]
    ext i
    fin_cases i <;> simp [a] <;> ring
  have hxq : e.symm q = x := e.left_inv hx
  have ha : ∀ t : stdSimplex ℝ (Fin 3), SingularSimplex.affine a t ∈ (univ : Set E2) :=
    fun _ => mem_univ _
  set κ := relChainClass ({x}ᶜ : Set F) 2 (Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ))
    with hκdef
  have hz : singularChainBoundary F 2 (Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ)) ∈
      singularChainsIn F ({x} : Set F)ᶜ 1 :=
    singularChainBoundary_single_affineSimplexOn_mem_compl hinj a ha w hw 1
      (singleton_subset_iff.2 ⟨q, ⟨t₂, ht₂, haq⟩, hxq⟩)
  obtain ⟨k, hk, hkc⟩ := exists_hasSimplexClass (hg := hg) (finrank_euclideanSpace_fin (n := 2))
    two_ne_zero isOpen_univ hinj hopen (mem_univ q) w.orientation
  obtain ⟨g₀, hg₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e hx
    (finrank_euclideanSpace_fin (n := 2))
  refine ⟨κ, ?_, ?_⟩
  · suffices h : Submodule.span ℤ {κ} = ⊤ by
      convert (span_singleton_eq_top_iff_bijective_smul hg₀ _).1 h using 2 with r
      exact (int_smul_eq_zsmul _ r κ).symm
    suffices h : ∀ y, e.symm q = y → Submodule.span ℤ {relChainClass ({y}ᶜ : Set F) 2
        (Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ))} = ⊤ from h x hxq
    rintro y rfl
    rw [hkc.relChainClass_eq isOpen_univ hinj a ha t₂ ht₂ (congrArg e.symm haq) w hw rfl]
    exact hk
  -- the three tetrahedra of the prism, read in the chart of the product
  let G : E2 × ℝ → F × ℝ := fun p => (e.symm p.1, p.2)
  have hG : ContinuousOn G (univ : Set (E2 × ℝ)) :=
    ((hg.comp continuousOn_fst (mapsTo_univ _ _)).prodMk continuousOn_snd)
  let b : Fin 3 → Fin 4 → E2 × ℝ := fun i k =>
    (a (i.predAbove k), if i.castSucc < k then 1 else -1)
  have hb : ∀ (i : Fin 3) (t : stdSimplex ℝ (Fin 4)),
      SingularSimplex.affine (b i) t ∈ (univ : Set (E2 × ℝ)) := fun _ _ => mem_univ _
  have hπ : ∀ i, prismSimplex levels (affineSimplexOn hg a ha) i =
      affineSimplexOn hG (b i) (hb i) := fun i => by
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
    change ((SingularSimplex.toMap (affineSimplexOn hg a ha)) (stdSimplex.map i.predAbove t),
      2 * (∑ k ∈ Finset.univ.filter fun k => i.castSucc < k, t k) - 1) = _
    rw [affineSimplexOn, SingularSimplex.toMap_ofMap]
    refine Prod.ext (congrArg e.symm ?_) ?_
    · rw [SingularSimplex.affine_map, SingularSimplex.affine_apply, SingularSimplex.affine_apply,
        Prod.fst_sum]
      rfl
    · change _ = (SingularSimplex.affine (b i) t).2
      rw [SingularSimplex.affine_apply, Prod.snd_sum]
      have hs : ∑ k, t k = 1 := stdSimplex.sum_eq_one t
      simp only [b, Prod.smul_snd, smul_eq_mul, mul_ite, mul_one, mul_neg]
      rw [Finset.sum_filter, Finset.mul_sum]
      conv_lhs => rw [← hs]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
  have hGinj : InjOn G (univ : Set (E2 × ℝ)) := fun p _ p' _ h =>
    Prod.ext (hinj (mem_univ _) (mem_univ _) (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  have hGopen : ∀ U ⊆ (univ : Set (E2 × ℝ)), IsOpen U → IsOpen (G '' U) := fun U _ hU => by
    have hemb : IsOpenMap e.symm := fun V hV => hopen V (subset_univ V) hV
    exact (hemb.prodMap IsOpenMap.id) U hU
  have hGq : G (q, 0) = (x, 0) := Prod.ext hxq rfl
  -- the middle tetrahedron
  let t₃ : stdSimplex ℝ (Fin 4) := ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩
  have ht₃ : ∀ k, 0 < t₃ k := fun k => show (0 : ℝ) < 1 / 4 by norm_num
  have eb₀ : b 0 = ![(a 0, -1), (a 0, 1), (a 1, 1), (a 2, 1)] := by
    funext k; fin_cases k <;> rfl
  have eb₁ : b 1 = ![(a 0, -1), (a 1, -1), (a 1, 1), (a 2, 1)] := by
    funext k; fin_cases k <;> rfl
  have eb₂ : b 2 = ![(a 0, -1), (a 1, -1), (a 2, -1), (a 2, 1)] := by
    funext k; fin_cases k <;> rfl
  have hbq : SingularSimplex.affine (b 1) t₃ = (q, 0) := by
    rw [SingularSimplex.affine_apply, Fin.sum_univ_four]
    have e : ∀ k, t₃ k = 1 / 4 := fun k => rfl
    rw [e, e, e, e]
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [eb₁, a] <;> ring
    · simp [eb₁]
  have lb : LinearIndependent ℝ fun i : Fin 3 => b 1 i.succ - b 1 0 := by
    rw [Fintype.linearIndependent_iff]
    intro g hgs
    have h0 := congrArg (fun v : E2 × ℝ => v.1 0) hgs
    have h1 := congrArg (fun v : E2 × ℝ => v.1 1) hgs
    have h2 := congrArg (fun v : E2 × ℝ => v.2) hgs
    simp [eb₁, a, Fin.sum_univ_three] at h0 h1 h2
    intro i
    fin_cases i <;> simp <;> linarith
  have h3 : finrank ℝ (E2 × ℝ) = 3 := by simp
  let w₃ : Basis (Fin 3) ℝ (E2 × ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank lb (by simp)
  have hw₃ : ∀ i, w₃ i = b 1 i.succ - b 1 0 := fun i => by simp [w₃]
  -- the other two tetrahedra miss the point
  have houter : ∀ i : Fin 3, i ≠ 1 → ∀ t : stdSimplex ℝ (Fin 4),
      SingularSimplex.affine (b i) t ≠ (q, 0) := by
    intro i hi t h
    rw [SingularSimplex.affine_apply, Fin.sum_univ_four] at h
    have hs : t 0 + t 1 + t 2 + t 3 = 1 := by
      rw [← Fin.sum_univ_four]
      exact stdSimplex.sum_eq_one t
    have := stdSimplex.zero_le t 0
    have := stdSimplex.zero_le t 1
    have := stdSimplex.zero_le t 2
    have := stdSimplex.zero_le t 3
    have h0 := congrArg (fun v : E2 × ℝ => v.1 0) h
    have h1 := congrArg (fun v : E2 × ℝ => v.1 1) h
    have h2 := congrArg (fun v : E2 × ℝ => v.2) h
    obtain rfl | rfl : i = 0 ∨ i = 2 := by omega
    · simp [eb₀, a] at h0 h1 h2
      have : -t 0 - t 1 + t 2 - t 3 = 0 := by linear_combination h0 - q 0 * hs
      have : -t 0 - t 1 + t 3 = 0 := by linear_combination h1 - q 1 * hs
      linarith
    · simp [eb₂, a] at h0 h1 h2
      have : -t 0 + t 1 - t 2 - t 3 = 0 := by linear_combination h0 - q 0 * hs
      have : -t 0 + t 2 + t 3 = 0 := by linear_combination h1 - q 1 * hs
      linarith
  obtain ⟨k₃, hk₃, hk₃c⟩ := exists_hasSimplexClass (hg := hG) h3 three_ne_zero isOpen_univ hGinj
    hGopen (mem_univ (q, (0 : ℝ))) w₃.orientation
  have hmid : singularChainBoundary (F × ℝ) 3 (Finsupp.single (affineSimplexOn hG (b 1) (hb 1))
      (1 : ℤ)) ∈ singularChainsIn (F × ℝ) ({(x, (0 : ℝ))} : Set (F × ℝ))ᶜ 2 :=
    singularChainBoundary_single_affineSimplexOn_mem_compl hGinj (b 1) (hb 1) w₃ hw₃ 1
      (singleton_subset_iff.2 ⟨(q, 0), ⟨t₃, ht₃, hbq⟩, hGq⟩)
  have hT : ({(x, (0 : ℝ))} : Set (F × ℝ)) ⊆ {x} ×ˢ Ioo (-1 : ℝ) 1 :=
    singleton_subset_iff.2 ⟨rfl, by norm_num⟩
  have hclass : lineProd {x} {(x, (0 : ℝ))} κ = (-1 : ℤ) • relChainClass {(x, (0 : ℝ))}ᶜ 3
      (Finsupp.single (affineSimplexOn hG (b 1) (hb 1)) (1 : ℤ)) := by
    rw [hκdef, lineProd_relChainClass hT hz, ← relChainClass_zsmul (n := 3) hmid]
    symm
    refine relChainClass_eq_of_homologousRel (n := 3) (by
      rw [map_zsmul]
      exact zsmul_mem hmid _)
      ⟨0, Finsupp.single (affineSimplexOn hG (b 0) (hb 0)) 1 +
        Finsupp.single (affineSimplexOn hG (b 2) (hb 2)) 1, ?_, ?_⟩
    · suffices key : ∀ i : Fin 3, i ≠ 1 →
          Finsupp.single (affineSimplexOn hG (b i) (hb i)) (1 : ℤ) ∈
            singularChainsIn (F × ℝ) ({(x, (0 : ℝ))} : Set (F × ℝ))ᶜ 3 from
        Submodule.add_mem _ (key 0 (by decide)) (key 2 (by decide))
      intro i hi
      refine single_mem_singularChainsIn_of_forall_mem _ (fun t h => ?_) _
      rw [affineSimplexOn, SingularSimplex.toMap_ofMap] at h
      refine houter i hi t (hGinj (mem_univ _) (mem_univ _) ?_)
      exact (h : G _ = (x, 0)).trans hGq.symm
    · rw [map_zero, prismOperator_single, one_smul, Fin.sum_univ_three, hπ, hπ, hπ]
      simp
      abel
  rw [hclass]
  let P : OpenPartialHomeomorph (F × ℝ) (E2 × ℝ) := e.prod (OpenPartialHomeomorph.refl ℝ)
  obtain ⟨g₁, hg₁⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ P
    (show (x, (0 : ℝ)) ∈ P.source by simp [P, hx]) h3
  suffices hs : Submodule.span ℤ {(-1 : ℤ) • relChainClass ({(x, (0 : ℝ))}ᶜ : Set (F × ℝ)) 3
      (Finsupp.single (affineSimplexOn hG (b 1) (hb 1)) (1 : ℤ))} = ⊤ by
    convert (span_singleton_eq_top_iff_bijective_smul hg₁ _).1 hs using 2 with r
    exact (int_smul_eq_zsmul _ r _).symm
  have hsp : Submodule.span ℤ {relChainClass ({(x, (0 : ℝ))}ᶜ : Set (F × ℝ)) 3
      (Finsupp.single (affineSimplexOn hG (b 1) (hb 1)) (1 : ℤ))} = ⊤ := by
    suffices h : ∀ p, G (q, 0) = p → Submodule.span ℤ {relChainClass ({p}ᶜ : Set (F × ℝ)) 3
        (Finsupp.single (affineSimplexOn hG (b 1) (hb 1)) (1 : ℤ))} = ⊤ from h _ hGq
    rintro p rfl
    rw [hk₃c.relChainClass_eq isOpen_univ hGinj (b 1) (hb 1) t₃ ht₃ (congrArg G hbq) w₃ hw₃ rfl]
    exact hk₃
  rw [neg_one_zsmul, ← Set.neg_singleton, Submodule.span_neg]
  exact hsp

/-- The map at a point is bijective. -/
theorem bijective_lineProd [T2Space F] {x : F} (e : OpenPartialHomeomorph F E2)
    (hx : x ∈ e.source) : Function.Bijective (lineProd {x} {(x, (0 : ℝ))}) := by
  obtain ⟨e', hx', he'⟩ := exists_chart_target_eq_univ e hx
  obtain ⟨κ, hκ, hP⟩ := exists_generator e' hx' he'
  have hT : ({(x, (0 : ℝ))} : Set (F × ℝ)) ⊆ {x} ×ˢ Ioo (-1 : ℝ) 1 :=
    singleton_subset_iff.2 ⟨rfl, by norm_num⟩
  refine ⟨fun α β h => ?_, fun γ => ?_⟩
  · obtain ⟨m, rfl⟩ := hκ.2 α
    obtain ⟨n, rfl⟩ := hκ.2 β
    rw [lineProd_zsmul hT, lineProd_zsmul hT] at h
    simp only [show m = n from hP.1 h]
  · obtain ⟨m, hm⟩ := hP.2 γ
    exact ⟨m • κ, (lineProd_zsmul hT m κ).trans hm⟩

end TopManifold.ProductLine

namespace TopManifold

open ProductLine

/-- A surface whose product with the line has a locally consistent family of generators of the
local homology has one. -/
theorem exists_isLocallyConsistent_of_prod_real {F : Type} [TopologicalSpace F] [T2Space F]
    (hchart : ∀ x : F, ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), x ∈ e.source)
    {μ : ∀ p : F × ℝ, homologyAlong ℤ ({p} : Set (F × ℝ)) 3}
    (hgen : ∀ p, Submodule.span ℤ {μ p} = ⊤) (hμ : IsLocallyConsistent ℤ 3 μ) :
    ∃ ν : ∀ x : F, homologyAlong ℤ ({x} : Set F) 2,
      (∀ x, Submodule.span ℤ {ν x} = ⊤) ∧ IsLocallyConsistent ℤ 2 ν := by
  choose e he using hchart
  choose ν hν using fun x => (bijective_lineProd (e x) (he x)).2 (μ (x, 0))
  have hT : ∀ y : F, ({(y, (0 : ℝ))} : Set (F × ℝ)) ⊆ {y} ×ˢ Ioo (-1 : ℝ) 1 := fun y =>
    singleton_subset_iff.2 ⟨rfl, by norm_num⟩
  refine ⟨ν, fun x => eq_top_iff.2 fun α _ => ?_, fun x => ?_⟩
  · obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1
      (show lineProd {x} {(x, (0 : ℝ))} α ∈ Submodule.span ℤ {μ (x, 0)} from
        hgen (x, 0) ▸ Submodule.mem_top)
    refine Submodule.mem_span_singleton.2 ⟨m, (bijective_lineProd (e x) (he x)).1 ?_⟩
    refine (congrArg _ (int_smul_eq_zsmul _ m (ν x))).trans ?_
    rw [lineProd_zsmul (hT x), hν, ← hm]
    exact (int_smul_eq_zsmul _ m _).symm
  obtain ⟨c, hxc, hc⟩ := exists_chart_target_eq_univ (e x) (he x)
  obtain ⟨W, hW, hxW, z, hz⟩ := hμ (x, 0)
  let P : OpenPartialHomeomorph (F × ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    c.prod (OpenPartialHomeomorph.refl ℝ)
  have hPt : P.target = univ := by simp [P, hc]
  have hPW : IsOpen (P.symm ⁻¹' W) := by
    have h := hW.preimage (f := P.symm) (by
      rw [← continuousOn_univ, ← hPt]
      exact P.continuousOn_symm)
    exact h
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hPW.mem_nhds (show ((c x, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ P.symm ⁻¹' W by
      simpa [P, c.left_inv hxc] using hxW))
  set s := min r (1 / 2) with hs
  have hs0 : 0 < s := lt_min hr (by norm_num)
  set A := c.symm '' ball (c x) s with hA
  set T := P.symm '' ball ((c x, (0 : ℝ))) s with hTdef
  have hTA : T ⊆ A ×ˢ Ioo (-1 : ℝ) 1 := by
    rintro _ ⟨⟨v, h⟩, hv, rfl⟩
    rw [← ball_prod_same, mem_prod, mem_ball, mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
    have := min_le_right r (1 / 2)
    exact ⟨⟨v, mem_ball.2 hv.1, rfl⟩, abs_lt.1 (show |h| < 1 by linarith [hv.2, hs.le])⟩
  have hTW : T ⊆ W := by
    rintro _ ⟨v, hv, rfl⟩
    exact hball (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hv))
  have hmemT : ∀ y ∈ A, (y, (0 : ℝ)) ∈ T := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨(v, 0), ?_, rfl⟩
    rw [← ball_prod_same]
    exact ⟨hv, mem_ball_self hs0⟩
  have hxA : x ∈ A := ⟨c x, mem_ball_self hs0, c.left_inv hxc⟩
  have hA0 : IsOpen A :=
    c.isOpen_image_symm_of_subset_target isOpen_ball (hc ▸ subset_univ _)
  have hisoA : ∀ y (hy : y ∈ A), Function.Bijective
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 2).hom := fun y hy =>
    have := homologyAlong.isIso_restrict_singleton_of_mem_symm_image ℤ c
      (isCompact_closedBall (c x) s) (hc ▸ subset_univ _) (convex_ball (c x) s)
      ball_subset_closedBall hy 2
    ConcreteCategory.bijective_of_isIso _
  have hisoT : Function.Injective
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 (hmemT x hxA)) 3).hom :=
    have := homologyAlong.isIso_restrict_singleton_of_mem_symm_image ℤ P
      (isCompact_closedBall ((c x, (0 : ℝ))) s) (hPt ▸ subset_univ _) (convex_ball _ s)
      ball_subset_closedBall (hmemT x hxA) 3
    (ConcreteCategory.bijective_of_isIso _).1
  obtain ⟨α, hα⟩ := (hisoA x hxA).2 (ν x)
  have hcomm : ∀ y (hy : y ∈ A),
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 (hmemT y hy)) 3).hom (lineProd A T α) =
        lineProd {y} {(y, (0 : ℝ))}
          ((homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 2).hom α) := fun y hy =>
    restrict_lineProd (singleton_subset_iff.2 hy) (singleton_subset_iff.2 (hmemT y hy)) hTA
      (hT y) α
  have heq : lineProd A T α = (homologyAlong.restrict ℤ hTW 3).hom z := hisoT (by
    rw [hcomm x hxA, hα, hν, homologyAlong.restrict_restrict, hz _ (hTW (hmemT x hxA))])
  refine ⟨A, hA0, hxA, α, fun y hy => (bijective_lineProd (e y) (he y)).1 ?_⟩
  rw [hν, ← hcomm y hy, heq, homologyAlong.restrict_restrict, hz _ (hTW (hmemT y hy))]

end TopManifold
