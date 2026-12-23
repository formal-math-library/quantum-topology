/-
Homeomorphisms of surfaces, compact or not, are isotopic to diffeomorphisms.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceSmoothing
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Topology.Isotopy

/-!
# Homeomorphisms of open surfaces are isotopic to diffeomorphisms

A homeomorphism of smooth surfaces that are countable unions of compact sets is isotopic to a
diffeomorphism.  It is made smooth on compact sets, each time by a motion with support near the
compact set, and the surface is covered by two sequences of compact sets that are far apart.

## Main results

* `Surface.exists_isotopicB_isLocalDiffeomorph`.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- A motion of a space with support in `U`: a continuous family of bijections that starts at the
identity and fixes the points outside `U`. -/
structure IsMotionIn {X : Type*} [TopologicalSpace X] (U : Set X) (T : I → X → X) : Prop where
  continuous : Continuous fun p : I × X => T p.1 p.2
  bijective : ∀ s, Bijective (T s)
  zero : ∀ x, T 0 x = x
  off : ∀ s, ∀ x ∉ U, T s x = x

namespace IsMotionIn

variable {X : Type*} [TopologicalSpace X] {U V : Set X} {T T' : I → X → X}

/-- Motions compose. -/
theorem comp (h : IsMotionIn U T) (h' : IsMotionIn U T') :
    IsMotionIn U fun s x => T s (T' s x) where
  continuous := h.continuous.comp (continuous_fst.prodMk h'.continuous)
  bijective s := (h.bijective s).comp (h'.bijective s)
  zero x := by rw [h'.zero, h.zero]
  off s x hx := by rw [h'.off s x hx, h.off s x hx]

/-- A motion with support in a set has it in every larger set. -/
theorem mono (h : IsMotionIn U T) (hUV : U ⊆ V) : IsMotionIn V T :=
  { h with off := fun s x hx => h.off s x fun hx' => hx (hUV hx') }

/-- A motion keeps its support. -/
theorem apply_mem (h : IsMotionIn U T) (s : I) {x : X} (hx : x ∈ U) : T s x ∈ U := by
  by_contra hn
  exact hn (by rwa [(h.bijective s).1 (h.off s _ hn)])

open scoped Classical in
/-- Motions in disjoint open sets, finitely many of which meet a small set, form one motion. -/
theorem exists_iUnion {U : ℕ → Set X} {T : ℕ → I → X → X} (h : ∀ n, IsMotionIn (U n) (T n))
    (hU : ∀ n, IsOpen (U n)) (hd : Pairwise (Disjoint on U)) (hf : LocallyFinite U) :
    ∃ T' : I → X → X, IsMotionIn (⋃ n, U n) T' ∧ ∀ n s, EqOn (T' s) (T n s) (U n) := by
  let T' : I → X → X := fun s x => if hx : ∃ n, x ∈ U n then T hx.choose s x else x
  have hT' : ∀ n s, EqOn (T' s) (T n s) (U n) := fun n s x hx => by
    have hx' : ∃ n, x ∈ U n := ⟨n, hx⟩
    have hn : hx'.choose = n := by
      by_contra hn
      exact disjoint_left.1 (hd hn) hx'.choose_spec hx
    simp only [T', dif_pos hx', hn]
  have hoff : ∀ s, ∀ x ∉ ⋃ n, U n, T' s x = x := fun s x hx =>
    dif_neg fun h => hx (mem_iUnion.2 h)
  refine ⟨T', ⟨?_, fun s => ⟨fun x y hxy => ?_, fun y => ?_⟩, fun x => ?_, hoff⟩, hT'⟩
  · -- continuity on a locally finite cover by closed sets
    let F : Option ℕ → Set X := fun o => o.elim (⋃ n, U n)ᶜ fun n => closure (U n)
    have hF : LocallyFinite fun o => (univ : Set I) ×ˢ F o := fun p => by
      obtain ⟨W, hW, hWf⟩ := hf.closure p.2
      refine ⟨univ ×ˢ W, prod_mem_nhds Filter.univ_mem hW, ((hWf.image some).insert none).subset ?_⟩
      rintro (_ | n) ⟨q, hq, hq'⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨n, ⟨q.2, hq.2, hq'.2⟩, rfl⟩
    refine hF.continuous (eq_univ_of_forall fun p => ?_) (fun o => isClosed_univ.prod ?_)
      fun o => ?_
    · by_cases hp : ∃ n, p.2 ∈ U n
      · exact mem_iUnion.2 ⟨some hp.choose, trivial, subset_closure hp.choose_spec⟩
      · exact mem_iUnion.2 ⟨none, trivial, fun h => hp (mem_iUnion.1 h)⟩
    · cases o with
      | none => exact (isOpen_iUnion hU).isClosed_compl
      | some n => exact isClosed_closure
    · cases o with
      | none => exact continuousOn_snd.congr fun p hp => hoff p.1 p.2 hp.2
      | some n =>
        refine (h n).continuous.continuousOn.congr fun p hp => ?_
        by_cases hn : p.2 ∈ U n
        · exact hT' n p.1 hn
        · refine (hoff p.1 p.2 fun hm => ?_).trans ((h n).off p.1 p.2 hn).symm
          obtain ⟨m, hm⟩ := mem_iUnion.1 hm
          obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hp.2 (U m) (hU m) hm
          exact disjoint_left.1 (hd fun hmn : m = n => hn (hmn ▸ hm)) hy hy'
  · by_cases hx : ∃ n, x ∈ U n
    · obtain ⟨n, hx⟩ := hx
      by_cases hy : ∃ m, y ∈ U m
      · obtain ⟨m, hy⟩ := hy
        rw [hT' n s hx, hT' m s hy] at hxy
        have hmn : n = m := by
          by_contra hmn
          exact disjoint_left.1 (hd hmn) ((h n).apply_mem s hx) (hxy ▸ (h m).apply_mem s hy)
        subst hmn
        exact ((h n).bijective s).1 hxy
      · rw [hT' n s hx, hoff s y fun h => hy (mem_iUnion.1 h)] at hxy
        exact absurd ⟨n, hxy ▸ (h n).apply_mem s hx⟩ hy
    · rw [hoff s x fun h => hx (mem_iUnion.1 h)] at hxy
      by_cases hy : ∃ m, y ∈ U m
      · obtain ⟨m, hy⟩ := hy
        rw [hT' m s hy] at hxy
        exact absurd ⟨m, hxy ▸ (h m).apply_mem s hy⟩ hx
      · rwa [hoff s y fun h => hy (mem_iUnion.1 h)] at hxy
  · by_cases hy : ∃ m, y ∈ U m
    · obtain ⟨m, hy⟩ := hy
      obtain ⟨x, hx⟩ := ((h m).bijective s).2 y
      have hxm : x ∈ U m := by
        by_contra hn
        exact hn (((h m).off s x hn).symm.trans hx ▸ hy)
      exact ⟨x, (hT' m s hxm).trans hx⟩
    · exact ⟨y, hoff s y fun h => hy (mem_iUnion.1 h)⟩
  · by_cases hx : ∃ n, x ∈ U n
    · exact (hT' _ 0 hx.choose_spec).trans ((h _).zero x)
    · exact hoff 0 x fun h => hx (mem_iUnion.1 h)

end IsMotionIn

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']

/-- A continuous bijection of surfaces is a homeomorphism. -/
theorem isHomeomorph_of_bijective {f : S → S'} (hf : Continuous f) (hb : Bijective f) :
    IsHomeomorph f where
  continuous := hf
  isOpenMap := Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id injective_id
    (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩)
    (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩) hf hb.1
  bijective := hb

variable [T2Space S] [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) ∞ S']

/-- **Smoothing on a compact set.**  A homeomorphism of surfaces that is a local diffeomorphism at
the points of a closed set `K` becomes one also at the points of a compact set `C` after a motion
with support in a given neighbourhood of `C`. -/
theorem exists_isMotionIn_isLocalDiffeomorphAt (b : S ≃ₜ S') {K C U : Set S} (hK : IsClosed K)
    (hb : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b x) (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) :
    ∃ T, IsMotionIn U T ∧ ∀ x ∈ K ∪ C, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (b ∘ T 1) x := by
  classical
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡 2)
  -- a small compact piece about each point, inside charts
  have hpiece : ∀ x : C, ∃ (c : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) S ℂ ∞)
      (c' : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) S' ℂ ∞) (D B : Set S), c.source ⊆ U ∧ IsCompact D ∧
      D ⊆ c.source ∧ MapsTo b D c'.source ∧ IsCompact B ∧ B ⊆ interior D ∧ B ∈ 𝓝 (x : S) := by
    intro x
    obtain ⟨Φ, hΦ⟩ := Port.exists_complexChart (x : S)
    let e := Φ.toOpenPartialHomeomorph.restrOpen U hU
    let c : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) S ℂ ∞ :=
      { toPartialEquiv := e.toPartialEquiv
        open_source := e.open_source
        open_target := e.open_target
        contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
        contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }
    obtain ⟨c', hc'⟩ := Port.exists_complexChart (b x)
    obtain ⟨D, hD, hDs, hDc⟩ := local_compact_nhds ((c.open_source.inter
      (c'.open_source.preimage b.continuous)).mem_nhds ⟨⟨hΦ, hCU x.2⟩, hc'⟩)
    obtain ⟨B, hB, hBs, hBc⟩ := local_compact_nhds (interior_mem_nhds.2 hD)
    exact ⟨c, c', D, B, inter_subset_right, hDc, fun y hy => (hDs hy).1, fun y hy => (hDs hy).2,
      hBc, hBs, hB⟩
  choose c c' D B hcU hD hDc hDc' hB hBD hBx using hpiece
  obtain ⟨t, ht⟩ := hC.elim_nhds_subcover' (fun x hx => B ⟨x, hx⟩) fun x hx => hBx ⟨x, hx⟩
  -- one piece after the other, all of them staying inside their charts
  suffices h : ∀ s : Finset C, s ⊆ t → ∃ T, IsMotionIn U T ∧
      (∀ i ∈ t, MapsTo (b ∘ T 1) (D i) (c' i).source) ∧
      ∀ x ∈ K ∪ ⋃ i ∈ s, B i, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (b ∘ T 1) x by
    obtain ⟨T, hT, -, hTb⟩ := h t subset_rfl
    exact ⟨T, hT, fun x hx => hTb x (hx.imp id fun h => ht h)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨fun _ x => x, ⟨continuous_snd, fun _ => bijective_id, fun _ => rfl,
      fun _ _ _ => rfl⟩, fun i _ => hDc' i, fun x hx => hb x (by simpa using hx)⟩
  | insert j s _ ih =>
    intro hs
    obtain ⟨T, hT, hTD, hTb⟩ := ih ((Finset.subset_insert j s).trans hs)
    have hT1 : IsHomeomorph (b ∘ T 1) := isHomeomorph_of_bijective (b.continuous.comp
      (hT.continuous.comp (Continuous.prodMk_right 1))) (b.bijective.comp (hT.bijective 1))
    obtain ⟨T', hT'c, hT'b, hT'0, hT'U, hT'D, hT'd⟩ := Port.exists_smoothing_step t hD
      (fun i => (c' i).open_source) (hT1.homeomorph _) (fun i hi => (hTD i hi).image_subset)
      (hK.union (s.isCompact_biUnion fun i _ => hB i).isClosed) hTb (c j) (c' j) (hD j) (hDc j)
      (hTD j (hs (Finset.mem_insert_self j s))).image_subset (hB j) (hBD j)
    refine ⟨_, hT.comp ⟨hT'c, hT'b, hT'0, fun r x hx => hT'U r x fun h => hx (hcU j h)⟩,
      hT'D, fun x hx => hT'd x ?_⟩
    rwa [Finset.set_biUnion_insert, union_comm (B j), ← union_assoc] at hx

/-- **Smoothing on scattered compact sets.**  A homeomorphism of surfaces that is a local
diffeomorphism at the points of a closed set becomes one also at the points of compact sets `C n`
with disjoint neighbourhoods, finitely many of which meet a small set, after a motion. -/
theorem exists_isMotionIn_iUnion (b : S ≃ₜ S') {K : Set S} (hK : IsClosed K)
    (hb : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b x) {C V : ℕ → Set S}
    (hC : ∀ n, IsCompact (C n)) (hV : ∀ n, IsOpen (V n)) (hCV : ∀ n, C n ⊆ V n)
    (hd : Pairwise (Disjoint on V)) (hf : LocallyFinite V) :
    ∃ T, IsMotionIn univ T ∧
      ∀ x ∈ K ∪ ⋃ n, C n, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (b ∘ T 1) x := by
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡 2)
  choose U hU hCU hUV _ using fun n => exists_open_between_and_isCompact_closure (hC n) (hV n)
    (hCV n)
  choose T hT hTb using fun n =>
    exists_isMotionIn_isLocalDiffeomorphAt b hK hb (hC n) (hU n) (hCU n)
  obtain ⟨T', hT', hT'T⟩ := IsMotionIn.exists_iUnion (fun n => (hT n).mono
    (subset_closure.trans (hUV n))) hV hd hf
  refine ⟨T', hT'.mono (subset_univ _), fun x hx => ?_⟩
  by_cases hxV : ∃ n, x ∈ V n
  · obtain ⟨n, hn⟩ := hxV
    refine (hTb n x (hx.imp id fun h => ?_)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hV n).mem_nhds hn) fun y hy => congrArg b (hT'T n 1 hy))
    obtain ⟨m, hm⟩ := mem_iUnion.1 h
    by_contra hxn
    exact disjoint_left.1 (hd fun hmn : m = n => hxn (hmn ▸ hm)) (hCV m hm) hn
  · have hxK : x ∈ K := hx.resolve_right fun h =>
      hxV ((mem_iUnion.1 h).imp fun n hn => hCV n hn)
    have hc : IsClosed (⋃ n, closure (U n)) :=
      (hf.subset hUV).isClosed_iUnion fun _ => isClosed_closure
    refine (hb x hxK).congr_of_eventuallyEq (Filter.eventually_of_mem (hc.isOpen_compl.mem_nhds
      fun h => hxV ((mem_iUnion.1 h).imp fun n hn => hUV n hn)) fun y hy => congrArg b ?_)
    by_cases hyV : ∃ n, y ∈ V n
    · obtain ⟨n, hn⟩ := hyV
      exact (hT'T n 1 hn).trans ((hT n).off 1 y fun h => hy (mem_iUnion.2 ⟨n, subset_closure h⟩))
    · exact hT'.off 1 y fun h => hyV (mem_iUnion.1 h)

/-- **Homeomorphisms of surfaces are isotopic to diffeomorphisms**: a homeomorphism of surfaces,
compact or not, becomes a local diffeomorphism after a homeomorphism isotopic to the identity. -/
theorem exists_isotopicB_isLocalDiffeomorph [SigmaCompactSpace S] (b : S ≃ₜ S') :
    ∃ e : S ≃ₜ S, e.IsotopicB (Homeomorph.refl S) ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (b ∘ e) := by
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡 2)
  let L : CompactExhaustion S := (CompactExhaustion.choice S).shiftr.shiftr
  have hL : L 1 = ∅ := rfl
  let C : ℕ → ℕ → Set S := fun j n => L (4 * n + j + 3) \ interior (L (4 * n + j + 1))
  let V : ℕ → ℕ → Set S := fun j n => interior (L (4 * n + j + 4)) \ L (4 * n + j)
  have hC : ∀ j n, IsCompact (C j n) := fun j n => (L.isCompact _).diff isOpen_interior
  have hV : ∀ j n, IsOpen (V j n) := fun j n => isOpen_interior.sdiff (L.isCompact _).isClosed
  have hCV : ∀ j n, C j n ⊆ V j n := fun j n x hx =>
    ⟨L.subset_interior_succ _ hx.1, fun h => hx.2 (L.subset_interior_succ _ h)⟩
  have hd : ∀ j, Pairwise (Disjoint on V j) := fun j => by
    refine (pairwise_disjoint_on _).2 fun m n hmn => disjoint_left.2 fun x hx hx' => hx'.2 ?_
    exact L.subset (by omega) (interior_subset hx.1)
  have hf : ∀ j, LocallyFinite (V j) := fun j x => by
    obtain ⟨N, hN⟩ := L.exists_mem_nhds x
    refine ⟨L N, hN, (finite_lt_nat N).subset ?_⟩
    rintro n ⟨y, hy, hyN⟩
    by_contra hn
    exact hy.2 (L.subset (by simp at hn; omega) hyN)
  obtain ⟨T, hT, hTb⟩ := exists_isMotionIn_iUnion b isClosed_empty (fun x hx => hx.elim)
    (hC 0) (hV 0) (hCV 0) (hd 0) (hf 0)
  have hT1 : IsHomeomorph (b ∘ T 1) := isHomeomorph_of_bijective (b.continuous.comp
    (hT.continuous.comp (Continuous.prodMk_right 1))) (b.bijective.comp (hT.bijective 1))
  obtain ⟨T', hT', hT'b⟩ := exists_isMotionIn_iUnion (hT1.homeomorph _)
    (((hf 0).subset (hCV 0)).isClosed_iUnion fun n => (hC 0 n).isClosed)
    (fun x hx => hTb x (.inr hx)) (hC 2) (hV 2) (hCV 2) (hd 2) (hf 2)
  have h := hT.comp hT'
  have hh : ∀ s, IsHomeomorph fun x => T s (T' s x) := fun s =>
    isHomeomorph_of_bijective (h.continuous.comp (Continuous.prodMk_right s)) (h.bijective s)
  refine ⟨(hh 1).homeomorph _, .symm ⟨⟨⟨⟨_, h.continuous⟩, h.zero, fun x => rfl⟩, hh⟩⟩,
    fun x => hT'b x ?_⟩
  -- every point lies in one of the compact sets
  have hx : x ∉ L (L.find x - 1) := fun hx => by
    have := L.mem_iff_find_le.1 hx
    have h0 : L.find x = 0 := by omega
    exact (L.subset (by omega : L.find x ≤ 1) (L.mem_find x) : x ∈ L 1)
  have h2 : 2 ≤ L.find x := by
    by_contra h2
    exact (L.subset (by omega : L.find x ≤ 1) (L.mem_find x) : x ∈ L 1)
  have hmem : ∀ j n, 4 * n + j + 2 ≤ L.find x → L.find x ≤ 4 * n + j + 3 → x ∈ C j n :=
    fun j n h₁ h₂ => ⟨L.subset h₂ (L.mem_find x), fun h => hx (L.subset (by omega)
      (interior_subset h))⟩
  by_cases hr : (L.find x - 2) % 4 < 2
  · exact .inl (mem_iUnion.2 ⟨(L.find x - 2) / 4, hmem 0 _ (by omega) (by omega)⟩)
  · exact .inr (mem_iUnion.2 ⟨(L.find x - 2) / 4, hmem 2 _ (by omega) (by omega)⟩)

end Surface
