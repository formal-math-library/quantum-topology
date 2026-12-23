import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SystemLinks
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph

/-!
# The graph of cut systems is connected

Any two maximal cut systems are joined by a path which keeps the curves they share in given
places: the other curves form systems of the complement of those kept, and the links between
these are steps.

## Main results

* `CutVertex.exists_curve_eq`: a cut system of as many curves as a maximal one is maximal;
* `CutVertex.exists_eq_of_isSystemIn`: a system of the complement completes the kept curves;
* `CutVertex.exists_of_reflTransGen_isSystemLink`: links of systems become steps;
* `CutVertex.exists_isPath_keeping`: paths keeping curves in given places;
* `CutVertex.exists_isPath`: the graph is connected.
-/

noncomputable section

open Set Function Relation
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n m : ℕ}

/-- A cut system of as many curves as a maximal one is maximal. -/
theorem exists_curve_eq (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    {c : Fin n → SimpleClosedCurve (𝓡 2) F} (hc : IsCutSystem c) :
    ∃ z : CutVertex n F, z.curve = c := by
  refine ⟨⟨c, hc, fun γ hγ hpre => ?_⟩, rfl⟩
  obtain ⟨T, hT, him⟩ := exists_isTwistGenerated_image_eq o x.isCutSystem hc
  obtain ⟨γ', hγ', -⟩ := γ.exists_map hT
  have hr : γ'.range = T '' γ.range := by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hγ', range_comp]
  refine x.maximal γ' (fun i => ?_) ?_
  · rw [← him, hr, disjoint_image_iff hT.bijective.1]
    exact hγ i
  · rw [hr, ← iUnion_congr him, ← image_iUnion, ← image_compl_eq hT.bijective,
      ← image_sdiff hT.bijective.1]
    exact hpre.image T hT.contMDiff.continuous.continuousOn

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The curves outside given places are a system of the complement of those in them. -/
theorem isSystemIn_compl (x : CutVertex n F) (s : Set (Fin n))
    (e : Fin m ≃ {i : Fin n // i ∉ s}) :
    IsSystemIn (⋃ i ∈ s, (x.curve i).range)ᶜ fun k => x.curve (e k) where
  subset k := by
    rw [subset_compl_iff_disjoint_right, disjoint_iUnion₂_right]
    exact fun i hi => x.isCutSystem.1 fun h => (e k).2 (h ▸ hi)
  disjoint k l hkl := x.isCutSystem.1 fun h => hkl (e.injective (Subtype.ext h))
  isPreconnected := by
    refine (congrArg IsPreconnected ?_).mpr x.isCutSystem.2.isPreconnected
    ext p
    simp only [mem_sdiff, mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun h i hi => ?_, fun h => ⟨fun i _ => h i, fun k => h _⟩⟩
    by_cases his : i ∈ s
    · exact h.1 i his hi
    · exact h.2 (e.symm ⟨i, his⟩) (by rwa [Equiv.apply_symm_apply])

/-- A system of the complement of the curves in given places, as large as the rest, makes a vertex
with them. -/
theorem exists_eq_of_isSystemIn (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    (s : Set (Fin n)) (e : Fin m ≃ {i : Fin n // i ∉ s})
    {w : Fin m → SimpleClosedCurve (𝓡 2) F}
    (hw : IsSystemIn (⋃ i ∈ s, (x.curve i).range)ᶜ w) :
    ∃ z : CutVertex n F, (∀ i ∈ s, z.curve i = x.curve i) ∧ ∀ k, z.curve (e k) = w k := by
  classical
  let c : Fin n → SimpleClosedCurve (𝓡 2) F :=
    fun i => if h : i ∈ s then x.curve i else w (e.symm ⟨i, h⟩)
  have hcs : ∀ i ∈ s, c i = x.curve i := fun i hi => dif_pos hi
  have hce : ∀ k, c (e k) = w k := fun k => by simp [c, (e k).2]
  have hrest : ∀ i ∉ s, ∃ k, i = e k := fun i hi => ⟨e.symm ⟨i, hi⟩, by simp⟩
  suffices hcut : IsCutSystem c by
    obtain ⟨z, hz⟩ := exists_curve_eq o x hcut
    exact ⟨z, fun i hi => hz ▸ hcs i hi, fun k => hz ▸ hce k⟩
  have hunion : (⋃ i, (c i).range)ᶜ = (⋃ i ∈ s, (x.curve i).range)ᶜ \ ⋃ k, (w k).range := by
    ext p
    simp only [mem_sdiff, mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · exact fun h => ⟨fun i hi hp => h i (hcs i hi ▸ hp), fun k hp => h (e k) (hce k ▸ hp)⟩
    · intro h i hp
      by_cases hi : i ∈ s
      · exact h.1 i hi (hcs i hi ▸ hp)
      · obtain ⟨k, rfl⟩ := hrest i hi
        exact h.2 k (hce k ▸ hp)
  refine ⟨fun i j hij => ?_, ?_, hunion ▸ hw.isPreconnected⟩
  · have key : ∀ i k, i ∈ s → Disjoint (c i).range (c (e k)).range := fun i k hi => by
      rw [hcs i hi, hce]
      exact disjoint_left.2 fun p hp hp' => hw.subset k hp' (mem_biUnion hi hp)
    change Disjoint (c i).range (c j).range
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · rw [hcs i hi, hcs j hj]
      exact x.isCutSystem.1 hij
    · obtain ⟨k, rfl⟩ := hrest j hj
      exact key i k hi
    · obtain ⟨k, rfl⟩ := hrest i hi
      exact (key j k hj).symm
    · obtain ⟨k, rfl⟩ := hrest i hi
      obtain ⟨l, rfl⟩ := hrest j hj
      rw [hce, hce]
      exact hw.disjoint fun h => hij (h ▸ rfl)
  · have hd : closure (⋃ i, (c i).range)ᶜ = univ := by
      rw [closure_compl, compl_univ_iff]
      exact interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun i => (c i).toFun)
        (s := fun _ => univ) (by simp) (fun i t _ => ((c i).contMDiff_toFun t).of_le (by simp))
        (by simp [SimpleClosedCurve.range])
    rw [← closure_nonempty_iff, hd]
    obtain ⟨p, -⟩ := x.isCutSystem.2.nonempty
    exact ⟨p, trivial⟩

/-- Linked systems of an open set off the curves in given places, each of which completes these,
give completed systems: what an isotopy inside the set and a simple step at a free place keep
passes from the first of them to the last. -/
theorem exists_of_reflTransGen_isSystemLink (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    (s : Set (Fin n)) (e : Fin m ≃ {i : Fin n // i ∉ s}) {V : Set F}
    (hsub : V ⊆ (⋃ i ∈ s, (x.curve i).range)ᶜ)
    (hcomp : ∀ w : Fin m → SimpleClosedCurve (𝓡 2) F, IsSystemIn V w →
      IsSystemIn (⋃ i ∈ s, (x.curve i).range)ᶜ w)
    {w₀ w : Fin m → SimpleClosedCurve (𝓡 2) F} (hw₀ : ∀ k, (x.curve (e k)).range = (w₀ k).range)
    (h : ReflTransGen (IsSystemLink V) w₀ w) {P : CutVertex n F → Prop} (hP : P x)
    (hiso : ∀ (z z' : CutVertex n F) (g : F → F), P z → IsIsotopicToIdIn (𝓡 2) V g →
      (∀ i, g '' (z.curve i).range = (z'.curve i).range) →
      (∀ i ∈ s, (z'.curve i).range = (x.curve i).range) →
      IsSystemIn V (fun k => z'.curve (e k)) → P z')
    (honce : ∀ (z z' : CutVertex n F) (k : Fin m), P z → IsSimpleStepAt (e k) z z' →
      (∀ i ∈ s, (z'.curve i).range = (x.curve i).range) →
      IsSystemIn V (fun l => z'.curve (e l)) → P z') :
    ∃ z, P z ∧ (∀ i ∈ s, (z.curve i).range = (x.curve i).range) ∧
      ∀ k, (z.curve (e k)).range = (w k).range := by
  have hsplit : ∀ i, i ∈ s ∨ ∃ k, i = e k := fun i =>
    (em (i ∈ s)).imp_right fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩
  induction h with
  | refl => exact ⟨x, hP, fun _ _ => rfl, hw₀⟩
  | @tail v v' _ hlink ih =>
    obtain ⟨z, hz, hzs, hzv⟩ := ih
    obtain ⟨z', hz's, hz'e⟩ := exists_eq_of_isSystemIn o x s e (hcomp v' hlink.2.1)
    have hs' : ∀ i ∈ s, (z'.curve i).range = (x.curve i).range := fun i hi => by rw [hz's i hi]
    have he' : ∀ k, (z'.curve (e k)).range = (v' k).range := fun k => by rw [hz'e]
    have hV' : IsSystemIn V fun k => z'.curve (e k) := hlink.2.1.congr fun k => (he' k).symm
    refine ⟨z', ?_, hs', he'⟩
    rcases hlink.2.2 with ⟨g, hg, him⟩ | ⟨k, ht, h1, hrest⟩
    · refine hiso z z' g hz hg (fun i => ?_) hs' hV'
      rcases hsplit i with hi | ⟨k, rfl⟩
      · rw [hs' i hi, hzs i hi]
        exact (image_congr fun p hp => hg.apply_of_notMem fun h => hsub h
          (mem_biUnion hi hp)).trans (image_id _)
      · rw [hzv, he', him]
    · refine honce z z' k hz ⟨⟨?_, ?_⟩, fun i hi => ?_⟩ hs' hV'
      · exact hz'e k ▸ ht.of_range_eq (hzv k) rfl
      · rw [hzv, he', h1]
      · rcases hsplit i with his | ⟨l, rfl⟩
        · rw [hs' i his, hzs i his]
        · rw [hzv, he']
          exact hrest l fun h => hi (h ▸ rfl)

/-- Two systems with the same curves in given places are joined by a path keeping them. -/
theorem exists_isPath_keeping (o : ManifoldOrientation (𝓡 2) F) (s : Set (Fin n))
    (x y : CutVertex n F) (hxy : ∀ i ∈ s, (x.curve i).range = (y.curve i).range) :
    ∃ p : List (CutVertex n F), IsPath p ∧ p.head? = some x ∧ p.getLast? = some y ∧
      ∀ z ∈ p, ∀ i ∈ s, (x.curve i).range = (z.curve i).range := by
  classical
  let R : CutVertex n F → CutVertex n F → Prop := fun z z' =>
    IsStep z z' ∧ ∀ i ∈ s, (z.curve i).range = (z'.curve i).range
  suffices hreach : ReflTransGen R x y by
    clear hxy
    induction hreach using ReflTransGen.head_induction_on with
    | refl => exact ⟨[y], List.isChain_singleton y, rfl, rfl, by simp⟩
    | @head a b hab _ ih =>
      obtain ⟨p, hp, hhead, hlast, hkeep⟩ := ih
      obtain ⟨q, rfl⟩ : ∃ q, p = b :: q := by
        cases p with
        | nil => simp at hhead
        | cons c q => exact ⟨q, by simp_all⟩
      refine ⟨a :: b :: q, List.IsChain.cons_cons hab.1 hp, rfl, by simpa using hlast,
        fun z hz i hi => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · rfl
      · exact (hab.2 i hi).trans (hkeep z hz i hi)
  set U := (⋃ i ∈ s, (x.curve i).range)ᶜ
  have hU : IsOpen U := isOpen_compl_iff.2 ((toFinite s).isClosed_biUnion fun i _ =>
    (x.curve i).isCompact_range.isClosed)
  let e : Fin (Fintype.card {i : Fin n // i ∉ s}) ≃ {i : Fin n // i ∉ s} :=
    (Fintype.equivFin _).symm
  have hsplit : ∀ i, i ∈ s ∨ ∃ k, i = e k := fun i =>
    (em (i ∈ s)).imp_right fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩
  have hUy : U = (⋃ i ∈ s, (y.curve i).range)ᶜ := congrArg compl (iUnion₂_congr hxy)
  have hy : IsSystemIn U fun k => y.curve (e k) := hUy ▸ isSystemIn_compl y s e
  have h := reflTransGen_isSystemLink o hU (x.isCutSystem.isPreconnected_compl s)
    (isSystemIn_compl x s e) hy
  obtain ⟨z, hz, hzs, hzw⟩ := exists_of_reflTransGen_isSystemLink o x s e subset_rfl
    (fun w hw => hw) (fun _ => rfl) h (P := fun z => ReflTransGen R x z ∧
      ∀ i ∈ s, (x.curve i).range = (z.curve i).range) ⟨.refl, fun _ _ => rfl⟩
    (fun z z' g hz hg him hs' _ => ⟨hz.1.tail ⟨.inl (.inl ⟨g, Equiv.refl _,
      hg.isCompactlyIsotopicToId, him⟩), fun i hi => (hz.2 i hi).symm.trans (hs' i hi).symm⟩,
      fun i hi => (hs' i hi).symm⟩)
    (fun z z' k hz hk hs' _ => ⟨hz.1.tail ⟨.inr ⟨_, hk⟩,
      fun i hi => (hz.2 i hi).symm.trans (hs' i hi).symm⟩, fun i hi => (hs' i hi).symm⟩)
  refine hz.1.tail ⟨.inl (.inl ⟨id, Equiv.refl _,
    (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId, fun i => ?_⟩),
    fun i hi => (hzs i hi).trans (hxy i hi)⟩
  rw [image_id, Equiv.refl_apply]
  rcases hsplit i with hi | ⟨k, rfl⟩
  · exact (hzs i hi).trans (hxy i hi)
  · exact hzw k

/-- The graph of cut systems is connected. -/
theorem exists_isPath (o : ManifoldOrientation (𝓡 2) F) (x y : CutVertex n F) :
    ∃ p : List (CutVertex n F), IsPath p ∧ p.head? = some x ∧ p.getLast? = some y :=
  let ⟨p, hp, hx, hy, _⟩ := exists_isPath_keeping o ∅ x y fun _ h => h.elim
  ⟨p, hp, hx, hy⟩

end Canon.CutVertex
