/-
The Euler characteristic of a surface less finitely many points and open arcs.
-/
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerParts
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Euler characteristic of a surface cut along a graph

An open embedding of the plane is a chart at the image of the origin and a band along the image
of the real line.  Inclusion–exclusion shows that removing a point with a chart lowers the Euler
characteristic by one and removing a closed line with a band raises it by one.  So finitely many
points and disjoint open arcs between them change it by the number of arcs less that of points.

Route: Mayer–Vietoris in the bands, in place of a triangulation of the surface.

## Main results

* `Surface.eulerCharacteristic_compl_of_chart`: removing a closed set inside one chart.
* `Surface.eulerCharacteristic_compl_points`
* `Surface.eulerCharacteristic_compl_points_union_arcs`: the count.
-/

open Set Function Topology AlgebraicTopology

noncomputable section

namespace Surface

/-- A non-empty star-convex set of the plane has the homology of a point. -/
theorem eulerCharacteristic_starConvex {s : Set ℂ} {x : ℂ} (h : StarConvex ℝ x s)
    (hne : s.Nonempty) : IsHomologyFinite s 1 ∧ eulerCharacteristic s = 1 := by
  have := h.contractibleSpace hne
  refine ⟨isHomologyFinite_of_contractibleSpace, ?_⟩
  unfold eulerCharacteristic
  rw [finsum_eq_single _ 0 fun n hn => by rw [bettiNumber_of_contractibleSpace hn]; simp,
    bettiNumber_zero_of_pathConnectedSpace]
  simp

/-- The two open sides of the real line have Euler characteristic two. -/
theorem eulerCharacteristic_compl_realLine :
    IsHomologyFinite ↥({z : ℂ | z.im = 0}ᶜ) 2 ∧
      eulerCharacteristic ↥({z : ℂ | z.im = 0}ᶜ) = 2 := by
  obtain ⟨fu, cu⟩ := eulerCharacteristic_starConvex (s := {z : ℂ | 0 < z.im}) (x := Complex.I)
    ((convex_halfSpace_im_gt 0).starConvex (by simp)) ⟨Complex.I, by simp⟩
  obtain ⟨fl, cl⟩ := eulerCharacteristic_starConvex (s := {z : ℂ | z.im < 0}) (x := -Complex.I)
    ((convex_halfSpace_im_lt 0).starConvex (by simp)) ⟨-Complex.I, by simp⟩
  have : IsEmpty ↥({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < 0}) :=
    ⟨fun z => lt_asymm (show 0 < z.1.im from z.2.1) (show z.1.im < 0 from z.2.2)⟩
  have hu : {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im < 0} = {z : ℂ | z.im = 0}ᶜ := by
    ext z
    exact ⟨fun h => h.elim (fun h => ne_of_gt h) fun h => ne_of_lt h,
      fun h => (lt_or_gt_of_ne h).symm⟩
  obtain ⟨f, c⟩ := fu.union_of_isOpen (isOpen_lt continuous_const Complex.continuous_im)
    (isOpen_lt Complex.continuous_im continuous_const) fl
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le 1))
  rw [hu] at f c
  exact ⟨f, by rw [c, cu, cl, eulerCharacteristic_of_isEmpty]; norm_num⟩

/-- The punctured plane has Euler characteristic zero. -/
theorem eulerCharacteristic_compl_origin :
    IsHomologyFinite ↥({(0 : ℂ)}ᶜ : Set ℂ) 3 ∧ eulerCharacteristic ↥({(0 : ℂ)}ᶜ : Set ℂ) = 0 := by
  obtain ⟨fA, cA⟩ := eulerCharacteristic_starConvex Complex.starConvex_one_slitPlane
    ⟨1, Complex.one_mem_slitPlane⟩
  let n : ↥Complex.slitPlane ≃ₜ ↥((fun z : ℂ => -z) ⁻¹' Complex.slitPlane) :=
    { toFun := fun z => ⟨-z.1, by simp [z.2]⟩
      invFun := fun z => ⟨-z.1, z.2⟩
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  obtain ⟨fI, cI⟩ := eulerCharacteristic_compl_realLine
  have hI : Complex.slitPlane ∩ (fun z : ℂ => -z) ⁻¹' Complex.slitPlane = {z : ℂ | z.im = 0}ᶜ := by
    ext z
    simp only [mem_inter_iff, mem_preimage, Complex.mem_slitPlane_iff, Complex.neg_re,
      Complex.neg_im, neg_ne_zero, mem_compl_iff, mem_ofPred_eq]
    exact ⟨fun h h0 => by rcases h with ⟨h1 | h1, h2 | h2⟩ <;> first | linarith | contradiction,
      fun h => ⟨Or.inr h, Or.inr h⟩⟩
  have hU : Complex.slitPlane ∪ (fun z : ℂ => -z) ⁻¹' Complex.slitPlane = {(0 : ℂ)}ᶜ := by
    ext z
    simp only [mem_union, mem_preimage, Complex.mem_slitPlane_iff, Complex.neg_re,
      Complex.neg_im, neg_ne_zero, mem_compl_singleton_iff, ne_eq, Complex.ext_iff, not_and_or,
      Complex.zero_re, Complex.zero_im]
    constructor
    · rintro ((h | h) | (h | h)) <;> first | exact Or.inr h | exact Or.inl fun h0 => by linarith
    · rintro (h | h)
      · rcases lt_or_gt_of_ne h with h | h
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
  have fI' : IsHomologyFinite ↥(Complex.slitPlane ∩ (fun z : ℂ => -z) ⁻¹' Complex.slitPlane) 2 := by
    rw [hI]
    exact fI
  obtain ⟨f, c⟩ := (fA.mono one_le_two).union_of_isOpen Complex.isOpen_slitPlane
    (Complex.isOpen_slitPlane.preimage continuous_neg) ((fA.mono one_le_two).of_homeomorph n) fI'
  rw [hU] at f c
  refine ⟨f, ?_⟩
  rw [c, ← eulerCharacteristic_eq_of_homeomorph n, cA, hI, cI]
  norm_num

variable {X : Type} [TopologicalSpace X]

/-- **Removing a closed set inside one chart.** -/
theorem eulerCharacteristic_compl_of_chart {N N' : ℕ} (hX : IsHomologyFinite X N) {e : ℂ → X}
    (he : IsOpenEmbedding e) {Z : Set ℂ} (hZ : IsClosed (e '' Z))
    (hI : IsHomologyFinite ↥(Zᶜ) N') :
    (∃ N'', IsHomologyFinite ↥((e '' Z)ᶜ) N'') ∧ eulerCharacteristic ↥((e '' Z)ᶜ) =
      eulerCharacteristic X - 1 + eulerCharacteristic ↥(Zᶜ) := by
  have hUV : interior ((e '' Z)ᶜ) ∪ interior (range e) = univ := by
    rw [hZ.isOpen_compl.interior_eq, he.isOpen_range.interior_eq]
    exact eq_univ_of_forall fun x => (em (x ∈ e '' Z)).symm.imp id fun h => image_subset_range e Z h
  let eI : ↥(Zᶜ) ≃ₜ ↥((e '' Z)ᶜ ∩ range e) :=
    (he.isEmbedding.homeomorphImage (Zᶜ)).trans (Homeomorph.setCongr (by
      rw [inter_comm, ← sdiff_eq, image_compl_eq_range_sdiff_image he.injective]))
  let eV : ℂ ≃ₜ ↥(range e) := he.isEmbedding.toHomeomorph
  obtain ⟨fC, cC⟩ := eulerCharacteristic_starConvex
    (convex_univ.starConvex (mem_univ (0 : ℂ))) univ_nonempty
  have fV : IsHomologyFinite ↥(range e) (max (max N N') 1) :=
    ((fC.of_homeomorph (Homeomorph.Set.univ ℂ)).of_homeomorph eV).mono (le_max_right _ _)
  have fI := (hI.of_homeomorph eI).mono ((le_max_right N N').trans (le_max_left _ 1))
  have fU : IsHomologyFinite ↥((e '' Z)ᶜ) (max (max N N') 1) :=
    IsHomologyFinite.left_of_cover hUV (hX.mono ((le_max_left N N').trans (le_max_left _ 1))) fI
  refine ⟨⟨_, fU⟩, ?_⟩
  have h := (IsHomologyFinite.of_cover _ _ hUV fU fV fI).2
  rw [← eulerCharacteristic_eq_of_homeomorph eV, ← eulerCharacteristic_eq_of_homeomorph eI,
    ← eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ ℂ), cC] at h
  omega

/-- Removing one closed set after another, each inside a chart that misses the earlier ones. -/
theorem eulerCharacteristic_compl_biUnion {ι : Type*} (s : Finset ι) (e : ι → ℂ → X)
    (he : ∀ i ∈ s, IsOpenEmbedding (e i)) (Z : Set ℂ)
    (hZ : ∀ i ∈ s, IsClosed (e i '' Z))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (range (e i)) (e j '' Z))
    {N N' : ℕ} (hX : IsHomologyFinite X N) (hI : IsHomologyFinite ↥(Zᶜ) N') :
    (∃ N'', IsHomologyFinite ↥((⋃ i ∈ s, e i '' Z)ᶜ) N'') ∧
      eulerCharacteristic ↥((⋃ i ∈ s, e i '' Z)ᶜ) =
        eulerCharacteristic X + s.card * (eulerCharacteristic ↥(Zᶜ) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let u : X ≃ₜ ↥((⋃ i ∈ (∅ : Finset ι), e i '' Z)ᶜ) :=
      (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr (by simp))
    exact ⟨⟨N, hX.of_homeomorph u⟩, by simp [← eulerCharacteristic_eq_of_homeomorph u]⟩
  | insert a t ha ih =>
    obtain ⟨⟨M, hM⟩, hc⟩ := ih (fun i hi => he i (Finset.mem_insert_of_mem hi))
      (fun i hi => hZ i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    set U : Set X := (⋃ i ∈ t, e i '' Z)ᶜ with hU
    have haU : ∀ z, e a z ∈ U := fun z hz => by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 hz
      exact (hd a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
        fun h' => ha (h' ▸ hi)).le_bot ⟨mem_range_self z, h⟩
    let e' : ℂ → U := fun z => ⟨e a z, haU z⟩
    have he' : IsOpenEmbedding e' := IsOpenEmbedding.of_isEmbedding_isOpenMap
      ((he a (Finset.mem_insert_self a t)).isEmbedding.codRestrict U haU)
      ((he a (Finset.mem_insert_self a t)).isOpenMap.codRestrict haU)
    have hZ' : e' '' Z = Subtype.val ⁻¹' (e a '' Z) := by
      ext x
      exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, congrArg Subtype.val h⟩,
        fun ⟨z, hz, h⟩ => ⟨z, hz, Subtype.ext h⟩⟩
    obtain ⟨⟨K, hK⟩, hcK⟩ := eulerCharacteristic_compl_of_chart hM he'
      (hZ' ▸ (hZ a (Finset.mem_insert_self a t)).preimage continuous_subtype_val) hI
    let u : ↥((e' '' Z)ᶜ) ≃ₜ ↥((⋃ i ∈ insert a t, e i '' Z)ᶜ) :=
      SingularHomology.subspaceHomeomorph _
        (show (⋃ i ∈ insert a t, e i '' Z)ᶜ ⊆ U by
          rw [hU, Finset.set_biUnion_insert]
          exact compl_subset_compl.2 subset_union_right)
        fun x => by
          rw [hZ', Finset.set_biUnion_insert, compl_union, mem_compl_iff, mem_preimage,
            mem_inter_iff, mem_compl_iff]
          exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
    refine ⟨⟨K, hK.of_homeomorph u⟩, ?_⟩
    rw [← eulerCharacteristic_eq_of_homeomorph u, hcK, hc, Finset.card_insert_of_notMem ha]
    push_cast
    ring

/-- Removing points with charts that miss each other's centres. -/
theorem eulerCharacteristic_compl_points [T1Space X] {ι : Type*} [Fintype ι] (e : ι → ℂ → X)
    (he : ∀ i, IsOpenEmbedding (e i)) (hd : ∀ i j, i ≠ j → e j 0 ∉ range (e i))
    {N : ℕ} (hX : IsHomologyFinite X N) :
    (∃ N', IsHomologyFinite ↥((range fun i => e i 0)ᶜ) N') ∧
      eulerCharacteristic ↥((range fun i => e i 0)ᶜ) =
        eulerCharacteristic X - Fintype.card ι := by
  obtain ⟨h1, h2⟩ := eulerCharacteristic_compl_biUnion Finset.univ e (fun i _ => he i) {0}
    (fun i _ => by simp) (fun i _ j _ hij => by simpa using hd i j hij) hX
    eulerCharacteristic_compl_origin.1
  have hs : (⋃ i ∈ (Finset.univ : Finset ι), e i '' {0}) = range fun i => e i 0 := by
    ext x
    simp [eq_comm]
  rw [hs] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, eulerCharacteristic_compl_origin.2, Finset.card_univ]
  ring

/-- **A space less finitely many points and open arcs between them.**  The arcs are the images of
the real line under bands; a band misses the points and the other arcs, and an arc together with
the points is closed. -/
theorem eulerCharacteristic_compl_points_union_arcs [T1Space X] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (e : ι → ℂ → X) (he : ∀ i, IsOpenEmbedding (e i))
    (hd : ∀ i j, i ≠ j → e j 0 ∉ range (e i)) (b : κ → ℂ → X)
    (hb : ∀ k, IsOpenEmbedding (b k)) (hbe : ∀ k i, e i 0 ∉ range (b k))
    (hclosed : ∀ k, IsClosed (b k '' {z | z.im = 0} ∪ range fun i => e i 0))
    (hbb : ∀ k l, k ≠ l → Disjoint (range (b k)) (b l '' {z | z.im = 0}))
    {N : ℕ} (hX : IsHomologyFinite X N) :
    (∃ N', IsHomologyFinite
        ↥(((range fun i => e i 0) ∪ ⋃ k, b k '' {z | z.im = 0})ᶜ) N') ∧
      eulerCharacteristic ↥(((range fun i => e i 0) ∪ ⋃ k, b k '' {z | z.im = 0})ᶜ) =
        eulerCharacteristic X - Fintype.card ι + Fintype.card κ := by
  obtain ⟨⟨M, hM⟩, hc⟩ := eulerCharacteristic_compl_points e he hd hX
  set P : Set X := range fun i => e i 0
  have hbP : ∀ k z, b k z ∈ Pᶜ := fun k z => by
    rintro ⟨i, hi⟩
    exact hbe k i ⟨z, hi.symm⟩
  let b' : κ → ℂ → ↥(Pᶜ) := fun k z => ⟨b k z, hbP k z⟩
  have hb' : ∀ k, IsOpenEmbedding (b' k) := fun k =>
    IsOpenEmbedding.of_isEmbedding_isOpenMap ((hb k).isEmbedding.codRestrict _ (hbP k))
      ((hb k).isOpenMap.codRestrict (hbP k))
  have him : ∀ k, b' k '' {z | z.im = 0} = Subtype.val ⁻¹' (b k '' {z | z.im = 0}) := fun k => by
    ext x
    exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, congrArg Subtype.val h⟩,
      fun ⟨z, hz, h⟩ => ⟨z, hz, Subtype.ext h⟩⟩
  have hcl : ∀ k, IsClosed (b' k '' {z | z.im = 0}) := fun k => by
    rw [him k]
    convert (hclosed k).preimage (continuous_subtype_val (p := (· ∈ Pᶜ))) using 1
    ext x
    exact ⟨Or.inl, fun h => h.resolve_right x.2⟩
  obtain ⟨⟨K, hK⟩, hcK⟩ := eulerCharacteristic_compl_biUnion Finset.univ b' (fun k _ => hb' k)
    {z | z.im = 0} (fun k _ => hcl k) (fun k _ l _ hkl => by
      rw [disjoint_left, him l]
      rintro _ ⟨z, rfl⟩ h
      exact disjoint_left.1 (hbb k l hkl) (mem_range_self z) h) hM
    eulerCharacteristic_compl_realLine.1
  let u : ↥((⋃ k ∈ (Finset.univ : Finset κ), b' k '' {z | z.im = 0})ᶜ) ≃ₜ
      ↥((P ∪ ⋃ k, b k '' {z | z.im = 0})ᶜ) :=
    SingularHomology.subspaceHomeomorph _
      (show (P ∪ ⋃ k, b k '' {z | z.im = 0})ᶜ ⊆ Pᶜ by simp) fun x => by
        simp only [him, Finset.mem_univ, iUnion_true, mem_compl_iff, mem_iUnion, mem_preimage,
          mem_union, not_or]
        exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  refine ⟨⟨K, hK.of_homeomorph u⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph u, hcK, hc, eulerCharacteristic_compl_realLine.2,
    Finset.card_univ]
  ring

end Surface

end
