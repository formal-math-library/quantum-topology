/-
Null-homotopic simple closed curves of the projective plane bound discs.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Topology.DiscCone
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Lifting

/-!
# Contractible curves of the projective plane

A projective plane is a quotient of the unit sphere of `ℝ³` whose fibres are the pairs of
antipodal points.  A null-homotopic simple closed curve of it lifts to a simple closed curve of
the sphere that is disjoint from its antipode; by the Schoenflies theorem the lift bounds a disc
on the side away from the antipodal curve, this disc is disjoint from its antipode by Brouwer's
fixed point theorem, and so it embeds in the projective plane.

## Main statements

* `Surface.IsSimpleClosedCurve.exists_disc_sphere_notMem`: a simple closed curve of the 2-sphere
  that misses a point bounds a disc that misses the point.
* `Surface.isOpen_image_ball_sphere`: the open disc of an embedded closed disc of the 2-sphere is
  an open set.
* `Surface.IsSimpleClosedCurve.exists_disc_sphere_disjoint_neg`: a simple closed curve of the
  2-sphere that is disjoint from its antipode bounds a disc that is disjoint from its antipode.
* `Surface.IsContractibleCurve.boundsDisk_of_antipodal`: a contractible simple closed curve of a
  projective plane bounds a disc.
-/

open Metric Set Topology

namespace Surface

/-- **The Schoenflies theorem on the sphere, away from a point.** A simple closed curve of the
2-sphere that misses the point `p` bounds a disc that misses `p`. -/
theorem IsSimpleClosedCurve.exists_disc_sphere_notMem
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (h : IsSimpleClosedCurve C)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ∉ C) :
    ∃ f : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = C ∧ p ∉ range f := by
  have hCU : C ⊆ ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := fun x hx hxp =>
    hp (by rwa [mem_singleton_iff.1 hxp] at hx)
  -- the stereographic projection from `p`, as a homeomorphism onto the plane
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s := stereographic' (E := EuclideanSpace ℝ (Fin 3)) 2 p
  have e₁ : ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ s.source :=
    Homeomorph.setCongr (stereographic'_source p).symm
  have e₂ : s.target ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ _)
  let ψ : ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ ℂ :=
    ((e₁.trans s.toHomeomorphSourceTarget).trans e₂).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  -- the curve, as a simple closed curve of the punctured sphere
  have hC' : IsSimpleClosedCurve
      ((Subtype.val : ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) → _) ⁻¹' C) := by
    obtain ⟨γ, hγ, rfl⟩ := h
    refine ⟨codRestrict γ _ fun t => hCU (mem_range_self t), hγ.codRestrict _ _, ?_⟩
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact mem_range_self t
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht⟩
  obtain ⟨g, hg, hgC⟩ := (boundsDisk_image_homeomorph ψ _).1
    ((isSimpleClosedCurve_image_homeomorph ψ _).2 hC').boundsDisk_complex
  refine ⟨Subtype.val ∘ g, IsEmbedding.subtypeVal.comp hg, ?_, ?_⟩
  · rw [image_comp, hgC, Subtype.image_preimage_coe, inter_eq_right.2 hCU]
  · rintro ⟨z, hz⟩
    exact (g z).2 hz

/-- The open disc of an embedded closed disc of the 2-sphere is an open subset of the sphere,
by invariance of domain. -/
theorem isOpen_image_ball_sphere
    {f : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hf : IsEmbedding f) :
    IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  refine Brouwer.isOpen_image_ball_of_continuous_of_injective (E := ℂ)
    (F := EuclideanSpace ℝ (Fin 2)) (H := EuclideanSpace ℝ (Fin 2)) (ι := id) ?_ continuous_id
    Function.injective_id (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩)
    hf.continuous hf.injective
  simp

/-- A simple closed curve of the 2-sphere that is disjoint from its antipode bounds a disc that
is disjoint from its antipode.  The disc is taken on the side away from the antipodal curve;
if it met its antipode, the antipodal map would send it into itself, without a fixed point. -/
theorem IsSimpleClosedCurve.exists_disc_sphere_disjoint_neg
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (h : IsSimpleClosedCurve C)
    (hneg : ∀ x ∈ C, -x ∉ C) :
    ∃ f : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = C ∧ ∀ z w, f z ≠ -f w := by
  obtain ⟨γ, hγ, hγC⟩ := id h
  have hx₀ : γ 1 ∈ C := hγC ▸ mem_range_self 1
  obtain ⟨f, hf, hfC, hp⟩ := h.exists_disc_sphere_notMem (hneg _ hx₀)
  refine ⟨f, hf, hfC, ?_⟩
  have hBo : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) := isOpen_image_ball_sphere hf
  have hDc : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hD : ∀ y ∈ range f, y ∈ f '' {z | ‖(z : ℂ)‖ < 1} ∨ y ∈ C := by
    rintro _ ⟨z, rfl⟩
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr (hfC ▸ ⟨z, hz, rfl⟩)
  have hBD : f '' {z | ‖(z : ℂ)‖ < 1} ⊆ range f := image_subset_range _ _
  have hcompl : Cᶜ ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∪ (range f)ᶜ := by
    intro x hx
    by_cases hxD : x ∈ range f
    · exact Or.inl ((hD x hxD).resolve_right hx)
    · exact Or.inr hxD
  have hdisj : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (range f)ᶜ :=
    disjoint_compl_right.mono_left hBD
  have hnegc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => -x := continuous_neg
  -- the antipodal curve misses the disc
  have hC1 : ∀ x ∈ C, -x ∉ range f := by
    have hpre : IsPreconnected ((fun x => -x) '' C) :=
      (hγC ▸ isPreconnected_range hγ.continuous).image _ hnegc.continuousOn
    have hsub : (fun x => -x) '' C ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∪ (range f)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      exact hcompl (hneg x hx)
    have hsubr := hpre.subset_right_of_subset_union hBo hDc.isOpen_compl hdisj hsub
      ⟨-γ 1, ⟨γ 1, hx₀, rfl⟩, hp⟩
    exact fun x hx => hsubr ⟨x, hx, rfl⟩
  have hD1 : ∀ y ∈ range f, -y ∉ C := by
    intro y hy hyC
    have h1 := hC1 (-y) hyC
    rw [neg_neg] at h1
    exact h1 hy
  intro z w hzw
  -- otherwise the antipode of the disc lies in the disc
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := Circle.contractibleSpace_closedBall
  have hpreD : IsPreconnected ((fun x => -x) '' range f) :=
    (isPreconnected_range hf.continuous).image _ hnegc.continuousOn
  have hsubD : (fun x => -x) '' range f ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∪ (range f)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    exact hcompl (hD1 y hy)
  have hneD : ((fun x => -x) '' range f ∩ f '' {z | ‖(z : ℂ)‖ < 1}).Nonempty := by
    have hz1 : f z ∈ (fun x => -x) '' range f := ⟨f w, mem_range_self w, hzw.symm⟩
    have hz2 : f z ∉ C := by
      rw [hzw]
      exact hD1 _ (mem_range_self w)
    exact ⟨f z, hz1, (hD _ (mem_range_self z)).resolve_right hz2⟩
  have hall : ∀ u, -f u ∈ range f := fun u =>
    hBD (hpreD.subset_left_of_subset_union hBo hDc.isOpen_compl hdisj hsubD hneD
      ⟨f u, mem_range_self u, rfl⟩)
  -- a self-map of the disc without fixed points
  let g : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun u =>
    hf.toHomeomorph.symm ⟨-f u, hall u⟩
  have hg : Continuous g :=
    hf.toHomeomorph.symm.continuous.comp ((hnegc.comp hf.continuous).subtype_mk _)
  have hfg : ∀ u, f (g u) = -f u := fun u =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨-f u, hall u⟩)
  classical
  let φ : ℂ → ℂ := fun u => if hu : u ∈ closedBall (0 : ℂ) 1 then (g ⟨u, hu⟩ : ℂ) else 0
  have hφ : ∀ u : closedBall (0 : ℂ) 1, φ u = g u := fun u => dif_pos u.2
  have hc : ContinuousOn φ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (closedBall (0 : ℂ) 1).domRestrict φ = fun u => (g u : ℂ) := funext hφ
    rw [hres]
    exact continuous_subtype_val.comp hg
  obtain ⟨u, hu, hfix⟩ := Brouwer.exists_fixedPoint_closedBall hc fun u hu => by
    rw [hφ ⟨u, hu⟩]
    exact (g ⟨u, hu⟩).2
  have h1 : g ⟨u, hu⟩ = ⟨u, hu⟩ := Subtype.ext ((hφ ⟨u, hu⟩).symm.trans hfix)
  have h2 := hfg ⟨u, hu⟩
  rw [h1] at h2
  exact ne_neg_of_mem_unit_sphere ℝ (f ⟨u, hu⟩) h2

/-- **A contractible simple closed curve of a projective plane bounds a disc.** The projective
plane is a quotient `q` of the unit sphere of `ℝ³` whose fibres are the pairs of antipodal
points. -/
theorem IsContractibleCurve.boundsDisk_of_antipodal {Y : Type*} [TopologicalSpace Y]
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hq : IsQuotientMap q)
    (hfib : ∀ v w, q v = q w ↔ v = w ∨ v = -w) {C : Set Y} (hC : IsContractibleCurve C) :
    BoundsDisk C := by
  obtain ⟨γ, hγ, rfl, hn⟩ := hC
  obtain ⟨G, hG⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hn
  have hqneg : ∀ x, q (-x) = q x := fun x => (hfib _ _).2 (Or.inr rfl)
  have hfib' : ∀ x y, q x = q y ↔ y = x ∨ y = -x := by
    intro x y
    rw [hfib]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
  have cov := (isQuotientCoveringMap_of_antipodal hq hfib').isCoveringMap
  -- the null-homotopy lifts to the sphere
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := Circle.contractibleSpace_closedBall
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨e₀, he₀⟩ := hq.surjective (G ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts G
    ⟨0, mem_closedBall_self zero_le_one⟩ e₀ he₀
  have hFq : ∀ z, q (F z) = G z := fun z => congrFun hF z
  -- the lifted curve is a simple closed curve disjoint from its antipode
  have hqγ : ∀ u, q (F (Circle.toClosedBall u)) = γ u := fun u => (hFq _).trans (hG u)
  have hinj : Function.Injective fun u : Circle => F (Circle.toClosedBall u) := fun u v huv =>
    hγ.injective (((hqγ u).symm.trans (congrArg q huv)).trans (hqγ v))
  have hcont : Continuous fun u : Circle => F (Circle.toClosedBall u) :=
    F.continuous.comp Circle.toClosedBall.continuous
  have hscc : IsSimpleClosedCurve (range fun u : Circle => F (Circle.toClosedBall u)) :=
    ⟨_, (hcont.isClosedEmbedding hinj).isEmbedding, rfl⟩
  have hneg : ∀ x ∈ range fun u : Circle => F (Circle.toClosedBall u),
      -x ∉ range fun u : Circle => F (Circle.toClosedBall u) := by
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have hv' : F (Circle.toClosedBall v) = -F (Circle.toClosedBall u) := hv
    have h1 : γ v = γ u := by rw [← hqγ, ← hqγ, hv', hqneg]
    rw [hγ.injective h1] at hv'
    exact ne_neg_of_mem_unit_sphere ℝ _ hv'
  obtain ⟨f, hf, hfC, hfneg⟩ := hscc.exists_disc_sphere_disjoint_neg hneg
  -- the disc embeds in the projective plane
  have hqf : Function.Injective (q ∘ f) := by
    intro z w hzw
    rcases (hfib _ _).1 hzw with h | h
    · exact hf.injective h
    · exact absurd h (hfneg z w)
  have hclosed : IsClosedMap (q ∘ f) := by
    intro K hK
    have hpre : q ⁻¹' ((q ∘ f) '' K) = f '' K ∪ (fun x => -x) '' (f '' K) := by
      ext x
      constructor
      · rintro ⟨z, hz, hzx⟩
        rcases (hfib _ _).1 hzx with h | h
        · exact Or.inl ⟨z, hz, h⟩
        · exact Or.inr ⟨f z, ⟨z, hz, rfl⟩, (congrArg (fun y => -y) h).trans (neg_neg x)⟩
      · rintro (⟨z, hz, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
        · exact ⟨z, hz, rfl⟩
        · exact ⟨z, hz, (hqneg _).symm⟩
    have hK' : IsCompact (f '' K) := hK.isCompact.image hf.continuous
    rw [← hq.isClosed_preimage, hpre]
    exact hK'.isClosed.union (hK'.image continuous_neg).isClosed
  refine ⟨q ∘ f, (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (hq.continuous.comp hf.continuous) hqf hclosed).isEmbedding, ?_⟩
  rw [image_comp, hfC, ← range_comp]
  exact congrArg range (funext hqγ)

end Surface
