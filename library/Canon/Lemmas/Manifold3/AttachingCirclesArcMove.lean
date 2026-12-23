/-
Attaching circles stay attaching circles when an arc is moved inside a disc of the surface.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Manifold3.SurfaceIsotopyExtension
import Canon.Lemmas.StableMappingClass.BirmanCraggs.TorelliExtension
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Topology.RadialExtension

/-!
# Attaching circles with an arc moved in a disc

Two arcs across a closed disc with the same ends are exchanged by a homeomorphism of the disc
which is fixed on its boundary, hence isotopic to the identity. So a circle of a Heegaard diagram
which crosses a disc of the surface in one arc, the other circles of its family missing the open
disc, may be replaced by the circle through another arc with the same ends; and only the point sets
of the circles matter.

## Main results

* `Manifold3.IsAttachingCircles.of_range_eq`: only the point sets matter;
* `Manifold3.IsHeegaardDiagram.replace_arc`: the arc is moved.
-/

open Set Metric Topology Function

namespace Manifold3

open Jordan (IsArc IsCut IsJordanCurve)

/-- Two crosscuts of the closed unit disc with the same ends are exchanged by a homeomorphism of
the disc which fixes its boundary. -/
theorem exists_homeomorph_closedBall_of_crosscuts {L L' : Set ℂ} {p q : ℂ} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hL : IsArc L p q) (hL' : IsArc L' p q) (hs : L ⊆ ball 0 1 ∪ {p, q})
    (hs' : L' ⊆ ball 0 1 ∪ {p, q}) :
    ∃ k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k x = x) ∧ ∀ x, (k x : ℂ) ∈ L' ↔ (x : ℂ) ∈ L := by
  have hJ : IsJordanCurve (sphere (0 : ℂ) 1) := Jordan.isJordanCurve_sphere one_pos
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ :=
    hJ.exists_arcs (mem_sphere_zero_iff_norm.2 hp) (mem_sphere_zero_iff_norm.2 hq) hL.ne
  have hin : Jordan.inside (sphere (0 : ℂ) 1) = ball 0 1 := Jordan.inside_sphere one_pos
  obtain ⟨G, hG, hGL⟩ := IsCut.exists_homeomorph_fix (J := sphere (0 : ℂ) 1)
    ⟨hJ, h₁, h₂, hun, hint, hL, by rwa [hin]⟩ ⟨hJ, h₁, h₂, hun, hint, hL', by rwa [hin]⟩
  rw [hin] at hG
  have hmem : ∀ z, z ∈ closedBall (0 : ℂ) 1 ↔ G z ∈ closedBall (0 : ℂ) 1 := fun z => by
    refine ⟨fun hz => ?_, fun hz => by_contra fun h => ?_⟩
    · by_contra h
      have e := G.injective (hG (G z) fun hb => h (ball_subset_closedBall hb))
      exact h (e.symm ▸ hz)
    · rw [hG z fun hb => h (ball_subset_closedBall hb)] at hz
      exact h hz
  refine ⟨G.subtype hmem, fun x hx => Subtype.ext (hG x ?_), fun x => ?_⟩
  · rw [mem_ball_zero_iff, hx]
    exact lt_irrefl _
  · show G x ∈ L' ↔ _
    rw [← hGL, G.injective.mem_set_image]

/-- A homeomorphism of a closed disc of a space which fixes the boundary is the end at `0` of an
isotopy to the identity supported in the disc, if the open disc is open in the space. -/
theorem exists_isotopy_of_disc {X : Type*} [TopologicalSpace X] [T2Space X]
    {e : closedBall (0 : ℂ) 1 → X} (he : IsEmbedding e)
    (ho : IsOpen (e '' {z | ‖(z : ℂ)‖ < 1})) (k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hk : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k x = x) :
    ∃ Ψ : unitInterval × X → X, Continuous Ψ ∧ (∀ t, Bijective fun y => Ψ (t, y)) ∧
      (∀ y, Ψ (1, y) = y) ∧ (∀ z, Ψ (0, e z) = e (k z)) ∧
      ∀ t, ∀ y ∉ e '' {z | ‖(z : ℂ)‖ < 1}, Ψ (t, y) = y := by
  obtain ⟨A, hA0, hA1, hAh, hAs⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one k hk
  let Ψ : unitInterval × X → X := fun p =>
    extend e (fun z => e (A (unitInterval.symm p.1, z))) id p.2
  have hin : ∀ t z, Ψ (t, e z) = e (A (unitInterval.symm t, z)) := fun t z =>
    he.injective.extend_apply _ _ z
  have hout : ∀ t, ∀ y ∉ range e, Ψ (t, y) = y := fun t y hy => extend_apply' _ _ _ hy
  have hfix : ∀ t, ∀ y ∉ e '' {z | ‖(z : ℂ)‖ < 1}, Ψ (t, y) = y := fun t y hy => by
    by_cases h : y ∈ range e
    · obtain ⟨z, rfl⟩ := h
      rw [hin, hAs]
      exact le_antisymm (mem_closedBall_zero_iff.1 z.2)
        (not_lt.1 fun h => hy ⟨z, h, rfl⟩)
    · exact hout t y h
  have he' : IsClosedEmbedding e :=
    he.continuous.isClosedEmbedding he.injective
  refine ⟨Ψ, ?_, fun t => ⟨fun y y' h => ?_, fun y => ?_⟩, fun y => ?_, fun z => ?_, hfix⟩
  · have hcov : (univ ×ˢ range e) ∪ (univ ×ˢ (e '' {z | ‖(z : ℂ)‖ < 1})ᶜ) =
        (univ : Set (unitInterval × X)) := by
      rw [← prod_union, show range e ∪ (e '' {z | ‖(z : ℂ)‖ < 1})ᶜ = univ from
        eq_univ_of_forall fun y => or_iff_not_imp_right.2 fun h =>
          image_subset_range _ _ (not_not.1 h), univ_prod_univ]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_snd.congr fun p hp => hfix p.1 p.2 hp.2)
      (isClosed_univ.prod he'.isClosed_range) (isClosed_univ.prod ho.isClosed_compl)
    rw [continuousOn_iff_continuous_domRestrict]
    let φ : unitInterval × closedBall (0 : ℂ) 1 ≃ₜ ↥((univ : Set unitInterval) ×ˢ range e) :=
      ((Homeomorph.Set.univ unitInterval).symm.prodCongr he.toHomeomorph).trans
        (Homeomorph.Set.prod _ _).symm
    refine φ.isQuotientMap.continuous_iff.2 ?_
    have : ((univ : Set unitInterval) ×ˢ range e).domRestrict Ψ ∘ φ =
        fun q => e (A (unitInterval.symm q.1, q.2)) := funext fun q => hin q.1 q.2
    rw [this]
    exact he.continuous.comp (A.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
  · by_cases hy : y ∈ range e <;> by_cases hy' : y' ∈ range e
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨z', rfl⟩ := hy'
      simp only [hin] at h
      rw [(hAh _).injective (he.injective h)]
    · obtain ⟨z, rfl⟩ := hy
      simp only [hin, hout t y' hy'] at h
      exact absurd ⟨_, h⟩ hy'
    · obtain ⟨z', rfl⟩ := hy'
      simp only [hin, hout t y hy] at h
      exact absurd ⟨_, h.symm⟩ hy
    · simpa only [hout t y hy, hout t y' hy'] using h
  · by_cases hy : y ∈ range e
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨w, hw⟩ := (hAh (unitInterval.symm t)).surjective z
      exact ⟨e w, (hin t w).trans (congrArg e hw)⟩
    · exact ⟨y, hout t y hy⟩
  · by_cases hy : y ∈ range e
    · obtain ⟨z, rfl⟩ := hy
      rw [hin, unitInterval.symm_one, hA0]
    · exact hout 1 y hy
  · rw [hin, unitInterval.symm_zero, hA1]

variable {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- An injective continuous map of an open set of the plane into a Heegaard surface has an open
image. -/
theorem IsHeegaardSplitting.isOpen_image_of_injOn (h : IsHeegaardSplitting g H₁ H₂) {U : Set ℂ}
    (hU : IsOpen U) {f : ℂ → ↥(H₁ ∩ H₂)} (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨φ, hφ⟩ := StableMappingClass.BirmanCraggs.exists_chart_inter h (f z)
  let L : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  let V := U ∩ f ⁻¹' φ.source
  have hV : IsOpen V := hf.isOpen_inter_preimage hU φ.open_source
  have hopen : IsOpen ((fun w => L (φ (f w))) '' V) :=
    Complex.isOpen_image_of_continuousOn_of_injOn hV
      (L.continuous.comp_continuousOn
        (φ.continuousOn.comp (hf.mono inter_subset_left) fun w hw => hw.2))
      fun w hw w' hw' hww => hinj hw.1 hw'.1 (φ.injOn hw.2 hw'.2 (L.injective hww))
  have hmem : f z ∈ φ.source ∩ φ ⁻¹' (L ⁻¹' ((fun w => L (φ (f w))) '' V)) :=
    ⟨hφ, z, ⟨hz, hφ⟩, rfl⟩
  refine Filter.mem_of_superset
    ((φ.isOpen_inter_preimage (hopen.preimage L.continuous)).mem_nhds hmem) ?_
  rintro y ⟨hy, w, hw, hwy⟩
  exact ⟨w, hw.1, φ.injOn hw.2 hy (L.injective hwy)⟩

/-- An embedded closed disc of a Heegaard surface has an open interior there. -/
theorem IsHeegaardSplitting.isOpen_image_disc (h : IsHeegaardSplitting g H₁ H₂)
    {e : closedBall (0 : ℂ) 1 → ↥(H₁ ∩ H₂)} (he : IsEmbedding e) :
    IsOpen (e '' {z | ‖(z : ℂ)‖ < 1}) := by
  let r : ℂ → closedBall (0 : ℂ) 1 := fun w =>
    ⟨AlexanderTrick.radial w, AlexanderTrick.radial_mem w⟩
  have hr : Continuous r := AlexanderTrick.continuous_radial.subtype_mk _
  have hrw : ∀ z : closedBall (0 : ℂ) 1, r z = z := fun z =>
    Subtype.ext (AlexanderTrick.radial_of_norm_le (mem_closedBall_zero_iff.1 z.2))
  have := h.isOpen_image_of_injOn isOpen_ball (f := e ∘ r) (he.continuous.comp hr).continuousOn
    fun w hw w' hw' hww => by
      have := congrArg Subtype.val (he.injective hww)
      rwa [← show (r w : ℂ) = w from congrArg Subtype.val (hrw ⟨w, ball_subset_closedBall hw⟩),
        ← show (r w' : ℂ) = w' from congrArg Subtype.val (hrw ⟨w', ball_subset_closedBall hw'⟩)]
  convert this using 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, mem_ball_zero_iff.2 hz, congrArg e (hrw z)⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw,
      congrArg e (hrw ⟨w, ball_subset_closedBall hw⟩).symm⟩

omit [T2Space M] in
/-- Circles with the point sets of attaching circles are attaching circles. -/
theorem IsAttachingCircles.of_range_eq {γ γ' : Fin g → Circle → M}
    (h : IsAttachingCircles H₁ H₂ γ) (he : ∀ i, IsEmbedding (γ' i))
    (hr : ∀ i, range (γ' i) = range (γ i)) : IsAttachingCircles H₁ H₂ γ' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨he, fun i => hr i ▸ h2 i, fun i j hij => ?_, fun i => ?_, by simpa only [hr] using h5⟩
  · show Disjoint (range (γ' i)) (range (γ' j))
    rw [hr i, hr j]
    exact h3 hij
  obtain ⟨F, hF, hFH, hFH', hFγ⟩ := h4 i
  let φ : Circle ≃ₜ Circle := (he i).toHomeomorph.trans
    ((Homeomorph.setCongr (hr i)).trans (h1 i).toHomeomorph.symm)
  have hφ : ∀ u, γ i (φ u) = γ' i u := fun u =>
    congrArg Subtype.val ((h1 i).toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr (hr i)) ((he i).toHomeomorph u)))
  let ψ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun x => ⟨φ ⟨x, x.2⟩, (φ ⟨x, x.2⟩).2⟩
      invFun := fun x => ⟨φ.symm ⟨x, x.2⟩, (φ.symm ⟨x, x.2⟩).2⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (φ.symm_apply_apply ⟨x, x.2⟩) :)
      right_inv := fun x => Subtype.ext (congrArg Subtype.val (φ.apply_symm_apply ⟨x, x.2⟩) :)
      continuous_toFun := (continuous_subtype_val.comp
        (φ.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        (φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  let R := Homeomorph.radialExtensionClosedBall ψ
  refine ⟨F ∘ R, hF.comp R.isEmbedding, (range_comp_subset_range _ _).trans hFH, fun z => ?_,
    fun z u hz => ?_⟩
  · rw [Function.comp_apply, hFH', Homeomorph.coe_radialExtensionClosedBall,
      Homeomorph.norm_radialExtension]
  · rw [Function.comp_apply, hFγ (R z) (φ u) ?_, hφ]
    rw [Homeomorph.coe_radialExtensionClosedBall, hz]
    exact Homeomorph.radialExtension_of_mem_sphere ψ ⟨u, u.2⟩

/-- The circles of a diagram after the end at `0` of an isotopy of the surface to the identity,
given by their point sets. -/
theorem IsHeegaardDiagram.map_lower_isotopy {a a' b : Fin g → Circle → M}
    (h : IsHeegaardDiagram g H₁ H₂ a b) {Ψ : unitInterval × ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}
    (hΨ : Continuous Ψ) (hbij : ∀ t, Bijective fun y => Ψ (t, y)) (h1 : ∀ y, Ψ (1, y) = y)
    (ha' : ∀ i, IsEmbedding (a' i))
    (hrange : ∀ i, range (a' i) =
      (fun y => ((Ψ (0, y) : ↥(H₁ ∩ H₂)) : M)) '' (Subtype.val ⁻¹' range (a i))) :
    IsHeegaardDiagram g H₁ H₂ a' b := by
  obtain ⟨hs, ha, hb⟩ := isHeegaardDiagram_iff.1 h
  obtain ⟨e, he₁, he₂, he⟩ := hs.exists_homeomorph_of_isotopy hΨ hbij h1
  have hmoved := ha.image e
  rw [he₁, he₂] at hmoved
  refine isHeegaardDiagram_iff.2 ⟨hs, hmoved.of_range_eq ha' fun i => ?_, hb⟩
  rw [range_comp, hrange]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, he y⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, h.lower_subset i hy⟩, hy, (he _).symm⟩

/-- **An arc of a lower circle moved in a disc of the surface.** The circle `c` crosses the disc
`e` in the arc `L` between two points of its boundary, the other lower circles miss the open
disc. With another such arc `L'` with the same ends for `L` the diagram stays one. -/
theorem IsHeegaardDiagram.replace_arc {a a' b : Fin g → Circle → M}
    (h : IsHeegaardDiagram g H₁ H₂ a b) {e : closedBall (0 : ℂ) 1 → M} (he : IsEmbedding e)
    (hsub : range e ⊆ H₁ ∩ H₂) (c : Fin g) {L L' : Set ℂ} {p q : ℂ} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hL : IsArc L p q) (hL' : IsArc L' p q) (hLb : L ⊆ ball 0 1 ∪ {p, q})
    (hL'b : L' ⊆ ball 0 1 ∪ {p, q})
    (hcut : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → (e z ∈ range (a c) ↔ (z : ℂ) ∈ L))
    (hcut' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → (e z ∈ range (a' c) ↔ (z : ℂ) ∈ L'))
    (hother : ∀ i, i ≠ c → ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → e z ∉ range (a i) ∧ e z ∉ range (a' i))
    (ha' : ∀ i, IsEmbedding (a' i))
    (hout : ∀ i, range (a' i) \ e '' {z | ‖(z : ℂ)‖ < 1} =
      range (a i) \ e '' {z | ‖(z : ℂ)‖ < 1}) :
    IsHeegaardDiagram g H₁ H₂ a' b := by
  let e' : closedBall (0 : ℂ) 1 → ↥(H₁ ∩ H₂) := fun z => ⟨e z, hsub (mem_range_self z)⟩
  have he' : IsEmbedding e' := he.codRestrict _ fun z => hsub (mem_range_self z)
  obtain ⟨k, hk, hkL⟩ := exists_homeomorph_closedBall_of_crosscuts hp hq hL hL' hLb hL'b
  obtain ⟨Ψ, hΨ, hbij, h1, hΨe, hfix⟩ :=
    exists_isotopy_of_disc he' (h.isHeegaardSplitting.isOpen_image_disc he') k hk
  have hkball : ∀ z, ‖(k z : ℂ)‖ < 1 ↔ ‖(z : ℂ)‖ < 1 := fun z => by
    have hz : ∀ w : closedBall (0 : ℂ) 1, ¬ ‖(w : ℂ)‖ < 1 ↔ ‖(w : ℂ)‖ = 1 := fun w =>
      ⟨fun hw => le_antisymm (mem_closedBall_zero_iff.1 w.2) (not_lt.1 hw),
        fun hw => hw.not_lt⟩
    refine not_iff_not.1 ((hz _).trans (Iff.trans ?_ (hz z).symm))
    exact ⟨fun hw => k.injective (hk _ hw) ▸ hw, fun hw => by rwa [hk z hw]⟩
  refine h.map_lower_isotopy hΨ hbij h1 ha' fun i => ?_
  -- off the open disc nothing moves, in it the arc goes to the other one
  have hball : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∈ e '' {z | ‖(z : ℂ)‖ < 1} ↔
      y ∈ e' '' {z | ‖(z : ℂ)‖ < 1} := fun y =>
    ⟨fun ⟨z, hz, hzy⟩ => ⟨z, hz, Subtype.ext hzy⟩, fun ⟨z, hz, hzy⟩ => ⟨z, hz, hzy ▸ rfl⟩⟩
  have hin : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → (e (k z) ∈ range (a' i) ↔ e z ∈ range (a i)) := fun z hz => by
    by_cases hi : i = c
    · subst hi
      rw [hcut' _ ((hkball z).2 hz), hcut z hz, hkL]
    · exact iff_of_false (hother i hi _ ((hkball z).2 hz)).2 (hother i hi z hz).1
  ext x
  constructor
  · intro hx
    by_cases hxb : x ∈ e '' {z | ‖(z : ℂ)‖ < 1}
    · obtain ⟨w, hw, rfl⟩ := hxb
      obtain ⟨z, rfl⟩ := k.surjective w
      exact ⟨e' z, (hin z ((hkball z).1 hw)).1 hx, congrArg Subtype.val (hΨe z)⟩
    · have hxa : x ∈ range (a i) := ((hout i).subset ⟨hx, hxb⟩).1
      refine ⟨⟨x, h.lower_subset i hxa⟩, hxa, ?_⟩
      show ((Ψ (0, _) : ↥(H₁ ∩ H₂)) : M) = x
      rw [hfix 0 _ fun hy => hxb ((hball _).2 hy)]
  · rintro ⟨y, hy, rfl⟩
    by_cases hyb : y ∈ e' '' {z | ‖(z : ℂ)‖ < 1}
    · obtain ⟨z, hz, rfl⟩ := hyb
      show ((Ψ (0, e' z) : ↥(H₁ ∩ H₂)) : M) ∈ _
      rw [hΨe]
      exact (hin z hz).2 hy
    · show ((Ψ (0, y) : ↥(H₁ ∩ H₂)) : M) ∈ _
      rw [hfix 0 y hyb]
      exact ((hout i).superset ⟨hy, fun h => hyb ((hball y).1 h)⟩).1

end Manifold3
