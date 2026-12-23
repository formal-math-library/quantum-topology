/-
A returning segment between two surfaces of a manifold without boundary is a filled pinch.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Neighbours
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Push
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.PiTwo
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushEdge

/-!
# A returning segment is filled

Two compact two-sided π₁-injective closed surfaces, with any number of components, cross in
π₁-injective circles in a manifold without boundary, which need not be compact: the interior of a
compact one will do.  A segment of the second between points of the first whose paths between
these points are homotopic into the first bounds with a part of the first a pinched product.

## Main results

* `NormalSurfaces.TorusPosition.exists_filling_of_segment`
-/

noncomputable section

open Set Function Topology Filter Canon
open scoped Manifold ContDiff Topology.Homotopy unitInterval

namespace NormalSurfaces.TorusPosition

/-- The returns from the ways out of `S` hold in a subtype that is the whole space. -/
theorem returns_preimage_val {X : Type*} [TopologicalSpace X] {q : X → Prop} (hq : ∀ x, q x)
    {S : Set X} (hback : ∀ s ∈ S, ∀ (y : X) (θ : Path s y), (∀ t : I, t ≠ 0 → θ t ∉ S) →
      ∃ s' ∈ S, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ S) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ S) ∧ (θ.trans θ'.symm).Homotopic η) :
    ∀ s ∈ (Subtype.val ⁻¹' S : Set (Subtype q)), ∀ (y : Subtype q) (θ : Path s y),
      (∀ t : I, t ≠ 0 → θ t ∉ Subtype.val ⁻¹' S) →
      ∃ s' ∈ (Subtype.val ⁻¹' S : Set (Subtype q)), ∃ θ' : Path s' y,
        (∀ t : I, t ≠ 0 → θ' t ∉ Subtype.val ⁻¹' S) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ Subtype.val ⁻¹' S) ∧ (θ.trans θ'.symm).Homotopic η := by
  intro s hs y θ hθ
  obtain ⟨s', hs', θ', hθ', hne⟩ := hback s hs y (θ.map continuous_subtype_val)
    fun t ht h' => hθ t ht h'
  refine ⟨⟨s', hq s'⟩, hs', (θ'.map (f := fun x => (⟨x, hq x⟩ : Subtype q))
    (continuous_id.subtype_mk _)).cast rfl rfl, fun t ht h' => hθ' t ht h',
    fun ⟨η, hη, hh⟩ => hne ⟨η.map continuous_subtype_val, hη, ?_⟩⟩
  have := hh.map ⟨Subtype.val, continuous_subtype_val⟩
  simp only [ContinuousMap.coe_mk, Path.map_trans, ← Path.map_symm] at this
  exact this

/-- Loops of a set carried into another in a subtype that is the whole space are so carried in
the space. -/
theorem exists_loops_carried_of_subtype {X : Type*} [TopologicalSpace X] {q : X → Prop}
    (hq : ∀ x, q x) {A K : Set X} {z s : X}
    (hδ : ∃ δ : Path (⟨z, hq z⟩ : Subtype q) ⟨s, hq s⟩,
      ∀ l : Path (⟨s, hq s⟩ : Subtype q) ⟨s, hq s⟩,
      (∀ t, l t ∈ Subtype.val ⁻¹' A) → ∃ θ : Path (⟨z, hq z⟩ : Subtype q) ⟨z, hq z⟩,
        (∀ t, θ t ∈ Subtype.val ⁻¹' K) ∧ ((δ.trans l).trans δ.symm).Homotopic θ) :
    ∃ δ : Path z s, ∀ l : Path s s, (∀ t, l t ∈ A) →
      ∃ θ : Path z z, (∀ t, θ t ∈ K) ∧ ((δ.trans l).trans δ.symm).Homotopic θ := by
  obtain ⟨δ, hδ⟩ := hδ
  refine ⟨δ.map continuous_subtype_val, fun l hl => ?_⟩
  obtain ⟨θ, hθ, hh⟩ := hδ ((l.map (f := fun x => (⟨x, hq x⟩ : Subtype q))
    (continuous_id.subtype_mk _)).cast rfl rfl) fun t => hl t
  refine ⟨θ.map continuous_subtype_val, hθ, ?_⟩
  have := hh.map ⟨Subtype.val, continuous_subtype_val⟩
  simp only [ContinuousMap.coe_mk, Path.map_trans, ← Path.map_symm] at this
  exact this

/-- A segment of `T` between points of `S` whose paths between rim points are homotopic into `S`
is, with a connected part of `S`, a filled pinch of the crossing, if the ways out of `S` on each
side come back otherwise and the segment carries the group of no component of `S` off it. -/
theorem exists_filling_of_segment {X : Type} [TopologicalSpace X] [T2Space X]
    [SigmaCompactSpace X] [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsManifold (𝓡 3) ∞ X] (o : ManifoldOrientation (𝓡 3) X)
    (hB : Chartwise.SpheresBoundBalls (univ : Set X))
    (hπ₂ : ∀ x, Subsingleton (π_ 2 X x)) {S T : Set X} (hSts : IsTwoSided S) (hSc : IsCompact S)
    (hSint : manifoldInterior 2 S = univ) (hSinj : IsPi1Injective S)
    (hTts : IsTwoSided T) (hTc : IsCompact T)
    (hTint : manifoldInterior 2 T = univ) (hTinj : IsPi1Injective T)
    (hback : ∀ s ∈ S, ∀ (y : X) (θ : Path s y), (∀ t : I, t ≠ 0 → θ t ∉ S) →
      ∃ s' ∈ S, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ S) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ S) ∧ (θ.trans θ'.symm).Homotopic η)
    (C : Crossing S T univ)
    (hcirc : ∀ p ∈ S ∩ T ∩ univ,
      ∃ γ : C(Circle, X), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ T ∩ univ)
    (hinj : IsPi1Injective (S ∩ T)) {y₀ z₁ : X} (hy₀ : y₀ ∈ T \ S)
    (hz₁ : z₁ ∈ closure (pathComponentIn (T \ S) y₀) ∩ S)
    (hpaths : ∀ z ∈ closure (pathComponentIn (T \ S) y₀) ∩ S,
      ∀ z' ∈ closure (pathComponentIn (T \ S) y₀) ∩ S, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (T \ S) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ S) ∧ θ.Homotopic η)
    (hthick : ∀ s ∈ S, Disjoint (pathComponentIn S s) (closure (pathComponentIn (T \ S) y₀)) →
      IsPi1Injective (closure (pathComponentIn (T \ S) y₀)) →
      (∃ b, JoinedIn T z₁ b ∧ b ∉ closure (pathComponentIn (T \ S) y₀)) →
      ¬ ∃ δ : Path z₁ s, ∀ l : Path s s, (∀ t, l t ∈ S) → ∃ θ : Path z₁ z₁,
        (∀ t, θ t ∈ closure (pathComponentIn (T \ S) y₀)) ∧
          ((δ.trans l).trans δ.symm).Homotopic θ) :
    ∃ (C' : Crossing S T univ) (P : C'.Pinch) (f : (S ∩ univ : Set X) × ℝ → X),
      P.IsFilling f ∧ Subtype.val '' P.part = f '' P.region ∩ S ∧
        Subtype.val '' P.rim = closure (pathComponentIn (T \ S) y₀) ∩ S ∧
        (∀ z ∈ closure (pathComponentIn (T \ S) y₀) ∩ S,
          ∃ b, JoinedIn T z b ∧ b ∉ closure (pathComponentIn (T \ S) y₀)) ∧
        IsSegmentRegion S (closure (pathComponentIn (T \ S) y₀)) (f '' P.region) := by
  let h : X → ℝ := fun _ => 1
  have hpos : ∀ x, 0 < h x := fun _ => one_pos
  let e : {x // 0 ≤ h x} ≃ₜ X :=
    (Homeomorph.setCongr (eq_univ_of_forall fun x => (hpos x).le)).trans (Homeomorph.Set.univ X)
  have he : ∀ A : Set X, Subtype.val ⁻¹' A = e.symm '' A := fun A =>
    (congrFun e.image_symm A).symm
  have hval : ∀ A : Set {x // 0 ≤ h x}, Subtype.val '' A = e '' A := fun A => rfl
  have hint : manifoldInterior 3 {x // 0 ≤ h x} = univ := by
    rw [← image_manifoldInterior e.symm, manifoldInterior_eq_univ_of_chartedSpace,
      image_univ_of_surjective e.symm.surjective]
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
  have : SecondCountableTopology {x // 0 ≤ h x} := e.isInducing.secondCountableTopology
  have hM := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint
  have hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0} := by
    rw [manifoldBoundary_eq_empty_iff.2 hint]
    exact (eq_empty_of_forall_notMem fun x hx => (hpos x.1).ne' hx).symm
  have : ConnectedSpace {x // 0 ≤ h x} := e.symm.surjective.connectedSpace e.symm.continuous
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace {x // 0 ≤ h x} := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : {x // 0 ≤ h x}, ∃ U ∈ 𝓝 x, ∀ (b : {x // 0 ≤ h x}) (l : Path b b),
      range l ⊆ U → l.Homotopic (Path.refl b) :=
    letI := hM.atlas
    fun x => exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) x
  have hπ : ∀ x, Subsingleton (π_ 2 {x // 0 ≤ h x} x) := fun x =>
    subsingleton_piTwo_of_homeomorph e.symm (hπ₂ _)
  obtain ⟨D, hD⟩ := (hSts.image e.symm).exists_twoSidedCut (hSc.image e.symm.continuous)
  obtain ⟨D', hD'⟩ := (hTts.image e.symm).exists_twoSidedCut (hTc.image e.symm.continuous)
  rw [← he] at hD hD'
  have hsurf : ∀ {A : Set X}, manifoldInterior 2 A = univ →
      IsTopologicalManifoldWithBoundary 2 ↥(Subtype.val ⁻¹' A : Set {x // 0 ≤ h x}) :=
    fun {A} hA => (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hA).of_homeomorph
      ((e.symm.image A).trans (Homeomorph.setCongr (he A).symm))
  have hcharts : ∀ {A : Set X}, manifoldInterior 2 A = univ → HasPlaneCharts ↥(A ∩ univ) :=
    fun {A} hA => (hasPlaneCharts_of_manifoldInterior_eq_univ hA).of_isOpenEmbedding
      (Homeomorph.setCongr (inter_univ A)).isOpenEmbedding
  -- paths in the manifold and in the side
  let i : X → {x // 0 ≤ h x} := fun x => ⟨x, (hpos x).le⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  have hdown : ∀ {a b : {x // 0 ≤ h x}} {p q : Path a b},
      (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val) → p.Homotopic q :=
    fun hh => hh.map ⟨i, hi⟩
  have hE : {x : {x // 0 ≤ h x} | h x.1 = 0} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => (hpos x.1).ne' hx
  have hP : pathComponentIn (Subtype.val ⁻¹' T \ Subtype.val ⁻¹' S : Set {x // 0 ≤ h x}) (i y₀) =
      Subtype.val ⁻¹' pathComponentIn (T \ S) y₀ := Set.ext fun x =>
    ⟨fun ⟨γ, hγ⟩ => ⟨γ.map continuous_subtype_val, hγ⟩,
      fun ⟨γ, hγ⟩ => ⟨(γ.map hi).cast rfl rfl, hγ⟩⟩
  have hK : closure (pathComponentIn (Subtype.val ⁻¹' T \ Subtype.val ⁻¹' S :
      Set {x // 0 ≤ h x}) (i y₀)) = Subtype.val ⁻¹' closure (pathComponentIn (T \ S) y₀) := by
    rw [hP, he, he, e.symm.image_closure]
  obtain ⟨C', -, P, f, hf, W, hfW, hpart, hrim, -, hout, hseg⟩ :=
    exists_filling_of_returning (h := h) (D := D) (D' := D') o continuous_const hM hbd hπ
      (show Chartwise.SpheresBoundBalls {x | 0 < h x} by
        rwa [show {x | 0 < h x} = univ from eq_univ_of_forall hpos])
      (hD.symm ▸ hsurf hSint) (hD'.symm ▸ hsurf hTint)
      (hD.symm ▸ he S ▸ hSinj.image e.symm) (hD'.symm ▸ he T ▸ hTinj.image e.symm)
      (by rw [hE, inter_empty]; exact empty_subset _)
      (exists_adj_ne_of_returns hloc D (hD.symm ▸
        returns_preimage_val (fun x => (hpos x).le) hback))
      (O := univ) (S' := S) (T' := T) (fun x _ => trivial) hD.symm hD'.symm (hcharts hSint)
      (hcharts hTint) hcirc (C := C)
      ⟨fun q => (hpos q.1).le, by
        convert isClopen_empty using 1
        exact eq_empty_of_forall_notMem fun q hq => (hpos q).ne' hq,
        fun q h0 => absurd h0 (hpos q).ne'⟩
      (by rw [hE, sdiff_empty, hD, hD', ← preimage_inter, he]; exact hinj.image e.symm)
      (y₀ := i y₀) (by rw [hD, hD']; exact hy₀) (z₁ := i z₁)
      (by rw [hD, hD', hK]; exact hz₁)
      (fun z hz z' hz' θ hθ => by
        rw [hD, hD', hK] at hz hz'
        obtain ⟨η, hη, hh⟩ := hpaths z ⟨hz.1, hz.2⟩ z' ⟨hz'.1, hz'.2⟩
          (θ.map continuous_subtype_val) (fun t => by
            have := hθ t
            rwa [hD, hD', hK] at this)
        refine ⟨(η.map hi).cast rfl rfl, fun t => hD.ge (hη t), hdown ?_⟩
        convert hh using 1
        exact Path.ext rfl)
      (fun s hs hd hKi hb hδ => by
        simp only [hD, hD', hK] at hs hd hKi hb hδ
        rw [he] at hKi
        obtain ⟨b, ⟨γ, hγ⟩, hb'⟩ := hb (hpos z₁).ne'
        exact hthick s hs (disjoint_left.2 fun x ⟨γ, hγ⟩ hxK => hd.le_bot
          (show i x ∈ _ ∩ _ from ⟨⟨(γ.map hi).cast rfl rfl, hγ⟩, hxK⟩))
          (by simpa [image_image] using hKi.image e)
          ⟨b.1, ⟨γ.map continuous_subtype_val, hγ⟩, hb'⟩
          (exists_loops_carried_of_subtype (fun x => (hpos x).le) hδ))
  have hr : ∀ A : Set X, Subtype.val '' (Subtype.val ⁻¹' A : Set {x // 0 ≤ h x}) = A := fun A =>
    image_preimage_eq _ fun x => ⟨i x, rfl⟩
  rw [hD, hD', hK] at hrim
  rw [hD] at hpart
  refine ⟨C', P, f, hf, ?_, ?_, fun z hz => ?_, ?_⟩
  · rw [hpart, hfW, image_inter Subtype.val_injective, hr]
  · rw [hrim, ← preimage_inter, hr]
  · rw [hD, hD', hK] at hout
    obtain ⟨b, ⟨γ, hγ⟩, hb⟩ := hout (i z) hz (hpos z).ne'
    exact ⟨b.1, ⟨γ.map continuous_subtype_val, hγ⟩, hb⟩
  · have h1 := hseg.image e
    rwa [← hval, ← hval, ← hval, hD, hD', hK, hr, hr, ← hfW] at h1

end NormalSurfaces.TorusPosition

end
