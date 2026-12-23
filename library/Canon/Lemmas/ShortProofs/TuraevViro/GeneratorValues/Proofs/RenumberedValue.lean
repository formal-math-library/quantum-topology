/-
Values of bands on surfaces renumbered by their labels.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandRelabelling
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.ClassStable
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereJoined
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineTransport
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Renumber
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.RenumberedSurface

/-!
# The value of a band on a renumbered surface

A triangulated surface with an injective labelling of its vertices has a renumbered copy with a
strictly monotone labelling: the same simplices at the same points.  When the labels are monotone
on the circles and along the labelled edges, the states of the two correspond by the relabelling,
and the value of a band on the one is its value on the other.

## Main results

* `isSpineMap_labelledEdges`: the labelled edges of the copy.
* `hasBandValue_of_relabelling`: the value carried to a copy.
* `exists_hasBandValue_strictMono`: the copy with monotone labels, with the value.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open Set TuraevViro.Surfaces
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Labels

variable {V : Type*} [LinearOrder V] {n n' : ℕ} {κ κ' : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : κ → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : κ' → Fin n'}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {τ : Fin n ≃ Fin n'} {e : κ ≃ κ'}
  (hrel : IsRelabelling S S' τ e) {ρ : Fin n → V} {ρ' : Fin n' → V}
  (hlab : ∀ a, ρ' (τ a) = ρ a) (hρ' : StrictMono ρ') {ΓV : Set (V × V)}
  (hord : ∀ a b, {a, b} ∈ K.faces → (ρ a, ρ b) ∈ ΓV → (a < b ↔ ρ a < ρ b))

include hlab hρ' hord

/-- The two ends of a labelled edge come in one order on the two surfaces. -/
theorem lt_iff_of_labelledEdges (d : K.Dart) (hd : d.edge ∈ labelledEdges K ρ ΓV) :
    (hrel.mapDart d).1.1 < (hrel.mapDart d).1.2 ↔ d.1.1 < d.1.2 := by
  have hτ : ∀ a b, τ a < τ b ↔ ρ a < ρ b := fun a b => by rw [← hlab a, ← hlab b, hρ'.lt_iff_lt]
  show τ d.1.1 < τ d.1.2 ↔ _
  rcases lt_or_gt_of_ne d.2.1 with hlt | hlt
  · have he : d.edge.1 = d.1 := congrArg Subtype.val (dif_pos hlt)
    exact (hτ _ _).trans (hord _ _ d.2.2 (by simpa [labelledEdges, he] using hd)).symm
  · have he : d.edge.1 = (d.1.2, d.1.1) := congrArg Subtype.val (dif_neg hlt.not_gt)
    have hlt' := (hord d.1.2 d.1.1 (Finset.pair_comm d.1.1 d.1.2 ▸ d.2.2)
      (by simpa [labelledEdges, he] using hd)).1 hlt
    exact iff_of_false ((hτ d.1.2 d.1.1).2 hlt').not_gt hlt.not_gt

/-- The labelled edges of the copy are the images of those of the surface. -/
theorem edge_mapDart_mem_labelledEdges (d : K.Dart) :
    (hrel.mapDart d).edge ∈ labelledEdges K' ρ' ΓV ↔ d.edge ∈ labelledEdges K ρ ΓV := by
  have key : ∀ d : K.Dart, d.1.1 < d.1.2 →
      ((hrel.mapDart d).edge ∈ labelledEdges K' ρ' ΓV ↔ d.edge ∈ labelledEdges K ρ ΓV) := by
    intro d hlt
    have he : d.edge.1 = d.1 := congrArg Subtype.val (dif_pos hlt)
    rcases lt_or_gt_of_ne (hrel.mapDart d).2.1 with h' | h'
    · have he' : (hrel.mapDart d).edge.1 = (τ d.1.1, τ d.1.2) := congrArg Subtype.val (dif_pos h')
      simp [labelledEdges, he, he', hlab]
    · have he' : (hrel.mapDart d).edge.1 = (τ d.1.2, τ d.1.1) :=
        congrArg Subtype.val (dif_neg h'.not_gt)
      have hρlt : ρ d.1.2 < ρ d.1.1 := by
        rw [← hlab, ← hlab]
        exact hρ' h'
      refine iff_of_false (fun hm => ?_) fun hm => ?_
      · have := (hord d.1.2 d.1.1 (Finset.pair_comm d.1.1 d.1.2 ▸ d.2.2)
          (by simpa [labelledEdges, he', hlab] using hm)).2 hρlt
        exact this.not_gt hlt
      · have := (hord _ _ d.2.2 (by simpa [labelledEdges, he] using hm)).1 hlt
        exact this.not_gt hρlt
  rcases lt_or_gt_of_ne d.2.1 with hlt | hlt
  · exact key d hlt
  · have h1 : d.edge = d.swap.edge := (Dart.edge_eq_iff _ _).2 (Or.inr rfl)
    have h2 : (hrel.mapDart d).edge = (hrel.mapDart d.swap).edge :=
      (Dart.edge_eq_iff _ _).2 (Or.inr rfl)
    rw [h1, h2]
    exact key d.swap hlt

/-- **The labelled edges of the copy are the same spine.** -/
theorem isSpineMap_labelledEdges {A : Set (K.OrdTriangle ⊕ κ)} {A' : Set (K'.OrdTriangle ⊕ κ')}
    (hA : ∀ f, f ∈ A ↔ hrel.cells.face f ∈ A') :
    IsSpineMap S.toMap A (labelledEdges K ρ ΓV) S'.toMap A' (labelledEdges K' ρ' ΓV)
      hrel.mapDart := by
  have hmem : ∀ d, S'.toMap.edge (hrel.mapDart d) ∈ labelledEdges K' ρ' ΓV ↔
      S.toMap.edge d ∈ labelledEdges K ρ ΓV :=
    edge_mapDart_mem_labelledEdges hrel hlab hρ' hord
  have hrot : ∀ m d, hrel.mapDart (S.toMap.rot^[m] d) = S'.toMap.rot^[m] (hrel.mapDart d) :=
    fun m d => (Function.Semiconj.iterate_right (f := hrel.mapDart) (ga := S.toMap.rot)
      (gb := S'.toMap.rot) (fun x => hrel.mapDart_rot x) m) d
  refine ⟨fun d hd => (hmem d).2 hd, fun d d' _ _ he => hrel.mapDart.injective he,
    fun d hd => ⟨hrel.mapDart.symm d, (hmem _).1 (by rwa [Equiv.apply_symm_apply]),
      hrel.mapDart.apply_symm_apply d⟩,
    fun d _ => hrel.cells.map_flip d,
    fun d _ => by rw [show S'.toMap.face (hrel.mapDart d) = hrel.cells.face (S.toMap.face d) from
      (hrel.cells.map_face d).symm, hA],
    fun d m _ _ hmin => ⟨m, (hrot _ _).symm, fun l hl he => hmin l hl ?_⟩⟩
  rw [← hrot] at he
  exact (hmem _).1 he

end Labels

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] [Nonempty Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']
  {σ : ι'' → ι} {V : Type*} [LinearOrder V] {ΓV : Set (V × V)} {jV : Rm → V × V}
  {N : BordismB.ClosedOrientedManifold 1} {p : ι → N.carrier}
  {S₀ S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {W : TwoBordism S₀ S}
  {T₀ : SurfaceTriangulation false S₀ p}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {T : SurfaceTriangulation false S p} {ρ : Fin T.triangulation.numVertices → V}

open Classical in
/-- **The value of a band carried to a renumbered copy.**  The copy has the simplices and points
of the surface, its labelling is the carried one and is strictly monotone, and the ends of the
labelled edges and the vertices on the circles keep their order. -/
theorem hasBandValue_of_relabelling (hD : D.1 ≠ 0) {T' : SurfaceTriangulation false S p}
    {τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices}
    (hrel : IsRelabelling T.closure T'.closure τ (Equiv.refl ι))
    (hfaces : ∀ s, s.image τ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces)
    (hpoint : ∀ (y : T.triangulation.complex.stdRealization)
      (y' : T'.triangulation.complex.stdRealization),
      (∀ a, (y' : Fin T'.triangulation.numVertices → ℝ) (τ a) =
        (y : Fin T.triangulation.numVertices → ℝ) a) →
      T'.triangulation.toHomeomorph y' = T.triangulation.toHomeomorph y)
    (hcirc : StrictMonoOn τ {a | T.OnCircles {a}})
    {ρ' : Fin T'.triangulation.numVertices → V} (hlab : ∀ a, ρ' (τ a) = ρ a)
    (hρ' : StrictMono ρ')
    (hord : ∀ a b, {a, b} ∈ T.triangulation.faces → (ρ a, ρ b) ∈ ΓV → (a < b ↔ ρ a < ρ b))
    (h : HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T ρ) :
    HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T' ρ' := by
  obtain ⟨j, hband, hs, hj, ⟨K⟩, hval⟩ := h
  let R := hrel.cells
  have hA : ∀ f, f ∈ {f | T.closure.colours Y f = none} ↔
      R.face f ∈ {f | T'.closure.colours Y f = none} := fun f => by
    show T.closure.colours (Y ∘ Equiv.refl ι) f = none ↔ _
    rw [hrel.colours_face Y f]
    rfl
  have hmem := edge_mapDart_mem_labelledEdges hrel hlab hρ' hord
  have hg := isSpineMap_labelledEdges hrel hlab hρ' hord hA
  have hori : ∀ d, T.closure.toMap.edge d ∈
      labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV →
        T.closure.orientation.1 d = T'.closure.orientation.1 (hrel.mapDart d) := fun d hd =>
    decide_eq_decide.2 (lt_iff_of_labelledEdges hrel hlab hρ' hord d.swap
      ((Dart.edge_eq_iff d d.swap).2 (Or.inr rfl) ▸ hd)).symm
  have h' : IsBandIn Sh T'.closure.toMap T'.closure.orientation T'.closure.base
      (T'.closure.colours Y)
      (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV)
      (hrel.mapDart ∘ j) fun i => Sum.inr (σ i) := by
    refine hband.map_spine hg (fun d hd => ?_) (fun d hd => (hori d hd).symm)
      (fun i i' he => hband.disc_injective (congrArg Sum.inr (Sum.inr_injective he)))
      (fun i => hband.colour_eq i) (fun f hf => ?_) fun i => ?_
    · obtain ⟨d, rfl⟩ := hrel.mapDart.surjective d
      show T'.closure.colours Y (T'.closure.toMap.face (R.dart d)) = none
      rw [← R.map_face]
      exact (hA _).1 (hband.cutRim.face_mem d fun he => hd ((hmem d).2 he))
    · rcases f with t | a
      · exact absurd rfl hf
      · obtain ⟨i, hi⟩ := hband.exists_disc (Sum.inr a) (Option.some_ne_none _)
        exact ⟨i, congrArg Sum.inr (Sum.inr_injective hi)⟩
    · refine Eq.trans ?_ (hrel.base_face Y (Sum.inr (σ i)) (Option.some_ne_none _)).symm
      exact congrArg T'.closure.base.1 (hrel.cells_face_inr (σ i)).symm
  obtain ⟨b₀⟩ := ‹Nonempty Rm›
  have hs' : h'.cutRim.IsCutSphere k C T'.closure.orientation T'.closure.base := by
    have hΓ : ∀ x, x ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ↔
        R.edge x ∈
          labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV := by
      intro x
      obtain ⟨d, rfl⟩ := T.closure.toMap.edge_surjective x
      rw [R.map_edge]
      exact (hmem d).symm
    let ε := cutRelabel (Rm := Rm) R hA
    refine (hasSphereValue_iff_of_joined (categoryDim_ne_zero k D.2 hD)
      (CombinatorialMapB.joined_of_equiv (.inr b₀) ε.symm (fun x => ?_) fun x => ?_) _ _
      (hband.cutRim.cutBase T.closure.base).2 (h'.cutRim.cutBase T'.closure.base).2).1 hs
    · refine ε.injective ?_
      rw [ε.apply_symm_apply, hband.cutRim.rot_cutRelabel R h'.cutRim hA hΓ (fun _ => rfl),
        ε.apply_symm_apply]
    · refine ε.injective ?_
      rw [ε.apply_symm_apply]
      refine Eq.trans ?_ (hband.cutRim.cutFlip_cutRelabel R h'.cutRim hA hΓ (fun _ => rfl)
        (ε.symm x)).symm
      rw [ε.apply_symm_apply]
      rfl
  obtain ⟨K', hK'⟩ := Pieces.exists_renumberedCylinder k r D Y hrel hfaces hpoint hcirc K
  refine ⟨hrel.mapDart ∘ j, h', hs', fun b => ?_, ⟨K'⟩, fun K₂ gr θ => ?_⟩
  · rw [← hj b]
    exact Prod.ext (hlab _) (hlab _)
  · rw [TVInvariance.map_eq_map Y r D hD K₂ K', hK', ← hval K gr θ]
    refine LinearMap.ext fun x => ?_
    exact IsBandIn.bandFunctional_relabelling ⟨r.1, r.2.1⟩ R (hrel.colours_face Y)
      (hrel.base_face Y) r.2.2.1 (fun e => by
        obtain ⟨d, rfl⟩ := T.closure.toMap.edge_surjective e
        rw [R.map_edge]
        exact (hmem d).symm)
      (fun _ => rfl) hori hband h' (fun i => hrel.cells_face_inr _) hs hs' (b₀ := b₀)
      ((hrel.mapDart (j b₀)).2.1) gr θ D.1⁻¹ (K.relative.map k Y r D x)

open Classical in
/-- **A copy with monotone labels, with the value of the band.**  For an injective labelling that
is monotone on the circles and along the labelled edges, some renumbering of the surface makes the
labelling strictly monotone and keeps the simplices, the points, the positive triangles and the
value of the band. -/
theorem exists_hasBandValue_strictMono (hD : D.1 ≠ 0) (hρ : Function.Injective ρ)
    (hcirc : StrictMonoOn ρ {a | T.OnCircles {a}})
    (hord : ∀ a b, {a, b} ∈ T.triangulation.faces → (ρ a, ρ b) ∈ ΓV → (a < b ↔ ρ a < ρ b))
    (h : HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T ρ) :
    ∃ (T' : SurfaceTriangulation false S p)
      (τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices),
      IsRelabelling T.closure T'.closure τ (Equiv.refl ι) ∧
      (∀ s, s.image τ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces) ∧
      (∀ (y : T.triangulation.complex.stdRealization)
        (y' : T'.triangulation.complex.stdRealization),
        (∀ a, (y' : Fin T'.triangulation.numVertices → ℝ) (τ a) =
          (y : Fin T.triangulation.numVertices → ℝ) a) →
        T'.triangulation.toHomeomorph y' = T.triangulation.toHomeomorph y) ∧
      (∀ a b c, T'.triangulation.IsPositiveOrdering S.orientation ![τ a, τ b, τ c] ↔
        T.triangulation.IsPositiveOrdering S.orientation ![a, b, c]) ∧
      SurfaceTriangulation.IsCircleMap T T' τ ∧
      StrictMono (ρ ∘ τ.symm) ∧
      HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T' (ρ ∘ τ.symm) := by
  set q := Tuple.sort ρ
  have hq : StrictMono (ρ ∘ q) :=
    (Tuple.monotone_sort ρ).strictMono_of_injective (hρ.comp q.injective)
  obtain ⟨T', τ, hτ, hrel, hfaces, hpoint, hpos⟩ := exists_renumberedSurface T q.symm
  have hle : ∀ a b, τ a ≤ τ b ↔ ρ a ≤ ρ b := fun a b => by
    rw [hτ, ← hq.le_iff_le]
    simp
  have hρ' : StrictMono (ρ ∘ τ.symm) := fun x y hxy => by
    refine lt_of_not_ge fun hle' => hxy.not_ge ?_
    simpa using (hle (τ.symm y) (τ.symm x)).2 hle'
  have hcircτ : StrictMonoOn τ {a | T.OnCircles {a}} := fun a ha b hb hab =>
    lt_of_not_ge fun hba => (hcirc ha hb hab).not_ge ((hle b a).1 hba)
  exact ⟨T', τ, hrel, hfaces, hpoint, hpos,
    Pieces.isCircleMap_renumbering hfaces hpoint hcircτ, hρ',
    hasBandValue_of_relabelling Y r D hD hrel hfaces hpoint hcircτ (fun a => by simp) hρ' hord h⟩

end ShortProofs.TuraevViroExtended
