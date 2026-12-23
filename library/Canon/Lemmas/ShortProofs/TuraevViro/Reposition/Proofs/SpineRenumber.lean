/-
A surface with paths and the value of a band along their spine, renumbered by labels.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.RenumberedValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineCells
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.PathSpine
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SlidSpine

/-!
# Paths and their spine renumbered

A triangulated sphere with holes has a band along a full spine of paths and circles, and labels
which are monotone on the circles and along the steps of the paths.  The renumbering with strictly
monotone labels keeps the spine, the paths, their curves and the value of the band.

## Main results

* `exists_renumbered_paths`: the statement.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open Set Function TuraevViro.Surfaces
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)
open scoped Manifold unitInterval

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] [Nonempty Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']
  {idx : ι'' → ι} {V : Type*} [LinearOrder V] {ΓV : Set (V × V)} {jV : Rm → V × V}
  {N : BordismB.ClosedOrientedManifold 1} {p : ι → N.carrier}
  {S₀ S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {W : TwoBordism S₀ S}
  {T₀ : SurfaceTriangulation false S₀ p}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {T : SurfaceTriangulation false S p} {ρ : Fin T.triangulation.numVertices → V}
  {N' : ℕ} {m : Fin N' → ℕ}

/-- Renumbering carries the broken line to that of the renumbered path. -/
theorem pathPoint_renumber {n n' M : ℕ} (τ : Fin n ≃ Fin n') (v : Fin (M + 1) → Fin n) (t : ℝ)
    (a : Fin n) : pathPoint (τ ∘ v) t (τ a) = pathPoint v t a := by
  simp [pathPoint, Finset.sum_apply, Pi.single_apply, τ.injective.eq_iff]

open Classical in
/-- **Paths and the value on their spine, renumbered.** -/
theorem exists_renumbered_paths [Nonempty ι] [T2Space S.carrier] [PreconnectedSpace S.carrier]
    (hD : D.1 ≠ 0) (hρ : Function.Injective ρ)
    (hcirc : StrictMonoOn ρ {a | T.OnCircles {a}})
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} ∧
      e.2 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x})
    (hm : ∀ l, 0 < m l) {v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices}
    (hve : ∀ l (a : Fin (m l)),
      ∃ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ∧
        d.1 = (v l a.castSucc, v l a.succ))
    (hcov : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV →
      (∃ l, ∃ a : Fin (m l),
        ({d.1.1, d.1.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      T.OnCircles {d.1.1, d.1.2})
    {α : Fin N' → ℝ → S.carrier}
    (hαv : ∀ l,
      IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    (hord : ∀ a b, (T.OnCircles {a} ∧ T.OnCircles {b}) ∨
      (∃ l, ∃ c : Fin (m l), (a = v l c.castSucc ∧ b = v l c.succ) ∨
        (b = v l c.castSucc ∧ a = v l c.succ)) → (a < b ↔ ρ a < ρ b))
    (h : HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T ρ) :
    ∃ (T' : SurfaceTriangulation false S p)
      (τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices),
      SurfaceTriangulation.IsCircleMap T T' τ ∧ StrictMono (ρ ∘ τ.symm) ∧
      HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T' (ρ ∘ τ.symm) ∧
      IsFullSpine T'.closure.toMap (range Sum.inl)
        (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex (ρ ∘ τ.symm) ΓV) ∧
      IsSphereSpine T'.closure.toMap (range Sum.inl)
        (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex (ρ ∘ τ.symm) ΓV) ∧
      (∀ e ∈ ΓV, e.1 ∈ (ρ ∘ τ.symm) '' {x | OnSpine T'.closure.toMap
          (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex (ρ ∘ τ.symm) ΓV)
            x} ∧
        e.2 ∈ (ρ ∘ τ.symm) '' {x | OnSpine T'.closure.toMap
          (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex (ρ ∘ τ.symm) ΓV)
            x}) ∧
      (∀ l (a : Fin (m l)),
        ∃ d : T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex
            (ρ ∘ τ.symm) ΓV ∧ d.1 = (τ (v l a.castSucc), τ (v l a.succ))) ∧
      (∀ d : T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex
          (ρ ∘ τ.symm) ΓV →
        (∃ l, ∃ a : Fin (m l),
          ({d.1.1, d.1.2} : Finset _) = {τ (v l a.castSucc), τ (v l a.succ)}) ∨
        T'.OnCircles {d.1.1, d.1.2}) ∧
      ∀ l, IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph
        (τ ∘ v l) (α l) := by
  have hsingle : ∀ {a b}, T.OnCircles {a, b} → T.OnCircles {a} :=
    fun {a b} ⟨x, y, hxy, hpos⟩ =>
      ⟨x, y, hxy, fun z hz => hpos z (by simp [Finset.mem_singleton.1 hz])⟩
  have hord' : ∀ a b, {a, b} ∈ T.triangulation.faces → (ρ a, ρ b) ∈ ΓV →
      (a < b ↔ ρ a < ρ b) := by
    intro a b hab hmem
    rcases eq_or_ne a b with rfl | hne
    · simp
    obtain ⟨⟨x, hx, hxa⟩, y, hy, hyb⟩ := hΓV _ hmem
    obtain rfl := hρ hxa
    obtain rfl := hρ hyb
    let d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart := ⟨(x, y), hne, hab⟩
    rcases hcov d (hfull.mem_of_onSpine d hx hy) with ⟨l, c, e⟩ | e
    · refine hord x y (Or.inr ⟨l, c, ?_⟩)
      have e' : ({x, y} : Set _) = {v l c.castSucc, v l c.succ} := by
        have e₂ := Finset.coe_inj.2 e
        simp only [Finset.coe_insert, Finset.coe_singleton] at e₂
        exact e₂
      rcases Set.pair_eq_pair_iff.1 e' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [Or.inl ⟨h₁, h₂⟩, Or.inr ⟨h₂, h₁⟩]
    · exact hord x y (Or.inl ⟨hsingle e, hsingle (Finset.pair_comm x y ▸ e)⟩)
  obtain ⟨T', τ, hrel, hfaces, hpoint, -, hφ, hρ', h'⟩ :=
    exists_hasBandValue_strictMono Y r D hD hρ hcirc hord' h
  have hlab : ∀ a, (ρ ∘ τ.symm) (τ a) = ρ a := fun a => by simp
  have hmem := edge_mapDart_mem_labelledEdges hrel hlab hρ' hord'
  let R := hrel.cells
  have hA : ∀ f, f ∈ range (Sum.inl (β := ι)) ↔ R.face f ∈ range (Sum.inl (β := ι)) := by
    rintro (t | i)
    · obtain ⟨t', e⟩ := hrel.exists_mapFaceFun_inl t
      exact iff_of_true ⟨t, rfl⟩ ⟨t', e.symm⟩
    · rw [hrel.cells_face_inr]
      simp
  have hΓ : ∀ e, e ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ↔
      R.edge e ∈ labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex
        (ρ ∘ τ.symm) ΓV := by
    intro e
    obtain ⟨d, rfl⟩ := T.closure.toMap.edge_surjective e
    rw [R.map_edge]
    exact (hmem d).symm
  obtain ⟨hconn, hχ⟩ := sphere_of_isSphereSpine hs T'
  have hon : ∀ {x}, OnSpine T.closure.toMap
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x →
      OnSpine T'.closure.toMap (labelledEdges
        T'.triangulation.complex.toPreAbstractSimplicialComplex (ρ ∘ τ.symm) ΓV) (τ x) :=
    fun {x} hx => (onSpine_map_cells_iff R hΓ x).2 hx
  refine ⟨T', τ, hφ, hρ', h', hfull.map_cells R hA hΓ, hs.map_cells R hA hΓ hconn hχ,
    fun e he => ?_, fun l a => ?_, fun d hd => ?_, fun l t ht => ?_⟩
  · obtain ⟨⟨x, hx, ex⟩, y, hy, ey⟩ := hΓV e he
    exact ⟨⟨τ x, hon hx, (hlab x).trans ex⟩, τ y, hon hy, (hlab y).trans ey⟩
  · obtain ⟨d, hd, ed⟩ := hve l a
    refine ⟨hrel.mapDart d, (hmem d).2 hd, ?_⟩
    show (τ d.1.1, τ d.1.2) = _
    rw [ed]
  · obtain ⟨d, rfl⟩ := hrel.mapDart.surjective d
    show (∃ l, ∃ a : Fin (m l), ({τ d.1.1, τ d.1.2} : Finset _) = _) ∨
      T'.OnCircles {τ d.1.1, τ d.1.2}
    rcases hcov d ((hmem d).1 hd) with ⟨l, a, e⟩ | e
    · exact Or.inl ⟨l, a, by
        simpa [Finset.image_insert] using congrArg (Finset.image τ) e⟩
    · exact Or.inr (by simpa [Finset.image_insert] using hφ.onCircles_image e)
  · obtain ⟨hy, e⟩ := hαv l t ht
    have hy' : pathPoint (τ ∘ v l) t ∈ T'.triangulation.complex.stdRealization :=
      pathPoint_mem_stdRealization (hm l) (fun a => by
        obtain ⟨d, -, ed⟩ := hve l a
        have := (hfaces {v l a.castSucc, v l a.succ}).2 (by
          have h₂ := d.2.2
          rwa [congrArg Prod.fst ed, congrArg Prod.snd ed] at h₂)
        simpa [Finset.image_insert] using this) ht
    exact ⟨hy', e.trans
      (hpoint ⟨_, hy⟩ ⟨_, hy'⟩ fun a => pathPoint_renumber τ (v l) t a).symm⟩

end ShortProofs.TuraevViroExtended

end
