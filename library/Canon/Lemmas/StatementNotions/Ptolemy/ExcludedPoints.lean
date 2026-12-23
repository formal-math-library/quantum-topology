/-
The excluded points when every cone point is a vertex.
-/
import Canon.Lemmas.Ptolemy.ComplementMap
import Canon.Lemmas.Ptolemy.InteriorVertices
import Canon.Lemmas.Ptolemy.Parametrisation
import Canon.Lemmas.StatementNotions.Ptolemy.DecorationTransfer

/-!
# The excluded points when every cone point is a vertex

If every cone point is a vertex the excluded points are the vertices, the maps into the manifold
off the two sets agree, and the map off the vertices is bijective on classes of paths. So
decorations in the manifold and on the complement of the vertices correspond, with the same
values on the loops that avoid the excluded points.

## Main results

* `TetrahedralGluing.bijective_quotientMap_complementMap`: bijectivity on classes of paths.
* `Ptolemy.DecoratedRepresentation.exists_pullback_complementMap`,
  `Ptolemy.DecoratedRepresentation.exists_pushforward_complementMap`: the correspondence.
-/

noncomputable section

open Set Topology
open scoped Manifold

universe u v

namespace TetrahedralGluing

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}
  (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)
  (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices)

/-- The map of the complement of the vertices into the manifold is bijective on classes of
paths. -/
theorem bijective_quotientMap_complementMap [Finite τ] [CompactSpace M] [T2Space M]
    [PathConnectedSpace M] (p q : ↥(g.idealVerticesᶜ)) :
    Function.Bijective fun η : Path.Homotopic.Quotient p q => η.map (g.complementMap h hcone) := by
  classical
  let ι := g.complementMap h hcone
  have hsurj : ∀ x y, Function.Surjective fun η : Path.Homotopic.Quotient x y => η.map ι := by
    intro x y η
    obtain ⟨γ, hγ⟩ := g.exists_map_complementMap_eq h hcone x y η
    exact ⟨.mk γ, (Path.Homotopic.Quotient.mk_map γ ι).symm.trans hγ⟩
  refine ⟨fun η η' he => ?_, hsurj p q⟩
  choose c hc using fun x => hsurj p x (.mk (PathConnectedSpace.somePath (ι p) (ι x)))
  let P : PathTransport ↥(g.idealVerticesᶜ) (FundamentalGroup ↥(g.idealVerticesᶜ) p)ᵐᵒᵖ :=
    { toFun := fun {x y} γ => MulOpposite.op
        (FundamentalGroup.fromPath (((c x).trans (.mk γ)).trans (c y).symm))
      map_trans := fun {x y z} γ γ' => by
        rw [← MulOpposite.op_mul, FundamentalGroup.mul_def]
        simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.trans_assoc (c y).symm]
      map_homotopic := fun hγ => by rw [Path.Homotopic.Quotient.eq.2 hγ] }
  obtain ⟨T, hT⟩ := g.exists_transport_complementMap_eq h hcone P
  induction η using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction η' using Path.Homotopic.Quotient.ind with | mk b => ?_
  have hab : (a.map ι.continuous).Homotopic (b.map ι.continuous) :=
    Path.Homotopic.Quotient.eq.1 (by rw [Path.Homotopic.Quotient.mk_map,
      Path.Homotopic.Quotient.mk_map]; exact he)
  have e := MulOpposite.op_injective (((hT a).symm.trans (T.map_homotopic hab)).trans (hT b))
  have := congrArg (fun u => ((c p).symm.trans (FundamentalGroup.toPath u)).trans (c q)) e
  simpa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc _ (c q).symm]
    using this

/-- The inclusion of the complement of the excluded points in the complement of the vertices. -/
def inclExcluded : C(↥(g.excludedPoints h)ᶜ, ↥(g.idealVerticesᶜ)) :=
  ⟨fun z => ⟨z.1, fun hz => z.2 (Or.inl hz)⟩, continuous_subtype_val.subtype_mk _⟩

/-- Off the excluded points the map off the vertices is the map off the excluded points. -/
theorem excludedMap_eq_complementMap (z : ↥(g.excludedPoints h)ᶜ) :
    g.excludedMap h z = g.complementMap h hcone (g.inclExcluded h z) :=
  rfl

/-- The map off the excluded points, followed by the collapse, is the triangulation. -/
theorem mk_excludedMap (z : ↥(g.excludedPoints h)ᶜ) :
    (Quot.mk _ (g.excludedMap h z) : BoundaryCollapse M) = h z.1 :=
  g.mk_symm_apply h z

/-- No value of the map off the excluded points is a boundary point. -/
theorem notMem_boundary_excludedMap (z : ↥(g.excludedPoints h)ᶜ) :
    g.excludedMap h z ∉ (𝓡∂ 3).boundary M :=
  (g.excludedComplementHomeo h z).2.1

/-- The map off the excluded points is an embedding. -/
theorem isEmbedding_excludedMap : IsEmbedding (g.excludedMap h) :=
  IsEmbedding.subtypeVal.comp (g.excludedComplementHomeo h).isEmbedding

end TetrahedralGluing

namespace Ptolemy.DecoratedRepresentation

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v} {g : TetrahedralGluing τ}
  {h : g.space ≃ₜ BoundaryCollapse M}
  {hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices} {x₀ : M} {n : ℕ}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The map off the excluded points is the map off the vertices on the included loops. -/
theorem map_excludedPoints (z₀ : ↥(g.excludedPoints h)ᶜ)
    (γ : Path (g.excludedMap h z₀) x₀)
    (γ' : Path (g.complementMap h hcone (g.inclExcluded h z₀)) x₀) (hγ : ∀ s, γ s = γ' s)
    (p : FundamentalGroup ↥(g.excludedPoints h)ᶜ z₀) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.map (g.excludedMap h) z₀ p) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ'
        (FundamentalGroup.map (g.complementMap h hcone) (g.inclExcluded h z₀)
          (FundamentalGroup.map (g.inclExcluded h) z₀ p)) := by
  have hincl : g.excludedMap h =
      (g.complementMap h hcone).comp (g.inclExcluded h) :=
    ContinuousMap.ext (g.excludedMap_eq_complementMap h hcone)
  revert γ hγ
  generalize g.excludedMap h = ιE at hincl ⊢
  subst hincl
  intro γ hγ
  obtain rfl : γ = γ' := Path.ext (funext hγ)
  exact congrArg _ (Path.Homotopic.Quotient.map_comp (p := FundamentalGroup.toPath p))

/-- A decoration in the manifold gives one on the complement of the vertices that is generic
with the same coordinates when it is, and agrees on the loops off the excluded points. -/
theorem exists_pullback_complementMap
    (d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n) :
    ∃ (z₀ : ↥(g.excludedPoints h)ᶜ)
      (γ : Path (g.excludedMap h z₀) x₀)
      (d' : DecoratedRepresentation g (ContinuousMap.id _) (g.inclExcluded h z₀) n),
      (d.IsGeneric → d'.IsGeneric) ∧
      (∀ c, d.HasCoordinates c → d'.HasCoordinates c) ∧
      ∀ p : FundamentalGroup ↥(g.excludedPoints h)ᶜ z₀,
        d.rep (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (g.excludedMap h)
            z₀ p)) = d'.rep (FundamentalGroup.map (g.inclExcluded h) z₀ p) := by
  have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := M)
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (h.symm (Quot.mk _ x₀))
  let z₀ : ↥(g.excludedPoints h)ᶜ := ⟨(g.centre t).1, fun hz =>
    (g.centre t).2 ((g.excludedPoints_eq_idealVertices h hcone).subset hz)⟩
  let γ : Path (g.complementMap h hcone (g.inclExcluded h z₀)) x₀ := PathConnectedSpace.somePath _ _
  refine ⟨z₀, γ.cast
    (g.excludedMap_eq_complementMap h hcone z₀) rfl,
    d.pullback γ, fun hd => IsGeneric.pullback γ hd, fun c hd => HasCoordinates.pullback γ hd,
    fun p => congrArg d.rep (map_excludedPoints z₀ _ γ (fun _ => rfl) p)⟩

/-- A decoration on the complement of the vertices gives one in the manifold with the values of a
representation that agrees with it on the loops off the excluded points. -/
theorem exists_pushforward_complementMap {z₀ : ↥(g.excludedPoints h)ᶜ}
    (γ : Path (g.excludedMap h z₀) x₀)
    (d : DecoratedRepresentation g (ContinuousMap.id _) (g.inclExcluded h z₀) n)
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ)
    (hρ : ∀ p : FundamentalGroup ↥(g.excludedPoints h)ᶜ z₀,
      ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.map (g.excludedMap h)
          z₀ p)) = d.rep (FundamentalGroup.map (g.inclExcluded h) z₀ p)) :
    ∃ d' : DecoratedRepresentation g (g.complementMap h hcone) x₀ n,
      (d.IsGeneric → d'.IsGeneric) ∧ (∀ c, d.HasCoordinates c → d'.HasCoordinates c) ∧
      d'.rep = ρ := by
  have : CompactSpace g.space := h.symm.compactSpace
  have := g.finite_of_compactSpace
  have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := M)
  have hbij := g.bijective_quotientMap_complementMap h hcone
  let γ' : Path (g.complementMap h hcone (g.inclExcluded h z₀)) x₀ := γ.cast
    (g.excludedMap_eq_complementMap h hcone z₀).symm rfl
  refine ⟨d.pushforward γ' hbij, fun hd => IsGeneric.pushforward γ' hbij hd,
    fun c hd => HasCoordinates.pushforward γ' hbij hd, MonoidHom.ext fun p => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, FundamentalGroup.fundamentalGroupMulEquivOfPath γ'
      (FundamentalGroup.map (g.complementMap h hcone) (g.inclExcluded h z₀) q) = p :=
    ⟨_, equiv_map_liftLoop γ' hbij p⟩
  let j : C(↥(g.idealVerticesᶜ), ↥(g.excludedPoints h)ᶜ) :=
    ⟨fun z => ⟨z.1, fun hz => z.2 ((g.excludedPoints_eq_idealVertices h hcone).subset hz)⟩,
      continuous_subtype_val.subtype_mk _⟩
  obtain ⟨r, rfl⟩ : ∃ r, FundamentalGroup.map (g.inclExcluded h) z₀ r = q := by
    refine ⟨FundamentalGroup.map j (g.inclExcluded h z₀) q, ?_⟩
    induction q using Path.Homotopic.Quotient.ind with | mk a => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  rw [pushforward_rep γ' hbij d]
  exact (hρ r).symm.trans (congrArg ρ (map_excludedPoints z₀ γ γ' (fun _ => rfl) r))

end Ptolemy.DecoratedRepresentation

end
