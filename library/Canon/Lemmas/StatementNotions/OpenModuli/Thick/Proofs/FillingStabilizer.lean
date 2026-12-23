/-
The stabilisers of the mapping class group in the poset of the filling systems are finite.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.EndIsotopies
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Classification
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Exceptional
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Fillings
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.LongStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Teichmuller

/-!
# Finite stabilisers of filling systems

A diffeomorphism of a thick surface with open boundaries that keeps the classes of the arcs of a
filling system is isotopic to the identity. So the mapping class group acts on the poset of the
filling systems with finite stabilisers.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.mem_isotopies`: the isotopy.
* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.finite_stabilizer`: the stabilisers.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

/-- The classes of the constant arcs of a surface with ends are finitely many. -/
theorem IsEnds.finite_constantArcs {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} [Finite ι]
    {o : Manifold.Orientation (𝓡∂ 2) S} {e : ι → EuclideanHalfSpace 2 → S} {R : ℝ}
    (h : IsEnds R o e) (hR : 1 < R) : (constantArcs ((𝓡∂ 2).boundary S)).Finite := by
  obtain ⟨r, hr, hr'⟩ := exists_between hR
  obtain ⟨M, j, hj, hji, -, hjr, -⟩ := h.exists_cappedSurface hr hr'
  have hf := M.mapsTo_free hj hjr.le
  have := M.finite_connectedComponents_free
  refine (finite_range fun c : ConnectedComponents M.free =>
    (.mk ⟨.const _ c.out.1, c.out.2, c.out.2⟩ : ArcClass M.free)).of_injOn ?_
      (M.bijective_map_free (j := ⟨j, hj.contMDiff.continuous⟩) hj hji hjr hf).1.injOn
  rintro _ ⟨x, rfl⟩
  let y : M.free := ⟨j x, hf x.2⟩
  obtain ⟨p, hp⟩ := CappedSurface.joinedIn_free (Quotient.out_eq (y : ConnectedComponents M.free))
  exact ⟨y, ArcClass.mk_eq_mk_of_homotopy ⟨fun z => p z.1, by fun_prop⟩ (fun _ => p.source)
    (fun _ => p.target) fun t => ⟨hp t, hp t⟩⟩

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {Y : SurfaceFamily α β 0}

/-- **Rigidity of filling systems.** A diffeomorphism that keeps the classes of the arcs of a
filling system is isotopic to the identity. -/
theorem IsThick.mem_isotopies (hY : Y.IsThick) {A : Set (ArcClass ((𝓡∂ 2).boundary Y.carrier))}
    (hA : Y.IsFilling A) {γ : Y.diffeomorphisms} (hγ : ∀ a ∈ A, γ • a = a) : γ ∈ Y.isotopies := by
  obtain ⟨o, ho⟩ := Y.exists_isComplexOrientation default
  obtain ⟨R, e, hR, he, hYe⟩ := hY.exists_isEnds ho
  obtain ⟨n, κ, hκ, rfl⟩ := hA default
  have hsm : IsSmoothIso Y Y fun _ => γ.1 := γ.2
  have hl := hsm.isEmbeddingFamily.isLocalDiffeomorph_apply default
  let φ := hl.diffeomorphOfBijective γ.1.bijective
  have hcol := collars_eq (Y := Y) (e := e) (fun b => Subsingleton.elim default b ▸ hYe)
  have h := he.mem_isotopyGroup_of_isCutSystem (r := 8) (by norm_num) hR Y.nonempty_freeBoundary hκ
    (γ := φ) (IsSmoothEmbedding.preservesAt hsm.isSmoothEmbedding ho ho) (fun i z hz hz' => ?_)
    (fun x hx => ?_) fun i => ?_
  · rwa [← hcol, show φ.toEquiv = γ.1 from Equiv.ext fun _ => rfl] at h
  · exact apply_eq_of_mem_collars γ.2 (hcol.ge (mem_iUnion.2 ⟨i, z, ⟨hz, hz'⟩, rfl⟩))
  · have h1 := hγ (.mk ⟨.const _ x, hx, hx⟩) (.inl (.inl ⟨⟨x, hx⟩, rfl⟩))
    obtain ⟨Γ⟩ : Joined _ _ := Quotient.exact h1
    have h2 : IsPreconnected (range fun t => (Γ t).1 0) := isPreconnected_range (by fun_prop)
    refine h2.subset_connectedComponentIn ⟨1, ?_⟩ ?_ ⟨0, ?_⟩
    · exact congrArg (fun δ => δ.1 0) Γ.target
    · rintro _ ⟨t, rfl⟩
      exact (Γ t).2.1
    · exact congrArg (fun δ => δ.1 0) Γ.source
  · exact hγ _ (.inr (mem_iUnion.2 ⟨i, .inl rfl⟩))

/-- A filling system has finitely many classes. -/
theorem IsThick.finite_fillings (hY : Y.IsThick) (A : Y.Fillings) : A.1.Finite := by
  obtain ⟨R, o, e, hR, he, -⟩ := hY
  obtain ⟨n, κ, hκ, hA⟩ := A.2 default
  rw [hA]
  refine ((he.finite_constantArcs (by linarith)).union (finite_iUnion fun i => ?_)).union
    (finite_iUnion fun i => ?_)
  · exact toFinite _
  · exact toFinite _

/-- **Finite stabilisers.** The mapping class group acts on the filling systems with finite
stabilisers. -/
theorem IsThick.finite_stabilizer (hY : Y.IsThick) (A : Y.Fillings) :
    Finite (MulAction.stabilizer Y.MappingClassGroup A) := by
  have := (hY.finite_fillings A).to_subtype
  have hg : ∀ g ∈ MulAction.stabilizer Y.MappingClassGroup A, ∀ a ∈ A.1, Y.arcsHom g a ∈ A.1 :=
    fun g hg a ha => (congrArg Subtype.val hg).le (mem_image_of_mem _ ha)
  refine .of_injective (β := A.1 → A.1) (fun g a => ⟨Y.arcsHom g.1 a, hg _ g.2 _ a.2⟩)
    fun g g' h => Subtype.ext ?_
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (g.1⁻¹ * g'.1)
  refine inv_mul_eq_one.1 (hγ.symm.trans ((QuotientGroup.eq_one_iff _).2
    (hY.mem_isotopies A.2 fun a ha => ?_)))
  have h1 : Y.arcsHom g.1 a = Y.arcsHom g'.1 a := congrArg Subtype.val (congrFun h ⟨a, ha⟩)
  show Y.arcsHom γ a = a
  rw [hγ, map_mul, map_inv, Equiv.Perm.mul_apply, ← h1]
  exact (Y.arcsHom g.1).symm_apply_apply a

end SurfaceFamily

end StatementNotions.OpenModuli
