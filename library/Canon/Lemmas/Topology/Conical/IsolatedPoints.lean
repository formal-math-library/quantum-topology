/-
Isolated points of families of singular manifolds.
-/
import Canon.Lemmas.InfinityCat.TruthValuesFibration
import Canon.Lemmas.Topology.Conical.Exhaustive
import Canon.Lemmas.Topology.Conical.FamilyVertices
import Canon.Lemmas.Topology.Conical.OneStratumExamples
import Canon.Lemmas.Topology.Conical.FamilyLift
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Having infinitely many isolated points

An open embedding takes isolated points to isolated points, a basic has one isolated point at
most and a finite disjoint union has infinitely many only if a summand does.  So having
infinitely many isolated points is a symmetric monoidal functor from families of singular
manifolds to truth values under disjunction that is false on the finite unions of basics and
true on the natural numbers.

## Main results

* `Topology.isolatedPoints`: the isolated points.
* `Topology.SnglrFam.manyIsolated`: the map to families of truth values.
* `Topology.SnglrFam.isCoCartesianEdge_manyIsolated`: coCartesian edges go to coCartesian ones.
* `Topology.finite_isolatedPoints_of_cover`: finitely many basics have finitely many.
-/

open CategoryTheory Opposite Simplicial SSet Set InfinityCat

noncomputable section

namespace Topology

open ConicallySmoothStratifiedSpace (pointMk)

/-- The isolated points of a space. -/
def isolatedPoints (α : Type) [TopologicalSpace α] : Set α :=
  {x | IsOpen ({x} : Set α)}

/-- An open embedding takes isolated points to isolated points. -/
theorem mem_isolatedPoints_of_isOpenEmbedding {α β : Type} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : IsOpenEmbedding f) {x : α}
    (hx : x ∈ isolatedPoints α) : f x ∈ isolatedPoints β := by
  change IsOpen ({f x} : Set β)
  rw [← image_singleton]
  exact hf.isOpenMap _ hx

/-- An open embedding pulls isolated points back to isolated points. -/
theorem mem_isolatedPoints_of_map {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : IsOpenEmbedding f) {x : α} (hx : f x ∈ isolatedPoints β) :
    x ∈ isolatedPoints α := by
  have h := IsOpen.preimage hf.continuous hx
  rwa [show f ⁻¹' {f x} = {x} from Set.ext fun y => hf.injective.eq_iff] at h

/-- A basic has one isolated point at most. -/
theorem subsingleton_isolatedPoints_of_isBasic {U : ConicallySmoothStratifiedSpace}
    (hU : U.IsBasic) : (isolatedPoints U.carrier).Subsingleton := by
  obtain ⟨φ, hφ, h⟩ := hU
  have hemb := U.str.isOpenEmbedding_map hφ
  suffices ∀ x ∈ isolatedPoints U.carrier, x = φ.map (0, OpenCone.apex) from
    fun x hx y hy => (this x hx).trans (this y hy).symm
  intro x hx
  obtain ⟨⟨p, c⟩, rfl⟩ := range_eq_univ.1 h x
  have hopen := mem_isolatedPoints_of_map hemb hx
  have hreal : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier}
      (s : ℝ), Continuous γ → γ ⁻¹' {(p, c)} ≠ {s} := fun s hγ he =>
    not_isOpen_singleton s (he ▸ IsOpen.preimage hγ hopen)
  have hp : p = 0 := by
    by_contra hp
    refine hreal (γ := fun s => (p + s • p, c)) 0 (by fun_prop) ?_
    ext s
    simp [Prod.ext_iff, hp]
  have hc : c = OpenCone.apex := by
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, ht, rfl⟩
    · rfl
    refine (hreal (γ := fun s => (p, OpenCone.mk (Real.toNNReal s) y)) (t : ℝ)
      (continuous_const.prodMk (OpenCone.continuous_mk.comp
        (continuous_real_toNNReal.prodMk continuous_const))) ?_).elim
    ext s
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, true_and, OpenCone.mk_eq_mk_iff]
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨hs, -⟩ | ⟨-, hs⟩ := hs
      · rcases le_or_gt s 0 with h0 | h0
        · rw [Real.toNNReal_of_nonpos h0] at hs
          exact absurd hs.symm ht.ne'
        · rw [← hs, Real.coe_toNNReal _ h0.le]
      · exact absurd hs ht.ne'
    · subst hs
      exact Or.inl ⟨Real.toNNReal_coe, trivial⟩
  rw [hp, hc]

/-- Finitely many basics that cover have finitely many isolated points. -/
theorem finite_isolatedPoints_of_cover {X : ConicallySmoothStratifiedSpace} {ι : Type} [Finite ι]
    (U : ι → Snglr) (f : ∀ i, U i ⟶ Snglr.of X) (hU : ∀ i, (U i).toSpace.IsBasic)
    (hcov : ⋃ i, range (f i).1 = univ) : (isolatedPoints X.carrier).Finite := by
  refine (Set.finite_iUnion fun i =>
    ((subsingleton_isolatedPoints_of_isBasic (hU i)).finite.image (f i).1)).subset fun x hx => ?_
  obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x)
  have hemb : IsOpenEmbedding (f i).1 :=
    .of_isEmbedding_isOpenMap (f i).2.1.2.1 (f i).2.2
  exact mem_iUnion.2 ⟨i, z, mem_isolatedPoints_of_map hemb hx, rfl⟩

namespace SnglrFam

/-- The families of truth values of having infinitely many isolated points. -/
def manyIsolatedFunctor : SnglrFam ⥤ PropFam.{1} where
  obj X := PropFam.of fun i => (isolatedPoints (X.mem i).space.carrier).Infinite
  map f := ⟨f.index, fun a b h ha =>
    (ha.image ((f.map a b h).2.isOpenEmbedding 0).injective.injOn).mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_isolatedPoints_of_isOpenEmbedding ((f.map a b h).2.isOpenEmbedding 0) hx)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

theorem isConstantOnEdges_manyIsolated : CoherentNerve.IsConstantOnEdges manyIsolatedFunctor :=
  fun _ _ _ => Subtype.ext rfl

/-- Having infinitely many isolated points, on families of singular manifolds. -/
def manyIsolated : snglrTensorNerve ⟶ nerve PropFam.{1} where
  app d := TypeCat.ofHom fun S =>
    CoherentNerve.toNerveApp isConstantOnEdges_manyIsolated d.unop.len S
  naturality _ _ θ := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_manyIsolated θ.unop S

theorem manyIsolated_comp_proj : manyIsolated ≫ PropFam.proj = snglrTensorNerve.proj :=
  rfl

/-- An edge from a morphism. -/
abbrev homEdge {X Y : SnglrFam} (g : X ⟶ Y) : snglrTensorNerve _⦋1⦌ :=
  (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g)

/-- Having infinitely many isolated points carries coCartesian edges to coCartesian ones. -/
theorem isCoCartesianEdge_manyIsolated {e : snglrTensorNerve _⦋1⦌}
    (he : IsCoCartesianEdge snglrTensorNerve.proj e) :
    IsCoCartesianEdge PropFam.proj (manyIsolated.app _ e) := by
  let f := (CoherentNerve.underlying e).map
    (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))
  let X := e.obj ⟨⟨0⟩⟩
  let α := f.index
  have hf : e = homEdge f := CoherentNerve.eq_ofOrderFunctor_mk₁ e
  rw [show manyIsolated.app _ e = ComposableArrows.mk₁ (manyIsolatedFunctor.map f) from
    (congrArg (manyIsolated.app _) hf).trans
      (CoherentNerve.toNerveApp_ofNerve_mk₁ isConstantOnEdges_manyIsolated f)]
  refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
  have hproj : snglrTensorNerve.proj.app _ e =
      snglrTensorNerve.proj.app _ (homEdge (pushHom X α)) := by
    refine ((congrArg (snglrTensorNerve.proj.app _) hf).trans
      (CoherentNerve.toNerveApp_ofNerve_mk₁ isConstantOnEdges_indexFunctor f)).trans ?_
    exact (CoherentNerve.toNerveApp_ofNerve_mk₁ isConstantOnEdges_indexFunctor
      (pushHom X α)).symm
  obtain ⟨σ, h₂, h₁, hσ⟩ := he.exists_two_simplex (homEdge (pushHom X α)) (by
      refine Eq.trans ?_ (eq_ofNerve_mk₀ (snglrTensorNerve.δ 1 e)).symm
      exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 1 _).symm.trans
        (congrArg _ (ComposableArrows.ext₀ rfl)))
    (NFin.σ 1 (snglrTensorNerve.proj.app _ e)) (δ_comp_σ_succ_apply (i := 1) _)
    ((δ_comp_σ_self_apply (i := 1) _).trans hproj)
  obtain ⟨h, hh⟩ : ∃ h : e.obj ⟨⟨1⟩⟩ ⟶ push X α, ∀ a, ∃ c, h.index a = some c ∧ c.val = a.val := by
    let w := snglrTensorNerve.δ 0 σ
    have hw : snglrTensorNerve.proj.app _ w = NFin.σ 0 (NFin.δ 0 (snglrTensorNerve.proj.app _ e)) := by
      rw [SSet.δ_naturality_apply, hσ]
      exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _
    have h0 : w.obj ⟨⟨0⟩⟩ = e.obj ⟨⟨1⟩⟩ := by
      rw [← h₂]
      rfl
    have h1 : w.obj ⟨⟨1⟩⟩ = push X α :=
      (congrArg (fun s : snglrTensorNerve _⦋1⦌ => s.obj ⟨⟨1⟩⟩) h₁ :)
    let k := (CoherentNerve.underlying w).map
      (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))
    have hk : ∀ a, ∃ c, HomSimplex.index k a = some c ∧ c.val = a.val := by
      intro a
      have hT : ∀ {T : ComposableArrows FinPtd.{1} 1}, snglrTensorNerve.proj.app _ w = T →
          (∀ b : Fin (T.obj 0).card, ∃ c : Fin (T.obj 1).card,
            T.map (homOfLE (Fin.zero_le 1)) b = some c ∧ c.val = b.val) →
          ∃ c, HomSimplex.index k a = some c ∧ c.val = a.val := by
        rintro T rfl hT
        exact hT a
      refine hT hw fun b => ⟨b, ?_, rfl⟩
      exact congrFun (show ((NFin.σ 0 (NFin.δ 0 (snglrTensorNerve.proj.app _ e))).map
        (homOfLE (Fin.zero_le 1)) : _ ⟶ _) = 𝟙 _ from
          (NFin.δ 0 (snglrTensorNerve.proj.app _ e)).map_id 0) b
    have key : ∀ {A C : SnglrFam}, w.obj ⟨⟨0⟩⟩ = A → w.obj ⟨⟨1⟩⟩ = C →
        ∃ h : A ⟶ C, ∀ a, ∃ c, h.index a = some c ∧ c.val = a.val := by
      rintro _ _ rfl rfl
      exact ⟨k, hk⟩
    exact key h0 h1
  obtain ⟨c, hc, hcj⟩ := hh j
  have himg : (isolatedPoints ((push X α).mem c).space.carrier).Infinite :=
    (manyIsolatedFunctor.map h).2 j c hc hj
  obtain ⟨i, hi⟩ : ∃ i : {i : Fin X.card // α i = some c},
      (isolatedPoints (fibreMem X α c i).carrier).Infinite := by
    by_contra hall
    simp only [not_exists, Set.not_infinite] at hall
    refine himg ((Set.finite_iUnion fun i => (hall i).image (pointMk (fibreMem X α c) i)).subset
      fun x hx => ?_)
    exact mem_iUnion.2 ⟨x.1, x.2,
      mem_isolatedPoints_of_map (IsOpenEmbedding.sigmaMk (i := x.1)) hx, rfl⟩
  exact ⟨i.1, i.2.trans (congrArg some (Fin.ext hcj)), hi⟩

end SnglrFam

/-- The natural numbers have infinitely many isolated points. -/
theorem infinite_isolatedPoints_naturals :
    (isolatedPoints Conical.naturals.carrier).Infinite :=
  (Set.infinite_univ (α := ℕ)).mono fun n _ => isOpen_discrete (α := ℕ) ({n} : Set ℕ)

end Topology
