import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.EulerParts
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.StageHom
import Canon.Lemmas.StableMappingClass.Trace.Proofs.Straight

/-!
# A standard tower of circles

Choose at each natural time a vertex with connected slice and, from each to the next, a bordism
with positive boundary whose surface has positive genus.  These form a tower of the families with
bounded times; its times increase without bound and the surface of each edge has two boundary
circles.

## Main results

* `StableMappingClass.HomSpaces.exists_standardTower`
-/

open Bundle CategoryTheory Simplicial Opposite HigherBord CobordismProgram Set Topology
open CobordismProgram.Bisimplicial CobordismProgram.LongManifold
open StableMappingClass.TimeBounded StableMappingClass.GroupCompletion StableMappingClass.Trace
open StableMappingClass.PositiveBoundary (slice mem_slice_iff IsPositiveBordism)
open StableMappingClass.Classifying (toInfinity toInfinity_injective continuous_toInfinity Marking
  constObj_time)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

/-- The map of the point with value `x` has value `x` at the point. -/
theorem app_point_yonedaEquiv_symm {K : SSet.{0}} (x : K _⦋0⦌) :
    (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (point (op ⦋0⦌)) = x := by
  have e : point.{0} (op ⦋0⦌) = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
    congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.hom_ext _ _)
  rw [e]
  exact SSet.yonedaEquiv.apply_symm_apply x

variable {A B : CobObj ComplexModel ComplexFibre 2 0}

/-- A member between connected ends has a surface with two boundary circles. -/
theorem eq_two_of_isOfType {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (K : Marking A B S)
    (hA : ∀ s, IsConnected (slice A.cylinder s ∩ {p | p.2 = A.time s}))
    (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s})) {g n p : ℕ}
    (hS : Surface.IsOfType S g n p) : n = 2 := by
  let f : S → (ℕ → ℝ) × ℝ := fun x => toInfinity (K.emb.toFun x)
  have hc : Continuous f := continuous_toInfinity.comp K.emb.contMDiff.continuous
  have hf := hc.isClosedEmbedding (toInfinity_injective.comp K.emb.injective)
  set v := ExtSimplex.vertex (0 : Fin 1)
  have himg : ∀ c : ℝ, f '' {x | (K.emb.toFun x).2 = c} =
      slice K.base.graph v ∩ {q | q.2 = c} := fun c => by
    rw [K.slice_base, ← image_preimage_eq_range_inter]
    rfl
  have hpart : ∀ c : ℝ, IsConnected (slice K.base.graph v ∩ {q | q.2 = c}) →
      IsConnected {x | (K.emb.toFun x).2 = c} := fun c h => by
    rw [← himg] at h
    exact ⟨h.nonempty.of_image, hf.isInducing.isPreconnected_image.1 h.isPreconnected⟩
  let level : Fin 2 → ℝ := ![K.emb.lower, K.emb.upper]
  have hlevel : Function.Injective level := by
    have hne : K.emb.lower ≠ K.emb.upper := by
      rw [K.lower_eq, K.upper_eq]
      exact (K.base.time_lt v).ne
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [level]
  have hcl : ∀ i, IsClosed {x | (K.emb.toFun x).2 = level i} := fun i =>
    isClosed_eq (continuous_snd.comp K.emb.contMDiff.continuous) continuous_const
  have hconn : ∀ i, IsConnected {x | (K.emb.toFun x).2 = level i} := by
    intro i
    fin_cases i
    · refine hpart _ ?_
      show IsConnected (slice K.base.graph v ∩ {q | q.2 = K.emb.lower})
      rw [K.lower_eq, slice_inter_left K.base]
      exact hA v
    · refine hpart _ ?_
      show IsConnected (slice K.base.graph v ∩ {q | q.2 = K.emb.upper})
      rw [K.upper_eq, slice_inter_right K.base]
      exact hB v
  have hbd : (𝓡∂ 2).boundary S = ⋃ i, {x | (K.emb.toFun x).2 = level i} := by
    rw [boundary_eq_of_marking K]
    ext x
    simp [level, Fin.exists_fin_two]
  rw [← card_connectedComponents_boundary hS, hbd, FinitePieces.card_connectedComponents hconn hcl
    fun i j hij => Set.disjoint_left.2 fun x hi hj => hij (hlevel (hi.symm.trans hj)), Nat.card_fin]

/-- A marking of a bordism marks every bordism with its graph between the same vertices. -/
theorem exists_marking_of_graph_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S]
    {A' B' : CobObj ComplexModel ComplexFibre 2 0} (hA : A = A') (hB : B = B')
    (K : Marking A B S) (W : Bordism A' B') (h : K.base.graph = W.graph) :
    ∃ K' : Marking A' B' S, K'.base = W := by
  subst hA hB
  exact ⟨{ K with base := W, slice_base := fun s => h ▸ K.slice_base s }, rfl⟩

/-- **A tower of circles at increasing times, joined by connected surfaces of positive genus.** -/
theorem exists_standardTower
    (hcirc : ∀ t : ℝ, ∃ V : CobObj ComplexModel ComplexFibre 2 0, (∀ s, V.time s = t) ∧
      ∀ s, IsConnected (slice V.cylinder s ∩ {p | p.2 = V.time s}))
    (hbord : ∀ A B : CobObj ComplexModel ComplexFibre 2 0,
      A.time (ExtSimplex.vertex 0) < B.time (ExtSimplex.vertex 0) →
      (∀ s, IsConnected (slice A.cylinder s ∩ {p | p.2 = A.time s})) →
      (∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s})) →
      ∃ W : Bordism A B, IsPositiveBordism W ∧
        ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
          (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (K : Marking A B S)
          (g n : ℕ), K.base = W ∧ 1 ≤ g ∧ Surface.IsOfType S g n 0) :
    ∃ T : Tower (boundedNerve ComplexModel ComplexFibre 2),
      IsIncreasing T ∧ IsDiverging T ∧
        (∀ i s, IsConnected (slice (pointObj (T.vertex i)).cylinder s ∩
          {p | p.2 = (pointObj (T.vertex i)).time s})) ∧
        ∀ (i : ℕ) (W : Bordism (pointObj (T.vertex i)) (pointObj (T.vertex (i + 1)))),
          chainGraph ((T.edge i).app _ (point (op ⦋0⦌)) :
              BoundedChain ComplexModel ComplexFibre 2 1 0) = some W.graph →
            IsPositiveBordism W ∧
              ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
                (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S)
                (K : Marking (pointObj (T.vertex i)) (pointObj (T.vertex (i + 1))) S) (g : ℕ),
                K.base = W ∧ 1 ≤ g ∧ Surface.IsOfType S g 2 0 := by
  choose V hVt hVc using fun i : ℕ => hcirc i
  have hlt : ∀ i, (V i).time (ExtSimplex.vertex 0) < (V (i + 1)).time (ExtSimplex.vertex 0) :=
    fun i => by
      rw [hVt, hVt]
      exact_mod_cast Nat.lt_succ_self i
  choose W hWp hWS using fun i => hbord _ _ (hlt i) (hVc i) (hVc (i + 1))
  let ob : ℕ → BoundedObj ComplexModel ComplexFibre 2 0 := fun i =>
    boundedObj (V i) ⟨|(i : ℝ)|, fun s => (congrArg abs (hVt i s)).le⟩
  let x : ℕ → BoundedChain ComplexModel ComplexFibre 2 1 0 := fun i =>
    ComposableArrows.mk₁ (⟨⟨CobHom.bordism (W i), hWp i⟩⟩ : ob i ⟶ ob (i + 1))
  let Z := boundedNerve ComplexModel ComplexFibre 2
  have hcomp : ∀ {K K' : SSet.{0}} (g : K ⟶ K') (y : K _⦋0⦌),
      SSet.yonedaEquiv.symm y ≫ g = SSet.yonedaEquiv.symm (g.app (op ⦋0⦌) y) := fun g y =>
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  let T : Tower Z :=
    { vertex := fun i => SSet.yonedaEquiv.symm
        (ComposableArrows.mk₀ (ob i) : BoundedChain ComplexModel ComplexFibre 2 0 0)
      edge := fun i => SSet.yonedaEquiv.symm (x i)
      edge_src := fun i => (hcomp _ _).trans (congrArg _ (ComposableArrows.ext₀ rfl))
      edge_tgt := fun i => (hcomp _ _).trans (congrArg _ (ComposableArrows.ext₀ rfl)) }
  have hobj : ∀ i, pointObj (T.vertex i) = V i := fun i => by
    have h := app_point_yonedaEquiv_symm (K := Z.obj (op ⦋0⦌))
      (ComposableArrows.mk₀ (ob i) : BoundedChain ComplexModel ComplexFibre 2 0 0)
    exact (congrArg (fun y : BoundedChain ComplexModel ComplexFibre 2 0 0 => chainObj y 0) h :)
  have htime : ∀ i (L : SimplexCategoryᵒᵖ) s, (towerObj T i L).time s = i := fun i L s => by
    rw [show towerObj T i L = _ from objAt_eq_constObj (T.vertex i) L (point L), constObj_time,
      hobj, hVt]
  refine ⟨T, fun i L s => ?_, fun R => ⟨⌈R⌉₊, fun j L s => ?_⟩, fun i => ?_, fun i U hU => ?_⟩
  · rw [htime, htime]
    exact_mod_cast Nat.lt_succ_self i
  · rw [htime, Nat.cast_add]
    exact (Nat.le_ceil R).trans (le_add_of_nonneg_right j.cast_nonneg)
  · rw [hobj]
    exact hVc i
  · have e : chainGraph ((T.edge i).app _ (point (op ⦋0⦌)) :
        BoundedChain ComplexModel ComplexFibre 2 1 0) = chainGraph (x i) :=
      congrArg chainGraph (app_point_yonedaEquiv_symm (K := Z.obj (op ⦋1⦌)) (x i))
    have hg : U.graph = (W i).graph := Option.some.inj (hU.symm.trans e :)
    obtain ⟨S, i₁, i₂, i₃, i₄, i₅, K, g, n, hK, hg1, hS⟩ := hWS i
    obtain ⟨K', rfl⟩ := exists_marking_of_graph_eq (hobj i).symm (hobj (i + 1)).symm K U
      (by rw [hK, hg])
    obtain rfl := eq_two_of_isOfType K (hVc i) (hVc (i + 1)) hS
    refine ⟨?_, S, i₁, i₂, i₃, i₄, i₅, K', g, rfl, hg1, hS⟩
    intro s
    rw [hg, hobj, hobj]
    exact hWp i s

end StableMappingClass.HomSpaces
