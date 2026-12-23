import Canon.Lemmas.LanglandsSatake.Convolution.FibreDimensionBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SemismallPieces
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.LocusClosed

/-!
# Strata and fibres of the composition of graphs

The graphs from level `a` of the loops over `Gr^ν` have a closure of dimension at most
`⟨2ρ, ν⟩ + d(a)`, `d(a) = 2 a dim G`.  Over one of them, the pairs of graphs of loops `g`, `h` over
`Gr^l`, `Gr^m` with that composite have their first components over a piece of semismall
dimension, and are determined by them, so their closure has dimension at most
`⟨ρ, l + m - ν⟩ + d(b)`, `b` the middle level.

## Main results

* `LanglandsSatake.topologicalKrullDim_graphPointsOver_le`: the strata.
* `LanglandsSatake.exists_composition_fibre_bound`: the fibres.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup)

open LanglandsStatement.MatrixRealisation (subspacePoint)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k]

/-- A topological space with at most one closed point in a Jacobson ambient has dimension zero. -/
theorem topologicalKrullDim_le_zero_of_subsingleton_closedPoints {Y : Type u} [TopologicalSpace Y]
    [JacobsonSpace Y] {s : Set Y} (hs : IsClosed s) (h : (s ∩ closedPoints Y).Subsingleton) :
    topologicalKrullDim s ≤ 0 := by
  have hsub : s.Subsingleton := by
    rcases h.eq_empty_or_singleton with h | ⟨x, hx⟩
    · rw [← JacobsonSpace.closure_inter_closedPoints hs, h, closure_empty]
      exact Set.subsingleton_empty
    · rw [← JacobsonSpace.closure_inter_closedPoints hs, hx,
        (show IsClosed {x} from (hx.superset rfl).2).closure_eq]
      exact Set.subsingleton_singleton
  have := hsub.coe_sort
  rcases isEmpty_or_nonempty s with he | hne
  · exact (Order.krullDim_eq_bot_iff.2 ⟨fun C =>
      C.isIrreducible'.nonempty.elim fun x _ => he.elim x⟩).trans_le bot_le
  · exact topologicalKrullDim_zero_of_discreteTopology s

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The closed points of the graph ambient that are graphs of loops of level `P` over a set of
classes. -/
def graphPointsOver (a L P : ℕ) (s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))) :
    Set (graphAmbient ρ a L).left :=
  {x | ∃ (z : rationalPointObj ⟶ graphAmbient ρ a L) (g : LoopGroup k H k), ρ.IsBounded P g ∧
    loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s ∧
    (∀ j, z ≫ Pi.π _ j ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j L) =
      subspacePoint (graphWindow ρ a L g j) (finrank_graphWindow_lt ρ a L g j)) ∧
    z.left.base (IsLocalRing.closedPoint k) = x}

/-- At the level of the loops the points of `graphPointsOver` are the points of the graphs. -/
theorem mem_graphPointsOver_iff {a P : ℕ}
    {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    {x : (graphAmbient ρ a (a + P)).left} :
    x ∈ graphPointsOver ρ a (a + P) P s ↔ ∃ (g : LoopGroup k H k) (hg : ρ.IsBounded P g),
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s ∧
        (graphPoint ρ a P g hg).left.base (IsLocalRing.closedPoint k) = x := by
  constructor
  · rintro ⟨z, g, hg, hs, hz, rfl⟩
    refine ⟨g, hg, hs, ?_⟩
    rw [← eq_graphPoint_of_factor ρ rfl hg z hz, eqToHom_refl, Category.comp_id]
  · rintro ⟨g, hg, hs, rfl⟩
    exact ⟨graphPoint ρ a P g hg, g, hg, hs, graphPoint_factor ρ g hg, rfl⟩

/-- Loops with one graph point have one graph. -/
theorem graphWindow_eq_of_factor {a L : ℕ} {g g' : LoopGroup k H k}
    {z : rationalPointObj ⟶ graphAmbient ρ a L} (j : Fin ρ.count)
    (hz : z ≫ Pi.π _ j ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j L) =
      subspacePoint (graphWindow ρ a L g j) (finrank_graphWindow_lt ρ a L g j))
    (hz' : z ≫ Pi.π _ j ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j L) =
      subspacePoint (graphWindow ρ a L g' j) (finrank_graphWindow_lt ρ a L g' j)) :
    graphWindow ρ a L g j = graphWindow ρ a L g' j := by
  have h := (isPointOf_left_of_eq hz).submodule_unique (isPointOf_left_of_eq hz')
  rw [← orth_orth (graphWindow ρ a L g j), h, orth_orth]

/-- Two loops of level `N` whose products with `g` have one graph have one graph. -/
theorem graphPoint_eq_of_mul {a N N' : ℕ} {g h h' : LoopGroup k H k} (hg : ρ.IsBounded N' g)
    (hh : ρ.IsBounded N h) (hh' : ρ.IsBounded N h')
    (he : ∀ j, graphWindow ρ a (a + (N' + N)) (g * h) j =
      graphWindow ρ a (a + (N' + N)) (g * h') j) :
    graphPoint ρ a N h hh = graphPoint ρ a N h' hh' := by
  have hd := (forall_graphWindow_eq_iff ρ (isBounded_mul ρ hg hh) (isBounded_mul ρ hg hh')).1 he
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hd
  have hw := (forall_graphWindow_eq_iff ρ hh hh').2 hd
  have e := eq_graphPoint_of_factor ρ rfl hh' (graphPoint ρ a N h hh) fun j => by
    rw [graphPoint_factor ρ h hh j]
    congr 1
    exact hw j
  rwa [eqToHom_refl, Category.comp_id] at e

variable [IsAlgClosed k]

/-- A closed point is a rational point. -/
theorem exists_rationalPoint {Y : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Y.hom]
    {x : Y.left} (hx : x ∈ closedPoints Y.left) :
    ∃ z : rationalPointObj ⟶ Y, z.left.base (IsLocalRing.closedPoint k) = x :=
  ⟨Over.homMk (pointOfClosedPoint Y.hom x hx)
      ((pointOfClosedPoint_comp Y.hom x hx).trans rationalPointObj_hom.symm),
    pointOfClosedPoint_apply Y.hom x hx _⟩

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG P

/-- A closed point of the locus of loop graphs is the graph of a loop. -/
theorem exists_graphPoint_of_mem_loopGraphLocus (M N : ℕ) {x : (graphAmbient ρ M (M + N)).left}
    (hx : x ∈ loopGraphLocus ρ M N) (hxc : x ∈ closedPoints (graphAmbient ρ M (M + N)).left) :
    ∃ g hg, (graphPoint ρ M N g hg).left.base (IsLocalRing.closedPoint k) = x := by
  obtain ⟨g, rfl⟩ := (loopGraphLocus_inter_closedPoints ρ hG P).subset ⟨hx, hxc⟩
  exact ⟨g.1, g.2, rfl⟩

/-- **The strata.** The graphs of the loops over `Gr^ν` have closure of dimension at most
`⟨2ρ, ν⟩ + d(a)`. -/
theorem topologicalKrullDim_graphPointsOver_le {a L N : ℕ} (hL : L = a + N) {ν : X →+ ℤ}
    (hν : P.IsDominant ν) {δ : ℕ} (hδ : (δ : ℤ) = ν P.twoRho) :
    topologicalKrullDim ↥(closure (graphPointsOver ρ a L N (P.arcOrbit ν))) ≤
      (δ + jetsDimension k H (2 * a) : ℕ) := by
  subst hL
  rcases (graphPointsOver ρ a (a + N) N (P.arcOrbit ν)).eq_empty_or_nonempty with he | hne
  · rw [he, closure_empty]
    exact (Order.krullDim_eq_bot_iff.2 ⟨fun C =>
      C.isIrreducible'.nonempty.elim fun x _ => x.2.elim⟩).trans_le bot_le
  have := ρ.smooth_latticeAmbient (a + N) k
  have hmono : ∀ {g : LoopGroup k H k}, ρ.IsBounded N g → ρ.IsBounded (a + N) g :=
    fun h => isBounded_mono ρ (Nat.le_add_left N a) h
  have hsub : closure (graphPointsOver ρ a (a + N) N (P.arcOrbit ν)) ⊆ loopGraphLocus ρ a N := by
    refine closure_minimal (fun x hx => ?_) (isClosed_loopGraphLocus ρ a N)
    obtain ⟨g, hg, -, rfl⟩ := (mem_graphPointsOver_iff ρ).1 hx
    exact subset_closure ⟨⟨g, hg⟩, rfl⟩
  refine topologicalKrullDim_le_add_of_fibres (graphLattice ρ a (a + N)) isClosed_closure
    (S := closure (ρ.schubertCell P (a + N) ν)) isClosed_closure ?_
    (topologicalKrullDim_closure_schubertCell_le P hG ρ hν ?_ hδ) fun y _ hy => ?_
  · intro x hx _
    have hmaps : Set.MapsTo (graphLattice ρ a (a + N)).left.base
        (graphPointsOver ρ a (a + N) N (P.arcOrbit ν)) (ρ.schubertCell P (a + N) ν) :=
            fun x hx => by
      obtain ⟨g, hg, hgν, rfl⟩ := (mem_graphPointsOver_iff ρ).1 hx
      rw [graphLattice_graphPoint_closedPoint ρ hg]
      exact ((ρ.schubertCell_inter_closedPoints hG P hν).superset
        ⟨g, ⟨hmono hg, hgν⟩, rfl⟩).1
    exact hmaps.closure (graphLattice ρ a (a + N)).left.continuous hx
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨g, hg, hgν, -⟩ := (mem_graphPointsOver_iff ρ).1 hx
    exact ⟨_, g, ⟨hmono hg, hgν⟩, rfl⟩
  · exact topologicalKrullDim_inter_fibre_le ρ hG P isClosed_closure
      (fun x hx hxc => exists_graphPoint_of_mem_loopGraphLocus ρ hG P a N (hsub hx) hxc) hy

/-- **The fibres.** The pairs of graphs of loops over `Gr^l` and `Gr^m` with composite the graph
of a loop over `Gr^ν` have closure of dimension at most `d`, a number depending on `l`, `m`, `ν`
and the middle level, with `⟨2ρ, ν⟩ + 2 d ≤ ⟨2ρ, l + m⟩ + 2 d(b)` if there are any. -/
theorem exists_composition_fibre_bound {l m ν : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) (hν : P.IsDominant ν) (a N N' : ℕ) :
    ∃ d : ℕ, ∀ γ : LoopGroup k H k, ρ.IsBounded (N' + N) γ →
      loopQuotientPoint k H (CommAlgCat.of k k) γ ∈ P.arcOrbit ν →
      ∀ z : rationalPointObj ⟶ graphAmbient ρ a (a + N + N'),
      (∀ j, z ≫ Pi.π _ j ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j (a + N + N')) =
        subspacePoint (graphWindow ρ a (a + N + N') γ j)
          (finrank_graphWindow_lt ρ a (a + N + N') γ j)) →
      let F : Set (graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N)).left :=
        {x | ∃ (g h : LoopGroup k H k) (hg : ρ.IsBounded N' g) (hh : ρ.IsBounded N h),
          loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
          loopQuotientPoint k H (CommAlgCat.of k k) h ∈ P.arcOrbit m ∧
          (prod.lift (graphPoint ρ (a + N) N' g hg) (graphPoint ρ a N h hh)).left.base
            (IsLocalRing.closedPoint k) = x} ∩
          (graphComp ρ a (a + N) (a + N + N')).left.base ⁻¹'
            {z.left.base (IsLocalRing.closedPoint k)}
      (F.Nonempty → ν P.twoRho + 2 * d ≤
        l P.twoRho + m P.twoRho + 2 * jetsDimension k H (2 * (a + N))) ∧
        topologicalKrullDim ↥(closure F) ≤ d := by
  have hL : a + N + N' = a + (N' + N) := by omega
  refine ⟨((l + m - ν) P.twoRho).toNat / 2 + jetsDimension k H (2 * (a + N)),
    fun γ hγ hmem z hz => ?_⟩
  intro F
  have hfac : ∀ {g h : LoopGroup k H k} (hg : ρ.IsBounded N' g) (hh : ρ.IsBounded N h),
      (prod.lift (graphPoint ρ (a + N) N' g hg) (graphPoint ρ a N h hh) ≫
          graphComp ρ a (a + N) (a + N + N')).left.base (IsLocalRing.closedPoint k) =
        z.left.base (IsLocalRing.closedPoint k) →
      ∀ j, graphWindow ρ a (a + (N' + N)) (g * h) j = graphWindow ρ a (a + (N' + N)) γ j := by
    intro g h hg hh he j
    have := quasiCompact_graphAmbient ρ a (a + N + N')
    have he' := eq_of_closedPoint_eq he
    rw [← hL]
    exact graphWindow_eq_of_factor ρ j
      (he' ▸ (Category.assoc _ _ _).trans (graphPoint_graphComp_factor ρ hg hh j)) (hz j)
  have hclass : ∀ {g h : LoopGroup k H k} (hg : ρ.IsBounded N' g) (hh : ρ.IsBounded N h),
      (∀ j, graphWindow ρ a (a + (N' + N)) (g * h) j = graphWindow ρ a (a + (N' + N)) γ j) →
      loopQuotientPoint k H (CommAlgCat.of k k) h =
        loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) := by
    intro g h hg hh he
    have e := eq_graphPoint_of_factor ρ rfl hγ
      (graphPoint ρ a (N' + N) (g * h) (isBounded_mul ρ hg hh)) fun j => by
        rw [graphPoint_factor ρ (g * h) (isBounded_mul ρ hg hh) j]
        congr 1
        exact he j
    rw [eqToHom_refl, Category.comp_id] at e
    have hq := congrArg (fun f : rationalPointObj ⟶ graphAmbient ρ a (a + (N' + N)) =>
      (graphLattice ρ a (a + (N' + N))).left.base (f.left.base (IsLocalRing.closedPoint k))) e
    simp only [graphLattice_graphPoint_closedPoint] at hq
    have hb : ∀ {g : LoopGroup k H k}, ρ.IsBounded (N' + N) g → ρ.IsBounded (a + (N' + N)) g :=
      fun h => isBounded_mono ρ (Nat.le_add_left _ a) h
    have hc := loopQuotientPoint_ground_eq_iff.1
      ((ρ.loopClosedPoint_eq_iff_class hG P (hb (isBounded_mul ρ hg hh)) (hb hγ)).1 hq)
    rw [_root_.mul_inv_rev, mul_assoc, ← loopQuotientPoint_ground_eq_iff] at hc
    exact hc
  -- the first components
  let A : Set (graphAmbient ρ (a + N) (a + N + N')).left :=
    graphPointsOver ρ (a + N) (a + N + N') N'
      {c | c ∈ P.arcOrbit l ∧ ∀ g, loopQuotientPoint k H (CommAlgCat.of k k) g = c →
        loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) ∈ P.arcOrbit m}
  have hmemA : ∀ {g h : LoopGroup k H k} (hg : ρ.IsBounded N' g),
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l →
      loopQuotientPoint k H (CommAlgCat.of k k) h ∈ P.arcOrbit m →
      loopQuotientPoint k H (CommAlgCat.of k k) h =
        loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) →
      (graphPoint ρ (a + N) N' g hg).left.base (IsLocalRing.closedPoint k) ∈ A := by
    intro g h hg hl' hm' he
    refine (mem_graphPointsOver_iff ρ).2 ⟨g, hg, ⟨hl', fun g' hg' => ?_⟩, rfl⟩
    obtain ⟨η, hη⟩ := loopQuotientPoint_ground_eq_iff.1 hg'
    have e : loopQuotientPoint k H (CommAlgCat.of k k) (g'⁻¹ * γ) ∈ P.arcOrbit m := by
      have hgg : g'⁻¹ * γ = ArcGroup.toLoopGroup k H k η * (g⁻¹ * γ) := by rw [hη]; group
      rw [he] at hm'
      obtain ⟨c, hc⟩ := hm'
      obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 hc
      refine ⟨η * c, loopQuotientPoint_ground_eq_iff.2 ⟨b, ?_⟩⟩
      rw [hgg, map_mul, hb]
      group
    exact e
  obtain ⟨W, hW, hWpts, hWdim⟩ :=
    exists_fibre_piece P hG ρ (N := a + N + N') hl hm hν hmem
  have hb' : ∀ {g : LoopGroup k H k}, ρ.IsBounded N' g → ρ.IsBounded (a + N + N') g :=
    fun h => isBounded_mono ρ (Nat.le_add_left N' (a + N)) h
  have hqA : Set.MapsTo (graphLattice ρ (a + N) (a + N + N')).left.base A W := fun x hx => by
    obtain ⟨g, hg, ⟨hgl, hgm⟩, rfl⟩ := (mem_graphPointsOver_iff ρ).1 hx
    rw [graphLattice_graphPoint_closedPoint ρ hg]
    exact (hWpts.superset ⟨g, ⟨hb' hg, hgl, hgm g rfl⟩, rfl⟩).1
  have hAsub : closure A ⊆ loopGraphLocus ρ (a + N) N' :=
    closure_minimal (fun x hx => by
      obtain ⟨g, hg, -, rfl⟩ := (mem_graphPointsOver_iff ρ).1 hx
      exact subset_closure ⟨⟨g, hg⟩, rfl⟩) (isClosed_loopGraphLocus ρ (a + N) N')
  have hFA : Set.MapsTo
      (prod.fst : graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N) ⟶ _).left.base
      F A := by
    rintro x ⟨⟨g, h, hg, hh, hgl, hhm, rfl⟩, hx⟩
    have e := congrArg (fun f => f.left.base (IsLocalRing.closedPoint k))
      (prod.lift_fst (graphPoint ρ (a + N) N' g hg) (graphPoint ρ a N h hh))
    exact e.symm ▸ hmemA hg hgl hhm (hclass hg hh (hfac hg hh hx))
  rcases hWdim with hWe | ⟨dW, hdW, hdimW⟩
  · have hFe : F = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
      have := hqA (hFA hx)
      rw [hWe] at this
      exact this
    refine ⟨fun hne => absurd hne (by rw [hFe]; exact Set.not_nonempty_empty), ?_⟩
    rw [hFe, closure_empty]
    exact (Order.krullDim_eq_bot_iff.2 ⟨fun C =>
      C.isIrreducible'.nonempty.elim fun x _ => x.2.elim⟩).trans_le bot_le
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply] at hdW ⊢
  refine ⟨fun _ => by push_cast; omega, ?_⟩
  have hd : dW ≤ (l P.twoRho + m P.twoRho - ν P.twoRho).toNat / 2 := by omega
  have := ρ.smooth_latticeAmbient (a + N + N') k
  have hA : topologicalKrullDim ↥(closure A) ≤
      (((l P.twoRho + m P.twoRho - ν P.twoRho).toNat / 2 +
        jetsDimension k H (2 * (a + N))) : ℕ) := by
    refine topologicalKrullDim_le_add_of_fibres (graphLattice ρ (a + N) (a + N + N'))
      isClosed_closure (S := closure W) isClosed_closure ?_ (hdimW.trans (by exact_mod_cast hd))
      fun y _ hy => topologicalKrullDim_inter_fibre_le ρ hG P isClosed_closure
        (fun x hx hxc => exists_graphPoint_of_mem_loopGraphLocus ρ hG P _ N' (hAsub hx) hxc) hy
    exact fun x hx _ => hqA.closure (graphLattice ρ (a + N) (a + N + N')).left.continuous hx
  have := locallyOfFiniteType_prod (graphAmbient ρ (a + N) (a + N + N'))
    (graphAmbient ρ a (a + N))
  refine (topologicalKrullDim_le_add_of_fibres
    (prod.fst : graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N) ⟶ _)
    isClosed_closure isClosed_closure
    (fun x hx _ => hFA.closure (prod.fst : _ ⨯ graphAmbient ρ a (a + N) ⟶ _).left.continuous hx)
    hA (d := 0) fun y hyA hy => ?_).trans (by rw [add_zero])
  have := LocallyOfFiniteType.jacobsonSpace
    (graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N)).hom
  refine (topologicalKrullDim_le_zero_of_subsingleton_closedPoints
    (isClosed_closure.inter ((show IsClosed {y} from hy).preimage
      (prod.fst : _ ⨯ graphAmbient ρ a (a + N) ⟶ _).left.continuous)) ?_).trans (by simp)
  obtain ⟨g, hg, rfl⟩ := exists_graphPoint_of_mem_loopGraphLocus ρ hG P _ N' (hAsub hyA) hy
  -- closed points over the graph of `g` are pairs with one composite
  have key : ∀ x ∈ closure F ∩ (prod.fst : _ ⨯ graphAmbient ρ a (a + N) ⟶ _).left.base ⁻¹'
        {(graphPoint ρ (a + N) N' g hg).left.base (IsLocalRing.closedPoint k)},
      x ∈ closedPoints (graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N)).left →
      ∃ (h : LoopGroup k H k) (hh : ρ.IsBounded N h),
        (∀ j, graphWindow ρ a (a + (N' + N)) (g * h) j = graphWindow ρ a (a + (N' + N)) γ j) ∧
        (prod.lift (graphPoint ρ (a + N) N' g hg) (graphPoint ρ a N h hh)).left.base
          (IsLocalRing.closedPoint k) = x := by
    rintro x ⟨hxF, hxg⟩ hxc
    obtain ⟨p, rfl⟩ := exists_rationalPoint hxc
    have hsnd : (p ≫ prod.snd).left.base (IsLocalRing.closedPoint k) ∈ loopGraphLocus ρ a N := by
      refine closure_minimal
          (t := (prod.snd : graphAmbient ρ (a + N) (a + N + N') ⨯ _ ⟶ _).left.base
        ⁻¹' loopGraphLocus ρ a N) ?_ ((isClosed_loopGraphLocus ρ a N).preimage
          (prod.snd : graphAmbient ρ (a + N) (a + N + N') ⨯ _ ⟶ _).left.continuous) hxF
      rintro _ ⟨⟨g', h', hg', hh', -, -, rfl⟩, -⟩
      have e := congrArg (fun f => f.left.base (IsLocalRing.closedPoint k))
        (prod.lift_snd (graphPoint ρ (a + N) N' g' hg') (graphPoint ρ a N h' hh'))
      exact Set.mem_preimage.2 ((congrArg (· ∈ loopGraphLocus ρ a N) e).mpr
        (subset_closure ⟨⟨h', hh'⟩, rfl⟩))
    obtain ⟨h, hh, he⟩ :=
      exists_graphPoint_of_mem_loopGraphLocus ρ hG P a N hsnd
          (closedPoint_mem_closedPoints (p ≫ prod.snd))
    have hp : p = prod.lift (graphPoint ρ (a + N) N' g hg) (graphPoint ρ a N h hh) := by
      refine prod.hom_ext ?_ ?_
      · rw [prod.lift_fst]
        exact eq_of_closedPoint_eq hxg
      · rw [prod.lift_snd]
        exact eq_of_closedPoint_eq he.symm
    refine ⟨h, hh, hfac hg hh ?_, by rw [hp]⟩
    rw [← hp]
    have := ρ.smooth_latticeAmbient a k
    exact closure_minimal (fun _ hx => hx.2)
      ((show IsClosed {z.left.base (IsLocalRing.closedPoint k)} from
        closedPoint_mem_closedPoints z).preimage
        (graphComp ρ a (a + N) (a + N + N')).left.continuous) hxF
  rintro x ⟨hx, hxc⟩ x' ⟨hx', hxc'⟩
  obtain ⟨h, hh, hw, rfl⟩ := key x hx hxc
  obtain ⟨h', hh', hw', rfl⟩ := key x' hx' hxc'
  rw [graphPoint_eq_of_mul ρ hg hh hh' fun j => (hw j).trans (hw' j).symm]

end SatakePackage.LanglandsSatake

end
