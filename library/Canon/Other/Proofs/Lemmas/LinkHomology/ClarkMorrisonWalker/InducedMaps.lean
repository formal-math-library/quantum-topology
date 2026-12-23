import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.DegreeParts
import Mathlib.Algebra.Homology.Homotopy

/-!
# Induced maps on disoriented Khovanov homology

A homogeneous chain map induces exactly one map on homology of its degree, the identity the
identity and composites composites. Homotopic chain maps induce equal maps when the edges are
homogeneous: the part of the right degree of a homotopy is one as well.

## Main results

* `Canon.ClarkMorrisonWalker.exists_isInducedMap`;
* `Canon.ClarkMorrisonWalker.IsInducedMap.eq_of_homotopy`;
* `Canon.ClarkMorrisonWalker.IsInducedMap.comp`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' D'' : LinkDiagram}

/-- A morphism regarded as a combination of dotted cobordisms, between the diagrams themselves. -/
abbrev dottedMap {X Y : UndottedDisorientedCob R ω} (x : X ⟶ Y) :
    (DisorientedLocalCob.of X.smoothing : DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶
      DisorientedLocalCob.of Y.smoothing :=
  (UndottedDisorientedCob.toDotted R ω).map x

/-- Regarding combinations as dotted respects zero, sums and composites. -/
theorem dottedMap_zero (X Y : UndottedDisorientedCob R ω) : dottedMap (0 : X ⟶ Y) = 0 :=
  Functor.map_zero _ _ _

/-- Regarding combinations as dotted is additive. -/
theorem dottedMap_add {X Y : UndottedDisorientedCob R ω} (x y : X ⟶ Y) :
    dottedMap (x + y) = dottedMap x + dottedMap y :=
  Functor.map_add _

/-- Regarding combinations as dotted respects scalars. -/
theorem dottedMap_smul {X Y : UndottedDisorientedCob R ω} (c : R) (x : X ⟶ Y) :
    dottedMap (c • x) = c • dottedMap x :=
  Functor.map_smul _ _ _

/-- Regarding combinations as dotted respects composites. -/
theorem dottedMap_comp {X Y Z : UndottedDisorientedCob R ω} (x : X ⟶ Y) (y : Y ⟶ Z) :
    dottedMap (x ≫ y) = dottedMap x ≫ dottedMap y :=
  Functor.map_comp _ _ _

/-- Regarding combinations as dotted respects sums. -/
theorem dottedMap_sum {ι : Type*} (s : Finset ι) {X Y : UndottedDisorientedCob R ω}
    (x : ι → (X ⟶ Y)) : dottedMap (∑ i ∈ s, x i) = ∑ i ∈ s, dottedMap (x i) :=
  Functor.map_sum _ _ _

/-- The action of a matrix at a state: the sum of the chains followed by the entries. -/
theorem khAct_apply {r r' : ℤ}
    (x : ∀ (B : StateLayer D r) (B' : StateLayer D' r'), StateHom R ω B.1 B'.1)
    (v : KhChains R ω D r) (B' : StateLayer D' r') :
    khAct x v B' = ∑ B, v B ≫ dottedMap (x B B') := by
  show (∑ A : StateLayer D r, _ ∘ₗ LinearMap.proj A) v = _
  rw [LinearMap.sum_apply]
  rfl

/-- A product of matrices acts as the composite of their actions. -/
theorem khAct_khAct {r r' r'' : ℤ}
    (x : ∀ (B : StateLayer D r) (B' : StateLayer D' r'), StateHom R ω B.1 B'.1)
    (y : ∀ (B' : StateLayer D' r') (B'' : StateLayer D'' r''), StateHom R ω B'.1 B''.1)
    (v : KhChains R ω D r) :
    khAct y (khAct x v) = khAct (fun B B'' => ∑ B', x B B' ≫ y B' B'') v := by
  funext B''
  simp only [khAct_apply, Preadditive.sum_comp, dottedMap_sum, Preadditive.comp_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun B' _ => by
    rw [dottedMap_comp, ← Category.assoc]

/-- The action of a sum of matrices. -/
theorem khAct_add {r r' : ℤ}
    (x y : ∀ (B : StateLayer D r) (B' : StateLayer D' r'), StateHom R ω B.1 B'.1)
    (v : KhChains R ω D r) :
    khAct (fun B B' => x B B' + y B B') v = khAct x v + khAct y v := by
  funext B'
  simp only [Pi.add_apply, khAct_apply, dottedMap_add, Preadditive.comp_add,
    Finset.sum_add_distrib]

variable (R ω D) in
/-- The edges of the cube have the Euler characteristics that the shifts ask for. -/
def HasHomogeneousEdges : Prop :=
  ∀ B C : Finset (Fin D.numCrossings), edgeMap ω D B C ∈
    UndottedDisorientedCob.ofEulerChar R ω (stateShift D B - stateShift D C) _ _

/-- Composition with a combination of one Euler characteristic moves degrees by it. -/
theorem comp_toDotted_mem {X Y : UndottedDisorientedCob R ω} {n m k : ℤ} (hk : k + n = m)
    {z : TautologicalModule R ω X.smoothing}
    (hz : z ∈ Submodule.span R {z | ∃ f : DisorientedSurface DisorientedSmoothing.empty X.smoothing,
      f.degree = k ∧ z = DisorientedLocalCob.ofSurface f})
    {x : X ⟶ Y} (hx : x ∈ UndottedDisorientedCob.ofEulerChar R ω n X Y) :
    z ≫ dottedMap x ∈ Submodule.span R
      {z | ∃ f : DisorientedSurface DisorientedSmoothing.empty Y.smoothing,
        f.degree = m ∧ z = DisorientedLocalCob.ofSurface f} := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨f, hf, rfl⟩ := ha
    induction hx using Submodule.span_induction with
    | zero => rw [dottedMap_zero, Limits.comp_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [dottedMap_add, Preadditive.comp_add]; exact add_mem ha hb
    | smul c a _ ha => rw [dottedMap_smul, Linear.comp_smul]; exact Submodule.smul_mem _ c ha
    | mem b hb =>
      obtain ⟨g, hg, hχ, rfl⟩ := hb
      refine Submodule.subset_span ⟨f.stack g, ?_, DisorientedLocalCob.ofSurface_comp f g⟩
      have hdeg : g.degree = g.eulerChar := by
        unfold DisorientedSurface.degree
        rw [Multiset.map_congr rfl hg]
        simp
      rw [DisorientedSurface.degree_stack, hdeg, hχ, hf, hk]

/-- The chains of a degree at a state, by the degree of the surfaces. -/
theorem mem_khDegree_iff {r j : ℤ} {v : KhChains R ω D r} :
    v ∈ khDegree R ω D r j ↔ ∀ B : StateLayer D r, v B ∈ Submodule.span R
      {z | ∃ f : DisorientedSurface DisorientedSmoothing.empty (disorientedSmoothing D B.1),
        f.degree = j - stateShift D B.1 ∧ z = DisorientedLocalCob.ofSurface f} := by
  simp only [khDegree, Submodule.mem_pi, Set.mem_univ, forall_const, eq_sub_iff_add_eq]

variable {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'} {h'' : IsSquareZero R ω D''}

/-- A chain map acts by its entries. -/
theorem khChainsMap_eq_khAct (φ : disorientedComplex D h ⟶ disorientedComplex D' h') (r : ℤ) :
    khChainsMap φ r =
      khAct fun (B : StateLayer D r) (B' : StateLayer D' r) => mapEntry φ B.1 B'.1 :=
  congrArg khAct (funext fun B => funext fun B' => f_apply_eq_mapEntry φ r B B')

/-- A homogeneous map carries chains of one degree to chains of the degree raised by its own. -/
theorem khChainsMap_mem_khDegree {φ : disorientedComplex D h ⟶ disorientedComplex D' h'} {d : ℤ}
    (hφ : IsHomogeneous φ d) {r j : ℤ} {v : KhChains R ω D r} (hv : v ∈ khDegree R ω D r j) :
    khChainsMap φ r v ∈ khDegree R ω D' r (j + d) := by
  rw [mem_khDegree_iff] at hv ⊢
  intro B'
  rw [khChainsMap_eq_khAct, khAct_apply]
  refine sum_mem fun B _ => comp_toDotted_mem ?_ (hv B) (f_apply_eq_mapEntry φ r B B' ▸ hφ r B B')
  show j - stateShift D B.1 + (d + stateShift D B.1 - stateShift D' B'.1) = _
  ring

/-- Chain maps commute with the differentials on chains. -/
theorem khDifferential_khChainsMap (φ : disorientedComplex D h ⟶ disorientedComplex D' h')
    {r r' : ℤ} (hr : r + 1 = r') (v : KhChains R ω D r) :
    khDifferential R ω D' r r' (khChainsMap φ r v) =
      khChainsMap φ r' (khDifferential R ω D r r' v) := by
  subst hr
  rw [khChainsMap_eq_khAct, khChainsMap_eq_khAct, khDifferential, khDifferential, khAct_khAct,
    khAct_khAct]
  refine congrArg (fun x => khAct x v) (funext fun B => funext fun C => ?_)
  rw [sum_stateLayer_eq_sum (F := fun B' => mapEntry φ B.1 B' ≫ edgeMap ω D' B' C.1) fun B' hB' =>
      by rw [mapEntry_eq_zero φ (by simpa [stateHeight, B.2] using hB'), Limits.zero_comp],
    sum_stateLayer_eq_sum (F := fun A => edgeMap ω D B.1 A ≫ mapEntry φ A C.1) fun A hA => by
      rw [mapEntry_eq_zero φ (by simpa [stateHeight, C.2] using Ne.symm hA), Limits.comp_zero]]
  exact sum_mapEntry_comp_edgeMap φ B.1 C.1

/-- A composite acts on chains as the composite. -/
theorem khChainsMap_comp (φ : disorientedComplex D h ⟶ disorientedComplex D' h')
    (ψ : disorientedComplex D' h' ⟶ disorientedComplex D'' h'') (r : ℤ) (v : KhChains R ω D r) :
    khChainsMap (φ ≫ ψ) r v = khChainsMap ψ r (khChainsMap φ r v) := by
  rw [khChainsMap_eq_khAct, khChainsMap_eq_khAct, khChainsMap_eq_khAct, khAct_khAct]
  refine congrArg (fun x => khAct x v) (funext fun B => funext fun C => ?_)
  rw [mapEntry_comp, sum_stateLayer_eq_sum (F := fun B' => mapEntry φ B.1 B' ≫ mapEntry ψ B' C.1)]
  intro B' hB'
  rw [mapEntry_eq_zero φ (by simpa [stateHeight, B.2] using hB'), Limits.zero_comp]

/-- The identity acts as the identity on chains. -/
theorem khChainsMap_id (r : ℤ) (v : KhChains R ω D r) :
    khChainsMap (𝟙 (disorientedComplex D h)) r v = v := by
  classical
  funext B
  refine (khAct_apply _ v B).trans ?_
  rw [Finset.sum_eq_single B]
  · exact (congrArg (fun x => v B ≫ dottedMap x)
      (Mat_.id_apply_self (bracketObj R ω D r) B)).trans
        ((congrArg (v B ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))
  · intro A _ hA
    exact (congrArg (fun x => v A ≫ dottedMap x)
      (Mat_.id_apply_of_ne (bracketObj R ω D r) A B hA)).trans
        ((congrArg (v A ≫ ·) (dottedMap_zero _ _)).trans Limits.comp_zero)
  · exact fun hB => absurd (Finset.mem_univ B) hB

/-- Chains at a state are combinations of surfaces. -/
theorem mem_span_ofSurface {S : DisorientedSmoothing} (x : TautologicalModule R ω S) :
    x ∈ Submodule.span R (Set.range fun f : DisorientedSurface DisorientedSmoothing.empty S =>
      (DisorientedLocalCob.ofSurface f : TautologicalModule R ω S)) := by
  let mk : (Free.of R DisorientedSmoothing.empty ⟶ Free.of R S) →ₗ[R] TautologicalModule R ω S :=
    { toFun := (CategoryTheory.Quotient.functor _).map
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨a, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective x
  show mk a ∈ _
  induction a using Finsupp.induction_linear with
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | add a b ha hb => rw [_root_.map_add]; exact add_mem ha hb
  | single Y c =>
    obtain ⟨Y, rfl⟩ : ∃ Y' : DisorientedSurface DisorientedSmoothing.empty S,
        DottedDisorientedCobordism.mk Y' = Y := Quotient.exists_rep Y
    let y : Free.of R DisorientedSmoothing.empty ⟶ Free.of R S :=
      Finsupp.single (DottedDisorientedCobordism.mk Y) 1
    have e : mk (Finsupp.single (DottedDisorientedCobordism.mk Y) c) = c • mk y :=
      (congrArg mk (Finsupp.smul_single_one _ c).symm).trans (map_smul mk c y)
    exact (congrArg (· ∈ Submodule.span R _) e).mpr
      (Submodule.smul_mem _ c (Submodule.subset_span ⟨Y, rfl⟩))

/-- A boundary of a degree bounds a chain of that degree. -/
theorem exists_mem_khDegree_of_khDifferential_mem (hD : HasHomogeneousEdges R ω D) {r r' j : ℤ}
    {u : KhChains R ω D r} (hu : khDifferential R ω D r r' u ∈ khDegree R ω D r' j) :
    ∃ u' ∈ khDegree R ω D r j,
      khDifferential R ω D r r' u' = khDifferential R ω D r r' u := by
  classical
  choose P hP using fun (B : Finset (Fin D.numCrossings)) => exists_degreePart (R := R) (ω := ω)
    DisorientedSmoothing.empty (disorientedSmoothing D B) (j - stateShift D B)
  have hmem : ∀ B x, P B x ∈ Submodule.span R {z | ∃ f : DisorientedSurface
      DisorientedSmoothing.empty (disorientedSmoothing D B),
        f.degree = j - stateShift D B ∧ z = DisorientedLocalCob.ofSurface f} := by
    intro B x
    have hx := mem_span_ofSurface x
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mem a ha =>
      obtain ⟨Y, rfl⟩ := ha
      rw [hP]
      split_ifs with hY
      exacts [Submodule.subset_span ⟨Y, hY, rfl⟩, zero_mem _]
  have hcomm : ∀ B C (x : TautologicalModule R ω (disorientedSmoothing D B)),
      P C (x ≫ dottedMap (edgeMap ω D B C)) =
        P B x ≫ dottedMap (edgeMap ω D B C) := by
    intro B C x
    have hx := hD B C
    generalize edgeMap ω D B C = e at hx ⊢
    induction hx using Submodule.span_induction with
    | zero => rw [dottedMap_zero, Limits.comp_zero, map_zero, Limits.comp_zero]
    | add a b _ _ ha hb =>
      rw [dottedMap_add, Preadditive.comp_add, map_add, ha, hb, Preadditive.comp_add]
    | smul c a _ ha =>
      rw [dottedMap_smul, Linear.comp_smul, map_smul, ha, Linear.comp_smul]
    | mem g hg =>
      obtain ⟨g, hg, hχ, rfl⟩ := hg
      have hdeg : g.degree = stateShift D B - stateShift D C := by
        rw [← hχ]
        unfold DisorientedSurface.degree
        rw [Multiset.map_congr rfl hg]
        simp
      have hxs := mem_span_ofSurface x
      induction hxs using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb =>
        rw [Preadditive.add_comp, map_add, map_add, ha, hb, Preadditive.add_comp]
      | smul c a _ ha => rw [Linear.smul_comp, map_smul, ha, map_smul, Linear.smul_comp]
      | mem a ha =>
        obtain ⟨Y, rfl⟩ := ha
        rw [hP, show dottedMap (UndottedDisorientedCob.ofSurface g hg) =
          DisorientedLocalCob.ofSurface g from rfl]
        by_cases hY : Y.degree = j - stateShift D B
        · rw [if_pos hY, DisorientedLocalCob.ofSurface_comp, hP, if_pos]
          rw [DisorientedSurface.degree_stack, hY, hdeg]
          ring
        · rw [if_neg hY, Limits.zero_comp, DisorientedLocalCob.ofSurface_comp, hP, if_neg]
          rw [DisorientedSurface.degree_stack, hdeg]
          omega
  refine ⟨fun B => P B.1 (u B), mem_khDegree_iff.2 fun B => hmem _ _, ?_⟩
  funext C
  have hC : P C.1 (khDifferential R ω D r r' u C) = khDifferential R ω D r r' u C := by
    have := mem_khDegree_iff.1 hu C
    generalize khDifferential R ω D r r' u C = x at this ⊢
    induction this using Submodule.span_induction with
    | zero => rw [map_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | smul c a _ ha => rw [map_smul, ha]
    | mem z hz =>
      obtain ⟨f, hf, rfl⟩ := hz
      rw [hP, if_pos hf]
  rw [← hC, khDifferential, khAct_apply, khAct_apply, map_sum]
  exact Finset.sum_congr rfl fun B _ => (hcomm B.1 C.1 (u B)).symm

/-- The image of a cocycle, where it has the degree asked for. -/
theorem khChainsMap_mem_khCycles (φ : disorientedComplex D h ⟶ disorientedComplex D' h')
    {d r j : ℤ} (hφ : IsHomogeneous φ d) {v : KhChains R ω D r} (hv : v ∈ khCycles R ω D r j) :
    khChainsMap φ r v ∈ khCycles R ω D' r (j + d) := by
  refine ⟨khChainsMap_mem_khDegree hφ hv.1, ?_⟩
  show khDifferential R ω D' r (r + 1) _ = 0
  rw [khDifferential_khChainsMap φ rfl, show khDifferential R ω D r (r + 1) v = 0 from hv.2,
    map_zero]

/-- A homogeneous chain map induces a map on homology. -/
theorem exists_isInducedMap {φ : disorientedComplex D h ⟶ disorientedComplex D' h'} {d : ℤ}
    (hφ : IsHomogeneous φ d) : ∃ θ, IsInducedMap φ d θ := by
  let f : ∀ r j, khCycles R ω D r j →ₗ[R] khCycles R ω D' r (j + d) := fun r j =>
    (khChainsMap φ r).restrict fun v hv => khChainsMap_mem_khCycles φ hφ hv
  have hf : ∀ r j, khBoundaries R ω D r j ≤ (khBoundaries R ω D' r (j + d)).comap (f r j) := by
    rintro r j ⟨v, hv⟩ ⟨u, hu, e⟩
    refine ⟨khChainsMap φ (r - 1) u, khChainsMap_mem_khDegree hφ hu, ?_⟩
    rw [khDifferential_khChainsMap φ (sub_add_cancel r 1), e]
    rfl
  let θ : ∀ r j j', KhHomology R ω D r j →ₗ[R] KhHomology R ω D' r j' := fun r j j' =>
    if e : j' = j + d then e.symm ▸ Submodule.mapQ _ _ (f r j) (hf r j) else 0
  refine ⟨θ, fun r j => ⟨fun v => ⟨f r j v, rfl, ?_⟩, fun j' hj' => dif_neg hj'⟩⟩
  show (if e : j + d = j + d then e.symm ▸ Submodule.mapQ _ _ (f r j) (hf r j) else 0 :
    KhHomology R ω D r j →ₗ[R] KhHomology R ω D' r (j + d)) (khHomologyClass v) = _
  rw [dif_pos rfl]
  rfl

/-- Homotopic chain maps differ on cocycles by boundaries. -/
theorem exists_khDifferential_eq_sub {φ ψ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (H : Homotopy φ ψ) {r : ℤ} {v : KhChains R ω D (r + 1)}
    (hv : khDifferential R ω D (r + 1) (r + 1 + 1) v = 0) :
    ∃ u : KhChains R ω D' r, khDifferential R ω D' r (r + 1) u =
      khChainsMap φ (r + 1) v - khChainsMap ψ (r + 1) v := by
  let hh : ∀ (s t : ℤ) (B : StateLayer D s) (C : StateLayer D' t), StateHom R ω B.1 C.1 :=
    fun s t B C => H.hom s t B C
  have hc := H.comm (r + 1)
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel (r + 1) (r + 1 + 1) from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl), disorientedComplex_d,
    disorientedComplex_d] at hc
  have hentry : ∀ (B : StateLayer D (r + 1)) (C : StateLayer D' (r + 1)),
      mapEntry φ B.1 C.1 =
        (∑ A : StateLayer D (r + 1 + 1), edgeMap ω D B.1 A.1 ≫ hh (r + 1 + 1) (r + 1) A C) +
          (∑ A : StateLayer D' r, hh (r + 1) r B A ≫ edgeMap ω D' A.1 C.1) +
          mapEntry ψ B.1 C.1 := fun B C => by
    rw [← f_apply_eq_mapEntry φ, ← f_apply_eq_mapEntry ψ]
    exact congrFun (congrFun hc B) C
  refine ⟨khAct (hh (r + 1) r) v, ?_⟩
  rw [khChainsMap_eq_khAct, khChainsMap_eq_khAct, funext fun B => funext fun C => hentry B C,
    khAct_add, khAct_add, ← khAct_khAct, ← khAct_khAct,
    show khAct (fun (B : StateLayer D (r + 1)) (A : StateLayer D (r + 1 + 1)) =>
      edgeMap ω D B.1 A.1) v = 0 from hv, _root_.map_zero, zero_add, add_sub_cancel_right]
  rfl

/-- Maps induced by homotopic chain maps, of one degree, are equal. -/
theorem IsInducedMap.eq_of_homotopy (hD' : HasHomogeneousEdges R ω D')
    {φ ψ : disorientedComplex D h ⟶ disorientedComplex D' h'} (H : Homotopy φ ψ) {d : ℤ}
    {θ θ' : ∀ r j j', KhHomology R ω D r j →ₗ[R] KhHomology R ω D' r j'}
    (hθ : IsInducedMap φ d θ) (hθ' : IsInducedMap ψ d θ') : θ = θ' := by
  funext r j j'
  by_cases hj : j' = j + d
  swap
  · rw [(hθ r j).2 j' hj, (hθ' r j).2 j' hj]
  subst hj
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨w, hw, e⟩ := (hθ r j).1 v
  obtain ⟨w', hw', e'⟩ := (hθ' r j).1 v
  refine e.trans (Eq.trans ((Submodule.Quotient.eq _).2 ?_) e'.symm)
  obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
  obtain ⟨u, hu⟩ := exists_khDifferential_eq_sub H (v := v.1) v.2.2
  have key : khDifferential R ω D' r (r + 1) u = w.1 - w'.1 := by rw [hu, hw, hw']
  obtain ⟨u', hu', e''⟩ := exists_mem_khDegree_of_khDifferential_mem hD' (u := u)
    (show khDifferential R ω D' r (r + 1) u ∈ khDegree R ω D' (r + 1) (j + d) by
      rw [key]; exact sub_mem w.2.1 w'.2.1)
  show (w - w').1 ∈ Submodule.map (khDifferential R ω D' (r + 1 - 1) (r + 1)) _
  suffices key' : ∀ s, s = r → (w - w').1 ∈ Submodule.map (khDifferential R ω D' s (r + 1))
      (khDegree R ω D' s (j + d)) from key' _ (add_sub_cancel_right r 1)
  rintro _ rfl
  exact ⟨u', hu', e''.trans key⟩

/-- The identity induces the identity. -/
theorem IsInducedMap.apply_self_eq_id {θ : ∀ r j j', KhHomology R ω D r j →ₗ[R]
    KhHomology R ω D r j'}
    (hθ : IsInducedMap (𝟙 (disorientedComplex D h)) 0 θ) (r j : ℤ) :
    θ r j j = LinearMap.id := by
  suffices H : ∀ j', j' = j + 0 → ∀ x : KhHomology R ω D r j, HEq (θ r j j' x) x from
    LinearMap.ext fun x => eq_of_heq (H j (add_zero j).symm x)
  rintro _ rfl x
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨w, hw, e⟩ := (hθ r j).1 v
  rw [show (khBoundaries R ω D r j).mkQ v = khHomologyClass v from rfl, e]
  have : ∀ j', j' = j → ∀ w : khCycles R ω D r j', w.1 = v.1 →
      HEq (khHomologyClass w) (khHomologyClass v) := by
    rintro _ rfl w hw
    exact heq_of_eq (congrArg _ (Subtype.ext hw))
  exact this _ (add_zero j) w (hw.trans (khChainsMap_id r v.1))

/-- Composites induce composites. -/
theorem IsInducedMap.comp {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    {ψ : disorientedComplex D' h' ⟶ disorientedComplex D'' h''} {d d' : ℤ}
    {θ : ∀ r j j', KhHomology R ω D r j →ₗ[R] KhHomology R ω D' r j'}
    {θ' : ∀ r j j', KhHomology R ω D' r j →ₗ[R] KhHomology R ω D'' r j'}
    (hθ : IsInducedMap φ d θ) (hθ' : IsInducedMap ψ d' θ') :
    IsInducedMap (φ ≫ ψ) (d + d') fun r j j'' => ∑ᶠ j', θ' r j' j'' ∘ₗ θ r j j' := by
  intro r j
  have hone : ∀ j'', (∑ᶠ j', θ' r j' j'' ∘ₗ θ r j j') =
      θ' r (j + d) j'' ∘ₗ θ r j (j + d) := fun j'' =>
    finsum_eq_single _ _ fun j' hj' => by rw [(hθ r j).2 j' hj', LinearMap.comp_zero]
  refine ⟨fun v => ?_, fun j'' hj'' => ?_⟩
  · obtain ⟨w, hw, e⟩ := (hθ r j).1 v
    obtain ⟨u, hu, e'⟩ := (hθ' r (j + d)).1 w
    suffices H : ∀ k, k = j + d + d' → ∃ u : khCycles R ω D'' r k,
        u.1 = khChainsMap (φ ≫ ψ) r v.1 ∧
          (∑ᶠ j', θ' r j' k ∘ₗ θ r j j') (khHomologyClass v) = khHomologyClass u from
      H _ (add_assoc j d d').symm
    rintro _ rfl
    refine ⟨u, by rw [hu, hw, khChainsMap_comp], ?_⟩
    rw [hone, LinearMap.comp_apply, e, e']
  · show (∑ᶠ j', θ' r j' j'' ∘ₗ θ r j j') = 0
    rw [hone, (hθ' r (j + d)).2 j'' (by rwa [add_assoc]), LinearMap.zero_comp]

end Canon.ClarkMorrisonWalker
