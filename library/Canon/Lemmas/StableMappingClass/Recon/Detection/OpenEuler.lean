/-
The sums over graphs of the classes one on the open strata.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected
import Canon.Lemmas.StableMappingClass.Recon.Detection.GluingSpan
import Canon.Lemmas.StableMappingClass.Recon.Detection.OpenStratum
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Map
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Action
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.NodeTerms
import Canon.Lemmas.StableMappingClass.Recon.Gysin.SmoothTransport

/-!
# The sums over graphs with the class one at every vertex, on the open strata

Give every vertex the products of powers of `ψ` and every edge the indices zero: the sum over
graphs with `N` edges is that of their push-forwards of one.  By the laws of the two gluings, and
cutting a graph edge by edge, its pull-back to the smooth curves at the vertices of a graph with
`E` edges is zero for `N > E` and the product of the classes `-ψ' - ψ''` of the edges for `N = E`.

## Main definitions

* `StableMappingClass.Recon.unitCoeff`, `unitEdge`, `unitSum`: the sums.
* `StableMappingClass.Recon.slotClass`, `edgeEuler`: the classes on the vertices of a graph.

## Main results

* `StableMappingClass.Recon.isOpenEulerAt`: the pull-backs.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli
open Function (Bijective)

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

/-- The classes of the vertices: products of powers of `ψ`. -/
def unitCoeff : ∀ g n, (Fin n → ℕ × Fin 1) → ComplexCohomology (M.space g n) :=
  vertexCoeff M (fun g n => (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).smulRight
    (1 : ComplexCohomology (M.space g n))) (Module.Basis.singleton (Fin 1) ℂ)

/-- The edges carry the indices zero. -/
def unitEdge (x y : ℕ × Fin 1) : ℂ :=
  if x.1 = 0 ∧ y.1 = 0 then 1 else 0

/-- The edge matrix is symmetric. -/
theorem unitEdge_symm (x y : ℕ × Fin 1) : unitEdge x y = unitEdge y x := by
  simp only [unitEdge, and_comm]

/-- The sum over the graphs with `N` edges of the push-forwards of one. -/
def unitSum (N g n : ℕ) : ComplexCohomology (M.space g n) :=
  graphCoeff M unitEdge (unitCoeff M) N g n fun _ => (0, 0)

/-- The products of powers of `ψ`. -/
theorem unitCoeff_eq {g n : ℕ} (p : Fin n → ℕ × Fin 1) :
    unitCoeff M g n p = psiProduct M fun a => (p a).1 := by
  simp [unitCoeff, vertexCoeff]

/-- The contraction with the edge matrix. -/
theorem pairSum_unitEdge {A : Type*} [AddCommGroup A] [Module ℂ A] {K : ℕ} (hK : 0 < K)
    (f : ℕ × Fin 1 → ℕ × Fin 1 → A) : pairSum K unitEdge f = f (0, 0) (0, 0) := by
  rw [pairSum, Finset.sum_eq_single (0, 0), Finset.sum_eq_single (0, 0)]
  · simp [unitEdge]
  · intro y _ hy
    rw [unitEdge, if_neg fun h => hy (Prod.ext h.2 (Subsingleton.elim _ _)), zero_smul]
  · simp [hK]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [unitEdge, if_neg fun h => hx (Prod.ext h.1 (Subsingleton.elim _ _)), zero_smul]
  · simp [hK]

variable {g n : ℕ}

/-- The class `ψ` at the point of a slot. -/
def slotClass (Γ : StableGraph g n) (s : Γ.Slot) :
    ComplexCohomology (∀ v, M.space (Γ.genus v) (Γ.valence v)) :=
  ComplexCohomology.pullback
    (vertexProjection M Γ.genus Γ.valence (Cut.slotPoint Γ s).1) (M.psiClass (Cut.slotPoint Γ s).2)

/-- `-ψ' - ψ''` for an edge. -/
def edgeClass (Γ : StableGraph g n) (k : Fin Γ.numEdges) :
    ComplexCohomology (∀ v, M.space (Γ.genus v) (Γ.valence v)) :=
  -(slotClass M Γ (.inr (k, false)) + slotClass M Γ (.inr (k, true)))

/-- The product over the edges. -/
def edgeEuler (Γ : StableGraph g n) : ComplexCohomology (∀ v, M.space (Γ.genus v) (Γ.valence v)) :=
  (List.ofFn (edgeClass M Γ)).prod

/-- The inclusion of the smooth curves at all vertices. -/
def openInclusion (Γ : StableGraph g n) :
    C(smoothVertices M Γ, ∀ v, M.space (Γ.genus v) (Γ.valence v)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The gluing map on the smooth curves at all vertices. -/
def openMap (Γ : StableGraph g n) : C(smoothVertices M Γ, M.space g n) :=
  (M.glueGraph Γ).comp (openInclusion M Γ)

variable {M} {Γ : StableGraph g n}

/-- A class of degree two commutes with every class. -/
theorem commute_slotClass (s : Γ.Slot)
    (x : ComplexCohomology (∀ v, M.space (Γ.genus v) (Γ.valence v))) :
    Commute (slotClass M Γ s) x := by
  rw [slotClass]
  exact ((isEvenClass_of_isPureDegree even_two ⟨M.psi _, rfl⟩).pullback _).commute x

/-- The classes of the edges commute with every class. -/
theorem commute_edgeClass (k : Fin Γ.numEdges)
    (x : ComplexCohomology (∀ v, M.space (Γ.genus v) (Γ.valence v))) :
    Commute (edgeClass M Γ k) x :=
  ((commute_slotClass _ x).add_left (commute_slotClass _ x)).neg_left

/-- The classes of the slots of a full part. -/
theorem pullback_slotClass {h m : ℕ} {L : StableGraph h m} {q : Cut.Part Γ L} (hq : q.IsFull)
    (hψ : PsiGluingFacts M)
    {f : C((∀ v, M.space (Γ.genus v) (Γ.valence v)), ∀ v, M.space (L.genus v) (L.valence v))}
    (hf : ∀ x v, f x v = Cut.Part.vertexMap M hq v (x (q.vertex v))) (s : L.Slot) :
    ComplexCohomology.pullback f (slotClass M L s) = slotClass M Γ (q.slot s) := by
  have hproj : (vertexProjection M L.genus L.valence (Cut.slotPoint L s).1).comp f =
      (Cut.Part.vertexMap M hq (Cut.slotPoint L s).1).comp
        (vertexProjection M Γ.genus Γ.valence (q.vertex (Cut.slotPoint L s).1)) :=
    ContinuousMap.ext fun x => hf x _
  rw [slotClass, singularCohomologyRingMap_map, hproj, ← singularCohomologyRingMap_map]
  rw [Cut.Part.pullback_vertexMap_psiClass M hψ.relabel hq _ _, slotClass]
  have hp := Cut.Part.slotPoint_eq hq s
  generalize Cut.slotPoint Γ (q.slot s) = p at hp ⊢
  subst hp
  rfl

/-- The classes of the edges of a full part. -/
theorem pullback_edgeEuler {h m : ℕ} {L : StableGraph h m} {q : Cut.Part Γ L} (hq : q.IsFull)
    (hψ : PsiGluingFacts M)
    {f : C((∀ v, M.space (Γ.genus v) (Γ.valence v)), ∀ v, M.space (L.genus v) (L.valence v))}
    (hf : ∀ x v, f x v = Cut.Part.vertexMap M hq v (x (q.vertex v))) :
    ComplexCohomology.pullback f (edgeEuler M L) =
      ((List.ofFn q.edge).map (edgeClass M Γ)).prod := by
  rw [edgeEuler, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
  simp only [Function.comp_apply, edgeClass, map_neg, map_add, pullback_slotClass hq hψ hf]
  rfl

/-- The vertices of a full part of smooth curves are smooth. -/
theorem vertexMap_notMem_boundary (hM : M.IsDeligneMumford) {h m : ℕ} {L : StableGraph h m}
    {q : Cut.Part Γ L} (hq : q.IsFull) (v : Fin L.numVertices)
    {x : M.space (Γ.genus (q.vertex v)) (Γ.valence (q.vertex v))}
    (hx : x ∉ M.toModularGluingData.boundary _ _) :
    Cut.Part.vertexMap M hq v x ∉ M.toModularGluingData.boundary _ _ := by
  obtain ⟨S, -⟩ := exists_smoothModel hM
  have hcast : ∀ {g' n' g'' n'' : ℕ} (hg : g' = g'') (hn : n' = n'') (y : M.space g' n'),
      y ∉ M.toModularGluingData.boundary g' n' →
        Cut.Part.castMap M hg hn y ∉ M.toModularGluingData.boundary g'' n'' := by
    intro _ _ _ _ hg hn y hy
    subst hg hn
    exact hy
  obtain ⟨C, hC, hCe⟩ := S.exists_smooth_eq (hcast (q.genus_vertex v) (hq.valence_eq v) x hx)
  rw [Cut.Part.vertexMap, ContinuousMap.comp_apply,
    ← (S.equiv _ _).symm_apply_apply (Cut.Part.castMap M _ _ x), hCe,
    ← (S.equiv _ _).symm_apply_apply ((M.relabel _).hom _)]
  erw [S.relabel_eq _ _ (L.two_lt_valence v) _ C hC]
  exact S.symm_notMem hC

section Laws

variable (hM : M.IsDeligneMumford) (C : GluingCalculus M) (H : IntersectionFacts M)

include C in
/-- The classes of the vertices are natural, even and raised by `ψ`. -/
theorem isVertexClass_unitCoeff : IsVertexClass (unitCoeff M) := by
  have hc : IsColouredFamily (unitCoeff M) := isColouredFamily_vertexCoeff _ C.toPsiGluingFacts
    (fun g m _ v => by
      simpa using (isEvenClass_one (X := M.space g m)).smul (∏ i, v i))
    (fun g m _ σ v => by simp [Equiv.prod_comp σ v]) _
  refine ⟨hc, fun g n _ j p => ?_⟩
  rw [unitCoeff_eq, unitCoeff_eq, psiProduct, psiProduct]
  have key : ∀ {A : Type 1} [Ring A] (m : ℕ) (f : Fin m → A), (∀ i, ∀ x, Commute (f i) x) →
      ∀ (k : Fin m → ℕ) (j : Fin m), f j * (List.ofFn fun a => f a ^ k a).prod =
        (List.ofFn fun a => f a ^ Function.update k j (k j + 1) a).prod := by
    intro A _ m
    induction m with
    | zero => exact fun _ _ _ j => j.elim0
    | succ m ih =>
      intro f hf k j
      simp only [List.ofFn_succ, List.prod_cons]
      induction j using Fin.cases with
      | zero => simp [← mul_assoc, ← pow_succ', Fin.succ_ne_zero]
      | succ j =>
        rw [← mul_assoc, ((hf j.succ _)).eq, mul_assoc,
          ih (fun a => f a.succ) (fun i => hf i.succ) (fun a => k a.succ) j]
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        congr 3
        funext a
        by_cases ha : a = j <;> simp [ha]
  rw [key n (fun a => M.psiClass a) (fun i x =>
    (isEvenClass_of_isPureDegree even_two ⟨M.psi i, rfl⟩).commute x) (fun a => (p a).1) j]
  congr 2
  funext a
  by_cases ha : a = j <;> simp [ha]

variable (hloop : ∀ N, HasLoopLaw M unitEdge (unitCoeff M) unitEdge N)
  (hpair : ∀ N, HasPairLaw M unitEdge (unitCoeff M) unitEdge N)

/-- What is proved of a graph by cutting: the pull-backs of the classes at the legs and of the
sums. -/
def IsOpenEulerAt (M : ModuliIntersectionData.{1}) {g n : ℕ} (Γ : StableGraph g n) : Prop :=
  (∀ j, ComplexCohomology.pullback (openMap M Γ) (M.psiClass j) =
    ComplexCohomology.pullback (openInclusion M Γ) (slotClass M Γ (.inl j))) ∧
  (∀ N, Γ.numEdges < N → ComplexCohomology.pullback (openMap M Γ) (unitSum M N g n) = 0) ∧
  ComplexCohomology.pullback (openMap M Γ) (unitSum M Γ.numEdges g n) =
    ComplexCohomology.pullback (openInclusion M Γ) (edgeEuler M Γ)

include hM C in
/-- The sums of graphs with edges vanish on the smooth curves. -/
theorem pullback_smoothInclusion_unitSum (h : 2 < 2 * g + n) (N : ℕ) :
    ComplexCohomology.pullback (smoothInclusion M g n) (unitSum M (N + 1) g n) = 0 := by
  rw [unitSum, graphCoeff_succ, boundaryPush, map_smul, map_smul, map_add, map_sum, map_sum]
  have hcpt := fun g n => compactSpace_space hM g n
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero, smul_zero, smul_zero]
  · intro z _
    have := z.2
    refine pullback_smoothInclusion_eq_zero_of_mem_boundary hM h (by omega) (fun x => Or.inr ?_)
      (C.isPushforward_loopPush z.2 (by omega) _)
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨(z.1 : ℕ), z.2, 1, x, by rw [M.relabel_one]; rfl⟩
  · intro s _
    have := s.genus_eq; have := s.card_add_card_compl
    have := s.stable_fst; have := s.stable_snd
    refine pullback_smoothInclusion_eq_zero_of_mem_boundary hM h (by omega) (fun x => Or.inl ?_)
      (C.isPushforward_labelPush s.genus_eq (splitLabel s) s.stable_fst s.stable_snd _)
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨_, _, _, _, s.genus_eq, card_labels (splitLabel s), labelPerm (splitLabel s), x, rfl⟩

include hM C H in
/-- The graph without edges. -/
theorem isOpenEulerAt_of_noEdge (Γ : StableGraph g n) (hΓ : Γ.numEdges = 0) :
    IsOpenEulerAt M Γ := by
  have hs : 2 < 2 * g + n := H.stable_of_nonempty g n ⟨M.glueGraph Γ fun v =>
    (connectedSpace_space hM (Γ.two_lt_valence v)).toNonempty.some⟩
  obtain rfl := eq_smoothGraph hs Γ hΓ
  let w₀ : Fin (smoothGraph g n hs).numVertices := ⟨0, one_pos⟩
  have hv := valence_smoothGraph hs w₀
  have hheq : ∀ x, HEq (openMap M (smoothGraph g n hs) x) (x.1 w₀) := fun x =>
    H.glueGraph_of_noEdge g n _ rfl x.1
  have hpsi : ∀ {m : ℕ} (_ : m = n) (p : C(smoothVertices M (smoothGraph g n hs), M.space g m)),
      (∀ x, HEq (openMap M (smoothGraph g n hs) x) (p x)) → ∀ a : Fin m,
        ComplexCohomology.pullback (openMap M (smoothGraph g n hs)) (M.psiClass (Fin.cast ‹_› a)) =
          ComplexCohomology.pullback p (M.psiClass a) := by
    intro m hm p hp a
    subst hm
    rw [ContinuousMap.ext fun x => eq_of_heq (hp x)]
    rfl
  have hmem : ∀ {m : ℕ} (_ : m = n) (y : M.space g n) (z : M.space g m), HEq y z →
      z ∈ (M.toModularGluingData.boundary g m)ᶜ → y ∈ (M.toModularGluingData.boundary g n)ᶜ := by
    intro m hm y z hyz hz
    subst hm
    rwa [eq_of_heq hyz]
  refine ⟨fun j => ?_, fun N hN => ?_, ?_⟩
  · have hp : Cut.slotPoint (smoothGraph g n hs) (.inl j) = ⟨w₀, Fin.cast hv.symm j⟩ := by
      conv_lhs => rw [show (Sum.inl j : (smoothGraph g n hs).Slot) =
        (smoothGraph g n hs).slot w₀ (Fin.cast hv.symm j) by simp [slot_smoothGraph hs]]
      exact Cut.slotPoint_slot _ ⟨w₀, _⟩
    have e := hpsi hv ((vertexProjection M (smoothGraph g n hs).genus
      (smoothGraph g n hs).valence w₀).comp (openInclusion M _)) hheq (Fin.cast hv.symm j)
    rw [slotClass, hp, singularCohomologyRingMap_map]
    exact (congrArg (ComplexCohomology.pullback (openMap M _))
      (congrArg M.psiClass (Fin.ext rfl))).trans e
  · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    let f : C(smoothVertices M (smoothGraph g n hs),
        ((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n))) :=
      ⟨fun x => ⟨openMap M _ x, hmem hv _ _ (hheq x) (x.2 w₀)⟩,
        (openMap M _).continuous.subtype_mk _⟩
    rw [show openMap M (smoothGraph g n hs) = (smoothInclusion M g n).comp f from rfl,
      ← singularCohomologyRingMap_map, pullback_smoothInclusion_unitSum hM C hs N, map_zero]
  · change ComplexCohomology.pullback (openMap M _) (unitSum M 0 g n) = _
    rw [unitSum, graphCoeff_zero, unitCoeff_eq, edgeEuler,
      show (List.ofFn (edgeClass M (smoothGraph g n hs))) = [] from List.ofFn_zero]
    simp [psiProduct]

include hM C H hpair in
/-- A graph cut at a separating edge. -/
theorem isOpenEulerAt_of_sepCut {e : Fin Γ.numEdges} {s : Split g n}
    {L : StableGraph s.genusFst (s.legs.card + 1)} {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)}
    (d : Cut.SepCut Γ e s L R) (hL : IsOpenEulerAt M L) (hR : IsOpenEulerAt M R) :
    IsOpenEulerAt M Γ := by
  set ι := openInclusion M Γ
  let fL : C((∀ v, M.space (Γ.genus v) (Γ.valence v)), ∀ v, M.space (L.genus v) (L.valence v)) :=
    ContinuousMap.fst.comp (Cut.SepCut.cutMap M d)
  let fR : C((∀ v, M.space (Γ.genus v) (Γ.valence v)), ∀ v, M.space (R.genus v) (R.valence v)) :=
    ContinuousMap.snd.comp (Cut.SepCut.cutMap M d)
  let cut : C(smoothVertices M Γ, smoothVertices M L × smoothVertices M R) :=
    ⟨fun x => (⟨fL x.1, fun v => vertexMap_notMem_boundary hM d.isFull_fst v (x.2 _)⟩,
      ⟨fR x.1, fun v => vertexMap_notMem_boundary hM d.isFull_snd v (x.2 _)⟩),
      ((fL.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
        ((fR.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hmap : openMap M Γ = (labelGlue M s.genus_eq (splitLabel s)).comp
      (((openMap M L).prodMap (openMap M R)).comp cut) :=
    ContinuousMap.ext fun x => Cut.SepCut.glueGraph_eq hM d x.1
  have hsum := Fintype.card_of_bijective d.bijective_edge
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hsum
  have hfst : ∀ (x : ComplexCohomology (M.space s.genusFst (s.legs.card + 1))) a,
      ComplexCohomology.pullback (openMap M L) x =
        ComplexCohomology.pullback (openInclusion M L) a →
      ComplexCohomology.pullback (((openMap M L).prodMap (openMap M R)).comp cut)
        (ComplexCohomology.pullback (ContinuousMap.fst : C(M.space s.genusFst (s.legs.card + 1) ×
          M.space s.genusSnd (s.legsᶜ.card + 1), M.space s.genusFst (s.legs.card + 1))) x) =
        ComplexCohomology.pullback ι (ComplexCohomology.pullback fL a) := by
    intro x a h
    have e1 := congrArg (ComplexCohomology.pullback (ContinuousMap.fst.comp cut)) h
    rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map] at e1
    rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    exact e1
  have hsnd : ∀ (x : ComplexCohomology (M.space s.genusSnd (s.legsᶜ.card + 1))) a,
      ComplexCohomology.pullback (openMap M R) x =
        ComplexCohomology.pullback (openInclusion M R) a →
      ComplexCohomology.pullback (((openMap M L).prodMap (openMap M R)).comp cut)
        (ComplexCohomology.pullback (ContinuousMap.snd : C(M.space s.genusFst (s.legs.card + 1) ×
          M.space s.genusSnd (s.legsᶜ.card + 1), M.space s.genusSnd (s.legsᶜ.card + 1))) x) =
        ComplexCohomology.pullback ι (ComplexCohomology.pullback fR a) := by
    intro x a h
    have e1 := congrArg (ComplexCohomology.pullback (ContinuousMap.snd.comp cut)) h
    rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map] at e1
    rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    exact e1
  set φ := ComplexCohomology.pullback (((openMap M L).prodMap (openMap M R)).comp cut)
  have hΨ : φ (sepExcess M s.genusFst s.legs.card s.genusSnd s.legsᶜ.card) =
      -ComplexCohomology.pullback ι (edgeClass M Γ e) := by
    rw [sepExcess, map_add, hfst _ _ (hL.1 _), hsnd _ _ (hR.1 _),
      pullback_slotClass d.isFull_fst C.toPsiGluingFacts (fun _ _ => rfl),
      pullback_slotClass d.isFull_snd C.toPsiGluingFacts (fun _ _ => rfl)]
    simp [edgeClass, Cut.Part.slot, d.leg_fst, d.leg_snd]
  let Φ : ℕ → ComplexCohomology (smoothVertices M Γ) := fun N => ∑ a : Fin (N + 1),
    φ (pairClass (unitSum M a s.genusFst (s.legs.card + 1))
      (unitSum M (N - a) s.genusSnd (s.legsᶜ.card + 1)))
  have hcalc : ∀ N, ComplexCohomology.pullback (openMap M Γ) (unitSum M N g n) =
      Φ N + ComplexCohomology.pullback ι (edgeClass M Γ e) * prevTerm Φ N := by
    intro N
    have hK : 0 < 3 * g + n - 2 := by
      have := s.stable_fst; have := s.stable_snd
      have := s.genus_eq; have := s.card_add_card_compl; omega
    have hsnoc : ∀ m, (Fin.snoc (fun _ : Fin m => ((0, 0) : ℕ × Fin 1)) (0, 0) :
        Fin (m + 1) → ℕ × Fin 1) = fun _ => (0, 0) := fun m => by
      funext i
      induction i using Fin.lastCases <;> simp
    have hnode : ∀ L, φ (pairSum (3 * g + n - 2) unitEdge (pairFamily M unitEdge (unitCoeff M)
        (fun _ : Fin n => (0, 0)) s.genusFst s.legs.card s.genusSnd s.legsᶜ.card
        (splitLabel s) L)) = Φ L := fun L => by
      rw [pairSum_unitEdge hK, pairFamily, map_sum]
      simp only [hsnoc]
      rfl
    rw [hmap, ← singularCohomologyRingMap_map, unitSum,
      (hpair N).pullback_labelGlue C H (isVertexClass_unitCoeff C) unitEdge_symm s.genus_eq
        (splitLabel s) s.stable_fst s.stable_snd le_rfl, nodeTerm]
    change φ _ = _
    rw [map_sub, map_mul, hΨ, hnode, map_prevTerm φ (map_zero φ), neg_mul, sub_neg_eq_add]
    simp only [hnode]
  have hvan : ∀ N, L.numEdges + R.numEdges < N → Φ N = 0 := fun N hN =>
    Finset.sum_eq_zero fun a _ => by
      rw [pairClass, map_mul]
      rcases Nat.lt_or_ge L.numEdges a with ha | ha
      · rw [hfst _ 0 (by rw [hL.2.1 _ ha, map_zero]), map_zero, map_zero, zero_mul]
      · rw [hsnd _ 0 (by rw [hR.2.1 (N - a) (by omega), map_zero]), map_zero, map_zero, mul_zero]
  refine ⟨fun j => ?_, fun N hN => ?_, ?_⟩
  · rw [hmap, ← singularCohomologyRingMap_map]
    change φ _ = _
    obtain ⟨i | i, rfl⟩ := (splitLabel s).surjective j
    · rw [C.pullback_labelGlue_psiClass_inl s.genus_eq _ s.stable_fst s.stable_snd,
        hfst _ _ (hL.1 _), pullback_slotClass d.isFull_fst C.toPsiGluingFacts (fun _ _ => rfl)]
      simp [ι, Cut.Part.slot, d.leg_fst, splitLabel, Split.label]
    · rw [C.pullback_labelGlue_psiClass_inr s.genus_eq _ s.stable_fst s.stable_snd,
        hsnd _ _ (hR.1 _), pullback_slotClass d.isFull_snd C.toPsiGluingFacts (fun _ _ => rfl)]
      simp [ι, Cut.Part.slot, d.leg_snd, splitLabel, Split.label]
  · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [hcalc, hvan _ (by omega), prevTerm_succ, hvan _ (by omega), mul_zero, add_zero]
  · rw [hcalc, hvan _ (by omega), zero_add,
      show Γ.numEdges = (L.numEdges + R.numEdges) + 1 by omega,
      prevTerm_succ]
    have hone : Φ (L.numEdges + R.numEdges) =
        ComplexCohomology.pullback ι (((List.ofFn d.fst.edge ++ List.ofFn d.snd.edge).map
          (edgeClass M Γ)).prod) := by
      refine (Finset.sum_eq_single (⟨L.numEdges, by omega⟩ : Fin _) (fun a _ ha => ?_)
        (by simp)).trans ?_
      · rw [pairClass, map_mul]
        rcases Nat.lt_or_gt_of_ne (fun h => ha (Fin.ext h)) with h | h
        · rw [hsnd _ 0 (by rw [hR.2.1 _ (by simp only at h ⊢; omega), map_zero]), map_zero,
            map_zero,
            mul_zero]
        · rw [hfst _ 0 (by rw [hL.2.1 _ h, map_zero]), map_zero, map_zero, zero_mul]
      · rw [pairClass, map_mul, hfst _ _ hL.2.2, Nat.add_sub_cancel_left, hsnd _ _ hR.2.2,
          pullback_edgeEuler d.isFull_fst C.toPsiGluingFacts (fun _ _ => rfl),
          pullback_edgeEuler d.isFull_snd C.toPsiGluingFacts (fun _ _ => rfl), ← map_mul,
          List.map_append, List.prod_append]
    rw [hone, ← map_mul]
    refine congrArg _ ?_
    rw [edgeEuler, ← prod_map_eq_prod_ofFn (G := edgeClass M Γ) (fun k l => commute_edgeClass k _)
      (l := e :: (List.ofFn d.fst.edge ++ List.ofFn d.snd.edge)), List.map_cons, List.prod_cons]
    · have hb := d.bijective_edge.1
      refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_append.2
        ⟨List.nodup_ofFn.2 fun a b h => Sum.inl_injective (Sum.inl_injective (hb
            (a₁ := .inl (.inl a)) (a₂ := .inl (.inl b)) h)),
          List.nodup_ofFn.2 fun a b h => Sum.inr_injective (Sum.inl_injective (hb
            (a₁ := .inl (.inr a)) (a₂ := .inl (.inr b)) h)), fun x hx y hy hxy => ?_⟩⟩
      · rcases List.mem_append.1 h with h | h <;> obtain ⟨a, ha⟩ := List.mem_ofFn.1 h
        · exact Sum.inl_ne_inr (hb (a₁ := .inl (.inl a)) (a₂ := .inr ()) ha)
        · exact Sum.inl_ne_inr (hb (a₁ := .inl (.inr a)) (a₂ := .inr ()) ha)
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
        obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hy
        exact Sum.inl_ne_inr (Sum.inl_injective
          (hb (a₁ := .inl (.inl a)) (a₂ := .inl (.inr b)) hxy))
    · intro k
      obtain ⟨(a | a) | u, rfl⟩ := d.bijective_edge.2 k <;> simp

include hM C hloop in
/-- A graph with legs cut at a non-separating edge. -/
theorem isOpenEulerAt_of_loopCut {e : Fin Γ.numEdges} {z : {g' : Fin g // (g' : ℕ) + 1 = g}}
    {L : StableGraph (z.1 : ℕ) (n + 2)} (d : Cut.LoopCut Γ e z L) (hn : 1 ≤ n)
    (hL : IsOpenEulerAt M L) : IsOpenEulerAt M Γ := by
  have hs : 2 < 2 * (z.1 : ℕ) + (n + 2) := by have := z.2; omega
  set ι := openInclusion M Γ
  let f := Cut.LoopCut.cutMap M d
  let cut : C(smoothVertices M Γ, smoothVertices M L) :=
    ⟨fun x => ⟨f x.1, fun v => vertexMap_notMem_boundary hM d.isFull v (x.2 _)⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hmap : openMap M Γ = (M.glueNonsep (n := n) z.2).hom.comp ((openMap M L).comp cut) :=
    ContinuousMap.ext fun x => Cut.LoopCut.glueGraph_eq hM d x.1
  have hsum := Fintype.card_of_bijective d.bijective_edge
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hsum
  set φ := ComplexCohomology.pullback ((openMap M L).comp cut)
  have hpart : ∀ (x : ComplexCohomology (M.space (z.1 : ℕ) (n + 2))) a,
      ComplexCohomology.pullback (openMap M L) x =
        ComplexCohomology.pullback (openInclusion M L) a →
      φ x = ComplexCohomology.pullback ι (ComplexCohomology.pullback f a) := by
    intro x a h
    have e1 := congrArg (ComplexCohomology.pullback cut) h
    rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map] at e1
    rw [singularCohomologyRingMap_map]
    exact e1
  have hΨ : φ (loopExcess M (z.1 : ℕ) n) = -ComplexCohomology.pullback ι (edgeClass M Γ e) := by
    rw [loopExcess, map_add, hpart _ _ (hL.1 _), hpart _ _ (hL.1 _),
      pullback_slotClass d.isFull C.toPsiGluingFacts (fun _ _ => rfl),
      pullback_slotClass d.isFull C.toPsiGluingFacts (fun _ _ => rfl)]
    simp [edgeClass, Cut.Part.slot, d.leg_eq]
  let Φ : ℕ → ComplexCohomology (smoothVertices M Γ) := fun N =>
    φ (unitSum M N (z.1 : ℕ) (n + 2))
  have hcalc : ∀ N, ComplexCohomology.pullback (openMap M Γ) (unitSum M N g n) =
      Φ N + ComplexCohomology.pullback ι (edgeClass M Γ e) * prevTerm Φ N := by
    intro N
    have hK : 0 < 3 * g + n - 2 := by have := z.2; omega
    have hsnoc : (Fin.snoc (Fin.snoc (fun _ : Fin n => ((0, 0) : ℕ × Fin 1)) (0, 0) :
        Fin (n + 1) → ℕ × Fin 1) (0, 0) : Fin (n + 2) → ℕ × Fin 1) = fun _ => (0, 0) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => induction i using Fin.lastCases <;> simp
    have hnode : ∀ L, φ (pairSum (3 * g + n - 2) unitEdge (loopFamily M unitEdge (unitCoeff M)
        (fun _ : Fin n => (0, 0)) (z.1 : ℕ) L)) = Φ L := fun L => by
      rw [pairSum_unitEdge hK, loopFamily, hsnoc]
      rfl
    rw [hmap, ← singularCohomologyRingMap_map, unitSum,
      hloop N g z.1 n z.2 hn hs _ le_rfl, nodeTerm]
    change φ _ = _
    rw [map_sub, map_mul, hΨ, hnode, map_prevTerm φ (map_zero φ), neg_mul, sub_neg_eq_add]
    simp only [hnode]
  have hvan : ∀ N, L.numEdges < N → Φ N = 0 := fun N hN => by
    change φ _ = 0
    rw [hpart _ 0 (by rw [hL.2.1 _ hN, map_zero]), map_zero, map_zero]
  refine ⟨fun j => ?_, fun N hN => ?_, ?_⟩
  · rw [hmap, ← singularCohomologyRingMap_map, C.glueNonsep g _ n z.2 hs j]
    change φ _ = _
    rw [hpart _ _ (hL.1 _), pullback_slotClass d.isFull C.toPsiGluingFacts (fun _ _ => rfl)]
    simp [ι, Cut.Part.slot, d.leg_eq]
  · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [hcalc, hvan _ (by omega), prevTerm_succ, hvan _ (by omega), mul_zero, add_zero]
  · rw [hcalc, hvan _ (by omega), zero_add, show Γ.numEdges = L.numEdges + 1 by omega,
      prevTerm_succ]
    change _ * φ _ = _
    rw [hpart _ _ hL.2.2, pullback_edgeEuler d.isFull C.toPsiGluingFacts (fun _ _ => rfl),
      ← map_mul]
    refine congrArg _ ?_
    rw [edgeEuler, ← prod_map_eq_prod_ofFn (G := edgeClass M Γ) (fun k l => commute_edgeClass k _)
      (l := e :: List.ofFn d.part.edge), List.map_cons, List.prod_cons]
    · have hb := d.bijective_edge.1
      refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_ofFn.2 fun a b h =>
        Sum.inl_injective (hb (a₁ := .inl a) (a₂ := .inl b) h)⟩
      obtain ⟨a, ha⟩ := List.mem_ofFn.1 h
      exact Sum.inl_ne_inr (hb (a₁ := .inl a) (a₂ := .inr ()) ha)
    · intro k
      obtain ⟨a | u, rfl⟩ := d.bijective_edge.2 k <;> simp

include hM C H hloop hpair in
/-- **The pull-backs to the open strata** of the graphs with legs. -/
theorem isOpenEulerAt (Γ : StableGraph g n) (hn : 1 ≤ n) : IsOpenEulerAt M Γ := by
  suffices key : ∀ (E : ℕ) {g n : ℕ} (Γ : StableGraph g n), Γ.numEdges = E → 1 ≤ n →
      IsOpenEulerAt M Γ from key _ Γ rfl hn
  intro E
  induction E using Nat.strong_induction_on with
  | _ E ih =>
    intro g n Γ hΓ hn
    rcases Nat.eq_zero_or_pos E with rfl | hE
    · exact isOpenEulerAt_of_noEdge hM C H Γ hΓ
    let e : Fin Γ.numEdges := ⟨0, hΓ ▸ hE⟩
    by_cases hs : Cut.IsSeparating Γ e
    · have := Fintype.ofFinite (Cut.SepCuts Γ e)
      obtain ⟨⟨s, L, R, d⟩⟩ : Nonempty (Cut.SepCuts Γ e) := not_isEmpty_iff.1 fun h =>
        one_ne_zero ((Cut.sum_sepCuts_eq_one Γ e hs).symm.trans (Fintype.sum_empty _))
      have hsum := Fintype.card_of_bijective d.bijective_edge
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hsum
      exact isOpenEulerAt_of_sepCut hM C H hpair d
        (ih _ (by omega) L rfl (by omega)) (ih _ (by omega) R rfl (by omega))
    · have := Fintype.ofFinite (Cut.LoopCuts Γ e)
      obtain ⟨⟨z, L, d⟩⟩ : Nonempty (Cut.LoopCuts Γ e) := not_isEmpty_iff.1 fun h =>
        one_ne_zero ((Cut.sum_loopCuts_eq_one Γ e hs).symm.trans (Fintype.sum_empty _))
      have hsum := Fintype.card_of_bijective d.bijective_edge
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hsum
      exact isOpenEulerAt_of_loopCut hM C hloop d hn (ih _ (by omega) L rfl (by omega))

end Laws

end StableMappingClass.Recon
