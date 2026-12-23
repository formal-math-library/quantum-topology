import Canon.Lemmas.Supplements.LevinWen.HalvedFaceCut
import Canon.Lemmas.Quantum.SchmidtEntropy
import Canon.Lemmas.StringNet.ClosedFunctional
import Canon.Lemmas.StringNet.SplitEdgeGround

/-!
# Entanglement of a ground state of the Levin–Wen model with split links

A vertex of the graph of the Levin–Wen model with split links is a face of the dual decomposition,
and the labels of the half-edges at it are those of the sides of the face. So a spin there is local
data at the face. In a string net the spins on a set of vertices determine the labels of the
half-edges there and the spins in the middles of the links between them. So for the vector of
conjugate amplitudes of a functional the table of amplitudes between the sites on a set of vertices
and the other sites has, up to rows and columns of zeros, the entries of the matrix
`StringNet.sideAmplitude` of the graph with a vertex in the middle of every link.

## Main definitions

* `StringNet.spinData`: the local data of a spin.
* `StringNet.sideConfig`: the labels and spins on a set of vertices, given the spins.
* `Supplements.LevinWen.halvedData`: the local data on the halved graph, given the spins.

## Main results

* `StringNet.conj_apply_netState_of_vertexFits`: amplitudes of configurations and of local data.
* `Supplements.LevinWen.vonNeumannEntropy_reducedState_eq_cutSpectrumSum`: the entropy.
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory FurtherNotions.LevinWen
  Supplements.LevinWen
open scoped ComplexConjugate

section Data

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [IsFusion ℂ C]
  {D V E F : Type} [Fintype D] {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- The local data of a spin: the side opposite to a half-edge has its label. -/
def spinData {v : V} (i : SplitEdgeSite C Γ o first true (Sum.inr v)) :
    FaceData C Γ.dual o (fun v => Γ.flip (first.1 v)) v :=
  ⟨fun d => i.1 ⟨Γ.flip d.1, d.2⟩, i.2⟩

/-- The local data determine the spin. -/
theorem spinData_injective {v : V} : Function.Injective
    (spinData : SplitEdgeSite C Γ o first true (Sum.inr v) → _) := by
  intro i j h
  have h1 : i.1 = j.1 := funext fun ⟨d, hd⟩ => by
    obtain ⟨d, rfl⟩ : ∃ d', Γ.flip d' = d := ⟨_, Γ.flip_flip d⟩
    exact congrFun (congrArg Sigma.fst h) ⟨d, hd⟩
  exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (fun x =>
    Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x)) h1)).2
      (congrArg (fun y : FaceData C Γ.dual o _ v => (y.2 : ℕ)) h))

/-- The local data of a labelling with indices are those of its spins. -/
theorem spinData_configOfIndex (hbase : ∀ v, Γ.dual.face (Γ.flip (first.1 v)) = v)
    (p : StateIndex C Γ.dual o fun v => Γ.flip (first.1 v)) (v : V) :
    spinData (configOfIndex (first := first) p (Sum.inr v)) = faceDataOf hbase p v := by
  have h : (spinData (configOfIndex (first := first) p (Sum.inr v))).1 =
      (faceDataOf hbase p v).1 := funext fun d => congrArg p.1 (Γ.edge_flip_eq d.1)
  exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (fun x => Module.finrank ℂ
    (𝟙_ C ⟶ faceWord Γ.dual o (fun v => Γ.flip (first.1 v)) v x)) h)).2 rfl)

variable {R : Set V} {q : D ⊕ V → Prop}
  (hl : ∀ d, q (Sum.inl d) ↔ Γ.vert d ∈ R) (hr : ∀ v, q (Sum.inr v) ↔ v ∈ R)

/-- The half-edges and vertices of a set of vertices, with the labels of given spins. -/
def sideConfig (a : ∀ v : R, SplitEdgeSite C Γ o first true (Sum.inr v.1)) :
    ∀ i : {s // q s}, SplitEdgeSite C Γ o first true i.1
  | ⟨Sum.inl d, hi⟩ => ⟨(a ⟨Γ.vert d, (hl d).1 hi⟩).1 ⟨d, rfl⟩⟩
  | ⟨Sum.inr v, hi⟩ => a ⟨v, (hr v).1 hi⟩

/-- They determine the spins. -/
theorem sideConfig_injective :
    Function.Injective (sideConfig (C := C) (o := o) (first := first) hl hr) := fun _ _ h =>
  funext fun v => congrFun h ⟨Sum.inr v.1, (hr v).2 v.2⟩

/-- A configuration in which every vertex fits restricts to the labels of its spins. -/
theorem mem_range_sideConfig {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}
    (hc : ∀ v, VertexFits c v) :
    (fun i : {s // q s} => c i.1) ∈ Set.range (sideConfig (o := o) (first := first) hl hr) := by
  refine ⟨fun v => c (Sum.inr v.1), funext fun i => ?_⟩
  obtain ⟨d | v, hi⟩ := i
  · exact ULift.ext _ _ (hc _ ⟨d, rfl⟩)
  · rfl

end Data

section Amplitudes

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [IsFusion ℂ C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [DaggerCategory C]
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
  (hd : ∀ i : SimpleClass C, 0 < (PivotalCategoryB.scalarDim ℂ i.out).re)
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)
  (hbase : ∀ v, Γ.dual.face (Γ.flip (first.1 v)) = v)

include hd hB in
/-- The net of the configuration of a labelling is Kirillov's image of its basis vector. -/
theorem netState_configOfIndex (p : StateIndex C Γ.dual o (fun v => Γ.flip (first.1 v))) :
    netState Γ o first B (configOfIndex p) =
      weightedDualGraphMap ℂ Γ.dual o (fun v => Γ.flip (first.1 v)) rootDim (stateVec B p) := by
  have hli : ∀ W, LinearIndependent ℂ (B W) := fun W => linearIndependent_of_comp_dagger _ (hB W)
  refine (netBasis_apply B hd hli (netEquiv C Γ o first p)).symm.trans ?_
  rw [netBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
    stateBasis_apply]
  rfl

include hd hB in
/-- The amplitude of a configuration in which every vertex fits is that of the local data of its
spins. -/
theorem conj_apply_netState_of_vertexFits {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}
    (hc : ∀ v, VertexFits c v)
    (φ : space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) →ₗ[ℂ] ℂ) :
    conj (φ (netState Γ o first B c)) = dataAmplitude B hbase
      (φ ∘ₗ weightedDualGraphMap ℂ Γ.dual o (fun v => Γ.flip (first.1 v)) rootDim)
        fun v => spinData (c (Sum.inr v)) := by
  by_cases hy : ∃ p, faceDataOf hbase p = fun v => spinData (c (Sum.inr v))
  · obtain ⟨p, hp⟩ := hy
    have hx : ∀ v, c (Sum.inr v) = configOfIndex p (Sum.inr v) := fun v => spinData_injective
      ((congrFun hp v).symm.trans (spinData_configOfIndex hbase p v).symm)
    have hc : c = configOfIndex p := funext fun s => by
      rcases s with d | v
      · exact ULift.ext _ _ ((hc _ ⟨d, rfl⟩).symm.trans (congrArg (fun i => i.1 ⟨d, rfl⟩) (hx _)))
      · exact hx v
    rw [← hp, dataAmplitude_faceDataOf, hc, netState_configOfIndex B hd hB]
    rfl
  · rw [dataAmplitude_of_not_exists B hbase _ hy, netState, dif_neg fun h => hy ?_, map_zero,
      map_zero]
    refine (exists_faceDataOf_eq_iff hbase _).2 fun d => ?_
    have h1 := h.1 _ (Γ.flip d) rfl
    have h2 : ∀ d, (c (Sum.inr (Γ.vert d))).1 ⟨d, rfl⟩ = halfLabel c d := fun d => hc _ ⟨d, rfl⟩
    exact (h2 _).trans (h1.trans (h2 _).symm)

end Amplitudes

end StringNet

namespace Supplements.LevinWen

open CategoryTheory MonoidalCategory TensorCat DaggerCategory StringNet FurtherNotions.LevinWen

section Halved

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [IsFusion ℂ C]
  {D V E F : Type} [Fintype D] {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- The local data, on the halved graph, of a spin at an old vertex. -/
noncomputable def oldSpinData {v : V} (i : SplitEdgeSite C Γ o first true (Sum.inr v)) :
    FaceData C (halved Γ).dual (halvedOrientation o)
      (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) (Sum.inl v) :=
  spinData ⟨i.1 ∘ oldDart v, Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
    (vertexWord_halved_inl o first v _).symm) i.2⟩

variable (o first) in
/-- The local data, on the halved graph, of a stable spin in the middle of a link with a label. -/
noncomputable def middleSpinData (e : E) (l : SimpleClass C) :
    FaceData C (halved Γ).dual (halvedOrientation o)
      (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) (Sum.inr e) :=
  spinData ⟨fun _ => l, Fin.cast (finrank_vertexWord_halved_inr o first e l).symm 0⟩

variable {R : Set V} {Q : Set (V ⊕ E)}
  (hl : ∀ v, Sum.inl v ∈ Q ↔ v ∈ R) (hr : ∀ e, Sum.inr e ∈ Q → ∃ d, Γ.edge d = e ∧ Γ.vert d ∈ R)

/-- The local data on the halved graph of the spins on a set `R` of vertices. A middle of a link
gets the label of a half that ends in `R`. -/
noncomputable def halvedData (a : ∀ v : R, SplitEdgeSite C Γ o first true (Sum.inr v.1)) :
    SideData C (halved Γ).dual (halvedOrientation o)
      (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) Q
  | ⟨Sum.inl v, h⟩ => oldSpinData (a ⟨v, (hl v).1 h⟩)
  | ⟨Sum.inr e, h⟩ => middleSpinData o first e ((a ⟨_, (hr e h).choose_spec.2⟩).1 ⟨_, rfl⟩)

/-- If all spins are stable, the local data of the spins on `R` are those of the spins of the halved
graph. -/
theorem halvedData_apply {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}
    (h : ∀ x, IsStable (halvedConfig c) x) (x : Q) :
    halvedData hl hr (fun v => c (Sum.inr v.1)) x =
      spinData (halfConfig false (halvedConfig c) (Sum.inr x.1)) := by
  obtain ⟨v | e, hx⟩ := x
  · rfl
  · have key (d) (hd : Γ.edge d = e) :
        (c (Sum.inr (Γ.vert d))).1 ⟨d, rfl⟩ = (c (Sum.inl (posDart Γ.dual o e))).down := by
      subst hd
      exact (isStable_halvedConfig_inl.1 (h _) _).trans
        (fst_eq_of_isStable (h _) ⟨Sum.inr d, rfl⟩).symm
    exact congrArg (middleSpinData o first e) (key _ (hr e hx).choose_spec.1)

/-- The local data determine the spins. -/
theorem halvedData_injective :
    Function.Injective (halvedData (C := C) (o := o) (first := first) hl hr) := by
  intro a a' h
  funext v
  have h' := spinData_injective (congrFun h ⟨Sum.inl v.1, (hl v).2 v.2⟩)
  exact spin_ext (congrArg Sigma.fst h') (congrArg (fun x : SplitEdgeSite C (halved Γ)
    (halvedOrientation o) (halvedFirst o first) true (Sum.inr (Sum.inl v.1)) => (x.2 : ℕ)) h')

end Halved

section Entropy

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
  (hd : ∀ i : SimpleClass C, 0 < (PivotalCategoryB.scalarDim ℂ i.out).re)
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)
  (hbase : ∀ v, (halved Γ).dual.face ((halved Γ).flip ((halvedFirst o first).1 v)) = v)
  (φ : space ℂ C (halved Γ).dual (halvedOrientation o)
    (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) →ₗ[ℂ] ℂ)

include hd hB in
/-- The amplitude of a configuration of split links whose spins fit is that of the local data of
its spins, where the middle of each link has the label of any of its halves. -/
theorem conjAmplitudes_eq_dataAmplitude {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}
    (hc : ∀ v, VertexFits c v) {y : ∀ x, FaceData C (halved Γ).dual (halvedOrientation o)
      (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) x}
    (hl : ∀ v, y (Sum.inl v) = oldSpinData (c (Sum.inr v)))
    (hr : ∀ e, ∃ d, Γ.edge d = e ∧
      y (Sum.inr e) = middleSpinData o first e (c (Sum.inl d)).down) :
    conjAmplitudes (halved Γ) (halvedOrientation o) (halvedFirst o first) B φ (halvedConfig c) =
      dataAmplitude B hbase (φ ∘ₗ weightedDualGraphMap ℂ (halved Γ).dual (halvedOrientation o)
        (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) rootDim) y := by
  by_cases h : ∀ x, IsStable (halvedConfig c) x
  · refine (conj_apply_netState_of_vertexFits B hd hB hbase
      (c := halfConfig false (halvedConfig c)) h φ).trans (congrArg _ (funext fun x => ?_))
    rcases x with v | e
    · exact (hl v).symm
    · obtain ⟨d, rfl, hy⟩ := hr e
      exact (congrArg (middleSpinData o first (Γ.edge d))
        (fst_eq_of_isStable (h _) ⟨Sum.inr d, rfl⟩)).trans hy.symm
  · rw [dataAmplitude_of_not_exists B hbase _ fun hp => h ?_]
    · exact by_contra fun hne => h (isStable_of_conjAmplitudes_ne_zero hne)
    have hy := (exists_faceDataOf_eq_iff hbase y).1 hp
    have key (d) : dartLabel y (Sum.inr d) = (c (Sum.inl d)).down :=
      (congrArg (fun y => y.1 ⟨Sum.inr d, rfl⟩) (hl (Γ.vert d))).trans (hc _ ⟨d, rfl⟩)
    rintro (v | e)
    · exact isStable_halvedConfig_inl.2 (hc v)
    · obtain ⟨d, rfl, hd⟩ := hr e
      have key' (x) (hx : Γ.edge x = Γ.edge d) : (c (Sum.inl x)).down = (c (Sum.inl d)).down :=
        ((key x).symm.trans (hy (Sum.inl x))).trans ((dartLabel_eq y ⟨Sum.inl x,
          congrArg Sum.inr hx⟩).trans (congrFun (congrArg Sigma.fst hd) _))
      exact isStable_halvedConfig_inr.2 fun x hx =>
        (key' _ ((Γ.edge_flip_eq x).trans hx)).trans (key' x hx).symm

variable [DecidableEq D] [DecidableEq V]

include hd hB in
/-- For a unit multiple of the vector of conjugate amplitudes of a functional `φ`, the entropy of
the sites on a set `R` of vertices, with the half-edges at them, is the sum of `-p log p` over the
normalised Schmidt spectrum of `φ` across `R` with the middles of the links in `R`. -/
theorem vonNeumannEntropy_reducedState_eq_cutSpectrumSum
    (ψ : EuclideanSpace ℂ (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s))
    (hmem : ψ ∈ ℂ ∙ WithLp.toLp 2 fun c => conjAmplitudes (halved Γ) (halvedOrientation o)
      (halvedFirst o first) B φ (halvedConfig c)) (hψ : ‖ψ‖ = 1) (R : Finset V) :
    Quantum.vonNeumannEntropy
        (Quantum.reducedState ((Finset.univ.filter fun h => Γ.vert h ∈ R).disjSum R) ψ) =
      cutSpectrumSum B rootDim Real.negMulLog hbase φ (withMiddles Γ R) := by
  classical
  set A := (Finset.univ.filter fun h => Γ.vert h ∈ R).disjSum R with hA
  have hl : ∀ h, Sum.inl h ∈ A ↔ Γ.vert h ∈ (R : Set V) := fun h => by simp [hA]
  have hr : ∀ v, Sum.inr v ∈ A ↔ v ∈ (R : Set V) := fun v => by simp [hA]
  have hl' : ∀ h, Sum.inl h ∉ A ↔ Γ.vert h ∈ (R : Set V)ᶜ := fun h => not_congr (hl h)
  have hr' : ∀ v, Sum.inr v ∉ A ↔ v ∈ (R : Set V)ᶜ := fun v => not_congr (hr v)
  have hm (e) (he : Sum.inr e ∈ withMiddles Γ R) : ∃ d, Γ.edge d = e ∧ Γ.vert d ∈ (R : Set V) := by
    obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    exact ⟨d, rfl, he d rfl⟩
  have hm' (e) (he : Sum.inr e ∈ (withMiddles Γ R)ᶜ) :
      ∃ d, Γ.edge d = e ∧ Γ.vert d ∈ (R : Set V)ᶜ := by
    by_contra h
    exact he fun d hd => by_contra fun h' => h ⟨d, hd, h'⟩
  let S : D ⊕ V → _ := SplitEdgeSite C Γ o first true
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hmem
  have ht : t ≠ 0 := fun h => by simp [h] at hψ
  rw [Quantum.vonNeumannEntropy_reducedState_eq_schmidtSum A _ hψ, cutSpectrumSum_def]
  set L : Matrix (∀ i : A, S i.1) (∀ i : {x // x ∉ A}, S i.1) ℂ := Matrix.of fun u w =>
    conjAmplitudes (halved Γ) (halvedOrientation o) (halvedFirst o first) B φ
      (halvedConfig ((Equiv.piEquivPiSubtypeProd (· ∈ A) S).symm (u, w))) with hL
  set M := sideAmplitude B hbase (φ ∘ₗ weightedDualGraphMap ℂ (halved Γ).dual
    (halvedOrientation o) (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) rootDim)
      (withMiddles Γ R) with hM
  let K : Matrix (∀ v : (R : Set V), S (Sum.inr v.1)) (∀ v : ↥(R : Set V)ᶜ, S (Sum.inr v.1)) ℂ :=
    M.submatrix (halvedData (fun _ => Iff.rfl) hm) (halvedData (fun _ => Iff.rfl) hm')
  refine Eq.trans (congrArg _ (show _ = t • L from rfl))
    ((Quantum.schmidtSum_smul ht L Real.negMulLog_zero).trans
      ((Quantum.schmidtSum_of_embedding K L (sideConfig_injective hl hr)
        (sideConfig_injective hl' hr') ?_ ?_ Real.negMulLog_zero).trans
          (Quantum.schmidtSum_of_embedding K M (halvedData_injective _ _) (halvedData_injective _ _)
            (fun _ _ => rfl) ?_ Real.negMulLog_zero).symm))
  · intro a z
    set c := (Equiv.piEquivPiSubtypeProd (· ∈ A) S).symm (sideConfig hl hr a, sideConfig hl' hr' z)
    have hc : ∀ s (hs : s ∈ A), c s = sideConfig hl hr a ⟨s, hs⟩ := fun s hs => dif_pos hs
    have hc' : ∀ s (hs : s ∉ A), c s = sideConfig hl' hr' z ⟨s, hs⟩ := fun s hs => dif_neg hs
    have h : ∀ v, VertexFits c v := by
      rintro v ⟨d, rfl⟩
      by_cases hm : Γ.vert d ∈ (R : Set V)
      · rw [hc _ ((hr _).2 hm)]
        exact (congrArg ULift.down (hc (Sum.inl d) ((hl d).2 hm))).symm
      · rw [hc' _ ((hr' _).2 hm)]
        exact (congrArg ULift.down (hc' (Sum.inl d) ((hl' d).2 hm))).symm
    refine conjAmplitudes_eq_dataAmplitude B hd hB hbase φ h (fun v => ?_) fun e => ?_
    · by_cases hv : v ∈ (R : Set V)
      · exact (dif_pos hv).trans (congrArg oldSpinData (hc _ ((hr v).2 hv)).symm)
      · exact (dif_neg hv).trans (congrArg oldSpinData (hc' _ ((hr' v).2 hv)).symm)
    · by_cases he : Sum.inr e ∈ withMiddles Γ R
      · obtain ⟨h₁, h₂⟩ := (hm e he).choose_spec
        exact ⟨_, h₁, (dif_pos he).trans (congrArg (middleSpinData o first e)
          (congrArg ULift.down (hc (Sum.inl _) ((hl _).2 h₂))).symm)⟩
      · obtain ⟨h₁, h₂⟩ := (hm' e he).choose_spec
        exact ⟨_, h₁, (dif_neg he).trans (congrArg (middleSpinData o first e)
          (congrArg ULift.down (hc' (Sum.inl _) ((hl' _).2 h₂))).symm)⟩
  · intro u w huw
    have hc := isStable_of_conjAmplitudes_ne_zero huw
    have h := Equiv.apply_symm_apply (Equiv.piEquivPiSubtypeProd (· ∈ A) S) (u, w)
    have hf := fun v => isStable_halvedConfig_inl.1 (hc (Sum.inl v))
    exact ⟨Set.mem_of_eq_of_mem (congrArg Prod.fst h).symm (mem_range_sideConfig hl hr hf),
      Set.mem_of_eq_of_mem (congrArg Prod.snd h).symm
        (mem_range_sideConfig (q := (· ∉ A)) hl' hr' hf)⟩
  · intro a z haz
    obtain ⟨p, hp⟩ := by_contra fun h => haz (dataAmplitude_of_not_exists B hbase _ h)
    obtain ⟨c, hc⟩ := mem_range_halvedConfig_of_isStable (x := wholeConfig p) fun v _ => rfl
    have hs : ∀ x, IsStable (halvedConfig c) x := hc ▸ fun v _ => rfl
    have h (x) : spinData (halfConfig false (halvedConfig c) (Sum.inr x)) = _ :=
      (congrArg (fun c => spinData (halfConfig false c (Sum.inr x))) hc).trans
        ((spinData_configOfIndex hbase p x).trans (congrFun hp x))
    exact ⟨⟨fun v => c (Sum.inr v.1), funext fun x => (halvedData_apply _ _ hs x).trans
      ((h x).trans (dif_pos x.2))⟩, ⟨fun v => c (Sum.inr v.1), funext fun x =>
        (halvedData_apply _ _ hs x).trans ((h x).trans (dif_neg x.2))⟩⟩

end Entropy

end Supplements.LevinWen
