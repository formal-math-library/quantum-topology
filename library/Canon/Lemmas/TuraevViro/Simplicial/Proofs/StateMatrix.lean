/-
The matrix of a triangulated cobordism in the bases of coloured surfaces.
-/
import Canon.DefectTQFT.RelativeStateSum
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Transfer
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.CobordismWeight

/-!
# The matrix of a triangulated cobordism

The colourings of a triangulated closed surface by representatives of the simple objects are a basis
of its state space.  In these bases the operator of a triangulated cobordism has the relative state
sum as its matrix.

## Main definitions

* `TuraevViro.DiscClosure.colouringBasis`: the basis of the colourings of a closed surface.

## Main results

* `TuraevViro.RelativeComplex.toMatrix_map`: the operator of a triangulated cobordism has the
  relative state sum as its matrix.
-/

universe w v u

noncomputable section

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat DefectTQFT PreAbstractSimplicialComplex
open RelativeComplex (LabelledState)
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {J : Type} [Fintype J] (σ : J ≃ SimpleClass C)

/-- The colourings of an ordered complex by representatives of the simple objects. -/
abbrev ClassColouring {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) : Type :=
  Colouring k (fun j => label k (σ j)) K fun _ => Finset.univ

variable {k σ} in
/-- The labelled state of a colouring. -/
abbrev ClassColouring.state {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (c : ClassColouring k σ K) : LabelledState k C K :=
  ⟨fun e => σ (c.1 e).1, c.2⟩

/-- A colouring is a labelling of the edges with a state of every triangle. -/
def labelledStateEquiv {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    ClassColouring k σ K ≃ LabelledState k C K :=
  Equiv.sigmaCongrLeft (β := fun l : K.OrdEdge → SimpleClass C => ∀ t, DiscClosure.State k l t)
    (Equiv.piCongrRight fun _ => (Equiv.subtypeUnivEquiv fun j => Finset.mem_univ j).trans σ)

theorem labelledStateEquiv_apply {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (c : ClassColouring k σ K) :
    labelledStateEquiv k σ K c = ClassColouring.state c := rfl

section Surface

variable {n : ℕ} {ι : Type} [IsEmpty ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) (Y : ι → Center C)
  (r : SimpleClass C → k) (D : k)

variable {k σ} in
/-- The factor of a coloured surface: `D⁻¹` for every vertex and `r` of its colour for every
edge. -/
def endWeight (c : ClassColouring k σ K) : k :=
  D⁻¹ ^ n * ∏ᶠ e, r (σ (c.1 e).1)

theorem endWeight_ne_zero {r : SimpleClass C → k} (hr : ∀ i, r i ≠ 0) {D : k} (hD : D ≠ 0)
    (c : ClassColouring k σ K) : endWeight r D c ≠ 0 := by
  have : Finite K.OrdEdge := Subtype.finite
  have := Fintype.ofFinite K.OrdEdge
  rw [endWeight, finprod_eq_prod_of_fintype]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hD)) (Finset.prod_ne_zero_iff.2 fun _ _ => hr _)

namespace DiscClosure

/-- The vector of a colouring of a triangulated closed surface in its state space. -/
def colouringVector (c : ClassColouring k σ K) : S.space k Y :=
  endWeight r D c • Excision.insertAt k S Y (ClassColouring.state c)
    (PiTensorProduct.tprod k isEmptyElim)

/-- The coordinate of a vector at a colouring. -/
def colouringCoordinate (c : ClassColouring k σ K) : S.space k Y →ₗ[k] k :=
  (endWeight r D c)⁻¹ • (PiTensorProduct.isEmptyEquiv (R := k) ι).toLinearMap ∘ₗ
    Excision.extractAt k S Y (ClassColouring.state c)

variable {r D}

open Classical in
theorem colouringCoordinate_colouringVector (hr : ∀ i, r i ≠ 0) (hD : D ≠ 0)
    (c c' : ClassColouring k σ K) :
    S.colouringCoordinate k σ Y r D c' (S.colouringVector k σ Y r D c) =
      if c = c' then 1 else 0 := by
  rw [colouringVector, map_smul, colouringCoordinate, LinearMap.smul_apply, LinearMap.comp_apply]
  split_ifs with h
  · subst h
    have e := LinearMap.congr_fun (Excision.extractAt_comp_insertAt k S Y
      (x := ClassColouring.state c) rfl) (PiTensorProduct.tprod k isEmptyElim)
    rw [discTransport_refl] at e
    refine (congrArg (fun z => endWeight r D c • (endWeight r D c)⁻¹ •
      PiTensorProduct.isEmptyEquiv (R := k) ι z) e).trans ?_
    simpa using mul_inv_cancel₀ (endWeight_ne_zero k σ hr hD c)
  · have e := LinearMap.congr_fun (Excision.extractAt_comp_insertAt_of_ne k S Y
      ((labelledStateEquiv k σ K).injective.ne h)) (PiTensorProduct.tprod k isEmptyElim)
    refine (congrArg (fun z => endWeight r D c • (endWeight r D c')⁻¹ •
      PiTensorProduct.isEmptyEquiv (R := k) ι z) e).trans ?_
    simp

/-- The vectors of the colourings are a basis of the state space. -/
def colouringBasis (hr : ∀ i, r i ≠ 0) (hD : D ≠ 0) :
    Module.Basis (ClassColouring k σ K) k (S.space k Y) :=
  .ofEquivFun <| .ofBijective (LinearMap.pi (S.colouringCoordinate k σ Y r D)) <| by
    classical
    refine ⟨fun z z' h => Excision.eq_of_extractAt_eq k S Y fun x => ?_, fun f =>
      ⟨∑ c, f c • S.colouringVector k σ Y r D c, funext fun c => ?_⟩⟩
    · obtain ⟨c, rfl⟩ := (labelledStateEquiv k σ K).surjective x
      have h' : (endWeight r D c)⁻¹ • PiTensorProduct.isEmptyEquiv (R := k) ι
          (Excision.extractAt k S Y (ClassColouring.state c) z) = (endWeight r D c)⁻¹ •
          PiTensorProduct.isEmptyEquiv (R := k) ι
            (Excision.extractAt k S Y (ClassColouring.state c) z') := congrFun h c
      exact (PiTensorProduct.isEmptyEquiv (R := k) ι).injective
        (smul_right_injective k (inv_ne_zero (endWeight_ne_zero k σ hr hD c)) h')
    · rw [LinearMap.pi_apply, map_sum]
      simp [S.colouringCoordinate_colouringVector k σ Y hr hD]

theorem colouringBasis_apply (hr : ∀ i, r i ≠ 0) (hD : D ≠ 0) (c : ClassColouring k σ K) :
    S.colouringBasis k σ Y hr hD c = S.colouringVector k σ Y r D c := by
  classical
  rw [colouringBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq]
  funext c'
  refine Eq.trans ?_ (S.colouringCoordinate_colouringVector k σ Y hr hD c c').symm
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

theorem colouringBasis_repr_apply (hr : ∀ i, r i ≠ 0) (hD : D ≠ 0) (z : S.space k Y)
    (c : ClassColouring k σ K) :
    (S.colouringBasis k σ Y hr hD).repr z c = S.colouringCoordinate k σ Y r D c z :=
  Module.Basis.ofEquivFun_repr_apply _ z c

end DiscClosure

end Surface

namespace RelativeComplex

omit [IsAlgClosed k] in
open Classical in
/-- The factors of the cells that lie in neither end or in one, where the inner factor is the square
of the other one: those off the second end, corrected on both ends. -/
theorem finprod_cellFactor_eq {E A B : Type*} [Finite E] {s : A → E} {t : B → E}
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hst : ∀ e, ¬ (e ∈ Set.range s ∧ e ∈ Set.range t)) {f g : E → k} (hf : ∀ e, f e = g e ^ 2)
    (hg : ∀ e, g e ≠ 0) :
    ∏ᶠ e, cellFactor k (e ∈ Set.range s) (e ∈ Set.range t) (f e) (g e) =
      (∏ᶠ b, g (t b)) * (∏ᶠ a, g (s a))⁻¹ * ∏ᶠ e, if e ∈ Set.range t then 1 else f e := by
  have := Fintype.ofFinite E
  have := Fintype.ofInjective s hs
  have := Fintype.ofInjective t ht
  simp only [finprod_eq_prod_of_fintype]
  rw [Fintype.prod_of_injective t ht (fun b => g (t b))
      (fun e => if e ∈ Set.range t then g e else 1) (fun e he => if_neg he)
      fun b => (if_pos ⟨b, rfl⟩).symm,
    Fintype.prod_of_injective s hs (fun b => g (s b)) (fun e => if e ∈ Set.range s then g e else 1)
      (fun e he => if_neg he) fun b => (if_pos ⟨b, rfl⟩).symm,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [cellFactor, if_neg (hst e)]
  by_cases h : e ∈ Set.range t
  · have h' : e ∉ Set.range s := fun h' => hst e ⟨h', h⟩
    simp [h, h']
  · by_cases h' : e ∈ Set.range s
    · have := hg e
      simp [h, h', hf]
      field_simp
    · simp [h, h']

omit [IsAlgClosed k] in
open Classical in
/-- The product of one factor over all elements off the range of an injective map. -/
theorem finprod_ite_mem_range {A B : Type*} [Finite A] [Finite B] {f : A → B}
    (hf : Function.Injective f) {d : k} (hd : d ≠ 0) :
    ∏ᶠ x, (if x ∈ Set.range f then 1 else d) = d ^ (Nat.card B - Nat.card A) := by
  rw [pow_sub₀ d hd (Nat.card_le_card_of_injective f hf)]
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hd), finprod_eq_prod_of_fintype,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_const, Fintype.prod_of_injective f hf (fun _ => d)
      (fun x => if x ∈ Set.range f then d else 1) (fun x hx => if_neg hx)
      fun a => (if_pos ⟨a, rfl⟩).symm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ => by split_ifs <;> simp

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q) (Y : ι → Center C)

/-- The restriction of a colouring to the target. -/
def restrictTarget (c : ClassColouring k σ L) : ClassColouring k σ K' :=
  ⟨fun e => c.1 (W.targetEdge e),
    fun t => c.2 (mapTriangle W.target W.target_strictMono W.image_target_mem t)⟩

theorem restricts_source_iff (c : ClassColouring k σ L) (c₀ : ClassColouring k σ K) :
    Restricts W.source c c₀ ↔ (∀ e, (c.1 (W.sourceEdge e)).1 = (c₀.1 e).1) ∧
      ∀ t, (c.2 (mapTriangle W.source W.source_strictMono W.image_source_mem t) : ℕ) = c₀.2 t := by
  refine and_congr ⟨fun h e => h e _ rfl, fun h e e' he => ?_⟩
    ⟨fun h t => h t _ rfl, fun h t t' ht => ?_⟩
  · rw [← h e]
    exact congrArg (fun e => (c.1 e).1) (Subtype.ext he)
  · rw [← h t]
    obtain rfl : t' = mapTriangle W.source W.source_strictMono W.image_source_mem t :=
      Subtype.ext ht
    rfl

theorem restricts_target_iff (c : ClassColouring k σ L) (c₁ : ClassColouring k σ K') :
    Restricts W.target c c₁ ↔ W.restrictTarget k σ c = c₁ := by
  constructor
  · rintro ⟨h, h'⟩
    refine (labelledStateEquiv k σ K').injective (LabelledState.ext' k ?_ fun t => ?_)
    · exact funext fun e => congrArg σ (h e _ rfl)
    · exact h' t _ rfl
  · rintro rfl
    refine ⟨fun e e' he => ?_, fun t t' ht => ?_⟩
    · exact congrArg (fun e => (c.1 e).1) (Subtype.ext he)
    · obtain rfl : t' = mapTriangle W.target W.target_strictMono W.image_target_mem t :=
        Subtype.ext ht
      rfl

variable [IsEmpty ι]

open Classical in
/-- The map of a colouring carries the vector of its restriction to the source to that of its
restriction to the target. -/
theorem stateTerm_insertAt (c : ClassColouring k σ L) (c₀ : ClassColouring k σ K) :
    W.stateTerm k Y (ClassColouring.state c) (Excision.insertAt k S Y
        (ClassColouring.state c₀) (PiTensorProduct.tprod k isEmptyElim)) =
      if Restricts W.source c c₀ then Excision.insertAt k S' Y
        (ClassColouring.state (W.restrictTarget k σ c)) (PiTensorProduct.tprod k isEmptyElim)
      else 0 := by
  have htr : ∀ {a b : ι → C} (h : ∀ j, a j = b j), discTransport k h
      (PiTensorProduct.tprod k isEmptyElim) = PiTensorProduct.tprod k isEmptyElim := fun h => by
    rw [discTransport, PiTensorProduct.map_tprod]
    exact congrArg _ (funext isEmptyElim)
  split_ifs with h
  · obtain ⟨h1, h2⟩ := (W.restricts_source_iff k σ c c₀).1 h
    have e := S.stateExtract_comp_stateInsert k Y (l := fun e => σ (c₀.1 e).1)
      (l' := (fun e => σ (c.1 e).1) ∘ W.sourceEdge) (σ := c₀.2)
      (τ := W.sourceState k ⟨fun e => σ (c.1 e).1, c.2⟩) (funext fun e => congrArg σ (h1 e).symm)
      fun t => (h2 t).symm
    refine (congrArg (fun z => S'.stateInsert k Y _ _ (discTransport k _ z))
      (LinearMap.congr_fun e _)).trans ?_
    rw [htr, htr]
    rfl
  · have e := S.stateExtract_comp_stateInsert_eq_zero k Y (l := fun e => σ (c₀.1 e).1)
      (l' := (fun e => σ (c.1 e).1) ∘ W.sourceEdge) (σ := c₀.2)
      (τ := W.sourceState k ⟨fun e => σ (c.1 e).1, c.2⟩) fun ⟨h1, h2⟩ =>
        h ((W.restricts_source_iff k σ c c₀).2
          ⟨fun e => σ.injective (congrFun h1 e).symm, fun t => (h2 t).symm⟩)
    refine (congrArg (fun z => S'.stateInsert k Y _ _ (discTransport k _ z))
      (LinearMap.congr_fun e _)).trans ?_
    rw [LinearMap.zero_apply, map_zero, map_zero]

variable (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

open Classical in
/-- The factors of the cells in the two state sums differ by those of the two ends. -/
theorem cellWeight_eq (hD : D.1 ≠ 0) {c : ClassColouring k σ L} {c₀ : ClassColouring k σ K}
    {c₁ : ClassColouring k σ K'} (h₀ : Restricts W.source c c₀) (h₁ : Restricts W.target c c₁) :
    W.cellWeight k ⟨r.1, r.2.1⟩ D (fun e => σ (c.1 e).1) =
      endWeight r.1 D.1 c₁ * (endWeight r.1 D.1 c₀)⁻¹ *
        ((colourDim k (fun j => label k (σ j)) Finset.univ)⁻¹ ^
            (Fintype.card (Fin m) - Fintype.card (Fin n')) *
          ∏ᶠ e : L.OrdEdge,
            if ∃ e₁ : K'.OrdEdge, e.1 = (W.target e₁.1.1, W.target e₁.1.2) then 1
            else StateSum.sphericalTrace k (label k (σ (c.1 e).1) : C) (𝟙 _)) := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    StringNet.sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hr0 : ∀ i, r.1 i ≠ 0 := fun i => StringNet.ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)
  have hdim : colourDim k (fun j => label k (σ j)) Finset.univ = D.1 ^ 2 := by
    refine Eq.trans ?_ D.2.symm
    rw [colourDim, PivotalCategoryB.categoryDim]
    exact finsum_comp_equiv ((Equiv.subtypeUnivEquiv fun j => Finset.mem_univ j).trans σ)
      (f := fun i : SimpleClass C => PivotalCategoryB.scalarDim k i.out ^ 2)
  have : Finite L.OrdEdge := Subtype.finite
  have hne : ∀ e : L.OrdEdge, ¬ (e ∈ Set.range W.sourceEdge ∧ e ∈ Set.range W.targetEdge) := by
    rintro _ ⟨⟨a, rfl⟩, b, hb⟩
    refine W.image_source_ne a.verts_mem b.verts_mem ?_
    have h := congrArg OrdEdge.verts hb.symm
    rwa [verts_mapEdge, verts_mapEdge] at h
  have e₁ := finprod_cellFactor_eq k W.source_strictMono.injective W.target_strictMono.injective
    (fun _ => W.not_mem_range_and) (f := fun _ => (PivotalCategoryB.categoryDim k
      fun i : SimpleClass C => i.out)⁻¹) (g := fun _ => D.1⁻¹) (fun _ => by
        rw [inv_pow]
        exact congrArg _ D.2.symm) fun _ => inv_ne_zero hD
  have e₂ := finprod_cellFactor_eq k (mapEdge_injective _ W.source_strictMono W.image_source_mem)
    (mapEdge_injective _ W.target_strictMono W.image_target_mem) hne
    (f := fun e => PivotalCategoryB.scalarDim k (σ (c.1 e).1).out) (g := fun e => r.1 (σ (c.1 e).1))
    (fun e => (hr _).symm) fun e => hr0 _
  rw [cellWeight]
  refine (congrArg₂ (· * ·) e₁ e₂).trans ?_
  have h5 : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) = D.1 ^ 2 := D.2.symm
  rw [h5, finprod_ite_mem_range k W.target_strictMono.injective (inv_ne_zero (pow_ne_zero 2 hD)),
    endWeight, endWeight, hdim]
  have h2 : ∏ᶠ b, r.1 (σ (c.1 (W.targetEdge b)).1) = ∏ᶠ e, r.1 (σ (c₁.1 e).1) :=
    finprod_congr fun e => by rw [h₁.1 e (W.targetEdge e) rfl]
  have h3 : ∏ᶠ b, r.1 (σ (c.1 (W.sourceEdge b)).1) = ∏ᶠ e, r.1 (σ (c₀.1 e).1) :=
    finprod_congr fun e => by rw [h₀.1 e (W.sourceEdge e) rfl]
  have h4 : ∏ᶠ e, (if e ∈ Set.range W.targetEdge then 1 else
      PivotalCategoryB.scalarDim k (σ (c.1 e).1).out) = ∏ᶠ e : L.OrdEdge,
        if ∃ e₁ : K'.OrdEdge, e.1 = (W.target e₁.1.1, W.target e₁.1.2) then 1
        else StateSum.sphericalTrace k (label k (σ (c.1 e).1) : C) (𝟙 _) :=
    finprod_congr fun e => if_congr (exists_congr fun b => eq_comm.trans Subtype.ext_iff) rfl
      (StateSum.sphericalTrace_id k _).symm
  rw [h2, h3, h4, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Finset.prod_const,
    Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Nat.card_fin, Nat.card_fin, mul_inv]
  ring

variable {r D} in
/-- **The operator of a triangulated cobordism** has the relative state sum as its matrix, in the
bases of the coloured ends. -/
theorem toMatrix_map [Fintype ι] [DecidableEq (ClassColouring k σ K)] (hr : ∀ i, r.1 i ≠ 0)
    (hD : D.1 ≠ 0) :
    LinearMap.toMatrix (S.colouringBasis k σ Y hr hD) (S'.colouringBasis k σ Y hr hD)
        (W.map k Y r D) =
      relativeStateSum k (fun j => label k (σ j)) Finset.univ L (fun _ => Finset.univ) Qᶜ K
        (fun _ => Finset.univ) W.source K' (fun _ => Finset.univ) W.target := by
  classical
  ext c₁ c₀
  let := Fintype.ofEquiv _ (labelledStateEquiv k σ L)
  have hins : ∀ c' : ClassColouring k σ K', S'.colouringCoordinate k σ Y r.1 D.1 c₁
      (Excision.insertAt k S' Y (ClassColouring.state c') (PiTensorProduct.tprod k isEmptyElim)) =
        if c' = c₁ then (endWeight r.1 D.1 c₁)⁻¹ else 0 := fun c' => by
    have h := S'.colouringCoordinate_colouringVector k σ Y hr hD c' c₁
    rw [DiscClosure.colouringVector, map_smul, smul_eq_mul] at h
    rw [(eq_inv_mul_iff_mul_eq₀ (endWeight_ne_zero k σ hr hD c')).2 h]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [LinearMap.toMatrix_apply, S.colouringBasis_apply k σ Y hr hD,
    S'.colouringBasis_repr_apply k σ Y hr hD, W.map_eq_sum k Y r D, LinearMap.sum_apply, map_sum,
    relativeStateSum, Finset.mul_sum]
  refine (Fintype.sum_equiv (labelledStateEquiv k σ L) _ _ fun c => ?_).symm
  rw [labelledStateEquiv_apply, LinearMap.smul_apply, map_smul, DiscClosure.colouringVector,
    map_smul, map_smul, W.stateTerm_insertAt k σ Y c c₀]
  by_cases h₀ : Restricts W.source c c₀
  · rw [if_pos h₀, hins]
    by_cases h₁ : Restricts W.target c c₁
    · have h₀' := endWeight_ne_zero k σ hr hD c₀
      have h₁' := endWeight_ne_zero k σ hr hD c₁
      rw [if_pos ⟨h₀, h₁⟩, if_pos ((W.restricts_target_iff k σ c c₁).1 h₁), stateWeight,
        W.cellWeight_eq k σ r D hD h₀ h₁, smul_eq_mul, smul_eq_mul]
      field_simp
      exact mul_right_comm _ _ _
    · rw [if_neg fun h => h₁ h.2, if_neg (mt (W.restricts_target_iff k σ c c₁).2 h₁), mul_zero,
        smul_zero, smul_zero]
  · rw [if_neg fun h => h₀ h.1, if_neg h₀, map_zero, mul_zero, smul_zero, smul_zero]

end RelativeComplex

end TuraevViro
