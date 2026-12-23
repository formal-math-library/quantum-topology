/-
The state sum of a collapsed staircase from those of its layers.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LoopOperator
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Layers

/-!
# The state sum of a collapsed staircase

If the state sum of every layer is the operator of its moved vertex, the state sum of a staircase
is a product of operators of vertices, which the operator of the cylinder absorbs.

## Main results

* `ShortProofs.TuraevViroExtended.vertexOperator_comp_self`: the operator of a vertex is
  idempotent.
* `ShortProofs.TuraevViroExtended.projector_comp_vertexOperator`: it is absorbed.
* `ShortProofs.TuraevViroExtended.projector_comp_map_stair`: so is the map of a staircase whose
  layers act as the operators of their vertices.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.RelativeComplex _root_.TuraevViro.Excision

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Idempotent

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- **The operator of a vertex is idempotent.** -/
theorem vertexOperator_comp_self
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (Z : F → Option (DrinfeldCenter C)) (p : V) :
    vertexOperator k M o base Z r p ∘ₗ vertexOperator k M o base Z r p =
      vertexOperator k M o base Z r p := by
  classical
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  let W : F → Option (DrinfeldCenter C) := fun f => (Z f).map fun X : DrinfeldCenter C => (ᘁX : DrinfeldCenter C)
  let Z' : F → Option (Center C) := fun f => (W f).map fun X => (Xᘁ : DrinfeldCenter C)
  have key : vertexOperator k M o base Z' r p ∘ₗ vertexOperator k M o base Z' r p =
      vertexOperator k M o base Z' r p := by
    have hπ := bijective_extendedWeightedDualGraphMap k M o base W r.1 hr0
    have hw := fun x => LinearMap.congr_fun (weightedMap_comp_vertexOperator k M o base r W p) x
    have hi := LinearMap.congr_fun
      (isIdempotentElem_plaquettes k M o base.1 W hdim base.2 p).eq
    refine LinearMap.ext fun x => hπ.1 ?_
    simp only [LinearMap.comp_apply, Module.End.mul_apply] at hw hi ⊢
    rw [hw, hw, hi]
  -- every colour is isomorphic to the dual of its dual
  have hY : ∀ f, (Z f = none ∧ Z' f = none) ∨
      ∃ y y' : Center C, Z f = some y ∧ Z' f = some y' ∧ Nonempty (y ≅ y') := by
    intro f
    have h := rel_map_leftDual_map_rightDual (Z f)
    rcases hf : Z f with _ | y
    · exact Or.inl ⟨rfl, by simp only [Z', W, hf]; rfl⟩
    · rw [hf] at h
      refine Or.inr ⟨y, _, rfl, by simp only [Z', W, hf]; rfl, ?_⟩
      cases h with
      | some he => exact he
  choose g g' hgg' hg'g using fun f => exists_discHom_inverse (hY f)
  have hid := fun y => LinearMap.congr_fun (extendedStateSpaceMap_comp_eq_id k M o base g g' hgg') y
  have hn := fun y =>
    LinearMap.congr_fun (extendedStateSpaceMap_comp_vertexOperator k M o base r g p) y
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hn hid ⊢
  have h := congrArg (extendedStateSpaceMap k M o base g')
    (LinearMap.congr_fun key (extendedStateSpaceMap k M o base g x))
  simp only [LinearMap.comp_apply] at h
  rwa [← hn, ← hn, hid, hid] at h

end Idempotent

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) (Y : ι → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- The operator of a vertex of a surface closed by discs. -/
abbrev surfaceVertexOperator (p : Fin n) : Module.End k (S.space k Y) :=
  vertexOperator k S.toMap S.orientation S.base (S.colours Y) r p

/-- **The operator of the cylinder absorbs that of every vertex.** -/
theorem projector_comp_vertexOperator
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) (p : Fin n) :
    S.projector k Y r ∘ₗ surfaceVertexOperator k S Y r p = S.projector k Y r := by
  classical
  set L : List (Fin n) := (List.finRange n).filter (· ≠ p) ++ [p]
  have hnd : L.Nodup := by
    refine List.nodup_append.2
      ⟨(List.nodup_finRange n).filter _, List.nodup_singleton p, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact hb ▸ ha.2
  have hprod := list_prod_vertexOperator k S.toMap S.orientation S.base r hdim (S.colours Y) L hnd
    fun q => by by_cases h : q = p <;> simp [L, h]
  show TuraevViro.cylinderOperator k S.toMap S.orientation S.base (S.colours Y) r *
    surfaceVertexOperator k S Y r p = TuraevViro.cylinderOperator k S.toMap S.orientation S.base
      (S.colours Y) r
  rw [← hprod, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    mul_assoc]
  exact congrArg (_ * ·) (vertexOperator_comp_self k S.toMap S.orientation S.base r hdim _ p)

variable {S} (D : {D : k // TensorCat.IsGlobalDimension k C D})

open Classical in
/-- A state sum whose copies are one copy of the whole complex is the identity. -/
theorem SurfaceEnds.stateSum_eq_id {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    (E : SurfaceEnds S L) (Q : Set (Fin 4 → Fin m)) (h : E.second = E.first) {g : Fin m → Fin n}
    (hg : StrictMono g) (hgL : ∀ s ∈ L.faces, s.image g ∈ K.faces)
    (hgf : ∀ a, g (E.first a) = a) (hfg : ∀ x, E.first (g x) = x) :
    E.stateSum k Q Y r D = LinearMap.id := by
  obtain ⟨f, f', hf, hf', hfL, hfL', hd⟩ := E
  obtain rfl : f' = f := h
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  have hno : IsEmpty L.OrdTetrahedron := ⟨fun σ => by
    have h4 := (S.card_le_three _ (hgL _ (image_toFun_mem σ)))
    rw [Finset.image_image,
      Finset.card_image_of_injective _ (hg.injective.comp (strictMono_toFun σ).injective)] at h4
    simp at h4⟩
  let _ : Fintype L.OrdTetrahedron := Fintype.ofFinite _
  let _ : Fintype L.OrdEdge := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C L) := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C K) := Fintype.ofFinite _
  have hw : ∀ z, (⟨f', f', hf, hf', hfL, hfL', hd⟩ : SurfaceEnds S L).weight k Q r D z = 1 :=
    fun z => by
    have h₁ : ∀ x, x ∈ Set.range f' := fun x => ⟨g x, hfg x⟩
    have h₂ : ∀ e : L.OrdEdge, e ∈ Set.range (mapEdge f' hf hfL) := fun e =>
      ⟨mapEdge g hg hgL e, Subtype.ext (Prod.ext (hfg _) (hfg _))⟩
    simp only [SurfaceEnds.weight, finprod_eq_prod_of_fintype, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
    rw [Finset.prod_eq_one fun x _ => ?_, Finset.prod_eq_one fun e _ => ?_, mul_one]
    · simp only [cellFactor]
      rw [if_pos ⟨h₂ e, h₂ e⟩]
    · simp only [cellFactor]
      rw [if_pos ⟨h₁ x, h₁ x⟩]
  rw [SurfaceEnds.stateSum, finsum_eq_sum_of_fintype]
  simp only [hw, one_smul]
  let e : LabelledState k C L ≃ LabelledState k C K :=
    { toFun := fun z => z.restrict f' hf hfL k
      invFun := fun x => x.restrict g hg hgL k
      left_inv := fun z => LabelledState.ext' k
        (funext fun _ => congrArg z.1 (Subtype.ext (Prod.ext (hfg _) (hfg _))))
        fun _ => congrArg (fun t => (z.2 t).val)
          (Subtype.ext (Prod.ext (hfg _) (Prod.ext (hfg _) (hfg _))))
      right_inv := fun x => LabelledState.ext' k
        (funext fun _ => congrArg x.1 (Subtype.ext (Prod.ext (hgf _) (hgf _))))
        fun _ => congrArg (fun t => (x.2 t).val)
          (Subtype.ext (Prod.ext (hgf _) (Prod.ext (hgf _) (hgf _)))) }
  refine Eq.trans (Fintype.sum_equiv e _ (fun x => insertAt k S Y x ∘ₗ extractAt k S Y x)
    fun z => ?_) ?_
  · exact congrArg (insertAt k S Y (e z) ∘ₗ ·)
      ((congrArg (· ∘ₗ extractAt k S Y (e z)) (discTransport_refl k _)).trans
        (LinearMap.id_comp _))
  · refine ext_extractAt k S Y fun y => ?_
    rw [LinearMap.comp_id]
    refine LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Finset.sum_eq_single y]
    · show (extractAt k S Y y ∘ₗ insertAt k S Y y) (extractAt k S Y y a) = _
      rw [extractAt_comp_insertAt k S Y rfl, discTransport_refl, LinearMap.id_apply]
    · intro x _ hx
      show (extractAt k S Y y ∘ₗ insertAt k S Y x) (extractAt k S Y x a) = 0
      rw [extractAt_comp_insertAt_of_ne k S Y hx, LinearMap.zero_apply]
    · exact fun h => absurd (Finset.mem_univ y) h

/-- **The state sum of a staircase is absorbed by the operator of the cylinder**, if its layers
act as the operators of their vertices. -/
theorem projector_comp_stateSum_stair
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hpush : ∀ (p : Fin n) (he : DiscsIn S (Finset.univ.erase p)),
      (stairEnds S he).stateSum k (stairSigns _ K P) Y r D = surfaceVertexOperator k S Y r p) :
    ∀ (c : Finset (Fin n)) (hc : DiscsIn S c),
      S.projector k Y r ∘ₗ (stairEnds S hc).stateSum k (stairSigns _ K P) Y r D =
        S.projector k Y r := by
  classical
  intro c
  induction h : cᶜ.card generalizing c with
  | zero =>
    intro hc
    obtain rfl : c = Finset.univ := by simpa [Finset.card_eq_zero, Finset.compl_eq_empty_iff] using h
    rw [SurfaceEnds.stateSum_eq_id k Y r D (stairEnds S hc) _ ?_ (g := copyBase Finset.univ) ?_
      (fun s hs => hs.1) copyBase_bottomCopy ?_, LinearMap.comp_id]
    · exact funext fun a => topCopy_of_mem (Finset.mem_univ a)
    · refine fun x y hxy => ?_
      rcases copy_lt_iff.1 hxy with h | ⟨-, -, h⟩
      · exact h
      · exact absurd (Finset.mem_univ _) (notMem_of_copyLevel h)
    · intro x
      exact copy_ext (copyBase_bottomCopy _)
        ((copyLevel_bottomCopy _).trans (copyLevel_of_mem (Finset.mem_univ _)).symm)
  | succ m ih =>
    intro hc
    obtain ⟨p, hp⟩ : ∃ p, ∀ a, a ∉ c → p ≤ a ∧ p ∉ c := by
      have hne : cᶜ.Nonempty := Finset.card_pos.1 (by omega)
      exact ⟨cᶜ.min' hne, fun a ha => ⟨Finset.min'_le _ _ (Finset.mem_compl.2 ha),
        Finset.mem_compl.1 (Finset.min'_mem _ _)⟩⟩
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (show 0 < cᶜ.card by omega)
    have hpc : p ∉ c := (hp a₀ (Finset.mem_compl.1 ha₀)).2
    obtain ⟨c₁, hp₁, rfl⟩ : ∃ c₁, p ∈ c₁ ∧ c₁.erase p = c :=
      ⟨insert p c, Finset.mem_insert_self p c, Finset.erase_insert hpc⟩
    have he : DiscsIn S (Finset.univ.erase p) := fun j d hd =>
      ⟨Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (hc j d hd).1).1, Finset.mem_univ _⟩,
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (hc j d hd).2).1, Finset.mem_univ _⟩⟩
    have hmin : ∀ a ∉ c₁, p < a := fun a ha =>
      lt_of_le_of_ne (hp a fun h' => ha (Finset.mem_of_mem_erase h')).1 fun e => ha (e ▸ hp₁)
    have hcard : c₁ᶜ.card = m := by
      rw [Finset.compl_erase, Finset.card_insert_of_notMem
        (fun h' => Finset.mem_compl.1 h' hp₁)] at h
      omega
    have hc₁ : DiscsIn S c₁ := fun j d hd =>
      ⟨Finset.mem_of_mem_erase (hc j d hd).1, Finset.mem_of_mem_erase (hc j d hd).2⟩
    rw [← stairEnds_stateSum_erase S hp₁ hmin k Y r D hc hc₁ he,
      hpush p he, ← LinearMap.comp_assoc, projector_comp_vertexOperator k S Y r hdim p]
    exact ih _ hcard _

/-- **The map of a staircase is absorbed**, if its layers act as the operators of their
vertices. -/
theorem projector_comp_map_stair [Fintype ι]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    {c : Finset (Fin n)} (hc : DiscsIn S c) {Q : Set (Fin 4 → Fin (collapseCount c))}
    (R : RelativeComplex S S (collapsePre c K) Q) (hs : R.source = bottomCopy c)
    (ht : R.target = topCopy c)
    (hpush : ∀ (p : Fin n) (he : DiscsIn S (Finset.univ.erase p)),
      (stairEnds S he).stateSum k (stairSigns _ K P) Y ⟨r.1, r.2.1⟩ D =
        surfaceVertexOperator k S Y ⟨r.1, r.2.1⟩ p) :
    S.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ R.map k Y r D = S.projector k Y ⟨r.1, r.2.1⟩ := by
  rw [← SurfaceEnds.stateSum_ofRelative k Q Y D R r]
  have hE : SurfaceEnds.ofRelative R = stairEnds S hc := by
    have hext : ∀ E E' : SurfaceEnds S (collapsePre c K),
        E.first = E'.first → E.second = E'.second → E = E' := by
      rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ rfl rfl
      rfl
    exact hext _ _ hs ht
  have hQ : ∀ E : SurfaceEnds S (collapsePre c K),
      E.stateSum k Q Y ⟨r.1, r.2.1⟩ D = E.stateSum k (stairSigns c K P) Y ⟨r.1, r.2.1⟩ D := by
    classical
    intro E
    simp only [SurfaceEnds.stateSum, SurfaceEnds.weight, StateSum.Model.tetrahedronWeight,
      Set.mem_compl_iff, toFun_mem_iff_stairSigns R hs ht]
  rw [hQ, hE]
  exact projector_comp_stateSum_stair k Y _ D hdim hpush c hc

end ShortProofs.TuraevViroExtended
