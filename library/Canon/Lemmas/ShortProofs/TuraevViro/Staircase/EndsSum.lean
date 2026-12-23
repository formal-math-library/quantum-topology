/-
The state sum of a complex with two copies of a surface as its ends.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Replacement

/-!
# The state sum of a complex between two copies of a surface

A complex with two increasing maps of the vertices of a surface into it has a state sum from the
state space of the surface to itself, without being a manifold.  When two such complexes are
glued, the second end of the first to the first end of the second, the state sums compose.

## Main definitions

* `ShortProofs.TuraevViroExtended.SurfaceEnds`: the two copies, with their discs matched.
* `ShortProofs.TuraevViroExtended.SurfaceEnds.stateSum`: the state sum.
* `ShortProofs.TuraevViroExtended.SurfaceEnds.ofRelative`: the ends of a relative complex.

## Main results

* `ShortProofs.TuraevViroExtended.SurfaceEnds.stateSum_ofRelative`: the state sum is the map.
* `ShortProofs.TuraevViroExtended.SurfaceEnds.stateSum_comp`: state sums compose along a gluing.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.RelativeComplex _root_.TuraevViro.Excision

variable {n m mA mB mD : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}

/-- Two copies of a surface in a complex whose discs have the same sides there. -/
structure SurfaceEnds (S : DiscClosure K P v) (L : PreAbstractSimplicialComplex (Fin m)) where
  /-- The first copy. -/
  first : Fin n → Fin m
  /-- The second copy. -/
  second : Fin n → Fin m
  first_strictMono : StrictMono first
  second_strictMono : StrictMono second
  image_first_mem : ∀ s ∈ K.faces, s.image first ∈ L.faces
  image_second_mem : ∀ s ∈ K.faces, s.image second ∈ L.faces
  disc_sides : ∀ j : ι,
    (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map (fun d => (first d.1.1, first d.1.2)) =
      (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map fun d => (second d.1.1, second d.1.2)

namespace SurfaceEnds

variable {S : DiscClosure K P v}

/-- The ends of a relative complex between two copies of a surface. -/
def ofRelative {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
    (R : RelativeComplex S S L Q) : SurfaceEnds S L :=
  ⟨R.source, R.target, R.source_strictMono, R.target_strictMono, R.image_source_mem,
    R.image_target_mem, R.disc_sides⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {L : PreAbstractSimplicialComplex (Fin m)} (E : SurfaceEnds S L) (Q : Set (Fin 4 → Fin m))
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- An edge of the first copy. -/
abbrev firstEdge : K.OrdEdge → L.OrdEdge :=
  mapEdge E.first E.first_strictMono E.image_first_mem

/-- An edge of the second copy. -/
abbrev secondEdge : K.OrdEdge → L.OrdEdge :=
  mapEdge E.second E.second_strictMono E.image_second_mem

open Classical in
/-- The weight of a labelled state: the factors of the cells, as in a relative complex, times
those of the tetrahedra. -/
def weight (z : LabelledState k C L) : k :=
  ((∏ᶠ x : Fin m, cellFactor k (x ∈ Set.range E.first) (x ∈ Set.range E.second)
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹) *
    ∏ᶠ e : L.OrdEdge, cellFactor k (e ∈ Set.range E.firstEdge) (e ∈ Set.range E.secondEdge)
      (PivotalCategoryB.scalarDim k (z.1 e).out) (r.1 (z.1 e))) *
    ∏ᶠ σ : L.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
      (fun a b c => modelBasis k a b c) Qᶜ (fun e => label k (z.1 e)) z.2 σ

/-- The map of a labelled state between the two copies. -/
def term (z : LabelledState k C L) : S.space k Y →ₗ[k] S.space k Y :=
  transfer k S S E.first_strictMono E.second_strictMono E.image_first_mem E.image_second_mem Y
    (discSides_mapEdge_eq S S E.first_strictMono E.second_strictMono E.image_first_mem
      E.image_second_mem Y E.disc_sides) z

/-- The state sum from the first copy to the second. -/
def stateSum : S.space k Y →ₗ[k] S.space k Y :=
  ∑ᶠ z : LabelledState k C L, E.weight k Q r D z • E.term k Y z

/-- **The state sum of a relative complex between copies of one surface is its map.** -/
theorem stateSum_ofRelative [Fintype ι] (R : RelativeComplex S S L Q)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}) :
    (ofRelative R).stateSum k Q Y ⟨r.1, r.2.1⟩ D = R.map k Y r D := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C L) := Fintype.ofFinite _
  rw [R.map_eq_sum k Y r D, stateSum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [_root_.TuraevViro.Excision.stateTerm_eq k R Y z]
  rfl

variable {A : PreAbstractSimplicialComplex (Fin mA)} {B : PreAbstractSimplicialComplex (Fin mB)}
  {U : PreAbstractSimplicialComplex (Fin mD)} {QA : Set (Fin 4 → Fin mA)}
  {QB : Set (Fin 4 → Fin mB)} {QU : Set (Fin 4 → Fin mD)} {EA : SurfaceEnds S A}
  {EB : SurfaceEnds S B} {EU : SurfaceEnds S U} {f : Fin mA → Fin mD} {g : Fin mB → Fin mD}

open Classical in
/-- The weight of a labelled state of a gluing is the product of the two weights. -/
theorem weight_eq (h : IsPushout K A B U EA.second EB.first f g)
    (hfirst : ∀ x, EU.first x = f (EA.first x)) (hsecond : ∀ x, EU.second x = g (EB.second x))
    (hA : ∀ σ : A.OrdTetrahedron, f ∘ σ.toFun ∈ QU ↔ σ.toFun ∈ QA)
    (hB : ∀ σ : B.OrdTetrahedron, g ∘ σ.toFun ∈ QU ↔ σ.toFun ∈ QB) (z : LabelledState k C U) :
    EU.weight k QU r D z =
      EA.weight k QA r D (z.restrict f h.strictMono_inl h.image_inl_mem k) *
        EB.weight k QB r D (z.restrict g h.strictMono_inr h.image_inr_mem k) := by
  let _ : Fintype A.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype B.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype U.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype A.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype B.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype U.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  have hf := h.strictMono_inl.injective
  have hg := h.strictMono_inr.injective
  have hV : (∏ x : Fin mD, cellFactor k (x ∈ Set.range EU.first) (x ∈ Set.range EU.second)
        (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹) =
      (∏ x : Fin mA, cellFactor k (x ∈ Set.range EA.first) (x ∈ Set.range EA.second)
        (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹) *
      ∏ x : Fin mB, cellFactor k (x ∈ Set.range EB.first) (x ∈ Set.range EB.second)
        (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹ := by
    refine prod_cellFactor_eq k hf hg h.mem_range_vertex _ _ _ _ _ _
      (fun _ => (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹)
      (fun _ => D.1⁻¹) (fun a => ⟨?_, ?_⟩) (fun b hb => ⟨?_, ?_⟩) (fun b => ⟨?_, ?_⟩)
      (fun a ha => iff_of_false ?_ ?_) (fun a b he => ?_) fun _ => ?_
    · rintro ⟨x, hx⟩
      exact ⟨x, hf ((hfirst x).symm.trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, hfirst x⟩
    · rintro ⟨x, hx⟩
      exact hb ⟨_, (hfirst x).symm.trans hx⟩
    · rintro ⟨x, rfl⟩
      exact hb ⟨_, h.comp_eq x⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, hg ((hsecond x).symm.trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, hsecond x⟩
    · rintro ⟨x, hx⟩
      exact ha ⟨_, (hsecond x).symm.trans hx⟩
    · rintro ⟨x, rfl⟩
      exact ha ⟨_, (h.comp_eq x).symm⟩
    · obtain ⟨x, rfl, rfl⟩ := h.exists_eq_of_vertex he
      exact ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩
    · rw [← mul_inv, ← sq, D.2]
      rfl
  have hfe := mapEdge_injective f h.strictMono_inl h.image_inl_mem
  have hge := mapEdge_injective g h.strictMono_inr h.image_inr_mem
  have hfirst' : ∀ x, EU.firstEdge x = h.inlEdge (EA.firstEdge x) := fun x =>
    Subtype.ext (Prod.ext (hfirst _) (hfirst _))
  have hsecond' : ∀ x, EU.secondEdge x = h.inrEdge (EB.secondEdge x) := fun x =>
    Subtype.ext (Prod.ext (hsecond _) (hsecond _))
  have hcomp : ∀ x, h.inlEdge (EA.secondEdge x) = h.inrEdge (EB.firstEdge x) := fun x =>
    Subtype.ext (Prod.ext (h.comp_eq _) (h.comp_eq _))
  have hE : (∏ e : U.OrdEdge, cellFactor k (e ∈ Set.range EU.firstEdge)
        (e ∈ Set.range EU.secondEdge) (PivotalCategoryB.scalarDim k (z.1 e).out) (r.1 (z.1 e))) =
      (∏ e : A.OrdEdge, cellFactor k (e ∈ Set.range EA.firstEdge) (e ∈ Set.range EA.secondEdge)
        (PivotalCategoryB.scalarDim k (z.1 (h.inlEdge e)).out) (r.1 (z.1 (h.inlEdge e)))) *
      ∏ e : B.OrdEdge, cellFactor k (e ∈ Set.range EB.firstEdge) (e ∈ Set.range EB.secondEdge)
        (PivotalCategoryB.scalarDim k (z.1 (h.inrEdge e)).out) (r.1 (z.1 (h.inrEdge e))) := by
    refine prod_cellFactor_eq k hfe hge h.mem_range_edge _ _ _ _ _ _
      (fun c => PivotalCategoryB.scalarDim k (z.1 c).out) (fun c => r.1 (z.1 c))
      (fun a => ⟨?_, ?_⟩) (fun b hb => ⟨?_, ?_⟩) (fun b => ⟨?_, ?_⟩)
      (fun a ha => iff_of_false ?_ ?_) (fun a b he => ?_) fun c => ?_
    · rintro ⟨x, hx⟩
      exact ⟨x, hfe ((hfirst' x).symm.trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, hfirst' x⟩
    · rintro ⟨x, hx⟩
      exact hb ⟨_, (hfirst' x).symm.trans hx⟩
    · rintro ⟨x, rfl⟩
      exact hb ⟨_, hcomp x⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, hge ((hsecond' x).symm.trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, hsecond' x⟩
    · rintro ⟨x, hx⟩
      exact ha ⟨_, (hsecond' x).symm.trans hx⟩
    · rintro ⟨x, rfl⟩
      exact ha ⟨_, (hcomp x).symm⟩
    · obtain ⟨x, rfl, rfl⟩ := h.exists_eq_of_edge he
      exact ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩
    · exact IsComposite.mul_self_eq_scalarDim k r _
  simp only [weight, finprod_eq_prod_of_fintype]
  rw [hV, hE, prod_eq_mul_of_cover (mapTetrahedron_injective f h.strictMono_inl h.image_inl_mem)
      (mapTetrahedron_injective g h.strictMono_inr h.image_inr_mem) h.mem_range_tetrahedron
      (fun σ => _) (fun σ => _) _
      (fun a b he => absurd he (h.mapTetrahedron_ne S.card_le_three a b))
      (fun a _ => tetrahedronWeight_mapTetrahedron f _ _ k z a (hA a))
      (fun b _ => tetrahedronWeight_mapTetrahedron g _ _ k z b (hB b))]
  simp only [LabelledState.restrict, Function.comp_apply]
  ring

open Classical in
/-- **State sums compose along a gluing.** -/
theorem stateSum_comp (h : IsPushout K A B U EA.second EB.first f g)
    (hfirst : ∀ x, EU.first x = f (EA.first x)) (hsecond : ∀ x, EU.second x = g (EB.second x))
    (hA : ∀ σ : A.OrdTetrahedron, f ∘ σ.toFun ∈ QU ↔ σ.toFun ∈ QA)
    (hB : ∀ σ : B.OrdTetrahedron, g ∘ σ.toFun ∈ QU ↔ σ.toFun ∈ QB) :
    EB.stateSum k QB Y r D ∘ₗ EA.stateSum k QA Y r D = EU.stateSum k QU Y r D := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite A.OrdEdge := Subtype.finite
  have : Finite B.OrdEdge := Subtype.finite
  have : Finite U.OrdEdge := Subtype.finite
  have : Finite A.OrdTriangle := Subtype.finite
  have : Finite B.OrdTriangle := Subtype.finite
  have : Finite U.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C A) := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C B) := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C U) := Fintype.ofFinite _
  rw [stateSum, stateSum, stateSum]
  simp only [finsum_eq_sum_of_fintype]
  rw [sum_smul_comp_sum_smul]
  symm
  refine Fintype.sum_of_injective
    (fun z => (z.restrict g h.strictMono_inr h.image_inr_mem k,
      z.restrict f h.strictMono_inl h.image_inl_mem k)) ?_ _ _ ?_ fun z => ?_
  · intro z z' he
    obtain ⟨he', he⟩ := Prod.ext_iff.1 he
    exact h.restrict_ext he he'
  · rintro ⟨y, x⟩ hxy
    refine (congrArg (_ • ·) ?_).trans (smul_zero _)
    rw [term, term]
    conv_lhs => arg 2; rw [transfer]
    rw [← LinearMap.comp_assoc, transfer_comp_insertAt_of_ne, LinearMap.zero_comp]
    intro hm
    obtain ⟨z, rfl, rfl⟩ := h.exists_restrict_eq x y hm
    exact hxy ⟨z, rfl⟩
  · set y := z.restrict g h.strictMono_inr h.image_inr_mem k
    set x := z.restrict f h.strictMono_inl h.image_inl_mem k
    rw [weight_eq k r D h hfirst hsecond hA hB z, mul_comm]
    refine congrArg (_ • ·) ?_
    have hs : x.restrict EA.first EA.first_strictMono EA.image_first_mem k =
        z.restrict EU.first EU.first_strictMono EU.image_first_mem k :=
      LabelledState.ext' k
        (funext fun _ => congrArg z.1
          (Subtype.ext (Prod.ext (hfirst _).symm (hfirst _).symm)))
        fun _ => congrArg (fun t => (z.2 t).val) (Subtype.ext (Prod.ext (hfirst _).symm
          (Prod.ext (hfirst _).symm (hfirst _).symm)))
    have ht : y.restrict EB.second EB.second_strictMono EB.image_second_mem k =
        z.restrict EU.second EU.second_strictMono EU.image_second_mem k :=
      LabelledState.ext' k
        (funext fun _ => congrArg z.1
          (Subtype.ext (Prod.ext (hsecond _).symm (hsecond _).symm)))
        fun _ => congrArg (fun t => (z.2 t).val) (Subtype.ext (Prod.ext (hsecond _).symm
          (Prod.ext (hsecond _).symm (hsecond _).symm)))
    rw [term, term, term]
    conv_rhs => arg 2; rw [transfer]
    rw [← LinearMap.comp_assoc,
      transfer_comp_insertAt k S S _ _ _ _ Y _ y (h.restrict_restrict_eq z), LinearMap.comp_assoc]
    rw [transfer]
    refine (insertAt_comp_extractAt_congr k S S Y hs ht (fun j =>
      ((S.discSides_congr Y (congrArg Sigma.fst hs) j).trans
        (discSides_mapEdge_eq S S EU.first_strictMono EU.second_strictMono EU.image_first_mem
          EU.image_second_mem Y EU.disc_sides z.1 j)).trans
        (S.discSides_congr Y (congrArg Sigma.fst ht) j).symm) _).symm.trans ?_
    refine congrArg (insertAt k S Y _ ∘ₗ ·) ?_
    exact (congrArg (· ∘ₗ extractAt k S Y _) (discTransport_comp k _ _)).symm.trans
      (LinearMap.comp_assoc _ _ _)

end SurfaceEnds

end ShortProofs.TuraevViroExtended
