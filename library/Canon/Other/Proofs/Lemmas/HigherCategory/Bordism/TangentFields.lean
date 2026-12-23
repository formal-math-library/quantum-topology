import Canon.Other.Proofs.HigherCategory.Bordism.Structured
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Restrict
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TotalTangent

/-!
# Families of bordisms with fields of tangential values

A kind of tangential field has values attached pointwise to the vertical tangent spaces and moved
by linear maps of the ambient space. Tuples of independent tangent vectors are one kind, so no
structure and framings are cases, and classes of tangential structures are another, so statements
about bordisms with fields cover unoriented, framed and structured bordisms.

## Main definitions

* `Canon.Bordism.FieldType`, `Canon.Bordism.TangentField`, `Canon.Bordism.fieldStructure`: kinds of
  fields, fields and their presheaf.
* `Canon.Bordism.frameType`, `Canon.Bordism.structureClassType`: the two kinds.
* `Canon.Bordism.StructuredFamily.restrict`: restriction along continuous maps of parameters.

## Main results

* `Canon.Bordism.isIso_forget_fieldStructure`: no structure is the case of no vectors.
* `Canon.Bordism.isIso_ofFraming`: framings are the case of `n` vectors.
* `Canon.Bordism.isIso_ofTangentialStructure`: tangential structures are fields of classes.
-/

open CategoryTheory Opposite Set Filter
open scoped Topology

namespace Canon.Bordism

variable {n m l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- A kind of field on families of manifolds: values admissible for a subspace of the ambient
space, moved continuously by linear maps which only matter on that subspace. -/
structure FieldType (n : ℕ) where
  /-- The values. -/
  Value : Type
  /-- The topology of the values. -/
  [topology : TopologicalSpace Value]
  /-- Which values may sit at a point with given vertical tangent space. -/
  IsAdmissible : Submodule ℝ (Ambient n) → Value → Prop
  /-- The image of a value under a linear map. -/
  map : (Ambient n →ₗ[ℝ] Ambient n) → Value → Value
  /-- The identity moves nothing. -/
  map_id : ∀ v, map LinearMap.id v = v
  /-- Only the restriction to the subspace matters. -/
  map_congr : ∀ {W v} {L L' : Ambient n →ₗ[ℝ] Ambient n}, IsAdmissible W v → EqOn L L' W →
    map L v = map L' v
  /-- Maps injective on the subspace keep values admissible. -/
  isAdmissible_map : ∀ {W v} {L : Ambient n →ₗ[ℝ] Ambient n}, IsAdmissible W v → InjOn L W →
    IsAdmissible (W.map L) (map L v)
  /-- Values move continuously. -/
  continuous_map : ∀ {X : Type} [TopologicalSpace X] {L : X → Ambient n →ₗ[ℝ] Ambient n}
    {v : X → Value}, Continuous (fun q : X × Ambient n ↦ L q.1 q.2) → Continuous v →
    Continuous fun x ↦ map (L x) (v x)

instance (D : FieldType n) : TopologicalSpace D.Value :=
  D.topology

/-- A field of a given kind: a continuous choice of admissible values. -/
@[ext]
structure TangentField (D : FieldType n) (T : Set (Point n l)) where
  /-- The value at each point. -/
  value : T → D.Value
  /-- The values vary continuously. -/
  continuous_value : Continuous value
  /-- Each value is admissible for the tangent space. -/
  isAdmissible : ∀ p : T, D.IsAdmissible (verticalTangent T p.1) (value p)

variable {D : FieldType n}

/-- Restriction of a field along an open pullback. -/
noncomputable def TangentField.pull {f : a ⟶ b} {T' : Set (Point n a.len)}
    {T : Set (Point n b.len)} (h : IsOpenPullback f T' T) (φ : TangentField D T) :
    TangentField D T' where
  value p := φ.value (h.toBase p)
  continuous_value := φ.continuous_value.comp h.continuous_toBase
  isAdmissible p := by
    rw [h.verticalTangent_eq p.2]
    exact φ.isAdmissible (h.toBase p)

/-- Fields of a kind as a kind of structure on families of manifolds. -/
noncomputable def fieldStructure (D : FieldType n) : FamilyPresheaf n :=
  FamilyPresheaf.ofPull
    (fun _ T ↦ TangentField D T)
    (fun h φ ↦ φ.pull h)
    (fun φ ↦ TangentField.ext (funext fun p ↦ congrArg φ.value (IsOpenPullback.toBase_refl _ p)))
    (fun h h' φ ↦ TangentField.ext (funext fun p ↦
      congrArg φ.value (IsOpenPullback.toBase_comp h h' p)))

/-- The values of a field at equal points are equal. -/
theorem TangentField.value_congr {T : Set (Point n l)} (φ : TangentField D T) {p q : Point n l}
    (h : p = q) (hp : p ∈ T) (hq : q ∈ T) : φ.value ⟨p, hp⟩ = φ.value ⟨q, hq⟩ :=
  congrArg φ.value (Subtype.ext h)

/-- The kind of fields of `r` independent tangent vectors. -/
noncomputable def frameType (n r : ℕ) : FieldType n where
  Value := Fin r → Ambient n
  IsAdmissible W v := LinearIndependent ℝ v ∧ ∀ i, v i ∈ W
  map L v := L ∘ v
  map_id _ := rfl
  map_congr hv h := funext fun i ↦ h (hv.2 i)
  isAdmissible_map {W v L} hv hL := by
    refine ⟨hv.1.map ?_, fun i ↦ ⟨v i, hv.2 i, rfl⟩⟩
    rw [Submodule.disjoint_def]
    exact fun x hx hx' ↦ hL (Submodule.span_le.2 (range_subset_iff.2 hv.2) hx) W.zero_mem
      ((LinearMap.mem_ker.1 hx').trans (map_zero L).symm)
  continuous_map hL hv :=
    continuous_pi fun i ↦ hL.comp (continuous_id.prodMk ((continuous_apply i).comp hv))

/-- A field of no vectors. -/
def TangentField.zero (T : Set (Point n l)) : TangentField (frameType n 0) T where
  value _ := Fin.elim0
  continuous_value := continuous_const
  isAdmissible _ := ⟨linearIndependent_empty_type, fun i ↦ i.elim0⟩

/-- Families with fields of no vectors are all families. -/
theorem isIso_forget_fieldStructure (n : ℕ) :
    IsIso (StructuredFamily.forget (fieldStructure (frameType n 0))) := by
  have : ∀ A, IsIso ((StructuredFamily.forget (fieldStructure (frameType n 0))).app A) := fun A ↦ by
    have : ∀ L, IsIso
        (((StructuredFamily.forget (fieldStructure (frameType n 0))).app A).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun σ ↦ ⟨⟨σ, TangentField.zero _⟩, rfl⟩⟩
      obtain ⟨σ, φ⟩ := x
      obtain ⟨σ', φ'⟩ := y
      obtain rfl : σ = σ' := h
      exact congrArg (Sigma.mk σ) (TangentField.ext (funext fun _ ↦ funext fun i ↦ i.elim0))
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- A framing seen as a field of `n` vectors. -/
noncomputable def Framing.toTangentField {T : Set (Point n a.len)} (φ : Framing T) :
    TangentField (frameType n n) T where
  value := φ.vec
  continuous_value := φ.continuous_vec
  isAdmissible p :=
    ⟨φ.linearIndependent p, fun i ↦ φ.span_eq p ▸ Submodule.subset_span (mem_range_self i)⟩

/-- Framed bordisms map to bordisms with fields of `n` vectors. -/
noncomputable def ofFraming (n : ℕ) :
    PBordFr n ⟶ StructuredFamily.gammaSpace (fieldStructure (frameType n n)) where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ ⟨σ.family, Framing.toTangentField σ.str⟩
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  naturality _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Framings are fields of `n` vectors. -/
theorem isIso_ofFraming (n : ℕ) : IsIso (ofFraming n) := by
  have : ∀ A, IsIso ((ofFraming n).app A) := fun A ↦ by
    have : ∀ L, IsIso (((ofFraming n).app A).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨σ, φ⟩ := x
        obtain ⟨σ', φ'⟩ := y
        obtain rfl : σ = σ' := congrArg Sigma.fst h
        have hv : Framing.toTangentField φ = Framing.toTangentField φ' :=
          eq_of_heq (Sigma.ext_iff.1 h).2
        exact congrArg (Sigma.mk σ) (Framing.ext (congrArg TangentField.value hv :))
      · let τ : StructuredFamily (fieldStructure (frameType n n)) A.1.card
          (fun i ↦ (A.2.unop i).len) L.unop := x
        let φ : TangentField (frameType n n) τ.family.total := τ.str
        refine ⟨⟨τ.family, ⟨φ.value, φ.continuous_value, fun p ↦ (φ.isAdmissible p).1,
          fun p ↦ ?_⟩⟩, rfl⟩
        obtain ⟨hrank, hfin⟩ := τ.family.finrank_verticalTangent_total p.2
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.2 (range_subset_iff.2 (φ.isAdmissible p).2)) ?_
        exact (finrank_span_eq_card (φ.isAdmissible p).1).trans
          ((Fintype.card_fin n).trans hrank.symm)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

section StructureClass

variable {P : Type} [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]

/-- A linear map on the class of a point and a tuple of vectors. -/
def mapClass (L : Ambient n →ₗ[ℝ] Ambient n) :
    Quotient (structureClassSetoid (n := n) P) → Quotient (structureClassSetoid (n := n) P) :=
  Quotient.map (fun x ↦ (x.1, fun i ↦ L (x.2 i))) fun _ _ ⟨g, h₁, h₂⟩ ↦
    ⟨g, h₁, funext fun j ↦ by simp only [← h₂, frameSMul, map_sum, map_smul]⟩

variable [TopologicalSpace P] [ContinuousConstSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]

/-- The quotient onto classes is open, so it stays a quotient after products. -/
theorem isOpenQuotientMap_class :
    IsOpenQuotientMap (Quotient.mk (structureClassSetoid (n := n) P)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU ↦ isOpen_coinduced.2 ?_⟩
  show IsOpen (Quotient.mk (structureClassSetoid P) ⁻¹' _)
  rw [show Quotient.mk (structureClassSetoid P) ⁻¹' (Quotient.mk _ '' U) =
      ⋃ g : Matrix.orthogonalGroup (Fin n) ℝ, (fun x ↦ (g • x.1, frameSMul g x.2)) ⁻¹' U from
    Set.ext fun x ↦ by
      simp only [mem_preimage, mem_image, mem_iUnion]
      refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨_, hg,
        (Quotient.sound (s := structureClassSetoid P) ⟨g, rfl, rfl⟩).symm⟩⟩
      obtain ⟨g, h₁, h₂⟩ := Quotient.exact h.symm
      exact ⟨g, by rwa [show (g • x.1, frameSMul g x.2) = y from Prod.ext h₁ h₂]⟩]
  refine isOpen_iUnion fun g ↦ hU.preimage (Continuous.prodMk
    ((continuous_const_smul g).comp continuous_fst) (continuous_pi fun j ↦ ?_))
  simp only [frameSMul]
  fun_prop

variable (n P) in
/-- The kind of fields of classes of tangential structures of type `P`. -/
noncomputable def structureClassType : FieldType n where
  Value := Quotient (structureClassSetoid (n := n) P)
  IsAdmissible W c := ∀ u v, c = Quotient.mk _ (u, v) →
    LinearIndependent ℝ v ∧ Submodule.span ℝ (range v) = W
  map := mapClass
  map_id c := Quotient.inductionOn c fun _ ↦ rfl
  map_congr {W c L L'} hc h := by
    induction c using Quotient.inductionOn with | _ x =>
    obtain ⟨u, v⟩ := x
    refine congrArg (Quotient.mk _) (Prod.ext rfl (funext fun i ↦ h ?_))
    rw [SetLike.mem_coe, ← (hc u v rfl).2]
    exact Submodule.subset_span (mem_range_self i)
  isAdmissible_map {W c L} hc hL := by
    induction c using Quotient.inductionOn with | _ x =>
    obtain ⟨u, v⟩ := x
    intro u' v' h
    obtain ⟨g, -, rfl⟩ := Quotient.exact h
    obtain ⟨hli, hspan⟩ := hc u v rfl
    have hli' : LinearIndependent ℝ (fun i ↦ L (v i)) := hli.map (by
      rw [Submodule.disjoint_def]
      exact fun x hx hx' ↦ hL (hspan ▸ hx) W.zero_mem
        ((LinearMap.mem_ker.1 hx').trans (map_zero L).symm))
    refine ⟨?_, (span_range_frameSMul _ _).trans ?_⟩
    · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_range_frameSMul,
        ← Set.finrank]
      exact linearIndependent_iff_card_eq_finrank_span.1 hli'
    · rw [← hspan, Submodule.map_span, ← range_comp]
      rfl
  continuous_map {X _ L c} hL hc := by
    refine Continuous.comp (g := fun q : X × _ ↦ mapClass (L q.1) q.2) ?_ (continuous_id.prodMk hc)
    refine (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_class).continuous_comp_iff.1 ?_
    exact continuous_quotient_mk'.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_pi fun i ↦ hL.comp (continuous_fst.prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))))

/-- A tangential structure seen as a field of classes. -/
noncomputable def TangentialStructure.toTangentField {T : Set (Point n a.len)}
    (σ : TangentialStructure P T) : TangentField (structureClassType n P) T where
  value := σ.cls
  continuous_value := σ.continuous_cls
  isAdmissible p u v h := ⟨σ.linearIndependent p u v h, σ.span_eq p u v h⟩

variable (n P) in
/-- Structured bordisms map to bordisms with fields of classes. -/
noncomputable def ofTangentialStructure :
    PBordStructured n P ⟶
      StructuredFamily.gammaSpace (fieldStructure (structureClassType n P)) where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ ⟨σ.family, TangentialStructure.toTangentField σ.str⟩
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  naturality _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Tangential structures are fields of classes. -/
theorem isIso_ofTangentialStructure : IsIso (ofTangentialStructure n P) := by
  have : ∀ A, IsIso ((ofTangentialStructure n P).app A) := fun A ↦ by
    have : ∀ L, IsIso (((ofTangentialStructure n P).app A).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨σ, φ⟩ := x
        obtain ⟨σ', φ'⟩ := y
        obtain rfl : σ = σ' := congrArg Sigma.fst h
        have hv : TangentialStructure.toTangentField φ = TangentialStructure.toTangentField φ' :=
          eq_of_heq (Sigma.ext_iff.1 h).2
        exact congrArg (Sigma.mk σ) (TangentialStructure.ext (congrArg TangentField.value hv :))
      · let τ : StructuredFamily (fieldStructure (structureClassType n P)) A.1.card
          (fun i ↦ (A.2.unop i).len) L.unop := x
        let φ : TangentField (structureClassType n P) τ.family.total := τ.str
        exact ⟨⟨τ.family, ⟨φ.value, φ.continuous_value, fun p u v h ↦ (φ.isAdmissible p u v h).1,
          fun p u v h ↦ (φ.isAdmissible p u v h).2⟩⟩, rfl⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end StructureClass

namespace StructuredFamily

/-- Families with fields are equal when their families and values are. -/
theorem eq_of_value_eq {x y : StructuredFamily (fieldStructure D) m k a}
    (h : x.family = y.family)
    (hv : ∀ p (hp : p ∈ x.family.total) (hp' : p ∈ y.family.total),
      (x.str : TangentField D x.family.total).value ⟨p, hp⟩ =
        (y.str : TangentField D y.family.total).value ⟨p, hp'⟩) :
    x = y := by
  obtain ⟨σ, φ⟩ := x
  obtain ⟨σ', φ'⟩ := y
  obtain rfl : σ = σ' := h
  exact congrArg (Sigma.mk σ) (TangentField.ext (funext fun p ↦ hv p.1 p.2 p.2))

/-- Equal families with fields have equal values at each point. -/
theorem value_congr {x y : StructuredFamily (fieldStructure D) m k a} (h : x = y)
    {p : Point n a.len} (hp : p ∈ x.family.total) (hp' : p ∈ y.family.total) :
    (x.str : TangentField D x.family.total).value ⟨p, hp⟩ =
      (y.str : TangentField D y.family.total).value ⟨p, hp'⟩ := by
  subst h
  rfl

/-- A family with a field pulled back along a continuous map of parameters and cut to a finer
grid. -/
noncomputable def restrict (σ : StructuredFamily (fieldStructure D) m k b)
    (c : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) (J : IntervalGrid k' a.len)
    (h : J.Refines σ.family.intervals c) : StructuredFamily (fieldStructure D) m k' a :=
  have hmem : ∀ p ∈ (σ.family.restrict c J h).total, (p.1, c p.2) ∈ σ.family.total := fun p hp ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact σ.family.mem_total_of_mem_part hβ.2
  let φ : TangentField D σ.family.total := σ.str
  let ψ : TangentField D (σ.family.restrict c J h).total :=
    { value := fun p ↦ φ.value ⟨_, hmem p.1 p.2⟩
      continuous_value := φ.continuous_value.comp
        (((continuous_fst.comp continuous_subtype_val).prodMk
          (c.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
      isAdmissible := fun p ↦ by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
        rw [verticalTangent_eq_of_eventually (M := σ.family.total) (c := c)]
        · exact φ.isAdmissible ⟨_, hmem p.1 p.2⟩
        · filter_upwards [(J.isOpen_box.preimage continuous_timeParam).eventually_mem hβ.1]
            with q hq
          simp only [BordismFamily.total, mem_iUnion]
          exact exists_congr fun γ ↦ and_iff_right hq }
  ⟨σ.family.restrict c J h, ψ⟩

/-- The points of a restricted family lie over points of the family. -/
theorem mem_total_of_mem_restrict {σ : StructuredFamily (fieldStructure D) m k b}
    {c : C(TopologicalSimplex a.len, TopologicalSimplex b.len)} {J : IntervalGrid k' a.len}
    {h : J.Refines σ.family.intervals c} {p : Point n a.len}
    (hp : p ∈ (σ.restrict c J h).family.total) : (p.1, c p.2) ∈ σ.family.total := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  exact σ.family.mem_total_of_mem_part hβ.2

/-- The values of a restricted family are those at the image point. -/
theorem value_restrict (σ : StructuredFamily (fieldStructure D) m k b)
    (c : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) (J : IntervalGrid k' a.len)
    (h : J.Refines σ.family.intervals c) {p : Point n a.len}
    (hp : p ∈ (σ.restrict c J h).family.total) :
    ((σ.restrict c J h).str : TangentField D _).value ⟨p, hp⟩ =
      (σ.str : TangentField D σ.family.total).value ⟨_, mem_total_of_mem_restrict hp⟩ :=
  rfl

end StructuredFamily

end Canon.Bordism
