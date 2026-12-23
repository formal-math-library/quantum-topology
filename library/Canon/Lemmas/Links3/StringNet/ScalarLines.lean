/-
Values of coloured graphs in the category of scalars.
-/
import Canon.BordismPresentation.StringNet.Value
import Canon.Lemmas.StringNet.PointedSkelBlock
import Canon.Lemmas.TensorCat.PointedSkelPivotal

/-!
# Values in the category of scalars

In the category with one object and the field `k` as endomorphisms every coevaluation and evaluation
has the scalar one, so the value of a coloured graph in a piece of a disc is the product of the
scalars at the vertices in this piece.
-/

open CategoryTheory MonoidalCategory Set TensorCat BordismPresentation.StringNet
open scoped ComplexConjugate

universe w s

namespace Published3.ScalarLines

variable {k : Type w} [Field k]

/-- The inverse of the comparison of a concatenation has the scalar one. -/
@[simp] theorem appIso_inv_val {ι : Type*} (B : ι → PointedSkel k PUnit.{1}) (l l' : List ι) :
    (Autonomous.appIso B l l').inv.1 = 1 := by
  have h := congrArg Subtype.val (Autonomous.appIso B l l').hom_inv_id
  rwa [PointedSkel.comp_val, _root_.StringNet.appIso_hom_val, one_mul] at h

/-- Inserting a morphism keeps its scalar. -/
@[simp] theorem insertLine_val (l r : List (PointedSkel k PUnit.{1} × Bool))
    {m : List (PointedSkel k PUnit.{1} × Bool)}
    (f : 𝟙_ (PointedSkel k PUnit.{1}) ⟶ lineObj m) : (insertLine l r f).1 = f.1 := by
  simp [insertLine, _root_.StringNet.appIso_hom_val]

/-- Applying a morphism keeps its scalar. -/
@[simp] theorem removeLine_val (l r : List (PointedSkel k PUnit.{1} × Bool))
    {m : List (PointedSkel k PUnit.{1} × Bool)}
    (f : lineObj m ⟶ 𝟙_ (PointedSkel k PUnit.{1})) : (removeLine l r f).1 = f.1 := by
  simp [removeLine, _root_.StringNet.appIso_hom_val]

/-- The product of the scalars at the vertices of a graph that lie in a set. -/
noncomputable def product {S : Type s} (G : GraphData (PointedSkel k PUnit.{1}) S) (K : Set S) :
    k :=
  ∏ᶠ v ∈ G.vertex ⁻¹' K, (G.vertexColour v).1

variable [PivotalCategoryB (PointedSkel k PUnit.{1})]

/-- The pivotal isomorphisms have the scalar one. -/
@[simp] theorem pivotalIso_hom_val (X : PointedSkel k PUnit.{1}) :
    (PivotalCategoryB.pivotalIso X).hom.1 = 1 :=
  (PointedSkel.pivotalIso_hom_val_congr (Subsingleton.elim _ _)).trans
    PointedSkel.pivotalIso_hom_val_unit

/-- So do their inverses. -/
@[simp] theorem pivotalIso_inv_val (X : PointedSkel k PUnit.{1}) :
    (PivotalCategoryB.pivotalIso X).inv.1 = 1 := by
  have h := PointedSkel.pivotalIso_hom_val_mul_inv_val X
  rwa [pivotalIso_hom_val, one_mul] at h

/-- Every coevaluation has the scalar one. -/
@[simp] theorem turnOn_val (a : PointedSkel k PUnit.{1} × Bool) : (turnOn a).1 = 1 := by
  rcases a with ⟨X, _ | _⟩ <;> simp [turnOn]

/-- Every evaluation has the scalar one. -/
@[simp] theorem turnOff_val (a : PointedSkel k PUnit.{1} × Bool) : (turnOff a).1 = 1 := by
  rcases a with ⟨X, _ | _⟩ <;> simp [turnOff]

/-- Evaluations have the scalar one. -/
@[simp] theorem contractLines_val :
    ∀ X U W : List (PointedSkel k PUnit.{1} × Bool), (contractLines X U W).1 = 1
  | [], U, W => by simp [contractLines]
  | a :: X, U, W => by simp [contractLines, contractLines_val X]

/-- Rotation keeps the scalar. -/
@[simp] theorem rotateLine_val (a : PointedSkel k PUnit.{1} × Bool)
    (L : List (PointedSkel k PUnit.{1} × Bool))
    (f : 𝟙_ (PointedSkel k PUnit.{1}) ⟶ lineObj (a :: L)) : (rotateLine a L f).1 = f.1 := by
  simp [rotateLine]

/-- Composition along a cut multiplies the scalars. -/
@[simp] theorem glueLines_val (U X W : List (PointedSkel k PUnit.{1} × Bool))
    (f : 𝟙_ (PointedSkel k PUnit.{1}) ⟶ lineObj (U ++ X))
    (g : 𝟙_ (PointedSkel k PUnit.{1}) ⟶ lineObj (oppositeLine X ++ W)) :
    (glueLines U X W f g).1 = f.1 * g.1 := by
  simp [glueLines]

variable {S : Type s}

/-- The value of a graph in a piece of a disc is the product of the scalars in it, and the
vertices in the piece lie inside it. -/
theorem hasValue_val {G : GraphData (PointedSkel k PUnit.{1}) S} {h : ℂ → S}
    (hh : InjOn h unitSquare) {Q : Set ℂ} {L : List (Leg (PointedSkel k PUnit.{1}))}
    {c : 𝟙_ (PointedSkel k PUnit.{1}) ⟶ legsObj L} (hv : HasValue G h Q L c) :
    Q ⊆ unitSquare → c.1 = product G (h '' Q) ∧
      ∀ v, G.vertex v ∈ h '' Q → ∃ x ∈ interior Q, G.vertex v = h x := by
  classical
  induction hv with
  | @empty Q hd =>
    intro _
    have hno : ∀ v, G.vertex v ∉ h '' Q := fun v hv =>
      Set.disjoint_left.1 hd (Or.inl ⟨v, rfl⟩) hv
    refine ⟨?_, fun v hv => absurd hv (hno v)⟩
    rw [product, show G.vertex ⁻¹' (h '' Q) = ∅ from eq_empty_of_forall_notMem hno]
    simp
  | @vertex Q L v m he hs =>
    intro _
    have hm : G.vertex v ∈ h '' Q := ⟨m, interior_subset hs.1, hs.2.2.2.1.symm⟩
    refine ⟨?_, fun w hw => ⟨m, hs.1, by rw [hs.2.2.2.2.2.1 w hw, hs.2.2.2.1]⟩⟩
    have hf : G.vertex ⁻¹' (h '' Q) = {v} :=
      eq_singleton_iff_unique_mem.2 ⟨hm, fun w => hs.2.2.2.2.2.1 w⟩
    rw [product, hf, finprod_mem_singleton]
    simp
  | @strand Q e p m q φ χ _ _ _ _ _ _ _ _ _ _ _ _ hd =>
    intro _
    have hno : ∀ v, G.vertex v ∉ h '' Q := fun v hv =>
      Set.disjoint_left.1 hd ⟨v, rfl⟩ hv
    refine ⟨?_, fun v hv => absurd hv (hno v)⟩
    rw [product, show G.vertex ⁻¹' (h '' Q) = ∅ from eq_empty_of_forall_notMem hno]
    simp
  | rotate _ ih =>
    intro hQ
    obtain ⟨h1, h2⟩ := ih hQ
    exact ⟨by simpa using h1, h2⟩
  | @cut Q n b U X W L₁ L₂ c₁ c₂ _ _ hn _ _ _ _ _ _ ih₁ ih₂ =>
    intro hQ
    obtain ⟨e1, i1⟩ := ih₁ (inter_subset_left.trans hQ)
    obtain ⟨e2, i2⟩ := ih₂ (inter_subset_left.trans hQ)
    have hoff : ∀ x ∈ interior (Q ∩ {z : ℂ | (conj n * z).re ≤ b}), (conj n * x).re < b := by
      intro x hx
      have hx' : x ∈ interior (Homeomorph.mulLeft₀ (conj n) (by simpa using hn) ⁻¹'
        {z : ℂ | z.re ≤ b}) := interior_mono inter_subset_right hx
      rwa [← Homeomorph.preimage_interior, Complex.interior_setOfPred_re_le] at hx'
    have hQ12 : h '' Q = h '' (Q ∩ {z : ℂ | (conj n * z).re ≤ b}) ∪
        h '' (Q ∩ {z : ℂ | b ≤ (conj n * z).re}) := by
      rw [← image_union, ← inter_union_distrib_left]
      refine congrArg _ (inter_eq_self_of_subset_left fun z _ => ?_).symm
      exact le_total (conj n * z).re b
    constructor
    · simp only [PointedSkel.comp_val, glueLines_val, PointedSkel.eqToHom_val, mul_one]
      rw [e1, e2, product, product, product, hQ12, preimage_union,
        finprod_mem_union ?_ (toFinite _) (toFinite _)]
      refine Set.disjoint_left.2 fun v h1 h2 => ?_
      obtain ⟨x, hx, ex⟩ := i1 v h1
      obtain ⟨y, hy, ey⟩ := h2
      obtain rfl := hh (hQ hy.1) (hQ (interior_subset hx).1) (ey.trans ex)
      exact absurd hy.2 (not_le.2 (hoff _ hx))
    · intro v hv
      rw [hQ12] at hv
      rcases hv with h' | h'
      · obtain ⟨x, hx, ex⟩ := i1 v h'
        exact ⟨x, interior_mono inter_subset_left hx, ex⟩
      · obtain ⟨x, hx, ex⟩ := i2 v h'
        exact ⟨x, interior_mono inter_subset_left hx, ex⟩

end Published3.ScalarLines
