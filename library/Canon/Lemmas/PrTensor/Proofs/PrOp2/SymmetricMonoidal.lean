/-
The rows of the bicategory of locally presentable linear categories are symmetric monoidal.
-/
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.UniversalEdges
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Rows.Degeneracy
import Canon.Lemmas.PrTensor.Proofs.PrOp2.UniversalCell

/-!
# The symmetric monoidal rows of locally presentable linear categories

Every map of indices out of a family of locally presentable linear categories has a 1-cell with
universal coordinates above it, and a family is the product of its members.  So the rows of the
bicategory of these families are symmetric monoidal ∞-categories.

* `PrTensor.PrOp2.isProductCone_proj`: a family is the product of its members.
* `PrTensor.PrOp2.isSymmetricMonoidal_rowsProj`: the rows are symmetric monoidal.
* `PrTensor.PrOp2.isCoCartesianEdge_rows_map`: the maps between the rows are symmetric monoidal
  functors.
-/

open ComparisonTheorems.TCPresentation CategoryTheory CategoryTheory.Limits InfinityCat Bicategory

universe w

noncomputable section

namespace PrTensor.PrOp2

section

variable {k : Type w} [Field k]

/-- The projections of a family to its members have universal coordinates. -/
theorem isUniversalHom_proj (X : PrOp2.{w} k) (i : Fin X.size) : IsUniversalHom (Hom.proj X i) := by
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  refine ⟨_, FactorizationHomology.Bridge.isUniversal_eval_of_subsingleton
    (fun i' : {i' : Fin X.size // (Hom.proj X i).index i' = some (0 : Fin 1)} => X.cat i'.1)
      ⟨i, if_pos rfl⟩ fun j => ?_, rfl⟩
  refine Subtype.ext ?_
  by_contra h
  exact Option.some_ne_none _ (j.2.symm.trans (if_neg h))

/-- A family of 1-cells to the members of a family, over the composites of a map of indices with
the projections, is a 1-cell to the family. -/
theorem exists_comp_proj_eq {W X : PrOp2.{w} k} (b : Fin W.size → Option (Fin X.size))
    (h : ∀ i, W ⟶ one (X.cat i))
    (hb : ∀ i a, (h i).index a = (b a).bind (Hom.proj X i).index) :
    ∃ g : W ⟶ X, g.index = b ∧ ∀ i, g ≫ Hom.proj X i = h i := by
  have hα : ∀ i a, (h i).index a = some (0 : Fin 1) ↔ b a = some i := fun i a => by
    rw [hb]
    cases hba : b a with
    | none => simp
    | some j =>
      change (if j = i then some (0 : Fin 1) else none) = some 0 ↔ _
      split_ifs with h
      · simp [h]
      · simp [h]
  choose G hG hGeq using fun i => exists_coord (h i) rfl (0 : Fin 1)
  let ι (i : Fin X.size) (a : {a : Fin W.size // (h i).index a = some (0 : Fin 1)}) :
      {a : Fin W.size // b a = some i} := ⟨a.1, (hα i a.1).1 a.2⟩
  have hι : ∀ i, Function.Injective (ι i) := fun i a a' h =>
    Subtype.ext (congrArg (fun z => z.1) h)
  refine ⟨Hom.ofFamily b (fun i => Pi.comap (fun a => (W.cat a.1 : Type (w + 1))) (ι i) ⋙ G i)
    fun i a x => ?_, rfl, fun i => hom_ext (funext fun a => (hb i a).symm)
      (Functor.pi_ext _ _ fun j => ?_)⟩
  · have := hG i ⟨a.1, (hα i a.1).2 a.2⟩ fun a' => x (ι i a')
    rw [← single_comp_comap x (hι i) ⟨a.1, (hα i a.1).2 a.2⟩] at this
    exact this
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact (hGeq i).symm

/-- **A family is the product of its members.** -/
theorem isProductCone_proj (X : PrOp2.{w} k) :
    IsProductCone (baseMap (proj k)) fun i => Hom.proj X i where
  exists_comp_iso {W} b h hb := by
    obtain ⟨g, hg, hgh⟩ := exists_comp_proj_eq b h fun i a => (congrFun (hb i) a).symm
    exact ⟨g, hg, fun i => ⟨eqToIso (hgh i)⟩⟩
  bijective {W} g g' h := by
    refine ⟨fun θ θ' h => hom₂_ext (NatTrans.ext (funext fun x => funext fun i => ?_)), fun κ => ?_⟩
    · exact congrFun (NatTrans.congr_app (congrArg Hom₂.natTrans (congrFun h i)) x) (0 : Fin 1)
    · refine ⟨⟨{ app := fun x i => (κ i).natTrans.app x (0 : Fin 1)
                 naturality := fun x y f => funext fun i =>
                  congrFun ((κ i).natTrans.naturality f) (0 : Fin 1) }, h⟩,
        funext fun i => hom₂_ext (NatTrans.ext (funext fun x => funext fun j => ?_))⟩
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      rfl

end

/-- **The rows of the bicategory of locally presentable linear categories are symmetric monoidal
∞-categories.** -/
theorem isSymmetricMonoidal_rowsProj (k : Type w) [Field k] (l : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsSymmetricMonoidal ((rowsProj (proj.{w} k)).app l :
      Published2.DuskinNerve.duskinNerve (Chains (PrOp2.{w} k) (l.unop 0)) ⟶ NFin) := by
  refine ComparisonTheorems.TCPresentation.isSymmetricMonoidal_rowsProj (proj k) exists_isUniversalCell
    (fun n X hX => ?_) (fun n z hz => ?_) l
  · obtain rfl : X.size = n := congrArg ULift.down hX
    exact ⟨fun i => one (X.cat i), fun i => Hom.proj X i, fun i => rfl,
      fun i => (isUniversalHom_proj X i).isUniversalCell, isProductCone_proj X⟩
  · have key : ∀ Z : PrOp2.{w} k, Z.size = 1 → ∃ C, one C = Z := by
      rintro ⟨_, C⟩ rfl
      exact ⟨C 0, congrArg (Sigma.mk 1) (funext fun j => congrArg C (Subsingleton.elim _ _))⟩
    choose C hC using fun i => key (z i) (congrArg ULift.down (hz i))
    obtain rfl : (fun i => one (C i)) = z := funext hC
    exact ⟨⟨n, C⟩, fun i => Hom.proj ⟨n, C⟩ i, rfl,
      fun i => ⟨rfl, (isUniversalHom_proj ⟨n, C⟩ i).isUniversalCell⟩⟩

open Published2.DuskinNerve in
/-- The constant chains on a 1-cell with universal coordinates are coCartesian edges of the rows. -/
theorem IsUniversalHom.isCoCartesianEdge {k : Type w} [Field k] {X Y : PrOp2.{w} k} {e : X ⟶ Y}
    (he : IsUniversalHom e) (l : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsCoCartesianEdge ((rowsProj (proj.{w} k)).app l : duskinNerve (Chains _ (l.unop 0)) ⟶ NFin)
      (cellEdge (Chains.const (l.unop 0) e)) :=
  (Chains.isUniversalCell_const (π := fun {_ _ : PrOp2.{w} k} f => baseMap (proj k) f)
    (fun θ => baseMap_eq (proj k) θ) he.isUniversalCell (l.unop 0)).isCoCartesianCell
      |>.isCoCartesianEdge (rowsProj_app_cellEdge (proj k) l)

/-- The maps between the rows keep coCartesian edges: they are symmetric monoidal functors. -/
theorem isCoCartesianEdge_rows_map {k : Type w} [Field k] {l l' : (Fin 1 → SimplexCategory)ᵒᵖ}
    (f : l ⟶ l') (e : ((rows (PrOp2.{w} k)).obj l).obj (Opposite.op (SimplexCategory.mk 1)))
    (he : IsCoCartesianEdge ((rowsProj (proj.{w} k)).app l) e) :
    IsCoCartesianEdge ((rowsProj (proj.{w} k)).app l') (((rows (PrOp2.{w} k)).map f).app _ e) :=
  ComparisonTheorems.TCPresentation.isCoCartesianEdge_rows_map (proj k) exists_isUniversalCell f e he

end PrTensor.PrOp2
