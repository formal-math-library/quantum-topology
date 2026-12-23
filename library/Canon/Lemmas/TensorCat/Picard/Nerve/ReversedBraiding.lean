/-
The classifying space of the Picard 2-group for the reversed braiding.
-/
import Canon.Lemmas.SSet.OppositeRealization
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Swap
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereExt

/-!
# The nerve of the Picard 2-group for the reversed braiding

A product of two module categories is a product of them in the other order through the reversed
braiding. So the Picard 2-groups of the two braidings have opposite nerves.

* `TensorCat.picardSSetReversedIso`: the nerve for the reversed braiding is the opposite of
  `TensorCat.picardSSet C hC`.
* `TensorCat.picardSpaceReversedIso`: the two classifying spaces are homeomorphic.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory SemisimpleModuleCat OrderDual

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [inst : BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)

omit [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] in
/-- Exchanging the factors of a product twice changes nothing. -/
theorem swapComposite_swapComposite {M N P : SemisimpleModuleCat k C}
    (c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod) :
    @swapComposite k _ C (reverseBraiding C.carrier) _ _ _ (swapComposite c) = c :=
  rfl

omit [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] in
/-- Exchanging the factors of an associativity isomorphism twice changes nothing. -/
theorem swapAssocIso_swapAssocIso {M₁ M₂ M₃ M₁₂ M₂₃ X : SemisimpleModuleCat k C}
    {cP : FinBimodCat.Composite M₁.toBimod M₂.toBimod M₁₂.toBimod}
    {cX : FinBimodCat.Composite M₁₂.toBimod M₃.toBimod X.toBimod}
    {cQ : FinBimodCat.Composite M₂.toBimod M₃.toBimod M₂₃.toBimod}
    {cY : FinBimodCat.Composite M₁.toBimod M₂₃.toBimod X.toBimod}
    (a : BimodClass.AssocIso cP cX cQ cY) :
    HEq (@swapAssocIso k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _ (swapAssocIso a)) a :=
  HEq.rfl

/-- The Picard 2-group for the reversed braiding. -/
abbrev revPicardClass : BimodClass k C :=
  @picardClass k _ _ _ C (reverseBraiding C.carrier) _ (hasTrivialMugerCenter_reverseBraiding hC)

/-- A simplex of the Picard 2-group with its vertices in the opposite order, for the reversed
braiding. -/
def swapSimplex {ι : Type} [Preorder ι] (x : (picardClass k C hC).Simplex ιᵒᵈ) :
    (revPicardClass hC).Simplex ι where
  edge i j h := ⟨(x.edge (toDual j) (toDual i) h).1, (x.edge (toDual j) (toDual i) h).2.reverse hC⟩
  triangle {i j l} p q :=
    swapComposite (x.triangle (i := toDual l) (j := toDual j) (l := toDual i) q p)
  triangle_isComposite {i j l} p q := isModuleComposite_swapComposite
    (x.triangle_isComposite (i := toDual l) (j := toDual j) (l := toDual i) q p)
  tetrahedron {i j l m} p q r := swapAssocIso
    (x.tetrahedron (i := toDual m) (j := toDual l) (l := toDual j) (m := toDual i) r q p)
  exists_unit _ := (revPicardClass hC).exists_unit_of_composite _
  pentagon {i j l m n} p q r s a b c d := swap_pentagon _ _ _ _ _
    (x.pentagon (i := toDual n) (j := toDual m) (l := toDual l) (m := toDual j) (n := toDual i)
      s r q p) a b c d

/-- A simplex of the Picard 2-group for the reversed braiding with its vertices in the opposite
order. -/
def unswapSimplex {ι : Type} [Preorder ι] (x : (revPicardClass hC).Simplex ιᵒᵈ) :
    (picardClass k C hC).Simplex ι where
  edge i j h := ⟨(x.edge (toDual j) (toDual i) h).1,
    (x.edge (toDual j) (toDual i) h).2.of_reverse hC⟩
  triangle {i j l} p q := @swapComposite k _ C (reverseBraiding C.carrier) _ _ _
    (x.triangle (i := toDual l) (j := toDual j) (l := toDual i) q p)
  triangle_isComposite {i j l} p q :=
    @isModuleComposite_swapComposite k _ C (reverseBraiding C.carrier) _ _ _ _
      (x.triangle_isComposite (i := toDual l) (j := toDual j) (l := toDual i) q p)
  tetrahedron {i j l m} p q r :=
    @swapAssocIso k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _
      (x.tetrahedron (i := toDual m) (j := toDual l) (l := toDual j) (m := toDual i) r q p)
  exists_unit _ := (picardClass k C hC).exists_unit_of_composite _
  pentagon {i j l m n} p q r s a b c d :=
    @swap_pentagon k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ (x.pentagon (i := toDual n) (j := toDual m) (l := toDual l) (m := toDual j)
        (n := toDual i) s r q p) a b c d


/-- Exchanging the factors twice changes nothing. -/
theorem unswapSimplex_swapSimplex {ι : Type} [Preorder ι] (x : (picardClass k C hC).Simplex ι) :
    unswapSimplex hC (swapSimplex (ι := ιᵒᵈ) hC x) = x :=
  BimodClass.Simplex.ext_of_data (fun _ _ _ => rfl)
    (fun p q => heq_of_eq (swapComposite_swapComposite (x.triangle p q)))
    fun p q r => swapAssocIso_swapAssocIso (x.tetrahedron p q r)

/-- Exchanging the factors twice changes nothing. -/
theorem swapSimplex_unswapSimplex {ι : Type} [Preorder ι] (x : (revPicardClass hC).Simplex ι) :
    swapSimplex hC (unswapSimplex (ι := ιᵒᵈ) hC x) = x :=
  BimodClass.Simplex.ext_of_data (fun _ _ _ => rfl)
    (fun p q => heq_of_eq
      (@swapComposite_swapComposite k _ C (reverseBraiding C.carrier) _ _ _ (x.triangle p q)))
    fun p q r => @swapAssocIso_swapAssocIso k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _
      (x.tetrahedron p q r)

/-- The vertices of a simplex in the opposite order. -/
def reverseVertices (n : ℕ) : (Fin (n + 1))ᵒᵈ →o Fin (n + 1) :=
  ⟨fun i => Fin.rev (ofDual i), fun _ _ h => Fin.rev_le_rev.2 h⟩

theorem reverseVertices_comp_dual (n : ℕ) :
    (reverseVertices n).comp (reverseVertices n).dual = OrderHom.id :=
  OrderHom.ext _ _ (funext Fin.rev_rev)

theorem rev_map_comp_reverseVertices {m n : SimplexCategory} (f : m ⟶ n) :
    (SimplexCategory.rev.map f).toOrderHom.comp (reverseVertices m.len) =
      (reverseVertices n.len).comp f.toOrderHom.dual :=
  OrderHom.ext _ _ (funext fun i => congrArg (fun j => Fin.rev (f.toOrderHom j)) (Fin.rev_rev i))

/-- **For the reversed braiding the nerve of the Picard 2-group is the opposite one.** -/
def picardSSetReversedIso :
    @picardSSet k _ _ _ C (reverseBraiding C.carrier) _ (hasTrivialMugerCenter_reverseBraiding hC) ≅
      (picardSSet C hC).op :=
  Iso.symm (NatIso.ofComponents (fun n =>
    { hom := ↾fun (x : (picardClass k C hC).Simplex _) =>
        swapSimplex hC (x.pullback _ (reverseVertices n.unop.len))
      inv := ↾fun (x : (revPicardClass hC).Simplex _) =>
        unswapSimplex hC (x.pullback _ (reverseVertices n.unop.len))
      hom_inv_id := by
        ext x
        refine (unswapSimplex_swapSimplex hC (BimodClass.Simplex.pullback _ x
          ((reverseVertices n.unop.len).comp (reverseVertices n.unop.len).dual))).trans ?_
        rw [reverseVertices_comp_dual]
        rfl
      inv_hom_id := by
        ext x
        refine (swapSimplex_unswapSimplex hC (BimodClass.Simplex.pullback _ x
          ((reverseVertices n.unop.len).comp (reverseVertices n.unop.len).dual))).trans ?_
        rw [reverseVertices_comp_dual]
        rfl }) fun {n m} f => by
    ext x
    exact congrArg (fun g : (Fin (m.unop.len + 1))ᵒᵈ →o Fin (n.unop.len + 1) =>
      swapSimplex hC (BimodClass.Simplex.pullback _ x g)) (rev_map_comp_reverseVertices f.unop))

/-- **The classifying space of the Picard 2-group is the same for the reversed braiding.** -/
def picardSpaceReversedIso :
    SSet.toTop.obj (@picardSSet k _ _ _ C (reverseBraiding C.carrier) _
      (hasTrivialMugerCenter_reverseBraiding hC)) ≅ SSet.toTop.obj (picardSSet C hC) :=
  SSet.toTop.mapIso (picardSSetReversedIso hC) ≪≫ SSet.toTopOpIso.app _

end TensorCat

end
