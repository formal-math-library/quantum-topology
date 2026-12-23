import Canon.Lemmas.StringNet.CrossLoop
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.ExtendedCouponNest
import Canon.Lemmas.StringNet.ExtendedCouponRetract
import Canon.Lemmas.StringNet.ExtendedCrossSpan
import Canon.Lemmas.StringNet.ExtendedLoopRelations
import Canon.Lemmas.StringNet.ExtendedPlaquetteAlgebra

/-!
# The relations that fill the vertices of an extended surface in, and the operators `B_p`

The string-net space of an extended surface is the quotient of the string-net space of the
surface without the vertices of a cell decomposition by the relations that let a strand cross
a vertex (`StringNet.extendedCrossRelations`); at the marked point of an embedded disc the
strand crosses the strand that starts there by the half-braiding. This file proves, for a
spherical fusion category, that the operator `B_p` of a vertex `p` takes the two sides of
every such relation at `p` to the same vector, as on a closed surface
(`StringNet.plaquette_loopCoupon`), and deduces that the vectors fixed by all the operators
`B_p` form a copy of the string-net space of the extended surface.

## Main results

* `StringNet.extendedPlaquette_extendedLoopCoupon`: the operator `B_p` absorbs a loop around
  `p` joined to a strand that it crosses.
* `StringNet.extendedPlaquette_apply_extendedCrossRelation`: the operator of the vertex of a
  dart kills the relation that lets a strand cross that vertex at the dart.
* `StringNet.bijective_mkQ_extendedCrossRelations_comp_subtype`: the space of the vectors fixed
  by every operator `B_p` maps bijectively onto the quotient by the relations, the string-net
  space of the extended surface.
* `StringNet.ker_noncommProd_extendedPlaquette`: the kernel of the product of the operators
  `B_p` is the submodule of the relations.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- **On an extended surface the operator `B_p` absorbs a loop around `p` joined to a strand
that it crosses.** Let a loop coloured `A` around the vertex `p` be joined to the strand across the dart `d₀` at `p` by an
endomorphism `φ` of `Aᘁ ⊗ X`, where `X` is the colour of the strand. The operator `B_p` takes
the class of this graph and the class of the graph without the loop, in which the partial trace
of `φ` over `Aᘁ` is put on the strand, to the same vector. -/
theorem extendedPlaquette_extendedLoopCoupon (hbase : ∀ f, M.face (base f) = f) {p : V} {d₀ : D}
    (hv : M.vert d₀ = p) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) (A : C)
    (φ : (Aᘁ : C) ⊗ leg M o X d₀ ⟶ (Aᘁ : C) ⊗ leg M o X d₀) :
    extendedPlaquette k M o base Y p (extendedLoopCoupon k o base Y hv X ψ A φ) =
      extendedPlaquette k M o base Y p (extendedMk k M o base Y X fun f =>
        ψ f ≫ listMap (legAt o X d₀ (traceLeft A (leg M o X d₀) φ)) (walk M (base f))) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hC : IsFusion k C := inferInstance
  let Ψ : ∀ T : C, ((Tᘁ : C) ⊗ leg M o X d₀ ⟶ (Tᘁ : C) ⊗ leg M o X d₀) →ₗ[k]
      extendedSpace k C M o base Y := fun T =>
    { toFun := extendedLoopCoupon k o base Y hv X ψ T
      map_add' := extendedLoopCoupon_add k o base Y hv X ψ hbase T
      map_smul' := extendedLoopCoupon_smul k o base Y hv X ψ hbase T }
  have key := sum_scalarDim_smul_nestCoupon_eq k hC A (leg M o X d₀) Ψ
    (fun ι π h θ => extendedLoopCoupon_splitMono k o base Y hv X ψ ι π h θ) φ
  have hP : ∀ x : extendedSpace k C M o base Y, extendedPlaquette k M o base Y p x =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
        ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
          extendedLoops k M o base Y (loopAt p i.out) x := by
    intro x
    rw [extendedPlaquette, finsum_eq_sum_of_fintype (fun i : SimpleClass C =>
      PivotalCategoryB.scalarDim k i.out • extendedLoops k M o base Y (loopAt p i.out))]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  rw [hP, hP]
  congr 1
  have hL : ∀ i : SimpleClass C,
      extendedLoops k M o base Y (loopAt p i.out) (extendedLoopCoupon k o base Y hv X ψ A φ) =
        Ψ (A ⊗ i.out) (nestCoupon A i.out (leg M o X d₀) φ) :=
    fun i => extendedLoops_loopAt_extendedLoopCoupon k o base Y hv X ψ A i.out φ
  have hR : ∀ j : SimpleClass C,
      extendedLoops k M o base Y (loopAt p j.out) (extendedMk k M o base Y X fun f =>
        ψ f ≫ listMap (legAt o X d₀ (traceLeft A (leg M o X d₀) φ)) (walk M (base f))) =
        Ψ j.out (((j.out)ᘁ : C) ◁ traceLeft A (leg M o X d₀) φ) :=
    fun j => (extendedLoopCoupon_whiskerLeft k o base Y hv X ψ j.out _).symm
  simp only [hL, hR]
  exact key

/-- **The operator of the vertex of a dart kills the relation that lets a strand cross that
vertex at the dart**: for a loop coloured `A` around the vertex where the dart `d₀` starts,
joined to the strand across `d₀` by an endomorphism `φ`, the operator `B_p` of that vertex
takes the graph with the loop and the graph with the partial trace of `φ` on the strand to the
same vector. -/
theorem extendedPlaquette_apply_extendedCrossRelation (hbase : ∀ f, M.face (base f) = f)
    (A : C) (G : ExtendedGraph C M o base Y) (d₀ : D)
    (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
      ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀) :
    extendedPlaquette k M o base Y (M.vert d₀)
      (extendedMk k M o base Y (loopColour o (loopAt (M.vert d₀) A) G.1) (fun f =>
          discCornerDress o base (loopAt (M.vert d₀) A)
              (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _)
              G.1 f (Y f) (G.2 f) ≫
            listMap (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) (walk M (base f)) ≫
            listMap (loopConv o (loopAt (M.vert d₀) A) G.1) (walk M (base f))) -
        extendedMk k M o base Y G.1 fun f =>
          G.2 f ≫ listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base f))) = 0 := by
  have hφ : ((loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).invᘁ ▷ leg M o G.1 d₀) ≫
      ((loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).homᘁ ▷ leg M o G.1 d₀ ≫ φ ≫
        (loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).invᘁ ▷ leg M o G.1 d₀) ≫
      ((loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).homᘁ ▷ leg M o G.1 d₀) = φ := by
    rw [Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
      ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id, id_whiskerRight,
      Category.id_comp, Category.comp_id]
  have hL : extendedMk k M o base Y (loopColour o (loopAt (M.vert d₀) A) G.1) (fun f =>
        discCornerDress o base (loopAt (M.vert d₀) A)
            (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _)
            G.1 f (Y f) (G.2 f) ≫
          listMap (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) (walk M (base f)) ≫
          listMap (loopConv o (loopAt (M.vert d₀) A) G.1) (walk M (base f))) =
      extendedLoopCoupon k o base Y (rfl : M.vert d₀ = M.vert d₀) G.1 G.2 A
        ((loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).homᘁ ▷ leg M o G.1 d₀ ≫ φ ≫
          (loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).invᘁ ▷ leg M o G.1 d₀) := by
    dsimp only [extendedLoopCoupon, extendedCouponMk]
    rw [hφ]
  have ht := traceLeft_conj (loopAtIso (rfl : M.vert d₀ = M.vert d₀) A)
    ((loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).homᘁ ▷ leg M o G.1 d₀ ≫ φ ≫
      (loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).invᘁ ▷ leg M o G.1 d₀)
  rw [hφ] at ht
  rw [map_sub, hL, extendedPlaquette_extendedLoopCoupon k o base Y hbase, ← ht, sub_self]

/-- **The space of the vectors fixed by the operators `B_p` is the string-net space of the
extended surface**: for a spherical fusion category over an algebraically closed field of
characteristic zero, the quotient map from the string-net space of the extended surface
without the vertices onto the string-net space of the extended surface restricts to a
bijection from the space of the vectors fixed by every operator `B_p`. Here `base f` is a side
of the face `f` for every face `f`. -/
theorem bijective_mkQ_extendedCrossRelations_comp_subtype [CharZero k]
    (hbase : ∀ f, M.face (base f) = f) :
    Function.Bijective ((extendedCrossRelations k C M o base Y).mkQ ∘ₗ
      (⨅ p, LinearMap.ker (extendedPlaquette k (C := C) M o base Y p - 1)).subtype) := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hK := sub_extendedPlaquette_apply_mem_extendedCrossRelations k (C := C) M o base Y hbase
  rw [extendedCrossRelations_eq_span] at hK ⊢
  refine bijective_mkQ_comp_subtype (extendedPlaquette k M o base Y)
    (isIdempotentElem_extendedPlaquette k M o base Y hbase)
    (fun p q _ => commute_extendedPlaquette k M o base Y p q) _ ?_ hK
  rintro _ ⟨A, G, d₀, φ, -, rfl⟩
  exact ⟨M.vert d₀, extendedPlaquette_apply_extendedCrossRelation k o base Y hbase A G d₀ φ⟩

/-- **A vector of the string-net space of an extended surface without the vertices vanishes in
the string-net space of the extended surface exactly when the product of the operators `B_p`
kills it**: the kernel of the product of the operators `B_p` is the submodule of the relations
that fill the vertices in. Here `base f` is a side of the face `f` for every face `f`. -/
theorem ker_noncommProd_extendedPlaquette [CharZero k] [Fintype V] [DecidableEq V]
    (hbase : ∀ f, M.face (base f) = f) :
    LinearMap.ker (Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q)) =
      extendedCrossRelations k C M o base Y := by
  refine le_antisymm (fun x hx => ?_) ?_
  · have h := sub_noncommProd_apply_mem (extendedPlaquette k (C := C) M o base Y)
      (extendedCrossRelations k C M o base Y) Finset.univ
      (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q)
      (fun p _ y => sub_extendedPlaquette_apply_mem_extendedCrossRelations k M o base Y hbase p y)
      x
    rwa [LinearMap.mem_ker.1 hx, sub_zero] at h
  · rw [extendedCrossRelations_eq_span]
    refine span_le_ker_noncommProd (extendedPlaquette k (C := C) M o base Y)
      (fun p q _ => commute_extendedPlaquette k M o base Y p q) _ ?_
    rintro _ ⟨A, G, d₀, φ, -, rfl⟩
    exact ⟨M.vert d₀, extendedPlaquette_apply_extendedCrossRelation k o base Y hbase A G d₀ φ⟩

end StringNet
