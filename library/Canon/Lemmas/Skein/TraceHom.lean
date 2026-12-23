/-
Maps defined on the skein module at `A = -1` by the traces of the core curves of a link.
-/
import Canon.Lemmas.CharacterVariety.TraceCoordinatePoints
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.Homotopy.TraceMap
import Canon.Skein.Algebra
import Canon.Skein.UnionAlgebra

/-!
# Maps given by the traces of the core curves of a link

On the Kauffman bracket skein module at `A = -1` of a connected oriented manifold, a trace-like
function on the fundamental group defines a linear map which sends a framed link to the product
of the values on its core curves (`Skein.exists_linearMap_traceLike`).  This file draws two
consequences.

* Such a map respects disjoint union (`Skein.SkeinModule.isUnionHom_of_forall_eq_prod`), and on a
  thickened surface a linear map which respects disjoint union is a homomorphism for the stacking
  product (`Skein.SkeinAlgebra.map_mul_of_isUnionHom`).  For a representation `r` of the
  fundamental group of a connected oriented surface in `SL₂(ℂ)` this gives a homomorphism of
  algebras from the skein algebra at `A = -1` to `ℂ` which sends a framed knot to minus the trace
  of `r` on its projection, and such a homomorphism is unique
  (`Skein.SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace`).
* The products of the functions `-tr_γ` over the core curves of a link define a unique linear map
  from the skein module at `A = -1` to the ring of regular functions on the set of characters of
  the fundamental group (`Skein.SkeinModule.existsUnique_linearMap_characterCoordinateRing`).
-/

open scoped Manifold ContDiff

namespace Skein

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {A : Rˣ}
  {V : Type*} [CommRing V] [Algebra R V]

/-- **A product over the components respects disjoint union.**  Let `M` be a connected Hausdorff
manifold and `f` a function on its fundamental group with values in the commutative algebra `V`.
If the linear map `e` sends the class of every framed link to the product of the values of `f`
on elements represented by its core curves, for every family of core curves and every choice of
representing elements, then `e` sends the empty link to `1` and disjoint unions to products. -/
theorem SkeinModule.isUnionHom_of_forall_eq_prod [T2Space M] [ConnectedSpace M] (x : M)
    {e : SkeinModule o R A →ₗ[R] V} (f : FundamentalGroup M x → V)
    (h : ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
      ∀ γ : Fin k → FundamentalGroup M x,
        (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
        e (SkeinModule.mk o R A L) = ∏ i, f (γ i)) :
    SkeinModule.IsUnionHom e := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  refine ⟨?_, fun L L' L'' hd hu => ?_⟩
  · have h0 := h 0 ∅ (fun i => i.elim0) (FramedLink.hasCores_empty _) (fun i => i.elim0)
      (fun i => i.elim0)
    simpa using h0
  · obtain ⟨n, c, hc⟩ := FramedLink.exists_hasCores L
    obtain ⟨n', c', hc'⟩ := FramedLink.exists_hasCores L'
    choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x (c i)
    choose γ' hγ' using fun i => FundamentalGroup.exists_representsLoop x (c' i)
    have hγ'' : ∀ i,
        FundamentalGroup.RepresentsLoop (Fin.append γ γ' i) (Fin.append c c' i) := by
      intro i
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left, Fin.append_left]; exact hγ i
      | right j => rw [Fin.append_right, Fin.append_right]; exact hγ' j
    rw [h _ L'' _ (hc.append hc' hd hu) _ hγ'', h _ L _ hc _ hγ, h _ L' _ hc' _ hγ',
      Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- **The Bullock map exists and is unique.**  Let `M` be a connected oriented Hausdorff
manifold.  There is exactly one linear map from the Kauffman bracket skein module of `M` over
`ℂ` at `A = -1` to the ring of regular functions on the set of characters of `π₁(M, x)` which
sends the class of every framed link to the product of the functions `-tr_γ` over the elements
`γ` represented by its core curves, for every family of core curves and every choice of
representing elements. -/
theorem SkeinModule.existsUnique_linearMap_characterCoordinateRing [T2Space M]
    [ConnectedSpace M] (o : Manifold.Orientation I M) (x : M) :
    ∃! Θ : SkeinModule o ℂ (-1) →ₗ[ℂ]
        CharacterVariety.characterCoordinateRing (FundamentalGroup M x),
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          (Θ (SkeinModule.mk o ℂ (-1) L) :
              CharacterVariety.characterSet (FundamentalGroup M x) → ℂ) =
            ∏ i, -CharacterVariety.traceFunction (γ i) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  let f : FundamentalGroup M x → CharacterVariety.characterCoordinateRing (FundamentalGroup M x) :=
    fun g => ⟨CharacterVariety.traceFunction g, Algebra.subset_adjoin ⟨g, rfl⟩⟩
  obtain ⟨T, hT⟩ := exists_linearMap_traceLike o ℂ x f
    (Subtype.ext CharacterVariety.traceFunction_one_eq_two)
    (fun g h => Subtype.ext (funext fun χ => by
      obtain ⟨ρ, hρ⟩ := χ.2
      show χ.1 (g * h * g⁻¹) = χ.1 h
      rw [← hρ]
      simp only [CharacterVariety.character, map_mul, map_inv,
        Matrix.SpecialLinearGroup.coe_mul]
      rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mul]))
    (fun g h => Subtype.ext (CharacterVariety.traceFunction_mul_eq g h))
  have hval : ∀ (k : ℕ) (γ : Fin k → FundamentalGroup M x),
      ((∏ i, -f (γ i) : CharacterVariety.characterCoordinateRing (FundamentalGroup M x)) :
          CharacterVariety.characterSet (FundamentalGroup M x) → ℂ) =
        ∏ i, -CharacterVariety.traceFunction (γ i) := by
    intro k γ
    show (CharacterVariety.characterCoordinateRing (FundamentalGroup M x)).val
      (∏ i, -f (γ i)) = _
    rw [map_prod]
    rfl
  refine ⟨T, fun k L c hc γ hγ => ?_, fun T' hT' => ?_⟩
  · rw [hT k L c hc γ hγ, hval]
  · refine SkeinModule.hom_ext o ℂ (-1) fun L => Subtype.ext ?_
    obtain ⟨n, c, hc⟩ := FramedLink.exists_hasCores L
    choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x (c i)
    rw [hT' n L c hc γ hγ, hT n L c hc γ hγ, hval]

end Manifold

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {R : Type*} [CommRing R] {A : Rˣ}
  {V : Type*} [CommRing V] [Algebra R V]

/-- **Stacking is a disjoint union.**  On a thickened surface `F × ℝ` a linear map which respects
disjoint union sends the product of two skeins in the skein algebra of `F`, the class of the
first stacked above the second, to the product of their images: the stack of `L₁` above `L₂`
is the disjoint union of `L₁` stacked above the empty link and the empty link stacked above
`L₂`, which are isotopic to `L₁` and to `L₂`. -/
theorem SkeinAlgebra.map_mul_of_isUnionHom [T2Space F]
    {e : SkeinModule (thickenedOrientation o) R A →ₗ[R] V} (he : SkeinModule.IsUnionHom e)
    (a b : SkeinModule (thickenedOrientation o) R A) : e (a * b) = e a * e b := by
  have hmk : ∀ L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      e (SkeinModule.mk (thickenedOrientation o) R A L₁ *
          SkeinModule.mk (thickenedOrientation o) R A L₂) =
        e (SkeinModule.mk (thickenedOrientation o) R A L₁) *
          e (SkeinModule.mk (thickenedOrientation o) R A L₂) := by
    intro L₁ L₂
    have hd : Disjoint ((L₁.stack ∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ))
        (((∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).stack L₂ :
          FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) := by
      rw [FramedLink.coe_stack, FramedLink.coe_stack, FramedLink.coe_empty, Set.image_empty,
        Set.image_empty, Set.union_empty, Set.empty_union, Set.disjoint_left]
      rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
      exact Height.up_ne_down p.2 q.2 (congrArg Prod.snd hq).symm
    have hu : ((L₁.stack L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
        ((L₁.stack ∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) ∪
          (((∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).stack L₂ :
            FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) := by
      rw [FramedLink.coe_stack, FramedLink.coe_stack, FramedLink.coe_stack, FramedLink.coe_empty,
        Set.image_empty, Set.image_empty, Set.union_empty, Set.empty_union]
    rw [SkeinAlgebra.mk_mul_mk, he.2 _ _ _ hd hu,
      SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.stack_empty_isotopic L₁),
      SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.empty_stack_isotopic L₂)]
  refine SkeinModule.induction_on (thickenedOrientation o) R A
    (p := fun a => e (a * b) = e a * e b) a (fun L₁ => ?_)
    (fun a a' ha ha' => by rw [add_mul, map_add, map_add, ha, ha', add_mul])
    (fun r a ha => by rw [smul_mul_assoc, map_smul, map_smul, ha, smul_mul_assoc])
  refine SkeinModule.induction_on (thickenedOrientation o) R A
    (p := fun b => e (SkeinModule.mk (thickenedOrientation o) R A L₁ * b) =
      e (SkeinModule.mk (thickenedOrientation o) R A L₁) * e b) b (hmk L₁)
    (fun b b' hb hb' => by rw [mul_add, map_add, map_add, hb, hb', mul_add])
    (fun r b hb => by rw [mul_smul_comm, map_smul, map_smul, hb, mul_smul_comm])

/-- **A trace-like function defines a homomorphism of the skein algebra at `A = -1`.**  Let `F`
be a connected oriented Hausdorff surface and `f` a function on the fundamental group of the
thickened surface `F × ℝ` with values in a commutative algebra `B` such that `f 1 = 2`, `f` is
constant on conjugacy classes and `f g * f h = f (g * h) + f (g * h⁻¹)`.  There is a homomorphism
of algebras from the skein algebra of `F` at `A = -1` to `B` whose value on the class of a framed
link is the product of the values `-f` on elements represented by the core curves of the link. -/
theorem SkeinAlgebra.exists_algHom_traceLike [T2Space F] [ConnectedSpace F]
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (x : F × ℝ)
    {B : Type*} [CommRing B] [Algebra R B] (f : FundamentalGroup (F × ℝ) x → B) (h1 : f 1 = 2)
    (hconj : ∀ g h, f (g * h * g⁻¹) = f h)
    (hrel : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹)) :
    ∃ T : SkeinModule (thickenedOrientation o) R (-1) →ₐ[R] B,
      ∀ (k : ℕ) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : Fin k → C(Circle, F × ℝ)),
        L.HasCores c → ∀ γ : Fin k → FundamentalGroup (F × ℝ) x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          T (SkeinModule.mk (thickenedOrientation o) R (-1) L) = ∏ i, -f (γ i) := by
  obtain ⟨T, hT⟩ := exists_linearMap_traceLike (thickenedOrientation o) R x f h1 hconj hrel
  have hu : SkeinModule.IsUnionHom T :=
    SkeinModule.isUnionHom_of_forall_eq_prod x (fun g => -f g) hT
  exact ⟨AlgHom.ofLinearMap T (by rw [SkeinAlgebra.one_def]; exact hu.1)
    (SkeinAlgebra.map_mul_of_isUnionHom hu), hT⟩

/-- **A trace-like function on the fundamental group of a surface defines a homomorphism of its
skein algebra at `A = -1`.**  Let `F` be a connected oriented Hausdorff surface and `f` a
function on `π₁(F, x)` with values in a commutative algebra `B` such that `f 1 = 2`, `f` is
constant on conjugacy classes and `f g * f h = f (g * h) + f (g * h⁻¹)`.  There is a homomorphism
of algebras from the skein algebra of `F` at `A = -1` to `B` whose value on the class of a framed
link of the thickened surface `F × ℝ` is the product of the values `-f` on elements of
`π₁(F, x)` represented by the projections to `F` of the core curves of the link. -/
theorem SkeinAlgebra.exists_algHom_traceLike_fst [T2Space F] [ConnectedSpace F]
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (x : F)
    {B : Type*} [CommRing B] [Algebra R B] (f : FundamentalGroup F x → B) (h1 : f 1 = 2)
    (hconj : ∀ g h, f (g * h * g⁻¹) = f h)
    (hrel : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹)) :
    ∃ T : SkeinModule (thickenedOrientation o) R (-1) →ₐ[R] B,
      ∀ (k : ℕ) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : Fin k → C(Circle, F × ℝ)),
        L.HasCores c → ∀ γ : Fin k → FundamentalGroup F x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) →
          T (SkeinModule.mk (thickenedOrientation o) R (-1) L) = ∏ i, -f (γ i) := by
  have : PathConnectedSpace (F × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)
  let p : FundamentalGroup (F × ℝ) (x, 0) →* FundamentalGroup F x :=
    FundamentalGroup.map ContinuousMap.fst (x, 0)
  obtain ⟨T, hT⟩ := SkeinAlgebra.exists_algHom_traceLike o R (x, (0 : ℝ)) (fun g => f (p g))
    (by rw [map_one, h1])
    (fun g h => by rw [map_mul, map_mul, map_inv, hconj])
    (fun g h => by rw [hrel, map_mul, map_mul, map_inv])
  refine ⟨T, fun k L c hc γ hγ => ?_⟩
  choose g hg using fun i => FundamentalGroup.exists_representsLoop (x, (0 : ℝ)) (c i)
  rw [hT k L c hc g hg]
  refine Finset.prod_congr rfl fun i _ => congrArg Neg.neg ?_
  obtain ⟨u, hu⟩ := isConj_iff.1 (((hg i).map ContinuousMap.fst).isConj (hγ i))
  rw [← hu]
  exact (hconj u (p (g i))).symm

/-- **The traces of a representation define a homomorphism of the skein algebra at `A = -1`.**
Let `F` be a connected oriented Hausdorff surface and `r` a representation of `π₁(F, x)` in
`SL₂(ℂ)`.  There is a homomorphism of algebras from the skein algebra of `F` over `ℂ` at
`A = -1` to `ℂ` whose value on the class of a framed link of the thickened surface `F × ℝ` is
the product of the numbers `-tr r(γ)` over elements `γ` of `π₁(F, x)` represented by the
projections to `F` of the core curves of the link. -/
theorem SkeinAlgebra.exists_algHom_link_eq_prod_neg_trace [T2Space F] [ConnectedSpace F]
    (o : Manifold.Orientation I F) (x : F)
    (r : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ T : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] ℂ,
      ∀ (k : ℕ) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : Fin k → C(Circle, F × ℝ)),
        L.HasCores c → ∀ γ : Fin k → FundamentalGroup F x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) →
          T (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) =
            ∏ i, -Matrix.trace (r (γ i) : Matrix (Fin 2) (Fin 2) ℂ) :=
  SkeinAlgebra.exists_algHom_traceLike_fst o ℂ x
    (fun γ => Matrix.trace (r γ : Matrix (Fin 2) (Fin 2) ℂ))
    (by
      rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
      norm_num)
    (fun g h => by
      rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        one_mul])
    (fun g h => by
      rw [Matrix.SpecialLinearGroup.trace_mul_trace_fin_two, map_mul, map_mul, map_inv])

/-- **The trace homomorphism of a representation exists and is unique.**  Let `F` be a connected
oriented Hausdorff surface and `r` a representation of `π₁(F, x)` in `SL₂(ℂ)`.  There is exactly
one homomorphism of algebras from the skein algebra of `F` over `ℂ` at `A = -1` to `ℂ` which
sends the class of every framed knot `K` of the thickened surface `F × ℝ` to `-tr r(γ)`, for
every element `γ` of `π₁(F, x)` represented by the projection to `F` of the core curve of `K`.

It exists because `γ ↦ tr r(γ)` is a trace-like function on `π₁(F, x)`.  It is unique because
the skein module of the 3-manifold `F × ℝ` at `A = -1` is the skein algebra of the group
`π₁(F × ℝ, (x, 0))` (`Skein.exists_linearEquiv_groupSkeinAlgebra`), which is generated by the
classes of the elements of the group, each of them represented by a framed knot. -/
theorem SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace [T2Space F] [ConnectedSpace F]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F) (x : F)
    (r : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃! T : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] ℂ,
      ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : C(Circle, F × ℝ))
        (γ : FundamentalGroup F x), K.HasCores (fun _ : Fin 1 => c) →
        FundamentalGroup.RepresentsLoop γ (ContinuousMap.fst.comp c) →
        T (SkeinModule.mk (thickenedOrientation o) ℂ (-1) K) =
          -Matrix.trace (r γ : Matrix (Fin 2) (Fin 2) ℂ) := by
  have : PathConnectedSpace (F × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)
  obtain ⟨T, hT⟩ := SkeinAlgebra.exists_algHom_link_eq_prod_neg_trace o x r
  have hTknot : ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : C(Circle, F × ℝ))
      (γ : FundamentalGroup F x), K.HasCores (fun _ : Fin 1 => c) →
      FundamentalGroup.RepresentsLoop γ (ContinuousMap.fst.comp c) →
      T (SkeinModule.mk (thickenedOrientation o) ℂ (-1) K) =
        -Matrix.trace (r γ : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro K c γ hK hγ
    rw [hT 1 K _ hK (fun _ => γ) fun _ => hγ, Fin.prod_univ_one]
  refine ⟨T, hTknot, fun T' hT' => ?_⟩
  -- the skein module of the thickened surface is the skein algebra of its fundamental group
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  obtain ⟨e, he⟩ := exists_linearEquiv_groupSkeinAlgebra (thickenedOrientation o) hE3
    (x, (0 : ℝ))
  have hu : SkeinModule.IsUnionHom (e : SkeinModule (thickenedOrientation o) ℂ (-1) →ₗ[ℂ]
      CharacterVariety.GroupSkeinAlgebra ℂ (FundamentalGroup (F × ℝ) (x, 0))) :=
    SkeinModule.isUnionHom_of_forall_eq_prod (x, (0 : ℝ))
      (fun g => -CharacterVariety.GroupSkeinAlgebra.of ℂ g) he
  let ea : SkeinModule (thickenedOrientation o) ℂ (-1) ≃ₐ[ℂ]
      CharacterVariety.GroupSkeinAlgebra ℂ (FundamentalGroup (F × ℝ) (x, 0)) :=
    AlgEquiv.ofLinearEquiv e (by rw [SkeinAlgebra.one_def]; exact hu.1)
      (SkeinAlgebra.map_mul_of_isUnionHom hu)
  -- the value of a homomorphism with the property of the statement on the class of `g`
  have key : ∀ T₁ : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] ℂ,
      (∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : C(Circle, F × ℝ))
        (γ : FundamentalGroup F x), K.HasCores (fun _ : Fin 1 => c) →
        FundamentalGroup.RepresentsLoop γ (ContinuousMap.fst.comp c) →
        T₁ (SkeinModule.mk (thickenedOrientation o) ℂ (-1) K) =
          -Matrix.trace (r γ : Matrix (Fin 2) (Fin 2) ℂ)) →
      ∀ g, T₁ (ea.symm (CharacterVariety.GroupSkeinAlgebra.of ℂ g)) =
        Matrix.trace (r (FundamentalGroup.map ContinuousMap.fst (x, (0 : ℝ)) g) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
    intro T₁ hT₁ g
    obtain ⟨K, c, hK, hc⟩ := Homotopy.exists_hasCores_representsLoop (I := I.prod 𝓘(ℝ, ℝ))
      hE3 (x, (0 : ℝ)) (fun _ : Fin 1 => g)
    have h1 : ea (SkeinModule.mk (thickenedOrientation o) ℂ (-1) K) =
        -CharacterVariety.GroupSkeinAlgebra.of ℂ g := by
      show e (SkeinModule.mk (thickenedOrientation o) ℂ (-1) K) = _
      rw [he 1 K c hK (fun _ => g) hc, Fin.prod_univ_one]
    have h2 : ea.symm (CharacterVariety.GroupSkeinAlgebra.of ℂ g) =
        -SkeinModule.mk (thickenedOrientation o) ℂ (-1) K := by
      rw [← ea.symm_apply_apply (-SkeinModule.mk (thickenedOrientation o) ℂ (-1) K), map_neg,
        h1, neg_neg]
    have hfun : c = fun _ : Fin 1 => c 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [hfun] at hK
    rw [h2, map_neg, hT₁ K (c 0) _ hK ((hc 0).map ContinuousMap.fst), neg_neg]
  have hcomp : (T' : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] ℂ).comp
      (ea.symm : CharacterVariety.GroupSkeinAlgebra ℂ (FundamentalGroup (F × ℝ) (x, 0)) →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ (-1)) = T.comp ea.symm :=
    CharacterVariety.GroupSkeinAlgebra.algHom_ext fun g =>
      (key T' hT' g).trans (key T hTknot g).symm
  ext a
  have h := DFunLike.congr_fun hcomp (ea a)
  simpa using h

end Surface

end Skein
