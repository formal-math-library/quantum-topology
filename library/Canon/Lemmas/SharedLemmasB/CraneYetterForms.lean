/-
The two sums over a triangulation for the invariant of Crane, Yetter and Kauffman agree.
-/
import Canon.HandleCalculus.CraneYetterInvariant
import Canon.Lemmas.SharedLemmasB.Dumbbells
import Canon.Lemmas.CraneYetter.StateObjects
import Canon.Lemmas.CraneYetter.Unit
import Canon.Lemmas.LatticeConjectures.CraneYetter.BasisChange
import Canon.Lemmas.LatticeConjectures.CraneYetter.TopFaces

/-!
# The two state sums of a triangulated 4-manifold

The invariant of Crane, Yetter and Kauffman of a triangulated 4-manifold is computed by two sums.
In one of them a state labels the triangles and gives every tetrahedron a vector of a basis of its
fusion space; in the other one a colouring labels the triangles and the tetrahedra and gives every
tetrahedron two basis vectors.  Every tetrahedron of a closed manifold lies on two 4-simplices; its
morphism stands in the network of one and the morphism in the other direction in that of the other.
So the sum over its label and basis vectors is the contraction of a bilinear form along the
dumbbells, which is that along a basis and its dual vectors, and the two sums are equal.

* `SharedLemmasB.craneYetterSum_eq`: the sums of an oriented triangulation are equal.
* `SharedLemmasB.isInvariantValue_iff_isStateSum`: the two relations between a triangulation of a
  closed 4-manifold and a scalar are the same.
* `SharedLemmasB.isCraneYetterInvariant_iff`: the normalised invariant of a closed 4-manifold, from
  the sum over the states.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex CraneYetter
open CraneYetter.IsInvariantValue

universe w v u

namespace SharedLemmasB

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

section Sums

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {I : Type*}

/-- A 4-simplex is positive for the signs `oT`. -/
abbrev IsPositiveSimplex (oT : T.Orientation 4)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) : Prop :=
  ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1

variable (k) in
/-- The product of the symbols of the 4-simplices for arbitrary morphisms on the tetrahedra. -/
noncomputable def symbolProduct (θ : 𝟭 C ≅ 𝟭 C) (S : I → C) (oT : T.Orientation 4)
    (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    (a : ∀ τ, FusionSpace S l τ × CoFusionSpace S l τ) : k :=
  ∏ᶠ ξ, symbolHom k θ S l ξ (IsPositiveSimplex oT ξ) (fun τ => (a τ).1) fun τ => (a τ).2

open Classical in
/-- The product of the symbols is bilinear in the two morphisms on a tetrahedron that lies on two
4-simplices. -/
theorem exists_symbolProduct_update {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ) (S : I → C)
    (oT : T.Orientation 4) (h2 : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (h1 : ∀ t : T.Simplex 3, ∃ s : T.Simplex 4, t.1 ⊆ s.1)
    (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    (τ₀ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (a : ∀ τ, FusionSpace S l τ × CoFusionSpace S l τ) :
    ∃ β : FusionSpace S l τ₀ →ₗ[k] CoFusionSpace S l τ₀ →ₗ[k] k, ∀ x,
      symbolProduct k θ S oT l (Function.update a τ₀ x) = β x.1 x.2 := by
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  rcases forall_not_isFaceOf_or_exists_isBasisFace_isDualFace oT h2 τ₀ with
    hnone | ⟨ξ₁, ξ₂, hne, hb, hd, hothers⟩
  · obtain ⟨t, rfl⟩ := ordTetrahedronEquiv.surjective τ₀
    obtain ⟨s, hs⟩ := h1 t
    exact absurd ((isFaceOf_ordFourSimplexEquiv_iff t s).2
      (LatticeConjectures.exists_face_eq_of_subset hs)) (hnone _)
  · obtain ⟨L₁, hL₁⟩ := exists_linearMap_symbolHom_update_of_isBasisFace hF.unit_end hθ.2 S l ξ₁ _
      hb (fun τ => (a τ).1) fun τ => (a τ).2
    obtain ⟨L₂, hL₂⟩ := exists_linearMap_symbolHom_update_of_isDualFace hF.unit_end hθ.2 S l ξ₂ _
      hd (fun τ => (a τ).1) fun τ => (a τ).2
    have := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex
    refine ⟨L₁.smulRight ((∏ ξ ∈ (Finset.univ.erase ξ₁).erase ξ₂, symbolHom k θ S l ξ
      (IsPositiveSimplex oT ξ) (fun τ => (a τ).1) fun τ => (a τ).2) • L₂), fun x => ?_⟩
    have hx : ∀ ξ, symbolHom k θ S l ξ (IsPositiveSimplex oT ξ)
        (fun τ => (Function.update a τ₀ x τ).1) (fun τ => (Function.update a τ₀ x τ).2) =
        symbolHom k θ S l ξ (IsPositiveSimplex oT ξ)
          (Function.update (fun τ => (a τ).1) τ₀ x.1)
          (Function.update (fun τ => (a τ).2) τ₀ x.2) := fun ξ =>
      congrArg₂ (symbolHom k θ S l ξ (IsPositiveSimplex oT ξ))
        (funext (Function.apply_update (fun _ => Prod.fst) a τ₀ x))
        (funext (Function.apply_update (fun _ => Prod.snd) a τ₀ x))
    unfold symbolProduct
    simp only [hx]
    rw [finprod_eq_prod_of_fintype, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ξ₁),
      ← Finset.mul_prod_erase (Finset.univ.erase ξ₁) _
        (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ ξ₂⟩), hL₁, hL₂, mul_left_comm,
      Finset.prod_congr rfl fun ξ hξ => symbolHom_update_of_not_isFaceOf θ S l ξ _
        (hothers ξ (Finset.mem_erase.1 (Finset.mem_erase.1 hξ).2).1 (Finset.mem_erase.1 hξ).1)
        _ _ x.1 x.2]
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- The colourings of a triangulation: labels of the triangles, and a label and two basis vectors
for every tetrahedron. -/
def colouringEquiv {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {I : Type*}
    {ι : I → I → I → Type*} :
    (Σ l : K.OrdTriangle → I, ∀ τ : K.OrdTetrahedron,
      Σ j, ι (l τ.face0) (l τ.face2) j × ι (l τ.face1) (l τ.face3) j) ≃ Colouring K I ι where
  toFun s := ⟨s.1, fun τ => (s.2 τ).1, fun τ => (s.2 τ).2.1, fun τ => (s.2 τ).2.2⟩
  invFun c := ⟨c.1, fun τ => ⟨c.2.1 τ, c.2.2.1 τ, c.2.2.2 τ⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The product of the 15j symbols of a colouring is that of the symbols on its dumbbells. -/
theorem finprod_fifteenJ_colouringEquiv [IsSemisimple C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (S : I → C) {ι : I → I → I → Type*} (B : ∀ a b c, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
    (oT : T.Orientation 4) (s : Σ l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I,
      ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        Σ j, ι (l τ.face0) (l τ.face2) j × ι (l τ.face1) (l τ.face3) j) :
    ∏ᶠ ξ, fifteenJ k θ S B oT (colouringEquiv s) ξ =
      symbolProduct k θ S oT s.1 fun τ => (dumbbell S B (s.2 τ), dumbbellBack S B (s.2 τ)) := by
  have h : ∀ τ, fifteenJ.outward k S B (colouringEquiv s) τ = (dumbbellBack S B (s.2 τ))ᘁ :=
    fun τ => by
      simp only [fifteenJ.outward, dumbbellBack, comp_rightAdjointMate, Category.assoc]
      rfl
  refine finprod_congr fun ξ => ?_
  rw [fifteenJ_eq_symbol S B hθ]
  unfold fifteenJ.symbol symbolHom
  simp only [h]
  rfl

variable {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ) {S : SimpleClass C → C}
  (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
  (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
  {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
  (B : ∀ a b c, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {κ : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → SimpleClass C) →
    T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
  (B' : ∀ l τ, Module.Basis (κ l τ) k (FusionSpace S l τ)) (oT : T.Orientation 4)
  (h2 : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
  (h1 : ∀ t : T.Simplex 3, ∃ s : T.Simplex 4, t.1 ⊆ s.1)

include hθ hS hend h2 h1

open Classical in
/-- For given labels of the triangles, the sum over the labels and basis vectors of the tetrahedra
is the sum over the bases of their fusion spaces. -/
theorem sum_symbolProduct_eq [Fintype (SimpleClass C)] [∀ a b c, Fintype (ι a b c)]
    [∀ l τ, Fintype (κ l τ)] [Fintype T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron]
    (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → SimpleClass C) :
    ∑ b : ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        Σ j, ι (l τ.face0) (l τ.face2) j × ι (l τ.face1) (l τ.face3) j,
        (∏ τ, (ribbonScalarDim k θ (S (b τ).1))⁻¹) *
          symbolProduct k θ S oT l (fun τ => (dumbbell S B (b τ), dumbbellBack S B (b τ))) =
      ∑ b : ∀ τ, κ l τ, symbolProduct k θ S oT l (fun τ =>
        (B' l τ (b τ), dualVector k θ (B' l τ) (b τ))) := by
  have h := LatticeConjectures.sum_prod_mul_exchange
    (A := fun τ => FusionSpace S l τ × CoFusionSpace S l τ)
    (fun τ i => (B' l τ i, dualVector k θ (B' l τ) i))
    (fun τ (n : Σ j, ι (l τ.face0) (l τ.face2) j × ι (l τ.face1) (l τ.face3) j) =>
      (dumbbell S B n, dumbbellBack S B n)) (fun _ _ => (1 : k))
    (fun _ n => (ribbonScalarDim k θ (S n.1))⁻¹) (symbolProduct k θ S oT l) fun τ a => by
      obtain ⟨β, hβ⟩ := exists_symbolProduct_update hθ S oT h2 h1 l τ a
      simp only [one_mul, hβ]
      exact sum_dumbbell_eq hθ hS hend B (B' l τ) β
  simpa using h

/-- **The two sums are equal.** The state sum of Crane, Kauffman and Yetter of an oriented
triangulation in which every tetrahedron lies on one or two 4-simplices is the sum over its states,
for any bases. -/
theorem craneYetterSum_eq :
    IsStateSum.stateSum k θ S B oT = IsInvariantValue.stateSum k θ S B' oT := by
  classical
  have hF : IsFusion k C := hθ.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hfin := fun X Y : C => hF.finite_hom X Y
  have : ∀ a b c, Fintype (ι a b c) := fun a b c => by
    have := Module.Finite.finite_basis (B a b c)
    exact Fintype.ofFinite _
  have : ∀ l τ, Fintype (κ l τ) := fun l τ => by
    have := Module.Finite.finite_basis (B' l τ)
    exact Fintype.ofFinite _
  have := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  have := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  have hv : Set.ncard {v : Fin T.numVertices | ({v} : Finset _) ∈ T.complex.faces} =
      T.numVertices := by
    rw [show {v : Fin T.numVertices | ({v} : Finset _) ∈ T.complex.faces} = Set.univ from
      Set.eq_univ_of_forall T.singleton_mem, Set.ncard_univ, Nat.card_fin]
  unfold IsStateSum.stateSum IsInvariantValue.stateSum
  rw [hv, ← finsum_comp_equiv colouringEquiv]
  generalize (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ^ ((T.numVertices : ℤ) -
    (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) = D
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma, finsum_eq_sum_of_fintype, Fintype.sum_sigma,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := sum_symbolProduct_eq hθ hS hend B B' oT h2 h1 l
  calc _ = ∑ b : ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        Σ j, ι (l τ.face0) (l τ.face2) j × ι (l τ.face1) (l τ.face3) j,
        D * (∏ᶠ f, ribbonScalarDim k θ (S (l f))) * ((∏ τ, (ribbonScalarDim k θ (S (b τ).1))⁻¹) *
          symbolProduct k θ S oT l (fun τ => (dumbbell S B (b τ), dumbbellBack S B (b τ)))) :=
        Finset.sum_congr rfl fun b _ => by
          rw [finprod_fifteenJ_colouringEquiv hθ.2 S B oT ⟨l, b⟩, mul_assoc,
            ← finprod_eq_prod_of_fintype]
          rfl
    _ = _ := by
        rw [← Finset.mul_sum, h, mul_assoc, Finset.mul_sum]
        rfl

end Sums

section Manifold

open scoped Manifold

variable {θ : 𝟭 C ≅ 𝟭 C} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] {o : Manifold.Orientation I M}

/-- **The two state sums.** A scalar is the value of the sum over the states of a triangulated
closed 4-manifold exactly when it is its state sum in the form of Crane, Kauffman and Yetter. -/
theorem isInvariantValue_iff_isStateSum {T : TriangulationB M} {z : k} :
    IsInvariantValue k θ M o T z ↔ IsStateSum k θ M o T z := by
  classical
  have hsum : ∀ (hθ : IsPremodular k θ) {S : SimpleClass C → C}
      (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
      (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
      (B : ∀ a b c, Module.Basis (Fin (Module.finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c))
      {κ : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → SimpleClass C) →
        T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type}
      (B' : ∀ l τ, Module.Basis (κ l τ) k (FusionSpace S l τ)) {oT : T.Orientation 4}
      (hfc : Manifold.IsFundamentalCycle o oT.singularChain),
      IsStateSum.stateSum k θ S B oT = IsInvariantValue.stateSum k θ S B' oT :=
    fun hθ S hS hend B κ B' oT hfc => by
      have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hfc.1]; norm_num)
      have : T2Space M := T.toHomeomorph.t2Space
      exact craneYetterSum_eq hθ hS hend B B' oT (fun t => oT.natCard_cofaces_le_two hfc t)
        fun t => LatticeConjectures.exists_top_superset (I := I) T hfc.1 t
  constructor
  · rintro ⟨S, B, oT, hθ, hS, hend, hN, hfc, rfl⟩
    have hF : IsFusion k C := hθ.1
    have h1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
    let S' : SimpleClass C → C := Function.update S (SimpleClass.mk (𝟙_ C)) (𝟙_ C)
    have hu : S' (SimpleClass.mk (𝟙_ C)) = 𝟙_ C := Function.update_self _ _ _
    have hS' : ∀ a, ∃ _ : Simple (S' a), SimpleClass.mk (S' a) = a := fun a => by
      rcases eq_or_ne a (SimpleClass.mk (𝟙_ C)) with rfl | h
      · rw [hu]
        exact ⟨h1, rfl⟩
      · rw [show S' a = S a from Function.update_of_ne h _ _]
        exact hS a
    have hφ : ∀ a, Nonempty (S a ≅ S' a) := fun a => by
      obtain ⟨hs, ha⟩ := hS a
      obtain ⟨hs', ha'⟩ := hS' a
      exact (SimpleClass.mk_eq_mk_iff (S a) (S' a)).1 (ha.trans ha'.symm)
    let φ : ∀ a, S a ≅ S' a := fun a => (hφ a).some
    have hend' : ∀ a, Module.finrank k (S' a ⟶ S' a) = 1 := fun a => by
      rw [← (Linear.homCongr k (φ a) (φ a)).finrank_eq]
      exact hend a
    have hfin := fun X Y : C => hF.finite_hom X Y
    refine ⟨S', fun a b c => Module.finBasis k _, oT, hθ, hS', ⟨_, hu⟩, hend',
      ribbonScalarDim_simple_ne_zero hS' hend' hθ, ?_, hfc, ?_⟩
    · simpa only [ribbonScalarDim_eq_of_iso k θ (φ _)] using hN
    · rw [hsum hθ hS' hend' _ (fun l τ => (B l τ).map (Linear.homCongr k
        (φ (l τ.face3) ⊗ᵢ φ (l τ.face1)) (φ (l τ.face2) ⊗ᵢ φ (l τ.face0)))) hfc]
      exact (stateSum_eq_of_iso hθ.2 S S' φ B _ (fun _ _ => Equiv.refl _) (fun l τ i => by
        rw [Equiv.refl_apply, Module.Basis.map_apply, Linear.homCongr_apply, Category.assoc])
        oT).symm
  · rintro ⟨S, B, oT, hθ, hS, -, hend, -, hN, hfc, rfl⟩
    have hfin := fun X Y : C => hθ.1.finite_hom X Y
    exact ⟨S, fun l τ => Module.finBasis k _, oT, hθ, hS, hend, hN, hfc, hsum hθ hS hend B _ hfc⟩

/-- The normalised Crane–Yetter invariant of a closed 4-manifold is the value of the sum over the
states of a triangulation times a power of the dimension of the category. -/
theorem isCraneYetterInvariant_iff {z : k} :
    HandleCalculus.IsCraneYetterInvariant k θ M o z ↔
      ∃ (T : TriangulationB M) (s : k), T.IsOfClass I 1 ∧ IsInvariantValue k θ M o T s ∧
        z = s * premodularDim k θ ^ (1 - AlgebraicTopology.eulerCharacteristic M) := by
  simp only [isInvariantValue_iff_isStateSum]
  rfl

end Manifold

end SharedLemmasB
