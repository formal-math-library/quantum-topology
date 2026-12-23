import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.JetEmbeddingLocus
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.PairInvariance
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.Points

/-!
# The embedded product moved by jets

Let `j : Spec R × Amb b → Amb b × Amb b` be the embedded product of slice data over an open `u₀`,
let `u : U → Amb b` be open, and let `Φ : U → Spec R` and the jets `Ψ` on `U` move `u₀ ∘ Φ` to `u`.
Then `(x, v) ↦ Ψ x · j (Φ x, v)` is an open immersion of `U × Amb b` in pairs over `U`, with the
twisted pairs over the points of `U` as a product, and on it the twisted product of Satake modules
`A` and `B` is `u^* A ⊠ e_* B`, as both are invariant under jets.

## Main definitions

* `SatakeTheory.movedEmbedding`: the moved embedded product.

## Main results

* `SatakeTheory.isOpenImmersion_movedEmbedding`, `SatakeTheory.movedEmbedding_fst`,
  `SatakeTheory.range_movedEmbedding`.
* `SatakeTheory.preimage_movedEmbedding_twistedPairs`
* `SatakeTheory.nonempty_restrict_movedEmbedding_twistedProduct_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient smooth_prod

section Category

variable {C : Type*} [Category C] [HasBinaryProducts C] {U B : C}

/-- A map over the first factor with a partner inverse to it fibre by fibre is an isomorphism. -/
theorem isIso_lift_fst (s s' : U ⨯ B ⟶ B) (h : prod.lift prod.fst s ≫ s' = prod.snd)
    (h' : prod.lift prod.fst s' ≫ s = prod.snd) : IsIso (prod.lift prod.fst s) :=
  ⟨prod.lift prod.fst s', by rw [prod.comp_lift, prod.lift_fst, h, prod.lift_fst_snd],
    by rw [prod.comp_lift, prod.lift_fst, h', prod.lift_fst_snd]⟩

/-- The fibrewise part of an automorphism over the first factor, pulled back along a map to it. -/
theorem isIso_lift_map_of_isIso {U₀ : C} (Φ : U ⟶ U₀) (g : U₀ ⨯ B ⟶ U₀ ⨯ B) [IsIso g]
    (hg : g ≫ prod.fst = prod.fst) :
    IsIso (prod.lift prod.fst (prod.map Φ (𝟙 B) ≫ g ≫ prod.snd)) := by
  have key : ∀ (a b : U₀ ⨯ B ⟶ U₀ ⨯ B), a ≫ prod.fst = prod.fst → a ≫ b = 𝟙 _ →
      prod.lift prod.fst (prod.map Φ (𝟙 B) ≫ a ≫ prod.snd) ≫
        prod.map Φ (𝟙 B) ≫ b ≫ prod.snd = prod.snd := fun a b ha hab => by
    have e : prod.lift prod.fst (prod.map Φ (𝟙 B) ≫ a ≫ prod.snd) ≫ prod.map Φ (𝟙 B) =
        prod.map Φ (𝟙 B) ≫ a := by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, Category.assoc, ha, prod.map_fst]
      · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, Category.assoc]
    rw [reassoc_of% e, reassoc_of% hab, prod.map_snd, Category.comp_id]
  refine isIso_lift_fst _ (prod.map Φ (𝟙 B) ≫ inv g ≫ prod.snd) (key g (inv g) hg (by simp))
    (key (inv g) g ?_ (by simp))
  rw [IsIso.inv_comp_eq, hg]

end Category

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

section Embedding

variable {a b : ℕ} {R : Type u} [CommRing R] [Algebra k R] (D : SliceData ρ a b R)
  (u₀ : parameterSpace (k := k) R ⟶ ρ.latticeAmbient b k)
  {U : Over (Spec (CommRingCat.of k))} (u : U ⟶ ρ.latticeAmbient b k)
  (Φ : U ⟶ parameterSpace (k := k) R) (Ψ : U ⟶ baseOver k (JetAlgebra k H (2 * b)))

/-- The embedded product moved by jets. -/
def movedEmbedding : U ⨯ ρ.latticeAmbient b k ⟶ ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k :=
  prod.lift (prod.map Φ (𝟙 _) ≫ chartEmbedding D u₀) (prod.fst ≫ Ψ) ≫
    pairTranslation ρ b (fun j => ρ.jetMatrix j b) fun j => ρ.jetMatrix_rightInverse j b

variable (hmove : prod.lift (Ψ ≫ translationGraph ρ (fun j => ρ.jetMatrix j b)
  fun j => ρ.jetMatrix_rightInverse j b) (Φ ≫ u₀) ≫ graphAct ρ b b = u)

include hmove in
/-- The first lattice is that of `u`. -/
theorem movedEmbedding_fst : movedEmbedding D u₀ Φ Ψ ≫ prod.fst = prod.fst ≫ u := by
  rw [← hmove, movedEmbedding, Category.assoc, prod.lift_fst, prod.comp_lift_assoc,
    prod.comp_lift_assoc, prod.lift_snd_assoc, prod.lift_fst_assoc, Category.assoc, Category.assoc,
    chartEmbedding_fst, prod.map_fst_assoc]

/-- The second lattice is the translate of that of the embedded product. -/
theorem movedEmbedding_snd :
    movedEmbedding D u₀ Φ Ψ ≫ prod.snd =
      prod.lift ((prod.fst ≫ Ψ) ≫ translationGraph ρ (fun j => ρ.jetMatrix j b)
          fun j => ρ.jetMatrix_rightInverse j b)
        (prod.map Φ (𝟙 _) ≫ chartEmbedding D u₀ ≫ prod.snd) ≫ graphAct ρ b b := by
  rw [movedEmbedding, Category.assoc, prod.lift_snd, prod.comp_lift_assoc, prod.lift_snd_assoc,
    prod.lift_fst_assoc, Category.assoc, Category.assoc]

include hmove in
/-- The moved embedded product is an automorphism over `U` followed by `u` times the identity. -/
theorem exists_isIso_comp_eq_movedEmbedding :
    ∃ g : U ⨯ ρ.latticeAmbient b k ⟶ U ⨯ ρ.latticeAmbient b k, IsIso g ∧
      g ≫ prod.map u (𝟙 _) = movedEmbedding D u₀ Φ Ψ := by
  let B := ρ.latticeAmbient b k
  have := isIso_straighten (k := k) D
  let g₀ := (productFamilyIso (k := k) (ρ := ρ) (R := R) b).inv ≫ straighten D ≫
    (productFamilyIso b).hom
  have e₀ : chartEmbedding D u₀ = g₀ ≫ prod.map u₀ (𝟙 _) := by
    rw [chartEmbedding, Category.assoc, Category.assoc, productFamilyIso_hom, prod.lift_map,
      Category.comp_id]
  have hg₀ : g₀ ≫ prod.fst = prod.fst := by
    simp only [g₀, Category.assoc, productFamilyIso_hom, prod.lift_fst, straighten_parameter]
    rw [Iso.inv_comp_eq, productFamilyIso_hom, prod.lift_fst]
  let g₁ := prod.lift prod.fst (prod.map Φ (𝟙 B) ≫ g₀ ≫ prod.snd)
  have : IsIso g₁ := isIso_lift_map_of_isIso Φ g₀ hg₀
  let C := fun j => ρ.jetMatrix j b
  let hC : ∀ j, ∃ E, C j * E = 1 := fun j => ρ.jetMatrix_rightInverse j b
  choose E hE using id hC
  have hE' : ∀ j, E j * C j = 1 := fun j => mul_eq_one_comm.1 (hE j)
  have hEi : ∀ j, ∃ T, E j * T = 1 := fun j => ⟨C j, hE' j⟩
  let act := fun (F : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) (JetAlgebra k H (2 * b)))
      (hF : ∀ j, ∃ T, F j * T = 1) =>
    prod.lift ((prod.fst ≫ Ψ) ≫ translationGraph ρ F hF) (prod.snd : U ⨯ B ⟶ B) ≫ graphAct ρ b b
  have hcancel : ∀ {F G} (hF : ∀ j, ∃ T, F j * T = 1) (hG : ∀ j, ∃ T, G j * T = 1),
      (∀ j, F j * G j = 1) → prod.lift prod.fst (act F hF) ≫ act G hG = prod.snd :=
    fun {F G} hF hG h => by
      simp only [act]
      rw [prod.comp_lift_assoc, prod.lift_snd, ← Category.assoc, prod.lift_fst_assoc]
      exact lift_graphAct_cancel ρ b hF hG h (prod.fst ≫ Ψ) prod.snd
  let g₂ := prod.lift prod.fst (act C hC)
  have : IsIso g₂ := isIso_lift_fst _ (act E hEi) (hcancel hC hEi hE) (hcancel hEi hC hE')
  refine ⟨g₁ ≫ g₂, inferInstance, Limits.prod.hom_ext ?_ ?_⟩
  · rw [movedEmbedding_fst D u₀ u Φ Ψ hmove, Category.assoc, Category.assoc, prod.map_fst,
      prod.lift_fst_assoc, prod.lift_fst_assoc]
  · rw [movedEmbedding_snd, e₀]
    simp only [g₁, g₂, act, Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd,
      prod.comp_lift_assoc]
    erw [prod.lift_fst_assoc]

include hmove in
/-- The moved embedded product is open in pairs. -/
theorem isOpenImmersion_movedEmbedding [IsOpenImmersion u.left] :
    IsOpenImmersion (movedEmbedding D u₀ Φ Ψ).left := by
  obtain ⟨g, _, e⟩ := exists_isIso_comp_eq_movedEmbedding D u₀ u Φ Ψ hmove
  have : IsIso g.left := inferInstanceAs (IsIso ((Over.forget _).map g))
  have : IsOpenImmersion (prod.map u (𝟙 (ρ.latticeAmbient b k))).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      ((isPullback_prod_map_id_right u (ρ.latticeAmbient b k)).map (Over.forget _)).flip
      ‹IsOpenImmersion u.left›
  rw [← e, Over.comp_left]
  infer_instance

include hmove in
/-- The pairs in the moved embedded product are those with first lattice in `U`. -/
theorem range_movedEmbedding :
    Set.range (movedEmbedding D u₀ Φ Ψ).left =
      (prod.fst : ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k ⟶ _).left ⁻¹'
        Set.range u.left := by
  obtain ⟨g, _, e⟩ := exists_isIso_comp_eq_movedEmbedding D u₀ u Φ Ψ hmove
  have : IsIso g.left := inferInstanceAs (IsIso ((Over.forget _).map g))
  have h := (isPullback_prod_map_id_right u (ρ.latticeAmbient b k)).map
    (Over.forget (Spec (CommRingCat.of k)))
  rw [← e, Over.comp_left]
  refine (g.left.surjective.range_comp (prod.map u (𝟙 (ρ.latticeAmbient b k))).left).trans ?_
  change Set.range ((Over.forget (Spec (CommRingCat.of k))).map
    (prod.map u (𝟙 (ρ.latticeAmbient b k)))) = _
  rw [← h.isoPullback_hom_fst]
  exact (h.isoPullback.hom.surjective.range_comp _).trans (Scheme.Pullback.range_fst _ _)

end Embedding

section Level

variable (ρ) [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) {M N : ℕ} {R : Type u} [CommRing R] [Algebra k R]
  (D : SliceData ρ M (M + N) R)
  (u₀ : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k)
  {U : Over (Spec (CommRingCat.of k))} (u : U ⟶ ρ.latticeAmbient (M + N) k)
  (Φ : U ⟶ parameterSpace (k := k) R) (Ψ : U ⟶ baseOver k (JetAlgebra k H (2 * (M + N))))
  (hmove : prod.lift (Ψ ≫ translationGraph ρ (fun j => ρ.jetMatrix j (M + N))
    fun j => ρ.jetMatrix_rightInverse j (M + N)) (Φ ≫ u₀) ≫ graphAct ρ (M + N) (M + N) = u)
  (hq : D.jetPointHom.left ≫ (graphLattice ρ M (M + N)).left =
    Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u₀.left)
  (hlocus : loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u₀.left =
    D.jetPointHom.left '' (Spec.map (CommRingCat.ofHom
      (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
        (u₀.left ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))))

omit [ConnectedSpace (PrimeSpectrum H)] [CharZero k] in
/-- A rational jet moves the lattices of loops as an arc. -/
theorem exists_arc_translate [Algebra.Smooth k H] {L : ℕ}
    (q : baseOver k k ⟶ baseOver k (JetAlgebra k H (2 * L))) :
    ∃ η : ArcGroup k H k, ∀ g : LoopGroup k H k, ρ.IsBounded L g →
      prod.lift (q ≫ translationGraph ρ (fun j => ρ.jetMatrix j L)
          fun j => ρ.jetMatrix_rightInverse j L) (ρ.loopPoint L g) ≫ graphAct ρ L L =
        ρ.loopPoint L (ArcGroup.toLoopGroup k H k η * g) := by
  have := JetAlgebra.smooth k H (2 * L)
  have : Smooth (baseOver k (JetAlgebra k H (2 * L))).hom := (smoothSeparated_baseOver _).1
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap k (JetAlgebra k H (2 * L))))) :=
    inferInstanceAs (LocallyOfFiniteType (baseOver k (JetAlgebra k H (2 * L))).hom)
  obtain ⟨η, hη⟩ := exists_arcJetPoint_eq (closedPoint_mem_closedPoints q)
  have hid : ∀ {Y : Over (Spec (CommRingCat.of k))} (q : baseOver k k ⟶ Y),
      q.left ≫ Y.hom = 𝟙 _ := fun q => (Over.w q).trans
    ((congrArg (fun r : k →+* k => Spec.map (CommRingCat.ofHom r))
      Algebra.algebraMap_self).trans (Spec.map_id _))
  obtain rfl : q = arcJetPoint η (2 * L) := Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq (baseOver k (JetAlgebra k H (2 * L))).hom (hid q)
      (hid (arcJetPoint η (2 * L))) hη.symm)
  refine ⟨η, fun g hg => ?_⟩
  exact (congrArg (fun G => prod.lift G (ρ.loopPoint L g) ≫ graphAct ρ L L)
    (jetPoint_jetGraph η)).trans (graphPoint_loopPoint_graphAct ρ (N := 0) _ hg)

include hG P hmove hq hlocus in
/-- **Over a rational point the moved product carries `e (h Λ₀)` to `(y Λ₀, y h Λ₀)`.** -/
theorem exists_loop_movedEmbedding (p : baseOver k k ⟶ U)
    (hp : (p ≫ u).left (IsLocalRing.closedPoint k) ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})) :
    ∃ y : LoopGroup k H k, ρ.IsBounded N y ∧ p ≫ u = ρ.loopPoint (M + N) y ∧
      ∀ h : LoopGroup k H k, ρ.IsBounded M h →
        prod.lift p (ρ.loopPoint M h ≫ constantGraft D) ≫ movedEmbedding D u₀ Φ Ψ =
          prod.lift (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h)) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨η, hη⟩ := exists_arc_translate ρ (p ≫ Ψ)
  have hid : ∀ {Y : Over (Spec (CommRingCat.of k))} (q : baseOver k k ⟶ Y),
      q.left ≫ Y.hom = 𝟙 _ := fun q => (Over.w q).trans
    ((congrArg (fun r : k →+* k => Spec.map (CommRingCat.ofHom r))
      Algebra.algebraMap_self).trans (Spec.map_id _))
  -- the lattice at the point
  have hmem : (p ≫ u).left (IsLocalRing.closedPoint k) ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) ∩
        closedPoints (ρ.latticeAmbient (M + N) k).left := ⟨hp, closedPoint_mem_closedPoints _⟩
  rw [closure_boundedPoints_inter_closedPoints hG P ρ (L := M + N) (Nat.le_add_left N M)] at hmem
  obtain ⟨g, hg, hgp⟩ := hmem
  have hpu : p ≫ u = ρ.loopPoint (M + N) g :=
    Over.OverMorphism.ext (ext_of_apply_closedPoint_eq (ρ.latticeAmbient (M + N) k).hom
      (hid _) (hid _) hgp.symm)
  set g' := ArcGroup.toLoopGroup k H k η⁻¹ * g with hg'
  have hg'N : ρ.IsBounded N g' := by simpa [hg'] using hg.arc_mul_mul_arc η⁻¹ 1
  have hg'L : ρ.IsBounded (M + N) g' := hg'N.mono (Nat.le_add_left N M)
  -- before the jet it is the lattice of `g'`
  have hbase : p ≫ Φ ≫ u₀ = ρ.loopPoint (M + N) g' := by
    let C := fun j => ρ.jetMatrix j (M + N)
    let hC : ∀ j, ∃ E, C j * E = 1 := fun j => ρ.jetMatrix_rightInverse j (M + N)
    choose E hE using id hC
    have hEi : ∀ j, ∃ T, E j * T = 1 := fun j => ⟨C j, mul_eq_one_comm.1 (hE j)⟩
    let T := translationGraph ρ C hC
    have e₁ : prod.lift ((p ≫ Ψ) ≫ T) (p ≫ Φ ≫ u₀) ≫ graphAct ρ (M + N) (M + N) =
        ρ.loopPoint (M + N) g := by
      rw [← hpu, ← hmove, prod.comp_lift_assoc, ← Category.assoc p Ψ]
    have e₂ : prod.lift ((p ≫ Ψ) ≫ T) (ρ.loopPoint (M + N) g') ≫ graphAct ρ (M + N) (M + N) =
        ρ.loopPoint (M + N) g := by
      rw [hη g' hg'L, hg', map_inv, mul_inv_cancel_left]
    have c := fun v : baseOver k k ⟶ ρ.latticeAmbient (M + N) k =>
      lift_graphAct_cancel ρ (M + N) hC hEi hE (p ≫ Ψ) v
    exact ((c (p ≫ Φ ≫ u₀)).symm.trans (congrArg (fun v => prod.lift _ v ≫ _)
      (e₁.trans e₂.symm))).trans (c _)
  obtain ⟨y, hy, hyval, hval⟩ := exists_loop_chartEmbedding ρ hG P D u₀ hq hlocus (p ≫ Φ) (by
    rw [Category.assoc, hbase]
    exact subset_closure ⟨g', hg'N, rfl⟩)
  have hηy : ρ.IsBounded N (ArcGroup.toLoopGroup k H k η * y) := by
    simpa using hy.arc_mul_mul_arc η 1
  have hval₁ : p ≫ u = ρ.loopPoint (M + N) (ArcGroup.toLoopGroup k H k η * y) := by
    rw [← hmove, prod.comp_lift_assoc, ← Category.assoc p Ψ, ← Category.assoc p Φ, hyval,
      hη y (hy.mono (Nat.le_add_left N M))]
  refine ⟨_, hηy, hval₁, fun h hh => ?_⟩
  apply Limits.prod.hom_ext
  · rw [Category.assoc, movedEmbedding_fst D u₀ u Φ Ψ hmove, prod.lift_fst_assoc, prod.lift_fst,
      hval₁]
  · have hyh : ρ.IsBounded (M + N) (y * h) := Nat.add_comm N M ▸ isBounded_mul ρ hy hh
    rw [Category.assoc, movedEmbedding_snd, prod.comp_lift_assoc, prod.lift_snd]
    simp only [Category.assoc, prod.lift_fst_assoc, prod.lift_map_assoc, Category.comp_id]
    rw [reassoc_of% (hval h hh), prod.lift_snd, ← Category.assoc p Ψ, hη _ hyh, mul_assoc]

include hG P hmove hq hlocus in
/-- **Twisted pairs over a part of `U` are a product in the moved embedded product.** -/
theorem preimage_movedEmbedding_twistedPairs [IsOpenImmersion u.left]
    [LocallyOfFiniteType (U ⨯ ρ.latticeAmbient (M + N) k).hom]
    {C : Set (ρ.latticeAmbient (M + N) k).left} (hC : IsLocallyClosed C)
    (hCN : C ⊆ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))
    {D₀ : Set (ρ.latticeAmbient M k).left} (hD₀ : IsClosed D₀)
    (hD₀M : D₀ ⊆ closure (ρ.loopClosedPoint M '' {g | ρ.IsBounded M g}))
    {K : Set (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).left} (hK : IsClosed K)
    (hpts : ∀ y : LoopGroup k H k, ρ.IsBounded N y → ρ.loopClosedPoint (M + N) y ∈ C →
      ∀ x : baseOver k k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k,
        x ≫ prod.fst = ρ.loopPoint (M + N) y →
        (x.left (IsLocalRing.closedPoint k) ∈ K ↔
          ∃ h : LoopGroup k H k, ρ.IsBounded M h ∧ ρ.loopClosedPoint M h ∈ D₀ ∧
            x = prod.lift (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h)))) :
    (movedEmbedding D u₀ Φ Ψ).left ⁻¹'
        ((prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' C ∩ K) =
      (prod.fst : U ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' (u.left ⁻¹' C) ∩
        (prod.snd : U ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
          ((constantGraft D).left '' D₀) := by
  have : IsClosedImmersion (constantGraft D).left := isClosedImmersion_constantGraft D
  have := isOpenImmersion_movedEmbedding D u₀ u Φ Ψ hmove
  have : Mono (movedEmbedding D u₀ Φ Ψ) := Over.mono_of_mono_left _
  exact preimage_twistedPairs_of_values ρ hG P (movedEmbedding D u₀ Φ Ψ)
    (movedEmbedding_fst D u₀ u Φ Ψ hmove) hC hCN hD₀ hD₀M hK hpts
    (exists_loop_movedEmbedding ρ hG P D u₀ u Φ Ψ hmove hq hlocus)

variable [Algebra.Smooth k R] [Algebra.Smooth k (R ⊗[k] JetAlgebra k H (2 * M))]
  [IsOpenImmersion u₀.left] [IsOpenImmersion u.left] [Smooth U.hom]
  (hsub : Set.range D.jetPointHom.left ⊆
    Set.range ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u₀.left.opensRange).ι)
  (hclosed : IsClosedImmersion (IsOpenImmersion.lift _ D.jetPointHom.left hsub))
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
  (hA : ρ.IsSatakeModule P (M + N) A)
  (hA₀ : IsZeroOn A
    ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M k))}
  (hB : ρ.IsSatakeModule P M B)

include hG P hmove hq hlocus hclosed hA hA₀ hB in
/-- **On the moved embedded product the twisted product is an external product.** -/
theorem nonempty_restrict_movedEmbedding_twistedProduct_iso
    [IsOpenImmersion (movedEmbedding D u₀ Φ Ψ).left] :
    Nonempty ((restrictDModules (movedEmbedding D u₀ Φ Ψ)).obj
        (((twistedProduct ρ M (M + N)).obj A).obj B) ≅
      ((externalProduct U (ρ.latticeAmbient (M + N) k)).obj
        ((restrictDModules u).obj A)).obj ((pushforwardDModule (constantGraft D)).obj B)) := by
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * (M + N))
  have := ρ.smooth_latticeAmbient_jets (M + N)
  have : Smooth (parameterSpace (k := k) R).hom := (smoothSeparated_baseOver (k := k) R).1
  have : Smooth (baseOver k (JetAlgebra k H (2 * (M + N)))).hom :=
    (smoothSeparated_baseOver (k := k) _).1
  have := isOpenImmersion_chartEmbedding D u₀
  have := isIso_familySource_lift ρ (JetAlgebra k H (2 * (M + N))) (M + N)
  obtain ⟨θ⟩ := nonempty_restrict_twistedProduct_iso ρ D u₀ hG hq hsub hclosed hlocus hA.1 hA₀
    hB.1 hB.2.2
  have hTP : isQuasicoherentDModule (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k)
      (((twistedProduct ρ M (M + N)).obj A).obj B) := by
    let : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
    have := (graphPairs ρ M (M + N)).property.1
    rw [twistedProduct_obj_obj_eq]
    exact (((Q.holPush (pairVarietyHom ρ M (M + N))).obj ⟨_, holonomicComplexes_single
      (graphPairs ρ M (M + N)).obj (isHolonomicDModule_pairModule_graphLift ρ P hA hB)⟩).property.2
        (-(jetsDimension k H (2 * M) : ℤ))).isQuasicoherent
  obtain ⟨eT⟩ := nonempty_transferPullback_comp_iso_of_isInvariantAlong
    (prod.lift (prod.map Φ (𝟙 _) ≫ chartEmbedding D u₀) (prod.fst ≫ Ψ)) _ _ hTP
    (isInvariantAlong_pairTranslation_twistedProduct ρ hG P hA hB)
  let χ : U ⟶ familySource ρ (JetAlgebra k H (2 * (M + N))) (M + N) :=
    prod.lift (Φ ≫ u₀) Ψ ≫ inv (prod.lift (ρ.ambientProjection (M + N) _)
      (familyParameter ρ (JetAlgebra k H (2 * (M + N))) (M + N)))
  have hχ₁ : χ ≫ ρ.ambientAction (M + N) = u := by
    rw [← hmove, Category.assoc, show ρ.ambientAction (M + N) = ρ.familyAction (M + N)
        (fun j => ρ.jetMatrix j (M + N)) (fun j => ρ.jetMatrix_rightInverse j (M + N)) from rfl,
      inv_familySource_lift_familyAction, prod.comp_lift_assoc, prod.lift_snd_assoc, prod.lift_fst]
  have hχ₂ : χ ≫ ρ.ambientProjection (M + N) (JetAlgebra k H (2 * (M + N))) = Φ ≫ u₀ := by
    rw [Category.assoc, show inv (prod.lift (ρ.ambientProjection (M + N) _)
        (familyParameter ρ (JetAlgebra k H (2 * (M + N))) (M + N))) ≫
          ρ.ambientProjection (M + N) _ = prod.fst from
        (IsIso.inv_comp_eq _).2 (prod.lift_fst _ _).symm]
    exact prod.lift_fst _ _
  obtain ⟨eA⟩ := nonempty_transferPullback_comp_iso_of_isInvariantAlong χ _ _
    hA.1.isQuasicoherent hA.2.2
  let eu : transferPullback Φ ((restrictDModules u₀).obj A) ≅ (restrictDModules u).obj A :=
    (transferBimodule Φ).sheafTensorOnSheaves.mapIso ((sheafTensorTransferIso u₀).app A).symm ≪≫
      (transferPullbackCompIso Φ u₀).app A ≪≫ (transferPullbackCongr hχ₂.symm).app A ≪≫
      eA.symm ≪≫ (transferPullbackCongr hχ₁).app A ≪≫ (sheafTensorTransferIso u).app A
  exact ⟨((sheafTensorTransferIso (movedEmbedding D u₀ Φ Ψ)).app _).symm ≪≫ eT ≪≫
    (transferPullbackCongr (prod.lift_fst _ _)).app _ ≪≫
    ((transferPullbackCompIso (prod.map Φ (𝟙 _)) (chartEmbedding D u₀)).app _).symm ≪≫
    (transferBimodule (prod.map Φ (𝟙 _))).sheafTensorOnSheaves.mapIso
      ((sheafTensorTransferIso (chartEmbedding D u₀)).app _ ≪≫ θ) ≪≫
    (((externalProductBaseExchange (Y := ρ.latticeAmbient (M + N) k) Φ).app
      ((restrictDModules u₀).obj A)).app ((pushforwardDModule (constantGraft D)).obj B)).symm ≪≫
    ((externalProduct U (ρ.latticeAmbient (M + N) k)).mapIso eu).app _⟩

end Level

end SatakePackage.SatakeTheory

end
