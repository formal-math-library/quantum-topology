import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FlagLocusProduct

/-!
# Sums of semi-infinite closures miss the flag closures of other cocharacters

At a closed point of the closure of the semi-infinite orbit of `l` the subspaces meet the slot
flags in at most the dimensions of a cocharacter of degree below that of `l`, or of `l` itself. A
rowwise change of slots meets a flag in the sum of the intersections with it, so the sums of
points of the closures of `l` and `m` miss the flag closure of any other cocharacter `w` of at
least the degree of `l + m`.

## Main results

* `LanglandsSatake.exists_flagDim_bound_of_mem_semiInfiniteClosure`
* `LanglandsSatake.IsRowwise.map_prod_inf_slotFlag_le`
* `LanglandsSatake.familySumAmbient_fst_notMem_flagClosure`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement Module
  LanglandsStatement.MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation Topology
  Grassmannian

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ρ : MatrixRealisation k H}
  (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {a b c : ℕ}

/-- **A rowwise change of slots meets a flag in the sum of the intersections with it.** -/
theorem IsRowwise.map_prod_inf_slotFlag_le {i : Fin ρ.count}
    {C : Matrix (ρ.Slots i a ⊕ ρ.Slots i c) (ρ.Slots i b) k} (hC : IsRowwise C)
    (hinj : Function.Injective C.vecMulLinear) (R : Fin (ρ.size i) → Prop)
    (V₁ : Submodule k (ρ.Slots i a → k)) (V₂ : Submodule k (ρ.Slots i c → k)) :
    (V₁.prod V₂).map
        (C.vecMulLinear ∘ₗ (LinearEquiv.sumArrowLequivProdArrow _ _ k k).symm.toLinearMap) ⊓
        slotFlag F b i R ≤
      ((V₁ ⊓ slotFlag F a i R).prod (V₂ ⊓ slotFlag F c i R)).map
        (C.vecMulLinear ∘ₗ (LinearEquiv.sumArrowLequivProdArrow _ _ k k).symm.toLinearMap) := by
  classical
  rintro _ ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hxy⟩
  let x' := x ᵥ* LanglandsStatement.slotShift a (F i).inv 0
  let y' := y ᵥ* LanglandsStatement.slotShift c (F i).inv 0
  have hxy' : ∀ q : ρ.Slots i b, ¬ R q.down.1 → (Sum.elim x' y' ᵥ* C) q = 0 := fun q hq => by
    have h : (Sum.elim x y ᵥ* C ᵥ* LanglandsStatement.slotShift b (F i).inv 0) q = 0 := hxy q hq
    rwa [hC.vecMul_slotShift] at h
  let x'' : ρ.Slots i a → k := fun p => if R p.down.1 then 0 else x' p
  let y'' : ρ.Slots i c → k := fun p => if R p.down.1 then 0 else y' p
  have h0 : Sum.elim x'' y'' ᵥ* C = 0 := by
    funext q
    by_cases hq : R q.down.1
    · exact hC.vecMul_eq_zero (Q := fun t => ¬ R t) (fun p hp => if_pos (not_not.1 hp))
        (fun p hp => if_pos (not_not.1 hp)) (not_not.2 hq)
    · obtain ⟨W, hW⟩ := hC.exists_vecMul_apply
      refine Eq.trans ?_ (hxy' q hq)
      rw [hW, hW]
      simp only [x'', y'', if_neg hq]
  have hz : Sum.elim x'' y'' = 0 := hinj (h0.trans (map_zero C.vecMulLinear).symm)
  refine ⟨(x, y), ⟨⟨hx, fun p hp => ?_⟩, hy, fun p hp => ?_⟩, rfl⟩
  · exact (if_neg hp).symm.trans (congrFun hz (Sum.inl p))
  · exact (if_neg hp).symm.trans (congrFun hz (Sum.inr p))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

include hG in
/-- **At a point of the closure of a semi-infinite orbit** the subspaces meet the slot flags in at
most the dimensions of a cocharacter of lower degree, or of the cocharacter of the orbit. -/
theorem exists_flagDim_bound_of_mem_semiInfiniteClosure {l : X →+ ℤ}
    {z : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient a k).left}
    (hz : z ≫ (ρ.latticeAmbient a k).hom = 𝟙 _) {V : ∀ i, Submodule k (ρ.Slots i a → k)}
    (hV : ∀ i, IsPointOf (z ≫ ρ.ambientFactor a k i) (Grassmannian.orth (V i)))
    (hl : z.base (IsLocalRing.closedPoint k) ∈ ρ.semiInfiniteClosure P a l) :
    ∃ e : X →+ ℤ, (e = l ∨ e P.twoRho < l P.twoRho) ∧ ∀ i,
      (finrank k (V i) : ℤ) = flagDim F a e i (fun _ => True) ∧
        ∀ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) → ∀ r : ℤ,
          (finrank k ↥(V i ⊓ slotFlag F a i fun t => γ ((F i).weight t) ≤ r) : ℤ) ≤
            flagDim F a e i (fun t => γ ((F i).weight t) ≤ r) := by
  classical
  have := ρ.smooth_latticeAmbient a k
  obtain ⟨e, he, hxe⟩ :=
    Set.mem_iUnion₂.1 ((ρ.semiInfiniteClosure_eq_iUnion_cells hG P l).subset hl)
  obtain ⟨g, ⟨hg, u, hu, hgu⟩, hgx⟩ := (ρ.semiInfiniteCell_inter_closedPoints hG P e).subset
    ⟨hxe, (pointEquivClosedPoint (ρ.latticeAmbient a k).hom ⟨z, hz⟩).2⟩
  have hb : ρ.IsBounded a (u * P.loopPoint e) := ρ.isBounded_of_class_eq hG P hgu.symm hg
  have hgb := (ρ.loopClosedPoint_eq_iff_class hG P hg hb).2 hgu.symm
  have hz' : (ρ.loopPoint a (u * P.loopPoint e)).left ≫ (ρ.latticeAmbient a k).hom = 𝟙 _ :=
    (Over.w (ρ.loopPoint a _)).trans (Spec.map_id _)
  have hzz : z = (ρ.loopPoint a (u * P.loopPoint e)).left :=
    congrArg Subtype.val ((pointEquivClosedPoint (ρ.latticeAmbient a k).hom).injective
      (a₁ := ⟨z, hz⟩) (a₂ := ⟨_, hz'⟩) (Subtype.ext (hgx.symm.trans hgb)))
  have hVw : ∀ i, V i = ρ.window a (u * P.loopPoint e) i := fun i => by
    have hW : IsPointOf (z ≫ ρ.ambientFactor a k i)
        (Grassmannian.orth (ρ.window a (u * P.loopPoint e) i)) := by
      rw [hzz, loopPoint_left_factor]
      exact isPointOf_subspacePoint _ _
    rw [← orth_orth (V i), (hV i).submodule_unique hW, orth_orth]
  refine ⟨e, ?_, fun i => ?_⟩
  · obtain ⟨n, hn, hn'⟩ := P.exists_twoRho_eq_two_mul hG he
    rw [AddMonoidHom.sub_apply] at hn
    by_cases h : n = 0
    · exact Or.inl (sub_eq_zero.1 (hn' h)).symm
    · exact Or.inr (by omega)
  obtain ⟨γ₀, -, hγ₀, -⟩ := exists_regular_weightForm hG F
  have hraise := fun j => (F j).isRaising_pointMatrix hG (ρ.isComatrix j) hγ₀ hu
  have hbd := isBounded_loopPoint_of_isRaising F hraise hb
  obtain ⟨M, h1, h0, -, hspan⟩ := exists_cellMatrix F hraise hb i
  have hinv : (V i).map (LanglandsStatement.slotShift a (F i).inv 0).vecMulLinear =
      Submodule.span k (Set.range M) := by
    rw [hVw i, ← hspan, window_eq_map_frameWindow F a _ i, ← Submodule.map_comp]
    refine (congrArg (Submodule.map · _)
      (LinearMap.ext fun v => ?_)).trans (Submodule.map_id _)
    change Matrix.vecMul (Matrix.vecMul v (LanglandsStatement.slotShift a (F i).basis 0))
      (LanglandsStatement.slotShift a (F i).inv 0) = v
    rw [Matrix.vecMul_vecMul, slotShift_mul_slotShift, (F i).inv_mul, slotShift_one,
      Matrix.vecMul_one]
  refine ⟨?_, fun γ _ r => ?_⟩
  · have hV' := finrank_inf_slotFlag F i (V i) fun _ => True
    rw [show slotFlag F a i (fun _ => True) = ⊤ from eq_top_iff.2 fun v _ q hq => (hq trivial).elim,
      show (supportedOn (k := k) fun p : ρ.Slots i a => (fun _ => True) p.down.1) = ⊤ from
        eq_top_iff.2 fun v _ q hq => (hq trivial).elim, hinv, inf_top_eq, inf_top_eq] at hV'
    rw [hV', finrank_span_eq_flagDim F (weight_bounds F _ hbd i) h1 h0]
  rw [finrank_inf_slotFlag, hinv]
  exact finrank_inf_supportedOn_le_flagDim (N := a) (c := e) (i := i) F
    (weight_bounds F e hbd i) (M := M) h1 h0 (fun t => γ ((F i).weight t) ≤ r)

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  (C : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) R)
  (hC : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) R, C j * D = 1)

include hG in
/-- **Families of direct sums of points of two semi-infinite closures miss the flag closures of
the other cocharacters of at least the degree of the sum.** -/
theorem familySumAmbient_fst_notMem_flagClosure (hab : a + c = b) (hrow : ∀ j, IsRowwise (C j))
    {l m w : X →+ ℤ} (hne : l + m ≠ w) (hdeg : (l + m) P.twoRho ≤ w P.twoRho)
    (y : ((ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R).left)
    (h₁ : (prod.fst ≫ prod.fst : _ ⟶ ρ.latticeAmbient a k).left.base y ∈
      ρ.semiInfiniteClosure P a l)
    (h₂ : (prod.fst ≫ prod.snd : _ ⟶ ρ.latticeAmbient c k).left.base y ∈
      ρ.semiInfiniteClosure P c m) :
    (familySumAmbient ρ C hC ≫ prod.fst).left.base y ∉ flagClosure F b w := by
  classical
  intro h₃
  let T := (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R
  have : LocallyOfFiniteType T.hom := by
    have h := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k))
      @LocallyOfFiniteType
    refine ObjectProperty.prop_prod (MorphismProperty.overObj @LocallyOfFiniteType) _ _
      (ObjectProperty.prop_prod (MorphismProperty.overObj @LocallyOfFiniteType) _ _ ?_ ?_) ?_
    · have := ρ.smooth_latticeAmbient a k
      exact inferInstanceAs (LocallyOfFiniteType (ρ.latticeAmbient a k).hom)
    · have := ρ.smooth_latticeAmbient c k
      exact inferInstanceAs (LocallyOfFiniteType (ρ.latticeAmbient c k).hom)
    · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
        (RingHom.finiteType_algebraMap.2 ‹_›)
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  obtain ⟨x, ⟨⟨hx₁, hx₂⟩, hx₃⟩, hx⟩ := nonempty_inter_closedPoints
    (Z := ((prod.fst ≫ prod.fst : T ⟶ ρ.latticeAmbient a k).left.base ⁻¹'
        ρ.semiInfiniteClosure P a l ∩
      (prod.fst ≫ prod.snd : T ⟶ ρ.latticeAmbient c k).left.base ⁻¹'
        ρ.semiInfiniteClosure P c m) ∩
      (familySumAmbient ρ C hC ≫ prod.fst).left.base ⁻¹' flagClosure F b w) ⟨y, ⟨h₁, h₂⟩, h₃⟩
    ((((ρ.isClosed_semiInfiniteClosure P a l).preimage (Scheme.Hom.continuous _)).inter
      ((ρ.isClosed_semiInfiniteClosure P c m).preimage (Scheme.Hom.continuous _))).inter
      ((isClosed_flagClosure F hG w).preimage (Scheme.Hom.continuous _))).isLocallyClosed
  let z := pointOfClosedPoint T.hom x hx
  have hz : z ≫ T.hom = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have hzx : z.base (IsLocalRing.closedPoint k) = x := pointOfClosedPoint_apply _ _ _ _
  let φ : R →+* k := (Spec.preimage (z ≫ (prod.snd : T ⟶ baseOver k R).left)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = z ≫ (prod.snd : T ⟶ baseOver k R).left :=
    Spec.map_preimage _
  let _ : Algebra R k := φ.toAlgebra
  have : IsScalarTower k R k := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    have e : Spec.map (CommRingCat.ofHom (φ.comp (algebraMap k R))) = Spec.map (𝟙 _) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hφ, Spec.map_id, Category.assoc]
      exact (congrArg (z ≫ ·) (Over.w _)).trans hz
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective e)).symm
  have hcomp : ∀ {Y : Over (Spec (CommRingCat.of k))} (f : T ⟶ Y),
      (z ≫ f.left) ≫ Y.hom = 𝟙 _ := fun f => by rw [Category.assoc, Over.w f, hz]
  have hev : ∀ {Y : Over (Spec (CommRingCat.of k))} (f : T ⟶ Y),
      (z ≫ f.left).base (IsLocalRing.closedPoint k) = f.left.base x := fun f =>
    (Scheme.Hom.comp_apply _ _ _).trans (congrArg f.left.base hzx)
  choose N₁ hN₁ using fun j => exists_isPointOf_field _
    (hcomp ((prod.fst ≫ prod.fst : T ⟶ ρ.latticeAmbient a k) ≫ latticeProj ρ a j))
  choose N₂ hN₂ using fun j => exists_isPointOf_field _
    (hcomp ((prod.fst ≫ prod.snd : T ⟶ ρ.latticeAmbient c k) ≫ latticeProj ρ c j))
  let C' := fun j => (C j).map (algebraMap R k)
  let f := fun j => (C' j).vecMulLinear ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow (ρ.Slots j a) (ρ.Slots j c) k k).symm.toLinearMap
  let V₁ := fun j => Grassmannian.orth (N₁ j)
  let V₂ := fun j => Grassmannian.orth (N₂ j)
  have hsum : ∀ j, IsPointOf (z ≫ ((familySumAmbient ρ C hC ≫ prod.fst) ≫ latticeProj ρ b j).left)
      (Grassmannian.orth (((V₁ j).prod (V₂ j)).map (f j))) := fun j => by
    rw [← splitEquations_orth, orth_orth, orth_orth]
    simpa only [Category.id_comp, Category.assoc] using
      isPointOf_familySumAmbient ρ C hC j (g := 𝟙 T) (x := z)
        (by rw [Category.id_comp, ← hφ])
        (by simpa only [Category.id_comp, Category.assoc] using hN₁ j)
        (by simpa only [Category.id_comp, Category.assoc] using hN₂ j)
  have hinj : ∀ j, Function.Injective (C' j).vecMulLinear := fun j => by
    obtain ⟨D, hD⟩ := hC j
    refine Function.LeftInverse.injective (g := fun v => v ᵥ* D.map (algebraMap R k)) fun v => ?_
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, C', ← Matrix.map_mul, hD,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
  obtain ⟨e₁, he₁, hb₁⟩ := exists_flagDim_bound_of_mem_semiInfiniteClosure F hG
    (z := z ≫ (prod.fst ≫ prod.fst : T ⟶ ρ.latticeAmbient a k).left) (hcomp _) (V := V₁)
    (fun j => by rw [orth_orth]; exact isPointOf_comp_ambientFactor (hN₁ j))
    (Set.mem_of_eq_of_mem (hev _) hx₁)
  obtain ⟨e₂, he₂, hb₂⟩ := exists_flagDim_bound_of_mem_semiInfiniteClosure F hG
    (z := z ≫ (prod.fst ≫ prod.snd : T ⟶ ρ.latticeAmbient c k).left) (hcomp _) (V := V₂)
    (fun j => by rw [orth_orth]; exact isPointOf_comp_ambientFactor (hN₂ j))
    (Set.mem_of_eq_of_mem (hev _) hx₂)
  obtain ⟨d, ⟨-, hd⟩, hxd⟩ := Set.mem_iUnion₂.1 (Set.mem_preimage.1 hx₃)
  have hflag := (mem_flagLocus_iff F
    (z := z ≫ (familySumAmbient ρ C hC ≫ prod.fst).left) (hcomp _)
    fun j => isPointOf_comp_ambientFactor (hsum j)).1
    (Set.mem_of_eq_of_mem (hev _) hxd)
  have hf : ∀ j, Function.Injective (f j) := fun j => (hinj j).comp (LinearEquiv.injective _)
  have htot : ∀ i, ∑ t, (e₁ + e₂ - d) ((F i).weight t) = 0 := fun i => by
    have h := (hflag i).1
    rw [finrank_map_prod (hf i), Nat.cast_add, (hb₁ i).1, (hb₂ i).1,
      ← flagDim_add F hab] at h
    simp only [flagDim, Finset.filter_true, Finset.sum_sub_distrib] at h
    simp only [AddMonoidHom.sub_apply, Finset.sum_sub_distrib]
    linarith
  have hle : ∀ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) → ∀ i (r : ℤ),
      ∑ t ∈ Finset.univ.filter (fun t => γ ((F i).weight t) ≤ r),
        (e₁ + e₂ - d) ((F i).weight t) ≤ 0 := fun γ hγ i r => by
    have h := ((hflag i).2 γ hγ r).trans (Int.ofNat_le.2 (Submodule.finrank_mono
      (IsRowwise.map_prod_inf_slotFlag_le F ((hrow i).map _) (hinj i) _ (V₁ i) (V₂ i))))
    rw [finrank_map_prod (hf i), Nat.cast_add] at h
    have h' := h.trans ((add_le_add ((hb₁ i).2 γ hγ r) ((hb₂ i).2 γ hγ r)).trans_eq
      (flagDim_add F hab e₁ e₂ i _).symm)
    simp only [flagDim, Finset.sum_sub_distrib] at h'
    simp only [AddMonoidHom.sub_apply, Finset.sum_sub_distrib]
    linarith
  have hnonneg := twoRho_nonneg_of_flags hG F (e₁ + e₂ - d) hle htot
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply] at hnonneg hdeg
  rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂ <;> rcases hd with rfl | hd <;>
    try omega
  exact hne (sub_eq_zero.1 (eq_zero_of_flags hG F _ hle htot (by
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply]; omega)))

end SatakePackage.LanglandsSatake

end
