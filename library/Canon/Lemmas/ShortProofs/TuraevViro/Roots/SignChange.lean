/-
The square roots in the extended Turaev–Viro theory are a harmless choice.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.AnyCharacteristic
import Canon.TuraevViro.ExtendedTheory

/-!
# Change of the square roots

The state sums read a square root of the dimension of every simple object and of the dimension of
the category.  Two choices differ by signs.  Multiplying the summand of each labelling by the
product of the signs of its edges, and the whole space by the sign of `D` once for every vertex,
carries the operators, the maps of colours and the values of one choice to those of the other.  So
the extended theory is the same relation for every choice.

## Main results

* `ShortProofs.TuraevViroRoots.rangeEquiv`: the spaces of the two choices.
* `ShortProofs.TuraevViroRoots.isExtendedTheory_iff_roots`: the theory of the two choices.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat StringNet
open scoped TensorProduct

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroRoots

open TuraevViro

variable {k : Type w} [Field k]

open Classical in
/-- A change of the factors on the boundary, which is the image of `f`. -/
theorem finprod_ite_mul {X A : Type*} [Finite X] {f : A → X} (hf : Function.Injective f)
    {p : X → Prop} (hp : ∀ x, p x ↔ x ∈ Set.range f) (a b c : X → k) :
    (∏ᶠ x, if p x then c x * b x else a x) =
      (∏ᶠ i, c (f i)) * ∏ᶠ x, if p x then b x else a x := by
  rw [← finprod_mem_range hf, finprod_mem_def,
    ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finprod_congr fun x => ?_
  by_cases h : x ∈ Set.range f <;> simp [hp, h]

/-- A sum of linear maps over a finite type, at one vector. -/
theorem finsum_linearMap_apply {M N : Type*} {_ : AddCommMonoid M} {_ : AddCommMonoid N}
    {_ : Module k M} {_ : Module k N} {α : Type*} [Fintype α] (f : α → M →ₗ[k] N) (x : M) :
    (∑ᶠ a, f a) x = ∑ a, f a x := by
  rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply]

variable [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The sign by which a second choice of square roots differs from a first one. -/
def rootSign (r r' : SimpleClass C → k) (i : SimpleClass C) : k :=
  open Classical in if r' i = r i then 1 else -1

omit [IsAlgClosed k] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- A sign squares to one. -/
theorem rootSign_mul_self (r r' : SimpleClass C → k) (i : SimpleClass C) :
    rootSign r r' i * rootSign r r' i = 1 := by
  unfold rootSign; split <;> simp

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- Two square roots of the dimension of a simple object differ by the sign. -/
theorem rootSign_mul {r r' : SimpleClass C → k}
    (h : ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out)
    (h' : ∀ i, r' i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) (i : SimpleClass C) :
    r' i = rootSign r r' i * r i := by
  have hsq : r' i ^ 2 = r i ^ 2 := (IsFusion.unit_end (k := k) (C := C)).1 (by
    simp only [Algebra.algebraMap_eq_smul_one, End.one_def]
    exact (h' i).trans (h i).symm)
  unfold rootSign
  split
  · simp [*]
  · next hne => rw [(sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_left hne]; ring

section Gauge

variable {D V E F : Type t} [Finite D] [Finite E] (M : CombinatorialMapB D V E F)
  (o : StringNet.Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f})

open Classical in
/-- The multiplication of the summand of every labelling by the product of the signs of its
edges. -/
def labelGauge (Y : F → Option (Center C)) (s : SimpleClass C → k) :
    extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M o base Y :=
  DirectSum.toModule k (E → SimpleClass C) (extendedStateSpace k C M o base Y) fun l =>
    (∏ᶠ e, s (l e)) • discLabelIncl k M o base Y l

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C]
  [Finite E] in
/-- The gauge on one summand. -/
theorem labelGauge_incl (Y : F → Option (Center C)) (s : SimpleClass C → k)
    (l : E → SimpleClass C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))) :
    labelGauge M o base Y s (discLabelIncl k M o base Y l x) =
      (∏ᶠ e, s (l e)) • discLabelIncl k M o base Y l x := by
  classical
  exact DirectSum.toModule_lof (M := fun l : E → SimpleClass C =>
    ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))) k l x

omit [IsAlgClosed k] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The product of the signs of a labelling squares to one. -/
theorem finprod_sign_mul_self {s : SimpleClass C → k} (hs : ∀ i, s i * s i = 1)
    (l : E → SimpleClass C) : (∏ᶠ e, s (l e)) * ∏ᶠ e, s (l e) = 1 := by
  rw [← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  simp [hs]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The gauge is its own inverse. -/
theorem labelGauge_labelGauge (Y : F → Option (Center C)) {s : SimpleClass C → k}
    (hs : ∀ i, s i * s i = 1) (x : extendedStateSpace k C M o base Y) :
    labelGauge M o base Y s (labelGauge M o base Y s x) = x := by
  refine LinearMap.congr_fun (f := labelGauge M o base Y s ∘ₗ labelGauge M o base Y s)
    (g := LinearMap.id) (discLabelIncl_hom_ext k M o base Y fun l y => ?_) x
  rw [LinearMap.comp_apply, labelGauge_incl, map_smul, labelGauge_incl, smul_smul,
    finprod_sign_mul_self hs, one_smul, LinearMap.id_apply]

/-- The gauge carries the operator of the cylinder for one choice of roots to that of the
other. -/
theorem cylinderOperator_roots [Finite V] (Y : F → Option (Center C))
    (r r' : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (x : extendedStateSpace k C M o base Y) :
    cylinderOperator k M o base Y r' (labelGauge M o base Y (rootSign r.1 r'.1) x) =
      labelGauge M o base Y (rootSign r.1 r'.1) (cylinderOperator k M o base Y r x) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite _
  refine LinearMap.congr_fun
    (f := cylinderOperator k M o base Y r' ∘ₗ labelGauge M o base Y (rootSign r.1 r'.1))
    (g := labelGauge M o base Y (rootSign r.1 r'.1) ∘ₗ cylinderOperator k M o base Y r)
    (discLabelIncl_hom_ext k M o base Y fun l y => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, labelGauge_incl, map_smul,
    ShortProofs.TuraevViroExtended.cylinder_discLabelIncl,
    ShortProofs.TuraevViroExtended.cylinder_discLabelIncl]
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, labelGauge_incl]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun κ _ => ?_
  congr 1
  simp only [finprod_eq_prod_of_fintype, rootSign_mul r.2 r'.2, Finset.prod_mul_distrib]
  have h1 : (∏ e, rootSign r.1 r'.1 (l e)) * ∏ e, rootSign r.1 r'.1 (l e) = 1 := by
    simp [← Finset.prod_mul_distrib, rootSign_mul_self]
  linear_combination ((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^
    Nat.card V * (∏ v, PivotalCategoryB.scalarDim k (κ v).out) * (∏ e, r.1 (l e)) *
    (∏ e, r.1 (l' e)) * ∏ e, rootSign r.1 r'.1 (l' e)) * h1

end Gauge

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n}

/-- The gauge of a triangulated surface: the sign of `D` for every vertex times the signs of the
edges of the labelling. -/
def gauge (S : DiscClosure K P v) (Y : ι → Center C) (s : SimpleClass C → k) (ε : k) :
    S.space k Y →ₗ[k] S.space k Y :=
  ε ^ n • labelGauge S.toMap S.orientation S.base (S.colours Y) s

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The gauge of a surface is its own inverse. -/
theorem gauge_gauge (S : DiscClosure K P v) (Y : ι → Center C) {s : SimpleClass C → k}
    (hs : ∀ i, s i * s i = 1) {ε : k} (hε : ε * ε = 1) (x : S.space k Y) :
    gauge S Y s ε (gauge S Y s ε x) = x := by
  have : Finite K.OrdEdge := Subtype.finite
  simp only [gauge, LinearMap.smul_apply, map_smul, labelGauge_labelGauge _ _ _ _ hs, smul_smul,
    ← mul_pow, hε, one_pow, one_smul]

/-- The projectors of the two choices correspond under the gauge. -/
theorem projector_gauge (S : DiscClosure K P v) (Y : ι → Center C) (ε : k)
    (r r' : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (x : S.space k Y) :
    S.projector k Y r' (gauge S Y (rootSign r.1 r'.1) ε x) =
      gauge S Y (rootSign r.1 r'.1) ε (S.projector k Y r x) := by
  have : Finite K.OrdEdge := Subtype.finite
  simp only [gauge, LinearMap.smul_apply, map_smul, DiscClosure.projector, cylinderOperator_roots]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The maps of colours commute with the gauge. -/
theorem colourMap_gauge (S : DiscClosure K P v) {Y Y' : ι → Center C} (g : ∀ j, Y j ⟶ Y' j)
    (s : SimpleClass C → k) (ε : k) (x : S.space k Y) :
    S.colourMap k g (gauge S Y s ε x) = gauge S Y' s ε (S.colourMap k g x) := by
  classical
  have : Finite K.OrdEdge := Subtype.finite
  refine LinearMap.congr_fun (f := S.colourMap k g ∘ₗ gauge S Y s ε)
    (g := gauge S Y' s ε ∘ₗ S.colourMap k g)
    (discLabelIncl_hom_ext k S.toMap S.orientation S.base _ fun l y => ?_) x
  have hg : S.colourMap k g (discLabelIncl k S.toMap S.orientation S.base (S.colours Y) l y) =
      discLabelIncl k S.toMap S.orientation S.base (S.colours Y') l
        (discWordMapTensor k S.toMap S.orientation S.base.1 (Y := S.colours Y)
          (Y' := S.colours Y') (fun f => match f with | .inl _ => PUnit.unit | .inr j => g j)
          (fun e => (l e).out) y) :=
    DirectSum.toModule_lof (M := fun l : K.OrdEdge → SimpleClass C =>
      ⨂[k] f, (𝟙_ C ⟶ discWord (S.colours Y f)
        (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f))) k l y
  have hA := labelGauge_incl S.toMap S.orientation S.base (S.colours Y) s l y
  have hB := labelGauge_incl S.toMap S.orientation S.base (S.colours Y') s l
    (discWordMapTensor k S.toMap S.orientation S.base.1 (Y := S.colours Y)
      (Y' := S.colours Y') (fun f => match f with | .inl _ => PUnit.unit | .inr j => g j)
      (fun e => (l e).out) y)
  exact ((congrArg (S.colourMap k g) ((congrArg (ε ^ n • ·) hA).trans (smul_smul _ _ _))).trans
    ((map_smul _ _ _).trans (congrArg (_ • ·) hg))).trans
    ((congrArg (gauge S Y' s ε) hg).trans ((congrArg (ε ^ n • ·) hB).trans (smul_smul _ _ _))).symm

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Two square roots of the dimension of the category differ by a sign. -/
theorem exists_sign_mul (D D' : {D : k // TensorCat.IsGlobalDimension k C D}) :
    ∃ ε : k, ε * ε = 1 ∧ D'.1 = ε * D.1 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (D'.2.trans D.2.symm) with h | h
  · exact ⟨1, one_mul 1, by rw [h, one_mul]⟩
  · exact ⟨-1, by ring, by rw [h, neg_one_mul]⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The coordinate of a vector under the gauge. -/
theorem component_gauge (S : DiscClosure K P v) (Y : ι → Center C) (s : SimpleClass C → k)
    (ε : k) (l : K.OrdEdge → SimpleClass C) (x : S.space k Y) :
    DirectSum.component k (K.OrdEdge → SimpleClass C)
        (fun l => extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
          fun e => (l e).out) l (gauge S Y s ε x) =
      (ε ^ n * ∏ᶠ e, s (l e)) • DirectSum.component k (K.OrdEdge → SimpleClass C)
        (fun l => extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
          fun e => (l e).out) l x := by
  classical
  let q : S.space k Y →ₗ[k] extendedLabelledStateSpace k S.toMap S.orientation S.base
      (S.colours Y) fun e => (l e).out :=
    DirectSum.component k (K.OrdEdge → SimpleClass C)
      (fun l => extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
        fun e => (l e).out) l
  have : Finite K.OrdEdge := Subtype.finite
  refine LinearMap.congr_fun (f := q ∘ₗ gauge S Y s ε) (g := (ε ^ n * ∏ᶠ e, s (l e)) • q)
    (discLabelIncl_hom_ext k S.toMap S.orientation S.base _ fun l' y => ?_) x
  have hA : gauge S Y s ε (discLabelIncl k S.toMap S.orientation S.base (S.colours Y) l' y) =
      (ε ^ n * ∏ᶠ e, s (l' e)) •
        discLabelIncl k S.toMap S.orientation S.base (S.colours Y) l' y :=
    (congrArg (ε ^ n • ·)
      (labelGauge_incl S.toMap S.orientation S.base (S.colours Y) s l' y)).trans (smul_smul _ _ _)
  refine ((congrArg q hA).trans (map_smul _ _ _)).trans ?_
  by_cases h : l' = l
  · subst h; rfl
  · have h0 : q (discLabelIncl k S.toMap S.orientation S.base (S.colours Y) l' y) = 0 :=
      (DirectSum.component.of (R := k) _ _ _).trans (dif_neg h)
    exact ((congrArg _ h0).trans (smul_zero _)).trans
      ((congrArg (fun z => (ε ^ n * ∏ᶠ e, s (l e)) • z) h0).trans (smul_zero _)).symm

section StateSum

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {A A' : BordismB (ClosedOrientedManifold.empty 1) N} {p : ι → N.carrier} {W : TwoBordism A A'}
  {T : SurfaceTriangulation reversed A p} {T' : SurfaceTriangulation reversed A' p} {m : ℕ}
  {L : AbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (R : RelativeTriangulation W T T' L Q)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- The factors of the vertices and edges for a second choice of roots. -/
theorem weight_roots {r r' : SimpleClass C → k}
    (h : ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out)
    (h' : ∀ i, r' i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) {D D' ε : k} (hε : ε * ε = 1)
    (hD : D' = ε * D) (ℓ : R.Edge → SimpleClass C) :
    R.weight k r' D' ℓ =
      ((ε ^ T.triangulation.numVertices * ε ^ T'.triangulation.numVertices) *
        ((∏ᶠ e, rootSign r r' (ℓ (Sum.inl (R.sourceEdge e)))) *
          ∏ᶠ e, rootSign r r' (ℓ (Sum.inr (Sum.inl e))))) * R.weight k r D ℓ := by
  classical
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite T.triangulation.complex.OrdEdge := Subtype.finite
  have : Finite T'.triangulation.complex.OrdEdge := Subtype.finite
  have hinv : D'⁻¹ = ε * D⁻¹ := by
    rw [hD, mul_inv_rev, inv_eq_of_mul_eq_one_left hε, mul_comm]
  have hinv2 : (ε * D⁻¹) ^ 2 = D⁻¹ ^ 2 := by rw [mul_pow, pow_two ε, hε, one_mul]
  have hs : Function.Injective R.sourceEdge := fun e e' h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (R.source_strictMono.injective (congrArg Prod.fst h'))
      (R.source_strictMono.injective (congrArg Prod.snd h')))
  have hv : ∀ x, R.IsBoundaryVertex x ↔ x ∈ Set.range (Sum.map R.source id) := by
    rintro (x | x)
    · refine ⟨fun ⟨y, h⟩ => ⟨Sum.inl y, congrArg Sum.inl h⟩, ?_⟩
      rintro ⟨y | y, h⟩
      exacts [⟨y, Sum.inl_injective h⟩, (Sum.inr_ne_inl h).elim]
    · exact iff_of_true trivial ⟨Sum.inr x, rfl⟩
  have he : ∀ x, R.IsBoundaryEdge x ↔ x ∈ Set.range (Sum.map R.sourceEdge Sum.inl) := by
    rintro (x | x | x)
    · refine ⟨fun ⟨y, h⟩ => ⟨Sum.inl y, congrArg Sum.inl h⟩, ?_⟩
      rintro ⟨y | y, h⟩
      exacts [⟨y, Sum.inl_injective h⟩, (Sum.inr_ne_inl h).elim]
    · exact iff_of_true trivial ⟨Sum.inr x, rfl⟩
    · refine iff_of_false id ?_
      rintro ⟨y | y, h⟩
      exacts [Sum.inl_ne_inr h, Sum.inl_ne_inr (Sum.inr_injective h)]
  unfold RelativeTriangulation.weight
  simp only [← finprod_eq_prod_of_fintype, rootSign_mul h h', hinv, hinv2]
  rw [finprod_ite_mul (R.source_strictMono.injective.sumMap Function.injective_id) hv,
    finprod_ite_mul (hs.sumMap Sum.inl_injective) he]
  let _ := Fintype.ofFinite L.OrdEdge
  let _ := Fintype.ofFinite T.triangulation.complex.OrdEdge
  let _ := Fintype.ofFinite T'.triangulation.complex.OrdEdge
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type, Finset.prod_const,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, pow_add, Sum.map_inl, Sum.map_inr]
  ring

/-- The state sums of the two choices correspond under the gauges. -/
theorem value_gauge (Y : ι → Center C)
    (r r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D D' : {D : k // TensorCat.IsGlobalDimension k C D}) {ε : k} (hε : ε * ε = 1)
    (hD : D'.1 = ε * D.1) (x : T.closure.space k Y) :
    R.value k Y r' D' (gauge T.closure Y (rootSign r.1 r'.1) ε x) =
      gauge T'.closure Y (rootSign r.1 r'.1) ε (R.value k Y r D x) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite T.triangulation.complex.OrdEdge := Subtype.finite
  have : Finite T'.triangulation.complex.OrdEdge := Subtype.finite
  let _ : Fintype (R.Edge → SimpleClass C) := Fintype.ofFinite _
  let q := fun ℓ : R.Edge → SimpleClass C =>
    DirectSum.component k (T.triangulation.complex.OrdEdge → SimpleClass C)
      (fun l => extendedLabelledStateSpace k T.closure.toMap T.closure.orientation T.closure.base
        (T.closure.colours Y) fun e => (l e).out) (ℓ ∘ Sum.inl ∘ R.sourceEdge)
  have hsum : ∀ r₀ D₀ (z : T.closure.space k Y), R.value k Y r₀ D₀ z =
      ∑ ℓ : R.Edge → SimpleClass C, R.weight k r₀.1 D₀.1 ℓ •
        T'.closure.include_ k Y (ℓ ∘ Sum.inr ∘ Sum.inl) (R.labelledValue k Y ℓ (q ℓ z)) :=
    fun r₀ D₀ z => (finsum_linearMap_apply (k := k) _ z).trans rfl
  refine (hsum r' D' _).trans (Eq.trans ?_
    ((congrArg _ (hsum r D x)).trans (map_sum _ _ _)).symm)
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hincl : ∀ z, gauge T'.closure Y (rootSign r.1 r'.1) ε
      (T'.closure.include_ k Y (ℓ ∘ Sum.inr ∘ Sum.inl) z) =
        (ε ^ T'.triangulation.numVertices *
          ∏ᶠ e, rootSign r.1 r'.1 (ℓ (Sum.inr (Sum.inl e)))) •
            T'.closure.include_ k Y (ℓ ∘ Sum.inr ∘ Sum.inl) z := fun z =>
    (congrArg (ε ^ T'.triangulation.numVertices • ·)
      (labelGauge_incl T'.closure.toMap T'.closure.orientation T'.closure.base _ _ _ z)).trans
        (smul_smul _ _ _)
  rw [show q ℓ (gauge T.closure Y (rootSign r.1 r'.1) ε x) = _ from
      component_gauge T.closure Y _ ε _ x,
    map_smul, map_smul, map_smul, hincl, smul_smul, smul_smul,
    weight_roots R r.2.1 r'.2.1 hε hD]
  congr 1
  simp only [Function.comp_apply]
  have h1 : (∏ᶠ e, rootSign r.1 r'.1 (ℓ (Sum.inl (R.sourceEdge e)))) *
      (∏ᶠ e, rootSign r.1 r'.1 (ℓ (Sum.inl (R.sourceEdge e)))) = 1 :=
    finprod_sign_mul_self (rootSign_mul_self r.1 r'.1) (ℓ ∘ Sum.inl ∘ R.sourceEdge)
  have h2 : ε ^ T.triangulation.numVertices * ε ^ T.triangulation.numVertices = 1 := by
    rw [← mul_pow, hε, one_pow]
  linear_combination (R.weight k r.1 D.1 ℓ * ε ^ T'.triangulation.numVertices *
      (∏ᶠ e, rootSign r.1 r'.1 (ℓ (Sum.inr (Sum.inl e))))) *
    (ε ^ T.triangulation.numVertices * ε ^ T.triangulation.numVertices * h1 + h2)

end StateSum

/-- The spaces of the two choices of roots on one triangulated surface are isomorphic by the
gauge. -/
def rangeEquiv (S : DiscClosure K P v) (Y : ι → Center C)
    (r r' : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {ε : k} (hε : ε * ε = 1) :
    LinearMap.range (S.projector k Y r) ≃ₗ[k] LinearMap.range (S.projector k Y r') :=
  let G : S.space k Y ≃ₗ[k] S.space k Y :=
    LinearEquiv.ofInvolutive (gauge S Y (rootSign r.1 r'.1) ε)
      (gauge_gauge S Y (rootSign_mul_self r.1 r'.1) hε)
  G.ofSubmodules _ _ (by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨G x, projector_gauge S Y ε r r' x⟩
    · rintro ⟨x, rfl⟩
      refine ⟨S.projector k Y r (G x), ⟨G x, rfl⟩, ?_⟩
      refine (projector_gauge S Y ε r r' (G x)).symm.trans ?_
      rw [show gauge S Y (rootSign r.1 r'.1) ε (G x) = x from G.left_inv x])

variable {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}

/-- **The choices of square roots are harmless.**  The extended Turaev–Viro theory for one choice
of square roots of the dimensions of the simple objects and of the category is the theory for
every other choice. -/
theorem isExtendedTheory_of_roots
    {r r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}}
    {D D' : {D : k // TensorCat.IsGlobalDimension k C D}}
    (h : IsExtendedTheory Z C r D) : IsExtendedTheory Z C r' D' := by
  obtain ⟨hP, e, ha, hl, Φ, hnat, hval⟩ := h
  obtain ⟨ε, hε, hD⟩ := exists_sign_mul D D'
  refine ⟨hP, e, ha, hl, fun n f T Y => (Φ n f T Y).trans
    (rangeEquiv T.closure _ ⟨r.1, r.2.1⟩ ⟨r'.1, r'.2.1⟩ hε), ?_, ?_⟩
  · intro n f T Y Y' g x
    exact (congrArg (gauge T.closure (fun j => (Y' j : Center C)) (rootSign r.1 r'.1) ε)
      (hnat n f T Y Y' g x)).trans
      (colourMap_gauge T.closure (fun j => g j) (rootSign r.1 r'.1) ε (Φ n f T Y x).1).symm
  · intro n f f' η W hW T T' m L Q K Y x
    let c : Fin n → Center C := fun j => (Y j : Center C)
    exact (value_gauge K c r r' D D' hε hD (Φ n f T Y x).1).trans
      (congrArg (gauge T'.closure c (rootSign r.1 r'.1) ε)
        (hval n f f' η W hW T T' m L Q K Y x))

/-- The extended theory does not depend on the square roots. -/
theorem isExtendedTheory_iff_roots
    (r r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D D' : {D : k // TensorCat.IsGlobalDimension k C D}) :
    IsExtendedTheory Z C r D ↔ IsExtendedTheory Z C r' D' :=
  ⟨isExtendedTheory_of_roots, isExtendedTheory_of_roots⟩

end ShortProofs.TuraevViroRoots

end
