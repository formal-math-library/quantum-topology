import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedDirectImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CarriedInvariants
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PointClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TimesFirstFactor

/-!
# The torus step, by classes

Let `S = A × L`, and let `K` be an invertible sheaf on `L × V` that is trivial at a point of `L` and
whose transforms are equivalences.  Let groups act on sheaves `c i` on `S × W i` that have jointly
universal invariant arrows to a sheaf `N` on `S`.  If the products of the `c i` with `K` have the
classes of sheaves from `A × W i`, then the direct images along `A` of the `c i` at the point have
jointly universal invariant arrows to the direct image along `S` of the product of `N` and `K`.
This holds with a sheaf on `A` as a parameter.

## Main definitions

* `ActedSheaf.alongFirst`, `ActedSheaf.overFactors`: sheaves on `S × W` at the point, and over
  `A × (L × W)`.
* `ActedSheaf.timesKernelArrow`: arrows to products with the kernel.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_overFactors`: the torus step, with an
  equation for the arrows.
* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_of_class`: the torus step, by classes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

namespace SatakeTheory.MainEquivalence

section Factors

variable {k : Type u} [Field k] {A L S : Prestack k} {p : S ⟶ A} {b : S ⟶ L}
  [IsIso (prod.lift p b)] {W W' : Prestack k}

variable (p b W) in
/-- The product `A × (L × W)` over `S = A × L`. -/
def overFactors : prod A (prod L W) ⟶ prod S W :=
  (prodAssoc A L W).inv ≫ prod.map (inv (prod.lift p b)) (𝟙 W)

instance : IsIso (overFactors p b W) := by
  have : IsIso (prod.map (inv (prod.lift p b)) (𝟙 W)) :=
    ⟨prod.map (prod.lift p b) (𝟙 W), by
      rw [prod.map_map, IsIso.inv_hom_id, Category.comp_id, prodMap_id], by
      rw [prod.map_map, IsIso.hom_inv_id, Category.comp_id, prodMap_id]⟩
  exact IsIso.comp_isIso

theorem overFactors_snd : overFactors p b W ≫ prod.snd S W = prod.snd A _ ≫ prod.snd L W := by
  rw [overFactors, Category.assoc, prod.map_snd, Category.comp_id]
  exact prod.lift_snd _ _

theorem overFactors_fst :
    overFactors p b W ≫ prod.fst S W ≫ p = prod.fst A (prod L W) := by
  have h : inv (prod.lift p b) ≫ p = prod.fst A L := by
    rw [IsIso.inv_comp_eq, prod.lift_fst]
  have h' : (prodAssoc A L W).inv ≫ prod.fst _ W = prod.map (𝟙 A) (prod.fst L W) :=
    prod.lift_fst _ _
  rw [overFactors, Category.assoc, ← Category.assoc (prod.map _ _), prod.map_fst, Category.assoc, h,
    ← Category.assoc, h', prodMap_fst]

theorem overFactors_fst' :
    overFactors p b W ≫ prod.fst S W ≫ b = prod.snd A (prod L W) ≫ prod.fst L W := by
  have h : inv (prod.lift p b) ≫ b = prod.snd A L := by
    rw [IsIso.inv_comp_eq, prod.lift_snd]
  have h' : (prodAssoc A L W).inv ≫ prod.fst _ W = prod.map (𝟙 A) (prod.fst L W) :=
    prod.lift_fst _ _
  rw [overFactors, Category.assoc, ← Category.assoc (prod.map _ _), prod.map_fst, Category.assoc, h,
    ← Category.assoc, h', prod.map_snd]

/-- Maps to the product of `S = A × L` with `W`. -/
theorem prod_hom_ext {T : Prestack k} {x y : T ⟶ prod S W}
    (h : x ≫ prod.fst S W ≫ p = y ≫ prod.fst S W ≫ p)
    (h' : x ≫ prod.fst S W ≫ b = y ≫ prod.fst S W ≫ b)
    (h'' : x ≫ prod.snd S W = y ≫ prod.snd S W) : x = y := by
  refine prod.hom_ext ((cancel_mono (prod.lift p b)).1 (prod.hom_ext ?_ ?_)) h'' <;>
  simp only [Category.assoc, prod.lift_fst, prod.lift_snd, h, h']

theorem map_overFactors (g : W ⟶ W') : prod.map (𝟙 A) (prod.map (𝟙 L) g) ≫ overFactors p b W' =
    overFactors p b W ≫ prod.map (𝟙 S) g := by
  refine prod_hom_ext (p := p) (b := b) ?_ ?_ ?_
  · rw [Category.assoc, overFactors_fst, prodMap_fst, Category.assoc,
      ← Category.assoc (prod.map _ _), prodMap_fst, overFactors_fst]
  · rw [Category.assoc, overFactors_fst', ← Category.assoc, prod.map_snd, Category.assoc,
      prodMap_fst, Category.assoc, ← Category.assoc (prod.map _ _), prodMap_fst, overFactors_fst']
  · rw [Category.assoc, overFactors_snd, ← Category.assoc, prod.map_snd, Category.assoc,
      prod.map_snd, Category.assoc, prod.map_snd, ← Category.assoc (overFactors _ _ _),
      overFactors_snd, Category.assoc]

theorem middleSection_overFactors {a : A ⟶ S} (ha : a ≫ p = 𝟙 A) {τ : point k ⟶ L}
    (ha' : a ≫ b = toPoint A ≫ τ) :
    middleSection A W τ ≫ overFactors p b W = prod.map a (𝟙 W) := by
  have h := toPoint_ext (prod.snd A W ≫ toPoint W) (prod.fst A W ≫ toPoint A)
  refine prod_hom_ext (p := p) (b := b) ?_ ?_ ?_
  · rw [Category.assoc, overFactors_fst, middleSection, prodMap_fst, ← Category.assoc, prod.map_fst,
      Category.assoc, ha, Category.comp_id]
  · rw [Category.assoc, overFactors_fst', middleSection, ← Category.assoc, prod.map_snd,
      Category.assoc, prod.lift_fst, ← Category.assoc, h, ← Category.assoc (prod.map a _),
      prod.map_fst, Category.assoc, Category.assoc, ha']
  · rw [Category.assoc, overFactors_snd, middleSection, ← Category.assoc, prod.map_snd,
      Category.assoc, prod.lift_snd, prod.map_snd]

theorem overFactors_map {V : Prestack k} (f : W ⟶ V) : overFactors p b W ≫ prod.map b f =
    prod.map (𝟙 A) (prod.map (𝟙 L) f) ≫ prod.snd _ _ := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, overFactors_fst', prod.map_snd, Category.assoc, prodMap_fst]
  · rw [Category.assoc, prod.map_snd, ← Category.assoc, overFactors_snd, prod.map_snd,
      Category.assoc, Category.assoc, prod.map_snd]

theorem overFactors_map_id : overFactors p b W ≫ prod.map p (𝟙 W) =
    prod.map (𝟙 A) (prod.snd L W) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, overFactors_fst, prodMap_fst]
  · rw [Category.assoc, prod.map_snd, Category.comp_id, overFactors_snd, prod.map_snd]

/-- Maps to the point, in a product. -/
theorem map_map_toPoint (s : W ⟶ W') : prod.map (𝟙 A) (prod.map (𝟙 L) s) ≫
    prod.map (𝟙 A) (prod.map (𝟙 L) (toPoint W')) = prod.map (𝟙 A) (prod.map (𝟙 L) (toPoint W)) :=
  prodMap_of_comp A (prodMap_of_comp L (toPoint_ext _ _))

/-- The maps to `S` over `A × (L × W)`. -/
theorem overFactors_fst_eq {p₀ : prod A (prod L (point k)) ⟶ S}
    (hp₀ : p₀ = overFactors p b (point k) ≫ prod.fst S (point k)) (W : Prestack k) :
    overFactors p b W ≫ prod.fst S W =
      prod.map (𝟙 A) (prod.map (𝟙 L) (toPoint W)) ≫ p₀ := by
  rw [hp₀, ← Category.assoc, map_overFactors, Category.assoc, prodMap_fst]

end Factors

variable {k : Type u} [Field k] [CharZero k] {A L S V : Prestack k} (τ : point k ⟶ L)
  {p : S ⟶ A} {b : S ⟶ L} [IsIso (prod.lift p b)] {a : A ⟶ S} {K : sheafColours (prod L V)}

section Single

variable {W : Prestack k} {H : Type*} [Group H] {s : H → (W ⟶ W)}
  (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ))
  (c : ActedObject (fun σ => sheafPullback (prod.map (𝟙 S) (s σ)))
    fun σ τ => sheafPullback_of_comp (prodMap_of_comp S (hs σ τ)))

variable (a) in
/-- The inverse image to `A × W` of a sheaf with an action on `S × W`. -/
def ActedSheaf.alongFirst : ActedSheaf fun σ τ => prodMap_of_comp A (hs σ τ) :=
  ActedSheaf.ofSheaf (fun σ τ => prodMap_of_comp A (hs σ τ)) (p := prod.map a (𝟙 W)) (fun σ => by
      rw [prod.map_map, prod.map_map]; simp only [Category.id_comp, Category.comp_id]) c

variable (p b) in
/-- The inverse image to `A × (L × W)` of a sheaf with an action on `S × W`, for `S = A × L`. -/
def ActedSheaf.overFactors :
    ActedSheaf fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs σ τ)) :=
  ActedSheaf.ofSheaf (fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs σ τ)))
    (p := MainEquivalence.overFactors p b W) (fun σ => map_overFactors (s σ)) c

/-- The inverse image to `A × (L × W)` of an arrow to a sheaf from `S`. -/
def ActedSheaf.overFactorsArrow {p₀ : prod A (prod L (point k)) ⟶ S}
    (hp₀ : p₀ = MainEquivalence.overFactors p b (point k) ≫ prod.fst S (point k))
    {N : qcohHo.obj (op S)} (x : c.obj ⟶ (sheafPullback (prod.fst S W)).obj N) :
    (overFactors p b hs c).obj ⟶ (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (toPoint W)))).obj
      ((colourPullback p₀).obj ((toSheafColours S).obj N)) :=
  MainEquivalence.squareArrow (comp_squares (sheafPullback_comp_toSheafColours (prod.fst S W))
    ((colourPullback_of_comp (overFactors_fst_eq hp₀ W)).trans (colourPullback_comp rfl))) x

/-- Inverse images of maps that respect the actions. -/
theorem ActedSheaf.isEquivariant_pullback {Y Y' : Prestack k} {r : H → (Y ⟶ Y)}
    {r' : H → (Y' ⟶ Y')} {hr : ∀ σ τ, r σ ≫ r τ = r (σ * τ)}
    {hr' : ∀ σ τ, r' σ ≫ r' τ = r' (σ * τ)} {g : Y' ⟶ Y} {hg : ∀ σ, r' σ ≫ g = g ≫ r σ}
    {M N : ActedSheaf hr} {θ : M.obj ⟶ N.obj} (h : M.IsEquivariant N θ) :
    (M.pullback hr' g hg).IsEquivariant (N.pullback hr' g hg) ((colourPullback g).map θ) :=
  h.map (colourPullback g) fun σ =>
    (colourPullback_of_comp (hg σ).symm).trans (colourPullback_comp rfl)

/-- The class of the inverse image to `A × (L × W)`. -/
theorem ActedSheaf.toSkeleton_overFactors : toSkeleton (overFactors p b hs c).obj =
    pullbackClass (MainEquivalence.overFactors p b W)
      (toSkeleton ((toSheafColours (prod S W)).obj c.obj)) :=
  Tori.toSkeleton_colourPullback _ _

/-- The inverse image to `A × (L × W)`, at a point of `L`. -/
theorem ActedSheaf.exists_iso_atPoint (ha : a ≫ p = 𝟙 A) (ha' : a ≫ b = toPoint A ≫ τ) :
    ∃ θ : (alongFirst a hs c).obj ≅ (atPoint τ hs (overFactors p b hs c)).obj,
      (alongFirst a hs c).IsEquivariant (atPoint τ hs (overFactors p b hs c)) θ.hom := by
  have h : (toSheafColours _ ⋙ colourPullback (MainEquivalence.overFactors p b W)) ⋙
      colourPullback (middleSection A W τ) = toSheafColours _ ⋙ colourPullback (prod.map a (𝟙 W)) :=
    (Functor.assoc _ _ _).trans (congrArg (toSheafColours _ ⋙ ·)
      (colourPullback_of_comp (middleSection_overFactors ha ha')))
  exact ⟨eqToIso (Functor.congr_obj h c.obj).symm, ActedSheaf.isEquivariant_ofSheaf _ _ c _ _ _ h⟩

variable [Finite H] {f : W ⟶ V} (hf : ∀ σ, s σ ≫ f = f)

/-- **Products with a kernel that is trivial at a point**, for sheaves on `S × W`. -/
theorem ActedSheaf.exists_iso_alongFirst (ha : a ≫ p = 𝟙 A) (ha' : a ≫ b = toPoint A ≫ τ)
    (hK : pullbackClass (prod.lift (toPoint V ≫ τ) (𝟙 V)) (toSkeleton K) = 1)
    {m : SheafClasses (prod A W)}
    (hm : toSkeleton ((toSheafColours _).obj c.obj) * pullbackClass (prod.map b f) (toSkeleton K) =
      pullbackClass (prod.map p (𝟙 W)) m)
    (hi : ∀ {M N : sheafColours (prod A W)} (g : (colourPullback (prod.snd L (prod A W))).obj M ⟶
      (colourPullback (prod.snd L (prod A W))).obj N),
        IsIso ((colourPullback (prod.lift (toPoint _ ≫ τ) (𝟙 (prod A W)))).map g) → IsIso g) :
    ∃ φ : (overProduct hs L (alongFirst a hs c)).obj ≅
      ((overFactors p b hs c).tensor (ofKernel hs hf A K)).obj,
      (overProduct hs L (alongFirst a hs c)).IsEquivariant
        ((overFactors p b hs c).tensor (ofKernel hs hf A K)) φ.hom := by
  have h₁ := congrArg (pullbackClass (MainEquivalence.overFactors p b W)) hm
  rw [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, overFactors_map,
    overFactors_map_id, ← toSkeleton_overFactors hs c] at h₁
  obtain ⟨φ, hφ⟩ := exists_iso_of_class τ hs hf hK (overFactors p b hs c) h₁ hi
  obtain ⟨θ, hθ⟩ := exists_iso_atPoint τ hs c ha ha'
  exact ⟨(colourPullback _).mapIso θ ≪≫ φ, (isEquivariant_pullback hθ).comp hφ⟩

variable {E : sheafColours A} {N : qcohHo.obj (op S)}

/-- The arrow to the product of sheaves `E` on `A` and `N` on `S` with a kernel that an arrow to `N`
and an isomorphism `φ` of the product with the kernel give. -/
def ActedSheaf.timesKernelArrow
    (φ : (overProduct hs L (alongFirst a hs c)).obj ≅
      ((overFactors p b hs c).tensor (ofKernel hs hf A K)).obj)
    {p₀ : prod A (prod L (point k)) ⟶ S}
    (hp₀ : p₀ = MainEquivalence.overFactors p b (point k) ≫ prod.fst S (point k))
    (x : c.obj ⟶ (sheafPullback (prod.fst S W)).obj N) {M : sheafColours W}
    (α : (colourPullback (prod.snd A W)).obj M ⟶ (timesFst hs (alongFirst a hs c) E).obj) :
    (colourPullback (prod.snd A (prod L W) ≫ prod.snd L W)).obj M ⟶
      (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj
        ((kernelTensorOver (toPoint V) K A).obj
          ((colourPullback (prod.fst A (prod L (point k)))).obj E ⊗
            (colourPullback p₀).obj ((toSheafColours S).obj N))) :=
  restrictImage (u := prod.map (𝟙 A) (prod.snd L W)) (p := prod.snd A W)
      (p' := prod.snd A (prod L W) ≫ prod.snd L W) (prod.map_snd _ _) α ≫
    (timesIso hs hf K (prodMap_fst A _) (fun σ => map_map_toPoint (s σ)) (alongFirst a hs c)
      (overFactors p b hs c) E φ).hom ≫
      timesValue (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f)))
        ((colourPullback (prod.snd A (prod L V))).obj K)
        (colourPullback_of_comp (map_map_toPoint f))
        ((colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (toPoint W)))).obj
            ((colourPullback (prod.fst A (prod L (point k)))).obj E) ◁
          overFactorsArrow hs c hp₀ x ≫ Functor.LaxMonoidal.μ (colourPullback _) _ _)

end Single

/-- The class of a product with a kernel. -/
theorem toSkeleton_kernelTensorOver {T : Prestack k} (q : V ⟶ T) (K : sheafColours (prod L V))
    (G : sheafColours (prod A (prod L T))) : toSkeleton ((kernelTensorOver q K A).obj G) =
      pullbackClass (prod.map (𝟙 A) (prod.map (𝟙 L) q)) (toSkeleton G) *
        pullbackClass (prod.snd A (prod L V)) (toSkeleton K) :=
  (Skeleton.toSkeleton_tensorObj _ _).trans
    (congrArg₂ _ (Tori.toSkeleton_colourPullback _ G) (Tori.toSkeleton_colourPullback _ K))

theorem toSkeleton_fst_tensor {T : Prestack k} (p₀ : prod A (prod L T) ⟶ S) (E : sheafColours A)
    (N : sheafColours S) : toSkeleton ((colourPullback (prod.fst A (prod L T))).obj E ⊗
      (colourPullback p₀).obj N) = pullbackClass (prod.fst A (prod L T)) (toSkeleton E) *
        pullbackClass p₀ (toSkeleton N) :=
  (Skeleton.toSkeleton_tensorObj _ _).trans
    (congrArg₂ _ (Tori.toSkeleton_colourPullback _ E) (Tori.toSkeleton_colourPullback _ N))

/-- Direct images along `S = A × L`. -/
theorem exists_isDirectImage_of_isImageClass {T : Prestack k} (q : V ⟶ T)
    {p₀ : prod A (prod L T) ⟶ S} (hp₀ : p₀ = overFactors p b T ≫ prod.fst S T)
    {E : sheafColours A} {N : sheafColours S} {P : sheafColours V}
    (hP : IsImageClass (prod.snd S V) (pullbackClass (prod.fst S V)
      (toSkeleton N * pullbackClass p (toSkeleton E)) *
        pullbackClass (prod.map b (𝟙 V)) (toSkeleton K)) (toSkeleton P)) :
    ∃ ε : (colourPullback (prod.snd A (prod L V) ≫ prod.snd L V)).obj P ⟶
        (kernelTensorOver q K A).obj ((colourPullback (prod.fst A (prod L T))).obj E ⊗
          (colourPullback p₀).obj N), IsDirectImage _ ε := by
  have h₁ : prod.map (𝟙 A) (prod.map (𝟙 L) q) ≫ p₀ = overFactors p b V ≫ prod.fst S V := by
    rw [hp₀, ← Category.assoc, map_overFactors, Category.assoc, prodMap_fst]
  have h₂ : overFactors p b V ≫ prod.map b (𝟙 V) = prod.snd A (prod L V) := by
    rw [overFactors_map, prodMap_id, prodMap_id, Category.id_comp]
  refine hP.exists_isDirectImage (overFactors_snd (p := p) (b := b)) ?_ rfl
  rw [toSkeleton_kernelTensorOver, toSkeleton_fst_tensor]
  simp only [map_mul, pullbackClass_pullbackClass]
  rw [h₁, h₂, prodMap_fst, overFactors_fst, mul_comm (pullbackClass _ (toSkeleton E))]

variable {I : Type} {H : I → Type u} [∀ i, Group (H i)] {W : I → Prestack k}
  {s : ∀ i, H i → (W i ⟶ W i)} (hs : ∀ i σ τ, s i σ ≫ s i τ = s i (σ * τ)) {f : ∀ i, W i ⟶ V}
  (hf : ∀ i σ, s i σ ≫ f i = f i)
  (c : ∀ i, ActedObject (fun σ => sheafPullback (prod.map (𝟙 S) (s i σ)))
    fun σ τ => sheafPullback_of_comp (prodMap_of_comp S (hs i σ τ)))
  {N : qcohHo.obj (op S)} {t : ∀ i, (c i).obj ⟶ (sheafPullback (prod.fst S (W i))).obj N}
  (ht : IsUniversalInvariant
    (fun i => (c i).onArrows fun σ => sheafPullback_of_comp (prodMap_fst S (s i σ))) t)

include ht

/-- Universal invariant arrows over `A × L`. -/
theorem isUniversalInvariant_overFactorsArrow {p₀ : prod A (prod L (point k)) ⟶ S}
    (hp₀ : p₀ = overFactors p b (point k) ≫ prod.fst S (point k)) :
    IsUniversalInvariant (fun i => (ActedSheaf.overFactors p b (hs i) (c i)).toBase
      fun σ => map_map_toPoint (s i σ)) fun i =>
        ActedSheaf.overFactorsArrow (hs i) (c i) hp₀ (t i) := by
  have : IsIso (prod.fst S (point k)) :=
    ⟨prod.lift (𝟙 S) (toPoint S), prod.hom_ext (by
      rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp]) (toPoint_ext _ _),
        prod.lift_fst _ _⟩
  have : IsIso p₀ := hp₀ ▸ IsIso.comp_isIso
  exact IsUniversalInvariant.ofSheaf (p := fun i => overFactors p b (W i))
    (s := fun i σ => prod.map (𝟙 A) (prod.map (𝟙 L) (s i σ)))
    (t := fun i σ => prod.map (𝟙 S) (s i σ)) (r := fun i => prod.fst S (W i))
    (r' := fun i => prod.map (𝟙 A) (prod.map (𝟙 L) (toPoint (W i)))) (p₀ := p₀)
    (fun i σ τ => prodMap_of_comp A (prodMap_of_comp L (hs i σ τ)))
    (fun i σ => map_overFactors (s i σ)) (fun i => overFactors_fst_eq hp₀ (W i)) c
      (fun i σ => prodMap_fst S (s i σ)) ht (fun i => inferInstance)
        fun i σ => map_map_toPoint (s i σ)

variable [∀ i, Finite (H i)]
  (hKu : ∀ i, IsUnit (pullbackClass (prod.map (𝟙 L) (f i)) (toSkeleton K)))
  (hW : ∀ i, IsUniversallyLeftAdjointable (toPoint (W i))) (hA : IsPerfectArtinStack A)
  (hL : IsPerfectArtinStack L) (K' : sheafColours (prod L V)) [ExactPairing K' K]
  {Φ : sheafColours (prod L (point k)) ⥤ sheafColours V} [Φ.IsEquivalence]
  (hΦ : HasTransform (prod.map (𝟙 L) (toPoint V)) (prod.snd L V) K Φ) (E : sheafColours A)
  (M : ∀ i, ActedSheaf (hs i)) {α : ∀ i, (colourPullback (prod.snd A (W i))).obj (M i).obj ⟶
    (ActedSheaf.timesFst (hs i) (ActedSheaf.alongFirst a (hs i) (c i)) E).obj}
  (hα : ∀ i, IsDirectImage _ (α i))
  (hαs : ∀ i σ, (colourPullback (prod.snd A (W i))).map ((M i).move σ).hom ≫
    pullImage (prod.map_snd (𝟙 A) (s i σ)) (α i) =
      α i ≫ ((ActedSheaf.timesFst (hs i) (ActedSheaf.alongFirst a (hs i) (c i)) E).move σ).hom)
  {P : sheafColours V}

include hKu hW hA hL K' hΦ hα hαs

/-- **The torus step over a product**, for given isomorphisms of the products with the kernel. -/
theorem exists_isUniversalInvariant_overFactors
    {φ : ∀ i, (ActedSheaf.overProduct (hs i) L (ActedSheaf.alongFirst a (hs i) (c i))).obj ≅
      ((ActedSheaf.overFactors p b (hs i) (c i)).tensor
        (ActedSheaf.ofKernel (hs i) (hf i) A K)).obj}
    (hφ : ∀ i, (ActedSheaf.overProduct (hs i) L
      (ActedSheaf.alongFirst a (hs i) (c i))).IsEquivariant
        ((ActedSheaf.overFactors p b (hs i) (c i)).tensor
          (ActedSheaf.ofKernel (hs i) (hf i) A K)) (φ i).hom)
    {p₀ : prod A (prod L (point k)) ⟶ S}
    (hp₀ : p₀ = overFactors p b (point k) ≫ prod.fst S (point k))
    {ε : (colourPullback (prod.snd A (prod L V) ≫ prod.snd L V)).obj P ⟶
      (kernelTensorOver (toPoint V) K A).obj
        ((colourPullback (prod.fst A (prod L (point k)))).obj E ⊗
          (colourPullback p₀).obj ((toSheafColours S).obj N))} (hε : IsDirectImage _ ε) :
    ∃ t' : ∀ i, (M i).obj ⟶ (colourPullback (f i)).obj P,
      IsUniversalInvariant (fun i => (M i).toBase (hf i)) t' ∧
        ∀ i, (colourPullback (prod.snd A (prod L (W i)) ≫ prod.snd L (W i))).map (t' i) ≫
          pullImage (map_map_snd_snd (f i)) ε =
            ActedSheaf.timesKernelArrow (hs i) (c i) (hf i) (φ i) hp₀ (t i) (α i) := by
  have hfq (i) : IsUniversallyLeftAdjointable (f i ≫ toPoint V) :=
    toPoint_ext (toPoint (W i)) (f i ≫ toPoint V) ▸ hW i
  have hKu' (i) : IsUnit (toSkeleton (ActedSheaf.ofKernel (hs i) (hf i) A K).obj) := by
    have h := (hKu i).map (pullbackClass (prod.snd A (prod L (W i))))
    rw [pullbackClass_pullbackClass, ← prod.map_snd (𝟙 A), ← pullbackClass_pullbackClass,
      ← Tori.toSkeleton_colourPullback, ← Tori.toSkeleton_colourPullback] at h
    exact h
  exact exists_isUniversalInvariant_timesFst hs hf hfq hKu'
    (fun i => ActedSheaf.alongFirst a (hs i) (c i))
    (fun i => ActedSheaf.overFactors p b (hs i) (c i)) (fun i => map_map_toPoint (f i))
    (fun i σ => map_map_toPoint (s i σ)) (fun i => prodMap_fst A _)
    (isUniversalInvariant_overFactorsArrow hs c ht hp₀) hφ hA hL K' hΦ E M hα hαs hε

/-- **The torus step, by classes.** -/
theorem exists_isUniversalInvariant_of_class (ha : a ≫ p = 𝟙 A) (ha' : a ≫ b = toPoint A ≫ τ)
    (hK : pullbackClass (prod.lift (toPoint V ≫ τ) (𝟙 V)) (toSkeleton K) = 1)
    (hc : ∀ i, ∃ m : SheafClasses (prod A (W i)), toSkeleton ((toSheafColours _).obj (c i).obj) *
      pullbackClass (prod.map b (f i)) (toSkeleton K) = pullbackClass (prod.map p (𝟙 (W i))) m)
    (hi : ∀ {B : Prestack k} {M N : sheafColours B} (g : (colourPullback (prod.snd L B)).obj M ⟶
      (colourPullback (prod.snd L B)).obj N),
        IsIso ((colourPullback (prod.lift (toPoint B ≫ τ) (𝟙 B))).map g) → IsIso g)
    (hP : IsImageClass (prod.snd S V) (pullbackClass (prod.fst S V)
      (toSkeleton ((toSheafColours S).obj N) * pullbackClass p (toSkeleton E)) *
        pullbackClass (prod.map b (𝟙 V)) (toSkeleton K)) (toSkeleton P)) :
    ∃ t' : ∀ i, (M i).obj ⟶ (colourPullback (f i)).obj P,
      IsUniversalInvariant (fun i => (M i).toBase (hf i)) t' := by
  obtain ⟨ε, hε⟩ := exists_isDirectImage_of_isImageClass (toPoint V) rfl hP
  choose φ hφ using fun i => ActedSheaf.exists_iso_alongFirst τ (hs i) (c i) (hf i) ha ha' hK
    (hc i).choose_spec hi
  obtain ⟨t', h, -⟩ := exists_isUniversalInvariant_overFactors hs hf c ht hKu hW hA hL K' hΦ E M hα
    hαs hφ rfl hε
  exact ⟨t', h⟩

end SatakeTheory.MainEquivalence

end
