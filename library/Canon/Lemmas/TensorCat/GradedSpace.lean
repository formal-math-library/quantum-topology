/-
Finite-dimensional graded vector spaces with associator twisted by a 3-cocycle.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Graded vector spaces with twisted associator

For a field `k`, a group `G` and a 3-cocycle `ω` of `G` with values in the units of `k`, the
finite-dimensional `G`-graded vector spaces over `k` form a monoidal category, with the tensor
product of vector spaces, in which degrees are multiplied, and with the associator that multiplies
`(v ⊗ w) ⊗ u` by `ω g h m` for elements `v`, `w`, `u` of degrees `g`, `h`, `m`.

## Main definitions

* `TensorCat.GradedSpace k ω`: finite-dimensional `G`-graded vector spaces.
* `TensorCat.GradedSpace.monoidalCategory`: their tensor product, with associator `ω`.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct groupCohomology

noncomputable section

namespace TensorCat

/-- A finite-dimensional `G`-graded vector space over the field `k`: a vector space that is the
direct sum of the subspaces `piece g` of its elements of degree `g`, for `g` in `G`.  The cocycle
`ω` enters only the associator of the tensor product of these spaces. -/
structure GradedSpace (k : Type u) [Field k] {G : Type v} [Group G]
    (ω : mulCocycles₃ G kˣ) where
  /-- The vector space. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [finite : Module.Finite k carrier]
  /-- The subspace of the elements of degree `g`. -/
  piece (g : G) : Submodule k carrier
  /-- The space is the direct sum of these subspaces. -/
  isInternal : open scoped Classical in DirectSum.IsInternal piece

namespace GradedSpace

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

instance (V : GradedSpace k ω) : AddCommGroup V.carrier := V.addCommGroup

instance (V : GradedSpace k ω) : Module k V.carrier := V.module

instance (V : GradedSpace k ω) : Module.Finite k V.carrier := V.finite

section Projections

variable (V : GradedSpace k ω) {g h : G} {v : V.carrier}

/-- The linear map on a graded vector space with given values on the elements of each degree. -/
def desc {M : Type*} [AddCommGroup M] [Module k M] (f : ∀ g, V.piece g →ₗ[k] M) :
    V.carrier →ₗ[k] M :=
  open scoped Classical in
  DirectSum.toModule k G M f ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V.piece) V.isInternal).symm

variable {V} in
theorem desc_of_mem {M : Type*} [AddCommGroup M] [Module k M] (f : ∀ g, V.piece g →ₗ[k] M)
    (hv : v ∈ V.piece g) : V.desc f v = f g ⟨v, hv⟩ := by
  classical
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap V.piece) V.isInternal).symm v =
      DirectSum.lof k G (fun i => V.piece i) g ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof V.piece g ⟨v, hv⟩).symm
  rw [desc, LinearMap.comp_apply, LinearEquiv.coe_coe, h, DirectSum.toModule_lof]

variable {V} in
/-- Two linear maps on a graded vector space agree as soon as they agree on homogeneous elements. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module k M] {f f' : V.carrier →ₗ[k] M}
    (h : ∀ g, ∀ v ∈ V.piece g, f v = f' v) : f = f' := by
  classical
  have hle : ⨆ g, V.piece g ≤ LinearMap.eqLocus f f' := iSup_le fun g v hv => h g v hv
  rw [V.isInternal.submodule_iSup_eq_top] at hle
  exact LinearMap.ext fun v => hle Submodule.mem_top

/-- The projection onto the elements of degree `g`. -/
def proj (g : G) : V.carrier →ₗ[k] V.carrier :=
  open scoped Classical in V.desc fun h => if h = g then (V.piece h).subtype else 0

variable {V} in
theorem proj_of_mem (hv : v ∈ V.piece g) : V.proj g v = v := by
  rw [proj, desc_of_mem _ hv, if_pos rfl, Submodule.subtype_apply]

variable {V} in
theorem proj_of_mem_of_ne (hgh : g ≠ h) (hv : v ∈ V.piece g) : V.proj h v = 0 := by
  rw [proj, desc_of_mem _ hv, if_neg hgh, LinearMap.zero_apply]

/-- There are elements of finitely many degrees only. -/
theorem finite_degrees : {g | V.piece g ≠ ⊥}.Finite := by
  classical
  exact WellFoundedGT.finite_ne_bot_of_iSupIndep V.isInternal.submodule_iSupIndep

/-- The degrees of the non-zero elements. -/
def degrees : Finset G := V.finite_degrees.toFinset

variable {V} in
theorem mem_degrees (hv : v ∈ V.piece g) (h0 : v ≠ 0) : g ∈ V.degrees :=
  V.finite_degrees.mem_toFinset.2 fun h => h0 ((Submodule.mem_bot k).1 (h ▸ hv))

variable {V} in
/-- A sum over the projections of an element of degree `g` has only the term of degree `g`. -/
theorem sum_proj_of_mem {M : Type*} [AddCommMonoid M] (f : G → V.carrier → M) (hf : ∀ h, f h 0 = 0)
    (hv : v ∈ V.piece g) : ∑ h ∈ V.degrees, f h (V.proj h v) = f g v := by
  rw [Finset.sum_eq_single g]
  · rw [proj_of_mem hv]
  · intro h _ hgh
    rw [proj_of_mem_of_ne hgh.symm hv, hf]
  · intro hg
    rw [proj_of_mem hv, by_contra fun h0 => hg (mem_degrees hv h0), hf]

theorem proj_mem (g : G) (v : V.carrier) : V.proj g v ∈ V.piece g := by
  have h : (V.piece g).mkQ ∘ₗ V.proj g = 0 := linearMap_ext fun h v hv => by
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    by_cases hgh : h = g
    · rw [proj_of_mem (hgh ▸ hv), ← hgh]
      exact (Submodule.Quotient.mk_eq_zero _).2 hv
    · rw [proj_of_mem_of_ne hgh hv, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h v)

end Projections

omit [Group G] in
/-- A family of subspaces that spans a vector space is a grading of it as soon as there is, for each
degree, a linear map that is the identity on the subspace of this degree and zero on the others. -/
theorem isInternal_of_projections {V : Type*} [AddCommGroup V] [Module k V] [DecidableEq G]
    {p : G → Submodule k V} (π : G → V →ₗ[k] V) (h₁ : ∀ g, ∀ v ∈ p g, π g v = v)
    (h₀ : ∀ g h, g ≠ h → ∀ v ∈ p g, π h v = 0) (h : ⨆ g, p g = ⊤) : DirectSum.IsInternal p := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) h
  rw [Submodule.disjoint_def]
  intro v hv hv'
  have hle : ⨆ (m) (_ : m ≠ n), p m ≤ LinearMap.ker (π n) :=
    iSup₂_le fun m hm w hw => h₀ m n hm w hw
  exact (h₁ n v hv).symm.trans (hle hv')

/-! ### The category -/

/-- A map of graded vector spaces: a linear map that preserves the grading. -/
@[ext]
structure Hom (V W : GradedSpace k ω) where
  /-- The linear map. -/
  toLinearMap : V.carrier →ₗ[k] W.carrier
  /-- It preserves the grading. -/
  mem (g : G) (v : V.carrier) (hv : v ∈ V.piece g) : toLinearMap v ∈ W.piece g

instance : Category (GradedSpace k ω) where
  Hom := Hom
  id V := ⟨LinearMap.id, fun _ _ hv => hv⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun n _ hv => g.mem n _ (f.mem n _ hv)⟩

variable {V W U X : GradedSpace k ω}

@[ext]
theorem hom_ext {f g : V ⟶ W} (h : f.toLinearMap = g.toLinearMap) : f = g := Hom.ext h

@[simp]
theorem id_toLinearMap : (𝟙 V : V ⟶ V).toLinearMap = LinearMap.id := rfl

@[simp]
theorem comp_toLinearMap (f : V ⟶ W) (g : W ⟶ U) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl

variable (V W) in
/-- The linear maps that preserve the grading. -/
def homSubmodule : Submodule k (V.carrier →ₗ[k] W.carrier) where
  carrier := {f | ∀ g, ∀ v ∈ V.piece g, f v ∈ W.piece g}
  add_mem' hf hf' g v hv := (W.piece g).add_mem (hf g v hv) (hf' g v hv)
  zero_mem' g _ _ := (W.piece g).zero_mem
  smul_mem' c _ hf g v hv := (W.piece g).smul_mem c (hf g v hv)

variable (V W) in
/-- The maps of graded vector spaces are the linear maps that preserve the grading. -/
def homEquiv : (V ⟶ W) ≃ homSubmodule V W where
  toFun f := ⟨f.toLinearMap, f.mem⟩
  invFun f := ⟨f.1, f.2⟩

instance : Preadditive (GradedSpace k ω) where
  homGroup V W := (homEquiv V W).addCommGroup
  add_comp _ _ _ _ _ g := hom_ext (LinearMap.ext fun _ => map_add g.toLinearMap _ _)
  comp_add _ _ _ _ _ _ := rfl

instance : Linear k (GradedSpace k ω) where
  homModule V W := (homEquiv V W).module k
  smul_comp _ _ _ _ _ g := hom_ext (LinearMap.ext fun _ => map_smul g.toLinearMap _ _)
  comp_smul _ _ _ _ _ _ := rfl

/-- Maps of graded vector spaces commute with the projections. -/
theorem apply_proj (f : V ⟶ W) (g : G) (v : V.carrier) :
    f.toLinearMap (V.proj g v) = W.proj g (f.toLinearMap v) := by
  have h : f.toLinearMap ∘ₗ V.proj g = W.proj g ∘ₗ f.toLinearMap := linearMap_ext fun h v hv => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hgh : h = g
    · rw [proj_of_mem (hgh ▸ hv), proj_of_mem (hgh ▸ f.mem h v hv)]
    · rw [proj_of_mem_of_ne hgh hv, proj_of_mem_of_ne hgh (f.mem h v hv), map_zero]
  exact LinearMap.congr_fun h v

/-- An isomorphism of vector spaces that preserves the grading. -/
@[simps! hom_toLinearMap]
def isoMk (e : V.carrier ≃ₗ[k] W.carrier) (h : ∀ g, ∀ v ∈ V.piece g, e v ∈ W.piece g) : V ≅ W where
  hom := ⟨e, h⟩
  inv := ⟨e.symm, fun g w hw => by
    have h' : e (V.proj g (e.symm w)) = w := (apply_proj (⟨e, h⟩ : V ⟶ W) g _).trans
      ((congrArg (W.proj g) (e.apply_symm_apply w)).trans (proj_of_mem hw))
    exact Set.mem_of_eq_of_mem (e.eq_symm_apply.2 h').symm (V.proj_mem g _)⟩
  hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply)

/-! ### The tensor product -/

section Tensor

variable (V W) in
/-- The elements of degree `n` of a tensor product: the span of the tensors of homogeneous elements
whose degrees have the product `n`. -/
def tensorPiece (n : G) : Submodule k (V.carrier ⊗[k] W.carrier) :=
  Submodule.span k {t | ∃ g h, g * h = n ∧ ∃ v ∈ V.piece g, ∃ w ∈ W.piece h, v ⊗ₜ[k] w = t}

theorem tmul_mem {g h n : G} (hn : g * h = n) {v : V.carrier} (hv : v ∈ V.piece g) {w : W.carrier}
    (hw : w ∈ W.piece h) : v ⊗ₜ[k] w ∈ tensorPiece V W n :=
  Submodule.subset_span ⟨g, h, hn, v, hv, w, hw, rfl⟩

/-- Two linear maps on a tensor product of graded vector spaces agree as soon as they agree on the
tensors of homogeneous elements. -/
theorem tensor_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f f' : V.carrier ⊗[k] W.carrier →ₗ[k] M}
    (h : ∀ g h, ∀ v ∈ V.piece g, ∀ w ∈ W.piece h, f (v ⊗ₜ w) = f' (v ⊗ₜ w)) : f = f' :=
  TensorProduct.ext (linearMap_ext fun g v hv => linearMap_ext fun g' w hw => h g g' v hv w hw)

/-- A linear map sends the elements of degree `n` of a tensor product into a subspace as soon as it
does so with the tensors of homogeneous elements whose degrees have the product `n`. -/
theorem apply_mem_of_tmul {M : Type*} [AddCommGroup M] [Module k M] {N : Submodule k M} {n : G}
    (f : V.carrier ⊗[k] W.carrier →ₗ[k] M)
    (h : ∀ g h, g * h = n → ∀ v ∈ V.piece g, ∀ w ∈ W.piece h, f (v ⊗ₜ w) ∈ N)
    {t : V.carrier ⊗[k] W.carrier} (ht : t ∈ tensorPiece V W n) : f t ∈ N := by
  have hle : tensorPiece V W n ≤ N.comap f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, g', hg, v, hv, w, hw, rfl⟩
    exact h g g' hg v hv w hw
  exact hle ht

variable (V W) in
theorem isInternal_tensorPiece : open scoped Classical in
    DirectSum.IsInternal (tensorPiece V W) := by
  classical
  let π (n : G) : V.carrier ⊗[k] W.carrier →ₗ[k] V.carrier ⊗[k] W.carrier :=
    TensorProduct.lift (V.desc fun g =>
      (TensorProduct.mk k V.carrier W.carrier).compl₁₂ (V.piece g).subtype (W.proj (g⁻¹ * n)))
  have hπ (n g : G) (v : V.carrier) (hv : v ∈ V.piece g) (w : W.carrier) :
      π n (v ⊗ₜ w) = v ⊗ₜ W.proj (g⁻¹ * n) w := by
    rw [TensorProduct.lift.tmul, desc_of_mem _ hv]
    rfl
  refine isInternal_of_projections π (fun n t ht => ?_) (fun m n h t ht => ?_) ?_
  · refine sub_eq_zero.1 ((Submodule.mem_bot k).1 (apply_mem_of_tmul (π n - LinearMap.id) ?_ ht))
    intro g g' hg v hv w hw
    rw [Submodule.mem_bot, LinearMap.sub_apply, hπ n g v hv, LinearMap.id_apply,
      proj_of_mem (by rwa [← hg, inv_mul_cancel_left]), sub_self]
  · refine (Submodule.mem_bot k).1 (apply_mem_of_tmul (π n) ?_ ht)
    intro g g' hg v hv w hw
    rw [Submodule.mem_bot, hπ n g v hv,
      proj_of_mem_of_ne (fun h' => h (by rw [← hg, h', mul_inv_cancel_left])) hw, tmul_zero]
  · refine eq_top_iff.2 fun t _ => ?_
    have h : (⨆ n, tensorPiece V W n).mkQ = 0 := tensor_ext fun g g' v hv w hw =>
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem (g * g') (tmul_mem rfl hv hw))
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h t)

variable (V W) in
/-- The tensor product of two graded vector spaces. -/
abbrev tensorObj : GradedSpace k ω where
  carrier := V.carrier ⊗[k] W.carrier
  piece := tensorPiece V W
  isInternal := isInternal_tensorPiece V W

/-- The tensor product of two maps of graded vector spaces. -/
def tensorHom {V V' W W' : GradedSpace k ω} (f : V ⟶ V') (g : W ⟶ W') :
    tensorObj V W ⟶ tensorObj V' W' where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  mem _ _ ht := apply_mem_of_tmul _ (fun i j h v hv w hw =>
    tmul_mem h (f.mem i v hv) (g.mem j w hw)) ht

/-- The unit object: the field, in degree `1`. -/
abbrev tensorUnit : GradedSpace k ω where
  carrier := k
  piece g := open scoped Classical in if g = 1 then ⊤ else ⊥
  isInternal := by
    classical
    refine isInternal_of_projections (fun g => if g = 1 then LinearMap.id else 0) ?_ ?_ ?_
    · intro g v hv
      split_ifs at hv ⊢
      · rfl
      · exact ((Submodule.mem_bot k).1 hv).symm
    · intro g h hgh v hv
      by_cases h1 : h = 1
      · rw [if_neg fun hg => hgh (hg.trans h1.symm)] at hv
        rw [(Submodule.mem_bot k).1 hv, map_zero]
      · rw [if_neg h1, LinearMap.zero_apply]
    · exact eq_top_iff.2 (le_iSup_of_le 1 (if_pos rfl).ge)

/-- The linear map that multiplies `(v ⊗ w) ⊗ u` by `c g h m` for elements `v`, `w`, `u` of degrees
`g`, `h`, `m`. -/
def scale (c : G → G → G → kˣ) (V W U : GradedSpace k ω) :
    (tensorObj (tensorObj V W) U).carrier →ₗ[k] (tensorObj (tensorObj V W) U).carrier :=
  ∑ g ∈ V.degrees, ∑ h ∈ W.degrees, ∑ m ∈ U.degrees,
    (c g h m : k) • TensorProduct.map (TensorProduct.map (V.proj g) (W.proj h)) (U.proj m)

theorem scale_tmul (c : G → G → G → kˣ) {g h m : G} {v : V.carrier} (hv : v ∈ V.piece g)
    {w : W.carrier} (hw : w ∈ W.piece h) {u : U.carrier} (hu : u ∈ U.piece m) :
    scale c V W U ((v ⊗ₜ w) ⊗ₜ u) = (c g h m : k) • ((v ⊗ₜ w) ⊗ₜ u) := by
  simp only [scale, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul]
  rw [sum_proj_of_mem (fun i x => ∑ j ∈ W.degrees, ∑ l ∈ U.degrees,
      (c i j l : k) • ((x ⊗ₜ[k] W.proj j w) ⊗ₜ[k] U.proj l u)) (by simp) hv,
    sum_proj_of_mem (fun j x => ∑ l ∈ U.degrees, (c g j l : k) • ((v ⊗ₜ[k] x) ⊗ₜ[k] U.proj l u))
      (by simp) hw,
    sum_proj_of_mem (fun l x => (c g h l : k) • ((v ⊗ₜ[k] w) ⊗ₜ[k] x)) (by simp) hu]

/-- Two linear maps on a tensor product of three graded vector spaces agree as soon as they agree on
the tensors of homogeneous elements. -/
theorem tensor_ext₃ {M : Type*} [AddCommGroup M] [Module k M]
    {f f' : (V.carrier ⊗[k] W.carrier) ⊗[k] U.carrier →ₗ[k] M}
    (h : ∀ g h m, ∀ v ∈ V.piece g, ∀ w ∈ W.piece h, ∀ u ∈ U.piece m,
      f ((v ⊗ₜ w) ⊗ₜ u) = f' ((v ⊗ₜ w) ⊗ₜ u)) : f = f' :=
  TensorProduct.ext (tensor_ext fun g g' v hv w hw => linearMap_ext fun m u hu =>
    h g g' m v hv w hw u hu)

/-- A linear map sends the elements of degree `n` of a tensor product of three graded vector spaces
into a subspace as soon as it does so with the tensors of homogeneous elements. -/
theorem apply_mem_of_tmul₃ {M : Type*} [AddCommGroup M] [Module k M] {N : Submodule k M} {n : G}
    (f : (V.carrier ⊗[k] W.carrier) ⊗[k] U.carrier →ₗ[k] M)
    (hf : ∀ g h m, g * h * m = n → ∀ v ∈ V.piece g, ∀ w ∈ W.piece h, ∀ u ∈ U.piece m,
      f ((v ⊗ₜ w) ⊗ₜ u) ∈ N)
    {t : (V.carrier ⊗[k] W.carrier) ⊗[k] U.carrier} (ht : t ∈ tensorPiece (tensorObj V W) U n) :
    f t ∈ N :=
  apply_mem_of_tmul f (fun _ m hn _ ht u hu => apply_mem_of_tmul
    (f ∘ₗ (TensorProduct.mk k _ U.carrier).flip u) (fun g h hg v hv w hw =>
      hf g h m (by rw [hg, hn]) v hv w hw u hu) ht) ht

theorem scale_comp_scale (c d : G → G → G → kˣ) (hcd : ∀ g h m, c g h m * d g h m = 1) :
    scale c V W U ∘ₗ scale d V W U = LinearMap.id :=
  tensor_ext₃ fun g h m v hv w hw u hu => by
    rw [LinearMap.comp_apply, scale_tmul d hv hw hu, map_smul, scale_tmul c hv hw hu, smul_smul,
      mul_comm, ← Units.val_mul, hcd, Units.val_one, one_smul, LinearMap.id_apply]

/-- The linear isomorphism that takes `(v ⊗ w) ⊗ u` to `ω g h m` times `v ⊗ (w ⊗ u)` for elements
`v`, `w`, `u` of degrees `g`, `h`, `m`. -/
def assocEquiv (V W U : GradedSpace k ω) :
    (tensorObj (tensorObj V W) U).carrier ≃ₗ[k] (tensorObj V (tensorObj W U)).carrier :=
  (LinearEquiv.ofLinearMap (scale ω.1 V W U) (scale (fun g h m => (ω.1 g h m)⁻¹) V W U)
      (scale_comp_scale _ _ fun _ _ _ => mul_inv_cancel _)
      (scale_comp_scale _ _ fun _ _ _ => inv_mul_cancel _) :
    (tensorObj (tensorObj V W) U).carrier ≃ₗ[k] (tensorObj (tensorObj V W) U).carrier) ≪≫ₗ
  TensorProduct.assoc k V.carrier W.carrier U.carrier

theorem assocEquiv_tmul {g h m : G} {v : V.carrier} (hv : v ∈ V.piece g) {w : W.carrier}
    (hw : w ∈ W.piece h) {u : U.carrier} (hu : u ∈ U.piece m) :
    assocEquiv V W U ((v ⊗ₜ w) ⊗ₜ u) = (ω.1 g h m : k) • v ⊗ₜ (w ⊗ₜ u) :=
  (congrArg (TensorProduct.assoc k V.carrier W.carrier U.carrier)
    (scale_tmul ω.1 hv hw hu)).trans (map_smul _ _ _)

/-- The associator: `(v ⊗ w) ⊗ u` goes to `ω g h m` times `v ⊗ (w ⊗ u)` for elements `v`, `w`, `u`
of degrees `g`, `h`, `m`. -/
def associator (V W U : GradedSpace k ω) :
    tensorObj (tensorObj V W) U ≅ tensorObj V (tensorObj W U) :=
  isoMk (assocEquiv V W U) fun _ _ ht =>
    apply_mem_of_tmul₃ (assocEquiv V W U).toLinearMap (fun _ _ _ hn v hv w hw u hu => by
      rw [LinearEquiv.coe_coe, assocEquiv_tmul hv hw hu]
      exact Submodule.smul_mem _ _ (tmul_mem (by rw [← hn, mul_assoc]) hv (tmul_mem rfl hw hu))) ht

/-- The linear automorphism that multiplies the elements of degree `g` by `c g`. -/
def scaleEquiv (c : G → kˣ) (V : GradedSpace k ω) : V.carrier ≃ₗ[k] V.carrier :=
  LinearEquiv.ofLinearMap (V.desc fun g => (c g : k) • (V.piece g).subtype)
    (V.desc fun g => ((c g)⁻¹ : kˣ).1 • (V.piece g).subtype)
    (linearMap_ext fun g v hv => by
      simp [desc_of_mem _ hv])
    (linearMap_ext fun g v hv => by
      simp [desc_of_mem _ hv])

theorem scaleEquiv_of_mem (c : G → kˣ) {g : G} {v : V.carrier} (hv : v ∈ V.piece g) :
    scaleEquiv c V v = (c g : k) • v :=
  desc_of_mem _ hv

theorem mem_tensorUnit {g : G} {a : k} (ha : a ∈ (tensorUnit (ω := ω)).piece g) :
    g = 1 ∨ a = 0 := by
  by_cases hg : g = 1
  · exact Or.inl hg
  · have h : (tensorUnit (ω := ω)).piece g = ⊥ := if_neg hg
    exact Or.inr ((Submodule.mem_bot k).1 (h ▸ ha))

/-- The left unitor: `a ⊗ v` goes to `a v`, divided by `ω 1 1 g` for an element `v` of degree
`g`. -/
def leftUnitor (V : GradedSpace k ω) : tensorObj tensorUnit V ≅ V :=
  isoMk (TensorProduct.lid k V.carrier ≪≫ₗ scaleEquiv (fun g => (ω.1 1 1 g)⁻¹) V) fun _ _ ht =>
    apply_mem_of_tmul (TensorProduct.lid k V.carrier ≪≫ₗ
      scaleEquiv (fun g => (ω.1 1 1 g)⁻¹) V).toLinearMap (fun g h hn a ha v hv => by
        rw [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.lid_tmul, map_smul,
          scaleEquiv_of_mem _ hv]
        obtain rfl | rfl := mem_tensorUnit ha
        · rw [← hn, one_mul]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv)
        · rw [zero_smul]
          exact Submodule.zero_mem _) ht

/-- The right unitor: `v ⊗ a` goes to `a v`, multiplied by `ω g 1 1` for an element `v` of degree
`g`. -/
def rightUnitor (V : GradedSpace k ω) : tensorObj V tensorUnit ≅ V :=
  isoMk (TensorProduct.rid k V.carrier ≪≫ₗ scaleEquiv (fun g => ω.1 g 1 1) V) fun _ _ ht =>
    apply_mem_of_tmul (TensorProduct.rid k V.carrier ≪≫ₗ
      scaleEquiv (fun g => ω.1 g 1 1) V).toLinearMap (fun g h hn v hv a ha => by
        rw [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.rid_tmul, map_smul,
          scaleEquiv_of_mem _ hv]
        obtain rfl | rfl := mem_tensorUnit ha
        · rw [← hn, mul_one]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv)
        · rw [zero_smul]
          exact Submodule.zero_mem _) ht

theorem leftUnitor_tmul (a : k) {g : G} {v : V.carrier} (hv : v ∈ V.piece g) :
    (leftUnitor V).hom.toLinearMap (a ⊗ₜ v) = a • (((ω.1 1 1 g)⁻¹ : kˣ) : k) • v :=
  (map_smul (scaleEquiv (fun g => (ω.1 1 1 g)⁻¹) V) a v).trans
    (congrArg (a • ·) (scaleEquiv_of_mem _ hv))

theorem rightUnitor_tmul (a : k) {g : G} {v : V.carrier} (hv : v ∈ V.piece g) :
    (rightUnitor V).hom.toLinearMap (v ⊗ₜ a) = a • (ω.1 g 1 1 : k) • v :=
  (map_smul (scaleEquiv (fun g => ω.1 g 1 1) V) a v).trans
    (congrArg (a • ·) (scaleEquiv_of_mem _ hv))

instance : MonoidalCategoryStruct (GradedSpace k ω) where
  tensorObj := tensorObj
  whiskerLeft V _ _ f := tensorHom (𝟙 V) f
  whiskerRight f W := tensorHom f (𝟙 W)
  tensorHom := tensorHom
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

theorem id_tensorHom_id (V W : GradedSpace k ω) :
    tensorHom (𝟙 V) (𝟙 W) = 𝟙 (tensorObj V W) :=
  hom_ext TensorProduct.map_id

theorem tensorHom_comp_tensorHom {V₁ V₂ V₃ W₁ W₂ W₃ : GradedSpace k ω} (f₁ : V₁ ⟶ V₂)
    (f₂ : W₁ ⟶ W₂) (g₁ : V₂ ⟶ V₃) (g₂ : W₂ ⟶ W₃) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  hom_ext (TensorProduct.map_comp _ _ _ _).symm

theorem associator_naturality {V₁ V₂ V₃ W₁ W₂ W₃ : GradedSpace k ω} (f₁ : V₁ ⟶ W₁) (f₂ : V₂ ⟶ W₂)
    (f₃ : V₃ ⟶ W₃) : tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator W₁ W₂ W₃).hom =
      (associator V₁ V₂ V₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  refine hom_ext (tensor_ext₃ fun g h m v hv w hw u hu => ?_)
  exact (assocEquiv_tmul (f₁.mem g v hv) (f₂.mem h w hw) (f₃.mem m u hu)).trans
    ((congrArg (tensorHom f₁ (tensorHom f₂ f₃)).toLinearMap (assocEquiv_tmul hv hw hu)).trans
      (map_smul _ _ _)).symm

theorem leftUnitor_naturality {V W : GradedSpace k ω} (f : V ⟶ W) :
    tensorHom (𝟙 tensorUnit) f ≫ (leftUnitor W).hom = (leftUnitor V).hom ≫ f := by
  refine hom_ext (TensorProduct.ext (LinearMap.ext fun a => linearMap_ext fun g v hv => ?_))
  refine (leftUnitor_tmul a (f.mem g v hv)).trans (Eq.trans ?_
    (congrArg f.toLinearMap (leftUnitor_tmul a hv)).symm)
  rw [map_smul, map_smul]

theorem rightUnitor_naturality {V W : GradedSpace k ω} (f : V ⟶ W) :
    tensorHom f (𝟙 tensorUnit) ≫ (rightUnitor W).hom = (rightUnitor V).hom ≫ f := by
  refine hom_ext (TensorProduct.ext (linearMap_ext fun g v hv => LinearMap.ext fun a => ?_))
  refine (rightUnitor_tmul a (f.mem g v hv)).trans (Eq.trans ?_
    (congrArg f.toLinearMap (rightUnitor_tmul a hv)).symm)
  rw [map_smul, map_smul]

theorem pentagon (V W U X : GradedSpace k ω) :
    tensorHom (associator V W U).hom (𝟙 X) ≫ (associator V (tensorObj W U) X).hom ≫
        tensorHom (𝟙 V) (associator W U X).hom =
      (associator (tensorObj V W) U X).hom ≫ (associator V W (tensorObj U X)).hom := by
  refine hom_ext (TensorProduct.ext (tensor_ext₃ fun a b c v hv w hw u hu =>
    linearMap_ext fun d x hx => ?_))
  change TensorProduct.map LinearMap.id (assocEquiv W U X).toLinearMap
      (assocEquiv V (tensorObj W U) X (assocEquiv V W U ((v ⊗ₜ w) ⊗ₜ u) ⊗ₜ x)) =
    assocEquiv V W (tensorObj U X) (assocEquiv (tensorObj V W) U X (((v ⊗ₜ w) ⊗ₜ u) ⊗ₜ x))
  rw [assocEquiv_tmul hv hw hu, assocEquiv_tmul (tmul_mem rfl hv hw) hu hx, map_smul,
    assocEquiv_tmul hv hw (tmul_mem rfl hu hx), ← TensorProduct.smul_tmul', map_smul, map_smul,
    assocEquiv_tmul hv (tmul_mem rfl hw hu) hx, map_smul, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, assocEquiv_tmul hw hu hx, TensorProduct.tmul_smul, LinearMap.id_apply,
    smul_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
    ← mem_mulCocycles₃.1 ω.2 a b c d]

theorem triangle (V W : GradedSpace k ω) :
    (associator V tensorUnit W).hom ≫ tensorHom (𝟙 V) (leftUnitor W).hom =
      tensorHom (rightUnitor V).hom (𝟙 W) := by
  refine hom_ext (TensorProduct.ext (TensorProduct.ext (linearMap_ext fun g v hv =>
    LinearMap.ext fun a => linearMap_ext fun h w hw => ?_)))
  have ha : a ∈ (tensorUnit (ω := ω)).piece 1 :=
    (if_pos rfl : (tensorUnit (ω := ω)).piece 1 = ⊤).ge Submodule.mem_top
  change TensorProduct.map LinearMap.id (leftUnitor W).hom.toLinearMap
      (assocEquiv V tensorUnit W ((v ⊗ₜ a) ⊗ₜ w)) =
    TensorProduct.map (rightUnitor V).hom.toLinearMap LinearMap.id ((v ⊗ₜ a) ⊗ₜ w)
  rw [assocEquiv_tmul hv ha hw, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    leftUnitor_tmul a hw, rightUnitor_tmul a hv, ← TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_comm,
    smul_smul (ω.1 g 1 h : k), ← Units.val_mul, IsMulCocycle₃B.map_one_mid ω.2 g h,
    mul_inv_cancel_right]
  rfl

/-- **The monoidal category `Vec_G^ω`** of finite-dimensional `G`-graded vector spaces: the tensor
product is that of vector spaces, with the products of the degrees, and the associator takes
`(v ⊗ w) ⊗ u` to `ω g h m` times `v ⊗ (w ⊗ u)` for elements `v`, `w`, `u` of degrees `g`, `h`,
`m`. -/
instance monoidalCategory : MonoidalCategory (GradedSpace k ω) :=
  MonoidalCategory.ofTensorHom (id_tensorHom_id := id_tensorHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom)
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := pentagon) (triangle := triangle)

end Tensor

end GradedSpace

end TensorCat
