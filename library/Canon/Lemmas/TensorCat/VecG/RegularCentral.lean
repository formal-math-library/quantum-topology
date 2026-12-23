/-
Two objects of the Drinfeld centre of graded vector spaces: the functions on the group and
the group algebra with the conjugation action.
-/
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple

/-!
# The regular and the adjoint object of the centre of `Vec_G`

Let `G` be a finite group and `k` a commutative ring. In the matrix model `VecG k 1` of
`G`-graded vector spaces with trivial associator, this file gives two objects of the Drinfeld
centre and the morphisms of the centre between them that are used to study module categories
over `VecG k 1`.

* `TensorCat.VecG.regCenter`: the functions on `G`. The object `regObj` has a basis vector
  `g` of degree `1` for every `g : G`; the half-braiding with an object `U` sends `(g, i)` to
  `(i, g * deg i)`.
* `TensorCat.VecG.adCenter`: the group algebra with the conjugation action. The object
  `adObj` has a basis vector `y` of degree `y` for every `y : G`; the half-braiding with `U`
  sends `(y, i)` to `(i, (deg i)⁻¹ * y * deg i)`.
* `regCounit`, `regComul`, `regTransl`: the counit (sum of the coordinates), the diagonal and
  the left translations of the functions on `G`, morphisms of the centre; `adMul`: the
  multiplication of the group algebra, a morphism of the centre.
* `regIncl`, `regProj`, `adIncl`, `adProj`: the inclusions and projections of the summands
  in `VecG k 1` (they are not morphisms of the centre), and the values of the morphisms above
  and of the half-braidings on them.
-/

open CategoryTheory MonoidalCategory

universe u

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [CommRing k] {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-! ### The functions on the group -/

/-- The object of `VecG k 1` with a basis vector of degree `1` for every element of `G`: the
functions on `G`, a direct sum of copies of the unit object. -/
abbrev regObj (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    VecG k (1 : mulCocycles₃ G kˣ) :=
  trivObj k G G

/-- The bijection of bases under the half-braiding of the functions on `G`: `(g, i)` goes to
`(i, g * deg i)`. -/
def regEquiv (U : VecG k (1 : mulCocycles₃ G kˣ)) : G × U.ι ≃ U.ι × G where
  toFun p := (p.2, p.1 * U.deg p.2)
  invFun q := (q.2 * (U.deg q.1)⁻¹, q.1)
  left_inv p := by simp
  right_inv q := by simp

/-- The bijection of bases under the half-braiding of the functions on `G` preserves degrees. -/
theorem degPreserving_regEquiv (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving (regObj k G ⊗ U) (U ⊗ regObj k G) (regEquiv U) :=
  fun p => (mul_one (U.deg p.2)).trans (one_mul (U.deg p.2)).symm

/-- The half-braiding isomorphism of the functions on `G` with an object `U`: the basis
vector `(g, i)` goes to `(i, g * deg i)`. -/
def regSwap (U : VecG k (1 : mulCocycles₃ G kˣ)) : regObj k G ⊗ U ≅ U ⊗ regObj k G :=
  monoIso (regEquiv U) (degPreserving_regEquiv U) (fun _ => 1)

/-- The matrix of the half-braiding of the functions on `G` followed by a morphism. -/
theorem mat_regSwap_hom_comp (U : VecG k (1 : mulCocycles₃ G kˣ))
    {W : VecG k (1 : mulCocycles₃ G kˣ)} (f : U ⊗ regObj k G ⟶ W) (p : G × U.ι) (w : W.ι) :
    mat ((regSwap U).hom ≫ f) p w = mat f (p.2, p.1 * U.deg p.2) w := by
  rw [regSwap, monoIso_hom, mat_mono_comp]
  simp
  rfl

/-- The matrix of a morphism followed by the half-braiding of the functions on `G`. -/
theorem mat_comp_regSwap_hom (U : VecG k (1 : mulCocycles₃ G kˣ))
    {W : VecG k (1 : mulCocycles₃ G kˣ)} (f : W ⟶ regObj k G ⊗ U) (w : W.ι) (q : U.ι × G) :
    mat (f ≫ (regSwap U).hom) w q = mat f w (q.2 * (U.deg q.1)⁻¹, q.1) := by
  rw [regSwap, monoIso_hom, mat_comp_mono]
  simp
  rfl

/-- The half-braiding of the functions on `G` is natural. -/
theorem regSwap_natural {U U' : VecG k (1 : mulCocycles₃ G kˣ)} (f : U ⟶ U') :
    regObj k G ◁ f ≫ (regSwap U').hom = (regSwap U).hom ≫ f ▷ regObj k G := by
  apply hom_ext
  rintro ⟨g, i⟩ ⟨j, h⟩
  rw [mat_comp_regSwap_hom, mat_regSwap_hom_comp, mat_whiskerRight, mat_whiskerLeft]
  by_cases hd : U.deg i = U'.deg j
  · simp only [hd]
    by_cases hh : g * U'.deg j = h
    · subst hh
      simp
    · have : g ≠ h * (U'.deg j)⁻¹ := fun e => hh (by rw [e]; simp)
      simp [hh, this]
  · simp [mat_eq_zero f hd]

/-- The half-braiding of the functions on `G` with a tensor product. -/
theorem regSwap_tensor (U U' : VecG k (1 : mulCocycles₃ G kˣ)) :
    (regSwap (U ⊗ U')).hom =
      (α_ (regObj k G) U U').inv ≫ (regSwap U).hom ▷ U' ≫
        (α_ U (regObj k G) U').hom ≫ U ◁ (regSwap U').hom ≫
          (α_ U U' (regObj k G)).inv := by
  simp only [regSwap, monoIso_hom, associator_hom_eq, associator_inv_eq]
  rw [mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono]
  refine mono_congr (fun p => ?_) (fun _ => by simp)
  obtain ⟨g, i, j⟩ := p
  change ((i, j), g * (U.deg i * U'.deg j)) = ((i, j), g * U.deg i * U'.deg j)
  rw [mul_assoc]

/-- The half-braiding of the functions on `G`: `(g, i) ↦ (i, g * deg i)`. -/
def regHalfBraiding (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] : HalfBraiding (regObj k G) where
  β U := regSwap U
  monoidal U U' := regSwap_tensor U U'
  naturality f := regSwap_natural f

/-- The functions on `G`, an object of the Drinfeld centre of `VecG k 1`. -/
def regCenter (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    Center (VecG k (1 : mulCocycles₃ G kˣ)) :=
  ⟨regObj k G, regHalfBraiding k G⟩

/-! ### The group algebra with the conjugation action -/

/-- The object of `VecG k 1` with a basis vector of degree `y` for every `y : G`: the group
algebra of `G` with its grading, the direct sum of all the objects `δ_y`. -/
abbrev adObj (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    VecG k (1 : mulCocycles₃ G kˣ) :=
  Obj.of k 1 G id

/-- The bijection of bases under the half-braiding of the group algebra: `(y, i)` goes to
`(i, (deg i)⁻¹ * y * deg i)`. -/
def adEquiv (U : VecG k (1 : mulCocycles₃ G kˣ)) : G × U.ι ≃ U.ι × G where
  toFun p := (p.2, (U.deg p.2)⁻¹ * p.1 * U.deg p.2)
  invFun q := (U.deg q.1 * q.2 * (U.deg q.1)⁻¹, q.1)
  left_inv p := by simp [mul_assoc]
  right_inv q := by simp [mul_assoc]

/-- The bijection of bases under the half-braiding of the group algebra preserves degrees. -/
theorem degPreserving_adEquiv (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving (adObj k G ⊗ U) (U ⊗ adObj k G) (adEquiv U) := fun p => by
  change U.deg p.2 * ((U.deg p.2)⁻¹ * p.1 * U.deg p.2) = p.1 * U.deg p.2
  group

/-- The half-braiding isomorphism of the group algebra with an object `U`: the basis vector
`(y, i)` goes to `(i, (deg i)⁻¹ * y * deg i)`. -/
def adSwap (U : VecG k (1 : mulCocycles₃ G kˣ)) : adObj k G ⊗ U ≅ U ⊗ adObj k G :=
  monoIso (adEquiv U) (degPreserving_adEquiv U) (fun _ => 1)

/-- The matrix of the half-braiding of the group algebra followed by a morphism. -/
theorem mat_adSwap_hom_comp (U : VecG k (1 : mulCocycles₃ G kˣ))
    {W : VecG k (1 : mulCocycles₃ G kˣ)} (f : U ⊗ adObj k G ⟶ W) (p : G × U.ι) (w : W.ι) :
    mat ((adSwap U).hom ≫ f) p w = mat f (p.2, (U.deg p.2)⁻¹ * p.1 * U.deg p.2) w := by
  rw [adSwap, monoIso_hom, mat_mono_comp]
  simp
  rfl

/-- The matrix of a morphism followed by the half-braiding of the group algebra. -/
theorem mat_comp_adSwap_hom (U : VecG k (1 : mulCocycles₃ G kˣ))
    {W : VecG k (1 : mulCocycles₃ G kˣ)} (f : W ⟶ adObj k G ⊗ U) (w : W.ι) (q : U.ι × G) :
    mat (f ≫ (adSwap U).hom) w q = mat f w (U.deg q.1 * q.2 * (U.deg q.1)⁻¹, q.1) := by
  rw [adSwap, monoIso_hom, mat_comp_mono]
  simp
  rfl

/-- The half-braiding of the group algebra is natural. -/
theorem adSwap_natural {U U' : VecG k (1 : mulCocycles₃ G kˣ)} (f : U ⟶ U') :
    adObj k G ◁ f ≫ (adSwap U').hom = (adSwap U).hom ≫ f ▷ adObj k G := by
  apply hom_ext
  rintro ⟨y, i⟩ ⟨j, z⟩
  rw [mat_comp_adSwap_hom, mat_adSwap_hom_comp, mat_whiskerRight, mat_whiskerLeft]
  by_cases hd : U.deg i = U'.deg j
  · simp only [hd]
    by_cases hh : (U'.deg j)⁻¹ * y * U'.deg j = z
    · subst hh
      simp [mul_assoc]
    · have : y ≠ U'.deg j * z * (U'.deg j)⁻¹ := fun e => hh (by rw [e]; simp [mul_assoc])
      simp [hh, this]
  · simp [mat_eq_zero f hd]

/-- The half-braiding of the group algebra with a tensor product. -/
theorem adSwap_tensor (U U' : VecG k (1 : mulCocycles₃ G kˣ)) :
    (adSwap (U ⊗ U')).hom =
      (α_ (adObj k G) U U').inv ≫ (adSwap U).hom ▷ U' ≫
        (α_ U (adObj k G) U').hom ≫ U ◁ (adSwap U').hom ≫
          (α_ U U' (adObj k G)).inv := by
  simp only [adSwap, monoIso_hom, associator_hom_eq, associator_inv_eq]
  rw [mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono]
  refine mono_congr (fun p => ?_) (fun _ => by simp)
  obtain ⟨y, i, j⟩ := p
  change ((i, j), (U.deg i * U'.deg j)⁻¹ * y * (U.deg i * U'.deg j)) =
    ((i, j), (U'.deg j)⁻¹ * ((U.deg i)⁻¹ * y * U.deg i) * U'.deg j)
  simp [mul_assoc]

/-- The half-braiding of the group algebra: `(y, i) ↦ (i, (deg i)⁻¹ * y * deg i)`. -/
def adHalfBraiding (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] : HalfBraiding (adObj k G) where
  β U := adSwap U
  monoidal U U' := adSwap_tensor U U'
  naturality f := adSwap_natural f

/-- The group algebra of `G` with the conjugation action, an object of the Drinfeld centre of
`VecG k 1`. -/
def adCenter (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    Center (VecG k (1 : mulCocycles₃ G kˣ)) :=
  ⟨adObj k G, adHalfBraiding k G⟩

/-! ### The summands -/

/-- The inclusion of the copy of the unit object at `g` into the functions on `G`. -/
def regIncl (g : G) : 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)) ⟶ regObj k G :=
  ofMat (Matrix.of fun _ h => if g = h then 1 else 0) (fun _ _ h => absurd rfl h)

/-- The projection of the functions on `G` to the copy of the unit object at `g`. -/
def regProj (g : G) : regObj k G ⟶ 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)) :=
  ofMat (Matrix.of fun h _ => if h = g then 1 else 0) (fun _ _ h => absurd rfl h)

/-- The matrix of the inclusion of the summand at `g` of the functions on `G`. -/
theorem mat_regIncl (g h : G) (u : PUnit) :
    mat (regIncl (k := k) g) u h = if g = h then 1 else 0 := rfl

/-- The matrix of the projection to the summand at `g` of the functions on `G`. -/
theorem mat_regProj (g h : G) (u : PUnit) :
    mat (regProj (k := k) g) h u = if h = g then 1 else 0 := rfl

/-- The inclusions and projections of the functions on `G` are orthonormal. -/
theorem regIncl_regProj (g h : G) :
    regIncl (k := k) g ≫ regProj h = if g = h then 𝟙 _ else 0 := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_comp_apply]
  simp only [mat_regIncl, mat_regProj]
  by_cases hgh : g = h
  · subst hgh
    simp [mat_id_apply]
  · rw [if_neg hgh, mat_zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : g = x
    · subst hx
      simp [hgh]
    · simp [hx]

/-- The summands exhaust the functions on `G`. -/
theorem sum_regProj_regIncl : ∑ g : G, regProj (k := k) g ≫ regIncl g = 𝟙 (regObj k G) := by
  apply hom_ext
  intro i j
  have key : ∀ l : G, mat (regProj (k := k) l ≫ regIncl l) i j =
      if i = l then (if l = j then 1 else 0) else 0 := fun l => by
    rw [mat_comp_apply]
    change (∑ x : PUnit, mat (regProj (k := k) l) i x * mat (regIncl (k := k) l) x j) = _
    rw [Fintype.sum_unique, mat_regProj, mat_regIncl]
    split_ifs <;> simp
  rw [mat_sum_apply, mat_id_apply, Finset.sum_congr rfl fun l _ => key l,
    Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ i)]

/-- The inclusion of `δ_y` into the group algebra. -/
def adIncl (y : G) : single k (1 : mulCocycles₃ G kˣ) y ⟶ adObj k G :=
  ofMat (Matrix.of fun _ z => if y = z then 1 else 0) (fun _ _ h => if_neg h)

/-- The projection of the group algebra to `δ_y`. -/
def adProj (y : G) : adObj k G ⟶ single k (1 : mulCocycles₃ G kˣ) y :=
  ofMat (Matrix.of fun z _ => if z = y then 1 else 0) (fun _ _ h => if_neg h)

/-- The matrix of the inclusion of `δ_y` into the group algebra. -/
theorem mat_adIncl (y z : G) (u : PUnit) :
    mat (adIncl (k := k) y) u z = if y = z then 1 else 0 := rfl

/-- The matrix of the projection of the group algebra to `δ_y`. -/
theorem mat_adProj (y z : G) (u : PUnit) :
    mat (adProj (k := k) y) z u = if z = y then 1 else 0 := rfl

/-- A summand of the group algebra is a retract. -/
theorem adIncl_adProj (y : G) : adIncl (k := k) y ≫ adProj y = 𝟙 _ := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_comp_apply]
  simp only [mat_adIncl, mat_adProj]
  simp [mat_id_apply]

/-- The summands exhaust the group algebra. -/
theorem sum_adProj_adIncl : ∑ y : G, adProj (k := k) y ≫ adIncl y = 𝟙 (adObj k G) := by
  apply hom_ext
  intro i j
  have key : ∀ l : G, mat (adProj (k := k) l ≫ adIncl l) i j =
      if i = l then (if l = j then 1 else 0) else 0 := fun l => by
    rw [mat_comp_apply]
    change (∑ x : PUnit, mat (adProj (k := k) l) i x * mat (adIncl (k := k) l) x j) = _
    rw [Fintype.sum_unique, mat_adProj, mat_adIncl]
    split_ifs <;> simp
  rw [mat_sum_apply, mat_id_apply, Finset.sum_congr rfl fun l _ => key l,
    Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ i)]

/-! ### Isomorphisms between products of the objects `δ_g` -/

/-- The isomorphism `δ_x ⊗ δ_y ≅ δ_{xy}`. -/
def singleMul (k : Type u) [CommRing k] {G : Type} [Group G] (x y : G) :
    single k (1 : mulCocycles₃ G kˣ) x ⊗ single k (1 : mulCocycles₃ G kˣ) y ≅
      single k (1 : mulCocycles₃ G kˣ) (x * y) :=
  monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1)

/-- The isomorphism `δ_z ⊗ δ_x ≅ δ_x ⊗ δ_{x⁻¹zx}`. -/
def singleConj (k : Type u) [CommRing k] {G : Type} [Group G] (z x : G) :
    single k (1 : mulCocycles₃ G kˣ) z ⊗ single k (1 : mulCocycles₃ G kˣ) x ≅
      single k (1 : mulCocycles₃ G kˣ) x ⊗ single k (1 : mulCocycles₃ G kˣ) (x⁻¹ * z * x) :=
  monoIso (Equiv.refl (PUnit × PUnit)) (fun _ => by
    change x * (x⁻¹ * z * x) = z * x
    group) (fun _ => 1)

/-! ### Morphisms of the centre -/

omit [Fintype G] [DecidableEq G] in
/-- The trivial cocycle has all its values equal to `1`. -/
private theorem one_cocycle_val (a b c : G) :
    (((1 : mulCocycles₃ G kˣ).1 a b c : kˣ) : k) = 1 := rfl

omit [Fintype G] [DecidableEq G] in
/-- The inverse of a value of the trivial cocycle is `1`. -/
private theorem one_cocycle_inv_val (a b c : G) :
    ((((1 : mulCocycles₃ G kˣ).1 a b c)⁻¹ : kˣ) : k) = 1 := by
  change (((1 : kˣ)⁻¹ : kˣ) : k) = 1
  simp

/-- A morphism from the functions on `G` to the unit object all of whose matrix entries are
`1` commutes with the half-braidings. -/
private theorem regCounit_comm (c : regObj k G ⟶ 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))
    (hc : ∀ g u, mat c g u = 1) (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    c ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = (regSwap U).hom ≫ U ◁ c := by
  apply hom_ext
  rintro ⟨g, i⟩ ⟨j, u⟩
  rw [← Category.assoc, mat_comp_rightUnitor_inv, mat_comp_leftUnitor_hom, mat_whiskerRight,
    mat_regSwap_hom_comp, mat_whiskerLeft, hc, hc, one_cocycle_inv_val, one_cocycle_inv_val]
  simp

/-- The counit of the functions on `G`, the sum of the coordinates, a morphism of the
centre. -/
noncomputable def regCounit (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] : regCenter k G ⟶ 𝟙_ (Center (VecG k (1 : mulCocycles₃ G kˣ))) where
  f := ofMat (X := regObj k G) (Y := 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))
    (Matrix.of fun _ _ => 1) (fun _ _ h => absurd rfl h)
  comm U := regCounit_comm _ (fun _ _ => rfl) U

/-- A composite with the half-braiding of the tensor square of the functions on `G` on the
right, in matrix entries: the basis vector `((g, g'), i)` goes to
`(i, (g * deg i, g' * deg i))`. -/
private theorem mat_comp_regSwap_square (U : VecG k (1 : mulCocycles₃ G kˣ))
    {W : VecG k (1 : mulCocycles₃ G kˣ)} (f : W ⟶ (regObj k G ⊗ regObj k G) ⊗ U) (w : W.ι)
    (q : U.ι × G × G) :
    mat (f ≫ (α_ (regObj k G) (regObj k G) U).hom ≫ regObj k G ◁ (regSwap U).hom ≫
        (α_ (regObj k G) U (regObj k G)).inv ≫ (regSwap U).hom ▷ regObj k G ≫
          (α_ U (regObj k G) (regObj k G)).hom) w q =
      mat f w ((q.2.1 * (U.deg q.1)⁻¹, q.2.2 * (U.deg q.1)⁻¹), q.1) := by
  simp only [regSwap, monoIso_hom, associator_hom_eq, associator_inv_eq]
  rw [mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono, mat_comp_mono]
  change mat f w ((q.2.1 * (U.deg q.1)⁻¹, q.2.2 * (U.deg q.1)⁻¹), q.1) * _ = _
  simp

/-- A morphism from the functions on `G` to their tensor square whose matrix is that of the
diagonal commutes with the half-braidings. -/
private theorem regComul_comm (c : regObj k G ⟶ regObj k G ⊗ regObj k G)
    (hc : ∀ (g : G) (p : G × G), mat c g p = if g = p.1 ∧ g = p.2 then 1 else 0)
    (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    c ▷ U ≫ (α_ (regObj k G) (regObj k G) U).hom ≫ regObj k G ◁ (regSwap U).hom ≫
        (α_ (regObj k G) U (regObj k G)).inv ≫ (regSwap U).hom ▷ regObj k G ≫
          (α_ U (regObj k G) (regObj k G)).hom =
      (regSwap U).hom ≫ U ◁ c := by
  apply hom_ext
  rintro ⟨g, i⟩ ⟨j, h, h'⟩
  rw [mat_comp_regSwap_square, mat_regSwap_hom_comp, mat_whiskerLeft, mat_whiskerRight, hc, hc]
  by_cases hij : i = j
  · subst hij
    simp [eq_mul_inv_iff_mul_eq]
  · simp [hij]

/-- The comultiplication of the functions on `G`, the diagonal `g ↦ (g, g)`, a morphism of
the centre. -/
noncomputable def regComul (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] : regCenter k G ⟶ regCenter k G ⊗ regCenter k G where
  f := ofMat (X := regObj k G) (Y := regObj k G ⊗ regObj k G)
    (Matrix.of fun (g : G) (p : G × G) => if g = p.1 ∧ g = p.2 then 1 else 0)
    (fun _ _ h => absurd (mul_one 1).symm h)
  comm U := regComul_comm _ (fun _ _ => rfl) U

/-- An endomorphism of the functions on `G` whose matrix is that of the left translation by
`b` commutes with the half-braidings. -/
private theorem regTransl_comm (b : G) (c : regObj k G ⟶ regObj k G)
    (hc : ∀ g h : G, mat c g h = if b * g = h then 1 else 0)
    (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    c ▷ U ≫ (regSwap U).hom = (regSwap U).hom ≫ U ◁ c := by
  apply hom_ext
  rintro ⟨g, i⟩ ⟨j, h⟩
  rw [mat_comp_regSwap_hom, mat_regSwap_hom_comp, mat_whiskerRight, mat_whiskerLeft, hc, hc]
  by_cases hij : i = j
  · subst hij
    simp [eq_mul_inv_iff_mul_eq, mul_assoc]
  · simp [hij]

/-- The left translation by `b` of the functions on `G`, `g ↦ b * g`, a morphism of the
centre. -/
noncomputable def regTransl (b : G) : regCenter k G ⟶ regCenter k G where
  f := mono (X := regObj k G) (Y := regObj k G) (Equiv.mulLeft b) (fun _ => rfl) (fun _ => 1)
  comm U := regTransl_comm b _ (fun _ _ => rfl) U

/-- A composite with the half-braiding of the tensor square of the group algebra on the
left, in matrix entries: the basis vector `((y, y'), i)` goes to
`(i, ((deg i)⁻¹ * y * deg i, (deg i)⁻¹ * y' * deg i))`. -/
private theorem mat_adSwap_square_comp (U : VecG k (1 : mulCocycles₃ G kˣ))
    {W : VecG k (1 : mulCocycles₃ G kˣ)} (f : U ⊗ adObj k G ⊗ adObj k G ⟶ W)
    (p : (G × G) × U.ι) (w : W.ι) :
    mat (((α_ (adObj k G) (adObj k G) U).hom ≫ adObj k G ◁ (adSwap U).hom ≫
        (α_ (adObj k G) U (adObj k G)).inv ≫ (adSwap U).hom ▷ adObj k G ≫
          (α_ U (adObj k G) (adObj k G)).hom) ≫ f) p w =
      mat f (p.2, (U.deg p.2)⁻¹ * p.1.1 * U.deg p.2, (U.deg p.2)⁻¹ * p.1.2 * U.deg p.2) w := by
  simp only [adSwap, monoIso_hom, associator_hom_eq, associator_inv_eq]
  rw [mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono, mat_mono_comp]
  change _ * mat f (p.2, (U.deg p.2)⁻¹ * p.1.1 * U.deg p.2,
    (U.deg p.2)⁻¹ * p.1.2 * U.deg p.2) w = _
  simp

/-- A morphism from the tensor square of the group algebra to the group algebra whose matrix
is that of the multiplication commutes with the half-braidings. -/
private theorem adMul_comm (c : adObj k G ⊗ adObj k G ⟶ adObj k G)
    (hc : ∀ (p : G × G) (z : G), mat c p z = if p.1 * p.2 = z then 1 else 0)
    (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    c ▷ U ≫ (adSwap U).hom =
      ((α_ (adObj k G) (adObj k G) U).hom ≫ adObj k G ◁ (adSwap U).hom ≫
        (α_ (adObj k G) U (adObj k G)).inv ≫ (adSwap U).hom ▷ adObj k G ≫
          (α_ U (adObj k G) (adObj k G)).hom) ≫ U ◁ c := by
  apply hom_ext
  rintro ⟨⟨y, y'⟩, i⟩ ⟨j, z⟩
  rw [mat_comp_adSwap_hom, mat_adSwap_square_comp, mat_whiskerRight, mat_whiskerLeft, hc, hc]
  by_cases hij : i = j
  · subst hij
    have hiff : y * y' = U.deg i * z * (U.deg i)⁻¹ ↔
        (U.deg i)⁻¹ * y * U.deg i * ((U.deg i)⁻¹ * y' * U.deg i) = z := by
      constructor
      · intro h
        have h' : (U.deg i)⁻¹ * y * U.deg i * ((U.deg i)⁻¹ * y' * U.deg i) =
            (U.deg i)⁻¹ * (y * y') * U.deg i := by group
        rw [h', h]
        group
      · rintro rfl
        group
    simp [hiff]
  · simp [hij]

/-- The multiplication of the group algebra, `(y, y') ↦ y * y'`, a morphism of the centre. -/
noncomputable def adMul (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] : adCenter k G ⊗ adCenter k G ⟶ adCenter k G where
  f := ofMat (X := adObj k G ⊗ adObj k G) (Y := adObj k G)
    (Matrix.of fun (p : G × G) (z : G) => if p.1 * p.2 = z then 1 else 0)
    (fun _ _ h => if_neg h)
  comm U := adMul_comm _ (fun _ _ => rfl) U

/-! ### Values on the summands -/

omit [Fintype G] [DecidableEq G] in
/-- The entries of the isomorphism `δ_x ⊗ δ_y ≅ δ_{xy}` are equal to `1`. -/
private theorem mat_singleMul_hom (x y : G) (p : PUnit × PUnit) (u : PUnit) :
    mat (singleMul k x y).hom p u = 1 := by
  change (if (Equiv.prodPUnit PUnit) p = u then ((1 : kˣ) : k) else 0) = 1
  rw [if_pos (Subsingleton.elim _ _), Units.val_one]

omit [Fintype G] [DecidableEq G] in
/-- The entries of the isomorphism `δ_z ⊗ δ_x ≅ δ_x ⊗ δ_{x⁻¹zx}` are equal to `1`. -/
private theorem mat_singleConj_hom (z x : G) (p q : PUnit × PUnit) :
    mat (singleConj k z x).hom p q = 1 := by
  change (if (Equiv.refl (PUnit × PUnit)) p = q then ((1 : kˣ) : k) else 0) = 1
  rw [if_pos (Subsingleton.elim _ _), Units.val_one]

omit [Fintype G] [DecidableEq G] in
/-- A composite with the isomorphism `δ_x ⊗ δ_y ≅ δ_{xy}` on the left, in matrix entries. -/
private theorem mat_singleMul_hom_comp (x y : G) {W : VecG k (1 : mulCocycles₃ G kˣ)}
    (f : single k (1 : mulCocycles₃ G kˣ) (x * y) ⟶ W) (p : PUnit × PUnit) (w : W.ι) :
    mat ((singleMul k x y).hom ≫ f) p w = mat f PUnit.unit w := by
  rw [mat_comp_apply]
  refine (Fintype.sum_eq_single PUnit.unit ?_).trans ?_
  · rintro ⟨⟩ h
    exact absurd rfl h
  · rw [mat_singleMul_hom, one_mul]

omit [Fintype G] [DecidableEq G] in
/-- A composite with the isomorphism `δ_z ⊗ δ_x ≅ δ_x ⊗ δ_{x⁻¹zx}` on the left, in matrix
entries. -/
private theorem mat_singleConj_hom_comp (z x : G) {W : VecG k (1 : mulCocycles₃ G kˣ)}
    (f : single k (1 : mulCocycles₃ G kˣ) x ⊗ single k (1 : mulCocycles₃ G kˣ) (x⁻¹ * z * x) ⟶
      W) (p : PUnit × PUnit) (w : W.ι) :
    mat ((singleConj k z x).hom ≫ f) p w = mat f (PUnit.unit, PUnit.unit) w := by
  rw [mat_comp_apply]
  refine (Fintype.sum_eq_single (PUnit.unit, PUnit.unit) ?_).trans ?_
  · rintro ⟨⟨⟩, ⟨⟩⟩ h
    exact absurd rfl h
  · rw [mat_singleConj_hom, one_mul]

omit [Fintype G] [DecidableEq G] in
/-- A composite with the isomorphism `δ_z ⊗ δ_x ≅ δ_x ⊗ δ_{x⁻¹zx}` on the right, in matrix
entries. -/
private theorem mat_comp_singleConj_hom (z x : G) {W : VecG k (1 : mulCocycles₃ G kˣ)}
    (f : W ⟶ single k (1 : mulCocycles₃ G kˣ) z ⊗ single k (1 : mulCocycles₃ G kˣ) x)
    (w : W.ι) (q : PUnit × PUnit) :
    mat (f ≫ (singleConj k z x).hom) w q = mat f w (PUnit.unit, PUnit.unit) := by
  rw [mat_comp_apply]
  refine (Fintype.sum_eq_single (PUnit.unit, PUnit.unit) ?_).trans ?_
  · rintro ⟨⟨⟩, ⟨⟩⟩ h
    exact absurd rfl h
  · rw [mat_singleConj_hom, mul_one]

/-- The counit is the sum of the projections. -/
theorem regCounit_f : (regCounit k G).f = ∑ g : G, regProj g := by
  have key : ∀ c : regObj k G ⟶ 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)),
      (∀ g u, mat c g u = 1) → c = ∑ g : G, regProj g := by
    intro c hc
    apply hom_ext
    intro g u
    rw [hc, mat_sum_apply]
    simp [mat_regProj]
  exact key _ (fun _ _ => rfl)

/-- A left translation moves the summands. -/
theorem regIncl_regTransl (b g : G) :
    regIncl g ≫ (regTransl (k := k) b).f = regIncl (b * g) := by
  have key : ∀ c : regObj k G ⟶ regObj k G,
      (∀ g h, mat c g h = if b * g = h then 1 else 0) → regIncl g ≫ c = regIncl (b * g) := by
    intro c hc
    apply hom_ext
    intro u h
    rw [mat_comp_apply]
    simp only [mat_regIncl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, hc]
  exact key _ (fun _ _ => rfl)

/-- A left translation moves the projections. -/
theorem regTransl_regProj (b h : G) :
    (regTransl (k := k) b).f ≫ regProj h = regProj (b⁻¹ * h) := by
  have key : ∀ c : regObj k G ⟶ regObj k G,
      (∀ g h, mat c g h = if b * g = h then 1 else 0) →
        c ≫ regProj h = regProj (b⁻¹ * h) := by
    intro c hc
    apply hom_ext
    intro g u
    rw [mat_comp_apply]
    simp [hc, mat_regProj, eq_inv_mul_iff_mul_eq]
  exact key _ (fun _ _ => rfl)

/-- The comultiplication on a summand is the diagonal. -/
theorem regIncl_regComul (g : G) :
    regIncl g ≫ (regComul k G).f =
      (λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).inv ≫ (regIncl g ⊗ₘ regIncl g) := by
  have key : ∀ c : regObj k G ⟶ regObj k G ⊗ regObj k G,
      (∀ (g : G) (p : G × G), mat c g p = if g = p.1 ∧ g = p.2 then 1 else 0) →
        regIncl g ≫ c =
          (λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).inv ≫ (regIncl g ⊗ₘ regIncl g) := by
    intro c hc
    apply hom_ext
    rintro u ⟨h, h'⟩
    rw [mat_comp_apply, mat_leftUnitor_inv_comp, mat_tensorHom, one_cocycle_val]
    simp only [mat_regIncl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, hc]
    by_cases h1 : g = h <;> by_cases h2 : g = h' <;> simp [h1, h2]
  exact key _ (fun _ _ => rfl)

/-- The comultiplication followed by two projections. -/
theorem regComul_regProj (h h' : G) :
    (regComul k G).f ≫ (regProj h ⊗ₘ regProj h') =
      if h = h' then regProj h ≫ (λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).inv else 0 := by
  have key : ∀ c : regObj k G ⟶ regObj k G ⊗ regObj k G,
      (∀ (g : G) (p : G × G), mat c g p = if g = p.1 ∧ g = p.2 then 1 else 0) →
        c ≫ (regProj h ⊗ₘ regProj h') =
          if h = h' then regProj h ≫ (λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).inv
          else 0 := by
    intro c hc
    apply hom_ext
    rintro g ⟨u, u'⟩
    rw [mat_comp_apply]
    refine (Finset.sum_eq_single (g, g) ?_ ?_).trans ?_
    · rintro ⟨p, p'⟩ - hp
      rw [hc, if_neg, zero_mul]
      rintro ⟨rfl, rfl⟩
      exact hp rfl
    · intro hg
      exact absurd (Finset.mem_univ _) hg
    · rw [hc, mat_tensorHom, mat_regProj, mat_regProj]
      by_cases hh : h = h'
      · subst hh
        rw [if_pos rfl, mat_comp_leftUnitor_inv, mat_regProj, one_cocycle_val]
        by_cases h1 : g = h <;> simp [h1]
      · rw [if_neg hh, mat_zero_apply]
        by_cases h1 : g = h
        · subst h1
          simp [hh]
        · simp [h1]
  exact key _ (fun _ _ => rfl)

/-- The half-braiding of the functions on `G` with `δ_x`, on a summand: the summand at `g`
goes to the summand at `g * x`. -/
theorem regIncl_regSwap_single (g x : G) :
    regIncl g ▷ single k (1 : mulCocycles₃ G kˣ) x ≫ (regSwap (single k 1 x)).hom =
      (λ_ (single k 1 x)).hom ≫ (ρ_ (single k 1 x)).inv ≫
        single k (1 : mulCocycles₃ G kˣ) x ◁ regIncl (g * x) := by
  apply hom_ext
  rintro ⟨u, v⟩ ⟨v', h⟩
  rw [mat_comp_regSwap_hom, mat_whiskerRight, mat_leftUnitor_hom_comp,
    mat_rightUnitor_inv_comp, mat_whiskerLeft, one_cocycle_inv_val, one_cocycle_inv_val,
    mat_regIncl, mat_regIncl]
  have hv : v = v' := Subsingleton.elim _ _
  subst hv
  change (if True then (if g = h * x⁻¹ then (1 : k) else 0) else 0) =
    1 * (1 * if True then (if g * x = h then (1 : k) else 0) else 0)
  simp [eq_mul_inv_iff_mul_eq]

/-- The half-braiding of the functions on `G` with `δ_x`, followed by a projection: the
projection at `h` comes from the projection at `h * x⁻¹`. -/
theorem regSwap_single_regProj (h x : G) :
    (regSwap (single k 1 x)).hom ≫ single k (1 : mulCocycles₃ G kˣ) x ◁ regProj h =
      regProj (h * x⁻¹) ▷ single k (1 : mulCocycles₃ G kˣ) x ≫
        (λ_ (single k 1 x)).hom ≫ (ρ_ (single k 1 x)).inv := by
  apply hom_ext
  rintro ⟨g, v⟩ ⟨v', u⟩
  rw [mat_regSwap_hom_comp, mat_whiskerLeft, ← Category.assoc, mat_comp_rightUnitor_inv,
    mat_comp_leftUnitor_hom, mat_whiskerRight, one_cocycle_inv_val, one_cocycle_inv_val,
    mat_regProj, mat_regProj]
  have hv : v = v' := Subsingleton.elim _ _
  subst hv
  change (if True then (if g * x = h then (1 : k) else 0) else 0) =
    (if True then (if g = h * x⁻¹ then (1 : k) else 0) else 0) * 1 * 1
  simp [eq_mul_inv_iff_mul_eq]

/-- The braiding of the functions on `G` with the group algebra, between the summand at `g`
and the projection at `h`: the projection of the group algebra onto `δ_{g⁻¹h}`. -/
theorem regIncl_regSwap_adObj_regProj (g h : G) :
    regIncl g ▷ adObj k G ≫ (regSwap (adObj k G)).hom ≫ adObj k G ◁ regProj h =
      (λ_ (adObj k G)).hom ≫ adProj (g⁻¹ * h) ≫ adIncl (g⁻¹ * h) ≫ (ρ_ (adObj k G)).inv := by
  apply hom_ext
  rintro ⟨u, y⟩ ⟨y', u'⟩
  rw [mat_comp_apply, mat_leftUnitor_hom_comp, one_cocycle_inv_val, one_mul, mat_comp_apply]
  refine (Finset.sum_eq_single (g, y) ?_ ?_).trans ?_
  · rintro ⟨g', y''⟩ - hne
    rw [mat_whiskerRight, mat_regIncl]
    by_cases h1 : y = y''
    · by_cases h2 : g = g'
      · exact absurd (by rw [h1, h2]) hne
      · simp [h2]
    · change (if y = y'' then (if g = g' then (1 : k) else 0) else 0) * _ = 0
      rw [if_neg h1, zero_mul]
  · intro hg
    exact absurd (Finset.mem_univ _) hg
  · refine Eq.trans ?_ (Fintype.sum_eq_single PUnit.unit ?_).symm
    · rw [mat_whiskerRight, mat_regIncl, mat_regSwap_hom_comp, mat_whiskerLeft, mat_regProj,
        mat_adProj, mat_comp_rightUnitor_inv, mat_adIncl, one_cocycle_inv_val]
      change (if y = y then (if g = g then (1 : k) else 0) else 0) *
          (if y = y' then (if g * y = h then (1 : k) else 0) else 0) =
        (if y = g⁻¹ * h then (1 : k) else 0) * ((if g⁻¹ * h = y' then (1 : k) else 0) * 1)
      by_cases h1 : y = y'
      · subst h1
        by_cases h2 : g * y = h
        · subst h2
          simp
        · have h3 : ¬ y = g⁻¹ * h := fun e => h2 (by rw [e]; simp)
          simp [h2, h3]
      · by_cases h3 : y = g⁻¹ * h
        · subst h3
          simp [h1]
        · simp [h1, h3]
    · rintro ⟨⟩ hne
      exact absurd rfl hne

/-- The multiplication of the group algebra on two summands. -/
theorem adIncl_adMul (y y' : G) :
    (adIncl y ⊗ₘ adIncl y') ≫ (adMul k G).f = (singleMul k y y').hom ≫ adIncl (y * y') := by
  have key : ∀ c : adObj k G ⊗ adObj k G ⟶ adObj k G,
      (∀ (p : G × G) (z : G), mat c p z = if p.1 * p.2 = z then 1 else 0) →
        (adIncl y ⊗ₘ adIncl y') ≫ c = (singleMul k y y').hom ≫ adIncl (y * y') := by
    intro c hc
    apply hom_ext
    rintro ⟨u, u'⟩ z
    rw [mat_comp_apply, mat_singleMul_hom_comp, mat_adIncl]
    refine (Finset.sum_eq_single (y, y') ?_ ?_).trans ?_
    · rintro ⟨p, p'⟩ - hne
      rw [mat_tensorHom, mat_adIncl, mat_adIncl]
      by_cases h1 : y = p
      · by_cases h2 : y' = p'
        · exact absurd (by rw [h1, h2]) hne
        · change _ * (if y' = p' then (1 : k) else 0) * _ = 0
          rw [if_neg h2, mul_zero, zero_mul]
      · change (if y = p then (1 : k) else 0) * _ * _ = 0
        rw [if_neg h1, zero_mul, zero_mul]
    · intro hg
      exact absurd (Finset.mem_univ _) hg
    · rw [mat_tensorHom, mat_adIncl, mat_adIncl, hc]
      simp
  exact key _ (fun _ _ => rfl)

/-- The half-braiding of the group algebra with `δ_x`, on a summand: the summand `δ_z` goes
to the summand `δ_{x⁻¹zx}`. -/
theorem adIncl_adSwap_single (z x : G) :
    adIncl z ▷ single k (1 : mulCocycles₃ G kˣ) x ≫ (adSwap (single k 1 x)).hom =
      (singleConj k z x).hom ≫ single k (1 : mulCocycles₃ G kˣ) x ◁ adIncl (x⁻¹ * z * x) := by
  apply hom_ext
  rintro ⟨u, v⟩ ⟨v', w⟩
  rw [mat_comp_adSwap_hom, mat_whiskerRight, mat_adIncl, mat_singleConj_hom_comp,
    mat_whiskerLeft, mat_adIncl]
  have hv : v = v' := Subsingleton.elim _ _
  subst hv
  change (if True then (if z = x * w * x⁻¹ then (1 : k) else 0) else 0) =
    (if True then (if x⁻¹ * z * x = w then (1 : k) else 0) else 0)
  have hiff : z = x * w * x⁻¹ ↔ x⁻¹ * z * x = w := by
    constructor
    · rintro rfl
      group
    · rintro rfl
      group
  simp [hiff]

/-- The half-braiding of the group algebra with `δ_x`, followed by a projection. -/
theorem adSwap_single_adProj (z x : G) :
    (adSwap (single k 1 x)).hom ≫ single k (1 : mulCocycles₃ G kˣ) x ◁ adProj (x⁻¹ * z * x) =
      adProj z ▷ single k (1 : mulCocycles₃ G kˣ) x ≫ (singleConj k z x).hom := by
  apply hom_ext
  rintro ⟨y, v⟩ ⟨v', u⟩
  rw [mat_adSwap_hom_comp, mat_whiskerLeft, mat_adProj, mat_comp_singleConj_hom,
    mat_whiskerRight, mat_adProj]
  have hv : v = v' := Subsingleton.elim _ _
  subst hv
  change (if True then (if x⁻¹ * y * x = x⁻¹ * z * x then (1 : k) else 0) else 0) =
    (if True then (if y = z then (1 : k) else 0) else 0)
  simp

end VecG

end TensorCat
