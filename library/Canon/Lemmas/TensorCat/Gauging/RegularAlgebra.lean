/-
The Galois points of the algebra of functions on a finite group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.Lemmas.TensorCat.Gauging.GradeProj
import Canon.Lemmas.RepresentationTheory.FinDimTensor

/-!
# The functions on a finite group in the representations

The algebra `A` of functions on a finite group `G`, with left translation, is a commutative
algebra of the finite-dimensional representations. For `g : G` the characteristic function of
the pairs `(x, x * g)` is an invariant element of `A ⊗ A`; these are orthogonal idempotents with
sum the unit, on which `1 ⊗ f` and `r_g f ⊗ 1` agree, `r_g` the right translation by `g`.

## Main definitions

* `TensorCat.Gauging.galoisPoint`: the element of `g` as a point of `A ⊗ A`.
* `TensorCat.Gauging.regularSplitting`: the splitting of `A ⊗ A` that they form.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct


universe u

namespace TensorCat.Gauging

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

open Rep.FinDim in
/-- The functions on `G` are a commutative algebra of the representations. -/
instance isCommMonObj_regularAlgebraMon : IsCommMonObj (regularAlgebraMon k G).X where
  mul_comm := by
    ext : 2
    refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun f h => ?_)
    funext x
    exact mul_comm (h x) (f x)

open Classical in
/-- The characteristic function of the pairs `(x, x * g)`, in `A ⊗ A`. -/
def galoisVec (g : G) : (G → k) ⊗[k] (G → k) :=
  letI := Fintype.ofFinite G
  ∑ x : G, Pi.single x (1 : k) ⊗ₜ[k] Pi.single (x * g) (1 : k)

/-- The characteristic function of the pairs `(x, x * g)` is invariant. -/
theorem galoisVec_invariant (g h : G) :
    TensorProduct.map (LinearMap.funLeft k k fun x : G => h⁻¹ * x)
      (LinearMap.funLeft k k fun x : G => h⁻¹ * x) (galoisVec k G g) = galoisVec k G g := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hρ : ∀ y : G, LinearMap.funLeft k k (fun x : G => h⁻¹ * x) (Pi.single y (1 : k)) =
      Pi.single (h * y) (1 : k) := fun y => by
    funext z
    simp [LinearMap.funLeft_apply, Pi.single_apply, inv_mul_eq_iff_eq_mul]
  rw [galoisVec, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun x => ?_
  rw [TensorProduct.map_tmul, hρ, hρ, Equiv.coe_mulLeft, _root_.mul_assoc]

/-- The characteristic function of the pairs `(x, x * g)` as a point of `A ⊗ A`. -/
def galoisPoint (g : G) :
    𝟙_ (Rep.FinDim k G) ⟶
      (Rep.FinDim.regularAlgebraMon k G).X ⊗ (Rep.FinDim.regularAlgebraMon k G).X :=
  ObjectProperty.homMk (Rep.ofHom ⟨LinearMap.toSpanSingleton k _ (galoisVec k G g), fun h => by
    refine LinearMap.ext_ring ?_
    exact ((one_smul k (galoisVec k G g)).trans (galoisVec_invariant k G g h).symm).trans
      (congrArg _ (one_smul k (galoisVec k G g)).symm)⟩)

variable {k G}

/-- The value of the point of `g`. -/
theorem galoisPoint_hom_apply (g : G) :
    (galoisPoint k G g).hom.hom (1 : k) = galoisVec k G g :=
  one_smul k _

/-- The product of `A ⊗ A` is that of the tensor product of the two algebras of functions. -/
theorem mul_hom_apply (v w : (G → k) ⊗[k] (G → k)) :
    (μ[(Rep.FinDim.regularAlgebraMon k G).X ⊗ (Rep.FinDim.regularAlgebraMon k G).X]).hom.hom
      (v ⊗ₜ[k] w) = v * w := by
  induction v using TensorProduct.induction_on with
  | zero =>
    rw [zero_mul]
    exact (congrArg _ (TensorProduct.zero_tmul _ _)).trans (map_zero _)
  | add a b ha hb =>
    rw [add_mul, ← ha, ← hb]
    exact (congrArg _ (TensorProduct.add_tmul _ _ _)).trans (map_add _ _ _)
  | tmul a b =>
    induction w using TensorProduct.induction_on with
    | zero =>
      rw [mul_zero]
      exact (congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _)
    | add c d hc hd =>
      rw [mul_add, ← hc, ← hd]
      exact (congrArg _ (TensorProduct.tmul_add _ _ _)).trans (map_add _ _ _)
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      rfl

open Classical in
/-- The characteristic functions are orthogonal idempotents. -/
theorem galoisVec_mul (g g' : G) :
    galoisVec k G g * galoisVec k G g' = if g = g' then galoisVec k G g else 0 := by
  let : Fintype G := Fintype.ofFinite G
  have hs : ∀ x y : G, (Pi.single x (1 : k) : G → k) * Pi.single y 1 =
      if x = y then Pi.single x 1 else 0 := fun x y => by
    funext z
    by_cases h : x = y <;> by_cases hz : z = x <;> simp_all [Pi.single_apply]
  simp only [galoisVec, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, hs]
  have ht : ∀ x y : G, (if y = x then Pi.single y (1 : k) else (0 : G → k)) ⊗ₜ[k]
      (if y * g = x * g' then Pi.single (y * g) (1 : k) else (0 : G → k)) =
      if y = x ∧ g = g' then Pi.single y (1 : k) ⊗ₜ[k] Pi.single (y * g) (1 : k) else 0 :=
    fun x y => by
      by_cases hxy : y = x
      · subst hxy; by_cases hg : g = g' <;> simp [hg]
      · simp [hxy]
  simp only [ht]
  by_cases hg : g = g' <;> simp [hg]

/-- The characteristic functions sum to the unit. -/
theorem sum_galoisVec [Fintype G] :
    ∑ g : G, galoisVec k G g = (1 : G → k) ⊗ₜ[k] (1 : G → k) := by
  classical
  have h1 : (1 : G → k) = ∑ x : G, Pi.single x (1 : k) := by
    rw [Finset.univ_sum_single]
    rfl
  conv_rhs => rw [h1, TensorProduct.sum_tmul]; simp only [TensorProduct.tmul_sum]
  unfold galoisVec
  rw [Subsingleton.elim (Fintype.ofFinite G) ‹Fintype G›, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ =>
    Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g => rfl

/-- On the characteristic function of `g` the elements `1 ⊗ f` and `r_g f ⊗ 1` agree. -/
theorem galoisVec_mul_one_tmul (g : G) (f : G → k) :
    galoisVec k G g * ((1 : G → k) ⊗ₜ[k] f) =
      galoisVec k G g * ((fun x => f (x * g)) ⊗ₜ[k] (1 : G → k)) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  simp only [galoisVec, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : (Pi.single (x * g) (1 : k) : G → k) * f = f (x * g) • Pi.single (x * g) 1 := by
    funext z; by_cases h : z = x * g <;> simp [h]
  have e2 : ((Pi.single x (1 : k) : G → k) * fun y => f (y * g)) = f (x * g) • Pi.single x 1 := by
    funext z; by_cases h : z = x <;> simp [h]
  rw [e1, e2, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

open Classical in
/-- Multiplying the factors of the characteristic function of `g`, the second one translated by
`h`, gives the unit for `g = h` and zero otherwise. -/
theorem mul'_galoisVec (g h : G) :
    LinearMap.mul' k (G → k) (TensorProduct.map LinearMap.id
      (LinearMap.funLeft k k fun x : G => x * h) (galoisVec k G g)) =
      if g = h then 1 else 0 := by
  let : Fintype G := Fintype.ofFinite G
  funext z
  simp only [galoisVec, map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
    LinearMap.mul'_apply, Finset.sum_apply, Pi.mul_apply, LinearMap.funLeft_apply,
    Pi.single_apply, ite_mul, _root_.one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  by_cases hg : g = h
  · simp [hg]
  · simp [hg, Ne.symm hg]

variable (k G) in
/-- The characteristic functions of the pairs `(x, x * g)` form a splitting of `A ⊗ A` for the
right translations. -/
def regularSplitting [Fintype G] [DecidableEq G] :
    GaloisSplitting fun g : G => (Rep.FinDim.regularAlgebraTranslation k G g).hom where
  e := galoisPoint k G
  mul g g' := by
    ext : 2
    refine Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_)
    change (μ[(Rep.FinDim.regularAlgebraMon k G).X ⊗ (Rep.FinDim.regularAlgebraMon k G).X]).hom.hom
      ((galoisPoint k G g).hom.hom (1 : k) ⊗ₜ[k] (galoisPoint k G g').hom.hom (1 : k)) = _
    rw [galoisPoint_hom_apply, galoisPoint_hom_apply]
    refine (mul_hom_apply _ _).trans ((galoisVec_mul g g').trans ?_)
    split_ifs
    · exact (galoisPoint_hom_apply g).symm
    · rfl
  sum := by
    ext : 2
    refine Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_)
    change (∑ g : G, galoisPoint k G g).hom.hom (1 : k) =
      (1 : G → k) ⊗ₜ[k] (1 : G → k)
    rw [Rep.FinDim.sum_hom_apply, ← sum_galoisVec (k := k) (G := G)]
    exact Finset.sum_congr rfl fun g _ => galoisPoint_hom_apply g
  twist g := by
    ext : 2
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
    change (μ[(Rep.FinDim.regularAlgebraMon k G).X ⊗ (Rep.FinDim.regularAlgebraMon k G).X]).hom.hom
      ((galoisPoint k G g).hom.hom (1 : k) ⊗ₜ[k] ((1 : G → k) ⊗ₜ[k] f)) =
      (μ[(Rep.FinDim.regularAlgebraMon k G).X ⊗ (Rep.FinDim.regularAlgebraMon k G).X]).hom.hom
      ((galoisPoint k G g).hom.hom (1 : k) ⊗ₜ[k]
        ((fun x => f (x * g)) ⊗ₜ[k] (1 : G → k)))
    rw [galoisPoint_hom_apply]
    exact (mul_hom_apply _ _).trans ((galoisVec_mul_one_tmul g f).trans (mul_hom_apply _ _).symm)
  diag g h := by
    ext : 2
    refine Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_)
    change LinearMap.mul' k (G → k) (TensorProduct.map LinearMap.id
      (LinearMap.funLeft k k fun x : G => x * h) ((galoisPoint k G g).hom.hom (1 : k))) = _
    rw [galoisPoint_hom_apply, mul'_galoisVec]
    split_ifs <;> rfl

/-- An invariant element of `A` is a multiple of the unit. -/
theorem exists_smul_one_of_point (p : 𝟙_ (Rep.FinDim k G) ⟶ (Rep.FinDim.regularAlgebraMon k G).X) :
    ∃ c : k, p = c • η[(Rep.FinDim.regularAlgebraMon k G).X] := by
  refine ⟨(p.hom.hom (1 : k) : G → k) 1, ?_⟩
  ext : 2
  refine Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_)
  funext x
  have h := congrFun (LinearMap.congr_fun (p.hom.hom.isIntertwining' x) (1 : k)) x
  change (p.hom.hom (1 : k) : G → k) x = (p.hom.hom (1 : k) : G → k) (x⁻¹ * x) at h
  rw [inv_mul_cancel] at h
  change (p.hom.hom (1 : k) : G → k) x = (p.hom.hom (1 : k) : G → k) 1 * 1
  exact h.trans (_root_.mul_one _).symm

/-- The multiples of the unit of `A` are distinct. -/
theorem smul_one_injective :
    Function.Injective fun c : k => c • η[(Rep.FinDim.regularAlgebraMon k G).X] := by
  intro c d h
  have h' := congrFun (congrArg (fun p => (p.hom.hom (1 : k) : G → k)) h) 1
  change c * 1 = d * 1 at h'
  simpa using h'

/-- The averaging map `f ↦ |G|⁻¹ ∑ x, f x` of the functions on `G`, as a map to the trivial
representation. -/
def regularAverage [Fintype G] :
    (Rep.FinDim.regularAlgebraMon k G).X ⟶ 𝟙_ (Rep.FinDim k G) :=
  ObjectProperty.homMk (Rep.ofHom ⟨(Fintype.card G : k)⁻¹ • ∑ x : G, LinearMap.proj x, fun h => by
    refine LinearMap.ext fun f => ?_
    change ((Fintype.card G : k)⁻¹ • ∑ x : G, LinearMap.proj x : (G → k) →ₗ[k] k)
        (fun x => f (h⁻¹ * x)) =
      ((Fintype.card G : k)⁻¹ • ∑ x : G, LinearMap.proj x : (G → k) →ₗ[k] k) f
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply]
    exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun x => rfl)⟩)

/-- The average of a constant is the constant. -/
theorem one_regularAverage [Fintype G] (hG : (Fintype.card G : k) ≠ 0) :
    η[(Rep.FinDim.regularAlgebraMon k G).X] ≫ regularAverage = 𝟙 (𝟙_ (Rep.FinDim k G)) := by
  ext : 2
  refine Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_)
  change ((Fintype.card G : k)⁻¹ • ∑ x : G, LinearMap.proj x : (G → k) →ₗ[k] k)
      (fun _ => (1 : k)) = 1
  simp [inv_mul_cancel₀ hG]

/-- The sum of all right translations is the order of `G` times the average. -/
theorem sum_regularAlgebraTranslation [Fintype G] (hG : (Fintype.card G : k) ≠ 0) :
    ∑ g : G, (Rep.FinDim.regularAlgebraTranslation k G g).hom =
      (Fintype.card G : k) • (regularAverage ≫ η[(Rep.FinDim.regularAlgebraMon k G).X]) := by
  ext : 2
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
  change (∑ g : G, (Rep.FinDim.regularAlgebraTranslation k G g).hom).hom.hom f =
    (Fintype.card G : k) • (fun _ : G =>
      ((Fintype.card G : k)⁻¹ • ∑ x : G, LinearMap.proj x : (G → k) →ₗ[k] k) f)
  rw [Rep.FinDim.sum_hom_apply]
  funext z
  have h : ∀ g : G, ((Rep.FinDim.regularAlgebraTranslation k G g).hom.hom.hom f : G → k) z =
      (f : G → k) (z * g) := fun g => rfl
  refine (Finset.sum_apply z Finset.univ fun g : G =>
    ((Rep.FinDim.regularAlgebraTranslation k G g).hom.hom.hom f : G → k)).trans ?_
  simp only [h, Pi.smul_apply, smul_eq_mul]
  have hav : ∀ w : G → k, ((Fintype.card G : k)⁻¹ • ∑ x : G, LinearMap.proj x : (G → k) →ₗ[k] k) w =
      (Fintype.card G : k)⁻¹ * ∑ x : G, w x := fun w => by simp
  refine Eq.trans ?_ (congrArg ((Fintype.card G : k) * ·) (hav f)).symm
  refine Eq.trans ?_ ((_root_.mul_assoc _ _ _).symm.trans
    (by rw [mul_inv_cancel₀ hG, _root_.one_mul])).symm
  exact Fintype.sum_equiv (Equiv.mulLeft z) _ _ fun x => rfl

end TensorCat.Gauging
