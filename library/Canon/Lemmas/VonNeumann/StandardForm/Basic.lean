import Canon.Lemmas.VonNeumann.Modular.ConeUniqueness
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.NormalHom.SupProjection

/-!
# Elementary properties of standard forms

The cone of a standard form is closed, convex and total, and is preserved by `p J p J` for every
projection `p`. The central support of a projection is seen by the right action.

## Main results

* `VonNeumannAlgebra.StandardForm.algebra`: the image of the algebra, with the commutant given by
  the right action.
* `VonNeumannAlgebra.StandardForm.cone_induction`: a closed complex subspace containing the cone is
  everything.
* `VonNeumannAlgebra.StandardForm.mul_eq_zero_of_rep_mul_right`: `π(a) J π(p) J = 0` forces
  `a p = 0`.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

namespace StandardForm

variable (S : StandardForm M)

/-- The image of the algebra on the standard space. -/
def algebra : VonNeumannAlgebra S.space := IsNormalMap.range S.rep S.rep_normal

/-- Values of the representation lie in the image. -/
theorem rep_mem_algebra (x : M.toStarSubalgebra) : S.rep x ∈ S.algebra :=
  IsNormalMap.mem_range.2 ⟨x, rfl⟩

/-- The commutant of the image is the range of the right action. -/
theorem mem_algebra_commutant {z : S.space →L[ℂ] S.space} :
    z ∈ S.algebra.commutant ↔ ∃ y, (S.right y).unop = z := by
  rw [← S.mem_commutant]
  refine ⟨fun h g hg => ?_, fun h => mem_commutant_iff.2 fun g hg => h g ?_⟩
  · obtain ⟨x, rfl⟩ := hg
    exact mem_commutant_iff.1 h _ (S.rep_mem_algebra x)
  · exact IsNormalMap.mem_range.1 hg

/-- The left and right actions commute. -/
theorem rep_right_comm (x y : M.toStarSubalgebra) (v : S.space) :
    S.rep x ((S.right y).unop v) = (S.right y).unop (S.rep x v) :=
  congrArg (fun A : S.space →L[ℂ] S.space => A v)
    ((S.mem_commutant _).2 ⟨y, rfl⟩ (S.rep x) ⟨x, rfl⟩)

/-- The representation of a product, at a vector. -/
theorem rep_mul_apply (x y : M.toStarSubalgebra) (v : S.space) :
    S.rep (x * y) v = S.rep x (S.rep y v) := by
  rw [map_mul, mul_apply_eq_comp]

/-- The right action of a self-adjoint element. -/
theorem right_apply_of_isSelfAdjoint {p : M.toStarSubalgebra} (hp : IsSelfAdjoint p)
    (v : S.space) : (S.right p).unop v = S.J (S.rep p (S.J v)) := by
  rw [S.right_apply, hp.star_eq]

/-- The cone is closed. -/
theorem isClosed_cone : IsClosed S.cone := TomitaTakesaki.isClosed_of_selfDual S.cone_eq

/-- The cone is stable under addition. -/
theorem add_mem_cone {x y : S.space} (hx : x ∈ S.cone) (hy : y ∈ S.cone) : x + y ∈ S.cone :=
  TomitaTakesaki.add_mem_of_selfDual S.cone_eq hx hy

/-- The cone is stable under nonnegative multiples. -/
theorem smul_mem_cone {t : ℝ} (ht : 0 ≤ t) {x : S.space} (hx : x ∈ S.cone) :
    (t : ℂ) • x ∈ S.cone := by
  rw [S.cone_eq] at hx ⊢
  intro η hη
  rw [inner_smul_left, Complex.conj_ofReal]
  exact mul_nonneg (Complex.zero_le_real.2 ht) (hx η hη)

/-- The cone contains zero. -/
theorem zero_mem_cone : (0 : S.space) ∈ S.cone := by
  rw [S.cone_eq]
  exact fun η _ => (inner_zero_left η).ge

/-- A projection and its mirror image preserve the cone. -/
theorem rep_right_mem_cone {p : M.toStarSubalgebra} (hp : IsSelfAdjoint p) {ξ : S.space}
    (hξ : ξ ∈ S.cone) : S.rep p ((S.right p).unop ξ) ∈ S.cone := by
  have h := S.mul_right_mem_cone p ξ hξ
  rwa [hp.star_eq] at h

/-- The cone spans a dense subspace. -/
theorem dense_span_cone : Dense (Submodule.span ℂ S.cone : Set S.space) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  exact TomitaTakesaki.eq_zero_of_inner_selfDual S.cone_eq fun η hη =>
    (Submodule.mem_orthogonal' _ v).1 hv η (Submodule.subset_span hη)

/-- A property closed under the operations of a closed complex subspace and true on the cone is
true everywhere. -/
theorem cone_induction {P : S.space → Prop} (hP : IsClosed {v | P v})
    (hadd : ∀ v w, P v → P w → P (v + w)) (hsmul : ∀ (c : ℂ) v, P v → P (c • v))
    (hcone : ∀ ξ ∈ S.cone, P ξ) (v : S.space) : P v := by
  have h0 : P 0 := hcone 0 S.zero_mem_cone
  have hsub : (Submodule.span ℂ S.cone : Set S.space) ⊆ {v | P v} := fun w hw =>
    Submodule.span_induction (p := fun x _ => P x) hcone h0 (fun x y _ _ => hadd x y)
      (fun c x _ => hsmul c x) hw
  exact hP.closure_subset_iff.2 hsub (S.dense_span_cone v)

/-- A continuous linear map that vanishes on the cone is zero. -/
theorem eq_zero_of_forall_cone {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : S.space →L[ℂ] K} (h : ∀ ξ ∈ S.cone, A ξ = 0) : A = 0 :=
  ContinuousLinearMap.ext fun v => S.cone_induction (P := fun v => A v = 0)
    (isClosed_eq A.continuous continuous_const) (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c a ha => by rw [map_smul, ha, smul_zero]) h v

/-- The conjugation commutes with `p J p J`. -/
theorem J_rep_right {p : M.toStarSubalgebra} (hp : IsSelfAdjoint p) (v : S.space) :
    S.J (S.rep p ((S.right p).unop v)) = S.rep p ((S.right p).unop (S.J v)) := by
  rw [S.rep_right_comm p p (S.J v), S.right_apply_of_isSelfAdjoint hp v,
    S.right_apply_of_isSelfAdjoint hp (S.rep p (S.J v))]

/-- An element of the algebra whose value commutes with the image is central. -/
theorem mem_commutant_of_rep {z : M.toStarSubalgebra} (h : S.rep z ∈ S.algebra.commutant) :
    (z : H →L[ℂ] H) ∈ M.commutant :=
  mem_commutant_iff.2 fun g hg => congrArg Subtype.val
    (S.rep_injective (a₁ := ⟨g, hg⟩ * z) (a₂ := z * ⟨g, hg⟩)
      (by rw [map_mul, map_mul]; exact mem_commutant_iff.1 h _ (S.rep_mem_algebra _)))

/-- **The right action detects the central support**: if `π(a)` is killed by the right action of
a projection `p`, then `a p = 0`. -/
theorem mul_eq_zero_of_rep_mul_right {a p : M.toStarSubalgebra} (hp : IsSelfAdjoint p)
    (h : ∀ v, S.rep a ((S.right p).unop v) = 0) : a * p = 0 := by
  set q := (S.right p).unop with hqdef
  have hq : star q = q := by rw [hqdef, ← MulOpposite.unop_star, ← map_star, hp.star_eq]
  -- `q` annihilates the range of `π (m a*)`
  have hqm : ∀ (m : M.toStarSubalgebra) v, q (S.rep m (S.rep (star a) v)) = 0 := fun m v => by
    have h1 : S.rep a * q = 0 := ContinuousLinearMap.ext h
    have h2 := congrArg star h1
    rw [star_mul, star_zero, hq, ← map_star] at h2
    rw [hqdef, ← S.rep_right_comm,
      show (S.right p).unop (S.rep (star a) v) = 0 from
        congrArg (fun A : S.space →L[ℂ] S.space => A v) h2, map_zero]
  obtain ⟨Z, hZmem, hZ⟩ := exists_supProjection S.algebra
    (P := Set.range fun m : M.toStarSubalgebra => S.rep (m * star a))
    (by rintro _ ⟨m, rfl⟩; exact S.rep_mem_algebra _)
  have hZfix : ∀ m v, Z (S.rep (m * star a) v) = S.rep (m * star a) v := fun m v =>
    congrArg (fun A : S.space →L[ℂ] S.space => A v) (hZ.mul_eq _ ⟨m, rfl⟩)
  -- the supremum is central
  have hinv : ∀ g ∈ S.algebra, g * Z = Z * g * Z := fun g hg => by
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
    refine ContinuousLinearMap.ext fun v => ?_
    refine Set.EqOn.closure (f := fun w => S.rep x w) (g := fun w => Z (S.rep x w))
      (fun d hd => ?_) (S.rep x).continuous (Z.continuous.comp (S.rep x).continuous)
      (hZ.apply_mem v)
    refine LinearMap.eqOn_span (f := (S.rep x).toLinearMap)
      (g := Z.toLinearMap ∘ₗ (S.rep x).toLinearMap) ?_ hd
    rintro _ ⟨_, ⟨m, rfl⟩, u, rfl⟩
    show S.rep x (S.rep (m * star a) u) = Z (S.rep x (S.rep (m * star a) u))
    rw [← S.rep_mul_apply, ← mul_assoc, hZfix]
  have hZc : Z ∈ S.algebra.commutant := mem_commutant_iff.2 fun g hg => by
    have h2 := congrArg star (hinv (star g) (star_mem hg))
    simp only [star_mul, star_star, hZ.isStarProjection.isSelfAdjoint.star_eq] at h2
    rw [hinv g hg, mul_assoc, ← h2]
  obtain ⟨z, rfl⟩ := IsNormalMap.mem_range.1 hZmem
  have hz : IsSelfAdjoint z :=
    S.rep_injective (by rw [map_star, hZ.isStarProjection.isSelfAdjoint.star_eq])
  have hzJ : ∀ v, S.J (S.rep z (S.J v)) = S.rep z v := fun v => by
    rw [← S.right_apply_of_isSelfAdjoint hz v,
      S.right_of_mem_center z (S.mem_commutant_of_rep hZc)]
  have hqZ : ∀ v, q (S.rep z v) = 0 := fun v => by
    refine Set.EqOn.closure (f := q) (g := fun _ => 0) (fun d hd => ?_) q.continuous
      continuous_const (hZ.apply_mem v)
    refine LinearMap.eqOn_span (f := q.toLinearMap) (g := 0) ?_ hd
    rintro _ ⟨_, ⟨m, rfl⟩, u, rfl⟩
    show q (S.rep (m * star a) u) = 0
    rw [S.rep_mul_apply, hqm]
  have hpz : ∀ v, S.rep p (S.rep z v) = 0 := fun v => by
    have h1 := hqZ (S.J v)
    rw [hqdef, S.right_apply_of_isSelfAdjoint hp, ← hzJ (S.J v), S.J_J, S.J_J] at h1
    exact S.J.injective (h1.trans (map_zero S.J).symm)
  have hfin : p * star a = 0 := S.rep_injective <| ContinuousLinearMap.ext fun v => by
    rw [S.rep_mul_apply, map_zero, zero_apply]
    have e := hZfix 1 v
    rw [one_mul] at e
    rw [← e, hpz]
  have := congrArg star hfin
  rwa [star_mul, star_star, hp.star_eq, star_zero] at this

end StandardForm

end VonNeumannAlgebra
