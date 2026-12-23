import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Scanning
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Long manifolds in a cylinder and confined manifolds

A manifold in `ℝ^N` that is bounded in the coordinates from `k` on wherever the first `k`
coordinates are bounded can be pressed into `ℝ^k × (-1, 1)^(N-k)`: the last coordinates are divided
by a function of the first ones that grows fast enough. So the space of manifolds in this cylinder
is weakly equivalent to that of all such manifolds.

## Main results

* `Links5.SubmanifoldSpace.isWeakEquivalence_longHom`: the inclusion of the manifolds in the
  cylinder is a weak equivalence.
-/

open Set CategoryTheory HigherBord Published5
open CobordismProgram CobordismProgram.Submanifolds
open scoped ContDiff Manifold

noncomputable section

namespace Links5.SubmanifoldSpace

variable {N : ℕ}

/-- The part of a vector in the coordinates from `k` on. -/
def tailPart (k : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun e := WithLp.toLp 2 fun i => if k ≤ i then e i else 0
      map_add' e f := by ext i; by_cases h : k ≤ (i : ℕ) <;> simp [h]
      map_smul' c e := by ext i; by_cases h : k ≤ (i : ℕ) <;> simp [h] }

/-- The coordinates of the part. -/
@[simp]
theorem tailPart_apply (k : ℕ) (e : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    tailPart k e i = if k ≤ i then e i else 0 := rfl

/-- The sum of the squares of the first `k` coordinates. -/
def headSq (k : ℕ) (e : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i ∈ Finset.univ.filter fun i : Fin N => (i : ℕ) < k, e i ^ 2

/-- The sum of the squares is smooth. -/
theorem contDiff_headSq (k : ℕ) : ContDiff ℝ ∞ (headSq k : EuclideanSpace ℝ (Fin N) → ℝ) :=
  ContDiff.sum fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2

/-- The last coordinates do not count. -/
theorem headSq_add_smul_tailPart (k : ℕ) (e : EuclideanSpace ℝ (Fin N)) (a : ℝ) :
    headSq k (e + a • tailPart k e) = headSq k e :=
  Finset.sum_congr rfl fun i hi => by
    rw [Finset.mem_filter] at hi
    simp [not_le.2 hi.2]

/-- The last coordinates multiplied by `1 + t * c`, for a function `c` of the first ones. -/
def widen (k : ℕ) (c : ℝ → ℝ) (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) := e + (t * c (headSq k e)) • tailPart k e

variable {k : ℕ} {c : ℝ → ℝ}

/-- The first coordinates are not changed. -/
theorem headSq_widen (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) :
    headSq k (widen k c t e) = headSq k e :=
  headSq_add_smul_tailPart k e _

/-- The first coordinates stay. -/
theorem widen_apply_of_lt (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) {i : Fin N} (hi : (i : ℕ) < k) :
    widen k c t e i = e i := by
  simp [widen, not_le.2 hi]

/-- The last coordinates are multiplied. -/
theorem widen_apply_of_le (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) {i : Fin N} (hi : k ≤ (i : ℕ)) :
    widen k c t e i = (1 + t * c (headSq k e)) * e i := by
  simp only [widen, PiLp.add_apply, PiLp.smul_apply, tailPart_apply, if_pos hi, smul_eq_mul]
  ring

/-- At parameter `0` nothing is changed. -/
@[simp]
theorem widen_zero (e : EuclideanSpace ℝ (Fin N)) : widen k c 0 e = e := by
  simp [widen]

/-- Widening is smooth. -/
theorem contDiff_widen (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin N) × ℝ => widen k c q.2 q.1 :=
  contDiff_fst.add ((contDiff_snd.mul (hc.comp ((contDiff_headSq k).comp contDiff_fst))).smul
    ((tailPart k).contDiff.comp contDiff_fst))

/-- A differentiable map with a differentiable left inverse has injective derivatives. -/
theorem injective_fderiv_of_comp_eq_id {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) (h : g ∘ f = id) :
    Function.Injective (fderiv ℝ f x) :=
  Function.LeftInverse.injective (g := fderiv ℝ g (f x)) fun v => by
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hg hf, h, fderiv_id,
      ContinuousLinearMap.id_apply]

/-- The derivative of the widening is bijective, as it has a smooth inverse. -/
theorem bijective_fderiv_widen (hc : ContDiff ℝ ∞ c) (hc0 : ∀ x, 0 ≤ c x) {t : ℝ} (ht : 0 ≤ t)
    (e : EuclideanSpace ℝ (Fin N)) : Function.Bijective (fderiv ℝ (widen k c t) e) := by
  have hpos : ∀ x, 0 < 1 + t * c x := fun x =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (hc0 x))
  let h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun z =>
    z + ((1 + t * c (headSq k z))⁻¹ - 1) • tailPart k z
  have hinv : h ∘ widen k c t = id := funext fun x => by
    have h1 := (hpos (headSq k x)).ne'
    refine PiLp.ext fun i => ?_
    simp only [h, Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, tailPart_apply, smul_eq_mul,
      headSq_widen, id_eq]
    by_cases hi : k ≤ (i : ℕ)
    · rw [if_pos hi, widen_apply_of_le t x hi]
      field_simp
      ring
    · rw [if_neg hi, widen_apply_of_lt t x (not_le.1 hi)]
      ring
  have hh : Differentiable ℝ h := by
    refine differentiable_id.add (Differentiable.smul (Differentiable.sub (Differentiable.inv
      ((differentiable_const _).add ((differentiable_const _).mul
        ((hc.differentiable (by simp)).comp ((contDiff_headSq k).differentiable (by simp)))))
      fun z => (hpos _).ne') (differentiable_const _)) (tailPart k).differentiable)
  have hs : Differentiable ℝ (widen k c t : EuclideanSpace ℝ (Fin N) → _) :=
    ((contDiff_widen hc).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hinj := injective_fderiv_of_comp_eq_id (hs e) (hh _) hinv
  exact ⟨hinj, LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (widen k c t) e).toLinearMap) |>.1 hinj⟩

variable {D : FieldKind (EuclideanSpace ℝ (Fin N))} {d : ℕ} {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P'] {v : P → Member D}

/-- A confined family over a compact space has a smooth bound on the last coordinates. -/
theorem exists_contDiff_bound [CompactSpace P] (hv : IsConfined k v) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ x, 0 ≤ c x) ∧
      ∀ s, ∀ e ∈ carrier (v s), ∀ i : Fin N, k ≤ i → |e i| ≤ c (headSq k e) := by
  let T : ℝ → Set ℝ := fun x => {y | 0 ≤ y ∧
    ∀ s, ∀ e ∈ carrier (v s), headSq k e = x → ∀ i : Fin N, k ≤ i → |e i| ≤ y}
  have hup : ∀ x, IsUpperSet (T x) := fun x y z hyz hy =>
    ⟨hy.1.trans hyz, fun s e he hx i hi => (hy.2 s e he hx i hi).trans hyz⟩
  obtain ⟨c, hc⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, ℝ) (t := T)
    (fun x => (hup x).ordConnected.convex) fun x => by
      choose C hC using fun s₀ => hv s₀ √(|x| + 1)
      obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun s₀ => {s | ∀ e ∈ carrier (v s),
        InWindow k √(|x| + 1) e → ∀ i : Fin N, k ≤ i → |e i| ≤ C s₀}) hC
      refine ⟨∑ s₀ ∈ t, |C s₀|, ?_⟩
      filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
      refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, fun s e he hey i hi => ?_⟩
      obtain ⟨s₀, hs₀, hs⟩ : ∃ s₀ ∈ t, s ∈ {s | ∀ e ∈ carrier (v s),
          InWindow k √(|x| + 1) e → ∀ i : Fin N, k ≤ i → |e i| ≤ C s₀} := by
        simpa using ht.ge (mem_univ s)
      refine (hs e he (fun j hj => Real.abs_le_sqrt ?_) i hi).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun s₀ => |C s₀|) (fun _ _ => abs_nonneg _) hs₀))
      have h1 : e j ^ 2 ≤ headSq k e := Finset.single_le_sum (f := fun i => e i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have h2 := abs_sub_abs_le_abs_sub y x
      linarith [le_abs_self y]
  exact ⟨c, c.contMDiff.contDiff, fun x => (hc x).1, fun s e he i hi => (hc _).2 s e he rfl i hi⟩

/-- The member with its last coordinates divided by `1 + t * c`. -/
def press (k : ℕ) (c : ℝ → ℝ) (t : ℝ) : Member D → Member D := pullMember univ (widen k c t)

/-- The points of the pressed member are those that are widened to points of the member. -/
theorem mem_carrier_press {t : ℝ} {μ : Member D} {e : EuclideanSpace ℝ (Fin N)} :
    e ∈ carrier (press k c t μ) ↔ widen k c t e ∈ carrier μ := by
  rw [press, carrier_pullMember, univ_inter]
  rfl

/-- The pullback of a member along the identity is the member. -/
theorem pullMember_univ_id (μ : Member D) : pullMember univ id μ = μ := by
  funext e
  rw [pullMember, if_pos (mem_univ e), fderiv_id, ContinuousLinearMap.inverse_id]
  exact (congrArg (fun f => Option.map f (μ e)) (funext D.map_id)).trans Option.map_id'

/-- At parameter `0` nothing is pressed. -/
@[simp]
theorem press_zero (μ : Member D) : press k c 0 μ = μ :=
  (congrArg (pullMember univ · μ) (funext widen_zero)).trans (pullMember_univ_id μ)

/-- Pressing a confined family by a continuous amount gives a confined family. -/
theorem isMember_press (hv : (confinedClass D d k).IsMember v) (hc : ContDiff ℝ ∞ c)
    (hc0 : ∀ x, 0 ≤ c x) {f : P' → P} (hf : Continuous f) {τ : P' → ℝ} (hτ : Continuous τ)
    (hτ0 : ∀ s, 0 ≤ τ s) :
    (confinedClass D d k).IsMember fun s => press k c (τ s) (v (f s)) := by
  refine ⟨hv.1.pullback (U' := univ) (g := fun q => widen k c (τ q.2) q.1) isOpen_univ isOpen_univ
    hf ((isSmoothAlongFibres_of_contDiff_prod (contDiff_widen hc) hτ).mono (subset_univ _))
    (fun q _ => bijective_fderiv_widen hc hc0 (hτ0 q.2) q.1) fun _ _ _ => trivial, fun s₀ R => ?_⟩
  obtain ⟨C, hC⟩ := hv.2 (f s₀) R
  refine ⟨C, (hf.continuousAt.eventually hC).mono fun s hs e he hR i hi => ?_⟩
  have h1 := hs _ (mem_carrier_press.1 he) (fun j hj => by
    rw [widen_apply_of_lt _ _ hj]
    exact hR j hj) i hi
  rw [widen_apply_of_le _ _ hi, abs_mul] at h1
  refine le_trans ?_ h1
  have h2 : 1 ≤ |1 + τ s * c (headSq k e)| := by
    refine le_trans ?_ (le_abs_self _)
    have := mul_nonneg (hτ0 s) (hc0 (headSq k e))
    linarith
  exact le_mul_of_one_le_left (abs_nonneg _) h2

/-- The class of the confined families in the cylinder over the first `k` coordinates. -/
def cylinderClass (D : FieldKind (EuclideanSpace ℝ (Fin N))) (d k : ℕ) : FamilyClass (Member D) :=
  (confinedClass D d k).sub fun μ => ∀ e ∈ carrier μ, ∀ i : Fin N, k ≤ i → |e i| < 1

/-- The inclusion of the manifolds in a cylinder into the confined manifolds is a **weak
equivalence**. -/
theorem isWeakEquivalence_cylinder : Canon.IsWeakEquivalence
    (FamilyClass.inclHom (F := cylinderClass D d k) (G := confinedClass D d k)
      fun _ hv => hv.1) := by
  refine FamilyClass.isWeakEquivalence_inclHom_of_deformation _ fun l v hv hb => ?_
  obtain ⟨c, hc, hc0, hvc⟩ := exists_contDiff_bound hv.2
  have hle : ∀ {t : ℝ}, 0 ≤ t → ∀ e : EuclideanSpace ℝ (Fin N), 1 ≤ 1 + t * c (headSq k e) :=
    fun ht e => le_add_of_nonneg_right (mul_nonneg ht (hc0 _))
  refine ⟨fun z => press k c z.2 (v z.1), isMember_press hv hc hc0 continuous_fst
    (continuous_subtype_val.comp continuous_snd) fun z => z.2.2.1, fun s => press_zero _,
    ⟨isMember_press hv hc hc0 continuous_id continuous_const fun _ => zero_le_one,
      fun s e he i hi => ?_⟩,
    ⟨isMember_press hb.1 hc hc0 continuous_fst (continuous_subtype_val.comp continuous_snd)
      fun z => z.2.2.1, fun z e he i hi => ?_⟩⟩
  · have h1 := hvc s _ (mem_carrier_press.1 he) i hi
    rw [headSq_widen, widen_apply_of_le _ _ hi, abs_mul] at h1
    change |1 + 1 * c (headSq k e)| * |e i| ≤ _ at h1
    rw [abs_of_nonneg (zero_le_one.trans (hle zero_le_one e))] at h1
    by_contra h2
    have h3 := hc0 (headSq k e)
    nlinarith [not_lt.1 h2]
  · have h1 := hb.2 z.1 _ (mem_carrier_press.1 he) i hi
    rw [widen_apply_of_le _ _ hi, abs_mul,
      abs_of_nonneg (zero_le_one.trans (hle z.2.2.1 e))] at h1
    exact (le_mul_of_one_le_left (abs_nonneg _) (hle z.2.2.1 e)).trans_lt h1

variable {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- The manifolds in the cylinder classify the families in the cylinder. -/
theorem classifies_cylinder {m n : ℕ} (h : m = n) :
    Classifies (cylinderClass (Stages.kind θ n) d 1)
      fun M : longManifolds (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d m 1 =>
        castMember h M.1 where
  injective := (classifies_castMember h).injective.comp Subtype.val_injective
  isMember f := ⟨isMember_castMember_longManifolds h f, by
    subst h
    exact fun x e he => (f x).2 e ((carrier_toMember _).le he)⟩
  exists_eq v hv := by
    subst h
    obtain ⟨f, hf⟩ := (classifies_castMember (θ := θ) rfl).exists_eq v hv.1.1
    have hfv : ∀ x, (f x).manifold.1 = carrier (v x) := fun x =>
      (carrier_toMember (f x)).symm.trans (congrArg carrier (congrFun hf x))
    exact ⟨⟨fun x => ⟨f x, fun e he => hv.2 x e ((hfv x).le he)⟩, f.continuous.subtype_mk _⟩, hf⟩

/-- **The long manifolds in the cylinder** form a space weakly equivalent to that of the confined
ones. -/
theorem isWeakEquivalence_longHom {m n : ℕ} (h : m = n) :
    Canon.IsWeakEquivalence (longHom θ h) := by
  have hh := classifies_cylinder (θ := θ) h
  have := hh.isIso_singularHom
  have e : longHom θ h = (cylinderClass (Stages.kind θ n) d 1).singularHom _ hh.isMember ≫
      FamilyClass.inclHom fun _ hv => hv.1 := rfl
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp isWeakEquivalence_cylinder

end Links5.SubmanifoldSpace
