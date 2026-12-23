/-
Graded matrix factorizations as equivariant matrix factorizations.
-/
import Canon.Algebra.Homology.MatrixFactorization.Graded
import Canon.Lemmas.SharedLemmasB.GradedFactorizations.Parity

/-!
# Graded and equivariant matrix factorizations

A graded matrix factorization in the sense of Khovanov and Rozansky has two free graded modules with
homogeneous differentials. An equivariant one in the sense of Oblomkov and Rozansky has a
representation, and operators that vary over a space. Without a copy of the Borel subgroup, and if
only the second scaling moves the points, the first are among the second, with the same maps and the
same homotopies.

## Main definitions

* `toEquivariant`: the functor from graded to equivariant factorizations.

## Main results

* `full_toEquivariant`, `faithful_toEquivariant`: the maps are the same.
* `homotopic_toEquivariant_iff`: the homotopies are the same.
-/

namespace SharedLemmasB.GradedFactorizations

open CategoryTheory MatrixFactorization

noncomputable section

variable {n : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n 0}

section NoRoots

/-- Without a copy of the Borel subgroup there are no roots. -/
theorem eq_empty (T : Finset (Root n 0)) : T = ∅ :=
  Finset.eq_empty_of_forall_notMem fun a _ => Fin.elim0 a.copy

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- Without a copy of the Borel subgroup there is no Chevalley–Eilenberg differential. -/
theorem ce_eq_zero (ρ : Representation ℂ (EquivGroup G n 0) W)
    (m : Finset (Root n 0) → S.Point → W) : S.ce ρ m = 0 := by
  have : IsEmpty (Root n 0) := ⟨fun a => Fin.elim0 a.copy⟩
  simp [BorelSpace.ce, BorelSpace.ceOn, Finset.univ_eq_empty]

/-- Without a copy of the Borel subgroup a field acts point by point. -/
theorem act_apply (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : S.Field W W')
    (m : Finset (Root n 0) → S.Point → W) (T : Finset (Root n 0)) (z : S.Point) :
    S.act σ σ' f m T z = f ∅ z (m ∅ z) := by
  rw [eq_empty T]
  simp [BorelSpace.act, Forms.mul]

/-- Without a copy of the Borel subgroup every field has a trivial filtration. -/
theorem exists_filtration (ρ : Representation ℂ (EquivGroup G n 0) W) (σ : W →ₗ[ℂ] W)
    (d : S.Field W W) : ∃ (N : ℕ) (Φ : ℕ → Submodule ℂ W), Φ 0 = ⊤ ∧ Φ N = ⊥ ∧ Antitone Φ ∧
      (∀ k h, ∀ w ∈ Φ k, ρ h w ∈ Φ k) ∧ (∀ k, ∀ w ∈ Φ k, σ w ∈ Φ k) ∧
        ∀ T : Finset (Root n 0), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, d T z w ∈ Φ (k + 1) :=
  ⟨1, fun k => if k = 0 then ⊤ else ⊥, rfl, rfl,
    fun i j hij => by rcases i with _ | i <;> rcases j with _ | j <;> simp_all,
    fun k h w hw => by rcases k with _ | k <;> simp_all,
    fun k w hw => by rcases k with _ | k <;> simp_all,
    fun T hT => absurd (eq_empty T) hT⟩

end NoRoots

omit [Group G] in
/-- The integral powers of the second scaling are regular. -/
theorem zpow_mem_equivGroupRing (k : ℤ) :
    (fun h : EquivGroup G n 0 => (h.2.2.2 : ℂ) ^ k) ∈ equivGroupRing R₀ n 0 := by
  have h₁ : (fun h : EquivGroup G n 0 => (h.2.2.2 : ℂ)) ∈ equivGroupRing R₀ n 0 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have h₂ : (fun h : EquivGroup G n 0 => (h.2.2.2 : ℂ)⁻¹) ∈ equivGroupRing R₀ n 0 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp only [zpow_natCast]
    exact pow_mem h₁ m
  · simp only [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem h₂ m

/-- The representation on the space with a basis of given degrees is rational. -/
theorem isRationalRep_weightRep {I : Type*} (deg : I → ℤ) :
    IsRationalRep R₀ (weightRep G n deg) := fun v => by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add v w hv hw => simp only [map_add]; exact add_mem hv hw
  | single i a =>
    simp only [weightRep_single]
    exact smul_vec_mem_regularMaps (zpow_mem_equivGroupRing (-deg i)) _

variable {X₀ X₁ Y₀ Y₁ : Type*} [AddCommGroup X₀] [Module S.ring X₀] [AddCommGroup X₁]
  [Module S.ring X₁] [AddCommGroup Y₀] [Module S.ring Y₀] [AddCommGroup Y₁] [Module S.ring Y₁]
  {I₀ I₁ J₀ J₁ : Type*} {b₀ : Module.Basis I₀ S.ring X₀} {b₁ : Module.Basis I₁ S.ring X₁}
  {c₀ : Module.Basis J₀ S.ring Y₀} {c₁ : Module.Basis J₁ S.ring Y₁} {deg : I₀ ⊕ I₁ → ℤ}
  {deg' : J₀ ⊕ J₁ → ℤ}

/-- The field of operators given by a linear map of free modules. -/
def field (b : Module.Basis (I₀ ⊕ I₁) S.ring (X₀ × X₁))
    (c : Module.Basis (J₀ ⊕ J₁) S.ring (Y₀ × Y₁)) (φ : X₀ × X₁ →ₗ[S.ring] Y₀ × Y₁) :
    S.Field (I₀ ⊕ I₁ →₀ ℂ) (J₀ ⊕ J₁ →₀ ℂ) :=
  fun _ z => matrixAt b c φ z

/-- If only the second scaling moves the points, the field of a linear map is homogeneous exactly
when the map is homogeneous and has the right parity. -/
theorem isHomogeneous_field_iff
    (hS : ∀ (h : EquivGroup G n 0) (z : S.Point), h • z = scaling G n h.2.2.2 • z) (p : ℤ)
    (φ : X₀ × X₁ →ₗ[S.ring] Y₀ × Y₁) :
    S.IsHomogeneous (weightRep G n deg) (parity I₀ I₁) (weightRep G n deg') (parity J₀ J₁) p
        (field (b₀.prod b₁) (c₀.prod c₁) φ) ↔
      φ.IsHomogeneous (grading S) (b₀.prod b₁) deg (c₀.prod c₁) deg' p ∧
        ∀ z v, parity J₀ J₁ (matrixAt (b₀.prod b₁) (c₀.prod c₁) φ z v) =
          (-1 : ℂ) ^ p • matrixAt (b₀.prod b₁) (c₀.prod c₁) φ z (parity I₀ I₁ v) := by
  refine ⟨fun h => ⟨(map_isHomogeneous_iff _ _).2 fun t z v => ?_, fun z v => ?_⟩,
    fun h => ⟨fun T w => matrixAt_mem_regularMaps _ _ φ w, fun T z v => ?_, fun s T z v => ?_⟩⟩
  · have := h.equivariant (1, 1, (1, t)) ∅ z v
    rw [hS, monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_mul] at this
    exact this
  · have := h.parity ∅ z v
    rw [Finset.card_empty, Nat.cast_zero, add_zero] at this
    exact this
  · rw [eq_empty T, Finset.card_empty, Nat.cast_zero, add_zero]
    exact h.2 z v
  · rw [hS, eq_empty T, monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_mul]
    exact (map_isHomogeneous_iff _ _).1 h.1 s.2.2.2 z v

/-- The total operator of a field without forms is the field, point by point. -/
theorem totalOp_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n 0) W) (σ : W →ₗ[ℂ] W) (f : S.Field W W)
    (m : Finset (Root n 0) → S.Point → W) (T : Finset (Root n 0)) (z : S.Point) :
    S.totalOp ρ σ f m T z = f ∅ z (m ∅ z) := by
  rw [BorelSpace.totalOp, ce_eq_zero, zero_add, act_apply]

variable {w : S.ring}

/-- The homogeneous basis of the sum of the two modules of a graded factorization. -/
abbrev basis (M : GradedMatrixFactorization.{0} (grading S) 1 w) :
    Module.Basis (M.ι₀ ⊕ M.ι₁) S.ring (M.X₀ × M.X₁) :=
  M.basis₀.prod M.basis₁

/-- The differential of a graded factorization is an odd field of degree one. -/
theorem isHomogeneous_differential
    (hS : ∀ (h : EquivGroup G n 0) (z : S.Point), h • z = scaling G n h.2.2.2 • z)
    (M : GradedMatrixFactorization.{0} (grading S) 1 w) :
    S.IsHomogeneous (weightRep G n (Sum.elim M.deg₀ M.deg₁)) (parity M.ι₀ M.ι₁)
      (weightRep G n (Sum.elim M.deg₀ M.deg₁)) (parity M.ι₀ M.ι₁) 1
      (field (basis M) (basis M) (oddMap M.d₀ M.d₁)) := by
  refine (isHomogeneous_field_iff hS 1 _).2 ⟨(oddMap_isHomogeneous_iff _ _ _).2
    ⟨M.d₀_isHomogeneous, M.d₁_isHomogeneous⟩, fun z v => ?_⟩
  rw [zpow_one, neg_one_smul]
  exact (odd_iff _).2 ⟨_, _, rfl⟩ z v

/-- The square of the differential of a graded factorization is its potential. -/
theorem differential_differential (M : GradedMatrixFactorization.{0} (grading S) 1 w) :
    oddMap M.d₀ M.d₁ ∘ₗ oddMap M.d₀ M.d₁ = w • LinearMap.id :=
  LinearMap.ext fun x => Prod.ext (LinearMap.congr_fun M.d₁_comp_d₀ x.1)
    (LinearMap.congr_fun M.d₀_comp_d₁ x.2)

/-- The matrix of the multiplication by a function is its value. -/
theorem matrixAt_smul_id {X I : Type*} [AddCommGroup X] [Module S.ring X]
    (b : Module.Basis I S.ring X) (z : S.Point) (v : I →₀ ℂ) :
    matrixAt b b (w • LinearMap.id) z v = (w : S.Point → ℂ) z • v := by
  obtain ⟨x, hx⟩ := exists_coords_eq b (const_mem_regularMaps (R := S.ring) v)
  rw [← hx z, matrixAt_coords, LinearMap.smul_apply, LinearMap.id_apply, coords_smul]

/-- A graded factorization as an equivariant one. -/
def toObj (hS : ∀ (h : EquivGroup G n 0) (z : S.Point), h • z = scaling G n h.2.2.2 • z)
    (M : GradedMatrixFactorization.{0} (grading S) 1 w) :
    MixedFactorization S (w : S.Point → ℂ) where
  carrier := M.ι₀ ⊕ M.ι₁ →₀ ℂ
  rep := weightRep G n (Sum.elim M.deg₀ M.deg₁)
  rational := isRationalRep_weightRep _
  sign := parity M.ι₀ M.ι₁
  sign_sign := parity_parity
  sign_rep h v := by
    ext i
    rw [parity, diagonal_apply, weightRep_apply, weightRep_apply, diagonal_apply, mul_left_comm]
  diff := field (basis M) (basis M) (oddMap M.d₀ M.d₁)
  homogeneous := isHomogeneous_differential hS M
  filtered := exists_filtration _ _ _
  total_total m _ := by
    funext T z
    rw [totalOp_apply, totalOp_apply, eq_empty T]
    have h := matrixAt_comp (basis M) (basis M) (basis M) (oddMap M.d₀ M.d₁) (oddMap M.d₀ M.d₁) z
    rw [differential_differential] at h
    exact (LinearMap.congr_fun h (m ∅ z)).symm.trans (matrixAt_smul_id _ _ _)

variable {M N : GradedMatrixFactorization.{0} (grading S) 1 w}
  (hS : ∀ (h : EquivGroup G n 0) (z : S.Point), h • z = scaling G n h.2.2.2 • z)

/-- Two operators on cochains that are given point by point by the matrices of linear maps are equal
exactly when the linear maps are. -/
theorem forall_matrixAt_iff (φ ψ : M.X₀ × M.X₁ →ₗ[S.ring] N.X₀ × N.X₁) :
    (∀ m ∈ S.cochains (M.ι₀ ⊕ M.ι₁ →₀ ℂ), ∀ z,
      matrixAt (basis M) (basis N) φ z (m ∅ z) = matrixAt (basis M) (basis N) ψ z (m ∅ z)) ↔
    φ = ψ := by
  refine ⟨fun h => eq_of_matrixAt_eq (basis M) (basis N) fun z => LinearMap.ext fun v => ?_,
    fun h m _ z => by rw [h]⟩
  have := h _ (BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps v)) z
  rwa [Forms.single_apply_self] at this

/-- The total operator of a graded factorization. -/
abbrev totalOf (M : GradedMatrixFactorization.{0} (grading S) 1 w) :
    (Finset (Root n 0) → S.Point → M.ι₀ ⊕ M.ι₁ →₀ ℂ) →
      Finset (Root n 0) → S.Point → M.ι₀ ⊕ M.ι₁ →₀ ℂ :=
  S.totalOp (weightRep G n (Sum.elim M.deg₀ M.deg₁)) (parity M.ι₀ M.ι₁)
    (field (basis M) (basis M) (oddMap M.d₀ M.d₁))

/-- The action on cochains of the field of a linear map. -/
abbrev actOf (φ : M.X₀ × M.X₁ →ₗ[S.ring] N.X₀ × N.X₁) :
    (Finset (Root n 0) → S.Point → M.ι₀ ⊕ M.ι₁ →₀ ℂ) →
      Finset (Root n 0) → S.Point → N.ι₀ ⊕ N.ι₁ →₀ ℂ :=
  S.act (parity M.ι₀ M.ι₁) (parity N.ι₀ N.ι₁) (field (basis M) (basis N) φ)

/-- The action of a linear map, point by point. -/
theorem actOf_apply (φ : M.X₀ × M.X₁ →ₗ[S.ring] N.X₀ × N.X₁)
    (m : Finset (Root n 0) → S.Point → M.ι₀ ⊕ M.ι₁ →₀ ℂ) (T : Finset (Root n 0)) (z : S.Point) :
    actOf φ m T z = matrixAt (basis M) (basis N) φ z (m ∅ z) :=
  act_apply _ _ _ _ _ _

/-- The total operator of a graded factorization, point by point. -/
theorem totalOf_apply (m : Finset (Root n 0) → S.Point → M.ι₀ ⊕ M.ι₁ →₀ ℂ)
    (T : Finset (Root n 0)) (z : S.Point) :
    totalOf M m T z = matrixAt (basis M) (basis M) (oddMap M.d₀ M.d₁) z (m ∅ z) :=
  totalOp_apply _ _ _ _ _ _

/-- The field of a linear map commutes with the total operators exactly when the map commutes with
the differentials. -/
theorem comm_iff (φ : M.X₀ × M.X₁ →ₗ[S.ring] N.X₀ × N.X₁) :
    (∀ m ∈ S.cochains (M.ι₀ ⊕ M.ι₁ →₀ ℂ), actOf φ (totalOf M m) = totalOf N (actOf φ m)) ↔
      φ ∘ₗ oddMap M.d₀ M.d₁ = oddMap N.d₀ N.d₁ ∘ₗ φ := by
  rw [← forall_matrixAt_iff]
  refine forall₂_congr fun m _ => ?_
  simp only [matrixAt_comp _ (basis M), matrixAt_comp _ (basis N), LinearMap.comp_apply]
  refine ⟨fun h z => ?_, fun h => funext fun T => funext fun z => ?_⟩
  · have := congrFun (congrFun h ∅) z
    rwa [actOf_apply, totalOf_apply, totalOf_apply, actOf_apply] at this
  · rw [actOf_apply, totalOf_apply, totalOf_apply, actOf_apply, h]

/-- A pair of maps commutes with the differentials exactly when it is a map of duplexes. -/
theorem prodMap_comm_iff (f₀ : M.X₀ →ₗ[S.ring] N.X₀) (f₁ : M.X₁ →ₗ[S.ring] N.X₁) :
    LinearMap.prodMap f₀ f₁ ∘ₗ oddMap M.d₀ M.d₁ = oddMap N.d₀ N.d₁ ∘ₗ LinearMap.prodMap f₀ f₁ ↔
      f₁ ∘ₗ M.d₀ = N.d₀ ∘ₗ f₀ ∧ f₀ ∘ₗ M.d₁ = N.d₁ ∘ₗ f₁ := by
  refine ⟨fun h => ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩,
    fun h => LinearMap.ext fun x => Prod.ext ?_ ?_⟩
  · exact congrArg Prod.snd (LinearMap.congr_fun h (x, 0))
  · exact congrArg Prod.fst (LinearMap.congr_fun h (0, x))
  · exact LinearMap.congr_fun h.2 x.2
  · exact LinearMap.congr_fun h.1 x.1

/-- A map of graded factorizations as a map of equivariant ones. -/
def toHom (f : M ⟶ N) : toObj hS M ⟶ toObj hS N where
  field := field (basis M) (basis N) (LinearMap.prodMap f.1.f₀ f.1.f₁)
  homogeneous := (isHomogeneous_field_iff hS 0 _).2 ⟨(prodMap_isHomogeneous_iff _ _ _).2 f.2,
    fun z v => by
      rw [zpow_zero, one_smul]
      exact (even_iff _).2 ⟨_, _, rfl⟩ z v⟩
  comm := (comm_iff _).2 ((prodMap_comm_iff _ _).2 ⟨f.1.comm₀, f.1.comm₁⟩)

/-- The field of the identity is the identity field. -/
theorem field_id (M : GradedMatrixFactorization.{0} (grading S) 1 w) :
    field (basis M) (basis M) LinearMap.id = S.idField (M.ι₀ ⊕ M.ι₁ →₀ ℂ) :=
  funext fun T => funext fun z => by
    rw [eq_empty T, BorelSpace.idField, Forms.single_apply_self]
    exact matrixAt_id _ z

/-- The field of a composite is the composite of the fields. -/
theorem field_comp {L : GradedMatrixFactorization.{0} (grading S) 1 w}
    (ψ : M.X₀ × M.X₁ →ₗ[S.ring] N.X₀ × N.X₁) (φ : L.X₀ × L.X₁ →ₗ[S.ring] M.X₀ × M.X₁) :
    field (basis L) (basis N) (ψ ∘ₗ φ) = S.compField (parity M.ι₀ M.ι₁) (parity N.ι₀ N.ι₁)
      (field (basis M) (basis N) ψ) (field (basis L) (basis M) φ) :=
  funext fun T => funext fun z => LinearMap.ext fun v => by
    rw [eq_empty T, BorelSpace.compField_apply]
    simp [field, matrixAt_comp _ (basis M)]

/-- The functor from graded to equivariant factorizations. -/
def toEquivariant : GradedMatrixFactorization.{0} (grading S) 1 w ⥤
    MixedFactorization S (w : S.Point → ℂ) where
  obj := toObj hS
  map := toHom hS
  map_id M := EquivariantFactorization.Hom.ext (field_id M)
  map_comp f g := EquivariantFactorization.Hom.ext
    (field_comp (LinearMap.prodMap g.1.f₀ g.1.f₁) (LinearMap.prodMap f.1.f₀ f.1.f₁))

/-- Every field with regular columns is that of a linear map. -/
theorem exists_field_eq {f : S.Field (M.ι₀ ⊕ M.ι₁ →₀ ℂ) (N.ι₀ ⊕ N.ι₁ →₀ ℂ)}
    (hf : ∀ T v, (fun z => f T z v) ∈ regularMaps S.ring (N.ι₀ ⊕ N.ι₁ →₀ ℂ)) :
    ∃ φ, field (basis M) (basis N) φ = f := by
  obtain ⟨φ, hφ⟩ := exists_matrixAt_eq (basis M) (basis N) (hf ∅)
  exact ⟨φ, funext fun T => funext fun z => by rw [eq_empty T]; exact hφ z⟩

/-- Every map of the equivariant factorizations comes from a map of the graded ones. -/
theorem full_toEquivariant : (toEquivariant hS (w := w)).Full := by
  refine ⟨fun {M N} g => ?_⟩
  change toObj hS M ⟶ toObj hS N at g
  obtain ⟨φ, hφ⟩ := exists_field_eq g.homogeneous.regular
  have hg := g.homogeneous
  have hc := g.comm
  rw [← hφ] at hg hc
  obtain ⟨hφ₀, hφ₁⟩ := (isHomogeneous_field_iff hS 0 φ).1 hg
  simp only [zpow_zero, one_smul] at hφ₁
  obtain ⟨f₀, f₁, rfl⟩ := (even_iff φ).1 hφ₁
  obtain ⟨h₀, h₁⟩ := (prodMap_comm_iff f₀ f₁).1 ((comm_iff _).1 hc)
  exact ⟨⟨⟨f₀, f₁, h₀, h₁⟩, (prodMap_isHomogeneous_iff _ _ _).1 hφ₀⟩,
    EquivariantFactorization.Hom.ext hφ⟩

/-- Two maps of graded factorizations with the same map of the equivariant ones are equal. -/
theorem faithful_toEquivariant : (toEquivariant hS (w := w)).Faithful := by
  refine ⟨fun {M N} f g h => ?_⟩
  have h' := eq_of_matrixAt_eq (basis M) (basis N) fun z =>
    congrFun (congrFun (congrArg EquivariantFactorization.Hom.field h) ∅) z
  exact Subtype.ext (Duplex.Hom.ext
    (LinearMap.ext fun x => congrArg Prod.fst (LinearMap.congr_fun h' (x, 0)))
    (LinearMap.ext fun x => congrArg Prod.snd (LinearMap.congr_fun h' (0, x))))

/-- The field of a difference is the difference of the fields. -/
theorem field_sub (φ ψ : M.X₀ × M.X₁ →ₗ[S.ring] N.X₀ × N.X₁) :
    field (basis M) (basis N) (φ - ψ) = field (basis M) (basis N) φ - field (basis M) (basis N) ψ :=
  funext fun _ => funext fun z => matrixAt_sub (basis M) (basis N) φ ψ z

/-- The action of a linear map is the commutator of the total operators with that of a second one
exactly when the first is the commutator of the differentials with the second. -/
theorem commutator_iff (φ χ : M.X₀ × M.X₁ →ₗ[S.ring] N.X₀ × N.X₁) :
    (∀ m ∈ S.cochains (M.ι₀ ⊕ M.ι₁ →₀ ℂ),
        actOf φ m = totalOf N (actOf χ m) + actOf χ (totalOf M m)) ↔
      φ = oddMap N.d₀ N.d₁ ∘ₗ χ + χ ∘ₗ oddMap M.d₀ M.d₁ := by
  rw [← forall_matrixAt_iff]
  refine forall₂_congr fun m _ => ?_
  simp only [matrixAt_add, matrixAt_comp _ (basis M), matrixAt_comp _ (basis N),
    LinearMap.add_apply, LinearMap.comp_apply]
  refine ⟨fun h z => ?_, fun h => funext fun T => funext fun z => ?_⟩
  · have := congrFun (congrFun h ∅) z
    rwa [Pi.add_apply, Pi.add_apply, actOf_apply, totalOf_apply, actOf_apply, actOf_apply,
      totalOf_apply] at this
  · rw [Pi.add_apply, Pi.add_apply, actOf_apply, totalOf_apply, actOf_apply, actOf_apply,
      totalOf_apply, h]

/-- The equation of a homotopy, on the sums of the two modules and on the modules. -/
theorem prodMap_sub_eq_iff (f₀ g₀ : M.X₀ →ₗ[S.ring] N.X₀) (f₁ g₁ : M.X₁ →ₗ[S.ring] N.X₁)
    (h₀ : M.X₀ →ₗ[S.ring] N.X₁) (h₁ : M.X₁ →ₗ[S.ring] N.X₀) :
    LinearMap.prodMap f₀ f₁ - LinearMap.prodMap g₀ g₁ =
        oddMap N.d₀ N.d₁ ∘ₗ oddMap h₀ h₁ + oddMap h₀ h₁ ∘ₗ oddMap M.d₀ M.d₁ ↔
      f₀ - g₀ = h₁ ∘ₗ M.d₀ + N.d₁ ∘ₗ h₀ ∧ f₁ - g₁ = h₀ ∘ₗ M.d₁ + N.d₀ ∘ₗ h₁ := by
  rw [add_comm]
  refine ⟨fun h => ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩,
    fun h => LinearMap.ext fun x => Prod.ext ?_ ?_⟩
  · exact congrArg Prod.fst (LinearMap.congr_fun h (x, 0))
  · exact congrArg Prod.snd (LinearMap.congr_fun h (0, x))
  · exact LinearMap.congr_fun h.1 x.1
  · exact LinearMap.congr_fun h.2 x.2

include hS in
/-- A linear map has an odd field of degree minus one exactly when it exchanges the summands by two
maps of that degree. -/
theorem isHomogeneous_neg_one_iff (χ : M.X₀ × M.X₁ →ₗ[S.ring] N.X₀ × N.X₁) :
    S.IsHomogeneous (weightRep G n (Sum.elim M.deg₀ M.deg₁)) (parity M.ι₀ M.ι₁)
        (weightRep G n (Sum.elim N.deg₀ N.deg₁)) (parity N.ι₀ N.ι₁) (-1)
        (field (basis M) (basis N) χ) ↔
      ∃ h₀ h₁, χ = oddMap h₀ h₁ ∧
        h₀.IsHomogeneous (grading S) M.basis₀ M.deg₀ N.basis₁ N.deg₁ (-1) ∧
          h₁.IsHomogeneous (grading S) M.basis₁ M.deg₁ N.basis₀ N.deg₀ (-1) := by
  rw [isHomogeneous_field_iff hS, zpow_neg_one, inv_neg_one]
  simp only [neg_one_smul]
  rw [odd_iff]
  constructor
  · rintro ⟨hχ, h₀, h₁, rfl⟩
    exact ⟨h₀, h₁, rfl, (oddMap_isHomogeneous_iff _ _ _).1 hχ⟩
  · rintro ⟨h₀, h₁, rfl, h⟩
    exact ⟨(oddMap_isHomogeneous_iff _ _ _).2 h, h₀, h₁, rfl⟩

/-- Two maps of graded factorizations are homotopic exactly when the maps of the equivariant ones
are. -/
theorem homotopic_toEquivariant_iff (f g : M ⟶ N) :
    EquivariantFactorization.homotopic ((toEquivariant hS).map f) ((toEquivariant hS).map g) ↔
      GradedMatrixFactorization.homotopic f g := by
  constructor
  · rintro ⟨h, hh, hd⟩
    obtain ⟨χ, rfl⟩ := exists_field_eq hh.regular
    obtain ⟨h₀, h₁, rfl, k₀, k₁⟩ := (isHomogeneous_neg_one_iff hS χ).1 hh
    have hd' := (commutator_iff (LinearMap.prodMap f.1.f₀ f.1.f₁ - LinearMap.prodMap g.1.f₀ g.1.f₁)
      (oddMap h₀ h₁)).1 fun m hm => by
        rw [actOf, field_sub]
        exact hd m hm
    obtain ⟨e₀, e₁⟩ := (prodMap_sub_eq_iff _ _ _ _ _ _).1 hd'
    exact ⟨⟨h₀, h₁, e₀, e₁⟩, k₀, k₁⟩
  · rintro ⟨h, k₀, k₁⟩
    refine ⟨field (basis M) (basis N) (oddMap h.h₀ h.h₁),
      (isHomogeneous_neg_one_iff hS _).2 ⟨h.h₀, h.h₁, rfl, k₀, k₁⟩, fun m hm => ?_⟩
    have := (commutator_iff _ _).2 ((prodMap_sub_eq_iff _ _ _ _ _ _).2 ⟨h.eq₀, h.eq₁⟩) m hm
    rw [actOf, field_sub] at this
    exact this

end

end SharedLemmasB.GradedFactorizations
