import Canon.Models.GradedVec.Monoidal

open CategoryTheory MonoidalCategory TensorProduct

namespace CategoryTheory.GradedVec

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {β : Bichar k A}

/-- The dual `(ᘁX) a = (X (-a))*`. -/
abbrev dual (X : GrVec k A β) : GrVec k A β := (dualObj (fib X) : A → FGModuleCat.{0} k)

namespace RigidAux

/-- `coevaluation` at `c` is `c` times its value at `1`. -/
theorem coevaluation_apply (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (c : k) : coevaluation k V c = c • coevaluation k V 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

/-- A linear map evaluated on the basis expansion of `y` is its value at `y`. -/
theorem sum_coord_smul {W M : Type} [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M]
    (T : W →ₗ[k] M) (y : W) [Fintype (Module.Basis.ofVectorSpaceIndex k W)] :
    ∑ i, (Module.Basis.ofVectorSpace k W).repr y i • T i = T y := by
  conv_rhs => rw [← (Module.Basis.ofVectorSpace k W).sum_repr y]
  simp [map_sum]

omit [Fintype A] [DecidableEq A] in
/-- Every tensor in `(Z0 0 → k) ⊗ M` is `1 ⊗ m`, `m` its image under `lid`. -/
theorem z0_tmul_eq {M : Type} [AddCommGroup M] [Module k M]
    (t : (Z0 (0 : A) → k) ⊗[k] M) :
    (fun _ => (1 : k)) ⊗ₜ
      TensorProduct.lid k M (map (LinearMap.proj ⟨rfl⟩) LinearMap.id t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, tmul_add, hs, ht]
  | tmul f m =>
    rw [map_tmul, lid_tmul, ← smul_tmul]
    congr 1
    funext ⟨p⟩
    simp

/-- A map out of `Π c, N c` after `piRight.symm`, as a sum over components. -/
theorem map_piRight_symm {ι : Type} [Fintype ι] [DecidableEq ι] {M P : Type} {N : ι → Type}
    [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P] [∀ c, AddCommGroup (N c)]
    [∀ c, Module k (N c)] (F : (∀ c, N c) →ₗ[k] P) (f : ∀ c, M ⊗[k] N c) :
    map LinearMap.id F ((piRight k k M N).symm f) =
      ∑ c, map LinearMap.id (F ∘ₗ LinearMap.single k N c) (f c) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  generalize f c = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [Pi.single_add, map_add, map_add, hs, ht, map_add]
  | tmul m n => simp

omit [Fintype A] [DecidableEq A] in
/-- The transport of a dual vector is precomposition with a transport. -/
theorem trD_apply (X : A → FGModuleCat.{0} k) {a b : A} (h : a = b) (ξ : dualObj X a)
    (y : X (-b)) : tr (dualObj X) h ξ y = ξ (tr X (by rw [h]) y) := by
  subst h; rfl

/-- A functional evaluated on a basis expansion, as a sum of products. -/
theorem sum_apply_mul_repr {W V : Type} [AddCommGroup W] [Module k W] [AddCommGroup V]
    [Module k V] [Fintype (Module.Basis.ofVectorSpaceIndex k W)] (φ : Module.Dual k V)
    (T : W →ₗ[k] V) (y : W) :
    ∑ i : Module.Basis.ofVectorSpaceIndex k W,
      φ (T i) * (Module.Basis.ofVectorSpace k W).repr y i = φ (T y) := by
  have := sum_coord_smul (φ ∘ₗ T) y
  simp only [LinearMap.comp_apply, smul_eq_mul] at this
  simpa [mul_comm] using this

omit [Fintype A] [DecidableEq A] in
/-- The transport in `dualObj X` is the dual map of a transport in `X`. -/
theorem trD_eq (X : A → FGModuleCat.{0} k) {a b : A} (h : a = b) :
    tr (dualObj X) h = (tr X (by rw [h]) : X (-b) →ₗ[k] X (-a)).dualMap := by
  subst h; rfl

/-- A functional is the sum of its values on a basis times the coordinates. -/
theorem sum_apply_smul_coord {W M : Type} [AddCommGroup W] [Module k W] [AddCommGroup M]
    [Module k M] [Fintype (Module.Basis.ofVectorSpaceIndex k W)] (T : W →ₗ[k] M)
    (φ : Module.Dual k M) :
    ∑ i : Module.Basis.ofVectorSpaceIndex k W,
      φ (T i) • (Module.Basis.ofVectorSpace k W).coord i = φ ∘ₗ T := by
  rw [← (Module.Basis.ofVectorSpace k W).sum_dual_apply_smul_coord (φ ∘ₗ T)]
  simp

omit [Fintype A] [DecidableEq A] in
/-- Every tensor in `M ⊗ (Z0 e → k)`, `e = 0`, is `m ⊗ 1`, `m` its image by `rid`. -/
theorem z0_tmul_eq' {e : A} (he : e = 0) {M : Type} [AddCommGroup M] [Module k M]
    (t : M ⊗[k] (Z0 e → k)) :
    TensorProduct.rid k M (map LinearMap.id (LinearMap.proj ⟨he⟩) t) ⊗ₜ (fun _ => (1 : k)) =
      t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, add_tmul, hs, ht]
  | tmul m f =>
    rw [map_tmul, rid_tmul, smul_tmul]
    congr 1
    funext ⟨p⟩
    simp

omit [Fintype A] [DecidableEq A] in
/-- Tensors in `M ⊗ (Z0 e → k)`, `e = 0`, agree if their images under `rid` agree. -/
theorem z0_ext' {e : A} (he : e = 0) {M : Type} [AddCommGroup M] [Module k M]
    {t t' : M ⊗[k] (Z0 e → k)}
    (h : TensorProduct.rid k M (map LinearMap.id (LinearMap.proj ⟨he⟩) t) =
      TensorProduct.rid k M (map LinearMap.id (LinearMap.proj ⟨he⟩) t')) : t = t' := by
  rw [← z0_tmul_eq' he t, ← z0_tmul_eq' he t', h]

omit [Fintype A] [DecidableEq A] in
/-- Tensors in `(Z0 0 → k) ⊗ M` agree if their images under `lid` agree. -/
theorem z0_ext {M : Type} [AddCommGroup M] [Module k M] {t t' : (Z0 (0 : A) → k) ⊗[k] M}
    (h : TensorProduct.lid k M (map (LinearMap.proj ⟨rfl⟩) LinearMap.id t) =
      TensorProduct.lid k M (map (LinearMap.proj ⟨rfl⟩) LinearMap.id t')) : t = t' := by
  rw [← z0_tmul_eq t, ← z0_tmul_eq t', h]

/-- The first zigzag identity of the left pairing on the fibre `g`. -/
theorem zigL1_fib (X : A → FGModuleCat.{0} k) (g : A) :
    tensorHomFib (fun g => FGModuleCat.ofHom (evFib X g)) (fun a => 𝟙 (X a)) g ∘ₗ
      assocInvFib X (dualObj X) X g ∘ₗ
      tensorHomFib (fun a => 𝟙 (X a)) (fun g => FGModuleCat.ofHom (coevFib X g)) g =
    leftUnitorInvFib X g ∘ₗ rightUnitorFib X g := by
  refine LinearMap.pi_ext fun a t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp only [Pi.single_zero, map_zero]
  | add s t hs ht => simp only [Pi.single_add, map_add, hs, ht]
  | tmul x u =>
    funext c
    by_cases hc : c = 0
    swap
    · have : IsEmpty (Z0 c) := ⟨fun h => hc h.down⟩
      exact Subsingleton.elim _ _
    subst hc
    by_cases ha : g = a
    swap
    · have : IsEmpty (Z0 (g - a)) := ⟨fun h => ha (sub_eq_zero.mp h.down)⟩
      rw [Subsingleton.elim u 0, tmul_zero, Pi.single_zero, map_zero, map_zero]
    subst ha
    simp [tensorHomFib, assocInvFib, leftUnitorInvFib, rightUnitorFib]
    rw [Finset.sum_eq_single g]
    rotate_left
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
    · simp
    apply z0_ext
    simp [evFib, coevFib]
    rw [coevaluation_apply, coevaluation_apply_one]
    simp [tmul_sum, sum_tmul]
    congr 1
    rw [Finset.sum_comm, Finset.sum_eq_single g]
    rotate_left
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
    simp [tr_tr]
    rw [sum_coord_smul, tr_tr]

/-- The second zigzag identity of the left pairing on the fibre `g`. -/
theorem zigL2_fib (X : A → FGModuleCat.{0} k) (g : A) :
    tensorHomFib (fun a => 𝟙 (dualObj X a)) (fun g => FGModuleCat.ofHom (evFib X g)) g ∘ₗ
      assocFib (dualObj X) X (dualObj X) g ∘ₗ
      tensorHomFib (fun g => FGModuleCat.ofHom (coevFib X g)) (fun a => 𝟙 (dualObj X a)) g =
    rightUnitorInvFib (dualObj X) g ∘ₗ leftUnitorFib (dualObj X) g := by
  refine LinearMap.pi_ext fun a t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp only [Pi.single_zero, map_zero]
  | add s t hs ht => simp only [Pi.single_add, map_add, hs, ht]
  | tmul u ξ =>
    funext c
    by_cases hc : g = c
    swap
    · have : IsEmpty (Z0 (g - c)) := ⟨fun h => hc (sub_eq_zero.mp h.down)⟩
      exact Subsingleton.elim _ _
    subst hc
    obtain ⟨x, rfl⟩ : ∃ x, a = g + x := ⟨a - g, by abel⟩
    by_cases ha : g + x = 0
    swap
    · have : IsEmpty (Z0 (g + x)) := ⟨fun h => ha h.down⟩
      rw [Subsingleton.elim u 0, zero_tmul, Pi.single_zero, map_zero, map_zero]
    apply z0_ext' (sub_self g)
    simp only [LinearMap.comp_apply]
    rw [CoherenceAux.leftUnitorFib_single, dif_pos ha]
    simp [tensorHomFib, assocFib, rightUnitorInvFib, evFib, coevFib, map_piRight_symm]
    rw [Finset.sum_eq_single x]
    rotate_left
    · intro b _ hb
      rw [Pi.single_eq_of_ne (by simpa using hb)]
      simp
    · simp
    simp only [Pi.single_eq_same, map_tmul, LinearMap.id_apply]
    simp only [dif_pos ha]
    simp
    rw [coevaluation_apply, coevaluation_apply_one]
    simp
    rw [← smul_tmul', sum_tmul]
    simp [map_sum]
    congr 1
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    rotate_left
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
    simp [tr_tr]
    rw [sum_apply_smul_coord]
    ext y
    simp only [LinearMap.comp_apply]
    rw [trD_apply, trD_apply, tr_tr]

/-- The first zigzag identity of the right pairing on the fibre `g`. -/
theorem zigR1_fib (X : A → FGModuleCat.{0} k) (g : A) :
    tensorHomFib (fun g => FGModuleCat.ofHom (evRightFib X g))
        (fun a => 𝟙 (dualObj X a)) g ∘ₗ
      assocInvFib (dualObj X) X (dualObj X) g ∘ₗ
      tensorHomFib (fun a => 𝟙 (dualObj X a))
        (fun g => FGModuleCat.ofHom (coevRightFib X g)) g =
    leftUnitorInvFib (dualObj X) g ∘ₗ rightUnitorFib (dualObj X) g := by
  refine LinearMap.pi_ext fun a t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp only [Pi.single_zero, map_zero]
  | add s t hs ht => simp only [Pi.single_add, map_add, hs, ht]
  | tmul x u =>
    funext c
    by_cases hc : c = 0
    swap
    · have : IsEmpty (Z0 c) := ⟨fun h => hc h.down⟩
      exact Subsingleton.elim _ _
    subst hc
    by_cases ha : g = a
    swap
    · have : IsEmpty (Z0 (g - a)) := ⟨fun h => ha (sub_eq_zero.mp h.down)⟩
      rw [Subsingleton.elim u 0, tmul_zero, Pi.single_zero, map_zero, map_zero]
    subst ha
    simp [tensorHomFib, assocInvFib, leftUnitorInvFib, rightUnitorFib]
    rw [Finset.sum_eq_single g]
    rotate_left
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
    · simp
    apply z0_ext
    simp [evRightFib, coevRightFib]
    rw [coevaluation_apply, coevaluation_apply_one]
    simp [tmul_sum, sum_tmul]
    congr 1
    rw [Finset.sum_comm, Finset.sum_eq_single g]
    rotate_left
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
    simp only [trD_eq]
    ext y
    simp [tr_tr]
    rw [sum_apply_mul_repr, tr_tr]

/-- The second zigzag identity of the right pairing on the fibre `g`. -/
theorem zigR2_fib (X : A → FGModuleCat.{0} k) (g : A) :
    tensorHomFib (fun a => 𝟙 (X a)) (fun g => FGModuleCat.ofHom (evRightFib X g)) g ∘ₗ
      assocFib X (dualObj X) X g ∘ₗ
      tensorHomFib (fun g => FGModuleCat.ofHom (coevRightFib X g)) (fun a => 𝟙 (X a)) g =
    rightUnitorInvFib X g ∘ₗ leftUnitorFib X g := by
  refine LinearMap.pi_ext fun a t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp only [Pi.single_zero, map_zero]
  | add s t hs ht => simp only [Pi.single_add, map_add, hs, ht]
  | tmul u ξ =>
    funext c
    by_cases hc : g = c
    swap
    · have : IsEmpty (Z0 (g - c)) := ⟨fun h => hc (sub_eq_zero.mp h.down)⟩
      exact Subsingleton.elim _ _
    subst hc
    obtain ⟨x, rfl⟩ : ∃ x, a = g + x := ⟨a - g, by abel⟩
    by_cases ha : g + x = 0
    swap
    · have : IsEmpty (Z0 (g + x)) := ⟨fun h => ha h.down⟩
      rw [Subsingleton.elim u 0, zero_tmul, Pi.single_zero, map_zero, map_zero]
    apply z0_ext' (sub_self g)
    simp only [LinearMap.comp_apply]
    rw [CoherenceAux.leftUnitorFib_single, dif_pos ha]
    simp [tensorHomFib, assocFib, rightUnitorInvFib, evRightFib, coevRightFib, map_piRight_symm]
    rw [Finset.sum_eq_single x]
    rotate_left
    · intro b _ hb
      rw [Pi.single_eq_of_ne (by simpa using hb)]
      simp
    · simp
    simp only [Pi.single_eq_same, map_tmul, LinearMap.id_apply]
    simp only [dif_pos ha]
    simp
    rw [coevaluation_apply, coevaluation_apply_one]
    simp
    rw [← smul_tmul', sum_tmul]
    simp [map_sum]
    congr 1
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    rotate_left
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
    simp only [trD_eq]
    simp [tr_tr]
    exact sum_coord_smul LinearMap.id _

end RigidAux

open RigidAux

/-- The first zigzag identity of `exactPairingLeft`. -/
theorem exactPairingLeft_coevaluation_evaluation' (X : GrVec k A β) :
    X ◁ (homMk fun g => coevFib (fib X) g : 𝟙_ (GrVec k A β) ⟶ dual X ⊗ X) ≫
        (α_ X (dual X) X).inv ≫
        (homMk fun g => evFib (fib X) g : X ⊗ dual X ⟶ 𝟙_ _) ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv :=
  hom_ext fun g => zigL1_fib (fib X) g

/-- The second zigzag identity of `exactPairingLeft`. -/
theorem exactPairingLeft_evaluation_coevaluation' (X : GrVec k A β) :
    (homMk fun g => coevFib (fib X) g : 𝟙_ (GrVec k A β) ⟶ dual X ⊗ X) ▷ dual X ≫
        (α_ (dual X) X (dual X)).hom ≫
        dual X ◁ (homMk fun g => evFib (fib X) g : X ⊗ dual X ⟶ 𝟙_ _) =
      (λ_ (dual X)).hom ≫ (ρ_ (dual X)).inv :=
  hom_ext fun g => zigL2_fib (fib X) g

/-- The first zigzag identity of `exactPairingRight`. -/
theorem exactPairingRight_coevaluation_evaluation' (X : GrVec k A β) :
    dual X ◁ (homMk fun g => coevRightFib (fib X) g : 𝟙_ (GrVec k A β) ⟶ X ⊗ dual X) ≫
        (α_ (dual X) X (dual X)).inv ≫
        (homMk fun g => evRightFib (fib X) g : dual X ⊗ X ⟶ 𝟙_ _) ▷ dual X =
      (ρ_ (dual X)).hom ≫ (λ_ (dual X)).inv :=
  hom_ext fun g => zigR1_fib (fib X) g

/-- The second zigzag identity of `exactPairingRight`. -/
theorem exactPairingRight_evaluation_coevaluation' (X : GrVec k A β) :
    (homMk fun g => coevRightFib (fib X) g : 𝟙_ (GrVec k A β) ⟶ X ⊗ dual X) ▷ X ≫
        (α_ X (dual X) X).hom ≫
        X ◁ (homMk fun g => evRightFib (fib X) g : dual X ⊗ X ⟶ 𝟙_ _) =
      (λ_ X).hom ≫ (ρ_ X).inv :=
  hom_ext fun g => zigR2_fib (fib X) g

/-- `ᘁX` is a left dual of `X`. -/
noncomputable instance exactPairingLeft (X : GrVec k A β) : ExactPairing (dual X) X where
  coevaluation' := homMk fun g => coevFib (fib X) g
  evaluation' := homMk fun g => evFib (fib X) g
  coevaluation_evaluation' := exactPairingLeft_coevaluation_evaluation' X
  evaluation_coevaluation' := exactPairingLeft_evaluation_coevaluation' X

/-- `ᘁX` is a right dual of `X`. -/
noncomputable instance exactPairingRight (X : GrVec k A β) : ExactPairing X (dual X) where
  coevaluation' := homMk fun g => coevRightFib (fib X) g
  evaluation' := homMk fun g => evRightFib (fib X) g
  coevaluation_evaluation' := exactPairingRight_coevaluation_evaluation' X
  evaluation_coevaluation' := exactPairingRight_evaluation_coevaluation' X

/-- `GrVec k A β` is rigid, with `dual X` on both sides. -/
noncomputable instance : RigidCategory (GrVec k A β) where
  rightDual X := ⟨dual X⟩
  leftDual X := ⟨dual X⟩

end CategoryTheory.GradedVec
