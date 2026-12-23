/-
The diagonal and its graphs in triple products.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ComorphismClosed
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.MapIdentities
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardContraction

/-!
# The diagonal and its graphs in triple products

For a diagram `X` whose opens are the intersections of charts the diagonal is affine: a pair of
opens meets it in their union of charts.  Its base changes to the triple products of convolution
are the graphs of the projections to `X`; they are sections of the projections, some chart pulls
back to all of every open, and the pullbacks of the ideal of the diagonal cut them out.

## Main definitions and results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.diagonalComorphism`, `leftGraph`, `rightGraph`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.ker_leftGraph`, `ker_rightGraph`
-/

open CategoryTheory TensorProduct

noncomputable section

namespace KernelCalculus

/-- The kernel of a surjection composed with an equivalence, as an image. -/
theorem RingHom.ker_eq_map_of_comp_algEquiv {k A B C D : Type} [CommRing k] [CommRing A]
    [CommRing B] [CommRing C] [CommRing D] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
    (ρ : A →ₐ[k] D) (e : A ≃ₐ[k] C) (f : C →ₐ[k] D) (i : B →ₐ[k] C) (j : B →ₐ[k] A)
    (hρ : ∀ x, ρ x = f (e x)) (hj : ∀ y, e (j y) = i y) (I : Ideal B)
    (hf : RingHom.ker f = I.map i) :
    RingHom.ker ρ = I.map j := by
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun y hy => ?_)
  · have hx' : e x ∈ I.map i := hf ▸ (RingHom.mem_ker.2 ((hρ x).symm.trans hx))
    have hij : i = (e : A →ₐ[k] C).comp j := AlgHom.ext fun y => (hj y).symm
    rw [hij] at hx'
    rw [← e.symm_apply_apply x]
    generalize e x = z at hx'
    induction hx' using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      exact (e.symm_apply_apply (j w)).symm ▸ Ideal.mem_map_of_mem _ hw
    | zero => exact (map_zero e.symm).symm ▸ zero_mem _
    | add a b _ _ ha hb => exact (map_add e.symm a b).symm ▸ add_mem ha hb
    | smul r a _ ha => exact (map_mul e.symm r a).symm ▸ Ideal.mul_mem_left _ _ ha
  · show ρ (j y) = 0
    rw [hρ, hj]
    exact RingHom.mem_ker.1 (hf ▸ Ideal.mem_map_of_mem i hy)

end KernelCalculus

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [DecidableEq ι] {P : Type} [Preorder P]

/-- The union of two sets of charts. -/
def chartUnion (U : {s : Finset ι // s.Nonempty} × {s : Finset ι // s.Nonempty}) :
    {s : Finset ι // s.Nonempty} :=
  ⟨U.1.1 ∪ U.2.1, U.1.2.mono Finset.subset_union_left⟩

theorem le_chartUnion_left (U : {s : Finset ι // s.Nonempty} × {s : Finset ι // s.Nonempty}) :
    U.1 ≤ chartUnion U :=
  Finset.subset_union_left

theorem le_chartUnion_right (U : {s : Finset ι // s.Nonempty} × {s : Finset ι // s.Nonempty}) :
    U.2 ≤ chartUnion U :=
  Finset.subset_union_right

theorem monotone_chartUnion : Monotone (chartUnion (ι := ι)) := fun _ _ h =>
  Finset.union_subset_union h.1 h.2

open PullbackExternal

variable (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Z : GradedRingDiagram P)

/-- The diagonal as an affine morphism. -/
def diagonalComorphism : Comorphism (X.prod X) X :=
  .ofMap (Map.diagonal X) chartUnion monotone_chartUnion
    fun U => ⟨le_chartUnion_left U, le_chartUnion_right U⟩

theorem diagonalComorphism_tmul (U : {s : Finset ι // s.Nonempty} × {s : Finset ι // s.Nonempty})
    (a : X.ring U.1) (b : X.ring U.2) :
    (diagonalComorphism X).app U (a ⊗ₜ[ℂ] b) =
      X.res (le_chartUnion_left U) a * X.res (le_chartUnion_right U) b :=
  (congrArg ((Map.diagonal X).app (chartUnion U)) (Algebra.TensorProduct.map_tmul _ _ a b)).trans
    (Map.lift_app_tmul (Map.id X) (Map.id X) (chartUnion U) _ _)

theorem isSectionOf_diagonal_fst : (diagonalComorphism X).IsSectionOf (Map.fst X X) :=
  Comorphism.isSectionOf_ofMap (Map.lift_fst _ _)

theorem isSectionOf_diagonal_snd : (diagonalComorphism X).IsSectionOf (Map.snd X X) :=
  Comorphism.isSectionOf_ofMap (Map.lift_snd _ _)

/-- The graph of the first projection of `X × Z`, in `X × (X × Z)`. -/
def leftGraph : Comorphism (X.prod (X.prod Z)) (X.prod Z) :=
  .ofMap (Map.lift (Map.fst X Z) (Map.id (X.prod Z)))
    (fun U => (chartUnion (U.2.1, U.1), U.2.2))
    (fun _ _ h => ⟨monotone_chartUnion ⟨h.2.1, h.1⟩, h.2.2⟩)
    fun U => ⟨le_chartUnion_right (U.2.1, U.1), ⟨le_chartUnion_left (U.2.1, U.1), le_rfl⟩⟩

/-- The graph of the second projection of `Z × X`, in `X × (Z × X)`. -/
def rightGraph : Comorphism (X.prod (Z.prod X)) (Z.prod X) :=
  .ofMap (Map.lift (Map.snd Z X) (Map.id (Z.prod X)))
    (fun U => (U.2.1, chartUnion (U.1, U.2.2)))
    (fun _ _ h => ⟨h.2.1, monotone_chartUnion ⟨h.1, h.2.2⟩⟩)
    fun U => ⟨le_chartUnion_left (U.1, U.2.2), ⟨le_rfl, le_chartUnion_right (U.1, U.2.2)⟩⟩

theorem isSectionOf_leftGraph_snd : (leftGraph X Z).IsSectionOf (Map.snd X (X.prod Z)) :=
  Comorphism.isSectionOf_ofMap (Map.lift_snd _ _)

theorem isSectionOf_rightGraph_snd : (rightGraph X Z).IsSectionOf (Map.snd X (Z.prod X)) :=
  Comorphism.isSectionOf_ofMap (Map.lift_snd _ _)

theorem isSectionOf_leftGraph_proj₂₃ : (leftGraph X Z).IsSectionOf (Map.proj₂₃ X X Z) :=
  Comorphism.isSectionOf_ofMap <| by
    rw [Map.proj₂₃, Map.comp_lift, Map.lift_fst, ← Map.comp_assoc, Map.lift_snd]
    exact Map.lift_fst_snd

theorem isSectionOf_rightGraph_proj₁₂ : (rightGraph X Z).IsSectionOf (Map.proj₁₂ Z X X) :=
  Comorphism.isSectionOf_ofMap <| by
    rw [Map.proj₁₂, Map.comp_lift, Map.lift_fst, ← Map.comp_assoc, Map.lift_snd]
    exact Map.lift_fst_snd

theorem leftGraph_tmul (U : {s : Finset ι // s.Nonempty} × {s : Finset ι // s.Nonempty} × P)
    (a : X.ring U.1) (b : X.ring U.2.1) (c : Z.ring U.2.2) :
    (leftGraph X Z).app U (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) =
      ((diagonalComorphism X).app (U.2.1, U.1) (b ⊗ₜ[ℂ] a)) ⊗ₜ[ℂ] c := by
  refine (congrArg ((Map.lift (Map.fst X Z) (Map.id (X.prod Z))).app
      (chartUnion (U.2.1, U.1), U.2.2))
    ((res_tmulFn X (U := U.1) (le_chartUnion_right (U.2.1, U.1))
      (show U.2 ≤ (chartUnion (U.2.1, U.1), U.2.2) from ⟨le_chartUnion_left (U.2.1, U.1), le_rfl⟩)
      a (tmulFn (U := U.2) b c)).trans (congrArg (tmulFn _)
        (res_tmulFn X (U := U.2.1) (le_chartUnion_left (U.2.1, U.1))
          (le_refl U.2.2) b c)))).trans ?_
  refine (Map.lift_app_tmul _ _ _ _ _).trans ?_
  show (X.res (le_chartUnion_right (U.2.1, U.1)) a ⊗ₜ[ℂ] (1 : Z.ring U.2.2)) *
      (X.res (le_chartUnion_left (U.2.1, U.1)) b ⊗ₜ[ℂ] Z.res le_rfl c) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Z.res_self]
  exact congrArg (· ⊗ₜ[ℂ] c)
    ((mul_comm _ _).trans (diagonalComorphism_tmul X (U.2.1, U.1) b a).symm)

theorem rightGraph_tmul (U : {s : Finset ι // s.Nonempty} × P × {s : Finset ι // s.Nonempty})
    (a : X.ring U.1) (c : Z.ring U.2.1) (b : X.ring U.2.2) :
    (rightGraph X Z).app U (a ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] b)) =
      c ⊗ₜ[ℂ] (diagonalComorphism X).app (U.1, U.2.2) (a ⊗ₜ[ℂ] b) := by
  refine (congrArg ((Map.lift (Map.snd Z X) (Map.id (Z.prod X))).app
      (U.2.1, chartUnion (U.1, U.2.2)))
    ((res_tmulFn X (U := U.1) (le_chartUnion_left (U.1, U.2.2))
      (show U.2 ≤ (U.2.1, chartUnion (U.1, U.2.2)) from ⟨le_rfl, le_chartUnion_right (U.1, U.2.2)⟩)
      a (tmulFn (U := U.2) c b)).trans (congrArg (tmulFn _)
        (res_tmulFn Z (U := U.2.1) (le_refl U.2.1) (le_chartUnion_right (U.1, U.2.2))
          c b)))).trans ?_
  refine (Map.lift_app_tmul _ _ _ _ _).trans ?_
  show ((1 : Z.ring U.2.1) ⊗ₜ[ℂ] X.res (le_chartUnion_left (U.1, U.2.2)) a) *
      (Z.res le_rfl c ⊗ₜ[ℂ] X.res (le_chartUnion_right (U.1, U.2.2)) b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Z.res_self]
  exact congrArg (c ⊗ₜ[ℂ] ·) (diagonalComorphism_tmul X (U.1, U.2.2) a b).symm

variable {X} (hX : ∀ U, Function.Surjective ((diagonalComorphism X).app U))

include hX in
theorem surjective_leftGraph (U : {s : Finset ι // s.Nonempty} × {s : Finset ι // s.Nonempty} × P) :
    Function.Surjective ((leftGraph X Z).app U) := fun y => by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add y y' hy hy' =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hy'
    exact ⟨x + x', map_add _ _ _⟩
  | tmul r c =>
    obtain ⟨x, rfl⟩ := hX (U.2.1, U.1) r
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (map_zero _).trans
        ((TensorProduct.zero_tmul _ c).symm.trans (congrArg (· ⊗ₜ[ℂ] c) (map_zero _).symm))⟩
    | add x x' hx hx' =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨z', hz'⟩ := hx'
      exact ⟨z + z', (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans
        ((TensorProduct.add_tmul _ _ c).symm.trans (congrArg (· ⊗ₜ[ℂ] c) (map_add _ _ _).symm)))⟩
    | tmul b a => exact ⟨_, leftGraph_tmul X Z U a b c⟩

include hX in
theorem surjective_rightGraph
    (U : {s : Finset ι // s.Nonempty} × P × {s : Finset ι // s.Nonempty}) :
    Function.Surjective ((rightGraph X Z).app U) := fun y => by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add y y' hy hy' =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hy'
    exact ⟨x + x', map_add _ _ _⟩
  | tmul c r =>
    obtain ⟨x, rfl⟩ := hX (U.1, U.2.2) r
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (map_zero _).trans
        ((TensorProduct.tmul_zero _ c).symm.trans (congrArg (c ⊗ₜ[ℂ] ·) (map_zero _).symm))⟩
    | add x x' hx hx' =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨z', hz'⟩ := hx'
      exact ⟨z + z', (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans
        ((TensorProduct.tmul_add c _ _).symm.trans (congrArg (c ⊗ₜ[ℂ] ·) (map_add _ _ _).symm)))⟩
    | tmul a b => exact ⟨_, rightGraph_tmul X Z U a c b⟩

include hX in
/-- **The pullback of the ideal of the diagonal cuts out the left graph.** -/
theorem ker_leftGraph (U : {s : Finset ι // s.Nonempty} × {s : Finset ι // s.Nonempty} × P) :
    RingHom.ker ((leftGraph X Z).app U) =
      (RingHom.ker ((diagonalComorphism X).app ((Map.proj₁₂ X X Z).base U))).map
        ((Map.proj₁₂ X X Z).app U) := by
  let e : X.ring U.1 ⊗[ℂ] (X.ring U.2.1 ⊗[ℂ] Z.ring U.2.2) ≃ₐ[ℂ]
      (X.ring U.2.1 ⊗[ℂ] X.ring U.1) ⊗[ℂ] Z.ring U.2.2 :=
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ (X.ring U.1) (X.ring U.2.1) (Z.ring U.2.2)).symm.trans
      (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm ℂ (X.ring U.1) (X.ring U.2.1))
        AlgEquiv.refl)
  refine RingHom.ker_eq_map_of_comp_algEquiv ((leftGraph X Z).app U) e
    (Algebra.TensorProduct.map ((diagonalComorphism X).app (U.2.1, U.1)) (AlgHom.id ℂ _))
    Algebra.TensorProduct.includeLeft ((Map.proj₁₂ X X Z).app U) (fun x => ?_) (fun y => ?_) _
    (Algebra.TensorProduct.rTensor_ker _ (hX _))
  · induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans ((congrArg _ (map_zero e)).trans (map_zero _)).symm
    | add x x' hx hx' =>
      exact (map_add _ x x').trans ((congrArg₂ (· + ·) hx hx').trans
        ((congrArg _ (map_add e x x')).trans (map_add _ _ _)).symm)
    | tmul a z =>
      induction z using TensorProduct.induction_on with
      | zero =>
        exact ((congrArg _ (TensorProduct.tmul_zero _ a)).trans (map_zero _)).trans
          ((congrArg _ ((congrArg e (TensorProduct.tmul_zero _ a)).trans (map_zero e))).trans
            (map_zero _)).symm
      | add z z' hz hz' =>
        exact ((congrArg _ (TensorProduct.tmul_add a z z')).trans (map_add _ _ _)).trans
          ((congrArg₂ (· + ·) hz hz').trans
            ((congrArg _ ((congrArg e (TensorProduct.tmul_add a z z')).trans
              (map_add e _ _))).trans (map_add _ _ _)).symm)
      | tmul b c => exact leftGraph_tmul X Z U a b c
  · induction y using TensorProduct.induction_on with
    | zero => exact ((congrArg e (map_zero _)).trans (map_zero e)).trans (map_zero _).symm
    | add y y' hy hy' =>
      exact ((congrArg e (map_add _ y y')).trans (map_add e _ _)).trans
        ((congrArg₂ (· + ·) hy hy').trans (map_add _ _ _).symm)
    | tmul b a =>
      show e (((1 : X.ring U.1) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (1 : Z.ring U.2.2))) *
        (a ⊗ₜ[ℂ] (1 : X.ring U.2.1 ⊗[ℂ] Z.ring U.2.2))) = (b ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] (1 : Z.ring U.2.2)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rfl

include hX in
/-- **The pullback of the ideal of the diagonal cuts out the right graph.** -/
theorem ker_rightGraph (U : {s : Finset ι // s.Nonempty} × P × {s : Finset ι // s.Nonempty}) :
    RingHom.ker ((rightGraph X Z).app U) =
      (RingHom.ker ((diagonalComorphism X).app ((Map.proj₂₃ Z X X).base U))).map
        ((Map.proj₂₃ Z X X).app U) := by
  let e : X.ring U.1 ⊗[ℂ] (Z.ring U.2.1 ⊗[ℂ] X.ring U.2.2) ≃ₐ[ℂ]
      Z.ring U.2.1 ⊗[ℂ] (X.ring U.1 ⊗[ℂ] X.ring U.2.2) :=
    Algebra.TensorProduct.leftComm ℂ (X.ring U.1) (Z.ring U.2.1) (X.ring U.2.2)
  refine RingHom.ker_eq_map_of_comp_algEquiv ((rightGraph X Z).app U) e
    (Algebra.TensorProduct.map (AlgHom.id ℂ _) ((diagonalComorphism X).app (U.1, U.2.2)))
    Algebra.TensorProduct.includeRight ((Map.proj₂₃ Z X X).app U) (fun x => ?_) (fun y => ?_) _
    (Algebra.TensorProduct.lTensor_ker _ (hX _))
  · induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans ((congrArg _ (map_zero e)).trans (map_zero _)).symm
    | add x x' hx hx' =>
      exact (map_add _ x x').trans ((congrArg₂ (· + ·) hx hx').trans
        ((congrArg _ (map_add e x x')).trans (map_add _ _ _)).symm)
    | tmul a z =>
      induction z using TensorProduct.induction_on with
      | zero =>
        exact ((congrArg _ (TensorProduct.tmul_zero _ a)).trans (map_zero _)).trans
          ((congrArg _ ((congrArg e (TensorProduct.tmul_zero _ a)).trans (map_zero e))).trans
            (map_zero _)).symm
      | add z z' hz hz' =>
        exact ((congrArg _ (TensorProduct.tmul_add a z z')).trans (map_add _ _ _)).trans
          ((congrArg₂ (· + ·) hz hz').trans
            ((congrArg _ ((congrArg e (TensorProduct.tmul_add a z z')).trans
              (map_add e _ _))).trans (map_add _ _ _)).symm)
      | tmul c b => exact rightGraph_tmul X Z U a c b
  · induction y using TensorProduct.induction_on with
    | zero => exact ((congrArg e (map_zero _)).trans (map_zero e)).trans (map_zero _).symm
    | add y y' hy hy' =>
      exact ((congrArg e (map_add _ y y')).trans (map_add e _ _)).trans
        ((congrArg₂ (· + ·) hy hy').trans (map_add _ _ _).symm)
    | tmul a b =>
      show e ((a ⊗ₜ[ℂ] (1 : Z.ring U.2.1 ⊗[ℂ] X.ring U.2.2)) *
        ((1 : X.ring U.1) ⊗ₜ[ℂ] ((1 : Z.ring U.2.1) ⊗ₜ[ℂ] b))) =
          (1 : Z.ring U.2.1) ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rfl

section Charts

variable [LinearOrder ι] [Fintype ι] [Nonempty ι]

omit [DecidableEq ι] in
open Comorphism.IsSectionOf in
/-- A section has a whole chart if the charts of each open add nothing to its preimages. -/
theorem hasWholeChart_of_forall_le {Q : Type} [Preorder Q] {V : GradedRingDiagram Q}
    {ρ : Comorphism (X.prod V) V} (q : Q → {s : Finset ι // s.Nonempty})
    (h : ∀ (S S' : Finset ι) (T : Q), S.Nonempty → S'.Nonempty →
      (∀ x ∈ S', x ∈ S ∨ x ∈ (q T).1) → ρ.base (chartPos S', T) ≤ ρ.base (chartPos S, T))
    (h₀ : ∀ (S : Finset ι) (T : Q), S.Nonempty → (∀ x ∈ S, x ∈ (q T).1) →
      ρ.base (chartPos S, T) ≤ T) :
    HasWholeChart ρ := fun T => by
  obtain ⟨j, hj⟩ := (q T).2
  refine ⟨j, fun S => ?_⟩
  unfold chartImage
  split_ifs with h1 h2
  · refine h S _ T h2 h1 fun x hx => ?_
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    exacts [Or.inr hj, Or.inl hx]
  · refine h₀ _ T h1 fun x hx => ?_
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    exacts [hj, absurd ⟨x, hx⟩ h2]
  all_goals exact absurd ⟨j, by simp only [Finset.mem_insert, true_or]⟩ h1

theorem hasWholeChart_diagonal :
    Comorphism.IsSectionOf.HasWholeChart (diagonalComorphism X) :=
  hasWholeChart_of_forall_le (fun T => T)
    (fun S S' T hS hS' h => by
      show (chartPos S').1 ∪ T.1 ⊆ (chartPos S).1 ∪ T.1
      rw [chartPos_of_nonempty hS, chartPos_of_nonempty hS']
      exact Finset.union_subset (fun x hx => Finset.mem_union.2 (h x hx))
        Finset.subset_union_right)
    fun S T hS h => by
      show (chartPos S).1 ∪ T.1 ⊆ T.1
      rw [chartPos_of_nonempty hS]
      exact Finset.union_subset h subset_rfl

theorem hasWholeChart_leftGraph :
    Comorphism.IsSectionOf.HasWholeChart (leftGraph X Z) :=
  hasWholeChart_of_forall_le (fun T => T.1)
    (fun S S' T hS hS' h => by
      refine ⟨show T.1.1 ∪ (chartPos S').1 ⊆ T.1.1 ∪ (chartPos S).1 from ?_, le_rfl⟩
      rw [chartPos_of_nonempty hS, chartPos_of_nonempty hS']
      exact Finset.union_subset Finset.subset_union_left
        fun x hx => Finset.mem_union.2 (h x hx).symm)
    fun S T hS h => by
      refine ⟨show T.1.1 ∪ (chartPos S).1 ⊆ T.1.1 from ?_, le_rfl⟩
      rw [chartPos_of_nonempty hS]
      exact Finset.union_subset subset_rfl h

theorem hasWholeChart_rightGraph :
    Comorphism.IsSectionOf.HasWholeChart (rightGraph X Z) :=
  hasWholeChart_of_forall_le (fun T => T.2)
    (fun S S' T hS hS' h => by
      refine ⟨le_rfl, show (chartPos S').1 ∪ T.2.1 ⊆ (chartPos S).1 ∪ T.2.1 from ?_⟩
      rw [chartPos_of_nonempty hS, chartPos_of_nonempty hS']
      exact Finset.union_subset (fun x hx => Finset.mem_union.2 (h x hx))
        Finset.subset_union_right)
    fun S T hS h => by
      refine ⟨le_rfl, show (chartPos S).1 ∪ T.2.1 ⊆ T.2.1 from ?_⟩
      rw [chartPos_of_nonempty hS]
      exact Finset.union_subset h subset_rfl

end Charts

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
