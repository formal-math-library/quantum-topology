import Canon.Lemmas.MainEquivalence.RootRatio.ScalarLaws

/-!
# Scalars of maps of determinant lines under base change and change of frames

The scalar of a map between the values of a determinant line at two bundles that agree off a disc
commutes with maps of the bases, changes by determinants with the frames, and runs through a
spanning set.

## Main results

* `MainEquivalence.RootRatio.IsFrameScalar.map_eq`: base change.
* `MainEquivalence.RootRatio.IsFrameScalar.det_mul_eq`: other frames.
* `MainEquivalence.RootRatio.exists_frameScalar`: the scalars as a surjective linear map.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {R R' : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)} {E F G : c.Side}
  {V : FDComod.{u, u} k H} {M M₁ M₂ p q : ℕ} {U₀ U₁ : X.left.affineOpens}
  {g : Γ(X.left, U₀.1 ⊓ U₁.1)} {T : DiscTwist c g} {hcov : U₀.1 ⊔ U₁.1 = ⊤}
  {hF : E.IsLattice F V M M₁} {hG : E.IsLattice G V M M₂}
  {L : StackLine (bunStack X (hopfGroup k H))} (ev : TwistedEval V g L)
  {v : Fin p → SideSections F V} {u : Fin q → SideSections G V}
  {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)} {t : R}

omit [Algebra.FiniteType k H] [IsSeparated X.hom] in
include ev in
variable (F) in
/-- Scalars are equal when they are so where the complexes have resolutions. -/
theorem eq_of_forall_res {s t : R} (h : ∀ W : (testScheme R).left.affineOpens,
    _root_.DetCohomology.Res (repDiff V g (sidePoint F) W) → openParam R W s = openParam R W t) :
    s = t := by
  choose W hxW b using ev.hasRes (sidePoint F)
  refine sub_eq_zero.1 (eq_zero_of_openParam_eq_zero W (fun x => ⟨x, hxW x⟩) fun x => ?_)
  rw [map_sub, h (W x) (b x).some, sub_self]

section Map

variable {ν : R ⟶ R'} {c' : DiscSquare H (X ⊗ testScheme R')} {h : DiscSquare.Hom (testHom ν) c c'}
  {E' F' G' : c'.Side} {gE : DiscSquare.Side.Hom h E E'} {gF : DiscSquare.Side.Hom h F F'}
  {gG : DiscSquare.Side.Hom h G G'} {M' M₁' M₂' : ℕ} {T' : DiscTwist c' g}
  {hF' : E'.IsLattice F' V M' M₁'} {hG' : E'.IsLattice G' V M' M₂'}
  {v' : Fin p → SideSections F' V} {u' : Fin q → SideSections G' V}
  {a' : L.module (sideObj F') →ₗ[R'] L.module (sideObj G')} {t' : R'}

variable {ev} in
/-- **Scalars commute with base change.** -/
theorem IsFrameScalar.map_eq (hT : T.IsPulledBack h T') (hgF : IsLatticeHom gE gF V hF hF')
    (hgG : IsLatticeHom gE gG V hG hG') (hv : IsFrame E M v) (hu : IsFrame E M u)
    (hv' : IsFrame E' M' v') (hu' : IsFrame E' M' u') (hvv' : ∀ i, v' i = sideSections V gF (v i))
    (huu' : ∀ i, u' i = sideSections V gG (u i))
    (ha : L.Carries (sideMap gF) (sideMap gG) a a') (hs : IsFrameScalar T hcov hF hG ev v u a t)
    (hs' : IsFrameScalar T' hcov hF' hG' ev v' u' a' t') : ν.hom t = t' := by
  choose W hxW b using ev.hasRes (sidePoint F)
  choose Z hxZ b' using ev.hasRes (sidePoint F')
  choose Y hxY hY using fun x => exists_affine_le
    (W := (testHom ν).left ⁻¹ᵁ (W ((testHom ν).left x)).1 ⊓ (Z x).1) (x := x) ⟨hxW _, hxZ x⟩
  refine sub_eq_zero.1 (eq_zero_of_openParam_eq_zero Y (fun x => ⟨x, hxY x⟩) fun x => ?_)
  have hW := (hY x).trans inf_le_left
  obtain ⟨b₁⟩ := nonempty_res_of_le ((hY x).trans inf_le_right) (b' x).some
  obtain ⟨β, hβ⟩ := hv (W ((testHom ν).left x))
  obtain ⟨β', hβ'⟩ := hu (W ((testHom ν).left x))
  obtain ⟨γ, hγ⟩ := hv' (Y x)
  obtain ⟨γ', hγ'⟩ := hu' (Y x)
  rw [map_sub, openParam_appLE hW, sub_eq_zero]
  refine (existsUnique_isScalarAt T' hcov hF' hG' ev γ γ' a' b₁).unique
    ((hs _ β β' hβ hβ').map hT hcov hgF hgG hW ev (b _).some (fun i => ?_) (fun i => ?_) ha)
    (hs' _ γ γ' hγ hγ')
  · rw [hγ, hβ, classMap_frameClass, hvv']
  · rw [hγ', hβ', classMap_frameClass, huu']

end Map

section Change

variable (E M) in
/-- Sections on the disc that are combinations of others modulo the lattice, with the rows of a
matrix as coefficients. -/
def IsFrameChange (v v' : Fin p → SideSections F V) (A : Matrix (Fin p) (Fin p) R) : Prop :=
  ∀ (W : (testScheme R).left.affineOpens) (i : Fin p),
    frameClass E M W (v' i) = ∑ j, openParam R W (A i j) • frameClass E M W (v j)

variable {v' : Fin p → SideSections F V} {u' : Fin q → SideSections G V} {t' : R}
  {A : Matrix (Fin p) (Fin p) R} {B : Matrix (Fin q) (Fin q) R}

/-- The determinant of the coordinates of a basis in another one. -/
theorem det_mul_det_of_eq {S P : Type*} [CommRing S] [AddCommGroup P] [Module S P] {n : ℕ}
    (β β' : Basis (Fin n) S P) {A : Matrix (Fin n) (Fin n) S}
    (h : ∀ i, β' i = ∑ j, A i j • β j) : A.det * β'.det β = 1 := by
  have e : β.det β' = A.det := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply, h i, map_sum, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [← e, Basis.det_mul_det, Basis.det_self]

omit [Algebra.FiniteType k H] in
/-- The values at a resolution in other frames. -/
theorem IsFrameChange.frameValue_eq (h : IsFrameChange E M v v' A)
    {W : (testScheme R).left.affineOpens}
    {β β' : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W)}
    (hβ : IsClassBasis E M v β) (hβ' : IsClassBasis E M v' β')
    (r : _root_.DetCohomology.Res (twistedLatticeDiff E V M W g)) (x : L.module (sideObj F)) :
    openParam R W A.det * frameValue T hcov hF ev β' r x = frameValue T hcov hF ev β r x := by
  have e : frameValue T hcov hF ev β' r x = β'.det β * frameValue T hcov hF ev β r x :=
    congrArg (fun z => z.1 r) (classLine_change (twistedClasses T hcov hF) β β'
      (ev.eval (sidePoint F) W x))
  have e' := det_mul_det_of_eq β β' (A := A.map (openParam R W)) fun i => by
    rw [hβ', h W i]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (hβ j).symm
  rw [e, RingHom.map_det, ← mul_assoc, RingHom.mapMatrix_apply, e', one_mul]

/-- Multiples of elements without common zero determine the factor. -/
theorem eq_of_mul_eq_of_span {S ι : Type*} [CommRing S] {f : ι → S}
    (hf : Ideal.span (Set.range f) = ⊤) {z w : S} (h : ∀ i, z * f i = w * f i) : z = w := by
  have e : Ideal.span (Set.range f) ≤ LinearMap.ker (LinearMap.mulLeft S (z - w)) :=
    Ideal.span_le.2 fun _ ⟨i, hi⟩ => by
      rw [← hi, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeft_apply, sub_mul, h, sub_self]
  have e' := e (hf.ge (Submodule.mem_top (x := (1 : S))))
  rwa [LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_one, sub_eq_zero] at e'

omit [Algebra.FiniteType k H] in
variable {ev} in
/-- **Other frames change scalars by determinants.** -/
theorem IsFrameScalar.det_mul_eq (hA : IsFrameChange E M v v' A) (hB : IsFrameChange E M u u' B)
    (hv : IsFrame E M v) (hu : IsFrame E M u) (hv' : IsFrame E M v') (hu' : IsFrame E M u')
    (hs : IsFrameScalar T hcov hF hG ev v u a t) (hs' : IsFrameScalar T hcov hF hG ev v' u' a t') :
    B.det * t' = A.det * t := by
  refine eq_of_forall_res F ev fun W b => ?_
  obtain ⟨β, hβ⟩ := hv W
  obtain ⟨β', hβ'⟩ := hu W
  obtain ⟨γ, hγ⟩ := hv' W
  obtain ⟨γ', hγ'⟩ := hu' W
  obtain ⟨r⟩ := exists_res_of_classes (twistedClasses T hcov hF) b γ
  refine eq_of_mul_eq_of_span (span_range_frameValue T hcov hF ev γ r) fun x => ?_
  rw [map_mul, map_mul, mul_assoc, ← isScalarAt_iff.1 (hs' W γ γ' hγ hγ') r x,
    hB.frameValue_eq ev hβ' hγ', isScalarAt_iff.1 (hs W β β' hβ hβ') r x,
    ← hA.frameValue_eq ev hβ hγ]
  ring

end Change

/-- Scalars in two frames form a linear map. -/
theorem exists_linear_frameScalar (hF : E.IsLattice F V M M₁) (hG : E.IsLattice G V M M₂)
    (hv : IsFrame E M v) (hu : IsFrame E M u) :
    ∃ τ : (L.module (sideObj F) →ₗ[R] L.module (sideObj G)) →ₗ[R] R,
      ∀ a, IsFrameScalar T hcov hF hG ev v u a (τ a) := by
  choose τ hτ hu using fun a => existsUnique_isFrameScalar T hcov hF hG ev a hv hu
  exact ⟨{ toFun := τ
           map_add' := fun a b => (hu _ _ ((hτ a).add (hτ b))).symm
           map_smul' := fun r a => (hu _ _ ((hτ a).smul r)).symm }, hτ⟩

/-- **The scalars in two frames are all the functions on the base.** -/
theorem exists_frameScalar (hF : E.IsLattice F V M M₁) (hG : E.IsLattice G V M M₂)
    (hv : IsFrame E M v) (hu : IsFrame E M u) :
    ∃ τ : (L.module (sideObj F) →ₗ[R] L.module (sideObj G)) →ₗ[R] R, Function.Surjective τ ∧
      ∀ a, IsFrameScalar T hcov hF hG ev v u a (τ a) := by
  obtain ⟨τ, hτ⟩ := exists_linear_frameScalar (T := T) (hcov := hcov) ev hF hG hv hu
  obtain ⟨σ, hσ⟩ := exists_linear_frameScalar (T := T) (hcov := hcov) ev hG hF hu hv
  obtain ⟨ρ, hρ⟩ := exists_linear_frameScalar (T := T) (hcov := hcov) ev hF hF hv hv
  have hu' : ∀ {b s}, IsFrameScalar T hcov hF hF ev v v b s → ρ b = s := fun {b s} h =>
    (existsUnique_isFrameScalar T hcov hF hF ev b hv hv).unique (hρ b) h
  have := invertible_sideModule F L
  have := invertible_sideModule G L
  obtain ⟨ι, _, φ, ψ, h⟩ := exists_sum_comp_eq_id (R := R) (L.module (sideObj F))
    (L.module (sideObj G))
  have e : ∑ i, σ (ψ i) * τ (φ i) = 1 := by
    rw [← hu' isFrameScalar_id, ← h, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hu' ((hτ (φ i)).comp hu (hσ (ψ i)))).symm
  refine ⟨τ, fun r => ⟨∑ i, (r * σ (ψ i)) • φ i, ?_⟩, hτ⟩
  refine (map_sum τ _ _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((Finset.mul_sum _ _ r).symm.trans ((congrArg (r * ·) e).trans (mul_one r))))
  rw [map_smul, smul_eq_mul, mul_assoc]

end MainEquivalence.RootRatio

end
