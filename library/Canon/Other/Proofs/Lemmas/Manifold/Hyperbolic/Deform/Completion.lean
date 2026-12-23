import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CompactCentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCoverExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndTube
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IsometryExt
import Canon.Other.Proofs.Lemmas.Topology.EndCompletion

/-!
# Completion of a deformed structure with integral coefficients

When every end of a deformed structure is a cusp or has a coprime pair as coefficient, the
developing map identifies hyperbolic space modulo the elements of the lattices of the ends that
have trivial holonomy, and their conjugates, with the complement of the translates of the axes of
the filled ends: adjoining the axes gives a covering of hyperbolic space. Hence these elements
generate the kernel of the holonomy normally, and its image acts freely and properly
discontinuously.

## Main results

* `Canon.DeformedEnd.IsDeformationFamily.isDevelopedEnds`
* `Canon.DeformedEnd.IsDevelopedEnds.exists_smul_eq_of_developingMap_eq`
* `Canon.DeformedEnd.IsDevelopedEnds.ker_holonomy_eq_endKernel`
* `Canon.DeformedEnd.IsDevelopedEnds.mem_range_developingMap_iff`
* `Canon.DeformedEnd.IsDevelopedEnds.eq_of_endCore`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g k : ι → SL(2, ℂ)}
  {h H : ι → ℝ} {m l : ι → Γ} {τ T u : ι → ℂ} {D : HyperbolicDevelopingPair Γ}

/-- High in each cusp the structure is developed by the end model, and every end is a cusp or has
a coprime pair as coefficient. -/
structure IsDevelopedEnds (g : ι → SL(2, ℂ)) (τ : ι → ℂ) (H : ι → ℝ)
    (D : HyperbolicDevelopingPair Γ) (k : ι → SL(2, ℂ)) (T u : ι → ℂ) : Prop where
  modulus_im_ne_zero : ∀ i, (T i).im ≠ 0
  developingMap_eq : ∀ (i : ι) (p : UpperHalfSpace3), H i < p.height →
    D.developingMap (g i • p) = k i • endModel (τ i) (T i) (u i) p
  isIntegral : ∀ i, IsIntegralCoefficient (u i) (T i)

/-- The structures of a deformation family whose coefficients are `∞` or coprime pairs have
developed ends. -/
theorem IsDeformationFamily.isDevelopedEnds {U : Set (ι → ℂ)}
    {F : (ι → ℂ) → HyperbolicDevelopingPair Γ} {k : (ι → ℂ) → ι → SL(2, ℂ)}
    {T : (ι → ℂ) → ι → ℂ}
    (hF : IsDeformationFamily g τ H U F k T) (hu : u ∈ U) {d : ι → PrimitiveSurgeryCoefficient}
    (hd : ∀ i, (u i = 0 ∧ d i = none) ∨ ∃ pq, d i = some pq ∧
      (pq.1.1 : ℂ) * u i + (pq.1.2 : ℂ) * (u i * T u i) = 2 * Real.pi * Complex.I) :
    IsDevelopedEnds g τ H (F u) (k u) (T u) u where
  modulus_im_ne_zero := hF.modulus_im_ne_zero u hu
  developingMap_eq := hF.developingMap_eq u hu
  isIntegral i := by
    rcases hd i with ⟨h0, -⟩ | ⟨pq, -, hpq⟩
    · exact .inl h0
    · exact .inr ⟨_, _, pq.2, by linear_combination hpq⟩

/-- The line about which the end `i` spirals. -/
def endCore (k : ι → SL(2, ℂ)) (u : ι → ℂ) (i : ι) : Set UpperHalfSpace3 :=
  {w | (k i)⁻¹ • w ∈ core (u i)}

/-- The tube onto which the end `i` develops above height `s`. -/
def endTube (k : ι → SL(2, ℂ)) (u : ι → ℂ) (i : ι) (s : ℝ) : Set UpperHalfSpace3 :=
  {w | (k i)⁻¹ • w ∈ tube (u i) s}

/-- A bent translation in the frame of the end `i`. -/
def endHolonomy (k : ι → SL(2, ℂ)) (u : ι → ℂ) (i : ι) (n : ℂ) :
    UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  toIsometryEquiv (k i) * bendIso (u i) n * (toIsometryEquiv (k i))⁻¹

/-- A bent translation in the frame of an end, at a point. -/
theorem endHolonomy_apply (i : ι) (n : ℂ) (w : UpperHalfSpace3) :
    endHolonomy k u i n w = k i • bendIso (u i) n ((k i)⁻¹ • w) := by
  rw [endHolonomy, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← map_inv,
    toIsometryEquiv_apply, toIsometryEquiv_apply]

/-- The holonomy of an end keeps its line. -/
theorem endHolonomy_mem_endCore_iff {i : ι} {n : ℂ} {w : UpperHalfSpace3} :
    endHolonomy k u i n w ∈ endCore k u i ↔ w ∈ endCore k u i := by
  simp [endCore, endHolonomy_apply, bendIso_mem_core_iff]

/-- The holonomy of an end keeps its tubes. -/
theorem endHolonomy_mem_endTube_iff {i : ι} {n : ℂ} {s : ℝ} {w : UpperHalfSpace3} :
    endHolonomy k u i n w ∈ endTube k u i s ↔ w ∈ endTube k u i s := by
  simp [endTube, endHolonomy_apply, bendIso_mem_tube_iff]

/-- A tube about an end is open. -/
theorem isOpen_endTube (i : ι) (s : ℝ) : IsOpen (endTube k u i s) :=
  (isOpen_tube _ _).preimage (continuous_const_smul _)

/-- The line of an end is closed. -/
theorem isClosed_endCore (i : ι) : IsClosed (endCore k u i) :=
  (isClosed_core _).preimage (continuous_const_smul _)

/-- The line of an end lies in each of its tubes. -/
theorem endCore_subset_endTube (i : ι) (s : ℝ) : endCore k u i ⊆ endTube k u i s := fun w hw =>
  core_subset_tube (u i) s (show (k i)⁻¹ • w ∈ core (u i) from hw)

/-- The height above which the cusp `i` is used. -/
def endLevel (h H : ι → ℝ) (i : ι) : ℝ := max (h i) (H i)

/-- The lattice of the cusp `i`, as a homomorphism. -/
def latticeElement (m l : ι → Γ) (i : ι) (x : ℤ × ℤ) : Γ := m i ^ x.1 * l i ^ x.2

/-- The normal subgroup generated by the elements of the lattices of the cusps with trivial
holonomy. -/
def endKernel (D : HyperbolicDevelopingPair Γ) (m l : ι → Γ) : Subgroup Γ :=
  Subgroup.normalClosure {γ | D.holonomy γ = 1 ∧ ∃ i x, γ = latticeElement m l i x}

instance normal_endKernel : (endKernel D m l).Normal := Subgroup.normalClosure_normal

/-- The lattice elements with trivial holonomy and their conjugates have trivial holonomy. -/
theorem holonomy_eq_one_of_mem_endKernel {γ : Γ} (hγ : γ ∈ endKernel D m l) :
    D.holonomy γ = 1 :=
  Subgroup.normalClosure_le_normal (N := D.holonomy.ker) (fun _ h => h.1) hγ

/-- Hyperbolic space modulo the normal subgroup of the lattices' trivial elements. -/
abbrev EndCover (D : HyperbolicDevelopingPair Γ) (m l : ι → Γ) : Type :=
  MulAction.orbitRel.Quotient (endKernel D m l) UpperHalfSpace3

/-- The developing map on the cover. -/
def coverMap (D : HyperbolicDevelopingPair Γ) (m l : ι → Γ) :
    EndCover D m l → UpperHalfSpace3 :=
  Quotient.lift D.developingMap (by
    rintro p q ⟨κ, rfl⟩
    show D.developingMap ((κ : Γ) • q) = _
    rw [D.map_smul, holonomy_eq_one_of_mem_endKernel κ.2]
    rfl)

/-- The action of the group on the cover. -/
def coverAct (D : HyperbolicDevelopingPair Γ) (m l : ι → Γ) (γ : Γ) :
    EndCover D m l → EndCover D m l :=
  Quotient.map (γ • ·) (by
    rintro p q ⟨κ, rfl⟩
    refine ⟨⟨γ * (κ : Γ) * γ⁻¹, normal_endKernel.conj_mem _ κ.2 γ⟩, ?_⟩
    show (γ * (κ : Γ) * γ⁻¹) • γ • q = γ • (κ : Γ) • q
    rw [mul_smul, inv_smul_smul, mul_smul])

/-- The developing map of the cover at a projected point. -/
theorem coverMap_mk (p : UpperHalfSpace3) :
    coverMap D m l (Quotient.mk _ p) = D.developingMap p := rfl

/-- The action on the cover at a projected point. -/
theorem coverAct_mk (γ : Γ) (p : UpperHalfSpace3) :
    coverAct D m l γ (Quotient.mk _ p) = Quotient.mk _ (γ • p) := rfl

/-- The developing map of the cover is equivariant. -/
theorem coverMap_coverAct (γ : Γ) (y : EndCover D m l) :
    coverMap D m l (coverAct D m l γ y) = D.holonomy γ (coverMap D m l y) := by
  induction y using Quotient.inductionOn with
  | _ p => exact D.map_smul γ p

/-- The action on the cover is multiplicative. -/
theorem coverAct_coverAct (γ δ : Γ) (y : EndCover D m l) :
    coverAct D m l γ (coverAct D m l δ y) = coverAct D m l (γ * δ) y := by
  induction y using Quotient.inductionOn with
  | _ p => rw [coverAct_mk, coverAct_mk, coverAct_mk, mul_smul]

/-- The unit acts trivially on the cover. -/
theorem coverAct_one (y : EndCover D m l) : coverAct D m l 1 y = y := by
  induction y using Quotient.inductionOn with
  | _ p => rw [coverAct_mk, one_smul]

/-- The projection to the cover identifies exactly the translates by the kernel. -/
theorem mk_eq_mk_iff {p q : UpperHalfSpace3} :
    (Quotient.mk _ p : EndCover D m l) = Quotient.mk _ q ↔
      ∃ κ ∈ endKernel D m l, κ • q = p := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨κ, hκ⟩ := Quotient.exact e
    exact ⟨κ, κ.2, hκ⟩
  · rintro ⟨κ, hκ, rfl⟩
    exact Quotient.sound ⟨⟨κ, hκ⟩, rfl⟩

/-- Acting on the cover is continuous. -/
theorem continuous_coverAct (γ : Γ) : Continuous (coverAct D m l γ) :=
  (continuous_quotient_mk'.comp (continuous_const_smul γ)).quotient_lift _

/-- The group of the cover acts properly discontinuously. -/
theorem properlyDiscontinuous_ker :
    ProperlyDiscontinuousSMul (endKernel D m l) UpperHalfSpace3 := ⟨fun {K L} hK hL => by
  have := D.isUniformizingGroup.properlyDiscontinuous
  exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hL).preimage
    Subtype.val_injective.injOn |>.subset fun κ hκ => hκ⟩

/-- The projection to the cover is a covering with that group as deck group. -/
theorem isQuotientCoveringMap_cover :
    IsQuotientCoveringMap (Quotient.mk _ : UpperHalfSpace3 → EndCover D m l)
      (endKernel D m l) := by
  have := properlyDiscontinuous_ker (D := D) (m := m) (l := l)
  have : ContinuousConstSMul (endKernel D m l) UpperHalfSpace3 :=
    ⟨fun κ => continuous_const_smul (κ : Γ)⟩
  have : IsCancelSMul (endKernel D m l) UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun κ p hp =>
      Subtype.ext (D.isUniformizingGroup.eq_one_of_smul_eq κ p hp)
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The cover is Hausdorff. -/
theorem t2Space_cover : T2Space (EndCover D m l) := by
  have := properlyDiscontinuous_ker (D := D) (m := m) (l := l)
  have : ContinuousConstSMul (endKernel D m l) UpperHalfSpace3 :=
    ⟨fun κ => continuous_const_smul (κ : Γ)⟩
  infer_instance

/-- The developing map of the cover is a local homeomorphism. -/
theorem isLocalHomeomorph_coverMap : IsLocalHomeomorph (coverMap D m l) := by
  have hq := isQuotientCoveringMap_cover (D := D) (m := m) (l := l)
  have := (D.isLocalHomeomorph.isLocalHomeomorphOn (s := univ)).of_comp_right (g := coverMap D m l)
    (f := (Quotient.mk _ : UpperHalfSpace3 → EndCover D m l))
    hq.isCoveringMap.isLocalHomeomorph.isLocalHomeomorphOn
  rw [image_univ, hq.surjective.range_eq] at this
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 this

/-- The elements of the kernel of the cover times the lattice of the cusp `i`. -/
def endGroup (D : HyperbolicDevelopingPair Γ) (m l : ι → Γ) (i : ι) : Subgroup Γ :=
  (endKernel D m l) ⊔ Subgroup.closure {m i, l i}

/-- The translates of the ends in the cover. -/
abbrev EndIndex (D : HyperbolicDevelopingPair Γ) (m l : ι → Γ) : Type _ :=
  Σ i, Γ ⧸ endGroup D m l i

/-- The tube about a translate of an end. -/
def tubeAt (k : ι → SL(2, ℂ)) (u : ι → ℂ) (h H : ι → ℝ) (a : EndIndex D m l) :
    Set UpperHalfSpace3 :=
  D.holonomy a.2.out '' endTube k u a.1 (endLevel h H a.1)

/-- The line of a translate of an end. -/
def coreAt (k : ι → SL(2, ℂ)) (u : ι → ℂ) (a : EndIndex D m l) : Set UpperHalfSpace3 :=
  D.holonomy a.2.out '' endCore k u a.1

/-- The closed inner tube about a translate of an end. -/
def innerTubeAt (k : ι → SL(2, ℂ)) (u : ι → ℂ) (h H : ι → ℝ) (a : EndIndex D m l) :
    Set UpperHalfSpace3 :=
  D.holonomy a.2.out '' {w | ratio (u a.1) ((k a.1)⁻¹ • w) * (2 * endLevel h H a.1) ≤ 1}

/-- The lift of a punctured tube to the cover. -/
def endLiftAt (g k : ι → SL(2, ℂ)) (τ T u : ι → ℂ) (h H : ι → ℝ) (a : EndIndex D m l)
    (w : UpperHalfSpace3) : EndCover D m l :=
  coverAct D m l a.2.out (Quotient.mk _ (g a.1 • Function.invFunOn
    (fun p => k a.1 • endModel (τ a.1) (T a.1) (u a.1) p) {p | endLevel h H a.1 < p.height}
    ((D.holonomy a.2.out).symm w)))

namespace IsDevelopedEnds

section CuspData

variable (hD : IsCuspData Γ g h m l τ)

include hD

/-- The lattice translates in the frame of its cusp. -/
theorem latticeElement_smul (i : ι) (x : ℤ × ℤ) (p : UpperHalfSpace3) :
    latticeElement m l i x • g i • p = g i • translationMatrix (x.1 + x.2 * τ i) • p := by
  have := hD.lattice_smul i x.1 x.2 (g i • p)
  rw [inv_smul_smul, inv_smul_eq_iff] at this
  rw [latticeElement, this, mul_one, add_comm]

/-- The lattice is a group. -/
theorem latticeElement_mul (i : ι) (x y : ℤ × ℤ) :
    latticeElement m l i x * latticeElement m l i y = latticeElement m l i (x + y) := by
  refine eq_of_inv_mul_eq_one (hD.eq_one_of_smul_eq _ (g i • default) ?_)
  rw [mul_smul, inv_smul_eq_iff, mul_smul, latticeElement_smul hD, latticeElement_smul hD,
    latticeElement_smul hD, ← mul_smul (translationMatrix _)]
  refine congrArg (g i • ·) (UpperHalfSpace3.ext ?_ ?_)
  · simp only [mul_smul, translationMatrix_smul_base, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  · simp only [mul_smul, translationMatrix_smul_height]

/-- The elements of the group of an end. -/
theorem exists_of_mem_endGroup {i : ι} {γ : Γ} (hγ : γ ∈ endGroup D m l i) :
    ∃ κ ∈ endKernel D m l, ∃ x : ℤ × ℤ, γ = κ * latticeElement m l i x := by
  obtain ⟨κ, hκ, e, he, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hγ
  refine ⟨κ, hκ, ?_⟩
  suffices ∃ x, e = latticeElement m l i x by
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, rfl⟩
  have h0 : latticeElement m l i (0, 0) = 1 := by simp [latticeElement]
  refine Subgroup.closure_induction (fun y hy => ?_) ⟨(0, 0), h0.symm⟩ ?_ ?_ he
  · rcases hy with rfl | rfl
    · exact ⟨(1, 0), by simp [latticeElement]⟩
    · exact ⟨(0, 1), by simp [latticeElement]⟩
  · rintro _ _ - - ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, latticeElement_mul hD i x y⟩
  · rintro _ - ⟨x, rfl⟩
    refine ⟨-x, inv_eq_of_mul_eq_one_right ?_⟩
    rw [latticeElement_mul hD, add_neg_cancel]
    exact h0

/-- The level of an end is positive. -/
theorem endLevel_pos (i : ι) : 0 < endLevel h H i :=
  (hD.height_pos i).trans_le (le_max_left _ _)

/-- The union of any translates of a closed horoball that lies high in its cusp is closed. -/
theorem isClosed_translates [Finite ι] (i : ι) {s : ℝ} (hs : h i ≤ s) (S : Set Γ) :
    IsClosed {x : UpperHalfSpace3 | ∃ δ ∈ S, s ≤ ((g i)⁻¹ • δ • x).height} := by
  obtain ⟨ε, hε, hsep⟩ := hD.exists_separation
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨q, ⟨δ, hδ, hq⟩, hpq⟩ := Metric.mem_closure_iff.1 hp (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  have hc : IsClosed {x : UpperHalfSpace3 | s ≤ ((g i)⁻¹ • δ • x).height} :=
    isClosed_le continuous_const
      (continuous_height.comp ((continuous_const_smul _).comp (continuous_const_smul _)))
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun r hr => ?_)
  obtain ⟨q', ⟨δ', -, hq'⟩, hpq'⟩ := Metric.mem_closure_iff.1 hp (min r (ε / 2))
    (lt_min hr (half_pos hε))
  obtain ⟨-, he⟩ := hsep i i δ δ' q q' (hs.trans hq) (hs.trans hq') (by
    linarith [dist_triangle_left q q' p, hpq, hpq'.trans_le (min_le_right r _)])
  exact ⟨q', (he q').trans_ge hq', hpq'.trans_le (min_le_left _ _)⟩

/-- Modulo the group every point is in a fixed compact set or very high in a cusp. -/
theorem exists_isCompact_cover [Finite ι] :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧ ∀ p : UpperHalfSpace3, ∃ δ : Γ,
      δ • p ∈ K ∨ ∃ i, 2 * endLevel h H i < ((g i)⁻¹ • δ • p).height := by
  obtain ⟨K, hK, hcov⟩ := hD.exists_isCompact
  let slab : ι → (ℝ × ℝ) × ℝ → UpperHalfSpace3 := fun i x => g i •
    (⟨(x.1.1 : ℂ) + x.1.2 * τ i, max x.2 (h i),
      (hD.height_pos i).trans_le (le_max_right _ _)⟩ : UpperHalfSpace3)
  have hslab : ∀ i, Continuous (slab i) := fun i => (continuous_const_smul (g i)).comp
    (continuous_mk (by fun_prop) (by fun_prop) _)
  refine ⟨K ∪ ⋃ i, slab i '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (h i) (2 * endLevel h H i)),
    hK.union (isCompact_iUnion fun i => ((isCompact_Icc.prod isCompact_Icc).prod
      isCompact_Icc).image (hslab i)), fun p => ?_⟩
  obtain ⟨δ, hδ | ⟨i, hi⟩⟩ := hcov p
  · exact ⟨δ, .inl (.inl hδ)⟩
  by_cases hlt : 2 * endLevel h H i < ((g i)⁻¹ • δ • p).height
  · exact ⟨δ, .inr ⟨i, hlt⟩⟩
  set t := ((g i)⁻¹ • δ • p).height with ht
  obtain ⟨a, b, x, hx, hxp⟩ := hD.exists_lattice_smul_mem i
    ((hD.height_pos i).trans hi) ht.symm
  refine ⟨m i ^ a * l i ^ b * δ, .inl (.inr (mem_iUnion.2 ⟨i, (x, t), ⟨hx, hi.le, not_lt.1 hlt⟩,
    ?_⟩))⟩
  rw [mul_smul, ← hxp]
  exact congrArg (g i • ·) (UpperHalfSpace3.ext rfl (max_eq_left hi.le))

end CuspData

variable (hD : IsCuspData Γ g h m l τ) (hE : IsDevelopedEnds g τ H D k T u)

include hE in
/-- A translate of an end is developed by the model. -/
theorem developingMap_translate (i : ι) (γ : Γ) {p : UpperHalfSpace3} (hp : H i < p.height) :
    D.developingMap (γ • g i • p) = D.holonomy γ (k i • endModel (τ i) (T i) (u i) p) := by
  rw [D.map_smul, hE.developingMap_eq i p hp]

include hD hE

/-- A punctured tube is the developed horoball. -/
theorem endTube_diff_endCore (i : ι) (s : ℝ) : endTube k u i s \ endCore k u i =
    (fun p => k i • endModel (τ i) (T i) (u i) p) '' {p | s < p.height} := by
  rw [← image_image (fun w => k i • w), image_endModel (hD.tau_im_ne_zero i)
    (hE.modulus_im_ne_zero i), image_smul]
  ext w
  rw [mem_smul_set_iff_inv_smul_mem]
  rfl

/-- The holonomy of the lattice is bent translation. -/
theorem holonomy_latticeElement (i : ι) (x : ℤ × ℤ) :
    D.holonomy (latticeElement m l i x) = endHolonomy k u i (x.1 + x.2 * T i) := by
  have hopen : IsOpen ((fun p => k i • endModel (τ i) (T i) (u i) p) '' {p | H i < p.height}) := by
    rw [← image_image (fun w => k i • w)]
    exact (Homeomorph.smul (k i)).isOpenMap _ ((isLocalHomeomorph_endModel (hD.tau_im_ne_zero i)
      (hE.modulus_im_ne_zero i) (u i)).isOpenMap _ (isOpen_lt continuous_const continuous_height))
  refine isometry_eq_of_eqOn hopen ⟨_, ⟨(default : UpperHalfSpace3).base, max 0 (H i) + 1,
    by positivity⟩, show H i < max 0 (H i) + 1 by linarith [le_max_right 0 (H i)], rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  show D.holonomy _ (k i • endModel _ _ _ p) = endHolonomy k u i _ (k i • endModel _ _ _ p)
  rw [endHolonomy_apply, inv_smul_smul, ← hE.developingMap_eq i p hp, ← D.map_smul,
    latticeElement_smul hD, hE.developingMap_eq i _ (by rwa [translationMatrix_smul_height]),
    endModel_translationMatrix (hD.tau_im_ne_zero i)]

/-- The holonomy of the group of an end is that of its lattice. -/
theorem exists_holonomy_eq_of_mem_endGroup {i : ι} {γ : Γ} (hγ : γ ∈ endGroup D m l i) :
    ∃ x : ℤ × ℤ, D.holonomy γ = endHolonomy k u i (x.1 + x.2 * T i) := by
  obtain ⟨κ, hκ, x, rfl⟩ := exists_of_mem_endGroup hD hγ
  exact ⟨x, by rw [map_mul, holonomy_eq_one_of_mem_endKernel hκ, one_mul,
    holonomy_latticeElement hD hE]⟩

/-- The image of a set kept by the end does not depend on the representative. -/
theorem image_out {i : ι} (γ : Γ) {S : Set UpperHalfSpace3}
    (hS : ∀ n : ℂ, ∀ w, endHolonomy k u i n w ∈ S ↔ w ∈ S) :
    D.holonomy (γ : Γ ⧸ endGroup D m l i).out '' S = D.holonomy γ '' S := by
  obtain ⟨⟨e, he⟩, hout⟩ := QuotientGroup.mk_out_eq_mul (endGroup D m l i) γ
  obtain ⟨x, hx⟩ := exists_holonomy_eq_of_mem_endGroup hD hE he
  rw [hout]
  ext w
  simp only [map_mul, hx, mem_image, IsometryEquiv.mul_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, (hS _ v).2 hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(endHolonomy k u i (x.1 + x.2 * T i)).symm v, ?_, by simp⟩
    rw [← hS (x.1 + x.2 * T i)]
    simpa using hv

/-- The tube of a translate of an end. -/
theorem tubeAt_mk (i : ι) (γ : Γ) :
    tubeAt k u h H (⟨i, γ⟩ : EndIndex D m l) = D.holonomy γ '' endTube k u i (endLevel h H i) :=
  image_out hD hE γ fun _ _ => endHolonomy_mem_endTube_iff

/-- The line of a translate of an end. -/
theorem coreAt_mk (i : ι) (γ : Γ) :
    coreAt k u (⟨i, γ⟩ : EndIndex D m l) = D.holonomy γ '' endCore k u i :=
  image_out hD hE γ fun _ _ => endHolonomy_mem_endCore_iff

/-- The punctured tube of a translate is developed from that horoball. -/
theorem tubeAt_diff_coreAt (i : ι) (γ : Γ) :
    tubeAt k u h H (⟨i, γ⟩ : EndIndex D m l) \ coreAt k u (⟨i, γ⟩ : EndIndex D m l) =
      (fun p => D.developingMap (γ • g i • p)) '' {p | endLevel h H i < p.height} := by
  rw [tubeAt_mk hD hE, coreAt_mk hD hE, ← image_sdiff (D.holonomy γ).injective,
    endTube_diff_endCore hD hE, image_image]
  exact image_congr fun p hp =>
    (developingMap_translate hE i γ ((le_max_right _ _).trans_lt hp)).symm

/-- The lift of a punctured tube undoes developing. -/
theorem endLiftAt_developingMap (i : ι) (γ : Γ) {p : UpperHalfSpace3}
    (hp : endLevel h H i < p.height) :
    endLiftAt g k τ T u h H (⟨i, γ⟩ : EndIndex D m l) (D.developingMap (γ • g i • p)) =
      Quotient.mk _ (γ • g i • p) := by
  set out := (γ : Γ ⧸ endGroup D m l i).out with hout
  have hmem : out⁻¹ * γ ∈ endGroup D m l i :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  obtain ⟨κ, hκ, x, hx⟩ := exists_of_mem_endGroup hD hmem
  set p' := translationMatrix (x.1 + x.2 * τ i) • p with hp'
  have hp'h : endLevel h H i < p'.height := by rwa [hp', translationMatrix_smul_height]
  have hpt : γ • g i • p = out • κ • g i • p' := by
    rw [hp', ← latticeElement_smul hD, ← mul_smul κ, ← hx, ← mul_smul, mul_inv_cancel_left]
  have hdev : (D.holonomy out).symm (D.developingMap (γ • g i • p)) =
      k i • endModel (τ i) (T i) (u i) p' := by
    rw [hpt, D.map_smul, IsometryEquiv.symm_apply_apply, D.map_smul,
      holonomy_eq_one_of_mem_endKernel hκ,
      hE.developingMap_eq i p' ((le_max_right _ _).trans_lt hp'h)]
    rfl
  show coverAct D m l out _ = _
  rw [hdev]
  -- the chosen preimage differs from `p'` by trivial holonomy
  have hex : ∃ q ∈ {q : UpperHalfSpace3 | endLevel h H i < q.height},
      k i • endModel (τ i) (T i) (u i) q = k i • endModel (τ i) (T i) (u i) p' :=
    ⟨p', hp'h, rfl⟩
  have hq' := Function.invFunOn_eq hex
  set q := Function.invFunOn (fun p => k i • endModel (τ i) (T i) (u i) p)
    {p | endLevel h H i < p.height} (k i • endModel (τ i) (T i) (u i) p')
  obtain ⟨a, b, hab, hq⟩ := exists_lattice_of_endModel_eq (hD.tau_im_ne_zero i)
    (hE.modulus_im_ne_zero i) (hE.isIntegral i)
    ((smul_left_cancel_iff (k i)).1 hq').symm
  rw [hpt, coverAct_mk, ← coverAct_mk out, ← coverAct_mk out]
  refine congrArg (coverAct D m l out) (mk_eq_mk_iff.2 ⟨latticeElement m l i (a, b) * κ⁻¹, ?_, ?_⟩)
  · refine mul_mem (Subgroup.subset_normalClosure ⟨?_, i, (a, b), rfl⟩) (inv_mem hκ)
    rw [holonomy_latticeElement hD hE]
    simp [endHolonomy, hab]
  · rw [hq, mul_smul, inv_smul_smul]
    exact latticeElement_smul hD i (a, b) p'

/-- The lift of a closed inner tube is the projection of a closed horoball. -/
theorem image_innerTubeAt (i : ι) (γ₀ : Γ) :
    endLiftAt g k τ T u h H (⟨i, γ₀⟩ : EndIndex D m l) ''
      (innerTubeAt k u h H (⟨i, γ₀⟩ : EndIndex D m l) ∩
      (tubeAt k u h H (⟨i, γ₀⟩ : EndIndex D m l) \ coreAt k u (⟨i, γ₀⟩ : EndIndex D m l))) =
      (fun p => (Quotient.mk _ ((γ₀ : Γ ⧸ endGroup D m l i).out • g i • p) : EndCover D m l)) ''
        {p | 2 * endLevel h H i ≤ p.height} := by
  set γ := ((γ₀ : Γ ⧸ endGroup D m l i)).out with hγ
  have hg : (γ₀ : Γ ⧸ endGroup D m l i) = (γ : Γ) := (QuotientGroup.out_eq' _).symm
  have hmem : ∀ p, endLevel h H i < p.height → (D.developingMap (γ • g i • p) ∈
      innerTubeAt k u h H (⟨i, γ₀⟩ : EndIndex D m l) ↔ 2 * endLevel h H i ≤ p.height) := by
    intro p hp
    rw [developingMap_translate hE i γ ((le_max_right _ _).trans_lt hp), innerTubeAt,
      (D.holonomy _).injective.mem_set_image]
    show ratio (u i) ((k i)⁻¹ • k i • _) * _ ≤ 1 ↔ _
    rw [inv_smul_smul, ratio_endModel, one_div_mul_eq_div, div_le_one p.height_pos]
  have hd := tubeAt_diff_coreAt hD hE i γ
  rw [← hg] at hd
  have hlift : ∀ p, endLevel h H i < p.height →
      endLiftAt g k τ T u h H (⟨i, γ₀⟩ : EndIndex D m l) (D.developingMap (γ • g i • p)) =
        Quotient.mk _ (γ • g i • p) := fun p hp => by
    rw [hg]
    exact endLiftAt_developingMap hD hE i γ hp
  ext y
  constructor
  · rintro ⟨w, ⟨hwi, hwd⟩, rfl⟩
    rw [hd] at hwd
    obtain ⟨p, hp, rfl⟩ := hwd
    exact ⟨p, (hmem p hp).1 hwi, (hlift p hp).symm⟩
  · rintro ⟨p, hp, rfl⟩
    have hp' : endLevel h H i < p.height := by
      linarith [endLevel_pos (H := H) hD i, show 2 * endLevel h H i ≤ p.height from hp]
    exact ⟨D.developingMap (γ • g i • p),
      ⟨(hmem p hp').2 hp, hd ▸ mem_image_of_mem _ hp'⟩, hlift p hp'⟩

/-- The lift of a punctured tube is continuous. -/
theorem continuousOn_endLiftAt (i : ι) (γ : Γ) :
    ContinuousOn (endLiftAt g k τ T u h H (⟨i, γ⟩ : EndIndex D m l))
      (tubeAt k u h H (⟨i, γ⟩ : EndIndex D m l) \ coreAt k u (⟨i, γ⟩ : EndIndex D m l)) := by
  rw [tubeAt_diff_coreAt hD hE, _root_.continuousOn_iff']
  intro O hO
  set S : Set UpperHalfSpace3 := {p | endLevel h H i < p.height}
  refine ⟨(fun p => D.developingMap (γ • g i • p)) ''
    (S ∩ (fun p => (Quotient.mk _ (γ • g i • p) : EndCover D m l)) ⁻¹' O), ?_, ?_⟩
  · refine ((D.isLocalHomeomorph.comp (Homeomorph.smul γ).isLocalHomeomorph).comp
      (Homeomorph.smul (g i)).isLocalHomeomorph).isOpenMap _
        ((isOpen_lt continuous_const continuous_height).inter (hO.preimage ?_))
    exact continuous_quotient_mk'.comp
      ((continuous_const_smul γ).comp (continuous_const_smul (g i)))
  · ext w
    constructor
    · rintro ⟨hw, p, hp, rfl⟩
      rw [mem_preimage, endLiftAt_developingMap hD hE i γ hp] at hw
      exact ⟨⟨p, ⟨hp, hw⟩, rfl⟩, p, hp, rfl⟩
    · rintro ⟨⟨p, ⟨hp, hpO⟩, rfl⟩, -⟩
      refine ⟨?_, p, hp, rfl⟩
      rw [mem_preimage, endLiftAt_developingMap hD hE i γ hp]
      exact hpO

/-- The lift of a punctured tube is a section of the developing map. -/
theorem coverMap_endLiftAt (i : ι) (γ : Γ) {w : UpperHalfSpace3}
    (hw : w ∈ tubeAt k u h H (⟨i, γ⟩ : EndIndex D m l) \
      coreAt k u (⟨i, γ⟩ : EndIndex D m l)) :
    coverMap D m l (endLiftAt g k τ T u h H (⟨i, γ⟩ : EndIndex D m l) w) = w := by
  rw [tubeAt_diff_coreAt hD hE] at hw
  obtain ⟨p, hp, rfl⟩ := hw
  rw [endLiftAt_developingMap hD hE i γ hp, coverMap_mk]

omit hE in
/-- The projection of any translate of a high closed horoball is closed. -/
theorem isClosed_image_horoball [Finite ι] (i : ι) (γ : Γ) {s : ℝ} (hs : h i ≤ s) :
    IsClosed ((fun p => (Quotient.mk _ (γ • g i • p) : EndCover D m l)) ''
      {p | s ≤ p.height}) := by
  rw [← (isQuotientCoveringMap_cover (D := D) (m := m) (l := l)).toIsQuotientMap.isClosed_preimage]
  convert isClosed_translates hD i hs {δ : Γ | ∃ κ ∈ endKernel D m l, δ = γ⁻¹ * κ} using 1
  ext x
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨κ, hκ, hx⟩ := mk_eq_mk_iff.1 e
    refine ⟨_, ⟨κ, hκ, rfl⟩, ?_⟩
    rwa [mul_smul, hx, inv_smul_smul, inv_smul_smul]
  · rintro ⟨_, ⟨κ, hκ, rfl⟩, hx⟩
    refine ⟨(g i)⁻¹ • (γ⁻¹ * κ) • x, hx, mk_eq_mk_iff.2 ⟨κ, hκ, ?_⟩⟩
    rw [smul_inv_smul, mul_smul, smul_inv_smul]

omit hE in
/-- The level of an end is above the cusp. -/
theorem le_two_mul_endLevel (i : ι) : h i ≤ 2 * endLevel h H i := by
  linarith [endLevel_pos (H := H) hD i, le_max_left (h i) (H i),
    show endLevel h H i = max (h i) (H i) from rfl]

omit hE in
/-- Translates of high closed horoballs that meet in the cover belong to one index. -/
theorem eq_of_mk_eq_mk {i j : ι} {γ δ : Γ} {p q : UpperHalfSpace3} (hp : h i ≤ p.height)
    (hq : h j ≤ q.height)
    (e : (Quotient.mk _ (δ • g j • q) : EndCover D m l) = Quotient.mk _ (γ • g i • p)) :
    (⟨i, γ⟩ : EndIndex D m l) = ⟨j, δ⟩ := by
  obtain ⟨κ, hκ, hκp⟩ := mk_eq_mk_iff.1 e
  obtain ⟨hij, x, y, hxy⟩ := hD.eq_of_height_le i j (δ⁻¹ * κ * γ) (g i • p)
    (by rwa [inv_smul_smul])
    (by rwa [mul_smul, mul_smul, hκp, inv_smul_smul, inv_smul_smul])
  subst hij
  refine congrArg (Sigma.mk i) (QuotientGroup.eq.2 ?_).symm
  rw [show δ⁻¹ * γ = (δ⁻¹ * κ⁻¹ * δ) * (δ⁻¹ * κ * γ) by group, hxy]
  have h₁ : δ⁻¹ * κ⁻¹ * δ ∈ endGroup D m l i := Subgroup.mem_sup_left
    (normal_endKernel.conj_mem' κ⁻¹ (inv_mem hκ) δ)
  have h₂ : m i ^ x ∈ endGroup D m l i := Subgroup.mem_sup_right
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_insert (m i) {l i})) x)
  have h₃ : l i ^ y ∈ endGroup D m l i := Subgroup.mem_sup_right
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_insert_of_mem (m i) (mem_singleton _))) y)
  exact mul_mem h₁ (mul_mem h₂ h₃)

/-- The tubes and lifts of all translates form a family of ends of the cover. -/
theorem isEndFamily [Finite ι] :
    IsEndFamily (coverMap D m l) (tubeAt k u h H) (coreAt k u : EndIndex D m l → _)
      (innerTubeAt k u h H) (endLiftAt g k τ T u h H) := by
  have hopenT : ∀ a : EndIndex D m l, IsOpen (tubeAt k u h H a) := fun a =>
    (D.holonomy a.2.out).toHomeomorph.isOpenMap _ (isOpen_endTube _ _)
  have hclosedA : ∀ a : EndIndex D m l, IsClosed (coreAt k u a) := fun a =>
    (D.holonomy a.2.out).toHomeomorph.isClosedMap _ (isClosed_endCore _)
  have hinner : ∀ a : EndIndex D m l, endLiftAt g k τ T u h H a ''
      (innerTubeAt k u h H a ∩ (tubeAt k u h H a \ coreAt k u a)) =
      (fun p => (Quotient.mk _ (a.2.out • g a.1 • p) : EndCover D m l)) ''
        {p | 2 * endLevel h H a.1 ≤ p.height} := by
    rintro ⟨i, c⟩
    induction c using QuotientGroup.induction_on with
    | _ γ₀ => exact image_innerTubeAt hD hE i γ₀
  refine
    { isOpen_tube := hopenT
      isOpen_punctured := fun a => (hopenT a).sdiff (hclosedA a)
      core_subset := fun a => Set.image_mono (endCore_subset_endTube a.1 (endLevel h H a.1))
      core_subset_closure := fun a => ?_
      continuousOn_section := ?_
      map_section := ?_
      core_subset_interior := fun a => ?_
      isClosed_image := fun a => ?_
      disjoint_image := fun a b hab => ?_ }
  · rintro _ ⟨w, hw, rfl⟩
    rw [tubeAt, coreAt, ← image_sdiff (D.holonomy _).injective]
    refine image_closure_subset_closure_image (D.holonomy _).continuous ⟨w, ?_, rfl⟩
    have : (k a.1)⁻¹ • w ∈ closure (tube (u a.1) (endLevel h H a.1) \ core (u a.1)) :=
      core_subset_closure _ (isOpen_tube _ _) ⟨core_subset_tube _ _ hw, hw⟩
    exact ((Homeomorph.smul (k a.1)⁻¹).preimage_closure _).subset this
  · rintro ⟨i, c⟩
    induction c using QuotientGroup.induction_on with
    | _ γ => exact continuousOn_endLiftAt hD hE i γ
  · rintro ⟨i, c⟩
    induction c using QuotientGroup.induction_on with
    | _ γ => exact fun w hw => coverMap_endLiftAt hD hE i γ hw
  · have hsub : D.holonomy a.2.out '' endTube k u a.1 (2 * endLevel h H a.1) ⊆
        innerTubeAt k u h H a := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨v, ?_, rfl⟩
      exact le_of_lt (show ratio (u a.1) ((k a.1)⁻¹ • v) * (2 * endLevel h H a.1) < 1 from hv)
    rintro _ ⟨w, hw, rfl⟩
    exact mem_interior.2 ⟨_, hsub,
      (D.holonomy a.2.out).toHomeomorph.isOpenMap _ (isOpen_endTube _ _),
      mem_image_of_mem _ (endCore_subset_endTube a.1 _ hw)⟩
  · rw [hinner a]
    exact isClosed_image_horoball hD a.1 a.2.out (le_two_mul_endLevel hD a.1)
  · rw [hinner a, hinner b, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    refine hab ?_
    have := eq_of_mk_eq_mk (m := m) (l := l) hD ((le_two_mul_endLevel hD a.1).trans hp)
      ((le_two_mul_endLevel hD b.1).trans hq) e
    simpa [QuotientGroup.out_eq'] using this

/-- The extension of the developing map by the axes is bijective. -/
theorem bijective_extend [Finite ι] :
    Function.Bijective
      (IsEndFamily.extend (coverMap D m l)
        (coreAt k u : EndIndex D m l → Set UpperHalfSpace3)) := by
  have := D.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (EndCover D m l) := t2Space_cover
  have : LocallyPathConnectedSpace UpperHalfSpace3 :=
    isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  have : ConnectedSpace (EndCover D m l) :=
    (isQuotientCoveringMap_cover (D := D) (m := m) (l := l)).surjective.connectedSpace
      continuous_quotient_mk'
  obtain ⟨K, hK, hcov⟩ := exists_isCompact_cover (H := H) hD
  obtain ⟨r₀, hr₀, hKball⟩ := (isLocalHomeomorph_coverMap (D := D)).exists_ball_subset_image
    (hK.image continuous_quotient_mk')
  choose r hr hrball using fun i => exists_ball_subset_tube (u i)
    (endLevel_pos (H := H) hD i)
    (show endLevel h H i < 2 * endLevel h H i by linarith [endLevel_pos (H := H) hD i])
  obtain ⟨R, hR, hR₀, hRi⟩ : ∃ R > (0 : ℝ), R ≤ r₀ ∧ ∀ i, R ≤ r i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨r₀, hr₀, le_rfl, hι.elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min r
      exact ⟨min r₀ (r i), lt_min hr₀ (hr i), min_le_left _ _,
        fun j => (min_le_right _ _).trans (hi j)⟩
  -- balls about deep points of a tube stay in it
  have hdeep : ∀ i (γ : Γ) (w : UpperHalfSpace3),
      ratio (u i) ((k i)⁻¹ • w) * (2 * endLevel h H i) ≤ 1 →
      ball (D.holonomy γ w) R ⊆ tubeAt k u h H (⟨i, γ⟩ : EndIndex D m l) := by
    intro i γ w hw v hv
    rw [tubeAt_mk hD hE]
    refine ⟨(D.holonomy γ).symm v, hrball i _ hw ?_, IsometryEquiv.apply_symm_apply _ _⟩
    rw [mem_ball, dist_smul, ← (D.holonomy γ).isometry.dist_eq, IsometryEquiv.apply_symm_apply]
    exact (mem_ball.1 hv).trans_le (hRi i)
  refine (isEndFamily hD hE).bijective_extend isLocalHomeomorph_coverMap hR (fun y => ?_)
    fun a w hw => ?_
  · obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨δ, hδ | ⟨i, hi⟩⟩ := hcov p
    · left
      obtain ⟨W, hW, hpW, hinj, hball⟩ := hKball _ ⟨δ • p, hδ, rfl⟩
      refine ⟨coverAct D m l δ ⁻¹' W, hW.preimage (continuous_coverAct δ), hpW,
        fun a ha b hb e => ?_,
        fun v hv => ?_⟩
      · have := hinj ha hb (by rw [coverMap_coverAct, coverMap_coverAct, e])
        simpa [coverAct_coverAct, coverAct_one] using congrArg (coverAct D m l δ⁻¹) this
      · obtain ⟨w, hw, hwv⟩ := hball (show D.holonomy δ v ∈ ball (coverMap D m l
            (Quotient.mk _ (δ • p))) r₀ by
          rw [coverMap_mk, D.map_smul, mem_ball, (D.holonomy δ).isometry.dist_eq]
          exact (mem_ball.1 hv).trans_le hR₀)
        refine ⟨coverAct D m l δ⁻¹ w, ?_, ?_⟩
        · rwa [mem_preimage, coverAct_coverAct, mul_inv_cancel, coverAct_one]
        · rw [coverMap_coverAct, hwv, ← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel,
            map_one]
          rfl
    · right
      set q := (g i)⁻¹ • δ • p
      have hp : p = δ⁻¹ • g i • q := by rw [smul_inv_smul, inv_smul_smul]
      have hlt : endLevel h H i < q.height := by linarith [endLevel_pos (H := H) hD i]
      refine ⟨⟨i, (δ⁻¹ : Γ)⟩, D.developingMap p, ?_, ?_, ?_⟩
      · rw [tubeAt_diff_coreAt hD hE]
        exact ⟨q, hlt, (congrArg D.developingMap hp).symm⟩
      · rw [hp, endLiftAt_developingMap hD hE i _ hlt]
      · rw [hp, developingMap_translate hE i _ ((le_max_right _ _).trans_lt hlt)]
        refine hdeep i _ _ ?_
        rw [inv_smul_smul, ratio_endModel, one_div_mul_eq_div, div_le_one q.height_pos]
        exact hi.le
  · obtain ⟨i, c⟩ := a
    induction c using QuotientGroup.induction_on with
    | _ γ =>
    rw [coreAt_mk hD hE] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    refine hdeep i γ v ?_
    rw [ratio_of_mem_core hv, zero_mul]
    exact zero_le_one

variable [Finite ι]

/-- Points with one image differ by a lattice element with trivial holonomy, up to conjugation
and products. -/
theorem exists_mem_endKernel_smul_eq {p q : UpperHalfSpace3}
    (e : D.developingMap p = D.developingMap q) : ∃ κ ∈ endKernel D m l, κ • q = p :=
  mk_eq_mk_iff.1 ((IsEndFamily.isOpenEmbedding isLocalHomeomorph_coverMap
    (bijective_extend hD hE)).injective (a₁ := Quotient.mk _ p) (a₂ := Quotient.mk _ q) e)

/-- Points with one image differ by the kernel of the holonomy. -/
theorem exists_smul_eq_of_developingMap_eq {p q : UpperHalfSpace3}
    (e : D.developingMap p = D.developingMap q) : ∃ κ : Γ, D.holonomy κ = 1 ∧ κ • q = p :=
  let ⟨κ, hκ, hp⟩ := exists_mem_endKernel_smul_eq hD hE e
  ⟨κ, holonomy_eq_one_of_mem_endKernel hκ, hp⟩

/-- The kernel of the holonomy is generated normally by the lattice elements in it. -/
theorem ker_holonomy_eq_endKernel : D.holonomy.ker = endKernel D m l := by
  refine le_antisymm (fun γ hγ => ?_) fun γ hγ => holonomy_eq_one_of_mem_endKernel hγ
  obtain ⟨κ, hκ, e⟩ := exists_mem_endKernel_smul_eq hD hE (p := γ • default) (q := default)
    (by rw [D.map_smul, MonoidHom.mem_ker.1 hγ]; rfl)
  rwa [← eq_of_inv_mul_eq_one (D.isUniformizingGroup.eq_one_of_smul_eq (γ⁻¹ * κ) default
    (by rw [mul_smul, e, inv_smul_smul]))] at hκ

/-- The developed points are those off every translate of the axes of the filled ends. -/
theorem mem_range_developingMap_iff {z : UpperHalfSpace3} :
    z ∈ range D.developingMap ↔ ∀ (i : ι) (γ : Γ), D.holonomy γ z ∉ endCore k u i := by
  have hr : range D.developingMap = range (coverMap D m l) := by
    rw [show D.developingMap = coverMap D m l ∘ Quotient.mk _ from rfl,
      Quotient.mk_surjective.range_comp]
  rw [hr, IsEndFamily.range_eq (bijective_extend hD hE), mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun H i γ hz => H ⟨i, (γ⁻¹ : Γ)⟩ ?_, fun H a hz => ?_⟩
  · rw [coreAt_mk hD hE]
    refine ⟨_, hz, ?_⟩
    rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  · obtain ⟨w, hw, rfl⟩ := hz
    refine H a.1 a.2.out⁻¹ ?_
    rwa [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]

/-- A point of an axis is moved into the tube of an end only by the group of that end. -/
theorem eq_of_endCore {i j : ι} {w : UpperHalfSpace3} (hw : w ∈ endCore k u i) {δ : Γ}
    (hδ : D.holonomy δ w ∈ endTube k u j (endLevel h H j)) :
    i = j ∧ ∃ x : ℤ × ℤ, D.holonomy δ = endHolonomy k u i (x.1 + x.2 * T i) := by
  have := (isEndFamily hD hE).core_eq_of_mem_tube (bijective_extend hD hE)
    (a := ⟨j, ((1 : Γ) : Γ ⧸ endGroup D m l j)⟩) (b := ⟨i, (δ : Γ ⧸ endGroup D m l i)⟩)
    (z := D.holonomy δ w) (by rw [tubeAt_mk hD hE, map_one]; exact ⟨_, hδ, rfl⟩)
    (by rw [coreAt_mk hD hE]; exact mem_image_of_mem _ hw)
  obtain rfl : j = i := congrArg Sigma.fst this
  refine ⟨rfl, exists_holonomy_eq_of_mem_endGroup hD hE ?_⟩
  have e := QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj this).2)
  simpa using e

end IsDevelopedEnds

end Canon.DeformedEnd

end
