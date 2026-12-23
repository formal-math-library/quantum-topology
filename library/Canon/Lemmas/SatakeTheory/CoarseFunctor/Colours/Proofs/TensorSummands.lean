import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Comodule.ActSemisimple
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartRing

/-!
# Irreducible representations in tensor powers

Let `V₀` be a nonzero representation of a reductive group whose matrix coefficients generate the
functions on the group.  Every irreducible representation is a direct summand of a tensor power of
`V₀` with positive exponent, and so is its sheaf on the classifying stack.

## Main results

* `SatakeTheory.CoarseFunctor.exists_retract_tensorPow`: representations.
* `SatakeTheory.CoarseFunctor.exists_retract_pow`: their sheaves.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Products of coefficients are coefficients of the tensor product. -/
theorem mul_mem_coeffSpan_tensor {V W : FDComod.{u, u} k H} {x y : H} (hx : x ∈ FDComod.coeffSpan V)
    (hy : y ∈ FDComod.coeffSpan W) : x * y ∈ FDComod.coeffSpan (V ⊗ W) := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ FDComod.coeffSpan (V ⊗ W)) hx ?_
    (by simp) fun _ _ h h' => by simpa only [add_mul] using add_mem h h'
  rintro ξ _ ⟨v, rfl⟩
  refine Submodule.iSup_induction _ (motive := fun y => FDComod.coeffMap V ξ v * y ∈
    FDComod.coeffSpan (V ⊗ W)) hy ?_ (by simp) fun _ _ h h' => by
      simpa only [mul_add] using add_mem h h'
  rintro η _ ⟨w, rfl⟩
  exact coeffMap_tensor ξ η v w ▸ FDComod.coeffMap_mem_coeffSpan _ _ _

/-- The function one is a coefficient of the trivial representation. -/
theorem one_mem_coeffSpan_unit : (1 : H) ∈ FDComod.coeffSpan (𝟙_ (FDComod.{u, u} k H)) := by
  have h : FDComod.coeffMap (𝟙_ (FDComod.{u, u} k H)) (LinearMap.id : k →ₗ[k] k) (1 : k) = 1 :=
    (congrArg (fun t => TensorProduct.lid k H (LinearMap.id.rTensor H t))
      (FDComod.unitObj_coact_apply (1 : k))).trans (by simp)
  exact h ▸ FDComod.coeffMap_mem_coeffSpan _ _ _

/-- **Irreducible representations in tensor powers.** -/
theorem exists_retract_tensorPow (hss : ∀ M : FDComod.{u, u} k H, FDComod.IsActSemisimple M)
    (V₀ : FDComod.{u, u} k H) [Nontrivial V₀]
    (hV₀ : Algebra.adjoin k (FDComod.coeffSpan V₀ : Set H) = ⊤) (V : FDComod.{u, u} k H)
    [Simple V] : ∃ n : ℕ, 0 < n ∧ Nonempty (Retract V (BraidRep.tensorPow V₀ n)) := by
  let P : Submodule k H := ⨆ a, FDComod.coeffSpan (BraidRep.tensorPow V₀ (a + 1))
  have hP {x y : H} (hx : x ∈ FDComod.coeffSpan V₀) (hy : y ∈ P) : x * y ∈ P :=
    Submodule.iSup_induction _ (motive := fun y => x * y ∈ P) hy
      (fun a y hy => Submodule.mem_iSup_of_mem (a + 1) (mul_mem_coeffSpan_tensor hx hy))
      (by simp) fun _ _ h h' => by simpa only [mul_add] using add_mem h h'
  have key {x : H} (hx : x ∈ FDComod.coeffSpan V₀) (y : H) : x * y ∈ P := by
    have hy : y ∈ Submodule.span k
        (Submonoid.closure (FDComod.coeffSpan V₀ : Set H) : Set H) := by
      rw [← Algebra.adjoin_eq_span, hV₀]
      trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      induction hy using Submonoid.closure_induction_left generalizing x with
      | one =>
        exact Submodule.mem_iSup_of_mem 0 (mul_mem_coeffSpan_tensor hx one_mem_coeffSpan_unit)
      | mul_left z hz y _ hy => exact hP hx (hy hz)
    | zero => simp
    | add y z _ _ hy hz => simpa only [mul_add] using add_mem hy hz
    | smul c y _ hy => simpa only [mul_smul_comm] using P.smul_mem c hy
  let b := Module.finBasis k V₀
  have : NeZero (Module.finrank k V₀) := ⟨Module.finrank_pos.ne'⟩
  have h : P = ⊤ := eq_top_iff.2 fun x _ => by
    have h := (FDComod.isComatrix_coeff V₀ b).sum_mul_antipode 0 0
    rw [if_pos rfl] at h
    rw [← one_mul x, ← h, Finset.sum_mul]
    exact sum_mem fun i _ => (mul_assoc _ _ x).symm ▸
      key (FDComod.coeffMap_mem_coeffSpan V₀ (b.coord 0) (b i)) _
  obtain ⟨a, i, r, h⟩ := FDComod.exists_retract_of_iSup_coeffSpan_eq_top _ (fun a => hss _) h V
  exact ⟨a + 1, a.succ_pos, ⟨⟨i, r, h⟩⟩⟩

variable [CharZero k] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- Direct summands of representations have sheaves that are direct summands. -/
theorem nonempty_retract_of_isRepresentationClass (hη : IsClassifyingStack k H η)
    {V W : FDComod.{u, u} k H} (e : Retract V W) {x x' : sheafColours Z}
    (hx : IsRepresentationClass η (degreeZero V) (toSkeleton x))
    (hx' : IsRepresentationClass η (degreeZero W) (toSkeleton x')) : Nonempty (Retract x x') := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, -, hGR⟩ := exists_sectionsInverse hη hs
  have hc := isRepresentationClass_complexSheaf hs hG.1 hGR
  obtain ⟨i⟩ := nonempty_iso_representationSheaf (hm := hm) hG V
  obtain ⟨i'⟩ := nonempty_iso_representationSheaf (hm := hm) hG W
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hx.unique hη (hc _))
  obtain ⟨j'⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hx'.unique hη (hc _))
  exact ⟨(Retract.ofIso (j ≪≫ i.symm)).trans
    (((e.map (toComod k H)).map (representationSheaf hG)).trans (Retract.ofIso (i' ≪≫ j'.symm)))⟩

/-- The class of a tensor power is the power of the class. -/
theorem isRepresentationClass_tensorPow (hη : IsClassifyingStack k H η) {V₀ : FDComod.{u, u} k H}
    {c₀ : SheafClasses Z} (hc₀ : IsRepresentationClass η (degreeZero V₀) c₀) (n : ℕ) :
    IsRepresentationClass η (degreeZero (BraidRep.tensorPow V₀ n)) (c₀ ^ n) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c, hc, -, hmul⟩ := exists_isRepresentationClass hη
  induction n with
  | zero =>
    have h := hc (degreeZero (𝟙_ (FDComod.{u, u} k H)))
    obtain ⟨_, x, -, e, -⟩ := id h
    rw [← e] at h
    exact (sheafClass_unit_eq_one hη h).trans (pow_zero c₀).symm ▸ h
  | succ n hn =>
    rw [pow_succ', hn.unique hη (hc _), hc₀.unique hη (hc _),
      ← hmul _ _ (degreeZero (BraidRep.tensorPow V₀ (n + 1)))
        (nonempty_tensorPoint_iso rfl rfl rfl (LinearEquiv.refl k _) fun x y => rfl)]
    exact hc _

/-- **Sheaves of irreducible representations** are direct summands of the tensor powers of one of
them. -/
theorem exists_retract_pow (hη : IsClassifyingStack k H η)
    (hss : ∀ M : FDComod.{u, u} k H, FDComod.IsActSemisimple M) (V₀ : FDComod.{u, u} k H)
    [Nontrivial V₀] (hV₀ : Algebra.adjoin k (FDComod.coeffSpan V₀ : Set H) = ⊤)
    {c₀ : SheafClasses Z} (hc₀ : IsRepresentationClass η (degreeZero V₀) c₀)
    (V : FDComod.{u, u} k H) [Simple V] {x : sheafColours Z}
    (hx : IsRepresentationClass η (degreeZero V) (toSkeleton x)) :
    ∃ n : ℕ, 0 < n ∧ ∀ y : sheafColours Z, toSkeleton y = c₀ ^ n → Nonempty (Retract x y) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := exists_retract_tensorPow hss V₀ hV₀ V
  exact ⟨n, hn, fun y hy => nonempty_retract_of_isRepresentationClass hη e hx
    (hy ▸ isRepresentationClass_tensorPow hη hc₀ n)⟩

end SatakeTheory.CoarseFunctor

end
