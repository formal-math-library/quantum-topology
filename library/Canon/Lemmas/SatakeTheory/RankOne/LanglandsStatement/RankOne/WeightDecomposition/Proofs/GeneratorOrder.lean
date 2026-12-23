import Canon.Lemmas.InfinityCat.Operators.SectionColour
import Canon.Lemmas.InfinityCat.Operators.SkeletonHom
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Proofs
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.GeneratingLineBundle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.SheafWeights

/-!
# The powers of a generating line bundle on `pt/𝔾ₘ` are non-trivial

Weight lines of different characters present non-isomorphic objects, and the standard character
is the weight of some line bundle.  So the weight of a generating line bundle is not zero, and no
power of it with non-zero exponent is trivial.

## Main results

* `DerivedGeometry.IsDerivedRepresentationCategory.eq_of_isWeightLine`: weights are well defined.
* `LanglandsStatement.exists_weightClass_classifyingStack`: the classes of line bundles.
* `LanglandsStatement.eq_zero_of_toSkeleton_zpow_eq_one`: a generator has infinite order.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat
  SatakeTheory.RankOne.InfinityCat InfinityCat.Operators
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Koszul
open DerivedGeometry.PerfectStacks (linePower)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.IsDerivedRepresentationCategory

open SatakeTheory.RankOne

variable {k : Type u} [Field k] {X : Type} [AddCommMonoid X] {L : SSet.{u + 1}}
  {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k (AddMonoidAlgebra k X)) ⟶ L}

/-- **Weights are well defined**: weight lines that present isomorphic objects have one weight. -/
theorem eq_of_isWeightLine (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k X) p l)
    {M N : ComoduleComplex k (AddMonoidAlgebra k X)} {χ ψ : X} (hM : M.IsWeightLine χ)
    (hN : N.IsWeightLine ψ) {z w : (underlying p : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex M).1)
    (hw : w.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex N).1)
    (e : Nonempty (hoObj z ≅ hoObj w)) : χ = ψ := by
  by_contra hne
  obtain ⟨a⟩ := h.nonempty_homology_iso_of_iso hz hw e 0
  obtain ⟨b⟩ := M.nonempty_homology_iso_piece hM.1 0
  obtain ⟨c⟩ := N.nonempty_homology_iso_piece hN.1 0
  let φ := b.symm ≪≫ a ≪≫ c
  have h₀ : ∀ v : M.piece (-0), v = 0 := fun v => by
    let ψv := Comod.Hom.toLinearMap φ.hom v
    have h₁ : ψv ∈ Comod.weightPart (N.piece (-0)) χ := Comod.map_mem_weightPart φ.hom
      ((weightPart_piece_eq_top hM (-0)).ge (Submodule.mem_top (x := v)))
    have h₂ : ψv ∈ Comod.weightPart (N.piece (-0)) ψ :=
      (weightPart_piece_eq_top hN (-0)).ge Submodule.mem_top
    have h₃ : ψv ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k) =
        ψv ⊗ₜ[k] AddMonoidAlgebra.single ψ (1 : k) :=
      ((Comod.mem_weightPart _).1 h₁).symm.trans ((Comod.mem_weightPart _).1 h₂)
    have h₄ : ψv = 0 := by
      have := congrArg (fun t => Comod.coeffAt (k := k) (N.piece (-0)).carrier χ t) h₃
      simpa [Comod.coeffAt_tmul, Finsupp.single_eq_of_ne hne] using this
    exact ((Comod.forget k _).mapIso φ).toLinearEquiv.injective (h₄.trans (map_zero _).symm)
  obtain ⟨-, v, hv, hv₀, -⟩ := id hM
  exact hv₀ (congrArg Subtype.val (h₀ ⟨v, neg_zero (G := ℤ).symm ▸ hv⟩))

end SatakeTheory.RankOne.DerivedGeometry.IsDerivedRepresentationCategory

namespace SatakeTheory.RankOne.InfinityCat.Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- The class of a power of an object is the power of its class. -/
theorem toSkeleton_linePower (X : Colours (isOperatorCategory_homotopyIndex C)) (n : ℕ) :
    toSkeleton (linePower X n) = toSkeleton X ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ← ih, ← Skeleton.toSkeleton_tensorObj]

end SatakeTheory.RankOne.InfinityCat.Operators

namespace SatakeTheory.RankOne.DerivedGeometry.IsDerivedRepresentationCategory

open SatakeTheory.RankOne

variable {k : Type u} [Field k] {X : Type} [AddCommMonoid X]
  {C : SymmetricMonoidalInfinityCategory.{u + 1}}
  {l : nerve (ComoduleTuple k (AddMonoidAlgebra k X)) ⟶ C.total}

/-- **The classes of the weight lines**: they form an injective homomorphism from the weights. -/
theorem exists_weightClass
    (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k X) C.proj l)
    (hl : IsSymMonFunctor (ComoduleTuple.proj k (AddMonoidAlgebra k X)) C.proj l) :
    ∃ w : Multiplicative X →* Skeleton (Colours (isOperatorCategory_homotopyIndex C)),
      Function.Injective w ∧ ∀ (χ : X) (N : ComoduleComplex k (AddMonoidAlgebra k X)),
        N.IsWeightLine χ → ∀ z : (underlying C.proj : SSet.{u + 1}) _⦋0⦌,
          z.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex N).1 →
            toSkeleton (underlyingColour z) = w (Multiplicative.ofAdd χ) := by
  have := isEquivalence_underlyingToColours (C := C)
  obtain ⟨m, hm, -⟩ := id h
  choose N hN using ComoduleComplex.exists_isWeightLine (k := k) (X := X)
  let o : X → (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := fun χ =>
    m.app (op ⦋0⦌) (ComoduleTuple.objectVertex (N χ))
  have ho : ∀ χ, (o χ).1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex (N χ)).1 := fun χ =>
    congrArg (fun φ : (underlying (ComoduleTuple.proj k _) : SSet.{u + 1}) ⟶ C.total =>
      φ.app (op ⦋0⦌) (ComoduleTuple.objectVertex (N χ))) hm
  have hmul : ∀ a b, toSkeleton (underlyingColour (o (a + b))) =
      toSkeleton (underlyingColour (o a)) * toSkeleton (underlyingColour (o b)) := fun a b => by
    have hw := ComoduleComplex.IsWeightLine.tensor (M := ![N a, N b]) (χ := ![a, b])
      (S := Koszul.fibre (FinPtd.fold.{u} 2) (0 : Fin 1)) fun i _ => by fin_cases i <;> exact hN _
    rw [show ∑ i ∈ Koszul.fibre (FinPtd.fold.{u} 2) (0 : Fin 1), ![a, b] i = a + b from
      (congrArg (fun S : Finset (Fin 2) => ∑ i ∈ S, ![a, b] i)
        (LanglandsStatement.fibre_fold_eq_univ 2)).trans (Fin.sum_univ_two _)] at hw
    rw [← Skeleton.toSkeleton_tensorObj]
    refine Quotient.sound (isTensorOf_pair_iff.1 ?_)
    rw [ho, ho, ho]
    refine (congrArg (fun v => IsTensorOf C.proj v _) (funext fun i => ?_)).mp
      (ComoduleTuple.isTensorOf_app_of_iso hl (hw.nonempty_point_iso (hN (a + b))).some)
    fin_cases i <;> rfl
  have hone : toSkeleton (underlyingColour (o 0)) = 1 := by
    have hw := ComoduleComplex.IsWeightLine.tensor (k := k) (X := X) (M := ![]) (χ := ![])
      (S := Koszul.fibre (FinPtd.fold.{u} 0) (0 : Fin 1)) fun i _ => i.elim0
    rw [Finset.sum_of_isEmpty] at hw
    refine Quotient.sound (nonempty_iso_unit_of_isTensorOf ?_ (underlyingColour (o 0)).2)
    change IsTensorOf C.proj ![] (o 0).1
    rw [ho]
    exact (congrArg (fun v => IsTensorOf C.proj v _) (funext fun i => i.elim0)).mp
      (ComoduleTuple.isTensorOf_app_of_iso hl (hw.nonempty_point_iso (hN 0)).some)
  refine ⟨{ toFun := fun χ => toSkeleton (underlyingColour (o χ.toAdd))
            map_one' := hone
            map_mul' := fun a b => hmul a.toAdd b.toAdd }, fun a b e => ?_, fun χ M hM z hz => ?_⟩
  · obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.1 e
    exact h.eq_of_isWeightLine (hN a.toAdd) (hN b.toAdd) (ho _) (ho _)
      ⟨(underlyingToColours C).preimageIso i⟩
  · obtain ⟨z', w', hz', hw', ⟨i⟩⟩ := h.exists_iso_of_quasiIso
      (hM.nonempty_point_iso (hN χ)).some.hom inferInstance
    obtain rfl : z' = z := Subtype.ext (hz'.trans hz.symm)
    obtain rfl : w' = o χ := Subtype.ext (hw'.trans (ho χ).symm)
    exact toSkeleton_eq_toSkeleton_iff.2 ⟨(underlyingToColours C).mapIso i⟩

end SatakeTheory.RankOne.DerivedGeometry.IsDerivedRepresentationCategory

namespace SatakeTheory.RankOne.LanglandsStatement

open SatakeTheory.RankOne
open _root_.DerivedGeometry.IsDerivedRepresentationCategory
  SatakeTheory.RankOne.DerivedGeometry.IsDerivedRepresentationCategory

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- **The characters are the classes of the line bundles**: they embed in the monoid of classes of
sheaves, each is the class of a connective sheaf and every line bundle has such a class. -/
theorem exists_weightClass_classifyingStack
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z)) :
    ∃ g : Multiplicative ℤ →* Skeleton (Colours (isOperatorCategory_homotopyIndex
        (⟨(Prestack.QCohTensor Z : SSet.{u + 1}), Prestack.qcohProj Z, hZ⟩ :
          SymmetricMonoidalInfinityCategory.{u + 1}))),
      Function.Injective g ∧
      (∀ χ : ℤ, ∃ x, Prestack.IsConnectiveSheaf Z x ∧
        toSkeleton (underlyingColour x) = g (Multiplicative.ofAdd χ)) ∧
      ∀ M, Prestack.IsLineBundle Z M →
        ∃ a : ℤ, toSkeleton (underlyingColour M) = g (Multiplicative.ofAdd a) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) hT η
  obtain ⟨-, ⟨L, p, l, hp, hl, h⟩, ⟨L₀, p₀, l₀, hp₀, hl₀, h₀⟩, H⟩ :=
    qcoh_classifyingStack_equiv_representations_proved k (AddMonoidAlgebra k ℤ)
  obtain ⟨F, Φ, T, J, ⟨hΦ, hlΦ⟩, -, ⟨-, -, hlJ⟩, hF, -, hFΦ, F₁, hF₁, hF₁e, hex, -⟩ :=
    H Z η π hη hπ L p l L₀ p₀ l₀ hp hl h hp₀ hl₀ h₀
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨L, p, hp⟩
  let CZ : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Prestack.QCohTensor Z : SSet.{u + 1}), Prestack.qcohProj Z, hZ⟩
  have hF₁' : F₁ = InfinityCat.underlyingMap F hF.1.1 := by
    rw [← cancel_mono (underlying p).ι, hF₁]
    rfl
  subst hF₁'
  obtain ⟨f, hf⟩ := exists_skeletonEquiv (C := CZ) (D := C) hF.1 hF₁e
  obtain ⟨w, hwinj, hw⟩ := exists_weightClass (C := C) h hl
  have := isEquivalence_underlyingToColours (C := C)
  have := isEquivalence_underlyingToColours (C := CZ)
  have := isEquivalence_hoFunctor_map hF₁e
  let q : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌ → Skeleton _ := fun M =>
    toSkeleton (underlyingColour (C := CZ) M)
  have hclass : ∀ {M : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
      {z : (underlying p : SSet.{u + 1}) _⦋0⦌},
      (hoObj ((InfinityCat.underlyingMap F hF.1.1).app (op ⦋0⦌) M) ≅ hoObj z) →
        f (q M) = toSkeleton (underlyingColour (C := C) z) := fun i =>
    (hf _).trans (toSkeleton_eq_toSkeleton_iff.2 ⟨(underlyingToColours C).mapIso i⟩)
  -- every line bundle has a weight
  have hweight : ∀ M, Prestack.IsLineBundle Z M → ∃ a, f (q M) = w (Multiplicative.ofAdd a) := by
    rintro M ⟨hMc, M', hM'c, t, htM, ht₀⟩
    obtain ⟨χ, N, hN, -, z, hz, ⟨i⟩⟩ := h.exists_isPresentedBy_isWeightLine hp hl
      (hex.1 _ hMc) (hex.1 _ hM'c) (t := F.app _ t)
      ((congrArg (fun v => IsTensorOf p v _)
        (funext fun i => by fin_cases i <;> rfl)).mp (htM.map hF.1))
      ((congrArg (fun v => IsTensorOf p v _) (funext fun i => i.elim0)).mp (ht₀.map hF.1))
    exact ⟨χ, (hclass i).trans (hw χ N hN z hz)⟩
  -- some line bundle has weight one
  have hobj : ∀ χ : ℤ, ∃ x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌,
      Prestack.IsConnectiveSheaf Z x ∧ f (q x) = w (Multiplicative.ofAdd χ) := fun χ => by
    obtain ⟨m, hm, -⟩ := id h
    obtain ⟨N, hN⟩ := ComoduleComplex.exists_isWeightLine (k := k) χ
    let o := m.app (op ⦋0⦌) (ComoduleTuple.objectVertex N)
    have ho : o.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex N).1 :=
      congrArg (fun φ : (underlying (ComoduleTuple.proj k _) : SSet.{u + 1}) ⟶ L =>
        φ.app (op ⦋0⦌) (ComoduleTuple.objectVertex N)) hm
    let G := (hoFunctor.map (InfinityCat.underlyingMap F hF.1.1)).toFunctor
    obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective (G.objPreimage (hoObj o))
    have i : hoObj ((InfinityCat.underlyingMap F hF.1.1).app (op ⦋0⦌) x) ≅ hoObj o :=
      eqToIso (congrArg G.obj hx) ≪≫ G.objObjPreimageIso (hoObj o)
    refine ⟨x, (mem_connectiveRepresentations_iff_of_equivalence hT hη hπ h h₀ hΦ.1 hlΦ hlJ
      hF.1.1 hFΦ x).1 ⟨N, ⟨h, o, ho, ⟨i⟩⟩, fun n hn v hv => ?_⟩,
      (hclass i).trans (hw χ N hN o ho)⟩
    obtain rfl : v = 0 := (Submodule.mem_bot k).1 ((hN.deg_eq_bot hn.ne).le hv.1)
    exact zero_mem _
  refine ⟨f.symm.toMonoidHom.comp w, f.symm.injective.comp hwinj, fun χ => ?_, fun M hM => ?_⟩
  · obtain ⟨x, hxc, hx⟩ := hobj χ
    exact ⟨x, hxc, f.injective (hx.trans (f.apply_symm_apply _).symm)⟩
  · obtain ⟨a, ha⟩ := hweight M hM
    exact ⟨a, f.injective (ha.trans (f.apply_symm_apply _).symm)⟩

/-- **A generating line bundle has infinite order**: no non-zero power of its class is `1`. -/
theorem eq_zero_of_toSkeleton_pow_eq_one
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    {L₁ : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsGeneratingLineBundle Z L₁)
    {n : ℕ} (e : toSkeleton (underlyingColour (C := ⟨(Prestack.QCohTensor Z : SSet.{u + 1}),
      Prestack.qcohProj Z, hZ⟩) L₁) ^ n = 1) :
    n = 0 := by
  let CZ : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Prestack.QCohTensor Z : SSet.{u + 1}), Prestack.qcohProj Z, hZ⟩
  have := isEquivalence_underlyingToColours (C := CZ)
  obtain ⟨g, hg, hobj, hweight⟩ := exists_weightClass_classifyingStack hη hZ
  let q : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌ → Skeleton _ := fun M =>
    toSkeleton (underlyingColour (C := CZ) M)
  have hO : q (Prestack.structureSheaf Z) = 1 :=
    Quotient.sound (nonempty_iso_unit_of_isTensorOf (C := CZ)
      (BasePoint.isTensorOf_structureSheaf Z ![] fun i => i.elim0)
      (underlyingColour (C := CZ) (Prestack.structureSheaf Z)).2)
  obtain ⟨x, hxc, hx⟩ := hobj 1
  obtain ⟨y, hyc, hy⟩ := hobj (-1)
  have hline : Prestack.IsLineBundle Z x := by
    obtain ⟨s, v, r₀, r₁, r, ⟨hr₀, cr₀⟩, ⟨hr₁, cr₁⟩, hr, cr⟩ :=
      exists_isTensorTriple (C := CZ) x y
    have hv : IsTensorOf (Prestack.qcohProj Z) ![x.1, y.1] v.1 :=
      ⟨s, Fin.forall_fin_two.2 ⟨⟨r₀, cr₀, hr₀⟩, ⟨r₁, cr₁, hr₁⟩⟩, r, cr, hr⟩
    have hv₁ : q v = 1 := by
      rw [show q v = q x * q y from (Quotient.sound
        ((isTensorOf_pair_iff (C := CZ)).1 hv)).trans (Skeleton.toSkeleton_tensorObj _ _),
        show q x = _ from hx, show q y = _ from hy, ← map_mul, ← ofAdd_add, add_neg_cancel,
        ofAdd_zero, map_one]
    obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.1 (hO.trans hv₁.symm)
    exact ⟨hxc, y, hyc, v.1, hv, isTensorOf_of_iso (C := CZ)
      (BasePoint.isTensorOf_structureSheaf Z ![] fun i => i.elim0)
      ((underlyingToColours CZ).preimageIso i)⟩
  -- so the weight of the generator is not zero
  obtain ⟨a, ha⟩ := hweight L₁ hL.1
  by_contra hn
  have hna : g (Multiplicative.ofAdd (n • a)) = g 1 := by
    rw [ofAdd_nsmul, map_pow, ← ha, e, map_one]
  have ha₀ : a = 0 := (mul_eq_zero.1 ((nsmul_eq_mul n a).symm.trans
    (congrArg Multiplicative.toAdd (hg hna)))).resolve_left (by exact_mod_cast hn)
  have hq : q L₁ = 1 := by rw [show q L₁ = _ from ha, ha₀, ofAdd_zero, map_one]
  obtain ⟨m, t, ht, hMt⟩ := hL.2 x hline
  have ht₁ : q t = 1 := by
    obtain ⟨i⟩ := nonempty_iso_linePower_of_isTensorOf (C := CZ) ht
      (underlyingColour (C := CZ) L₁).2 (underlyingColour (C := CZ) t).2
    refine (toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩).trans
      ((Operators.toSkeleton_linePower _ m).trans ?_)
    exact (congrArg (· ^ m) hq).trans (one_pow m)
  have hx₁ : q x = 1 := by
    rcases hMt with hi | ⟨o, h₂, h₁⟩
    · obtain ⟨i⟩ := hi
      exact (toSkeleton_eq_toSkeleton_iff.2 ⟨(underlyingToColours CZ).mapIso i⟩).trans ht₁
    · obtain ⟨v, -, r, hr, hpr⟩ := id h₁
      have := (isStronglyCocartesian_edgeClass (C := CZ) (FinPtd.fold.{u + 1} 0) r hr
        hpr).toIsHomLift
      have hidx := IsHomLift.codomain_eq (homotopyIndex (Prestack.qcohProj Z))
        (FinPtd.fold.{u + 1} 0) (Operators.edgeClass CZ r)
      obtain ⟨i⟩ := nonempty_iso_tensor_of_isTensorOf (C := CZ) (x := x) (y := t) h₂ hidx
      obtain ⟨j⟩ := nonempty_iso_unit_of_isTensorOf (C := CZ) h₁ hidx
      have hxt : q x * q t = 1 :=
        (Skeleton.toSkeleton_tensorObj _ _).symm.trans (Quotient.sound ⟨i.symm ≪≫ j⟩)
      rwa [ht₁, mul_one] at hxt
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd
    (hg (a₁ := Multiplicative.ofAdd (1 : ℤ)) (a₂ := 1)
      ((hx.symm.trans hx₁).trans (map_one g).symm)))

/-- **The classes of the powers of a generating line bundle are distinct.** -/
theorem eq_zero_of_toSkeleton_zpow_eq_one
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    {L₁ : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsGeneratingLineBundle Z L₁)
    {g : Units _} (hg : Units.val g = toSkeleton (underlyingColour
      (C := ⟨(Prestack.QCohTensor Z : SSet.{u + 1}), Prestack.qcohProj Z, hZ⟩) L₁))
    {d : ℤ} (e : Units.val (g ^ d) = 1) : d = 0 := by
  have h₁ : g ^ d.natAbs = 1 := by
    rcases d.natAbs_eq with hd | hd <;> rw [hd] at e
    · exact Units.ext (by rwa [zpow_natCast] at e)
    · exact inv_eq_one.1 (Units.ext (by rwa [zpow_neg, zpow_natCast] at e))
  refine Int.natAbs_eq_zero.1 (eq_zero_of_toSkeleton_pow_eq_one hη hZ hL ?_)
  rw [← hg, ← Units.val_pow_eq_pow_val, h₁, Units.val_one]

end SatakeTheory.RankOne.LanglandsStatement
