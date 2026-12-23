import Canon.Lemmas.MainEquivalence.MovingDivisors.CellSystems
import Canon.Lemmas.MainEquivalence.MovingDivisors.FunctionValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DensePart
import Canon.Lemmas.MainEquivalence.MovingDivisors.TriplePoints

/-!
# The common zeros of a first row are stable

Let the first row of the matrix of a representation of a group `G`, taken at the position of frames
of two bundles, extend to functions on the triples.  If the Borel subgroup `B` acts on the first
basis vector by a character, then the common zeros of these functions are stable under the groups.

## Main results

* `MainEquivalence.coordinateOfMap_mul_comatrix`: matrices at products of points.
* `MainEquivalence.SectionOfLine.HasDegree.act_preimage_commonZeros`: the common zeros are stable.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite WithConv
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

section Values

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {W : Over (Spec (CommRingCat.of k))}

/-- **Matrices at products of points.** -/
theorem coordinateOfMap_mul_comatrix {d : ℕ} {C : Fin d → Fin d → H}
    (hC : FDComod.IsComatrix (k := k) C) (x y : W ⟶ hopfGroup k H) (p q : Fin d) :
    coordinateOfMap ((x * y) ≫ lineMonoidEquiv.symm (C p q)) =
      ∑ r, coordinateOfMap (x ≫ lineMonoidEquiv.symm (C p r)) *
        coordinateOfMap (y ≫ lineMonoidEquiv.symm (C r q)) := by
  obtain ⟨φ, rfl⟩ := exists_toSpecFunctions_comp x
  obtain ⟨ψ, rfl⟩ := exists_toSpecFunctions_comp y
  have h : algHomEquivSpec φ * algHomEquivSpec ψ =
      algHomEquivSpec (ofConv (toConv φ * toConv ψ)) :=
    (map_mul Spec.mapMulEquiv (toConv φ) (toConv ψ)).symm
  rw [← MonObj.comp_mul, h, coordinateOfMap_comp_symm]
  simp only [coordinateOfMap_comp_symm]
  rw [AlgHom.convMul_def]
  simp [hC.1]
  rfl

/-- Elements of the ideal of a Borel subgroup vanish at its points. -/
theorem coordinateOfMap_borelInclusion [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (b : W ⟶ P.borelGroup) {a : H}
    (ha : a ∈ P.borel) :
    coordinateOfMap ((b ≫ P.borelInclusion) ≫ (lineMonoidEquiv (k := k)).symm a) = 0 := by
  obtain ⟨φ, rfl⟩ := exists_toSpecFunctions_comp b
  have h : (toSpecFunctions W ≫ algHomEquivSpec φ) ≫ P.borelInclusion =
      toSpecFunctions W ≫ algHomEquivSpec (φ.comp (Ideal.Quotient.mkₐ k P.borel)) := by
    rw [algHomEquivSpec_comp, Category.assoc]
    rfl
  rw [h, coordinateOfMap_comp_symm]
  exact (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero φ)

/-- The first row of a matrix at translates by points of a Borel subgroup that acts on the first
basis vector by a character. -/
theorem coordinateOfMap_firstRow [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {d : ℕ} {C : Fin (d + 1) → Fin (d + 1) → H}
    (hC : FDComod.IsComatrix (k := k) C) (hB : ∀ q, q ≠ 0 → C 0 q ∈ P.borel)
    (b : W ⟶ P.borelGroup) (δ x : W ⟶ hopfGroup k H) (q : Fin (d + 1)) :
    coordinateOfMap (((b ≫ P.borelInclusion)⁻¹ * δ * x) ≫ lineMonoidEquiv.symm (C 0 q)) =
      coordinateOfMap ((b⁻¹ ≫ P.borelInclusion) ≫ lineMonoidEquiv.symm (C 0 0)) *
        ∑ r, coordinateOfMap (δ ≫ lineMonoidEquiv.symm (C 0 r)) *
          coordinateOfMap (x ≫ lineMonoidEquiv.symm (C r q)) := by
  have h : (b ≫ P.borelInclusion)⁻¹ = b⁻¹ ≫ P.borelInclusion := (GrpObj.inv_comp _ _).symm
  rw [h, coordinateOfMap_mul_comatrix hC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coordinateOfMap_mul_comatrix hC, Finset.sum_eq_single 0 (fun p _ hp => by
    rw [coordinateOfMap_borelInclusion _ (hB p hp), zero_mul]) (by simp), mul_assoc]

end Values

/-- Where all functions of a family vanish, so do their combinations. -/
theorem notMem_basicOpen_sum {Y : Scheme.{u}} {I : Type*} [Fintype I] {a c : I → Γ(Y, ⊤)} {y : Y}
    (h : ∀ i, y ∉ Y.basicOpen (a i)) : y ∉ Y.basicOpen (∑ i, a i * c i) := by
  simp only [Scheme.mem_basicOpen_top, map_sum, map_mul] at h ⊢
  exact Ideal.sum_mem (IsLocalRing.maximalIdeal _) fun i _ => Ideal.mul_mem_right _ _ (h i)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A₀ S A : CommAlgCat.{u} k}
  {F : SchemeTorsor P.borelGroup (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A))}
  {s : SectionOfLine ℓ}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op)
    (E.pullback (s.partMap f)) (inducedAlong P.borelInclusion F)}
  {m : ℕ} (hs : s.HasDegree m) {d : ℕ} {C : Fin (d + 1) → Fin (d + 1) → H}
  (hC : FDComod.IsComatrix (k := k) C) (hB : ∀ q, q ≠ 0 → C 0 q ∈ P.borel) {n : ℕ}
  {h : Fin (d + 1) → ((tripleFrames F ℓ g f E).tot ⟶ lineMonoid k)}
  (hh : ∀ q, IsPositionFunction θ n (lineMonoidEquiv.symm (C 0 q)) (h q))

include hs hC hB hh

/-- The first row at the images of triples under the groups is a combination of the first row. -/
theorem SectionOfLine.HasDegree.exists_act_comp_eq (q : Fin (d + 1)) :
    ∃ c : Fin (d + 1) → Γ(((tripleFrames F ℓ g f E).tot ⊗ _).left, ⊤),
      coordinateOfMap ((tripleFrames F ℓ g f E).act ≫ h q) =
        ∑ r, coordinateOfMap (fst _ _ ≫ h r) * c r := by
  let T := tripleFrames F ℓ g f E
  let x : T.tot ⊗ (hopfGroup k H ⊗ (P.borelGroup ⊗ lineUnits k)) ⟶ hopfGroup k H :=
    snd _ _ ≫ fst _ _
  let b : T.tot ⊗ (hopfGroup k H ⊗ (P.borelGroup ⊗ lineUnits k)) ⟶ P.borelGroup :=
    snd _ _ ≫ snd _ _ ≫ fst _ _
  let v : T.tot ⊗ (hopfGroup k H ⊗ (P.borelGroup ⊗ lineUnits k)) ⟶ lineUnits k :=
    snd _ _ ≫ snd _ _ ≫ snd _ _
  let c (r : Fin (d + 1)) := coordinateOfMap (v⁻¹ ≫ lineUnitsInclusion k) ^ n *
    coordinateOfMap ((b⁻¹ ≫ P.borelInclusion) ≫ lineMonoidEquiv.symm (C 0 0)) *
      coordinateOfMap (x ≫ lineMonoidEquiv.symm (C r q))
  refine ⟨c, ?_⟩
  obtain ⟨a, ha⟩ := exists_coordinateOfMap_eq (∑ r, coordinateOfMap (fst _ _ ≫ h r) * c r)
  suffices T.act ≫ h q = a from (congrArg coordinateOfMap this).trans ha
  have : Flat T.proj.left := T.flat
  have : Flat (fst T.tot (hopfGroup k H ⊗ (P.borelGroup ⊗ lineUnits k))).left :=
    MorphismProperty.of_isPullback (T.isPullback.map (Over.forget _)) ‹Flat T.proj.left›
  have : Flat (fst T.tot (hopfGroup k H ⊗ (P.borelGroup ⊗ lineUnits k)) ≫ T.proj).left :=
    inferInstanceAs (Flat ((fst T.tot _).left ≫ T.proj.left))
  have : IsAffine (lineMonoid k).left := inferInstanceAs (IsAffine (Spec _))
  refine hs.hom_ext f (q := fst _ _ ≫ T.proj) fun z y hz => coordinateOfMap_injective ?_
  have hy : y ≫ s.partMap f = (z ≫ fst _ _) ≫ T.proj := hz.symm.trans (Category.assoc _ _ _).symm
  obtain ⟨u, hu⟩ := exists_triple_units hy
  obtain ⟨δ, hδ⟩ := exists_triple_position θ hy
  have hz : z ≫ T.act = lift (z ≫ fst _ _) (z ≫ snd _ _) ≫ T.act := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have hδ' := hδ.act ((z ≫ snd _ _) ≫ fst _ _) ((z ≫ snd _ _) ≫ snd _ _ ≫ fst _ _)
  rw [← act_tripleFst, ← act_tripleSnd, ← hz] at hδ'
  have hu' : (z ≫ T.act) ≫ tripleLine F ℓ g f E ≫ s.toFun =
      (u * (z ≫ v)⁻¹) ≫ lineUnitsInclusion k := by
    refine eq_of_mul_lineUnitsInclusion (z ≫ v) ?_
    have h₁ := s.lift_act_mul ((z ≫ fst _ _) ≫ tripleLine F ℓ g f E)
      ((z ≫ snd _ _) ≫ snd _ _ ≫ snd _ _)
    rw [← Category.assoc _ ℓ.act, ← act_tripleLine, ← hz] at h₁
    rw [← mul_comp_lineUnitsInclusion, inv_mul_cancel_right, ← hu]
    simp only [v, Category.assoc] at h₁ ⊢
    exact h₁
  have h₂ := congrArg coordinateOfMap (hh q hu' hδ')
  rw [coordinateOfMap_mul, coordinateOfMap_pow, mul_comp_lineUnitsInclusion, coordinateOfMap_mul,
    coordinateOfMap_firstRow hC hB] at h₂
  refine (congrArg coordinateOfMap (Category.assoc _ _ _).symm).trans (h₂.trans ?_)
  refine Eq.trans ?_ ((congrArg z.left.appTop ha).trans (map_sum _ _ _)).symm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h₃ := congrArg coordinateOfMap (hh r hu hδ)
  rw [coordinateOfMap_mul, coordinateOfMap_pow] at h₃
  have h₄ : z.left.appTop (coordinateOfMap (fst _ _ ≫ h r)) =
      coordinateOfMap ((z ≫ fst _ _) ≫ h r) :=
    congrArg coordinateOfMap (Category.assoc _ _ _).symm
  have h₅ : z.left.appTop (c r) = coordinateOfMap ((z ≫ v)⁻¹ ≫ lineUnitsInclusion k) ^ n *
      coordinateOfMap ((((z ≫ snd _ _) ≫ snd _ _ ≫ fst _ _)⁻¹ ≫ P.borelInclusion) ≫
        lineMonoidEquiv.symm (C 0 0)) *
          coordinateOfMap (((z ≫ snd _ _) ≫ fst _ _) ≫ lineMonoidEquiv.symm (C r q)) := by
    have hb : ((z ≫ snd _ _) ≫ snd _ _ ≫ fst _ _)⁻¹ = z ≫ b⁻¹ := by
      rw [GrpObj.comp_inv, Category.assoc]
    rw [hb, ← GrpObj.comp_inv]
    simp only [Category.assoc]
    exact (map_mul _ _ _).trans (congrArg (· * _) ((map_mul _ _ _).trans
      (congrArg (· * _) (map_pow _ _ _))))
  refine Eq.trans ?_ (map_mul _ _ _).symm
  rw [h₄, h₃, h₅]
  ring

/-- **The common zeros of a first row are stable** under the groups. -/
theorem SectionOfLine.HasDegree.act_preimage_commonZeros :
    (tripleFrames F ℓ g f E).act.left ⁻¹' commonZeros h =
      (fst (tripleFrames F ℓ g f E).tot _).left ⁻¹' commonZeros h := by
  let T := tripleFrames F ℓ g f E
  have key (t) (ht : (fst T.tot _).left t ∈ commonZeros h) : T.act.left t ∈ commonZeros h := by
    intro q hq
    obtain ⟨c, hc⟩ := hs.exists_act_comp_eq hC hB hh q
    have h₁ : t ∈ (T.act.left ⁻¹ᵁ T.tot.left.basicOpen (coordinateOfMap (h q))) := hq
    rw [Scheme.preimage_basicOpen_top, ← coordinateOfMap_comp, hc] at h₁
    refine notMem_basicOpen_sum (fun r hr => ht r ?_) h₁
    rw [coordinateOfMap_comp, ← Scheme.preimage_basicOpen_top] at hr
    exact hr
  let σ : T.tot ⊗ (hopfGroup k H ⊗ (P.borelGroup ⊗ lineUnits k)) ⟶ T.tot ⊗ _ :=
    lift T.act (snd _ _)⁻¹
  have h₁ : σ ≫ fst _ _ = T.act := lift_fst _ _
  have h₂ : σ ≫ T.act = fst _ _ := by
    have e : T.act = lift (fst _ _) (snd _ _) ≫ T.act := by rw [lift_fst_snd, Category.id_comp]
    refine (congrArg (fun a => lift a (snd _ _)⁻¹ ≫ T.act) e).trans ?_
    rw [← T.action.act_mul, mul_inv_cancel, T.action.act_one_point]
  refine Set.Subset.antisymm (fun t ht => ?_) key
  have h₃ := key (σ.left t) ((congrArg (fun a => a.left t ∈ commonZeros h) h₁).mpr ht)
  exact (congrArg (fun a => a.left t ∈ commonZeros h) h₂).mp h₃

end MainEquivalence

end
