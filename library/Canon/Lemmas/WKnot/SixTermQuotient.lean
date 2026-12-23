import Canon.WKnot.SixTerm
import Canon.Lemmas.WKnot.SixTerm
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Arrow diagrams modulo the 6T relation: maps out of the quotient

The quotient map onto `WKnot.SixTermQuotient n`, the 6T relation as an equation between
classes of diagrams, and the additive maps out of the quotient: a function on arrow diagrams
whose six-term sums vanish gives an additive map on `WKnot.SixTermQuotient n`.
-/

namespace WKnot.SixTermQuotient

open List

variable {n : ℕ} {M : Type*} [AddCommGroup M]

/-- The quotient map from formal integer combinations of diagrams with `n` arrows. -/
noncomputable def proj (n : ℕ) :
    ({D : ArrowDiagram // D.degree = n} →₀ ℤ) →+ SixTermQuotient n :=
  (Submodule.span ℤ (sixTermRelators n)).mkQ.toAddMonoidHom

/-- The quotient map sends the formal combination `k • D` of a single arrow diagram with `n` arrows
to `k` times the class of `D`. -/
theorem proj_single (D : {D : ArrowDiagram // D.degree = n}) (k : ℤ) :
    proj n (Finsupp.single D k) = k • of D := by
  have h : Finsupp.single D k = k • Finsupp.single D (1 : ℤ) := by simp
  rw [h, map_zsmul]
  rfl

/-- The quotient map from the formal integer combinations of arrow diagrams with `n` arrows onto
`WKnot.SixTermQuotient n` is surjective. -/
theorem proj_surjective : Function.Surjective (proj n) :=
  Submodule.mkQ_surjective _

/-- The quotient map sends every six-term relator to zero. -/
theorem proj_eq_zero_of_mem {r : {D : ArrowDiagram // D.degree = n} →₀ ℤ}
    (hr : r ∈ sixTermRelators n) : proj n r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hr)

/-- A property of the elements of `Ã n` holds for all of them if it holds for `0` and the
classes of the diagrams and is kept by sums and opposites. -/
theorem induction_on {P : SixTermQuotient n → Prop} (x : SixTermQuotient n) (zero : P 0)
    (of : ∀ D, P (of D)) (add : ∀ x y, P x → P y → P (x + y)) (neg : ∀ x, P x → P (-x)) :
    P x := by
  obtain ⟨f, rfl⟩ := proj_surjective x
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | single D k =>
    rw [proj_single]
    induction k using Int.induction_on with
    | zero => rw [zero_smul]; exact zero
    | succ k ih => rw [add_smul, one_smul]; exact add _ _ ih (of D)
    | pred k ih => rw [sub_smul, one_smul, sub_eq_add_neg]; exact add _ _ ih (neg _ (of D))

/-- Two additive maps on `Ã n` that agree on the classes of the diagrams are equal. -/
theorem hom_ext {φ ψ : SixTermQuotient n →+ M} (h : ∀ D, φ (of D) = ψ (of D)) : φ = ψ := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using induction_on with
  | zero => rw [map_zero, map_zero]
  | of D => exact h D
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | neg x hx => rw [map_neg, map_neg, hx]

/-- The class of an arrow diagram in `Ã n`, taken to be `0` when the diagram does not have
`n` arrows. -/
noncomputable def cls (n : ℕ) (D : ArrowDiagram) : SixTermQuotient n :=
  if h : D.degree = n then of ⟨D, h⟩ else 0

/-- For an arrow diagram `D` with `n` arrows, `cls n D` is the class of `D` in the quotient. -/
theorem cls_of_degree_eq {D : ArrowDiagram} (h : D.degree = n) : cls n D = of ⟨D, h⟩ :=
  dif_pos h

/-- For a diagram with `n` arrows, `cls n` of the underlying arrow diagram is the class of the
diagram. -/
@[simp]
theorem cls_coe (D : {D : ArrowDiagram // D.degree = n}) : cls n D.1 = of D :=
  cls_of_degree_eq D.2

/-- The quotient map sends the part with `n` arrows of the formal combination `k • D` of a single
arrow diagram to `k • cls n D`. -/
theorem proj_subtypeDomain_single (D : ArrowDiagram) (k : ℤ) :
    proj n ((Finsupp.single D k).subtypeDomain fun D => D.degree = n) = k • cls n D := by
  by_cases h : D.degree = n
  · have e : (Finsupp.single D k).subtypeDomain (fun D => D.degree = n) =
        Finsupp.single (⟨D, h⟩ : {D : ArrowDiagram // D.degree = n}) k := by
      ext ⟨D', h'⟩
      simp [Finsupp.subtypeDomain_apply, Finsupp.single_apply]
    rw [e, proj_single, cls_of_degree_eq h]
  · have e : (Finsupp.single D k).subtypeDomain (fun D => D.degree = n) = 0 := by
      ext ⟨D', h'⟩
      have hne : D ≠ D' := fun hD => h (hD ▸ h')
      simp [Finsupp.subtypeDomain_apply, hne]
    rw [e, map_zero, cls, dif_neg h, smul_zero]

/-- The quotient map sends the part with `n` arrows of a finite formal sum of terms `k • D` to the
sum of the elements `k • cls n D`. -/
theorem proj_subtypeDomain_sum (l : List (ℤ × ArrowDiagram)) :
    proj n (((l.map fun p => Finsupp.single p.2 p.1).sum).subtypeDomain
      fun D => D.degree = n) = (l.map fun p => p.1 • cls n p.2).sum := by
  have h := map_list_sum ((proj n).comp
    (Finsupp.subtypeDomainAddMonoidHom (p := fun D : ArrowDiagram => D.degree = n)))
    (l.map fun p => Finsupp.single p.2 p.1)
  rw [map_map] at h
  refine h.trans (congrArg _ (map_congr_left fun p _ => ?_))
  exact proj_subtypeDomain_single p.2 p.1

/-- An instance of the 6T relation holds in `Ã n`: the six diagrams of a triangle in a
diagram with `n + 1` arrows, with their signs, add up to zero. -/
theorem sum_sixTerms_cls {E : ArrowDiagram} {a b c : ℕ} (hE : E.degree = n + 1)
    (h : IsTriangle E.word a b c) :
    ((sixTerms E.word a b c).map fun p => p.1 • cls n p.2).sum = 0 := by
  rw [← proj_subtypeDomain_sum]
  exact proj_eq_zero_of_mem ⟨E, a, b, c, hE, h, rfl⟩

/-- A function on arrow diagrams, with values in an abelian group, whose six-term sums over
the triangles of the diagrams with `n + 1` arrows vanish gives an additive map on `Ã n`. -/
theorem exists_lift (g : ArrowDiagram → M)
    (hg : ∀ (E : ArrowDiagram) (a b c : ℕ), E.degree = n + 1 → IsTriangle E.word a b c →
      ((sixTerms E.word a b c).map fun p => p.1 • g p.2).sum = 0) :
    ∃ φ : SixTermQuotient n →+ M, ∀ D, φ (of D) = g D.1 := by
  have hle : Submodule.span ℤ (sixTermRelators n) ≤ LinearMap.ker
      (Finsupp.linearCombination ℤ fun D : {D : ArrowDiagram // D.degree = n} => g D.1) := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨E, a, b, c, hE, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_apply]
    have hs := Finsupp.sum_subtypeDomain_index (h := fun (D : ArrowDiagram) (k : ℤ) => k • g D)
      (fun D hD => degree_of_mem_support_sixTerms hE h hD)
    rw [hs, ← Finsupp.linearCombination_apply ℤ (v := g), map_list_sum, map_map, ← hg E a b c hE h]
    exact congrArg _ (map_congr_left fun p _ => Finsupp.linearCombination_single ℤ p.1 p.2)
  refine ⟨((Submodule.span ℤ (sixTermRelators n)).liftQ _ hle).toAddMonoidHom, fun D => ?_⟩
  change Finsupp.linearCombination ℤ _ (Finsupp.single D 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- The augmentation of `Ã n`: the additive map to `ℤ` that sends every diagram to `1`. -/
theorem exists_augmentation (n : ℕ) :
    ∃ ε : SixTermQuotient n →+ ℤ, ∀ D, ε (of D) = 1 :=
  exists_lift (fun _ => (1 : ℤ)) fun E a b c _ _ => by
    simp [sixTerms]

/-- If the classes of the diagrams `b i` generate `Ã n` through coordinates `g` that respect
the 6T relation and send the `b i` to the standard basis, then `Ã n` is free with basis the
classes of the `b i`. -/
theorem exists_addEquiv_of_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → {D : ArrowDiagram // D.degree = n}) (g : ArrowDiagram → ι → ℤ)
    (hg : ∀ (E : ArrowDiagram) (a b c : ℕ), E.degree = n + 1 → IsTriangle E.word a b c →
      ((sixTerms E.word a b c).map fun p => p.1 • g p.2).sum = 0)
    (hb : ∀ i, g (b i).1 = Pi.single i 1)
    (hD : ∀ D : {D : ArrowDiagram // D.degree = n}, of D = ∑ i, g D.1 i • of (b i)) :
    ∃ e : SixTermQuotient n ≃+ (ι → ℤ), ∀ i, e (of (b i)) = Pi.single i 1 := by
  obtain ⟨φ, hφ⟩ := exists_lift g hg
  let ψ : (ι → ℤ) →+ SixTermQuotient n :=
    { toFun := fun v => ∑ i, v i • of (b i)
      map_zero' := by simp
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib] }
  have h1 : ψ.comp φ = AddMonoidHom.id _ := hom_ext fun D => by
    change ∑ i, φ (of D) i • of (b i) = of D
    rw [hφ, ← hD]
  have h2 : ∀ v, φ (ψ v) = v := fun v => by
    change φ (∑ i, v i • of (b i)) = v
    rw [map_sum]
    funext j
    simp only [map_zsmul, hφ, hb, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact ⟨{ φ with
      invFun := ψ
      left_inv := fun x => DFunLike.congr_fun h1 x
      right_inv := h2 }, fun i => by
    change φ (of (b i)) = _
    rw [hφ, hb]⟩

end WKnot.SixTermQuotient
