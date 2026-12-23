/-
The derivation of the fields of the image under a simple operator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.FieldLeibniz
import Canon.Lemmas.Manifold.Integral.InteriorStokes

/-!
# The derivation of the fields after a simple operator

On collapsed fields and the variables left alone the derivation gives, up to signs, the term on
the differentiated functional and the term of the differentiated coefficient: the differential of
the product drops out, by linearity in a field and by Stokes' theorem for the integral.  So the
image of a regular state has a regular derivative.

## Main results

* `QuantisationTheory.BVBFV.derivation_frontTerm`: the derivation of one term.
* `QuantisationTheory.BVBFV.isLogSum_derivation_seriesOperator`: the derivative of the
  image is regular.
-/

open Module Function
open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- A coefficient of a derivative is the derivative of the coefficient. -/
theorem coeff_derivation {W : GradedSpace.{0}} {s : ℤ} (L : GradedMap W W s)
    (G : List W.Point → LaurentSeries ℂ) (m : ℤ) (l : List W.Point) :
    (derivation L G l).coeff m = derivation L (fun k => (G k).coeff m) l := by
  induction l generalizing G with
  | nil => simp
  | cons x l ih =>
    rw [derivation_cons, derivation_cons, HahnSeries.coeff_add, coeff_koszulSign_mul, ih]
    refine congrArg (· + _) ?_
    induction L.apply x with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, HahnSeries.coeff_add, ih]

/-- The derivation of the fields sees lists of the same kinds only. -/
theorem derivation_fieldMap_congr (hA : IsClopen aPart) {R : Type} [CommRing R]
    {f g : List (compositeSpace n N ι ρ aPart deg).Point → R}
    (l : List (compositeSpace n N ι ρ aPart deg).Point)
    (h : ∀ m, (m.map fun x => CompositeIndex.block? x.1) =
      (l.map fun x => CompositeIndex.block? x.1) → f m = g m) :
    derivation (fieldMap ι ρ deg hA) f l = derivation (fieldMap ι ρ deg hA) g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [derivation_cons, derivation_cons, ih (f := insertion x f) (g := insertion x g)
      fun m hm => h (x :: m) (by simp [hm])]
    refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun y hy => h _ ?_))
    rcases x with ⟨r | ⟨s, I, q⟩, α⟩
    · exact absurd hy List.not_mem_nil
    · obtain rfl := List.mem_singleton.1 hy
      rfl

/-- Residual variables in front are passed. -/
theorem derivation_residual_front (hA : IsClopen aPart) {R : Type} [CommRing R]
    (r : List ((Bool × ι × ρ) × ℝ)) :
    ∀ (f : List (compositeSpace n N ι ρ aPart deg).Point → R)
      (l : List (compositeSpace n N ι ρ aPart deg).Point),
      derivation (fieldMap ι ρ deg hA) f (r.map residualVariable ++ l) =
        koszulSign R (-1) ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable)) *
          derivation (fieldMap ι ρ deg hA) (fun m => f (r.map residualVariable ++ m)) l := by
  induction r with
  | nil =>
    intro f l
    simp [GradedSpace.listDegree, koszulSign]
  | cons x r ih =>
    intro f l
    rw [List.map_cons, List.cons_append, derivation_cons, ih, listDegree_cons,
      koszulSign_add_right, mul_assoc]
    simp only [insertion, List.cons_append]
    exact add_eq_right.2 rfl

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N) {inA : Bool}
  {J : List ι} {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
  (r : List ((Bool × ι × ρ) × ℝ))

/-- The degree of the field that carries the product, zero for the empty word. -/
def insertedDegree (inA : Bool) (J : List ι) (γ : GradedForm n N)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) : ℤ :=
  if J = [] then 0
  else compositeDegree n inA J.length - ((γ.1 + (S.map fieldDegree).sum : ℕ) : ℤ)

variable (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
include hF

/-- The derivation of the value on a product, in the variables left alone. -/
theorem derivation_formValue (hA : IsClopen aPart) {γ : GradedForm n N}
    (hγ : γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1)
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ) :
    derivation (fieldMap ι ρ deg hA)
        (fun T' => formValue oN inA J F (r.map residualVariable ++ T') m (productForm γ S)) T =
      signParity ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable)) *
        (signParity (insertedDegree inA J γ S) *
            formValue oN inA J (derivation (fieldMap ι ρ deg hA) F)
              (r.map residualVariable ++ T) m (productForm γ S) -
          formValue oN inA J F (r.map residualVariable ++ T) m
            (derivativeForm (productForm γ S))) := by
  set D := fieldMap (n := n) ι ρ deg hA with hD
  set R := (compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable) with hR
  have hσ := fieldProduct_mem_sideForms (inA := inA) hγ S (γ.1 + (S.map fieldDegree).sum)
  have hdσ := derivativeForm_mem (inA := inA) (γ := productForm γ S) hA hσ
  have hsq : signParity R * signParity R = 1 := by
    rw [signParity_mul, signParity, Int.negOnePow_even _ ⟨R, rfl⟩]
    simp
  have hsign : koszulSign ℂ (-1) R = signParity R := by
    rw [koszulSign_eq_signParity]
    exact signParity_congr_even ⟨-R, by ring⟩
  by_cases hJ : J = []
  · have hI : Manifold.integral (𝓡 n) oN (derivativeForm (productForm γ S)).2 = 0 := by
      by_cases hq : (productForm γ S).1 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n))
      · exact Manifold.integral_extDeriv_eq_zero oN hq hσ.1
      · rw [Manifold.integral, dif_neg]
        exact hq
    have hres := derivation_residual_front hA r (fun k => (F k).coeff m) T
    rw [← coeff_derivation, ← hD, ← hR, hsign] at hres
    simp only [formValue, collapsedValue, dif_neg (not_not.2 hJ), HahnSeries.coeff_smul,
      smul_eq_mul, hI, Complex.ofReal_zero, zero_mul, sub_zero, insertedDegree, if_pos hJ]
    rw [show (fun T' => ((Manifold.integral (𝓡 n) oN (productForm γ S).2 : ℝ) : ℂ) *
        (F (r.map residualVariable ++ T')).coeff m) =
      ((Manifold.integral (𝓡 n) oN (productForm γ S).2 : ℝ) : ℂ) •
        fun T' => (F (r.map residualVariable ++ T')).coeff m from rfl, derivation_smul,
      Pi.smul_apply, smul_eq_mul, hres]
    simp only [signParity, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul]
    rw [show ((R.negOnePow : ℤ) : ℂ) = signParity R from rfl]
    linear_combination -(((Manifold.integral (𝓡 n) oN (productForm γ S).2 : ℝ) : ℂ) *
      derivation D (fun T' => (F (r.map residualVariable ++ T')).coeff m) T) * hsq
  · set z : (compositeSpace n N ι ρ aPart deg).Point :=
      ⟨Sum.inr (inA, ⟨J, hJ⟩, γ.1 + (S.map fieldDegree).sum),
        (⟨_, hσ⟩ : sideForms n N (bif inA then aPart else aPartᶜ) _)⟩ with hz
    set z' : (compositeSpace n N ι ρ aPart deg).Point :=
      ⟨Sum.inr (inA, ⟨J, hJ⟩, γ.1 + (S.map fieldDegree).sum + 1),
        (⟨_, hdσ⟩ : sideForms n N (bif inA then aPart else aPartᶜ) _)⟩ with hz'
    set p : ℤ := compositeDegree n inA J.length - ((γ.1 + (S.map fieldDegree).sum : ℕ) : ℤ)
      with hp
    have hval : ∀ (G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) rest,
        formValue oN inA J G rest m (productForm γ S) = (G (z :: rest)).coeff m := by
      intro G rest
      simp only [formValue, collapsedValue, dif_pos hJ]
      erw [dif_pos hσ]
      rfl
    have hval' : formValue oN inA J F (r.map residualVariable ++ T) m
        (derivativeForm (productForm γ S)) = (F (z' :: (r.map residualVariable ++ T))).coeff m := by
      simp only [formValue, collapsedValue, dif_pos hJ]
      erw [dif_pos hdσ]
      rfl
    have hclosed : IsClosed (bif inA then aPart else aPartᶜ) := by
      cases inA
      exacts [hA.compl.isClosed, hA.isClosed]
    have hu : ∀ rest, (((D.apply z).map fun y => (F (y :: rest)).coeff m).sum) =
        signParity p * (F (z' :: rest)).coeff m := by
      intro rest
      have hsub : signedDerivative (bif inA then aPart else aPartᶜ) p
            (γ.1 + (S.map fieldDegree).sum) ⟨_, hσ⟩ =
          signValue p.negOnePow • (⟨_, hdσ⟩ :
            sideForms n N (bif inA then aPart else aPartᶜ) _) :=
        Subtype.ext (funext fun y => signedDerivative_apply hclosed _ _ y)
      show ([(⟨Sum.inr (inA, ⟨J, hJ⟩, γ.1 + (S.map fieldDegree).sum + 1),
        signedDerivative (bif inA then aPart else aPartᶜ) p
          (γ.1 + (S.map fieldDegree).sum) ⟨_, hσ⟩⟩ :
            (compositeSpace n N ι ρ aPart deg).Point)].map fun y => (F (y :: rest)).coeff m).sum = _
      rw [hsub, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h := congrArg (fun x : LaurentSeries ℂ => x.coeff m)
        (hF.2.1 [] rest (Sum.inr (inA, ⟨J, hJ⟩, γ.1 + (S.map fieldDegree).sum + 1))
          (signValue p.negOnePow) ⟨_, hdσ⟩)
      simp only [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at h
      refine h.trans ?_
      rw [hz']
      simp [signParity, signValue]
      rfl
    have hDF := coeff_derivation D F m (z :: (r.map residualVariable ++ T))
    rw [derivation_cons D (fun k => (F k).coeff m), hu,
      derivation_residual_front hA r (insertion z fun k => (F k).coeff m)] at hDF
    rw [show (compositeSpace n N ι ρ aPart deg).degree z.1 = p from rfl, koszulSign_eq_signParity,
      ← hR, hsign, signParity_congr_even (a := -1 * p) (b := p) ⟨-p, by ring⟩] at hDF
    simp only [hval, hval', insertedDegree, if_neg hJ, ← hp]
    have hsp : signParity p * signParity p = 1 := by
      rw [signParity_mul, signParity, Int.negOnePow_even _ ⟨p, rfl⟩]
      simp
    simp only [insertion] at hDF
    rw [hDF]
    linear_combination
      (-(signParity p * signParity p) * derivation D
          (fun T' => (F (z :: (r.map residualVariable ++ T'))).coeff m) T) * hsq -
        derivation D (fun T' => (F (z :: (r.map residualVariable ++ T'))).coeff m) T * hsp -
        (signParity R * (F (z' :: (r.map residualVariable ++ T))).coeff m) * hsp

/-- **The derivation of one term**: the term on the differentiated functional and the term of the
differentiated coefficient. -/
theorem derivation_frontTerm (hA : IsClopen aPart) {γ : GradedForm n N}
    (hγ : γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1)
    {S : List (compositeSpace n N ι ρ aPart deg).Point} (hS : OnPart inA S)
    (T : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ) :
    derivation (fieldMap ι ρ deg hA) (fun S' => frontTerm oN inA J γ F r S' T m) S +
        koszulSign ℂ (-1) ((compositeSpace n N ι ρ aPart deg).listDegree S) *
          derivation (fieldMap ι ρ deg hA) (fun T' => frontTerm oN inA J γ F r S T' m) T =
      signParity ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable)) *
        (signParity ((compositeSpace n N ι ρ aPart deg).listDegree S + insertedDegree inA J γ S) *
            frontTerm oN inA J γ (derivation (fieldMap ι ρ deg hA) F) r S T m -
          frontTerm oN inA J (derivativeForm γ) F r S T m) := by
  rw [derivation_frontTerm_left oN r hF hA T m S γ hS hγ,
    frontTerm_eq_formValue oN r (F := derivation (fieldMap ι ρ deg hA) F) γ S T m]
  simp only [frontTerm_eq_formValue oN r (F := F) γ]
  rw [show (fun T' => signParity _ *
      formValue oN inA J F (r.map residualVariable ++ T') m (productForm γ S)) =
    signParity _ • fun T' => formValue oN inA J F (r.map residualVariable ++ T') m
      (productForm γ S) from rfl, derivation_smul, Pi.smul_apply, smul_eq_mul,
    derivation_formValue oN r hF hA hγ, koszulSign_eq_signParity,
    signParity_congr_even (a := -1 * (compositeSpace n N ι ρ aPart deg).listDegree S)
      (b := (compositeSpace n N ι ρ aPart deg).listDegree S)
      ⟨-(compositeSpace n N ι ρ aPart deg).listDegree S, by ring⟩]
  simp only [← signParity_mul]
  ring

omit hF in
/-- For the empty word only products of top degree count. -/
theorem frontTerm_eq_zero_of_degree_ne (γ : GradedForm n N)
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ) (hJ : J = [])
    (h : γ.1 + (S.map fieldDegree).sum ≠ n) : frontTerm oN inA J γ F r S T m = 0 := by
  rw [frontTerm, collapsedTerm, collapsedValue, dif_neg (not_not.2 hJ), Manifold.integral,
    dif_neg fun e => h (e.trans finrank_euclideanSpace_fin)]
  simp

omit hF in
/-- **One word and power differentiated give a regular functional of fields.** -/
theorem isLogSum_derivation_simpleFrontTerm (hn : 1 ≤ n) (hA : IsClopen aPart)
    {L : OperatorCoefficients n N ι} (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hreg : ∀ (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN c (orderCoefficient F r c e) ∧
        IsLogSum oN c (orderCoefficient (fieldDerivation F) r c e))
    (e : ℤ) (inA : Bool) (Je : List ι × ℤ) {k : ℕ} (c : Fin k → WordKind ι) (T : Fin k → Bool) :
    IsLogSum oN c fun q β =>
      ((((crossExponent (splitBlocks T)
          (fun x => compositeDegree n (c (splitBlocks T (Sum.inl x))).1
            (c (splitBlocks T (Sum.inl x))).2.1.length - (q (splitBlocks T (Sum.inl x)) : ℤ))
          fun y => compositeDegree n (c (splitBlocks T (Sum.inr y))).1
            (c (splitBlocks T (Sum.inr y))).2.1.length -
              (q (splitBlocks T (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        (derivation (fieldMap ι ρ deg hA) (fun S' => simpleFrontTerm oN L F e r inA Je S'
            (collapsedFields (fun y => c (splitBlocks T (Sum.inr y)))
              (fun y => q (splitBlocks T (Sum.inr y))) fun y => β (splitBlocks T (Sum.inr y))))
            (collapsedFields (fun x => c (splitBlocks T (Sum.inl x)))
              (fun x => q (splitBlocks T (Sum.inl x))) fun x => β (splitBlocks T (Sum.inl x))) +
          koszulSign ℂ (-1) ((compositeSpace n N ι ρ aPart deg).listDegree
              (collapsedFields (fun x => c (splitBlocks T (Sum.inl x)))
                (fun x => q (splitBlocks T (Sum.inl x))) fun x => β (splitBlocks T (Sum.inl x)))) *
            derivation (fieldMap ι ρ deg hA) (simpleFrontTerm oN L F e r inA Je
              (collapsedFields (fun x => c (splitBlocks T (Sum.inl x)))
                (fun x => q (splitBlocks T (Sum.inl x))) fun x => β (splitBlocks T (Sum.inl x))))
              (collapsedFields (fun y => c (splitBlocks T (Sum.inr y)))
                (fun y => q (splitBlocks T (Sum.inr y)))
                fun y => β (splitBlocks T (Sum.inr y)))) := by
  set Is := List.ofFn fun x => (c (splitBlocks T (Sum.inl x))).2.1 with hIs
  set D := fieldMap (n := n) ι ρ deg hA with hD
  have hblock : ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a)))
      (S' : List (compositeSpace n N ι ρ aPart deg).Point),
      (S'.map fun x => CompositeIndex.block? x.1) =
        ((collapsedFields (ρ := ρ) (deg := deg) (fun x => c (splitBlocks T (Sum.inl x)))
          (fun x => q (splitBlocks T (Sum.inl x)))
          fun x => β (splitBlocks T (Sum.inl x))).map fun x => CompositeIndex.block? x.1) →
      (OnPart inA S' ↔ ∀ x, (c (splitBlocks T (Sum.inl x))).1 = inA) ∧ S'.map fieldWord = Is := by
    intro q β S' h
    have hw : ∀ l : List (compositeSpace n N ι ρ aPart deg).Point,
        l.map fieldWord = (l.map fun x => CompositeIndex.block? x.1).map fun o =>
          (o.getD (true, [])).2 := fun l => by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => (getD_block_snd true x).symm
    have hon : ∀ l : List (compositeSpace n N ι ρ aPart deg).Point,
        OnPart inA l ↔ ∀ o ∈ l.map (fun x => CompositeIndex.block? x.1),
          ∃ I, o = some (inA, I) := fun l => by
      simp only [OnPart, List.mem_map]
      exact ⟨fun h _ ⟨x, hx, hxo⟩ => hxo ▸ h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hon, h, ← hon, onPart_collapsedFields_iff]
    · rw [hw, h, ← hw, map_fieldWord_collapsedFields]
  by_cases hside : ∀ x, (c (splitBlocks T (Sum.inl x))).1 = inA
  swap
  · have h0 : ∀ S' T', ¬OnPart inA S' → simpleFrontTerm oN L F e r inA Je S' T' = 0 :=
      fun S' T' h => if_neg h
    convert isLogSum_zero oN c using 1
    funext q β
    rw [derivation_fieldMap_congr hA _ (g := 0) fun S' h =>
          h0 S' _ fun h' => hside ((hblock q β S' h).1.1 h'),
      derivation_fieldMap_congr hA _ (f := simpleFrontTerm oN L F e r inA Je _) (g := 0) fun T' _ =>
          h0 _ T' fun h' => hside ((onPart_collapsedFields_iff _ _ _ _).1 h'),
      derivation_zero_functional]
    simp
  set R := (compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable) with hR
  set sumD : ℤ := ∑ x, compositeDegree n (c (splitBlocks T (Sum.inl x))).1
    (c (splitBlocks T (Sum.inl x))).2.1.length with hsumD
  let γ : Bool → GradedForm n N := fun b => coefficientForm L inA Je.1 Is Je.2 b
  let C : ℤ := sumD + (if Je.1 = [] then (n : ℤ) else compositeDegree n inA Je.1.length) +
    coefficientDegree n ι inA Je.1 Is
  have hDF : derivation D F ∈
      formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ) := derivation_mem D hF
  have hregD : ∀ (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN c (orderCoefficient (derivation D F) r c e) := fun k c e => by
    rw [hD, ← fieldDerivation_eq_derivation_fieldMap hA]
    exact (hreg k c e).2
  have hone := fun b => ((isLogSum_frontTerm oN (splitBlocks T)
        (strictMono_splitBlocks_inl T) (strictMono_splitBlocks_inr T) c r hn (J := Je.1)
        (coefficientForm_mem hL inA Je.1 Is Je.2 b) hDF hregD (e - Je.2)).const_mul
          (signParity R * signParity C)).add
      ((isLogSum_frontTerm oN (splitBlocks T)
        (strictMono_splitBlocks_inl T) (strictMono_splitBlocks_inr T) c r hn (J := Je.1)
        (γ := derivativeForm (γ b))
        (derivativeForm_mem hA (coefficientForm_mem hL inA Je.1 Is Je.2 b)) hF
        (fun k c e => (hreg k c e).1) (e - Je.2)).const_mul (-signParity R))
  convert (hone true).add ((hone false).const_mul Complex.I) using 1
  funext q β
  set S := collapsedFields (ρ := ρ) (deg := deg) (fun x => c (splitBlocks T (Sum.inl x)))
    (fun x => q (splitBlocks T (Sum.inl x))) fun x => β (splitBlocks T (Sum.inl x)) with hS
  set T₀ := collapsedFields (ρ := ρ) (deg := deg) (fun y => c (splitBlocks T (Sum.inr y)))
    (fun y => q (splitBlocks T (Sum.inr y))) fun y => β (splitBlocks T (Sum.inr y)) with hT₀
  have hon : OnPart inA S := (onPart_collapsedFields_iff _ _ _ _).2 hside
  have hconst : ∀ b, signParity ((compositeSpace n N ι ρ aPart deg).listDegree S +
        insertedDegree inA Je.1 (γ b) S) *
      frontTerm oN inA Je.1 (γ b) (derivation D F) r S T₀ (e - Je.2) =
        signParity C * frontTerm oN inA Je.1 (γ b) (derivation D F) r S T₀ (e - Je.2) := by
    intro b
    have hP : (compositeSpace n N ι ρ aPart deg).listDegree S =
        sumD - ((S.map fieldDegree).sum : ℤ) := by
      rw [hS, GradedSpace.listDegree, List.map_ofFn, List.sum_ofFn, List.map_ofFn, List.sum_ofFn,
        hsumD, Nat.cast_sum, ← Finset.sum_sub_distrib]
      rfl
    by_cases hJ : Je.1 = []
    · by_cases hdeg : (γ b).1 + (S.map fieldDegree).sum = n
      · refine congrArg (· * _) (signParity_congr_even ?_)
        have hn' : (n : ℤ) = ((γ b).1 : ℤ) + ((S.map fieldDegree).sum : ℤ) := by
          exact_mod_cast hdeg.symm
        simp only [insertedDegree, if_pos hJ, C, hP, hn']
        exact ⟨-((γ b).1 : ℤ) - ((S.map fieldDegree).sum : ℤ), by
          simp only [γ, coefficientForm]; ring⟩
      · rw [frontTerm_eq_zero_of_degree_ne oN r (γ b) S T₀ _ hJ hdeg, mul_zero, mul_zero]
    · refine congrArg (· * _) (signParity_congr_even ?_)
      simp only [insertedDegree, if_neg hJ, C, hP, γ, coefficientForm]
      exact ⟨-(coefficientDegree n ι inA Je.1 Is : ℤ) - ((S.map fieldDegree).sum : ℤ), by
        push_cast; ring⟩
  rw [derivation_fieldMap_congr hA S (g := (fun S' => frontTerm oN inA Je.1 (γ true) F r S' T₀
        (e - Je.2)) + Complex.I • fun S' => frontTerm oN inA Je.1 (γ false) F r S' T₀ (e - Je.2))
      fun S' h => by
        obtain ⟨h1, h2⟩ := hblock q β S' h
        rw [simpleFrontTerm, if_pos (h1.2 hside), h2]
        rfl,
    derivation_fieldMap_congr hA T₀ (g := (fun T' => frontTerm oN inA Je.1 (γ true) F r S T'
        (e - Je.2)) + Complex.I • fun T' => frontTerm oN inA Je.1 (γ false) F r S T' (e - Je.2))
      fun T' _ => by
        rw [simpleFrontTerm, if_pos hon, hS, map_fieldWord_collapsedFields]
        rfl,
    derivation_add, derivation_add, derivation_smul, derivation_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hD]
  have hb : ∀ b, derivation D (fun S' => frontTerm oN inA Je.1 (γ b) F r S' T₀ (e - Je.2)) S +
      koszulSign ℂ (-1) ((compositeSpace n N ι ρ aPart deg).listDegree S) *
        derivation D (fun T' => frontTerm oN inA Je.1 (γ b) F r S T' (e - Je.2)) T₀ =
      signParity R * (signParity C * frontTerm oN inA Je.1 (γ b) (derivation D F) r S T₀
        (e - Je.2) - frontTerm oN inA Je.1 (derivativeForm (γ b)) F r S T₀ (e - Je.2)) :=
    fun b => (derivation_frontTerm oN r hF hA (coefficientForm_mem hL inA Je.1 Is Je.2 b) hon
      T₀ (e - Je.2)).trans (by rw [← hR, ← hconst b])
  linear_combination
    ((((crossExponent (splitBlocks T)
        (fun x => compositeDegree n (c (splitBlocks T (Sum.inl x))).1
          (c (splitBlocks T (Sum.inl x))).2.1.length - (q (splitBlocks T (Sum.inl x)) : ℤ))
        fun y => compositeDegree n (c (splitBlocks T (Sum.inr y))).1
          (c (splitBlocks T (Sum.inr y))).2.1.length -
            (q (splitBlocks T (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) * hb true +
    ((((crossExponent (splitBlocks T)
        (fun x => compositeDegree n (c (splitBlocks T (Sum.inl x))).1
          (c (splitBlocks T (Sum.inl x))).2.1.length - (q (splitBlocks T (Sum.inl x)) : ℤ))
        fun y => compositeDegree n (c (splitBlocks T (Sum.inr y))).1
          (c (splitBlocks T (Sum.inr y))).2.1.length -
            (q (splitBlocks T (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) * Complex.I * hb false

omit hF in
/-- **The derivative of the image of a regular state is regular**, order by order. -/
theorem isLogSum_derivation_seriesOperator (hn : 1 ≤ n) (hA : IsClopen aPart)
    {L : OperatorCoefficients n N ι} (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c₀ : ℤ} (hc : VanishesBelow F c₀)
    (hreg : ∀ (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN c (orderCoefficient F r c e) ∧
        IsLogSum oN c (orderCoefficient (fieldDerivation F) r c e))
    (e : ℤ) {k : ℕ} (c : Fin k → WordKind ι) :
    IsLogSum oN c fun q β =>
      derivation (fieldMap ι ρ deg hA) (fun l => seriesOperator oN L F l e)
        (variableList r (fun a => (c a).inDegree (q a)) β) := by
  obtain ⟨s, hs⟩ := exists_finset_seriesOperator_front oN hL hF hc e r
    (List.ofFn fun a => (c a).2.1) (∑ a, ((c a).2.1.length : ℤ))
  convert (isLogSum_finsetSum (Finset.univ : Finset (Fin k → Bool))
    (fun T _ => isLogSum_finsetSum (Finset.univ : Finset Bool) fun inA _ =>
      isLogSum_finsetSum s fun Je _ =>
        isLogSum_derivation_simpleFrontTerm oN r hn hA hL hF hreg e inA Je c T)).const_mul
          (koszulSign ℂ (-1)
            ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable))) using 1
  funext q β
  show derivation _ _ (r.map residualVariable ++ collapsedFields c q β) = _
  rw [derivation_residual_front hA r]
  refine congrArg (_ * ·) ?_
  have hkinds : ∀ m : List (compositeSpace n N ι ρ aPart deg).Point,
      (m.map fun x => CompositeIndex.block? x.1) =
        ((collapsedFields (ρ := ρ) (deg := deg) c q β).map fun x => CompositeIndex.block? x.1) →
      m.map fieldWord = (List.ofFn fun a => (c a).2.1) ∧
        listWeight m ≤ ∑ a, ((c a).2.1.length : ℤ) := by
    intro m hm
    have hw : ∀ l : List (compositeSpace n N ι ρ aPart deg).Point,
        l.map fieldWord = (l.map fun x => CompositeIndex.block? x.1).map fun o =>
          (o.getD (true, [])).2 := fun l => by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => (getD_block_snd true x).symm
    have hwt : ∀ l : List (compositeSpace n N ι ρ aPart deg).Point,
        listWeight l = ((l.map fun x => CompositeIndex.block? x.1).map fun o =>
          o.elim (1 : ℤ) fun p => (p.2.length : ℤ)).sum := fun l => by
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      rcases x with ⟨e | e, α⟩ <;> rfl
    refine ⟨by rw [hw, hm, ← hw, map_fieldWord_collapsedFields], ?_⟩
    rw [hwt, hm, ← hwt]
    simp [listWeight, List.sum_ofFn, Function.comp_def]
  rw [derivation_fieldMap_congr hA _ fun m hm => hs m (hkinds m hm).1 (hkinds m hm).2,
    derivation_splitSum, splitSum_ofFn]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [divisionExponent_eq_crossExponent, map_collapsedFields_get, map_collapsedFields_get,
    derivation_finset_sum, derivation_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun inA _ => ?_
  rw [derivation_finset_sum, derivation_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  rfl

end QuantisationTheory.BVBFV
