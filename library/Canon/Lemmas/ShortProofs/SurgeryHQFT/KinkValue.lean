/-
The value of the kink presentation of the sphere for the lines of order three.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling
import Canon.Lemmas.ShortProofs.SurgeryHQFT.KinkPresentation
import Canon.Lemmas.ShortProofs.SurgeryInvariant.TernaryLines

/-!
# The value of the sphere presented by a kink

For the lines of order three with the rank `√3` the sphere of weight `n`, presented by the unknot
with framing `-1`, has the value `(D / Δ₋) ^ n D⁻¹`, as with the empty presentation.  The exponent
`n - σ(L)` of the formula and the handedness of the crossing in the evaluated diagram agree.

## Main results

* `FieldTheoryResults.SurgeryHQFT.KinkPresentation.value_eq_of_framing`: the anomaly free value of a
  presentation of the sphere by one component with framing `-1`.
* `FieldTheoryResults.SurgeryHQFT.KinkPresentation.exists_presentedValue_kink`: the value with anomaly.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open ReshetikhinTuraev (Component linkingMatrix)
open ShortProofs.SurgeryTernary

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.KinkPresentation

/-- A level without coupons has the same row above and below and is the identity. -/
theorem exists_layerHom_eq_eqToHom {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
    {ι : Type} (V : ι → C) {m : ℕ} [IsEmpty (Fin m)] (inputs outputs : Fin m → List (G × ι))
    (shift : Fin m → G) (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) :
    ∀ segs : List (Fin m ⊕ (G × ι)),
      ∃ h : layerTop inputs shift segs = layerBottom outputs shift segs,
        layerHom S V inputs outputs shift f segs = eqToHom (congrArg (rowObj S V) h)
  | [] => ⟨rfl, rfl⟩
  | .inl c :: _ => isEmptyElim c
  | .inr a :: r => by
    obtain ⟨h, hr⟩ := exists_layerHom_eq_eqToHom S V inputs outputs shift f r
    have key : ∀ (r₁ r₂ : List (G × ι)) (h' : r₁ = r₂),
        (rowAppendIso S V [a] r₁).hom ≫ (𝟙 _ ⊗ₘ eqToHom (congrArg (rowObj S V) h')) ≫
            (rowAppendIso S V [a] r₂).inv =
          eqToHom (congrArg (fun r => rowObj S V ([a] ++ r)) h') := by
      rintro r₁ _ rfl
      simp
    refine ⟨congrArg ([a] ++ ·) h, ?_⟩
    rw [layerHom, hr]
    exact key _ _ h

variable {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* Unit}

/-- For the lines of order three a presentation of the sphere by one component with the framing
`-1` has the value `D⁻² Δ₋`. -/
theorem value_eq_of_framing (Q : SurgeryPresentation (emptyFilling ternary φ))
    (hm : Q.components = 1) (c : Fin Q.components)
    (hfr : linkingMatrix Q.word (Component.mk Q.word (Q.componentSlot c))
      (Component.mk Q.word (Q.componentSlot c)) = -1)
    (N : Unit → ℕ) (R : ∀ a, Fin (N a) → Lines)
    (hR : ∀ a, ternary.grading.IsRepresentativeSimples ℂ a (R a)) :
    Q.value root N R (fun a => (hR a).mem) = root ^ (-2 : ℤ) * -(Complex.I * root) := by
  have hs : Subsingleton (Fin Q.components) := hm ▸ inferInstanceAs (Subsingleton (Fin 1))
  have : IsEmpty (Fin (emptyFilling ternary φ).graph.coupons) := inferInstanceAs (IsEmpty (Fin 0))
  let : Unique (Fin Q.components) := uniqueOfSubsingleton c
  obtain ⟨e, he⟩ := exists_equiv_lines (hR (Q.linkDegree c))
  have hcirc : ∀ i, Component.mk Q.word i = Component.mk Q.word (Q.componentSlot c) := fun i => by
    obtain ⟨a, -⟩ | ⟨c', h⟩ := Q.cover i
    · exact a.1.elim0
    · rw [Subsingleton.elim c' c] at h
      exact Quotient.sound h.symm
  have hcross : ∑ a, ∑ b, ReshetikhinTuraev.crossingAux Q.word 1 a b = -2 := by
    have h := ReshetikhinTuraev.two_mul_linkingMatrix Q.word
      (Component.mk Q.word (Q.componentSlot c)) (Component.mk Q.word (Q.componentSlot c))
    rw [hfr] at h
    refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_) h.symm
    rw [if_pos ⟨hcirc a, hcirc b⟩]
    rfl
  unfold SurgeryPresentation.value
  refine congrArg₂ (· * ·) (by rw [hm]; norm_num) ?_
  rw [← (neutralGaussSum_ternary (hR (Q.linkDegree c))).2]
  unfold DefectTQFT.neutralGaussSum
  refine Fintype.sum_equiv (Equiv.piUnique _) _ _ fun l => ?_
  refine congrArg₂ (· * ·) (Fintype.prod_unique _) ?_
  obtain ⟨hline, hdeg⟩ := he (l c)
  set y := e (l c)
  have hy : ∀ a, IsLine (Q.drawnColour N R l a) ∧
      ∀ p, ((Q.drawnColour N R l a).deg p).toAdd = y := fun a => by
    rcases a with a | c'
    · exact a.1.elim0
    · obtain rfl := Subsingleton.elim c' c
      exact ⟨hline, hdeg⟩
  obtain ⟨hrow, hlayer⟩ := exists_layerHom_eq_eqToHom ternary (Q.drawnColour N R l)
    (emptyFilling ternary φ).drawnInputs (emptyFilling ternary φ).drawnOutputs Q.shift
    (Q.drawnHom N R l) Q.segments
  set top := layerTop (emptyFilling ternary φ).drawnInputs Q.shift Q.segments
  let lab : Fin Q.slots → (emptyFilling ternary φ).graph.Arc ⊕ Fin Q.components := fun a =>
    (top[(a : ℕ)]'(Q.length_eq.symm ▸ a.2)).2
  have hlab : top = List.ofFn fun a => (((), lab ((1 : Equiv.Perm (Fin Q.slots)) a)) :
      Unit × ((emptyFilling ternary φ).graph.Arc ⊕ Fin Q.components)) :=
    List.ext_getElem (by rw [List.length_ofFn]; exact Q.length_eq) fun i h₁ h₂ => by
      simp [lab]
  have h0 := hasEntry_wordHom (Q.drawnColour N R l) (fun _ => y) hy
    (Sum.elim (emptyFilling ternary φ).colouring.degree Q.linkDegree)
    (fun a => match a with
      | .inl a => (emptyFilling ternary φ).colouring.colour_mem a
      | .inr c => (hR _).mem (l c))
    lab Q.word 1 _ (Q.row_eq.trans hlab)
  have hl := isLine_rowObj (Q.drawnColour N R l) (fun _ => y) hy
  unfold couponBraidTrace
  rw [hlayer, scalarTrace_of_hasEntry (hl _) (h0.comp (hl _) ((hasEntry_eqToHom (hl _) _).comp
    (hl _) (hasEntry_eqToHom (hl _) _))), cond_false, one_mul, mul_one]
  have hinv : (ternary.trivialBraiding (R _ (l c)) ((hR _).mem (l c)) (R _ (l c))).inv =
      (β_ (R _ (l c)) (R _ (l c))).inv := by
    rw [← cancel_epi (ternary.trivialBraiding (R _ (l c)) ((hR _).mem (l c)) (R _ (l c))).hom,
      Iso.hom_inv_id, trivialBraiding_eq, Iso.hom_inv_id]
  refine Eq.trans ?_ (congrArg (PivotalCategoryB.scalarTrace ℂ) hinv).symm
  rw [scalarTrace_of_hasEntry (hline.tensor hline) (hasEntry_braiding hline hline hdeg hdeg).2]
  congr 2
  rw [← Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _, ← Finset.mul_sum, hcross]
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id]
  linear_combination y * y * three_eq_zero

/-- **The signature is subtracted.**  The kink presents the sphere with signature `-1`, and for
the lines of order three with the rank `√3` the sphere of weight `n` still has the value
`(D / Δ₋) ^ n D⁻¹`, in any target and with any Lagrangian subspace of its empty boundary. -/
theorem exists_presentedValue_kink (φ : FundamentalGroup.Concat X x ≃* Unit) :
    ∃ Q : SurgeryPresentation (emptyFilling ternary φ),
      linkSignature Q = -1 ∧
        ∀ (n : ℤ) L (h : (toClosedSurface (emptyFilling ternary φ).surface).IsLagrangianB L)
          (N : Unit → ℕ) (R : ∀ a, Fin (N a) → Lines)
          (hR : ∀ a, ternary.grading.IsRepresentativeSimples ℂ a (R a)),
          ExtendedFilling.presentedValue (⟨emptyFilling ternary φ, L, h, n⟩ : ExtendedFilling _ _)
              Q root N R (fun a => (hR a).mem) =
            (root / neutralGaussSum ternary (R 1) (hR 1).mem false) ^ n * root⁻¹ := by
  obtain ⟨Q, -, hm, -, -, -, hfr⟩ := exists_presentation_kink ternary φ
  have hσ : linkSignature Q = -1 := by
    have : Subsingleton (Fin Q.components) := hm ▸ inferInstanceAs (Subsingleton (Fin 1))
    refine (Matrix.signature_map_intCast_of_subsingleton _ ⟨0, hm ▸ one_pos⟩).trans ?_
    simp [hfr]
  refine ⟨Q, hσ, fun n L h N R hR => ?_⟩
  have hv := value_eq_of_framing Q hm ⟨0, hm ▸ one_pos⟩ (hfr _) N R hR
  have hr := root_ne_zero
  rw [ExtendedFilling.presentedValue, hσ, hv, (neutralGaussSum_ternary (hR 1)).2, sub_neg_eq_add,
    zpow_add_one₀ (div_ne_zero hr (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hr)))]
  have hI := Complex.I_ne_zero
  field_simp

end FieldTheoryResults.SurgeryHQFT.KinkPresentation

end
