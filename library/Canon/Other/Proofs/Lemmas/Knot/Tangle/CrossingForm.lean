import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedConnected
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PartialCodeJoins

/-!
# The linking form of a sliced diagram

For a closed sliced diagram labelled by the components of its link the quadratic form of the
linking matrix is read from the slices: each crossing adds the product of the two labels'
coordinates, signed by its writhe. A crossing of two bundles adds the product of their fluxes.

## Main results

* `Canon.SlicedTangle.wordForm_braidWord`: the form of a crossing of two bundles.
* `Canon.SlicedTangle.IsComponentLabelled.sigma_eq`: the inertia indices of a framed link so drawn
  are those of the form.
* `Canon.SlicedTangle.IsComponentLabelled.sigmaPos_eq_sigmaNeg`: if some linear involution
  changes the sign of the form, a framed link so drawn has signature zero.
-/

noncomputable section

namespace Canon.SlicedTangle

universe u

variable {κ : Type u}

/-- The signed sum of the coordinates of the labels along a line, upward ends positive. -/
def flux (z : κ → ℝ) (s : List (TangleEnd κ)) : ℝ :=
  (s.map fun a => (if a.2 then 1 else -1) * z a.1).sum

@[simp]
theorem flux_nil (z : κ → ℝ) : flux z ([] : List (TangleEnd κ)) = 0 := rfl

@[simp]
theorem flux_cons (z : κ → ℝ) (a : TangleEnd κ) (s : List (TangleEnd κ)) :
    flux z (a :: s) = (if a.2 then 1 else -1) * z a.1 + flux z s := by
  simp [flux]

@[simp]
theorem flux_append (z : κ → ℝ) (s t : List (TangleEnd κ)) :
    flux z (s ++ t) = flux z s + flux z t := by
  simp [flux]

/-- The summand of a slice in the quadratic form of the linking matrix. -/
def Slice.crossingForm (z : κ → ℝ) (x : Slice κ (NoCoupon κ)) : ℝ :=
  match x.gen with
  | .crossing a b o => (if o then 1 else -1) * flux z [a] * flux z [b]
  | _ => 0

/-- The quadratic form of the crossings of a word. -/
def wordForm (z : κ → ℝ) (w : List (Slice κ (NoCoupon κ))) : ℝ :=
  (w.map (Slice.crossingForm z)).sum

@[simp]
theorem wordForm_nil (z : κ → ℝ) : wordForm z ([] : List (Slice κ (NoCoupon κ))) = 0 := rfl

@[simp]
theorem wordForm_cons (z : κ → ℝ) (x : Slice κ (NoCoupon κ)) (w : List (Slice κ (NoCoupon κ))) :
    wordForm z (x :: w) = x.crossingForm z + wordForm z w := by
  simp [wordForm]

@[simp]
theorem wordForm_append (z : κ → ℝ) (w w' : List (Slice κ (NoCoupon κ))) :
    wordForm z (w ++ w') = wordForm z w + wordForm z w' := by
  simp [wordForm]

/-- Strands beside a word do not count. -/
@[simp]
theorem wordForm_map_whisker (z : κ → ℝ) (l r : List (TangleEnd κ))
    (w : List (Slice κ (NoCoupon κ))) :
    wordForm z (w.map (Slice.whisker · l r)) = wordForm z w := by
  simp only [wordForm, List.map_map]
  rfl

theorem wordForm_passRight (z : κ → ℝ) (a : TangleEnd κ) (o : Bool) :
    ∀ t : List (TangleEnd κ),
      wordForm z (passRight a o t) = (if o then 1 else -1) * flux z [a] * flux z t
  | [] => by simp [passRight]
  | b :: t => by
    rw [passRight, wordForm_cons, wordForm_map_whisker, wordForm_passRight z a o t]
    simp only [Slice.crossingForm, flux_cons, flux_nil]
    ring

/-- The form of a crossing of two bundles is the signed product of their fluxes. -/
theorem wordForm_braidWord (z : κ → ℝ) (o : Bool) : ∀ s t : List (TangleEnd κ),
    wordForm z (braidWord o s t) = (if o then 1 else -1) * flux z s * flux z t
  | [], t => by simp [braidWord]
  | a :: s, t => by
    rw [braidWord, wordForm_append, wordForm_map_whisker, wordForm_map_whisker,
      wordForm_braidWord z o s t, wordForm_passRight]
    simp only [flux_cons, flux_nil]
    ring

theorem PartialCode.signs_addSlice {s : List (TangleEnd κ)} (x : Slice κ (NoCoupon κ))
    (p : PartialCode s x.src) :
    (addSlice x p).signs = p.signs ++ [x].filterMap (fun y : Slice κ (NoCoupon κ) =>
      match y.gen with
      | .crossing a b o => some (crossingIsPositive a b o)
      | _ => none) := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | crossing a b o => exact signs_addCrossing l r a b o p
  | cup a => exact (signs_addCup l r a p).1.trans (List.append_nil _).symm
  | cap a => exact (signs_addCap l r a p).trans (List.append_nil _).symm

/-- The summand of a crossing, from its sign and its labels. -/
theorem sum_signs_zip {s : List (TangleEnd κ)} (z : κ → ℝ) :
    ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
      (p : PartialCode s t), ∃ σ : List Bool, (PartialCode.addWord w h p).signs = p.signs ++ σ ∧
        σ.length = (w.filterMap Slice.crossingLabels).length ∧
        wordForm z w = ((σ.zip (w.filterMap Slice.crossingLabels)).map
          fun q => (if q.1 then 1 else -1) * z q.2.1 * z q.2.2).sum
  | t, u, [], h, p => by
    cases h
    exact ⟨[], (List.append_nil _).symm, rfl, rfl⟩
  | t, u, x :: w, h, p => by
    obtain ⟨h₁, h₂⟩ := h
    subst h₁
    obtain ⟨σ, hσ, hlen, hsum⟩ := sum_signs_zip z w h₂ (PartialCode.addSlice x p)
    rw [PartialCode.signs_addSlice, List.append_assoc] at hσ
    refine ⟨_, hσ, ?_⟩
    obtain ⟨l, g, r⟩ := x
    cases g with
    | coupon box => exact nomatch box
    | cup a | cap a => simpa [List.filterMap_cons, Slice.crossingLabels, Slice.crossingForm, hlen] using hsum
    | crossing a b o =>
      obtain ⟨a, da⟩ := a
      obtain ⟨b, db⟩ := b
      refine ⟨by simp [Slice.crossingLabels, hlen], ?_⟩
      simp only [wordForm_cons, hsum, List.filterMap_cons, List.filterMap_nil,
        Slice.crossingLabels, List.singleton_append, List.zip_cons_cons, List.map_cons,
        List.sum_cons, Slice.crossingForm, flux_cons, flux_nil, add_zero]
      congr 1
      cases da <;> cases db <;> cases o <;> simp [crossingIsPositive] <;> ring

theorem linkDiagram_signs (d : SlicedTangle κ (NoCoupon κ) [] []) :
    List.ofFn d.linkDiagram.isPositive =
      ((PartialCode.initial ([] : List (TangleEnd κ))).addWord d.slices d.isPath).signs := by
  unfold linkDiagram code
  rfl

/-- The form of the slices, as a sum over the crossings of the diagram. -/
theorem wordForm_eq_sum (d : SlicedTangle κ (NoCoupon κ) [] []) (z : κ → ℝ)
    (lab : Fin d.linkDiagram.numCrossings → κ × κ)
    (hlab : ∀ c, d.crossingLabels[c.1]? = some (lab c)) :
    wordForm z d.slices = ∑ c, (d.linkDiagram.sign c : ℝ) * z (lab c).1 * z (lab c).2 := by
  obtain ⟨σ, hσ, hlen, hsum⟩ := sum_signs_zip z d.slices d.isPath (PartialCode.initial [])
  rw [← linkDiagram_signs] at hσ
  have h0 : (PartialCode.initial ([] : List (TangleEnd κ))).signs = [] := rfl
  rw [h0, List.nil_append] at hσ
  have hl : d.slices.filterMap Slice.crossingLabels = List.ofFn lab := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < d.linkDiagram.numCrossings
    · rw [show (d.slices.filterMap Slice.crossingLabels)[i]? = _ from hlab ⟨i, hi⟩]
      simp [hi]
    · have := d.length_crossingLabels
      rw [crossingLabels] at this
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [hsum, ← hσ, hl, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [LinkDiagram.sign]

/-- The form of a word is a quadratic form in the coordinates of the labels. -/
theorem exists_quadraticForm_wordForm : ∀ w : List (Slice κ (NoCoupon κ)),
    ∃ Q : QuadraticForm ℝ (κ → ℝ), ∀ z, Q z = wordForm z w
  | [] => ⟨0, fun z => by simp⟩
  | x :: w => by
    obtain ⟨Q, hQ⟩ := exists_quadraticForm_wordForm w
    obtain ⟨l, g, r⟩ := x
    cases g with
    | coupon box => exact nomatch box
    | cup a | cap a => exact ⟨Q, fun z => by simp [hQ, Slice.crossingForm]⟩
    | crossing a b o =>
      exact ⟨((if o then 1 else -1) * (if a.2 then 1 else -1) * (if b.2 then 1 else -1) : ℝ) •
          QuadraticMap.linMulLin (LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a.1)
            (LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) b.1) + Q,
        fun z => by
          obtain ⟨a, _ | _⟩ := a <;> obtain ⟨b, _ | _⟩ := b <;> cases o <;>
            simp [hQ, Slice.crossingForm]⟩

section Signature

variable {m : ℕ} {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}

/-- The inertia indices of a framed link drawn by a diagram labelled by its components are those
of the form of the slices. -/
theorem IsComponentLabelled.sigma_eq (h : d.IsComponentLabelled)
    {L : SpatialFramedLink} (hL : d.linkDiagram.RepresentsFramed L)
    (Q : QuadraticForm ℝ (Fin m → ℝ)) (hQ : ∀ z, Q z = wordForm z d.slices) :
    L.sigmaPos = sigPos Q ∧ L.sigmaNeg = sigNeg Q := by
  classical
  set D := d.linkDiagram with hD
  obtain ⟨i, hlab, hocc, -⟩ := d.exists_colouredValue
  let := i
  choose slot hslot using
    fun S : {S // S ∈ Finset.univ.image D.componentSlots} =>
      (show ∃ x, D.componentOf x = Sum.inl S by
        obtain ⟨S, hS⟩ := S
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
        exact ⟨x, rfl⟩)
  let ψ : D.Component → Fin m :=
    Sum.elim (fun S => D.colour (slot S)) LinkDiagram.Colouring.circleColour
  have hψ : ∀ y, ψ (D.componentOf y) = D.colour y := fun y =>
    LinkDiagram.colour_eq_of_componentOf_eq (hslot _)
  have hsurj : Function.Surjective ψ := fun j => by
    obtain ⟨x, hx, a, ha, rfl⟩ := h.2 j
    rcases hocc x hx a ha with ⟨y, hy⟩ | hy
    · exact ⟨_, (hψ y).trans hy⟩
    · obtain ⟨p, -, hp⟩ := Multiset.mem_map.1 hy
      exact ⟨Sum.inr p, hp⟩
  have hbij : Function.Bijective ψ := (Fintype.bijective_iff_surjective_and_card _).2
    ⟨hsurj, by rw [LinkDiagram.card_component, Fintype.card_fin]; exact h.1⟩
  let e := Equiv.ofBijective ψ hbij
  have hat : ∀ c, (ψ (D.componentAt (c, true)), ψ (D.componentAt (c, false))) =
      (D.colour (c, 1), D.colour (c, 0)) := fun c => by
    simp only [LinkDiagram.componentAt, hψ, Prod.mk.injEq, LinkDiagram.inSlot]
    refine ⟨?_, rfl⟩
    cases D.isPositive c
    · rfl
    · exact D.colour_opposite c 1
  let f : (D.Component → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have hform : ∀ x, IntegralForm.realForm D.doubledLinkingMatrix x =
      2 * wordForm (f x) d.slices := by
    intro x
    have hx : ∀ p, f x (ψ p) = x p := fun p => congrArg x (e.symm_apply_apply p)
    rw [wordForm_eq_sum d (f x) _ hlab, IntegralForm.realForm_apply, Finset.mul_sum]
    simp only [LinkDiagram.doubledLinkingMatrix, Int.cast_sum, Int.cast_mul, Int.cast_add,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨h₁, h₀⟩ := Prod.mk.inj (hat c)
    simp only [mul_add, add_mul, Finset.sum_add_distrib, ite_and, Int.cast_ite,
      Int.cast_one, Int.cast_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← hx (D.componentAt (c, true)), ← hx (D.componentAt (c, false)), h₁, h₀]
    ring
  have e' : QuadraticMap.Equivalent (IntegralForm.realForm D.doubledLinkingMatrix) Q :=
    ⟨⟨f.trans (LinearEquiv.smulOfNeZero ℝ (Fin m → ℝ) (Real.sqrt 2) (by simp)), fun x => by
      simp only [LinearEquiv.toFun_eq_coe]
      change Q (Real.sqrt 2 • f x) = _
      rw [QuadraticMap.map_smul, smul_eq_mul, Real.mul_self_sqrt (by norm_num), hQ, hform]⟩⟩
  obtain ⟨h₁, h₂⟩ := hL.indices_eq_inertia
  rw [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg, ← h₁, ← h₂]
  exact ⟨e'.sigPos_eq, e'.sigNeg_eq⟩

/-- A framed link drawn by a diagram labelled by its components has signature zero if a linear
involution of the coordinates changes the sign of the form of the slices. -/
theorem IsComponentLabelled.sigmaPos_eq_sigmaNeg (h : d.IsComponentLabelled)
    {L : SpatialFramedLink} (hL : d.linkDiagram.RepresentsFramed L)
    (φ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hφ : Function.Involutive φ)
    (hneg : ∀ z, wordForm (φ z) d.slices = -wordForm z d.slices) :
    L.sigmaPos = L.sigmaNeg := by
  obtain ⟨Q, hQ⟩ := exists_quadraticForm_wordForm d.slices
  obtain ⟨hp, hn⟩ := h.sigma_eq hL Q hQ
  have e : QuadraticMap.Equivalent Q (-Q) := ⟨⟨LinearEquiv.ofInvolutive φ hφ, fun z => by
    show -Q (φ z) = Q z
    rw [hQ, hQ, hneg, neg_neg]⟩⟩
  rw [hp, hn, e.sigPos_eq, sigPos_neg]

end Signature

end Canon.SlicedTangle
