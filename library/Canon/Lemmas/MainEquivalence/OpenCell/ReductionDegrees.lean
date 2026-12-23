import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.MainEquivalence.OpenCell.LineOrders
import Canon.Lemmas.MainEquivalence.OpenCell.ReductionCharts

/-!
# Degrees of two reductions of a torsor

Let a torsor of a reductive group on an integral scheme over a field have a reduction `B` to a Borel
subgroup and, on a part of the scheme, a reduction `Q` to a subgroup of the opposite attractor of a
cocharacter `l`.  A minor of the position of `Q` with respect to `B` is a rational map from the line
of a character of `Q` to the line of a character of the torus torsor of `B`.  So the difference of
the degrees is the sum of the orders of the minor.  Where `Q` is defined, the order is not negative,
and if it is zero, the minor does not vanish.

## Main definitions and results

* `HopfAlgebra.WeightRep.HasMinorOrder`: the order of a minor at a point.
* `HopfAlgebra.WeightRep.HasMinorOrder.regular`: points at which `Q` is defined.
* `HopfAlgebra.WeightRep.exists_minor_degree`: the difference of the degrees.
* `HopfAlgebra.WeightRep.exists_minor_degree_le`: reductions that are defined everywhere.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open HopfAlgebra HopfAlgebra.BorelTorus PositiveGradedBialgebra SatakeTheory.Parabolic Order
open AlgebraicGeometry.SplitTorus ClassicalLanglands.CurveBridge
open scoped TensorProduct

namespace HopfAlgebra.WeightRep

variable {k H L X X' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) [CommRing L]
  [HopfAlgebra k L] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup X']
  {P : BorelTorus k H X} {n : ℕ} (V : WeightRep P.torus n) {l : X →+ ℤ} {e : ℤ}
  {Y Y₀ : Over (Spec (CommRingCat.of k))} {p : Y₀ ⟶ Y} [Y.left.IsSeparated]
  {B : SchemeTorsor P.borelGroup Y} {E : SchemeTorsor P.ambientGroup Y}
  {j : B.tot ⟶ E.tot} {F : SchemeTorsor P.torusGroup Y} {t : B.tot ⟶ F.tot}
  {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k))) Y₀} {r : Q.tot ⟶ E.tot}
  {F' : SchemeTorsor (SplitTorus.scheme k X') Y} {d : Q.tot ⟶ F'.tot}
  {π : H →ₐc[k] L} {π' : AddMonoidAlgebra k X' →ₐc[k] L}

include hH in
/-- **Change of charts** for the minors of the position of two reductions. -/
theorem exists_transition (hj : InducesGroupTorsor (𝟙 _) B E j)
    (ht : InducesTorusTorsor (𝟙 _) B F t) (hr : r ≫ E.proj = Q.proj ≫ p)
    (hd : d ≫ F'.proj = Q.proj ≫ p)
    {ν : X'} {h : X →+ ℤ} (hh : unipotentIdeal (innerAction P.torus) h = P.radical)
    {U₀ U₁ : Y.left.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    {β₀ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₀) ⟶ B.tot}
    {β₁ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₁) ⟶ B.tot}
    {σ₀ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₀) ⟶ F'.tot}
    {σ₁ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₁) ⟶ F'.tot}
    (hβ₀ : β₀ ≫ B.proj = chartPoint h₀) (hβ₁ : β₁ ≫ B.proj = chartPoint h₁)
    (hσ₀ : σ₀ ≫ F'.proj = chartPoint h₀) (hσ₁ : σ₁ ≫ F'.proj = chartPoint h₁)
    {u : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₀) ⟶ Y₀} (hu : u ≫ p = chartPoint h₀)
    {a₀ : (V.LowIndex l e → Fin n) → chartAlg Y.hom U₀}
    {a₁ : (V.LowIndex l e → Fin n) → chartAlg Y.hom (U₀ ⊓ U₁)}
    (ha₀ : ∀ f, V.IsMinorFunction j r d ν β₀ σ₀ f (a₀ f))
    (ha₁ : ∀ f, V.IsMinorFunction j r d ν (chartPointRes inf_le_right ≫ β₁)
      (chartPointRes inf_le_right ≫ σ₁) f (a₁ f)) :
    ∃ (w : Points k (AddMonoidAlgebra k X') (chartAlg Y.hom (U₀ ⊓ U₁)))
      (b : Points k (AddMonoidAlgebra k X) (chartAlg Y.hom (U₀ ⊓ U₁))),
      F'.moved (chartPointRes inf_le_left ≫ σ₀) w = chartPointRes inf_le_right ≫ σ₁ ∧
      F.moved (chartPointRes inf_le_left ≫ β₀ ≫ t) b = chartPointRes inf_le_right ≫ β₁ ≫ t ∧
      ∀ f : V.LowIndex l e → Fin n, (∀ f' : V.LowIndex l e → Fin n,
        ∑ i, h (V.χ (f' i)) < ∑ i, h (V.χ (f i)) → a₁ f' = 0) →
          (chartAlgRes Y.hom inf_le_left).hom (a₀ f) * pointHom w (AddMonoidAlgebra.single ν 1) =
            pointHom b (AddMonoidAlgebra.single (∑ i, V.χ (f i)) 1) * a₁ f := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  have hW : IsAffineOpen (U₀ ⊓ U₁) := h₀.inf h₁
  have hp₀ := chartPointRes_chartPoint h₀ hW inf_le_left
  have hp₁ := chartPointRes_chartPoint h₁ hW inf_le_right
  obtain ⟨w, hw⟩ := F'.exists_moved_eq (x := chartPointRes inf_le_left ≫ σ₀)
    (y := chartPointRes (inf_le_right : U₀ ⊓ U₁ ≤ _) ≫ σ₁) (by
      rw [Category.assoc, Category.assoc, hσ₀, hσ₁, hp₀, hp₁])
  obtain ⟨b, hb⟩ := B.exists_moved_eq (x := chartPointRes inf_le_left ≫ β₀)
    (y := chartPointRes (inf_le_right : U₀ ⊓ U₁ ≤ _) ≫ β₁) (by
      rw [Category.assoc, Category.assoc, hβ₀, hβ₁, hp₀, hp₁])
  obtain ⟨v, hv⟩ := P.exists_subgroupPoints_mul_eq hinj
    (r := (ρ : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel)) hρ b
  refine ⟨w, Points.comap ρ b, hw, ?_, fun f hf => ?_⟩
  · rw [← Category.assoc, ← SchemeTorsor.moved_comp ((inducesTorusTorsor_iff hinj hρ).1 ht).2, hb,
      Category.assoc]
  · exact IsMinorFunction.transition V hj hr hd
      (fun f => IsMinorFunction.res (ha₀ f) (chartAlgRes Y.hom inf_le_left).hom) ha₁
      (u := chartPointRes inf_le_left ≫ u)
      (by rw [Category.assoc, Category.assoc, hβ₁, hu, hp₀, hp₁])
      (by rw [Category.assoc, Category.assoc, hσ₁, hu, hp₀, hp₁]) hb hw hv hh hf

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Y.left.IsSeparated] in
/-- The functions restrict to smaller charts. -/
theorem IsMinorFunction.chartRes {V : WeightRep P.torus n} {U W W' : Y.left.Opens} (hW : W ≤ U)
    (h : W' ≤ W) {β : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U) ⟶ B.tot}
    {σ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U) ⟶ F'.tot} {ν : X'}
    {f : V.LowIndex l e → Fin n} {a : chartAlg Y.hom W}
    (ha : V.IsMinorFunction j r d ν (chartPointRes hW ≫ β) (chartPointRes hW ≫ σ) f a) :
    V.IsMinorFunction j r d ν (chartPointRes (h.trans hW) ≫ β) (chartPointRes (h.trans hW) ≫ σ) f
      ((chartAlgRes Y.hom h).hom a) := by
  rw [← chartPointRes_comp hW h, Category.assoc, Category.assoc]
  exact IsMinorFunction.res ha _

section Orders

variable [IsIntegral Y.left] [IsLocallyNoetherian Y.left]

variable (j r d) in
/-- Near the point `x` the minor `f` of the position of the second reduction, in sections of the two
reductions, is a rational function of order `m`, and the minors of lower weight are zero. -/
def HasMinorOrder (ν : X') (h : X →+ ℤ) (f : V.LowIndex l e → Fin n) (x : Y.left) (m : ℤ) : Prop :=
  ∃ (U W : Y.left.Opens) (hU : IsAffineOpen U) (hW : W ≤ U) (_ : Nonempty W)
    (β : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U) ⟶ B.tot)
    (σ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U) ⟶ F'.tot)
    (a : (V.LowIndex l e → Fin n) → Γ(Y.left, W)), x ∈ U ∧ IsAffineOpen W ∧
      β ≫ B.proj = chartPoint hU ∧ σ ≫ F'.proj = chartPoint hU ∧
      (∀ f, V.IsMinorFunction j r d ν (chartPointRes hW ≫ β) (chartPointRes hW ≫ σ) f
        (show chartAlg Y.hom W from a f)) ∧
      (∀ f' : V.LowIndex l e → Fin n, ∑ i, h (V.χ (f' i)) < ∑ i, h (V.χ (f i)) → a f' = 0) ∧
      a f ≠ 0 ∧ Scheme.ord (Y.left.germToFunctionField W (a f)) x = m

include hH

/-- **Minors as rational sections**: some minor of the position of the second reduction gives
rational sections of two lines, whose orders differ by that of the minor. -/
theorem exists_minor_sections [Module.Free ℤ X'] [Mono p] (hj : InducesGroupTorsor (𝟙 _) B E j)
    (ht : InducesTorusTorsor (𝟙 _) B F t) (hr : r ≫ E.proj = Q.proj ≫ p)
    (hd : d ≫ F'.proj = Q.proj ≫ p)
    (hra : Q.act ≫ r = lift (fst _ _ ≫ r) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] L)) ≫ E.act)
    (hda : Q.act ≫ d = lift (fst _ _ ≫ d)
      (snd _ _ ≫ algHomEquivSpec (π' : AddMonoidAlgebra k X' →ₐ[k] L)) ≫ F'.act)
    (hπ : ∀ a ∈ attractorIdeal (innerAction P.torus) (-l), π a = 0) {ν : X'}
    (hν : π' (AddMonoidAlgebra.single ν 1) = π (V.lowFunction l e)) {h : X →+ ℤ}
    (hh : unipotentIdeal (innerAction P.torus) h = P.radical) {U₁ : Y.left.Opens}
    (h₁ : IsAffineOpen U₁) [hU₁ : Nonempty U₁]
    {u₁ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₁) ⟶ Y₀}
    (hu₁ : u₁ ≫ p = chartPoint h₁) :
    ∃ f : V.LowIndex l e → Fin n,
      (∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O) (g : Points k H O),
        V.columnMinor f g ≠ 0) ∧
      ∃ (U : Y.left.Opens) (s : Γ(F'.associatedBundle (FDComod.character k ν), U))
        (s' : Γ(F.associatedBundle (FDComod.character k (∑ i, V.χ (f i))), U)), s ≠ 0 ∧ s' ≠ 0 ∧
        ∀ x, ∃ m, V.HasMinorOrder j r d ν h f x m ∧
          Scheme.Modules.orderAt _ s' x = Scheme.Modules.orderAt _ s x + m := by
  classical
  choose U hU β σ hy hβ hσ using exists_chart hH ht F'
  obtain ⟨y₁, hy₁⟩ := hU₁
  -- a chart on which the second reduction is defined
  obtain ⟨U₀, hU₀, hyU₀, β₀, σ₀, u₀, hβ₀, hσ₀, hu₀⟩ : ∃ (U₀ : Y.left.Opens)
      (hU₀ : IsAffineOpen U₀) (_ : y₁ ∈ U₀)
      (β₀ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₀) ⟶ B.tot)
      (σ₀ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₀) ⟶ F'.tot)
      (u₀ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₀) ⟶ Y₀),
        β₀ ≫ B.proj = chartPoint hU₀ ∧ σ₀ ≫ F'.proj = chartPoint hU₀ ∧
          u₀ ≫ p = chartPoint hU₀ := by
    have hW := h₁.inf (hU y₁)
    have hp := chartPointRes_chartPoint (hU y₁) hW inf_le_right
    exact ⟨U₁ ⊓ U y₁, hW, ⟨hy₁, hy y₁⟩, chartPointRes inf_le_right ≫ β y₁,
      chartPointRes inf_le_right ≫ σ y₁, chartPointRes inf_le_left ≫ u₁,
      by rw [Category.assoc, hβ, hp], by rw [Category.assoc, hσ, hp],
      by rw [Category.assoc, hu₁, chartPointRes_chartPoint h₁ hW]⟩
  have hgen : ∀ {y : Y.left} {U : Y.left.Opens}, y ∈ U → genericPoint Y.left ∈ U := fun {y U} h =>
    ((genericPoint_spec Y.left).mem_open_set_iff U.2).2 ⟨y, trivial, h⟩
  have hne : ∀ y, Nonempty ↑(U₀ ⊓ U y) := fun y => ⟨⟨_, hgen hyU₀, hgen (hy y)⟩⟩
  have hne₀ : Nonempty U₀ := ⟨⟨y₁, hyU₀⟩⟩
  have hp₀ : ∀ y, chartPointRes (inf_le_right : U₀ ⊓ U y ≤ _) ≫ chartPoint (hU y) =
      (chartPointRes inf_le_left ≫ u₀) ≫ p := fun y => by
    rw [Category.assoc, hu₀, chartPointRes_chartPoint hU₀ (hU₀.inf (hU y)),
      chartPointRes_chartPoint (hU y) (hU₀.inf (hU y))]
  choose a₀ ha₀ using fun f => V.exists_isMinorFunction hj hr hd hra hda hπ hν
    (hβ₀.trans hu₀.symm) (hσ₀.trans hu₀.symm) f
  choose a ha using fun y f => V.exists_isMinorFunction hj hr hd hra hda hπ hν
    (A := chartAlg Y.hom (U₀ ⊓ U y)) (u := chartPointRes inf_le_left ≫ u₀)
    (β := chartPointRes inf_le_right ≫ β y) (σ := chartPointRes inf_le_right ≫ σ y)
    (by rw [Category.assoc, hβ, hp₀]) (by rw [Category.assoc, hσ, hp₀]) f
  have key := fun y => V.exists_transition hH hj ht hr hd hh hU₀ (hU y) hβ₀ (hβ y) hσ₀ (hσ y) hu₀
    ha₀ (ha y)
  -- the minor of lowest weight that does not vanish
  obtain ⟨O, _, _, i, x, g, w, hi, hg, hw⟩ :=
    exists_position hj hr hd (hβ₀.trans hu₀.symm) (hσ₀.trans hu₀.symm)
  have hO : Nontrivial (chartAlg Y.hom U₀) := inferInstanceAs (Nontrivial Γ(Y.left, U₀))
  have := hi.nontrivial
  have hpos : ∀ f, V.columnMinor f g * pointHom w (AddMonoidAlgebra.single (-ν) 1) = i (a₀ f) :=
    fun f => ha₀ f i x g w hg hw
  obtain ⟨f₀, hf₀⟩ := V.exists_columnMinor_ne_zero (l := l) (e := e) g
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun f : V.LowIndex l e → Fin n => a₀ f ≠ 0)
    (fun f => ∑ i, h (V.χ (f i))) ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => by
      have h1 := hpos f₀
      rw [h0, map_zero] at h1
      exact hf₀ ((isUnit_pointHom_single w (-ν)).mul_left_eq_zero.1 h1)⟩⟩
  have hf : a₀ f ≠ 0 := (Finset.mem_filter.1 hf).2
  have hmin : ∀ f' : V.LowIndex l e → Fin n,
      ∑ i, h (V.χ (f' i)) < ∑ i, h (V.χ (f i)) → a₀ f' = 0 := fun f' hlt => by
    by_contra h'
    exact (hmin f' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)).not_gt hlt
  refine ⟨f, ⟨O, _, _, g, fun h0 => hf (hi (by rw [← hpos, h0, zero_mul, map_zero]))⟩, ?_⟩
  -- lower minors vanish on all charts
  have hlow : ∀ y (f' : V.LowIndex l e → Fin n),
      ∑ i, h (V.χ (f' i)) < ∑ i, h (V.χ (f i)) → a y f' = 0 := fun y f₁ hlt => by
    by_contra h₁
    obtain ⟨f', hf', hm⟩ := Finset.exists_min_image
      (Finset.univ.filter fun f' : V.LowIndex l e → Fin n => a y f' ≠ 0)
      (fun f => ∑ i, h (V.χ (f i))) ⟨f₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩⟩
    obtain ⟨w, b, -, -, hk⟩ := key y
    have h2 := hk f' fun f'' hlt' => by
      by_contra h'
      exact (hm f'' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)).not_gt hlt'
    rw [hmin f' ((hm f₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩)).trans_lt hlt), map_zero,
      zero_mul] at h2
    exact (Finset.mem_filter.1 hf').2 ((isUnit_pointHom_single b _).mul_right_eq_zero.1 h2.symm)
  have hs : (β₀ ≫ t) ≫ F.proj = chartPoint hU₀ := by
    rw [Category.assoc, ht.comp_proj, Category.comp_id, hβ₀]
  have hs' : ∀ y, (β y ≫ t) ≫ F.proj = chartPoint (hU y) := fun y => by
    rw [Category.assoc, ht.comp_proj, Category.comp_id, hβ]
  have ha0 : ∀ y, (show Γ(Y.left, U₀ ⊓ U y) from a y f) ≠ 0 := fun y h0 => by
    have := hne y
    obtain ⟨w, b, -, -, hk⟩ := key y
    have h2 := hk f (hlow y)
    rw [show a y f = 0 from h0, mul_zero] at h2
    exact hf (map_injective_of_isIntegral Y.left (homOfLE (inf_le_left : U₀ ⊓ U y ≤ _))
      (((isUnit_pointHom_single w ν).mul_left_eq_zero.1 h2).trans (map_zero _).symm))
  refine ⟨U₀, chartFrame F' hU₀ hσ₀ ν, (show Γ(Y.left, U₀) from a₀ f) • chartFrame F hU₀ hs _,
    fun h0 => (isTrivializingSection_chartFrame F' hU₀ hσ₀ ν).smul_ne_zero one_ne_zero
      (by rw [h0, smul_zero]),
    (isTrivializingSection_chartFrame F hU₀ hs _).smul_ne_zero hf, fun x => ?_⟩
  have := hne x
  obtain ⟨w, b, hw, hb, hk⟩ := key x
  refine ⟨_, ⟨U x, U₀ ⊓ U x, hU x, inf_le_right, hne x, β x, σ x, a x, hy x, hU₀.inf (hU x), hβ x,
    hσ x, ha x, hlow x, ha0 x, rfl⟩, ?_⟩
  exact Scheme.Modules.orderAt_smul_frame (W := U₀ ⊓ U x) inf_le_left inf_le_right
    (isTrivializingSection_chartFrame F' (hU x) (hσ x) ν)
    (isTrivializingSection_chartFrame F (hU x) (hs' x) (∑ i, V.χ (f i)))
    (t := (isUnit_pointHom_single w ν).unit)
    (t' := (isUnit_pointHom_single b (∑ i, V.χ (f i))).unit)
    (chartFrame_transition F' hU₀ (hU x) (hU₀.inf (hU x)) hσ₀ (hσ x) hw ν)
    (chartFrame_transition F hU₀ (hU x) (hU₀.inf (hU x)) hs (hs' x) hb _) (ha0 x)
    (hk f (hlow x)) (hy x)

variable {V} in
/-- **Points at which the second reduction is defined**: the order of the minor is not negative, and
if it is zero, the minor does not vanish at the points nearby. -/
theorem HasMinorOrder.regular [Mono p] (hj : InducesGroupTorsor (𝟙 _) B E j)
    (hr : r ≫ E.proj = Q.proj ≫ p) (hd : d ≫ F'.proj = Q.proj ≫ p)
    (hra : Q.act ≫ r = lift (fst _ _ ≫ r) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] L)) ≫ E.act)
    (hda : Q.act ≫ d = lift (fst _ _ ≫ d)
      (snd _ _ ≫ algHomEquivSpec (π' : AddMonoidAlgebra k X' →ₐ[k] L)) ≫ F'.act)
    (hπ : ∀ a ∈ attractorIdeal (innerAction P.torus) (-l), π a = 0) {ν : X'}
    (hν : π' (AddMonoidAlgebra.single ν 1) = π (V.lowFunction l e)) {h : X →+ ℤ}
    (hh : unipotentIdeal (innerAction P.torus) h = P.radical) {f : V.LowIndex l e → Fin n}
    {x : Y.left} {m : ℤ} (hm : V.HasMinorOrder j r d ν h f x m) {U₁ : Y.left.Opens}
    (h₁ : IsAffineOpen U₁) (hx₁ : x ∈ U₁)
    {u₁ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₁) ⟶ Y₀}
    (hu₁ : u₁ ≫ p = chartPoint h₁) :
    0 ≤ m ∧ (coheight x = 1 → m = 0 → ∀ {κ : Type u} [Field κ] [Algebra k κ]
      (q : overSpec (k := CommRingCat.of k) κ ⟶ Q.tot)
      (β : overSpec (k := CommRingCat.of k) κ ⟶ B.tot) (g : Points k H κ),
      E.moved (β ≫ j) g = q ≫ r → (β ≫ B.proj).left (IsLocalRing.closedPoint κ) ⤳ x →
        V.columnMinor f g ≠ 0) := by
  classical
  obtain ⟨U, W, hU, hWU, hne, β, σ, a, hx, hW, hβ, hσ, ha, hlow, hf, rfl⟩ := hm
  have hgen : ∀ {y : Y.left} {U : Y.left.Opens}, y ∈ U → genericPoint Y.left ∈ U := fun {y U} h =>
    ((genericPoint_spec Y.left).mem_open_set_iff U.2).2 ⟨y, trivial, h⟩
  have hN : IsAffineOpen (U ⊓ U₁) := hU.inf h₁
  have hp : chartPointRes (inf_le_left : U ⊓ U₁ ≤ _) ≫ chartPoint hU =
      (chartPointRes inf_le_right ≫ u₁) ≫ p := by
    rw [Category.assoc, hu₁, chartPointRes_chartPoint h₁ hN, chartPointRes_chartPoint hU hN]
  choose a' ha' using fun f => V.exists_isMinorFunction hj hr hd hra hda hπ hν
    (A := chartAlg Y.hom (U ⊓ U₁)) (u := chartPointRes inf_le_right ≫ u₁)
    (β := chartPointRes inf_le_left ≫ β) (σ := chartPointRes inf_le_left ≫ σ)
    (by rw [Category.assoc, hβ, hp]) (by rw [Category.assoc, hσ, hp]) f
  -- both functions agree on a smaller open
  have hT : IsAffineOpen (U ⊓ U₁ ⊓ W) := hN.inf hW
  have hneT : Nonempty ↑(U ⊓ U₁ ⊓ W) := by
    obtain ⟨⟨y, hy⟩⟩ := hne
    exact ⟨⟨_, ⟨hgen hx, hgen hx₁⟩, hgen hy⟩⟩
  have hneN : Nonempty ↑(U ⊓ U₁) := ⟨⟨x, hx, hx₁⟩⟩
  have hres : ∀ f, (chartAlgRes Y.hom (inf_le_left : U ⊓ U₁ ⊓ W ≤ _)).hom (a' f) =
      (chartAlgRes Y.hom (inf_le_right : U ⊓ U₁ ⊓ W ≤ _)).hom (a f) := fun f => by
    have hp' : chartPointRes (inf_le_left.trans inf_le_left : U ⊓ U₁ ⊓ W ≤ U) ≫ chartPoint hU =
        (chartPointRes (inf_le_left.trans inf_le_right : U ⊓ U₁ ⊓ W ≤ U₁) ≫ u₁) ≫ p := by
      rw [Category.assoc, hu₁, chartPointRes_chartPoint h₁ hT, chartPointRes_chartPoint hU hT]
    exact IsMinorFunction.eq hj hr hd (by rw [Category.assoc, hβ, hp'])
      (by rw [Category.assoc, hσ, hp']) (IsMinorFunction.chartRes _ inf_le_left (ha' f))
      (IsMinorFunction.chartRes hWU inf_le_right (ha f))
  have hinj₁ : ∀ b : Γ(Y.left, U ⊓ U₁),
      (chartAlgRes Y.hom (inf_le_left : U ⊓ U₁ ⊓ W ≤ _)).hom b = 0 → b = 0 := fun b hb =>
    map_injective_of_isIntegral Y.left (homOfLE (inf_le_left : U ⊓ U₁ ⊓ W ≤ _))
      (hb.trans (map_zero _).symm)
  have hf' : (show Γ(Y.left, U ⊓ U₁) from a' f) ≠ 0 := fun h0 => hf <|
    map_injective_of_isIntegral Y.left (homOfLE (inf_le_right : U ⊓ U₁ ⊓ W ≤ _))
      (((hres f).symm.trans ((congrArg _ h0).trans (map_zero _))).trans (map_zero _).symm)
  have hlow' : ∀ f' : V.LowIndex l e → Fin n,
      ∑ i, h (V.χ (f' i)) < ∑ i, h (V.χ (f i)) → a' f' = 0 := fun f' hlt =>
    hinj₁ _ ((hres f').trans ((congrArg _ (hlow f' hlt)).trans (map_zero _)))
  have hgerm : Y.left.germToFunctionField W (a f) =
      Y.left.germToFunctionField (U ⊓ U₁) (show Γ(Y.left, U ⊓ U₁) from a' f) := by
    rw [← Scheme.Modules.germToFunctionField_map (inf_le_right : U ⊓ U₁ ⊓ W ≤ _),
      ← Scheme.Modules.germToFunctionField_map (inf_le_left : U ⊓ U₁ ⊓ W ≤ _)]
    exact congrArg _ (hres f).symm
  rw [hgerm]
  have hxN : x ∈ U ⊓ U₁ := ⟨hx, hx₁⟩
  refine ⟨Scheme.ord_germ_nonneg hf' hxN, fun hc h0 κ _ _ q β' g hg hsp => ?_⟩
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  have hm : β' ≫ B.proj = q ≫ Q.proj ≫ p := by
    rw [← hr, ← Category.assoc, ← hg, SchemeTorsor.moved_proj, Category.assoc, hj.comp_proj,
      Category.comp_id]
  have hu : x ∈ Y.left.basicOpen (show Γ(Y.left, U ⊓ U₁) from a' f) :=
    (Y.left.mem_basicOpen _ x hxN).2 (Scheme.isUnit_germ_of_ord_eq_zero hf' hxN hc h0)
  obtain ⟨i, hi, hne'⟩ := exists_algHom_of_mem (β' ≫ B.proj) hN
    (hsp.mem_open (U ⊓ U₁).2 hxN)
  have hi0 := hne' _ (hsp.mem_open (Y.left.basicOpen _).2 hu)
  obtain ⟨b, hb⟩ := B.exists_moved_eq (x := overSpecMap i ≫ chartPointRes inf_le_left ≫ β)
    (y := β') (by
      rw [Category.assoc, Category.assoc, hβ, chartPointRes_chartPoint hU hN, hi])
  obtain ⟨w', hw'⟩ := F'.exists_moved_eq (x := overSpecMap i ≫ chartPointRes inf_le_left ≫ σ)
    (y := q ≫ d) (by
      rw [Category.assoc, Category.assoc, hσ, chartPointRes_chartPoint hU hN, hi, Category.assoc,
        hd, hm])
  have hbg : E.moved (overSpecMap i ≫ (chartPointRes inf_le_left ≫ β) ≫ j)
      (subgroupPoints P.borel b * g) = q ≫ r := by
    have h1 := SchemeTorsor.moved_comp (π := Bialgebra.Quotient.mkBialgHom (R := k) P.borel)
      hj.equivariant (overSpecMap i ≫ chartPointRes inf_le_left ≫ β) b
    rw [hb, Category.assoc] at h1
    rw [SchemeTorsor.moved_mul, ← hg, h1]
    rfl
  obtain ⟨v, hv⟩ := P.exists_subgroupPoints_mul_eq hinj
    (r := (ρ : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel)) hρ b⁻¹
  have hgg : g = subgroupPoints P.borel b⁻¹ * (subgroupPoints P.borel b * g) := by
    rw [map_inv, inv_mul_cancel_left]
  rw [hgg, hv, V.columnMinor_torusPoint_mul (h := h) (fun a ha =>
    subgroupPoints_vanish P.radical v (hh.le ha)) _ fun f' hf' => ?_]
  · refine mul_ne_zero ((Group.isUnit _).map _).ne_zero fun h0 => hi0 ?_
    exact (ha' f i q _ w' hbg hw').symm.trans (by rw [h0, zero_mul])
  · have h1 := ha' f' i q _ w' hbg hw'
    rw [hlow' f' hf', map_zero] at h1
    exact (isUnit_pointHom_single w' (-ν)).mul_left_eq_zero.1 h1

/-- **The difference of the degrees** of the two lines is the sum of the orders of a minor. -/
theorem exists_minor_degree [Module.Free ℤ X'] [Mono p] [CompactSpace Y.left]
    (hj : InducesGroupTorsor (𝟙 _) B E j) (ht : InducesTorusTorsor (𝟙 _) B F t)
    (hr : r ≫ E.proj = Q.proj ≫ p) (hd : d ≫ F'.proj = Q.proj ≫ p)
    (hra : Q.act ≫ r = lift (fst _ _ ≫ r) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] L)) ≫ E.act)
    (hda : Q.act ≫ d = lift (fst _ _ ≫ d)
      (snd _ _ ≫ algHomEquivSpec (π' : AddMonoidAlgebra k X' →ₐ[k] L)) ≫ F'.act)
    (hπ : ∀ a ∈ attractorIdeal (innerAction P.torus) (-l), π a = 0) {ν : X'}
    (hν : π' (AddMonoidAlgebra.single ν 1) = π (V.lowFunction l e)) {h : X →+ ℤ}
    (hh : unipotentIdeal (innerAction P.torus) h = P.radical) {U₁ : Y.left.Opens}
    (h₁ : IsAffineOpen U₁) [Nonempty U₁]
    {u₁ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₁) ⟶ Y₀}
    (hu₁ : u₁ ≫ p = chartPoint h₁) {K : Type u} [Field K] (q : Y.left ⟶ Spec (.of K)) {c : ℤ}
    (hc : Scheme.Modules.HasLineDegree q (F'.associatedBundle (FDComod.character k ν)) c)
    {δ : X → ℤ}
    (hδ : ∀ χ, Scheme.Modules.HasLineDegree q (F.associatedBundle (FDComod.character k χ)) (δ χ)) :
    ∃ f : V.LowIndex l e → Fin n,
      (∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O) (g : Points k H O),
        V.columnMinor f g ≠ 0) ∧
      ∃ m : Y.left → ℤ, (∀ x, V.HasMinorOrder j r d ν h f x (m x)) ∧
        (Function.support m).Finite ∧
        δ (∑ i, V.χ (f i)) = c + ∑ᶠ x, m x * q.residueDegree x := by
  obtain ⟨f, hf, U, s, s', hs, hs', hm⟩ :=
    V.exists_minor_sections hH hj ht hr hd hra hda hπ hν hh h₁ hu₁
  choose m hm ho using hm
  obtain ⟨_, _, hL, hc⟩ := hc
  obtain ⟨_, _, hL', hδ⟩ := hδ (∑ i, V.χ (f i))
  obtain ⟨hfin, h₂⟩ := Scheme.Modules.sectionDegree_eq_add q hL hL' hs hs' ho
  rw [hc U s hs, hδ U s' hs'] at h₂
  exact ⟨f, hf, m, hm, hfin, h₂⟩

/-- **Degrees of reductions that are defined everywhere**: the line of a character of the second
reduction has degree at most that of the line of a character of the torus, and if the degrees are
equal, a minor vanishes nowhere. -/
theorem exists_minor_degree_le [Module.Free ℤ X'] [CompactSpace Y.left]
    {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k))) Y} {r : Q.tot ⟶ E.tot}
    {d : Q.tot ⟶ F'.tot} (hj : InducesGroupTorsor (𝟙 _) B E j)
    (ht : InducesTorusTorsor (𝟙 _) B F t) (hr : r ≫ E.proj = Q.proj) (hd : d ≫ F'.proj = Q.proj)
    (hra : Q.act ≫ r = lift (fst _ _ ≫ r) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] L)) ≫ E.act)
    (hda : Q.act ≫ d = lift (fst _ _ ≫ d)
      (snd _ _ ≫ algHomEquivSpec (π' : AddMonoidAlgebra k X' →ₐ[k] L)) ≫ F'.act)
    (hπ : ∀ a ∈ attractorIdeal (innerAction P.torus) (-l), π a = 0) {ν : X'}
    (hν : π' (AddMonoidAlgebra.single ν 1) = π (V.lowFunction l e)) {K : Type u} [Field K]
    (q : Y.left ⟶ Spec (.of K)) {c : ℤ}
    (hc : Scheme.Modules.HasLineDegree q (F'.associatedBundle (FDComod.character k ν)) c)
    {δ : X → ℤ}
    (hδ : ∀ χ, Scheme.Modules.HasLineDegree q (F.associatedBundle (FDComod.character k χ)) (δ χ)) :
    ∃ f : V.LowIndex l e → Fin n,
      (∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O) (g : Points k H O),
        V.columnMinor f g ≠ 0) ∧ c ≤ δ (∑ i, V.χ (f i)) ∧
      (δ (∑ i, V.χ (f i)) ≤ c →
        (∀ x : Y.left, IsClosed {x} → coheight x = 1 ∧ 0 < q.residueDegree x) →
          ∀ {κ : Type u} [Field κ] [Algebra k κ] (p : overSpec (k := CommRingCat.of k) κ ⟶ Q.tot)
            (β : overSpec (k := CommRingCat.of k) κ ⟶ B.tot) (g : Points k H κ),
            E.moved (β ≫ j) g = p ≫ r → V.columnMinor f g ≠ 0) := by
  obtain ⟨h, hh⟩ := exists_unipotentIdeal_eq_radical hH P
  have hr' := hr.trans (Category.comp_id _).symm
  have hd' := hd.trans (Category.comp_id _).symm
  choose U hU hx using fun x : Y.left =>
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have : Nonempty (U (genericPoint Y.left)) := ⟨⟨_, (hx _).1⟩⟩
  obtain ⟨f, hf, m, hm, hfin, hdeg⟩ := V.exists_minor_degree hH hj ht hr' hd' hra hda hπ hν hh
    (hU (genericPoint Y.left)) (u₁ := chartPoint (hU _)) (Category.comp_id _) q hc hδ
  have hreg := fun x => (hm x).regular hH hj hr' hd' hra hda hπ hν hh (hU x) (hx x).1
    (u₁ := chartPoint (hU x)) (Category.comp_id _)
  have hpos : ∀ x, 0 ≤ m x * q.residueDegree x := fun x => mul_nonneg (hreg x).1 (by positivity)
  refine ⟨f, hf, by linarith [finsum_nonneg hpos], fun hle hY κ _ _ p β g hg => ?_⟩
  obtain ⟨x, hx₁, hx₂⟩ := (isClosed_closure (s := {(β ≫ B.proj).left
    (IsLocalRing.closedPoint κ)})).exists_closed_singleton ⟨_, subset_closure rfl⟩
  refine (hreg x).2 (hY x hx₂).1 ?_ p β g hg (specializes_iff_mem_closure.2 hx₁)
  have h₁ := single_le_finsum x (hfin.subset fun x hx => left_ne_zero_of_mul hx) hpos
  have h₂ : m x * q.residueDegree x ≤ 0 := by linarith
  exact le_antisymm (nonpos_of_mul_nonpos_left h₂ (by exact_mod_cast (hY x hx₂).2)) (hreg x).1

end Orders

end HopfAlgebra.WeightRep

end
