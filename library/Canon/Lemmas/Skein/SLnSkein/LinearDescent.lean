/-
The SLn skein algebras as modules, and linear maps out of the stated one.
-/
import Canon.Lemmas.SLnSkein.Stacking
import Canon.Lemmas.Skein.SLnSkein.StackRelators
import Canon.Lemmas.Skein.StackPresentation

/-!
# The `SLₙ` skein algebras as modules

The skein algebras are quotients of free algebras on webs by two-sided ideals.  As modules they are
spanned by the webs modulo isotopy and the relators: stacks are unique up to isotopy and
associative, and a relator stacked with a web is a relator.  So a function on stated webs that is
constant on isotopy classes and kills the relators extends to a linear map on the stated skein
algebra.

## Main statements

* `Skein.FramedWeb.IsStack.isotopic_assoc`: stacking is associative up to isotopy.
* `Skein.StatedSLnSkein.exists_linearEquiv`, `Skein.SLnSkeinAlgebra.exists_linearEquiv`: the skein
  algebras as modules.
* `Skein.StatedSLnSkein.exists_linearMap_of_invariant`: the descent of linear maps.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}

namespace FramedWeb

omit [FiniteDimensional ℝ E] in
/-- A change of height moves the union of two webs to the union of the moved webs. -/
theorem IsUnion.mapHeight {U₁ U₂ U : FramedWeb I S n} (h : IsUnion U₁ U₂ U) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hpos : ∀ x, 0 < deriv g x) :
    IsUnion (U₁.mapHeight g hg hpos) (U₂.mapHeight g hg hpos) (U.mapHeight g hg hpos) :=
  ⟨by dsimp only [FramedWeb.mapHeight]; rw [h.1, image_union],
    by dsimp only [FramedWeb.mapHeight]; rw [h.2.1, image_union],
    fun k => by dsimp only [FramedWeb.mapHeight]; rw [h.2.2 k, image_union]⟩

omit [FiniteDimensional ℝ E] in
/-- The union of webs is associative. -/
theorem IsUnion.assoc {A B C AB BC X : FramedWeb I S n} (h₁ : IsUnion A B AB)
    (h₂ : IsUnion AB C X) (h₃ : IsUnion B C BC) : IsUnion A BC X :=
  ⟨by rw [h₂.1, h₁.1, h₃.1, union_assoc], by rw [h₂.2.1, h₁.2.1, h₃.2.1, union_assoc],
    fun k => by rw [h₂.2.2, h₁.2.2, h₃.2.2, union_assoc]⟩

omit [FiniteDimensional ℝ E] in
/-- The empty web has no points. -/
theorem carrier_empty : (∅ : FramedWeb I S n).carrier = ∅ :=
  image_empty _

omit [FiniteDimensional ℝ E] in
/-- Stacking is associative up to isotopy. -/
theorem IsStack.isotopic_assoc {A B C AB BC X Y : FramedWeb I S n} (hAB : IsStack A B AB)
    (hBC : IsStack B C BC) (hX : IsStack AB C X) (hY : IsStack A BC Y) : X.Isotopic Y := by
  have hd : ContDiff ℝ ∞ fun x : ℝ => x - 1 := contDiff_id.sub contDiff_const
  have hd' : ∀ x : ℝ, 0 < deriv (fun x : ℝ => x - 1) x := fun x => by simp
  -- the three webs at heights `> 1`, in `(0, 1)` and `< 0`
  obtain ⟨Z, hZu, hZs⟩ := exists_isUnion_raised_lowered A B
  obtain ⟨T, hTu, hTs⟩ := exists_isUnion_raised_lowered Z C
  have hTu' : IsUnion (A.raised.raised) (B.lowered.raised) Z.raised :=
    hZu.mapHeight Real.contDiff_exp deriv_exp_pos
  obtain ⟨V, hVu⟩ : ∃ V, IsUnion B.lowered.raised C.lowered V :=
    exists_union (fun _ => pos_of_mem_carrier_raised) fun _ => neg_of_mem_carrier_lowered
  have hBP : B.Isotopic B.lowered.raised :=
    .trans _ _ _ (isotopic_mapHeight _ _ _) (isotopic_mapHeight _ _ _)
  have hVs : IsStack B C V := hVu.isStack hBP (isotopic_mapHeight _ _ _)
    (fun _ => pos_of_mem_carrier_raised) fun _ => neg_of_mem_carrier_lowered
  -- moved down by `1`, the first is above the union of the other two
  have hT' : IsStack A BC (T.mapHeight (fun x => x - 1) hd hd') := by
    refine ((hTu'.assoc hTu hVu).mapHeight hd hd').isStack ?_ ?_ ?_ ?_
    · exact .trans _ _ _ (isotopic_mapHeight _ _ _)
        (.trans _ _ _ (isotopic_mapHeight _ _ _) (isotopic_mapHeight _ _ _))
    · exact .trans _ _ _ (hBC.isotopic hVs) (isotopic_mapHeight _ _ _)
    · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      have h := pos_of_mem_carrier_raised (W := A) (mem_image_of_mem Sigma.fst hx)
      exact sub_pos.2 (Real.one_lt_exp_iff.2 h)
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hVu.1] at hy
      rcases hy with ⟨x, hx, rfl⟩ | hy
      · have h := neg_of_mem_carrier_lowered (W := B) (mem_image_of_mem Sigma.fst hx)
        exact sub_neg.2 (Real.exp_lt_one_iff.2 h)
      · have h := neg_of_mem_carrier_lowered (W := C) (mem_image_of_mem Sigma.fst hy)
        exact sub_neg.2 (lt_trans h one_pos)
  exact .trans _ _ _ (hX.isotopic (hTs.congr (hAB.isotopic hZs) (.refl _)))
    (.trans _ _ _ (isotopic_mapHeight T hd hd') (hT'.isotopic hY))

omit [FiniteDimensional ℝ E] in
/-- A stack of the empty web above a web is isotopic to the web. -/
theorem IsStack.isotopic_of_empty_left {V W : FramedWeb I S n} (h : IsStack ∅ V W) :
    W.Isotopic V := by
  have h' : IsStack (∅ : FramedWeb I S n) V V.lowered :=
    IsUnion.isStack ⟨(empty_union _).symm, (empty_union _).symm, fun _ => (empty_union _).symm⟩
      (.refl _) (isotopic_mapHeight _ _ _)
      (fun z hz => absurd hz (by rw [carrier_empty]; exact notMem_empty z))
      fun _ => neg_of_mem_carrier_lowered
  exact .trans _ _ _ (h.isotopic h') (.symm _ _ (isotopic_mapHeight _ _ _))

omit [FiniteDimensional ℝ E] in
/-- A stack of a web above the empty web is isotopic to the web. -/
theorem IsStack.isotopic_of_empty_right {V W : FramedWeb I S n} (h : IsStack V ∅ W) :
    W.Isotopic V := by
  have h' : IsStack V ∅ V.raised :=
    IsUnion.isStack ⟨(union_empty _).symm, (union_empty _).symm, fun _ => (union_empty _).symm⟩
      (isotopic_mapHeight _ _ _) (.refl _) (fun _ => pos_of_mem_carrier_raised)
      fun z hz => absurd hz (by rw [carrier_empty]; exact notMem_empty z)
  exact .trans _ _ _ (h.isotopic h') (.symm _ _ (isotopic_mapHeight _ _ _))

section Push

variable {R : Type*} [CommRing R] {C : Set (FramedWeb I S n →₀ R)}
  (hC : ∀ {g : ℝ → ℝ} {hg : ContDiff ℝ ∞ g} {hpos : ∀ x, 0 < deriv g x} {V : FramedWeb I S n},
    (∀ z ∈ V.carrier, z.2 ∉ range g) → ∀ {Φ : FramedWeb I S n → FramedWeb I S n},
      (∀ W, IsUnion (W.mapHeight g hg hpos) V (Φ W)) → ∀ {c}, c ∈ C → c.mapDomain Φ ∈ C)

include hC

omit [FiniteDimensional ℝ E] in
/-- Relations that are carried along by changes of height and unions may be stacked above a web. -/
theorem exists_isStack_above (V : FramedWeb I S n) : ∃ Φ : FramedWeb I S n → FramedWeb I S n,
    (∀ W, IsUnion W.raised V.lowered (Φ W) ∧ IsStack W V (Φ W)) ∧ ∀ c ∈ C, c.mapDomain Φ ∈ C := by
  choose Φ hΦ using fun W => exists_isUnion_raised_lowered W V
  refine ⟨Φ, hΦ, fun c hc => hC (V := V.lowered) ?_ (fun W => (hΦ W).1) hc⟩
  rintro z hz ⟨t, ht⟩
  exact absurd (neg_of_mem_carrier_lowered hz) (not_lt.2 (ht ▸ Real.exp_nonneg _))

omit [FiniteDimensional ℝ E] in
/-- Relations that are carried along by changes of height and unions may be stacked below a web. -/
theorem exists_isStack_below (V : FramedWeb I S n) : ∃ Φ : FramedWeb I S n → FramedWeb I S n,
    (∀ W, IsUnion V.raised W.lowered (Φ W) ∧ IsStack V W (Φ W)) ∧ ∀ c ∈ C, c.mapDomain Φ ∈ C := by
  choose Φ hΦ using fun W => exists_isUnion_raised_lowered V W
  refine ⟨Φ, hΦ, fun c hc => hC (V := V.raised) ?_ (fun W => ⟨(hΦ W).1.1.trans (union_comm _ _),
    (hΦ W).1.2.1.trans (union_comm _ _), fun k => ((hΦ W).1.2.2 k).trans (union_comm _ _)⟩) hc⟩
  rintro z hz ⟨t, ht⟩
  exact absurd (pos_of_mem_carrier_raised hz) (not_lt.2 (ht ▸ neg_nonpos.2 (Real.exp_nonneg _)))

end Push

end FramedWeb

open FramedWeb

variable {o : Manifold.Orientation I S} {R : Type*} [CommRing R]

namespace StatedSLnSkein

variable {v : Rˣ}

/-- **The stated `SLₙ` skein algebra as a module** is spanned by the isotopy classes of stated webs
modulo the interior and the wall relations. -/
theorem exists_linearEquiv : ∃ Θ : ((FramedWeb I S n →₀ R) ⧸ Submodule.span R
    ({x | ∃ W W' : FramedWeb I S n, W.Isotopic W' ∧ x = Finsupp.single W 1 - Finsupp.single W' 1} ∪
      (interiorRelators n o (v ^ 2) ∪ wallRelators n o v))) ≃ₗ[R] StatedSLnSkein n o R v,
    ∀ W, Θ (Submodule.Quotient.mk (Finsupp.single W 1)) = mk o R v W :=
  IsStackProduct.exists_linearEquiv (st := IsStack)
    { equivalence := Relation.EqvGen.is_equivalence _
      exists_stack := fun U V => (exists_isStack U V).imp fun _ h => h.1
      congr := fun hU hV h h' => h.isotopic (h'.congr hU hV)
      assoc := fun h₁ h₂ h₃ h₄ => h₁.isotopic_assoc h₂ h₃ h₄
      one_stack := fun h => h.isotopic_of_empty_left
      stack_one := fun h => h.isotopic_of_empty_right
      exists_above := fun c hc V =>
        let ⟨Φ, hΦ, hC⟩ := exists_isStack_above
          (fun hV _ hΦ _ hc => mapDomain_mem_relators_of_isUnion hV hΦ hc) V
        ⟨Φ, fun W => (hΦ W).2, hC c hc⟩
      exists_below := fun c hc V =>
        let ⟨Φ, hΦ, hC⟩ := exists_isStack_below
          (fun hV _ hΦ _ hc => mapDomain_mem_relators_of_isUnion hV hΦ hc) V
        ⟨Φ, fun W => (hΦ W).2, hC c hc⟩ }
    fun _ _ => Iff.rfl

/-- **Descent of linear maps.** A function on stated webs that takes equal values on isotopic
webs and vanishes on the interior and wall relators is given by a linear map on the stated
`SLₙ` skein algebra. -/
theorem exists_linearMap_of_invariant {M : Type*} [AddCommGroup M] [Module R M]
    (f : FramedWeb I S n → M) (hiso : ∀ W W', W.Isotopic W' → f W = f W')
    (hrel : ∀ c ∈ interiorRelators n o (v ^ 2) ∪ wallRelators n o v,
      (c.sum fun W r => r • f W) = 0) :
    ∃ ε : StatedSLnSkein n o R v →ₗ[R] M, ∀ W, ε (mk o R v W) = f W := by
  obtain ⟨Θ, hΘ⟩ := exists_linearEquiv (n := n) (o := o) (v := v)
  have hf : Submodule.span R ({x | ∃ W W' : FramedWeb I S n, W.Isotopic W' ∧
      x = Finsupp.single W 1 - Finsupp.single W' 1} ∪ (interiorRelators n o (v ^ 2) ∪
        wallRelators n o v)) ≤ (Finsupp.linearCombination R f).ker := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨W, W', h, rfl⟩ | hx)
    · simp [hiso W W' h]
    · simpa [Finsupp.linearCombination_apply] using hrel x hx
  refine ⟨Submodule.liftQ _ _ hf ∘ₗ Θ.symm.toLinearMap, fun W => ?_⟩
  rw [← hΘ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (Submodule.liftQ_apply _ _ _).trans (by rw [Finsupp.linearCombination_single, one_smul])

end StatedSLnSkein

/-- **The `SLₙ` skein algebra as a module** is spanned by the isotopy classes of closed webs modulo
the interior relations. -/
theorem SLnSkeinAlgebra.exists_linearEquiv {p : Rˣ} :
    ∃ Θ : (({W : FramedWeb I S n // W.IsClosed} →₀ R) ⧸ Submodule.span R
      ({x | ∃ W W' : {W : FramedWeb I S n // W.IsClosed}, W.1.Isotopic W'.1 ∧
          x = Finsupp.single W 1 - Finsupp.single W' 1} ∪
        {c | c.mapDomain Subtype.val ∈ interiorRelators n o p})) ≃ₗ[R] SLnSkeinAlgebra n o R p,
      ∀ W, Θ (Submodule.Quotient.mk (Finsupp.single W 1)) = mk o R p W := by
  have hcl {U V W : FramedWeb I S n} (h : IsUnion U V W) (hU : U.IsClosed) (hV : V.IsClosed) :
      W.IsClosed := fun k => by rw [h.2.2, hU k, hV k, union_empty]
  have hcl' {W : FramedWeb I S n} (h : W.IsClosed) {g : ℝ → ℝ} {hg : ContDiff ℝ ∞ g}
      {hpos : ∀ x, 0 < deriv g x} : (W.mapHeight g hg hpos).IsClosed := fun k => by
    dsimp only [FramedWeb.mapHeight]
    rw [h k, image_empty]
  have hmap {Φ : FramedWeb I S n → FramedWeb I S n}
      (hΦ : ∀ W : {W : FramedWeb I S n // W.IsClosed}, (Φ W).IsClosed)
      {c : {W : FramedWeb I S n // W.IsClosed} →₀ R}
      (h : (c.mapDomain Subtype.val).mapDomain Φ ∈ interiorRelators n o p) :
      (c.mapDomain fun W : {W : FramedWeb I S n // W.IsClosed} =>
        (⟨Φ W, hΦ W⟩ : {W : FramedWeb I S n // W.IsClosed})).mapDomain
          Subtype.val ∈ interiorRelators n o p := by
    rwa [← Finsupp.mapDomain_comp] at h ⊢
  have key : IsStackProduct (R := R) (P := {W : FramedWeb I S n // W.IsClosed})
      (fun W W' => W.1.Isotopic W'.1) {c | c.mapDomain Subtype.val ∈ interiorRelators n o p}
      ⟨∅, fun _ => rfl⟩ (fun U V W => IsStack U.1 V.1 W.1) := {
    equivalence := (Relation.EqvGen.is_equivalence _).comap Subtype.val
    exists_stack := fun U V =>
      let ⟨W, hW, h⟩ := FramedWeb.exists_isStack U.1 V.1
      ⟨⟨W, h U.2 V.2⟩, hW⟩
    congr := fun hU hV h h' => h.isotopic (h'.congr hU hV)
    assoc := fun h₁ h₂ h₃ h₄ => h₁.isotopic_assoc h₂ h₃ h₄
    one_stack := fun h => h.isotopic_of_empty_left
    stack_one := fun h => h.isotopic_of_empty_right
    exists_above := fun c hc V => by
      obtain ⟨Φ, hΦ, hC⟩ := exists_isStack_above (C := interiorRelators n o p)
        (fun hV _ hΦ _ hc => mapDomain_mem_interiorRelators_of_isUnion hV hΦ hc) V.1
      exact ⟨fun W => ⟨Φ W, hcl (hΦ W).1 (hcl' W.2) (hcl' V.2)⟩, fun W => (hΦ W).2,
        hmap _ (hC _ hc)⟩
    exists_below := fun c hc V => by
      obtain ⟨Φ, hΦ, hC⟩ := exists_isStack_below (C := interiorRelators n o p)
        (fun hV _ hΦ _ hc => mapDomain_mem_interiorRelators_of_isUnion hV hΦ hc) V.1
      exact ⟨fun W => ⟨Φ W, hcl (hΦ W).1 (hcl' V.2) (hcl' W.2)⟩, fun W => (hΦ W).2,
        hmap _ (hC _ hc)⟩ }
  exact key.exists_linearEquiv (rel := slnSkeinRel n o R p) fun _ _ => Iff.rfl

end Skein

end
