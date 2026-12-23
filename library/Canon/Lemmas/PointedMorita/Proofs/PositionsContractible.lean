import Canon.Lemmas.HigherCat.NerveContraction
import Canon.Lemmas.PointedMorita.Proofs.StratificationLifts

/-!
# Hyperplanes can be moved

The positions of the hyperplanes of a stratification with a given multi-index form a category with a
weakly contractible nerve.  If there are no hyperplanes, this is the monoid of monotone surjections
of the extended line, one in every direction.  It is contractible because such a surjection can be
squeezed into the left half of the line: the collapse of the right half gives it back, and the
collapse of the left half gives the identity.  In general, hyperplanes can be added to the line in
an essentially unique way.

So the functor from stratifications to multi-indices has contractible lifts: a diagram on
multi-indices is the homotopy left Kan extension of its restriction to stratifications.

## Main results

* `FactorizationHomology.Stratification.Positions.isWeakEquivalence_nerve`
* `FactorizationHomology.Stratification.hasContractibleLifts_toIndex`
-/

open CategoryTheory HigherCat Opposite Set Simplicial PointedMorita

noncomputable section

namespace FactorizationHomology.Stratification

/-- The extended line has monotone surjections `p` and `q` to itself, which collapse its right and
its left half, such that every monotone surjection can be squeezed into the left half. -/
theorem exists_squeeze : ∃ (p q : EReal →o EReal) (T : (EReal →o EReal) → EReal →o EReal),
    Function.Surjective p ∧ Function.Surjective q ∧ (∀ x y, p x = p y → q x = q y → x = y) ∧
      ∀ f : EReal →o EReal, Function.Surjective f →
        Function.Surjective (T f) ∧ (∀ x, p (T f x) = f (p x)) ∧ ∀ x, q (T f x) = q x := by
  -- coordinates from `0` to `1`
  obtain ⟨u, hu, hu', hlift⟩ : ∃ u : EReal → ℝ, StrictMono u ∧ (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ x, u x = t := by
    let e : EReal ≃o Icc (0 : ℝ) 1 :=
      ENNReal.logOrderIso.symm.trans ENNReal.orderIsoUnitIntervalBirational
    exact ⟨fun x => e x, e.strictMono, fun x => (e x).2,
      fun t ht => ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  have mk (φ : EReal → ℝ) (h : Monotone φ) (h' : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
      ∃ f : EReal →o EReal, ∀ x, u (f x) = φ x := by
    choose f hf using fun x => hlift (φ x) (h' x)
    exact ⟨⟨f, fun x y hxy => hu.le_iff_le.1 (by rw [hf, hf]; exact h hxy)⟩, hf⟩
  obtain ⟨p, hp⟩ := mk (fun x => min (2 * u x) 1) (fun x y h => min_le_min_right _
    (mul_le_mul_of_nonneg_left (hu.monotone h) zero_le_two)) fun x =>
      ⟨le_min (mul_nonneg zero_le_two (hu' x).1) zero_le_one, min_le_right _ _⟩
  obtain ⟨q, hq⟩ := mk (fun x => max (2 * u x - 1) 0) (fun x y h => max_le_max_right _
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (hu.monotone h) zero_le_two) _)) fun x =>
      ⟨le_max_right _ _, max_le (by linarith [(hu' x).2]) zero_le_one⟩
  choose T hT using fun f : EReal →o EReal => mk (fun x => (u (f (p x)) + u (q x)) / 2)
    (fun x y h => div_le_div_of_nonneg_right (add_le_add (hu.monotone (f.monotone (p.monotone h)))
      (hu.monotone (q.monotone h))) zero_le_two) fun x =>
        ⟨by linarith [(hu' (f (p x))).1, (hu' (q x)).1], by
          linarith [(hu' (f (p x))).2, (hu' (q x)).2]⟩
  have hl {x : EReal} (h : 2 * u x ≤ 1) : u (p x) = 2 * u x ∧ u (q x) = 0 :=
    ⟨(hp x).trans (min_eq_left h), (hq x).trans (max_eq_right (sub_nonpos.2 h))⟩
  have hr {x : EReal} (h : 1 ≤ 2 * u x) : u (p x) = 1 ∧ u (q x) = 2 * u x - 1 :=
    ⟨(hp x).trans (min_eq_right h), (hq x).trans (max_eq_left (sub_nonneg.2 h))⟩
  have hp' (y : EReal) : ∃ x, 2 * u x ≤ 1 ∧ p x = y := by
    obtain ⟨x, hx⟩ := hlift (u y / 2) ⟨by linarith [(hu' y).1], by linarith [(hu' y).2]⟩
    have h : 2 * u x = u y := by linarith
    exact ⟨x, h.trans_le (hu' y).2, hu.injective ((hl (h.trans_le (hu' y).2)).1.trans h)⟩
  refine ⟨p, q, T, fun y => (hp' y).imp fun x => And.right, fun y => ?_, fun x y h₁ h₂ => ?_,
    fun f hf => ?_⟩
  · obtain ⟨x, hx⟩ := hlift ((u y + 1) / 2) ⟨by linarith [(hu' y).1], by linarith [(hu' y).2]⟩
    exact ⟨x, hu.injective ((hr (by linarith [(hu' y).1])).2.trans (by linarith))⟩
  · have key (x : EReal) : u (p x) + u (q x) = 2 * u x := by
      rcases le_total (2 * u x) 1 with h | h
      · rw [(hl h).1, (hl h).2, add_zero]
      · rw [(hr h).1, (hr h).2, add_sub_cancel]
    exact hu.injective (by linarith [key x, key y, congrArg u h₁, congrArg u h₂])
  have h1 {y : EReal} (hy : u y = 1) : u (f y) = 1 := by
    obtain ⟨z, hz⟩ := hlift 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨x, rfl⟩ := hf z
    exact (hu' _).2.antisymm (hz.ge.trans (hu.monotone (f.monotone
      (hu.le_iff_le.1 ((hu' x).2.trans hy.ge)))))
  have hTl {x : EReal} (h : 2 * u x ≤ 1) : 2 * u (T f x) = u (f (p x)) := by
    rw [hT, (hl h).2, add_zero, mul_div_cancel₀ _ two_ne_zero]
  have hTr {x : EReal} (h : 1 ≤ 2 * u x) : T f x = x := hu.injective (by
    rw [hT, h1 (hr h).1, (hr h).2]
    ring)
  refine ⟨fun y => ?_, fun x => hu.injective ?_, fun x => ?_⟩
  · rcases le_total (2 * u y) 1 with hy | hy
    · obtain ⟨y', hy'⟩ := hlift (2 * u y) ⟨by linarith [(hu' y).1], hy⟩
      obtain ⟨z, rfl⟩ := hf y'
      obtain ⟨x, hx, rfl⟩ := hp' z
      exact ⟨x, hu.injective (by linarith [hTl hx])⟩
    · exact ⟨y, hTr hy⟩
  · rcases le_total (2 * u x) 1 with h | h
    · exact (hl ((hTl h).trans_le (hu' _).2)).1.trans (hTl h)
    · rw [hTr h, h1 (hr h).1, (hr h).1]
  · rcases le_total (2 * u x) 1 with h | h
    · exact hu.injective ((hl ((hTl h).trans_le (hu' _).2)).2.trans (hl h).2.symm)
    · rw [hTr h]

variable {n m : ℕ}

namespace Positions

/-- Monotone surjections of the extended line, one in every direction, are collapse maps if there
are no hyperplanes. -/
def homOfSurjective {s t : Positions (fun _ : Fin (n + 1 + m) => ⦋0⦌)} (f : Fin n → EReal →o EReal)
    (hf : ∀ d, Function.Surjective (f d)) : s ⟶ t :=
  ⟨⟨𝟙 _, f, hf, fun _ _ _ _ _ _ i => i.elim0⟩, rfl⟩

/-- Collapse maps between positions are equal if their monotone surjections are. -/
theorem hom_ext {K : Fin (n + 1 + m) → SimplexCategory} {s t : Positions K} {f g : s ⟶ t}
    (h : ∀ d x, f.1.collapse d x = g.1.collapse d x) : f = g :=
  Subtype.ext (Cover.stratification_hom_ext (f.2.trans g.2.symm) (funext fun d =>
    OrderHom.ext _ _ (funext (h d))))

/-- The category of stratifications without hyperplanes has a weakly contractible nerve. -/
theorem isWeakEquivalence_nerve_zero : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
    (nerve (Positions (fun _ : Fin (n + 1 + m) => ⦋0⦌)))) := by
  obtain ⟨p, q, T, hp, hq, hpq, hT⟩ := exists_squeeze
  let S : Positions (fun _ : Fin (n + 1 + m) => ⦋0⦌) ⥤ Positions fun _ => ⦋0⦌ :=
    { obj := fun s => s
      map := fun g => homOfSurjective (fun d => T (g.1.collapse d)) fun d =>
        (hT _ (g.1.surjective d)).1
      map_id := fun s => hom_ext fun d x => hpq _ _ ((hT _ ((𝟙 s : s ⟶ s).1.surjective d)).2.1 x)
        ((hT _ ((𝟙 s : s ⟶ s).1.surjective d)).2.2 x)
      map_comp := fun f g => hom_ext fun d x => hpq _ _
        (((hT _ ((f ≫ g).1.surjective d)).2.1 x).trans ((congrArg (g.1.collapse d)
          ((hT _ (f.1.surjective d)).2.1 x).symm).trans ((hT _ (g.1.surjective d)).2.1 _).symm))
        (((hT _ ((f ≫ g).1.surjective d)).2.2 x).trans (((hT _ (f.1.surjective d)).2.2 x).symm.trans
          ((hT _ (g.1.surjective d)).2.2 _).symm)) }
  exact isWeakEquivalence_nerve_of_contraction (T := S)
    (c := ⟨fun _ => Fin.elim0, fun _ i => i.elim0⟩)
    { app := fun s => homOfSurjective (fun _ => p) fun _ => hp
      naturality := fun s t g => hom_ext fun d x => (hT _ (g.1.surjective d)).2.1 x }
    { app := fun s => homOfSurjective (fun _ => q) fun _ => hq
      naturality := fun s t g => hom_ext fun d x => (hT _ (g.1.surjective d)).2.2 x }

/-- The positions of hyperplanes form a category with a weakly contractible nerve. -/
theorem isWeakEquivalence_nerve (K : Fin (n + 1 + m) → SimplexCategory) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve (Positions K))) := by
  let c : Positions (fun _ : Fin (n + 1 + m) => ⦋0⦌) := ⟨fun _ => Fin.elim0, fun _ i => i.elim0⟩
  let F : Positions K ⥤ Positions (fun _ : Fin (n + 1 + m) => ⦋0⦌) :=
    { obj := fun _ => c
      map := fun f => homOfSurjective f.1.collapse f.1.surjective }
  refine (SSet.stdSimplex.isTerminalObj₀.comp_from (nerveMap F)) ▸ IsWeakEquivalence.comp
    (FoundationalLemmas.Cofinal.isWeakEquivalence_of_isCofinal
      (FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence F fun b => ?_))
    isWeakEquivalence_nerve_zero
  let X : CostructuredArrow (toIndex n m) (op K) :=
    CostructuredArrow.mk (Y := b.toStratification) (Quiver.Hom.op (toZero K))
  let G : StructuredArrow b F ⥤ StructuredArrow X (over (op K)) :=
    { obj := fun a => StructuredArrow.mk (Y := a.right) (CostructuredArrow.homMk
        ⟨toZero K, a.hom.1.collapse, a.hom.1.surjective, fun _ _ _ _ _ _ i => i.elim0⟩
          (Category.comp_id _))
      map := fun f => StructuredArrow.homMk f.right (CostructuredArrow.hom_ext _ _
        (Cover.stratification_hom_ext (hom_zeroIndex_ext _ _)
          (congrArg (fun f => f.1.collapse) (StructuredArrow.w f)))) }
  have : G.Faithful := ⟨fun h => StructuredArrow.hom_ext _ _ (congrArg (fun f => f.right) h)⟩
  have : G.Full := ⟨fun f => ⟨StructuredArrow.homMk f.right (hom_ext fun d x =>
    congrArg (fun f => f.left.collapse d x) (StructuredArrow.w f)), rfl⟩⟩
  have : G.EssSurj := ⟨fun a => ⟨StructuredArrow.mk (Y := a.right)
    (homOfSurjective a.hom.left.collapse a.hom.left.surjective), ⟨StructuredArrow.isoMk (Iso.refl _)
      (CostructuredArrow.hom_ext _ _
        (Cover.stratification_hom_ext (hom_zeroIndex_ext _ _) rfl))⟩⟩⟩
  have : G.IsEquivalence := { }
  exact FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_of_equivalence G.asEquivalence
    (isWeakEquivalence_nerve_lifts _ X)

end Positions

/-- The functor from stratifications to multi-indices has contractible lifts. -/
theorem hasContractibleLifts_toIndex : HasContractibleLifts (toIndex n m) := fun K =>
  ⟨Positions K.unop, inferInstance, Positions.over K, fun _ => (inferInstance : IsIso (𝟙 K)),
    Positions.isWeakEquivalence_nerve K.unop, isWeakEquivalence_nerve_lifts K⟩

end FactorizationHomology.Stratification
