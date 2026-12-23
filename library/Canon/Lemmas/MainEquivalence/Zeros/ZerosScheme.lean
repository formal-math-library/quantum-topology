import Canon.Lemmas.MainEquivalence.Zeros.Division
import Canon.Lemmas.MainEquivalence.Zeros.FiniteZeros
import Canon.Lemmas.MainEquivalence.Zeros.GraphPoints

/-!
# The scheme of ordered zeros

A locally principal ideal on a family of curves that on each geometric fibre is the ideal of `m`
points is after a finite change of the base the ideal of `m` points, in a universal way.

## Main result

* `MainEquivalence.exists_scheme_zeros`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands

namespace MainEquivalence

/-- Inverse images of locally principal ideals are locally principal. -/
theorem IsLocallyPrincipal.comap {Y Y' : Scheme.{u}} {J : Y.IdealSheafData}
    (hJ : IsLocallyPrincipal J) (f : Y' ⟶ Y) : IsLocallyPrincipal (J.comap f) := fun z => by
  obtain ⟨U, hU, a, ha⟩ := hJ (f z)
  obtain ⟨V, hV, hz, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U.1) hU
  refine ⟨⟨V, hV⟩, hz, f.appLE U.1 V hVU a, ?_⟩
  rw [Scheme.IdealSheafData.ideal_comap_eq_map J f U ⟨V, hV⟩ hVU, ha]
  exact (Ideal.map_span _ _).trans (congrArg Ideal.span (Set.image_singleton ..))

/-- A product of ideals lies in the first factor. -/
theorem mul_le_left {Y : Scheme.{u}} (I J : Y.IdealSheafData) : I * J ≤ I :=
  fun _ => Ideal.mul_le_left

/-- The inverse image of an ideal is zero exactly if the map factors through its subscheme. -/
theorem comap_eq_bot_iff {Y Y' : Scheme.{u}} {J : Y.IdealSheafData} {f : Y' ⟶ Y} :
    J.comap f = ⊥ ↔ J ≤ f.ker := by
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff]

variable {k : Type u} [Field k] {X S T : Over (Spec (CommRingCat.of k))}

/-- The ideal of `m + 1` points is the product of those of one of them and of the others. -/
theorem graphsIdeal_eq_mul {m : ℕ} (x : Fin (m + 1) → (S ⟶ X)) (j : Fin (m + 1)) :
    graphsIdeal x =
      graphsIdeal (fun _ : Unit => x j) * graphsIdeal fun i : Fin m => x (j.succAbove i) := by
  rw [show graphsIdeal (fun _ : Unit => x j) = _ from Fintype.prod_unique _]
  exact Fin.prod_univ_succAbove _ j

/-- The ideal of a graph in terms of the map to the product. -/
theorem le_graphsIdeal_iff (J : (Limits.pullback X.hom S.hom).IdealSheafData) (x : S ⟶ X) :
    J ≤ graphsIdeal (fun _ : Unit => x) ↔ J.comap (lift x (𝟙 S)).left = ⊥ := by
  rw [graphsIdeal, Fintype.prod_unique]
  exact comap_eq_bot_iff.symm

/-- An ideal on a family that is the unit ideal on all geometric fibres is the unit ideal. -/
theorem eq_top_of_forall_comap_eq {J : (Limits.pullback X.hom S.hom).IdealSheafData}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S),
        J.comap (X ◁ y).left = ⊤) : J = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, eq_bot_iff]
  intro z hz
  obtain ⟨K, _, _, b, y, hy⟩ := S.exists_geometricPoint ((snd X S).left z)
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = b := ⟨_, Spec.map_preimage b⟩
  let := φ.hom.toAlgebra
  obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_whiskerLeft_left X y)
    z (IsLocalRing.closedPoint K) hy.symm
  have h' := (J.support_comap (X ◁ y).left).symm.trans
    ((congrArg Scheme.IdealSheafData.support (h K y)).trans Scheme.IdealSheafData.support_top)
  exact (h'.le ((congrArg (· ∈ J.support) hp).mpr hz)).elim

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- The ideal of points of a curve is not zero. -/
theorem graphsIdeal_ne_bot [Nonempty (X ⊗ S).left] {m : ℕ} (x : Fin m → (S ⟶ X)) :
    graphsIdeal x ≠ ⊥ := by
  induction m with
  | zero =>
    intro h
    obtain ⟨z⟩ := (inferInstance : Nonempty (X ⊗ S).left)
    have h' := congrArg Scheme.IdealSheafData.support ((Fintype.prod_empty _).symm.trans h)
    have h'' := h'.ge (show z ∈ _ from trivial)
    exact h''.elim
  | succ m ih =>
    intro h
    rw [graphsIdeal_eq_mul x 0] at h
    exact ih _ (eq_of_graphsIdeal_mul_eq (x 0) (h.trans (mul_zero _).symm))

/-- Division of an ideal by the graph of a zero, after all changes of the base. -/
theorem exists_comap_eq_mul {J : (Limits.pullback X.hom S.hom).IdealSheafData}
    (hJ : IsLocallyPrincipal J) (p : T ⟶ S) (x : T ⟶ X) (h : J.comap (lift x p).left = ⊥) :
    ∃ J₁ : (Limits.pullback X.hom T.hom).IdealSheafData, IsLocallyPrincipal J₁ ∧
      ∀ {Q : Over (Spec (CommRingCat.of k))} (z : Q ⟶ T), J.comap (testMap (X := X) (z ≫ p)) =
        graphsIdeal (fun _ : Unit => z ≫ x) * J₁.comap (testMap (X := X) z) := by
  have hle : J.comap (X ◁ p).left ≤ graphsIdeal fun _ : Unit => x := by
    rw [le_graphsIdeal_iff, ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, lift_whiskerLeft,
      Category.id_comp, h]
  obtain ⟨J₁, hJ₁, hJJ₁⟩ := exists_eq_graphsIdeal_mul (hJ.comap (X ◁ p).left) x hle
  refine ⟨J₁, hJ₁, fun z => ?_⟩
  have e : testMap (X := X) (z ≫ p) = testMap (X := X) z ≫ testMap (X := X) p :=
    congrArg (fun f => f.left) (MonoidalCategory.whiskerLeft_comp X z p)
  rw [e, Scheme.IdealSheafData.comap_comp]
  refine (congrArg (Scheme.IdealSheafData.comap · (testMap (X := X) z)) hJJ₁).trans ?_
  rw [Scheme.IdealSheafData.comap_mul, comap_graphsIdeal]

/-- **The scheme of ordered zeros.** -/
theorem exists_scheme_zeros {J : (Limits.pullback X.hom S.hom).IdealSheafData}
    (hJ : IsLocallyPrincipal J) {m : ℕ}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S),
        ∃ x : Fin m → (_ ⟶ X), J.comap (X ◁ y).left = graphsIdeal x) :
    ∃ (T : Over (Spec (CommRingCat.of k))) (p : T ⟶ S) (x : Fin m → (T ⟶ X)), IsFinite p.left ∧
      J.comap (X ◁ p).left = graphsIdeal x ∧
      ∀ (Q : Over (Spec (CommRingCat.of k))) (q : Q ⟶ S) (y : Fin m → (Q ⟶ X)),
        J.comap (X ◁ q).left = graphsIdeal y → ∃! f : Q ⟶ T, f ≫ p = q ∧ ∀ i, f ≫ x i = y i := by
  induction m generalizing S with
  | zero =>
    have hJ' : J = ⊤ := eq_top_of_forall_comap_eq fun K _ _ _ y =>
      (h K y).choose_spec.trans (Fintype.prod_empty _)
    refine ⟨S, 𝟙 S, Fin.elim0, inferInstanceAs (IsFinite (𝟙 S.left)), ?_, fun Q q y _ =>
      ⟨q, ⟨Category.comp_id q, fun i => i.elim0⟩, fun f hf => (Category.comp_id f).symm.trans hf.1⟩⟩
    rw [hJ', Scheme.IdealSheafData.comap_top]
    exact (Fintype.prod_empty _).symm
  | succ m ih =>
    obtain ⟨T₁, t, _, hJt, _⟩ : ∃ (T₁ : Over (Spec (CommRingCat.of k))) (t : T₁ ⟶ X ⊗ S),
        IsClosedImmersion t.left ∧ t.left.ker = J ∧ IsFinite (t ≫ snd X S).left := by
      refine ⟨Over.mk (J.subschemeι ≫ (X ⊗ S).hom), Over.homMk J.subschemeι rfl,
        inferInstanceAs (IsClosedImmersion J.subschemeι), J.ker_subschemeι,
        isFinite_subschemeι_snd fun K _ _ _ y => ?_⟩
      obtain ⟨x, hx⟩ := h K y
      have : Nonempty (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left :=
        ⟨(lift (x 0) (𝟙 _)).left (IsLocalRing.closedPoint K)⟩
      exact hx ▸ graphsIdeal_ne_bot x
    obtain ⟨J₁, hJ₁, hz⟩ := exists_comap_eq_mul hJ (t ≫ snd X S) (t ≫ fst X S) <| by
      rw [lift_comp_fst_snd]
      exact comap_eq_bot_iff.2 hJt.ge
    obtain ⟨T, p, x, _, hx, hT⟩ := ih hJ₁ fun K _ _ _ z => by
      obtain ⟨y, hy⟩ := h K (z ≫ t ≫ snd X S)
      have : IsIntegral ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left :=
        inferInstanceAs (IsIntegral (Spec (.of K)))
      have hy' := (hz z).symm.trans hy
      obtain ⟨j, hj⟩ := exists_eq_of_graphsIdeal_le (y := z ≫ t ≫ fst X S) y
        ((congrArg (· ≤ _) hy').mp (mul_le_left _ _))
      rw [graphsIdeal_eq_mul y j, hj] at hy'
      exact ⟨_, eq_of_graphsIdeal_mul_eq _ hy'⟩
    refine ⟨T, p ≫ t ≫ snd X S, Fin.cons (p ≫ t ≫ fst X S) x,
      inferInstanceAs (IsFinite (p.left ≫ (t ≫ snd X S).left)), ?_, fun Q q y hy => ?_⟩
    · rw [graphsIdeal_eq_mul _ 0]
      exact (hz p).trans (congrArg (_ * ·) hx)
    · have hy₀ : t.left.ker ≤ (lift (y 0) q).left.ker := by
        have h₁ : graphsIdeal y ≤ graphsIdeal fun _ : Unit => y 0 :=
          (graphsIdeal_eq_mul y 0).trans_le (mul_le_left _ _)
        rw [← hy, le_graphsIdeal_iff, ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left,
          lift_whiskerLeft, Category.id_comp] at h₁
        exact hJt.trans_le (comap_eq_bot_iff.1 h₁)
      obtain ⟨g, hg⟩ : ∃ g : Q ⟶ T₁, g ≫ t = lift (y 0) q := by
        obtain ⟨g, hg⟩ : ∃ g, g ≫ t.left = (lift (y 0) q).left :=
          ⟨_, IsClosedImmersion.lift_fac _ _ hy₀⟩
        exact ⟨Over.homMk g (by rw [← Over.w t, reassoc_of% hg, Over.w]), Over.OverMorphism.ext hg⟩
      have hg₀ : g ≫ t ≫ fst X S = y 0 := by rw [reassoc_of% hg, lift_fst]
      have hg₁ : g ≫ t ≫ snd X S = q := by rw [reassoc_of% hg, lift_snd]
      have hgy := hz g
      rw [hg₀, hg₁] at hgy
      obtain ⟨f, ⟨hf, hfx⟩, hu⟩ := hT Q g (fun i => y i.succ) <| eq_of_graphsIdeal_mul_eq (y 0) <|
        hgy.symm.trans (hy.trans (graphsIdeal_eq_mul y 0))
      refine ⟨f, ⟨by rw [reassoc_of% hf, hg₁], Fin.cases
        (by rw [Fin.cons_zero, reassoc_of% hf, hg₀]) hfx⟩,
        fun f' hf' => hu f' ⟨?_, fun i => hf'.2 i.succ⟩⟩
      have : Mono t := Over.mono_of_mono_left t
      rw [← cancel_mono t, hg]
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, Category.assoc]
        exact hf'.2 0
      · rw [lift_snd, Category.assoc, Category.assoc]
        exact hf'.1

end MainEquivalence

end
