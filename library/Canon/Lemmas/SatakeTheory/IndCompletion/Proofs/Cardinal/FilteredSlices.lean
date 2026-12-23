import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CommaCocones
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.OrthTransfer
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces

/-!
# Cardinal-filtered slices of fully faithful functors

Let `f : C ⟶ D` be a fully faithful functor of infinity-categories and `d` an object of `D`.  A
cocone in `D` under the image of a diagram of `C` with vertex a value of `f` comes from a cocone in
`C`.  So the slice `C ×_D D_{/d}` is `κ`-filtered as soon as the images of the diagrams of `C` with
fewer than `κ` cells have colimits in `D` and each map from such a colimit to `d` factors through a
value of `f`.

See more: Lurie, *Higher topos theory*, Definition 5.3.1.7 and Corollary 5.3.5.4.

## Main results

* `SatakeTheory.IndCompletion.exists_cocone_of_isFullyFaithful`
* `SatakeTheory.IndCompletion.isCardinalFiltered_comma_of_factors`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityCat InfinityCat.MapEdge
open InfinityCat.KanExtensions (comma commaProj)

noncomputable section

namespace SatakeTheory.IndCompletion

variable {C D K : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- A cocone under the image of a diagram with vertex a value of a fully faithful functor is, up to
homotopy, the image of a cocone. -/
theorem exists_cocone_of_isFullyFaithful {f : C ⟶ D} (hf : InfinityCat.IsFullyFaithful f)
    (p : K ⟶ C) (z : C _⦋0⦌) (n : K ⊗ Δ[1] ⟶ D) (n₀ : ι₀ ≫ n = p ≫ f)
    (n₁ : ι₁ ≫ n = SSet.const (f.app _ z)) :
    ∃ (m : K ⊗ Δ[1] ⟶ C) (m₀ : ι₀ ≫ m = p) (m₁ : ι₁ ≫ m = SSet.const z),
      cls (m ≫ f) (by rw [← Category.assoc, m₀]) (by rw [← Category.assoc, m₁, const_comp]) =
        cls n n₀ n₁ := by
  let π := altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)
  let π' := altSliceOver.forget (SSet.yonedaEquiv.symm (f.app _ z) : Δ[0] ⟶ D)
  obtain ⟨μ, hμc, hμ, -⟩ := altSliceOver.exists_map (x := z) f rfl
  have sq := IsPullback.of_hasPullback π' f
  let π'' := pullback.snd π' f
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m, m ≫ pullback.fst π' f = μ ∧ m ≫ π'' = π :=
    ⟨pullback.lift μ π hμ, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨g, hg, -, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.IsRightFibration_o.exists_inverse_over (isRightFibration_altSliceOver_forget z)
      ((isRightFibration_altSliceOver_forget (f.app _ z)).of_isPullback sq) m hm₂ fun b ↦ by
    let c : (Δ[0] : SSet.{u}) ⟶ C := SSet.const b
    have h₂ := (IsPullback.of_hasPullback π'' c).paste_horiz sq
    rw [show c ≫ f = SSet.const (f.app _ b) from SSet.const_comp _ _] at h₂
    let e' := h₂.isoIsPullback _ _ (IsPullback.of_hasPullback π' _)
    refine (HigherCat.isWeakEquivalence_of_isIso e'.hom).of_comp_right ?_
    convert isWeakEquivalence_map_fibre_altSliceOver f b z μ hμc hμ (isFullyFaithful_iff.1 hf b z)
      using 1
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, pullback.lift_fst_assoc,
        pullback.lift_fst, Category.assoc, hm₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨x₀, hx₀, hx₀'⟩ := altSliceOver.exists_cocone_eq n _ n₀ n₁
  let x : K ⟶ pullback π' f := pullback.lift x₀ p hx₀'
  have hx : x ≫ π'' = p := pullback.lift_snd _ _ _
  let S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D :=
    (x ▷ Δ[1] ≫ Ψ ≫ pullback.fst π' f) ▷ Δ[1] ≫ altSliceOver.cocone (f.app _ z)
  let c : K ⊗ Δ[1] ⟶ C := (x ≫ g) ▷ Δ[1] ≫ altSliceOver.cocone z
  have c₀ : ι₀ ≫ c = p := by
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, Category.assoc, hg, hx]
  have c₁ : ι₁ ≫ c = SSet.const z := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  refine ⟨c, c₀, c₁, ?_⟩
  have h := cls_square S (fst K Δ[1] ≫ p ≫ f) n (c ≫ f) (fst K Δ[1] ≫ SSet.const (f.app _ z))
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) n₀ n₁ (by rw [← Category.assoc, c₀])
    (by rw [← Category.assoc, c₁, const_comp]) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (by
      rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
      simp only [Category.assoc]
      rw [pullback.condition, reassoc_of% hΨ, whiskerRight_fst_assoc, reassoc_of% hx])
    (by
      rw [← comp_whiskerRight_assoc, ι₁_comp_assoc, reassoc_of% hΨ₁, pullback.lift_fst, hx₀])
    (by
      rw [← comp_whiskerRight_assoc, ι₀_comp_assoc, reassoc_of% hΨ₀, hm₁, Category.assoc, ← hμc,
        ← comp_whiskerRight_assoc, Category.assoc])
    (by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, comp_const])
  rw [cls_fst, cls_fst] at h
  exact ((Category.comp_id _).symm.trans h.symm).trans (Category.id_comp _)

omit [Quasicategory C] in
/-- A diagram in the slice of `f` over `d` has a cocone there if it has one in `C`, with vertex `c`,
whose image composes with an arrow from `f c` to `d` to the given cocone with vertex `d`. -/
theorem exists_cocone_pullback_altSliceOver (f : C ⟶ D) (d : D _⦋0⦌)
    (g : K ⟶ pullback f (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D)))
    {q : K ⟶ D} {h : K ⊗ Δ[1] ⟶ D} (hh : (g ≫ pullback.snd _ _) ▷ Δ[1] ≫ altSliceOver.cocone d = h)
    (h₀ : ι₀ ≫ h = q) (h₁ : ι₁ ≫ h = SSet.const d) {m : K ⊗ Δ[1] ⟶ C} {c : C _⦋0⦌}
    (m₀ : ι₀ ≫ m = g ≫ pullback.fst _ _) (m₁ : ι₁ ≫ m = SSet.const c)
    (n₀ : ι₀ ≫ m ≫ f = q) (n₁ : ι₁ ≫ m ≫ f = SSet.const (f.app _ c)) (b : Edge (f.app _ c) d)
    (hb : cls (m ≫ f) n₀ n₁ ≫ constCls K b = cls h h₀ h₁) :
    ∃ (y : (pullback f (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D))) _⦋0⦌)
      (H : K ⊗ Δ[1] ⟶ pullback f (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D))),
      ι₀ ≫ H = g ∧ ι₁ ≫ H = SSet.const y := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hb
  let S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D :=
    lift (fst _ _ ≫ fst K Δ[1]) (lift (snd _ _) (fst _ _ ≫ snd K Δ[1]) ≫ commaSquareToTriangle) ≫ σ
  have S₀ : ι₀ ≫ S = m ≫ f := by
    rw [← s₂]
    ext n z
    refine congrArg (σ.app n) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_))
    exact (Fin.succAbove_last_apply _).symm
  have S₁ : ι₁ ≫ S = SSet.const d := by
    have e : ι₁ ≫ S = fst K Δ[1] ≫ ι₁ ≫ K ◁ stdSimplex.δ 0 ≫ σ := by
      ext n z
      exact congrArg (σ.app n) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ rfl))
    rw [e, s₀, ι₁_constEdge, comp_const]
  have hS₀ : ι₀ ▷ Δ[1] ≫ S = h := by
    rw [← s₁]
    ext n z
    refine congrArg (σ.app n) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_))
    change (if stdSimplex.asOrderHom z.2 i = 1 then (2 : Fin 3) else (0 : Fin 2).castSucc) =
      (1 : Fin 3).succAbove (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = t
    fin_cases t <;> rfl
  have hS₁ : ι₁ ▷ Δ[1] ≫ S = constEdge K b := by
    rw [← s₀]
    ext n z
    refine congrArg (σ.app n) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_))
    change (if stdSimplex.asOrderHom z.2 i = 1 then (2 : Fin 3) else (1 : Fin 2).castSucc) =
      (0 : Fin 3).succAbove (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = t
    fin_cases t <;> rfl
  obtain ⟨G, hG, hG'⟩ := altSliceOver.exists_cocone_eq S _ S₀ S₁
  obtain ⟨B, hB, hB'⟩ := altSliceOver.exists_cocone_eq (constEdge Δ[0] b) _ (ι₀_constEdge b)
    (ι₁_constEdge b)
  let Y : (Δ[0] : SSet.{u}) ⟶ pullback f (altSliceOver.forget (SSet.yonedaEquiv.symm d)) :=
    pullback.lift (SSet.const c) B (by rw [hB', const_comp])
  refine ⟨SSet.yonedaEquiv Y, pullback.lift m G hG'.symm, ?_, ?_⟩
  · refine pullback.hom_ext ?_ (altSliceOver.hom_ext_cocone ?_)
    · rw [Category.assoc, pullback.lift_fst, m₀]
    · rw [Category.assoc, pullback.lift_snd, comp_whiskerRight_assoc, hG, hS₀, hh]
  · have hY : Y = SSet.const (SSet.yonedaEquiv Y) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [← comp_const (stdSimplex.isTerminalObj₀.from K) (SSet.yonedaEquiv Y), ← hY]
    refine pullback.hom_ext ?_ (altSliceOver.hom_ext_cocone ?_)
    · rw [Category.assoc, pullback.lift_fst, m₁, Category.assoc, pullback.lift_fst, comp_const]
    · rw [Category.assoc, pullback.lift_snd, comp_whiskerRight_assoc, hG, hS₁, Category.assoc,
        pullback.lift_snd, comp_whiskerRight_assoc, hB, constEdge, constEdge,
        whiskerRight_snd_assoc]

/-- The slice of a map over a vertex is `κ`-filtered if the diagrams with fewer than `κ` cells in
the base change of the fat slice have cocones. -/
theorem isCardinalFiltered_comma_of_cocones {κ : Cardinal.{w}} (f : C ⟶ D) (d : D _⦋0⦌)
    (h : ∀ A : SSet.{u}, HasCardinalLT (Σ n, A.nonDegenerate n) κ →
      ∀ g : A ⟶ pullback f (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D)),
        ∃ (y : (pullback f (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D))) _⦋0⦌)
          (H : A ⊗ Δ[1] ⟶ pullback f (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D))),
          ι₀ ≫ H = g ∧ ι₁ ≫ H = SSet.const y) :
    SSet.IsCardinalFiltered.{w} κ (comma f d) := by
  have hR' := IsPullback.of_hasPullback f
    (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D))
  have := ((isRightFibration_overVertex_forget d).of_isPullback
    (baseChange.isPullback f (overVertex.forget d)).flip).innerFibration
  have : Quasicategory (comma f d) := quasicategory_of_innerFibration (commaProj f d)
  obtain ⟨ψ, e, hψ, ⟨H₀, h₀₀, h₀₁, hH₀⟩, ⟨H₁, h₁₀, h₁₁, hH₁⟩, ⟨H₂, h₂₀, h₂₁, hH₂⟩⟩ :=
    altSliceOver.exists_inverse_ofSlim d
  obtain ⟨φ', ψ', -, he₀⟩ := exists_isEquivalence_baseChange
    (baseChange.isPullback f (overVertex.forget d)) hR' (isRightFibration_overVertex_forget d)
    (isRightFibration_altSliceOver_forget d) (altSliceOver.ofSlim d)
    (altSliceOver.ofSlim_forget d) ψ hψ H₀ h₀₀ h₀₁
    (by rw [hH₀, Category.assoc (altSliceOver.ofSlim d), hψ, altSliceOver.ofSlim_forget])
    H₁ h₁₀ h₁₁ (by rw [hH₁, Category.assoc ψ, altSliceOver.ofSlim_forget, hψ])
    H₂ h₂₀ h₂₁ (by rw [hH₂, Category.id_comp])
  refine ⟨inferInstance, fun A p hA ↦ ?_⟩
  obtain ⟨y, H, hH₀, hH₁⟩ := h A hA (p ≫ φ')
  obtain ⟨E, hE₀, hE₁, -⟩ := (he₀.symm).comp_left p
  have a₀ : ι₀ ≫ E = p := by rw [hE₀, Category.comp_id]
  have b₀ : ι₀ ≫ H ≫ ψ' = p ≫ φ' ≫ ψ' := by rw [reassoc_of% hH₀]
  have b₁ : ι₁ ≫ H ≫ ψ' = SSet.const (ψ'.app _ y) := by rw [reassoc_of% hH₁, const_comp]
  obtain ⟨K, K₀, K₁, -⟩ := exists_cls_eq (cls E a₀ hE₁ ≫ cls (H ≫ ψ') b₀ b₁)
  obtain ⟨c, -, -⟩ := exists_coconeCylinder_eq (p := p) K _ K₀ K₁
  exact ⟨c⟩

/-- **Filtered slices.**  The slice of a fully faithful functor `f` over `d` is `κ`-filtered if the
images of the diagrams with fewer than `κ` cells have colimits from which each arrow to `d` factors
through a value of `f`. -/
theorem isCardinalFiltered_comma_of_factors {κ : Cardinal.{w}} {f : C ⟶ D}
    (hf : InfinityCat.IsFullyFaithful f) (d : D _⦋0⦌)
    (h : ∀ A : SSet.{u}, HasCardinalLT (Σ n, A.nonDegenerate n) κ → ∀ p : A ⟶ C,
      ∃ (k : A ⊗ Δ[1] ⟶ D) (y : D _⦋0⦌), ι₀ ≫ k = p ≫ f ∧ InfinityCat.IsColimitCocone k y ∧
        ∀ v : Edge y d, ∃ (c : C _⦋0⦌) (a : Edge y (f.app _ c)) (b : Edge (f.app _ c) d),
          Nonempty (Edge.CompStruct a b v)) :
    SSet.IsCardinalFiltered.{w} κ (comma f d) := by
  refine isCardinalFiltered_comma_of_cocones f d fun A hA g ↦ ?_
  obtain ⟨k, y, k₀, hk, hfac⟩ := h A hA (g ≫ pullback.fst _ _)
  let r := (g ≫ pullback.snd _ _) ▷ Δ[1] ≫ altSliceOver.cocone d
  have r₀ : ι₀ ≫ r = (g ≫ pullback.fst _ _) ≫ f := by
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, Category.assoc, Category.assoc, pullback.condition]
  have r₁ : ι₁ ≫ r = SSet.const d := by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  obtain ⟨v, hv⟩ := hk.exists_cls_comp_constCls_eq k₀ hk.1 (cls r r₀ r₁)
  obtain ⟨c, a, b, ⟨s⟩⟩ := hfac v
  obtain ⟨n, n₀, n₁, hn⟩ := exists_cls_eq (cls k k₀ hk.1 ≫ constCls A a)
  obtain ⟨m, m₀, m₁, hm⟩ := exists_cocone_of_isFullyFaithful hf (g ≫ pullback.fst _ _) c n n₀ n₁
  refine exists_cocone_pullback_altSliceOver f d g rfl r₀ r₁ m₀ m₁ (by rw [← Category.assoc, m₀])
    (by rw [← Category.assoc, m₁, const_comp]) b ?_
  exact (congrArg (· ≫ constCls A b) (hm.trans hn)).trans ((Category.assoc _ _ _).trans
    ((congrArg (cls k k₀ hk.1 ≫ ·) (constCls_comp s)).trans hv))

end SatakeTheory.IndCompletion

end
