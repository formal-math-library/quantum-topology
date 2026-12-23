import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Preadditive.LiftToFinset

/-!
# The union of a sequence of subobjects

In a Grothendieck abelian category the union of a sequence of subobjects is the quotient of their
coproduct by itself, embedded by one minus the shift. So a functor to a triangulated category that
turns short exact sequences into triangles and keeps coproducts turns unions into telescopes.

* `SatakeTheory.CoarseFunctor.shortExact_oneSubShift`: the short exact sequence.
* `SatakeTheory.CoarseFunctor.exists_telescopeMap_distinguished`: the triangle.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick
open Triangulated.CompactLocalizing (oneSubShift ι_oneSubShift)
open IsGrothendieckAbelian.IsPresentable

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- A map to a filtered colimit is zero if it vanishes wherever it comes from a member. -/
theorem eq_zero_of_isColimit {J : Type w} [SmallCategory J] [IsFiltered J] {Y : J ⥤ A}
    {c : Cocone Y} (hc : IsColimit c) {X : A} {z : X ⟶ c.pt}
    (h : ∀ (j : J) ⦃P : A⦄ (f : P ⟶ X) (g : P ⟶ Y.obj j), g ≫ c.ι.app j = f ≫ z → f ≫ z = 0) :
    z = 0 := by
  have := surjectivity.epi_f hc z
  refine (cancel_epi (surjectivity.f z)).1 (colimit.hom_ext fun j ↦ ?_)
  rw [reassoc_of% surjectivity.hf z j, comp_zero, comp_zero]
  exact h j _ ((pullback.fst c.ι ((Functor.const _).map z)).app j)
    (NatTrans.congr_app (pullback.condition (f := c.ι) (g := (Functor.const _).map z)) j)

/-- A map to a coproduct is zero if its components are zero. -/
theorem eq_zero_of_comp_sigmaProj {J : Type w} {Y : J → A} {X : A} {z : X ⟶ ∐ Y}
    (h : ∀ j, z ≫ sigmaProj Y j = 0) : z = 0 := by
  classical
  refine eq_zero_of_isColimit
    (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone Y) fun S P f g hg ↦ ?_
  have h₁ : (Sigma.desc fun a : S ↦ Sigma.ι Y a.1.as) ≫ sigmaRestrict Y (S.image Discrete.as) =
      Sigma.desc fun a : S ↦ Sigma.ι Y a.1.as := Sigma.hom_ext _ _ fun a ↦ by
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc,
      ι_sigmaRestrict_of_mem Y (Finset.mem_image_of_mem _ a.2)]
  have h₂ : z ≫ sigmaRestrict Y (S.image Discrete.as) = 0 := by
    rw [sigmaRestrict, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [reassoc_of% h j, zero_comp]
  have h₃ := (Category.assoc _ _ _).trans congr(g ≫ $h₁)
  exact hg.symm.trans (h₃.symm.trans (congr($hg ≫ _).trans
    ((Category.assoc _ _ _).trans (congr(f ≫ $h₂).trans comp_zero))))

variable (N : ℕ → A) (s : ∀ n, N n ⟶ N (n + 1)) {Q : A} (c : ∀ n, N n ⟶ Q) [∀ n, Mono (c n)]
  (hc : ∀ n, s n ≫ c (n + 1) = c n) (hepi : Epi (Sigma.desc fun n : ULift.{w} ℕ ↦ c n.down))

include hc hepi in
/-- Compatible maps from a sequence of subobjects extend to their union. -/
theorem exists_desc_union {P : A} (k : ∀ n, N n ⟶ P) (hk : ∀ n, s n ≫ k (n + 1) = k n) :
    ∃ f : Q ⟶ P, ∀ n, c n ≫ f = k n := by
  let F := Functor.ofSequence s
  let α {R : A} (r : ∀ n, N n ⟶ R) (hr : ∀ n, s n ≫ r (n + 1) = r n) :
      F ⟶ (Functor.const ℕ).obj R := NatTrans.ofSequence r fun n ↦
    (congrArg (· ≫ r (n + 1)) (Functor.ofSequence_map_homOfLE_succ s n)).trans
      ((hr n).trans (Category.comp_id _).symm)
  have : HasFilteredColimitsOfSize.{0, 0} A := hasFilteredColimitsOfSize_of_univLE.{0, 0, w, w}
  have : AB5OfSize.{0, 0} A := AB5OfSize_of_univLE.{0, 0, w, w} A
  have := IsFiltered.isConnected ℕ
  have (n : ℕ) : Mono ((α c hc).app n) := ‹∀ n, Mono (c n)› n
  have := NatTrans.mono_of_mono_app (α c hc)
  let φ : colimit F ⟶ Q := colimit.desc F ⟨Q, α c hc⟩
  have hφ (n : ℕ) : colimit.ι F n ≫ φ = c n := colimit.ι_desc _ _
  have : Mono φ := colim.map_mono' (α c hc) (colimit.isColimit F) (isColimitConstCocone ℕ Q) φ
    fun n ↦ (hφ n).trans (Category.comp_id _).symm
  have : Epi φ := @epi_of_epi_fac _ _ _ _ _ (Sigma.desc fun n : ULift.{w} ℕ ↦ colimit.ι F n.down) φ
    _ hepi (Sigma.hom_ext _ _ fun n ↦ (Sigma.ι_desc_assoc _ _ _).trans
      ((hφ n.down).trans (Sigma.ι_desc (fun n : ULift.{w} ℕ ↦ c n.down) n).symm))
  have : IsIso φ := isIso_of_mono_of_epi φ
  exact ⟨inv φ ≫ colimit.desc F ⟨P, α k hk⟩, fun n ↦ congr($(hφ n) ≫ _).symm.trans
    ((Category.assoc _ _ _).trans (congr(_ ≫ $(IsIso.hom_inv_id_assoc φ _)).trans
      (colimit.ι_desc _ n)))⟩

include hc in
/-- **The union of a sequence of subobjects** is the cokernel of one minus the shift on their
coproduct, which is a monomorphism. -/
theorem shortExact_oneSubShift (hepi : Epi (Sigma.desc fun n : ULift.{w} ℕ ↦ c n.down))
    (h0 : oneSubShift.{w} N s ≫ Sigma.desc (fun n : ULift.{w} ℕ ↦ c n.down) = 0) :
    (ShortComplex.mk (oneSubShift.{w} N s) (Sigma.desc fun n : ULift.{w} ℕ ↦ c n.down)
      h0).ShortExact := by
  have : Mono (oneSubShift.{w} N s) := by
    refine Preadditive.mono_of_cancel_zero _ fun z hz ↦ eq_zero_of_comp_sigmaProj fun n ↦ ?_
    rw [← telescopeMap_telescopeTo N s]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans zero_comp)
  refine .mk' (ShortComplex.exact_of_g_is_cokernel _
    (CokernelCofork.IsColimit.ofπ' _ h0 fun {P} k hk ↦ ?_)) ‹_› ‹_›
  have h := exists_desc_union N s c hc hepi
    (fun n ↦ Sigma.ι (fun n : ULift.{w} ℕ ↦ N n.down) ⟨n⟩ ≫ k) fun n ↦ by
      have := congr(Sigma.ι (fun n : ULift.{w} ℕ ↦ N n.down) ⟨n⟩ ≫ $hk)
      rw [reassoc_of% ι_oneSubShift, Preadditive.sub_comp, comp_zero, sub_eq_zero,
        Category.assoc] at this
      exact this.symm
  exact ⟨h.choose, Sigma.hom_ext _ _ fun n ↦ by
    rw [Sigma.ι_desc_assoc]; exact h.choose_spec n.down⟩

include hc hepi in
/-- A functor to a triangulated category that turns short exact sequences into triangles and keeps
coproducts turns the union of a sequence of subobjects into a telescope. -/
theorem exists_telescopeMap_distinguished {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasCoproducts.{w} D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {Θ : A ⥤ D} [Θ.Additive]
    [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) Θ]
    (hΘ : ∀ S : ShortComplex A, S.ShortExact →
      ∃ δ, Triangle.mk (Θ.map S.f) (Θ.map S.g) δ ∈ distTriang D) :
    ∃ p δ, Triangle.mk (telescopeMap.{w} (fun n ↦ Θ.obj (N n)) fun n ↦ Θ.map (s n)) p δ ∈
        distTriang D ∧
      ∀ n : ℕ, Sigma.ι (fun n : ULift.{w} ℕ ↦ Θ.obj (N n.down)) ⟨n⟩ ≫ p = Θ.map (c n) := by
  have h : oneSubShift.{w} N s ≫ Sigma.desc (fun n : ULift.{w} ℕ ↦ c n.down) = 0 :=
    Sigma.hom_ext _ _ fun n ↦ by
      rw [reassoc_of% ι_oneSubShift N s n.down, Preadditive.sub_comp, Category.assoc, Sigma.ι_desc,
        Sigma.ι_desc, hc, sub_self, comp_zero]
  obtain ⟨δ, hδ⟩ := hΘ _ (shortExact_oneSubShift N s c hc hepi h)
  let e := PreservesCoproduct.iso Θ fun n : ULift.{w} ℕ ↦ N n.down
  have he (n : ULift.{w} ℕ) : Sigma.ι (fun n : ULift.{w} ℕ ↦ Θ.obj (N n.down)) n ≫ e.inv =
      Θ.map (Sigma.ι (fun n : ULift.{w} ℕ ↦ N n.down) n) := by
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  have ht : telescopeMap.{w} (fun n ↦ Θ.obj (N n)) (fun n ↦ Θ.map (s n)) ≫ e.inv =
      e.inv ≫ Θ.map (oneSubShift.{w} N s) := by
    refine Sigma.hom_ext _ _ fun n ↦ ?_
    rw [reassoc_of% he, ← Θ.map_comp, telescopeMap, oneSubShift, Sigma.ι_desc_assoc, Sigma.ι_desc,
      Preadditive.sub_comp, he, Category.assoc, he, Θ.map_sub, Θ.map_comp]
  let F := shiftFunctor D (1 : ℤ)
  refine ⟨e.inv ≫ Θ.map (Sigma.desc fun n : ULift.{w} ℕ ↦ c n.down), δ ≫ F.map e.hom,
    isomorphic_distinguished _ hδ _
      (Triangle.isoMk _ _ e.symm e.symm (Iso.refl _) ht (Category.comp_id _) ?_), fun n ↦ ?_⟩
  · change (δ ≫ F.map e.hom) ≫ F.map e.inv = 𝟙 _ ≫ δ
    rw [Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id δ).trans (Category.id_comp δ).symm
  · rw [reassoc_of% he, ← Θ.map_comp, Sigma.ι_desc]

end SatakeTheory.CoarseFunctor
