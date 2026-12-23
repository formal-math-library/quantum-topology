import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.FrameData
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ClassifyingGmClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.LoopPairing

/-!
# Classes on the classifying stack of the multiplicative group that pair to zero with loops

Let `R` be a triangulated functor to the sheaves on the de Rham prestack of `pt/𝔾ₘ` and let `O`
represent its values at the trivial point.  A class of degree two whose values are a class of the
unit is taken to zero by `R` if the lift to its fibre of a morphism from `O`, not zero, is killed by
all morphisms `O⟦1⟧ ⟶ O`.

See more: Drinfeld and Gaitsgory, *On some finiteness questions for algebraic stacks*, Section 7.

## Main results

* `SatakeTheory.Tori.map_eq_zero_of_trivialPointGm`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
  InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RK1 LanglandsStatement.RankOne
  ClassicalLanglands AlgebraicGeometry

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k]

section

variable {x : hoFunctor.obj (QCoh (ClassicalPrestack.base k).deRham : SSet.{u + 1})}
  (e : x ≅ unitSheaf (ClassicalPrestack.base k).deRham)

include e

/-- Copies of the unit of the final prestack have no maps to their other shifts. -/
theorem eq_zero_of_iso_unit_base {n : ℤ} (hn : n ≠ 0) (θ : x ⟶ x⟦n⟧) : θ = 0 := by
  obtain ⟨r⟩ := nonempty_iso_hoPullback_shift (toPoint (ClassicalPrestack.base k).deRham) n
  rw [← cancel_epi e.inv, ← cancel_mono (e.hom⟦n⟧' ≫ r.inv), comp_zero, zero_comp]
  exact eq_zero_of_class_base hn (Iso.refl _) _

/-- Endomorphisms of copies of the unit of the final prestack are zero or invertible. -/
theorem isIso_of_iso_unit_base (θ : x ⟶ x) (hθ : θ ≠ 0) : IsIso θ := by
  obtain ⟨v, hv⟩ := exists_eq_scalarEnd_base (e.inv ≫ θ ≫ e.hom)
  have hθ' : θ = e.hom ≫ scalarEnd _ v ≫ e.inv := by rw [← hv]; simp
  have := additive_hoPullback (toPoint (ClassicalPrestack.base k).deRham)
  have := isIso_of_ne_zero_point k v fun h => hθ (by rw [hθ', h]; simp [RK1.scalarEnd])
  have : IsIso (scalarEnd (ClassicalPrestack.base k).deRham v) := by
    unfold RK1.scalarEnd; infer_instance
  rw [hθ']
  infer_instance

end

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The same for a prestack with a point that reaches it and has the automorphisms `𝔾ₘ`. -/
theorem map_eq_zero_of_pointed {X : ClassicalPrestack k}
    (G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (e₀ : ∀ R : (ClassicalPrestack.base k).obj, {g : G₀.obj R ⟶ G₀.obj R // X.p.map g = 𝟙 _} ≃
      ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
        ((ClassicalPrestack.base k).p.obj R))
    (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G₀.obj R ⟶ G₀.obj R)
      (hg : X.p.map g = 𝟙 _) (g' : G₀.obj R' ⟶ G₀.obj R') (hg' : X.p.map g' = 𝟙 _),
      G₀.map m ≫ g' = g ≫ G₀.map m →
        e₀ R' ⟨g', hg'⟩ = ((Scheme.schemePoints (CommRingCat.of k)).obj
          (gmSpec (CommRingCat.of k))).map ((ClassicalPrestack.base k).p.map m) (e₀ R ⟨g, hg⟩))
    (hG₀ : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
      ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G₀.obj z ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {R : C ⥤ hoFunctor.obj (QCoh X.deRham : SSet.{u + 1})} [R.CommShift ℤ] [R.IsTriangulated]
    {O M A A₂ : C}
    (hA : Nonempty ((hoPullback (ClassicalPrestack.deRhamMap G₀)).obj (R.obj A) ≅
      unitSheaf (ClassicalPrestack.base k).deRham)) (hA₂ : Nonempty (A₂ ≅ A⟦(2 : ℤ)⟧))
    {κ : (hoPullback (ClassicalPrestack.deRhamMap G₀)).obj (R.obj A) ⟶
      (hoPullback (ClassicalPrestack.deRhamMap G₀)).obj (R.obj O)}
    (hκ : ∀ N : C, Function.Bijective fun f : O ⟶ N =>
      κ ≫ (hoPullback (ClassicalPrestack.deRhamMap G₀)).map (R.map f))
    {p : M ⟶ A} {t : A ⟶ A₂} {δ : A₂ ⟶ M⟦(1 : ℤ)⟧} (hT : Triangle.mk p t δ ∈ distTriang C)
    {f : O ⟶ M} (hfp : f ≫ p ≠ 0) (hf : ∀ v : O⟦(1 : ℤ)⟧ ⟶ O, v ≫ f = 0) : R.map t = 0 := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adjq⟩, hGq⟩ := LanglandsSpectral.exists_pushforward_deRhamGm k hq
  let S := ClassicalPrestack.base k
  have hd := ClassicalPrestack.descends_reachedPoints (k := k) X (fun z : S.obj => G₀.obj z)
    fun y _ => hG₀ y
  have : S.p.Faithful := inferInstanceAs (𝟭 (CommAlgCat.{u} k)).Faithful
  obtain ⟨B, P, W, π, hπ, pr, i, vB, r, a', c, hpr, hu, hvB, hsq, hA', hC, hloc, hi, hr⟩ :=
    exists_frameData G₀ X.toFinal e₀ he hd G₀.w
  obtain ⟨⟨g', ⟨adj⟩⟩, hsplit⟩ := exists_adjunction_splitting_of_bundle hq hπ hpr hu hvB hsq hA' hC
    hloc hi hr adjq hGq fun {F₀} hF₀ {R₀} adj₀ => LanglandsSpectral.exists_splitting_unit_deRhamGm k
      hq (suspensionShiftIso (isStableCategory_qcoh (point k))) (fun _ => Iff.rfl) hF₀ adj₀
  obtain ⟨hc, ht⟩ := exists_isTriangulated_hoPullback (ClassicalPrestack.deRhamMap G₀)
  let F := hoPullback (ClassicalPrestack.deRhamMap G₀)
  let : F.CommShift ℤ := hc
  have : F.IsTriangulated := ht
  let adjF : F ⊣ HoCat.functor g' := TwoCells.homotopyAdjunction adj
  obtain ⟨ι, w, hs⟩ := hsplit rfl adjF
  obtain ⟨e⟩ := hA
  have hn (n : ℤ) (hn : n ≠ 0) (θ : F.obj (R.obj A) ⟶ (F.obj (R.obj A))⟦n⟧) : θ = 0 :=
    eq_zero_of_iso_unit_base e hn θ
  exact map_eq_zero_of_forall_comp_eq_zero (F := F) (adj := adjF) (ι := ι) (w := w) hs
    (fun a b i i' hlt ha hb =>
      eq_zero_of_shift_lt_of_reached hq G₀ hG₀ adj rfl hsplit _ (fun j hj => hn j hj.ne) hlt ha hb)
    (isIso_of_iso_unit_base e) (fun n h => hn n h.ne') hA₂ hκ hT hfp hf

/-- **Classes on the classifying stack of `𝔾ₘ` that pair to zero with loops.**  Let `κ` represent at
`O` the values of `R` at the trivial point, let `t` be a class of degree two whose values are a
class of the unit, and let a morphism `f` from `O` to its fibre, not zero in `A`, be killed by all
morphisms `O⟦1⟧ ⟶ O`.  Then `R` takes `t` to zero. -/
theorem map_eq_zero_of_trivialPointGm
    {R : C ⥤ hoFunctor.obj (QCoh
      (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))) : SSet.{u + 1})}
    [R.CommShift ℤ] [R.IsTriangulated] {O M A A₂ : C}
    (hA : Nonempty ((hoPullback (ClassicalPrestack.deRhamMap (k := k)
      (trivialPointGm (CommRingCat.of k)))).obj (R.obj A) ≅
        unitSheaf (ClassicalPrestack.base k).deRham)) (hA₂ : Nonempty (A₂ ≅ A⟦(2 : ℤ)⟧))
    {κ : (hoPullback (ClassicalPrestack.deRhamMap (k := k) (trivialPointGm (CommRingCat.of k)))).obj
        (R.obj A) ⟶
      (hoPullback (ClassicalPrestack.deRhamMap (k := k) (trivialPointGm (CommRingCat.of k)))).obj
        (R.obj O)}
    (hκ : ∀ N : C, Function.Bijective fun f : O ⟶ N => κ ≫ (hoPullback (ClassicalPrestack.deRhamMap
      (k := k) (trivialPointGm (CommRingCat.of k)))).map (R.map f))
    {p : M ⟶ A} {t : A ⟶ A₂} {δ : A₂ ⟶ M⟦(1 : ℤ)⟧} (hT : Triangle.mk p t δ ∈ distTriang C)
    {f : O ⟶ M} (hfp : f ≫ p ≠ 0) (hf : ∀ v : O⟦(1 : ℤ)⟧ ⟶ O, v ≫ f = 0) : R.map t = 0 := by
  obtain ⟨X, G₀, hX, hG, ⟨e, he⟩, hr⟩ := exists_trivialPointGm_data (CommRingCat.of k)
  have key := @map_eq_zero_of_pointed k _ _ C _ _ _ _ _ _ X G₀ e he hr
  subst hX
  cases hG
  exact key hA hA₂ hκ hT hfp hf

end SatakeTheory.Tori

end
