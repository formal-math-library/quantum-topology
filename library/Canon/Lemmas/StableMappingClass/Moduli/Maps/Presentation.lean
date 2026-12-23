/-
Stable curves presented by a surface with pairs of points and marked points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing

/-!
# Presentations of stable curves

A curve is presented by a surface with pairs of points and marked points when a biholomorphism
carries these to its normalisation, nodes and marked points.  The presentation determines the
class, and a gluing of one or of two presented curves is presented by the same surface or by
their disjoint union.

## Main definitions

* `IsPresented`.

## Main results

* `IsPresented.mk_eq`, `IsPresented.map`, `IsPresented.glueOne`, `IsPresented.glueTwo`,
  `IsPresented.nodes_eq`.
-/

open Function Set Topology Filter
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- A map out of a sum of two surfaces is holomorphic when it is so on both. -/
theorem mdifferentiable_sumElim {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {a : X → Z} {b : Y → Z} (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a)
    (hb : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.elim a b) := by
  have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : X → X ⊕ Y) :=
    (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero
  have hr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inr : Y → X ⊕ Y) :=
    (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero
  rintro (x | y)
  · have : Nonempty X := ⟨x⟩
    have hn : range (Sum.inl : X → X ⊕ Y) ∈ 𝓝 (Sum.inl x) :=
      IsOpenEmbedding.inl.isOpen_range.mem_nhds (mem_range_self x)
    refine ((ha (invFun Sum.inl (Sum.inl x : X ⊕ Y))).comp _ ((mdifferentiableOn_invFun hl
      IsOpenEmbedding.inl).mdifferentiableAt hn)).congr_of_eventuallyEq ?_
    filter_upwards [hn] with p ⟨q, hq⟩
    simp [← hq, leftInverse_invFun Sum.inl_injective q]
  · have : Nonempty Y := ⟨y⟩
    have hn : range (Sum.inr : Y → X ⊕ Y) ∈ 𝓝 (Sum.inr y) :=
      IsOpenEmbedding.inr.isOpen_range.mem_nhds (mem_range_self y)
    refine ((hb (invFun Sum.inr (Sum.inr y : X ⊕ Y))).comp _ ((mdifferentiableOn_invFun hr
      IsOpenEmbedding.inr).mdifferentiableAt hn)).congr_of_eventuallyEq ?_
    filter_upwards [hn] with p ⟨q, hq⟩
    simp [← hq, leftInverse_invFun Sum.inr_injective q]

variable {g n : ℕ} {C D : StableNodalCurve g n} {P Q : Set (Sym2 X)} {m m' : Fin n → X}

/-- The curve `C` **is presented** by the surface with the pairs `P` and the marked points `m`. -/
def IsPresented (C : StableNodalCurve g n) (P : Set (Sym2 X)) (m : Fin n → X) : Prop :=
  ∃ e : RiemannSurface.Biholomorph X C.carrier,
    Sym2.map e.toEquiv '' P = C.nodePairs ∧ ∀ j, C.mark j = e.toEquiv (m j)

/-- A curve presents itself. -/
theorem isPresented_self (C : StableNodalCurve g n) : IsPresented C C.nodePairs C.mark :=
  ⟨biholRefl C.carrier, (isNodalIso_refl C).1, fun _ => rfl⟩

/-- **Curves with the same presentation have the same class.** -/
theorem IsPresented.mk_eq (h : IsPresented C P m) (h' : IsPresented D Q m') (hPQ : P = Q)
    (hm : ∀ j, m j = m' j) : StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk D := by
  obtain ⟨e, he, hme⟩ := h
  obtain ⟨f, hf, hmf⟩ := h'
  refine mk_eq_mk_iff.2 ⟨biholTrans (biholSymm e) f, ?_, fun j => ?_⟩
  · rw [← he, ← hf, hPQ, ← image_comp]
    simp [biholTrans, biholSymm, Sym2.map_map, comp_def]
  · rw [hmf, hme, ← hm]
    exact (congrArg f.toEquiv (e.toEquiv.symm_apply_apply _)).symm

/-- A presentation carries over by a biholomorphism. -/
theorem IsPresented.map (h : IsPresented C P m) (f : RiemannSurface.Biholomorph X Y) :
    IsPresented C (Sym2.map f.toEquiv '' P) (f.toEquiv ∘ m) := by
  obtain ⟨e, he, hme⟩ := h
  refine ⟨biholTrans (biholSymm f) e, ?_, fun j => ?_⟩
  · rw [← he, ← image_comp]
    simp [biholTrans, biholSymm, Sym2.map_map, comp_def]
  · rw [hme]
    exact (congrArg e.toEquiv (f.toEquiv.symm_apply_apply _)).symm

/-- **A gluing of one presented curve is presented by the same surface.** -/
theorem IsPresented.glueOne {g' n' : ℕ} {C₀ : StableNodalCurve g' n'} {m₀ : Fin n' → X}
    (h : IsPresented C₀ P m₀) {joins : Set (Sym2 (Σ _ : Unit, Fin n'))}
    {leg : Fin n → Σ _ : Unit, Fin n'}
    (hC : C.IsGluing (ι := Unit) (fun _ => C₀) joins leg) :
    IsPresented C (P ∪ Sym2.map (fun p : Σ _ : Unit, Fin n' => m₀ p.2) '' joins)
      fun j => m₀ (leg j).2 := by
  obtain ⟨e, he, hme⟩ := h
  obtain ⟨-, i, hi, hb, hn, hm⟩ := hC
  obtain ⟨f, hf⟩ := exists_biholomorph_of_bijective (f := i ())
    (hi ()).1 (hi ()).2 (hb.comp (f := fun x => (⟨(), x⟩ : Σ _ : Unit, C₀.carrier))
      ⟨fun x y h => eq_of_heq (Sigma.mk.inj_iff.1 h).2, fun p => ⟨p.2, rfl⟩⟩)
  refine ⟨biholTrans e f, ?_, fun j => ?_⟩
  · rw [hn, show (⋃ v : Unit, Sym2.map (i v) '' C₀.nodePairs) = Sym2.map (i ()) '' C₀.nodePairs
      by
        ext z
        simp only [mem_iUnion]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩, image_union, ← he]
    simp only [biholTrans, Equiv.coe_trans, ← image_comp, comp_def, Sym2.map_map, hf, hme]
  · rw [hm, hme]
    exact (congrFun hf _).symm

/-- **A gluing of two presented curves at a point of each is presented by their disjoint union.**
-/
theorem IsPresented.glueTwo {gs ns : Bool → ℕ} {Cs : ∀ b, StableNodalCurve (gs b) (ns b)}
    {PX : Set (Sym2 X)} {PY : Set (Sym2 Y)} {a : Fin (ns false) → X} {b : Fin (ns true) → Y}
    (hX : IsPresented (Cs false) PX a) (hY : IsPresented (Cs true) PY b)
    {p : Fin (ns false)} {q : Fin (ns true)} {leg : Fin n → Σ v, Fin (ns v)}
    (hC : C.IsGluing Cs {s(⟨false, p⟩, ⟨true, q⟩)} leg) :
    IsPresented C (Sym2.map Sum.inl '' PX ∪ Sym2.map Sum.inr '' PY ∪
        {s(Sum.inl (a p), Sum.inr (b q))})
      fun j => (fun v => Bool.rec (motive := fun v => Fin (ns v) → X ⊕ Y) (fun i => Sum.inl (a i))
        (fun i => Sum.inr (b i)) v) (leg j).1 (leg j).2 := by
  obtain ⟨eX, heX, hmX⟩ := hX
  obtain ⟨eY, heY, hmY⟩ := hY
  obtain ⟨-, i, hi, hb, hn, hm⟩ := hC
  have hbij : Bijective (Sum.elim (i false ∘ eX.toEquiv) (i true ∘ eY.toEquiv)) := by
    refine ⟨Injective.sumElim ((hi _).2.injective.comp eX.toEquiv.injective)
      ((hi _).2.injective.comp eY.toEquiv.injective) (fun x y h => ?_), fun z => ?_⟩
    · exact Bool.false_ne_true (congrArg Sigma.fst
        (hb.1 (a₁ := ⟨false, eX.toEquiv x⟩) (a₂ := ⟨true, eY.toEquiv y⟩) h))
    · obtain ⟨⟨v, x⟩, rfl⟩ := hb.2 z
      cases v
      · obtain ⟨x, rfl⟩ := eX.toEquiv.surjective x
        exact ⟨Sum.inl x, rfl⟩
      · obtain ⟨y, rfl⟩ := eY.toEquiv.surjective x
        exact ⟨Sum.inr y, rfl⟩
  obtain ⟨f, hf⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_sumElim ((hi _).1.comp eX.mdifferentiable_toFun)
      ((hi _).1.comp eY.mdifferentiable_toFun))
    (.of_continuous_injective_isOpenMap
      (Continuous.sumElim ((hi _).2.continuous.comp eX.mdifferentiable_toFun.continuous)
        ((hi _).2.continuous.comp eY.mdifferentiable_toFun.continuous)) hbij.1
      (((hi _).2.isOpenMap.comp (biholHomeomorph eX).isOpenMap).sumElim
        ((hi _).2.isOpenMap.comp (biholHomeomorph eY).isOpenMap))) hbij
  refine ⟨f, ?_, fun j => ?_⟩
  · rw [hn, show (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) =
        Sym2.map (i false) '' (Cs false).nodePairs ∪ Sym2.map (i true) '' (Cs true).nodePairs
        by ext; simp [Bool.exists_bool], image_union, image_union,
      image_singleton, image_singleton, ← heX, ← heY]
    simp only [hf, ← image_comp, comp_def, Sym2.map_map, Sym2.map_mk, Sum.elim_inl, Sum.elim_inr,
      hmX, hmY]
    rfl
  · rw [hm, hf]
    dsimp only
    rcases leg j with ⟨_ | _, k⟩
    · exact congrArg (i false) (hmX k)
    · exact congrArg (i true) (hmY k)

/-- A presented curve has as many nodes as there are pairs. -/
theorem IsPresented.nodes_eq {C : StableNodalCurve g n}
    {P : Set (Sym2 X)} {m : Fin n → X} (h : IsPresented C P m) : C.nodes = P.ncard := by
  obtain ⟨e, he, -⟩ := h
  rw [← ncard_nodePairs C, ← he,
    ncard_image_of_injective _ (Sym2.map.injective e.toEquiv.injective)]

end StableMappingClass.Moduli
