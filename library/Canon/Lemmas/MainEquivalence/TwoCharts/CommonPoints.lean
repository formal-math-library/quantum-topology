import Canon.Lemmas.MainEquivalence.Truncation.OpenParts
import Canon.MainEquivalence.SplitStep

/-!
# Common points of contracting charts

The zero sections of two contracting charts have a universal common point over reduced algebras. In
a coproduct of the charts, it is the closed subscheme of the common zeros of the two ideals.

## Main results

* `DerivedGeometry.ClassicalPrestack.radical_eq_of_map_eq_top_iff`: ideals with the same zeros.
* `DerivedGeometry.ClassicalPrestack.ContractingChart.CommonPoint.surjective_map`: common points.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- Ideals without common zeros at the same points have the same radical. -/
theorem radical_eq_of_map_eq_top_iff {w : X.obj} {I J : Ideal (X.p.obj w)}
    (h : ∀ (y : X.obj) (f : w ⟶ y), I.map (X.p.map f).hom = ⊤ ↔ J.map (X.p.map f).hom = ⊤) :
    I.radical = J.radical := by
  have key {I J : Ideal (X.p.obj w)} (h : ∀ (y : X.obj) (f : w ⟶ y),
      I.map (X.p.map f).hom = ⊤ → J.map (X.p.map f).hom = ⊤) : I ≤ J.radical := fun r hr => by
    obtain ⟨y, f, e, hf⟩ := X.exists_lift_iso w (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k (X.p.obj w) (Localization.Away r)))
    have h₁ := h y f (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr)
      ((exists_comp_eq_iff r e hf f).1 ⟨𝟙 _, Category.comp_id _⟩))
    have h₂ : J.map (algebraMap (X.p.obj w) (Localization.Away r)) = ⊤ := by
      have h₃ := congrArg (Ideal.map e.inv.hom.toRingHom) h₁
      rw [Ideal.map_top] at h₃
      refine Eq.trans ?_ h₃
      refine Eq.trans ?_ (Ideal.map_map (X.p.map f).hom.toRingHom e.inv.hom.toRingHom).symm
      congr 1
      ext a
      exact (congrArg (fun g => g.hom a) ((Iso.comp_inv_eq e).2 hf)).symm
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := Set.not_disjoint_iff.1 fun hd =>
      (IsLocalization.map_algebraMap_ne_top_iff_disjoint (.powers r) _ J).2 hd h₂
    exact ⟨N, hN⟩
  exact le_antisymm (Ideal.radical_le_radical_iff.2 (key fun y f => (h y f).1))
    (Ideal.radical_le_radical_iff.2 (key fun y f => (h y f).2))

namespace ContractingChart.CommonPoint

variable {c c' : X.ContractingChart} (p : c.CommonPoint c') {w : X.obj} {m : c.point ⟶ w}
  {n : c'.point ⟶ w} (hw : ∀ {y : X.obj} (f : c.point ⟶ y) (g : c'.point ⟶ y),
    ∃! t : w ⟶ y, m ≫ t = f ∧ n ≫ t = g) {t : w ⟶ p.point} (h₁ : m ≫ t = p.fst)
  (h₂ : n ≫ t = p.snd)

include hw h₁ h₂

/-- **The universal common point** of the zero sections is closed in the coproduct of the charts. -/
theorem surjective_map : Function.Surjective (X.p.map t).hom ∧ RingHom.ker (X.p.map t).hom =
    (c.zeroIdeal.map (X.p.map m).hom ⊔ c'.zeroIdeal.map (X.p.map n).hom).radical := by
  let I := c.zeroIdeal.map (X.p.map m).hom ⊔ c'.zeroIdeal.map (X.p.map n).hom
  have := p.isReduced
  obtain ⟨b, u, e, hu⟩ := X.exists_lift_iso w
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I.radical))
  have hu' (a) : (X.p.map u).hom a = e.hom.hom (Ideal.Quotient.mk I.radical a) :=
    congrArg (fun g => g.hom a) hu
  have hb : IsReduced (X.p.obj b) :=
    have : IsReduced (X.p.obj w ⧸ I.radical) :=
      (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical I)
    isReduced_of_injective (CommAlgCat.algEquivOfIso e).symm
      (CommAlgCat.algEquivOfIso e).symm.injective
  have hI₀ : I ≤ RingHom.ker (X.p.map t).hom := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
      (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
    · have h := p.map_fst ha
      rw [← h₁, Functor.map_comp] at h
      exact h
    · have h := p.map_snd ha
      rw [← h₂, Functor.map_comp] at h
      exact h
  have hI (a) (ha : a ∈ I.radical) : (X.p.map t).hom a = 0 := by
    obtain ⟨N, hN⟩ := ha
    exact IsNilpotent.eq_zero ⟨N, (map_pow _ a N).symm.trans (hI₀ hN)⟩
  let ψ : (X.p.obj w ⧸ I.radical) →ₐ[k] X.p.obj p.point :=
    Ideal.Quotient.liftₐ I.radical (X.p.map t).hom hI
  obtain ⟨χ, hχ, hχt⟩ := X.exists_factor u t (e.inv ≫ CommAlgCat.ofHom ψ) (by
    rw [hu, Category.assoc, Iso.hom_inv_id_assoc]
    rfl)
  have hz {x : X.obj} {f : x ⟶ w} {J : Ideal (X.p.obj x)} (hJ : J.map (X.p.map f).hom ≤ I) :
      J ≤ RingHom.ker (X.p.map (f ≫ u)).hom := fun a ha => by
    rw [Functor.map_comp]
    exact (hu' _).trans ((congrArg e.hom.hom (Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.le_radical (hJ (Ideal.mem_map_of_mem _ ha))))).trans (map_zero _))
  obtain ⟨φ, ⟨hφ₁, hφ₂⟩, -⟩ := p.existsUnique_hom (m ≫ u) (n ≫ u) hb (hz le_sup_left)
    (hz le_sup_right)
  have hφχ : φ ≫ χ = 𝟙 _ := (p.existsUnique_hom p.fst p.snd p.isReduced p.map_fst p.map_snd).unique
    ⟨by rw [reassoc_of% hφ₁, hχt, h₁], by rw [reassoc_of% hφ₂, hχt, h₂]⟩
    ⟨Category.comp_id _, Category.comp_id _⟩
  have htφ : t ≫ φ = u := (hw (m ≫ u) (n ≫ u)).unique
    ⟨by rw [reassoc_of% h₁, hφ₁], by rw [reassoc_of% h₂, hφ₂]⟩ ⟨rfl, rfl⟩
  refine ⟨fun y => ?_, le_antisymm (fun a ha => ?_) hI⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e.inv.hom ((X.p.map φ).hom y))
    refine ⟨a, ?_⟩
    have h := congrArg (fun f => (X.p.map f).hom y) hφχ
    rw [X.p.map_comp, hχ, X.p.map_id] at h
    exact (congrArg ψ ha).trans h
  · have h := hu' a
    rw [← htφ, Functor.map_comp] at h
    have h' : e.hom.hom (Ideal.Quotient.mk I.radical a) = 0 :=
      h.symm.trans ((congrArg (X.p.map φ).hom ha).trans (map_zero _))
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff _
      (CommAlgCat.algEquivOfIso e).injective).1 h')

end ContractingChart.CommonPoint

end DerivedGeometry.ClassicalPrestack

end
