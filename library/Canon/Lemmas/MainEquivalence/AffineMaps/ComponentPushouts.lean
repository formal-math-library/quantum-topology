import Canon.Lemmas.DerivedGeometry.PerfectStacks.DiscreteTargets
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.DiscreteTargets
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses

/-!
# `π₀` of a coproduct of affines over an affine

The fibre product of two affines over an affine is corepresented by a coproduct of animated
algebras.  Its algebra `π₀` is the tensor product of those of the two affines, as both have the
same maps to discrete algebras.

## Main results

* `DerivedGeometry.isPushout_pointMap`: the tensor product.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {L U₁ U₂ : SSet.{u + 1}} {r : L ⟶ animatedAlgebras k}
  {f₁ : U₁ ⟶ L} {f₂ : U₂ ⟶ L} (hr : leftFibrations r) {l : L _⦋0⦌} (hl : IsStronglyInitial l)

include hr hl in
/-- **Edges to a point over a discrete algebra** are determined by their maps on `π₀`. -/
theorem edgeClass_eq_of_pointMap_eq {x z : L _⦋0⦌} {T : CommAlgCat.{u} k}
    (hz : r.app _ z = discreteVertex T) {a a' : Edge x z}
    (h : pointMap (animatedAlgebras.piZero k) r a = pointMap (animatedAlgebras.piZero k) r a') :
    edgeClass a = edgeClass a' := by
  have := animatedAlgebras.quasicategory k
  let W : Prestack k := ⟨Over.mk r, hr⟩
  have : Quasicategory L := quasicategory_of_leftFibrations hr
  have : Quasicategory W.points := this
  obtain ⟨m⟩ := hl.nonempty_edge x
  obtain ⟨f, hf⟩ := Prestack.exists_sends (W := W) (y := x) (z := z) a
    (nerveEquiv.symm_apply_apply _).symm (nerveEquiv.symm_apply_apply _).symm
  have hf' : Prestack.Sends (W := W) (y := x) (z := z) a' f :=
    (congrArg Edge.edge (nerve.homEquiv.injective h)).symm.trans hf
  refine Prestack.homMk_eq_of_comp_eq (W := W) hz m a a' hf hf' ?_
  obtain ⟨b⟩ := hl.nonempty_edge z
  obtain ⟨t⟩ := hl.nonempty_compStruct m a b
  obtain ⟨t'⟩ := hl.nonempty_compStruct m a' b
  exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩).trans
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t'⟩).symm

include hr hl in
/-- **The coproduct of two affines over an affine** has the tensor product as `π₀`. -/
theorem isPushout_pointMap (hf₁ : leftFibrations f₁) (hf₂ : leftFibrations f₂) {u₁ : U₁ _⦋0⦌}
    (hu₁ : IsStronglyInitial u₁) {u₂ : U₂ _⦋0⦌} (hu₂ : IsStronglyInitial u₂)
    {v : (pullback f₁ f₂ : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)
    (e₁ : Edge l (f₁.app _ u₁)) (e₂ : Edge l (f₂.app _ u₂))
    (i₁ : Edge u₁ ((pullback.fst f₁ f₂).app _ v)) (i₂ : Edge u₂ ((pullback.snd f₁ f₂).app _ v)) :
    IsPushout (pointMap (animatedAlgebras.piZero k) r e₁)
      (pointMap (animatedAlgebras.piZero k) r e₂)
      (pointMap (animatedAlgebras.piZero k) r (i₁.map f₁))
      (pointMap (animatedAlgebras.piZero k) r ((i₂.map f₂).ofEq rfl (snd_app_pullback v))) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory L := quasicategory_of_leftFibrations hr
  have : Quasicategory U₁ := quasicategory_of_leftFibrations hf₁
  have : Quasicategory U₂ := quasicategory_of_leftFibrations hf₂
  let π := animatedAlgebras.piZero k
  have pc : ∀ {x x' x'' : L _⦋0⦌} {a : Edge x x'} {a' : Edge x' x''} {a'' : Edge x x''},
      Edge.CompStruct a a' a'' → pointMap π r a ≫ pointMap π r a' = pointMap π r a'' :=
    fun t => nerve.homEquiv_comp (t.map (r ≫ π))
  let w := f₁.app _ ((pullback.fst f₁ f₂).app _ v)
  let I : Edge (f₁.app _ u₁) w := i₁.map f₁
  let J : Edge (f₂.app _ u₂) w := (i₂.map f₂).ofEq rfl (snd_app_pullback v)
  obtain ⟨D⟩ := hl.nonempty_edge w
  obtain ⟨t₁⟩ := hl.nonempty_compStruct e₁ I D
  obtain ⟨t₂⟩ := hl.nonempty_compStruct e₂ J D
  have hJ : imageClass f₂ (edgeClass i₂) ≫ eqToHom (congrArg hoObj (snd_app_pullback v)) =
      edgeClass J := (edgeClass_comp_eqToHom (i₂.map f₂) J rfl rfl (snd_app_pullback v)).trans
        (Category.id_comp _)
  -- composites of edges
  have hc {x y z : L _⦋0⦌} (a : Edge x y) (b : Edge y z) :
      ∃ c : Edge x z, edgeClass a ≫ edgeClass b = edgeClass c ∧
        pointMap π r a ≫ pointMap π r b = pointMap π r c := by
    obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (edgeClass a ≫ edgeClass b)
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 hc.symm
    exact ⟨c, hc.symm, pc t⟩
  have key (T : CommAlgCat.{u} k) (p : pointRing π r (f₁.app _ u₁) ⟶ T)
      (q : pointRing π r (f₂.app _ u₂) ⟶ T) (hpq : pointMap π r e₁ ≫ p = pointMap π r e₂ ≫ q) :
      ∃ u : pointRing π r w ⟶ T, pointMap π r I ≫ u = p ∧ pointMap π r J ≫ u = q ∧
        ∀ u', pointMap π r I ≫ u' = p → pointMap π r J ≫ u' = q → u' = u := by
    obtain ⟨z, hz, pz, hpz⟩ := exists_edge_discretePoint hr (f₂.app _ u₂) q
    let ι := DiscretePoint.ringIso (p := r) ⟨z, T, hz⟩
    have hpz' : pointMap π r pz ≫ ι.hom = q := hpz
    obtain ⟨lz⟩ := hl.nonempty_edge z
    obtain ⟨s⟩ := hl.nonempty_compStruct e₂ pz lz
    have hzd : r.app _ z ∈ discreteAnimatedObjects k :=
      Set.mem_of_eq_of_mem hz (ofAlgebraFunctor_mem_discreteAnimatedObjects (k := k) _)
    have hlz : pointMap π r e₁ ≫ p ≫ ι.inv = pointMap π r lz := by
      rw [reassoc_of% hpq, ← hpz', Category.assoc, Iso.hom_inv_id, Category.comp_id, pc s]
    obtain ⟨qz, hqz⟩ := exists_edge_pointMap_eq hr hl hzd e₁ lz (p ≫ ι.inv) hlz
    obtain ⟨t, ⟨ht₁, ht₂⟩, hu⟩ := existsUnique_of_isStronglyInitial_pullback hf₁ hf₂ hu₁ hu₂ hv
      (edgeClass i₁) (edgeClass i₂) z (edgeClass qz) (edgeClass pz)
    obtain ⟨te, rfl⟩ := TwoCells.exists_homMk_eq t
    obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff I te qz).2 ht₁
    obtain ⟨s₂⟩ := (TwoCells.nonempty_compStruct_iff J te pz).2
      ((congrArg (· ≫ _) hJ).symm.trans ht₂)
    refine ⟨pointMap π r te ≫ ι.hom, ?_, ?_, fun u' h₁ h₂ => ?_⟩
    · rw [← Category.assoc, pc s₁, hqz, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [← Category.assoc, pc s₂, hpz']
    · obtain ⟨te', hte'⟩ := exists_edge_pointMap_eq hr hl hzd D lz (u' ≫ ι.inv) (by
        rw [← hlz, ← h₁, ← pc t₁]
        simp only [Category.assoc])
      obtain ⟨c₁, hc₁, hc₁'⟩ := hc I te'
      obtain ⟨c₂, hc₂, hc₂'⟩ := hc J te'
      have h := hu (edgeClass te') ⟨hc₁.trans (edgeClass_eq_of_pointMap_eq hr hl hz ?_),
        (congrArg (· ≫ edgeClass te') hJ).trans
          (hc₂.trans (edgeClass_eq_of_pointMap_eq hr hl hz ?_))⟩
      · rw [← cancel_mono ι.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← hte']
        exact congrArg nerve.homEquiv (Edge.ext (app_edge_eq_of_homMk_eq (r ≫ π) h))
      · rw [← hc₁', hte', hqz, ← Category.assoc, h₁]
      · rw [← hc₂', hte', ← Category.assoc, h₂, ← hpz', Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
  refine ⟨⟨(pc t₁).trans (pc t₂).symm⟩, ⟨PushoutCocone.isColimitAux' _ fun s =>
    ⟨(key s.pt s.inl s.inr s.condition).choose, ?_⟩⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := (key s.pt s.inl s.inr s.condition).choose_spec
  exact ⟨h₁, h₂, fun h h' => h₃ _ h h'⟩

end DerivedGeometry

end
