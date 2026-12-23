/-
Carried signs of the generators along families of circles that move.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.ExistingSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.AbsolutePersistence
import Canon.Lemmas.StatementNotions.SignedPerturbation.CarriedSystems

/-!
# Carried signs of moving families

Two pairs of families consist of the same circles in other orders and with other parameters, and
move with the same diffeomorphisms of the surface.  The absolute orientations of the two pairs
differ by signs of the generators.  Near the first parameter these signs are the same, up to signs
that are constant on the generators that are joined by discs.

## Main results

* `RefinedNotions.SignedNaturality.sign_pushRep_eq`: signs that agree at one representative agree at
  all.
* `RefinedNotions.SignedNaturality.eventually_sign_eq`: the absolute signs persist for all
  representatives.
* `RefinedNotions.SignedNaturality.eventually_mul_eq_mul`: the signs of the generators are constant.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport FloerAnalysis
open HeegaardFloer.Conjugation FloerAnalysis.Orientation FarFloer.Signs FarFloer.Sutured
open FloerAnalysis.Degeneration (Gen Cls)
open FurtherProofs.ContactClass (class_eq_of_map_eq points_eq_of_isOver)

noncomputable section

namespace RefinedNotions.SignedNaturality

section Representatives

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T] {d : ℕ}
  {a b : Fin d → Circle → S} {a' b' : Fin d → Circle → T} (ha : IsSmoothFamily a)
  (hb : IsSmoothFamily b) (hab : Crosses a b) (ha' : IsSmoothFamily a') (hb' : IsSmoothFamily b')
  (hab' : Crosses a' b')
  {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace T d}
  (hα : Φ '' torus (range ∘ a) = torus (range ∘ a'))
  (hβ : Φ '' torus (range ∘ b) = torus (range ∘ b'))
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace T d)}
  (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
  (hJ' : IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J') (hi : Intertwines Φ J J')
  {x y : Gen a b} {φ : Cls a b x y}

include hJ hJ' hi in
/-- **Signs of the images of representatives**: if they agree at one representative of a class of
discs, they agree at all. -/
theorem sign_pushRep_eq {q r : StripRep d (SymmetricProductSpace S d)} {β β' : StripBorder d}
    (hq : q.IsOver φ) (hβq : β.IsFraming (q.operator J) (stripSections d) (stripTargets d)
      (stripForms d))
    (h : (discOrientation ha' hb' hab').sign (x := intersectionImage hα hβ x)
        (y := intersectionImage hα hβ y) (classImage hα hβ rfl rfl φ) J' (pushRep Φ q) β =
      (discOrientation ha hb hab).sign φ J q β) (hr : r.IsOver φ)
    (hβr : β'.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    (discOrientation ha' hb' hab').sign (x := intersectionImage hα hβ x)
        (y := intersectionImage hα hβ y) (classImage hα hβ rfl rfl φ) J' (pushRep Φ r) β' =
      (discOrientation ha hb hab).sign φ J r β' := by
  have h𝒥 : ∀ K ∈ ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))),
      IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) K := by
    rintro _ rfl
    exact hJ
  let o := restrictPaths (discOrientation ha hb hab) h𝒥
  let o' := pullbackOrientation (𝒥 := {J}) (P := fun _ => J') hα hβ (fun _ _ => hJ')
    continuousOn_const (by simpa using hi) (discOrientation ha' hb' hab')
  obtain ⟨ε, hε⟩ := exists_hasSignRatio (hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2)
    (hasTransports_of_tamed (extendsLocally_discFrames ha hb hab) h𝒥) (fun J hJ => (h𝒥 J hJ).1)
    (fun _ h₀ _ h₁ => ⟨fun _ => J, fun _ _ => rfl, continuousOn_const, h₀.symm, h₁.symm⟩) o o' φ
  have h1 : IsRatioAt o o' φ J q 1 := isRatioAt_of_framing rfl hq hβq
    (Eq.trans h ((congrArg (· * _) Units.val_one).trans (one_mul _)).symm)
  obtain rfl := (hε J q rfl hq).unique h1 rfl hq hβq
  exact (hε J r rfl hr β' hβr).trans ((congrArg (· * _) Units.val_one).trans (one_mul _))

end Representatives

section Moving

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n : ℕ} {T : ℝ → Type*} [∀ t, TopologicalSpace (T t)] [∀ t, ChartedSpace ℂ (T t)]
  [∀ t, RiemannSurface (T t)] [∀ t, Nonempty (T t)] {h : ∀ t, S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T t}
  {Φ : ∀ t, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T t) d}
  {C : Fin n → Fin d → Circle → S} {C' : ∀ t, Fin n → Fin d → Circle → T t} {t₀ : ℝ}
  (H : AreMovingFamilies h Φ C C' t₀) {i j : Fin n}

include H in
/-- **Absolute signs persist** for all representatives of a class of discs. -/
theorem eventually_sign_eq (hij : i < j)
    (ht : ∀ᶠ t in 𝓝 t₀, IsTamedPath (torus (range ∘ C i)) (torus (range ∘ C j))
      (pullbackPath (Φ t) (complexPath _ _)))
    (ht' : ∀ t, IsTamedPath (torus (range ∘ C' t i)) (torus (range ∘ C' t j)) (complexPath d _))
    {x y : Gen (C i) (C j)} (φ : Cls (C i) (C j) x y) :
    ∀ᶠ t in 𝓝 t₀, ∀ (hf hf' hx hg hg' hx') {r : StripRep d (SymmetricProductSpace S d)}
      {β : StripBorder d}, r.IsOver φ → β.IsFraming
        (r.operator (pullbackPath (Φ t) (complexPath _ _))) (stripSections d) (stripTargets d)
          (stripForms d) →
      (discOrientation hg hg' hx').sign
          (x := intersectionImage (H.image_torus t i) (H.image_torus t j) x)
          (y := intersectionImage (H.image_torus t i) (H.image_torus t j) y)
          (classImage (H.image_torus t i) (H.image_torus t j) rfl rfl φ) (complexPath d _)
          (pushRep (Φ t) r) β =
        (discOrientation hf hf' hx).sign φ (pullbackPath (Φ t) (complexPath _ _)) r β := by
  filter_upwards [H.eventually_orientationSign_eq hij ht ht' x.2 y.2 φ, ht] with t ⟨q, b, hq, hb, e⟩
    hJ hf hf' hx hg hg' hx' r β hr hβ
  refine sign_pushRep_eq hf hf' hx hg hg' hx' (H.image_torus t i) (H.image_torus t j) hJ (ht' t)
    (intertwines_pullbackPath _ _) hq hb ?_ hr hβ
  refine (sign_discOrientation _ _ _ ((H.areCrossing' t).frame i) ((H.areCrossing' t).frame j)
      ⟨j, hij, rfl⟩ ⟨i, hij, rfl⟩ (isOver_pushRep (H.image_torus t i)
      (H.image_torus t j) rfl rfl hq) (ht' t) b).trans (e.trans ?_)
  exact (sign_discOrientation _ _ _ (H.areCrossing.frame i) (H.areCrossing.frame j)
    ⟨j, hij, rfl⟩ ⟨i, hij, rfl⟩ hq hJ b).symm

end Moving

section Identity

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b a' b' : Fin d → Circle → S} {χ χ' : ClassCharacter S d} {ε : Gen a b → ℤˣ}

/-- The identity of a surface on the unordered tuples. -/
theorem realDiffeomorph_symMap_refl :
    realDiffeomorph (Transport.symMap (d := d) (Diffeomorph.refl 𝓘(ℂ) S ∞)) =
      Diffeomorph.refl _ _ _ :=
  Diffeomorph.ext fun x => SymmetricProductSpace.map_id' x

/-- It does not move representatives. -/
theorem pushRep_symMap_refl (r : StripRep d (SymmetricProductSpace S d)) :
    pushRep (realDiffeomorph (Transport.symMap (Diffeomorph.refl 𝓘(ℂ) S ∞))) r = r := by
  rw [realDiffeomorph_symMap_refl]
  exact StatementNotions.pushRep_refl r

section Refl

variable (hα : CarriesCircles (Diffeomorph.refl 𝓘(ℂ) S ∞) a a')
  (hβ : CarriesCircles (Diffeomorph.refl 𝓘(ℂ) S ∞) b b')

include hα in
/-- The tori of circles with other parameters are equal. -/
theorem CarriesCircles.torus_eq : torus (range ∘ a') = torus (range ∘ a) := by
  rw [← hα.image_torus, realDiffeomorph_symMap_refl]
  exact image_id _

/-- Classes of discs with one representative are carried by the identity. -/
theorem CarriesCircles.cls_induction {x y : Gen a b} {φ : Cls a b x y} {x' y' : Gen a' b'}
    {φ' : Cls a' b' x' y'} {r : StripRep d (SymmetricProductSpace S d)} (hr : r.IsOver φ)
    (hr' : r.IsOver φ') {p : ∀ {x' y' : Gen a' b'}, Cls a' b' x' y' → Prop}
    (h : p (hα.cls hβ x y φ)) : p φ' := by
  have hr₀ := isOver_pushRep hα.image_torus hβ.image_torus rfl rfl hr
  rw [pushRep_symMap_refl] at hr₀
  obtain ⟨h₁, h₂⟩ := points_eq_of_isOver hr' hr₀
  obtain rfl : x' = hα.gen hβ x := Subtype.ext h₁
  obtain rfl : y' = hα.gen hβ y := Subtype.ext h₂
  obtain rfl := class_eq_of_map_eq hr₀ hr' fun _ _ => rfl
  exact h

end Refl

/-- **Other parameters of the same circles**: the signs of one representative. -/
theorem HasCarriedSigns.sign_eq (H : HasCarriedSigns id a b χ ε a' b' χ')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) {x y : Gen a b} {φ : Cls a b x y}
    {x' y' : Gen a' b'} {φ' : Cls a' b' x' y'} {r : StripRep d (SymmetricProductSpace S d)}
    {β : StripBorder d} (hr : r.IsOver φ) (hr' : r.IsOver φ') (hβ : β.IsFraming (r.operator J)
      (stripSections d) (stripTargets d) (stripForms d)) (hf hf' hx hg hg' hx') :
    (discOrientation (a := a') (b := b') hg hg' hx').sign φ' J r β =
      ε x * ε y * (χ.disc φ * χ'.disc φ') *
        (discOrientation (a := a) (b := b) hf hf' hx).sign φ J r β := by
  obtain ⟨τ, hτ, _, _, hα, hβ', hε⟩ := H
  obtain rfl : τ = Diffeomorph.refl 𝓘(ℂ) S ∞ := Diffeomorph.ext (congrFun hτ)
  refine hα.cls_induction hβ' hr hr' (p := fun φ' => (discOrientation (a := a') (b := b') hg hg'
    hx').sign φ' J r β = ε x * ε y * (χ.disc φ * χ'.disc φ') *
      (discOrientation (a := a) (b := b) hf hf' hx).sign φ J r β) ?_
  have e := hε φ hJ (by rwa [hα.torus_eq, hβ'.torus_eq]) (realDiffeomorph_symMap_refl (S := S) ▸
    StatementNotions.intertwines_refl J) r hr β hβ
  rw [pushRep_symMap_refl] at e
  simp only [Units.val_mul] at e
  exact e

/-- The characters of a class of discs for other parameters of the same circles. -/
theorem disc_classTwist_eq_of_isOver {A A' : Set (Fin d → Circle → S)} (V : C(S, Circle))
    (hα : CarriesCircles (Diffeomorph.refl 𝓘(ℂ) S ∞) a a')
    (hβ : CarriesCircles (Diffeomorph.refl 𝓘(ℂ) S ∞) b b') (ha : a ∈ A ↔ a' ∈ A')
    (hb : b ∈ A ↔ b' ∈ A') {x y : Gen a b} {φ : Cls a b x y} {x' y' : Gen a' b'}
    {φ' : Cls a' b' x' y'} {r : StripRep d (SymmetricProductSpace S d)} (hr : r.IsOver φ)
    (hr' : r.IsOver φ') : (classTwist V A').disc φ' = (classTwist V A).disc φ :=
  hα.cls_induction hβ hr hr' (p := fun φ' => (classTwist V A').disc φ' = (classTwist V A).disc φ)
    (disc_classTwist_cls hα hβ ha hb φ)

end Identity

section Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n : ℕ} {T : ℝ → Type} [∀ t, TopologicalSpace (T t)] [∀ t, ChartedSpace ℂ (T t)]
  [∀ t, RiemannSurface (T t)] [∀ t, Nonempty (T t)] {h : ∀ t, S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T t}
  {Φ : ∀ t, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T t) d}
  {C C₂ : Fin n → Fin d → Circle → S} {C' C₂' : ∀ t, Fin n → Fin d → Circle → T t} {t₀ : ℝ}
  (H : AreMovingFamilies h Φ C C' t₀) (H₂ : AreMovingFamilies h Φ C₂ C₂' t₀) {i j : Fin n}

include H₂ in
/-- **Carried signs are constant** along families that move: the signs of the ends of a class of
discs for other parameters of the same circles. -/
theorem eventually_mul_eq_mul (hij : i < j) (hi : torus (range ∘ C₂ i) = torus (range ∘ C i))
    (hj : torus (range ∘ C₂ j) = torus (range ∘ C j))
    (ht : ∀ᶠ t in 𝓝 t₀, IsTamedPath (torus (range ∘ C i)) (torus (range ∘ C j))
      (pullbackPath (Φ t) (complexPath _ _)))
    (ht' : ∀ t, IsTamedPath (torus (range ∘ C' t i)) (torus (range ∘ C' t j)) (complexPath d _))
    {χ χ₂ : ClassCharacter S d} {ε : Gen (C i) (C j) → ℤˣ}
    (h₀ : HasCarriedSigns id (C i) (C j) χ ε (C₂ i) (C₂ j) χ₂) {x y : Gen (C i) (C j)}
    {φ : Cls (C i) (C j) x y} {x₂ y₂ : Gen (C₂ i) (C₂ j)} {φ₂ : Cls (C₂ i) (C₂ j) x₂ y₂}
    {r : StripRep d (SymmetricProductSpace S d)} (hr : r.IsOver φ) (hr₂ : r.IsOver φ₂) :
    ∀ᶠ t in 𝓝 t₀, ∀ {χ' χ₂' : ClassCharacter (T t) d} {ε' : Gen (C' t i) (C' t j) → ℤˣ},
      HasCarriedSigns id (C' t i) (C' t j) χ' ε' (C₂' t i) (C₂' t j) χ₂' →
      χ'.disc (x := intersectionImage (H.image_torus t i) (H.image_torus t j) x)
        (x' := intersectionImage (H.image_torus t i) (H.image_torus t j) y)
        (classImage (H.image_torus t i) (H.image_torus t j) rfl rfl φ) = χ.disc φ →
      χ₂'.disc (x := intersectionImage (H₂.image_torus t i) (H₂.image_torus t j) x₂)
        (x' := intersectionImage (H₂.image_torus t i) (H₂.image_torus t j) y₂)
        (classImage (H₂.image_torus t i) (H₂.image_torus t j) rfl rfl φ₂) = χ₂.disc φ₂ →
      ε' (intersectionImage (H.image_torus t i) (H.image_torus t j) x) *
        ε' (intersectionImage (H.image_torus t i) (H.image_torus t j) y) = ε x * ε y := by
  have hf := H.areCrossing.isSmoothFamily
  have hc := H.areCrossing.crosses i j hij
  obtain ⟨F, hF⟩ := exists_framedTori (hf i).1 (hf j).1 hc (hf i).2 (hf j).2
  have him : ∀ t k, torus (range ∘ C₂ k) = torus (range ∘ C k) →
      torus (range ∘ C₂' t k) = torus (range ∘ C' t k) := fun t k e => by
    rw [← H.image_torus, ← H₂.image_torus, e]
  filter_upwards [eventually_sign_eq H hij ht ht' φ, eventually_sign_eq H₂ hij (by rwa [hi, hj])
    (fun t => by rw [him t i hi, him t j hj]; exact ht' t) φ₂, ht]
    with t e e₂ hJ χ' χ₂' ε' h' hχ hχ₂
  obtain ⟨b, hb⟩ := hJ.exists_framing hF hr
  have hf' := (H.areCrossing' t).isSmoothFamily
  have hc' := (H.areCrossing' t).crosses i j hij
  have hf₂ := H₂.areCrossing.isSmoothFamily
  have hc₂ := H₂.areCrossing.crosses i j hij
  have hf₂' := (H₂.areCrossing' t).isSmoothFamily
  have hc₂' := (H₂.areCrossing' t).crosses i j hij
  have e₀ := h₀.sign_eq hJ hr hr₂ hb (hf i) (hf j) hc (hf₂ i) (hf₂ j) hc₂
  have e' := h'.sign_eq (ht' t) (x := intersectionImage (H.image_torus t i) (H.image_torus t j) x)
    (y := intersectionImage (H.image_torus t i) (H.image_torus t j) y)
    (x' := intersectionImage (H₂.image_torus t i) (H₂.image_torus t j) x₂)
    (y' := intersectionImage (H₂.image_torus t i) (H₂.image_torus t j) y₂)
    (isOver_pushRep (H.image_torus t i) (H.image_torus t j) rfl rfl hr)
    (isOver_pushRep (H₂.image_torus t i) (H₂.image_torus t j) rfl rfl hr₂)
    ((operator_pushRep (intertwines_pullbackPath (Φ t) _) r).symm ▸ hb) (hf' i) (hf' j) hc' (hf₂' i)
    (hf₂' j) hc₂'
  rw [e (hf i) (hf j) hc (hf' i) (hf' j) hc' hr hb, e₂ (hf₂ i) (hf₂ j) hc₂ (hf₂' i) (hf₂' j) hc₂'
    hr₂ hb, e₀, hχ, hχ₂] at e'
  have hs : (discOrientation (hf i) (hf j) hc).sign φ (pullbackPath (Φ t) (complexPath _ _)) r b ≠
      0 := by
    rcases (discOrientation (hf i) (hf j) hc).sign_eq_one_or φ _ r b hJ hr hb with e | e <;>
      rw [e] <;> decide
  refine Units.ext (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (χ.disc φ).ne_zero
    (χ₂.disc φ₂).ne_zero) hs) ?_)
  push_cast
  linear_combination -e'

end Signs

end RefinedNotions.SignedNaturality
