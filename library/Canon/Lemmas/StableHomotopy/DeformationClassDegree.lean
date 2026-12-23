import Canon.Lemmas.StableHomotopy.CharacterSequence
import Canon.Lemmas.StableHomotopy.ComparisonClass
import Canon.Lemmas.StableHomotopy.DiscreteTorsion
import Canon.Lemmas.StableHomotopy.FiberLift
import Canon.Lemmas.StableHomotopy.SignTwistPeriod

/-!
# Vanishing in the top degree for deformation classes of discrete theories

The homomorphism that the bulk of a stable class gives from `π_d MTH^β`, `d = n + 1`, to `ℂ` is
negated by the involution. When the class comes from a discrete theory it vanishes on the image of
`Σⁿ MTH_n^β`; when the fibre of that map has only fixed classes in degree `n` it is trivial, and
the stable class is zero on `π_d`.

## Main statements

* `GSpectrum.hom_eq_one_of_fixed_fiber`: the homomorphism is trivial.
* `SymmetryType.Stabilization.ReflectionLift.homotopyGroupMap_eq_one_of_mem_spanDeformationClasses_of_fixed`:
  the stable class is zero on `π_{n+1}`.
-/

noncomputable section

open CategoryTheory
open SequentialSpectrum (hoHomotopyGroupCommGrp)

namespace GSpectrum

/-- A class of equivariant maps commutes with the actions on homotopy groups. -/
theorem hoForget_map_actMap {G : Type} [Group G] [TopologicalSpace G] {X Y : GSpectrum.{0} G}
    (w : BorelHomotopyClasses X Y) (g : G) (k : ℤ) (c : X.toSequentialSpectrum.homotopyGroup k) :
    ((hoHomotopyGroupCommGrp k).map (hoForget.map w)).hom
        (SequentialSpectrum.Hom.homotopyGroupMap (X.actMap g) k c) =
      SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap g) k
        (((hoHomotopyGroupCommGrp k).map (hoForget.map w)).hom c) := by
  obtain ⟨ρ, rfl⟩ := Roof.exists_toHom_eq w
  obtain ⟨a, rfl⟩ := (ρ.back_mem k).2 c
  have key : ∀ a, ((hoHomotopyGroupCommGrp k).map (hoForget.map ρ.toHom)).hom
      (ρ.back.hom.homotopyGroupMap k a) = ρ.fwd.hom.homotopyGroupMap k a := fun a => by
    have h : (toBorelHomotopyCategory G).map ρ.back ≫ ρ.toHom =
        (toBorelHomotopyCategory G).map ρ.fwd :=
      (Localization.Construction.wIso ρ.back ρ.back_mem).hom_inv_id_assoc _
    have e := congrArg (fun v : BorelHomotopyClasses ρ.apex Y =>
      ((hoHomotopyGroupCommGrp k).map (hoForget.map v)).hom a) h
    rw [Functor.map_comp] at e
    exact (SequentialSpectrum.map_comp_hom_apply (F := hoHomotopyGroupCommGrp k)
      (hoForget.map ((toBorelHomotopyCategory G).map ρ.back)) _ a).symm.trans e
  have hnat : ∀ {A B : GSpectrum.{0} G} (f : A ⟶ B) (z : A.toSequentialSpectrum.homotopyGroup k),
      f.hom.homotopyGroupMap k (SequentialSpectrum.Hom.homotopyGroupMap (A.actMap g) k z) =
        SequentialSpectrum.Hom.homotopyGroupMap (B.actMap g) k (f.hom.homotopyGroupMap k z) :=
    fun {A B} f z => by
      rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp,
        ← SequentialSpectrum.Hom.homotopyGroupMap_comp]
      exact congrArg (fun φ => SequentialSpectrum.Hom.homotopyGroupMap φ k z)
        (SequentialSpectrum.hom_ext fun n x => f.hom_act n g x)
  refine (congrArg _ (hnat ρ.back a).symm).trans ((key _).trans ((hnat ρ.fwd a).trans ?_))
  exact congrArg _ (key a).symm

/-- Homotopy groups of a composite class of equivariant maps. -/
theorem hoForget_map_comp_apply {G : Type} [Group G] [TopologicalSpace G] {X Y Z : GSpectrum.{0} G}
    (a : BorelHomotopyClasses X Y) (b : BorelHomotopyClasses Y Z) (k : ℤ)
    (v : X.toSequentialSpectrum.homotopyGroup k) :
    ((hoHomotopyGroupCommGrp k).map (hoForget.map (a ≫ b))).hom v =
      ((hoHomotopyGroupCommGrp k).map (hoForget.map b)).hom
        (((hoHomotopyGroupCommGrp k).map (hoForget.map a)).hom v) := by
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- A homomorphism to `ℂ` from `π_{k+1}` that the involution inverts is trivial when it vanishes
on the image of a map whose fibre has only fixed classes in degree `k`. -/
theorem hom_eq_one_of_fixed_fiber {X Y : GSpectrum.{0} ℤˣ} (φ : X ⟶ Y) (k d : ℤ) (hd : d = k + 1)
    (hfix : ∀ x : (fiber φ).toSequentialSpectrum.homotopyGroup k,
      SequentialSpectrum.Hom.homotopyGroupMap ((fiber φ).actMap (-1)) k x = x)
    (F : Y.toSequentialSpectrum.homotopyGroup d →* Multiplicative ℂ)
    (hneg : ∀ z, F (SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) d z) = (F z)⁻¹)
    (h₀ : ∀ v, F (φ.hom.homotopyGroupMap d v) = 1) : ∀ z, F z = 1 := by
  subst hd
  intro z
  let z' := SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) (k + 1) z
  have hb : SequentialSpectrum.fiberBoundary φ.hom k (z' * z⁻¹) = 1 := by
    have e : SequentialSpectrum.fiberBoundary φ.hom k z' =
        SequentialSpectrum.fiberBoundary φ.hom k z := by
      refine Eq.trans ?_ (hfix _)
      refine Eq.symm ((congrArg (fun f => SequentialSpectrum.Hom.homotopyGroupMap f k
        (SequentialSpectrum.fiberBoundary φ.hom k z))
        (show (fiber φ).actMap (-1) = φ.fiberAct (-1) from
          SequentialSpectrum.hom_ext fun _ _ => rfl)).trans ?_)
      exact SequentialSpectrum.homotopyGroupMap_fiberMap_fiberBoundary k _ _ _ z
    rw [map_mul, map_inv, e, mul_inv_cancel]
  obtain ⟨v, hv⟩ := SequentialSpectrum.exists_homotopyGroupMap_eq_of_fiberBoundary φ.hom k _ hb
  have h := h₀ v
  rw [hv, map_mul, map_inv, hneg, ← mul_inv, inv_eq_one] at h
  refine Multiplicative.toAdd.injective ?_
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_mul, toAdd_one] at h'
  rw [toAdd_one]
  exact add_self_eq_zero.1 h'

/-- A class of maps is trivial one degree up when its image under `X ↦ Ω^σ X` is trivial. -/
theorem homotopyGroupMap_eq_one_of_hoSignLoop {A B : SequentialSpectrum.{0}}
    (p : SequentialSpectrum.HomotopyClasses A B) (k : ℤ)
    (hp : ∀ z, ((hoHomotopyGroupCommGrp k).map (hoForget.map (hoSignLoop.map p))).hom z = 1)
    (z : A.homotopyGroup (k + 1)) : ((hoHomotopyGroupCommGrp (k + 1)).map p).hom z = 1 := by
  refine (SequentialSpectrum.loopMulEquiv B k).injective (Eq.trans ?_ (map_one _).symm)
  rw [SequentialSpectrum.loopMulEquiv_map]
  refine Eq.trans ?_ (hp (SequentialSpectrum.loopMulEquiv A k z))
  have h := Functor.congr_hom (Localization.Construction.uniq
    (hoSignLoop ⋙ hoForget) SequentialSpectrum.hoLoop rfl) p
  refine congrArg (fun φ : SequentialSpectrum.HomotopyClasses A.loop B.loop =>
    ((hoHomotopyGroupCommGrp k).map φ).hom _) ?_
  exact (h.trans ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- A class into the twist of a spectrum with trivial action is trivial in the degree of an
injection into `ℂ` when it vanishes there after restriction along a map whose fibre has only
fixed classes one degree below. -/
theorem homotopyGroupMap_eq_one_of_fixed_fiber {X M C : GSpectrum.{0} ℤˣ}
    {Y : SequentialSpectrum.{0}} (φ : X ⟶ M) (k d : ℤ) (hd : d = k + 1)
    (hfix : ∀ x : (fiber φ).toSequentialSpectrum.homotopyGroup k,
      SequentialSpectrum.Hom.homotopyGroupMap ((fiber φ).actMap (-1)) k x = x)
    (w : BorelHomotopyClasses M (gammaTwist ((trivial ℤˣ).obj Y)))
    (i : gammaTwist ((trivial ℤˣ).obj Y) ⟶ C)
    (ι : C.toSequentialSpectrum.homotopyGroup d →* Multiplicative ℂ) (hι : Function.Injective ι)
    (hinj : Function.Injective (i.hom.homotopyGroupMap d))
    (h0 : (toBorelHomotopyCategory ℤˣ).map φ ≫ w ≫ (toBorelHomotopyCategory ℤˣ).map i = 0)
    (z : M.toSequentialSpectrum.homotopyGroup d) :
    ((hoHomotopyGroupCommGrp d).map (hoForget.map w)).hom z = 1 := by
  refine hinj (hι (Eq.trans ?_ ((congrArg ι (map_one _)).trans ι.map_one).symm))
  refine hom_eq_one_of_fixed_fiber φ k d hd hfix ((ι.comp (i.hom.homotopyGroupMap d)).comp
    ((hoHomotopyGroupCommGrp d).map (hoForget.map w)).hom) (fun c => ?_) (fun v => ?_) z
  · show ι (i.hom.homotopyGroupMap d _) = (ι (i.hom.homotopyGroupMap d _))⁻¹
    refine (congrArg (fun a => ι (i.hom.homotopyGroupMap d a))
      (hoForget_map_actMap w (-1) d c)).trans ?_
    refine (congrArg (fun a => ι (i.hom.homotopyGroupMap d a))
      (SequentialSpectrum.homotopyGroupMap_eq_inv_of_loopUnit_comp Y
        ((gammaTwist ((trivial ℤˣ).obj Y)).actMap (-1)) rfl d _)).trans ?_
    exact (congrArg ι (map_inv _ _)).trans (map_inv ι _)
  · show ι (i.hom.homotopyGroupMap d _) = 1
    refine (congrArg ι ?_).trans ι.map_one
    have e := congrArg (fun ψ : BorelHomotopyClasses X C =>
      ((hoHomotopyGroupCommGrp d).map (hoForget.map ψ)).hom v) h0
    have z₀ : ((hoHomotopyGroupCommGrp d).map
        (hoForget.map (0 : BorelHomotopyClasses X C))).hom v = 1 := by
      rw [Functor.map_zero]
      exact SequentialSpectrum.hoHomotopyGroupCommGrp_map_zero
        (SequentialSpectrum.toHomotopyCategory.obj X.toSequentialSpectrum)
        (SequentialSpectrum.toHomotopyCategory.obj C.toSequentialSpectrum) d v
    refine Eq.trans ?_ (e.trans z₀)
    exact ((hoForget_map_comp_apply ((toBorelHomotopyCategory ℤˣ).map φ) _ d v).trans
      (hoForget_map_comp_apply w ((toBorelHomotopyCategory ℤˣ).map i) d _)).symm

/-- The positive part of a class of maps of spans is trivial one degree up when the bulk part is
trivial and the leg to the positive part is onto. -/
theorem homotopyGroupMap_eq_one_of_square {B M T : GSpectrum.{0} ℤˣ}
    {A Y : SequentialSpectrum.{0}} (incl : B ⟶ M) (proj : B ⟶ signLoopFunctor.obj A) (d : ℤ)
    (hproj : Function.Surjective (proj.hom.homotopyGroupMap d)) (w : BorelHomotopyClasses M T)
    (q : T ⟶ signLoopFunctor.obj Y) (p : SequentialSpectrum.HomotopyClasses A Y)
    (h : (toBorelHomotopyCategory ℤˣ).map proj ≫ hoSignLoop.map p =
      (toBorelHomotopyCategory ℤˣ).map incl ≫ w ≫ (toBorelHomotopyCategory ℤˣ).map q)
    (hw : ∀ z, ((hoHomotopyGroupCommGrp d).map (hoForget.map w)).hom z = 1)
    (z : A.homotopyGroup (d + 1)) : ((hoHomotopyGroupCommGrp (d + 1)).map p).hom z = 1 := by
  refine homotopyGroupMap_eq_one_of_hoSignLoop p d (fun c => ?_) z
  obtain ⟨v, rfl⟩ := hproj c
  have e := congrArg (fun φ : BorelHomotopyClasses B (signLoopFunctor.obj Y) =>
    ((hoHomotopyGroupCommGrp d).map (hoForget.map φ)).hom v) h
  refine (hoForget_map_comp_apply ((toBorelHomotopyCategory ℤˣ).map proj) (hoSignLoop.map p) d
    v).symm.trans (e.trans ?_)
  exact (hoForget_map_comp_apply ((toBorelHomotopyCategory ℤˣ).map incl) _ d v).trans
    ((hoForget_map_comp_apply w ((toBorelHomotopyCategory ℤˣ).map q) d _).trans
      ((congrArg _ (hw _)).trans (map_one _)))

/-- A class is trivial in a degree when its suspension, read through a map out of the suspension
of its source, is trivial one degree up. -/
theorem homotopyGroupMap_eq_one_of_suspension {X X' Y : SequentialSpectrum.{0}}
    (sh : X.suspension ⟶ X') (p : SequentialSpectrum.HomotopyClasses X' Y.suspension)
    (u : SequentialSpectrum.HomotopyClasses X Y)
    (h : SequentialSpectrum.toHomotopyCategory.map sh ≫ p = SequentialSpectrum.hoSuspension.map u)
    (d : ℤ) (hp : ∀ z, ((hoHomotopyGroupCommGrp (d + 1)).map p).hom z = 1)
    (b : X.homotopyGroup d) : ((hoHomotopyGroupCommGrp d).map u).hom b = 1 := by
  refine (SequentialSpectrum.suspensionHomotopyGroupEquiv Y d).injective
    (Eq.trans ?_ (map_one _).symm)
  refine (SequentialSpectrum.hoHomotopyGroupCommGrp_map_hoSuspension d u b).symm.trans ?_
  refine (congrArg (fun φ : SequentialSpectrum.HomotopyClasses X.suspension Y.suspension =>
    ((hoHomotopyGroupCommGrp (d + 1)).map φ).hom (X.suspensionHomotopyGroupEquiv d b)) h.symm).trans
      ?_
  exact (SequentialSpectrum.map_comp_hom_apply (F := hoHomotopyGroupCommGrp (d + 1))
    (SequentialSpectrum.toHomotopyCategory.map sh) p _).trans (hp _)

/-- The bulk part of a class of maps of spans vanishes on the restriction after an inclusion,
when the restricted class factors through the homotopy fibre. -/
theorem map_bulk_comp_toBulk_comp_eq_zero {X X' T : PositivitySpan signLoopFunctor}
    {F C : GSpectrum.{0} ℤˣ} (δ : BorelHomotopyClasses F T.bulk) (i : T.bulk ⟶ C)
    (hE : ∀ (A : GSpectrum.{0} ℤˣ) (φ : BorelHomotopyClasses A T.bulk),
      (∃ G : BorelHomotopyClasses A F, G ≫ δ = φ) ↔
        φ ≫ (toBorelHomotopyCategory ℤˣ).map i = 0)
    (r : X' ⟶ X) (y : PositivitySpan.Classes (borelWeakEquivalences ℤˣ)
      SequentialSpectrum.weakEquivalences X T)
    (hx : PositivitySpan.restrict r y ∈ PositivitySpan.bulkImage (X := X') (Y := T) δ) :
    (toBorelHomotopyCategory ℤˣ).map (PositivitySpan.Hom.bulk r) ≫ PositivitySpan.toBulk y ≫
      (toBorelHomotopyCategory ℤˣ).map i = 0 :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (toBorelHomotopyCategory ℤˣ).map i)
      (PositivitySpan.toBulk_restrict r y).symm)).trans ((hE _ _).1 hx)

end GSpectrum

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift) {J : SequentialSpectrum.{0}}

/-- A stable class that gives a deformation class of discrete theories is zero on `π_{n+1}`,
granted that the involution fixes the classes of degree `n` of the fibre of
`Σⁿ MTH_n^β → MTH^β`. -/
theorem homotopyGroupMap_eq_one_of_mem_spanDeformationClasses_of_fixed
    (hproj : GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.proj)
    (hfix : ∀ a : (GSpectrum.fiber L.stageToStableSpan.bulk).toSequentialSpectrum.homotopyGroup
        ((m + 1 + 0 : ℕ) : ℤ),
      SequentialSpectrum.Hom.homotopyGroupMap
          ((GSpectrum.fiber L.stageToStableSpan.bulk).actMap (-1)) ((m + 1 + 0 : ℕ) : ℤ) a = a)
    {u : SequentialSpectrum.HomotopyClasses T.madsenTillmann
      (SequentialSpectrum.suspension^[m + 1 + 1] J)}
    {x : L.SpanTheoryClasses J} (hu : L.IsSpanComparisonClass u x)
    {E : GSpectrum.RealExponentialSequence J (m + 1 + 1)} (hx : x ∈ L.SpanDeformationClasses E)
    (b : T.madsenTillmann.homotopyGroup ((m + 1 + 1 : ℕ) : ℤ)) :
    ((hoHomotopyGroupCommGrp ((m + 1 + 1 : ℕ) : ℤ)).map u).hom b = 1 := by
  obtain ⟨y, hy, rfl⟩ := L.isSpanComparisonClass_iff.1 hu
  obtain ⟨C, i, hi, hE⟩ := E.exists_inclusion_iff
  let Q := GSpectrum.toBorelHomotopyCategory.{0} ℤˣ
  let Y := SequentialSpectrum.suspension^[m + 1 + 1] J
  let d : ℤ := ((m + 1 + 1 : ℕ) : ℤ)
  let π := hoHomotopyGroupCommGrp.{0} d
  let w : GSpectrum.BorelHomotopyClasses L.stableSpan.bulk
      (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj Y)) := PositivitySpan.toBulk y
  have hw0 : Q.map L.stageToStableSpan.bulk ≫ w ≫ Q.map i = 0 :=
    GSpectrum.map_bulk_comp_toBulk_comp_eq_zero (T := targetSpan Y) E.toContinuous i hE
      L.stageToStableSpan y hx
  obtain ⟨-, -, ι, hι, -, hinj, -⟩ := hi
  -- the bulk is trivial in degree `d`
  have hw : ∀ z, (π.map (GSpectrum.hoForget.map w)).hom z = 1 :=
    GSpectrum.homotopyGroupMap_eq_one_of_fixed_fiber L.stageToStableSpan.bulk
      ((m + 1 + 0 : ℕ) : ℤ) d (by simp only [d]; push_cast; ring)
      hfix w i ι hι.1 hinj hw0
  -- so is the positive part one degree up
  obtain ⟨c, h₁, h₂⟩ := PositivitySpan.exists_boundary (WC := GSpectrum.borelWeakEquivalences ℤˣ)
    (F := GSpectrum.signLoopFunctor) (fun _ _ f hf =>
      (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts (GSpectrum.signLoopFunctor.map f)
        ((SequentialSpectrum.weakEquivalences_loopMap_iff f).2 hf)) y
  have hc : Q.map L.stableSpan.proj ≫ GSpectrum.hoSignLoop.map (PositivitySpan.toPositive y) =
      Q.map L.stableSpan.incl ≫ w ≫ Q.map (gammaTwistToSignLoop Y) :=
    h₂.symm.trans ((congrArg (· ≫ Q.map (gammaTwistToSignLoop Y)) (show c =
      Q.map L.stableSpan.incl ≫ w from (h₁.trans
        ((congrArg (c ≫ ·) (Q.map_id _)).trans (Category.comp_id c))).symm)).trans
          (Category.assoc _ _ _))
  have hp := GSpectrum.homotopyGroupMap_eq_one_of_square L.stableSpan.incl L.stableSpan.proj d
    (hproj d).2 w (gammaTwistToSignLoop Y) (PositivitySpan.toPositive y) hc hw
  exact GSpectrum.homotopyGroupMap_eq_one_of_suspension T.madsenTillmannShift
    (PositivitySpan.toPositive y) u hy d hp b

end SymmetryType.Stabilization.ReflectionLift
