import Canon.Lemmas.CategoryTheory.PositivitySpanSquares
import Canon.Lemmas.StableHomotopy.DeformationClassDegree
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.SpanTheories
import Canon.Lemmas.StableHomotopy.ThomSphere

/-!
# Positive components over a bulk that the reflection fixes

When a group `Γ` over `{±1}` has an element of sign `-1` that acts trivially on the frames and is
central,
the reflection of the Thom spectrum is homotopic to the identity. On the other hand it reverses
the loops in the twist of a target. So a class of maps of spans out of such a bulk has a positive
component of order two on homotopy groups: a theory with reflection structure on unoriented
manifolds takes real values.

## Main statements

* `StiefelThom.homotopyGroupMap_actMap_eq_self`: the reflection fixes the homotopy groups.
* `PositivitySpan.toPositive_sq_eq_one`: the positive component is of order two.
-/

open CategoryTheory
open SequentialSpectrum (hoHomotopyGroupCommGrp)

noncomputable section

namespace StiefelThom

/-- An element of sign `-1` that moves no frame and has central image in `Γ'` makes the reflection
of the Thom spectrum over `EΓ' × {±1}` act trivially on homotopy groups. -/
theorem homotopyGroupMap_actMap_eq_self {Γ Γ' : Type} [Group Γ] [Group Γ'] [TopologicalSpace Γ']
    [IsTopologicalGroup Γ'] {m n : ℕ} (ε : Γ →* ℤˣ)
    (ρ : Γ →* Matrix.orthogonalGroup (Fin m) ℝ) (φ : Γ →* Γ') {γ₀ : Γ} (hε : ε γ₀ = -1)
    (hρ : ρ γ₀ = 1) (hc : ∀ g, Commute (φ γ₀) g) (c : Bool) (k : ℤ)
    (z : (reflectionSpectrum ε ρ φ c n).toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap ((reflectionSpectrum ε ρ φ c n).actMap (-1)) k z =
      z := by
  let P := ReflectionJoin ε φ
  let f : P → P := fun p => (φ γ₀ • p.1, p.2)
  have hfc : Continuous f := (continuous_fst.const_smul (φ γ₀)).prodMk continuous_snd
  have hf : ∀ (γ : Γ) (p : P), f (γ • p) = MonoidHom.id Γ γ • f p := fun γ p => Prod.ext
    (show φ γ₀ • φ γ • p.1 = φ γ • φ γ₀ • p.1 by rw [← mul_smul, (hc _).eq, mul_smul]) rfl
  obtain ⟨h, hhc, hh, h0, h1⟩ := MilnorJoin.exists_equivariant_homotopy (MonoidHom.id Γ')
    (P := MilnorJoin.Point Γ') (f₀ := fun e => φ γ₀ • e) (f₁ := id)
    (continuous_id.const_smul (φ γ₀)) continuous_id
    (fun g e => by rw [← mul_smul, (hc g).eq, mul_smul]; rfl) fun _ _ => rfl
  let h' : P × unitInterval → P := fun a => (h (a.1.1, a.2), a.1.2)
  have hh' : ∀ (r : unitInterval) (γ : Γ) (p : P), h' (γ • p, r) = MonoidHom.id Γ γ • h' (p, r) :=
    fun r γ p => Prod.ext (hh r (φ γ) p.1) rfl
  have e := (spectrumMapHomotopy (n := n) (ρ := ρ) (ρ' := ρ) (φ := MonoidHom.id Γ) (fun _ => rfl)
    hh' ((hhc.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)
    hf hfc (f₁ := id) (fun _ _ => rfl) continuous_id
    (fun p => Prod.ext (h0 p.1) rfl) (fun p => Prod.ext (h1 p.1) rfl) c).eq_in_ho
  have i₀ : (reflectionSpectrum ε ρ φ c n).actMap (-1) =
      spectrumMap (n := n) (φ := MonoidHom.id Γ) (fun _ => rfl) hf hfc c := by
    refine SequentialSpectrum.hom_ext fun q y => ?_
    induction y using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · refine (Space.mk_smul γ₀ (Disc.map (ReflectionJoin.translate ε φ (-1)) x)).symm.trans
          (congrArg (Space.mk ρ) (Subtype.ext (Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl))))
        · show ε γ₀ * (-1 * x.1.1.2) = x.1.1.2
          rw [hε, ← mul_assoc, Int.units_mul_self, one_mul]
        · show x.1.2.1 * (ρ γ₀⁻¹ : Matrix (Fin m) (Fin m) ℝ) = x.1.2.1
          rw [map_inv, hρ, inv_one, OneMemClass.coe_one, Matrix.mul_one]
      · rfl
  have i₁ : spectrumMap (P := P) (P' := P) (n := n) (φ := MonoidHom.id Γ) (ρ := ρ) (ρ' := ρ)
      (fun _ => rfl) (f := id) (fun _ _ => rfl) continuous_id c = 𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun q y => ?_
    induction y using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  rw [i₁] at e
  have key : ∀ {Y : SequentialSpectrum.{0}} (g : Y ⟶ Y) (w : Y.homotopyGroup k),
      SequentialSpectrum.toHomotopyCategory.map g = SequentialSpectrum.toHomotopyCategory.map (𝟙 Y) →
        g.homotopyGroupMap k w = w := fun {Y} g w hg => by
    rw [← SequentialSpectrum.hoHomotopyGroup_map, hg]
    simp only [CategoryTheory.Functor.map_id]
    rfl
  exact (congrArg (fun g => SequentialSpectrum.Hom.homotopyGroupMap g k z) i₀).trans (key _ z e)

end StiefelThom

namespace PositivitySpan

open SymmetryType.Stabilization in
/-- The positive component of a class into the span of a target is of order two on homotopy
groups, when the leg to the positive object is onto and the reflection fixes the homotopy of the
bulk. -/
theorem toPositive_sq_eq_one {X : PositivitySpan GSpectrum.signLoopFunctor} (k : ℤ)
    (hX : Function.Surjective (X.proj.hom.homotopyGroupMap k))
    (hfix : ∀ v : X.bulk.toSequentialSpectrum.homotopyGroup k,
      SequentialSpectrum.Hom.homotopyGroupMap (X.bulk.actMap (-1)) k v = v)
    {Y : SequentialSpectrum.{0}}
    (x : Classes (GSpectrum.borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences X
      (targetSpan Y))
    (z : X.positive.homotopyGroup (k + 1)) :
    ((hoHomotopyGroupCommGrp (k + 1)).map (toPositive x)).hom z *
      ((hoHomotopyGroupCommGrp (k + 1)).map (toPositive x)).hom z = 1 := by
  let Q := GSpectrum.toBorelHomotopyCategory.{0} ℤˣ
  obtain ⟨b, h₁, h₂⟩ := exists_boundary (WC := GSpectrum.borelWeakEquivalences ℤˣ)
    (F := GSpectrum.signLoopFunctor) (fun _ _ f hf =>
      (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts (GSpectrum.signLoopFunctor.map f)
        ((SequentialSpectrum.weakEquivalences_loopMap_iff f).2 hf)) x
  have hb : b = Q.map X.incl ≫ toBulk x :=
    (h₁.trans ((congrArg (b ≫ ·) (Q.map_id _)).trans (Category.comp_id b))).symm
  subst hb
  let p := toPositive x
  let T := GSpectrum.signLoopFunctor.obj Y.suspension
  obtain ⟨v, hv⟩ := hX (SequentialSpectrum.loopMulEquiv X.positive k z)
  let π := hoHomotopyGroupCommGrp.{0} k
  let a := (π.map (GSpectrum.hoForget.map (GSpectrum.hoSignLoop.map p))).hom
    (X.proj.hom.homotopyGroupMap k v)
  have ha : a = (π.map (GSpectrum.hoForget.map (toBulk x ≫ Q.map (gammaTwistToSignLoop Y)))).hom
      (X.incl.hom.homotopyGroupMap k v) := by
    refine (GSpectrum.hoForget_map_comp_apply (Q.map X.proj) _ k v).symm.trans ?_
    refine (congrArg (fun φ : GSpectrum.BorelHomotopyClasses X.boundary T =>
      (π.map (GSpectrum.hoForget.map φ)).hom v) (h₂.symm.trans (Category.assoc _ _ _))).trans ?_
    exact GSpectrum.hoForget_map_comp_apply (Q.map X.incl) _ k v
  have hfixed : SequentialSpectrum.Hom.homotopyGroupMap (T.actMap (-1)) k a = a := by
    rw [ha, ← GSpectrum.hoForget_map_actMap]
    exact congrArg _ (hfix _)
  have hinv : SequentialSpectrum.Hom.homotopyGroupMap (T.actMap (-1)) k a = a⁻¹ := by
    refine (congrArg (fun f => SequentialSpectrum.Hom.homotopyGroupMap f k a)
      (show T.actMap (-1) = SequentialSpectrum.loopInv Y.suspension from
        SequentialSpectrum.hom_ext fun n l => Path.ext (funext fun t => ?_))).trans
      (SequentialSpectrum.homotopyGroupMap_loopInv _ k a)
    show (show Path _ _ from l) (GSpectrum.signReflection (-1) t) =
      (show Path _ _ from l) (unitInterval.symm t)
    rfl
  have hsq : a * a = 1 := mul_eq_one_iff_eq_inv.2 (hfixed.symm.trans hinv)
  have hloop : SequentialSpectrum.loopMulEquiv Y.suspension k
      (((hoHomotopyGroupCommGrp (k + 1)).map p).hom z) = a := by
    refine (SequentialSpectrum.loopMulEquiv_map k p z).trans ?_
    refine (congrArg _ hv.symm).trans ?_
    have h := Functor.congr_hom (Localization.Construction.uniq
      (GSpectrum.hoSignLoop ⋙ GSpectrum.hoForget) SequentialSpectrum.hoLoop rfl) p
    exact congrArg (fun φ : SequentialSpectrum.HomotopyClasses X.positive.loop Y.suspension.loop =>
      (π.map φ).hom _) (h.trans ((Category.id_comp _).trans (Category.comp_id _))).symm
  refine (SequentialSpectrum.loopMulEquiv Y.suspension k).injective ?_
  exact ((SequentialSpectrum.loopMulEquiv Y.suspension k).map_mul _ _).trans
    (((congrArg₂ (· * ·) hloop hloop).trans hsq).trans
      (SequentialSpectrum.loopMulEquiv Y.suspension k).map_one.symm)

end PositivitySpan
