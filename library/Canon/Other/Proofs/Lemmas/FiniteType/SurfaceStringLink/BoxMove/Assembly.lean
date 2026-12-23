import Canon.Other.Proofs.FiniteType.Clasper.AkEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Levels
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Monoid
import Canon.Other.Proofs.Lemmas.GroupTheory.CentralLevels
import Mathlib.Algebra.Group.Units.Defs

/-!
# String links in a surface up to A_k-equivalence from a slab map

If all string links come from tangles in a slab through a slab map that carries congruence of
a large enough weight into `A_k`-equivalence, and box moves act up to heavier moves as composition
with a string link on either side, then the classes form a finitely generated nilpotent group
under composition.

## Main statements

* `Canon.SurfaceStringLink.exists_group_of_slabMap`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {n h k : ℕ}
  {x : Fin n → S}

open SlabTangle in
/-- The classes of string links up to `A_k`-equivalence form a finitely generated nilpotent group
under composition, once a slab map relates them to congruence of tangles. -/
theorem exists_group_of_slabMap (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x)
    (F : SlabMap o x h)
    (hcong : ∀ a a' b b' c c' : SurfaceStringLink I x, a.IsComposite b c →
      a'.IsComposite b' c' → a.toProperLink.IsAkEquivalent o k a'.toProperLink →
      b.toProperLink.IsAkEquivalent o k b'.toProperLink →
      c.toProperLink.IsAkEquivalent o k c'.toProperLink)
    (himage : ∀ γ, ∃ L, F.IsImage γ L)
    (hsurj : ∀ L : SurfaceStringLink I x, ∃ γ L', F.IsImage γ L' ∧ L.IsIsotopic L')
    {K : ℕ} (hsound : ∀ w, K ≤ w → ∀ γ γ' L L', F.IsImage γ L → F.IsImage γ' L' →
      IsCongruent w γ γ' → L.toProperLink.IsAkEquivalent o k L'.toProperLink)
    (hsymm : ∀ w (γ γ' : SlabTangle n h), IsBoxMove w γ γ' →
      ∃ δ : SlabTangle n h, δ.IsIsotopic γ ∧ IsBoxMove w γ' δ)
    (hbase : ∀ γ γ' : SlabTangle n h, IsCongruent 1 γ γ')
    (hmain : ∀ N (d : MoveData n h N) γ γ' δ δ', SlabTangle.IsIsotopic γ δ →
      IsDataMove d γ γ' → IsDataMove d δ δ' → IsCongruent (d.weight + 1) γ' δ')
    (htrans : ∀ N (d : MoveData n h N) γ γ', IsDataMove d γ γ' →
      ∀ δ, ∃ δ', IsDataMove d δ δ')
    (htop : ∀ N (d : MoveData n h N), ∃ c : SurfaceStringLink I x, ∀ γ γ', IsDataMove d γ γ' →
      ∃ γ₀ δ₀ δ L L', SlabTangle.IsIsotopic γ₀ γ ∧ IsDataMove d γ₀ δ₀ ∧
        IsCongruent (d.weight + 1) δ₀ δ ∧ F.IsImage γ L ∧ F.IsImage δ L' ∧ L.IsComposite c L')
    (hbot : ∀ N (d : MoveData n h N), ∃ c : SurfaceStringLink I x, ∀ γ γ', IsDataMove d γ γ' →
      ∃ γ₀ δ₀ δ L L', SlabTangle.IsIsotopic γ₀ γ ∧ IsDataMove d γ₀ δ₀ ∧
        IsCongruent (d.weight + 1) δ₀ δ ∧ F.IsImage γ L ∧ F.IsImage δ L' ∧ c.IsComposite L L') :
    ∃ _ : Group (Quot fun γ γ' : SurfaceStringLink I x =>
        γ.toProperLink.IsAkEquivalent o k γ'.toProperLink),
      (∀ γ γ' γ'' : SurfaceStringLink I x, γ.IsComposite γ' γ'' →
        (Quot.mk _ γ * Quot.mk _ γ' : Quot fun g g' : SurfaceStringLink I x =>
            g.toProperLink.IsAkEquivalent o k g'.toProperLink) = Quot.mk _ γ'') ∧
      Group.IsNilpotent (Quot fun g g' : SurfaceStringLink I x =>
        g.toProperLink.IsAkEquivalent o k g'.toProperLink) ∧
      Group.FG (Quot fun g g' : SurfaceStringLink I x =>
        g.toProperLink.IsAkEquivalent o k g'.toProperLink) := by
  let r : SurfaceStringLink I x → SurfaceStringLink I x → Prop :=
    fun g g' => g.toProperLink.IsAkEquivalent o k g'.toProperLink
  have hiso : ∀ {a b : SurfaceStringLink I x}, a.IsIsotopic b → r a b := fun h =>
    .rel _ _ (Or.inr h)
  have hr : ∀ a : SurfaceStringLink I x, r a a := fun a => .refl _
  choose comp hcomp using exists_isComposite hx hxi (I := I) (x := x)
  have hmul : ∀ {a b c : SurfaceStringLink I x}, a.IsComposite b c →
      Quot.mk r (comp a b) = Quot.mk r c := fun {a b c} hc =>
    Quot.sound (hcong a a b b _ c (hcomp a b) hc (hr a) (hr b))
  obtain ⟨e, he⟩ := exists_isTrivial hx hxi (I := I) (x := x)
  let mul : Quot r → Quot r → Quot r := Quot.lift₂ (fun a b => Quot.mk r (comp a b))
    (fun a b b' hb => Quot.sound (hcong a a b b' _ _ (hcomp a b) (hcomp a b') (hr a) hb))
    fun a a' b ha => Quot.sound (hcong a a' b b _ _ (hcomp a b) (hcomp a' b) ha (hr b))
  let monoid : Monoid (Quot r) :=
    { mul := mul
      one := Quot.mk r e
      mul_assoc := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
        exact Quot.sound (hiso (IsComposite.assoc hx hxi (hcomp a b) (hcomp _ c) (hcomp b c)
          (hcomp a _)))
      one_mul := by rintro ⟨a⟩; exact hmul (he.isComposite_left hx hxi a)
      mul_one := by rintro ⟨a⟩; exact hmul (he.isComposite_right hx hxi a) }
  choose img himg using himage
  let cls : SlabTangle n h → Quot r := fun γ => Quot.mk r (img γ)
  have hcls : ∀ {γ L}, F.IsImage γ L → cls γ = Quot.mk r L := fun {γ L} hL =>
    Quot.sound (hsound K le_rfl γ γ _ L (himg γ) hL (.refl _))
  have hsurjcls : Function.Surjective cls := by
    rintro ⟨L⟩
    obtain ⟨γ, L', hγ, hL⟩ := hsurj L
    exact ⟨γ, (hcls hγ).trans (Quot.sound (hiso hL)).symm⟩
  have hside : ∀ N (d : MoveData n h N) γ γ' γ₀ δ₀ δ, SlabTangle.IsIsotopic γ₀ γ →
      IsDataMove d γ γ' → IsDataMove d γ₀ δ₀ → IsCongruent (d.weight + 1) δ₀ δ →
      IsCongruent (d.weight + 1) γ' δ := fun N d γ γ' γ₀ δ₀ δ hi hd hd₀ hc =>
    .trans _ _ _ (hmain N d γ γ' γ₀ δ₀ (.symm _ _ hi) hd hd₀) hc
  obtain ⟨C, hfin, htopC, hgen, hinv, hcomm⟩ := exists_central_levels (cls := cls) (k := K)
    hsurjcls (fun w hw γ γ' hc => Quot.sound (hsound w hw γ γ' _ _ (himg γ) (himg γ') hc))
    hsymm hbase htrans
    (fun N d => by
      obtain ⟨c, hc⟩ := htop N d
      refine ⟨Quot.mk r c, fun γ γ' hd => ?_⟩
      obtain ⟨γ₀, δ₀, δ, L, L', hi, hd₀, hcg, hL, hL', hcp⟩ := hc γ γ' hd
      exact ⟨δ, hside N d γ γ' γ₀ δ₀ δ hi hd hd₀ hcg,
        (hcls hL').trans ((hmul hcp).symm.trans
          (congrArg (fun q => mul q (Quot.mk r c)) (hcls hL).symm))⟩)
    fun N d => by
      obtain ⟨c, hc⟩ := hbot N d
      refine ⟨Quot.mk r c, fun γ γ' hd => ?_⟩
      obtain ⟨γ₀, δ₀, δ, L, L', hi, hd₀, hcg, hL, hL', hcp⟩ := hc γ γ' hd
      exact ⟨δ, hside N d γ γ' γ₀ δ₀ δ hi hd hd₀ hcg,
        (hcls hL').trans ((hmul hcp).symm.trans (congrArg (mul (Quot.mk r c)) (hcls hL).symm))⟩
  let group : Group (Quot r) :=
    groupOfIsUnit (isUnit_of_closure_eq_top hgen fun c hc =>
      let ⟨u, hu⟩ := mem_iUnion.1 hc
      hinv u c hu)
  exact ⟨group, fun _ _ _ hc => hmul hc,
    isNilpotent_of_central_levels (G := Quot r) htopC hgen hcomm,
    fg_of_levels (G := Quot r) hfin htopC hgen⟩

end Canon.SurfaceStringLink
