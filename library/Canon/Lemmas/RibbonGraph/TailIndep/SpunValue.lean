/-
The value with plugs of a cut diagram does not change when the cable of a coupon is turned in
the bottom collar.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeLaws
import Canon.Lemmas.RibbonGraph.EvalLaws.PlugSplit
import Canon.Lemmas.Tangle.Coloured.ValueTwist
import Canon.Lemmas.Tangle.Ribbon.SpunCollar

/-!
# The value of a cut diagram with a turned cable

Two systems of tails of a ribbon diagram `D` may differ by full turns of the band of a tail.
The diagrams cut along them are then not isotopic: in the second the cable of the strands led
down the tail of the coupon `c` is turned, a number of times, about its axis. Their values with
plugs are nevertheless equal, because the cable ends at the plug of `c`, a morphism from the unit
object, and the ribbon structure of a ribbon category is natural and is the identity of the unit
object.

`RibbonGraphB.Diagram.plugVal_eq_of_isSpunCollar` is this statement for tangles in normal form:
the class of the first cut diagram has a member `T₁` that is vertical, with the framing
`(0, -1, 0)`, in its bottom collar, and the class of the second a member `T₂` that agrees with
`T₁` except that in the collar the cable over the feet of `c` is turned `k` times
(`FramedTangleB.IsSpunCollar`). By `TangleB.FramedHom.eq_comp_of_isSpunCollar` the class of `T₂`
is the `k`-th power of the twist of the word of the cable, between vertical strands, followed by
the class of `T₁`; by `RibbonGraphB.Diagram.whiskerLeft_plugs_append_cons` the plug of `c` is
put in last, at the cable; and by
`TangleB.FramedHom.insertMap_comp_cval_comp_twistWordAut_zpow` the plug absorbs the turns.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value with plugs does not change when the cable of a coupon is turned.** Let `E₁` and
`E₂` be diagrams without coupons, the second without annular ribbons, whose bottoms read as the
bottom of `D` followed by the feet of the coupons in the order `σ₁ ++ c :: σ₂`. Let the class of `E₁` have
a member `T₁` that consists, below the height `ζ₁`, of vertical strands of the plane `y = 0`
with the framing `(0, -1, 0)`, and is vertical with this framing near its top; and let the class
of `E₂` have a member `T₂`, in a box of the same size, that has the oriented image and the
framing of `T₁` above the height `ζ₀ < ζ₁` and in which, below `ζ₁`, a cable is turned `k` times
about a vertical axis (`FramedTangleB.IsSpunCollar`, with a phase that vanishes up to a height
`ε > 0` and is `k` full turns from `ζ₀` on). Let the strands on the left of the cable be as many
as the points of the bottom of `D` and the feet of the coupons of `σ₁`, and the strands of the
cable as many as the feet of `c`. Then `E₁` and `E₂` have the same value with plugs, for any
morphisms from the unit put in at the feet. -/
theorem plugVal_eq_of_isSpunCollar (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    {σ₁ σ₂ : List (Fin D.graph.coupons)} {c : Fin D.graph.coupons} {A₁ A₂ : Boundary V}
    {E₁ : Diagram A₁ B} {E₂ : Diagram A₂ B} (h₁ : E₁.graph.coupons = 0)
    (h₂ : E₂.graph.coupons = 0) (hann₂ : ∀ r, E₂.graph.annular r = false) (hA₁ : A₁.IsCentred)
    (hA₂ : A₂.IsCentred) (hB : B.IsCentred)
    (hw₁ : A₁.colWord = A.colWord ++ D.footWords (σ₁ ++ c :: σ₂))
    (hw₂ : A₂.colWord = A.colWord ++ D.footWords (σ₁ ++ c :: σ₂)) {n₁ k₁ n₂ k₂ : ℕ}
    {T₁ : FramedTangleB n₁ k₁} {T₂ : FramedTangleB n₂ k₂}
    (hT₁ : (E₁.tangleClass h₁ hA₁ hB).IsClassOf T₁)
    (hT₂ : (E₂.tangleClass h₂ hA₂ hB).IsClassOf T₂) (hw : T₂.width = T₁.width)
    (hh : T₂.height = T₁.height) {Lc cable Rc : List (ℝ × Bool)} {x₀ R ε ζ₀ ζ₁ : ℝ} {φ : ℝ → ℝ}
    {k : ℤ} (hsp : T₂.IsSpunCollar Lc cable Rc x₀ R φ ζ₁) (hR : 0 < R) (hR1 : R ≤ 1)
    (hRx : R < x₀) (hxW : x₀ + R < T₁.width) (hφ : ContDiff ℝ ∞ φ) (hε : 0 < ε) (hεζ : ε ≤ ζ₀)
    (hζ : ζ₀ < ζ₁) (hζH : ζ₁ < T₁.height) (hφ0 : ∀ z ≤ ε, φ z = 0)
    (hφ1 : ∀ z, ζ₀ ≤ z → φ z = k * (2 * Real.pi))
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 →
      (q ∈ T₂.toTangleB.orientedCarrier ↔ q ∈ T₁.toTangleB.orientedCarrier))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 → (q ∈ T₂.framing ↔ q ∈ T₁.framing))
    (hv : ∀ q ∈ T₁.toTangleB.orientedCarrier, q.1.2.2 < ζ₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0)
    (hf : ∀ q ∈ T₁.framing, q.1.2.2 < ζ₁ → q.2 = (0, -1, 0))
    (hvtop : T₁.toTangleB.IsVerticalAt T₁.height) (hftop : T₁.IsFlatAt T₁.height)
    (hL : Lc.length = (A.colWord ++ D.footWords σ₁).length)
    (hcab : cable.length = (D.footWord c).length) :
    D.plugVal hθ p (σ₁ ++ c :: σ₂) E₁ h₁ hA₁ hB hw₁ =
      D.plugVal hθ p (σ₁ ++ c :: σ₂) E₂ h₂ hA₂ hB hw₂ := by
  -- the words of signs of the bottoms
  have hs₂ : A₂.signs = Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) :=
    hT₂.1.1.symm.trans (hsp.botWord_eq hw hh hR hR1 hRx hxW hφ hε hεζ hζ hζH hφ0 hφ1 hoc hfr hv
      hf hvtop hftop)
  have hs₁ : A₁.signs = A₂.signs := by rw [hA₁.signs_eq, hA₂.signs_eq, hw₁, hw₂]
  have e : A.colWord ++ D.footWords (σ₁ ++ c :: σ₂) =
      (A.colWord ++ D.footWords σ₁) ++ (D.footWord c ++ D.footWords σ₂) := by
    rw [D.footWords_append, footWords, List.append_assoc]
  have hsplit : (A.colWord ++ D.footWords σ₁).map Prod.snd ++
      ((D.footWord c).map Prod.snd ++ (D.footWords σ₂).map Prod.snd) =
      Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) := by
    rw [← hs₂, hA₂.signs_eq, hw₂, e]
    simp only [List.map_append]
  obtain ⟨el, e'⟩ := List.append_inj hsplit (by simp only [List.length_map]; exact hL.symm)
  obtain ⟨ew, er⟩ := List.append_inj e' (by simp only [List.length_map]; exact hcab.symm)
  -- the two classes, at words given up to equality
  have key : ∀ {v₁ v₂ : List Bool} (f₁ : TangleB.FramedHom v₁ B.signs)
      (f₂ : TangleB.FramedHom v₂ B.signs),
      v₁ = Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) →
      v₂ = Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) →
      f₁.IsClassOf T₁ → f₂.IsClassOf T₂ → f₂.NoCircles →
      ∀ {cw₁ cw₂ : List (V × Bool)} (e₁ : A.colWord ++ D.footWords (σ₁ ++ c :: σ₂) = cw₁)
        (e₂ : A.colWord ++ D.footWords (σ₁ ++ c :: σ₂) = cw₂),
      f₂.Admits (cw₂.map Prod.fst) (B.colWord.map Prod.fst) →
      (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (σ₁ ++ c :: σ₂) ≫
          (appIso signedObj A.colWord (D.footWords (σ₁ ++ c :: σ₂))).inv ≫
          (castIso signedObj e₁).hom ≫ f₁.cval hθ cw₁ B.colWord =
        (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (σ₁ ++ c :: σ₂) ≫
          (appIso signedObj A.colWord (D.footWords (σ₁ ++ c :: σ₂))).inv ≫
          (castIso signedObj e₂).hom ≫ f₂.cval hθ cw₂ B.colWord := by
    intro v₁ v₂ f₁ f₂ hv₁ hv₂ hc₁ hc₂ hn₂ cw₁ cw₂ e₁ e₂ ha₂
    subst hv₁ hv₂ e₁ e₂
    have hf₂ := TangleB.FramedHom.eq_comp_of_isSpunCollar hw hh hsp hR hR1 hRx hxW hφ hε hεζ
      hζ hζH hφ0 hφ1 hoc hfr hv hf hvtop hftop hc₁ hc₂
    obtain ⟨m, hm⟩ : ∃ m : listObj signedObj A.colWord ⟶
        listObj signedObj ((A.colWord ++ D.footWords σ₁) ++ D.footWords σ₂),
        (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (σ₁ ++ c :: σ₂) ≫
            (appIso signedObj A.colWord (D.footWords (σ₁ ++ c :: σ₂))).inv ≫
            (castIso signedObj e).hom =
          m ≫ listWhiskerLeft signedObj (A.colWord ++ D.footWords σ₁)
            (insertMap signedObj (p c) (D.footWords σ₂)) :=
      ⟨_, D.whiskerLeft_plugs_append_cons p A.colWord σ₁ c σ₂
        (by rw [D.footWords_append, List.append_assoc]) e⟩
    rw [TangleB.FramedHom.cval_eq_castIso hθ f₁ e rfl,
      TangleB.FramedHom.cval_eq_castIso hθ f₂ e rfl]
    simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
    rw [reassoc_of% hm, reassoc_of% hm]
    congr 1
    subst hf₂
    exact (TangleB.FramedHom.insertMap_comp_cval_comp_twistWordAut_zpow hθ k f₁ hn₂
      (A.colWord ++ D.footWords σ₁) (D.footWord c) (D.footWords σ₂) el ew er
      (by rwa [e] at ha₂) hB.signs_eq.symm (p c)).symm
  simp only [plugVal, plugInsert, freeVal, Category.assoc, Iso.inv_hom_id_assoc]
  have h := key (E₁.tangleClass h₁ hA₁ hB) (E₂.tangleClass h₂ hA₂ hB) (hs₁.trans hs₂) hs₂ hT₁ hT₂
    (E₂.noCircles_tangleClass h₂ hA₂ hB hann₂) hw₁.symm hw₂.symm (E₂.admits_tangleClass h₂ hA₂ hB)
  rw [reassoc_of% h]

end Diagram

end RibbonGraphB

end
