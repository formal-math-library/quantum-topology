import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.CoordinateChange
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopChain

/-!
# The prestack of chains of modifications at one point

Maps of formal discs over a given map of algebras differ by changes of the coordinate, which are
invertible.  So chains of loops push forward along maps of algebras, uniquely, and form a prestack.
A prestack whose points have chains of loops is one with a map to it.

## Main definitions and results

* `SatakeTheory.OneLabel.DiscChange.existsUnique_comp`: maps of discs factor uniquely.
* `SatakeTheory.OneLabel.loopPrestack k H C`: the prestack of chains with bundles indexed by `C`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.OneLabel

variable {k : Type u} [CommRing k]

namespace DiscChange

variable {R S T U : CommAlgCat.{u} k}

/-- Maps of discs are determined by the map of algebras and the image of the variable. -/
theorem ext_factor {c d : DiscChange R S} (hb : c.base = d.base) (hf : c.factor = d.factor) :
    c = d := by
  have hdisc : c.disc = d.disc := AlgHom.ext fun f => PowerSeries.ext fun n => by
    have h : (TruncatedDisc.ofSeries (c.disc f) : TruncatedDisc S (n + 1)) =
        TruncatedDisc.ofSeries (d.disc f) := by
      rw [ofSeries_disc, ofSeries_disc, hb, hf]
    rw [← TruncatedDisc.coeff_ofSeries n.lt_succ_self, h,
      TruncatedDisc.coeff_ofSeries n.lt_succ_self]
  refine DiscChange.ext hb hdisc (AlgHom.ext fun x => ?_)
  have h : c.laurent.toRingHom = d.laurent.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : (R : Type u)⟦X⟧))
      (RingHom.ext fun f => by
        have hc := c.laurent_ofPowerSeries f
        rw [hdisc, ← d.laurent_ofPowerSeries f] at hc
        exact hc)
  exact RingHom.congr_fun h x

/-- **Changes of the coordinate are bijective on functions.** -/
theorem disc_bijective {c : DiscChange R R} (hc : c.base = 𝟙 R) : Function.Bijective c.disc := by
  have hr (m : ℕ) := TruncatedDisc.rescale_bijective
    (Units.map (TruncatedDisc.ofSeries : _ →ₐ[R] TruncatedDisc R m).toMonoidHom c.factor)
  have hs (m : ℕ) (f : (R : Type u)⟦X⟧) : TruncatedDisc.ofSeries (c.disc f) =
      TruncatedDisc.rescale (TruncatedDisc.ofSeries c.factor.val : TruncatedDisc R m)
        (TruncatedDisc.ofSeries f) := by
    rw [ofSeries_disc, hc]
    exact congrArg _ (TruncatedDisc.map_id _)
  have hext {f g : (R : Type u)⟦X⟧}
      (h : ∀ m, (TruncatedDisc.ofSeries f : TruncatedDisc R m) = TruncatedDisc.ofSeries g) :
      f = g := PowerSeries.ext fun n => by
    rw [← TruncatedDisc.coeff_ofSeries n.lt_succ_self, h,
      TruncatedDisc.coeff_ofSeries n.lt_succ_self]
  refine ⟨fun f g h => hext fun m => (hr m).1 ((hs m f).symm.trans
    ((congrArg TruncatedDisc.ofSeries h).trans (hs m g))), fun g => ?_⟩
  choose f hf using fun m => (hr m).2 (TruncatedDisc.ofSeries g)
  have htr {m n : ℕ} (h : m ≤ n) : TruncatedDisc.truncate h (f n) = f m := (hr m).1 (by
    rw [hf m]
    refine Eq.trans ?_ ((congrArg (TruncatedDisc.truncate h) (hf n)).trans
      (TruncatedDisc.truncate_ofSeries h g))
    refine Eq.trans ?_ (TruncatedDisc.truncate_rescale h _ _).symm
    exact congrArg (fun u => TruncatedDisc.rescale u _)
      (TruncatedDisc.truncate_ofSeries h c.factor.val).symm)
  refine ⟨PowerSeries.mk fun n => TruncatedDisc.coeff n (f (n + 1)), hext fun m => ?_⟩
  rw [hs, ← hf]
  refine congrArg _ (TruncatedDisc.ext_coeff fun n hn => ?_)
  rw [TruncatedDisc.coeff_ofSeries hn, PowerSeries.coeff_mk, ← htr (Nat.succ_le_of_lt hn),
    TruncatedDisc.coeff_truncate _ n.lt_succ_self]

/-- **Changes of the coordinate are invertible.** -/
theorem exists_inverse {c : DiscChange R R} (hc : c.base = 𝟙 R) :
    ∃ d : DiscChange R R, d.base = 𝟙 R ∧ c.comp d = DiscChange.id R ∧
      d.comp c = DiscChange.id R := by
  have key {c : DiscChange R R} (hc : c.base = 𝟙 R) :
      ∃ d : DiscChange R R, d.base = 𝟙 R ∧ d.comp c = DiscChange.id R := by
    obtain ⟨v, hv⟩ := (disc_bijective hc).2 c.factor⁻¹.val
    obtain ⟨w, hw⟩ := (disc_bijective hc).2 c.factor.val
    have h : v * w = 1 := (disc_bijective hc).1 (by rw [map_mul, hv, hw, map_one, Units.inv_mul])
    refine ⟨ofUnit (𝟙 R) ⟨v, w, h, (mul_comm w v).trans h⟩, rfl, ext_factor ?_ ?_⟩
    · exact (Category.id_comp _).trans hc
    · rw [factor_comp, factor_ofUnit, factor_id, mul_eq_one_iff_inv_eq]
      exact Units.ext hv.symm
  obtain ⟨d, hd, hdc⟩ := key hc
  obtain ⟨e, -, hed⟩ := key hd
  have h : e = c := by
    have h := congrArg (·.comp c) hed
    exact (congrArg e.comp hdc).symm.trans h
  exact ⟨d, hd, h ▸ hed, hdc⟩

theorem comp_assoc (c : DiscChange R S) (d : DiscChange S T) (e : DiscChange T U) :
    (c.comp d).comp e = c.comp (d.comp e) :=
  DiscChange.ext (Category.assoc _ _ _) rfl rfl

theorem id_comp (c : DiscChange R S) : (DiscChange.id R).comp c = c :=
  DiscChange.ext (Category.id_comp _) rfl rfl

/-- A map of discs is that of the algebras followed by a change of the coordinate. -/
theorem ofUnit_comp (d : DiscChange S T) {φ : S ⟶ T} (h : d.base = φ) :
    (ofUnit φ 1).comp (ofUnit (𝟙 T) d.factor) = d :=
  ext_factor ((Category.comp_id _).trans h.symm) (by
    rw [factor_comp, factor_ofUnit, factor_ofUnit, map_one, mul_one])

/-- **Maps of discs factor uniquely** along maps of algebras. -/
theorem existsUnique_comp (c : DiscChange R S) (φ : S ⟶ T) (e : DiscChange R T)
    (he : e.base = c.base ≫ φ) : ∃! d : DiscChange S T, d.base = φ ∧ c.comp d = e := by
  obtain ⟨a, ha, h⟩ : ∃ a : DiscChange T T, a.base = 𝟙 T ∧
      (ofUnit (c.base ≫ φ) 1).comp a = c.comp (ofUnit φ 1) :=
    ⟨ofUnit (𝟙 T) (c.comp (ofUnit φ 1)).factor, rfl, ofUnit_comp _ rfl⟩
  obtain ⟨b, hb, hab, hba⟩ := exists_inverse ha
  refine ⟨(ofUnit φ 1).comp (b.comp (ofUnit (𝟙 T) e.factor)), ⟨?_, ?_⟩, fun d hd => ?_⟩
  · change φ ≫ b.base ≫ 𝟙 T = φ
    rw [hb, Category.comp_id, Category.comp_id]
  · rw [← comp_assoc, ← h, comp_assoc, ← comp_assoc a, hab, id_comp, ofUnit_comp e he]
  · have hd' := ofUnit_comp d hd.1
    have key : a.comp (ofUnit (𝟙 T) d.factor) = ofUnit (𝟙 T) e.factor := by
      refine ext_factor ((Category.comp_id _).trans ha) ?_
      have h' := congrArg factor (hd.2.trans (ofUnit_comp e he).symm)
      rw [← hd', ← comp_assoc, ← h, comp_assoc, factor_comp, factor_comp (ofUnit (c.base ≫ φ) 1),
        factor_ofUnit, map_one, mul_one, map_one, mul_one] at h'
      exact h'
    rw [← hd', ← key, ← comp_assoc b, hba, id_comp]

end DiscChange

namespace LoopChain

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {C : Type}

/-- The chain pushed forward along a map of algebras. -/
def push (P : LoopChain k H C) {S : CommAlgCat.{u} k} (φ : P.base ⟶ S) : LoopChain k H C :=
  ⟨S, fun i => (DiscChange.ofUnit φ 1).loops H (P.loop i)⟩

/-- The map to it. -/
def toPush (P : LoopChain k H C) {S : CommAlgCat.{u} k} (φ : P.base ⟶ S) : Hom P (push P φ) :=
  ⟨DiscChange.ofUnit φ 1, 1,
    have h (g : LoopGroup k H S) : g⁻¹ * 1 * g ∈ (ArcGroup.toLoopGroup k H S).range := by
      rw [mul_one, inv_mul_cancel]
      exact one_mem _
    fun _ => h _⟩

/-- **Morphisms of chains factor uniquely** along maps of algebras. -/
theorem existsUnique_hom {P Q R : LoopChain k H C} (f : P ⟶ Q) (φ : Q.base ⟶ R.base) (g : P ⟶ R)
    (h : (Hom.change g).base = (Hom.change f).base ≫ φ) :
    ∃! χ : Q ⟶ R, (Hom.change χ).base = φ ∧ f ≫ χ = g := by
  obtain ⟨d, ⟨hd, hfd⟩, hu⟩ := DiscChange.existsUnique_comp (Hom.change f) φ (Hom.change g) h
  refine ⟨⟨d, Hom.shift g * (d.loops H (Hom.shift f))⁻¹, fun i => ?_⟩, ⟨hd, ?_⟩, fun χ hχ => ?_⟩
  · obtain ⟨a, ha⟩ := Hom.isArc f i
    have h := mul_mem (Hom.isArc g i) (inv_mem (⟨_, (d.loops_toLoopGroup H a).symm⟩ :
      d.loops H (ArcGroup.toLoopGroup k H Q.base a) ∈
        (ArcGroup.toLoopGroup k H R.base).range))
    rw [ha, map_mul, map_mul, map_inv, ← hfd, DiscChange.loops_comp] at h
    convert h using 1
    group
  · refine Hom.ext hfd ?_
    change Hom.shift g * (d.loops H (Hom.shift f))⁻¹ * d.loops H (Hom.shift f) = _
    rw [inv_mul_cancel_right]
  · have hc : Hom.change χ = d := hu _ ⟨hχ.1, congrArg Hom.change hχ.2⟩
    refine Hom.ext hc ?_
    have hs : Hom.shift χ * (Hom.change χ).loops H (Hom.shift f) = Hom.shift g :=
      congrArg Hom.shift hχ.2
    rw [hc] at hs
    exact eq_mul_inv_of_mul_eq hs

end LoopChain

variable (k) in
/-- The prestack of chains of modifications at one point, in a coordinate and frames. -/
def loopPrestack (H : Type u) [CommRing H] [HopfAlgebra k H] (C : Type) : ClassicalPrestack k where
  toBasedCategory := LoopChain.overAlgebras k H C
  exists_lift P _ φ :=
    ⟨LoopChain.push P φ, LoopChain.toPush P φ,
      IsHomLift.map (LoopChain.overAlgebras k H C).p (LoopChain.toPush P φ : P ⟶ LoopChain.push P φ)⟩
  isStronglyCocartesian f := ClassicalPrestack.isStronglyCocartesian_of_unique _ f
    fun φ g h => LoopChain.existsUnique_hom f φ g h

end SatakeTheory.OneLabel

end
