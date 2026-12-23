import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CompactColimit

/-!
# Mapping spaces from a `κ`-compact object into a `κ`-filtered colimit

Let a functor `F` carry a colimit cocone of a small `κ`-filtered diagram to a colimit cocone, and
let `x` and `F x` be `κ`-compact.  If `F` is a homotopy equivalence on the mapping spaces from `x`
to every value of the diagram, it is one on the mapping space to the apex: both families of arrows
over the cocone are weakly equivalent to their parts over the diagram and over the apex.

See more: Lurie, *Higher topos theory*, proof of Proposition 5.3.5.11.

## Main results

* `SatakeTheory.IndCompletion.isHomotopyEquivalence_mapSpaceMap_of_isCardinalCompact`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits Cardinal
open SSet hiding Homotopy
open InfinityCat

namespace SatakeTheory.IndCompletion

variable {X Y K : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- A functor that is a homotopy equivalence on the mapping spaces from `x` to the values of a
diagram is a weak equivalence on the arrows from `x` to a cocone on it, if on both sides the arrows
to the diagram are weakly equivalent to the arrows to the whole cocone. -/
theorem isWeakEquivalence_commaMap (F : X ⟶ Y) (x : X _⦋0⦌) {h : K ⊗ Δ[1] ⟶ X}
    (hx : HigherCat.IsWeakEquivalence (pullback.fst (legProj x h) ι₀))
    (hFx : HigherCat.IsWeakEquivalence (pullback.fst (legProj (F.app _ x) (h ≫ F)) ι₀))
    {m : comma (SSet.const (X := (Δ[0] : SSet.{u})) x) (legMap h) ⟶
      comma (SSet.const (X := (Δ[0] : SSet.{u})) (F.app _ x)) (legMap (h ≫ F))}
    (hmp : m ≫ comma.toProd _ _ = comma.toProd _ _)
    (hm : ∀ {T : SSet.{u}} (k : T ⟶ comma (SSet.const (X := (Δ[0] : SSet.{u})) x) (legMap h)),
      commaCylinder (k ≫ m) = commaCylinder k ≫ F)
    (hF : ∀ k : K _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap F x ((ι₀ ≫ h).app (op ⦋0⦌) k))) :
    HigherCat.IsWeakEquivalence m := by
  have hmz : m ≫ legProj (F.app _ x) (h ≫ F) = legProj x h :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) hmp)
  refine hx.of_comp_left (Eq.subst (motive := HigherCat.IsWeakEquivalence)
    (pullback.lift_fst _ _ _) ((isWeakEquivalence_map_of_fibres (leftFibrations_comma_const_snd _ _)
      (leftFibrations_comma_const_snd _ _) m hmz
      (ι₀ : (Δ[0] : SSet.{u}) ⊗ K ⟶ _) fun b ↦ ?_).comp hFx))
  have e₁ : (ι₀ : (Δ[0] : SSet.{u}) ⊗ K ⟶ _) ≫ legMap h = snd _ _ ≫ ι₀ ≫ h := by
    rw [legMap, ι₀_comp_assoc]
  have e₂ : (ι₀ : (Δ[0] : SSet.{u}) ⊗ K ⟶ _) ≫ legMap (h ≫ F) = snd _ _ ≫ (ι₀ ≫ h) ≫ F := by
    rw [legMap, ι₀_comp_assoc, Category.assoc]
  obtain ⟨J, J', hJ, hJ', hJm⟩ := exists_fibre_comma_map F x m hmp hm
    ((ι₀ : (Δ[0] : SSet.{u}) ⊗ K ⟶ _).app _ b) (y := (ι₀ ≫ h).app _ b.2)
    (congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ K ⟶ X ↦ φ.app (op ⦋0⦌) b) e₁)
    (congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ K ⟶ Y ↦ φ.app (op ⦋0⦌) b) e₂)
  refine ⟨_, _, J, J', _, hJ, hJ', ?_, hJm⟩
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hF b.2
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.of_homotopy_inverse _ g H₁ H₂)

omit [Quasicategory X] [Quasicategory Y] in
/-- The arrows from `z` to the apex of a cocone, one copy for each index, are weakly equivalent to
the arrows from `z` to the whole cocone. -/
theorem isWeakEquivalence_apexIncl {Z : SSet.{u}} [Quasicategory Z] (z : Z _⦋0⦌)
    {g : K ⊗ Δ[1] ⟶ Z} {y : Z _⦋0⦌} (hy : ι₁ ≫ g = SSet.const y) :
    HigherCat.IsWeakEquivalence (apexIncl z hy) := by
  obtain ⟨r, hr, H, hH₀, hH₁⟩ := Eventual.exists_retraction_end
    (leftFibrations_comma_const_snd z _) (isPullback_apexIncl z hy)
  exact HigherCat.isWeakEquivalence_of_homotopyInverse _ r (by rw [hr])
    (homotopyClass_mk_eq H hH₀ hH₁).symm

/-- **Mapping spaces into a `κ`-filtered colimit.**  A functor that keeps a small `κ`-filtered
colimit and is a homotopy equivalence on the mapping spaces from a `κ`-compact object with
`κ`-compact image to the values of the diagram is one on the mapping space to the apex. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_isCardinalCompact {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (F : X ⟶ Y) (x : X _⦋0⦌) (hx : SSet.IsCardinalCompact κ x)
    (hFx : SSet.IsCardinalCompact κ (F.app _ x)) (hKs : ∀ n, Small.{w} (K.obj n))
    (hK : SSet.IsCardinalFiltered κ K) {p : K ⟶ X} {c : (coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c) (hF : MapsToColimit F c)
    (h : ∀ k : K _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x (p.app _ k))) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x (coconeApex c)) := by
  have key : ∀ {Z : SSet.{u}} [Quasicategory Z] (z : Z _⦋0⦌) (g : K ⊗ Δ[1] ⟶ Z) (r : K ⟶ Z)
      (d : (coconeSpace r) _⦋0⦌), coconeCylinder d = g → SSet.IsColimitCocone d →
      SSet.IsCardinalCompact κ z → HigherCat.IsWeakEquivalence (pullback.fst (legProj z g) ι₀) := by
    intro Z _ z g r d hg hd hz
    obtain rfl : ι₀ ≫ g = r := by rw [← hg, ι₀_coconeCylinder]
    exact (isWeakEquivalence_legArrows_iff z g d hg).1 (hz K hKs _ d hK hd)
  let a := coconeApex c
  have hy : ι₁ ≫ coconeCylinder c = SSet.const a := ι₁_coconeCylinder c
  have hy' : ι₁ ≫ coconeCylinder c ≫ F = SSet.const (F.app _ a) := ι₁_comp_comp_eq_const F hy
  obtain ⟨m, hmp, hm⟩ := exists_commaMap F (q := legMap (coconeCylinder c))
    (q' := legMap (coconeCylinder c ≫ F))
    (SSet.const_comp (X := (Δ[0] : SSet.{u})) x F) (Category.assoc _ _ _)
  have hm' := isWeakEquivalence_commaMap F x (key x _ _ c rfl hc hx)
    (key (F.app _ x) _ _ _ (coconeCylinder_coconeSpaceMap F p c) ((mapsToColimit_iff F c).1 hF)
      hFx) hmp hm fun k ↦ by rw [ι₀_coconeCylinder]; exact h k
  -- over the apex the arrows are the product with the index
  obtain ⟨ma, hmap, hma⟩ := exists_commaMap F (SSet.const_comp (X := (Δ[0] : SSet.{u})) x F)
    (SSet.const_comp (X := (Δ[0] : SSet.{u})) a F)
  have hsq : apexIncl x hy ≫ m = ma ▷ K ≫ apexIncl (F.app _ x) hy' := by
    refine comma_hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    · rw [hm, commaCylinder_apexIncl, commaCylinder_comp, commaCylinder_apexIncl,
        ← comp_whiskerRight_assoc, whiskerRight_fst, comp_whiskerRight]
      simp only [Category.assoc]
      rw [← commaCylinder_comp, Category.comp_id]
      have e := hma (𝟙 _)
      rw [Category.id_comp] at e
      rw [e]
    · simp only [Category.assoc]
      rw [reassoc_of% hmp, show apexIncl x hy ≫ legProj x _ = _ from
        (isPullback_apexIncl x hy).w, show apexIncl (F.app _ x) hy' ≫ legProj (F.app _ x) _ = _
          from (isPullback_apexIncl (F.app _ x) hy').w, ← comp_whiskerRight_assoc]
      exact congrArg (· ▷ K ≫ ι₁) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hmaK : HigherCat.IsWeakEquivalence (ma ▷ K) :=
    (isWeakEquivalence_apexIncl (F.app _ x) hy').of_comp_right
      (hsq ▸ (isWeakEquivalence_apexIncl x hy).comp hm')
  obtain ⟨k⟩ := hK.nonempty_vertex hκ
  have hma' : SSet.IsWeakEquivalence ma :=
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hmaK).of_retract
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const k))
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const k)) (fst _ _) (fst _ _)
      (by ext d z <;> rfl) (whiskerRight_fst _ _).symm
      (fst _ _) (by rw [lift_fst, ι₀_fst]) (ι₁_fst _)
      (fst _ _) (by rw [lift_fst, ι₀_fst]) (ι₁_fst _)
  -- the arrows to the apex are the mapping space
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨J, J', hJ, hJ', hJm⟩ := exists_fibre_comma_map F x ma hmap hma pt
    (SSet.const_app_vertex a pt) (SSet.const_app_vertex _ pt)
  have : IsIso (SSet.const pt : (Δ[0] : SSet.{u}) ⟶ Δ[0]) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const pt) (𝟙 _)]
    infer_instance
  have : IsIso J := hJ.isIso_fst_of_isIso
  have : IsIso J' := hJ'.isIso_fst_of_isIso
  let M : homSpace X x a ⟶ homSpace Y (F.app _ x) (F.app _ a) := mapSpaceMap F x a
  have hM : HigherCat.IsWeakEquivalence M := by
    refine (HigherCat.isWeakEquivalence_of_isIso J').of_comp_right ?_
    rw [show M ≫ J' = J ≫ ma from hJm.symm]
    exact (HigherCat.isWeakEquivalence_of_isIso J).comp
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 hma')
  have := kanComplex_homSpace_of_quasicategory x a
  have := kanComplex_homSpace_of_quasicategory (F.app _ x) (F.app _ a)
  exact Export.isHomotopyEquivalence_of_isWeakEquivalence (f := M)
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hM)

end SatakeTheory.IndCompletion
